#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cache_dir="$repo_root/.lake/reciprocal-gamma"
four_rows="$cache_dir/FourRows"
four_rows_revision=1ceb706016af0a764a3441417a2f0d84ed5b5110
olean_dir="$cache_dir/olean"
stage=${1:-full}
case "$stage" in
    conditional) upstream_target=FourRows.Tower ;;
    full) upstream_target=FourRows.Joint ;;
    *) printf 'Usage: %s [conditional|full]\n' "$0" >&2; exit 2 ;;
esac
mkdir -p "$olean_dir/OML/ReciprocalGamma"

if [[ ! -d "$four_rows/.git" ]]; then
    git clone --no-checkout https://github.com/lixiang90/FourRows-Lean.git "$four_rows" \
        > "$cache_dir/clone.log" 2>&1
    git -C "$four_rows" checkout --detach "$four_rows_revision" >> "$cache_dir/clone.log" 2>&1
fi

cd "$four_rows"
if [[ $(git rev-parse HEAD) != "$four_rows_revision" ]]; then
    printf 'FourRows checkout must be at %s\n' "$four_rows_revision" >&2
    exit 1
fi
if ! cmp -s lean-toolchain "$repo_root/lean-toolchain"; then
    printf 'FourRows and OneMoreLemma must use the same Lean toolchain.\n' >&2
    exit 1
fi

if [[ ! -f "$cache_dir/prepared" ]]; then
    printf 'Preparing FourRows and the Mathlib cache\n'
    python3 prepare.py --mathlib-cache > "$cache_dir/prepare.log" 2>&1
    touch "$cache_dir/prepared"
fi

printf 'Building upstream target %s\n' "$upstream_target"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
sed 's/"-M13500"/"-M13500", "-DmaxHeartbeats=2000000"/' lakefile.lean > lakefile.reciprocal.lean
lake_cmd=(lake -f lakefile.reciprocal.lean)
upstream_log="$cache_dir/build-upstream-$stage.log"
attempt=0
declare -A retried_modules=()
while ! "${lake_cmd[@]}" build "$upstream_target" FourRows.Nonvanishing FourRows.Projection \
    > "$upstream_log" 2>&1; do
    mapfile -t memory_targets < <(
        sed -nE 's@^error: (OAI/[^:]+)\.lean:.*excessive memory consumption detected.*@\1@p' \
            "$upstream_log" | tr / . | sort -u
    )
    if (("${#memory_targets[@]}" == 0)); then
        printf 'The upstream build failed. See %s\n' "$upstream_log" >&2
        exit 1
    fi
    for module in "${memory_targets[@]}"; do
        if [[ -n ${retried_modules[$module]:-} ]]; then
            printf 'The cached retry was not reused for %s. See %s\n' "$module" "$upstream_log" >&2
            exit 1
        fi
        retried_modules[$module]=1
    done
    attempt=$((attempt + 1))
    cp "$upstream_log" "$cache_dir/build-upstream-$stage-attempt-$attempt.log"
    sed 's/"-M13500"/"-M30000"/' lakefile.reciprocal.lean > lakefile.reciprocal-large.lean
    memory_log="$cache_dir/build-upstream-$stage-memory-$attempt.log"
    printf 'Retrying upstream modules with a larger memory budget: %s\n' "${memory_targets[*]}"
    if ! env LEAN_NUM_THREADS=1 lake -f lakefile.reciprocal-large.lean build "${memory_targets[@]}" \
        > "$memory_log" 2>&1; then
        printf 'The upstream memory retry failed. See %s\n' "$memory_log" >&2
        exit 1
    fi
done

modules=(
    OML/ReciprocalGamma/LocalCharacters
    OML/ReciprocalGamma/EffectiveCharacters
    OML/ReciprocalGamma/FractionalParts
    OML/ReciprocalGamma/Columns
    OML/ReciprocalGamma/Rank
    OML/ReciprocalGamma/RelationSpace
    OML/ReciprocalGamma/GammaRelations
    OML/ReciprocalGamma/GeneratorFields
    OML/ReciprocalGamma/Conditional
)
if [[ "$stage" == full ]]; then
    modules+=(
        OML/ReciprocalGamma/GaussMultiplication
        OML/ReciprocalGamma/GammaBlocks
        OML/ReciprocalGamma/DeletionRanks
        OML/ReciprocalGamma/DeletionPatterns
        OML/ReciprocalGamma/Independence
        OML/ReciprocalGamma/Deletions
        OML/ReciprocalGamma
    )
fi

build_log="$cache_dir/build-reciprocal-$stage.log"
audit_log="$cache_dir/audit-full.log"
export LEAN_PATH="$olean_dir"
: > "$build_log"
for module in "${modules[@]}"; do
    printf 'Checking %s\n' "$module"
    "${lake_cmd[@]}" env lean --root="$repo_root" -o "$olean_dir/$module.olean" "$repo_root/$module.lean" \
        >> "$build_log" 2>&1
done

if [[ "$stage" == full ]]; then
    "${lake_cmd[@]}" env lean --root="$repo_root" "$repo_root/OML/ReciprocalGamma/Checks/Audit.lean" > "$audit_log" 2>&1
    cat "$audit_log"
fi
printf 'Lean checks completed. Logs are in %s\n' "$cache_dir"
