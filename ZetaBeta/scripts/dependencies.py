"""Install the OpenAI modules used by a Lean entry point and warm its Mathlib cache."""

import argparse
import fcntl
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
UPSTREAM = ROOT / ".lake/packages/openai-math"
ZETA_BETA_PATCH = ROOT / "ZetaBeta/patches/oai-zeta-beta.patch"
ZETA_BETA_PATCHED = ROOT / ".lake/zetabeta-full-patched/upstream"
URL = "https://github.com/openai/math.git"
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
# Each entry gives the Lean module and, if applicable, the quick target
# whose list is also required by the full target.
LIBRARIES = {
    "ZetaBetaQuick": ("OML.ZetaBeta.Quick", None),
    "ZetaBeta": ("OML.ZetaBeta", "ZetaBetaQuick"),
}


def source(module):
    return module.replace(".", "/") + ".lean"


def imports(entry, upstream):
    """Follow local and OpenAI imports. Mathlib's cache tool follows its own imports."""
    seen, mathlib, stack = set(), set(), [LIBRARIES[entry][0]]
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        if mod.startswith("Mathlib."):
            mathlib.add(mod)
            continue
        prefix = mod.split(".", 1)[0]
        if prefix == "OAI":
            path = upstream / source(mod)
        elif mod == "OML.ZetaBeta" or mod.startswith("OML.ZetaBeta."):
            path = ROOT / source(mod)
        else:
            continue  # Lean and other libraries provided by Lake
        if not path.is_file():
            raise SystemExit(f"Missing {path}. Check the source checkout and {entry} import list.")
        stack.extend(IMPORT.findall(path.read_text(encoding="utf-8")))
    return {m for m in seen if m.startswith("OAI.")}, mathlib


def lockfile(entry):
    return ROOT / "ZetaBeta/dependencies" / (entry + ".imports")


def write_lock(entry, upstream):
    modules, _ = imports(entry, upstream)
    _, base = LIBRARIES[entry]
    if base:
        modules -= imports(base, upstream)[0]
    groups = {}
    for module in sorted(modules):
        directory, name = module.rsplit(".", 1)
        groups.setdefault(directory, []).append(name)
    lockfile(entry).write_text("".join(
        prefix + " " + " ".join(names) + "\n" for prefix, names in groups.items()
    ), encoding="utf-8")


def locked(entry):
    _, base = LIBRARIES[entry]
    modules = locked(base) if base else set()
    for line in lockfile(entry).read_text(encoding="utf-8").splitlines():
        prefix, *names = line.split()
        modules.update(prefix + "." + name for name in names)
    return modules


def git(*args, stdin=None):
    return subprocess.run(["git", *args], cwd=UPSTREAM, input=stdin, text=True,
                          stdout=subprocess.PIPE, check=True).stdout


def install(modules):
    """Expand the shared sparse checkout without dropping any previous selection."""
    files = {"lean/" + source(m) for m in modules} | {"lean/LICENSE"}
    UPSTREAM.mkdir(parents=True, exist_ok=True)
    if not (UPSTREAM / ".git").exists():
        git("init", "--quiet")
        git("remote", "add", "origin", URL)
        git("config", "core.autocrlf", "false")
    if git("config", "--get", "remote.origin.url").strip() != URL:
        raise SystemExit("Unexpected openai-math remote. Check " + str(UPSTREAM))
    if (UPSTREAM / ".git/HEAD").read_text().strip() != REV:
        git("fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", "origin", REV)
        git("sparse-checkout", "set", "--no-cone", "--stdin",
            stdin="".join("/" + p + "\n" for p in sorted(files)))
        git("checkout", "--quiet", "--detach", REV)
    elif missing := [p for p in files if not (UPSTREAM / p).is_file()]:
        git("sparse-checkout", "add", "--stdin",
            stdin="".join("/" + p + "\n" for p in sorted(missing)))
    # Limit the Git tree walk to the subject areas used by this entry point.
    roots = {"/".join(p.split("/")[:3]) for p in files}
    tree = git("ls-tree", "-rz", REV, "--", *sorted(roots))
    blobs = {}
    for record in tree.rstrip("\0").split("\0"):
        meta, path = record.split("\t", 1)
        if path in files:
            blobs[path] = meta.split()[2]
    for path in files:
        data = (UPSTREAM / path).read_bytes()
        digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if digest != blobs.get(path):
            raise SystemExit(f"{path} differs from openai/math at {REV}")


def patch_zeta_beta(modules):
    with TemporaryDirectory(prefix="zetabeta-") as directory:
        staged = Path(directory)
        for name in sorted({source(module) for module in modules} | {"LICENSE"}):
            output = staged / name
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(UPSTREAM / "lean" / name, output)
        subprocess.run(["git", "apply", str(ZETA_BETA_PATCH)], cwd=staged, check=True)
        files = {path.relative_to(staged) for path in staged.rglob("*") if path.is_file()}
        for name in sorted(files):
            output = ZETA_BETA_PATCHED / name
            data = (staged / name).read_bytes()
            if output.is_file() and output.read_bytes() == data:
                continue
            output.parent.mkdir(parents=True, exist_ok=True)
            with NamedTemporaryFile(dir=output.parent, delete=False) as pending:
                pending.write(data)
            Path(pending.name).replace(output)
        for path in ZETA_BETA_PATCHED.rglob("*.lean"):
            if path.relative_to(ZETA_BETA_PATCHED) not in files:
                path.unlink()


def prepare(entry, cache, zeta_beta_patched):
    expected = locked(entry)
    install(expected)
    if zeta_beta_patched:
        patch_zeta_beta(expected)
    upstream = ZETA_BETA_PATCHED if zeta_beta_patched else UPSTREAM / "lean"
    actual, mathlib = imports(entry, upstream)
    if zeta_beta_patched:
        patched_modules = {".".join(path.relative_to(upstream).with_suffix("").parts)
                           for path in upstream.rglob("*.lean")}
        if actual != patched_modules:
            raise SystemExit(f"The patched OpenAI sources differ from the imports of {entry}.")
    elif actual != expected:
        raise SystemExit(f"Regenerate the OpenAI import list for {entry}.")
    if cache:
        output = ROOT / ".lake/packages/mathlib/.lake/build/lib/lean"
        if any(not (output / (m.replace(".", "/") + ".olean")).is_file() for m in mathlib):
            subprocess.run([cache, "get", *sorted(mathlib)], cwd=ROOT, check=True)
    source_kind = "patched" if zeta_beta_patched else "verified"
    print(f"{entry} uses {len(actual)} {source_kind} OpenAI modules and {len(mathlib)} direct Mathlib imports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", choices=LIBRARIES)
    parser.add_argument("cache", type=Path, nargs="?", help="Mathlib cache executable supplied by Lake")
    parser.add_argument("--write-lock", type=Path, metavar="LEAN_DIR",
                        help="Regenerate the list from an existing OpenAI lean/ source directory")
    parser.add_argument("--zeta-beta-patched", action="store_true",
                        help="Prepare the patched ZetaBeta sources in a separate directory")
    args = parser.parse_args()
    if args.zeta_beta_patched and (args.entry != "ZetaBeta" or args.write_lock):
        parser.error("--zeta-beta-patched requires ZetaBeta and cannot regenerate the import list")
    if args.write_lock:
        write_lock(args.entry, args.write_lock)
        return
    (ROOT / ".lake").mkdir(exist_ok=True)
    with (ROOT / ".lake/prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        prepare(args.entry, args.cache, args.zeta_beta_patched)


if __name__ == "__main__":
    main()
