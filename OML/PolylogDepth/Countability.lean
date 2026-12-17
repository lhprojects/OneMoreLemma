module

public import OML.PolylogDepth.Fields
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Countability of the series fields and the rank bound

The logarithm branches are indexed by an algebraic number and an
integer. The coefficient field and every tuple of series data are
therefore countable, even with no weight bound.
-/

@[expose] public noncomputable section
namespace PolylogDepth
open Cardinal IntermediateField

theorem countable_k : Countable ↥k := by
  apply mk_le_aleph0_iff.mp
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (max_le mk_le_aleph0 le_rfl)

theorem countable_adjoin (B : Type) [Field B] [Algebra B ℂ] [Countable B]
    {S : Set ℂ} (hc : S.Countable) : Countable (adjoin B S) := by
  let := hc.to_subtype
  exact mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le B S).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))

theorem countable_L : Countable ↥L := by
  let := countable_k
  apply countable_adjoin
  apply Set.Countable.insert
  let f (p : k × ℤ) := Complex.log p.1 + (p.2 : ℂ) * (2 * Real.pi * Complex.I)
  refine (Set.countable_range f).mono ?_
  intro u hu
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (Complex.exp_log (Complex.exp_ne_zero u)).symm
  exact ⟨(⟨_, hu⟩, n), hn.symm⟩

theorem countable_overL {S : Set ℂ} (h : S.Countable) : Countable (overL S) := by
  let := countable_L
  let T := adjoin L S
  let := countable_adjoin L h
  have he : overL S ≤ T.restrictScalars k := by
    refine overL_le_iff.mpr ⟨?_, subset_adjoin L _⟩
    exact fun x hx => T.algebraMap_mem ⟨x, hx⟩
  exact Function.Injective.countable (f := fun x : overL S => (⟨x.val, he x.2⟩ : T))
    (fun _ _ hxy => Subtype.ext (congrArg (fun z : T => (z : ℂ)) hxy))

theorem countable_series (d n : ℕ) : (seriesValues d n).Countable := by
  let := countable_k
  let f (p : (Fin d → ℕ) × (Fin d → k)) := Li p.1 fun i => (p.2 i : ℂ)
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨_, s, z, hk, _, _, rfl⟩
  exact ⟨(s.val, fun i => ⟨z i, hk i⟩), rfl⟩

theorem countable_K (r : ℕ) : Countable (K r) := by
  apply countable_overL
  refine (Set.countable_iUnion fun d => Set.countable_iUnion (countable_series d)).mono ?_
  rintro _ ⟨d, n, _, hx⟩
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨n, hx⟩⟩

theorem countable_M (r : ℕ) : Countable (M r) := by
  let := countable_k
  apply countable_adjoin
  refine (Set.countable_range fun s => (mzv s : ℂ)).mono ?_
  rintro _ ⟨s, _, _, rfl⟩
  exact ⟨s, rfl⟩

theorem trdeg_le_countable {B : Type} [Field B] {D : Type} [Field D] [Algebra B D]
    (hc : Countable D) : Algebra.trdeg B D ≤ ℵ₀ :=
  ciSup_le' fun _ => mk_le_aleph0

theorem trdeg_eq_countable {B : Type} [Field B] [Algebra B ℂ]
    (D : IntermediateField B ℂ) (hc : Countable D) {ι : Type} [Infinite ι] {x : ι → ℂ}
    (hi : AlgebraicIndependent B x) (hm : ∀ i, x i ∈ D) :
    Algebra.trdeg B D = ℵ₀ := by
  have hi' : AlgebraicIndependent B (fun i => (⟨x i, hm i⟩ : D)) :=
    AlgebraicIndependent.of_comp D.val hi
  exact le_antisymm (trdeg_le_countable hc)
    ((aleph0_le_mk ι).trans hi'.cardinalMk_le_trdeg)

theorem independent_of_le {B D : FieldInC} (h : B ≤ D) {ι : Type} {x : ι → ℂ}
    (hi : AlgebraicIndependent D x) : AlgebraicIndependent B x :=
  AlgebraicIndependent.of_ringHom_of_comp_eq (inclusion h) (RingHom.id ℂ) hi
    (inclusion h).injective rfl

end PolylogDepth
