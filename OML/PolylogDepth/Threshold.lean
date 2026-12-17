module

public import OML.PolylogDepth.Families
public import OML.PolylogDepth.PathClasses
public import OML.PolylogDepth.Bounds
public import OML.PolylogDepth.Dense
public import OML.PolylogDepth.Radial
public import OML.PolylogDepth.Logarithms

/-!
# The threshold and the rank in Theorem A

This file separates the unconditional induction from the arithmetic
lower bound. It also gives the countable, dense family itself, before
any use of independence. The final implications retain the premises
from the reduction (upper) and the finite action construction.
-/

@[expose] public noncomputable section
namespace PolylogDepth

open Cardinal IntermediateField

theorem W_one : W 1 = L := weight_one_of_short Logarithms.short_mem
theorem F_zero : F 0 = L := depth_zero_of_pure Logarithms.pure_mem
theorem K_le_F (r : ℕ) : K r ≤ F r := K_le_F_of_words Radial.words r
theorem M_le_F (r : ℕ) : M r ≤ F r := (M_le_K r).trans (K_le_F r)

theorem half_weight (red : HalfWeightReduction) (j : ℕ) : W j ≤ F (j / 2) :=
  half_weight_of_reduction W_one red j

theorem below_threshold (red : HalfWeightReduction) {d : ℕ} (hd : 1 ≤ d) :
    W (2*d-1) ≤ F (d-1) :=
  below_threshold_of_reduction W_one red d hd

/-- The arithmetic conditions on the one list in Construction (dense). -/
structure PoleList (P : Set ℚ) : Prop where
  positive : ∀ a ∈ P, 1 < a
  dense : ∀ x y : ℝ, 1 < x → x < y → ∃ p ∈ P, x < (p : ℝ) ∧ (p : ℝ) < y
  independent : LinearIndepOn ℚ Dense.vector (Dense.edges (insert 0 (insert 1 P)))

theorem exists_pole_list : ∃ P, PoleList P := by
  obtain ⟨P, hp, hd, hi⟩ := Dense.exists_dense_poles
  exact ⟨P, hp, hd, hi⟩

theorem PoleList.tuples {P : Set ℚ} (h : PoleList P) : DenseSets (Ratios.tuples P) :=
  Ratios.dense_tuples h.positive h.dense

/-- The extra field of coefficients on at most one nonzero puncture
is only adjoined in depth at least two. -/
def rationalBase (d n : ℕ) : FieldInC :=
  base (d-1) (n-1) ⊔ if 2 ≤ d then H else ⊥

abbrev RationalRow (D : RationalSets) (d n : ℕ) := D d × Composition d n
def rationalRow {D : RationalSets} {d n : ℕ} (i : RationalRow D d n) : ℂ :=
  rationalValue i.2 i.1

def RationalIndependence (D : RationalSets) : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2*d ≤ n →
    AlgebraicIndependent (rationalBase d n) (rationalRow (D := D) (d := d) (n := n))

theorem first_composition {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    Nonempty (Composition d n) := by
  cases d with
  | zero => omega
  | succ a =>
    refine ⟨⟨Fin.cons (n - a) (fun _ => 1), ?_, ?_⟩⟩
    · intro i
      cases i using Fin.cases <;> simp
      omega
    · simp [weight, Fin.sum_univ_succ]
      omega

theorem countable_F (r : ℕ) : Countable (F r) := by
  apply countable_overL
  refine (Set.countable_iUnion fun d => Set.countable_iUnion (countable_coeffs d)).mono ?_
  rintro _ ⟨d, n, _, h⟩
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨n, h⟩⟩

theorem countable_base (r j : ℕ) : Countable (base r j) := by
  have he : base r j ≤ F (max r j) :=
    sup_le (F_mono (le_max_left ..)) ((W_le_F j).trans (F_mono (le_max_right ..)))
  let := countable_F (max r j)
  exact (inclusion he).injective.countable

theorem countable_E (d n : ℕ) : Countable (E d n) := by
  let := countable_base (d-1) (n-1)
  exact countable_adjoin _ (countable_coeffs d n)

theorem rationalRow_mem {D : RationalSets} (h : DenseSets D) {d n : ℕ} (hd : 1 ≤ d)
    (i : RationalRow D d n) : rationalRow i ∈ E d n := by
  have hs := Generators.absolute_subset _ _ (rational_absolute (h d) hd i.2 i.1)
  rcases signed_coeff Radial.words hs with hx | hx
  · rw [rationalRow, hx]
    exact (E d n).zero_mem
  have hdiv := (E d n).div_mem (subset_adjoin _ _ hx) (pow_mem ((E d n).neg_mem (E d n).one_mem) d)
  rwa [mul_div_cancel_left₀ _ (by simp : (-1 : ℂ)^d ≠ 0)] at hdiv

theorem rank_above {D : RationalSets} (h : DenseSets D) (hi : RationalIndependence D)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2*d ≤ n) :
    Algebra.trdeg (base (d-1) (n-1)) (E d n) = ℵ₀ := by
  obtain ⟨s⟩ := first_composition hd (show d ≤ n by omega)
  let := (h d).infinite hd |>.to_subtype
  have hu := independent_of_le (B := base (d-1) (n-1)) le_sup_left (hi d n hd hn)
  have he := hu.comp (fun z : D d => (z, s)) (fun _ _ h => congrArg Prod.fst h)
  exact trdeg_eq_countable _ (countable_E d n) he (fun z => rationalRow_mem h hd (z, s))

def FixedRank : Prop := ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
  Algebra.trdeg (base (d-1) (n-1)) (E d n) = if n < 2*d then 0 else ℵ₀

theorem fixed_rank_of_rational {D : RationalSets} (h : DenseSets D) (hi : RationalIndependence D)
    (red : HalfWeightReduction) : FixedRank := by
  intro d n hd _
  split
  · exact rank_zero_below (below_threshold red hd) (by assumption)
  · exact rank_above h hi hd (by omega)

end PolylogDepth
