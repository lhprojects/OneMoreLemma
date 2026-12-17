module

public import OML.PolylogDepth.SpecializationResidues

/-!
# Specialization of the finite difference

The two families in [equation `poles`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex)
have independent values at one. At zero every nonempty selection has
a unique largest pole. After rescaling, just that position survives.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Polynomial Finset
variable {K U V : Type*} [Field K] {n : ℕ}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- The properties of Hodge correlators used here, from
[Rudenko, (2.12) and Example 2.5](https://arxiv.org/pdf/2012.05599v2#page=18).
The repeated-entry identity is used only in weights at least two. -/
structure CorrelatorLaws (cor : (Slot n → K) → V) : Prop where
  cyclic (c : Slot n → K) (j : Slot n) : cor (fun i => c (i+j)) = cor c
  repeated (a b : K) : cor (fun i => if i = 0 then a else b) = 0

omit [Field K] [Module ℚ V] in
theorem CorrelatorLaws.constant {cor : (Slot n → K) → V}
    (h : CorrelatorLaws cor) (a : K) : cor (fun _ => a) = 0 := by
  simpa only [ite_self] using h.repeated a a

omit [Module ℚ V] in
theorem CorrelatorLaws.single {cor : (Slot n → K) → V}
    (h : CorrelatorLaws cor) (j : Slot n) (a : K) :
    cor (fun i => if i = j then a else 0) = 0 := by
  rw [← h.cyclic _ j]
  simpa only [add_eq_right] using h.repeated a 0

/-- All repeated labels must be the identically zero function. -/
def DistinctOffZero (f : Slot n → RatFunc K) : Prop :=
  ∀ i j, f i = f j → f i ≠ 0 → i = j

/-- The rational Hodge specialization rule of Lemma `spec`, in the form of
[CMRR, (39)–(40)](https://arxiv.org/pdf/2411.15071v2#page=23)
for tuples whose only possible repetition is the zero function,
when rescaling already gives at least two distinct residues. -/
def Specializes (family : (Slot n → RatFunc K) → U) (cor : (Slot n → K) → V)
    (sp : U →ₗ[ℚ] V) : Prop :=
  ∀ (f : Slot n → RatFunc K) (d : ℤ) (r : Slot n → K),
    DistinctOffZero f → (∀ i, Residue (RatFunc.X^d * f i) 0 (r i)) →
    (∃ i j, r i ≠ r j) → sp (family f) = cor r

/-- Offset at one, with a possible extra vertex whose offset is zero. -/
def offsets (c : Slot n → K) (v : Vertex n) : K :=
  if h : v.val < n+1 then c ⟨v.val, h⟩ else 0

def regular (c : Slot n → K) (p : Vertex n × Bool → ℚ) (v : Vertex n) : RatFunc K :=
  if h : v.val < n+1 then
    RatFunc.C (c ⟨v.val, h⟩) + RatFunc.C (p (v, false) : K) * RatFunc.X
  else RatFunc.C (p (v, false) : K)

def pole (p : Vertex n × Bool → ℚ) (v : Vertex n) : RatFunc K :=
  RatFunc.C (p (v, true) : K) / RatFunc.X^(v.val+1)

private theorem affine_residue (x y a : K) :
    Residue (RatFunc.C x + RatFunc.C y * RatFunc.X) a (x+y*a) := by
  have h := Residue.of_polynomial (C x + C y * X) a
  rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    eval_add, eval_C, eval_mul, eval_C, eval_X] at h
  exact h

theorem choices_at_one (c : Slot n → K) (p : Vertex n × Bool → ℚ) (s : Selection n)
    (v : Vertex n) :
    Residue (select (regular c p) (pole p) s v) 1 (atOne (offsets c) p s v) := by
  unfold select atOne
  simp only [select]
  by_cases hv : marked s v = true
  · rw [ite_eq_left hv, ite_eq_left hv]
    refine ⟨C (p (v, true) : K), X^(v.val+1), by simp, ?_, by simp⟩
    rw [pole, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      div_mul_cancel₀ _ (pow_ne_zero _ RatFunc.X_ne_zero)]
  · rw [ite_eq_right hv, ite_eq_right hv]
    by_cases h : v.val < n+1
    · simp only [regular, offsets, dite_eq_left h]
      simpa only [mul_one] using affine_residue (c ⟨v.val, h⟩) (p (v, false) : K) 1
    · simp only [regular, offsets, dite_eq_right h, zero_add]
      exact Residue.constant _ _

private theorem regular_leading (c : Slot n → K) (p : Vertex n × Bool → ℚ) (i : Slot n) :
    Residue (RatFunc.X^(0 : ℤ) * regular c p (first i)) 0 (c i) := by
  rw [regular, dite_eq_left (show (first i).val < n+1 from i.isLt), zpow_zero, one_mul]
  simpa only [mul_zero, add_zero] using! affine_residue (c i) (p (first i, false) : K) 0

private theorem pole_leading (p : Vertex n × Bool → ℚ) (i : Slot n) :
    Residue (RatFunc.X^((i.val+1 : ℕ) : ℤ) * pole p (first i)) 0 (p (first i, true) : K) := by
  rw [pole, zpow_natCast, show (first i).val = i.val from rfl,
    mul_div_cancel₀ _ (pow_ne_zero _ RatFunc.X_ne_zero)]
  exact Residue.constant _ _

/-- The last marked position is the only one with maximal pole order. -/
theorem largest_pole (c : Slot n → K) (p : Vertex n × Bool → ℚ)
    (s : Selection n) (hs : s.Nonempty) (i : Slot n) :
    let j := s.max' hs
    Residue (RatFunc.X^((j.val+1 : ℕ) : ℤ) * select (regular c p) (pole p) s (first i))
      0 (if i = j then (p (first j, true) : K) else 0) := by
  intro j
  rw [select_first]
  by_cases he : i = j
  · subst i
    simp only [j, ite_eq_left (s.max'_mem hs), ite_true]
    exact pole_leading p _
  · rw [ite_eq_right he]
    by_cases hi : i ∈ s
    · have hlt : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne (s.le_max' i hi) he)
      rw [ite_eq_left hi]
      exact (pole_leading p i).higher (by omega)
    · rw [ite_eq_right hi]
      exact (regular_leading c p i).higher (by omega)

variable [CharZero K] {family : (Slot n → RatFunc K) → U} {cor : (Slot n → K) → V}
  {sp : U →ₗ[ℚ] V}

/-- Enlarge the open conditions at one by all pairwise differences.
Uniqueness of regular values then separates every pair of functions. -/
theorem generic_distinct (c : Slot n → K) (P : MvPolynomial (Vertex n) K)
    (hP : P ≠ 0) : ∃ p : Vertex n × Bool → ℚ, (∀ u, p u ≠ 0) ∧
      ∀ s : Selection n, MvPolynomial.eval₂ RatFunc.C (select (regular c p) (pole p) s) P ≠ 0 ∧
        Function.Injective (select (regular c p) (pole p) s) := by
  let D : MvPolynomial (Vertex n) K :=
    ∏ i : Vertex n, ∏ j ∈ univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne (mem_erase.mp hj).1.symm)
  obtain ⟨p, hp, hall⟩ := generic_parameters (offsets c) (P * D) (mul_ne_zero hP hD)
  refine ⟨p, hp, fun s => ?_⟩
  have he := hall s
  rw [map_mul, mul_ne_zero_iff] at he
  refine ⟨generic_family (choices_at_one c p s) P he.1, ?_⟩
  intro i j hij
  by_contra hne
  have hd := he.2
  simp only [D, map_prod, map_sub, MvPolynomial.eval_X] at hd
  have hdiff := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hd i (mem_univ _)) j
    (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)
  exact sub_ne_zero.mp hdiff ((choices_at_one c p s i).unique (hij.symm ▸ choices_at_one c p s j))

/-- Every nonempty selection specializes to zero in the quotient by products. -/
theorem selected_zero (hn : 2 ≤ n) (hc : CorrelatorLaws cor)
    (hsp : Specializes family cor sp) (c : Slot n → K)
    (p : Vertex n × Bool → ℚ) (hp : ∀ u, p u ≠ 0)
    (s : Selection n) (hs : s.Nonempty)
    (hinj : Function.Injective (select (regular c p) (pole p) s)) :
    sp (family (select (regular c p) (pole p) s ∘ first)) = 0 := by
  let j := s.max' hs
  let a := (p (first j, true) : K)
  have ha : a ≠ 0 := Rat.cast_ne_zero.mpr (hp _)
  have ho : ∃ i : Slot n, i ≠ j := by
    by_cases h : j = 0
    · exact ⟨Fin.last n, by rw [h]; simp; omega⟩
    · exact ⟨0, Ne.symm h⟩
  obtain ⟨i, hi⟩ := ho
  exact (hsp _ ((j.val+1 : ℕ) : ℤ) (fun u => if u = j then a else 0)
    (fun _ _ h _ => first_injective (hinj h)) (largest_pole c p s hs)
    ⟨j, i, by simp only [ite_true, ite_eq_right hi, ha, ne_eq, not_false_eq_true]⟩).trans
    (hc.single j a)

/-- After the finite difference and specialization, only the original
tuple remains, up to the nonzero sign of the initial segment. -/
theorem finite_difference_specializes (hn : 2 ≤ n) (hc : CorrelatorLaws cor)
    (hsp : Specializes family cor sp) (c : Slot n → K) (hne : ∃ i j, c i ≠ c j)
    (p : Vertex n × Bool → ℚ) (hp : ∀ u, p u ≠ 0)
    (hinj : ∀ s, Function.Injective (select (regular c p) (pole p) s)) :
    sp (∑ s : Selection n, (-1 : ℚ)^s.card • QLi family (select (regular c p) (pole p) s)) =
      sign (first (n := n)) • cor c := by
  rw [finite_difference, map_smul, map_sum, sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [card_empty, pow_zero, one_smul]
    congr 1
    apply hsp _ 0 c (fun _ _ h _ => first_injective (hinj ∅ h)) _ hne
    intro i
    simpa only [Function.comp_apply, select_first, notMem_empty, ite_false] using
      regular_leading c p i
  · intro s _ hs
    rw [map_smul, selected_zero hn hc hsp c p hp s (nonempty_iff_ne_empty.mpr hs) (hinj s),
      smul_zero]

end PolylogDepth.Specialization
