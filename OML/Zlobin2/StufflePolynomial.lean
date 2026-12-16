import OML.Zlobin2.StuffleAlgebra
import OML.Zlobin2.ShufflePolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Zlobin2.StuffleAlgebra

open Polynomial
open scoped Zlobin2.StuffleAlgebra

private abbrev b : Block := (0, false)

private def core : List Block → List Block
  | [] => []
  | a :: u => if a = b then core u else a :: u

private theorem core_admissible (u : List Block) : core u = [] ∨ AdmissibleBlocks (core u) := by
  induction u with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    by_cases h : a = b
    · simpa [core, h] using ih
    · simp [core, h, AdmissibleBlocks]

private def prepend (n : ℕ) (u : List Block) : List Block := List.replicate n b ++ u

private theorem prepend_succ (n : ℕ) (u : List Block) :
    prepend (n + 1) u = b :: prepend n u := rfl

private theorem leadingCopies_prepend (n : ℕ) (u : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) : leadingCopies b (prepend n u) = n := by
  induction n with
  | zero =>
    cases u with
    | nil => rfl
    | cons a u => simp_all [prepend, AdmissibleBlocks, leadingCopies]
  | succ n ih => simp [prepend_succ, leadingCopies, ih]

private theorem core_prepend (n : ℕ) (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    core (prepend n u) = u := by
  induction n with
  | zero =>
    cases u with
    | nil => rfl
    | cons a u => simp_all [prepend, AdmissibleBlocks, core]
  | succ n ih => simp [prepend_succ, core, ih]

private theorem prepend_core (u : List Block) : prepend (leadingCopies b u) (core u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases h : a = b
    · subst a
      simp [leadingCopies, core, prepend_succ, ih]
    · simp [leadingCopies, core, h, prepend]

private noncomputable def below (n : ℕ) : Submodule ℚ Space :=
  Submodule.span ℚ {p | ∃ u, leadingCopies b u < n ∧ p = word u}

private theorem below_coeff {n : ℕ} {p : Space} (hp : p ∈ below n)
    (u : List Block) (hu : n ≤ leadingCopies b u) : p u = 0 := by
  apply Submodule.span_le (p := LinearMap.ker (Finsupp.lapply u)) |>.mpr _ hp
  rintro _ ⟨v, hv, rfl⟩
  have hne : u ≠ v := by
    intro he
    exact (not_lt_of_ge hu) (he ▸ hv)
  exact Finsupp.single_eq_of_ne hne

private theorem wordList_below (n : ℕ) (us : List (List Block))
    (h : ∀ u ∈ us, leadingCopies b u < n) : wordList us ∈ below n := by
  unfold wordList
  apply list_sum_mem
  intro p hp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  exact Submodule.subset_span ⟨u, h u hu, rfl⟩

private theorem stuffle_singleton_leading (u : List Block) :
    ∃ rest, stuffle [b] u = List.replicate (leadingCopies b u + 1) (b :: u) ++ rest ∧
      ∀ t ∈ rest, leadingCopies b t ≤ leadingCopies b u :=
  singleton_products_leading b (some mergeBlock) (by
    rintro f hf a c
    have he : mergeBlock = f := by simpa using hf
    subst f
    intro he
    have hn := congrArg Prod.fst he
    change a.1 + c.1 + 1 = 0 at hn
    omega) u

private theorem singleton_mul_below {n : ℕ} {p : Space} (hp : p ∈ below n) :
    word [b] * p ∈ below (n + 1) := by
  apply Submodule.span_le (p := (below (n + 1)).comap (product (word [b]))) |>.mpr _ hp
  rintro _ ⟨u, hu, rfl⟩
  change product (word [b]) (word u) ∈ below (n + 1)
  obtain ⟨rest, he, hr⟩ := stuffle_singleton_leading u
  rw [product_word, he]
  apply wordList_below
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · have h := List.eq_of_mem_replicate ht
    subst t
    simp [leadingCopies]
    exact hu
  · exact (hr t ht).trans_lt (by omega)

private theorem singleton_mul_triangular (u : List Block) :
    ∃ r ∈ below (leadingCopies b u + 1), word [b] * word u =
      ((leadingCopies b u + 1 : ℕ) : ℚ) • word (b :: u) + r := by
  obtain ⟨rest, he, hr⟩ := stuffle_singleton_leading u
  refine ⟨wordList rest, wordList_below _ _ (fun t ht => Nat.lt_succ_of_le (hr t ht)), ?_⟩
  change product (word [b]) (word u) = _
  rw [product_word, he, wordList_append, Nat.cast_smul_eq_nsmul]
  simp only [wordList, List.map_replicate, List.sum_replicate]

/-- In the stuffle monomial, the term with the longest initial run of the
divergent block is the prepended word with coefficient `n!`. -/
private theorem monomial_triangular (n : ℕ) (u : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) :
    ∃ r ∈ below n, word [b] ^ n * word u = (n.factorial : ℚ) • word (prepend n u) + r := by
  induction n with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp [prepend]⟩
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨s, hs, hmul⟩ := singleton_mul_triangular (prepend n u)
    rw [leadingCopies_prepend n u hu] at hs hmul
    refine ⟨(n.factorial : ℚ) • s + word [b] * r,
      (below _).add_mem ((below _).smul_mem _ hs) (singleton_mul_below hr), ?_⟩
    rw [pow_succ', mul_assoc, h, mul_add, mul_smul_comm, hmul, ← prepend_succ, smul_add, smul_smul,
      Nat.factorial_succ]
    norm_num [mul_comm, add_assoc]

/-- Evaluate the polynomial at the singleton divergent block. -/
noncomputable def polynomialEval : admissibleAlgebra[X] →ₐ[ℚ] Space :=
  Polynomial.eval₂AlgHom admissibleAlgebra.val (word [b]) (fun _ => Commute.all _ _)

private noncomputable def admissibleWord (u : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) : admissibleAlgebra :=
  ⟨word u, word_mem_admissible u hu⟩

private noncomputable def polynomialWord (u : List Block) : admissibleAlgebra[X] :=
  Polynomial.monomial (leadingCopies b u) (admissibleWord (core u) (core_admissible u))

private noncomputable def normalLinear : Space →ₗ[ℚ] admissibleAlgebra[X] :=
  Finsupp.linearCombination ℚ polynomialWord

private theorem normalLinear_word (u : List Block) :
    normalLinear (word u) = polynomialWord u := by simp [normalLinear, word]

private theorem polynomialEval_monomial (n : ℕ) (x : admissibleAlgebra) :
    polynomialEval (Polynomial.monomial n x) = word [b] ^ n * x.val := by
  simp [polynomialEval, Polynomial.eval₂_monomial, mul_comm]

private theorem composition_bijective :
    Function.Bijective (polynomialEval.toLinearMap.comp normalLinear) := by
  let T := polynomialEval.toLinearMap.comp normalLinear
  let grade := leadingCopies b
  let d (u : List Block) : ℚ := (grade u).factorial
  have he (u : List Block) : ∃ r ∈ below (grade u), T (word u) = d u • word u + r := by
    change ∃ r ∈ _, polynomialEval (normalLinear (word u)) = _
    rw [normalLinear_word, polynomialWord, polynomialEval_monomial]
    obtain ⟨r, hr, hh⟩ := monomial_triangular (grade u) (core u) (core_admissible u)
    exact ⟨r, hr, by simpa only [admissibleWord, grade, prepend_core, d] using hh⟩
  apply triangular_finsupp_bijective grade d T
  · intro u
    obtain ⟨r, hr, h⟩ := he u
    change T (word u) u = _
    rw [h]
    simp [word, below_coeff hr u le_rfl]
  · intro u
    dsimp [d]
    exact_mod_cast Nat.factorial_ne_zero _
  · intro u v huv hv
    by_contra hn
    obtain ⟨r, hr, h⟩ := he u
    apply hv
    change T (word u) v = 0
    rw [h]
    have hr' := below_coeff hr v (Nat.le_of_not_gt hn)
    simp [word, Finsupp.single_eq_of_ne (Ne.symm huv), hr']

private theorem normalLinear_surj : Function.Surjective normalLinear := by
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  intro p hp
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (LinearMap.range normalLinear).add_mem hp hq
  | monomial n c =>
    let N := LinearMap.range normalLinear
    let P (x : Space) (hx : x ∈ admissible) : Prop :=
      Polynomial.monomial n (⟨x, hx⟩ : admissibleAlgebra) ∈ N
    have hc : c.val ∈ admissible := c.property
    have h : P c.val hc := by
      refine Submodule.span_induction (p := P) ?_ ?_ ?_ ?_ hc
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := hx
        refine ⟨word (prepend n u), ?_⟩
        rw [normalLinear_word, polynomialWord, leadingCopies_prepend n u hu]
        congr 1
        apply Subtype.ext
        exact congrArg word (core_prepend n u hu)
      · change Polynomial.monomial n 0 ∈ N
        simp
      · intro x y hx hy hx' hy'
        change Polynomial.monomial n ((⟨x, hx⟩ : admissibleAlgebra) + ⟨y, hy⟩) ∈ N
        rw [map_add]
        exact N.add_mem hx' hy'
      · intro a x hx hi
        change Polynomial.monomial n (a • (⟨x, hx⟩ : admissibleAlgebra)) ∈ N
        rw [← Polynomial.smul_monomial]
        exact N.smul_mem a hi
    exact h

/-- The stuffle algebra is polynomial over its admissible subalgebra in the
singleton positive block of exponent one. -/
noncomputable def polynomialEquiv : admissibleAlgebra[X] ≃ₐ[ℚ] Space :=
  AlgEquiv.ofBijective polynomialEval (by
    obtain ⟨hinj, hsurj⟩ := composition_bijective
    refine ⟨?_, ?_⟩
    · intro p q hpq
      obtain ⟨u, rfl⟩ := normalLinear_surj p
      obtain ⟨v, rfl⟩ := normalLinear_surj q
      exact congrArg normalLinear (hinj hpq)
    · intro w
      obtain ⟨v, hv⟩ := hsurj w
      exact ⟨normalLinear v, hv⟩)

theorem polynomialEquiv_C (x : admissibleAlgebra) : polynomialEquiv (C x) = x.val := by
  simp [polynomialEquiv, polynomialEval]

theorem polynomialEquiv_X : polynomialEquiv X = word [(0, false)] := by
  simp [polynomialEquiv, polynomialEval]

noncomputable def admissibleRetraction : Space →ₐ[ℚ] admissibleAlgebra :=
  (Polynomial.eval₂AlgHom (AlgHom.id ℚ admissibleAlgebra) 0 (fun _ => Commute.zero_right _)).comp
    polynomialEquiv.symm.toAlgHom

theorem admissibleRetraction_leftInverse :
    Function.LeftInverse admissibleRetraction admissibleAlgebra.val := by
  intro x
  change (polynomialEquiv.symm x.val).eval₂ (AlgHom.id ℚ admissibleAlgebra) 0 = x
  simp [← polynomialEquiv_C x]

theorem admissible_ideal_contraction (J : Ideal admissibleAlgebra) :
    (J.map admissibleAlgebra.val).comap admissibleAlgebra.val = J := by
  apply le_antisymm _ (Ideal.le_comap_map)
  intro x hx
  change admissibleAlgebra.val x ∈ J.map admissibleAlgebra.val at hx
  have h := Ideal.mem_map_of_mem admissibleRetraction hx
  have hcomp : admissibleRetraction.comp admissibleAlgebra.val = AlgHom.id ℚ admissibleAlgebra :=
    AlgHom.ext admissibleRetraction_leftInverse
  rw [Ideal.map_mapₐ, hcomp] at h
  change admissibleRetraction (admissibleAlgebra.val x) ∈ J.map (RingHom.id _) at h
  rwa [Ideal.map_id, admissibleRetraction_leftInverse x] at h

end Zlobin2.StuffleAlgebra
