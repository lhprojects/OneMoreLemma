import OML.Zlobin2.BoundaryInsertion
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic

namespace Zlobin2

open scoped ShuffleAlgebra

/-- The subspace spanned by the words below a boundary score. -/
noncomputable def boundaryBelow (n : ℕ) : Submodule ℚ WordSpace :=
  Submodule.span ℚ {p | ∃ w, boundaryScore w < n ∧ p = basis w}

theorem boundaryBelow_coeff {n : ℕ} {p : WordSpace} (hp : p ∈ boundaryBelow n)
    (w : Word) (hw : n ≤ boundaryScore w) : p w = 0 := by
  apply Submodule.span_le (p := LinearMap.ker (Finsupp.lapply w)) |>.mpr _ hp
  rintro _ ⟨v, hv, rfl⟩
  have he : w ≠ v := by
    intro he
    exact (not_lt_of_ge hw) (he ▸ hv)
  change Finsupp.single v (1 : ℚ) w = 0
  exact Finsupp.single_eq_of_ne he

theorem wordSum_boundaryBelow (n : ℕ) (ws : List Word)
    (h : ∀ w ∈ ws, boundaryScore w < n) : wordSum ws ∈ boundaryBelow n := by
  induction ws with
  | nil => simp [wordSum]
  | cons a ws ih =>
    change basis a + wordSum ws ∈ boundaryBelow n
    exact (boundaryBelow n).add_mem (Submodule.subset_span ⟨a, h a (by simp), rfl⟩)
      (ih fun w hw => h w (by simp [hw]))

theorem singleton_mul_boundaryBelow (a : Letter) {n : ℕ} {p : WordSpace}
    (h : p ∈ boundaryBelow n) : basis [a] * p ∈ boundaryBelow (n + 1) := by
  apply Submodule.span_le (p := (boundaryBelow (n + 1)).comap (shuffleProduct (basis [a])))
    |>.mpr _ h
  rintro _ ⟨w, hw, rfl⟩
  change shuffleProduct (basis [a]) (basis w) ∈ boundaryBelow (n + 1)
  rw [shuffleProduct_basis]
  exact wordSum_boundaryBelow _ _ fun t ht => (boundaryScore_singleton _ _ _ ht).trans_lt (by omega)

private theorem wordSum_replicate (n : ℕ) (u : Word) :
    wordSum (List.replicate n u) = (n : ℚ) • basis u := by
  simp [wordSum, List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]

private theorem wordSum_append (ws vs : List Word) :
    wordSum (ws ++ vs) = wordSum ws + wordSum vs := by simp [wordSum]

private theorem positive_mul_triangular (w : Word) :
    ∃ r ∈ boundaryBelow (boundaryScore w + 1),
      basis [positiveLetter] * basis w =
        ((leadingCopies positiveLetter w + 1 : ℕ) : ℚ) • basis (positiveLetter :: w) + r := by
  obtain ⟨rest, he, hrest⟩ := shuffle_positive_boundary w
  refine ⟨wordSum rest, wordSum_boundaryBelow _ _ (by intro t ht; have := hrest t ht; omega), ?_⟩
  change shuffleProduct (basis [positiveLetter]) (basis w) = _
  rw [shuffleProduct_basis, he]
  rw [wordSum_append, wordSum_replicate]

private theorem zero_mul_triangular (w : Word) :
    ∃ r ∈ boundaryBelow (boundaryScore w + 1),
      basis [Letter.zero] * basis w =
        ((leadingCopies Letter.zero w.reverse + 1 : ℕ) : ℚ) • basis (w ++ [Letter.zero]) + r := by
  obtain ⟨rest, he, hrest⟩ := shuffle_zero_boundary w
  refine ⟨wordSum rest, wordSum_boundaryBelow _ _ (by intro t ht; have := hrest t ht; omega), ?_⟩
  change shuffleProduct (basis [Letter.zero]) (basis w) = _
  have hp : wordSum (shuffle [Letter.zero] w) =
      wordSum (List.replicate (leadingCopies Letter.zero w.reverse + 1) (w ++ [Letter.zero]) ++ rest) :=
    (he.map basis).sum_eq
  rw [shuffleProduct_basis, hp, wordSum_append, wordSum_replicate]

private theorem leadingCopies_replicate_append [DecidableEq α] (a : α) (n : ℕ) (w : List α) :
    leadingCopies a (List.replicate n a ++ w) = n + leadingCopies a w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, leadingCopies, ih, Nat.add_right_comm]

theorem leadingCopies_join (a : ℕ) (u : Word) (b : ℕ) (hu : u = [] ∨ AdmissibleWord u) :
    leadingCopies positiveLetter (joinBoundary a u b) = a ∧
      leadingCopies Letter.zero (joinBoundary a u b).reverse = b := by
  have hs := boundaryScore_join a u b hu
  have ha : a ≤ leadingCopies positiveLetter (joinBoundary a u b) := by
    simp [joinBoundary, List.append_assoc, leadingCopies_replicate_append]
  have hb : b ≤ leadingCopies Letter.zero (joinBoundary a u b).reverse := by
    simp [joinBoundary, List.reverse_append, List.reverse_replicate, List.append_assoc,
      leadingCopies_replicate_append]
  unfold boundaryScore at hs
  omega

/-- The shuffle monomial obtained by multiplying the admissible middle by powers of
the two boundary singletons. -/
noncomputable def boundaryMonomial (a : ℕ) (u : Word) (b : ℕ) : WordSpace :=
  basis [positiveLetter] ^ a * basis u * basis [Letter.zero] ^ b

theorem boundaryMonomial_triangular (a : ℕ) (u : Word) (b : ℕ)
    (hu : u = [] ∨ AdmissibleWord u) :
    ∃ r ∈ boundaryBelow (a + b),
      boundaryMonomial a u b = (↑(a.factorial * b.factorial) : ℚ) • basis (joinBoundary a u b) + r := by
  induction b with
  | zero =>
    induction a with
    | zero =>
      exact ⟨0, Submodule.zero_mem _, by simp [boundaryMonomial, joinBoundary]⟩
    | succ a ih =>
      obtain ⟨r, hr, he⟩ := ih
      obtain ⟨s, hs, hmul⟩ := positive_mul_triangular (joinBoundary a u 0)
      rw [boundaryScore_join a u 0 hu] at hs
      rw [(leadingCopies_join a u 0 hu).1] at hmul
      refine ⟨(↑a.factorial : ℚ) • s + basis [positiveLetter] * r, ?_, ?_⟩
      · exact (boundaryBelow _).add_mem ((boundaryBelow _).smul_mem _ hs)
          (by simpa only [Nat.succ_add, Nat.add_zero] using singleton_mul_boundaryBelow _ hr)
      · have hstep : boundaryMonomial (a + 1) u 0 =
            basis [positiveLetter] * boundaryMonomial a u 0 := by
          simp [boundaryMonomial, pow_succ', mul_assoc]
        have hj : positiveLetter :: joinBoundary a u 0 = joinBoundary (a + 1) u 0 := by
          simp [joinBoundary, List.replicate_succ]
        rw [hstep, he, mul_add, mul_smul_comm, hmul, hj, smul_add, smul_smul, Nat.factorial_succ]
        norm_num [mul_comm, add_assoc]
  | succ b ih =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨s, hs, hmul⟩ := zero_mul_triangular (joinBoundary a u b)
    rw [boundaryScore_join a u b hu] at hs
    rw [(leadingCopies_join a u b hu).2] at hmul
    refine ⟨(↑(a.factorial * b.factorial) : ℚ) • s + basis [Letter.zero] * r, ?_, ?_⟩
    · exact (boundaryBelow _).add_mem ((boundaryBelow _).smul_mem _ hs)
        (singleton_mul_boundaryBelow _ hr)
    · have hstep : boundaryMonomial a u (b + 1) =
          basis [Letter.zero] * boundaryMonomial a u b := by
        simp [boundaryMonomial, pow_succ, mul_assoc, mul_left_comm, mul_comm]
      have hj : joinBoundary a u b ++ [Letter.zero] = joinBoundary a u (b + 1) := by
        simp [joinBoundary, List.replicate_add, List.append_assoc]
      have hc : (↑(a.factorial * b.factorial) : ℚ) * (↑(b + 1) : ℚ) =
          ↑(a.factorial * (b + 1).factorial) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hstep, he, mul_add, mul_smul_comm, hmul, hj, smul_add, smul_smul, hc]
      abel

namespace ShuffleAlgebra

/-- Two polynomial variables over the admissible shuffle algebra. -/
abbrev BoundaryPolynomial := MvPolynomial (Fin 2) admissibleAlgebra

private def boundaryVariable : Fin 2 → Letter :=
  fun i => if i = 0 then positiveLetter else Letter.zero

/-- The polynomial map inserts the two boundary singletons and includes the
admissible coefficient algebra. -/
noncomputable def boundaryEval : BoundaryPolynomial →ₐ[ℚ] WordSpace where
  __ := MvPolynomial.eval₂Hom admissibleAlgebra.val.toRingHom (fun i => basis [boundaryVariable i])
  commutes' := RingHom.map_rat_algebraMap _

private noncomputable def admissibleBasis (u : Word) (hu : u = [] ∨ AdmissibleWord u) :
    admissibleAlgebra :=
  ⟨basis u, Submodule.subset_span ⟨u, hu, rfl⟩⟩

private noncomputable def polynomialWord (w : Word) : BoundaryPolynomial :=
  let runs := boundaryEquiv.symm w
  MvPolynomial.X 0 ^ runs.1 * MvPolynomial.C (admissibleBasis runs.2.1.val runs.2.1.property) *
    MvPolynomial.X 1 ^ runs.2.2

private theorem polynomialWord_of_join (a : ℕ) (u : Word) (b : ℕ) (hu : u = [] ∨ AdmissibleWord u) :
    polynomialWord (joinBoundary a u b) =
      MvPolynomial.X 0 ^ a * MvPolynomial.C (admissibleBasis u hu) * MvPolynomial.X 1 ^ b := by
  have h : boundaryEquiv.symm (joinBoundary a u b) = (a, ⟨u, hu⟩, b) :=
    boundaryEquiv.symm_apply_apply (a, ⟨u, hu⟩, b)
  simp [polynomialWord, h]

private theorem boundaryEval_C (x : admissibleAlgebra) :
    boundaryEval (MvPolynomial.C x) = x.val :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem boundaryEval_X (i : Fin 2) :
    boundaryEval (MvPolynomial.X i) = basis [boundaryVariable i] :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem boundaryEval_polynomialWord (w : Word) :
    boundaryEval (polynomialWord w) = boundaryMonomial (boundaryRuns w).1 (boundaryRuns w).2.1
      (boundaryRuns w).2.2 := by
  simp [polynomialWord, boundaryMonomial, boundaryEval_C, boundaryEval_X, boundaryVariable,
    admissibleBasis, boundaryEquiv]

private noncomputable def normalLinear : WordSpace →ₗ[ℚ] BoundaryPolynomial :=
  Finsupp.linearCombination ℚ polynomialWord

private theorem normalLinear_basis (w : Word) : normalLinear (basis w) = polynomialWord w := by
  simp [normalLinear, basis]

private theorem boundaryComposition_bijective :
    Function.Bijective (boundaryEval.toLinearMap.comp normalLinear) := by
  let T := boundaryEval.toLinearMap.comp normalLinear
  let d (w : Word) : ℚ := ↑((boundaryRuns w).1.factorial * (boundaryRuns w).2.2.factorial)
  have he (w : Word) : ∃ r ∈ boundaryBelow (boundaryScore w), T (basis w) = d w • basis w + r := by
    change ∃ r ∈ _, boundaryEval (normalLinear (basis w)) = _
    rw [normalLinear_basis, boundaryEval_polynomialWord, boundaryScore_runs]
    obtain ⟨r, hr, h⟩ := boundaryMonomial_triangular (boundaryRuns w).1 (boundaryRuns w).2.1
      (boundaryRuns w).2.2 (boundaryRuns_middle w)
    exact ⟨r, hr, by simpa [d, boundaryRuns_join] using h⟩
  apply triangular_finsupp_bijective boundaryScore d T
  · intro w
    obtain ⟨r, hr, hh⟩ := he w
    change T (basis w) w = _
    rw [hh]
    simp [boundaryBelow_coeff hr w le_rfl, basis]
  · intro w
    dsimp [d]
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  · intro u v huv hv
    by_contra hn
    obtain ⟨r, hr, hh⟩ := he u
    apply hv
    change T (basis u) v = 0
    rw [hh]
    have hr' := boundaryBelow_coeff hr v (Nat.le_of_not_gt hn)
    simp [basis, Finsupp.single_eq_of_ne (Ne.symm huv), hr']

private theorem monomial_two (s : Fin 2 →₀ ℕ) (x : admissibleAlgebra) :
    MvPolynomial.monomial s x =
      MvPolynomial.X 0 ^ s 0 * MvPolynomial.C x * MvPolynomial.X 1 ^ s 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  ac_rfl

private theorem normalLinear_surj : Function.Surjective normalLinear := by
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact (LinearMap.range normalLinear).add_mem hp hq
  | monomial s c =>
    let N := LinearMap.range normalLinear
    let P (x : WordSpace) (hx : x ∈ admissibleSpace) : Prop :=
      MvPolynomial.monomial s (⟨x, hx⟩ : admissibleAlgebra) ∈ N
    have hc : c.val ∈ admissibleSpace := c.property
    have h : P c.val hc := by
      refine Submodule.span_induction (p := P) ?_ ?_ ?_ ?_ hc
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := hx
        have hmon := polynomialWord_of_join (s 0) u (s 1) hu
        have hr : polynomialWord (joinBoundary (s 0) u (s 1)) ∈ N :=
          ⟨basis _, normalLinear_basis _⟩
        rw [hmon, ← monomial_two] at hr
        exact hr
      · change MvPolynomial.monomial s 0 ∈ N
        simp
      · intro x y hx hy hx' hy'
        change MvPolynomial.monomial s
          ((⟨x, hx⟩ : admissibleAlgebra) + ⟨y, hy⟩) ∈ N
        rw [map_add]
        exact N.add_mem hx' hy'
      · intro a x hx hi
        change MvPolynomial.monomial s (a • (⟨x, hx⟩ : admissibleAlgebra)) ∈ N
        rw [← MvPolynomial.smul_monomial]
        exact N.smul_mem a hi

    exact h

/-- The full shuffle algebra is the polynomial algebra over its admissible
subalgebra in the positive and zero boundary letters. -/
noncomputable def boundaryPolynomialEquiv : BoundaryPolynomial ≃ₐ[ℚ] WordSpace :=
  AlgEquiv.ofBijective boundaryEval (by
    obtain ⟨hinj, hsurj⟩ := boundaryComposition_bijective
    refine ⟨?_, ?_⟩
    · intro p q hpq
      obtain ⟨u, rfl⟩ := normalLinear_surj p
      obtain ⟨v, rfl⟩ := normalLinear_surj q
      exact congrArg normalLinear (hinj hpq)
    · intro w
      obtain ⟨v, hv⟩ := hsurj w
      exact ⟨normalLinear v, hv⟩)

/-- A shuffle character is determined by the admissible algebra and the two
boundary letters. -/
theorem boundaryAlgHom_ext {R : Type*} [CommSemiring R] [Algebra ℚ R]
    {f g : WordSpace →ₐ[ℚ] R}
    (hC : ∀ x : admissibleAlgebra, f x.val = g x.val)
    (hp : f (basis [positiveLetter]) = g (basis [positiveLetter]))
    (hz : f (basis [.zero]) = g (basis [.zero])) : f = g := by
  have he (p : BoundaryPolynomial) : f (boundaryPolynomialEquiv p) = g (boundaryPolynomialEquiv p) := by
    induction p using MvPolynomial.induction_on with
    | C x => exact (boundaryEval_C x) ▸ hC x
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hi =>
      have hX : f (boundaryPolynomialEquiv (MvPolynomial.X i)) =
          g (boundaryPolynomialEquiv (MvPolynomial.X i)) := by
        change f (boundaryEval (MvPolynomial.X i)) = g (boundaryEval (MvPolynomial.X i))
        rw [boundaryEval_X]
        by_cases h : i = 0 <;> simp [boundaryVariable, h, hp, hz]
      simp [hi, hX]
  ext p
  simpa only [AlgEquiv.apply_symm_apply] using he (boundaryPolynomialEquiv.symm p)

/-- The constant term in the two polynomial variables is a shuffle-algebra retraction. -/
noncomputable def admissibleRetraction : WordSpace →ₐ[ℚ] admissibleAlgebra :=
  (MvPolynomial.aeval (fun _ : Fin 2 => (0 : admissibleAlgebra))).restrictScalars ℚ |>.comp
    boundaryPolynomialEquiv.symm.toAlgHom

theorem admissibleRetraction_leftInverse :
    Function.LeftInverse admissibleRetraction admissibleAlgebra.val := by
  intro x
  have hC : boundaryPolynomialEquiv (MvPolynomial.C x) = admissibleAlgebra.val x :=
    boundaryEval_C x
  change MvPolynomial.aeval (fun _ : Fin 2 => (0 : admissibleAlgebra))
    (boundaryPolynomialEquiv.symm (admissibleAlgebra.val x)) = x
  simp [← hC]

theorem fullIdeal_contraction :
    fullIdeal.comap admissibleAlgebra.val = admissibleIdeal :=
  fullIdeal_contraction_of_retraction admissibleRetraction admissibleRetraction_leftInverse

end ShuffleAlgebra

end Zlobin2
