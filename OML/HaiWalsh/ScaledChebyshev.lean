import OML.HaiWalsh.NearSquarePell
import OML.HaiWalsh.Separable
import OML.HaiWalsh.Indices

/-! Chebyshev rescaling for the shifted coefficient polynomials. -/

open Polynomial Polynomial.Chebyshev
open scoped Polynomial

namespace HaiWalsh

private theorem S_add_four (R : Type*) [CommRing R] (n : ℤ) :
    S R (n + 4) = (X ^ 2 - 2) * S R (n + 2) - S R n := by
  rw [show n + 4 = (n + 2) + 2 by ring, S_add_two,
    show n + 2 + 1 = (n + 1) + 2 by ring, S_add_two,
    show n + 1 + 1 = n + 2 by ring]
  linear_combination S_add_two R n

/-- The odd subsequence of `S` uses the quadratic trace of the squared unit. -/
theorem S_odd_eq_X_mul_comp (R : Type*) [CommRing R] (j : ℕ) :
    S R (2 * (j : ℤ) + 1) = X * (S R (j : ℤ)).comp (X ^ 2 - 2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [S_zero, S_one]
  | one =>
    rw [show 2 * ((1 : ℕ) : ℤ) + 1 = 1 + 2 by norm_num, S_add_two]
    simp only [Int.reduceAdd, S_two, S_one, Nat.cast_one, X_comp]
    ring
  | more j hj hj' =>
    push_cast
    rw [show 2 * ((j : ℤ) + 2) + 1 = (2 * (j : ℤ) + 1) + 4 by ring,
      S_add_four, show 2 * (j : ℤ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      hj', hj]
    push_cast
    rw [S_add_two,
      sub_comp, mul_comp, X_comp]
    ring

/-- A nonconstant affine change of variable preserves separability. -/
theorem separable_comp_affine {K : Type*} [Field K] {p : K[X]} (hp : p.Separable)
    {a : K} (ha : a ≠ 0) (b : K) :
    (p.comp (C a * X + C b)).Separable := by
  let L : K[X] := C a * X + C b
  change (p.comp L).Separable
  rw [separable_def, derivative_comp, show L.derivative = C a by simp [L, derivative_mul]]
  rw [separable_def] at hp
  obtain ⟨f, g, h⟩ := hp
  have he := congrArg (compRingHom L) h
  simp only [map_add, map_mul, map_one] at he
  change f.comp L * p.comp L + g.comp L * p.derivative.comp L = 1 at he
  refine ⟨f.comp L, g.comp L * C a⁻¹, ?_⟩
  have hi : C a⁻¹ * C a = (1 : K[X]) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ha, C_1]
  calc
    _ = f.comp L * p.comp L + g.comp L * p.derivative.comp L * (C a⁻¹ * C a) := by ring
    _ = 1 := by rw [hi, mul_one, he]

/-- The unit-offset minus case records the precise degree and the shift
when one copy of the root at zero is removed. -/
theorem integer_shifted_U_squarefree_core_exact (d : ℕ) (hd : 2 ≤ d) (s : ℤ) :
    ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧
      ((U ℤ (d : ℤ) - C s = p ∧ p.natDegree = d) ∨
        (U ℤ (d : ℤ) - C s = X * p ∧ p.natDegree + 1 = d ∧
          Even d ∧ s = ((d : ℤ) / 2).negOnePow)) := by
  have hdg : (U ℤ (d : ℤ) - C s).natDegree = d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_U_natCast]
    rw [natDegree_C, natDegree_U_natCast]
    omega
  obtain ⟨p, hp, _, hfac | ⟨hfac, _, hs⟩⟩ := integer_shifted_U_squarefree_core d hd s
  · exact ⟨p, hp, Or.inl ⟨hfac, hfac ▸ hdg⟩⟩
  · have hne : p ≠ 0 := by
      intro hz
      rw [hfac, hz, mul_zero, natDegree_zero] at hdg
      omega
    have hdeg : p.natDegree + 1 = d := by rwa [hfac, natDegree_X_mul hne] at hdg
    have hval : (U ℤ (d : ℤ)).eval 0 = s := by
      have h := congrArg (eval 0) hfac
      simpa only [eval_sub, eval_C, eval_mul, eval_X, zero_mul, sub_eq_zero] using h
    have he : Even (d : ℤ) := by
      rcases Int.even_or_odd (d : ℤ) with h | h
      · exact h
      · rw [U_eval_zero_of_odd ℤ h] at hval
        omega
    exact ⟨p, hp, Or.inr ⟨hfac, hdeg, by exact_mod_cast he,
      hval.symm.trans (U_eval_zero_of_even ℤ he)⟩⟩

/-- For the negative unit offset, the shift listed in the manuscript is
indeed a multiple-root value. -/
theorem shifted_U_not_separable_of_even {d : ℕ} (he : Even d) :
    ¬ (U ℚ (d : ℤ) - C (((d : ℤ) / 2).negOnePow : ℚ)).Separable := by
  let f := U ℚ (d : ℤ)
  let c : ℚ := ((d : ℤ) / 2).negOnePow
  have heZ : Even (d : ℤ) := by exact_mod_cast he
  have hcomp : f.comp (-X) = f := by
    apply Polynomial.funext
    intro x
    simp [f, eval_comp, U_eval_neg, Int.negOnePow_even _ heZ]
  have hder := congrArg (fun p : ℚ[X] => p.derivative.eval 0) hcomp
  rw [derivative_comp] at hder
  simp at hder
  intro hsep
  have h0 : (f - C c).eval 0 = 0 := by
    simp only [f, c, eval_sub, eval_C, U_eval_zero_of_even ℚ heZ, sub_self]
  have h1 : (f - C c).derivative.eval 0 = 0 := by
    simp only [derivative_sub, derivative_C, sub_zero]
    linarith only [hder]
  have hc : IsCoprime (f - C c) (f - C c).derivative := hsep
  have hc0 := hc.map (evalRingHom 0)
  rw [show (evalRingHom 0) (f - C c) = 0 from h0,
    show (evalRingHom 0) (f - C c).derivative = 0 from h1] at hc0
  exact not_isCoprime_zero_zero hc0

/-- The unique exception to separability for an integral shift of U. -/
theorem integer_shifted_U_separable_iff (d : ℕ) (hd : 2 ≤ d) (s : ℤ) :
    ((U ℤ (d : ℤ) - C s).map (Int.castRingHom ℚ)).Separable ↔
      ¬ (Even d ∧ s = ((d : ℤ) / 2).negOnePow) := by
  constructor
  · intro hs ⟨he, hvalue⟩
    apply shifted_U_not_separable_of_even he
    simpa [hvalue, map_U] using hs
  · intro hn
    obtain ⟨p, hp, ⟨hf, _⟩ | ⟨_, _, he, hv⟩⟩ := integer_shifted_U_squarefree_core_exact d hd s
    · rwa [hf]
    · exact (hn ⟨he, hv⟩).elim

/-- In the exceptional shift, the root at zero has multiplicity two. -/
theorem integer_shifted_U_double_root {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    let f : ℤ[X] := U ℤ (d : ℤ) - Polynomial.C (((d : ℤ) / 2).negOnePow : ℤ)
    (X : ℤ[X]) ^ 2 ∣ f ∧ ¬ (X : ℤ[X]) ^ 3 ∣ f := by
  let s : ℤ := ((d : ℤ) / 2).negOnePow
  dsimp only
  change (X : ℤ[X]) ^ 2 ∣ U ℤ (d : ℤ) - C s ∧
    ¬ (X : ℤ[X]) ^ 3 ∣ U ℤ (d : ℤ) - C s
  obtain ⟨p, hp, _, hf | ⟨hf, hXp, _⟩⟩ := integer_shifted_U_squarefree_core d hd s
  · exact ((integer_shifted_U_separable_iff d hd s).mp (hf.symm ▸ hp) ⟨he, rfl⟩).elim
  · rw [hf]
    constructor
    · obtain ⟨g, rfl⟩ := hXp
      exact ⟨g, by rw [pow_two, mul_assoc]⟩
    · rintro ⟨g, hg⟩
      have hq : p = X * X * g := by
        apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
        rw [hg]
        ring
      apply not_isUnit_X (R := ℚ)
      refine isUnit_of_self_mul_dvd_separable hp ⟨g.map (Int.castRingHom ℚ), ?_⟩
      simp [hq, Polynomial.map_mul]

/-- The minus unit-offset case of the root lemma, including degree one and
the uniqueness of the multiple root over the complex numbers. -/
theorem unit_minus_shift_roots {d : ℕ} (hd : 0 < d) (s : ℤ) :
    let f : ℤ[X] := U ℤ (d : ℤ) - Polynomial.C s
    ((f.map (Int.castRingHom ℚ)).Separable ↔
      ¬ (Even d ∧ s = ((d : ℤ) / 2).negOnePow)) ∧
    ((Even d ∧ s = ((d : ℤ) / 2).negOnePow) →
      ((X : ℤ[X]) ^ 2 ∣ f ∧ ¬ (X : ℤ[X]) ^ 3 ∣ f) ∧
      ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 →
        (f.map (Int.castRingHom ℂ)).derivative.eval z = 0 → z = 0) := by
  dsimp only
  by_cases hd₂ : 2 ≤ d
  · refine ⟨integer_shifted_U_separable_iff d hd₂ s, ?_⟩
    rintro ⟨he, rfl⟩
    refine ⟨integer_shifted_U_double_root hd₂ he, ?_⟩
    intro z hz hder
    simp only [Polynomial.map_sub, map_U, Polynomial.map_C, eval_sub, eval_C,
      sub_eq_zero] at hz
    simp only [Polynomial.map_sub, map_U, Polynomial.map_C, derivative_sub,
      derivative_C, sub_zero] at hder
    exact (integer_shift_U_common_root d hd₂ hz hder).1
  · have hd₁ : d = 1 := by omega
    subst d
    have hn : ¬ Even (1 : ℕ) := by decide
    have hsep : ((U ℤ 1 - Polynomial.C s).map (Int.castRingHom ℚ)).Separable := by
      simpa [map_U, U_one, X_comp, sub_eq_add_neg, Polynomial.C_ofNat] using
        separable_comp_affine (separable_X (R := ℚ)) (by norm_num : (2 : ℚ) ≠ 0) (-(s : ℚ))
    exact ⟨⟨fun _ h => hn h.1, fun _ => hsep⟩, fun h => (hn h.1).elim⟩

/-- The unshifted Chebyshev polynomial has only simple roots. -/
theorem U_rat_separable (d : ℕ) : (U ℚ (d : ℤ)).Separable := by
  by_cases hd : 2 ≤ d
  · obtain ⟨p, hp, _, hfac | ⟨_, _, hs⟩⟩ := integer_shifted_U_squarefree_core d hd 0
    · simpa [← hfac, map_U] using hp
    · omega
  · interval_cases d
    · simp [U_zero, separable_one]
    · have h : (C (2 : ℚ) * X).Separable :=
        separable_X.unit_mul (isUnit_C.mpr (by norm_num))
      simpa [U_one, Polynomial.C_ofNat] using h

/-- The monic normalization has the same simple roots after rescaling. -/
theorem S_rat_separable (d : ℕ) : (S ℚ (d : ℤ)).Separable := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  rw [S_eq_U_comp_half_mul_X]
  have h : (⅟ (2 : ℚ)) ≠ 0 := by rw [invOf_eq_inv]; norm_num
  simpa only [C_0, add_zero] using separable_comp_affine (U_rat_separable d) h 0

/-- The square-offset minus polynomial is separable at integral shifts
other than the two possible unit critical values. -/
theorem shifted_S_separable_of_ne_units (d : ℕ) {s : ℤ} (hs₁ : s ≠ 1) (hs₂ : s ≠ -1) :
    (S ℚ (d : ℤ) - C (s : ℚ)).Separable := by
  by_cases hd : 2 ≤ d
  · obtain ⟨p, hp, _, hfac | ⟨_, _, hs⟩⟩ := integer_shifted_U_squarefree_core d hd s
    · have hU : (U ℚ (d : ℤ) - C (s : ℚ)).Separable := by
        simpa [← hfac, map_U] using hp
      let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
      rw [S_eq_U_comp_half_mul_X]
      have h : (⅟ (2 : ℚ)) ≠ 0 := by rw [invOf_eq_inv]; norm_num
      simpa only [C_0, add_zero, sub_comp, C_comp] using separable_comp_affine hU h 0
    · exact (hs.elim hs₂ hs₁).elim
  · interval_cases d
    · rw [Nat.cast_zero, S_zero, ← C_1, ← Polynomial.C_sub]
      exact (separable_C _).mpr (sub_ne_zero.mpr (show (1 : ℚ) ≠ s by exact_mod_cast Ne.symm hs₁)).isUnit
    · simpa only [Nat.cast_one, S_one] using separable_X_sub_C (x := (s : ℚ))

/-- The nonzero shift of a scaled minus polynomial is separable by the
integer-square critical-value bound for `U`. The unscaled square-offset
branch has a different coefficient polynomial. -/
theorem scaled_minus_shift_separable {a h s : ℤ} {j : ℕ}
    (ha : 0 < a) (hj : 0 < j) (hscaled : a ≠ 1)
    (hlarge : 2 ≤ a * (h * s) ^ 2) :
    ((NearSquarePell.numeratorPoly a (-1) j - C (h * s)).map
      (Int.castRingHom ℚ)).Separable := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let κ : ℂ := (Real.sqrt (a : ℝ) : ℝ)
  have hκ : κ ^ 2 = (a : ℂ) := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ a by exact_mod_cast ha.le)
    dsimp [κ]
    rw [← Complex.ofReal_pow, h, Complex.ofReal_intCast]
  have hκ0 : κ ≠ 0 := by
    intro hz
    rw [hz, zero_pow two_ne_zero] at hκ
    exact ha.ne' (by exact_mod_cast hκ.symm)
  let σ : ℂ := κ * (h * s : ℤ)
  have hσ : σ ^ 2 = ((a * (h * s) ^ 2 : ℤ) : ℂ) := by
    rw [show σ = κ * ((h * s : ℤ) : ℂ) by rfl, mul_pow, hκ]
    push_cast
    ring
  have hU := shifted_U_separable_of_integer_square (2 * j + 1)
    (by omega) hlarge hσ
  have hhalf : (⅟ (2 : ℂ)) ≠ 0 := by rw [invOf_eq_inv]; norm_num
  have hS : (S ℂ ((2 * j + 1 : ℕ) : ℤ) - C σ).Separable := by
    rw [S_eq_U_comp_half_mul_X]
    simpa only [C_0, add_zero, sub_comp, C_comp]
      using separable_comp_affine hU hhalf 0
  have hSc := separable_comp_affine hS hκ0 0
  rw [C_0, add_zero, sub_comp, C_comp] at hSc
  push_cast at hSc
  rw [S_odd_eq_X_mul_comp, mul_comp, X_comp, comp_assoc] at hSc
  have hquad : (X ^ 2 - 2 : ℂ[X]).comp (C κ * X) = C (a : ℂ) * X ^ 2 + C (-2) := by
    rw [sub_comp, pow_comp, X_comp, mul_pow, ← C_pow, hκ]
    norm_num [Polynomial.C_ofNat, sub_eq_add_neg]
  rw [hquad] at hSc
  have hfactor :
      C κ * X * (S ℂ (j : ℤ)).comp (C (a : ℂ) * X ^ 2 + C (-2)) - C σ =
      C κ * ((NearSquarePell.numeratorPoly a (-1) j - C (h * s)).map
        (Int.castRingHom ℂ)) := by
    simp [NearSquarePell.numeratorPoly, hscaled, map_comp, map_S, mul_sub,
      Polynomial.C_ofNat, σ, mul_assoc]
  rw [hfactor] at hSc
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)]
  exact hSc.of_mul_right

/-- The plus recurrence for the even power indices, expressed in the
trace variable of the squared unit. -/
theorem V_succ_eq_comp {K : Type*} [CommRing K] (T : K[X]) (j : ℕ) :
    V T (j + 1) = 2 * T * (S K (j : ℤ)).comp (4 * T ^ 2 + 2) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [V_one, S_zero]
  | one => simp [V_two, S_one]; ring
  | more j hj hj' =>
    have hv : V T (j + 2 + 1) = (4 * T ^ 2 + 2) * V T (j + 1 + 1) - V T (j + 1) := by
      simpa only [Nat.add_assoc] using V_second_order T (j + 1)
    rw [hv, hj', hj]
    push_cast
    rw [S_add_two, sub_comp, mul_comp, X_comp]
    ring

/-- A nonzero real shift of the scaled plus polynomial is separable by
rescaling the corresponding unit-offset plus polynomial. -/
theorem scaled_plus_shift_separable {a h s : ℤ} (ha : 0 < a) (hs : h * s ≠ 0) (j : ℕ) :
    ((NearSquarePell.numeratorPoly a 1 j - C (h * s)).map (Int.castRingHom ℚ)).Separable := by
  let k : ℝ := Real.sqrt (a : ℝ)
  have hk : 0 < k := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  have hk2 : (k : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, show k ^ 2 = (a : ℝ) from
      Real.sq_sqrt (by exact_mod_cast ha.le), Complex.ofReal_intCast]
  let L : ℂ[X] := C ((k : ℂ) / 2) * X
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hσ : k * ((h * s : ℤ) : ℝ) ≠ 0 := mul_ne_zero hk.ne' (by exact_mod_cast hs)
  have hsep := shifted_separable_complex (n := j + 1) (by omega) hσ
  have hc := separable_comp_affine hsep (div_ne_zero hkC (by norm_num : (2 : ℂ) ≠ 0)) 0
  rw [C_0, add_zero] at hc
  change ((V (X : ℂ[X]) (j + 1) - C ((k * ((h * s : ℤ) : ℝ) : ℝ) : ℂ)).comp L).Separable at hc
  rw [sub_comp, C_comp, V_succ_eq_comp, mul_comp, mul_comp, X_comp, comp_assoc] at hc
  have hL : 2 * L = C (k : ℂ) * X := by
    dsimp [L]
    rw [show (2 : ℂ[X]) = C 2 by norm_num [Polynomial.C_ofNat], ← mul_assoc,
      ← Polynomial.C_mul]
    congr 2
    ring
  have hL2 : (4 * X ^ 2 + 2 : ℂ[X]).comp L = C (a : ℂ) * X ^ 2 + 2 := by
    rw [add_comp, mul_comp, pow_comp, X_comp,
      show (4 : ℂ[X]).comp L = 4 by simp, show (2 : ℂ[X]).comp L = 2 by simp]
    calc
      _ = (2 * L) ^ 2 + 2 := by ring
      _ = _ := by rw [hL, mul_pow, ← C_pow, hk2]
  have hf :
      (2 : ℂ[X]).comp L * L * (S ℂ (j : ℤ)).comp ((4 * X ^ 2 + 2).comp L) -
        C ((k * ((h * s : ℤ) : ℝ) : ℝ) : ℂ) =
      C (k : ℂ) * ((NearSquarePell.numeratorPoly a 1 j - C (h * s)).map
        (Int.castRingHom ℂ)) := by
    rw [hL2, show (2 : ℂ[X]).comp L = 2 by simp, hL]
    simp [NearSquarePell.numeratorPoly, map_comp, map_S, mul_sub,
      mul_assoc]
  rw [hf] at hc
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)]
  exact hc.of_mul_right

/-- The nonzero roots of the composed factor stay simple because the
quadratic change of variable is unramified away from zero. -/
theorem separable_X_mul_comp_quadratic {p : ℂ[X]} (hp : p.Separable)
    {a b : ℂ} (ha : a ≠ 0) (hb : p.eval b ≠ 0) :
    (X * p.comp (C a * X ^ 2 + C b)).Separable := by
  let Q : ℂ[X] := C a * X ^ 2 + C b
  let f := X * p.comp Q
  change f.Separable
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ f f.derivative]
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p p.derivative] at hp
  simp only [coe_aeval_eq_eval] at hp ⊢
  intro z
  by_cases hz : f.eval z = 0
  · right
    have hder : Q.derivative.eval z = 2 * a * z := by
      simp [Q, derivative_mul, derivative_pow]
      ring
    have hdf : f.derivative.eval z = p.eval (Q.eval z) + z * (p.derivative.eval (Q.eval z)) * (2 * a * z) := by
      simp [f, derivative_mul, derivative_comp, eval_comp, hder]
      ring
    rw [hdf]
    by_cases hz0 : z = 0
    · simpa [hz0, Q, eval_comp] using hb
    · have hval : p.eval (Q.eval z) = 0 := (mul_eq_zero.mp
        (show z * p.eval (Q.eval z) = 0 by simpa [f, eval_comp] using hz)).resolve_left hz0
      have hd := (hp (Q.eval z)).resolve_left (not_not_intro hval)
      rw [hval, zero_add]
      exact mul_ne_zero (mul_ne_zero hz0 hd) (by exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hz0)
  · exact Or.inl hz

/-- Zero shift in the scaled recurrence, for either discriminant sign. -/
theorem scaled_zero_shift_separable {a ε : ℤ} (ha : a ≠ 0)
    (hε : ε = -1 ∨ ε = 1) (hscaled : ¬(a = 1 ∧ ε = -1)) (j : ℕ) :
    ((NearSquarePell.numeratorPoly a ε j).map (Int.castRingHom ℚ)).Separable := by
  have hp : (S ℂ (j : ℤ)).Separable := by
    simpa [map_S] using (S_rat_separable j).map (f := algebraMap ℚ ℂ)
  have he : (S ℂ (j : ℤ)).eval (2 * (ε : ℂ)) ≠ 0 := by
    have hj : ((j : ℤ) : ℂ) + 1 ≠ 0 := by
      rw [← Int.cast_one, ← Int.cast_add]
      exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
    rcases hε with rfl | rfl
    · norm_num only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      rw [S_eval_neg_two]
      exact mul_ne_zero (by exact_mod_cast Units.ne_zero ((j : ℤ).negOnePow)) hj
    · norm_num only [Int.cast_one, mul_one]
      rw [S_eval_two]
      exact hj
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)]
  simpa [NearSquarePell.numeratorPoly, hscaled, map_comp, map_S, Polynomial.C_ofNat]
    using separable_X_mul_comp_quadratic hp (show (a : ℂ) ≠ 0 by exact_mod_cast ha) he

/-- Every shifted near-square coefficient polynomial in the range `q≥2`
is separable, including the first index and zero shift. -/
theorem near_square_shift_separable {a h ε s : ℤ} (ha : 0 < a) (hh : 0 < h)
    (hq : 2 ≤ a * h ^ 2) (hε : ε = -1 ∨ ε = 1) (j : ℕ) :
    ((NearSquarePell.numeratorPoly a ε j - C (h * s)).map (Int.castRingHom ℚ)).Separable := by
  by_cases hspecial : a = 1 ∧ ε = -1
  · have hh2 : 2 ≤ h := by
      by_contra! hlt
      have he : h = 1 := by omega
      rw [hspecial.1, he] at hq
      norm_num at hq
    have habs : (h * s).natAbs ≠ 1 := by
      rw [Int.natAbs_mul]
      intro he
      have hd : h.natAbs ∣ 1 := ⟨s.natAbs, he.symm⟩
      have hf := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
      omega
    have hne₁ : h * s ≠ 1 := by intro he; simp [he] at habs
    have hne₂ : h * s ≠ -1 := by intro he; simp [he] at habs
    simpa [NearSquarePell.numeratorPoly, hspecial, map_S]
      using shifted_S_separable_of_ne_units j hne₁ hne₂
  · by_cases hs : s = 0
    · simpa [hs] using scaled_zero_shift_separable ha.ne' hε hspecial j
    have hsh : h * s ≠ 0 := mul_ne_zero hh.ne' hs
    rcases hε with hminus | rfl
    · subst ε
      have ha1 : a ≠ 1 := by simpa using hspecial
      cases j with
      | zero =>
        simpa [NearSquarePell.numeratorPoly, ha1, S_zero]
          using (separable_X_sub_C (x := ((h * s : ℤ) : ℚ)))
      | succ j =>
        have hs2 : 1 ≤ (h * s) ^ 2 := by
          have hp : 0 < (h * s) ^ 2 := sq_pos_of_ne_zero hsh
          omega
        have hlarge := mul_le_mul_of_nonneg_left hs2 ha.le
        exact scaled_minus_shift_separable ha (by omega) ha1 (by omega)
    · exact scaled_plus_shift_separable ha hsh j

/-- The unit-offset plus polynomial is separable for every integral shift. -/
theorem unit_plus_shift_separable {n : ℕ} (hn : 0 < n) (s : ℤ) :
    ((V (X : ℤ[X]) n - C s).map (Int.castRingHom ℚ)).Separable := by
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)]
  rw [Polynomial.map_sub, Polynomial.map_C]
  have hmap : (V (X : ℤ[X]) n).map (Int.castRingHom ℂ) = V (X : ℂ[X]) n := by
    simpa [V] using map_W (Polynomial.mapRingHom (Int.castRingHom ℂ)) (X : ℤ[X]) (2 * n)
  rw [hmap]
  by_cases hs : s = 0
  · rw [hs, map_zero, C_0, sub_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [V_succ_eq_comp, mul_assoc]
    have hp : (S ℂ (j : ℤ)).Separable := by
      simpa [map_S] using (S_rat_separable j).map (f := algebraMap ℚ ℂ)
    have h2 : (S ℂ (j : ℤ)).eval 2 ≠ 0 := by
      rw [S_eval_two, ← Int.cast_one, ← Int.cast_add]
      exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
    have hq := separable_X_mul_comp_quadratic hp (by norm_num : (4 : ℂ) ≠ 0) h2
    have hu : IsUnit (2 : ℂ[X]) := by
      rw [← Polynomial.C_ofNat]
      exact isUnit_C.mpr (by norm_num)
    simpa [Polynomial.C_ofNat] using hq.unit_mul hu
  · exact shifted_separable_complex hn (show (s : ℝ) ≠ 0 by exact_mod_cast hs)

/-- The three coefficient polynomials (P_d) in the manuscript, with their
offset, sign, and multiplier (h). -/
inductive PellCoefficientPolynomial : ℤ → ℤ → ℤ → ℤ[X] → Prop
  | unitPlus {n : ℕ} (hn : 0 < n) :
      PellCoefficientPolynomial 1 1 1 (V (X : ℤ[X]) n)
  | unitMinus (d : ℕ) :
      PellCoefficientPolynomial 1 (-1) 1 (U ℤ (d : ℤ))
  | nearSquare {a h ε : ℤ} (ha : 0 < a) (hh : 0 < h) (hq : 2 ≤ a * h ^ 2)
      (hε : ε = -1 ∨ ε = 1) (j : ℕ) :
      PellCoefficientPolynomial (a * h ^ 2) ε h (NearSquarePell.numeratorPoly a ε j)

/-- The root lemma of the manuscript for all three coefficient families. -/
theorem pell_coefficient_shift_roots {q ε h s : ℤ} {p : ℤ[X]}
    (hp : PellCoefficientPolynomial q ε h p) (hd : 0 < p.natDegree) :
    let f := p - Polynomial.C (h * s)
    let exceptional := q = 1 ∧ ε = -1 ∧ Even p.natDegree ∧
      s = ((p.natDegree : ℤ) / 2).negOnePow
    ((f.map (Int.castRingHom ℚ)).Separable ↔ ¬ exceptional) ∧
    (exceptional → ((X : ℤ[X]) ^ 2 ∣ f ∧ ¬ (X : ℤ[X]) ^ 3 ∣ f) ∧
      ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 →
        (f.map (Int.castRingHom ℂ)).derivative.eval z = 0 → z = 0) := by
  dsimp only
  cases hp with
  | unitPlus hn =>
    have hs := unit_plus_shift_separable hn s
    exact ⟨⟨fun _ h => by omega, fun _ => by simpa only [one_mul] using hs⟩, fun h => by omega⟩
  | unitMinus d =>
    rw [natDegree_U_natCast] at hd ⊢
    simpa using unit_minus_shift_roots hd s
  | nearSquare ha hh hq hε j =>
    have hs := near_square_shift_separable ha hh hq hε j (s := s)
    have hne : _ ≠ (1 : ℤ) := ne_of_gt hq
    exact ⟨⟨fun _ h => hne h.1, fun _ => hs⟩, fun h => (hne h.1).elim⟩

end HaiWalsh
