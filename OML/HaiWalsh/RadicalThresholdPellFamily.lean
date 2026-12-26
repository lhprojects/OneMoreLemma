import OML.HaiWalsh.SharpIndexHeight

/-! The fundamental units on the parameter line used for sharpness. -/

open Polynomial Polynomial.Chebyshev
open scoped Polynomial

namespace HaiWalsh

/-- The candidate unit on the line `y=qT`, outside the negative unit offset. -/
def thresholdPellUnit (q T ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    Pell.Solution₁ ((q * T) ^ 2 + ε * q) :=
  Pell.Solution₁.mk (2 * q * T ^ 2 + ε) (2 * T) (by
    rcases hε with rfl | rfl <;> ring)

@[simp] theorem thresholdPellUnit_x (q T ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    (thresholdPellUnit q T ε hε).x = 2 * q * T ^ 2 + ε := rfl

@[simp] theorem thresholdPellUnit_y (q T ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    (thresholdPellUnit q T ε hε).y = 2 * T := rfl

/-- On this line, the proposed integer unit comes from the first auxiliary
power in the scaled branch and the second in the negative square branch.
The auxiliary degree estimate then forces integer index one. -/
theorem thresholdPellUnit_fundamental_of_two_le {q T ε : ℤ}
    (hq : 2 ≤ q) (hT : 1 ≤ T) (hε : ε = -1 ∨ ε = 1) :
    Pell.IsFundamental (thresholdPellUnit q T ε hε) := by
  let c := thresholdPellUnit q T ε hε
  have hcx : 1 < c.x := by
    change 1 < 2 * q * T ^ 2 + ε
    have hT2 : 1 ≤ T ^ 2 := by nlinarith
    have he : -1 ≤ ε := by omega
    nlinarith only [he, hq, mul_le_mul_of_nonneg_left hT2 (show 0 ≤ q by omega)]
  have hcy : 0 < c.y := by change 0 < 2 * T; omega
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hcx
  have hns := (Pell.exists_iff_not_isSquare hD).mp ⟨c.x, c.y, c.prop, hcy.ne'⟩
  obtain ⟨u, hu⟩ := Pell.IsFundamental.exists_of_not_isSquare hD hns
  obtain ⟨m, hm⟩ := hu.eq_pow_of_nonneg (a := c) (by omega) hcy.le
  have hm0 : 0 < m := by
    by_contra! h
    have hmz : m = 0 := by omega
    rw [hm, hmz] at hcx
    simp at hcx
  have hx : (u ^ m).x = 2 * q * T ^ 2 + ε := (congrArg Pell.Solution₁.x hm).symm
  have hv : (u ^ m).y = 2 * T := (congrArg Pell.Solution₁.y hm).symm
  obtain ⟨H, A, hdecomp, hfree⟩ := exists_sq_mul_squarefree q.natAbs
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr (by omega)
  have hH : 0 < H := by
    by_contra! hn
    simp [show H = 0 by omega] at hdecomp
    omega
  let a : ℤ := A
  let h : ℤ := H
  let t : ℤ := 2 * h * T
  have ha : 0 < a := by
    change (0 : ℤ) < (A : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero hfree.ne_zero
  have hh : 0 < h := by change (0 : ℤ) < (H : ℤ); exact_mod_cast hH
  have ht : 0 < t := by dsimp [t]; positivity
  have hqa : q = a * h ^ 2 := by
    have heq : (q.natAbs : ℤ) = (H : ℤ) ^ 2 * A := by exact_mod_cast hdecomp.symm
    rw [Int.natAbs_of_nonneg (by omega)] at heq
    simpa [a, h, mul_comm] using heq
  have hyt : 2 * (q * T) = a * t * h := by rw [hqa]; simp [t]; ring
  have hm1 : m = 1 := by
    by_cases hs : a = 1 ∧ ε = -1
    · have hq' : q = h ^ 2 := by simpa [hs.1] using hqa
      have hX : (NearSquarePell.unit a t ε ^ (1 + 1)).trace = 2 * (u ^ m).x := by
        rw [hx, hs.1, hs.2, show 1 + 1 = 2 by decide, pow_two]
        simp [NearSquarePell.unit, QuadraticAlgebra.trace_def, hq', t]
        ring
      have hV : (NearSquarePell.numeratorPoly a ε 1).eval t = h * (u ^ m).y := by
        rw [hv]
        simp [NearSquarePell.numeratorPoly, hs, S_one, t]
        ring
      have he := near_square_degree_ge_integer_index ha hh ht hε hq hqa hyt hu hX hV
      rw [NearSquarePell.numeratorPoly_natDegree ha.ne', ite_eq_left hs] at he
      omega
    · have hX : (NearSquarePell.unit a t ε ^ (0 + 1)).trace = 2 * (u ^ m).x := by
        rw [hx, show 0 + 1 = 1 by decide, pow_one, NearSquarePell.unit_trace, ite_eq_right hs, hqa]
        simp [t]
        ring
      have hV : (NearSquarePell.numeratorPoly a ε 0).eval t = h * (u ^ m).y := by
        rw [hv]
        simp [NearSquarePell.numeratorPoly, hs, S_zero, t]
        ring
      have he := near_square_degree_ge_integer_index ha hh ht hε hq hqa hyt hu hX hV
      rw [NearSquarePell.numeratorPoly_natDegree ha.ne', ite_eq_right hs] at he
      omega
  change Pell.IsFundamental c
  rwa [hm, hm1, pow_one]

private theorem pell_pow_y_recurrence {D : ℤ} (u : Pell.Solution₁ D) (n : ℕ) :
    (u ^ (n + 2)).y = 2 * u.x * (u ^ (n + 1)).y - (u ^ n).y := by
  rw [show n + 2 = n + 1 + 1 by omega, pow_succ u (n + 1), Pell.Solution₁.y_mul,
    pow_succ u n, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -(u ^ n).y * u.prop

theorem pell_pow_y_eq_S {D : ℤ} (u : Pell.Solution₁ D) (j : ℕ) :
    (u ^ (j + 1)).y = u.y * (S ℤ (j : ℤ)).eval (2 * u.x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [S_zero]
  | one =>
    change (u ^ 2).y = u.y * (S ℤ 1).eval (2 * u.x)
    rw [pow_two, Pell.Solution₁.y_mul, S_one, eval_X]
    ring
  | more n hn hn' =>
    change (u ^ (n + 1 + 2)).y = u.y * (S ℤ (↑(n + 2) : ℤ)).eval (2 * u.x)
    rw [pell_pow_y_recurrence]
    rw [hn', hn, show (↑(n + 2) : ℤ) = (n : ℤ) + 2 by simp, S_add_two]
    simp only [eval_sub, eval_mul, eval_X, Nat.cast_succ]
    ring

/-- The shifted coefficient along `y=qT`, at index `j+1`. -/
noncomputable def thresholdPolynomial (q ε s : ℤ) (j : ℕ) : ℤ[X] :=
  if q = 1 ∧ ε = -1 then U ℤ (j : ℤ) - C s
  else (NearSquarePell.numeratorPoly q ε j).comp (C 2 * X) - C s

theorem thresholdPolynomial_eval_of_not_negative_unit {q T ε s : ℤ} {j : ℕ}
    (hε : ε = -1 ∨ ε = 1) (hs : ¬ (q = 1 ∧ ε = -1)) :
    (thresholdPolynomial q ε s j).eval T =
      (thresholdPellUnit q T ε hε ^ (j + 1)).y - s := by
  rw [thresholdPolynomial, ite_eq_right hs, pell_pow_y_eq_S]
  simp [NearSquarePell.numeratorPoly, hs, eval_comp]
  ring_nf
  simp

theorem thresholdPolynomial_eval_minus (T s : ℤ) (j : ℕ) :
    (thresholdPolynomial 1 (-1) s j).eval T = (MinusCubic.unit T ^ (j + 1)).y - s := by
  rw [MinusCubic.pow_coeff]
  simp [thresholdPolynomial]

theorem thresholdPolynomial_eval_plus (T s : ℤ) (j : ℕ) :
    (thresholdPolynomial 1 1 s j).eval T = (fundamental T ^ (j + 1)).y - s := by
  rw [(fundamental_pow T (j + 1)).2]
  have h := congrArg (eval T) (V_succ_eq_comp (X : ℤ[X]) j)
  have he : (V (X : ℤ[X]) (j + 1)).eval T = V T (j + 1) := by
    simpa [V] using map_W (evalRingHom T) (X : ℤ[X]) (2 * (j + 1))
  rw [he] at h
  rw [h]
  simp [thresholdPolynomial, NearSquarePell.numeratorPoly, eval_comp]
  ring_nf
  simp

theorem thresholdPolynomial_degree_and_leadingCoeff {q ε s : ℤ} {j : ℕ}
    (hq : 1 ≤ q) (hd : 0 < integerPellIndexDegree q ε (j + 1)) :
    (thresholdPolynomial q ε s j).natDegree = integerPellIndexDegree q ε (j + 1) ∧
      0 < (thresholdPolynomial q ε s j).leadingCoeff := by
  by_cases hs : q = 1 ∧ ε = -1
  · simp [integerPellIndexDegree, hs] at hd
    have hlt : (C s : ℤ[X]).natDegree < (U ℤ (j : ℤ)).natDegree := by
      rwa [natDegree_C, natDegree_U_natCast]
    rw [thresholdPolynomial, ite_eq_left hs, integerPellIndexDegree, ite_eq_left hs,
      natDegree_sub_eq_left_of_natDegree_lt hlt, leadingCoeff_sub_of_degree_lt
        (degree_lt_degree hlt), natDegree_U_natCast, leadingCoeff_U_natCast]
    exact ⟨by omega, by positivity⟩
  · let Q : ℤ[X] := C q * X ^ 2 + C (2 * ε)
    let L : ℤ[X] := C 2 * X
    let p := NearSquarePell.numeratorPoly q ε j
    have hQprod : (C q * X ^ 2 : ℤ[X]).natDegree = 2 :=
      natDegree_C_mul_X_pow 2 q (by omega)
    have hQlt : (C (2 * ε) : ℤ[X]).natDegree < (C q * X ^ 2).natDegree := by
      rw [natDegree_C, hQprod]; decide
    have hQdeg : Q.natDegree = 2 :=
      (natDegree_add_eq_left_of_natDegree_lt hQlt).trans hQprod
    have hQlead : Q.leadingCoeff = q := by
      dsimp [Q]
      rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hQlt),
        leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    have hLdeg : L.natDegree = 1 := by simp [L]
    have hLlead : L.leadingCoeff = 2 := by
      change (C (2 : ℤ) * X).leadingCoeff = 2
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
    have hpdeg : p.natDegree = 2 * j + 1 := by
      rw [NearSquarePell.numeratorPoly_natDegree (by omega : q ≠ 0), ite_eq_right hs]
    have hplead : 0 < p.leadingCoeff := by
      dsimp [p]
      rw [NearSquarePell.numeratorPoly, ite_eq_right hs]
      change 0 < (X * (S ℤ (j : ℤ)).comp Q).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_comp (by omega), hQlead,
        (monic_degree_S j).1.leadingCoeff, one_mul]
      positivity
    have hdeg : (p.comp L).natDegree = 2 * j + 1 := by
      rw [natDegree_comp, hpdeg, hLdeg, mul_one]
    have hlt : (C s : ℤ[X]).natDegree < (p.comp L).natDegree := by rw [natDegree_C, hdeg]; omega
    rw [thresholdPolynomial, ite_eq_right hs, integerPellIndexDegree, ite_eq_right hs]
    change (p.comp L - C s).natDegree = _ ∧ 0 < (p.comp L - C s).leadingCoeff
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, leadingCoeff_sub_of_degree_lt
      (degree_lt_degree hlt), hdeg, leadingCoeff_comp (by omega : L.natDegree ≠ 0), hLlead]
    exact ⟨by omega, mul_pos hplead (by positivity)⟩

/-- In the positive unit-offset case the polynomial on the parameter line
is the shifted plus recurrence itself. -/
theorem thresholdPolynomial_plus (s : ℤ) (j : ℕ) :
    thresholdPolynomial 1 1 s j = V (X : ℤ[X]) (j + 1) - C s := by
  rw [V_succ_eq_comp]
  simp [thresholdPolynomial, NearSquarePell.numeratorPoly, mul_comp, X_comp, comp_assoc,
    add_comp, pow_comp]
  congr 2
  ring

theorem thresholdPolynomial_factor_case {q ε s : ℤ} {j : ℕ}
    (hq : 1 ≤ q) (hε : ε = -1 ∨ ε = 1) (hd : 0 < integerPellIndexDegree q ε (j + 1)) :
    let f := thresholdPolynomial q ε s j
    (pellIndexRootAllowance q ε s (j + 1) = 1 ∧
      (f.map (Int.castRingHom ℚ)).Separable) ∨
    (pellIndexRootAllowance q ε s (j + 1) = 2 ∧ X ^ 2 ∣ f) := by
  dsimp only
  by_cases hs : q = 1 ∧ ε = -1
  · simp [integerPellIndexDegree, hs] at hd
    obtain ⟨rfl, rfl⟩ := hs
    rw [thresholdPolynomial, ite_eq_left (by simp)]
    obtain ⟨hsep, hdouble⟩ := unit_minus_shift_roots hd s
    have hodd : Odd (j + 1) ↔ Even j := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by omega⟩
    have hm : 1 < j + 1 := by omega
    simp only [pellIndexRootAllowance, hm, hodd, true_and, Nat.add_sub_cancel]
    split_ifs with he
    · exact Or.inr ⟨rfl, (hdouble he).1.1⟩
    · exact Or.inl ⟨rfl, hsep.mpr he⟩
  · left
    refine ⟨ite_eq_right (fun hs' => hs ⟨hs'.1, hs'.2.1⟩), ?_⟩
    by_cases hq1 : q = 1
    · have hplus : ε = 1 := hε.resolve_left fun he => hs ⟨hq1, he⟩
      subst q
      subst ε
      rw [thresholdPolynomial_plus]
      exact unit_plus_shift_separable (by omega) s
    · have hq₂ : 2 ≤ q := by omega
      let p := NearSquarePell.numeratorPoly q ε j
      have hsep : ((p - C s).map (Int.castRingHom ℚ)).Separable := by
        simpa only [one_mul] using near_square_shift_separable (by omega : 0 < q)
          (zero_lt_one : (0 : ℤ) < 1) (by simpa using hq₂) hε j (s := s)
      rw [thresholdPolynomial, ite_eq_right hs]
      change ((p.comp (C 2 * X) - C s).map (Int.castRingHom ℚ)).Separable
      rw [show p.comp (C 2 * X) - C s = (p - C s).comp (C 2 * X) by rw [sub_comp, C_comp],
        Polynomial.map_comp]
      simpa [Polynomial.C_ofNat] using separable_comp_affine hsep (by norm_num : (2 : ℚ) ≠ 0) 0

end HaiWalsh
