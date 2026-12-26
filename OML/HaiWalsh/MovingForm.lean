import OML.HaiWalsh.Finiteness

/-! The integer cubic is the dehomogenization of a squarefree quartic marked at infinity. -/

open Polynomial Real UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

noncomputable def coefficientHeight (f : ℤ[X]) : ℕ :=
  (Finset.range 4).sup fun i => (f.coeff i).natAbs

/-- The moving binary form theorem on quartics vanishing at infinity.

The homogeneous form is `Y (Y^3 f(X/Y))`. The hypotheses give a squarefree
form and primitive coordinates for the form and the point `[v:1]`. -/
def QuarticEstimate (C : ℝ) : Prop :=
  ∀ (f : ℤ[X]) (v : ℤ), f.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (f.coeff 0).natAbs = 1 →
    0 < v → f.eval v ≠ 0 →
    (7 / 4 : ℝ) * log (v : ℝ) ≤
      log ((radical (f.eval v).natAbs : ℕ) : ℝ) +
        C * (1 + log (coefficientHeight f : ℝ))

noncomputable def affineCubic {R : Type*} [CommRing R] (d s : R) : R[X] :=
  (X - Polynomial.C s) * (Polynomial.C d * X ^ 2 + 1)

theorem affineCubic_expand {R : Type*} [CommRing R] (d s : R) :
    affineCubic d s = Polynomial.C d * X ^ 3 + Polynomial.C (-s * d) * X ^ 2 +
      X + Polynomial.C (-s) := by
  simp only [affineCubic, Polynomial.C_mul, Polynomial.C_neg]
  ring

theorem affineCubic_degree {d s : ℤ} (hd : d ≠ 0) : (affineCubic d s).natDegree = 3 := by
  have hlin : (X - Polynomial.C s : ℤ[X]) ≠ 0 := X_sub_C_ne_zero s
  have hquad : (Polynomial.C d * X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ hd]
    rw [natDegree_one, natDegree_C_mul_X_pow _ _ hd]
    decide
  have hqne : (Polynomial.C d * X ^ 2 + 1 : ℤ[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hquad
    omega
  rw [affineCubic, natDegree_mul hlin hqne, natDegree_X_sub_C, hquad]

theorem affineCubic_separable {d s : ℚ} (hd : 0 < d) :
    (affineCubic d s).Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hds : (d : ℂ) * (s : ℂ) ^ 2 + 1 ≠ 0 := by
    have hr : d * s ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast hr
  have eval_eq : aeval z (affineCubic d s) =
      (z - (s : ℂ)) * ((d : ℂ) * z ^ 2 + 1) := by
    simp [affineCubic]
  have diff_eq : aeval z (affineCubic d s).derivative =
      (d : ℂ) * z ^ 2 + 1 + (z - (s : ℂ)) * (2 * (d : ℂ) * z) := by
    rw [affineCubic, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, derivative_add, derivative_one, add_zero, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_X_pow]
    simp only [map_add, map_sub, map_mul, map_one, map_pow, aeval_X, aeval_C]
    norm_num
    left
    ring
  by_cases he : aeval z (affineCubic d s) = 0
  · right
    rw [diff_eq]
    rw [eval_eq] at he
    rcases mul_eq_zero.mp he with hz | hq
    · rw [sub_eq_zero.mp hz]
      simpa using hds
    · rw [hq, zero_add]
      have hzs : z - (s : ℂ) ≠ 0 := by
        intro heq
        rw [sub_eq_zero.mp heq] at hq
        exact hds hq
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at hq
      exact mul_ne_zero hzs (mul_ne_zero (mul_ne_zero (by norm_num) hd0) hz0)
  · exact Or.inl he

theorem affineCubic_coeff (d s : ℤ) (i : ℕ) :
    (affineCubic d s).coeff i =
      (if i = 3 then d else 0) + (if i = 2 then -s * d else 0) +
        (if i = 1 then 1 else 0) + (if i = 0 then -s else 0) := by
  simp only [affineCubic_expand, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_C, mul_ite, mul_one, mul_zero]
  by_cases hi : i = 1 <;> simp [hi, eq_comm (a := 1)]

theorem affineCubic_height {d s : ℤ} (hd : 0 < d) (hs : s = -1 ∨ s = 1) :
    coefficientHeight (affineCubic d s) = d.natAbs := by
  have hc : ∀ i ∈ Finset.range 4, ((affineCubic d s).coeff i).natAbs ≤ d.natAbs := by
    intro i hi
    have hi' : i < 4 := Finset.mem_range.mp hi
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd.ne'
    interval_cases i <;> rcases hs with rfl | rfl <;>
      norm_num [affineCubic_coeff] <;> omega
  refine le_antisymm (Finset.sup_le hc) ?_
  have hi : 3 ∈ Finset.range 4 := by decide
  have hh := Finset.le_sup (f := fun i => ((affineCubic d s).coeff i).natAbs) hi
  have h3 : ((affineCubic d s).coeff 3).natAbs = d.natAbs := by
    norm_num [affineCubic_coeff]
  rw [h3] at hh
  exact hh

theorem movingForm_of_quartic {C : ℝ} (hquartic : QuarticEstimate C) :
    MovingFormEstimate C := by
  intro x y z s h
  obtain ⟨hx, hy, hz, hs, he⟩ := h
  let d : ℤ := y ^ 2 + 1
  let v : ℤ := z ^ 2 + s
  let f := affineCubic d s
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : 0 < v := by
    have hne : v ≠ 0 := by
      intro hzero
      change x ^ 2 - 1 = d * v ^ 2 at he
      rw [hzero] at he
      nlinarith
    have hnonneg : 0 ≤ v := by
      dsimp [v]
      rcases hs with rfl | rfl <;> nlinarith
    exact lt_of_le_of_ne hnonneg hne.symm
  have hf : f.eval v = (x * z) ^ 2 := by
    have h1 : v - s = z ^ 2 := by dsimp [v]; ring
    have h2 : d * v ^ 2 + 1 = x ^ 2 := by
      change x ^ 2 - 1 = d * v ^ 2 at he
      linarith only [he]
    simp [f, affineCubic, h1, h2]
    ring
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    simpa [f, affineCubic] using affineCubic_separable (s := (s : ℚ))
      (by exact_mod_cast hd : (0 : ℚ) < (d : ℚ))
  have hcoef : (f.coeff 0).natAbs = 1 := by
    dsimp [f]
    rcases hs with rfl | rfl <;> norm_num [affineCubic_coeff]
  have hbound := hquartic f v (affineCubic_degree hd.ne') hsep hcoef hv
    (by rw [hf]; positivity)
  rw [hf, Int.natAbs_pow, radical_pow _ (by decide : (2 : ℕ) ≠ 0),
    affineCubic_height hd hs] at hbound
  have hcast : (d.natAbs : ℝ) = (y : ℝ) ^ 2 + 1 := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd.le]
    simp [d]
  rw [hcast] at hbound
  exact hbound

theorem exceptional_finite_from_quartic
    (hquartic : ∃ C : ℝ, 0 ≤ C ∧ QuarticEstimate C)
    (hsiegel : HyperellipticFiniteness) : exceptional.Finite := by
  obtain ⟨C, hC, hq⟩ := hquartic
  exact exceptional_finite ⟨C, hC, movingForm_of_quartic hq⟩ hsiegel

end HaiWalsh
