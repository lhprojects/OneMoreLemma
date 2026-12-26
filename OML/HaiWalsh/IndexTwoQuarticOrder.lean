import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-! The integral quartic order used in the index-two unit comparison. -/

namespace HaiWalsh.IndexTwoQuartic

open Polynomial

noncomputable def definingPolynomial : ℤ[X] := X * (X+2)^3 - 2

theorem definingPolynomial_monic : definingPolynomial.Monic := by
  unfold definingPolynomial
  monicity!

theorem definingPolynomial_natDegree : definingPolynomial.natDegree = 4 := by
  unfold definingPolynomial
  compute_degree!

abbrev Order := AdjoinRoot definingPolynomial

noncomputable def gamma : Order := AdjoinRoot.root definingPolynomial
noncomputable def beta : Order := gamma*(gamma+2)
noncomputable def alpha : Order := gamma*(gamma+2)^2

noncomputable def e : Order := 1-alpha
noncomputable def h : Order := 3+gamma
noncomputable def E : Order := e^2
noncomputable def V : Order := -e^2*h^4

theorem gamma_relation : gamma*(gamma+2)^3-2 = 0 := by
  have H : (X * (X+2)^3 - 2 : ℤ[X]).eval₂ (AdjoinRoot.of definingPolynomial) gamma = 0 :=
    AdjoinRoot.eval₂_root definingPolynomial
  rw [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_ofNat] at H
  exact H

theorem alpha_relation : alpha^4+8*alpha-8 = 0 := by
  unfold alpha
  linear_combination
    (gamma^8+10*gamma^7+40*gamma^6+80*gamma^5+82*gamma^4+40*gamma^3+8*gamma^2+4) *
      gamma_relation

theorem E_eq : E = 1+2*(beta-alpha) := by
  unfold E e beta alpha
  linear_combination (gamma^2+2*gamma)*gamma_relation

theorem V_eq : V = 5+8*(gamma-alpha) := by
  unfold V e h alpha
  linear_combination
    (-gamma^6-14*gamma^5-78*gamma^4-214*gamma^3-279*gamma^2-110*gamma+43)*gamma_relation

theorem even_beta_sub_alpha_sq : (2 : Order) ∣ (beta-alpha)^2 := by
  refine ⟨-gamma^3-3*gamma^2-4*gamma+1, ?_⟩
  unfold beta alpha
  linear_combination (gamma^2+1)*gamma_relation

theorem even_alpha_mul_beta_sub_alpha : (2 : Order) ∣ alpha*(beta-alpha) := by
  refine ⟨-gamma^2-gamma, ?_⟩
  unfold beta alpha
  linear_combination (-gamma^2-gamma)*gamma_relation

theorem even_alpha_mul_gamma_sub_alpha : (2 : Order) ∣ alpha*(gamma-alpha) := by
  refine ⟨-gamma^3-5*gamma^2-6*gamma+1, ?_⟩
  unfold alpha
  linear_combination (-gamma^2-2*gamma+1)*gamma_relation

/-- The coefficient of a power of gamma in the remainder of degree below four. -/
noncomputable def powerCoeff (j : ℕ) : Order →ₗ[ℤ] ℤ :=
  (lcoeff ℤ j).comp (AdjoinRoot.modByMonicHom definingPolynomial_monic)

theorem powerCoeff_pow (i j : ℕ) (hi : i < 4) :
    powerCoeff j (gamma ^ i) = if i = j then 1 else 0 := by
  have hm : gamma^i = AdjoinRoot.mk definingPolynomial (X^i) := by simp [gamma]
  have hdeg : (X^i : ℤ[X]).degree < definingPolynomial.degree := by
    rw [degree_X_pow, degree_eq_natDegree definingPolynomial_monic.ne_zero,
      definingPolynomial_natDegree]
    exact_mod_cast hi
  rw [hm, powerCoeff, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff definingPolynomial_monic).mpr hdeg, lcoeff_apply, coeff_X_pow]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij, Ne.symm hij]

@[simp] theorem powerCoeff_one (j : ℕ) : powerCoeff j 1 = if 0 = j then 1 else 0 := by
  simpa only [pow_zero] using powerCoeff_pow 0 j (by decide)

@[simp] theorem powerCoeff_intCast (j : ℕ) (n : ℤ) :
    powerCoeff j n = n * (if 0 = j then 1 else 0) := by
  have H := (powerCoeff j).map_smul n (1 : Order)
  rw [zsmul_eq_mul, mul_one] at H
  change powerCoeff j n = n * powerCoeff j 1 at H
  rw [powerCoeff_one] at H
  exact H

private theorem powerCoeff_beta (j : ℕ) :
    powerCoeff j beta = (if 2 = j then 1 else 0) + 2*(if 1 = j then 1 else 0) := by
  have H : beta = gamma^2+(2 : ℤ) • gamma^1 := by rw [zsmul_eq_mul]; unfold beta; push_cast; ring
  rw [H, map_add, map_smul, powerCoeff_pow 2 j (by decide), powerCoeff_pow 1 j (by decide),
    zsmul_eq_mul]
  rfl

private theorem powerCoeff_alpha (j : ℕ) :
    powerCoeff j alpha =
      (if 3 = j then 1 else 0) + 4*(if 2 = j then 1 else 0) + 4*(if 1 = j then 1 else 0) := by
  have H : alpha = gamma^3+(4 : ℤ) • gamma^2+(4 : ℤ) • gamma^1 := by
    simp only [zsmul_eq_mul]
    unfold alpha
    push_cast
    ring
  rw [H, map_add, map_add, map_smul, map_smul, powerCoeff_pow 3 j (by decide),
    powerCoeff_pow 2 j (by decide), powerCoeff_pow 1 j (by decide), zsmul_eq_mul, zsmul_eq_mul]
  rfl

/-- The coefficient of alpha in the basis used by the paper. -/
noncomputable def alphaCoeff : Order →ₗ[ℤ] ℤ := powerCoeff 3

/-- The coefficient of beta in the basis used by the paper. -/
noncomputable def betaCoeff : Order →ₗ[ℤ] ℤ := powerCoeff 2 - (4 : ℤ) • powerCoeff 3

/-- The coefficient of gamma in the basis used by the paper. -/
noncomputable def gammaCoeff : Order →ₗ[ℤ] ℤ :=
  powerCoeff 1 - (2 : ℤ) • powerCoeff 2 + (4 : ℤ) • powerCoeff 3

/-- The constant coefficient in the basis used by the paper. -/
noncomputable def constCoeff : Order →ₗ[ℤ] ℤ := powerCoeff 0

@[simp] theorem constCoeff_intCast (n : ℤ) : constCoeff n = n := by
  simp [constCoeff]

@[simp] theorem constCoeff_alpha : constCoeff alpha = 0 := by
  norm_num [constCoeff, powerCoeff_alpha]

@[simp] theorem alphaCoeff_intCast (n : ℤ) : alphaCoeff n = 0 := by
  norm_num [alphaCoeff]

@[simp] theorem betaCoeff_intCast (n : ℤ) : betaCoeff n = 0 := by
  norm_num [betaCoeff, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]

@[simp] theorem gammaCoeff_intCast (n : ℤ) : gammaCoeff n = 0 := by
  norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]

@[simp] theorem alphaCoeff_alpha : alphaCoeff alpha = 1 := by
  norm_num [alphaCoeff, powerCoeff_alpha]

@[simp] theorem betaCoeff_alpha : betaCoeff alpha = 0 := by
  norm_num [betaCoeff, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul, powerCoeff_alpha]

@[simp] theorem gammaCoeff_alpha : gammaCoeff alpha = 0 := by
  norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    zsmul_eq_mul, powerCoeff_alpha]

@[simp] theorem betaCoeff_beta : betaCoeff beta = 1 := by
  norm_num [betaCoeff, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul, powerCoeff_beta]

@[simp] theorem gammaCoeff_beta : gammaCoeff beta = 0 := by
  norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    zsmul_eq_mul, powerCoeff_beta]

@[simp] theorem betaCoeff_gamma : betaCoeff gamma = 0 := by
  norm_num [betaCoeff, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
    show powerCoeff 2 gamma = 0 by simpa using powerCoeff_pow 1 2 (by decide),
    show powerCoeff 3 gamma = 0 by simpa using powerCoeff_pow 1 3 (by decide)]

@[simp] theorem gammaCoeff_gamma : gammaCoeff gamma = 1 := by
  norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    zsmul_eq_mul,
    show powerCoeff 1 gamma = 1 by simpa using powerCoeff_pow 1 1 (by decide),
    show powerCoeff 2 gamma = 0 by simpa using powerCoeff_pow 1 2 (by decide),
    show powerCoeff 3 gamma = 0 by simpa using powerCoeff_pow 1 3 (by decide)]

end HaiWalsh.IndexTwoQuartic
