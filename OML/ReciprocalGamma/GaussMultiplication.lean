import OML.ReciprocalGamma.GammaRelations
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Gauss multiplication on the positive reals, from the Bohr-Mollerup characterization. -/

noncomputable section
namespace ReciprocalGamma
open Real Set

private theorem product_add_one {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    gammaProduct m (s + 1) = (s / m) * gammaProduct m s := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let f (j : ℕ) := Real.Gamma ((s + j) / m)
  have hshift : gammaProduct m (s + 1) * f 0 = gammaProduct m s * f m := by
    calc
      _ = (∏ j ∈ Finset.range m, f (j + 1)) * f 0 := by
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        dsimp [f]
        push_cast
        ring_nf
      _ = ∏ j ∈ Finset.range (m + 1), f j := (Finset.prod_range_succ' f m).symm
      _ = _ := Finset.prod_range_succ f m
  have hf : f m = (s / m) * f 0 := by
    simp only [f, Nat.cast_zero, add_div, div_self hmR.ne', zero_div, add_zero]
    exact Real.Gamma_add_one (div_pos hs hmR).ne'
  rw [hf] at hshift
  have h₀ : f 0 ≠ 0 := (Real.Gamma_pos_of_pos (by simpa using div_pos hs hmR)).ne'
  exact mul_right_cancel₀ h₀ (by simpa only [mul_assoc, mul_left_comm] using hshift)

private def normalizedProduct (m : ℕ) (s : ℝ) : ℝ :=
  gammaProduct m s * (m : ℝ) ^ (s - 1) / gammaProduct m 1

private theorem normalizedProduct_pos {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    0 < normalizedProduct m s := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  exact div_pos (mul_pos (gammaProduct_pos hm hs) (Real.rpow_pos_of_pos hmR _))
    (gammaProduct_pos hm one_pos)

private theorem normalizedProduct_add_one {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    normalizedProduct m (s + 1) = s * normalizedProduct m s := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [normalizedProduct, normalizedProduct, product_add_one hm hs,
    show s + 1 - 1 = (s - 1) + 1 by ring, Real.rpow_add hmR, Real.rpow_one]
  field_simp

private theorem affine_logGamma {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun s => Real.log (Real.Gamma ((s + j) / m))) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (x + (j : ℝ)) / m ∈ Ioi (0 : ℝ) := div_pos (add_pos_of_pos_of_nonneg hx (by positivity)) hmR
  have hy' : (y + (j : ℝ)) / m ∈ Ioi (0 : ℝ) := div_pos (add_pos_of_pos_of_nonneg hy (by positivity)) hmR
  have he : a * ((x + (j : ℝ)) / m) + b * ((y + j) / m) = (a * x + b * y + j) / m := by
    field_simp
    linear_combination ↑j * hab
  simpa only [smul_eq_mul, Function.comp_apply, he] using convexOn_log_Gamma.2 hx' hy' ha hb hab

private theorem normalizedProduct_log_convex {m : ℕ} (hm : 0 < m) :
    ConvexOn ℝ (Ioi 0) (Real.log ∘ normalizedProduct m) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum (t : Finset ℕ) :
      ConvexOn ℝ (Ioi 0) (fun s => ∑ j ∈ t, Real.log (Real.Gamma ((s + j) / m))) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using convexOn_const (c := (0 : ℝ)) (convex_Ioi (0 : ℝ))
    | insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (affine_logGamma hm j).add ih
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlin : ConvexOn ℝ (Ioi 0) (fun s : ℝ => Real.log (m : ℝ) * s) :=
    (convexOn_id (convex_Ioi (0 : ℝ))).smul hlog
  refine (((hsum (Finset.range m)).add hlin).add_const
    (- Real.log (m : ℝ) - Real.log (gammaProduct m 1))).congr ?_
  intro s hs
  have hp := (gammaProduct_pos hm hs).ne'
  have hp₁ := (gammaProduct_pos hm one_pos).ne'
  have hpow := (Real.rpow_pos_of_pos hmR (s - 1)).ne'
  simp only [Pi.add_apply, Function.comp_apply, normalizedProduct, Real.log_div (mul_ne_zero hp hpow) hp₁,
    Real.log_mul hp hpow, Real.log_rpow hmR]
  have hlogProd : Real.log (gammaProduct m s) =
      ∑ j ∈ Finset.range m, Real.log (Real.Gamma ((s + j) / m)) := by
    apply Real.log_prod
    intro j _
    exact (Real.Gamma_pos_of_pos (div_pos (add_pos_of_pos_of_nonneg hs (by positivity)) hmR)).ne'
  rw [hlogProd]
  ring

theorem gaussMultiplication : GaussMultiplication := by
  intro m hm s hs
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbase := (gammaProduct_pos hm one_pos).ne'
  have h₁ : normalizedProduct m 1 = 1 := by simp [normalizedProduct, hbase]
  have he := Real.eq_Gamma_of_log_convex (normalizedProduct_log_convex hm)
    (normalizedProduct_add_one hm) (normalizedProduct_pos hm) h₁ hs
  have he' : gammaProduct m s * (m : ℝ) ^ (s - 1) = Real.Gamma s * gammaProduct m 1 :=
    (div_eq_iff hbase).mp he
  calc
    gammaProduct m s = (Real.Gamma s * gammaProduct m 1) / (m : ℝ) ^ (s - 1) :=
      (eq_div_iff (Real.rpow_pos_of_pos hmR _).ne').mpr he'
    _ = _ := by
      rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hmR.le, div_eq_mul_inv]
      ring

end ReciprocalGamma
