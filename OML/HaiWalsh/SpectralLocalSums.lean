import OML.HaiWalsh.SpectralIndexCutoffs
import OML.HaiWalsh.SpectralPellQuantities

/-! Summing the local spectral estimates into the index inequality. -/

namespace HaiWalsh

open Real

/-- The allowance for the summed first coefficients before subtracting the
contribution of the differents. -/
noncomputable def spectralFirstCoefficientAllowance (y : ℝ) : ℝ :=
  log ((y^2+1)*(y^2+2))/2 + 2*log 2 + log 15

theorem spectralFirstCoefficientAllowance_eq {y : ℝ} (hy : 0 < y) :
    spectralFirstCoefficientAllowance y =
      2*log (2*y) + log 15 + log ((1+y⁻¹^2)*(1+2*y⁻¹^2))/2 := by
  have he : (y^2+1)*(y^2+2) = y^4*((1+y⁻¹^2)*(1+2*y⁻¹^2)) := by
    field_simp
  unfold spectralFirstCoefficientAllowance
  rw [he, log_mul (by positivity) (by positivity), log_pow,
    log_mul (x := (2 : ℝ)) (y := y) (by norm_num) (ne_of_gt hy)]
  norm_num
  ring

private theorem spectral_discriminant_log_lower {y : ℝ} (hy : 0 < y) :
    2*log (2*y)-log 40 ≤ log ((y^2+1)/10) := by
  have h := log_le_log (by positivity : 0 < y^2/10)
    (show y^2/10 ≤ (y^2+1)/10 by linarith)
  have he : log 40 = 2*log 2 + log 10 := by
    rw [← show (2 : ℝ)^2*10 = 40 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [log_div (by positivity) (by norm_num), log_pow] at h
  rw [log_mul (by norm_num) (ne_of_gt hy), he]
  norm_num at h
  linarith only [h]

/-- The scalar sums appearing in the spectral upper bound and the local
lower bound. The two bounds and the cost identity are explicit inputs. -/
structure SpectralLocalSums (a : SpectralIndexCoefficients) (y v z u : ℝ) where
  pivotSum : ℝ
  scalarContact : ℝ
  differentSum : ℝ
  archimedeanDiagonal : ℝ
  archimedeanReflection : ℝ
  different_eq : differentSum = log 1125/4
  cost_eq : a.cost =
    (archimedeanDiagonal+archimedeanReflection+scalarContact)/2 +
      (a.totalMass-2*a.secondOrderMass)*log 1125/16
  upper : pivotSum - scalarContact/2 - differentSum*(a.totalMass+2*a.secondOrderMass)/4 ≤
    a.heightMass/60 * log u + (∑ k ∈ spectralEmbeddings, a.mass k*(2/v)^((k : ℝ)/15))/2 +
      (archimedeanDiagonal+archimedeanReflection)/2
  lower : a.gain/2*log z + a.discriminantGain/8*log ((y^2+1)/10) +
    a.frobeniusGain+a.gainTwo+a.gainThree+a.gainFive -
      a.secondOrderMass*(spectralFirstCoefficientAllowance y-differentSum) ≤ pivotSum

/-- Summing the spectral upper bound and the local lower bound gives the
index inequality after the Pell logarithmic estimates are substituted. -/
theorem spectral_index_inequality_of_local_sums
    {a : SpectralIndexCoefficients} {y v z u : ℝ}
    (hy : 0 < y) (hv : 1 < v) (hG : 0 ≤ a.gain) (hD : 0 ≤ a.discriminantGain)
    (hH : 0 ≤ a.heightMass) (S : SpectralLocalSums a y v z u)
    (hu : log u ≤ log v + log (2*y) + log (1+1/(2*y^2)))
    (hz : log (v-1)/2 ≤ log z) : a.IndexInequality y v := by
  have hc : a.cost =
      (S.archimedeanDiagonal+S.archimedeanReflection+S.scalarContact)/2 +
        (a.totalMass-2*a.secondOrderMass)*S.differentSum/4 := by
    rw [S.cost_eq, S.different_eq]
    ring
  have hupper := S.upper
  have hlower := S.lower
  rw [spectralFirstCoefficientAllowance_eq hy] at hlower
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ a.heightMass/60 by positivity)
  have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ a.gain/2 by positivity)
  have hD' := mul_le_mul_of_nonneg_left (spectral_discriminant_log_lower hy)
    (show 0 ≤ a.discriminantGain/8 by positivity)
  have hvpos : 0 < v := by linarith
  have hv₁ : 0 < v-1 := by linarith
  have hvrel : log (v/(v-1)) = log v-log (v-1) := log_div (ne_of_gt hvpos) (ne_of_gt hv₁)
  unfold SpectralIndexCoefficients.IndexInequality SpectralIndexCoefficients.logCoefficient
    SpectralIndexCoefficients.parameterCoefficient SpectralIndexCoefficients.constantTerm
    SpectralIndexCoefficients.error
  rw [hc, hvrel]
  linarith only [hupper, hlower, hu', hz', hD']

/-- The summed spectral estimates give the exact index inequality for the
quantities of a Hai–Walsh solution. -/
theorem haiWalsh_spectral_index_inequality_of_local_sums
    {a : SpectralIndexCoefficients} (ha : a.Enclosures)
    {x y z s : ℤ} {m : ℕ} (h : IsSolution x y z s) (hm : 0 < m)
    (hv : z^2+s = V y m)
    (S : SpectralLocalSums a y (↑(z^2+s) : ℝ) z
      (spectralPellUnit x y (↑(z^2+s) : ℝ))) :
    a.IndexInequality y (↑(z^2+s) : ℝ) := by
  have hy : 1 ≤ y := by have := h.2.1; omega
  have hv₂ : 2*y ≤ z^2+s := by
    have hh := V_growth (show 0 ≤ y by omega) hm
    rw [← hv] at hh
    have hpow : 2*y ≤ (2*y)^(2*m-1) := by
      have hbase : 1 ≤ 2*y := by omega
      simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ 2*m-1 by omega)
    exact hpow.trans hh
  have he : (x : ℝ)^2-1 = ((y : ℝ)^2+1)*(↑(z^2+s) : ℝ)^2 := by
    exact_mod_cast h.2.2.2.2
  have hs : s ≤ 1 := by have := h.2.2.2.1; omega
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hv₂' : (2 : ℝ)*y ≤ (↑(z^2+s) : ℝ) := by exact_mod_cast hv₂
  have hx : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by have := h.1; omega)
  have hy' : (0 : ℝ) < y := by exact_mod_cast h.2.1
  have hv' : (2 : ℝ) ≤ (↑(z^2+s) : ℝ) := by exact_mod_cast (show 2 ≤ z^2+s by omega)
  have hvrel : (↑(z^2+s) : ℝ) = (z : ℝ)^2+s := by push_cast; rfl
  obtain ⟨hu, hz, _⟩ := spectral_pell_log_bounds hx hy' hv₂' hv' he hvrel hs'
  exact spectral_index_inequality_of_local_sums hy' (by linarith)
    (by linarith only [ha.gain_gt]) (by linarith only [ha.discriminantGain_gt])
    (by linarith only [ha.heightMass_gt]) S hu hz

/-- The uniform index bound and finite-interval classification from the
spectral local sums and the computed finite range. -/
theorem haiWalsh_spectral_bound_of_local_sums
    {a : SpectralIndexCoefficients} (ha : a.Enclosures)
    {x y z s : ℤ} {m : ℕ} (h : IsSolution x y z s) (hm : 0 < m)
    (hv : z^2+s = V y m)
    (hsums : 24 ≤ m → SpectralLocalSums a y (↑(z^2+s) : ℝ) z
      (spectralPellUnit x y (↑(z^2+s) : ℝ)))
    (hsmall : y ≤ 1000000000 → 2 ≤ m → m ≤ 80 →
      m = 2 ∧ x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1) :
    m ≤ 23 ∧ (y ≤ 1000000000 → 2 ≤ m →
      m = 2 ∧ x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1) := by
  have hs (hlarge : 24 ≤ m) : a.IndexInequality y (↑(z^2+s) : ℝ) :=
    haiWalsh_spectral_index_inequality_of_local_sums ha h hm hv (hsums hlarge)
  have hbound := haiWalsh_index_bound_of_spectral ha h hm hv hs hsmall
  exact ⟨hbound, fun hy hm₂ => hsmall hy hm₂ (by omega)⟩

end HaiWalsh
