import OML.HaiWalsh.OddSpectralBound
import OML.HaiWalsh.OddSpectralLocalSums
import OML.HaiWalsh.OddSpectralExactCoefficients

/-! Assembly of the Appendix G index bound from the exact profile data. -/

namespace HaiWalsh

/-- The Appendix G local sums for the solutions in the range of its
spectral argument. -/
def HasOddSpectralLocalSums (a : SpectralIndexCoefficients) : Prop :=
  ∀ {x y z s : ℤ} {m k : ℕ}, 1 < x → 1 ≤ y → 1 ≤ z → (s = -1 ∨ s = 1) →
    3 ≤ k → 17 ≤ m → x^2-1 = (y^2+1)*(z^k+s)^2 → z^k+s = V y m →
    let v := (↑(z^k+s) : ℝ)
    Nonempty (OddSpectralLocalSums a y v z (spectralPellUnit x y v) k)

/-- Appendix G with its exact profile data, explicit combined cost check
and exact finite power exclusion. -/
theorem odd_index_bound_of_exact_local_sums {cost : ℝ} (hcost : cost < 1.589)
    (hsums : HasOddSpectralLocalSums (oddSpectralExactCoefficients cost))
    (hfinite : OddIndexPerfectPowerExclusion) {x y z s : ℤ} {m k : ℕ}
    (hx : 1 < x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s = -1 ∨ s = 1)
    (hk : 3 ≤ k) (hPell : x^2-1 = (y^2+1)*(z^k+s)^2) (hv : z^k+s = V y m) :
    m ≤ 16 := by
  have ha := odd_spectral_exact_coefficients_enclosures hcost
  refine odd_index_bound_of_spectral ha hfinite hy hz hs hk hv (fun hm => ?_)
  obtain ⟨S⟩ := hsums hx hy hz hs hk hm hPell hv
  have H := V_growth (show 0 ≤ y by omega) (show 0 < m by omega)
  rw [← hv] at H
  have hbase : 1 ≤ 2*y := by omega
  have hvY : 2*y ≤ z^k+s := by
    have H' := pow_le_pow_right₀ hbase (show 1 ≤ 2*m-1 by omega)
    rw [pow_one] at H'
    exact H'.trans H
  have hv₂ : 2 ≤ z^k+s := by omega
  let v : ℝ := ↑(z^k+s)
  have hvY' : (2 : ℝ)*y ≤ v := by
    dsimp [v]
    exact_mod_cast hvY
  have hv₂' : (2 : ℝ) ≤ v := by dsimp [v]; exact_mod_cast hv₂
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hy' : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hz' : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
  have hp : (x : ℝ)^2-1 = ((y : ℝ)^2+1)*v^2 := by
    dsimp [v]
    exact_mod_cast hPell
  have hshift : v = (z : ℝ)^k+s := by dsimp [v]; push_cast; rfl
  have hu := spectral_pell_unit_ratio hx' hy' hvY' hp
  have hvpos : 0 < v := by linarith
  have hupos : 0 < spectralPellUnit x y v := by unfold spectralPellUnit; positivity
  have hfold : 2*(y : ℝ)+1/y = 2*y*(1+1/(2*(y : ℝ)^2)) := by field_simp
  have hlogu := Real.log_le_log hupos ((div_le_iff₀ hvpos).mp hu)
  rw [hfold, mul_comm _ v, Real.log_mul hvpos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), ← add_assoc] at hlogu
  exact odd_spectral_index_inequality_of_local_sums hy' (by linarith) hz' ha S hlogu
    (odd_spectral_log_power_lower (by linarith) hs' hshift)

end HaiWalsh
