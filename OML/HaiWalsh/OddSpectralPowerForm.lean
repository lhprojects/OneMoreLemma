import OML.HaiWalsh.OddSpectralAssembly

/-! The exact Pell index in the real-power statement of the Appendix G bound. -/

namespace HaiWalsh

open Real

/-- The real power and the two Pell recurrence coordinates correspond at
each index. -/
theorem spectral_pell_power_coordinates {y r : ℝ} (hr : r^2 = y^2+1) (m : ℕ) :
    (y+r)^(2*m) = T y m+V y m*r := by
  induction m with
  | zero => simp
  | succ m hm =>
    have H : (y+r)^2 = 2*y^2+1+2*y*r := by linear_combination hr
    rw [show 2*(m+1) = 2*m+2 by omega, pow_add, hm, H, T_succ, V_succ]
    linear_combination (2*y*V y m)*hr

private theorem spectral_pell_cast_V (y : ℤ) (m : ℕ) : (↑(V y m) : ℝ) = V (y : ℝ) m :=
  map_W (Int.castRingHom ℝ) y (2*m)

private theorem spectral_pell_cast_T (y : ℤ) (m : ℕ) : (↑(T y m) : ℝ) = T (y : ℝ) m := by
  unfold T
  push_cast
  have hW : (↑(W y (2*m+1)) : ℝ) = W (y : ℝ) (2*m+1) :=
    map_W (Int.castRingHom ℝ) y (2*m+1)
  rw [hW, spectral_pell_cast_V]

/-- The real Pell power identity identifies the same index in the
coefficient recurrence. -/
theorem odd_spectral_recurrence_of_power {x y z s : ℤ} {m k : ℕ}
    (hx : 1 < x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s = -1 ∨ s = 1)
    (hPell : x^2-1 = (y^2+1)*(z^k+s)^2)
    (hpower : spectralPellUnit x y (↑(z^k+s) : ℝ) =
      ((y : ℝ)+sqrt ((y : ℝ)^2+1))^(2*m)) :
    z^k+s = V y m := by
  have hv : 0 ≤ z^k+s := by
    have H := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) hz k
    rw [one_pow] at H
    rcases hs with rfl | rfl <;> omega
  let sol := Pell.Solution₁.mk (d := y^2+1) x (z^k+s) (by linarith only [hPell])
  obtain ⟨n, hn⟩ := (fundamental_isFundamental (by omega : 0 < y)).eq_pow_of_nonneg
    (a := sol) (by simpa [sol] using (show 0 < x by omega)) (by simpa [sol] using hv)
  have hnX : x = T y n :=
    (congrArg Pell.Solution₁.x hn).trans (fundamental_pow y n).1
  have hnV : z^k+s = V y n :=
    (congrArg Pell.Solution₁.y hn).trans (fundamental_pow y n).2
  have hr : (sqrt ((y : ℝ)^2+1))^2 = (y : ℝ)^2+1 := sq_sqrt (by positivity)
  have hEq : spectralPellUnit x y (↑(z^k+s) : ℝ) =
      ((y : ℝ)+sqrt ((y : ℝ)^2+1))^(2*n) := by
    rw [spectralPellUnit, hnX, hnV, spectral_pell_cast_T, spectral_pell_cast_V,
      spectral_pell_power_coordinates hr]
  have hbase : 1 < (y : ℝ)+sqrt ((y : ℝ)^2+1) := by
    have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith only [hy', show (0 : ℝ) < sqrt ((y : ℝ)^2+1) by positivity]
  have hnm := pow_right_injective₀ (zero_lt_one.trans hbase) hbase.ne' (hEq.symm.trans hpower)
  have hnm' : n = m := by omega
  simpa only [hnm'] using hnV

/-- Appendix G in the exact real-power form used by the paper. -/
theorem odd_spectral_index_bound_of_power {cost : ℝ} (hcost : cost < 1.589)
    (hsums : HasOddSpectralLocalSums (oddSpectralExactCoefficients cost))
    (hfinite : OddIndexPerfectPowerExclusion) {x y z s : ℤ} {m k : ℕ}
    (hx : 1 < x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s = -1 ∨ s = 1) (hk : 3 ≤ k)
    (hPell : x^2-1 = (y^2+1)*(z^k+s)^2)
    (hpower : spectralPellUnit x y (↑(z^k+s) : ℝ) =
      ((y : ℝ)+sqrt ((y : ℝ)^2+1))^(2*m)) :
    m ≤ 16 :=
  odd_index_bound_of_exact_local_sums hcost hsums hfinite hx hy hz hs hk hPell
    (odd_spectral_recurrence_of_power hx hy hz hs hPell hpower)

end HaiWalsh
