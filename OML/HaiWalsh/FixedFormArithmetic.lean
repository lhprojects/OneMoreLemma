import OML.HaiWalsh.ZeroShiftRadical
import Mathlib.Analysis.Polynomial.Basic

/-! Arithmetic estimates for a fixed integral model of a marked Belyi polynomial. -/

namespace HaiWalsh

open Polynomial Real UniqueFactorizationMonoid Filter
open scoped Polynomial Topology

/-- Apply ordinary abc after dividing the three terms by their common gcd. -/
theorem ordinaryABC_with_gcd {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K)
    (habc : OrdinaryABC δ K) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b : ℤ) : ℝ) ≤
      ((a : ℝ) * K) * ((radical (a * b * (a + b)).natAbs : ℕ) : ℝ) ^ (1 + δ) := by
  let g : ℕ := a.gcd b
  have hg : 0 < g := by
    dsimp [g]
    exact Int.gcd_pos_of_ne_zero_left b ha.ne'
  obtain ⟨a', b', hgcd, hea, heb⟩ := Int.exists_gcd_one hg
  change a = a' * (g : ℤ) at hea
  change b = b' * (g : ℤ) at heb
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have ha' : 0 < a' := by
    apply pos_of_mul_pos_left (b := (g : ℤ)) _ hgZ.le
    change 0 < a' * (g : ℤ)
    rwa [← hea]
  have hb' : 0 < b' := by
    apply pos_of_mul_pos_left (b := (g : ℤ)) _ hgZ.le
    change 0 < b' * (g : ℤ)
    rwa [← heb]
  have hc : a + b = (a' + b') * (g : ℤ) := by rw [hea, heb, add_mul]
  have hdiv : a' * b' * (a' + b') ∣ a * b * (a + b) := by
    refine ⟨(g : ℤ) ^ 3, ?_⟩
    rw [hc, hea, heb]
    ring
  have hn : (a * b * (a + b)).natAbs ≠ 0 :=
    (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (add_pos ha hb).ne')).ne'
  have hradN := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical
    (Int.natAbs_dvd_natAbs.mpr hdiv) hn)
  have hrad : ((radical (a' * b' * (a' + b')).natAbs : ℕ) : ℝ) ≤
      (radical (a * b * (a + b)).natAbs : ℕ) := by exact_mod_cast hradN
  have hpow := rpow_le_rpow (by positivity) hrad (by linarith : 0 ≤ 1 + δ)
  have hbound := (habc a' b' (a' + b') ha' hb' rfl (Int.isCoprime_iff_gcd_eq_one.mpr hgcd)).trans
    (mul_le_mul_of_nonneg_left hpow hK.le)
  have hgle : (g : ℝ) ≤ a := by
    have hgcd : (g : ℤ) ∣ a := Int.gcd_dvd_left ..
    exact_mod_cast Int.le_of_dvd ha hgcd
  have hgr : (0 : ℝ) ≤ g := by positivity
  conv_lhs => rw [hc, Int.cast_mul, Int.cast_natCast, mul_comm (↑(a' + b') : ℝ)]
  calc
    _ ≤ (g : ℝ) * (K * ((radical (a * b * (a + b)).natAbs : ℕ) : ℝ) ^ (1 + δ)) :=
      mul_le_mul_of_nonneg_left hbound hgr
    _ ≤ (a : ℝ) * (K * ((radical (a * b * (a + b)).natAbs : ℕ) : ℝ) ^ (1 + δ)) :=
      mul_le_mul_of_nonneg_right hgle (by positivity)
    _ = _ := by ring

/-- Polynomial evaluation divided by the leading monomial has its expected
limit. We state it for real evaluations of an integral polynomial. -/
private theorem polynomial_ratio_limit (p : ℤ[X]) (hp : p ≠ 0) :
    Tendsto (fun t : ℝ => (p.map (Int.castRingHom ℝ)).eval t / t ^ p.natDegree)
      atTop (𝓝 (p.leadingCoeff : ℝ)) := by
  let P := p.map (Int.castRingHom ℝ)
  let Q : ℝ[X] := X ^ p.natDegree
  have hdeg : P.degree = Q.degree := by
    dsimp [P, Q]
    rw [degree_map_eq_of_injective (Int.cast_injective (α := ℝ)), degree_X_pow, degree_eq_natDegree hp]
  have h := div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q hdeg
  simpa [P, Q, leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective] using h

/-- A nonzero integral polynomial has an upper bound by a constant times its
leading monomial, and a positive leading coefficient gives a lower bound. -/
theorem integral_polynomial_upper_growth (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ B T : ℝ, 0 < B ∧ ∀ t : ℤ, T ≤ (t : ℝ) → 1 ≤ t →
      (|p.eval t| : ℤ) ≤ B * (t : ℝ) ^ p.natDegree := by
  have h := (continuous_abs.tendsto (p.leadingCoeff : ℝ)).comp (polynomial_ratio_limit p hp)
  have he := h.eventually (gt_mem_nhds (show |(p.leadingCoeff : ℝ)| < |(p.leadingCoeff : ℝ)| + 1 by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  refine ⟨|(p.leadingCoeff : ℝ)| + 1, T, by positivity, ?_⟩
  intro t ht ht1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have h := hT _ ht
  change |(p.map (Int.castRingHom ℝ)).eval (t : ℝ) / (t : ℝ) ^ p.natDegree| < _ at h
  rw [abs_div, abs_of_pos (pow_pos ht0 _)] at h
  rw [Int.cast_abs]
  have hEval := eval_intCast_map (Int.castRingHom ℝ) p t
  change (p.map (Int.castRingHom ℝ)).eval (t : ℝ) = ((p.eval t : ℤ) : ℝ) at hEval
  rw [hEval] at h
  exact ((div_lt_iff₀ (pow_pos ht0 _)).mp h).le

theorem integral_polynomial_lower_growth (p : ℤ[X]) (hp : 0 < p.leadingCoeff) :
    ∃ B T : ℝ, 0 < B ∧ ∀ t : ℤ, T ≤ (t : ℝ) → 1 ≤ t →
      B * (t : ℝ) ^ p.natDegree ≤ p.eval t := by
  have hpR : (0 : ℝ) < p.leadingCoeff := by exact_mod_cast hp
  have he := (polynomial_ratio_limit p (leadingCoeff_ne_zero.mp hp.ne')).eventually
    (lt_mem_nhds (show (p.leadingCoeff : ℝ) / 2 < p.leadingCoeff by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  refine ⟨(p.leadingCoeff : ℝ) / 2, T, by positivity, ?_⟩
  intro t ht ht1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have h := hT _ ht
  change (p.leadingCoeff : ℝ) / 2 < (p.map (Int.castRingHom ℝ)).eval (t : ℝ) /
    (t : ℝ) ^ p.natDegree at h
  have hEval := eval_intCast_map (Int.castRingHom ℝ) p t
  change (p.map (Int.castRingHom ℝ)).eval (t : ℝ) = ((p.eval t : ℤ) : ℝ) at hEval
  rw [hEval] at h
  exact ((lt_div_iff₀ (pow_pos ht0 _)).mp h).le

/-- The arithmetic part of the fixed-form consequence. The Belyi
polynomial has denominator `d` and extra marked factor `Q`. -/
theorem fixed_form_estimate_of_integral_belyi_data
    (habc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ OrdinaryABC δ K)
    {p A Q : ℤ[X]} {d c : ℤ} {m : ℕ} {η : ℝ} (hη : 0 < η)
    (hd : 0 < d) (hc : c ≠ 0) (hA : 0 < A.leadingCoeff) (hAn : 0 < A.natDegree)
    (hQ : Q ≠ 0) (hdegree : p.natDegree + Q.natDegree = A.natDegree + 1)
    (hdiv : A * (A - C d) ∣ C c * (p * Q) ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ FixedFormEstimate p η C := by
  let δ : ℝ := η / ((A.natDegree : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hABC⟩ := habc δ hδ
  obtain ⟨L, T₁, hL, hAlower⟩ := integral_polynomial_lower_growth A hA
  obtain ⟨U, T₂, hU, hQupper⟩ := integral_polynomial_upper_growth Q hQ
  have hQmap : Q.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hQ
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1
    (Polynomial.eventually_atTop_not_isRoot (Q.map (Int.castRingHom ℝ)) hQmap)
  let T : ℝ := max 1 (max T₁ (max T₂ (max T₃ (((d : ℝ) + 1) / L))))
  let F : ℝ := (d : ℝ) * (c.natAbs : ℝ) * U
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcR : (0 : ℝ) < c.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hc)
  have hF : 0 < F := by dsimp [F]; positivity
  let C₁ := (log ((d : ℝ) * K) - log L) / (1 + δ) + log F
  let C₂ := max 0 ((p.natDegree : ℝ) - 1 - η) * log T
  let C₀ := max 0 (max C₁ C₂)
  refine ⟨C₀, le_max_left .., ?_⟩
  intro t ht hpt
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht0 : (0 : ℝ) < t := by linarith
  have htLog := log_nonneg ht1
  by_cases hT : T ≤ (t : ℝ)
  · have hT₁ : T₁ ≤ (t : ℝ) :=
      (le_max_left T₁ _).trans ((le_max_right 1 _).trans hT)
    have hT₂ : T₂ ≤ (t : ℝ) :=
      (le_max_left T₂ _).trans ((le_max_right T₁ _).trans ((le_max_right 1 _).trans hT))
    have htL : (d : ℝ) + 1 ≤ L * (t : ℝ) := by
      have hh := (le_max_right T₃ (((d : ℝ) + 1) / L)).trans
        ((le_max_right T₂ _).trans ((le_max_right T₁ _).trans ((le_max_right 1 _).trans hT)))
      rw [div_le_iff₀ hL, mul_comm] at hh
      exact hh
    have hlow := hAlower t hT₁ (by omega)
    have hupp := hQupper t hT₂ (by omega)
    have htp : (t : ℝ) ≤ (t : ℝ) ^ A.natDegree := by
      simpa using pow_le_pow_right₀ ht1 hAn
    have hAt : (d : ℝ) + 1 ≤ A.eval t :=
      htL.trans ((mul_le_mul_of_nonneg_left htp hL.le).trans hlow)
    have hAtZ : d < A.eval t := by
      exact_mod_cast (show (d : ℝ) < A.eval t by linarith)
    have hAt0 : 0 < A.eval t := hd.trans hAtZ
    let V := p.eval t
    let W := Q.eval t
    let H := A.eval t - d
    have hH : 0 < H := sub_pos.mpr hAtZ
    have hsum : d + H = A.eval t := by dsimp [H]; ring
    have hABCb := ordinaryABC_with_gcd hδ.le hK hABC hd hH
    rw [hsum] at hABCb
    have hnum : A.eval t * H ∣ c * (V * W) ^ m := by
      simpa only [H, V, W, eval_mul, eval_sub, eval_C, eval_pow] using (eval_dvd (x := t) hdiv)
    have hWne : W ≠ 0 := by
      intro hzero
      apply hT₃ (t : ℝ) ((le_max_left T₃ _).trans
        ((le_max_right T₂ _).trans ((le_max_right T₁ _).trans ((le_max_right 1 _).trans hT))))
      change (Q.map (Int.castRingHom ℝ)).eval (t : ℝ) = 0
      rw [eval_intCast_map]
      simpa [W] using (congrArg (Int.castRingHom ℝ) hzero)
    have hn0 : c * (V * W) ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (mul_ne_zero hpt hWne))
    have hradN : radical (d * H * A.eval t).natAbs ≤
        d.natAbs * c.natAbs * radical V.natAbs * W.natAbs := by
      have hN := radical_dvd_radical (Int.natAbs_dvd_natAbs.mpr
        (show d * H * A.eval t ∣ d * (c * (V * W) ^ m) by
          rw [mul_assoc, mul_comm H]; exact mul_dvd_mul_left d hnum))
        (Int.natAbs_ne_zero.mpr (mul_ne_zero hd.ne' hn0))
      simp only [Int.natAbs_mul, Int.natAbs_pow] at hN
      have hpow : radical ((V.natAbs * W.natAbs) ^ m) ≤ radical (V.natAbs * W.natAbs) :=
        Nat.le_of_dvd (Nat.radical_pos _) radical_pow_dvd
      have hW0 : W.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hWne
      have hW := (Nat.radical_le_self_iff.mpr hW0)
      calc
        _ ≤ radical (d.natAbs * (c.natAbs * (V.natAbs * W.natAbs) ^ m)) := by
          simpa only [Int.natAbs_mul] using Nat.le_of_dvd (Nat.radical_pos _) hN
        _ ≤ radical d.natAbs *
            (radical c.natAbs * radical ((V.natAbs * W.natAbs) ^ m)) :=
          nat_radical_mul_le.trans (Nat.mul_le_mul_left _ nat_radical_mul_le)
        _ ≤ d.natAbs * (c.natAbs * (radical V.natAbs * W.natAbs)) :=
          Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hd.ne'))
            (Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hc))
              (hpow.trans (nat_radical_mul_le.trans (Nat.mul_le_mul_left _ hW))))
        _ = _ := by ring
    have hRadR : ((radical (d * H * A.eval t).natAbs : ℕ) : ℝ) ≤
        F * (radical V.natAbs : ℕ) * (t : ℝ) ^ Q.natDegree := by
      have hNat : ((radical (d * H * A.eval t).natAbs : ℕ) : ℝ) ≤
          (d.natAbs : ℝ) * c.natAbs * (radical V.natAbs : ℕ) * W.natAbs := by exact_mod_cast hradN
      rw [show (d.natAbs : ℝ) = d by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd.le],
        show (W.natAbs : ℝ) = (|W| : ℤ) by rw [← Int.cast_natCast, Int.natCast_natAbs]] at hNat
      refine hNat.trans ?_
      dsimp [F]
      calc
        _ ≤ (d : ℝ) * c.natAbs * (radical V.natAbs : ℕ) * (U * (t : ℝ) ^ Q.natDegree) :=
          mul_le_mul_of_nonneg_left hupp (by positivity)
        _ = _ := by ring
    have hPow := rpow_le_rpow (by positivity) hRadR (by linarith : 0 ≤ 1 + δ)
    have hUpper := hABCb.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
    have hLog := log_le_log (show 0 < L * (t : ℝ) ^ A.natDegree by positivity) (hlow.trans hUpper)
    have hRadPos : 0 < ((radical V.natAbs : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos _
    rw [log_mul hL.ne' (by positivity), log_pow, log_mul (by positivity) (by positivity),
      log_rpow (by positivity),
      log_mul (mul_ne_zero hF.ne' hRadPos.ne') (pow_pos ht0 _).ne',
      log_mul hF.ne' hRadPos.ne', log_pow] at hLog
    have hdq : (p.natDegree : ℝ) + Q.natDegree = (A.natDegree : ℝ) + 1 := by exact_mod_cast hdegree
    have hδd : δ * (A.natDegree : ℝ) ≤ η := by
      have h : δ * ((A.natDegree : ℝ) + 1) = η :=
        div_mul_cancel₀ _ (by positivity)
      linarith only [h, hδ]
    have hcoef : ((p.natDegree : ℝ) - 1 - η + Q.natDegree) * (1 + δ) ≤ (A.natDegree : ℝ) := by
      have h : (p.natDegree : ℝ) - 1 - η + Q.natDegree = (A.natDegree : ℝ) - η := by
        linarith only [hdq]
      rw [h]
      nlinarith only [hδd, mul_nonneg hη.le hδ.le]
    have hcoefLog := mul_le_mul_of_nonneg_right hcoef htLog
    have htδ : 0 < 1 + δ := by linarith
    have hC : (1 + δ) * C₁ = log ((d : ℝ) * K) - log L + (1 + δ) * log F := by
      dsimp [C₁]
      rw [mul_add, mul_div_cancel₀ _ htδ.ne']
    have hvlog : ((p.natDegree : ℝ) - 1 - η) * log (t : ℝ) ≤ log ((radical V.natAbs : ℕ) : ℝ) + C₁ := by
      apply le_of_mul_le_mul_left _ htδ
      nlinarith only [hLog, hcoefLog, hC]
    exact hvlog.trans (add_le_add_right ((le_max_left C₁ C₂).trans (le_max_right 0 _)) _)
  · have hlogT := log_le_log ht0 (le_of_not_ge hT)
    have hle := mul_le_mul_of_nonneg_right
      (le_max_right 0 ((p.natDegree : ℝ) - 1 - η)) htLog
    have hC := hle.trans (mul_le_mul_of_nonneg_left hlogT (le_max_left ..))
    have hr : 0 ≤ log ((radical (p.eval t).natAbs : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast Nat.radical_pos (p.eval t).natAbs)
    exact hC.trans ((le_max_right C₁ C₂).trans ((le_max_right 0 _).trans (le_add_of_nonneg_left hr)))

end HaiWalsh
