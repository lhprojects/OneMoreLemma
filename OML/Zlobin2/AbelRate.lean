import OML.Zlobin2.IntegralWords

namespace Zlobin2

open Filter
open scoped BigOperators Topology

theorem tendsto_one_sub_from_left :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (nhds 1) := nhdsWithin_le_nhds
    have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (1 : ℝ)) (nhds 1) := tendsto_const_nhds
    simpa only [sub_self] using h₁.sub h
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact sub_pos.mpr ht.2

/-- Split the Abel mean at the ceiling of `(1 - t)^(-1/2)`. The initial
segment uses a uniform bound, and the rest uses the outer-cutoff decay. -/
private theorem abel_mean_norm_bound (e : ℕ → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : ∀ n, ‖e n‖ ≤ D) (K : ℕ) (htail : ∀ n ≥ K, ‖e n‖ ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) :
    ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), ‖(1 - t) * ∑' n, e n * t ^ n‖ ≤
      (2 * D + C) * (1 - t) ^ (1 / 4 : ℝ) := by
  have hpow : Tendsto (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 2) : ℝ) < 0)).comp tendsto_one_sub_from_left
  filter_upwards [hpow.eventually_ge_atTop (K : ℝ),
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t hK ht
  let s := 1 - t
  let M := ⌈s ^ (-(1 / 2) : ℝ)⌉₊
  have htpos : 0 < t := ht.1
  have htlt : t < 1 := ht.2
  have hs : 0 < s := sub_pos.mpr ht.2
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith [ht.1]
  have hM : K ≤ M := by exact_mod_cast hK.trans (Nat.le_ceil (s ^ (-(1 / 2) : ℝ)))
  have hMle : (M : ℝ) ≤ s ^ (-(1 / 2) : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hs.le _)).le
  have hMt : s ^ (-(1 / 2) : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hgt : Summable (fun n : ℕ => t ^ n) := summable_geometric_of_norm_lt_one
    (by rw [Real.norm_of_nonneg htpos.le]; exact htlt)
  have hge (n : ℕ) : ‖e n * t ^ n‖ = ‖e n‖ * t ^ n := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le]
  have hsum : Summable (fun n : ℕ => ‖e n * t ^ n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hgt.mul_left D)
    intro n
    rw [hge]
    exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)
  have hhead : (∑ n ∈ Finset.range M, ‖e n * t ^ n‖) ≤ (M : ℝ) * D := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => D) ?_) (by simp [nsmul_eq_mul])
    intro n hn
    rw [hge]
    exact (mul_le_mul_of_nonneg_right (hbound n) (by positivity)).trans
      (mul_le_of_le_one_right hD (pow_le_one₀ ht.1.le ht.2.le))
  have htail' : (∑' n, ‖e (n + M) * t ^ (n + M)‖) ≤ (C * s ^ (1 / 4 : ℝ)) * s⁻¹ := by
    have H (n : ℕ) : ‖e (n + M) * t ^ (n + M)‖ ≤ (C * s ^ (1 / 4 : ℝ)) * t ^ n := by
      have hN : s ^ (-(1 / 2) : ℝ) ≤ ((n + M : ℕ) : ℝ) := hMt.trans (by exact_mod_cast (show M ≤ n + M by omega))
      have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _) hN
        (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
      rw [← Real.rpow_mul hs.le, show (-(1 / 2) : ℝ) * (-(1 / 2)) = 1 / 4 by norm_num] at hp
      have he := (htail (n + M) (by omega)).trans (mul_le_mul_of_nonneg_left hp hC)
      rw [hge, pow_add]
      apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2.le)
    refine (Summable.tsum_le_tsum H ((summable_nat_add_iff M).2 hsum)
      (hgt.mul_left (C * s ^ (1 / 4 : ℝ)))).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg ht.1.le])]
  have hr : s * (s ^ (-(1 / 2) : ℝ) + 1) ≤ 2 * s ^ (1 / 4 : ℝ) := by
    have hmul : s * s ^ (-(1 / 2) : ℝ) = s ^ (1 / 2 : ℝ) := by
      calc
        _ = s ^ (1 : ℝ) * s ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hs, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
    have he : s ≤ s ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one s]
      exact Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num)
    have he' : s ^ (1 / 2 : ℝ) ≤ s ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num)
    rw [mul_add, mul_one, hmul, two_mul]
    exact add_le_add he' he
  have hhead' : s * ((M : ℝ) * D) ≤ (2 * D) * s ^ (1 / 4 : ℝ) := by
    calc
      _ = (s * (M : ℝ)) * D := by ring
      _ ≤ (2 * s ^ (1 / 4 : ℝ)) * D :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hMle hs.le).trans hr) hD
      _ = _ := by ring
  rw [norm_mul, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) hs.le).trans ?_
  rw [← hsum.sum_add_tsum_nat_add M, mul_add]
  calc
    _ ≤ s * ((M : ℝ) * D) + s * ((C * s ^ (1 / 4 : ℝ)) * s⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left hhead hs.le) (mul_le_mul_of_nonneg_left htail' hs.le)
    _ ≤ _ := by
      rw [show s * ((C * s ^ (1 / 4 : ℝ)) * s⁻¹) = C * s ^ (1 / 4 : ℝ) by field_simp [hs.ne']]
      rw [add_mul]
      exact add_le_add_left hhead' _

private theorem outerPowerSeries_error_eq_abel (u : List Block) {t : ℝ} (ht : ‖t‖ < 1) :
    outerPowerSeries t u - outerCutoffValue u =
      (1 - t) * ∑' n, (outerCutoff n u - outerCutoffValue u) * t ^ n := by
  have hg := summable_geometric_of_norm_lt_one ht
  have hs := summable_cutoff_mul_geom u t ht
  have hnorm := hg.one_sub_mul_tsum_pow
  have hconst : (1 - t) * (outerCutoffValue u * ∑' n : ℕ, t ^ n) = outerCutoffValue u := by
    rw [mul_left_comm, hnorm, mul_one]
  have he (n : ℕ) : (outerCutoff n u - outerCutoffValue u) * t ^ n =
      outerCutoff n u * t ^ n - outerCutoffValue u * t ^ n := sub_mul _ _ _
  rw [outerPowerSeries_eq_abel u t ht]
  simp_rw [he]
  rw [hs.tsum_sub (hg.mul_left (outerCutoffValue u)), tsum_mul_left, mul_sub, hconst]
  congr 1
  congr 1
  apply tsum_congr
  intro n
  exact mul_comm _ _

/-- The Abel-mean endpoint error has the quarter-power bound of Appendix A. -/
theorem outerPowerSeries_tail (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      ‖outerPowerSeries t u - outerCutoffValue u‖ ≤ B * (1 - t) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, htail⟩ := outerCutoff_tail u hu
  obtain ⟨K, hK⟩ := eventually_atTop.mp htail
  let e (n : ℕ) := outerCutoff n u - outerCutoffValue u
  have he : Tendsto e atTop (nhds 0) := by
    simpa only [e, sub_self] using (tendsto_outerCutoffValue u hu).sub_const (outerCutoffValue u)
  obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto e he).exists_norm_le
  have hbound (n : ℕ) : ‖e n‖ ≤ D := hD (e n) (Set.mem_range_self n)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hbound 0)
  have h := abel_mean_norm_bound e C D hC hD₀ hbound K
    (fun n hn => by simpa only [e, norm_sub_rev] using hK n hn)
  refine ⟨2 * D + C, by positivity, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht ht'
  have hsmall : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht'.1.le]; exact ht'.2
  rwa [outerPowerSeries_error_eq_abel u hsmall]

theorem tendsto_log_pow_mul_endpoint_rpow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => (-Real.log (1 - t)) ^ n * (1 - t) ^ r)
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  have hlog := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero
  apply (hlog.comp tendsto_one_sub_from_left).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hnonneg : 0 ≤ 1 - t := by linarith [ht.2]
  have hlog' : Real.log (1 - t) ≤ 0 := Real.log_nonpos hnonneg (by linarith [ht.1])
  simp only [Function.comp_apply]
  rw [abs_of_nonpos hlog', Real.rpow_natCast, Real.rpow_neg hnonneg, div_inv_eq_mul]

/-- The Abel-mean endpoint error still tends to zero after multiplication by any
fixed power of the logarithmic divergence of the harmonic integral. -/
theorem tendsto_log_pow_mul_outerPowerSeries_error (u : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) (n : ℕ) :
    Tendsto (fun t => (-Real.log (1 - t)) ^ n * (outerPowerSeries t u - outerCutoffValue u))
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  obtain ⟨B, hB, htail⟩ := outerPowerSeries_tail u hu
  have hpow := tendsto_log_pow_mul_endpoint_rpow n (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlim : Tendsto (fun t : ℝ => B * ((-Real.log (1 - t)) ^ n * (1 - t) ^ (1 / 4 : ℝ)))
      (𝓝[<] (1 : ℝ)) (nhds 0) := by simpa only [mul_zero] using hpow.const_mul B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [htail, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht ht'
  have hl : 0 ≤ -Real.log (1 - t) := neg_nonneg.mpr (Real.log_nonpos
    (by linarith [ht'.2]) (by linarith [ht'.1]))
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hl n), mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg hl n)

/-- The logarithmic divergence of the harmonic integral is slower than the
cutoff error on the shuffle side of the mixed comparison. -/
theorem tendsto_log_mul_outerPowerSeries_error (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Tendsto (fun t => (-Real.log (1 - t)) * (outerPowerSeries t u - outerCutoffValue u))
      (𝓝[<] (1 : ℝ)) (nhds 0) := by
  simpa only [pow_one] using tendsto_log_pow_mul_outerPowerSeries_error u hu 1

end Zlobin2
