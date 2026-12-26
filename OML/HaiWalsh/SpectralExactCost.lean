import OML.HaiWalsh.SpectralArchimedeanKernels
import OML.HaiWalsh.SpectralExactCoefficients
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The finite expressions used for the cutoff cost in Appendix C. -/

namespace HaiWalsh

open Real

/-- The order profile expressed in the reciprocal frequency variable. -/
def spectralReciprocalProfile (k : ℕ) : List SpectralOrderInterval :=
  (spectralOrderProfile k).map (fun I => ⟨I.upper⁻¹, I.lower⁻¹, I.order⟩)

noncomputable def spectralSameMarkDiagonal (I : SpectralOrderInterval) : ℝ :=
  (I.order : ℝ)^2 * (spectralLogPrimitive I.upper - spectralLogPrimitive I.lower -
    spectralLogPrimitive ((I.upper : ℝ)-I.lower) -
    ((I.upper : ℝ)-I.lower)*(eulerMascheroniConstant+log (2*π)))

noncomputable def spectralSameMarkOffDiagonal (I J : SpectralOrderInterval) : ℝ :=
  (I.order : ℝ)*J.order *
    (spectralLogPrimitive ((J.upper : ℝ)-I.lower) + spectralLogPrimitive ((J.lower : ℝ)-I.upper) -
      spectralLogPrimitive ((J.upper : ℝ)-I.upper) - spectralLogPrimitive ((J.lower : ℝ)-I.lower))

noncomputable def spectralReflectionPair (I J : SpectralOrderInterval) : ℝ :=
  (I.order : ℝ)*J.order *
    (spectralLogPrimitive ((I.upper : ℝ)+J.upper) + spectralLogPrimitive ((I.lower : ℝ)+J.lower) -
      spectralLogPrimitive ((I.upper : ℝ)+J.lower) - spectralLogPrimitive ((I.lower : ℝ)+J.upper))

/-- The diagonal and off-diagonal same-mark terms for one reciprocal profile. -/
noncomputable def spectralSameMarkCostOfIntervals (L : List SpectralOrderInterval) : ℝ :=
  (L.map spectralSameMarkDiagonal).sum/2 -
    (L.map (fun I => ((L.filter (fun J => I.upper ≤ J.lower)).map
      (spectralSameMarkOffDiagonal I)).sum)).sum/2

/-- The positive reflection term for one reciprocal profile. -/
noncomputable def spectralReflectionCostOfIntervals (L : List SpectralOrderInterval) : ℝ :=
  (L.map (fun I => (L.map (spectralReflectionPair I)).sum)).sum/4

/-- The same-mark term, with each off-diagonal pair counted once. -/
noncomputable def spectralSameMarkCost : ℝ :=
  (∑ k ∈ spectralEmbeddings, ((spectralReciprocalProfile k).map spectralSameMarkDiagonal).sum)/2 -
    (∑ k ∈ spectralEmbeddings, ((spectralReciprocalProfile k).map (fun I =>
      ((spectralReciprocalProfile k).filter (fun J => I.upper ≤ J.lower) |>.map
        (spectralSameMarkOffDiagonal I)).sum)).sum)/2

/-- The reflection term on the positive branch. -/
noncomputable def spectralReflectionCost : ℝ :=
  (∑ k ∈ spectralEmbeddings, ((spectralReciprocalProfile k).map (fun I =>
    ((spectralReciprocalProfile k).map (spectralReflectionPair I)).sum)).sum)/4

/-- The ordinary and exceptional moduli for the component comparison. -/
def spectralScalarComponentModulus (p : ℕ) : ℕ :=
  if p = 3 then 5 else if p = 5 then 3 else 15

/-- The relative ramification used by the scalar comparisons. -/
def spectralScalarRamification (p : ℕ) : ℕ :=
  if p = 3 then 2 else if p = 5 then 4 else 1

/-- The reciprocal length of the common interval at the higher slot. -/
def spectralScalarOverlap (I J : SpectralOrderInterval) (q : ℕ) : ℚ :=
  max 0 (min I.upper (J.upper/q) - max I.lower (J.lower/q))

/-- The overlap weight for two reciprocal profiles at a given prime power. -/
def spectralScalarOverlapWeight (L M : List SpectralOrderInterval) (q : ℕ) : ℚ :=
  (L.map (fun I => (M.map (fun J =>
    (I.order : ℚ)*J.order*spectralScalarOverlap I J q)).sum)).sum

def spectralScalarPairWeight (p d k l : ℕ) : ℚ :=
  if (d = 0 → l < k ∧ (p = 3 ∨ p = 5)) ∧ p^d < 29 ∧
      (k % spectralScalarComponentModulus p = (p^d*l) % spectralScalarComponentModulus p ∨
        (k+p^d*l) % spectralScalarComponentModulus p = 0) then
    ((spectralReciprocalProfile k).map (fun I =>
      ((spectralReciprocalProfile l).map (fun J =>
        (I.order : ℚ)*J.order*spectralScalarOverlap I J (p^d))).sum)).sum
  else 0

/-- The scalar contact sum over the only possible primes, shifts and embeddings. -/
noncomputable def spectralScalarContactCost : ℝ :=
  ∑ p ∈ (Finset.range 29).filter Nat.Prime, log p/spectralScalarRamification p *
    (∑ d ∈ Finset.range 5, ∑ k ∈ spectralEmbeddings, ∑ l ∈ spectralEmbeddings,
      (spectralScalarPairWeight p d k l : ℝ))

/-- The combined cost before any of the three constituent sums are rounded. -/
noncomputable def spectralExactCost : ℝ :=
  (spectralSameMarkCost+spectralReflectionCost+spectralScalarContactCost)/2 +
    ((spectralExactCoefficients 0).totalMass-2*(spectralExactCoefficients 0).secondOrderMass)*
      log 1125/16

theorem spectral_exact_cost_identity :
    (spectralExactCoefficients spectralExactCost).cost =
      (spectralSameMarkCost+spectralReflectionCost+spectralScalarContactCost)/2 +
        ((spectralExactCoefficients spectralExactCost).totalMass-
          2*(spectralExactCoefficients spectralExactCost).secondOrderMass)*log 1125/16 := rfl

theorem spectral_exact_cost_short_enclosures (h : spectralExactCost < 1.559) :
    (spectralExactCoefficients spectralExactCost).ShortSieveEnclosures :=
  spectral_exact_coefficients_short_enclosures h

private theorem spectral_reciprocal_profile_endpoints {k : ℕ}
    (hk : k ∈ spectralEmbeddings) {I : SpectralOrderInterval}
    (hI : I ∈ spectralReciprocalProfile k) :
    (200/773 : ℚ) ≤ I.lower ∧ I.upper ≤ 200/27 := by
  simp [spectralEmbeddings] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp [spectralReciprocalProfile, spectralOrderProfile] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> norm_num
  all_goals
    simp [spectralReciprocalProfile, spectralOrderProfile] at hI
    subst I
    norm_num

theorem spectral_scalar_overlap_shift_lt {p d k l : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hk : k ∈ spectralEmbeddings) (hl : l ∈ spectralEmbeddings)
    {I J : SpectralOrderInterval} (hI : I ∈ spectralReciprocalProfile k)
    (hJ : J ∈ spectralReciprocalProfile l) (h : 0 < spectralScalarOverlap I J (p^d)) :
    p^d < 29 ∧ p < 29 ∧ d < 5 := by
  have H := spectral_reciprocal_profile_endpoints hk hI
  have JH := spectral_reciprocal_profile_endpoints hl hJ
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq := pow_pos hp0 d
  have hIJ : I.lower < J.upper/(p^d : ℕ) := by
    unfold spectralScalarOverlap at h
    have H' := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
    linarith only [H', le_max_left I.lower (J.lower/(p^d : ℕ)),
      min_le_right I.upper (J.upper/(p^d : ℕ))]
  push_cast at hIJ
  have hq' := (lt_div_iff₀ hq).mp hIJ
  have hprod := mul_le_mul_of_nonneg_right H.1 hq.le
  have hq29 : (p^d : ℚ) < 29 := by linarith only [hq', hprod, JH.2]
  have hnat : p^d < 29 := by exact_mod_cast hq29
  refine ⟨hnat, ?_, ?_⟩
  · exact (le_self_pow hp.one_lt.le hd.ne').trans_lt hnat
  · by_contra hn
    have hpow : 2^5 ≤ p^d :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hn)).trans
        (Nat.pow_le_pow_left hp.two_le d)
    omega

end HaiWalsh
