import OML.Zlobin2.CutoffChains
import OML.Zlobin2.IntegralWords

namespace Zlobin2

/-- The two signed series on the left side of the six-term identity. -/
def dualityLeftBlocks (t : Bool) : List Block :=
  [(1, true), (1, false)] ++ List.replicate 6 (0, false) ++ [(0, t)]

/-- The four signed series on the right side of the six-term identity. -/
def dualityRightBlocks (s t : Bool) : List Block :=
  [(1, true)] ++ List.replicate 6 (0, false) ++ [(0, s), (0, s), (0, t)]

/-- The sign letters for the two terms in `acac^7d`, where `d = b - c`. -/
theorem encode_dualityLeftBlocks (t : Bool) :
    encode (dualityLeftBlocks t) =
      [.zero, .sign true, .zero] ++ List.replicate 7 (.sign true) ++ [.sign (!t)] := by
  cases t <;> decide +kernel

/-- The sign letters for the four terms in `ac^7dcd`, where `d = b - c`. -/
theorem encode_dualityRightBlocks (s t : Bool) :
    encode (dualityRightBlocks s t) =
      [.zero] ++ List.replicate 7 (.sign true) ++ [.sign (!s), .sign true, .sign (!t)] := by
  cases s <;> cases t <;> decide +kernel

/-- The two-term word combination `acac^7d`. -/
noncomputable def dualityLeft : WordSpace :=
  basis (encode (dualityLeftBlocks true)) - basis (encode (dualityLeftBlocks false))

/-- The four-term word combination `ac^7dcd`. -/
noncomputable def dualityRight : WordSpace :=
  basis (encode (dualityRightBlocks false false)) - basis (encode (dualityRightBlocks false true)) -
    basis (encode (dualityRightBlocks true false)) + basis (encode (dualityRightBlocks true true))

noncomputable def dualityDifference : WordSpace := dualityLeft - dualityRight

/-- The involution reverses the endpoints of the real unit interval. -/
noncomputable def dualityMap (t : ℝ) : ℝ := (1 - t) / (1 + t)

@[simp] theorem dualityMap_zero : dualityMap 0 = 1 := by norm_num [dualityMap]
@[simp] theorem dualityMap_one : dualityMap 1 = 0 := by norm_num [dualityMap]

theorem dualityMap_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : dualityMap t ∈ Set.Ioo 0 1 := by
  have h : 0 < 1 + t := by linarith [ht.1]
  exact ⟨div_pos (by linarith [ht.2]) h, (div_lt_one h).mpr (by linarith [ht.1])⟩

theorem dualityMap_involutive {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : dualityMap (dualityMap t) = t := by
  have h : 0 < 1 + t := by linarith [ht.1]
  have h' : 0 < 1 + dualityMap t := by linarith [(dualityMap_mem_Ioo ht).1]
  unfold dualityMap at h' ⊢
  field_simp [h.ne', h'.ne']
  ring

theorem hasDerivAt_dualityMap {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt dualityMap (-2 / (1 + t) ^ 2) t := by
  have hn : 1 + t ≠ 0 := by linarith [ht.1]
  unfold dualityMap
  convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)) hn using 1
  · funext x
    rfl
  · change -2 / (1 + t) ^ 2 = ((0 - 1) * (1 + t) - (1 - t) * (0 + 1)) / (1 + t) ^ 2
    ring

/-- The kernel of the formal letter `d = b - c`. -/
noncomputable def dualityDifferenceKernel (t : ℝ) : ℝ :=
  letterKernel (.sign false) t - letterKernel (.sign true) t

theorem dualityDifferenceKernel_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    dualityDifferenceKernel t = 2 / (1 - t ^ 2) := by
  have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have h₂ : 1 + t ≠ 0 := by linarith [ht.1]
  have h₃ : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    exact mul_ne_zero h₁ h₂
  simp only [dualityDifferenceKernel, letterKernel, signValue, ite_true, ite_false,
    Bool.false_eq_true, one_mul, neg_mul, sub_neg_eq_add]
  field_simp [h₁, h₂, h₃]
  ring

/-- The three local substitution identities, with the negative derivative
accounting for reversal of the integration orientation. -/
theorem duality_pullback_kernels {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (2 / (1 + t) ^ 2 * letterKernel .zero (dualityMap t) = dualityDifferenceKernel t) ∧
      (2 / (1 + t) ^ 2 * dualityDifferenceKernel (dualityMap t) = letterKernel .zero t) ∧
      (2 / (1 + t) ^ 2 * letterKernel (.sign true) (dualityMap t) = letterKernel (.sign true) t) := by
  have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have h₂ : 1 + t ≠ 0 := by linarith [ht.1]
  have h₃ : t ≠ 0 := ht.1.ne'
  have hφ := dualityMap_mem_Ioo ht
  have hd : 1 - dualityMap t ^ 2 ≠ 0 := by nlinarith [hφ.1, hφ.2, mul_pos hφ.1 (sub_pos.mpr hφ.2)]
  have hq : 1 + dualityMap t ≠ 0 := by linarith [hφ.1]
  have h₄ : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    exact mul_ne_zero h₁ h₂
  rw [dualityDifferenceKernel_eq ht, dualityDifferenceKernel_eq hφ]
  refine ⟨?_, ?_, ?_⟩
  · simp only [letterKernel, dualityMap]
    field_simp [h₁, h₂, h₄]
    ring
  · simp only [letterKernel]
    field_simp [h₂, h₃, hd]
    unfold dualityMap
    field_simp [h₂]
    ring
  · simp only [letterKernel, signValue, ite_true, neg_mul, sub_neg_eq_add]
    field_simp [h₂, hq]
    unfold dualityMap
    field_simp [h₂]
    ring

end Zlobin2
