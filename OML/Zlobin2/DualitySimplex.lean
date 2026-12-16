import OML.Zlobin2.WeightElevenIdentity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.Algebra.Module.Determinant

namespace Zlobin2

open MeasureTheory Set
open scoped BigOperators

/-- Strictly decreasing positive integration variables with a common upper bound. -/
def decreasingSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 t) ∧ StrictAnti x}

private def increasingSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 1) ∧ StrictMono x}

theorem measurableSet_decreasingSimplex (n : ℕ) (t : ℝ) : MeasurableSet (decreasingSimplex n t) := by
  have he : decreasingSimplex n t =
      (⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ioo 0 t) ∩
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _h : i < j, {x : Fin n → ℝ | x j < x i} := by
    ext x
    simp [decreasingSimplex, StrictAnti]
  rw [he]
  refine (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

private theorem measurableSet_increasingSimplex (n : ℕ) : MeasurableSet (increasingSimplex n) := by
  have he : increasingSimplex n =
      (⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ioo 0 1) ∩
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _h : i < j, {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp [increasingSimplex, StrictMono]
  rw [he]
  refine (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem dualityMap_strictAntiOn : StrictAntiOn dualityMap (Ioo 0 1) := by
  intro x hx y hy hxy
  unfold dualityMap
  rw [div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
  nlinarith only [hxy]

private noncomputable def dualityCoordinates {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  dualityMap (x i)

private theorem dualityCoordinates_mem_increasing {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ decreasingSimplex n 1) : dualityCoordinates x ∈ increasingSimplex n := by
  exact ⟨fun i => dualityMap_mem_Ioo (hx.1 i),
    fun i j hij => dualityMap_strictAntiOn (hx.1 j) (hx.1 i) (hx.2 hij)⟩

private theorem dualityCoordinates_mem_decreasing {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ increasingSimplex n) : dualityCoordinates x ∈ decreasingSimplex n 1 := by
  exact ⟨fun i => dualityMap_mem_Ioo (hx.1 i),
    fun i j hij => dualityMap_strictAntiOn (hx.1 i) (hx.1 j) (hx.2 hij)⟩

private theorem dualityCoordinates_image (n : ℕ) :
    dualityCoordinates '' decreasingSimplex n 1 = increasingSimplex n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact dualityCoordinates_mem_increasing hy
  · intro hx
    refine ⟨dualityCoordinates x, dualityCoordinates_mem_decreasing hx, ?_⟩
    exact funext fun i => dualityMap_involutive (hx.1 i)

private theorem dualityCoordinates_injOn (n : ℕ) :
    InjOn dualityCoordinates (decreasingSimplex n 1) := by
  intro x hx y hy he
  funext i
  have hi := congrArg (fun z : Fin n → ℝ => dualityMap (z i)) he
  simpa only [dualityCoordinates, dualityMap_involutive (hx.1 i),
    dualityMap_involutive (hy.1 i)] using hi

private noncomputable def dualityCoordinatesDeriv {n : ℕ} (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 / (1 + x i) ^ 2)).comp
      (ContinuousLinearMap.proj i)

private theorem hasFDerivAt_dualityCoordinates {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ decreasingSimplex n 1) :
    HasFDerivAt dualityCoordinates (dualityCoordinatesDeriv x) x := by
  rw [dualityCoordinatesDeriv, hasFDerivAt_pi]
  intro i
  exact (hasDerivAt_dualityMap (hx.1 i)).hasFDerivAt.comp x (hasFDerivAt_apply i x)

private theorem abs_det_dualityCoordinatesDeriv {n : ℕ} (x : Fin n → ℝ) :
    |(dualityCoordinatesDeriv x).det| = ∏ i, 2 / (1 + x i) ^ 2 := by
  rw [dualityCoordinatesDeriv, ContinuousLinearMap.det_pi, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [ContinuousLinearMap.det_smulRight]
  simp [abs_div, abs_of_nonneg (sq_nonneg (1 + x i))]

private theorem integral_increasing_eq_reverse {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    (∫ x in increasingSimplex n, g x) =
      ∫ x in decreasingSimplex n 1, g (fun i => x i.rev) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have he (x : Fin n → ℝ) (i : Fin n) : e x i = x i.rev := by
    simpa [e, Fin.revPerm] using
      (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin n => ℝ) x i.rev)
  have hefun (x : Fin n → ℝ) : e x = fun i => x i.rev := funext (he x)
  have hpre : e ⁻¹' increasingSimplex n = decreasingSimplex n 1 := by
    ext x
    constructor
    · intro hx
      change e x ∈ increasingSimplex n at hx
      rw [hefun] at hx
      refine ⟨fun i => by simpa using hx.1 i.rev, ?_⟩
      intro i j hij
      simpa using hx.2 (Fin.rev_lt_rev.mpr hij)
    · intro hx
      change e x ∈ increasingSimplex n
      rw [hefun]
      refine ⟨fun i => hx.1 i.rev, ?_⟩
      intro i j hij
      exact hx.2 (Fin.rev_lt_rev.mpr hij)
  rw [← hpre]
  simpa only [hefun] using (hpres.setIntegral_preimage_emb e.measurableEmbedding g (increasingSimplex n)).symm

/-- The simplex substitution in the six-term identity. The coordinatewise
involution contributes the product of the one-dimensional Jacobians, and the
coordinate reversal sends the increasing simplex back to the decreasing one. -/
theorem integral_duality_simplex {n : ℕ} (k l : Fin n → ℝ → ℝ)
    (h : ∀ i t, t ∈ Ioo 0 1 →
      (2 / (1 + t) ^ 2) * k i (dualityMap t) = l i.rev t) :
    (∫ x in decreasingSimplex n 1, ∏ i, k i (x i)) =
      ∫ x in decreasingSimplex n 1, ∏ i, l i (x i) := by
  calc
    _ = ∫ x in increasingSimplex n, ∏ i, k i.rev (x i) := by
      rw [integral_increasing_eq_reverse]
      apply setIntegral_congr_fun (measurableSet_decreasingSimplex n 1)
      intro x _
      exact (Equiv.prod_comp Fin.revPerm (fun i => k i (x i))).symm
    _ = _ := by
      rw [← dualityCoordinates_image]
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_decreasingSimplex n 1)
        (fun x hx => (hasFDerivAt_dualityCoordinates hx).hasFDerivWithinAt)
        (dualityCoordinates_injOn n)]
      apply setIntegral_congr_fun (measurableSet_decreasingSimplex n 1)
      intro x hx
      change |(dualityCoordinatesDeriv x).det| • (∏ i, k i.rev (dualityCoordinates x i)) = ∏ i, l i (x i)
      rw [abs_det_dualityCoordinatesDeriv, smul_eq_mul, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      simpa [dualityCoordinates] using h i.rev (x i) (hx.1 i)

end Zlobin2
