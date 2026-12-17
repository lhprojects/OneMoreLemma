module

public import OML.PolylogDepth.PathClassesContinuation
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Invariance of continuation under a continuous deformation

At any parameter value the path crosses a finite chain of disks.
Compactness of each parameter interval preserves that description on a
neighborhood. Continuation at the fixed endpoint is locally constant
and hence constant throughout the deformation.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Filter Set Topology Metric

variable {γ η : ℝ → ℂ} {w : Word} {l r : ℝ}
  {c d c' d' : Values} {L : List (Disk w)}

theorem Along.congr (h : Along w γ l c r d) (he : EqOn γ η (Icc l r)) :
    Along w η l c r d := by
  induction h with
  | start => exact .start
  | @step a r b d h har D hm F hF ha hr ih =>
    refine .step (ih (he.mono (Icc_subset_Icc le_rfl har))) har D ?_ F hF ?_ ?_
    · intro t ht
      rw [← he ⟨h.le.trans ht.1,ht.2⟩]
      exact hm ht
    · rwa [← he ⟨h.le,har⟩]
    · rwa [← he (right_mem_Icc.mpr (h.le.trans har))]

theorem Follows.nearby {H : unitInterval × ℝ → ℂ} (hH : Continuous H) {s : unitInterval}
    (h : Follows (fun t => H (s,t)) l L r) :
    ∀ᶠ s' in 𝓝 s, Follows (fun t => H (s',t)) l L r := by
  induction h with
  | start => exact .of_forall fun _ => .start
  | @step K a t D h hat hm ih =>
    have hh : ∀ᶠ s' in 𝓝 s, ∀ x ∈ Icc a t, H (s',x) ∈ disk D.val := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      exact fun _ hx => (hH.tendsto _).eventually (isOpen_ball.mem_nhds (hm hx))
    filter_upwards [ih,hh] with s' h₁ h₂
    exact .step h₁ hat (fun _ hx => h₂ _ hx)

/-- A deformation relative to both endpoints of the central segment.
The parameter t outside [l,r] may be kept constant at either endpoint. -/
def Deformation (γ η : ℝ → ℂ) (w : Word) (l r : ℝ) : Prop :=
  ∃ H : unitInterval × ℝ → ℂ, Continuous H ∧
    (∀ s t, t ∈ Icc l r → regular w (H (s,t))) ∧
    (∀ s, H (s,l) = γ l) ∧ (∀ s, H (s,r) = γ r) ∧
    EqOn (fun t => H (0,t)) γ (Icc l r) ∧ EqOn (fun t => H (1,t)) η (Icc l r)

theorem Deformation.mono (h : Deformation γ η w l r) {v : Word} (hv : v ⊆ w) :
    Deformation γ η v l r := by
  obtain ⟨H,hH,hs,hl,hr,h₀,h₁⟩ := h
  exact ⟨H,hH,fun s t ht a ha => hs s t ht a (hv ha),hl,hr,h₀,h₁⟩

theorem Deformation.transport (h : Deformation γ η w l r)
    (hp : Along w γ l c r d) (hq : Along w η l c' r d') (hc : c [] = 1)
    (he : ∀ v : Word, v ⊆ w → c v = c' v) (v : Word) (hv : v ⊆ w) : d v = d' v := by
  obtain ⟨H,hH,hs,hl,hr,h₀,h₁⟩ := h
  have hf (s : unitInterval) : ∃ K : List (Disk w), Follows (fun t => H (s,t)) l K r :=
    exists_follows hp.le (hH.comp (continuous_const.prodMk continuous_id)).continuousOn (hs s)
  have ht (s : unitInterval) : ∃ e, Along w (fun t => H (s,t)) l c r e ∧ e [] = 1 := by
    obtain ⟨_,hk⟩ := hf s
    exact hk.transport c hc
  choose e ht using ht
  have hinit (s s' : unitInterval) : Common w (H (s,l)) (H (s',l)) c c :=
    Common.initial (hs _ _ (left_mem_Icc.mpr hp.le)) ((hl s).trans (hl s').symm) hc
      (fun _ _ => rfl)
  have hloc : IsLocallyConstant (fun s => e s v) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨K,hK⟩ := hf s
    filter_upwards [hK.nearby hH] with s' hK'
    exact ((hinit s' s).follow hK' hK (ht s').1 (ht s).1).eq
      ((hr s').trans (hr s).symm) v hv
  obtain ⟨_,hk₀⟩ := hf 0
  obtain ⟨_,hk₁⟩ := hf 1
  have hi : Common w (H (1,l)) (H (1,l)) c c' :=
    Common.initial (hs _ _ (left_mem_Icc.mpr hp.le)) rfl hc he
  exact (((hinit 0 0).follow hk₀ hk₀ (hp.congr h₀.symm) (ht 0).1).eq rfl v hv).trans
    ((hloc.apply_eq_of_preconnectedSpace 0 1).trans
      ((hi.follow hk₁ hk₁ (ht 1).1 (hq.congr h₁.symm)).eq rfl v hv))

end PolylogDepth.PathClasses
