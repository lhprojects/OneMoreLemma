module

public import OML.PolylogDepth.PathClassesTransport

/-!
# Comparing paths with the same sequence of disks

The two paths may enter their successive disks at different times and
at different points. Agreement on the convex overlap transports the
common initial values to both next segments. Equality at the common
endpoint follows by induction on the sequence.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Metric Set

/-- Two sets of current values come from the same functions on a disk. -/
def Joined (p q : PathData) (w : Word) (u l l' : ℝ) : Prop :=
  ∃ (D : Disk w) (F : Family), Solves w (disk D.val) F ∧
    p.γ l ∈ disk D.val ∧ q.γ l' ∈ disk D.val ∧ Matches p w u l F ∧ Matches q w u l' F

variable {p q : PathData} {u l l' r r' t : ℝ} {w : Word} {L : List (Disk w)}

theorem joined_start (hp : regular w (p.γ u)) (he : p.γ u = q.γ u) : Joined p q w u u u := by
  obtain ⟨D,hD⟩ := exists_disk hp
  obtain ⟨F,hF,h⟩ := exists_solution D.property (p.γ u) (fun v => raw p.γ u v u) rfl
  refine ⟨D,F,hF,hD,he ▸ hD,h,?_⟩
  intro v hv
  rw [← he,h _ hv,raw_self,raw_self]

theorem Joined.eq (h : Joined p q w u r r') (he : p.γ r = q.γ r') :
    raw p.γ u w r = raw q.γ u w r' := by
  obtain ⟨_,_,_,_,_,hp,hq⟩ := h
  rw [← hp _ (.refl w), ← hq _ (.refl w),he]

theorem Joined.step (h : Joined p q w u l l') (hp : Segment p w u r)
    (hq : Segment q w u r') (hul : u ≤ l) (hul' : u ≤ l') (hlr : l ≤ r) (hlr' : l' ≤ r')
    (D : Disk w) (hm : MapsTo p.γ (Icc l r) (disk D.val))
    (hm' : MapsTo q.γ (Icc l' r') (disk D.val)) : Joined p q w u r r' := by
  obtain ⟨E,F,hF,hE,hE',hp₀,hq₀⟩ := h
  obtain ⟨G,hG,hp₁⟩ := exists_solution D.property (p.γ l) (fun v => raw p.γ u v l) rfl
  have hx : p.γ l ∈ disk E.val ∩ disk D.val := ⟨hE,hm (left_mem_Icc.mpr hlr)⟩
  have hy : q.γ l' ∈ disk E.val ∩ disk D.val := ⟨hE',hm' (left_mem_Icc.mpr hlr')⟩
  have he (v : Word) (hv : v ⊆ w) := (hp₀ v hv).trans (hp₁ v hv).symm
  have hq₁ : Matches q w u l' G := by
    intro v hv
    exact (hF.congr_of_disks hG hx he hy v hv).symm.trans (hq₀ v hv)
  exact ⟨D,G,hG,hm (right_mem_Icc.mpr hlr),hm' (right_mem_Icc.mpr hlr'),
    hG.propagate hp hul hlr hm hp₁,hG.propagate hq hul' hlr' hm' hq₁⟩

theorem Joined.follow (h : Joined p q w u l l') (hp : Segment p w u r)
    (hq : Segment q w u r') (hul : u ≤ l) (hul' : u ≤ l')
    (hf : Follows p.γ l L r) (hf' : Follows q.γ l' L r') :
    Joined p q w u r r' := by
  induction hf generalizing r' with
  | start =>
    cases hf'
    exact h
  | @step K b t D hf hb hm ih =>
    cases hf' with
    | @step _ b' _ _ hf' hb' hm' =>
      have hub := hul.trans hf.le
      have hub' := hul'.trans hf'.le
      have hj := ih (hp.restrict le_rfl hub hb) (hq.restrict le_rfl hub' hb') hf'
      exact hj.step hp hq hub hub' hb hb' D hm hm'

theorem Joined.follow_eq (h : Joined p q w u l l) (hp : Segment p w u r)
    (hq : Segment q w u r) (hul : u ≤ l) (hlr : l ≤ r) (he : EqOn p.γ q.γ (Icc l r)) :
    Joined p q w u r r := by
  have hs := hp.restrict hul hlr le_rfl
  obtain ⟨L,hL⟩ := exists_follows hlr hs.cont hs.safe
  exact h.follow hp hq hul hul hL (hL.congr he)

/-- Equality of word integrals on paths with matching initial and final
pieces and with the same disk description for the middle piece. -/
theorem raw_eq_of_follows (hp : Segment p w u t) (hq : Segment q w u t)
    (hul : u ≤ l) (hrt : r ≤ t) (hl : EqOn p.γ q.γ (Icc u l))
    (hf : Follows p.γ l L r) (hf' : Follows q.γ l L r)
    (hr : EqOn p.γ q.γ (Icc r t)) :
    raw p.γ u w t = raw q.γ u w t := by
  have hlr := hf.le
  have h₀ := joined_start (hp.safe u (left_mem_Icc.mpr hp.le)) (hl (left_mem_Icc.mpr hul))
  have h₁ := h₀.follow_eq (hp.restrict le_rfl hul (hlr.trans hrt))
    (hq.restrict le_rfl hul (hlr.trans hrt)) le_rfl hul hl
  have h₂ := h₁.follow (hp.restrict le_rfl (hul.trans hlr) hrt)
    (hq.restrict le_rfl (hul.trans hlr) hrt) hul hul hf hf'
  exact (h₂.follow_eq hp hq (hul.trans hlr) hrt hr).eq (hr (right_mem_Icc.mpr hrt))

end PolylogDepth.PathClasses
