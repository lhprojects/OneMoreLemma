module

public import OML.PolylogDepth.PathClasses
public import OML.PolylogDepth.PathClassesDeformation

/-!
# Homotopy invariance with the local rays held fixed

The deformation on the central segment is continuous and misses all
poles of the word. The representatives agree on the initial and final
pieces. An ordinary endpoint can be included in the deformation.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Logarithms Filter Set Topology

variable {p q : PathData} {w v : Word} {u l r t : ℝ} {x y : ℂ}

theorem raw_eq_of_deformation (hp : Segment p w u t) (hq : Segment q w u t)
    (hul : u ≤ l) (hlr : l ≤ r) (hrt : r ≤ t)
    (hl : EqOn p.γ q.γ (Icc u l)) (h : Deformation p.γ q.γ w l r)
    (hr : EqOn p.γ q.γ (Icc r t)) :
    raw p.γ u w t = raw q.γ u w t := by
  have h₀ := joined_start (hp.safe u (left_mem_Icc.mpr hp.le)) (hl (left_mem_Icc.mpr hul))
  have hj : Common w (p.γ l) (q.γ l) (atTime p u l) (atTime q u l) :=
    h₀.follow_eq (hp.restrict le_rfl hul (hlr.trans hrt))
      (hq.restrict le_rfl hul (hlr.trans hrt)) le_rfl hul hl
  have h₁ := hp.restrict hul hlr hrt
  have h₂ := hq.restrict hul hlr hrt
  obtain ⟨_,hf⟩ := exists_follows hlr h₁.cont h₁.safe
  obtain ⟨_,hg⟩ := exists_follows hlr h₂.cont h₂.safe
  have he := h.transport
    (hf.integrals (hp.restrict le_rfl (hul.trans hlr) hrt) hul)
    (hg.integrals (hq.restrict le_rfl (hul.trans hlr) hrt) hul) rfl
    (hj.eq (hl (right_mem_Icc.mpr hul)))
  have hk : Joined p q w u r r :=
    Common.initial (hp.safe _ ⟨hul.trans hlr,hrt⟩) (hr (left_mem_Icc.mpr hrt)) rfl he
  exact (hk.follow_eq hp hq (hul.trans hlr) hrt hr).eq (hr (right_mem_Icc.mpr hrt))

/-- A homotopy of the middle pieces, relative to their endpoints.
Both tangential rays, when present, are left unchanged. -/
def Homotopic (p q : PathData) (w : Word) : Prop :=
  ∃ l r : ℝ, 0 < l ∧ l ≤ r ∧ r ≤ 1 ∧ (p.puncture ↔ q.puncture) ∧
    (p.puncture → r < 1) ∧ EqOn p.γ q.γ (Icc 0 l) ∧ EqOn p.γ q.γ (Icc r 1) ∧
    Deformation p.γ q.γ w l r

theorem Homotopic.mono (h : Homotopic p q w) (hv : v ⊆ w) : Homotopic p q v := by
  obtain ⟨l,r,hl,hlr,hr,he,ht,h₀,h₁,hf⟩ := h
  exact ⟨l,r,hl,hlr,hr,he,ht,h₀,h₁,hf.mono hv⟩

theorem Homotopic.coefficient_eq (h : Homotopic p q w) (hp : p.allows w) (hq : q.allows w)
    (hx : HasCoefficient p w x) (hy : HasCoefficient q w y) : x = y := by
  obtain ⟨l,r,hl,hlr,hr,he,ht,h₀,h₁,hf⟩ := h
  have ha (t : ℝ) (hrt : r ≤ t) (ht₁ : t ≤ 1) (hs : p.puncture → t < 1) :
      (fun s => raw p.γ (Real.exp (-s)) w t) =ᶠ[atTop]
      (fun s => raw q.γ (Real.exp (-s)) w t) := by
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hl] with s hls
    have hu := Real.exp_pos (-s)
    have hut := hls.le.trans (hlr.trans hrt)
    exact raw_eq_of_deformation (segment_of_allows hp hu hut ht₁ hs)
      (segment_of_allows hq hu hut ht₁ (hs ∘ he.mpr)) hls.le hlr hrt
      (h₀.mono (Icc_subset_Icc hu.le le_rfl)) hf (h₁.mono (Icc_subset_Icc le_rfl ht₁))
  by_cases hv : p.puncture
  · obtain ⟨f,hf,hx',_⟩ := hx
    obtain ⟨g,hg,hy',_⟩ := hy
    refine ((hx' hv).congr ?_).unique (hy' (he.mp hv))
    filter_upwards [near_target,
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr (ht hv))] with s hs hsr
    exact ((hf _ hs).congr (ha _ (by linarith) hs.2.le (fun _ => hs.2))).unique (hg _ hs)
  · exact ((Absolute.ordinary_endpoint hp hv hx).congr
      (ha 1 hr le_rfl (fun h => (hv h).elim))).unique
        (Absolute.ordinary_endpoint hq (mt he.mpr hv) hy)

end PolylogDepth.PathClasses
