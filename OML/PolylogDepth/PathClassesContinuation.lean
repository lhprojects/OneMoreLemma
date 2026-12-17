module

public import OML.PolylogDepth.PathClassesCompare

/-!
# Analytic continuation along continuous paths

Interior slices of a homotopy need not be piecewise smooth. We use
analytic continuation on disks to define transport on those slices.
For a path representative this agrees with the truncated integrals.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Set

abbrev Values := Word → ℂ

def AtPoint (w : Word) (x : ℂ) (F : Family) (c : Values) : Prop :=
  ∀ v : Word, v ⊆ w → F v x = c v

def atTime (p : PathData) (u t : ℝ) : Values := fun v => raw p.γ u v t

/-- Continuation through a finite chain of disks. -/
inductive Along (w : Word) (γ : ℝ → ℂ) (l : ℝ) (c : Values) : ℝ → Values → Prop
  | start : Along w γ l c l c
  | step {r t d e} (h : Along w γ l c r d) (hrt : r ≤ t)
      (D : Disk w) (hm : MapsTo γ (Icc r t) (disk D.val))
      (F : Family) (hF : Solves w (disk D.val) F)
      (hr : AtPoint w (γ r) F d) (ht : AtPoint w (γ t) F e) : Along w γ l c t e

variable {γ η : ℝ → ℂ} {p : PathData} {w : Word} {u l r t : ℝ}
  {c d e c' d' : Values} {L : List (Disk w)}

theorem Along.le (h : Along w γ l c r d) : l ≤ r := by
  induction h with
  | start => exact le_rfl
  | step _ ht _ _ _ _ _ _ ih => exact ih.trans ht

theorem Along.append (h : Along w γ l c r d) (h' : Along w γ r d t e) :
    Along w γ l c t e := by
  induction h' with
  | start => exact h
  | step _ ht D hm F hF hr he ih => exact .step ih ht D hm F hF hr he

theorem Along.split (h : Along w γ l c r d) (ht : t ∈ Icc l r) :
    ∃ b, Along w γ l c t b ∧ Along w γ t b r d := by
  induction h with
  | start =>
    obtain rfl := le_antisymm ht.1 ht.2
    exact ⟨_,.start,.start⟩
  | @step a r b d h har D hm F hF ha hr ih =>
    rcases le_total t a with hta | hta
    · obtain ⟨z,hz,hz'⟩ := ih ⟨ht.1,hta⟩
      exact ⟨z,hz,.step hz' har D hm F hF ha hr⟩
    · refine ⟨fun v => F v (γ t), ?_, ?_⟩
      · exact .step h hta D (hm.mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl) F hF ha
          (fun _ _ => rfl)
      · exact .step .start ht.2 D (hm.mono (Icc_subset_Icc hta le_rfl) Subset.rfl) F hF
          (fun _ _ => rfl) hr

theorem Along.in_disk (h : Along w γ l c r d) (D : Disk w)
    (hm : MapsTo γ (Icc l r) (disk D.val)) {F : Family} (hF : Solves w (disk D.val) F)
    (hc : AtPoint w (γ l) F c) : AtPoint w (γ r) F d := by
  induction h with
  | start => exact hc
  | @step a r b d h har E hm' G hG ha hr ih =>
    have he := ih (hm.mono (Icc_subset_Icc le_rfl har) Subset.rfl)
    have hx : γ a ∈ disk D.val ∩ disk E.val :=
      ⟨hm ⟨h.le,har⟩,hm' (left_mem_Icc.mpr har)⟩
    have hy : γ r ∈ disk D.val ∩ disk E.val :=
      ⟨hm (right_mem_Icc.mpr (h.le.trans har)),hm' (right_mem_Icc.mpr har)⟩
    intro v hv
    exact (hF.congr_of_disks hG hx (fun z hz => (he z hz).trans (ha z hz).symm)
      hy v hv).trans (hr v hv)

theorem Follows.transport (h : Follows γ l L r) (c : Values) (hc : c [] = 1) :
    ∃ d, Along w γ l c r d ∧ d [] = 1 := by
  induction h with
  | start => exact ⟨_,.start,hc⟩
  | @step K a t D h hat hm ih =>
    obtain ⟨d,hd,hd'⟩ := ih
    obtain ⟨F,hF,ha⟩ := exists_solution D.property (γ a) d hd'
    exact ⟨fun v => F v (γ t),.step hd hat D hm F hF ha (fun _ _ => rfl),
      hF.empty _ (hm (right_mem_Icc.mpr hat))⟩

theorem Follows.integrals (h : Follows p.γ l L r) (hp : Segment p w u r) (hul : u ≤ l) :
    Along w p.γ l (atTime p u l) r (atTime p u r) := by
  induction h with
  | start => exact .start
  | @step K a t D h hat hm ih =>
    obtain ⟨F,hF,ha⟩ := exists_solution D.property (p.γ a) (atTime p u a) rfl
    have hua := hul.trans h.le
    exact .step (ih (hp.restrict le_rfl hua hat)) hat D hm F hF ha
      (hF.propagate hp hua hat hm ha)

/-- Two states are values of the same analytic functions in a disk. -/
def Common (w : Word) (x y : ℂ) (c d : Values) : Prop :=
  ∃ (D : Disk w) (F : Family), Solves w (disk D.val) F ∧ x ∈ disk D.val ∧ y ∈ disk D.val ∧
    AtPoint w x F c ∧ AtPoint w y F d

theorem Common.initial {x y : ℂ} (hx : regular w x) (hxy : x = y) (hc : c [] = 1)
    (he : ∀ v : Word, v ⊆ w → c v = d v) : Common w x y c d := by
  obtain ⟨D,hD⟩ := exists_disk hx
  obtain ⟨F,hF,h⟩ := exists_solution D.property x c hc
  subst y
  exact ⟨D,F,hF,hD,hD,h,fun v hv => (h v hv).trans (he v hv)⟩

theorem Common.eq {x y : ℂ} (h : Common w x y c d) (he : x = y)
    (v : Word) (hv : v ⊆ w) : c v = d v := by
  obtain ⟨_,_,_,_,_,hx,hy⟩ := h
  rw [← hx _ hv,← hy _ hv,he]

theorem Common.follow (h : Common w (γ l) (η l) c c')
    (hf : Follows γ l L r) (hf' : Follows η l L r)
    (hg : Along w γ l c r d) (hg' : Along w η l c' r d') :
    Common w (γ r) (η r) d d' := by
  suffices ∀ {r' : ℝ}, Follows η l L r' → Along w η l c' r' d' →
      Common w (γ r) (η r') d d' from this hf' hg'
  clear hf' hg'
  induction hf generalizing d d' with
  | start =>
    intro r' hη hη'
    cases hη
    obtain ⟨D,F,hF,hx,hy,h₁,h₂⟩ := h
    exact ⟨D,F,hF,hx,hy,
      hg.in_disk D (by intro x he; rw [le_antisymm he.2 he.1]; exact hx) hF h₁,
      hη'.in_disk D (by intro x he; rw [le_antisymm he.2 he.1]; exact hy) hF h₂⟩
  | @step K a r D hγ har hm ih =>
    intro r' hη hη'
    cases hη with
    | @step _ a' _ _ hη ha'r' hm' =>
      obtain ⟨b,hb,hb'⟩ := hg.split ⟨hγ.le,har⟩
      obtain ⟨b',hj,hj'⟩ := hη'.split ⟨hη.le,ha'r'⟩
      obtain ⟨E,F,hF,hx,hy,h₁,h₂⟩ := ih hb hη hj
      have hb₀ : b [] = 1 := (h₁ [] (by simp)).symm.trans (hF.empty _ hx)
      obtain ⟨G,hG,hg₀⟩ := exists_solution D.property (γ a) b hb₀
      have hg₁ : AtPoint w (η a') G b' := by
        intro v hv
        have hx' : γ a ∈ disk E.val ∩ disk D.val := ⟨hx,hm (left_mem_Icc.mpr har)⟩
        have hy' : η a' ∈ disk E.val ∩ disk D.val := ⟨hy,hm' (left_mem_Icc.mpr ha'r')⟩
        exact (hF.congr_of_disks hG hx' (fun z hz => (h₁ z hz).trans (hg₀ z hz).symm)
          hy' v hv).symm.trans (h₂ v hv)
      exact ⟨D,G,hG,hm (right_mem_Icc.mpr har),hm' (right_mem_Icc.mpr ha'r'),
        hb'.in_disk D hm hG hg₀,hj'.in_disk D hm' hG hg₁⟩

end PolylogDepth.PathClasses
