module

public import OML.PolylogDepth.LogarithmsIntegral
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Countably many disk descriptions for paths

A finite sequence of disks records how to continue a primitive along a
path. Each disk and every nonempty intersection of two disks is convex.
This is the disk-cover description of path classes used to count the
coefficients. The subdivision parameters are not part of the description.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Metric Set TopologicalSpace

/-- Only the poles actually used by the word matter for its integral. -/
def regular (w : Word) (z : ℂ) : Prop := ∀ a ∈ w, z ≠ letterPole a

def disk (i : ℕ × ℚ) : Set ℂ := ball (denseSeq ℂ i.1) (i.2 : ℝ)

/-- A countable basis of disks missing all the poles of a word. -/
abbrev Disk (w : Word) := {i : ℕ × ℚ // ∀ z ∈ disk i, regular w z}

variable {w : Word} {γ η : ℝ → ℂ} {l r : ℝ} {D : Disk w} {L : List (Disk w)}

theorem regular_open (w : Word) : IsOpen {z | regular w z} := by
  induction w with
  | nil => simp [regular]
  | cons a w ih =>
    have he : {z | regular (a :: w) z} = {letterPole a}ᶜ ∩ {z | regular w z} := by
      ext z
      simp [regular]
    rw [he]
    exact isClosed_singleton.isOpen_compl.inter ih

theorem exists_disk {z : ℂ} (hz : regular w z) : ∃ D : Disk w, z ∈ disk D.val := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (regular_open w) z hz
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z (half_pos hε)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hi
  have hs : disk (i,q) ⊆ ball z ε := by
    apply ball_subset_ball'
    change (q : ℝ) + dist (denseSeq ℂ i) z ≤ ε
    rw [dist_comm]
    linarith
  exact ⟨⟨(i,q),fun _ h => he (hs h)⟩,hq⟩

/-- Each new disk is prepended to the list. The last segment traversed
is therefore the first disk listed. -/
inductive Follows (γ : ℝ → ℂ) (l : ℝ) : List (Disk w) → ℝ → Prop
  | start : Follows γ l [] l
  | step {L r t D} (h : Follows γ l L r) (hrt : r ≤ t)
      (hm : MapsTo γ (Icc r t) (disk D.val)) : Follows γ l (D :: L) t

theorem Follows.le (h : Follows γ l L r) : l ≤ r := by
  induction h with
  | start => exact le_rfl
  | step _ ht _ ih => exact ih.trans ht

theorem Follows.congr (h : Follows γ l L r) (he : EqOn γ η (Icc l r)) :
    Follows η l L r := by
  induction h with
  | start => exact .start
  | @step L r t D h ht hm ih =>
    refine .step (ih (he.mono (Icc_subset_Icc le_rfl ht))) ht ?_
    intro x hx
    rw [← he ⟨h.le.trans hx.1,hx.2⟩]
    exact hm hx

theorem exists_follows (hlr : l ≤ r) (hc : ContinuousOn γ (Icc l r))
    (hreg : ∀ t ∈ Icc l r, regular w (γ t)) :
    ∃ L : List (Disk w), Follows γ l L r := by
  let U (D : Disk w) : Set (Icc l r) := (Icc l r).domRestrict γ ⁻¹' disk D.val
  have ho (D : Disk w) : IsOpen (U D) := isOpen_ball.preimage hc.domRestrict
  have hcov : univ ⊆ ⋃ D, U D := by
    intro x _
    obtain ⟨D,hD⟩ := exists_disk (hreg x x.property)
    exact mem_iUnion.mpr ⟨D,hD⟩
  obtain ⟨t,h₀,hm,⟨m,hend⟩,hstep⟩ := exists_monotone_Icc_subset_open_cover_Icc hlr ho hcov
  have aux (n : ℕ) : ∃ L : List (Disk w), Follows γ l L (t n) := by
    induction n with
    | zero => rw [h₀]; exact ⟨[],.start⟩
    | succ n ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨D,hD⟩ := hstep n
      refine ⟨D :: L,.step hL (hm (Nat.le_succ n)) ?_⟩
      intro x hx
      let y : Icc l r := ⟨x,(t n).property.1.trans hx.1,hx.2.trans (t (n+1)).property.2⟩
      exact hD (show y ∈ Icc (t n) (t (n+1)) from ⟨hx.1,hx.2⟩)
  simpa only [hend m le_rfl] using aux m

end PolylogDepth.PathClasses
