module

public import OML.PolylogDepth.PathClassesDisks

/-!
# Continuation of the path coefficients on overlapping disks

The functions for the suffixes solve the triangular differential
equations of the iterated integral. They can be initialized with their
values at any point of a disk. Agreement at one point implies agreement
on the entire intersection of two disks.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Metric Set
open scoped Classical

abbrev Family := Word → ℂ → ℂ

/-- Only the equations on words using the chosen alphabet are required. -/
structure Solves (w : Word) (U : Set ℂ) (F : Family) : Prop where
  empty : ∀ z ∈ U, F [] z = 1
  step : ∀ (a : Option Pole) (v : Word), a :: v ⊆ w → ∀ z ∈ U,
    HasDerivAt (F (a :: v)) (F v z / (z - letterPole a)) z

variable {w v : Word} {U V : Set ℂ} {F G : Family} {x y : ℂ}

/-- Primitive with prescribed value at x. The default case is unused on
each disk missing the poles. -/
def integrate (U : Set ℂ) (x c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  if h : Complex.IsExactOn f U then (h.with_val_at x c).choose else fun _ => c

theorem integrate_spec {f : ℂ → ℂ} (h : Complex.IsExactOn f U) (x c : ℂ) :
    integrate U x c f x = c ∧ ∀ z ∈ U, HasDerivAt (integrate U x c f) (f z) z := by
  rw [integrate, dite_eq_left h]
  exact (h.with_val_at x c).choose_spec

def solution (U : Set ℂ) (x : ℂ) (c : Word → ℂ) : Family
  | [] => fun _ => 1
  | a :: v => integrate U x (c (a :: v)) fun z => solution U x c v z / (z - letterPole a)

theorem exists_solution {z : ℂ} {R : ℝ} (h : ∀ t ∈ ball z R, regular w t)
    (x : ℂ) (c : Word → ℂ) (hc : c [] = 1) :
    ∃ F, Solves w (ball z R) F ∧ ∀ v : Word, v ⊆ w → F v x = c v := by
  let F := solution (ball z R) x c
  have aux (v : Word) (hv : v ⊆ w) : F v x = c v ∧
      DifferentiableOn ℂ (F v) (ball z R) ∧
      ∀ a u, v = a :: u → ∀ t ∈ ball z R, HasDerivAt (F v) (F u t / (t - letterPole a)) t := by
    induction v with
    | nil => exact ⟨hc.symm, differentiableOn_const _, by simp⟩
    | cons a v ih =>
      obtain ⟨ha,hv'⟩ := List.cons_subset.mp hv
      have hd : DifferentiableOn ℂ (fun t => F v t / (t - letterPole a)) (ball z R) :=
        (ih hv').2.1.div (differentiableOn_id.sub_const _)
          (fun t ht => sub_ne_zero.mpr (h t ht a ha))
      obtain ⟨he,hf⟩ := integrate_spec hd.isExactOn_ball x (c (a :: v))
      refine ⟨he, fun t ht => (hf t ht).differentiableAt.differentiableWithinAt,?_⟩
      intro b u hbu
      obtain ⟨rfl,rfl⟩ := List.cons.inj hbu
      exact hf
  exact ⟨F, ⟨fun _ _ => rfl, fun a v hv => (aux _ hv).2.2 a v rfl⟩,
    fun v hv => (aux _ hv).1⟩

theorem Solves.congr_of_overlap (hf : Solves w U F) (hg : Solves w V G)
    (ho : IsOpen (U ∩ V)) (hc : IsPreconnected (U ∩ V)) (hx : x ∈ U ∩ V)
    (he : ∀ v : Word, v ⊆ w → F v x = G v x)
    (v : Word) (hv : v ⊆ w) (y : ℂ) (hy : y ∈ U ∩ V) : F v y = G v y := by
  induction v generalizing y with
  | nil => rw [hf.empty _ hy.1,hg.empty _ hy.2]
  | cons a v ih =>
    let f (z) := F (a :: v) z - G (a :: v) z
    have hd (z) (hz : z ∈ U ∩ V) : HasDerivAt f 0 z := by
      have h := (hf.step _ _ hv z hz.1).sub (hg.step _ _ hv z hz.2)
      rw [ih (List.cons_subset.mp hv).2 z hz, sub_self] at h
      exact h
    have hh := ho.is_const_of_deriv_eq_zero hc
      (show DifferentiableOn ℂ f (U ∩ V) from
        fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
    exact sub_eq_zero.mp (hh.trans (sub_eq_zero.mpr (he _ hv)))

theorem Solves.congr_of_disks {z z' : ℂ} {r r' : ℝ}
    (hf : Solves w (ball z r) F) (hg : Solves w (ball z' r') G)
    (hx : x ∈ ball z r ∩ ball z' r') (he : ∀ v : Word, v ⊆ w → F v x = G v x)
    (hy : y ∈ ball z r ∩ ball z' r') (v : Word) (hv : v ⊆ w) : F v y = G v y :=
  hf.congr_of_overlap hg (isOpen_ball.inter isOpen_ball)
    ((convex_ball z r).inter (convex_ball z' r')).isPreconnected hx he v hv y hy

end PolylogDepth.PathClasses
