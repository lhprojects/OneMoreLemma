module

public import OML.PolylogDepth.AngularIterated
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Reversal of the iterated integral

Integration by parts transfers one letter at a time between two
iterated integrals with opposite base points. The resulting sign
is the parity of the number of letters.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Filter Topology Set intervalIntegral
open MeasureTheory (volume)
open scoped Interval

variable {ι : Type*} {ω : ι → ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
  {i j : ι} {v w : List ι}

theorem iter_continuous_on (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S)
    (hω : ∀ i ∈ w, ContinuousOn (ω i) S) : ContinuousOn (iter ω a w) S := by
  induction w with
  | nil => exact continuousOn_const
  | cons i w ih =>
    have h := (hω i List.mem_cons_self).fun_mul (ih fun j hj => hω j (List.mem_cons_of_mem _ hj))
    intro x hx
    exact (integral_hasDerivAt_right ((h.mono (hs.uIcc_subset ha hx)).intervalIntegrable)
      (h.stronglyMeasurableAtFilter ho _ hx)
      (h.continuousAt (ho.mem_nhds hx))).continuousAt.continuousWithinAt

theorem iter_deriv (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S)
    (hω : ∀ j ∈ i :: w, ContinuousOn (ω j) S) :
    HasDerivAt (iter ω a (i :: w)) (ω i b * iter ω a w b) b := by
  have h := (hω i List.mem_cons_self).fun_mul (iter_continuous_on ho hs ha
    (fun j hj => hω j (List.mem_cons_of_mem _ hj)))
  exact integral_hasDerivAt_right ((h.mono (hs.uIcc_subset ha hb)).intervalIntegrable)
    (h.stronglyMeasurableAtFilter ho _ hb) (h.continuousAt (ho.mem_nhds hb))

private def across (ω : ι → ℝ → ℂ) (a b : ℝ) (v : List ι) (i : ι) (w : List ι) : ℂ :=
  ∫ x in a..b, ω i x * iter ω a v x * iter ω b w x

private theorem across_shift (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S)
    (hv : ∀ k ∈ i :: v, ContinuousOn (ω k) S)
    (hw : ∀ k ∈ j :: w, ContinuousOn (ω k) S) :
    across ω a b v i (j :: w) = -across ω a b (i :: v) j w := by
  have hi := (hv i List.mem_cons_self).fun_mul (iter_continuous_on ho hs ha
    (fun k hk => hv k (List.mem_cons_of_mem _ hk)))
  have hj := (hw j List.mem_cons_self).fun_mul (iter_continuous_on ho hs hb
    (fun k hk => hw k (List.mem_cons_of_mem _ hk)))
  have h₁ := ((hi.fun_mul (iter_continuous_on ho hs hb hw)).mono
    (hs.uIcc_subset ha hb)).intervalIntegrable (μ := volume)
  have h₂ := ((hj.fun_mul (iter_continuous_on ho hs ha hv)).mono
    (hs.uIcc_subset ha hb)).intervalIntegrable (μ := volume)
  apply eq_neg_of_add_eq_zero_left
  unfold across
  simp_rw [mul_right_comm (ω j _) (iter ω a (i :: v) _) (iter ω b w _)]
  rw [← integral_add h₁ h₂]
  let F := fun x => iter ω a (i :: v) x * iter ω b (j :: w) x
  have he : F b - F a = 0 := by simp [F, iter]
  refine Eq.trans ?_ he
  refine integral_eq_sub_of_hasDerivAt ?_ (h₁.add h₂)
  intro x hx
  have hx' := hs.uIcc_subset ha hb hx
  convert (iter_deriv ho hs ha hx' hv).fun_mul (iter_deriv ho hs hb hx' hw) using 1
  ring

private theorem across_eq (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S)
    (hv : ∀ k ∈ i :: v, ContinuousOn (ω k) S)
    (hw : ∀ k ∈ w, ContinuousOn (ω k) S) :
    across ω a b v i w = (-1 : ℂ)^w.length * iter ω a (w.reverse ++ i :: v) b := by
  induction w generalizing i v with
  | nil => simp [across, iter]
  | cons j w ih =>
    rw [across_shift ho hs ha hb hv hw, ih]
    · simp [List.reverse_cons, pow_succ]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hw _ List.mem_cons_self
      exact hv _ hk
    · exact fun k hk => hw _ (List.mem_cons_of_mem _ hk)

theorem iter_reverse (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S) (hb : b ∈ S)
    (hw : ∀ k ∈ w, ContinuousOn (ω k) S) :
    iter ω b w a = (-1 : ℂ)^w.length * iter ω a w.reverse b := by
  cases w with
  | nil => simp [iter]
  | cons i w =>
    have h := across_eq (i := i) (v := []) (w := w) ho hs ha hb
      (fun k hk => hw k (by simp at hk; simp [hk])) (fun k hk => hw k (List.mem_cons_of_mem _ hk))
    have he : iter ω b (i :: w) a = -across ω a b [] i w := by
      simp only [across, iter, mul_one]
      exact integral_symm _ _
    rw [he, h, List.length_cons, List.reverse_cons, pow_succ]
    ring

end PolylogDepth.Angular
