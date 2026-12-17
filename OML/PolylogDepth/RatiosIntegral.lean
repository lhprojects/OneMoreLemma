module

public import OML.PolylogDepth.RatiosShuffle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shuffles on an integration interval

We partition the product of two simplices according to the order of the
two outer integration variables. The statement allows an arbitrary path
whose finitely many relevant differential forms are interval integrable.
No regularization is used on the truncated interval.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Shuffle
open MeasureTheory Set

variable {l r : ℝ} {γ : ℝ → ℂ} {u v : Word}

/-- The two triangles in the product of intervals. -/
theorem integral_product {f g : ℝ → ℂ} (hlr : l ≤ r)
    (hf : IntervalIntegrable f volume l r) (hg : IntervalIntegrable g volume l r) :
    (∫ x in l..r, f x) * (∫ y in l..r, g y) =
      (∫ x in l..r, f x * (∫ y in l..x, g y)) +
      (∫ y in l..r, (∫ x in l..y, f x) * g y) := by
  let F (x y : ℝ) : ℂ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => f p.1 * g p.2) (x,y)
  have hF : IntegrableOn (Function.uncurry F) (uIoc l r ×ˢ uIoc l r) volume := by
    rw [uIoc_of_le hlr, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hf.1.mul_prod hg.1).indicator (measurableSet_le measurable_snd measurable_fst)
  have swap : (∫ x in l..r, f x * (∫ y in l..x, g y)) =
      (∫ y in l..r, (∫ x in y..r, f x) * g y) := by
    refine Eq.trans ?_ ((intervalIntegral_intervalIntegral_swap hF).trans ?_)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hlr] at hx
      change f x * (∫ y in l..x, g y) =
        ∫ y in l..r, {z | z ≤ x}.indicator (fun z => f x * g z) y
      rw [intervalIntegral.integral_indicator hx, intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hlr] at hy
      change (∫ x in l..r, (Ici y).indicator (fun z => f z * g y) x) =
        (∫ x in y..r, f x) * g y
      rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hlr,
        intervalIntegral.integral_of_le hy.2, setIntegral_indicator measurableSet_Ici]
      apply setIntegral_congr_set
      rw [← show Ioc l r ∩ Ioi y = Ioc y r by rw [Ioc_inter_Ioi, max_eq_right hy.1]]
      exact ae_eq_set_inter (Filter.EventuallyEq.rfl) Ioi_ae_eq_Ici.symm
  have hc := intervalIntegral.continuousOn_primitive_interval' hf (left_mem_uIcc : l ∈ uIcc l r)
  have hd : IntervalIntegrable (fun y => (∫ x in y..r, f x) * g y) volume l r :=
    hg.continuousOn_mul (by
      refine (continuousOn_const (c := ∫ x in l..r, f x) |>.sub hc).congr ?_
      intro y hy
      exact eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
        (hf.mono_set (uIcc_subset_uIcc hy right_mem_uIcc))))
  rw [swap, ← intervalIntegral.integral_add hd (hg.continuousOn_mul hc),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [← add_mul, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hf.mono_set (uIcc_subset_uIcc hy right_mem_uIcc))]

/-- Integrability of the single-letter kernels on a truncated interval. -/
def Forms (γ : ℝ → ℂ) (l r : ℝ) (u : Word) : Prop :=
  ∀ a ∈ u, IntervalIntegrable (fun t => deriv γ t / (γ t - letterPole a)) volume l r

private theorem Forms.mono (h : Forms γ l r u) {w : Word} (hw : ∀ a ∈ w, a ∈ u) :
    Forms γ l r w := fun a ha => h a (hw a ha)

private theorem Forms.restrict (h : Forms γ l r u) {x : ℝ} (hx : x ∈ uIcc l r) :
    Forms γ l x u := fun a ha =>
  (h a ha).mono_set (uIcc_subset_uIcc left_mem_uIcc hx)

private theorem cont_raw (hu : Forms γ l r u) :
    ContinuousOn (raw γ l u) (uIcc l r) := by
  induction u with
  | nil => exact continuousOn_const (c := (1 : ℂ))
  | cons a u ih =>
    have hi := (hu a List.mem_cons_self).mul_continuousOn
      (ih (hu.mono (fun _ hm => List.mem_cons_of_mem _ hm)))
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

private theorem sum_raw_integrable {a : Option Pole} (L : List Word)
    (ha : IntervalIntegrable (fun t => deriv γ t / (γ t - letterPole a)) volume l r)
    (hL : ∀ w ∈ L, Forms γ l r w) :
    IntervalIntegrable (fun x => (deriv γ x / (γ x - letterPole a)) *
      (L.map fun w => raw γ l w x).sum) volume l r := by
  apply ha.mul_continuousOn
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuousOn_const
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (cont_raw (hL _ List.mem_cons_self)).add (ih fun _ h => hL _ (List.mem_cons_of_mem _ h))

private theorem sum_raw_prepend {a : Option Pole} (L : List Word)
    (ha : IntervalIntegrable (fun t => deriv γ t / (γ t - letterPole a)) volume l r)
    (hL : ∀ w ∈ L, Forms γ l r w) :
    (∫ x in l..r, (deriv γ x / (γ x - letterPole a)) * (L.map fun w => raw γ l w x).sum) =
      ((L.map (a :: ·)).map fun w => raw γ l w r).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have hw := ha.mul_continuousOn (cont_raw (hL w List.mem_cons_self))
    have ht (w) (hm : w ∈ L) := hL _ (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [intervalIntegral.integral_add hw (sum_raw_integrable L ha ht), ih ht]
    rfl

private theorem outer_left {a : Option Pole} (hu : Forms γ l r u) (hv : Forms γ l r v)
    (ha : IntervalIntegrable (fun t => deriv γ t / (γ t - letterPole a)) volume l r)
    (ih : ∀ x ∈ uIcc l r, raw γ l u x * raw γ l v x =
      ((shuffles u v).map fun w => raw γ l w x).sum) :
    (∫ x in l..r, (deriv γ x / (γ x - letterPole a) * raw γ l u x) * raw γ l v x) =
      (((shuffles u v).map (a :: ·)).map fun w => raw γ l w r).sum := by
  have hw (w) (hm : w ∈ shuffles u v) : Forms γ l r w := by
    intro b hb
    rcases List.mem_append.mp ((perm_of_mem hm).mem_iff.mp hb) with hb | hb
    · exact hu _ hb
    · exact hv _ hb
  rw [← sum_raw_prepend _ ha hw]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [mul_assoc, ih _ hx]

/-- Multiplication of path coefficients before taking either endpoint limit. -/
theorem raw_mul (hlr : l ≤ r) (hu : Forms γ l r u) (hv : Forms γ l r v) :
    raw γ l u r * raw γ l v r = ((shuffles u v).map fun w => raw γ l w r).sum := by
  induction u generalizing v r with
  | nil => simp [raw, shuffles]
  | cons a u ih =>
    induction v generalizing r with
    | nil => simp [raw, shuffles]
    | cons b v jh =>
      have hu' : Forms γ l r u := hu.mono fun _ h => List.mem_cons_of_mem _ h
      have hv' : Forms γ l r v := hv.mono fun _ h => List.mem_cons_of_mem _ h
      have ha := hu _ List.mem_cons_self
      have hb := hv _ List.mem_cons_self
      have h₁ := outer_left hu' hv ha fun x hx =>
        ih (by rw [uIcc_of_le hlr] at hx; exact hx.1) (hu'.restrict hx) (hv.restrict hx)
      have h₂ : (∫ x in l..r, raw γ l (a :: u) x *
          (deriv γ x / (γ x - letterPole b) * raw γ l v x)) =
          (((shuffles (a :: u) v).map (b :: ·)).map fun w => raw γ l w r).sum := by
        have hw (w) (hm : w ∈ shuffles (a :: u) v) : Forms γ l r w := by
          intro c hc
          rcases List.mem_append.mp ((perm_of_mem hm).mem_iff.mp hc) with hc | hc
          · exact hu _ hc
          · exact hv' _ hc
        rw [← sum_raw_prepend _ hb hw]
        apply intervalIntegral.integral_congr
        intro x hx
        have hlx : l ≤ x := (mem_Icc.mp ((uIcc_of_le hlr) ▸ hx)).1
        dsimp only
        rw [mul_left_comm, jh hlx (hu.restrict hx) (hv'.restrict hx)]
      rw [shuffles, List.map_append, List.sum_append, ← h₁, ← h₂]
      exact integral_product hlr (ha.mul_continuousOn (cont_raw hu'))
        (hb.mul_continuousOn (cont_raw hv'))

end PolylogDepth.Ratios.Shuffle
