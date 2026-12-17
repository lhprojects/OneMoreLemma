module

public import OML.PolylogDepth.AbsoluteGroup
public import OML.PolylogDepth.AngularComposition

/-!
# Composition of regularized coefficients

Split a path at an arbitrary interior parameter. The prefix of each cut
is integrated on the final part and the suffix on the initial part.
Both pieces have genuine expansions at their possibly singular endpoints.
The formula in the series algebra then follows by taking constant terms.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Filter Set Ratios.Shuffle
open scoped Classical Interval

variable {p : PathData} {w : Word} {c : ℝ}

def endCut (p : PathData) (t : ℝ) : ℝ :=
  if p.puncture then 1 - Real.exp (-t) else 1

theorem initial_part (hp : p.allows w) (hc : Inside c) :
    ∃ z, Accurate (fun t => raw p.γ (Real.exp (-t)) w c) z := by
  obtain ⟨f, hf, _⟩ := regular_coefficient hp
  exact ⟨f c, hf c hc⟩

theorem final_part (hp : p.allows w) (hc : Inside c) :
    ∃ z, Accurate (fun t => raw p.γ c w (endCut p t)) z := by
  by_cases h : p.puncture
  · simpa only [endCut, h, ite_true] using raw_accurate_from hc hp (target_ray p h)
  simp only [endCut, h, ite_false]
  exact ⟨_, Accurate.const _⟩

def firstSeries (p : PathData) (c : ℝ) (hc : Inside c) : Action.Series :=
  fun w => if hp : p.allows w then Classical.choose (initial_part hp hc) else 0

def lastSeries (p : PathData) (c : ℝ) (hc : Inside c) : Action.Series :=
  fun w => if hp : p.allows w then Classical.choose (final_part hp hc) else 0

theorem cuts_concat (f g : Action.Series) (w : Word) :
    Angular.cuts w (fun u v => f u * g v) = Action.concat f g w := by
  induction w generalizing f with
  | nil => simp [Angular.cuts, Action.concat]
  | cons a w ih =>
    rw [Angular.cuts, ih (fun u => f (a :: u))]
    simp only [Action.concat, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [add_comm]

theorem Accurate.cuts {f : Word → Word → ℝ → ℂ} {g : Word → Word → ℂ}
    (h : ∀ u v, u ++ v = w → Accurate (f u v) (g u v)) :
    Accurate (fun t => Angular.cuts w (fun u v => f u v t)) (Angular.cuts w g) := by
  induction w generalizing f g with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    exact (h [] _ rfl).add (ih (f := fun u => f (a :: u)) (g := fun u => g (a :: u))
      fun u v huv => h _ _ (by rw [List.cons_append, huv]))

theorem raw_join {x y : ℝ} (hf : Forms p.γ x y w) (hc : c ∈ [[x,y]]) :
    raw p.γ x w y = Angular.cuts w (fun u v => raw p.γ c u y * raw p.γ x v c) := by
  simpa only [Angular.iter_raw] using
    (Angular.iter_join (ω := fun a t => deriv p.γ t / (p.γ t - letterPole a))
      hf hc right_mem_uIcc)

theorem truncated_join (hp : p.allows w) (hc : Inside c) :
    ∀ᶠ t : ℝ in atTop, truncated p w t = Angular.cuts w
      (fun u v => raw p.γ c u (endCut p t) * raw p.γ (Real.exp (-t)) v c) := by
  filter_upwards [near_source, near_target,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hc.1,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hc.2)] with t ht hu hl hr
  apply raw_join
  · by_cases h : p.puncture
    · simpa [endCut, h] using forms_of_allows hp ht hu
    simpa [endCut, h] using forms_ordinary ht hp h
  · apply mem_uIcc.mpr
    refine .inl ⟨hl.le, ?_⟩
    split
    · linarith
    exact hc.2.le

theorem composition (p : PathData) (hc : Inside c) :
    coefficient p = Action.concat (lastSeries p c hc) (firstSeries p c hc) := by
  funext w
  rw [← cuts_concat]
  by_cases hp : p.allows w
  · have hh : Accurate (truncated p w) (coefficient p w) :=
      truncated_accurate hp (has_coefficient hp)
    apply (hh.congr (truncated_join hp hc)).unique
    apply Accurate.cuts (f := fun u v t => raw p.γ c u (endCut p t) * raw p.γ (Real.exp (-t)) v c)
    intro u v huv
    have hu : p.allows u := fun a ha => hp a (huv ▸ List.mem_append_left _ ha)
    have hv : p.allows v := fun a ha => hp a (huv ▸ List.mem_append_right _ ha)
    simp only [lastSeries, firstSeries, dite_eq_left hu, dite_eq_left hv]
    exact (Classical.choose_spec (final_part hu hc)).mul
      (Classical.choose_spec (initial_part hv hc))
  rw [coefficient_zero hp, cuts_concat, Action.concat]
  symm
  apply Finset.sum_eq_zero
  intro i _
  by_cases hu : p.allows (w.take i)
  · have hv : ¬p.allows (w.drop i) := by
      intro hv
      apply hp
      intro a ha
      have hh : some a ∈ w.take i ++ w.drop i := by rwa [List.take_append_drop]
      exact (List.mem_append.mp hh).elim (hu a) (hv a)
    simp [firstSeries, hv]
  simp [lastSeries, hu]

end PolylogDepth.Absolute
