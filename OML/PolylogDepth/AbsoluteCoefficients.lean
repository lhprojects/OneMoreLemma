module

public import OML.PolylogDepth.AbsoluteSplit
public import OML.PolylogDepth.AbsolutePaths

/-!
# Existence and shuffle multiplication of regularized coefficients

For a fixed path and any allowed word the integral of Definition 1.1
admits both regularizations. Their stronger remainder estimates justify
taking the two constant terms of the usual product identity.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Filter Topology Ratios.Shuffle
open scoped Classical

variable {p : PathData} {u v w : Word} {F : Kernel} {x y : ℂ}

theorem Regular.unique (hx : Regular p F x) (hy : Regular p F y) : x = y := by
  obtain ⟨f, hf, ha, hb⟩ := hx
  obtain ⟨g, hg, hc, hd⟩ := hy
  have he : (fun t => f (1 - Real.exp (-t))) =ᶠ[atTop]
      (fun t => g (1 - Real.exp (-t))) :=
    near_target.mono fun _ ht => (hf _ ht).unique (hg _ ht)
  by_cases hp : p.puncture
  · exact ((ha hp).congr he).unique (hc hp)
  exact tendsto_nhds_unique ((hb hp).congr' he) (hd hp)

/-- Its value outside the allowed domain will never be used. -/
def coefficient (p : PathData) (w : Word) : ℂ :=
  if hp : p.allows w then Classical.choose (separated_raw hp).regular else 0

theorem regular_coefficient (hp : p.allows w) :
    Regular p (fun u v => raw p.γ u w v) (coefficient p w) := by
  rw [coefficient, dite_eq_left hp]
  exact Classical.choose_spec (separated_raw hp).regular

theorem has_coefficient (hp : p.allows w) : HasCoefficient p w (coefficient p w) :=
  (regular_coefficient hp).has

theorem regular_list (l : List Word) (h : ∀ w ∈ l, p.allows w) :
    Regular p (fun u v => (l.map (fun w => raw p.γ u w v)).sum)
      (l.map (coefficient p)).sum := by
  induction l with
  | nil => exact Regular.const p 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (regular_coefficient (h _ List.mem_cons_self)).add
      (ih fun _ hw => h _ (List.mem_cons_of_mem _ hw))

theorem shuffle_coefficient (hp : p.allows (u ++ v)) :
    coefficient p u * coefficient p v = ((shuffles u v).map (coefficient p)).sum := by
  have hu : p.allows u := fun a ha => hp a (List.mem_append_left _ ha)
  have hv : p.allows v := fun a ha => hp a (List.mem_append_right _ ha)
  have hh := regular_list (shuffles u v) (fun _ hw => allows_perm hp (perm_of_mem hw))
  refine Regular.unique (Regular.congr
    ((regular_coefficient hu).mul (regular_coefficient hv)) ?_) hh
  intro r hr
  filter_upwards [near_source,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hr.1] with t ht he
  exact raw_mul he.le (forms_of_allows hu ht hr) (forms_of_allows hv ht hr)

theorem coefficients : Coefficients coefficient :=
  ⟨fun _ _ hp => has_coefficient hp, fun _ _ _ hp => shuffle_coefficient hp⟩

end PolylogDepth.Absolute
