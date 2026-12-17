module

public import OML.PolylogDepth.AbsoluteRay

/-!
# Splitting the truncated coefficients at an interior base point

In the separated expansion each term is a source factor depending on u
times a word integrated from 1/2 to v. Moving the outer integration
limit from u to 1/2 introduces a second separated term with a minus sign.
This implements the path composition argument without choosing branches
of logarithms.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Filter Topology Set intervalIntegral
open scoped Interval
open MeasureTheory (volume)

abbrev Kernel := ℝ → ℝ → ℂ

def Inside (u : ℝ) : Prop := u ∈ Ioo (0 : ℝ) 1

inductive Separated (p : PathData) : Kernel → Prop
  | basic (f : ℝ → ℂ) (w : Word) (z : ℂ)
      (hf : Accurate (fun t => f (Real.exp (-t))) z) (hp : p.allows w) :
      Separated p (fun u v => f u * raw p.γ (1/2) w v)
  | sub {F G : Kernel} (hF : Separated p F) (hG : Separated p G) :
      Separated p (fun u v => F u v - G u v)
  | congr {F G : Kernel} (hF : Separated p F)
      (h : ∀ u v, Inside u → Inside v → F u v = G u v) : Separated p G

variable {p : PathData} {u v : ℝ} {w : Word} {a : Option Pole} {F G : Kernel}

theorem cons_allows (ha : p.allows [a]) (hp : p.allows w) : p.allows (a :: w) := by
  intro b hb
  rcases List.mem_cons.mp hb with hh | hh
  · exact ha b (List.mem_singleton.mpr hh)
  exact hp b hh

theorem Separated.integrable (h : Separated p F) (ha : p.allows [a])
    (hu : Inside u) (hv : Inside v) :
    IntervalIntegrable (fun t => form p (letterPole a) t * F u t) volume u v := by
  induction h with
  | basic f w z hf hp =>
    have hh := raw_integrable (cons_allows ha hp) hu hv half_interior
    simpa only [mul_left_comm (f u)] using hh.const_mul (f u)
  | sub _ _ ih jh =>
    simp only [mul_sub]
    exact ih.sub jh
  | congr _ he ih =>
    apply ih.congr_uIoo
    intro x hx
    have hx' : Inside x := ordConnected_Ioo.uIcc_subset hu hv (uIoo_subset_uIcc_self hx)
    simp only [he u x hu hx']

def prepend (p : PathData) (a : Option Pole) (F : Kernel) : Kernel :=
  fun u v => ∫ t in u..v, form p (letterPole a) t * F u t

theorem Separated.prepend (h : Separated p F) (ha : p.allows [a]) :
    Separated p (Absolute.prepend p a F) := by
  induction h with
  | basic f w z hf hp =>
    have hw := cons_allows ha hp
    obtain ⟨y, hy⟩ := raw_accurate hw (source_ray p)
    have h₁ := Separated.basic f _ _ hf hw
    have h₂ := Separated.basic (fun u => f u * raw p.γ (1/2) (a :: w) u)
      [] _ (hf.mul hy) (show p.allows [] from fun _ h => by simp at h)
    apply (h₁.sub h₂).congr
    intro u v hu hv
    have hs : (∫ t in u..v, form p (letterPole a) t * raw p.γ (1/2) w t) =
        raw p.γ (1/2) (a :: w) v - raw p.γ (1/2) (a :: w) u :=
      eq_sub_of_add_eq' (integral_add_adjacent_intervals
        (raw_integrable hw half_interior hu half_interior)
        (raw_integrable hw hu hv half_interior))
    simp only [Absolute.prepend, show raw p.γ (1/2) [] v = 1 from rfl, mul_one]
    rw [← mul_sub, ← hs, ← integral_const_mul]
    apply integral_congr
    intro t _
    exact mul_left_comm _ _ _
  | sub hF hG ih jh =>
    apply (ih.sub jh).congr
    intro u v hu hv
    simp only [Absolute.prepend, mul_sub, intervalIntegral.integral_sub
      (hF.integrable ha hu hv) (hG.integrable ha hu hv)]
  | congr _ he ih =>
    apply ih.congr
    intro u v hu hv
    apply integral_congr
    intro x hx
    have hx' : Inside x := ordConnected_Ioo.uIcc_subset hu hv hx
    simp only [he u x hu hx']

theorem separated_raw (hp : p.allows w) : Separated p (fun u v => raw p.γ u w v) := by
  induction w with
  | nil =>
    apply (Separated.basic (fun _ => 1) [] 1 (Accurate.const 1) hp).congr
    intro u v _ _
    simp [raw]
  | cons a w ih =>
    exact (ih (allows_tail hp)).prepend (fun b hb => hp b (List.mem_cons.mpr
      (.inl (List.mem_singleton.mp hb))))

/-- The order of the two regularizations is the order of Definition 1.1. -/
def Regular (p : PathData) (F : Kernel) (z : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, (∀ v, Inside v → Accurate (fun t => F (Real.exp (-t)) v) (f v)) ∧
    (p.puncture → Accurate (fun t => f (1 - Real.exp (-t))) z) ∧
    (¬p.puncture → Tendsto (fun t => f (1 - Real.exp (-t))) atTop (𝓝 z))

variable {z y : ℂ}

theorem Regular.congr (h : Regular p F z)
    (he : ∀ v, Inside v → ∀ᶠ t : ℝ in atTop, F (Real.exp (-t)) v = G (Real.exp (-t)) v) :
    Regular p G z := by
  obtain ⟨f, hf, ha, hb⟩ := h
  exact ⟨f, fun v hv => (hf v hv).congr (he v hv), ha, hb⟩

theorem Regular.const (p : PathData) (z : ℂ) : Regular p (fun _ _ => z) z :=
  ⟨fun _ => z, fun _ _ => Accurate.const z, fun _ => Accurate.const z,
    fun _ => tendsto_const_nhds⟩

theorem Regular.add (hf : Regular p F z) (hg : Regular p G y) :
    Regular p (fun u v => F u v + G u v) (z + y) := by
  obtain ⟨f, hf, ha, hb⟩ := hf
  obtain ⟨g, hg, hc, hd⟩ := hg
  exact ⟨fun v => f v + g v, fun v hv => (hf v hv).add (hg v hv),
    fun h => (ha h).add (hc h), fun h => (hb h).add (hd h)⟩

theorem Regular.sub (hf : Regular p F z) (hg : Regular p G y) :
    Regular p (fun u v => F u v - G u v) (z - y) := by
  obtain ⟨f, hf, ha, hb⟩ := hf
  obtain ⟨g, hg, hc, hd⟩ := hg
  exact ⟨fun v => f v - g v, fun v hv => (hf v hv).sub (hg v hv),
    fun h => (ha h).sub (hc h), fun h => (hb h).sub (hd h)⟩

theorem Regular.mul (hf : Regular p F z) (hg : Regular p G y) :
    Regular p (fun u v => F u v * G u v) (z * y) := by
  obtain ⟨f, hf, ha, hb⟩ := hf
  obtain ⟨g, hg, hc, hd⟩ := hg
  exact ⟨fun v => f v * g v, fun v hv => (hf v hv).mul (hg v hv),
    fun h => (ha h).mul (hc h), fun h => (hb h).mul (hd h)⟩

theorem Separated.regular (h : Separated p F) : ∃ z, Regular p F z := by
  induction h with
  | basic f w z hf hp =>
    by_cases h : p.puncture
    · obtain ⟨y, hy⟩ := raw_accurate hp (target_ray p h)
      exact ⟨z*y, fun v => z * raw p.γ (1/2) w v,
        fun v _ => hf.mul (Accurate.const _), fun _ => (Accurate.const z).mul hy,
        fun hn => (hn h).elim⟩
    exact ⟨_, fun v => z * raw p.γ (1/2) w v, fun v _ => hf.mul (Accurate.const _),
      fun hn => (h hn).elim, fun _ => (raw_ordinary hp h).const_mul z⟩
  | sub _ _ ih jh =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := jh
    exact ⟨_, hx.sub hy⟩
  | congr _ he ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨_, hx.congr (fun v hv => near_source.mono fun t ht => he _ v ht hv)⟩

theorem Regular.has (h : Regular p (fun u v => raw p.γ u w v) z) :
    HasCoefficient p w z := by
  obtain ⟨f, hf, ha, hb⟩ := h
  exact ⟨f, fun v hv => (hf _ hv).constant, fun hp => (ha hp).constant, hb⟩

theorem coefficient_exists (hp : p.allows w) : ∃ z, HasCoefficient p w z := by
  obtain ⟨z, hz⟩ := (separated_raw hp).regular
  exact ⟨z, hz.has⟩

end PolylogDepth.Absolute
