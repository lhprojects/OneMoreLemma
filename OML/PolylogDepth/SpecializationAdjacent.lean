module

public import OML.PolylogDepth.SpecializationTranslate
public import OML.PolylogDepth.SpecializationUpper
public import OML.PolylogDepth.SpecializationGerms

/-!
# Numerical convergence in the fixed-forms step of Section 4

The adjacent differential decays exponentially in the logarithmic
parameter and dominates the logarithms from the remaining forms.
Reversal handles the source. Splitting at the midpoint then allows
independent displacements, even if internal labels meet either endpoint.
The last two theorems use the normalized differentials of the frames.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization
open Set Absolute Action PathClasses Ratios.Shuffle
open scoped Classical Interval
variable {p : PathData} {u v : ℝ} {w : Word}

private def segmentSeries (p : PathData) (u v : ℝ) : Action.Series :=
  fun w => if p.allows w then raw p.γ u w v else 0

private theorem segment_group (p : PathData) (hu : Inside u) (hv : Inside v) (hle : u ≤ v) :
    GroupLike (segmentSeries p u v) := by
  refine ⟨by simp [segmentSeries,PathData.allows,raw],?_⟩
  intro a b
  rw [action_shuffles]
  by_cases h : p.allows (a ++ b)
  · have ha : p.allows a := fun i hi => h i (List.mem_append_left _ hi)
    have hb : p.allows b := fun i hi => h i (List.mem_append_right _ hi)
    rw [show segmentSeries p u v a = raw p.γ u a v from ite_eq_left ha,
      show segmentSeries p u v b = raw p.γ u b v from ite_eq_left hb,
      raw_mul hle (forms_of_allows ha hu hv) (forms_of_allows hb hu hv)]
    exact congrArg List.sum (List.map_congr_left fun _ hw => ite_eq_left
      (allows_perm h (perm_of_mem hw)))
  have hz : ((Ratios.Shuffle.shuffles a b).map (segmentSeries p u v)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right (fun hw' => h (allows_perm hw' (perm_of_mem hw).symm))
  rw [hz]
  by_cases ha : p.allows a
  · have hb : ¬ p.allows b := fun hb => h fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)
    simp [segmentSeries,hb]
  simp [segmentSeries,ha]

private theorem segment_inverse (p : PathData) (hu : Inside u) (hv : Inside v) :
    concat (segmentSeries p v u) (segmentSeries p u v) = basis [] := by
  funext w
  by_cases hw : p.allows w
  · have he := Angular.iter_join (ω := fun a t => deriv p.γ t / (p.γ t - letterPole a))
      (forms_of_allows hw hu hv) right_mem_uIcc left_mem_uIcc
    simp only [Angular.iter_raw,raw_self,cuts_concat (fun a => raw p.γ v a u)
      (fun a => raw p.γ u a v)] at he
    rw [basis,he]
    apply Finset.sum_congr rfl
    intro i _
    have hl : p.allows (w.take i) := fun a ha => hw a (List.mem_of_mem_take ha)
    have hr : p.allows (w.drop i) := fun a ha => hw a (List.mem_of_mem_drop ha)
    simp [segmentSeries,hl,hr]
  have hn : w ≠ [] := by rintro rfl; exact hw (by simp [PathData.allows])
  rw [basis,ite_eq_right hn]
  apply Finset.sum_eq_zero
  intro i _
  by_cases ha : p.allows (w.take i)
  · have hb : ¬ p.allows (w.drop i) := by
      intro hb
      apply hw
      intro a h
      have hh : some a ∈ w.take i ++ w.drop i := by rwa [List.take_append_drop]
      exact (List.mem_append.mp hh).elim (ha a) (hb a)
    simp [segmentSeries,hb]
  simp [segmentSeries,ha]

/-- Reversal on a compact ordinary subinterval. The path can have
corners, so we use shuffle and composition instead of smoothness. -/
theorem raw_reverse (hu : Inside u) (hv : Inside v) (hle : u ≤ v) (hw : p.allows w) :
    raw p.γ u w v = (-1 : ℂ)^w.length * raw p.γ v w.reverse u := by
  have he : segmentSeries p v u = reversal (segmentSeries p u v) := by
    rw [← concat_unit (segmentSeries p v u), ← reversal_right_inverse (segment_group p hu hv hle),
      ← concat_assoc, segment_inverse p hu hv, unit_concat]
  have hr : p.allows w.reverse := fun a ha => hw a (List.mem_reverse.mp ha)
  have he' := congrFun he w.reverse
  simp only [reversal, List.length_reverse, List.reverse_reverse, segmentSeries, ite_eq_left hr, ite_eq_left hw] at he'
  rw [he',← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end PolylogDepth.Specialization

namespace PolylogDepth.Specialization
open Absolute Asymptotics Logarithms Filter Topology Set
open scoped Classical Interval

private theorem pull_fast (b c a : ℂ) (he : b ≠ a) : Fast (pull b c a) := by
  have ht : Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  have hd : Tendsto (fun t : ℝ => (b + (Real.exp (-t) : ℂ)*c - a)⁻¹) atTop (𝓝 (b-a)⁻¹) := by
    apply Tendsto.inv₀ _ (sub_ne_zero.mpr he)
    simpa using ((ht.mul_const c).const_add b).sub_const a
  have hb : (fun t : ℝ => (Real.exp (-t) : ℂ)) =O[atTop] fun t => Real.exp (-(1*t)) :=
    isBigO_of_le _ (by intro t; simp only [one_mul, Complex.norm_real, le_refl])
  refine ⟨1,zero_lt_one,?_⟩
  have hh := (hb.const_mul_left (-c)).mul (hd.isBigO_one ℝ)
  unfold pull
  simpa only [div_eq_mul_inv,mul_one,neg_mul,mul_comm c] using hh

variable {p : PathData} {w : Word} {u : ℝ}

theorem ray_limit (hu : Inside u) (hp : p.allows w) {ρ : ℝ → ℝ} {b c : ℂ}
    (hr : Ray p ρ b c) (ha : ∀ a ∈ w.head?, b ≠ letterPole a) :
    ∃ z, Tendsto (fun t => raw p.γ u w (ρ t)) atTop (𝓝 z) := by
  cases w with
  | nil => exact ⟨1,tendsto_const_nhds⟩
  | cons a w =>
    obtain ⟨_,P,_,hP⟩ := raw_accurate_from hu (allows_tail hp) hr
    have hg := pull_fast b c (letterPole a) (ha a rfl)
    have hfast : Fast (fun t => pull b c (letterPole a) t * raw p.γ u w (ρ t)) := by
      exact ((hg.mul hP).add (hg.poly P)).congr (.of_forall fun t => by ring)
    obtain ⟨z,hz⟩ := Fast.primitive (f := fun t => raw p.γ u (a :: w) (ρ t)) hfast (by
      filter_upwards [hr.2] with t ht
      obtain ⟨hx,he,d,r,hd,hs,hd'⟩ := ht
      have hh := (raw_derivative hp hu hx hs).scomp t hd
      rw [Complex.real_smul,he,← mul_assoc,← mul_div_assoc,hd'] at hh
      exact hh)
    exact ⟨z,by simpa only [sub_add_cancel,zero_add] using hz.vanish.add_const z⟩

theorem near_left_limit (hu : Inside u) (hp : p.allows w)
    (ha : ∀ a ∈ w.getLast?, (0 : ℂ) ≠ letterPole a) :
    Tendsto (fun t => raw p.γ (Real.exp (-t)) w u) atTop (𝓝 (firstSeries p u hu w)) := by
  have hr : p.allows w.reverse := fun a hh => hp a (List.mem_reverse.mp hh)
  obtain ⟨z,hz⟩ := ray_limit hu hr (source_ray p) (by simpa using ha)
  have he : Tendsto (fun t => raw p.γ (Real.exp (-t)) w u) atTop
      (𝓝 ((-1 : ℂ)^w.length * z)) := by
    apply (hz.const_mul _).congr'
    filter_upwards [near_source,Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hu.1]
      with t ht ht'
    exact (raw_reverse ht hu ht'.le hp).symm
  rw [firstSeries,dite_eq_left hp,(Classical.choose_spec (initial_part hp hu)).constant.unique
    (.of_limit he)]
  exact he

theorem near_right_limit (hu : Inside u) (hp : p.allows w)
    (ha : ∀ a ∈ w.head?, (p.b : ℂ) ≠ letterPole a) :
    Tendsto (fun t => raw p.γ u w (1-Real.exp (-t))) atTop (𝓝 (lastSeries p u hu w)) := by
  have hh : ∃ z, Tendsto (fun t => raw p.γ u w (1-Real.exp (-t))) atTop (𝓝 z) := by
    by_cases h : p.puncture
    · exact ray_limit hu hp (target_ray p h) ha
    exact ⟨_,raw_ordinary_from hu hp h⟩
  obtain ⟨z,hz⟩ := hh
  rw [(last_constant hp hu).unique (.of_limit hz)]
  exact hz

/-- The two logarithmic parameters can grow at unrelated rates. -/
theorem adjacent_limit {ι : Type*} {l : Filter ι} {s t : ι → ℝ}
    (hs : Tendsto s l atTop) (ht : Tendsto t l atTop) (hp : p.allows w)
    (ha : ∀ a ∈ w.getLast?, (0 : ℂ) ≠ letterPole a)
    (hb : ∀ a ∈ w.head?, (p.b : ℂ) ≠ letterPole a) :
    Tendsto (fun i => raw p.γ (Real.exp (-s i)) w (1-Real.exp (-t i))) l
      (𝓝 (coefficient p w)) := by
  let c : ℝ := 1/2
  have hc : Inside c := half_interior
  let f (i : ι) (u : Word) := raw p.γ c u (1-Real.exp (-t i))
  let g (i : ι) (v : Word) := raw p.γ (Real.exp (-s i)) v c
  rw [composition p hc,Action.concat]
  have hsum (n : ℕ) (_ : n ∈ Finset.range (w.length+1)) :
      Tendsto (fun i => f i (w.take n) * g i (w.drop n)) l
        (𝓝 (lastSeries p c hc (w.take n) * firstSeries p c hc (w.drop n))) := by
    have hu : p.allows (w.take n) := fun a h => hp a (List.mem_of_mem_take h)
    have hv : p.allows (w.drop n) := fun a h => hp a (List.mem_of_mem_drop h)
    have ha' (a) (h : a ∈ (w.drop n).getLast?) : (0 : ℂ) ≠ letterPole a := by
      apply ha a
      obtain ⟨r,hr⟩ := List.getLast?_eq_some_iff.mp h
      exact List.getLast?_eq_some_iff.mpr ⟨w.take n ++ r,by
        rw [List.append_assoc,← hr,List.take_append_drop]⟩
    have hb' (a) (h : a ∈ (w.take n).head?) : (p.b : ℂ) ≠ letterPole a := by
      apply hb a
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp h
      exact List.head?_eq_some_iff.mpr ⟨r ++ w.drop n,by
        rw [← List.cons_append,← hr,List.take_append_drop]⟩
    exact ((near_right_limit hc hu hb').comp ht).mul ((near_left_limit hc hv ha').comp hs)
  refine (tendsto_finsetSum _ hsum).congr' ?_
  filter_upwards [hs.eventually near_source,ht.eventually near_target,
    hs.eventually (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hc.1),
    ht.eventually (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hc.2))]
    with i hi hj hleft hright
  have he := raw_join (forms_of_allows hp hi hj) (mem_uIcc.mpr
    (.inl (show Real.exp (-s i) ≤ c ∧ c ≤ 1-Real.exp (-t i) from ⟨hleft.le,by linarith⟩)))
  rw [cuts_concat (f i) (g i)] at he
  exact he.symm

end PolylogDepth.Specialization

namespace PolylogDepth.Specialization
open Absolute Filter Topology
open scoped Classical

/-- Each differential carries one inverse Tate period. The recursion
takes the outermost letter first. -/
def normalizedRaw (γ : ℝ → ℂ) (u : ℝ) : List k → ℝ → ℂ
  | [], _ => 1
  | a :: w, v =>
    ∫ t in u..v, (deriv γ t / (tatePeriod * (γ t - (a : ℂ)))) * normalizedRaw γ u w t

private theorem pole_letter (x : k) : letterPole (letter x) = (x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx,letter,letterPole]
  simp [letter,hx,letterPole]

private theorem sub_coe (x a : k) : ((x-a : k) : ℂ) = (x : ℂ) - a := rfl

theorem normalized_translate (γ : ℝ → ℂ) (a : k) (u v : ℝ) (w : List k) :
    normalizedRaw (fun t => γ t + a) u w v =
      (tatePeriod⁻¹)^w.length * raw γ u (w.map (fun x => letter (x-a))) v := by
  induction w generalizing v with
  | nil => simp [normalizedRaw,raw]
  | cons x w ih =>
    rw [normalizedRaw,List.length_cons,pow_succ,List.map_cons,raw,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [ih,deriv_add_const,pole_letter,sub_coe,
      show γ t + a - (x : ℂ) = γ t - ((x : ℂ) - a) by ring]
    simp only [div_eq_mul_inv,mul_inv]
    ring

/-- Undo the translation in the definition of the branch set. Frame
labels are listed in the opposite order from the integration recursion. -/
def Entry.integral (e : Entry) (p : PathData) (u v : ℝ) : ℂ :=
  normalizedRaw (fun t => p.γ t + e.source) u (List.ofFn e.labels).reverse v

theorem Entry.integral_eq (e : Entry) (p : PathData) (u v : ℝ) :
    e.integral p u v = (tatePeriod⁻¹)^e.wt * raw p.γ u e.word v := by
  simp only [integral,normalized_translate,List.length_reverse,List.length_ofFn,
    List.map_reverse,List.map_ofFn,Function.comp_def,Entry.word]

variable {e : Entry} {p : PathData}

/-- Arbitrary words still have a simultaneous logarithmic constant.
At an ordinary endpoint there is no need to cut off the final end. -/
theorem Entry.integral_constant (hp : p.allows e.word) :
    Accurate (fun t => e.integral p (Real.exp (-t)) (endCut p t))
      ((tatePeriod⁻¹)^e.wt * coefficient p e.word) := by
  simp only [Entry.integral_eq]
  exact (Accurate.const _).mul (truncated_accurate hp (has_coefficient hp))

private theorem adjacent_letters {x b a : k} {v : List k} (h : Adjacent x b a v) :
    let w := ((a :: v).map (fun c => letter (c-x))).reverse
    (∀ i ∈ w.getLast?, (0 : ℂ) ≠ letterPole i) ∧
    (∀ i ∈ w.head?, ((b-x : k) : ℂ) ≠ letterPole i) := by
  dsimp only
  constructor
  · intro i hi
    simp only [List.getLast?_reverse,List.map_cons,List.head?_cons,Option.mem_some_iff] at hi
    subst i
    rw [pole_letter,sub_coe]
    exact (sub_ne_zero.mpr h.1).symm
  intro i hi
  rw [List.head?_reverse,List.getLast?_map] at hi
  cases hz : (a :: v).getLast? with
  | none => simp [hz] at hi
  | some z =>
    simp [hz] at hi
    subst i
    rw [pole_letter,sub_coe,sub_coe]
    exact fun eq => h.2 z hz (sub_left_inj.mp eq.symm)

/-- Condition (98) gives an actual complex limit, even with repeated
internal labels. This concerns numbers on a chosen path and makes no
identification of rational Hodge frames. -/
theorem Entry.integral_limit {a : k} {v : List k}
    (hw : List.ofFn e.labels = a :: v) (h : Adjacent e.source e.target a v)
    (hb : p.b = e.target - e.source) (hp : p.allows e.word)
    {ι : Type*} {l : Filter ι} {s t : ι → ℝ} (hs : Tendsto s l (𝓝[>] 0)) (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun i => e.integral p (s i) (1-t i)) l
      (𝓝 ((tatePeriod⁻¹)^e.wt * coefficient p e.word)) := by
  have he : e.word = ((a :: v).map (fun c => letter (c-e.source))).reverse := by
    rw [← hw,List.map_ofFn]
    rfl
  have ha := adjacent_letters h
  simp only [Entry.integral_eq]
  have hlog := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have H := adjacent_limit (hlog.comp hs) (hlog.comp ht) hp (by rw [he]; exact ha.1)
    (by rw [he,hb]; exact ha.2)
  apply (H.const_mul _).congr'
  filter_upwards [hs.eventually self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin]
    with i hi hj
  simp only [Function.comp_apply,neg_neg,Real.exp_log (show 0 < s i from hi),
    Real.exp_log (show 0 < t i from hj)]

end PolylogDepth.Specialization
