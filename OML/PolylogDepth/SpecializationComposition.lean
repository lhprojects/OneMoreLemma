module

public import OML.PolylogDepth.SpecializationLoops

/-!
# Comparison on a common alphabet and changes on subpaths

Restrict the punctures to the letters of the chosen word. Then
analytic continuation on disks compares unchanged pieces, and the
composition formula moves a change on the initial or final piece
to the corresponding end of the series for the whole path.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Action Absolute PathClasses Filter Set Logarithms
open scoped Classical Topology

variable {p q r : PathData} {u w : Word} {c : ℝ} {f g f' g' : Series}

def alphabet (w : Word) : Finset Pole := (w.filterMap id).toFinset

/-- Drop extraneous marked points, retaining the parametrization. The
terminal ray remains available whenever the new endpoint requires it. -/
def commonPath (p : PathData) (w : Word) (hp : p.allows w) : PathData where
  S := alphabet w
  b := p.b
  v := p.v
  γ := p.γ
  piecewise := p.piecewise
  source := p.source
  target := p.target
  avoids t ht := ⟨(p.avoids t ht).1, fun a ha =>
    (p.avoids t ht).2 a (hp a ((pole_mem_filter w a).mp ha))⟩
  initial := p.initial
  terminal := by
    rintro (hb | ⟨a, ha, he⟩)
    · exact p.terminal (Or.inl hb)
    · exact p.terminal (Or.inr ⟨a, hp a ((pole_mem_filter w a).mp ha), he⟩)

theorem allows_alphabet (hp : p.S = alphabet w) : p.allows w := by
  intro a ha
  rw [hp]
  exact (pole_mem_filter w a).mpr ha

theorem allows_subset (hp : p.allows w) (hu : u ⊆ w) : p.allows u := fun a ha => hp a (hu ha)

/-- For a fixed curve the coefficient is independent of surplus
punctures. An ordinary limit is already a constant-term expansion. -/
theorem curve_eq (hp : p.allows w) (hq : q.allows w) (h : p.γ = q.γ) :
    coefficient p w = coefficient q w := by
  obtain ⟨F, hF, ha, hb⟩ := has_coefficient hp
  obtain ⟨G, hG, hc, hd⟩ := has_coefficient hq
  have he : (fun t => F (1 - Real.exp (-t))) =ᶠ[atTop]
      (fun t => G (1 - Real.exp (-t))) := by
    rw [h] at hF
    exact near_target.mono fun _ ht => (hF _ ht).unique (hG _ ht)
  have h₁ := (show LogConstant (fun t => F (1 - Real.exp (-t))) (coefficient p w) from
    if ht : p.puncture then ha ht else .of_limit (hb ht))
  have h₂ := (show LogConstant (fun t => G (1 - Real.exp (-t))) (coefficient q w) from
    if ht : q.puncture then hc ht else .of_limit (hd ht))
  exact (h₁.congr he).unique h₂

/-- Equality of series restricted to the common alphabet. -/
def Agree (w : Word) (f g : Series) : Prop := ∀ u : Word, u ⊆ w → f u = g u

theorem Agree.refl (w : Word) (f : Series) : Agree w f f := fun _ _ => rfl

theorem Agree.trans {h : Series} (e : Agree w f g) (e' : Agree w g h) :
    Agree w f h := fun _ hu => (e _ hu).trans (e' _ hu)

theorem Agree.concat (hf : Agree w f f') (hg : Agree w g g') :
    Agree w (concat f g) (concat f' g') := by
  intro v hv
  apply Finset.sum_congr rfl
  intro i _
  rw [hf (v.take i) (fun _ h => hv (List.mem_of_mem_take h)),
    hg (v.drop i) (fun _ h => hv (List.mem_of_mem_drop h))]

private theorem raw_agree {a b : ℝ} (hp : p.allows w) (hq : q.allows w)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hp' : p.puncture → b < 1)
    (hq' : q.puncture → b < 1) (h : EqOn p.γ q.γ (Icc a b)) :
    raw p.γ a w b = raw q.γ a w b := by
  have hs := segment_of_allows hp ha hab hb hp'
  have ht := segment_of_allows hq ha hab hb hq'
  have hj := joined_start (hs.safe _ (left_mem_Icc.mpr hab)) (h (left_mem_Icc.mpr hab))
  exact (hj.follow_eq hs ht le_rfl hab h).eq (h (right_mem_Icc.mpr hab))

theorem first_agree (hp : p.allows w) (hq : q.allows w) (hc : Inside c)
    (h : EqOn p.γ q.γ (Icc 0 c)) :
    Agree w (firstSeries p c hc) (firstSeries q c hc) := by
  intro v hv
  have h₁ := allows_subset hp hv
  have h₂ := allows_subset hq hv
  rw [firstSeries, firstSeries, dite_eq_left h₁, dite_eq_left h₂]
  refine ((Classical.choose_spec (initial_part h₁ hc)).congr ?_).unique
    (Classical.choose_spec (initial_part h₂ hc))
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hc.1] with t ht
  exact raw_agree h₁ h₂ (Real.exp_pos _) ht.le hc.2.le (fun _ => hc.2) (fun _ => hc.2)
    (h.mono (Icc_subset_Icc (Real.exp_pos _).le le_rfl))

theorem last_agree (hp : p.allows w) (hq : q.allows w) (hc : Inside c)
    (he : p.puncture ↔ q.puncture) (h : EqOn p.γ q.γ (Icc c 1)) :
    Agree w (lastSeries p c hc) (lastSeries q c hc) := by
  intro v hv
  have h₁ := allows_subset hp hv
  have h₂ := allows_subset hq hv
  rw [lastSeries, lastSeries, dite_eq_left h₁, dite_eq_left h₂]
  refine ((Classical.choose_spec (final_part h₁ hc)).congr ?_).unique
    (Classical.choose_spec (final_part h₂ hc))
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (sub_pos.mpr hc.2)] with t ht
  by_cases hh : p.puncture
  · simp only [endCut, ite_eq_left hh, ite_eq_left (he.mp hh)]
    have hb := sub_lt_self 1 (Real.exp_pos (-t))
    exact raw_agree h₁ h₂ hc.1 (by linarith) hb.le (fun _ => hb) (fun _ => hb)
      (h.mono (Icc_subset_Icc le_rfl hb.le))
  · have hh' : ¬ q.puncture := mt he.mpr hh
    simp only [endCut, ite_eq_right hh, ite_eq_right hh']
    exact raw_agree h₁ h₂ hc.1 hc.2.le le_rfl (fun h => (hh h).elim)
      (fun h => (hh' h).elim) h

/-- Two paths differ by products of elementary changes at their ends. -/
def Related (w : Word) (p q : PathData) : Prop :=
  ∃ l r : Series, Change l ∧ Change r ∧
    Agree w (coefficient q) (concat (concat l (coefficient p)) r)

theorem Related.of_agree (h : Agree w (coefficient q) (coefficient p)) : Related w p q :=
  ⟨_, _, .unit, .unit, by simpa using h⟩

theorem Related.trans (h : Related w p q) (h' : Related w q r) : Related w p r := by
  obtain ⟨l₁, r₁, hl₁, hr₁, h₁⟩ := h
  obtain ⟨l₂, r₂, hl₂, hr₂, h₂⟩ := h'
  refine ⟨_, _, .product hl₂ hl₁, .product hr₁ hr₂, ?_⟩
  have he := h₂.trans (((Agree.refl w l₂).concat h₁).concat (Agree.refl w r₂))
  simpa only [concat_assoc] using he

/-- The suffix is unchanged. The source change on the initial piece
appears on the right, since the outermost letter is written first. -/
theorem Related.source (hp : p.allows w) (hq : q.allows w) (hc : Inside c)
    (he : p.puncture ↔ q.puncture) (h : EqOn p.γ q.γ (Icc c 1))
    (hf : Change f) (hfirst : Agree w (firstSeries q c hc) (concat (firstSeries p c hc) f)) :
    Related w p q := by
  refine ⟨_, _, .unit, hf, ?_⟩
  rw [unit_concat, composition p hc, composition q hc, concat_assoc]
  exact (last_agree hq hp hc he.symm h.symm).concat hfirst

/-- The prefix is unchanged, so a change at the target acts on the left. -/
theorem Related.target (hp : p.allows w) (hq : q.allows w) (hc : Inside c)
    (h : EqOn p.γ q.γ (Icc 0 c)) (hf : Change f)
    (hlast : Agree w (lastSeries q c hc) (concat f (lastSeries p c hc))) :
    Related w p q := by
  refine ⟨_, _, hf, .unit, ?_⟩
  rw [concat_unit, composition p hc, composition q hc, ← concat_assoc]
  exact hlast.concat (first_agree hq hp hc h.symm)

/-- It is enough to compare paths with exactly the marked alphabet of
the word. The original, possibly larger puncture sets disappear here. -/
theorem factorization_of_common
    (h : ∀ w p q, p.S = alphabet w → q.S = alphabet w → p.b = q.b → Related w p q) :
    PathFactorization := by
  intro p q w hb hp hq
  let p' := commonPath p w hp
  let q' := commonPath q w hq
  have hp' : p'.allows w := allows_alphabet rfl
  have hq' : q'.allows w := allows_alphabet rfl
  obtain ⟨l, r, hl, hr, he⟩ := h w p' q' rfl rfl hb
  refine ⟨coefficient p', l, r, coefficient_transport p', hl, hr, ?_, ?_⟩
  · rw [curve_eq hp' hp rfl]
    exact has_coefficient hp
  · rw [← he w (List.Subset.refl _), curve_eq hq' hq rfl]
    exact has_coefficient hq

end PolylogDepth.Specialization
