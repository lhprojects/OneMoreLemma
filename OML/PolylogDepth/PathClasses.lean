module

public import OML.PolylogDepth.PathClassesCompare
public import OML.PolylogDepth.AbsoluteOrdinary
public import OML.PolylogDepth.Countability

/-!
# Countability of the path coefficients

A path is recorded by its algebraic endpoint and terminal tangent, the
type of endpoint, a rational cutoff for the fixed local rays, and a
finite sequence of disks joining these rays. Agreement of the disk
descriptions suffices for equality of all truncated integrals under
consideration. The two constant terms therefore agree as well.
-/

@[expose] public noncomputable section
namespace PolylogDepth
namespace PathClasses
open Logarithms Filter Set Topology
open scoped Classical

variable {p q : PathData} {w : Word} {u t : ℝ} {x y : ℂ}

theorem segment_of_allows (hp : p.allows w) (hu : 0 < u) (hut : u ≤ t)
    (ht : t ≤ 1) (he : p.puncture → t < 1) : Segment p w u t := by
  refine ⟨hu.le,hut,ht,?_⟩
  intro r hr a ha
  rcases (hr.2.trans ht).eq_or_lt with h | h
  · rw [h,p.target]
    intro heq
    have hpun : p.puncture := by
      cases a with
      | none => exact .inl (Subtype.ext heq)
      | some a => exact .inr ⟨a,hp _ ha,Subtype.ext heq.symm⟩
    exact h.not_lt (hr.2.trans_lt (he hpun))
  · exact Absolute.safe_of_mem hp ha r ⟨hu.trans_le hr.1,h⟩

/-- The data needed to identify the coefficient of a given word. -/
structure Description (w : Word) where
  endpoint : k
  tangent : Pole
  puncture : Prop
  cut : ℚ
  disks : List (Disk w)

theorem description_countable (w : Word) : Countable (Description w) := by
  let := countable_k
  let : Countable Pole := Units.val_injective.countable
  let f (d : Description w) := (d.endpoint,d.tangent,d.puncture,d.cut,d.disks)
  apply Function.Injective.countable (f := f)
  rintro ⟨b,v,P,c,L⟩ ⟨b',v',P',c',L'⟩ h
  simp only [f,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

def Description.stop (d : Description w) : ℝ :=
  if d.puncture then 1 - d.cut else 1

structure Describes (d : Description w) (p : PathData) : Prop where
  allows : p.allows w
  puncture : p.puncture ↔ d.puncture
  positive : (0 : ℝ) < d.cut
  start : ∀ t ∈ Icc (0 : ℝ) (d.cut : ℝ), p.γ t = (t : ℂ)
  finish : ∀ t ∈ Icc d.stop 1,
    p.γ t = (d.endpoint : ℂ) + ((1 - t : ℝ) : ℂ) * letterPole (some d.tangent)
  follows : Follows p.γ d.cut d.disks d.stop

theorem exists_description (hp : p.allows w) : ∃ d : Description w, Describes d p := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, p.puncture →
      p.γ (1-t) = (p.b : ℂ) + t * letterPole (some p.v) := by
    by_cases h : p.puncture
    · exact (p.terminal h).mono fun _ he _ => he
    · exact .of_forall fun _ h' => (h h').elim
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (p.initial.and ht)
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_min (show 0 < ε from hε) (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨hcε,hc₂⟩ := lt_min_iff.mp hc'
  let r : ℝ := if p.puncture then 1 - (c : ℝ) else 1
  have hr : (c : ℝ) ≤ r := by unfold r; split <;> linarith
  have hr' : r ≤ 1 := by unfold r; split <;> linarith
  have ht' : p.puncture → r < 1 := fun h => by simp [r,h,hc]
  have hs := segment_of_allows hp hc hr hr' ht'
  obtain ⟨L,hL⟩ := exists_follows hr hs.cont hs.safe
  refine ⟨⟨p.b,p.v,p.puncture,c,L⟩,hp,Iff.rfl,hc,?_,?_,hL⟩
  · intro t h
    rcases h.1.eq_or_lt with h₀ | h₀
    · rw [← h₀, p.source, Complex.ofReal_zero]
    · exact (he (show t ∈ Ioc 0 ε from ⟨h₀,h.2.trans hcε.le⟩)).1
  · intro t h
    change t ∈ Icc r 1 at h
    rcases h.2.eq_or_lt with h₁ | h₁
    · simp [h₁,p.target]
    · have hpun : p.puncture := by
        by_contra hn
        exact h₁.not_ge (by simpa [r,hn] using h.1)
      have hct : 1 - (c : ℝ) ≤ t := by simpa [r,hpun] using h.1
      have hh := (he (show 1 - t ∈ Ioc 0 ε from ⟨sub_pos.mpr h₁,by linarith⟩)).2 hpun
      rw [sub_sub_cancel] at hh
      exact hh

variable {d : Description w}

theorem Describes.raw_eq (hp : Describes d p) (hq : Describes d q)
    (hu : u ∈ Ioc (0 : ℝ) d.cut) (ht : t ∈ Icc d.stop 1)
    (he : d.puncture → t < 1) : raw p.γ u w t = raw q.γ u w t := by
  have hut := hu.2.trans (hp.follows.le.trans ht.1)
  refine raw_eq_of_follows
    (segment_of_allows hp.allows hu.1 hut ht.2 (he ∘ hp.puncture.mp))
    (segment_of_allows hq.allows hu.1 hut ht.2 (he ∘ hq.puncture.mp))
    hu.2 ht.1 ?_ hp.follows hq.follows ?_
  · intro r hr
    have hr' := Icc_subset_Icc hu.1.le le_rfl hr
    exact (hp.start r hr').trans (hq.start r hr').symm
  · intro r hr
    have hr' := Icc_subset_Icc le_rfl ht.2 hr
    exact (hp.finish r hr').trans (hq.finish r hr').symm

theorem Describes.coefficient_eq (hp : Describes d p) (hq : Describes d q)
    (hx : HasCoefficient p w x) (hy : HasCoefficient q w y) : x = y := by
  have hu : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ∈ Ioc (0 : ℝ) d.cut :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hp.positive).mono
      fun _ h => ⟨Real.exp_pos _,h.le⟩
  by_cases hd : d.puncture
  · obtain ⟨f,hf,hx',_⟩ := hx
    obtain ⟨g,hg,hy',_⟩ := hy
    refine ((hx' (hp.puncture.mpr hd)).congr ?_).unique (hy' (hq.puncture.mpr hd))
    filter_upwards [near_target,hu] with t ht ht'
    have hstop : 1 - Real.exp (-t) ∈ Icc d.stop 1 := by
      rw [Description.stop,ite_eq_left hd]
      exact ⟨sub_le_sub_left ht'.2 _,ht.2.le⟩
    exact ((hf _ ht).congr (hu.mono fun _ hu' => hp.raw_eq hq hu' hstop
      (fun _ => ht.2))).unique (hg _ ht)
  · have hx' := Absolute.ordinary_endpoint hp.allows (mt hp.puncture.mp hd) hx
    have hy' := Absolute.ordinary_endpoint hq.allows (mt hq.puncture.mp hd) hy
    have ht : (1 : ℝ) ∈ Icc d.stop 1 := by simp [Description.stop,hd]
    exact (hx'.congr (hu.mono fun _ hu' => hp.raw_eq hq hu' ht
      (fun h => (hd h).elim))).unique hy'

def described (d : Description w) : Set ℂ :=
  {z | ∃ p : PathData, Describes d p ∧ HasCoefficient p w z}

theorem described_subsingleton (d : Description w) : (described d).Subsingleton := by
  rintro x ⟨p,hp,hx⟩ y ⟨q,hq,hy⟩
  exact hp.coefficient_eq hq hx hy

theorem countable_word (w : Word) :
    {z | ∃ p : PathData, p.allows w ∧ HasCoefficient p w z}.Countable := by
  let := description_countable w
  refine (Set.countable_iUnion fun d : Description w => (described_subsingleton d).countable).mono ?_
  rintro z ⟨p,hp,hz⟩
  obtain ⟨d,hd⟩ := exists_description hp
  exact mem_iUnion.mpr ⟨d,p,hd,hz⟩

end PathClasses

/-- All path coefficients of prescribed depth and length form a countable set. -/
theorem countable_coeffs (d n : ℕ) : (coeffs d n).Countable := by
  let := countable_k
  let : Countable Pole := Units.val_injective.countable
  refine (Set.countable_iUnion PathClasses.countable_word).mono ?_
  rintro z ⟨p,w,hp,_,_,hz⟩
  exact Set.mem_iUnion.mpr ⟨w,p,hp,hz⟩

end PolylogDepth
