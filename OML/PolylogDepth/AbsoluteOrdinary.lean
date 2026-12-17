module

public import OML.PolylogDepth.AbsoluteCoefficients

/-!
# Ordinary endpoints and the straight path to one

At a regular endpoint the last variable can be evaluated before taking
the constant term at the source. The proof uses the separated expansion
and continuity in the last variable, including for nonradial words.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Filter Topology Set
open scoped Classical

variable {p : PathData} {w : Word} {z : ℂ} {F : Kernel}

theorem Separated.extend (hs : Separated p F) (hp : ¬p.puncture) :
    ∃ (f : ℝ → ℂ) (z : ℂ), Regular p F z ∧ Accurate (fun t => f (Real.exp (-t))) z ∧
      ∀ u, Inside u → Tendsto (fun t => F u (1 - Real.exp (-t))) atTop (𝓝 (f u)) := by
  induction hs with
  | basic f w z hf hw =>
    refine ⟨fun u => f u * raw p.γ (1/2) w 1, z * raw p.γ (1/2) w 1,
      ⟨fun v => z * raw p.γ (1/2) w v, fun v _ => hf.mul (Accurate.const _),
        fun h => (hp h).elim, fun _ => (raw_ordinary hw hp).const_mul z⟩,
      hf.mul (Accurate.const _), fun u _ => ?_⟩
    exact (raw_ordinary hw hp).const_mul (f u)
  | sub _ _ ih jh =>
    obtain ⟨f, x, hx, hf, he⟩ := ih
    obtain ⟨g, y, hy, hg, hd⟩ := jh
    exact ⟨fun u => f u - g u, x-y, hx.sub hy, hf.sub hg,
      fun u hu => (he u hu).sub (hd u hu)⟩
  | congr _ h ih =>
    obtain ⟨f, x, hx, hf, he⟩ := ih
    exact ⟨f, x, hx.congr (fun v hv => near_source.mono (fun _ ht => h _ v ht hv)), hf,
      fun u hu => (he u hu).congr' (near_target.mono fun _ ht => h u _ hu ht)⟩

theorem ordinary_accurate (ha : p.allows w) (h : ¬p.puncture) (hz : HasCoefficient p w z) :
    Accurate (fun s => raw p.γ (Real.exp (-s)) w 1) z := by
  obtain ⟨f, y, hy, hf, he⟩ := (separated_raw ha).extend h
  rw [hz.unique hy.has]
  apply hf.congr
  exact near_source.mono fun _ ht =>
    tendsto_nhds_unique (he _ ht) (raw_ordinary_from ht ha h)

theorem ordinary_endpoint (ha : p.allows w) (h : ¬p.puncture) (hz : HasCoefficient p w z) :
    LogConstant (fun s => raw p.γ (Real.exp (-s)) w 1) z :=
  (ordinary_accurate ha h hz).constant

def AvoidsOpen (w : Word) : Prop :=
  ∀ a : Pole, some a ∈ w → ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ≠ letterPole (some a)

theorem pole_mem_filter (w : Word) (a : Pole) :
    a ∈ (w.filterMap id).toFinset ↔ some a ∈ w := by
  simp [List.mem_filterMap]

def straight (w : Word) (h : AvoidsOpen w) : PathData where
  S := (w.filterMap id).toFinset
  b := 1
  v := -1
  γ := fun t => (t : ℂ)
  piecewise := by
    refine ⟨1, fun i => (i.val : ℝ), ?_, by simp, by simp, ?_⟩
    · exact fun _ _ h => Nat.cast_lt.mpr h
    · intro i
      exact Complex.ofRealCLM.contDiff.contDiffOn
  source := by simp
  target := by simp
  avoids := by
    intro t ht
    exact ⟨by simpa using ht.1.ne', fun a ha => h a ((pole_mem_filter w a).mp ha) t ht⟩
  initial := .of_forall fun _ => rfl
  terminal := fun _ => .of_forall fun _ => by simp [letterPole, sub_eq_add_neg]

theorem straight_allows (w : Word) (h : AvoidsOpen w) : (straight w h).allows w :=
  fun a ha => (pole_mem_filter w a).mpr ha

theorem straight_ordinary (w : Word) (h : AvoidsOpen w)
    (h1 : ∀ a : Pole, some a ∈ w → letterPole (some a) ≠ 1) :
    ¬(straight w h).puncture := by
  rintro (hn | ⟨a, ha, he⟩)
  · exact one_ne_zero hn
  apply h1 a ((pole_mem_filter w a).mp ha)
  exact congrArg (fun x : k => (x : ℂ)) he

end PolylogDepth.Absolute
