module

public import OML.PolylogDepth.Series
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Path coefficients and constant terms (Definition 1.1)

A local ray has parameter ε = exp(-t). Its normalized logarithm is -t.
The constant coefficient is therefore unchanged on passing to the variable t.
We take source and target constant terms separately. Real and imaginary
parts admit separate real polynomials. A coefficient is included only when
the requisite limits exist.
-/

@[expose] public noncomputable section
namespace PolylogDepth
open Filter Topology Polynomial

/-- The nonzero finite punctures. -/
abbrev Pole := kˣ

/-- None is X and some a is Y_a. -/
abbrev Word := List (Option Pole)

def depth (w : Word) : ℕ := w.countP Option.isSome

def letterPole : Option Pole → ℂ
  | none => 0
  | some a => ((a : k) : ℂ)

/-- Formula (code), written with the outermost letter first. -/
def code {d : ℕ} (s : Fin d → ℕ) (a : Fin d → Pole) : Word :=
  (List.ofFn fun i => (s i, a i)).flatMap fun b =>
    List.replicate (b.1 - 1) none ++ [some b.2]

theorem length_code {d : ℕ} (s : Fin d → ℕ) (hs : ∀ i, 0 < s i) (a : Fin d → Pole) :
    (code s a).length = weight s := by
  simp only [code, List.length_flatMap, List.map_ofFn, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, List.sum_ofFn, Function.comp_apply, weight]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (hs i)

theorem depth_code {d : ℕ} (s : Fin d → ℕ) (a : Fin d → Pole) :
    depth (code s a) = d := by
  have count (l : List (ℕ × Pole)) :
      depth (l.flatMap fun b => List.replicate (b.1 - 1) none ++ [some b.2]) = l.length := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      unfold depth at *
      simp [List.countP_replicate, ih]
  exact (count _).trans List.length_ofFn

theorem depth_le_length (w : Word) : depth w ≤ w.length := List.countP_le_length

/-- Piecewise C¹ representatives, with the local parameter fixed on
the initial ray and on the terminal ray at a puncture. No homotopy
class is selected. An ordinary endpoint needs no terminal ray. -/
structure PathData where
  S : Finset Pole
  b : k
  v : Pole
  γ : ℝ → ℂ
  piecewise : ∃ (n : ℕ) (t : Fin (n+1) → ℝ), StrictMono t ∧ t 0 = 0 ∧
    t (Fin.last n) = 1 ∧ ∀ i : Fin n,
      ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))
  source : γ 0 = 0
  target : γ 1 = b
  avoids : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ≠ 0 ∧ ∀ a ∈ S, γ t ≠ letterPole (some a)
  initial : ∀ᶠ ε : ℝ in 𝓝[>] 0, γ ε = ε
  terminal : (b = 0 ∨ ∃ a ∈ S, (a : k) = b) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, γ (1-ε) = (b : ℂ) + ε * letterPole (some v)

def PathData.puncture (p : PathData) : Prop := p.b = 0 ∨ ∃ a ∈ p.S, (a : k) = p.b

def PathData.allows (p : PathData) (w : Word) : Prop := ∀ a, some a ∈ w → a ∈ p.S

def raw (γ : ℝ → ℂ) (u : ℝ) : Word → ℝ → ℂ
  | [], _ => 1
  | a :: w, v =>
    ∫ t in u..v, (deriv γ t / (γ t - letterPole a)) * raw γ u w t

def RealConstant (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ P : ℝ[X], P.eval 0 = x ∧ Tendsto (fun t => f t - P.eval t) atTop (𝓝 0)

def LogConstant (f : ℝ → ℂ) (z : ℂ) : Prop :=
  RealConstant (fun t => (f t).re) z.re ∧ RealConstant (fun t => (f t).im) z.im

theorem RealConstant.unique {f : ℝ → ℝ} {a b : ℝ} (ha : RealConstant f a)
    (hb : RealConstant f b) : a = b := by
  obtain ⟨P, rfl, hp⟩ := ha
  obtain ⟨Q, rfl, hq⟩ := hb
  have h : Tendsto (fun t => (P-Q).eval t) atTop (𝓝 0) := by
    simpa only [sub_zero, sub_sub_sub_cancel_left, eval_sub] using hq.sub hp
  obtain ⟨hl, _⟩ := (P-Q).tendsto_nhds_iff.mp h
  have he : P-Q = 0 := leadingCoeff_eq_zero.mp hl
  exact congrArg (eval 0) (sub_eq_zero.mp he)

theorem LogConstant.unique {f : ℝ → ℂ} {a b : ℂ} (ha : LogConstant f a)
    (hb : LogConstant f b) : a = b :=
  Complex.ext (ha.1.unique hb.1) (ha.2.unique hb.2)

theorem RealConstant.of_limit {f : ℝ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    RealConstant f x := by
  refine ⟨C x, by simp, ?_⟩
  simpa only [eval_C, sub_self] using h.sub_const x

theorem LogConstant.of_limit {f : ℝ → ℂ} {z : ℂ} (h : Tendsto f atTop (𝓝 z)) :
    LogConstant f z :=
  ⟨.of_limit (Complex.continuous_re.continuousAt.tendsto.comp h),
    .of_limit (Complex.continuous_im.continuousAt.tendsto.comp h)⟩

theorem LogConstant.congr {f g : ℝ → ℂ} {z : ℂ} (h : LogConstant f z)
    (e : f =ᶠ[atTop] g) : LogConstant g z := by
  obtain ⟨⟨P, hp, hP⟩, ⟨Q, hq, hQ⟩⟩ := h
  exact ⟨⟨P, hp, hP.congr' (e.mono fun t ht => by simp only [ht])⟩,
    ⟨Q, hq, hQ.congr' (e.mono fun t ht => by simp only [ht])⟩⟩

def HasCoefficient (p : PathData) (w : Word) (z : ℂ) : Prop :=
  ∃ F : ℝ → ℂ,
    (∀ v ∈ Set.Ioo (0 : ℝ) 1,
      LogConstant (fun t => raw p.γ (Real.exp (-t)) w v) (F v)) ∧
    (p.puncture → LogConstant (fun t => F (1 - Real.exp (-t))) z) ∧
    (¬p.puncture → Tendsto (fun t => F (1 - Real.exp (-t))) atTop (𝓝 z))

theorem HasCoefficient.unique {p : PathData} {w : Word} {z z' : ℂ}
    (h : HasCoefficient p w z) (h' : HasCoefficient p w z') : z = z' := by
  obtain ⟨f, hf, ha, hb⟩ := h
  obtain ⟨g, hg, ha', hb'⟩ := h'
  have e : (fun t => f (1 - Real.exp (-t))) =ᶠ[atTop] (fun t => g (1 - Real.exp (-t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hu : 1 - Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)), sub_lt_self _ (Real.exp_pos _)⟩
    exact (hf _ hu).unique (hg _ hu)
  by_cases hp : p.puncture
  · exact ((ha hp).congr e).unique (ha' hp)
  · exact tendsto_nhds_unique ((hb hp).congr' e) (hb' hp)

theorem coefficient_nil (p : PathData) : HasCoefficient p [] 1 :=
  ⟨fun _ => 1, fun _ _ => .of_limit tendsto_const_nhds,
    fun _ => .of_limit tendsto_const_nhds, fun _ => tendsto_const_nhds⟩

end PolylogDepth
