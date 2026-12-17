module

public import OML.PolylogDepth.SpecializationComposition
public import OML.PolylogDepth.SpecializationRudenko
public import OML.PolylogDepth.PathClassesHomotopy

/-!
# Sufficient local moves for the path-change calculation

Only the alphabet of the word matters. A homotopy relative to the
cutoffs preserves all coefficients in this alphabet. A loop inserted
on the initial piece and a change of terminal tangent on the final
piece act on opposite sides by the composition formula. Iteration
allows any finite sequence of these operations.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Action Absolute PathClasses Set

variable {p q r : PathData} {w : Word} {c : ℝ}

/-- The transport g is an actual regularized path. The orientation of
the small circle is recorded by the sign of 2πi. -/
def turnSeries (g : PathData) (a : Option Pole) (positive : Bool) : Series :=
  concat (concat (reversal (coefficient g))
    (residueExp a (if positive then tatePeriod else -tatePeriod))) (coefficient g)

theorem turn_change (g : PathData) (a : Option Pole) (positive : Bool) :
    Change (turnSeries g a positive) := by
  apply Change.loop (coefficient g) (coefficient_transport g) (coefficient_inverse g)
  cases positive <;> simp [tatePeriod, Complex.exp_neg, Complex.exp_two_pi_mul_I]

theorem homotopy_agree (hp : p.allows w) (hq : q.allows w) (h : Homotopic p q w) :
    Agree w (coefficient p) (coefficient q) := by
  intro u hu
  have hp' := allows_subset hp hu
  have hq' := allows_subset hq hu
  exact (h.mono hu).coefficient_eq hp' hq' (has_coefficient hp') (has_coefficient hq')

/-- The two local analytic inputs are regularized on only one side of
the split. The unchanged part is compared by continuation on disks. -/
inductive LocalMove (w : Word) (p q : PathData) : Prop
  | homotopy (h : Homotopic p q w)
  | loop (c : ℝ) (hc : Inside c) (same : EqOn p.γ q.γ (Icc c 1))
      (g : PathData) (a : Option Pole) (positive : Bool)
      (marked : a = none ∨ a ∈ w) (alphabet_g : g.S = alphabet w) (target : g.b = label a)
      (initial : ∀ u : Word, u ⊆ w → Accurate (fun t => raw q.γ (Real.exp (-t)) u c)
        (concat (firstSeries p c hc) (turnSeries g a positive) u))
  | tangent (c : ℝ) (hc : Inside c) (same : EqOn p.γ q.γ (Icc 0 c))
      (a : Option Pole) (marked : a = none ∨ a ∈ w) (target : p.b = label a)
      (ℓ : ℂ) (ratio : Complex.exp ℓ = letterPole (some (q.v / p.v)))
      (final : ∀ u : Word, u ⊆ w → Accurate (fun t => raw q.γ c u (endCut q t))
        (concat (residueExp a ℓ) (lastSeries p c hc) u))

structure Step (w : Word) (p q : PathData) : Prop where
  start : p.S = alphabet w
  finish : q.S = alphabet w
  target : p.b = q.b
  move : LocalMove w p q

theorem Step.related (h : Step w p q) : Related w p q := by
  have hp := allows_alphabet h.start
  have hq := allows_alphabet h.finish
  cases h.move with
  | homotopy hh =>
    apply Related.of_agree
    exact fun u hu => (homotopy_agree hp hq hh u hu).symm
  | loop c hc same g a positive _ _ _ initial =>
    have he : p.puncture ↔ q.puncture := by
      rw [PathData.puncture, PathData.puncture, h.start, h.finish, h.target]
    apply Related.source hp hq hc he same (turn_change g a positive)
    intro u hu
    have huq := allows_subset hq hu
    rw [firstSeries, dite_eq_left huq]
    exact (Classical.choose_spec (initial_part huq hc)).unique (initial u hu)
  | tangent c hc same a _ _ ℓ ratio final =>
    have he : Complex.exp ℓ ∈ k := by
      rw [ratio, letterPole]
      exact Subtype.property _
    apply Related.target hp hq hc same (.tangent a ℓ he)
    intro u hu
    have huq := allows_subset hq hu
    rw [lastSeries, dite_eq_left huq]
    exact (Classical.choose_spec (final_part huq hc)).unique (final u hu)

/-- Generation in the punctured plane, with one-sided local monodromy
and endpoint formulas as in the proof of Proposition (upper). -/
def PathGeneration : Prop :=
  ∀ (w : Word) (p q : PathData), p.S = alphabet w → q.S = alphabet w → p.b = q.b →
    Relation.ReflTransGen (Step w) p q

theorem related_of_steps (h : Relation.ReflTransGen (Step w) p q) : Related w p q := by
  induction h with
  | refl => exact Related.of_agree (Agree.refl _ _)
  | tail _ step ih => exact ih.trans step.related

theorem PathGeneration.factorization (h : PathGeneration) : PathFactorization :=
  factorization_of_common fun w p q hp hq hb => related_of_steps (h w p q hp hq hb)

theorem upper_of_path_generation {H U : Type*} [CommRing H] [Bialgebra ℚ H]
    [AddCommGroup U] [Module ℚ U] {J : Entry → H} (D : HodgeCuts J)
    (C : ∀ n (hn : 2 ≤ n), Variations J U n hn)
    (eval : FiniteEvaluation J) (paths : PathGeneration) : HalfWeightReduction :=
  upper_of_hodge D C eval paths.factorization

end PolylogDepth.Specialization
