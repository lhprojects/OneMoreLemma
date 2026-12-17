module

public import OML.PolylogDepth.Paths
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the group action of Section 3 on words

We take derivatives separately at every word. Products of formal series
only require finitely many decompositions of the output word. The functions
g and h model the translated canonical paths and their inverses. The index
none in g labels the target path, while some a labels its auxiliary path
to the nonzero pole a.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Action
open scoped Classical

abbrev Series := Word → ℂ

def basis (u : Word) : Series := fun w => if w = u then 1 else 0

def concat (f g : Series) : Series := fun w =>
  ∑ i ∈ Finset.range (w.length+1), f (w.take i) * g (w.drop i)

@[simp] theorem concat_zero (f : Series) : concat f 0 = 0 := by
  funext w
  simp [concat]

@[simp] theorem zero_concat (f : Series) : concat 0 f = 0 := by
  funext w
  simp [concat]

@[simp] theorem neg_concat (f g : Series) : concat (-f) g = -concat f g := by
  funext w
  simp [concat, Finset.sum_neg_distrib]

@[simp] theorem unit_concat (g : Series) : concat (basis []) g = g := by
  funext w
  unfold concat
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [basis]
  · intro j hj hne
    have hle : j ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h : w.take j ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_take, min_eq_left hle, List.length_nil] at this
      exact hne this
    simp [basis, h]

@[simp] theorem concat_unit (f : Series) : concat f (basis []) = f := by
  funext w
  unfold concat
  rw [Finset.sum_eq_single_of_mem w.length (by simp)]
  · simp [basis]
  · intro j hj hne
    have hle : j ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h : w.drop j ≠ [] := fun he => hne (hle.antisymm (List.drop_eq_nil_iff.mp he))
    simp [basis, h]

@[simp] theorem basis_concat (u v : Word) :
    concat (basis u) (basis v) = basis (u ++ v) := by
  funext w
  by_cases hw : w = u ++ v
  · subst w
    unfold concat
    rw [Finset.sum_eq_single_of_mem u.length (by simp)]
    · simp [basis]
    · intro j hj hne
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h : (u ++ v).take j ≠ u := fun he => hne (by
        simpa only [List.length_take, min_eq_left hle] using congrArg List.length he)
      simp [basis, h]
  · rw [show basis (u ++ v) w = 0 by simp [basis, hw]]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : w.take i = u
    · have h' : w.drop i ≠ v := fun hv => hw (by rw [← h, ← hv, List.take_append_drop])
      simp [basis, h']
    · simp [basis, h]

def HasVelocity (f : ℂ → Series) (b : Series) : Prop :=
  ∀ w, HasDerivAt (fun t => f t w) (b w) 0

theorem HasVelocity.const (f : Series) : HasVelocity (fun _ => f) 0 :=
  fun _ => hasDerivAt_const _ _

theorem HasVelocity.concat {f g : ℂ → Series} {a b : Series}
    (hf : HasVelocity f a) (hg : HasVelocity g b) :
    HasVelocity (fun t => Action.concat (f t) (g t))
      (Action.concat a (g 0) + Action.concat (f 0) b) := by
  intro w
  simp only [Action.concat, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hf (w.take i)).fun_mul (hg (w.drop i))

theorem HasVelocity.unique {f : ℂ → Series} {a b : Series}
    (hf : HasVelocity f a) (hg : HasVelocity f b) : a = b :=
  funext fun w => (hf w).unique (hg w)

theorem HasVelocity.inverse {f g : ℂ → Series} {b : Series} (hf : HasVelocity f b)
    (hg : ∀ w, DifferentiableAt ℂ (fun t => g t w) 0)
    (hf0 : f 0 = basis []) (hg0 : g 0 = basis [])
    (hinv : ∀ t, Action.concat (g t) (f t) = basis []) :
    HasVelocity g (-b) := by
  let c : Series := fun w => deriv (fun t => g t w) 0
  have hc : HasVelocity g c := fun w => (hg w).hasDerivAt
  have h := hc.concat hf
  rw [funext hinv, hf0, hg0, concat_unit, unit_concat] at h
  have he := h.unique (HasVelocity.const (basis []))
  exact eq_neg_of_add_eq_zero_left he ▸ hc

abbrev Paths := Option Pole → Series
abbrev Inverses := Pole → Series

/-- The substitution part of the group action, on one letter. -/
def substituteLetter (g : Paths) (h : Inverses) : Option Pole → Series
  | none => basis [none]
  | some a => concat (concat (h a) (basis [some a])) (g (some a))

/-- The substitution extends multiplicatively to individual words. -/
def substitute (g : Paths) (h : Inverses) : Word → Series
  | [] => basis []
  | c :: w => concat (substituteLetter g h c) (substitute g h w)

def groupAction (g : Paths) (h : Inverses) (w : Word) : Series :=
  concat (g none) (substitute g h w)

/-- δ_D X = 0 and δ_D Y_a = [Y_a,b_a(D)]. -/
def deltaLetter (b : Paths) : Option Pole → Series
  | none => 0
  | some a =>
    concat (basis [some a]) (b (some a)) - concat (b (some a)) (basis [some a])

/-- The Leibniz rule sums over all occurrences of nonzero letters. -/
def delta (b : Paths) : Word → Series
  | [] => 0
  | c :: w => concat (deltaLetter b c) (basis w) + concat (basis [c]) (delta b w)

/-- Formula (lie), applied to a basis word. -/
def lieAction (b : Paths) (w : Word) : Series := concat (b none) (basis w) + delta b w

@[simp] theorem lieAction_unit (b : Paths) : lieAction b [] = b none := by
  simp [lieAction, delta]

/-- At the identity the canonical paths have constant series one.
The inverse in the conjugation is taken for the concatenation product. -/
structure PathVelocity (g : ℂ → Paths) (h : ℂ → Inverses) (b : Paths) : Prop where
  start : ∀ c, g 0 c = basis []
  inverse_start : ∀ a, h 0 a = basis []
  inverse : ∀ t a, concat (h t a) (g t (some a)) = basis []
  differentiable : ∀ a w, DifferentiableAt ℂ (fun t => h t a w) 0
  velocity : ∀ c, HasVelocity (fun t => g t c) (b c)

namespace PathVelocity
variable {g : ℂ → Paths} {h : ℂ → Inverses} {b : Paths} (v : PathVelocity g h b)
include v

theorem letter_start (c : Option Pole) : substituteLetter (g 0) (h 0) c = basis [c] := by
  cases c <;> simp [substituteLetter, v.start, v.inverse_start]

theorem substitution_start (w : Word) : substitute (g 0) (h 0) w = basis w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [substitute, v.letter_start c, ih, basis_concat]
    rfl

theorem derivative_letter (c : Option Pole) :
    HasVelocity (fun t => substituteLetter (g t) (h t) c) (deltaLetter b c) := by
  cases c with
  | none => exact HasVelocity.const _
  | some a =>
    have hv : HasVelocity (fun t => h t a) (-b (some a)) :=
      (v.velocity (some a)).inverse (v.differentiable a) (v.start _) (v.inverse_start a)
        (fun t => v.inverse t a)
    have hd := (hv.concat (HasVelocity.const (basis [some a]))).concat (v.velocity (some a))
    simpa [substituteLetter, deltaLetter, v.start, v.inverse_start, sub_eq_neg_add] using hd

theorem derivative_substitution (w : Word) :
    HasVelocity (fun t => substitute (g t) (h t) w) (delta b w) := by
  induction w with
  | nil => exact HasVelocity.const _
  | cons c w ih =>
    have hd := (v.derivative_letter c).concat ih
    rw [v.letter_start, v.substitution_start] at hd
    exact hd

/-- Differentiating (groupaction) gives the operator in (lie). -/
theorem derivative (w : Word) :
    HasVelocity (fun t => groupAction (g t) (h t) w) (lieAction b w) := by
  have hd := (v.velocity none).concat (v.derivative_substitution w)
  rw [v.substitution_start, v.start, unit_concat] at hd
  exact hd

end PathVelocity
end PolylogDepth.Action
