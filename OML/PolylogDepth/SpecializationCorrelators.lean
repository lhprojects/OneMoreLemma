module

public import OML.PolylogDepth.Specialization

/-!
# Correlators from framed integral classes

We implement the recurrence after [equation `cor`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex).
It gives uniqueness from the signed difference identity and the values
on constant tuples. One cyclic shift as in Rudenko (2.12) suffices for
all rotations used in the specialization argument.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Finset
variable {n : ℕ} {T V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Insert the first label at the front and drop the last label. -/
def repeatFirst (c : Slot n → T) : Slot n → T :=
  Fin.cons (α := fun _ => T) (c 0) (Fin.init c)

theorem repeatFirst_apply (c : Slot n → T) (m : ℕ) (i : Slot n) :
    (repeatFirst^[m] c) i = c ⟨i.val-m, by omega⟩ := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', repeatFirst]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, ih]
      simp
    | succ i =>
      simp only [Fin.cons_succ, Fin.init_def, ih]
      exact congrArg c (Fin.ext (by simp))

theorem repeatFirst_constant (c : Slot n → T) :
    repeatFirst^[n] c = fun _ => c 0 := by
  funext i
  rw [repeatFirst_apply]
  exact congrArg c (Fin.ext (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ i.isLt)))

/-- The sum obtained by putting x₀ = x₁ at each of the n steps. -/
def recursiveCor (π : T → (Fin n → T) → T → V) (c : Slot n → T) : V :=
  ∑ j ∈ range n, let r := repeatFirst^[j] c
    (-1 : ℚ)^(n+1) • π (r 0) (Fin.init r) (r (Fin.last n))

/-- The external relation [Rudenko, (2.11)](https://arxiv.org/pdf/2012.05599v2#page=18),
with the sign on the integral as in the paper. -/
def CorrelationIdentity (π : T → (Fin n → T) → T → V)
    (cor : (Slot n → T) → V) : Prop :=
  ∀ x w z, (-1 : ℚ)^(n+1) • π x w z =
    cor (Fin.snoc (α := fun _ => T) w z) - cor (Fin.cons (α := fun _ => T) x w)

variable {π : T → (Fin n → T) → T → V} {cor : (Slot n → T) → V}

theorem CorrelationIdentity.integral_eq (h : CorrelationIdentity π cor)
    (x : T) (w : Fin n → T) (z : T) : integral cor x w z = π x w z := by
  rw [integral, ← h, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem CorrelationIdentity.telescope (h : CorrelationIdentity π cor) (c : Slot n → T) :
    recursiveCor π c = cor c - cor (fun _ => c 0) := by
  have he (j : ℕ) :
      let r := repeatFirst^[j] c
      (-1 : ℚ)^(n+1) • π (r 0) (Fin.init r) (r (Fin.last n)) =
        cor (repeatFirst^[j] c) - cor (repeatFirst^[j+1] c) := by
    intro r
    rw [h, Fin.snoc_init_self, Function.iterate_succ_apply']
    rfl
  unfold recursiveCor
  rw [sum_congr rfl (fun j _ => he j)]
  have hs := sum_range_sub' (fun j => cor (repeatFirst^[j] c)) n
  rw [repeatFirst_constant, Function.iterate_zero_apply] at hs
  exact hs

theorem CorrelationIdentity.recursive_constant (h : CorrelationIdentity π cor) (a : T) :
    recursiveCor π (fun _ => a) = 0 := by
  rw [h.telescope, sub_self]

theorem CorrelationIdentity.recover (h : CorrelationIdentity π cor)
    (hconst : ∀ a, cor (fun _ => a) = 0) : recursiveCor π = cor := by
  funext c
  rw [h.telescope, hconst, sub_zero]

theorem CorrelationIdentity.unique {other : (Slot n → T) → V}
    (h : CorrelationIdentity π cor) (h' : CorrelationIdentity π other)
    (hc : ∀ a, cor (fun _ => a) = 0) (ho : ∀ a, other (fun _ => a) = 0) :
    cor = other := (h.recover hc).symm.trans (h'.recover ho)

open scoped Fin.NatCast
omit [AddCommGroup V] [Module ℚ V] in
theorem cyclic_of_step (h : ∀ c : Slot n → T, cor (fun i => c (i+1)) = cor c)
    (c : Slot n → T) (j : Slot n) : cor (fun i => c (i+j)) = cor c := by
  have he (m : ℕ) : cor (fun i => c (i + (m : Slot n))) = cor c := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hh := h (fun i => c (i + (m : Slot n)))
      simp only [Nat.cast_succ, add_assoc, add_comm (1 : Slot n)] at hh ⊢
      exact hh.trans ih
  have hj : (j.val : Slot n) = j := Fin.ext (Fin.val_cast_of_lt j.isLt)
  simpa only [hj] using he j.val

end PolylogDepth.Specialization
