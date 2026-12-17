module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Length and depth on a finite path module

A coordinate can label a path and a word. We use one function b for either
length or depth. The matrix convention takes the output coordinate first.
Section 3 uses exact length shifts and lower bounds on depth shifts.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Action
open Matrix
variable {β : Type} {b : β → ℕ} {D E : Matrix β β ℂ} {n m : ℕ}

def Raises (b : β → ℕ) (D : Matrix β β ℂ) (n : ℕ) : Prop :=
  ∀ i j, D i j ≠ 0 → b j + n ≤ b i

def Homogeneous (b : β → ℕ) (D : Matrix β β ℂ) (n : ℕ) : Prop :=
  ∀ i j, D i j ≠ 0 → b j + n = b i

def Filtered (b : β → ℕ) (n : ℕ) (x : β → ℂ) : Prop :=
  ∀ i, b i < n → x i = 0

theorem Homogeneous.raises (h : Homogeneous b D n) : Raises b D n :=
  fun i j he => (h i j he).le

theorem Raises.weaken (h : Raises b D n) (hm : m ≤ n) : Raises b D m :=
  fun i j he => (Nat.add_le_add_left hm _).trans (h i j he)

theorem Raises.zero : Raises b 0 n := fun _ _ he => absurd rfl he

theorem Raises.add (hd : Raises b D n) (he : Raises b E n) : Raises b (D + E) n := by
  intro i j h
  by_cases h₁ : D i j = 0
  · exact he i j (by simpa [h₁] using h)
  · exact hd i j h₁

theorem Raises.sub (hd : Raises b D n) (he : Raises b E n) : Raises b (D - E) n := by
  intro i j h
  by_cases h₁ : D i j = 0
  · exact he i j (by simpa [h₁] using h)
  · exact hd i j h₁

theorem Raises.smul (hd : Raises b D n) (c : ℂ) : Raises b (c • D) n := by
  intro i j h
  exact hd i j fun he => h (by simp [he])

theorem Raises.sum {ι : Type} (s : Finset ι) (D : ι → Matrix β β ℂ)
    (hd : ∀ j ∈ s, Raises b (D j) n) : Raises b (∑ j ∈ s, D j) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Raises.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hd a (Finset.mem_insert_self ..)).add (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

variable [Fintype β]

theorem Raises.mul (hd : Raises b D n) (he : Raises b E m) : Raises b (D * E) (n + m) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ := hd i k (left_ne_zero_of_mul hk)
  have h₂ := he k j (right_ne_zero_of_mul hk)
  omega

theorem Homogeneous.mul (hd : Homogeneous b D n) (he : Homogeneous b E m) :
    Homogeneous b (D * E) (n + m) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ := hd i k (left_ne_zero_of_mul hk)
  have h₂ := he k j (right_ne_zero_of_mul hk)
  omega

def bracket (D E : Matrix β β ℂ) := D * E - E * D

theorem Raises.bracket (hd : Raises b D n) (he : Raises b E m) :
    Raises b (bracket D E) (n + m) :=
  (hd.mul he).sub (by rw [Nat.add_comm]; exact he.mul hd)

theorem Homogeneous.bracket (hd : Homogeneous b D n) (he : Homogeneous b E m) :
    Homogeneous b (bracket D E) (n + m) := by
  intro i j h
  by_cases h₁ : (D * E) i j = 0
  · rw [Nat.add_comm n m]
    exact (he.mul hd) i j (by simpa [Action.bracket, h₁] using h)
  · exact (hd.mul he) i j h₁

/-- On the filtration J^m the output is in J^(m+n). -/
theorem Raises.filtered (hd : Raises b D n) {x : β → ℂ} (hx : Filtered b m x) :
    Filtered b (m + n) (D *ᵥ x) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : D i j = 0
  · exact mul_eq_zero_of_left hij _
  have := hd i j hij
  exact mul_eq_zero_of_right _ (hx j (by omega))

theorem Raises.vanish (hd : Raises b D n) (x : β → ℂ) {i : β} (hi : b i < n) :
    (D *ᵥ x) i = 0 :=
  hd.filtered (m := 0) (x := x) (fun _ h => (Nat.not_lt_zero _ h).elim) i (by simpa using hi)

/-- At the shift itself the only possible input comes from degree zero. -/
theorem Raises.at_shift (hd : Raises b D n) {x y : β → ℂ} (h : ∀ j, b j = 0 → x j = y j)
    {i : β} (hi : b i = n) : (D *ᵥ x) i = (D *ᵥ y) i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : D i j = 0
  · simp [hij]
  have := hd i j hij
  rw [h j (by omega)]

/-- A leaf is a whole designated subbracket, or one remaining degree-one
factor. The binary nodes are the outer commutators. -/
inductive Tree (α : Type)
  | leaf (a : α)
  | node (u v : Tree α)

namespace Tree
variable {α : Type}

def act (D : α → Matrix β β ℂ) : Tree α → Matrix β β ℂ
  | .leaf a => D a
  | .node u v => bracket (act D u) (act D v)

def total (r : α → ℕ) : Tree α → ℕ
  | .leaf a => r a
  | .node u v => total r u + total r v

theorem raises {D : α → Matrix β β ℂ} {r : α → ℕ} (h : ∀ a, Raises b (D a) (r a))
    (t : Tree α) : Raises b (act D t) (total r t) := by
  induction t with
  | leaf a => exact h a
  | node _ _ hu hv => exact hu.bracket hv

theorem homogeneous {D : α → Matrix β β ℂ} {r : α → ℕ}
    (h : ∀ a, Homogeneous b (D a) (r a)) (t : Tree α) :
    Homogeneous b (act D t) (total r t) := by
  induction t with
  | leaf a => exact h a
  | node _ _ hu hv => exact hu.bracket hv

end Tree

variable [DecidableEq β]

theorem Raises.pow (hd : Raises b D n) (p : ℕ) : Raises b (D ^ p) (p * n) := by
  induction p with
  | zero =>
    simp only [pow_zero, zero_mul]
    intro i j h
    obtain rfl : i = j := by simpa [Matrix.one_apply] using h
    exact le_rfl
  | succ p ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hd

/-- The finite quotient kills every power whose increase exceeds its
length bound. No convergence assumption is needed for the action. -/
theorem Raises.nilpotent (hd : Raises b D n) (hn : 0 < n) {N p : ℕ}
    (hN : ∀ i, b i ≤ N) (hp : N < p) : D ^ p = 0 := by
  ext i j
  by_contra he
  have := hd.pow p i j he
  have hpn := Nat.le_mul_of_pos_right p hn
  specialize hN i
  omega

end PolylogDepth.Action
