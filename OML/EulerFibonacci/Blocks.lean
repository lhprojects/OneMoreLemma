import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.NoncommRing
import OML.EulerFibonacci.Deletion

/-! # The stable algebra of three moving blocks and its fixed specialization -/

namespace EulerFibonacci

open DeletionPoint

section

variable {F P Q : Type*} [CommRing F] [Ring P] [Algebra F P] [Ring Q] [Algebra F Q]

def wordBracket (a b : P) : P := a * b - b * a

/-- The state after applying the operators for a deletion string. -/
def applyOperators (T S : P) (delta : P →ₗ[F] P) : List DeletionPoint → P
  | [] => 1
  | zero :: cs => T * applyOperators T S delta cs
  | one :: cs => delta (applyOperators T S delta cs)
  | negOne :: cs => S * applyOperators T S delta cs + delta (applyOperators T S delta cs)

section Moving

variable (delta : P →ₗ[F] P) (X A D : P)
variable (leibniz : ∀ a b, delta (a * b) = delta a * b + a * delta b)
variable (hX : delta X = 0) (hA : delta A = wordBracket A D) (hD : delta D = wordBracket D A)

local notation "T" => X + D
local notation "S" => A + D
local notation "B" => wordBracket D S

include hX hD in
theorem delta_T : delta T = B := by
  rw [map_add, hX, hD]
  unfold wordBracket
  noncomm_ring

include hA hD in
theorem delta_S : delta S = 0 := by
  rw [map_add, hA, hD]
  unfold wordBracket
  noncomm_ring

include leibniz hA hD in
theorem delta_B : delta B = wordBracket B S := by
  have hDS : delta D = B := by
    rw [hD]
    unfold wordBracket
    noncomm_ring
  have hS := delta_S delta A D hA hD
  simp only [wordBracket, map_sub, leibniz, hDS, hS]
  noncomm_ring

def movingBlocks : Subalgebra F P := Algebra.adjoin F ({T, S, B} : Set P)

include leibniz hX hA hD in
theorem delta_mem_movingBlocks {p : P} (hp : p ∈ movingBlocks (F := F) X A D) :
    delta p ∈ movingBlocks (F := F) X A D := by
  have hB : B ∈ movingBlocks (F := F) X A D := Algebra.subset_adjoin (by simp)
  have hS : S ∈ movingBlocks (F := F) X A D := Algebra.subset_adjoin (by simp)
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases (show p = T ∨ p = S ∨ p = B by simpa using hp) with rfl | rfl | rfl
    · rw [delta_T delta X A D hX hD]
      exact hB
    · rw [delta_S delta A D hA hD]
      exact zero_mem _
    · rw [delta_B delta A D leibniz hA hD, wordBracket]
      exact sub_mem (mul_mem hB hS) (mul_mem hS hB)
  | algebraMap r =>
    have h1 : delta (1 : P) = 0 := by
      have h : delta (1 : P) = delta 1 + delta 1 := by simpa using leibniz 1 1
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    exact zero_mem _
  | add p q hp hq hp' hq' =>
    rw [map_add]
    exact add_mem hp' hq'
  | mul p q hp hq hp' hq' => exact (leibniz p q).symm ▸ add_mem (mul_mem hp' hq) (mul_mem hp hq')

include leibniz hX hA hD in
theorem applyOperators_mem_movingBlocks (cs : List DeletionPoint) :
    applyOperators T S delta cs ∈ movingBlocks (F := F) X A D := by
  have hT : T ∈ movingBlocks (F := F) X A D := Algebra.subset_adjoin (by simp)
  have hS : S ∈ movingBlocks (F := F) X A D := Algebra.subset_adjoin (by simp)
  induction cs with
  | nil => exact one_mem _
  | cons c cs ih =>
    have hdelta := delta_mem_movingBlocks delta X A D leibniz hX hA hD ih
    cases c with
    | zero => exact mul_mem hT ih
    | one => exact hdelta
    | negOne => exact add_mem (mul_mem hS ih) hdelta

include leibniz hX hA hD in
/-- After all operators have acted, killing `T` and replacing `S,D` by
`V,Xfixed` restricts the result to the two Fibonacci blocks. -/
theorem specialize_applyOperators_mem_two_blocks (f : P →ₐ[F] Q) (Xfixed V : Q)
    (hT : f T = 0) (hS : f S = V) (hfD : f D = Xfixed) (cs : List DeletionPoint) :
    f (applyOperators T S delta cs) ∈
      Algebra.adjoin F ({V, wordBracket Xfixed V} : Set Q) := by
  let target := Algebra.adjoin F ({V, wordBracket Xfixed V} : Set Q)
  have hle : movingBlocks (F := F) X A D ≤ target.comap f := by
    apply Algebra.adjoin_le
    intro p hp
    change f p ∈ target
    rcases (show p = T ∨ p = S ∨ p = B by simpa using hp) with rfl | rfl | rfl
    · rw [hT]
      exact zero_mem _
    · rw [hS]
      exact Algebra.subset_adjoin (by simp)
    · rw [wordBracket, map_sub, map_mul, map_mul, hS, hfD, ← wordBracket]
      exact Algebra.subset_adjoin (by simp)
  exact hle (applyOperators_mem_movingBlocks delta X A D leibniz hX hA hD cs)

end Moving
end

end EulerFibonacci
