module

public import OML.PolylogDepth.SpecializationPoles

/-!
# Reduction to half depth in the space of indecomposables

This module proves the implication in [the reduction section, label `spec`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex)
from the correlator identities, the specialization rule and Rudenko's
quadrangulation theorem. The latter is stated for generalized multiple
polylogarithms over K(t). We count their nonzero letters before
specialization and recover integrals after specialization by induction.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Finset
open scoped Classical
variable {n : ℕ} {K U V : Type*}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

section Count
variable {T S : Type*} [Zero T] [Zero S]

def nonzeroCount (c : Fin n → T) : ℕ := ∑ i, if c i = 0 then 0 else 1

theorem nonzeroCount_le {c : Fin n → T} {r : Fin n → S}
    (h : ∀ i, c i = 0 → r i = 0) : nonzeroCount r ≤ nonzeroCount c := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi, h i hi]
  · simp only [ite_eq_right hi]
    split <;> omega

theorem has_zero {c : Fin n → T} (h : nonzeroCount c < n) : ∃ i, c i = 0 := by
  by_contra! hne
  simp [nonzeroCount, hne] at h

theorem nonzeroCount_snoc (w : Fin n → T) (z : T) :
    nonzeroCount (Fin.snoc (α := fun _ => T) w z) =
      nonzeroCount w + if z = 0 then 0 else 1 := by
  rw [nonzeroCount, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, nonzeroCount]

theorem nonzeroCount_cons_zero (w : Fin n → T) :
    nonzeroCount (Fin.cons (α := fun _ => T) 0 w) = nonzeroCount w := by
  rw [nonzeroCount, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ite_true, zero_add, nonzeroCount]

theorem nonzeroCount_cyclic (c : Slot n → T) (j : Slot n) :
    nonzeroCount (fun i => c (i+j)) = nonzeroCount c :=
  Equiv.sum_comp (Equiv.addRight j) fun i => if c i = 0 then (0 : ℕ) else 1

end Count

/-- Rudenko's (2.11) expressed in the order from the innermost to
the outermost form, with standard tangents. -/
def integral {T : Type*} (cor : (Slot n → T) → V) (x : T) (w : Fin n → T) (z : T) : V :=
  (-1 : ℚ)^(n+1) •
    (cor (Fin.snoc (α := fun _ => T) w z) - cor (Fin.cons (α := fun _ => T) x w))

/-- The subspace in the conclusion of the specialization lemma. -/
def smallCorrelators {T : Type*} [Zero T] (cor : (Slot n → T) → V) : Submodule ℚ V :=
  Submodule.span ℚ {v | ∃ c, nonzeroCount c ≤ n/2+1 ∧ cor c = v}

/-- All integrals in this span have initial point zero. -/
def shortIntegrals {T : Type*} [Zero T] (cor : (Slot n → T) → V) : Submodule ℚ V :=
  Submodule.span ℚ {v | ∃ w z, nonzeroCount w ≤ n/2 ∧ integral cor 0 w z = v}

section Generalized
variable [Field K]

/-- The set B records the first position of each positive-length block.
The initial zeros account for the parameter n₀. At the start of the j-th
block the letter is the product of the preceding j−1 arguments. -/
def letters (B : Finset (Fin n)) (a : Fin n → K) (i : Fin n) : K :=
  if i ∈ B then ∏ j ∈ B with j < i, a j else 0

/-- [Rudenko, (2.14) and the next formula](https://arxiv.org/pdf/2012.05599v2#page=19).
There are n inner labels and the depth is the number of blocks. -/
def generalizedLi (cor : (Slot n → K) → V) (B : Finset (Fin n)) (a : Fin n → K) : V :=
  (-1 : ℚ)^B.card • integral cor 0 (letters B a) (∏ j ∈ B, a j)

theorem letters_bound (B : Finset (Fin n)) (a : Fin n → K) :
    nonzeroCount (letters B a) ≤ B.card := by
  calc
    _ ≤ ∑ i : Fin n, if i ∈ B then (1 : ℕ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi]
        split <;> omega
      · simp [letters, hi]
    _ = _ := by simp

/-- For every nonempty consecutive run of blocks, the product of its
arguments differs from one. The final cut may follow the last block. -/
def Consecutive (B : Finset (Fin n)) (a : Fin n → K) : Prop :=
  ∀ i ∈ B, ∀ j : Slot n, i.val < j.val →
    (∏ k ∈ B with k.val < j.val ∧ ¬ k < i, a k) ≠ 1

private theorem prefix_ne {B : Finset (Fin n)} {a : Fin n → K}
    (h : Consecutive B a) (i : Fin n) (j : Slot n) (hij : i.val < j.val)
    (hi : letters B a i ≠ 0) :
    letters B a i ≠ ∏ k ∈ B with k.val < j.val, a k := by
  have hb : i ∈ B := by
    by_contra hn
    exact hi (by simp [letters, hn])
  have he := prod_filter_mul_prod_filter_not (B.filter fun k => k.val < j.val)
    (fun k => k < i) a
  have hs : (B.filter fun k => k.val < j.val).filter (fun k => k < i) =
      B.filter (fun k => k < i) := by
    ext k
    simp only [mem_filter, Fin.lt_def]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_trans h.2 hij⟩, h.2⟩⟩
  rw [hs, filter_filter] at he
  intro eq
  apply h i hb j hij
  apply mul_left_cancel₀ hi
  rw [mul_one, letters, ite_eq_left hb, he]
  simpa only [letters, ite_eq_left hb] using eq.symm

/-- Distinct partial products separate the two correlator tuples
obtained by applying (2.11) to the integral for a generalized Li. -/
theorem Consecutive.distinct {B : Finset (Fin n)} {a : Fin n → RatFunc K}
    (h : Consecutive B a) :
    DistinctOffZero (Fin.snoc (α := fun _ => RatFunc K) (letters B a) (∏ k ∈ B, a k)) ∧
    DistinctOffZero (Fin.cons (α := fun _ => RatFunc K) 0 (letters B a)) := by
  let f := Fin.snoc (α := fun _ => RatFunc K) (letters B a) (∏ k ∈ B, a k)
  have sep (i j : Slot n) (hlt : i < j) (hi : f i ≠ 0) : f i ≠ f j := by
    cases i using Fin.lastCases with
    | last => exact False.elim (not_lt.mpr (Fin.le_last _) hlt)
    | cast i =>
      simp only [f, Fin.snoc_castSucc] at hi ⊢
      have hp := prefix_ne h i j hlt hi
      cases j using Fin.lastCases with
      | last =>
        have he : B.filter (fun k => k.val < n) = B := filter_true_of_mem fun k _ => k.isLt
        simpa only [Fin.snoc_last, Fin.val_last, he] using hp
      | cast j =>
        rw [Fin.snoc_castSucc]
        by_cases hj : j ∈ B
        · rw [show letters B a j = ∏ k ∈ B with k < j, a k by simp [letters, hj]]
          exact hp
        · simpa only [letters, ite_eq_right hj] using hi
  have hd : DistinctOffZero f := by
    intro i j he hi
    rcases lt_trichotomy i j with hl | heq | hg
    · exact False.elim (sep i j hl hi he)
    · exact heq
    · exact False.elim (sep j i hg (he ▸ hi) he.symm)
  refine ⟨hd, ?_⟩
  intro i j he hi
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at he hi ⊢
  · exact False.elim (hi rfl)
  · exact False.elim (hi he)
  · rename_i i j
    have hh := hd i.castSucc j.castSucc
    simp only [f, Fin.snoc_castSucc, Fin.castSucc_inj] at hh
    exact congrArg Fin.succ (hh he hi)

/-- The external quadrangulation input, [Rudenko, Theorem 5.8 and
Corollary 5.9](https://arxiv.org/pdf/2012.05599v2#page=49),
restricted to a nonempty principal open of the configuration space.
The span retains the depth bound and the open condition on consecutive
products used to separate nonzero labels before specialization. -/
def Quadrangulation (family : (Slot n → RatFunc K) → U) : Prop :=
  ∃ P : MvPolynomial (Vertex n) K, P ≠ 0 ∧
    ∀ v : Vertex n → RatFunc K, MvPolynomial.eval₂ RatFunc.C v P ≠ 0 →
      QLi family v ∈ Submodule.span ℚ
        {u | ∃ B a, B.card ≤ n/2 ∧ Consecutive B a ∧ generalizedLi family B a = u}

end Generalized

variable [Field K] {family : (Slot n → RatFunc K) → U} {cor : (Slot n → K) → V}
  {sp : U →ₗ[ℚ] V}

/-- At most n / 2 + 1 nonzero entries guarantee at least one zero.
If the tuple is nonconstant, the common rescaling keeps that zero
and leaves at least one nonzero entry. -/
theorem specialize_small (hn : 2 ≤ n) (hzero : family (fun _ => 0) = 0)
    (hsp : Specializes family cor sp) (f : Slot n → RatFunc K)
    (hd : DistinctOffZero f) (hf : nonzeroCount f ≤ n/2+1) : sp (family f) ∈ smallCorrelators cor := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨d, r, hr, hz, hne⟩ := normalize f (has_zero (by omega)) h
    rw [hsp f d r hd hr hne]
    exact Submodule.subset_span ⟨r, (nonzeroCount_le hz).trans hf, rfl⟩
  · push Not at h
    rw [show f = fun _ => 0 from funext h, hzero, map_zero]
    exact Submodule.zero_mem _

/-- The two tuples in (2.11) admit the common upper bound h + 1. -/
theorem specialize_generalized (hn : 2 ≤ n) (hzero : family (fun _ => 0) = 0)
    (hsp : Specializes family cor sp) :
    Submodule.span ℚ {u | ∃ B a, B.card ≤ n/2 ∧ Consecutive B a ∧ generalizedLi family B a = u} ≤
      (smallCorrelators cor).comap sp := by
  apply Submodule.span_le.mpr
  rintro _ ⟨B, a, hB, h, rfl⟩
  have hw := (letters_bound B a).trans hB
  apply Submodule.smul_mem
  rw [Submodule.mem_comap, integral, map_smul, map_sub]
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · apply specialize_small hn hzero hsp _ h.distinct.1
    rw [nonzeroCount_snoc]
    split <;> omega
  · apply specialize_small hn hzero hsp _ h.distinct.2
    rw [nonzeroCount_cons_zero]
    omega

/-- Lemma (spec). The output labels are in K, including
when the original tuple has coincident entries. -/
theorem spec [CharZero K] (hn : 2 ≤ n) (hc : CorrelatorLaws cor)
    (hzero : family (fun _ => 0) = 0) (hsp : Specializes family cor sp)
    (hq : Quadrangulation family) (c : Slot n → K) :
    cor c ∈ smallCorrelators cor := by
  by_cases hne : ∃ i j, c i ≠ c j
  · obtain ⟨P, hP, hq⟩ := hq
    obtain ⟨p, hp, hall⟩ := generic_distinct c P hP
    rw [← Submodule.smul_mem_iff _ (sign_ne (first (n := n))),
      ← finite_difference_specializes hn hc hsp c hne p hp (fun s => (hall s).2)]
    apply specialize_generalized hn hzero hsp
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    exact hq _ (hall s).1
  · push Not at hne
    rw [show c = fun _ => c 0 from funext (fun i => hne i 0), hc.constant]
    exact Submodule.zero_mem _

/-- Rotate a nonzero entry to the last position. Deleting it from the
tuple and inserting a zero at the front strictly decreases the count. -/
theorem small_to_short (hc : CorrelatorLaws cor) (c : Slot n → K)
    (hcount : nonzeroCount c ≤ n/2+1) : cor c ∈ shortIntegrals cor := by
  by_cases h : ∃ i, c i ≠ 0
  · obtain ⟨i, hi⟩ := h
    let j := i - Fin.last n
    let r : Slot n → K := fun u => c (u+j)
    let w : Fin n → K := Fin.init r
    let z := r (Fin.last n)
    have hz : z ≠ 0 := by
      simpa only [z, r, j, add_sub_cancel] using hi
    have hrs : Fin.snoc (α := fun _ => K) w z = r := Fin.snoc_init_self r
    have hw : nonzeroCount w + 1 = nonzeroCount c := by
      have h := nonzeroCount_snoc w z
      rw [ite_eq_right hz, hrs] at h
      exact h.symm.trans (nonzeroCount_cyclic c j)
    have hstep : nonzeroCount (Fin.cons (α := fun _ => K) 0 w) < nonzeroCount c := by
      rw [nonzeroCount_cons_zero]
      omega
    have hprev := small_to_short hc (Fin.cons (α := fun _ => K) 0 w)
      (le_trans hstep.le hcount)
    have hint : integral cor 0 w z ∈ shortIntegrals cor :=
      Submodule.subset_span ⟨w, z, by omega, rfl⟩
    rw [integral, hrs, Submodule.smul_mem_iff _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
      Submodule.sub_mem_iff_left _ hprev] at hint
    exact (hc.cyclic c j) ▸ hint
  · push Not at h
    rw [show c = fun _ => 0 from funext h, hc.constant]
    exact Submodule.zero_mem _
termination_by nonzeroCount c
decreasing_by exact hstep

theorem small_le_short (hc : CorrelatorLaws cor) :
    smallCorrelators cor ≤ shortIntegrals cor := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, hcount, rfl⟩
  exact small_to_short hc c hcount

/-- The paragraph following Lemma `spec`. Applying (2.11) first to the
given integral and then to rotated tuples produces integrals of depth
at most n / 2 with initial point zero and labels in the original field. -/
theorem integral_reduction [CharZero K] (hn : 2 ≤ n) (hc : CorrelatorLaws cor)
    (hzero : family (fun _ => 0) = 0) (hsp : Specializes family cor sp)
    (hq : Quadrangulation family) (x : K) (w : Fin n → K) (z : K) :
    integral cor x w z ∈ shortIntegrals cor := by
  apply small_le_short hc
  apply Submodule.smul_mem
  exact Submodule.sub_mem _ (spec hn hc hzero hsp hq _) (spec hn hc hzero hsp hq _)

end PolylogDepth.Specialization
