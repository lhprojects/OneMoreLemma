module

public import OML.PolylogDepth.Series
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Perm

/-!
# Counting the prescribed orders in Section 4

We count the actual index types for the independent rows. The prescribed
pole may depend on the subset. No ordering of the ambient set is required.
The analytic rank assertion also uses the independence theorem.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios
open Finset
variable {d n N M : ℕ}

/-- Subtract one from each exponent, retaining the zero exponents of X.
This converts the positive compositions to weak compositions. -/
def weakEquiv (h : d ≤ n) :
    {u : Fin d → ℕ // ∑ i, u i = n - d} ≃ Composition d n where
  toFun u := ⟨fun i => u.val i + 1, fun _ => Nat.succ_pos _, by
    simp only [weight, sum_add_distrib, u.property, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.sub_add_cancel h⟩
  invFun s := ⟨fun i => s.val i - 1, by
    have e : (∑ i, (s.val i - 1 + 1)) = n :=
      (sum_congr rfl fun i _ => Nat.sub_add_cancel (s.property.1 i)).trans s.property.2
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at e
    exact Nat.eq_sub_of_add_eq e⟩
  left_inv u := Subtype.ext (by funext i; simp)
  right_inv s := Subtype.ext (by funext i; exact Nat.sub_add_cancel (s.property.1 i))

private def symEquiv (h : d ≤ n) : Sym (Fin d) (n - d) ≃ Composition d n :=
  (Sym.equivNatSumOfFintype (Fin d) (n - d)).trans (weakEquiv h)

theorem composition_depth_le (s : Composition d n) : d ≤ n := by
  calc
    d = ∑ _i : Fin d, (1 : ℕ) := by simp
    _ ≤ ∑ i, s.val i := sum_le_sum fun i _ => s.property.1 i
    _ = n := s.property.2

theorem finite_composition (d n : ℕ) : Finite (Composition d n) := by
  by_cases h : d ≤ n
  · exact Finite.of_equiv _ (symEquiv h)
  let : IsEmpty (Composition d n) := ⟨fun s => h (composition_depth_le s)⟩
  infer_instance

/-- At fixed weight, counting compositions includes those with first
index one. The formula also handles positive weights below the depth. -/
theorem card_composition (hd : 0 < d) (hn : 0 < n) :
    Nat.card (Composition d n) = (n-1).choose (d-1) := by
  by_cases h : d ≤ n
  · rw [← Nat.card_congr (symEquiv h), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
      Fintype.card_fin, Nat.add_sub_of_le h]
    exact Nat.choose_symm_of_eq_add (by omega)
  let : IsEmpty (Composition d n) := ⟨fun s => h (composition_depth_le s)⟩
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

section Orders
variable {α : Type*}

/-- An order of all poles of the subset, with its prescribed first pole. -/
abbrev FirstOrder (hd : 0 < d) (p : α) :=
  {e : Fin d ≃ α // e ⟨0, hd⟩ = p}

/-- Interchanging the actual and prescribed first poles decomposes an
arbitrary order into its first pole and a normalized order. -/
def firstOrderEquiv [DecidableEq α] (hd : 0 < d) (p : α) :
    (Fin d ≃ α) ≃ α × FirstOrder hd p where
  toFun e := (e ⟨0, hd⟩, ⟨e.trans (Equiv.swap (e ⟨0, hd⟩) p), by simp⟩)
  invFun r := r.2.val.trans (Equiv.swap r.1 p)
  left_inv e := Equiv.ext fun i => by simp
  right_inv := by
    rintro ⟨x, e, he⟩
    apply Prod.ext
    · simp [he]
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      simp [he]

theorem card_firstOrder [Fintype α] (hd : 0 < d) (hα : Fintype.card α = d) (p : α) :
    Nat.card (FirstOrder hd p) = (d - 1).factorial := by
  classical
  have e : Fin d ≃ α := Fintype.equivOfCardEq ((Fintype.card_fin d).trans hα.symm)
  have hc := Nat.card_congr (firstOrderEquiv hd p)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin,
    Nat.card_eq_fintype_card (α := α), hα] at hc
  exact Nat.eq_of_mul_eq_mul_left hd (hc.symm.trans (Nat.mul_factorial_pred hd.ne').symm)

/-- The row set for one subset of d poles. -/
abbrev Rows (hd : 0 < d) (p : α) (n : ℕ) := FirstOrder hd p × Composition d n

theorem card_rows [Fintype α] (hd : 0 < d) (hn : 0 < n) (hα : Fintype.card α = d) (p : α) :
    Nat.card (Rows hd p n) = (d - 1).factorial * (n - 1).choose (d - 1) := by
  rw [Rows, Nat.card_prod, card_firstOrder hd hα, card_composition hd hn]

/-- Row sets for all d-element subsets of the m available poles. -/
abbrev AllRows (A : Finset α) (hd : 0 < d)
    (p : ∀ I : A.powersetCard d, ↥I.val) (n : ℕ) :=
  Σ I : A.powersetCard d, Rows hd (p I) n

theorem card_allRows (A : Finset α) (hd : 0 < d)
    (p : ∀ I : A.powersetCard d, ↥I.val) (hn : 0 < n) :
    Nat.card (AllRows A hd p n) =
      A.card.choose d * (d - 1).factorial * (n - 1).choose (d - 1) := by
  classical
  let := finite_composition d n
  have hc (I : A.powersetCard d) : Fintype.card ↥I.val = d :=
    (Fintype.card_coe I.val).trans (mem_powersetCard.mp I.property).2
  rw [AllRows, Nat.card_sigma]
  simp_rw [fun I => card_rows hd hn (hc I) (p I)]
  rw [sum_const, card_univ, Fintype.card_coe, card_powersetCard, smul_eq_mul, mul_assoc]

/-- Summing Pascal's identity for a finite interval of positive weights. -/
theorem sum_composition_count (hd : 0 < d) (hN : 0 < N) (hNM : N ≤ M) :
    (∑ n ∈ Icc N M, (n - 1).choose (d - 1)) = M.choose d - (N - 1).choose d := by
  have pascal (k : ℕ) :
      k.choose (d - 1) + k.choose d = (k + 1).choose d := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact (Nat.choose_succ_succ k l).symm
  suffices (∑ n ∈ Icc N M, (n - 1).choose (d - 1)) + (N - 1).choose d = M.choose d by omega
  induction M, hNM using Nat.le_induction with
  | base => rw [Icc_self, sum_singleton, pascal, Nat.sub_add_cancel hN]
  | succ k hk ih =>
    rw [sum_Icc_succ_top (hk.trans (Nat.le_succ k)), Nat.add_sub_cancel,
      add_right_comm, ih, add_comm, pascal]

/-- The finite interval count of Corollary (perms). -/
theorem card_allRows_interval (A : Finset α) (hd : 0 < d)
    (p : ∀ I : A.powersetCard d, ↥I.val) (hN : 0 < N) (hNM : N ≤ M) :
    Nat.card (Σ n : Icc N M, AllRows A hd p n.val) =
      A.card.choose d * (d-1).factorial * (M.choose d - (N-1).choose d) := by
  classical
  let : ∀ n : Icc N M, Finite (AllRows A hd p n.val) := fun n => by
    let := finite_composition d n.val
    unfold AllRows Rows
    infer_instance
  rw [Nat.card_sigma, ← sum_composition_count hd hN hNM, Finset.mul_sum,
    ← sum_coe_sort (Icc N M)]
  apply sum_congr rfl
  intro n _
  exact card_allRows A hd p (hN.trans_le (mem_Icc.mp n.property).1)

end Orders
end PolylogDepth.Ratios
