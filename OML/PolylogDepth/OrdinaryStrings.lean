module

public import OML.PolylogDepth.Ordinary
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Ordered strings of odd weights

This proves the formula for C(n,h) in Section 10, before removing
powers and passing to cyclic classes.
-/

@[expose] public section

namespace PolylogDepth.Ordinary

open List

/-- All strings of weight n and length h, including powers. -/
def Strings (n h : ℕ) := {w : List ℕ // w.length = h ∧ w.sum = n ∧ Allowed w}

instance (n h : ℕ) : Finite (Strings n h) := by
  let encode (v : Fin h → Fin (n+1)) := List.ofFn fun i => (v i).val
  refine Set.Finite.to_subtype ((Set.finite_range encode).subset ?_)
  rintro w ⟨hw,hs,_⟩
  let v (i : Fin w.length) : Fin (n+1) :=
    ⟨w.get i, Nat.lt_succ_iff.mpr ((le_sum_of_mem (get_mem w i)).trans_eq hs)⟩
  use fun i => v (i.cast hw.symm)
  exact (List.ofFn_congr hw w.get).symm.trans (List.ofFn_get _)

variable {n h r : ℕ}

/-- The binomial expression for C(n,h), used for positive lengths. -/
def orderedCount (n h : ℕ) : ℕ :=
  if 3*h ≤ n ∧ n % 2 = h % 2 then ((n-3*h)/2+h-1).choose (h-1) else 0

private abbrev Parts (h r : ℕ) := ↥(Finset.univ.finsuppAntidiag r : Finset (Fin h →₀ ℕ))

private def assemble (v : Parts h r) : Strings (3*h+2*r) h := by
  refine ⟨ofFn (fun i => 3 + 2 * v.val i), length_ofFn, ?_, ?_⟩
  · rw [sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum,
      (Finset.mem_finsuppAntidiag.mp v.prop).1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm h]
  · intro j hj
    obtain ⟨i,rfl⟩ := mem_ofFn.mp hj
    omega

private theorem assemble_bijective (h r : ℕ) :
    Function.Bijective (assemble (h := h) (r := r)) := by
  constructor
  · intro v u he
    have eq : ofFn (fun i => 3 + 2 * v.val i) = ofFn (fun i => 3 + 2 * u.val i) :=
      congrArg Subtype.val he
    have hf := List.ofFn_injective eq
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    have hi : 3 + 2 * v.val i = 3 + 2 * u.val i := congrFun hf i
    omega
  · rintro ⟨w,rfl,hs,hw⟩
    let v : Fin w.length →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun i => (w.get i - 3) / 2)
    have he (i : Fin w.length) : 3 + 2 * v i = w.get i := by
      have := hw _ (get_mem w i)
      have hi : v i = (w.get i - 3) / 2 := by simp [v]
      omega
    have heq : ofFn (fun i => 3 + 2 * v i) = w := by
      exact (congrArg List.ofFn (funext he)).trans (List.ofFn_get w)
    have hv : ∑ i, v i = r := by
      have heq' := congrArg List.sum heq
      rw [sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, hs] at heq'
      omega
    exact ⟨⟨v,Finset.mem_finsuppAntidiag.mpr ⟨hv,Finset.subset_univ _⟩⟩,Subtype.ext heq⟩

theorem card_strings (n : ℕ) (hh : 0 < h) : Nat.card (Strings n h) = orderedCount n h := by
  unfold orderedCount
  split
  next hgood =>
    let r := (n-3*h)/2
    have he : n = 3*h+2*r := by unfold r; omega
    change _ = (r+h-1).choose (h-1)
    calc
      _ = Nat.card (Strings (3*h+2*r) h) := by rw [← he]
      _ = Nat.card (Parts h r) := (Nat.card_congr (Equiv.ofBijective _ (assemble_bijective h r))).symm
      _ = (h+r-1).choose r := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe,
          Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
      _ = _ := by
        rw [← Nat.choose_symm (show r ≤ h+r-1 by omega), show h+r-1-r = h-1 by omega,
          Nat.add_comm h r]
  next hbad =>
    refine Nat.card_eq_zero.mpr (.inl ⟨?_⟩)
    rintro ⟨w,hl,hs,hw⟩
    have := hw.minimum
    have := hw.parity
    omega

end PolylogDepth.Ordinary
