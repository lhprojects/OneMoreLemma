import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! The local power test and the arithmetic of combining residue classes. -/

namespace HaiWalsh

open Polynomial

/-- The factor test after reducing the global power form. Taking the
resultant against the monic factor counts its roots with multiplicity. -/
theorem odd_plus_factor_eval_eq_power {F : Type*} [Field F] {G B : F[X]}
    (hG : G.Monic) {a : F} {i p : ℕ}
    (h : G ∣ C a-X-(-X)^i*B^p) :
    G.eval a = (G.eval 0)^i*(G.resultant B)^p := by
  let E := AlgebraicClosure F
  let ρ : F →+* E := algebraMap F E
  let g := G.map ρ
  let b := B.map ρ
  have hm : g.Monic := hG.map ρ
  have hs : g.Splits := IsAlgClosed.splits _
  have hroot : ∀ x ∈ g.roots, ρ a-x = (-x)^i*b.eval x^p := by
    intro x hx
    have hg : g.eval x = 0 := (mem_roots hm.ne_zero).mp hx
    obtain ⟨C', hC'⟩ := h
    have H := congrArg (fun P : F[X] => (P.map ρ).eval x) hC'
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_C, eval_X, eval_mul,
      eval_pow, eval_neg] at H
    change ρ a-x-(-x)^i*b.eval x^p = g.eval x*((C'.map ρ).eval x) at H
    rw [hg, zero_mul] at H
    exact sub_eq_zero.mp H
  have hB := resultant_eq_prod_eval g b b.natDegree le_rfl hs
  rw [hm.leadingCoeff, one_pow, one_mul] at hB
  apply ρ.injective
  rw [map_mul, map_pow, map_pow, ← resultant_map_map, ← natDegree_map (f := ρ) (p := G), ← natDegree_map (f := ρ) (p := B)]
  change ρ (G.eval a) = (ρ (G.eval 0))^i*(g.resultant b)^p
  rw [← eval_map_apply, ← eval_map_apply, map_zero,
    hs.eval_eq_prod_roots_of_monic hm, hs.eval_eq_prod_roots_of_monic hm, hB]
  rw [← Multiset.prod_map_pow, ← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  simpa only [zero_sub] using hroot x hx

/-- The finite-field condition used by the sieve for each monic factor of
the polynomial. No separability assumption on the factor is needed. -/
theorem odd_plus_factor_residue_test {q h p i : ℕ} [Fact q.Prime]
    (hh : 0 < h) (hq : q = h*p+1) {G B : (ZMod q)[X]} (hG : G.Monic) {a : ZMod q}
    (he : G ∣ C a-X-(-X)^i*B^p) :
    (G.eval a)^h = 0 ∨ (G.eval a)^h = (G.eval 0)^(i*h) := by
  rw [odd_plus_factor_eval_eq_power hG he, mul_pow, ← pow_mul, ← pow_mul]
  by_cases hv : G.resultant B = 0
  · have hp : 0 < p := by have := (Fact.out : q.Prime).two_le; by_contra! h; simp [show p = 0 by omega] at hq; omega
    exact Or.inl (by simp [hv, (Nat.mul_pos hp hh).ne'])
  · have hqh : p*h = q-1 := by rw [hq, Nat.add_sub_cancel, Nat.mul_comm]
    exact Or.inr (by rw [hqh, ZMod.pow_card_sub_one_eq_one hv, mul_one])

/-- Two congruent representatives in the closed interval of radius `B`
are equal if the positive modulus exceeds `2*B`. -/
theorem centered_residue_unique {a b M B : ℤ} (hB : 0 ≤ B)
    (hM : 2*B < M) (ha : |a| ≤ B) (hb : |b| ≤ B) (hdiv : M ∣ a-b) : a = b := by
  by_contra hab
  have hd : a-b ≠ 0 := sub_ne_zero.mpr hab
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hd
  have hle' : |M| ≤ |a-b| := by
    simpa only [Int.natCast_natAbs] using (show (M.natAbs : ℤ) ≤ ((a-b).natAbs : ℤ) by exact_mod_cast hle)
  rw [abs_of_pos (by omega : 0 < M)] at hle'
  have HA := abs_le.mp ha
  have HB := abs_le.mp hb
  have H : |a-b| ≤ 2*B := abs_le.mpr ⟨by omega, by omega⟩
  omega

/-- In particular, single-residue tests that all force zero exclude a
nonzero bounded abscissa if the pairwise coprime moduli have large product. -/
theorem odd_plus_zero_residue_sieve {a B : ℤ} {ι : Type*} {S : Finset ι}
    {M : ι → ℤ} (hB : 0 ≤ B) (ha : |a| ≤ B)
    (hM : 2*B < ∏ j ∈ S, M j) (hcoprime : (S : Set ι).Pairwise (fun i j => IsCoprime (M i) (M j)))
    (hdiv : ∀ j ∈ S, M j ∣ a) : a = 0 := by
  apply centered_residue_unique hB hM ha (by simpa using hB)
  simpa using Finset.prod_dvd_of_coprime hcoprime hdiv

end HaiWalsh
