import OML.HaiWalsh.ConstantPellJacobi
import OML.HaiWalsh.PellHalfIndexCongruence

/-! Evaluation of the common symbol by the half-index factorization. -/

namespace HaiWalsh

open scoped NumberTheorySymbols

private theorem toNat_mod_eq_iff {a : ℤ} (ha : 0 ≤ a) (n k : ℕ) :
    a.toNat % n = k ↔ a % (n : ℤ) = k := by
  rw [← Int.toNat_of_nonneg ha]
  exact_mod_cast (Iff.rfl : a.toNat % n = k ↔ a.toNat % n = k)

private theorem jacobi_one_mod_congr {a b c : ℤ} (hc : 0 ≤ c) (h : a ≡ b [ZMOD c]) :
    J(a | c.toNat) = J(b | c.toNat) :=
  jacobiSym.mod_left' (b := c.toNat) (by rwa [Int.toNat_of_nonneg hc])

private theorem reciprocity_int {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hao : Odd a) (hco : Odd c) :
    J(a | c.toNat) =
      if a % 4 = 3 ∧ c % 4 = 3 then -J(c | a.toNat) else J(c | a.toNat) := by
  have ha₂ : a.toNat % 2 = 1 := (toNat_mod_eq_iff ha 2 1).mpr (Int.odd_iff.mp hao)
  have hc₂ : c.toNat % 2 = 1 := (toNat_mod_eq_iff hc 2 1).mpr (Int.odd_iff.mp hco)
  simpa only [toNat_mod_eq_iff ha 4 3, toNat_mod_eq_iff hc 4 3, Int.toNat_of_nonneg ha,
    Int.toNat_of_nonneg hc, Nat.cast_ofNat] using (jacobiSym.quadratic_reciprocity_if ha₂ hc₂).symm

private theorem jacobi_factor_of_comparisons {C A B : ℤ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAo : Odd A) (hB₄ : B % 4 = 1)
    (h : (C % 4 = 1 ∧ C ≡ -1 [ZMOD A] ∧ C ≡ 1 [ZMOD B]) ∨
      (C % 4 = 3 ∧ C ≡ 1 [ZMOD A] ∧ C ≡ -1 [ZMOD B])) :
    J(4*A*B | C.toNat) = J(-1 | A.toNat) := by
  have hCo : Odd C := Int.odd_iff.mpr (by rcases h with ha | hb <;> omega)
  have hBo : Odd B := Int.odd_iff.mpr (by omega)
  have h4 : J(4 | C.toNat) = 1 := by
    have hg : (2 : ℤ).gcd C.toNat = 1 := by
      rw [Int.toNat_of_nonneg hC]
      exact Int.isCoprime_iff_gcd_eq_one.mp hCo.isCoprime_two.symm
    simpa using jacobiSym.sq_one' hg
  have Jneg {g : ℤ} (hg : 0 ≤ g) (ho : Odd g) :
      J(-1 | g.toNat) = if g % 4 = 1 then 1 else -1 := by
    have h2 : g.toNat % 2 = 1 := (toNat_mod_eq_iff hg 2 1).mpr (Int.odd_iff.mp ho)
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr h2), ZMod.χ₄_nat_eq_if_mod_four, h2]
    simp only [one_ne_zero, ite_false, toNat_mod_eq_iff hg 4 1, Nat.cast_ofNat, Nat.cast_one]
  have hJB : J(B | C.toNat) = 1 := by
    rw [reciprocity_int hB hC hBo hCo]
    rcases h with ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · simp [hB₄, jacobi_one_mod_congr hB hc]
    · simp [hB₄, jacobi_one_mod_congr hB hc, Jneg hB hBo]
  rw [jacobiSym.mul_left, jacobiSym.mul_left, h4, one_mul, hJB, mul_one]
  rw [reciprocity_int hA hC hAo hCo]
  rcases h with ⟨h₄, ha, _⟩ | ⟨h₄, ha, _⟩
  · simp [h₄, jacobi_one_mod_congr hA ha]
  · have hAmod : A % 4 = 1 ∨ A % 4 = 3 := by have := Int.odd_iff.mp hAo; omega
    rcases hAmod with hAmod | hAmod <;> simp [h₄, hAmod, jacobi_one_mod_congr hA ha, Jneg hA hAo]

private theorem common_symbol_of_half_index {y : ℤ} (hy : 0 < y) (hyodd : Odd y)
    (h k l : ℕ)
    (hf : 1+W y (2*h+1) = 2*T y k*W y (2*l+1))
    (hcomp :
      let C := oddPellConstantQuotient y h
      (C % 4 = 1 ∧ C ≡ -1 [ZMOD T y k] ∧ C ≡ 1 [ZMOD W y (2*l+1)]) ∨
      (C % 4 = 3 ∧ C ≡ 1 [ZMOD T y k] ∧ C ≡ -1 [ZMOD W y (2*l+1)])) :
    J(2*(1+W y (2*h+1)) | (oddPellConstantQuotient y h).toNat) = (-1)^k := by
  let C := oddPellConstantQuotient y h
  let A := T y k
  let B := W y (2*l+1)
  have hC : 0 ≤ C := (oddPellConstantQuotient_pos hy h).le
  have hA : 0 ≤ A := by
    rw [show A = (fundamental y ^ k).x from (fundamental_pow y k).1.symm]
    exact (Pell.Solution₁.x_pow_pos (by dsimp [fundamental]; positivity) k).le
  have hB : 0 ≤ B := W_nonneg hy.le _
  have hB₄ : B % 4 = 1 := by have := (odd_pell_constant_mod_four hyodd l).2.1; exact this
  have hA₄ : A ≡ (-1)^k [ZMOD 4] := (odd_pell_constant_mod_four hyodd k).2.2
  have hAmod : A % 4 = 1 ∧ (-1 : ℤ)^k = 1 ∨ A % 4 = 3 ∧ (-1 : ℤ)^k = -1 := by
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl ⟨by simpa [he.neg_one_pow, Int.ModEq] using hA₄, he.neg_one_pow⟩
    · exact Or.inr ⟨by simpa [ho.neg_one_pow, Int.ModEq] using hA₄, ho.neg_one_pow⟩
  have hAo : Odd A := Int.odd_iff.mpr (by rcases hAmod with h | h <;> omega)
  change J(2*(1+W y (2*h+1)) | C.toNat) = _
  rw [hf, show 2*(2*T y k*W y (2*l+1)) = 4*A*B by dsimp [A, B]; ring,
    jacobi_factor_of_comparisons hC hA hB hAo hB₄ hcomp]
  have ha₂ : A.toNat % 2 = 1 := (toNat_mod_eq_iff hA 2 1).mpr (Int.odd_iff.mp hAo)
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr ha₂), ZMod.χ₄_nat_eq_if_mod_four, ha₂]
  rcases hAmod with ⟨hmod, hs⟩ | ⟨hmod, hs⟩
  all_goals simp [toNat_mod_eq_iff hA 4 1, hmod, hs]

/-- Evaluation of the common symbol at exponent (4k+1). -/
theorem jacobi_odd_constant_plus {y : ℤ} (hy : 0 < y) (hyodd : Odd y) (k : ℕ) (hk : 0 < k) :
    J(2*(1+W y (4*k+1)) | (oddPellConstantQuotient y (2*k)).toNat) = (-1)^k := by
  have he : 2*(2*k)+1 = 4*k+1 := by omega
  rw [← he]
  apply common_symbol_of_half_index hy hyodd (2*k) k k
  · simpa only [he] using W_half_index_plus y k hk
  · left
    obtain ⟨ha, hb⟩ := odd_constant_comparison_plus y k hk
    refine ⟨?_, ha, hb⟩
    have hC := (odd_pell_constant_mod_four hyodd (2*k)).1
    change oddPellConstantQuotient y (2*k) % 4 = (2*((2*k : ℕ) : ℤ)+1) % 4 at hC
    push_cast at hC
    omega

/-- Evaluation of the common symbol at exponent (4k-1). -/
theorem jacobi_odd_constant_minus {y : ℤ} (hy : 0 < y) (hyodd : Odd y) (k : ℕ) (hk : 0 < k) :
    J(2*(1+W y (4*k-1)) | (oddPellConstantQuotient y (2*k-1)).toNat) = (-1)^k := by
  have he : 2*(2*k-1)+1 = 4*k-1 := by omega
  have he' : 2*(k-1)+1 = 2*k-1 := by omega
  rw [← he]
  apply common_symbol_of_half_index hy hyodd (2*k-1) k (k-1)
  · simpa only [he, he'] using W_half_index_minus y k hk
  · right
    obtain ⟨ha, hb⟩ := odd_constant_comparison_minus y k hk
    refine ⟨?_, ha, ?_⟩
    · have hC := (odd_pell_constant_mod_four hyodd (2*k-1)).1
      change oddPellConstantQuotient y (2*k-1) % 4 = (2*((2*k-1 : ℕ) : ℤ)+1) % 4 at hC
      omega
    · simpa only [he'] using hb

end HaiWalsh
