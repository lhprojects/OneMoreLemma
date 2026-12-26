import OML.HaiWalsh.NeighborPellCongruence
import OML.HaiWalsh.PellJacobiSymbols

/-! The neighboring-index exclusions from the square-root coefficient modulus. -/

namespace HaiWalsh

open scoped NumberTheorySymbols

private theorem W_adjacent_coprime (y : ℤ) (h : ℕ) :
    IsCoprime (W y (h+1)) (W y h) := by
  induction h with
  | zero => simp [Int.isCoprime_iff_gcd_eq_one]
  | succ h ih =>
    rw [W_step]
    exact ih.symm.mul_add_right_left (2*y)

private theorem W_adjacent_positive {y : ℤ} (hy : 0 < y) {h : ℕ} (hh : 0 < h) :
    0 < W y h ∧ W y h < W y (h+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hb : 0 < W y (k+1) := (pow_pos (by positivity) _).trans_le (W_growth hy.le k)
  refine ⟨hb, ?_⟩
  change W y (k+1) < W y (k+2)
  rw [W_step]
  have h2 : (2 : ℤ) ≤ 2*y := by omega
  have hc := mul_le_mul_of_nonneg_right h2 hb.le
  have hw := W_nonneg hy.le k
  omega

private theorem W_mod_eight_of_mod_four (y r : ℤ) (hr : y ≡ r [ZMOD 4]) (n : ℕ) :
    W y n ≡ W r n [ZMOD 8] := by
  have ht := Int.ModEq.mul_left' (c := (2 : ℤ)) hr
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn' =>
    rw [W_step, W_step]
    exact ((show 2*y ≡ 2*r [ZMOD 8] from ht).mul hn').add hn

private theorem jacobi_two_int {g : ℤ} (hg : 0 ≤ g) (ho : Odd g) :
    J(2 | g.toNat) = if g % 8 = 1 ∨ g % 8 = 7 then 1 else -1 := by
  have hodd : Odd g.toNat := by
    rw [Nat.odd_iff]
    exact_mod_cast (show (↑(g.toNat % 2) : ℤ) = 1 by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hg, Nat.cast_ofNat]
      exact Int.odd_iff.mp ho)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hodd]
  have h8 : (↑(g.toNat % 8) : ℤ) = g % 8 := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hg, Nat.cast_ofNat]
  have h1 : g.toNat % 8 = 1 ↔ g % 8 = 1 := by rw [← h8]; norm_cast
  have h7 : g.toNat % 8 = 7 ↔ g % 8 = 7 := by rw [← h8]; norm_cast
  simp [h1, h7]

private theorem jacobi_neg_of_mod_four {g : ℤ} (hg : 0 ≤ g) (h4 : g % 4 = 1) (a : ℤ) :
    J(-a | g.toNat) = J(a | g.toNat) := by
  have h4' : g.toNat % 4 = 1 := by
    exact_mod_cast (show (↑(g.toNat % 4) : ℤ) = 1 by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hg, Nat.cast_ofNat]
      exact h4)
  rw [jacobiSym.neg a (by rw [Nat.odd_iff]; omega), ZMod.χ₄_nat_one_mod_four h4', one_mul]

private theorem square_congruence_impossible {b z rhs g : ℤ}
    (hg : 0 ≤ g) (hcongr : b*z^2 ≡ rhs [ZMOD g])
    (hb : J(b | g.toNat) = 1 ∨ J(b | g.toNat) = -1)
    (hrhs : J(rhs | g.toNat) = -J(b | g.toNat)) : False := by
  have hs := jacobiSym.mod_left' (b := g.toNat) (by rwa [Int.toNat_of_nonneg hg] :
    (b*z^2) % (g.toNat : ℤ) = rhs % (g.toNat : ℤ))
  rw [jacobiSym.mul_left, jacobiSym.pow_left, hrhs] at hs
  rcases jacobiSym.trichotomy z g.toNat with h | h | h <;>
    rcases hb with hb | hb <;> norm_num [h, hb] at hs

private theorem neighbor_factor {n h : ℕ} (hn : Odd n) (hd : 2*h+1 ∣ n) :
    ∃ j : ℕ, n = (2*h+1)*(2*j+1) := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hn).2
  exact ⟨j, by rw [hj]⟩

private theorem positive_pair_exclusion {a b z : ℤ} (hb : 0 < b) (hba : b < a)
    (hab : IsCoprime a b) (hres :
      (a ≡ 2 [ZMOD 8]) ∧ (b ≡ 1 [ZMOD 8]) ∨
      (a ≡ 5 [ZMOD 8]) ∧ (b ≡ 2 [ZMOD 8]) ∨
      (a ≡ 6 [ZMOD 8]) ∧ (b ≡ 5 [ZMOD 8]))
    (hcongr : b*z^2 ≡ -(a+b) [ZMOD a^2+b^2]) : False := by
  let G := a^2+b^2
  have hg : 0 ≤ G := by dsimp [G]; positivity
  have hc : 0 ≤ a+b := by omega
  have htable : (G % 8 = 5 ∧ (a+b) % 8 = 3 ∧ Odd b) ∨
      (G % 8 = 5 ∧ (a+b) % 8 = 7 ∧ b % 8 = 2) := by
    rcases hres with ⟨ha, hb₈⟩ | ⟨ha, hb₈⟩ | ⟨ha, hb₈⟩
    all_goals
      have hsum := ha.add hb₈
      have hG := (ha.pow 2).add (hb₈.pow 2)
      simp only [Int.ModEq] at hsum hG hb₈
      norm_num at hsum hG hb₈
      dsimp [G]
    · exact Or.inl ⟨hG, hsum, Int.odd_iff.mpr (by omega)⟩
    · exact Or.inr ⟨hG, hsum, hb₈⟩
    · exact Or.inl ⟨hG, hsum, Int.odd_iff.mpr (by omega)⟩
  have hg8 : G % 8 = 5 := htable.elim And.left And.left
  have hg4 : G % 4 = 1 := by omega
  have hcodd : Odd (a+b) := Int.odd_iff.mpr (by rcases htable with h | h <;> omega)
  have hcJ := (jacobi_sum_sq_add_sub hb hba hab hcodd hg4).1
  rw [jacobi_two_int hc hcodd] at hcJ
  have h2G := jacobi_two_int hg (Int.odd_iff.mpr (by omega))
  have fail (hbJ : J(b | G.toNat) = 1 ∨ J(b | G.toNat) = -1)
      (hs : J(a+b | G.toNat) = -J(b | G.toNat)) : False := by
    apply square_congruence_impossible hg hcongr hbJ
    exact (jacobi_neg_of_mod_four hg hg4 _).trans hs
  rcases htable with ⟨_, hc8, hbodd⟩ | ⟨_, hc8, hb8⟩
  · have hbJ : J(b | G.toNat) = 1 := by
      simpa using jacobi_sum_sq_second (e := 0) hb.le hbodd hab (by simp) hg4
    apply fail (Or.inl hbJ)
    simpa [hc8, hbJ] using hcJ
  · have hbJ := jacobi_sum_sq_second (e := 1) (c := b/2) (by omega)
      (Int.odd_iff.mpr (by omega)) hab (by omega) hg4
    change J(b | G.toNat) = J(2 | G.toNat)^1 at hbJ
    have hbneg : J(b | G.toNat) = -1 := by simpa [h2G, hg8] using hbJ
    apply fail (Or.inr hbneg)
    simpa [hc8, hbneg] using hcJ

/-- The positive shift excludes 3, 5 and 11 from the preceding neighbor
by the square-root coefficient modulus. -/
theorem positive_shift_W_neighbor_exclusions {y z : ℤ} {m : ℕ}
    (hy : 0 < y) (hy₄ : y % 4 = 1) (hm : Odd m) (hv : z^2+1 = V y m) :
    ¬ 3 ∣ 2*m-1 ∧ ¬ 5 ∣ 2*m-1 ∧ ¬ 11 ∣ 2*m-1 := by
  have exclude (h : ℕ) (hh : h = 1 ∨ h = 2 ∨ h = 5) (hd : 2*h+1 ∣ 2*m-1) : False := by
    obtain ⟨j, hj⟩ := neighbor_factor (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hm; omega)) hd
    have he : (2*h+1)*(2*j+1)+1 = 2*m := by have := Nat.odd_iff.mp hm; omega
    have hexpand : (2*h+1)*(2*j+1)+1 = 2*(2*(h*j)+h+1+j) := by ring
    have hs : Odd (h+1+j) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hm; omega)
    have hpos : 0 < h := by omega
    let a := W y (h+1)
    let b := W y h
    obtain ⟨hb, hba⟩ := W_adjacent_positive hy hpos
    have hcongr := (W_neighbor_congruences y h j).1
    rw [he, ← show V y m = W y (2*m) from rfl, ← hv, hs.neg_one_pow,
      W_odd_eq_sum_squares] at hcongr
    have hcongr' : b*z^2 ≡ -(a+b) [ZMOD a^2+b^2] := by
      convert hcongr.sub_right b using 1 <;> ring
    refine positive_pair_exclusion hb hba (W_adjacent_coprime y h) ?_ hcongr'
    have h₄ : y ≡ 1 [ZMOD 4] := by simpa [Int.ModEq] using hy₄
    rcases hh with rfl | rfl | rfl
    · exact Or.inl ⟨(W_mod_eight_of_mod_four _ _ h₄ 2).trans (by decide),
        (W_mod_eight_of_mod_four _ _ h₄ 1).trans (by decide)⟩
    · exact Or.inr (Or.inl ⟨(W_mod_eight_of_mod_four _ _ h₄ 3).trans (by decide),
        (W_mod_eight_of_mod_four _ _ h₄ 2).trans (by decide)⟩)
    · exact Or.inr (Or.inr ⟨(W_mod_eight_of_mod_four _ _ h₄ 6).trans (by decide),
        (W_mod_eight_of_mod_four _ _ h₄ 5).trans (by decide)⟩)
  exact ⟨exclude 1 (by simp), exclude 2 (by simp), exclude 5 (by simp)⟩

private theorem negative_pair_exclusion {a b z : ℤ} (hb : 0 < b) (hba : b < a)
    (hab : IsCoprime a b)
    (hres : (a ≡ 4 [ZMOD 8]) ∧ (b ≡ 1 [ZMOD 8]) ∨
      (a ≡ 1 [ZMOD 8]) ∧ (b ≡ 4 [ZMOD 8]))
    (hcongr : (b*z^2 ≡ a+b [ZMOD a^2+b^2]) ∨
      (b*z^2 ≡ -(a-b) [ZMOD a^2+b^2])) : False := by
  let G := a^2+b^2
  have hg : 0 ≤ G := by dsimp [G]; positivity
  have htable : G % 8 = 1 ∧ (a+b) % 8 = 5 ∧ ((a-b) % 8 = 3 ∨ (a-b) % 8 = 5) := by
    rcases hres with ⟨ha, hb₈⟩ | ⟨ha, hb₈⟩
    all_goals
      have hsum := ha.add hb₈
      have hdiff := ha.sub hb₈
      have hG := (ha.pow 2).add (hb₈.pow 2)
      simp only [Int.ModEq] at hsum hG hdiff
      norm_num at hsum hG hdiff
      dsimp [G]
    · exact ⟨hG, hsum, Or.inl hdiff⟩
    · exact ⟨hG, hsum, Or.inr hdiff⟩
  obtain ⟨hg8, hsum8, hdiff8⟩ := htable
  have hg4 : G % 4 = 1 := by omega
  have hcodd : Odd (a+b) := Int.odd_iff.mpr (by omega)
  have hdodd : Odd (a-b) := Int.odd_iff.mpr (by omega)
  have h2G : J(2 | G.toNat) = 1 := by
    simp [jacobi_two_int hg (Int.odd_iff.mpr (by omega)), hg8]
  obtain ⟨e, c, hcodd', hbc⟩ := Nat.exists_eq_two_pow_mul_odd
    (n := b.toNat) (by omega)
  have hfactor : b = (2 : ℤ)^e*(c : ℤ) := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) hbc
    simpa only [Int.toNat_of_nonneg hb.le, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat] using hc
  have hbJ := jacobi_sum_sq_second (by positivity : (0 : ℤ) ≤ c)
    (show Odd (c : ℤ) by exact_mod_cast hcodd') hab hfactor hg4
  change J(b | G.toNat) = J(2 | G.toNat)^e at hbJ
  rw [h2G, one_pow] at hbJ
  obtain ⟨hplus, hminus⟩ := jacobi_sum_sq_add_sub hb hba hab hcodd hg4
  rcases hcongr with hpluscongr | hminuscongr
  · apply square_congruence_impossible hg hpluscongr (Or.inl hbJ)
    rw [hbJ, hplus, jacobi_two_int (by omega) hcodd]
    simp [hsum8]
  · apply square_congruence_impossible hg hminuscongr (Or.inl hbJ)
    rw [hbJ, jacobi_neg_of_mod_four hg hg4, hminus, jacobi_two_int (by omega) hdodd]
    rcases hdiff8 with h | h <;> simp [h]

/-- At parameter two modulo four, the negative shift excludes 3, 5 and 13
from both neighbors by the square-root coefficient modulus. -/
theorem negative_shift_W_neighbor_exclusions {y z : ℤ} {m : ℕ}
    (hy : 0 < y) (hy₄ : y % 4 = 2) (hm : 0 < m) (hv : z^2-1 = V y m) :
    (¬ 3 ∣ 2*m-1 ∧ ¬ 5 ∣ 2*m-1 ∧ ¬ 13 ∣ 2*m-1) ∧
      (¬ 3 ∣ 2*m+1 ∧ ¬ 5 ∣ 2*m+1 ∧ ¬ 13 ∣ 2*m+1) := by
  have exclude (h j : ℕ) (hh : h = 1 ∨ h = 2 ∨ h = 6)
      (he : (2*h+1)*(2*j+1)+1 = 2*m ∨ (2*h+1)*(2*j+1)-1 = 2*m) : False := by
    have hpos : 0 < h := by omega
    let a := W y (h+1)
    let b := W y h
    obtain ⟨hb, hba⟩ := W_adjacent_positive hy hpos
    obtain ⟨hprev, hnext⟩ := W_neighbor_congruences y h j
    have hcongr : b*(z^2-1) ≡ (-1)^(h+1+j)*a [ZMOD a^2+b^2] := by
      rcases he with he | he
      · rw [he, ← show V y m = W y (2*m) from rfl, ← hv, W_odd_eq_sum_squares] at hprev
        exact hprev
      · rw [he, ← show V y m = W y (2*m) from rfl, ← hv, W_odd_eq_sum_squares] at hnext
        exact hnext
    refine negative_pair_exclusion (z := z) hb hba (W_adjacent_coprime y h) ?_ ?_
    · have h₄ : y ≡ 2 [ZMOD 4] := by simpa [Int.ModEq] using hy₄
      rcases hh with rfl | rfl | rfl
      · exact Or.inl ⟨(W_mod_eight_of_mod_four _ _ h₄ 2).trans (by decide),
          (W_mod_eight_of_mod_four _ _ h₄ 1).trans (by decide)⟩
      · exact Or.inr ⟨(W_mod_eight_of_mod_four _ _ h₄ 3).trans (by decide),
          (W_mod_eight_of_mod_four _ _ h₄ 2).trans (by decide)⟩
      · exact Or.inr ⟨(W_mod_eight_of_mod_four _ _ h₄ 7).trans (by decide),
          (W_mod_eight_of_mod_four _ _ h₄ 6).trans (by decide)⟩
    · rcases Nat.even_or_odd (h+1+j) with hEven | hOdd
      · left
        rw [hEven.neg_one_pow, one_mul] at hcongr
        convert hcongr.add_right b using 1; ring
      · right
        rw [hOdd.neg_one_pow, neg_one_mul] at hcongr
        convert hcongr.add_right b using 1 <;> ring
  have prev (h : ℕ) (hh : h = 1 ∨ h = 2 ∨ h = 6) (hd : 2*h+1 ∣ 2*m-1) : False := by
    obtain ⟨j, hj⟩ := neighbor_factor (Nat.odd_iff.mpr (by omega)) hd
    exact exclude h j hh (Or.inl (by omega))
  have next (h : ℕ) (hh : h = 1 ∨ h = 2 ∨ h = 6) (hd : 2*h+1 ∣ 2*m+1) : False := by
    obtain ⟨j, hj⟩ := neighbor_factor (Nat.odd_iff.mpr (by omega)) hd
    exact exclude h j hh (Or.inr (by omega))
  exact ⟨⟨prev 1 (by simp), prev 2 (by simp), prev 6 (by simp)⟩,
    next 1 (by simp), next 2 (by simp), next 6 (by simp)⟩

end HaiWalsh
