import OML.HaiWalsh.SmallRadicalTheorem
import OML.HaiWalsh.WeightedRadical

open Real Polynomial Polynomial.Chebyshev UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- The arithmetic data after the degree exclusions have been resolved. -/
inductive WeightedLowDegree (q y x v s ε : ℤ) (k : ℕ) : Prop
  | degreeZero (hq : q = 1) (hε : ε = -1) (hv : v = 1)
  | degreeOne (hv : q * v = 2 * y) (hx : q * x = 2 * y ^ 2 + ε * q)
  | degreeTwo (h t : ℤ) (hh : 0 < h) (ht : 2 < t) (hε : ε = -1)
      (hq : q = h ^ 2) (hy : 2 * y = h * t) (hv : h * v = t ^ 2 - 1)
      (hx : 2 * x = t ^ 3 - 3 * t) (hshift : 1 + h * s = 0 ∨ k = 2)
  | degreeFour (hq : q = 1) (hε : ε = -1) (hs : s = 1) (hk : k = 2)
      (hv : v = 4 * y ^ 2 * (4 * y ^ 2 - 3) + 1)
      (hx : x = 16 * y ^ 5 - 20 * y ^ 3 + 5 * y)

private theorem degree_two_of_pell {q y x v s ε h t : ℤ} {k : ℕ}
    (hy : 0 < y) (hx : 0 < x) (hD : 0 < y ^ 2 + ε * q)
    (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1)
    (hh : 0 < h) (hε : ε = -1) (hq : q = h ^ 2)
    (hyt : 2 * y = h * t) (hv : h * v = t ^ 2 - 1)
    (hshift : 1 + h * s = 0 ∨ k = 2) : WeightedLowDegree q y x v s ε k := by
  have ht2 : 2 < t := by
    by_contra! hbad
    have hh2 := mul_le_mul_of_nonneg_left hbad hh.le
    have hyh : y ≤ h := by linarith only [hyt, hh2]
    have hsq := pow_le_pow_left₀ hy.le hyh 2
    rw [hε, hq] at hD
    linarith only [hD, hsq]
  have hp' : x ^ 2 - (y ^ 2 - h ^ 2) * v ^ 2 = 1 := by
    simpa [hε, hq, sub_eq_add_neg] using hp
  exact .degreeTwo h t hh ht2 hε hq hyt hv (degree_two_pell_coordinate ht2 hx hyt hv hp') hshift

/-- The small-radical theorem excludes precisely the possible low degrees
needed in the weighted-power argument, resolved here to coordinate identities. -/
theorem weighted_low_degree_of_small_radical_exception {q y x v s ε : ℤ} {k : ℕ}
    (hq : 0 < q) (hy : 0 < y) (hx : 0 < x) (hD : 0 < y ^ 2 + ε * q)
    (hε : ε = -1 ∨ ε = 1) (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1)
    (he : SmallRadicalException (if k = 2 then 1 / 2 else 1 / 3) q y x v s ε) :
    WeightedLowDegree q y x v s ε k := by
  let θ : ℝ := if k = 2 then 1 / 2 else 1 / 3
  have hdeg (d : ℕ) (hd : 0 < d) (hm : (d : ℝ) - 1 ≤ θ * d) :
      d = 1 ∨ (d = 2 ∧ k = 2) := by
    by_cases hk2 : k = 2
    · have h := squarefree_weighted_low_degree hd (by simpa [θ, hk2] using hm)
      omega
    · exact Or.inl (squarefree_weighted_low_degree_of_cube_bound hd (by simpa [θ, hk2] using hm))
  have hone (hv : q * v = 2 * y) := WeightedLowDegree.degreeOne (k := k) (s := s) hv
    (degree_one_pell_coordinates hq hx hD hε hv hp)
  change SmallRadicalException θ q y x v s ε at he
  cases he with
  | degreeZero hq hε hv => exact .degreeZero hq hε hv
  | unitPlus n hq hplus hn _ hv hm =>
    rw [natDegree_V hn] at hm
    have hd := hdeg (2 * n - 1) (by omega) hm
    have hn1 : n = 1 := by omega
    rw [hn1, V_one] at hv
    apply hone
    simpa [hq] using hv
  | unitMinus d r hq hminus hd _ hv hr hm =>
    have hdd : d = 1 ∨ (d = 2 ∧ (1 + s = 0 ∨ k = 2)) ∨
        (d = 4 ∧ s = 1 ∧ k = 2) := by
      rcases hr with ⟨he, _⟩ | ⟨hr, hEven, hs⟩
      · rw [he] at hm
        rcases hdeg d hd hm with h | ⟨h, hk2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, Or.inr hk2⟩)
      · have hr' : (r : ℝ) + 1 = d := by exact_mod_cast hr
        have hsmall : (d : ℝ) - 2 ≤ θ * d := by linarith only [hm, hr']
        by_cases hk2 : k = 2
        · rcases repeated_root_weighted_low_degree hd hEven (by simpa [θ, hk2] using hsmall) with h | h
          · exact Or.inr (Or.inl ⟨h, Or.inr hk2⟩)
          · exact Or.inr (Or.inr ⟨h, by norm_num [h] at hs; exact hs, hk2⟩)
        · have h := repeated_root_weighted_low_degree_of_cube_bound hd hEven (by simpa [θ, hk2] using hsmall)
          exact Or.inr (Or.inl ⟨h, Or.inl (by norm_num [h] at hs; omega)⟩)
    rcases hdd with rfl | ⟨rfl, hshift⟩ | ⟨rfl, hs, hk2⟩
    · apply hone
      simpa [hq, U_one] using hv
    · have hv' : (1 : ℤ) * v = (2 * y) ^ 2 - 1 := by
        change v = (U ℤ 2).eval y at hv
        rw [MinusCubic.coefficient_two] at hv
        linear_combination hv
      exact degree_two_of_pell hy hx hD hp one_pos hminus (by simpa using hq)
        (by ring) hv' (by simpa using hshift)
    · have hy2 : 2 ≤ y := by
        by_contra! hbad
        have he : y = 1 := by omega
        norm_num [he, hq, hminus] at hD
      have ⟨hv', hx'⟩ := degree_four_pell_coordinates hy2 hx hv (by simpa [hq, hminus, sub_eq_add_neg] using hp)
      exact .degreeFour hq hminus hs hk2 hv' hx'
  | nearSquare a h t j _ _ ha hh ht hqa hyt _ hv hpdeg hm =>
    have hjd := NearSquarePell.numeratorPoly_natDegree ha.ne' ε j
    rw [hjd] at hm
    by_cases hspecial : a = 1 ∧ ε = -1
    · rw [ite_eq_left_iff.mpr (fun h => (h hspecial).elim)] at hm
      rw [hjd, ite_eq_left hspecial] at hpdeg
      rcases hdeg j hpdeg hm with rfl | ⟨rfl, hk2⟩
      · have hv' : h * v = t := by simpa [NearSquarePell.numeratorPoly, hspecial, S_one] using hv.symm
        apply hone
        rw [hqa, hspecial.1, one_mul]
        have hyt' : 2 * y = h * t := by simpa [hspecial.1, mul_comm] using hyt
        linear_combination h * hv' - hyt'
      · have hv' : h * v = t ^ 2 - 1 := by
          simpa [NearSquarePell.numeratorPoly, hspecial, S_two] using hv.symm
        exact degree_two_of_pell hy hx hD hp hh hspecial.2 (by simpa [hspecial.1] using hqa)
          (by simpa [hspecial.1, mul_comm] using hyt) hv' (Or.inr hk2)
    · rw [ite_eq_right hspecial] at hm
      have hj : j = 0 := by
        rcases hdeg (2 * j + 1) (by omega) hm with he | ⟨he, _⟩ <;> omega
      have hv' : h * v = t := by simpa [NearSquarePell.numeratorPoly, hspecial, hj, S_zero] using hv.symm
      apply hone
      rw [hqa]
      linear_combination a * h * hv' - hyt

/-- The four families in Theorem 1. Quotient formulas are stated after
clearing the positive denominators. -/
inductive WeightedPellFamily (q y x v s ε : ℤ) (b z k : ℕ) : Prop
  | one (hq : q = 1) (hε : ε = -1) (hv : v = 1) (hx : x = y)
  | two (hv : q * v = 2 * y) (hx : q * x = 2 * y ^ 2 + ε * q)
  | three (h t : ℤ) (hh : 0 < h) (ht : 2 < t) (hε : ε = -1) (hq : q = h ^ 2)
      (hy : 2 * y = h * t) (he : t ^ 2 - h * ((b * z ^ k : ℕ) : ℤ) = 1 + h * s)
      (hx : 2 * x = t ^ 3 - 3 * t)
      (hcase : 1 + h * s = 0 ∨ (k = 2 ∧ ¬ IsSquare (h * (b : ℤ))))
  | four (b₀ c u : ℤ) (hb₀ : 1 < b₀) (hfree : Squarefree b₀) (hc : 0 < c) (hu : 0 < u)
      (hq : q = 1) (hε : ε = -1) (hs : s = 1) (hk : k = 2) (hb : (b : ℤ) = b₀ * c ^ 2)
      (he : 4 * y ^ 2 - b₀ * u ^ 2 = 3) (hz : c * z = 2 * y * u)
      (hx : x = 16 * y ^ 5 - 20 * y ^ 3 + 5 * y)

private theorem degree_two_square_weight_height {h t y x v s : ℤ} {b z k : ℕ}
    (hh : 0 < h) (ht : 2 < t) (hv0 : 0 < v) (hb : 1 ≤ b) (hz : 2 ≤ z) (hk : k = 2)
    (hy : 2 * y = h * t) (hv : h * v = t ^ 2 - 1) (hx : 2 * x = t ^ 3 - 3 * t)
    (he : t ^ 2 - h * ((b * z ^ k : ℕ) : ℤ) = 1 + h * s)
    (hs : 1 + h * s ≠ 0) (hsq : IsSquare (h * (b : ℤ))) :
    let M : ℝ := 2 + ((h ^ 2 : ℤ) : ℝ) + (b : ℝ) + s.natAbs
    max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤ M ^ 9 := by
  intro M
  obtain ⟨c, hc⟩ := hsq
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hc0 : 0 < |c| := abs_pos.mpr (by intro he; rw [he, mul_zero] at hc; exact (mul_pos hh hbZ).ne' hc)
  have hc2 : |c| ^ 2 = h * b := by rw [sq_abs, hc, pow_two]
  have hzZ : (0 : ℤ) < z := by exact_mod_cast (show 0 < z by omega)
  have he' : t ^ 2 - (|c| * (z : ℤ)) ^ 2 = 1 + h * s := by
    rw [mul_pow, hc2]
    rw [hk] at he
    push_cast at he
    linarith only [he]
  have hfact := degree_two_square_factor_bound (by omega : 0 < t) hzZ hc0 he' hs
  have htc : t ≤ (1 + h * s).natAbs := by
    have hcz := mul_pos hc0 hzZ
    omega
  have hM : 2 ≤ M := by
    have hbR : (0 : ℝ) ≤ b := by positivity
    dsimp [M]
    linarith only [(show (0 : ℝ) ≤ ((h ^ 2 : ℤ) : ℝ) by exact_mod_cast sq_nonneg h), hbR, Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hhM : (h : ℝ) ≤ M := by
    have hh2 : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith only [hhR, sq_nonneg ((h : ℝ) - 1)]
    dsimp [M]
    push_cast
    linarith only [hh2, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hsM : (s.natAbs : ℝ) ≤ M := by
    dsimp [M]; push_cast; linarith only [sq_nonneg (h : ℝ), Nat.cast_nonneg (α := ℝ) b]
  have hM3 : 1 + M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ M 2]
    nlinarith only [hM, sq_nonneg (M - 2),
      mul_nonneg (show 0 ≤ M ^ 2 - 1 by nlinarith only [hM, sq_nonneg (M - 2)])
        (show 0 ≤ M - 2 by linarith)]
  have htM : (t : ℝ) ≤ M ^ 3 := by
    have habs : (1 + h * s).natAbs ≤ 1 + h.natAbs * s.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_add_le 1 (h * s)
    have hsum : (t : ℝ) ≤ 1 + (h.natAbs : ℝ) * s.natAbs := by
      have hcast := (Int.cast_le (R := ℝ)).mpr (htc.trans (Int.ofNat_le.mpr habs))
      push_cast at hcast
      rw [show (h.natAbs : ℝ) = |(h : ℝ)| by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs],
        show (s.natAbs : ℝ) = |(s : ℝ)| by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
      exact hcast
    rw [show (h.natAbs : ℝ) = h by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hh.le]] at hsum
    refine hsum.trans (le_trans ?_ hM3)
    rw [pow_two]
    have hmul := mul_le_mul hhM hsM (by positivity) (by linarith)
    linarith
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast (show 0 ≤ t by omega)
  have hvR : (0 : ℝ) ≤ v := by exact_mod_cast hv0.le
  have hpow (j : ℕ) : (t : ℝ) ^ j ≤ M ^ (3 * j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ htR htM _
  have hmono (j : ℕ) (hj : j ≤ 9) : M ^ j ≤ M ^ 9 :=
    pow_le_pow_right₀ (by linarith) hj
  have hyM : (y : ℝ) ≤ M ^ 4 := by
    have hyR : 2 * (y : ℝ) = (h : ℝ) * t := by exact_mod_cast hy
    have hm := mul_le_mul hhM htM htR (show 0 ≤ M by linarith)
    rw [mul_comm M, ← pow_succ] at hm
    norm_num at hm
    nlinarith only [hyR, hm, mul_nonneg (show 0 ≤ (h : ℝ) by linarith) htR]
  have hxM : (x : ℝ) ≤ M ^ 9 := by
    have hxR : 2 * (x : ℝ) = (t : ℝ) ^ 3 - 3 * t := by exact_mod_cast hx
    have h3 := hpow 3
    norm_num at h3
    have hp : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    linarith only [hxR, h3, hp, htR]
  have hvM : (v : ℝ) ≤ M ^ 6 := by
    have heR : (h : ℝ) * v = (t : ℝ) ^ 2 - 1 := by exact_mod_cast hv
    have hvh := le_mul_of_one_le_left hvR hhR
    have h2 := hpow 2
    norm_num at h2
    linarith only [heR, hvh, h2]
  have hW : (z ^ k : ℝ) ≤ M ^ 7 := by
    have hwZ : (z : ℤ) ^ k ≤ (b : ℤ) * z ^ k :=
      le_mul_of_one_le_left (pow_nonneg hzZ.le _) (by omega)
    have heZ : (b : ℤ) * z ^ k + s = v := by
      push_cast at he
      have hhne := hh.ne'
      apply mul_left_cancel₀ hhne
      linear_combination -he - hv
    have hwR : (z : ℝ) ^ k ≤ (b : ℝ) * z ^ k := by exact_mod_cast hwZ
    have heR : (b : ℝ) * z ^ k + s = v := by exact_mod_cast heZ
    have hsR : -(s : ℝ) ≤ s.natAbs := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact neg_le_abs _
    have hs6 : M ≤ M ^ 6 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ M by linarith) (by decide : 1 ≤ 6)
    have h7 : 2 * M ^ 6 ≤ M ^ 7 := by
      rw [pow_succ M 6, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
    linarith only [hwR, heR, hsR, hsM, hvM, hs6, h7]
  push_cast
  exact max_le hxM (max_le (hyM.trans (hmono 4 (by decide)))
    (max_le (hW.trans (hmono 7 (by decide))) (hvM.trans (hmono 6 (by decide)))))

/-- Resolve all low-degree cases into the four stated families or the
uniform elementary height bound from the square-weight factorization. -/
theorem weighted_families_of_low_degree {q y x v s ε : ℤ} {b z k : ℕ}
    (hy : 0 < y) (hx : 0 < x) (hv0 : 0 < v) (hb : 1 ≤ b) (hz : 2 ≤ z)
    (hD : 0 < y ^ 2 + ε * q) (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1)
    (hv : v = ((b * z ^ k : ℕ) : ℤ) + s)
    (he : WeightedLowDegree q y x v s ε k) :
    WeightedPellFamily q y x v s ε b z k ∨
      max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤
        (2 + (q : ℝ) + (b : ℝ) + s.natAbs) ^ 9 := by
  cases he with
  | degreeZero hq hε hv1 =>
    have hxy : x ^ 2 = y ^ 2 := by rw [hq, hε, hv1] at hp; linarith
    have h := le_antisymm (le_of_sq_le_sq hxy.le hy.le) (le_of_sq_le_sq hxy.ge hx.le)
    exact Or.inl (.one hq hε hv1 h)
  | degreeOne hv' hx' => exact Or.inl (.two hv' hx')
  | degreeTwo h t hh ht hε hq hyt hvt hxt hshift =>
    have hweight : t ^ 2 - h * ((b * z ^ k : ℕ) : ℤ) = 1 + h * s := by
      rw [hv] at hvt
      linear_combination -hvt
    by_cases hzero : 1 + h * s = 0
    · exact Or.inl (.three h t hh ht hε hq hyt hweight hxt (Or.inl hzero))
    have hk := hshift.resolve_left hzero
    by_cases hsq : IsSquare (h * (b : ℤ))
    · rw [hq]
      exact Or.inr (degree_two_square_weight_height hh ht hv0 hb hz hk hyt hvt hxt hweight hzero hsq)
    · exact Or.inl (.three h t hh ht hε hq hyt hweight hxt (Or.inr ⟨hk, hsq⟩))
  | degreeFour hq hε hs hk hv' hx' =>
    obtain ⟨c, b₀, hb', hb₀⟩ := exists_sq_mul_squarefree b
    have hc : 0 < c := by by_contra! h; simp [show c = 0 by omega] at hb'; omega
    have hbZ : (b : ℤ) = (b₀ : ℤ) * (c : ℤ) ^ 2 := by
      exact_mod_cast (show b = b₀ * c ^ 2 by rw [mul_comm, hb'])
    have hb₀Z : Squarefree (b₀ : ℤ) := by simpa [← Int.squarefree_natAbs] using hb₀
    have hwe : (b₀ : ℤ) * ((c : ℤ) * z) ^ 2 = (2 * y) ^ 2 * (4 * y ^ 2 - 3) := by
      rw [hk, hs] at hv
      push_cast at hv
      rw [hbZ] at hv
      linear_combination hv' - hv
    have hy2 : 2 ≤ y := by
      by_contra! hbad
      have hy1 : y = 1 := by omega
      norm_num [hy1, hq, hε] at hD
    obtain ⟨u, hu, hcz, heu⟩ := (degree_four_auxiliary_iff hb₀Z hy2
      (by exact_mod_cast hc) (by exact_mod_cast (show 0 < z by omega))).mp hwe
    have hb₀ne : b₀ ≠ 1 := by
      intro he
      simp [he] at heu
      exact degree_four_squarefree_weight_ne_one hy2 hu heu
    have hb₀pos : 1 < (b₀ : ℤ) := by exact_mod_cast (show 1 < b₀ by have := hb₀.ne_zero; omega)
    exact Or.inl (.four b₀ c u hb₀pos hb₀Z (by exact_mod_cast hc) hu hq hε hs hk hbZ heu hcz hx')

/-- The displayed family equations imply the Pell equation. -/
theorem weighted_family_pell {q y x s ε : ℤ} {b z k : ℕ} (hq : 0 < q)
    (hε : ε = -1 ∨ ε = 1)
    (hf : WeightedPellFamily q y x |((b * z ^ k : ℕ) : ℤ) + s| s ε b z k) :
    x ^ 2 - (y ^ 2 + ε * q) * (((b * z ^ k : ℕ) : ℤ) + s) ^ 2 = 1 := by
  let w : ℤ := (b * z ^ k : ℕ)
  change WeightedPellFamily q y x |w + s| s ε b z k at hf
  change x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1
  cases hf with
  | one hq' hε' hv hx =>
    have hv2 : (w + s) ^ 2 = 1 := by rw [← sq_abs, hv, one_pow]
    rw [hq', hε', hv2, hx]
    ring
  | two hv hx =>
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
    have hs : q ^ 2 * (w + s) ^ 2 = (2 * y) ^ 2 := by rw [← sq_abs (w + s), ← mul_pow, hv]
    have h : q ^ 2 * (x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2) = q ^ 2 * 1 := by
      linear_combination (q * x + (2 * y ^ 2 + ε * q)) * hx -
        (y ^ 2 + ε * q) * hs + q ^ 2 * hε2
    exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne') h
  | three h t hh _ hε hq hy he hx _ =>
    change t ^ 2 - h * w = 1 + h * s at he
    have hv : h * (w + s) = t ^ 2 - 1 := by linarith only [he]
    rw [hq, hε]
    have hd : 4 * (y ^ 2 - h ^ 2) = h ^ 2 * (t ^ 2 - 4) := by
      linear_combination (2 * y + h * t) * hy
    have h : (4 : ℤ) * (x ^ 2 - (y ^ 2 + -1 * h ^ 2) * (w + s) ^ 2) = 4 * 1 := by
      linear_combination (2 * x + (t ^ 3 - 3 * t)) * hx -
        (w + s) ^ 2 * hd - (t ^ 2 - 4) * (h * (w + s) + t ^ 2 - 1) * hv
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h
  | four b₀ c u _ _ _ _ hq hε hs hk hb he hz hx =>
    have hW : w + s = 4 * y ^ 2 * (4 * y ^ 2 - 3) + 1 := by
      dsimp [w]
      rw [hk, hs]
      rw [hb]
      linear_combination b₀ * (c * z + 2 * y * u) * hz - 4 * y ^ 2 * he
    rw [hq, hε, hW, hx]
    ring

/-- The two small-radical bounds used in the weighted theorem have this
statement. Keeping it explicit also permits the zero-shift specialization. -/
def SmallRadicalHeightStatement (θ : ℝ) (A : ℕ) (allowed : ℤ → Prop := fun _ => True) : Prop :=
  ∀ {B : ℝ} {q y x w s ε : ℤ}, allowed s → 1 ≤ q → 1 ≤ y → 1 < x → 2 ≤ w →
      (ε = -1 ∨ ε = 1) → 0 < y ^ 2 + ε * q → 1 ≤ B →
      x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      SmallRadicalException θ q y x |w + s| s ε ∨
        max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
          (2 + (q : ℝ) + s.natAbs + B) ^ A

/-- Height and logarithmic index bounds outside the four weighted families. -/
def WeightedPellHeightStatement (A : ℝ) (allowed : ℤ → Prop := fun _ => True) : Prop :=
  ∀ {q y x s ε : ℤ} {b z k : ℕ},
      allowed s → 1 ≤ q → 1 ≤ y → 1 < x → 1 ≤ b → 2 ≤ z → 2 ≤ k →
      (ε = -1 ∨ ε = 1) → 0 < y ^ 2 + ε * q →
      (let w : ℤ := (b * z ^ k : ℕ)
       x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 →
       let v := |w + s|
       let M : ℝ := 2 + (q : ℝ) + b + s.natAbs
       ∃ (u : Pell.Solution₁ (y ^ 2 + ε * q)) (m : ℕ),
         Pell.IsFundamental u ∧ 0 < m ∧ (u ^ m).x = x ∧ (u ^ m).y = v ∧
         (WeightedPellFamily q y x v s ε b z k ∨
           (max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤ M ^ A ∧
             ((max m k : ℕ) : ℝ) ≤ A * log M)))

/-- Uniform height and logarithmic bounds for the integer Pell index and
weighted-power exponent outside the four families. -/
theorem weighted_pell_height_of_small_radical {A₂ A₃ : ℕ} {allowed : ℤ → Prop}
    (h₂ : SmallRadicalHeightStatement (1 / 2) A₂ allowed)
    (h₃ : SmallRadicalHeightStatement (1 / 3) A₃ allowed) :
    ∃ A : ℝ, WeightedPellHeightStatement A allowed := by
  let H := max 9 (max A₂ A₃)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let A : ℝ := max (H : ℝ) (((H : ℝ) + 1) / log 2)
  refine ⟨A, ?_⟩
  intro q y x s ε b z k hsAllowed hq hy hx hb hz hk hε hD w hp v M
  have hw : 2 ≤ w := by
    have hz' : 2 ≤ z ^ k := by
      exact hz.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega))
    have hh := hz'.trans (le_mul_of_one_le_left (Nat.zero_le (z ^ k)) hb)
    change (2 : ℤ) ≤ ((b * z ^ k : ℕ) : ℤ)
    exact_mod_cast hh
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsR : (0 : ℝ) ≤ s.natAbs := by positivity
  have hM : 2 ≤ M := by dsimp [M]; linarith
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hv : 0 < v := abs_pos.mpr (shift_ne_zero_of_pell hx hp)
  have hpv : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1 := by simpa [v, sq_abs] using hp
  obtain ⟨u, m, hu, hm, hxm, hvm, hmlog⟩ := pell_index_log_bound hD hx hv hpv
  refine ⟨u, m, hu, hm, hxm, hvm, ?_⟩
  have hpow (j : ℕ) (hj : j ≤ H) : M ^ j ≤ M ^ H := pow_le_pow_right₀ hM1 hj
  have hzw : ((z ^ k : ℕ) : ℝ) ≤ w := by
    change ((z ^ k : ℕ) : ℝ) ≤ ((b * z ^ k : ℕ) : ℝ)
    exact_mod_cast (show z ^ k ≤ b * z ^ k from le_mul_of_one_le_left (Nat.zero_le _) hb)
  have hconvert {L : ℕ} (hL : L ≤ H)
      (h : max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (v : ℝ))) ≤ M ^ L) :
      max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤ M ^ H := by
    have hc := (max_le_iff.mp h).2
    exact (max_le (max_le_iff.mp h).1 (max_le (max_le_iff.mp hc).1
      (max_le (hzw.trans (max_le_iff.mp (max_le_iff.mp hc).2).1)
        (max_le_iff.mp (max_le_iff.mp hc).2).2))).trans (hpow L hL)
  have hMv : M = 2 + (q : ℝ) + (s.natAbs : ℝ) + b := by dsimp [M]; ring
  have hout : WeightedPellFamily q y x v s ε b z k ∨
      max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤ M ^ H := by
    by_cases hneg : w + s < 0
    · rcases negative_shift_height hq hy hx hw hε hneg hbR hp with he | hbnd
      · exact Or.inl (.one he.1 he.2.1 (by simpa [v, abs_of_neg hneg] using he.2.2.1) he.2.2.2)
      · exact Or.inr (hconvert (L := 4) (by dsimp [H]; omega)
          (by simpa [v, abs_of_neg hneg, hMv] using hbnd))
    have hvw : v = w + s := abs_of_nonneg (le_of_not_gt hneg)
    let θ : ℝ := if k = 2 then 1 / 2 else 1 / 3
    have hrad (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
        ((radical w.natAbs : ℕ) : ℝ) ≤ (b : ℝ) * (w : ℝ) ^ (1 / (j : ℝ)) := by
      change ((radical ((b * z ^ k : ℕ) : ℤ).natAbs : ℕ) : ℝ) ≤ _
      rw [Int.natAbs_natCast]
      exact weighted_power_radical_le_rpow hb (by omega) hj hjk
    have hsmall : SmallRadicalException θ q y x v s ε ∨
        max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ))) ≤ M ^ H := by
      by_cases hk2 : k = 2
      · rcases h₂ hsAllowed hq hy hx hw hε hD hbR hp (by simpa using hrad 2 (by decide) hk) with he | hbnd
        · exact Or.inl (by simpa [θ, hk2, v] using he)
        · exact Or.inr (hconvert (L := A₂) ((le_max_left A₂ A₃).trans (le_max_right 9 _))
            (by simpa [hMv, v] using hbnd))
      · rcases h₃ hsAllowed hq hy hx hw hε hD hbR hp (by simpa using hrad 3 (by decide) (by omega)) with he | hbnd
        · exact Or.inl (by simpa [θ, hk2, v] using he)
        · exact Or.inr (hconvert (L := A₃) ((le_max_right A₂ A₃).trans (le_max_right 9 _))
            (by simpa [hMv, v] using hbnd))
    rcases hsmall with he | hbnd
    · have hlow := weighted_low_degree_of_small_radical_exception (by omega : 0 < q)
        (by omega : 0 < y) (by omega : 0 < x) hD hε hpv he
      rcases weighted_families_of_low_degree (by omega : 0 < y) (by omega : 0 < x)
        hv hb hz hD hpv hvw hlow with hfam | hbnd
      · exact Or.inl hfam
      · exact Or.inr (hbnd.trans (hpow 9 (le_max_left ..)))
    · exact Or.inr hbnd
  rcases hout with hfam | hbnd
  · exact Or.inl hfam
  right
  have hHA : (H : ℝ) ≤ A := le_max_left ..
  refine ⟨hbnd.trans ?_, ?_⟩
  · rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hM1 hHA
  · have hxM := (max_le_iff.mp hbnd).1
    have hzM := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hbnd).2).2).1
    have hxlog := log_le_log (show (0 : ℝ) < x by exact_mod_cast (show 0 < x by omega)) hxM
    have hz0 : (0 : ℝ) < ((z ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < z ^ k from pow_pos (by omega) _)
    have hzlog := log_le_log hz0 hzM
    rw [log_pow] at hxlog
    rw [Nat.cast_pow, log_pow, log_pow] at hzlog
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by exact_mod_cast (show x ≠ 0 by omega))] at hmlog
    have hzle : log 2 ≤ log (z : ℝ) := log_le_log (by norm_num)
      (by exact_mod_cast hz)
    have hklog := (mul_le_mul_of_nonneg_left hzle (Nat.cast_nonneg (α := ℝ) k)).trans hzlog
    have hlogM := log_nonneg hM1
    have h2M := log_le_log (by norm_num : (0 : ℝ) < 2) hM
    have hfinal : ((H : ℝ) + 1) * log M ≤ A * log 2 * log M := by
      have hh := mul_le_mul_of_nonneg_right
        (le_max_right (H : ℝ) (((H : ℝ) + 1) / log 2)) hlog2.le
      rw [div_mul_cancel₀ _ hlog2.ne'] at hh
      exact mul_le_mul_of_nonneg_right hh hlogM
    rw [Nat.cast_max]
    apply max_le
    · apply le_of_mul_le_mul_right _ hlog2
      linarith only [hmlog, hxlog, h2M, hfinal]
    · apply le_of_mul_le_mul_right _ hlog2
      linarith only [hklog, hlogM, hfinal]

/-- Theorem 1 under the manuscript's two moving-form estimates. -/
theorem weighted_pell_height {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hq₂ : RadicalQuarticEstimate ((1 - 1 / 2) / 2) C₂)
    (hq₃ : RadicalQuarticEstimate ((1 - 1 / 3) / 2) C₃)
    (hMoving : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ SquarefreeMovingEstimate r η c) :
    ∃ A : ℝ, WeightedPellHeightStatement A := by
  obtain ⟨A₂, h₂⟩ := small_radical_height (by norm_num) (by norm_num) hC₂ hq₂ hMoving
  obtain ⟨A₃, h₃⟩ := small_radical_height (by norm_num) (by norm_num) hC₃ hq₃ hMoving
  apply weighted_pell_height_of_small_radical (A₂ := A₂) (A₃ := A₃)
  · intro B q y x w s ε _
    exact h₂ (B := B) (q := q) (y := y) (x := x) (w := w) (s := s) (ε := ε)
  · intro B q y x w s ε _
    exact h₃ (B := B) (q := q) (y := y) (x := x) (w := w) (s := s) (ε := ε)

/-- Solutions outside the four named families, with both signs and all
exponents included in the same set. -/
def weightedPellExceptions (q s : ℤ) (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℤ) :=
  {p |
      let (x, y, z, k, ε) := p
      let w : ℤ := (b * z ^ k : ℕ)
      1 < x ∧ 1 ≤ y ∧ 2 ≤ z ∧ 2 ≤ k ∧ (ε = -1 ∨ ε = 1) ∧
        0 < y ^ 2 + ε * q ∧ x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 ∧
        ¬ WeightedPellFamily q y x |w + s| s ε b z k}

/-- The uniform bounds imply joint finiteness in the sign and exponent for
fixed offset, weight, and shift. -/
theorem weighted_pell_finite_of_height {A : ℝ} {allowed : ℤ → Prop}
    (hheight : WeightedPellHeightStatement A allowed)
    {q s : ℤ} {b : ℕ} (hs : allowed s) (hq : 1 ≤ q) (hb : 1 ≤ b) :
    (weightedPellExceptions q s b).Finite := by
  let M : ℝ := 2 + (q : ℝ) + b + s.natAbs
  obtain ⟨L, hL⟩ := exists_nat_ge (max (M ^ A) (A * log M))
  have hbox := (Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
    ((Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
      ((Set.finite_Icc (2 : ℕ) L).prod
        ((Set.finite_Icc (2 : ℕ) L).prod (Set.finite_Icc (-1 : ℤ) 1))))
  apply hbox.subset
  rintro ⟨x, y, z, k, ε⟩ ⟨hx, hy, hz, hk, hε, hD, hp, hn⟩
  obtain ⟨u, m, hu, hm, hxm, hvm, he⟩ := hheight hs hq hy hx hb hz hk hε hD hp
  have ⟨hh, hklog⟩ := he.resolve_left hn
  have hM : M ^ A ≤ (L : ℝ) := (le_max_left _ _).trans hL
  have hlog : A * log M ≤ (L : ℝ) := (le_max_right _ _).trans hL
  have hxL : x ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp hh).1.trans hM
  have hyL : y ≤ (L : ℤ) := by
    exact_mod_cast (max_le_iff.mp (max_le_iff.mp hh).2).1.trans hM
  have hzL : z ≤ L := by
    have hzpow : z ≤ z ^ k := by
      simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega)
    exact hzpow.trans (by exact_mod_cast (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hh).2).2).1.trans hM)
  have hkL : k ≤ L := by exact_mod_cast ((Nat.cast_le.mpr (le_max_right m k)).trans hklog).trans hlog
  have hεI : ε ∈ Set.Icc (-1 : ℤ) 1 := by
    rcases hε with he | he <;> rw [he] <;> decide
  exact ⟨⟨by omega, hxL⟩, ⟨hy, hyL⟩, ⟨hz, hzL⟩, ⟨hk, hkL⟩, hεI⟩

/-- The two explicit nondegeneracy assertions in the weighted theorem. -/
theorem weighted_pell_pos_nonsquare {D x w s : ℤ}
    (hD : 0 < D) (hx : 1 < x) (hp : x ^ 2 - D * (w + s) ^ 2 = 1) :
    0 < |w + s| ∧ ¬ IsSquare D := by
  have hv := shift_ne_zero_of_pell hx hp
  exact ⟨abs_pos.mpr hv, (Pell.exists_iff_not_isSquare hD).mp ⟨x, w + s, hp, hv⟩⟩

/-- The positive fundamental indices in the weighted theorem refer to a
unique fundamental unit and a unique exponent. -/
theorem pell_fundamental_index_unique {D : ℤ} {u u' : Pell.Solution₁ D} {m m' : ℕ}
    (hu : Pell.IsFundamental u) (hu' : Pell.IsFundamental u')
    (hy : (u ^ m).y = (u' ^ m').y) : u = u' ∧ m = m' := by
  have he := hu.subsingleton hu'
  subst u'
  refine ⟨rfl, ?_⟩
  have hy' : (u ^ (m : ℤ)).y = (u ^ (m' : ℤ)).y := by simpa only [zpow_natCast] using hy
  exact_mod_cast hu.y_strictMono.injective hy'

/-- Joint finiteness and the uniform bounds, with the two nondegeneracy
assertions and the fundamental index provided for every solution. -/
def WeightedPellTheorem (allowed : ℤ → Prop := fun _ => True) : Prop :=
  (∃ A : ℝ, WeightedPellHeightStatement A allowed) ∧
    (∀ {q s : ℤ} {b : ℕ}, allowed s → 1 ≤ q → 1 ≤ b → (weightedPellExceptions q s b).Finite) ∧
    ∀ {D x w s : ℤ}, 0 < D → 1 < x → x ^ 2 - D * (w + s) ^ 2 = 1 →
      0 < |w + s| ∧ ¬ IsSquare D

theorem weighted_pell_theorem_of_height {allowed : ℤ → Prop}
    (h : ∃ A : ℝ, WeightedPellHeightStatement A allowed) : WeightedPellTheorem allowed := by
  obtain ⟨A, hA⟩ := h
  exact ⟨⟨A, hA⟩, fun hs hq hb => weighted_pell_finite_of_height hA hs hq hb,
    fun hD hx hp => weighted_pell_pos_nonsquare hD hx hp⟩

end HaiWalsh
