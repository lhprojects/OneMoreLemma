import OML.HaiWalsh.WeightedPellFamilies
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Specializations of the height theorems in the applications section. -/

namespace HaiWalsh

open Real UniqueFactorizationMonoid

/-- The two families for unit offset and weight in Section 7. -/
def UnitOffsetFamily (x y v s ε : ℤ) (z k : ℕ) : Prop :=
  (v = 2 * y ∧ x = 2 * y ^ 2 + ε) ∨
    (ε = -1 ∧ s = -1 ∧ (z : ℤ) ^ k = 4 * y ^ 2 ∧ x = 4 * y ^ 3 - 3 * y)

/-- The two remaining families at unit offset and weight, for either sign of
the discriminant offset and either unit shift. -/
theorem unit_offset_weighted_height {A : ℝ} (hheight : WeightedPellHeightStatement A)
    {x y s ε : ℤ} {z k : ℕ} (hx : 1 < x) (hy : 1 ≤ y) (hz : 2 ≤ z) (hk : 2 ≤ k)
    (hs : s = -1 ∨ s = 1) (hε : ε = -1 ∨ ε = 1) (hD : 0 < y ^ 2 + ε)
    (hp : x ^ 2 - (y ^ 2 + ε) * ((z : ℤ) ^ k + s) ^ 2 = 1) :
    ∃ (u : Pell.Solution₁ (y ^ 2 + ε * 1)) (m : ℕ),
      Pell.IsFundamental u ∧ 0 < m ∧ (u ^ m).x = x ∧ (u ^ m).y = (z : ℤ) ^ k + s ∧
        (UnitOffsetFamily x y ((z : ℤ) ^ k + s) s ε z k ∨
          (max (x : ℝ) (max (y : ℝ) (max ((z ^ k : ℕ) : ℝ) (((z : ℤ) ^ k + s : ℤ) : ℝ))) ≤ 5 ^ A ∧
            ((max m k : ℕ) : ℝ) ≤ A * log 5)) := by
  have hz4 : 4 ≤ z ^ k := by
    have h := pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℕ)) hz 2
    exact h.trans (pow_le_pow_right₀ (show 1 ≤ z by omega) hk)
  have hzZ : (4 : ℤ) ≤ (z : ℤ) ^ k := by exact_mod_cast hz4
  have hv : 3 ≤ (z : ℤ) ^ k + s := by omega
  have hsabs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
  obtain ⟨u, m, hu, hm, hxm, hym, hbound⟩ :=
    hheight (q := 1) (b := 1) (z := z) (k := k) trivial le_rfl hy hx le_rfl hz hk hε
      (by simpa using hD) (by simpa using hp)
  simp only [one_mul, Nat.cast_pow, abs_of_nonneg (show 0 ≤ (z : ℤ) ^ k + s by omega),
    hsabs, Nat.cast_one, Int.cast_one] at hym hbound
  refine ⟨u, m, hu, hm, hxm, hym, ?_⟩
  rcases hbound with hf | hb
  · left
    unfold UnitOffsetFamily
    cases hf with
    | one _ _ h _ => omega
    | two h₁ h₂ =>
      left
      simpa using And.intro h₁ h₂
    | three h t hh _ hε hq hty heq htx hc =>
      have hh1 : h = 1 := by nlinarith only [hq, hh, sq_nonneg (h - 1)]
      subst h
      have hsq : IsSquare ((1 : ℤ) * (1 : ℕ)) := ⟨1, by decide⟩
      have hs' := hc.resolve_right fun h => h.2 hsq
      have ht : t = 2 * y := by simpa [mul_comm] using hty.symm
      subst t
      simp only [one_mul, Nat.cast_pow] at heq hs'
      right
      exact ⟨hε, by omega, by nlinarith only [heq, hs'], by nlinarith only [htx]⟩
    | four b₀ c _ hb₀ _ hc _ _ _ _ _ h _ _ _ =>
      have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ c ^ 2 by
        nlinarith only [show 1 ≤ c by omega, sq_nonneg (c - 1)]) (show 0 ≤ b₀ by omega)
      norm_num at h
      linarith only [h, hb₀, hprod]
  · right
    norm_num at hb ⊢
    exact hb

/-- The non-elementary unit-offset solutions are jointly finite in the
discriminant sign, the shift sign, and the exponent. -/
theorem unit_offset_weighted_finite {A : ℝ} (hheight : WeightedPellHeightStatement A) :
    {p : ℤ × ℤ × ℕ × ℕ × ℤ × ℤ |
      let (x, y, z, k, s, ε) := p
      let v := (z : ℤ) ^ k + s
      1 < x ∧ 1 ≤ y ∧ 2 ≤ z ∧ 2 ≤ k ∧ (s = -1 ∨ s = 1) ∧ (ε = -1 ∨ ε = 1) ∧
        0 < y ^ 2 + ε ∧ x ^ 2 - (y ^ 2 + ε) * v ^ 2 = 1 ∧
        ¬ UnitOffsetFamily x y v s ε z k}.Finite := by
  obtain ⟨L, hL⟩ := exists_nat_ge (max ((5 : ℝ) ^ A) (A * log 5))
  let signs := Set.Icc (-1 : ℤ) 1
  have hsfinite : signs.Finite := Set.finite_Icc _ _
  apply ((Set.finite_Icc (2 : ℤ) (L : ℤ)).prod ((Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
    ((Set.finite_Icc (2 : ℕ) L).prod ((Set.finite_Icc (2 : ℕ) L).prod
      (hsfinite.prod hsfinite))))).subset
  rintro ⟨x, y, z, k, s, ε⟩ ⟨hx, hy, hz, hk, hs, hε, hD, hp, hn⟩
  obtain ⟨u, m, _, _, _, _, he⟩ := unit_offset_weighted_height hheight hx hy hz hk hs hε hD hp
  have ⟨hh, hm⟩ := he.resolve_left hn
  have hHeight : (5 : ℝ) ^ A ≤ L := (le_max_left ..).trans hL
  have hIndex : A * log 5 ≤ L := (le_max_right ..).trans hL
  have hxL : x ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp hh).1.trans hHeight
  have hyL : y ≤ (L : ℤ) := by
    exact_mod_cast (max_le_iff.mp (max_le_iff.mp hh).2).1.trans hHeight
  have hzL : z ^ k ≤ L := by
    exact_mod_cast (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hh).2).2).1.trans hHeight
  have hzpow : z ≤ z ^ k := by
    simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega)
  have hkL : k ≤ L := by
    exact_mod_cast ((Nat.cast_le.mpr (le_max_right m k)).trans hm).trans hIndex
  have hs' : s ∈ signs := by rcases hs with rfl | rfl <;> decide
  have hε' : ε ∈ signs := by rcases hε with rfl | rfl <;> decide
  exact ⟨⟨show 2 ≤ x by omega, hxL⟩, ⟨hy, hyL⟩, ⟨hz, hzpow.trans hzL⟩, ⟨hk, hkL⟩, hs', hε'⟩

/-- At height parameter one, the positive shift gives the elementary solution. -/
theorem haiWalsh_at_one {x y s : ℤ} (h : IsSolution x y 1 s) :
    x = 3 ∧ y = 1 ∧ s = 1 := by
  obtain ⟨hx, hy, _, hs, hp⟩ := h
  rcases hs with rfl | rfl
  · norm_num at hp
    nlinarith only [hp, sq_nonneg (x - 1), show 2 ≤ x by omega]
  · have hh : (x - 2 * y) * (x + 2 * y) = 5 := by norm_num at hp; nlinarith only [hp]
    have hpos : 0 < x + 2 * y := by omega
    have hsmall : 0 < x - 2 * y := pos_of_mul_pos_left (by rw [hh]; decide) hpos.le
    have hle : x + 2 * y ≤ 5 := by
      exact (le_mul_of_one_le_left hpos.le (show 1 ≤ x - 2 * y by omega)).trans_eq hh
    omega

/-- The non-elementary solutions of the original Hai–Walsh equation are
jointly finite in the two allowed shifts. -/
theorem haiWalsh_finite_from_weighted_height {A : ℝ} (hheight : WeightedPellHeightStatement A) :
    exceptional.Finite := by
  obtain ⟨L, hL⟩ := exists_nat_ge ((5 : ℝ) ^ A)
  apply ((Set.finite_Icc (2 : ℤ) (L : ℤ)).prod ((Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
    ((Set.finite_Icc (2 : ℤ) (L : ℤ)).prod (Set.finite_Icc (-1 : ℤ) 1)))).subset
  rintro ⟨x, y, z, s⟩ ⟨⟨hx, hy, hz, hs, hp⟩, hn⟩
  simp only at hx hy hz hs hp
  change z ^ 2 + s ≠ 2 * y at hn
  have hz2 : 2 ≤ z := by
    by_contra! hbad
    have hz1 : z = 1 := by omega
    subst z
    have ⟨_, hy', hs'⟩ := haiWalsh_at_one ⟨hx, hy, by decide, hs, hp⟩
    exact hn (by rw [hy', hs']; decide)
  have hzN : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have hzN2 : 2 ≤ z.toNat := by omega
  have hp' : x ^ 2 - (y ^ 2 + 1) * ((z.toNat : ℤ) ^ 2 + s) ^ 2 = 1 := by
    rw [hzN]
    linarith only [hp]
  obtain ⟨u, m, _, _, _, _, he⟩ := unit_offset_weighted_height hheight (z := z.toNat) (k := 2)
    hx (by omega) hzN2 le_rfl hs (Or.inr rfl) (by positivity) hp'
  rcases he with (⟨h, _⟩ | ⟨h, _⟩) | ⟨hbound, _⟩
  · exact (hn (by simpa [hzN] using h)).elim
  · norm_num at h
  · have hxL : x ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp hbound).1.trans hL
    have hyL : y ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp (max_le_iff.mp hbound).2).1.trans hL
    have hzL : z.toNat ^ 2 ≤ L := by
      exact_mod_cast (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hbound).2).2).1.trans hL
    have hzpow : z.toNat ≤ z.toNat ^ 2 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ z.toNat by omega) (by decide : 1 ≤ 2)
    have hz' := hzpow.trans hzL
    have hzL' : z ≤ (L : ℤ) := by omega
    have hsI : s ∈ Set.Icc (-1 : ℤ) 1 := by rcases hs with rfl | rfl <;> decide
    exact ⟨⟨show 2 ≤ x by omega, hxL⟩, ⟨show 1 ≤ y by omega, hyL⟩, ⟨hz2, hzL'⟩, hsI⟩

open Polynomial Polynomial.Chebyshev

/-- At the negative unit offset, any of the four exceptional families has
integer Pell index at most five. -/
theorem minus_unit_index_le_five_of_family {x y s : ℤ} {b z k m : ℕ}
    (hy : 2 ≤ y) (hs : s = -1 ∨ s = 1) (hb : 1 ≤ b) (hz : 2 ≤ z) (hk : 2 ≤ k)
    {u : Pell.Solution₁ (y ^ 2 - 1)} (hu : Pell.IsFundamental u)
    (hvm : (u ^ m).y = |((b * z ^ k : ℕ) : ℤ) + s|)
    (hfamily : WeightedPellFamily 1 y x |((b * z ^ k : ℕ) : ℤ) + s| s (-1) b z k) :
    m ≤ 5 := by
  let w : ℤ := (b * z ^ k : ℕ)
  let v : ℤ := |w + s|
  have hz4 : 4 ≤ z ^ k :=
    (pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℕ)) hz 2).trans
      (pow_le_pow_right₀ (show 1 ≤ z by omega) hk)
  have hw4 : (4 : ℤ) ≤ w := by
    change (4 : ℤ) ≤ ((b * z ^ k : ℕ) : ℤ)
    exact_mod_cast hz4.trans (le_mul_of_one_le_left (Nat.zero_le (z ^ k)) hb)
  have hv : v = w + s := abs_of_nonneg (by omega)
  have hu' := MinusCubic.unit_isFundamental hy
  have he : u = MinusCubic.unit y := hu.subsingleton hu'
  have hu₄ : (U ℤ 4).eval y = 16 * y ^ 4 - 12 * y ^ 2 + 1 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, U_add_two,
      show (2 : ℤ) + 1 = 1 + 2 by norm_num, U_add_two,
      show (1 : ℤ) + 1 = 2 by norm_num, U_two, U_one]
    simp
    ring
  have hy2 : 4 ≤ y ^ 2 := by nlinarith only [hy, sq_nonneg (y - 2)]
  have hv₄ : v ≤ (U ℤ 4).eval y := by
    rw [hu₄]
    change WeightedPellFamily 1 y x v s (-1) b z k at hfamily
    have hg := mul_nonneg (show 0 ≤ y ^ 2 - 4 by omega) (sq_nonneg y)
    cases hfamily with
    | one _ _ h _ => nlinarith only [h, hg, hy2]
    | two h _ =>
      norm_num at h
      nlinarith only [h, hg, hy2, sq_nonneg (y - 1), hy]
    | three h t hh _ _ hq hty hEq _ _ =>
      have hh1 : h = 1 := by nlinarith only [hq, hh, sq_nonneg (h - 1)]
      subst h
      have ht : t = 2 * y := by omega
      change t ^ 2 - (1 : ℤ) * w = 1 + (1 : ℤ) * s at hEq
      rw [hv, ht] at *
      nlinarith only [hEq, hg, hy2]
    | four b₀ c u _ _ _ _ _ _ hs' hk' hb' hEq hz' _ =>
      have hw' : w = 4 * y ^ 2 * (4 * y ^ 2 - 3) := by
        dsimp [w]
        rw [hk']
        rw [hb', mul_assoc, ← mul_pow, hz']
        linear_combination -(4 * y ^ 2) * hEq
      rw [hv, hw', hs']
      ring_nf
      exact le_rfl
  have hvm' : (MinusCubic.unit y ^ m).y = v := by
    simpa [he, v, w] using hvm
  have h5 : (MinusCubic.unit y ^ (5 : ℕ)).y = (U ℤ 4).eval y := by
    simpa using MinusCubic.pow_coeff y 4
  have hCompare : (MinusCubic.unit y ^ (m : ℤ)).y ≤
      (MinusCubic.unit y ^ ((5 : ℕ) : ℤ)).y := by
    simpa only [zpow_natCast, hvm', h5] using hv₄
  have hm := hu'.y_strictMono.le_iff_le.mp hCompare
  exact_mod_cast hm

/-- The uniform index bound in the negative unit-offset, quadratic,
unit-shift subfamily. It also holds for odd weights. -/
theorem minus_unit_square_index_bound {A : ℝ} (hheight : WeightedPellHeightStatement A)
    {x y s : ℤ} {b z : ℕ} (hx : 1 < x) (hy : 2 ≤ y) (hb : 1 ≤ b) (hz : 2 ≤ z)
    (hs : s = -1 ∨ s = 1)
    (hp : x ^ 2 - (y ^ 2 - 1) * (((b * z ^ 2 : ℕ) : ℤ) + s) ^ 2 = 1) :
    ∃ (u : Pell.Solution₁ (y ^ 2 - 1)) (m : ℕ),
      Pell.IsFundamental u ∧ 0 < m ∧ (u ^ m).x = x ∧
        (u ^ m).y = |((b * z ^ 2 : ℕ) : ℤ) + s| ∧
        (m : ℝ) ≤ max A 5 * log (b + 4) := by
  have hD : 0 < y ^ 2 - 1 := by nlinarith only [hy, sq_nonneg (y - 2)]
  have h := hheight (q := 1) (ε := -1) (b := b) (z := z) (k := 2) trivial le_rfl
      (by omega : 1 ≤ y) hx hb hz le_rfl (Or.inl rfl)
        (by simpa [sub_eq_add_neg] using hD) (by simpa [sub_eq_add_neg] using hp)
  rw [show y ^ 2 + (-1 : ℤ) * 1 = y ^ 2 - 1 by ring] at h
  obtain ⟨u, m, hu, hm, hxm, hym, hbound⟩ := h
  have hsabs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
  refine ⟨u, m, hu, hm, hxm, hym, ?_⟩
  have hlog : 0 ≤ log ((b : ℝ) + 4) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
  rcases hbound with hf | ⟨_, hi⟩
  · have hm5 := minus_unit_index_le_five_of_family hy hs hb hz le_rfl hu hym hf
    have hlog1 : 1 ≤ log ((b : ℝ) + 4) := by
      rw [← log_exp 1]
      exact log_le_log (exp_pos _) ((Real.exp_one_lt_d9.le.trans (by
        have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
        linarith)))
    calc
      (m : ℝ) ≤ 5 := by exact_mod_cast hm5
      _ ≤ 5 * log ((b : ℝ) + 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hlog
  · have heq : (2 : ℝ) + (1 : ℤ) + b + (s.natAbs : ℝ) = b + 4 := by rw [hsabs]; push_cast; ring
    rw [heq] at hi
    have hmle : (m : ℝ) ≤ (max m 2 : ℕ) := by exact_mod_cast le_max_left m 2
    exact (hmle.trans hi).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hlog)

/-- A powerful positive natural number has radical at most its square root. -/
theorem powerful_radical_le_sqrt {n : ℕ} (hn : 0 < n)
    (hpowerful : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    ((radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hr0 := (Nat.radical_pos n).ne'
  have hdiv : radical n ^ 2 ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hr0) hn.ne').mp
    rw [Nat.factorization_pow]
    intro p
    have h₁ := (Nat.squarefree_iff_factorization_le_one hr0).mp
      (squarefree_radical (a := n)) p
    change 2 * (radical n).factorization p ≤ n.factorization p
    by_cases h : (radical n).factorization p = 0
    · simp [h]
    · have hprime : p.Prime := by
        by_contra hp
        exact h (Nat.factorization_eq_zero_of_not_prime _ hp)
      have hdvd : p ∣ n := (Nat.dvd_of_factorization_pos h).trans radical_dvd_self
      have htwo := (hprime.pow_dvd_iff_le_factorization hn.ne').mp (hpowerful p hprime hdvd)
      omega
  rw [← Real.sqrt_eq_rpow]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast Nat.le_of_dvd hn hdiv

/-- The small-radical theorem specialized to a powerful value. -/
theorem powerful_value_height {A : ℕ} {allowed : ℤ → Prop}
    (hheight : SmallRadicalHeightStatement (1 / 2) A allowed)
    {q y x w s ε : ℤ} (hs : allowed s) (hq : 1 ≤ q) (hy : 1 ≤ y) (hx : 1 < x)
    (hw : 2 ≤ w) (hε : ε = -1 ∨ ε = 1) (hD : 0 < y ^ 2 + ε * q)
    (hp : x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1)
    (hpowerful : ∀ p : ℕ, p.Prime → p ∣ w.natAbs → p ^ 2 ∣ w.natAbs) :
    SmallRadicalException (1 / 2) q y x |w + s| s ε ∨
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
        (3 + (q : ℝ) + s.natAbs) ^ A := by
  have hr := powerful_radical_le_sqrt (Int.natAbs_pos.mpr (by omega : w ≠ 0)) hpowerful
  have hwcast : (w.natAbs : ℝ) = (w : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (show 0 ≤ w by omega)]
  rw [hwcast] at hr
  have hbase : 2 + (q : ℝ) + s.natAbs + 1 = 3 + (q : ℝ) + s.natAbs := by ring
  rw [← hbase]
  exact hheight hs hq hy hx hw hε hD (le_refl (1 : ℝ)) hp (by simpa using hr)

/-- The fixed-discriminant application, including the first-index family. -/
theorem fixed_discriminant_height {A : ℝ} (hheight : WeightedPellHeightStatement A)
    {D x s : ℤ} {b z k : ℕ} (hD : 2 ≤ D) (hx : 1 < x) (hb : 1 ≤ b) (hz : 2 ≤ z)
    (hk : 2 ≤ k) (hp : x ^ 2 - D * (((b * z ^ k : ℕ) : ℤ) + s) ^ 2 = 1) :
    max (x : ℝ) (max ((z ^ k : ℕ) : ℝ) (|((b * z ^ k : ℕ) : ℤ) + s| : ℤ)) ≤
      (2 + (D : ℝ) + b + s.natAbs) ^ max A 2 := by
  let M : ℝ := 2 + (D : ℝ) + b + s.natAbs
  let M' : ℝ := 2 + ((D - 1 : ℤ) : ℝ) + b + s.natAbs
  let w : ℤ := (b * z ^ k : ℕ)
  let v : ℤ := |w + s|
  have hD' : (1 : ℤ) ^ 2 + 1 * (D - 1) = D := by ring
  have hp' : x ^ 2 - ((1 : ℤ) ^ 2 + 1 * (D - 1)) * (w + s) ^ 2 = 1 := by rw [hD']; exact hp
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hM' : (1 : ℝ) ≤ M' := by
    dsimp [M']; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hle : M' ≤ M := by dsimp [M, M']; push_cast; linarith
  obtain ⟨_, _, _, _, _, _, hf | ⟨hh, _⟩⟩ :=
    hheight (q := D - 1) (y := 1) (ε := 1) trivial (by omega) le_rfl hx hb hz hk
      (Or.inr rfl) (by rw [hD']; omega) hp'
  · have hvD : (D - 1) * v = 2 := by
      cases hf with
      | one _ h _ _ => omega
      | two h _ => simpa [v, w] using h
      | three _ _ _ _ h _ _ _ _ _ => omega
      | four _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => omega
    have hv2 : v ≤ 2 := by
      have hv0 : 0 ≤ v := abs_nonneg _
      have h := le_mul_of_one_le_left hv0 (show 1 ≤ D - 1 by omega)
      linarith
    have hwz : (z : ℤ) ^ k ≤ w := by
      change (z : ℤ) ^ k ≤ ((b * z ^ k : ℕ) : ℤ)
      exact_mod_cast (show z ^ k ≤ b * z ^ k from le_mul_of_one_le_left (Nat.zero_le _) hb)
    have hwv : w ≤ v + s.natAbs := by
      have h₁ : w + s ≤ v := le_abs_self _
      have h₂ : -s ≤ (s.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
      omega
    have hxp : x ^ 2 - D * v ^ 2 = 1 := by change x ^ 2 - D * |w + s| ^ 2 = 1; rwa [sq_abs]
    have hxL : x ≤ 1 + 2 * D := by
      have hvSq := pow_le_pow_left₀ (abs_nonneg (w + s)) hv2 2
      have hDmul := mul_le_mul_of_nonneg_left hvSq (show 0 ≤ D by omega)
      apply le_of_sq_le_sq _ (by omega)
      nlinarith only [hxp, hDmul, sq_nonneg (D - 1), hD]
    have hMD : (D : ℝ) + 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) s.natAbs]
    have hxR : (x : ℝ) ≤ 1 + 2 * (D : ℝ) := by exact_mod_cast hxL
    have hzR : ((z ^ k : ℕ) : ℝ) ≤ 2 + s.natAbs := by
      have hzL : (z : ℤ) ^ k ≤ 2 + s.natAbs := by linarith
      exact_mod_cast hzL
    have hs : (2 : ℝ) + s.natAbs ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hM2 : M ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 1)]
    have hvR : (v : ℝ) ≤ 2 := by exact_mod_cast hv2
    have hxM : (x : ℝ) ≤ M ^ 2 := by nlinarith only [hxR, hMD, sq_nonneg (M - 1)]
    refine (max_le hxM (max_le ((hzR.trans hs).trans hM2) (hvR.trans (hM.trans hM2)))).trans ?_
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith) (le_max_right A (2 : ℝ))
  · have h' : max (x : ℝ) (max ((z ^ k : ℕ) : ℝ) (v : ℝ)) ≤ M' ^ A := by
      have h₁ := max_le_iff.mp hh
      exact max_le h₁.1 (max_le_iff.mp h₁.2).2
    refine h'.trans ?_
    exact (rpow_le_rpow_of_exponent_le hM' (le_max_left ..)).trans
      (rpow_le_rpow (by linarith) hle (le_trans (by norm_num) (le_max_right ..)))

/-- For a fixed discriminant, weight, and shift the solutions are jointly
finite in the base and exponent. -/
theorem fixed_discriminant_finite {A : ℝ} (hheight : WeightedPellHeightStatement A)
    {D s : ℤ} {b : ℕ} (hD : 2 ≤ D) (hb : 1 ≤ b) :
    {p : ℤ × ℕ × ℕ |
      let (x, z, k) := p
      1 < x ∧ 2 ≤ z ∧ 2 ≤ k ∧ x ^ 2 - D * (((b * z ^ k : ℕ) : ℤ) + s) ^ 2 = 1}.Finite := by
  obtain ⟨L, hL⟩ := exists_nat_ge ((2 + (D : ℝ) + b + s.natAbs) ^ max A 2)
  apply ((Set.finite_Icc (2 : ℤ) (L : ℤ)).prod
    ((Set.finite_Icc (2 : ℕ) L).prod (Set.finite_Icc (2 : ℕ) L))).subset
  rintro ⟨x, z, k⟩ ⟨hx, hz, hk, hp⟩
  have h := fixed_discriminant_height hheight hD hx hb hz hk hp
  have hxL : x ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp h).1.trans hL
  have hzL : z ^ k ≤ L := by
    exact_mod_cast (max_le_iff.mp (max_le_iff.mp h).2).1.trans hL
  have hzpow : z ≤ z ^ k := by
    simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega)
  have hkpow : k ≤ z ^ k :=
    (Nat.lt_two_pow_self (n := k)).le.trans (pow_le_pow_left₀ (Nat.zero_le 2) hz k)
  exact ⟨⟨show 2 ≤ x by omega, hxL⟩, ⟨hz, hzpow.trans hzL⟩, ⟨hk, hkpow.trans hzL⟩⟩

end HaiWalsh
