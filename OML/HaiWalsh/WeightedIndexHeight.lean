import OML.HaiWalsh.SharpIndexHeight

/-! Weighted-power consequences of the strict Pell-index threshold. -/

open Real UniqueFactorizationMonoid

namespace HaiWalsh

/-- The multiplier of the square-root bound depends on the radical of the
weight, so it is at most one for a powerful weight. -/
theorem weighted_power_radical_le_sqrt {b z k : ℕ} (hb : 1 ≤ b) (hz : 1 ≤ z) (hk : 2 ≤ k) :
    ((radical (b * z ^ k) : ℕ) : ℝ) ≤
      ((radical b : ℕ) : ℝ) / sqrt (b : ℝ) * ((b * z ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hzs : (z : ℝ) ≤ sqrt ((z ^ k : ℕ) : ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity), Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hz) hk
  calc
    _ ≤ ((radical b : ℕ) : ℝ) * z := by
      have hrad : radical (b * z ^ k) ≤ radical b * z := by
        calc
          _ ≤ radical b * radical (z ^ k) := nat_radical_mul_le
          _ = radical b * radical z := by rw [radical_pow z (by omega : k ≠ 0)]
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr (by omega))
      exact_mod_cast hrad
    _ ≤ ((radical b : ℕ) : ℝ) * sqrt ((z ^ k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hzs (by positivity)
    _ = _ := by
      rw [← sqrt_eq_rpow, Nat.cast_mul, sqrt_mul hb0.le, ← mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hb0).ne']

/-- Part (1) for weighted powers, at the multiplier appearing in the manuscript. -/
theorem weighted_uniform_index_and_height_from_moving_forms (h : RationalMovingBinaryFormEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ {D x s : ℤ} {b z k : ℕ},
      0 < D → 1 < x → 1 ≤ b → 2 ≤ z → 2 ≤ k →
      let w : ℤ := (b * z ^ k : ℕ)
      x ^ 2 - D * (w + s) ^ 2 = 1 →
      let M : ℝ := D + 2 + s.natAbs + ((radical b : ℕ) : ℝ) / sqrt (b : ℝ)
      ∃ (u : Pell.Solution₁ D) (m : ℕ),
        Pell.IsFundamental u ∧ 0 < m ∧ (u ^ m).x = x ∧ (u ^ m).y = |w + s| ∧
        let fundamentalValue := (u.x : ℝ) + (u.y : ℝ) * sqrt (D : ℝ)
        max (fundamentalValue ^ m) (w : ℝ) ≤ M ^ A ∧
          (m : ℝ) ≤ A * log M / log fundamentalValue := by
  have hindex := uniform_pell_index_and_height_from_moving_forms h (θ := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨A, hA, hbound⟩ := hindex
  refine ⟨2 * A, by positivity, ?_⟩
  intro D x s b z k hD hx hb hz hk w hp M
  have hwN : 2 ≤ b * z ^ k :=
    (hz.trans (show z ≤ z ^ k by
      simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega))).trans
      (le_mul_of_one_le_left (by positivity) hb)
  have hw : 2 ≤ w := by dsimp [w]; exact_mod_cast hwN
  let R : ℝ := ((radical b : ℕ) : ℝ) / sqrt (b : ℝ)
  let B := max 1 R
  let M' : ℝ := D + 2 + s.natAbs + B
  have hr : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ (1 / 2 : ℝ) := by
    have hh := weighted_power_radical_le_sqrt hb (show 1 ≤ z by omega) hk
    change ((radical w.natAbs : ℕ) : ℝ) ≤ R * (w : ℝ) ^ (1 / 2 : ℝ) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  obtain ⟨u, m, hu, hm, hX, hV, hheight, hlog⟩ := hbound hD hx hw (le_max_left 1 R) hp hr
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hR : 0 ≤ R := by positivity
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hM0 : 0 < M := by linarith
  have hM' : 0 < M' := by dsimp [M', B]; linarith [le_max_left (1 : ℝ) R, Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hbase : M' ≤ M ^ 2 := by
    have h₁ : B ≤ 1 + R := max_le (by linarith) (by linarith)
    have h₂ : M + 1 ≤ M ^ 2 := by nlinarith
    exact (by dsimp [M', M]; linarith only [h₁] : M' ≤ M + 1).trans h₂
  have hl := log_le_log hM' hbase
  rw [log_pow] at hl
  norm_num at hl
  have hval : 1 < (u.x : ℝ) + (u.y : ℝ) * sqrt (D : ℝ) := by
    have hxR : (1 : ℝ) < u.x := by exact_mod_cast hu.1
    have hyv : (0 : ℝ) < u.y := by exact_mod_cast hu.2.1
    linarith only [hxR, mul_nonneg hyv.le (sqrt_nonneg (D : ℝ))]
  refine ⟨u, m, hu, hm, hX, hV, ?_, ?_⟩
  · rw [rpow_mul hM0.le, rpow_two]
    exact hheight.trans (rpow_le_rpow hM'.le hbase hA.le)
  · refine hlog.trans (div_le_div_of_nonneg_right ?_ (log_pos hval).le)
    have := mul_le_mul_of_nonneg_left hl hA.le
    linarith only [this]

/-- The exceptional indices listed in the weighted-power corollary, with
the shift restriction at the first and fifth minus unit-offset indices. -/
def WeightedIndexException (q ε s : ℤ) (m : ℕ) : Prop :=
  (m = 1 ∧ (q ≠ 1 ∨ ε ≠ -1 ∨ s ≤ -1)) ∨
    (q = 1 ∧ ε = -1 ∧ (m = 2 ∨ m = 3 ∨ (m = 5 ∧ s = 1)))

theorem weighted_index_margin_of_not_exception {q y w s ε : ℤ} {m : ℕ}
    {u : Pell.Solution₁ (y ^ 2 + ε * q)} (hy : 1 ≤ y) (hw : 2 ≤ w)
    (hu : Pell.IsFundamental u) (hm : 0 < m) (hv : (u ^ m).y = |w + s|)
    (hn : ¬ WeightedIndexException q ε s m) :
    (pellIndexRootAllowance q ε s m : ℝ) < (1 - 1 / 2) * integerPellIndexDegree q ε m := by
  by_cases hs : q = 1 ∧ ε = -1
  · obtain ⟨rfl, rfl⟩ := hs
    have hm₁ : m ≠ 1 := by
      intro he
      subst m
      have hD : 0 < y ^ 2 + (-1 : ℤ) * 1 := hu.d_pos
      have hy₂ : 2 ≤ y := by
        by_contra! h
        have he : y = 1 := by omega
        norm_num [he] at hD
      have hD' : y ^ 2 + (-1 : ℤ) * 1 = y ^ 2 - 1 := by ring
      generalize hD'' : y ^ 2 + (-1 : ℤ) * 1 = D at u
      rw [hD'] at hD''
      subst D
      have he := hu.subsingleton (MinusCubic.unit_isFundamental hy₂)
      rw [he, pow_one, MinusCubic.unit_y] at hv
      have hws := (abs_le.mp hv.symm.le).2
      exact hn (Or.inl ⟨rfl, Or.inr (Or.inr (by omega))⟩)
    have hm₂ : m ≠ 2 := fun he => hn (Or.inr ⟨rfl, rfl, Or.inl he⟩)
    have hm₃ : m ≠ 3 := fun he => hn (Or.inr ⟨rfl, rfl, Or.inr (Or.inl he)⟩)
    have hm₄ : 4 ≤ m := by omega
    simp only [integerPellIndexDegree, true_and, ite_true]
    unfold pellIndexRootAllowance
    split_ifs with h
    · have hm₅ : m ≠ 5 := by
        intro he
        have hshift := h.2.2.2.2
        have hs₁ : s = 1 := by
          rw [he] at hshift
          change s = ((2 : ℤ).negOnePow : ℤ) at hshift
          simpa [Int.negOnePow_even _ (by decide : Even (2 : ℤ))] using hshift
        exact hn (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨he, hs₁⟩)⟩)
      have hm₆ : 6 ≤ m := by
        have hodd := h.2.2.2.1
        obtain ⟨k, hk⟩ := hodd
        omega
      have hcast : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m - 1 by omega)
      norm_num
      linarith
    · have hcast : (3 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m - 1 by omega)
      norm_num
      linarith
  · have hm₂ : 2 ≤ m := by
      by_contra! h
      have he : m = 1 := by omega
      push Not at hs
      rcases eq_or_ne q 1 with hq | hq
      · exact hn (Or.inl ⟨he, Or.inr (Or.inl (hs hq))⟩)
      · exact hn (Or.inl ⟨he, Or.inl hq⟩)
    have hcast : (3 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ 2 * m - 1 by omega)
    have hn' : ¬ (q = 1 ∧ ε = -1 ∧ 1 < m ∧ Odd m ∧
        s = (((m - 1 : ℕ) : ℤ) / 2).negOnePow) := fun h => hs ⟨h.1, h.2.1⟩
    simp only [integerPellIndexDegree, pellIndexRootAllowance, hs, hn', ite_false]
    norm_num
    linarith

theorem weighted_index_height_from_moving_forms (h : RationalMovingBinaryFormEstimate) :
    ∃ A : ℕ, ∀ {q y x s ε : ℤ} {b z k m : ℕ}
      {u : Pell.Solution₁ (y ^ 2 + ε * q)}, 1 ≤ q → 1 ≤ y → 1 < x →
      1 ≤ b → 2 ≤ z → 2 ≤ k → (ε = -1 ∨ ε = 1) → Pell.IsFundamental u → 0 < m →
      let w : ℤ := (b * z ^ k : ℕ)
      (u ^ m).x = x → (u ^ m).y = |w + s| → ¬ WeightedIndexException q ε s m →
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
        (2 + (q : ℝ) + s.natAbs + ((radical b : ℕ) : ℝ) / sqrt (b : ℝ)) ^ A := by
  obtain ⟨A, hA⟩ := sharp_index_height_from_moving_forms h (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨2 * A, ?_⟩
  intro q y x s ε b z k m u hq hy hx hb hz hk hε hu hm w hX hV hn
  have hwp : 2 ≤ b * z ^ k :=
    (show 2 ≤ z ^ k from hz.trans (by
      simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega))).trans
      (le_mul_of_one_le_left (by positivity) hb)
  have hw : 2 ≤ w := by dsimp [w]; exact_mod_cast hwp
  have hwa : w.natAbs = b * z ^ k := Int.natAbs_natCast _
  let R : ℝ := ((radical b : ℕ) : ℝ) / sqrt (b : ℝ)
  let M : ℝ := 2 + (q : ℝ) + s.natAbs + R
  have hR : 0 ≤ R := by positivity
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hB : 1 ≤ max 1 R := le_max_left ..
  have hr : ((radical w.natAbs : ℕ) : ℝ) ≤ max 1 R * (w : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hwa]
    have hh := weighted_power_radical_le_sqrt hb (show 1 ≤ z by omega) hk
    change _ ≤ R * (w : ℝ) ^ (1 / 2 : ℝ) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hheight := hA hq hy hx hw hε hB hu hX hV hr
    (weighted_index_margin_of_not_exception hy hw hu hm hV hn)
  have hbase : 2 + (q : ℝ) + s.natAbs + max 1 R ≤ M ^ 2 := by
    have h₁ : max 1 R ≤ 1 + R := max_le (by linarith) (by linarith)
    have h₂ : M + 1 ≤ M ^ 2 := by nlinarith
    exact (by dsimp [M]; linarith only [h₁] : _ ≤ M + 1).trans h₂
  exact hheight.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hbase _)

/-- At fixed offset and shift, the solutions outside the specified actual
indices are finite even when the powerful weight varies. -/
theorem powerful_weights_finite_outside_indices (h : RationalMovingBinaryFormEstimate)
    {q s : ℤ} (hq : 1 ≤ q) :
    {p : ℤ × ℤ × ℕ × ℕ × ℕ × ℤ |
      let (x, y, b, z, k, ε) := p
      1 < x ∧ 1 ≤ y ∧ 1 ≤ b ∧ 2 ≤ z ∧ 2 ≤ k ∧ (ε = -1 ∨ ε = 1) ∧
      (∀ l : ℕ, l.Prime → l ∣ b → l ^ 2 ∣ b) ∧
      ∃ (u : Pell.Solution₁ (y ^ 2 + ε * q)) (m : ℕ), Pell.IsFundamental u ∧ 0 < m ∧
        (u ^ m).x = x ∧ (u ^ m).y = |((b * z ^ k : ℕ) : ℤ) + s| ∧
        ¬ WeightedIndexException q ε s m}.Finite := by
  obtain ⟨A, hA⟩ := weighted_index_height_from_moving_forms h
  let M : ℝ := 3 + (q : ℝ) + s.natAbs
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨L, hL⟩ := exists_nat_ge (M ^ A)
  have hbox := (Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
    ((Set.finite_Icc (1 : ℤ) (L : ℤ)).prod
      ((Set.finite_Icc (1 : ℕ) L).prod
        ((Set.finite_Icc (2 : ℕ) L).prod
          ((Set.finite_Icc (2 : ℕ) L).prod (Set.finite_Icc (-1 : ℤ) 1)))))
  apply hbox.subset
  rintro ⟨x, y, b, z, k, ε⟩ ⟨hx, hy, hb, hz, hk, hε, hbpowerful, u, m, hu, hm, hX, hV, hn⟩
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr := powerful_radical_le_sqrt (show 0 < b by omega) hbpowerful
  rw [← sqrt_eq_rpow] at hr
  have hratio : ((radical b : ℕ) : ℝ) / sqrt (b : ℝ) ≤ 1 :=
    (div_le_one (sqrt_pos.mpr hb0)).mpr hr
  have hheight := hA hq hy hx hb hz hk hε hu hm hX hV hn
  have hbase : 2 + (q : ℝ) + s.natAbs + ((radical b : ℕ) : ℝ) / sqrt (b : ℝ) ≤ M := by
    dsimp [M]
    linarith only [hratio]
  have hheight' := hheight.trans ((pow_le_pow_left₀ (by positivity) hbase A).trans hL)
  have hxL : x ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp hheight').1
  have hyL : y ≤ (L : ℤ) := by exact_mod_cast (max_le_iff.mp (max_le_iff.mp hheight').2).1
  have hwL : b * z ^ k ≤ L := by
    exact_mod_cast (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hheight').2).2).1
  have hbL : b ≤ L := (le_mul_of_one_le_right (by positivity)
    (Nat.one_le_pow k z (by omega))).trans hwL
  have hzpow : z ≤ z ^ k := by
    simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) (show 1 ≤ k by omega)
  have hzw : z ^ k ≤ b * z ^ k := le_mul_of_one_le_left (by positivity) hb
  have hkpow : k ≤ z ^ k :=
    (Nat.lt_two_pow_self (n := k)).le.trans (pow_le_pow_left₀ (by decide) hz k)
  have hεI : ε ∈ Set.Icc (-1 : ℤ) 1 := by rcases hε with rfl | rfl <;> decide
  exact ⟨⟨by omega, hxL⟩, ⟨hy, hyL⟩, ⟨hb, hbL⟩, ⟨hz, hzpow.trans (hzw.trans hwL)⟩,
    ⟨hk, hkpow.trans (hzw.trans hwL)⟩, hεI⟩

end HaiWalsh
