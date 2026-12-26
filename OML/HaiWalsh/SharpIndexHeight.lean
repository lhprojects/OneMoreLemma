import OML.HaiWalsh.UniformPellIndex

/-! Comparison of the auxiliary polynomial degree with the actual Pell index. -/

open Real Polynomial Polynomial.Chebyshev UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- The degree measured in terms of the fundamental integer Pell unit. -/
def integerPellIndexDegree (q ε : ℤ) (m : ℕ) : ℕ :=
  if q = 1 ∧ ε = -1 then m - 1 else 2 * m - 1

/-- The drop in the height margin due to marking infinity and, at the
exceptional shift, the double root at zero. -/
def pellIndexRootAllowance (q ε s : ℤ) (m : ℕ) : ℕ :=
  if q = 1 ∧ ε = -1 ∧ 1 < m ∧ Odd m ∧ s = (((m - 1 : ℕ) : ℤ) / 2).negOnePow
  then 2 else 1

/-- The power in the auxiliary order corresponding to an integer Pell
power of index `m` has exponent `e * m`. In the negative square-offset
branch the first auxiliary unit has numerator one, forcing `e ≥ 2`. -/
theorem near_square_degree_ge_integer_index {q y a h t ε : ℤ} {j m : ℕ}
    (ha : 0 < a) (hh : 0 < h) (ht : 0 < t) (hε : ε = -1 ∨ ε = 1)
    (hq₂ : 2 ≤ q) (hq : q = a * h ^ 2) (hy : 2 * y = a * t * h)
    {u : Pell.Solution₁ (y ^ 2 + ε * q)} (hu : Pell.IsFundamental u)
    (hX : (NearSquarePell.unit a t ε ^ (j + 1)).trace = 2 * (u ^ m).x)
    (hV : (NearSquarePell.numeratorPoly a ε j).eval t = h * (u ^ m).y) :
    2 * m - 1 ≤ (NearSquarePell.numeratorPoly a ε j).natDegree := by
  let D := y ^ 2 + ε * q
  have hD : 0 < D := hu.d_pos
  have hrel := NearSquarePell.discr_relation (ε := ε) hq hy
  have hΔ : 0 < NearSquarePell.discr a t ε :=
    pos_of_mul_pos_right (by rw [hrel]; positivity) (sq_nonneg h)
  have hlift : (h : ℝ) * sqrt (NearSquarePell.discr a t ε : ℝ) = 2 * sqrt (D : ℝ) := by
    have hΔR : 0 ≤ (NearSquarePell.discr a t ε : ℝ) := by exact_mod_cast hΔ.le
    have hDR : 0 ≤ (D : ℝ) := by exact_mod_cast hD.le
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp ?_ |>.resolve_right ?_
    · rw [mul_pow, mul_pow, sq_sqrt hΔR, sq_sqrt hDR]
      exact_mod_cast hrel
    · have hp : 0 < 2 * sqrt (D : ℝ) := mul_pos (by norm_num) (sqrt_pos.mpr (by exact_mod_cast hD))
      intro he
      have hn : 0 ≤ (h : ℝ) * sqrt (NearSquarePell.discr a t ε : ℝ) := by positivity
      linarith
  obtain ⟨e, he, heX, heV⟩ :=
    (NearSquarePell.positive_pell_iff ha hh ht hε hq hy hD).mp
      ⟨hu.x_pos, hu.2.1, u.prop⟩
  have hJ := (NearSquarePell.unit_im_pow a t ε hε j).trans hV
  let E := NearSquarePell.toReal hΔ.le
  let F := Zsqrtd.toReal hD.le
  let g := NearSquarePell.unit a t ε
  have hmatch (n : ℕ) (b : Pell.Solution₁ D)
      (hx : (g ^ n).trace = 2 * b.x) (hv : (g ^ n).im = h * b.y) :
      E g ^ n = F (b : ℤ√D) := by
    rw [← map_pow, NearSquarePell.toReal_trace_im, hx, hv]
    push_cast
    have hF : F (b : ℤ√D) = (b.x : ℝ) + (b.y : ℝ) * sqrt (D : ℝ) := by
      simp [F, Pell.Solution₁.x, Pell.Solution₁.y]
    rw [hF]
    linear_combination ((b.y : ℝ) / 2) * hlift
  have heq : E g ^ (j + 1) = E g ^ (e * m) := by
    rw [hmatch (j + 1) (u ^ m) hX hJ, pow_mul, hmatch e u heX heV, ← map_pow]
    rfl
  have hindex : j + 1 = e * m :=
    (pow_right_strictMono₀ (NearSquarePell.unit_gt_one ha ht hε hΔ)).injective heq
  rw [NearSquarePell.numeratorPoly_natDegree ha.ne']
  split_ifs with hs
  · have he₂ : 2 ≤ e := by
      by_contra! hbad
      have he₁ : e = 1 := by omega
      exact (NearSquarePell.minus_one_index_excluded (t := t) hq₂ hq hh hs)
        ⟨u.y, by simpa [he₁] using heV⟩
    have hle := Nat.mul_le_mul_right m he₂
    omega
  · have hle := Nat.mul_le_mul_right m he
    omega

/-- Every polynomial exception in the small-radical theorem lies on or
above the threshold expressed in the actual Pell index. -/
theorem small_radical_exception_index_margin {θ : ℝ} (hθ : θ < 1)
    {q y x v s ε : ℤ} {m : ℕ} (hy : 1 ≤ y) (hε : ε = -1 ∨ ε = 1)
    {u : Pell.Solution₁ (y ^ 2 + ε * q)} (hu : Pell.IsFundamental u)
    (hX : (u ^ m).x = x) (hV : (u ^ m).y = v)
    (he : SmallRadicalException θ q y x v s ε) :
    (1 - θ) * (integerPellIndexDegree q ε m : ℝ) ≤ pellIndexRootAllowance q ε s m := by
  have hallow : (1 : ℝ) ≤ pellIndexRootAllowance q ε s m := by
    unfold pellIndexRootAllowance
    split_ifs <;> norm_num
  generalize hD : y ^ 2 + ε * q = D at u
  cases he with
  | degreeZero hq hε hv =>
    subst q
    subst ε
    have hDy : D = y ^ 2 - 1 := by simpa [sub_eq_add_neg] using hD.symm
    subst D
    have hyn : 2 ≤ y := by nlinarith only [hu.d_pos, hy,
      show y ≤ 1 → y = 1 by omega]
    have hm := (pell_fundamental_index_unique hu (MinusCubic.unit_isFundamental hyn)
      (m' := 1) (by simpa using hV.trans hv)).2
    subst m
    simp [integerPellIndexDegree, pellIndexRootAllowance]
  | unitPlus n hq hsign hn _ hv hmargin =>
    subst q
    subst ε
    have hDy : D = y ^ 2 + 1 := by simpa using hD.symm
    subst D
    have hm := (pell_fundamental_index_unique hu (fundamental_isFundamental (by omega : 0 < y))
      (hV.trans (hv.trans (fundamental_pow y n).2.symm))).2
    subst n
    rw [natDegree_V hn] at hmargin
    simp [integerPellIndexDegree]
    exact (by linarith only [hmargin] : (1 - θ) * ((2 * m - 1 : ℕ) : ℝ) ≤ 1).trans hallow
  | unitMinus d r hq hsign hd _ hv hr hmargin =>
    subst q
    subst ε
    have hDy : D = y ^ 2 - 1 := by simpa [sub_eq_add_neg] using hD.symm
    subst D
    have hyn : 2 ≤ y := by
      by_contra! h
      have he : y = 1 := by omega
      have hh := hu.d_pos
      norm_num [he] at hh
    have hm := (pell_fundamental_index_unique hu (MinusCubic.unit_isFundamental hyn)
      (hV.trans (hv.trans (MinusCubic.pow_coeff y d).symm))).2
    subst m
    simp only [integerPellIndexDegree, true_and, ite_true, Nat.add_sub_cancel]
    rcases hr with ⟨hre, _⟩ | ⟨hr, hEven, hs⟩
    · rw [hre] at hmargin
      exact (by linarith only [hmargin] : (1 - θ) * (d : ℝ) ≤ 1).trans hallow
    · have hodd : Odd (d + 1) := by
        obtain ⟨k, hk⟩ := hEven
        exact ⟨k, by omega⟩
      have hm1 : 1 < d + 1 := by omega
      have hrR : (r : ℝ) + 1 = d := by exact_mod_cast hr
      simp [pellIndexRootAllowance, hm1, hodd, hs]
      linarith only [hmargin, hrR]
  | nearSquare a h t j hq₂ _ ha hh ht hq hy' hx hv hd hmargin =>
    subst D
    have hde := near_square_degree_ge_integer_index ha hh ht hε hq₂ hq hy' hu
      (hx.trans (congrArg (2 * ·) hX.symm)) (hv.trans (congrArg (h * ·) hV.symm))
    have hq1 : q ≠ 1 := by omega
    have hdeR : ((2 * m - 1 : ℕ) : ℝ) ≤ (NearSquarePell.numeratorPoly a ε j).natDegree := by
      exact_mod_cast hde
    simp only [integerPellIndexDegree, hq1, false_and, ite_false]
    exact (mul_le_mul_of_nonneg_left hdeR (by linarith)).trans
      ((by linarith only [hmargin] : (1 - θ) * ((NearSquarePell.numeratorPoly a ε j).natDegree : ℝ) ≤ 1).trans hallow)

/-- The strict side of the main threshold theorem. The bound uses the
actual fundamental integer Pell index of the given solution. -/
theorem sharp_index_height_from_moving_forms (h : RationalMovingBinaryFormEstimate)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ A : ℕ, ∀ {q y x w s ε : ℤ} {B : ℝ} {m : ℕ}
      {u : Pell.Solution₁ (y ^ 2 + ε * q)}, 1 ≤ q → 1 ≤ y → 1 < x → 2 ≤ w →
      (ε = -1 ∨ ε = 1) → 1 ≤ B → Pell.IsFundamental u →
      (u ^ m).x = x → (u ^ m).y = |w + s| →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      (pellIndexRootAllowance q ε s m : ℝ) < (1 - θ) * integerPellIndexDegree q ε m →
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
        (2 + (q : ℝ) + s.natAbs + B) ^ A := by
  obtain ⟨A, hA⟩ := small_radical_height_from_moving_forms h hθ hθ₁
  refine ⟨A, ?_⟩
  intro q y x w s ε B m u hq hy hx hw hε hB hu hX hV hr hm
  have hp := (u ^ m).prop
  rw [hX, hV, sq_abs] at hp
  exact (hA trivial hq hy hx hw hε hu.d_pos hB hp hr).resolve_left fun he =>
    (not_lt_of_ge (small_radical_exception_index_margin hθ₁ hy hε hu hX hV he)) hm

/-- At degree zero the negative unit-offset equation has unbounded height
with a fixed radical bound and Pell index one. -/
theorem degree_zero_unbounded_at_negative_shift {s : ℤ} (hs : s ≤ -1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℤ, ∃ y w : ℤ, L < y ∧ 2 ≤ y ∧ 2 ≤ w ∧
      y ^ 2 - (y ^ 2 - 1) * (w + s) ^ 2 = 1 ∧
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ (0 : ℝ) ∧
      Pell.IsFundamental (MinusCubic.unit y) ∧
      (MinusCubic.unit y ^ 1).x = y ∧ (MinusCubic.unit y ^ 1).y = |w + s| := by
  let w : ℤ := 1 - s
  have hw : 2 ≤ w := by dsimp [w]; omega
  have he : w + s = 1 := by dsimp [w]; ring
  refine ⟨((radical w.natAbs : ℕ) : ℝ), by exact_mod_cast Nat.radical_pos w.natAbs, ?_⟩
  intro L
  let y := max (L + 1) 2
  have hy : 2 ≤ y := le_max_right ..
  refine ⟨y, w, (by dsimp [y]; omega), hy, hw, ?_, by simp,
    MinusCubic.unit_isFundamental hy, by simp, by simp [he]⟩
  rw [he]
  ring

theorem degree_zero_impossible_at_nonnegative_shift {y w s : ℤ}
    (hy : 2 ≤ y) (hw : 2 ≤ w) (hs : 0 ≤ s)
    {u : Pell.Solution₁ (y ^ 2 - 1)} (hu : Pell.IsFundamental u) :
    (u ^ 1).y ≠ |w + s| := by
  rw [hu.subsingleton (MinusCubic.unit_isFundamental hy), pow_one, MinusCubic.unit_y,
    abs_of_nonneg (by omega : 0 ≤ w + s)]
  omega

end HaiWalsh
