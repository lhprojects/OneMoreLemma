import OML.HaiWalsh.IndexTwoQuarticReduction
import OML.HaiWalsh.IndexTwoCubicOrder

/-! Normalization of the exponents in the index-two quartic unit argument. -/

namespace HaiWalsh.IndexTwoQuartic

/-- The images of the two proposed quartic units represent the point up to sign
at every positive precision. -/
def UnnormalizedUnitCongruences (p q : ℤ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (s : ℤ) (i j : ℕ), (s = 1 ∨ s = -1) ∧
    UnitCongr ((2 : Order)^k) ((p : Order)-q*alpha) (s*(e^i*h^j))

private theorem binary_period {a H : Order} {j : ℕ} (ha : (2 : Order) ∣ a-1)
    (hj : 0 < j) (hH : 2 ≤ j ∨ (2 : Order) ∣ H^2) (k : ℕ) :
    UnitCongr ((2 : Order)^k) ((a+(2 : Order)^j*H)^(2^k : ℕ)) (a^(2^k : ℕ)) := by
  obtain ⟨B,hB,_⟩ := indexTwo_binary_unit_power ha hj hH (m := 1) (by decide) k
  simp only [mul_one] at hB
  change (2 : Order)^k ∣ (a+(2 : Order)^j*H)^(2^k : ℕ) - a^(2^k : ℕ)
  rw [hB, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private theorem E_period (k : ℕ) : UnitCongr ((2 : Order)^k) (E^(2^k : ℕ)) 1 := by
  rw [E_eq]
  simpa only [one_pow, pow_one] using binary_period (a := 1) (H := beta-alpha) (j := 1)
    (by simp) (by decide) (Or.inr even_beta_sub_alpha_sq) k

private theorem V_period (k : ℕ) : UnitCongr ((2 : Order)^k) (V^(2^k : ℕ)) 1 := by
  have H₁ := binary_period (a := 5) (H := gamma-alpha) (j := 3)
    (show (2 : Order) ∣ 5-1 from ⟨2, by ring⟩) (by decide) (Or.inl (by decide)) k
  have H₂ := binary_period (a := 1) (H := 1) (j := 2)
    (by simp) (by decide) (Or.inl (by decide)) k
  have H₂' : UnitCongr ((2 : Order)^k) ((5 : Order)^(2^k : ℕ)) 1 := by
    simpa only [show (1 : Order)+2^2*1 = 5 by ring, one_pow] using H₂
  rw [V_eq]
  exact (by simpa only [show (2 : Order)^3=8 by ring] using H₁ : UnitCongr _ _ _).trans H₂'

private theorem congr_shift {d x : Order} {m : ℕ} (H : UnitCongr d (x^m) 1) (a b : ℕ) :
    UnitCongr d (x^a) (x^(a+m*b)) := by
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (UnitCongr.refl d (x^a)).mul (H.pow b).symm

private theorem sign_pow (b : ℕ) : (-1 : ℤ)^b = 1 ∨ (-1 : ℤ)^b = -1 := by
  rcases Nat.even_or_odd b with H | H
  · exact Or.inl H.neg_one_pow
  · exact Or.inr H.neg_one_pow

private theorem convert_units (r A b : ℕ) (s : ℤ) :
    (s : Order)*(e^r*(E^(A+b)*h^(4*b))) =
      ((s*(-1)^b : ℤ) : Order)*(e^r*(E^A*V^b)) := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add, pow_mul h 4 b,
    show V = -E*h^4 by rfl, neg_mul, neg_pow (E*h^4) b, mul_pow E (h^4)]
  rcases Nat.even_or_odd b with H | H
  · rw [H.neg_one_pow]
    ring
  · rw [H.neg_one_pow]
    ring

/-- The manuscript's original generators can be replaced at every precision by
the generators with the first-order binary expansions, both with positive exponents. -/
theorem normalizedCongruences_of_unitCongruences {p q : ℤ} (H : UnnormalizedUnitCongruences p q) :
    NormalizedUnitCongruences p q := by
  intro k hk
  obtain ⟨s,i,j,hs,H⟩ := H k hk
  have hk₂ : (2 : Order) ∣ (2 : Order)^k := by
    simpa only [pow_one] using (pow_dvd_pow (2 : Order) (show 1 ≤ k by omega))
  obtain ⟨b,hb⟩ := four_dvd_h_exponent hs (dvd_trans hk₂ H)
  let r := i%2
  let a := i/2
  let a' := a+2^k*(b+1)
  let A := a'-b
  have hr : r ≤ 1 := by
    dsimp [r]
    have := Nat.mod_lt i (by decide : 0 < 2)
    omega
  have hai : i = r+2*a := (Nat.mod_add_div i 2).symm
  have hab : b < a' := by
    have hpow : 0 < (2 : ℕ)^k := pow_pos (by decide) _
    have hle : b+1 ≤ 2^k*(b+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (b+1) (show 1 ≤ 2^k by omega)
    dsimp [a']
    omega
  have hA : 0 < A := by dsimp [A]; omega
  have hA' : a' = A+b := by dsimp [A]; omega
  let s' := s*(-1)^b
  have hs' : s' = 1 ∨ s' = -1 := by
    rcases hs with hs | hs <;> rcases sign_pow b with hb' | hb' <;> norm_num [s', hs, hb']
  refine ⟨s',r,A,b+2^k,hs',hr,hA,Nat.add_pos_right b (pow_pos (by decide) _),?_⟩
  rw [hai, pow_add, pow_mul, hb, ← show E = e^2 by rfl, mul_assoc (e^r)] at H
  have HE := congr_shift (E_period k) a (b+1)
  have H₁ := H.trans
    ((UnitCongr.refl ((2 : Order)^k) (s : Order)).mul
      ((UnitCongr.refl ((2 : Order)^k) (e^r)).mul
        (HE.mul (UnitCongr.refl ((2 : Order)^k) (h^(4*b))))))
  rw [← show a' = a+2^k*(b+1) by rfl, hA', convert_units, ← show s' = s*(-1)^b by rfl] at H₁
  have HV := congr_shift (V_period k) b 1
  rw [mul_one] at HV
  exact H₁.trans
    ((UnitCongr.refl ((2 : Order)^k) (s' : Order)).mul
      ((UnitCongr.refl ((2 : Order)^k) (e^r)).mul
        ((UnitCongr.refl ((2 : Order)^k) (E^A)).mul HV)))

end HaiWalsh.IndexTwoQuartic

namespace HaiWalsh.IndexTwoCubic

/-- The index-two minus point list from the cubic square classes and the
unnormalized image of the quartic units. -/
theorem indexTwoMinusPointList_of_squareClasses_and_unitCongruences (hclasses : SquareClasses)
    (hquartic : ∀ p q : ℤ, 0 < p → Odd p → p^4+8*p*q^3-8*q^4 = 1 →
      IndexTwoQuartic.UnnormalizedUnitCongruences p q) : IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_order_inputs hclasses
    (fun p q hp ho hq => IndexTwoQuartic.normalizedCongruences_of_unitCongruences (hquartic p q hp ho hq))

end HaiWalsh.IndexTwoCubic
