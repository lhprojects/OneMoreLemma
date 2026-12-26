import OML.HaiWalsh.IndexTwoCubicArithmetic
import OML.HaiWalsh.IndexTwoBinaryUnitPower
import OML.HaiWalsh.IndexTwoQuarticOrder

/-! The two normalized unit powers force the quartic variables to agree
or the second variable to vanish. -/

namespace HaiWalsh.IndexTwoQuartic

/-- The reduction of the norm-one expression modulo each power of two,
after reducing the exponents of the two generating units. -/
def NormalizedUnitCongruences (p q : ℤ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (s : ℤ) (r A B : ℕ),
    (s = 1 ∨ s = -1) ∧ r ≤ 1 ∧ 0 < A ∧ 0 < B ∧
      (2 : Order)^k ∣ (p : Order)-(q : Order)*alpha-(s : Order)*(e^r*(E^A*V^B))

private theorem two_dvd_power {n : ℕ} (hn : 0 < n) :
    (2 : Order) ∣ (2 : Order)^n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact dvd_mul_left _ _

private theorem leading_contribution {x H : Order} (hx : (2 : Order) ∣ x-H) (n : ℕ) :
    (2 : Order) ∣ (2 : Order)^n*x-(if n = 0 then H else 0) := by
  by_cases hn : n = 0
  · simpa [hn] using hx
  · simpa [hn] using dvd_mul_of_dvd_left (two_dvd_power (Nat.pos_of_ne_zero hn)) x

private theorem coeff_int_mul (f : Order →ₗ[ℤ] ℤ) (n : ℤ) (x : Order) :
    f ((n : Order)*x) = n*f x := by
  have H := f.map_smul n x
  rw [zsmul_eq_mul] at H
  exact H

private theorem coeff_dvd (f : Order →ₗ[ℤ] ℤ) {x : Order} {n : ℕ}
    (hx : (2 : Order)^n ∣ x) : (2 : ℤ)^n ∣ f x := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨f w, by rw [hw]; exact_mod_cast coeff_int_mul f (2^n) w⟩

private theorem odd_coefficient_product {A B r : ℕ} (hA : 0 < A) (hB : 0 < B) (hr : r ≤ 1) :
    ∃ (L : ℕ) (D : Order), E^A*V^B = 5^B+(2 : Order)^L*D ∧
      ((¬ (2 : ℤ) ∣ betaCoeff (e^r*D)) ∨ (¬ (2 : ℤ) ∣ gammaCoeff (e^r*D))) := by
  let H₁ := beta-alpha
  let H₂ := gamma-alpha
  obtain ⟨a, m, hm, hAm⟩ := Nat.exists_eq_two_pow_mul_odd hA.ne'
  obtain ⟨b, n, hn, hBn⟩ := Nat.exists_eq_two_pow_mul_odd hB.ne'
  obtain ⟨D₁, hE, h₁⟩ := indexTwo_binary_unit_power (R := Order) (a := 1) (H := H₁)
    (j := 1) (by simp) (by decide) (Or.inr even_beta_sub_alpha_sq) hm a
  obtain ⟨D₂, hV, h₂⟩ := indexTwo_binary_unit_power (R := Order) (a := 5) (H := H₂)
    (j := 3) (by exact ⟨2, by norm_num⟩) (by decide) (Or.inl (by decide)) hn b
  let L := min (1+a) (3+b)
  let A₁ := 1+a-L
  let B₁ := 3+b-L
  let X₁ := (2 : Order)^A₁*D₁
  let X₂ := (2 : Order)^B₁*D₂
  let D := 5^B*X₁+X₂+(2 : Order)^L*X₁*X₂
  have HL : 0 < L := by dsimp [L]; omega
  have ePow : E^A = 1+(2 : Order)^L*X₁ := by
    have Hpow : (2 : Order)^(1+a) = (2 : Order)^L*(2 : Order)^A₁ := by
      rw [← pow_add]; congr 1; dsimp [A₁, L]; omega
    rw [hAm, E_eq]
    change (1+2*H₁)^(2^a*m : ℕ) = _
    rw [pow_one, one_pow] at hE
    rw [hE, Hpow]
    simp only [X₁, mul_assoc]
  have vPow : V^B = 5^B+(2 : Order)^L*X₂ := by
    have Hpow : (2 : Order)^(3+b) = (2 : Order)^L*(2 : Order)^B₁ := by
      rw [← pow_add]; congr 1; dsimp [B₁, L]; omega
    rw [V_eq, hBn]
    change (5+8*H₂)^(2^b*n : ℕ) = _
    rw [show (8 : Order) = (2 : Order)^3 by norm_num, hV, Hpow]
    simp only [X₂, mul_assoc]
  refine ⟨L, D, ?_, ?_⟩
  · rw [ePow, vPow]
    dsimp [D]
    ring
  let M₁ : Order := if A₁ = 0 then H₁ else 0
  let M₂ : Order := if B₁ = 0 then H₂ else 0
  have hX₁ : (2 : Order) ∣ X₁-M₁ := leading_contribution h₁ A₁
  have hX₂ : (2 : Order) ∣ X₂-M₂ := leading_contribution h₂ B₁
  have h5 : (2 : Order) ∣ (5 : Order)^B-1 :=
    (show (2 : Order) ∣ 5-1 from ⟨2, by norm_num⟩).trans
      (by simpa using sub_dvd_pow_sub_pow (5 : Order) 1 B)
  have hD : (2 : Order) ∣ D-(M₁+M₂) := by
    have ha := dvd_mul_of_dvd_left h5 X₁
    have hb := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (two_dvd_power HL) X₁) X₂
    convert (((hX₁.add hX₂).add ha).add hb) using 1
    dsimp [D]
    ring
  have halpha : (2 : Order) ∣ alpha*(M₁+M₂) := by
    rw [mul_add]
    apply Dvd.dvd.add
    · by_cases ha : A₁ = 0
      · simpa [M₁, ha, H₁] using even_alpha_mul_beta_sub_alpha
      · simp [M₁, ha]
    · by_cases hb : B₁ = 0
      · simpa [M₂, hb, H₂] using even_alpha_mul_gamma_sub_alpha
      · simp [M₂, hb]
  have hD' : (2 : Order) ∣ e^r*D-(M₁+M₂) := by
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl
    · simpa using hD
    · rw [pow_one]
      convert (dvd_mul_of_dvd_right hD e).sub halpha using 1
      unfold e
      ring
  by_cases hAB : 1+a ≤ 3+b
  · left
    have hA₁ : A₁ = 0 := by dsimp [A₁, L]; omega
    have hcoeff : betaCoeff (M₁+M₂) = 1 := by
      by_cases hB₁ : B₁ = 0 <;> simp [M₁, M₂, hA₁, hB₁, H₁, H₂]
    have hc := coeff_dvd betaCoeff (n := 1) (by simpa using hD')
    rw [pow_one, map_sub, hcoeff] at hc
    omega
  · right
    have hB₁ : B₁ = 0 := by dsimp [B₁, L]; omega
    have hcoeff : gammaCoeff (M₁+M₂) = 1 := by
      by_cases hA₁ : A₁ = 0 <;> simp [M₁, M₂, hA₁, hB₁, H₁, H₂]
    have hc := coeff_dvd gammaCoeff (n := 1) (by simpa using hD')
    rw [pow_one, map_sub, hcoeff] at hc
    omega

private theorem power_divides_only_zero {a : ℤ}
    (h : ∀ n : ℕ, 0 < n → (2 : ℤ)^n ∣ a) : a = 0 := by
  by_contra ha
  have hn : 0 < a.natAbs+1 := by omega
  have hd := h (a.natAbs+1) hn
  have hd' : (2 : ℕ)^(a.natAbs+1) ∣ a.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd)
  have hlt : a.natAbs < (2 : ℕ)^(a.natAbs+1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')

private theorem coeff_mul_sign_dvd {x s : ℤ} {k L : ℕ} (hs : s = 1 ∨ s = -1)
    (h : (2 : ℤ)^k ∣ -(s * (2 : ℤ)^L * x)) (hL : L < k) : (2 : ℤ) ∣ x := by
  have hd := (pow_dvd_pow (2 : ℤ) (show L+1 ≤ k by omega)).trans h
  have hd' : (2 : ℤ)^L*2 ∣ (2 : ℤ)^L*x := by
    rw [pow_succ] at hd
    rcases hs with rfl | rfl <;> simpa using hd
  exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^L ≠ 0)).mp hd'

private theorem coeff_normalized_vanish (f : Order →ₗ[ℤ] ℤ) (h₁ : f 1 = 0)
    (hα : f alpha = 0) (p q s : ℤ) (r B : ℕ) (hr : r ≤ 1) :
    f ((p : Order)-(q : Order)*alpha-(s : Order)*(e^r*(5 : Order)^B)) = 0 := by
  have hc (z : ℤ) : f (z : Order) = 0 := by simpa [h₁] using coeff_int_mul f z 1
  have h5 : (5 : Order)^B = (((5 : ℤ)^B : ℤ) : Order) := by push_cast; rfl
  have hz : f (e^r*(5 : Order)^B) = 0 := by
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl
    · rw [pow_zero, one_mul, h5, hc]
    · rw [pow_one, h5, mul_comm e, coeff_int_mul]
      simp [e, h₁, hα]
  rw [map_sub, map_sub, hc, coeff_int_mul, hα, mul_zero, sub_zero, coeff_int_mul, hz, mul_zero,
    sub_zero]

/-- Every normalized comparison implies divisibility of either q or p-q
at its specified precision. -/
theorem quartic_coordinate_dvd {p q : ℤ} (h : NormalizedUnitCongruences p q)
    {k : ℕ} (hk : 0 < k) : (2 : ℤ)^k ∣ q ∨ (2 : ℤ)^k ∣ p-q := by
  obtain ⟨s, r, A, B, hs, hr, hA, hB, hh⟩ := h k hk
  obtain ⟨L, D, he, hodd⟩ := odd_coefficient_product hA hB hr
  have he' : (p : Order)-(q : Order)*alpha-(s : Order)*(e^r*(E^A*V^B)) =
      (p : Order)-(q : Order)*alpha-(s : Order)*(e^r*(5 : Order)^B) -
        (s : Order)*((2 : Order)^L*(e^r*D)) := by rw [he]; ring
  have hL : k ≤ L := by
    by_contra! hlt
    have residue (f : Order →ₗ[ℤ] ℤ) (h₁ : f 1 = 0) (hα : f alpha = 0) :
        (2 : ℤ) ∣ f (e^r*D) := by
      have hh' := coeff_dvd f hh
      have hmul : f ((2 : Order)^L*(e^r*D)) = (2 : ℤ)^L * f (e^r*D) := by
        simpa only [Int.cast_pow, Int.cast_ofNat] using coeff_int_mul f (2^L) (e^r*D)
      rw [he', map_sub, coeff_normalized_vanish f h₁ hα p q s r B hr, zero_sub, coeff_int_mul,
        hmul] at hh'
      exact coeff_mul_sign_dvd hs (by simpa [mul_assoc] using hh') hlt
    rcases hodd with hb | hg
    · exact hb (residue betaCoeff (by simpa using betaCoeff_intCast 1) betaCoeff_alpha)
    · exact hg (residue gammaCoeff (by simpa using gammaCoeff_intCast 1) gammaCoeff_alpha)
  have hclean : (2 : Order)^k ∣ (p : Order)-(q : Order)*alpha-(s : Order)*(e^r*(5 : Order)^B) := by
    have hhigh := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (2 : Order) hL) (e^r*D)) (s : Order)
    rw [he'] at hh
    simpa only [sub_add_cancel] using hh.add hhigh
  have hr' : r = 0 ∨ r = 1 := by omega
  have h5 : (5 : Order)^B = (((5 : ℤ)^B : ℤ) : Order) := by push_cast; rfl
  rcases hr' with rfl | rfl
  · have hc := coeff_dvd alphaCoeff hclean
    rw [map_sub, map_sub, coeff_int_mul, coeff_int_mul, pow_zero, one_mul, h5,
      alphaCoeff_intCast, alphaCoeff_intCast, alphaCoeff_alpha] at hc
    exact Or.inl (by simpa using hc)
  · let f := constCoeff+alphaCoeff
    have fc (n : ℤ) : f n = n := by simp [f]
    have fa : f alpha = 1 := by simp [f]
    have fe : f e = 0 := by
      rw [e, map_sub, fa]
      have hf₁ := fc 1
      change f 1 = 1 at hf₁
      rw [hf₁, sub_self]
    have hc := coeff_dvd f hclean
    rw [map_sub, map_sub, coeff_int_mul, pow_one, h5, coeff_int_mul, mul_comm e,
      coeff_int_mul, fe, fc, fa] at hc
    exact Or.inr (by simpa using hc)

/-- The normalized unit reduction proves the identification in the quartic
equation. -/
theorem quartic_identification_of_normalized_congruences
    (H : ∀ p q : ℤ, 0 < p → Odd p → p^4+8*p*q^3-8*q^4 = 1 →
      NormalizedUnitCongruences p q) :
    IndexTwoQuarticIdentification := by
  intro p q hp ho hq
  have hzero : q*(p-q) = 0 := power_divides_only_zero fun k hk =>
    (quartic_coordinate_dvd (H p q hp ho hq) hk).elim
      (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  rcases mul_eq_zero.mp hzero with h₂ | h₂
  · exact Or.inl h₂
  · exact Or.inr (by omega)

end HaiWalsh.IndexTwoQuartic
