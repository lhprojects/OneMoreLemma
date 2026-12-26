import OML.HaiWalsh.IndexTwoQuarticOrder

/-! Reduction of the exponent of the second quartic unit modulo four. -/

namespace HaiWalsh.IndexTwoQuartic

/-- Difference divisible by a fixed element of the quartic order. -/
def UnitCongr (d x y : Order) : Prop := d ∣ x-y

namespace UnitCongr

theorem refl (d x : Order) : UnitCongr d x x := by simp [UnitCongr]

theorem symm {d x y : Order} (H : UnitCongr d x y) : UnitCongr d y x := by
  change d ∣ y-x
  convert dvd_neg.mpr H using 1
  ring

theorem trans {d x y z : Order} (H₁ : UnitCongr d x y) (H₂ : UnitCongr d y z) :
    UnitCongr d x z := by
  change d ∣ x-z
  convert dvd_add H₁ H₂ using 1
  ring

theorem mul {d x y u v : Order} (H₁ : UnitCongr d x y) (H₂ : UnitCongr d u v) :
    UnitCongr d (x*u) (y*v) := by
  change d ∣ x*u-y*v
  convert dvd_add (dvd_mul_of_dvd_left H₁ u) (dvd_mul_of_dvd_right H₂ y) using 1
  ring

theorem pow {d x y : Order} (H : UnitCongr d x y) (n : ℕ) :
    UnitCongr d (x^n) (y^n) :=
  dvd_trans H (sub_dvd_pow_sub_pow x y n)

theorem pow_mod_of_pow_one {d x : Order} {m : ℕ} (H : UnitCongr d (x^m) 1) (n : ℕ) :
    UnitCongr d (x^n) (x^(n%m)) := by
  nth_rw 1 [← Nat.mod_add_div n m]
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (refl d (x^(n%m))).mul (H.pow (n/m))

end UnitCongr

private theorem E_even : UnitCongr 2 (e^2) 1 := by
  change (2 : Order) ∣ E-1
  rw [E_eq, add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem h_four_even : UnitCongr 2 (h^4) 1 := by
  have H : (2 : Order) ∣ V+1 := by
    refine ⟨3+4*(gamma-alpha), ?_⟩
    rw [V_eq]
    ring
  change (2 : Order) ∣ h^4-1
  convert dvd_neg.mpr (dvd_add H (dvd_mul_of_dvd_left E_even (h^4))) using 1
  unfold V
  ring

private theorem alpha_mul_gamma_even : (2 : Order) ∣ alpha*gamma := by
  refine ⟨1-alpha, ?_⟩
  unfold alpha
  linear_combination gamma_relation

private theorem alpha_mul_h_pow_congr (r : ℕ) :
    UnitCongr 2 (alpha*h^r) (alpha*3^r) := by
  change (2 : Order) ∣ alpha*h^r-alpha*3^r
  rw [← mul_sub]
  obtain ⟨v,hv⟩ := sub_dvd_pow_sub_pow h (3 : Order) r
  rw [hv, show h-3=gamma by unfold h; ring, ← mul_assoc]
  exact dvd_mul_of_dvd_left alpha_mul_gamma_even v

theorem e_mul_h_pow_congr (r : ℕ) :
    UnitCongr 2 (e*h^r) (h^r-alpha*3^r) := by
  change (2 : Order) ∣ e*h^r-(h^r-alpha*3^r)
  convert dvd_neg.mpr (alpha_mul_h_pow_congr r) using 1
  unfold e
  ring

theorem coord_one_h : gammaCoeff h = 1 := by
  have H : h = ((3 : ℤ) : Order)+gamma := rfl
  rw [H, map_add, gammaCoeff_intCast]
  simp [gammaCoeff_gamma]

private theorem coord_gamma (j : ℕ) : powerCoeff j gamma = if 1 = j then 1 else 0 := by
  simpa only [pow_one] using powerCoeff_pow 1 j (by decide)

private theorem coord_one_h_cube : gammaCoeff (h^3) = 13 := by
  have H : h^3 = ((27 : ℤ) : Order) + (27 : ℤ) • gamma^1 +
      (9 : ℤ) • gamma^2 + gamma^3 := by unfold h; simp only [zsmul_eq_mul]; push_cast; ring
  rw [H]
  simp only [map_add, map_smul, gammaCoeff_intCast]
  norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_add, map_smul, zsmul_eq_mul, powerCoeff_pow, coord_gamma]

private theorem coord_two_h_sq : betaCoeff (h^2) = 1 := by
  have H : h^2 = ((9 : ℤ) : Order) + (6 : ℤ) • gamma^1 + gamma^2 := by
    unfold h; simp only [zsmul_eq_mul]; push_cast; ring
  rw [H]
  simp only [map_add, map_smul, betaCoeff_intCast]
  norm_num [betaCoeff, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul,
    zsmul_eq_mul, powerCoeff_pow, coord_gamma]

theorem coord_mul (f : Order →ₗ[ℤ] ℤ) (n : ℤ) (x : Order) :
    f ((n : Order)*x) = n*f x := by
  simpa only [zsmul_eq_mul, Int.cast_id] using f.map_smul n x

theorem coord_even (f : Order →ₗ[ℤ] ℤ) {x y : Order} (H : UnitCongr 2 x y) :
    (2 : ℤ) ∣ f x-f y := by
  obtain ⟨z,hz⟩ := H
  use f z
  rw [← map_sub, hz]
  exact coord_mul f 2 z

private theorem coeff_h_pow_even (p q : ℤ) (i j : ℕ)
    (H : UnitCongr 2 ((p : Order)-q*alpha) (e^i*h^j))
    (f : Order →ₗ[ℤ] ℤ) (hp : f p = 0) (ha : f alpha = 0) :
    (2 : ℤ) ∣ f (h^(j%4)) := by
  have H₁ := H.trans ((E_even.pow_mod_of_pow_one i).mul (h_four_even.pow_mod_of_pow_one j))
  have hz : f ((p : Order)-q*alpha) = 0 := by rw [map_sub, coord_mul, hp, ha]; ring
  have hr : i%2 = 0 ∨ i%2 = 1 := by have := Nat.mod_lt i (by decide : 0 < 2); omega
  rcases hr with hr | hr
  · rw [hr, pow_zero, one_mul] at H₁
    simpa [hz] using coord_even f H₁
  · rw [hr, pow_one] at H₁
    have hc := coord_even f (H₁.trans (e_mul_h_pow_congr (j%4)))
    have hh : f (alpha * (3 : Order)^(j%4)) = 0 := by
      rw [mul_comm, ← Int.cast_ofNat (R := Order) 3, ← Int.cast_pow, coord_mul, ha, mul_zero]
    simpa [hz, map_sub, hh] using hc

/-- The manuscript's congruence modulo two forces the second exponent to be a multiple of four. -/
theorem four_dvd_h_exponent {p q s : ℤ} {i j : ℕ} (hs : s = 1 ∨ s = -1)
    (H : UnitCongr 2 ((p : Order)-q*alpha) (s*(e^i*h^j))) : 4 ∣ j := by
  have H₁ : UnitCongr 2 ((p : Order)-q*alpha) (e^i*h^j) := by
    rcases hs with rfl | rfl
    · simpa using H
    · apply H.trans
      change (2 : Order) ∣ ((-1 : ℤ) : Order)*(e^i*h^j)-(e^i*h^j)
      refine ⟨-(e^i*h^j), ?_⟩
      push_cast
      ring
  have Hg := coeff_h_pow_even p q i j H₁ gammaCoeff (gammaCoeff_intCast p) gammaCoeff_alpha
  have Hb := coeff_h_pow_even p q i j H₁ betaCoeff (betaCoeff_intCast p) betaCoeff_alpha
  have hlt := Nat.mod_lt j (by decide : 0 < 4)
  have hc : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
  rcases hc with hc | hc | hc | hc
  · exact Nat.dvd_of_mod_eq_zero hc
  · rw [hc, pow_one, coord_one_h] at Hg
    norm_num at Hg
  · rw [hc, coord_two_h_sq] at Hb
    norm_num at Hb
  · rw [hc, coord_one_h_cube] at Hg
    norm_num at Hg

end HaiWalsh.IndexTwoQuartic
