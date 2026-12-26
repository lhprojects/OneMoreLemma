import OML.HaiWalsh.MinusCubicPell

/-! Pell parametrization and the signed factorizations for the discriminant one below a square. -/

namespace HaiWalsh.DiscriminantMinus

open Polynomial Polynomial.Chebyshev

/-- The first coordinate of the indicated Pell power. -/
def first (y : ℤ) (m : ℕ) : ℤ := (MinusCubic.unit y ^ m).x

/-- The second coordinate of the indicated Pell power. -/
def second (y : ℤ) (m : ℕ) : ℤ := (MinusCubic.unit y ^ m).y

/-- The coefficient-generic parametrization for the discriminant `y² - 1`. -/
theorem parameterization {x y v : ℤ} (hx : 1 < x) (hy : 2 ≤ y) (hv : 0 ≤ v)
    (he : x^2-1 = (y^2-1)*v^2) :
    ∃ d : ℕ, x = first y (d+1) ∧ v = second y (d+1) ∧ v = (U ℤ (d : ℤ)).eval y := by
  let a := Pell.Solution₁.mk (d := y^2-1) x v (by linarith only [he])
  obtain ⟨m, hm⟩ := (MinusCubic.unit_isFundamental hy).eq_pow_of_nonneg (a := a)
    (by simpa [a] using (show 0 < x by omega)) (by simpa [a] using hv)
  have hp : x = first y m := congrArg Pell.Solution₁.x hm
  have hq : v = second y m := congrArg Pell.Solution₁.y hm
  cases m with
  | zero => simp [first] at hp; omega
  | succ d => exact ⟨d,hp,hq,hq.trans (MinusCubic.pow_coeff y d)⟩

@[simp] theorem first_zero (y : ℤ) : first y 0 = 1 := by simp [first]
@[simp] theorem second_zero (y : ℤ) : second y 0 = 0 := by simp [second]
@[simp] theorem first_one (y : ℤ) : first y 1 = y := by simp [first]
@[simp] theorem second_one (y : ℤ) : second y 1 = 1 := by simp [second]

theorem first_succ (y : ℤ) (n : ℕ) :
    first y (n+1) = first y n*y+(y^2-1)*second y n := by
  simp only [first, second, pow_succ _ n, Pell.Solution₁.x_mul,
    MinusCubic.unit_x, MinusCubic.unit_y, mul_one]

theorem second_succ (y : ℤ) (n : ℕ) :
    second y (n+1) = first y n+y*second y n := by
  simp only [first, second, pow_succ _ n, Pell.Solution₁.y_mul,
    MinusCubic.unit_x, MinusCubic.unit_y]
  ring

theorem second_recurrence (y : ℤ) (n : ℕ) :
    second y (n+2) = 2*y*second y (n+1)-second y n := by
  rw [show n+2 = (n+1)+1 by omega, second_succ y (n+1), first_succ, second_succ]
  ring

theorem second_double (y : ℤ) (n : ℕ) :
    second y (2*n) = 2*first y n*second y n := by
  rw [second, two_mul n, pow_add, Pell.Solution₁.y_mul]
  unfold first second
  ring

private theorem pell_norm (y : ℤ) (n : ℕ) : first y n^2-(y^2-1)*second y n^2 = 1 :=
  (MinusCubic.unit y ^ n).prop

/-- The two signed factorizations at odd indices. -/
theorem second_odd_factors (y : ℤ) (n : ℕ) :
    second y (2*n+1)+1 = 2*first y n*second y (n+1) ∧
    second y (2*n+1)-1 = 2*first y (n+1)*second y n := by
  have H : second y (2*n+1) = first y n*second y (n+1)+second y n*first y (n+1) := by
    rw [second,show 2*n+1 = n+(n+1) by omega,pow_add,Pell.Solution₁.y_mul]
    rfl
  have H' : first y n*second y (n+1)-second y n*first y (n+1) = 1 := by
    rw [second_succ,first_succ]
    linear_combination pell_norm y n
  constructor
  · linear_combination H - H'
  · linear_combination H + H'

/-- The product formula at even indices, before coprimality is used. -/
theorem second_even_factors (y s : ℤ) (n : ℕ) (hs : s^2=1) :
    second y (2*(n+1))-s =
      (second y (n+1)+s*second y n)*(second y (n+2)-s*second y (n+1)) := by
  have hstep : second y (n+2)-second y n = 2*first y (n+1) := by
    rw [second_recurrence,first_succ,second_succ]
    ring
  have hcas : second y (n+2)*second y n-(second y (n+1))^2 = -1 := by
    rw [second_recurrence,second_succ]
    linear_combination -pell_norm y n
  rw [second_double]
  linear_combination - second y (n+1)*hstep - s*hcas + second y (n+1)*second y n*hs

/-- Consecutive second coordinates are coprime. -/
theorem second_coprime_succ (y : ℤ) (n : ℕ) : IsCoprime (second y n) (second y (n+1)) := by
  induction n with
  | zero => simpa only [second_zero, zero_add, second_one] using (isCoprime_one_right : IsCoprime (0 : ℤ) 1)
  | succ n ih =>
    rw [show n.succ + 1 = n+2 by omega, second_recurrence]
    obtain ⟨a,b,h⟩ := ih
    refine ⟨b+a*(2*y), -a, ?_⟩
    linear_combination h

/-- The second coordinates modulo twice the defining parameter follow the four-term cycle. -/
theorem second_mod_twice (y : ℤ) (n : ℕ) :
    (2*y) ∣ second y (2*n) ∧ (2*y) ∣ second y (2*n+1)-(-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    constructor
    · refine ⟨second y (2*n+1)-a,?_⟩
      rw [show 2*n.succ = 2*n+2 by omega, second_recurrence]
      linear_combination -ha
    · refine ⟨second y (2*n+2)-b,?_⟩
      rw [show 2*n.succ+1 = (2*n+1)+2 by omega, second_recurrence, pow_succ]
      linear_combination -hb

private theorem isCoprime_of_sub_sign {a b s : ℤ} (hs : s^2=1) (H : b ∣ a-s) : IsCoprime a b := by
  obtain ⟨c,hc⟩ := H
  exact ⟨s,-s*c,by linear_combination s*hc+hs⟩

/-- The factors of the shifted even coefficient are coprime. -/
theorem second_even_factors_coprime (y s : ℤ) (n : ℕ) (hs : s^2=1) :
    IsCoprime (second y (n+1)+s*second y n) (second y (n+2)-s*second y (n+1)) := by
  let A := second y (n+1)+s*second y n
  have hAn : IsCoprime A (second y (n+1)) := by
    obtain ⟨a,b,h⟩ := second_coprime_succ y n
    exact ⟨s*a,b-s*a,by dsimp [A]; linear_combination h+a*second y n*hs⟩
  have hAy : IsCoprime A (2*y) := by
    rcases Nat.even_or_odd n with ⟨r,hr⟩ | ⟨r,hr⟩
    · have he : n=2*r := by omega
      subst n
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := second_mod_twice y r
      apply isCoprime_of_sub_sign (s := (-1)^r)
      · rw [← pow_mul]; simp
      · exact ⟨b+s*a,by dsimp [A]; rw [he]; linear_combination hb+s*ha⟩
    · subst n
      obtain ⟨_,⟨b,hb⟩⟩ := second_mod_twice y r
      obtain ⟨⟨a,ha⟩,_⟩ := second_mod_twice y (r+1)
      rw [show 2*(r+1) = 2*r+1+1 by omega] at ha
      apply isCoprime_of_sub_sign (s := s*(-1)^r)
      · rw [mul_pow,hs,← pow_mul]; simp
      · exact ⟨a+s*b,by dsimp [A]; linear_combination ha+s*hb⟩
  have h := hAy.mul_right hAn
  have he : second y (n+2)-s*second y (n+1)+s*A = 2*y*second y (n+1) := by
    rw [second_recurrence]
    dsimp [A]
    linear_combination second y n*hs
  rw [← he] at h
  exact h.of_add_mul_right_right

/-- An odd power at a shifted even index gives simultaneous powers in both factors. -/
theorem second_even_simultaneous_powers {y s z : ℤ} {k n : ℕ} (hs : s^2=1) (hk : Odd k)
    (H : second y (2*(n+1))-s = z^k) :
    ∃ a b : ℤ, second y (n+1)+s*second y n = a^k ∧ second y (n+2)-s*second y (n+1) = b^k := by
  have h := H
  rw [second_even_factors y s n hs] at h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd (second_even_factors_coprime y s n hs) hk h
  exact ⟨a,b,ha,hb⟩

/-- The simultaneous power condition descends to any divisor of the exponent. -/
theorem second_even_powers_of_dvd {y s z : ℤ} {k p n : ℕ} (hs : s^2=1) (hk : Odd k)
    (hp : p ∣ k) (H : second y (2*(n+1))-s = z^k) :
    ∃ a b : ℤ, second y (n+1)+s*second y n = a^p ∧ second y (n+2)-s*second y (n+1) = b^p := by
  obtain ⟨a,b,ha,hb⟩ := second_even_simultaneous_powers hs hk H
  obtain ⟨j,rfl⟩ := hp
  rw [mul_comm p j, pow_mul] at ha hb
  exact ⟨a^j,b^j,ha,hb⟩

private theorem index_four_power_gap {u w : ℤ} {k : ℕ} (hu : 3 ≤ u) (hk : 3 ≤ k) (ho : Odd k) :
    w^k ≠ (u^2)^k-3*u^k+1 ∧ w^k ≠ (u^2)^k+3*u^k+1 := by
  have hu0 : 0 ≤ u := by omega
  have hp : 3 ≤ u^(k-2) := hu.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ k-2 by omega)))
  have he : (u^2)^(k-1) = u^k*u^(k-2) := by
    rw [← pow_mul, ← pow_add, show 2*(k-1)=k+(k-2) by omega]
  have hl : 3*u^k ≤ (u^2)^(k-1) := by
    rw [he]
    simpa only [mul_comm (u^k) 3] using (mul_le_mul_of_nonneg_left hp (pow_nonneg hu0 k))
  have hkpos : 0 < (k : ℤ) := by exact_mod_cast (show 0 < k by omega)
  have huK : 1 ≤ u^k := one_le_pow₀ (by omega)
  have hu2 : 1 ≤ u^2 := by nlinarith
  constructor
  · intro hw
    have H₁ : (u^2-1)^k ≤ (u^2)^(k-1)*(u^2-1) := by
      rw [show k = (k-1)+1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) (by omega) _) (by omega)
    have he' : (u^2)^k = (u^2)^(k-1)*u^2 := by
      conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    have H₂ : (u^2-1)^k < w^k := by linarith only [H₁,he',hw,hl]
    have H₃ : w^k < (u^2)^k := by linarith only [hw,huK]
    have hw₁ : u^2-1 < w := ho.pow_lt_pow.mp H₂
    have hw₃ : w < u^2 := ho.pow_lt_pow.mp H₃
    omega
  · intro hw
    have H := pow_add_mul_le_add_pow (a := u^2) (b := (1 : ℤ)) (by omega) (by omega) k
    have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have H' : (9 : ℤ)*u^k ≤ (k : ℤ)*(u^2)^(k-1) := by
      have H₁ := mul_le_mul_of_nonneg_left hl (show (0 : ℤ) ≤ 3 by norm_num)
      have H₂ := mul_le_mul_of_nonneg_right hk3 (pow_nonneg (show 0 ≤ u^2 by positivity) (k-1))
      linarith only [H₁,H₂]
    have H₁ : (u^2)^k < w^k := by linarith only [hw,huK]
    have H₂ : w^k < (u^2+1)^k := by linarith only [hw,huK,H,H']
    have hw₁ : u^2 < w := ho.pow_lt_pow.mp H₁
    have hw₂ : w < u^2+1 := ho.pow_lt_pow.mp H₂
    omega

/-- At the fourth Pell index, the simultaneous odd powers are excluded by consecutive powers. -/
theorem second_four_ne_power {y s z : ℤ} {k : ℕ} (hy : 2 ≤ y) (hs : s=1 ∨ s= -1)
    (hk : 3 ≤ k) (ho : Odd k) : second y 4-s ≠ z^k := by
  intro H
  have hs2 : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨u,w,hu,hw⟩ := second_even_simultaneous_powers (n := 1) hs2 ho H
  rw [show 1+1=2 by decide, second_recurrence y 0] at hu
  simp only [zero_add, second_zero, second_one, mul_one, sub_zero] at hu
  rw [show 1+2=3 by decide, second_recurrence y 1] at hw
  rw [show second y 2=2*y by simpa using second_recurrence y 0] at hw
  simp only [second_one] at hw
  have hu3 : 3 ≤ u := by
    have huk : (1 : ℤ)^k < u^k := by rw [← hu,one_pow]; rcases hs with rfl | rfl <;> omega
    have hu1 : 1 < u := ho.pow_lt_pow.mp huk
    by_contra! hsmall
    have he : u=2 := by omega
    subst u
    have heven : Even ((2 : ℤ)^k) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨c,hc⟩ := heven
    rcases hs with rfl | rfl <;> omega
  have he : (2*y)*(2*y)-1-s*(2*y) = (u^2)^k-3*s*u^k+1 := by
    rw [← pow_mul, show 2*k=k*2 by omega, pow_mul _ k 2, ← hu]
    linear_combination 2*hs2
  rw [he] at hw
  obtain ⟨hplus,hminus⟩ := index_four_power_gap (w := w) hu3 hk ho
  rcases hs with rfl | rfl
  · exact hplus (by linear_combination -hw)
  · exact hminus (by linear_combination -hw)

/-- The factorization used for the large even-index estimate, with the two coordinate
identities written as the algebraic hypotheses on the unit and its conjugate. -/
theorem even_bound_factor {K : Type*} [Field K] {α τ v s z : K} {n k : ℕ}
    (hα : α ≠ 0) (hs : s^2=1) (hunit : α-α⁻¹=2*τ)
    (hcoeff : α^(n+1)-(α^(n+1))⁻¹=2*τ*v) (hpower : v=z^k+s) :
    (α^(n+2)+s)*(α^n-s) = 2*τ*α^(n+1)*z^k := by
  have h₁ : α^(n+1) * α⁻¹ = α^n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hα, mul_one]
  have h₂ : α^(n+1) * (α^(n+1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hα)
  have h₃ : α^(n+2) * α^n = (α^(n+1))^2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have h₄ : α^(n+2) = α^(n+1)*α := pow_succ _ _
  rw [hpower] at hcoeff
  linear_combination h₃-s*h₄-s*h₁-hs+h₂+α^(n+1)*(hcoeff-s*hunit)

/-- At odd residue characteristic the two signed factors of the even-index
identity cannot both vanish, since an odd power of minus one is minus one. -/
theorem even_bound_factors_no_shared_zero {F : Type*} [Field F] {α s : F} {n : ℕ}
    (h2 : (2 : F) ≠ 0) (hs : s^2=1) (hn : Odd (n+2))
    (hfirst : α^(n+2)+s = 0) (hsecond : α^n-s = 0) : False := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have ha : α^(n+2) = -s := by linear_combination hfirst
  have hb : α^n = s := sub_eq_zero.mp hsecond
  have H : s*α^2 = s*(-1) := by rw [← hb, ← pow_add, ha, hb]; ring
  have hc : α^2 = -1 := mul_left_cancel₀ hs0 H
  have hd : (α^(n+2))^2 = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hc, hn.neg_one_pow]
  rw [ha,neg_sq,hs] at hd
  apply h2
  linear_combination hd

/-- The even-index bound from Appendix H, stated at a specified Pell coefficient. -/
def EvenIndexBound : Prop :=
  ∀ (y z s : ℤ) (m k : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) →
    3 ≤ k → Even m → second y m = z^k+s → m ≤ 18

/-- The odd-index classification from Appendix I. -/
def OddIndexClassification : Prop :=
  ∀ (y z s : ℤ) (m k : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) →
    3 ≤ k → Odd m → second y m = z^k+s → m=3 ∧ s= -1 ∧ z^k=4*y^2

/-- The residual simultaneous-power exclusion in Appendix I. The index four
case is already proved by the consecutive-power argument. -/
def EvenIndexExclusion : Prop :=
  ∀ (y z s : ℤ) (m p : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) →
    p.Prime → p ≠ 2 → Even m → 6 ≤ m → m ≤ 18 → second y m ≠ z^p+s

theorem first_two (y : ℤ) : first y 2 = 2*y^2-1 := by
  rw [show (2 : ℕ)=1+1 by decide,first_succ,first_one,second_one]
  ring

theorem second_two (y : ℤ) : second y 2 = 2*y := by simpa using second_recurrence y 0

theorem first_three (y : ℤ) : first y 3 = 4*y^3-3*y := by
  rw [show (3 : ℕ)=2+1 by decide,first_succ,first_two,second_two]
  ring

/-- The prime-exponent minus branch of the all-powers classification. -/
theorem odd_prime_minus_classification_local (hbound : EvenIndexBound)
    (hexclude : EvenIndexExclusion) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hodd : ∀ (y z s : ℤ) (m : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) →
      Odd m → second y m=z^p+s → m=3 ∧ s= -1 ∧ z^p=4*y^2)
    {x y z s : ℤ} (hx : 1 < x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : s=1 ∨ s= -1)
    (H : x^2-1=(y^2-1)*(z^p+s)^2) :
    (z^p+s=2*y ∧ x=2*y^2-1) ∨ (s= -1 ∧ z^p=4*y^2 ∧ x=4*y^3-3*y) := by
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hz0 : 0 < z := by omega
  have hz1 : 1 ≤ z^p := one_le_pow₀ (by omega)
  have hv : 0 ≤ z^p+s := by rcases hs with rfl | rfl <;> omega
  obtain ⟨d,hx',hv',_⟩ := parameterization hx hy hv H
  rcases Nat.even_or_odd (d+1) with hm | hm
  · have hM := hbound y z s (d+1) p hy hz0 hs hp₃ hm hv'.symm
    have H' : d+1=2 ∨ d+1=4 ∨ 6 ≤ d+1 := by obtain ⟨a,ha⟩ := hm; omega
    rcases H' with h | h | h
    · exact Or.inl ⟨hv'.trans (h ▸ second_two y),hx'.trans (h ▸ first_two y)⟩
    · have hpodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp₂)
      exact (second_four_ne_power hy hs hp₃ hpodd (by rw [← h, ← hv']; ring)).elim
    · exact (hexclude y z s (d+1) p hy hz0 hs hp hp₂ hm h hM hv'.symm).elim
  · obtain ⟨hm₃,hs',hz'⟩ := hodd y z s (d+1) hy hz0 hs hm hv'.symm
    exact Or.inr ⟨hs',hz',hx'.trans (hm₃ ▸ first_three y)⟩


/-- The prime-exponent minus branch from the three manuscript appendices. -/
theorem odd_prime_minus_classification (hbound : EvenIndexBound) (hodd : OddIndexClassification)
    (hexclude : EvenIndexExclusion) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {x y z s : ℤ} (hx : 1 < x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : s=1 ∨ s= -1)
    (H : x^2-1=(y^2-1)*(z^p+s)^2) :
    (z^p+s=2*y ∧ x=2*y^2-1) ∨ (s= -1 ∧ z^p=4*y^2 ∧ x=4*y^3-3*y) := by
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  exact odd_prime_minus_classification_local hbound hexclude hp hp₂
    (fun y z s m hy hz hs hm H => hodd y z s m p hy hz hs hp₃ hm H) hx hy hz hs H

end HaiWalsh.DiscriminantMinus
