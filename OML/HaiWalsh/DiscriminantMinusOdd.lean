import OML.HaiWalsh.DiscriminantMinusFactors

/-! The parity and coprimality steps in the odd-index discriminant-minus argument. -/

namespace HaiWalsh.DiscriminantMinus

private theorem first_succ_in_second (y : ℤ) (n : ℕ) :
    first y (n+1)=y*second y (n+1)-second y n := by
  rw [first_succ,second_succ]
  ring

private theorem second_odd_is_odd (y : ℤ) {n : ℕ} (H : Odd n) : Odd (second y n) := by
  obtain ⟨r,rfl⟩ := H
  obtain ⟨_,⟨b,hb⟩⟩ := second_mod_twice y r
  have he : second y (2*r+1) = ((2*y)*b) + (-1)^r := by linear_combination hb
  rw [he]
  exact ((even_two.mul_right y).mul_right b).add_odd (odd_neg_one.pow)

private theorem second_even_is_even (y : ℤ) {n : ℕ} (H : Even n) : Even (second y n) := by
  obtain ⟨r,rr⟩ := H
  have he : n=2*r := by omega
  rw [he]
  obtain ⟨⟨b,hb⟩,_⟩ := second_mod_twice y r
  rw [hb]
  exact (even_two.mul_right y).mul_right b

private theorem first_even_is_odd (y : ℤ) {n : ℕ} (H : Even n) : Odd (first y n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [first_succ_in_second]
    have hn : Odd n := by
      rw [Nat.odd_iff]
      have H' := Nat.even_iff.mp H
      omega
    exact ((second_even_is_even y H).mul_left y).sub_odd (second_odd_is_odd y hn)

private theorem not_power_twice_odd {z a : ℤ} {k : ℕ} (hk : 2 ≤ k) (ha : Odd a) : z^k ≠ 2*a := by
  intro h
  have hz : Even z := (Int.even_pow' (by omega : k ≠ 0)).mp (h ▸ even_two.mul_right a)
  obtain ⟨b,hb⟩ := hz
  have hb' : z=2*b := by omega
  have he : z^k = 4*(b^2*z^(k-2)) := calc
    z^k = z^2*z^(k-2) := by rw [← pow_add]; congr 1; omega
    _ = 4*(b^2*z^(k-2)) := by rw [hb']; ring
  have ho : Even a := ⟨b^2*z^(k-2),by linarith only [h,he]⟩
  exact (Int.not_even_iff.mpr (by obtain ⟨c,hc⟩ := ha; omega)) ho

/-- At odd indices the second coordinate factor occurring in the signed product
automatically has even index. -/
theorem odd_index_factor_has_even_index {y z s : ℤ} {n k : ℕ} (hk : 2 ≤ k)
    (hs : s=1 ∨ s= -1) (H : second y (2*n+1)=z^k+s) :
    (s=1 ∧ Even n ∧ z^k=2*first y (n+1)*second y n) ∨
    (s= -1 ∧ Even (n+1) ∧ z^k=2*first y n*second y (n+1)) := by
  obtain ⟨hplus,hminus⟩ := second_odd_factors y n
  rcases hs with rfl | rfl
  · have Hp : z^k=2*first y (n+1)*second y n := by linear_combination hminus-H
    refine Or.inl ⟨rfl,?_,Hp⟩
    rcases Nat.even_or_odd n with h | h
    · exact h
    · have h' : Even (n+1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp h; omega
      exact (not_power_twice_odd (z := z) hk ((first_even_is_odd y h').mul (second_odd_is_odd y h))
        (by linear_combination Hp)).elim
  · have Hp : z^k=2*first y n*second y (n+1) := by linear_combination hplus-H
    refine Or.inr ⟨rfl,?_,Hp⟩
    rcases Nat.even_or_odd (n+1) with h | h
    · exact h
    · have h' : Even n := by rw [Nat.even_iff]; have := Nat.odd_iff.mp h; omega
      exact (not_power_twice_odd (z := z) hk ((first_even_is_odd y h').mul (second_odd_is_odd y h))
        (by linear_combination Hp)).elim

private theorem first_pred (y : ℤ) (n : ℕ) :
    first y n=y*first y (n+1)-(y^2-1)*second y (n+1) := by
  rw [first_succ,second_succ]
  ring

private theorem first_double_eq (y : ℤ) (n : ℕ) :
    first y (2*n)=2*first y n^2-1 ∧ first y (2*n)=1+2*(y^2-1)*second y n^2 := by
  have h := (MinusCubic.unit y ^ n).prop
  change first y n^2-(y^2-1)*second y n^2=1 at h
  have hr : first y (2*n)=first y n^2+(y^2-1)*second y n^2 := by
    rw [first,two_mul n,pow_add,Pell.Solution₁.x_mul]
    unfold first second
    ring
  constructor
  · linear_combination hr-h
  · linear_combination hr+h

/-- The two congruences used to isolate the coprime factor of an odd-index shift. -/
theorem first_adjacent_mod (y : ℤ) {r h : ℕ} (H : h=2*r+1 ∨ h+1=2*r) :
    second y r ∣ first y h-y ∧ first y r ∣ first y h+y := by
  obtain ⟨ε,hε⟩ : ∃ ε : ℤ, first y h=y*first y (2*r)+ε*(y^2-1)*second y (2*r) := by
    rcases H with he | he
    · exact ⟨1,by rw [he,first_succ]; ring⟩
    · exact ⟨-1,by rw [first_pred y h,he]; ring⟩
  have hs := second_double y r
  obtain ⟨hx₁,hx₂⟩ := first_double_eq y r
  constructor
  · refine ⟨2*(y^2-1)*(y*second y r+ε*first y r),?_⟩
    rw [hε,hx₂,hs]
    ring
  · refine ⟨2*(y*first y r+ε*(y^2-1)*second y r),?_⟩
    rw [hε,hx₁,hs]
    ring

private theorem first_recurrence (y : ℤ) (n : ℕ) :
    first y (n+2)=2*y*first y (n+1)-first y n := by
  rw [show n+2 = n+1+1 by omega, first_succ y (n+1), first_succ y n,second_succ]
  ring

private theorem first_even_mod (y : ℤ) (n : ℕ) :
    (2*y) ∣ first y (2*n)-(-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨first y (2*n+1)-a,?_⟩
    rw [show 2*n.succ = 2*n+2 by omega,first_recurrence,pow_succ]
    linear_combination -ha

private theorem coordinates_coprime (y : ℤ) (n : ℕ) : IsCoprime (first y n) (second y n) := by
  have h := (MinusCubic.unit y ^ n).prop
  change first y n^2-(y^2-1)*second y n^2=1 at h
  exact ⟨first y n,-(y^2-1)*second y n,by linear_combination h⟩

private theorem coprime_two_mul_of_residue (y a : ℤ) (n : ℕ) (H : (2*y) ∣ a-(-1)^n) :
    IsCoprime a (2*y) := by
  obtain ⟨d,hd⟩ := H
  have h : ((-1 : ℤ)^n)^2=1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  exact ⟨(-1)^n,-(-1)^n*d,by linear_combination (-1)^n*hd+h⟩

/-- For an odd half-index the second coordinate is the coprime factor,
while for an even half-index the first coordinate is the coprime factor. -/
theorem odd_index_isolated_factors_coprime (y : ℤ) {r h : ℕ} (H : h=2*r+1 ∨ h+1=2*r) :
    (Odd r → IsCoprime (second y r) (4*first y h*first y r)) ∧
    (Even r → IsCoprime (first y r) (4*first y h*second y r)) := by
  have hmod := first_adjacent_mod y H
  have Hcop := coordinates_coprime y r
  constructor
  · rintro ⟨n,he⟩
    have hd := (second_mod_twice y n).2
    rw [← he] at hd
    have Hcy := coprime_two_mul_of_residue y (second y r) n hd
    have Hc4 : IsCoprime (second y r) 4 := by
      rw [show (4 : ℤ)=2^2 by norm_num]
      exact (Hcy.of_isCoprime_of_dvd_right (dvd_mul_right 2 y)).pow_right
    obtain ⟨a,ha⟩ := hmod.1
    have Hch := Hcy.of_isCoprime_of_dvd_right (dvd_mul_left y 2)
    have Hch' : IsCoprime (second y r) (first y h+(-a)*second y r) :=
      (congrArg (IsCoprime (second y r)) (show y = first y h+(-a)*second y r by linear_combination -ha)) ▸ Hch
    exact (Hc4.mul_right Hch'.of_add_mul_right_right).mul_right Hcop.symm
  · rintro ⟨n,he⟩
    have Hn : r=2*n := by omega
    have hd := first_even_mod y n
    rw [← Hn] at hd
    have Hcy := coprime_two_mul_of_residue y (first y r) n hd
    have Hc4 : IsCoprime (first y r) 4 := by
      rw [show (4 : ℤ)=2^2 by norm_num]
      exact (Hcy.of_isCoprime_of_dvd_right (dvd_mul_right 2 y)).pow_right
    obtain ⟨a,ha⟩ := hmod.2
    have Hch := (Hcy.of_isCoprime_of_dvd_right (dvd_mul_left y 2)).neg_right
    rw [show -y = first y h + (-a)*first y r by linear_combination -ha] at Hch
    exact (Hc4.mul_right Hch.of_add_mul_right_right).mul_right Hcop

/-- The factor of the odd-index expression that is isolated by its parity. -/
theorem odd_index_isolated_power {y z : ℤ} {j l k : ℕ}
    (H : j=2*l+1 ∨ j+1=2*l) (hk : Odd k)
    (he : z^k=4*first y j*first y l*second y l) :
    (Odd l → ∃ a : ℤ, second y l=a^k) ∧ (Even l → ∃ a : ℤ, first y l=a^k) := by
  obtain ⟨ho,hev⟩ := odd_index_isolated_factors_coprime y H
  constructor
  · intro hn
    exact Int.eq_pow_of_mul_eq_pow_odd_left (c := z) (ho hn) hk (by linear_combination -he)
  · intro hn
    exact Int.eq_pow_of_mul_eq_pow_odd_left (c := z) (hev hn) hk (by linear_combination -he)

/-- The signed odd-index product with the even second-coordinate exponent doubled. -/
theorem odd_index_double_factor {y z s : ℤ} {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hs : s=1 ∨ s= -1) (H : second y (2*n+1)=z^k+s) :
    ∃ r h : ℕ, 0 < r ∧ (h=2*r+1 ∨ h+1=2*r) ∧
      ((s=1 ∧ n=2*r ∧ h=n+1) ∨ (s= -1 ∧ n+1=2*r ∧ h=n)) ∧
      z^k=4*first y h*first y r*second y r := by
  rcases odd_index_factor_has_even_index hk hs H with ⟨hs,he,H⟩ | ⟨hs,he,H⟩
  · obtain ⟨r,hr⟩ := he
    have Hn : n=2*r := by omega
    rw [Hn,second_double,← Hn] at H
    exact ⟨r,n+1,by omega,Or.inl (by omega),Or.inl ⟨hs,Hn,rfl⟩,by linear_combination H⟩
  · obtain ⟨r,hr⟩ := he
    have Hn : n+1=2*r := by omega
    rw [Hn,second_double] at H
    exact ⟨r,n,by omega,Or.inr Hn,Or.inr ⟨hs,Hn,rfl⟩,by linear_combination H⟩

private theorem cube_ne_thirtyTwo_mul_odd {z a : ℤ} (ha : Odd a) : z^3 ≠ 32*a := by
  intro H
  have hz : Even z := (Int.even_pow' (by decide : (3 : ℕ) ≠ 0)).mp (H ▸ ⟨16*a,by ring⟩)
  obtain ⟨b,hb⟩ := hz
  have hb' : b^3=4*a := by rw [hb] at H; linarith only [H]
  have he : Even b := (Int.even_pow' (by decide : (3 : ℕ) ≠ 0)).mp (hb' ▸ ⟨2*a,by ring⟩)
  obtain ⟨c,hc⟩ := he
  have ha' : Even a := ⟨c^3,by rw [hc] at hb'; linarith only [hb']⟩
  exact (Int.not_even_iff.mpr (by obtain ⟨d,hd⟩ := ha; omega)) ha'

/-- The arithmetic exception of Bennett's first-coordinate theorem cannot
produce a cube in the original odd-index product. -/
theorem exceptional_even_half_ne_cube (z : ℤ) {h : ℕ} (H : h=5 ∨ h+1=4) :
    z^3 ≠ 4*first 78 h*first 78 2*second 78 2 := by
  have he : h=3 ∨ h=5 := by omega
  have H₂ := first_two 78
  have H₃ := first_three 78
  have H₄ := first_recurrence 78 2
  have H₅ := first_recurrence 78 3
  have hv := second_two 78
  norm_num at H₂ H₃ H₄ H₅ hv
  have h₅ : first 78 5 = 46185299238 := by linarith only [H₂,H₃,H₄,H₅]
  rcases he with rfl | rfl
  · rw [H₃,H₂,hv,show (4 : ℤ)*1897974*12167*156=32*450306668331 by norm_num]
    exact cube_ne_thirtyTwo_mul_odd (by decide)
  · rw [h₅,H₂,hv,show (4 : ℤ)*46185299238*12167*156=32*10957762448660547 by norm_num]
    exact cube_ne_thirtyTwo_mul_odd (by decide)

/-- The consequence of Bennett's theorem on powers in the second coordinate
needed in the odd-index proof. -/
def BennettOddSecondCoordinate : Prop :=
  ∀ (y a : ℤ) (r k : ℕ), 2 ≤ y → 0 < a → 0 < r → Odd r → 3 ≤ k →
    second y r=a^k → r=1

/-- The consequence of Bennett's first-coordinate power theorem used in the
other parity branch. -/
def BennettEvenFirstCoordinate : Prop :=
  ∀ (y a : ℤ) (r k : ℕ), 2 ≤ y → 0 < a → 0 < r → Even r → 3 ≤ k →
    first y r=a^k → r=2 ∧ y=78 ∧ k=3

private theorem first_pos {y : ℤ} (hy : 2 ≤ y) (r : ℕ) : 0 < first y r :=
  Pell.Solution₁.x_pow_pos (by simpa using (show 0 < y by omega)) r

private theorem second_pos {y : ℤ} (hy : 2 ≤ y) {r : ℕ} (hr : 0 < r) : 0 < second y r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply Pell.Solution₁.y_pow_succ_pos
  · simpa using (show 0 < y by omega)
  · simp

private theorem power_pos_base {a : ℤ} {k : ℕ} (hk : Odd k) (H : 0 < a^k) : 0 < a := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  exact hk.pow_lt_pow.mp (by simpa only [zero_pow hk0] using H)

/-- The remaining index-five input for the odd-exponent branch of Appendix I. -/
def OddExponentIndexFiveExclusion : Prop :=
  ∀ (y z : ℤ) (k : ℕ), 2 ≤ y → 0 < z → 3 ≤ k → Odd k → second y 5 ≠ z^k+1

/-- The odd-index classification at odd exponents, from Bennett's power inputs
and the index-five equation. -/
theorem odd_index_classification_from_bennett (hb₂ : BennettOddSecondCoordinate)
    (hb₁ : BennettEvenFirstCoordinate) (hfive : OddExponentIndexFiveExclusion)
    {y z s : ℤ} {m k : ℕ} (hy : 2 ≤ y) (hz : 0 < z) (hs : s=1 ∨ s= -1)
    (hk : 3 ≤ k) (hko : Odd k) (hm : Odd m) (H : second y m=z^k+s) :
    m=3 ∧ s= -1 ∧ z^k=4*y^2 := by
  obtain ⟨n,rfl⟩ := hm
  have hn : 0 < n := by
    by_contra! h
    have he : n=0 := by omega
    subst n
    norm_num at H
    by_cases hz1 : z=1
    · rw [hz1,one_pow] at H
      rcases hs with rfl | rfl <;> omega
    · have h₁ : (2 : ℤ)^k ≤ z^k := pow_le_pow_left₀ (by norm_num) (by omega) _
      have h₂ : (2 : ℤ)^3 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
      norm_num at h₂
      rcases hs with rfl | rfl <;> omega
  obtain ⟨r,h,hr,hnear,hcases,hpow⟩ := odd_index_double_factor hn (by omega) hs H
  obtain ⟨hv,hx⟩ := odd_index_isolated_power hnear hko hpow
  have hr₁ : r=1 := by
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨a,ha⟩ := hx he
      have ha' : 0 < a := power_pos_base hko (ha ▸ first_pos hy r)
      obtain ⟨rfl,rfl,rfl⟩ := hb₁ y a r k hy ha' hr he hk ha
      exact (exceptional_even_half_ne_cube z hnear hpow).elim
    · obtain ⟨a,ha⟩ := hv ho
      have ha' : 0 < a := power_pos_base hko (ha ▸ second_pos hy hr)
      exact hb₂ y a r k hy ha' hr ho hk ha
  subst r
  rcases hcases with ⟨rfl,hn',hh⟩ | ⟨rfl,hn',hh⟩
  · exact (hfive y z k hy hz hk hko (by simpa [hn'] using H)).elim
  · have hn₁ : n=1 := by omega
    subst n
    subst h
    exact ⟨rfl,rfl,by rw [first_one,second_one] at hpow; linear_combination hpow⟩

/-- The odd-prime minus classification from the narrowed odd-index inputs. -/
theorem odd_prime_minus_classification_from_bennett (hbound : EvenIndexBound)
    (hexclude : EvenIndexExclusion) (hb₂ : BennettOddSecondCoordinate)
    (hb₁ : BennettEvenFirstCoordinate) (hfive : OddExponentIndexFiveExclusion)
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {x y z s : ℤ}
    (hx : 1 < x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : s=1 ∨ s= -1)
    (H : x^2-1=(y^2-1)*(z^p+s)^2) :
    (z^p+s=2*y ∧ x=2*y^2-1) ∨ (s= -1 ∧ z^p=4*y^2 ∧ x=4*y^3-3*y) := by
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp₂)
  exact odd_prime_minus_classification_local hbound hexclude hp hp₂
    (fun _ _ _ _ hy hz hs hm H => odd_index_classification_from_bennett hb₂ hb₁ hfive hy hz hs hp₃ hpodd hm H)
    hx hy hz hs H

/-- The instance with coefficient three of Bennett and Skinner's theorem. -/
def BennettSkinnerThree : Prop :=
  ∀ (b w : ℤ) (k : ℕ), 0 < b → 1 < w → 4 ≤ k → IsCoprime w b → w^k+1 ≠ 3*b^2

/-- The uniqueness consequence of Bennett's cubic inequality, using the
solution `(1, 1)` of `|3 a³ - b³| ≤ 2`. -/
def BennettThreeCubicUniqueness : Prop :=
  ∀ (a b : ℤ), 0 < a → 0 < b → |3*a^3-b^3| ≤ 2 → a=1 ∧ b=1

private theorem index_five_formula (y : ℤ) : second y 5-1=(2*y)^2*((2*y)^2-3) := by
  have h := (second_odd_factors y 2).2
  rw [first_three,second_two] at h
  linear_combination h

private theorem index_five_nondvd_three {a z : ℤ} {k : ℕ} (ha : 4 ≤ a) (hk : 3 ≤ k)
    (hko : Odd k) (h₃ : ¬ (3 : ℤ) ∣ a) : a^2*(a^2-3) ≠ z^k := by
  intro H
  have hprime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hcop := (hprime.irreducible.coprime_iff_not_dvd.mpr h₃).symm.pow_left (m := 2)
  have hcop' : IsCoprime (a^2) (a^2-3) := by
    obtain ⟨b,c,h⟩ := hcop
    exact ⟨b+c,-c,by linear_combination h⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop' hko H
  have hlt : v < u := hko.pow_lt_pow.mp (by rw [← hu, ← hv]; omega)
  have hvK : (1 : ℤ)^k < v^k := by rw [← hv,one_pow]; nlinarith
  have hv1 : 1 < v := hko.pow_lt_pow.mp hvK
  have h₁ := pow_add_mul_le_add_pow (a := v) (b := (1 : ℤ)) (by omega) (by omega) k
  have h₂ : (v+1)^k ≤ u^k := pow_le_pow_left₀ (by omega) (by omega) _
  have h₃ : 2 ≤ v^(k-1) := (show 2 ≤ v by omega).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ v by omega) (show 1 ≤ k-1 by omega)))
  have hkZ : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have h₄ : (6 : ℤ) ≤ (k : ℤ)*v^(k-1) := by
    exact mul_le_mul hkZ h₃ (by norm_num) (by omega)
  linarith only [h₁,h₂,h₄,hu,hv]

private theorem cube_case_three {b w u : ℤ} (hb : 0 < b) (hw : 1 < w)
    (hB : BennettThreeCubicUniqueness) (H : w^3+1=3*b^2) (Hu : 27*b^2=u^3) : False := by
  have hprime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hu : (3 : ℤ) ∣ u := hprime.dvd_of_dvd_pow (n := 3) ⟨9*b^2,by linear_combination -Hu⟩
  obtain ⟨c,hc⟩ := hu
  have he : b^2=c^3 := by rw [hc] at Hu; linarith only [Hu]
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_pow] at hn
  obtain ⟨d,hd,_⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by decide : Nat.Coprime 2 3) hn
  have hb' : b=(d : ℤ)^3 := by
    have H := congrArg (Int.ofNat) hd
    change (↑b.natAbs : ℤ) = ↑(d^3) at H
    rwa [Int.natAbs_of_nonneg hb.le, Int.natCast_pow] at H
  have he' : 3*((d : ℤ)^2)^3-w^3=1 := by rw [hb'] at H; linear_combination -H
  have Habs : |3*((d : ℤ)^2)^3-w^3| ≤ 2 := by rw [he']; norm_num
  have Hd : 0 < (d : ℤ)^2 := by
    by_contra! h
    have := sq_nonneg (d : ℤ)
    have he := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d : ℤ) by positivity) h
    nlinarith only [he,hb,hb']
  exact (ne_of_gt hw) (hB ((d : ℤ)^2) w Hd (by omega) Habs).2

/-- Index five is excluded by elementary factorization and power gaps, with the
stated two Bennett inputs in the case where three divides the parameter. -/
theorem odd_exponent_index_five_from_bennett (hBS : BennettSkinnerThree)
    (hB : BennettThreeCubicUniqueness) : OddExponentIndexFiveExclusion := by
  intro y z k hy hz hk hko H
  have he : (2*y)^2*((2*y)^2-3)=z^k := by linear_combination H-index_five_formula y
  by_cases h : (3 : ℤ) ∣ 2*y
  · obtain ⟨b,hb⟩ := h
    have hb' : 2 ≤ b := by omega
    have hprod : 27*b^2*(3*b^2-1)=z^k := by rw [hb] at he; linear_combination he
    have hthree : IsCoprime (3*b^2-1) (3 : ℤ) := ⟨-1,b^2,by ring⟩
    have hb2 : IsCoprime (3*b^2-1) (b^2) := ⟨-1,3,by ring⟩
    have hcop : IsCoprime (3*b^2-1) (27*b^2) := by
      rw [show (27 : ℤ)=3^3 by norm_num]
      exact hthree.pow_right.mul_right hb2
    obtain ⟨⟨w,hw⟩,⟨u,hu⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd (c := z) hcop hko
      (by linear_combination hprod)
    have hw1 : 1 < w := hko.pow_lt_pow.mp (by rw [← hw,one_pow]; nlinarith)
    have Hw : w^k+1=3*b^2 := by linear_combination -hw
    have hc : IsCoprime w b := by
      cases k with
      | zero => omega
      | succ k =>
        exact ⟨-(w^k),3*b,by rw [pow_succ] at Hw; linear_combination -Hw⟩
    by_cases hk3 : k=3
    · subst k
      exact cube_case_three (by omega) hw1 hB Hw hu
    · exact hBS b w k (by omega) hw1 (by omega) hc Hw
  · exact index_five_nondvd_three (by omega) hk hko h he

end HaiWalsh.DiscriminantMinus
