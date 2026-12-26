import OML.HaiWalsh.DiscriminantMinusCutoff

/-! The integer comparisons in the small even-index exclusion. -/

namespace HaiWalsh.DiscriminantMinus

private theorem index_choice_exists (n p : ℕ) (hp : 2 ≤ p) :
    ∃ h : ℕ, 0 < h ∧ h < p ∧ (n*h)%p ≤ h := by
  refine ⟨p-1,by omega,by omega,?_⟩
  have := Nat.mod_lt (n*(p-1)) (by omega : 0 < p)
  omega

/-- The least index used in the coefficient calculation for the small-prime
simultaneous powers. -/
noncomputable def leastIndexChoice (n p : ℕ) (hp : 2 ≤ p) : ℕ :=
  Nat.find (index_choice_exists n p hp)

/-- The chosen exponents are nonnegative and give the required integral
leading exponent `r`, which is strictly between zero and `n`. -/
theorem leastIndexChoice_arithmetic (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    let h := leastIndexChoice n p hp
    let i := (n*h)%p
    let j := h-i
    let r := (n*h)/p
    0 < h ∧ h < p ∧ i+j=h ∧ 0 < r ∧ r < n ∧ r*p=(n-1)*i+n*j := by
  dsimp only
  let h := leastIndexChoice n p hp
  let i := (n*h)%p
  let j := h-i
  let r := (n*h)/p
  change 0 < h ∧ h < p ∧ i+j=h ∧ 0 < r ∧ r < n ∧ r*p=(n-1)*i+n*j
  obtain ⟨hh,hp',hi⟩ := Nat.find_spec (index_choice_exists n p hp)
  change 0 < h at hh
  change h < p at hp'
  change i ≤ h at hi
  have hij : i+j=h := by dsimp [j]; omega
  have H := Nat.mod_add_div (n*h) p
  change i+p*r=n*h at H
  have hnr : r < n := by
    have H₁ : n*h < n*p := Nat.mul_lt_mul_of_pos_left hp' (by omega)
    have H₂ : p*r < p*n := by rw [mul_comm p n]; omega
    exact Nat.lt_of_mul_lt_mul_left H₂
  have hr : 0 < r := by
    by_contra! hR
    have hr0 : r=0 := Nat.eq_zero_of_le_zero hR
    have nh : 2*h ≤ n*h := Nat.mul_le_mul_right h hn
    rw [hr0,mul_zero,add_zero] at H
    omega
  refine ⟨hh,hp',hij,hr,hnr,?_⟩
  have hN : n*i+n*j=n*h := by rw [← Nat.mul_add,hij]
  have hi' : (n-1)*i+i=n*i := by
    rw [← Nat.succ_mul, show (n-1).succ=n by omega]
  rw [mul_comm r p]
  omega

/-- The combined numerator in the approximation is itself an integral
power whenever both factors are such powers. -/
theorem integer_power_product {A B a b : ℤ} {p i j : ℕ} (hA : A=a^p) (hB : B=b^p) :
    A^i*B^j=(a^i*b^j)^p := by
  simp only [hA,hB,mul_pow,← pow_mul]
  rw [mul_comm p i,mul_comm p j]

/-- A nonzero integer cannot have absolute value strictly below one, phrased for
its real image. -/
private theorem int_abs_not_small (z : ℤ) (h₀ : 0 < |(z : ℝ)|) (h₁ : |(z : ℝ)| < 1) : False := by
  have H₀ : (0 : ℤ) < |z| := by exact_mod_cast h₀
  have H₁ : |z| < (1 : ℤ) := by exact_mod_cast h₁
  omega

/-- The low-prime approximation from Appendix I excludes an integral numerator
once the three uniform coefficient bounds have been supplied. -/
theorem approximation_excludes_integrality {Q Z : ℤ} {R δ d t : ℝ} {D : ℕ}
    (hD : 0 < D) (hDmax : D ≤ 16807) (ht : 0 < t) (htmax : t < 1/1000)
    (hδ : 1/100 < δ) (hδD : (D : ℝ)*δ < 882) (hd : |d|=δ)
    (hZ : (D : ℝ)*R=Z) (happrox : |(Q : ℝ)-R-d*t| < 4*t^2) : False := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hDmax' : (D : ℝ) ≤ 16807 := by exact_mod_cast hDmax
  have hlow : 0 < |(Q : ℝ)-R| := by
    by_contra! hn
    have he := abs_nonpos_iff.mp hn
    rw [he,zero_sub,abs_neg,abs_mul,hd,abs_of_pos ht] at happrox
    have H₁ := mul_lt_mul_of_pos_right (show 4*t < δ by linarith) ht
    linarith only [happrox,H₁]
  have h₁ := abs_add_le ((Q : ℝ)-R-d*t) (d*t)
  rw [sub_add_cancel,abs_mul,hd,abs_of_pos ht] at h₁
  have h₂ : (D : ℝ)*|(Q : ℝ)-R| < (D : ℝ)*(4*t^2+δ*t) := by
    apply mul_lt_mul_of_pos_left _ hD'
    linarith only [h₁,happrox]
  have ht2 : t^2 ≤ (1/1000 : ℝ)^2 := pow_le_pow_left₀ ht.le htmax.le _
  have H₁ := mul_le_mul hDmax' ht2 (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 16807)
  have H₂ := mul_le_mul hδD.le htmax.le ht.le (by norm_num : (0 : ℝ) ≤ 882)
  have hlt : (D : ℝ)*|(Q : ℝ)-R| < 1 := by
    nlinarith only [h₂,H₁,H₂]
  have he : |(((D : ℤ)*Q-Z : ℤ) : ℝ)| = (D : ℝ)*|(Q : ℝ)-R| := by
    push_cast
    rw [← hZ,← mul_sub,abs_mul,abs_of_pos hD']
  exact int_abs_not_small ((D : ℤ)*Q-Z) (by rw [he]; positivity) (he ▸ hlt)

/-- The upper bound from the binomial series in the large-prime comparison,
together with the nonvanishing supplied by the opposite signs of the corrections. -/
def SmallEvenLargePrimeEstimate : Prop :=
  ∀ (y s a b : ℤ) (n p : ℕ), 2 ≤ y → (s=1 ∨ s= -1) → 3 ≤ n → n ≤ 9 →
    p.Prime → n*(n-1) ≤ p → second y n+s*second y (n-1)=a^p →
    second y (n+1)-s*second y n=b^p →
    ∃ t c : ℝ, 0 < t ∧ t < 1/3 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      0 < |((a^n-b^(n-1) : ℤ) : ℝ)| ∧
      |((a^n-b^(n-1) : ℤ) : ℝ)| ≤ 2*((n : ℝ)/p)*c/(1-t^2)

/-- The low-prime approximation and coefficient bounds used above the finite range. -/
def SmallEvenLowPrimeEstimate : Prop :=
  ∀ (y s a b : ℤ) (n p : ℕ), 500 < y → (s=1 ∨ s= -1) → 3 ≤ n → n ≤ 9 →
    p.Prime → (hp₃ : 3 ≤ p) → p < n*(n-1) →
    second y n+s*second y (n-1)=a^p → second y (n+1)-s*second y n=b^p →
    let h := leastIndexChoice n p (by omega : 2 ≤ p)
    let i := (n*h)%p
    let j := h-i
    let Q := a^i*b^j
    let t := (((y : ℝ)+Real.sqrt ((y : ℝ)^2-1)))⁻¹
    ∃ (D : ℕ) (Z : ℤ) (R δ d : ℝ), 0 < D ∧ D ≤ 16807 ∧ 1/100 < δ ∧
      (D : ℝ)*δ < 882 ∧ |d|=δ ∧ (D : ℝ)*R=Z ∧ |(Q : ℝ)-R-d*t| < 4*t^2

/-- The finite check for small prime exponents and parameters at most five hundred. -/
def SmallEvenFiniteExclusion : Prop :=
  ∀ (y z s : ℤ) (n p : ℕ), 2 ≤ y → y ≤ 500 → 0 < z → (s=1 ∨ s= -1) →
    3 ≤ n → n ≤ 9 → p.Prime → 3 ≤ p → p < n*(n-1) → second y (2*n) ≠ z^p+s

private theorem large_prime_integer_contradiction {a b : ℤ} {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (H : n*(n-1) ≤ p) {t c : ℝ} (ht : 0 < t) (ht' : t < 1/3) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h₁ : 0 < |((a^n-b^(n-1) : ℤ) : ℝ)|)
    (h₂ : |((a^n-b^(n-1) : ℤ) : ℝ)| ≤ 2*((n : ℝ)/p)*c/(1-t^2)) : False := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hdiv : (n : ℝ)/p ≤ 3/7 := by
    rw [div_le_iff₀ hp0]
    by_cases hn3 : n=3
    · subst n
      norm_num at H
      have hp7 : 7 ≤ p := by
        by_contra! h
        have he : p=6 := by omega
        subst p
        exact (by decide : ¬ Nat.Prime 6) hp
      have hp7' : (7 : ℝ) ≤ p := by exact_mod_cast hp7
      norm_num
      linarith
    · have hNP : n*3 ≤ p := (Nat.mul_le_mul_left n (by omega)).trans H
      have hNP' : (n : ℝ)*3 ≤ p := by exact_mod_cast hNP
      linarith

  have hNum : 2*((n : ℝ)/p)*c ≤ 6/7 := by
    have H' := mul_le_mul hdiv hc' hc (by norm_num : (0 : ℝ) ≤ 3/7)
    linarith only [H']
  have hs : t^2 ≤ (1/3 : ℝ)^2 := pow_le_pow_left₀ ht.le ht'.le _
  have hd : 0 < 1-t^2 := by norm_num at hs; linarith
  have hlt : 2*((n : ℝ)/p)*c/(1-t^2) < 1 := (div_lt_iff₀ hd).mpr (by norm_num at hs; linarith)
  exact int_abs_not_small _ h₁ (h₂.trans_lt hlt)

private theorem low_prime_t_bound {y : ℤ} (hy : 500 < y) :
    let t := (((y : ℝ)+Real.sqrt ((y : ℝ)^2-1)))⁻¹
    0 < t ∧ t < 1/1000 := by
  have hy' : (501 : ℝ) ≤ y := by exact_mod_cast (show 501 ≤ y by omega)
  have hs : (y : ℝ)-1 ≤ Real.sqrt ((y : ℝ)^2-1) := by
    apply (Real.le_sqrt (by linarith) (by nlinarith)).mpr
    nlinarith
  have ha : 1000 < ((y : ℝ)+Real.sqrt ((y : ℝ)^2-1)) := by linarith
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1000) ha

/-- The even indices from six through eighteen are excluded by the two
approximation inputs, their coefficient bounds, and the finite exclusion.
The simultaneous-power extraction and the integer contradictions are verified. -/
theorem even_index_exclusion_from_estimates (hlarge : SmallEvenLargePrimeEstimate)
    (hsmall : SmallEvenLowPrimeEstimate) (hfinite : SmallEvenFiniteExclusion) : EvenIndexExclusion := by
  intro y z s m p hy hz hs hp hp₂ hm hm₆ hm₁₈ H
  obtain ⟨n,hn⟩ := hm
  have hn₃ : 3 ≤ n := by omega
  have hn₉ : n ≤ 9 := by omega
  have hn' : n-1+1=n := by omega
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp₂)
  have H' : second y (2*((n-1)+1))-s=z^p := by rw [hn',show 2*n=m by omega,H]; ring
  obtain ⟨a,b,hA,hB⟩ := second_even_simultaneous_powers
    (show s^2=1 by rcases hs with rfl | rfl <;> norm_num) hodd H'
  rw [hn'] at hA
  rw [show n-1+2=n+1 by omega,hn'] at hB
  by_cases h : n*(n-1) ≤ p
  · obtain ⟨t,c,ht,ht',hc,hc',h₁,h₂⟩ := hlarge y s a b n p hy hs hn₃ hn₉ hp h hA hB
    exact large_prime_integer_contradiction hn₃ hp h ht ht' hc hc' h₁ h₂
  · have hh := Nat.lt_of_not_ge h
    by_cases hY : y ≤ 500
    · exact hfinite y z s n p hy hY hz hs hn₃ hn₉ hp hp₃ hh (by simpa only [two_mul,← hn] using H)
    · obtain ⟨D,Z,R,δ,d,hD,hDmax,hδ,hδD,hd,hZ,happrox⟩ := hsmall y s a b n p
        (lt_of_not_ge hY) hs hn₃ hn₉ hp hp₃ hh hA hB
      obtain ⟨ht,ht'⟩ := low_prime_t_bound (lt_of_not_ge hY)
      exact approximation_excludes_integrality hD hDmax ht ht' hδ hδD hd hZ happrox

end HaiWalsh.DiscriminantMinus
