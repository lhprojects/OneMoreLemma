import OML.HaiWalsh.DiscriminantMinusSmallEven
import OML.HaiWalsh.PellBinomialSeries

/-! Closed forms for the signed factors in the simultaneous-power comparison. -/

namespace HaiWalsh.DiscriminantMinus

private theorem pell_second_divided_difference (y : ℤ) (α t : ℝ) (hαt : α*t=1)
    (hy : α+t=2*(y : ℝ)) (hne : α-t ≠ 0) (n : ℕ) :
    (second y n : ℝ) = (α^n-t^n)/(α-t) := by
  have h (m : ℕ) : (second y m : ℝ)*(α-t) = α^m-t^m := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih ih' =>
      rw [second_recurrence,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
      rw [show (m+2 : ℕ) = m+1+1 by omega, pow_succ α (m+1),pow_succ t (m+1),
        pow_succ α m,pow_succ t m] at *
      linear_combination ((2 : ℝ)*y)*ih'-ih
        -(α^m*α-t^m*t)*hy+(α^m-t^m)*hαt
  exact (eq_div_iff hne).mpr (h n)

/-- The factor containing the earlier Pell coefficient is expressed using the
fundamental unit and its inverse. The other factor has the same formula with
the opposite sign and the next index. -/
theorem small_even_pell_factors_formula (y : ℤ) (α t s : ℝ) (r : ℕ)
    (hαt : α*t=1) (hy : α+t=2*(y : ℝ)) (ht : 0 < t) (ht' : t < 1) (hs : s^2=1) :
    (second y (r+1) : ℝ)+s*(second y r : ℝ) = α^r*(1-s*t^(2*r+1))/(1-s*t) ∧
    (second y (r+2) : ℝ)-s*(second y (r+1) : ℝ) = α^(r+1)*(1+s*t^(2*r+3))/(1+s*t) := by
  have hα : 0 < α := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg h ht.le
    linarith
  have hα1 : 1 < α := by nlinarith only [mul_pos hα (sub_pos.mpr ht'),hαt]
  have hne : α-t ≠ 0 := by linarith
  have hform (s : ℝ) (r : ℕ) (hs : s^2=1) :
      (second y (r+1) : ℝ)+s*(second y r : ℝ) = α^r*(1-s*t^(2*r+1))/(1-s*t) := by
    have hs' : s=1 ∨ s= -1 := by
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hs : s^2=(1:ℝ)^2))
    have h₁ : 1-s*t ≠ 0 := by rcases hs' with rfl | rfl <;> linarith
    have h₂ : α*(1+s*t)*(1-s*t)=α-t := by
      linear_combination -α*t^2*hs-t*hαt
    have h₃ : α+s = α*(1+s*t) := by linear_combination -s*hαt
    have h₄ : t+s=s*(1+s*t) := by linear_combination -t*hs
    have hp : α^r*t^r=1 := by rw [← mul_pow,hαt,one_pow]
    have h₅ : α^r*t^(2*r+1)=t^(r+1) := by
      rw [show 2*r+1=r+(r+1) by omega,pow_add,← mul_assoc,hp,one_mul]
    rw [pell_second_divided_difference y α t hαt hy hne,pell_second_divided_difference y α t hαt hy hne]
    rw [← mul_div_assoc,← add_div]
    apply (div_eq_div_iff hne h₁).mpr
    rw [pow_succ α,pow_succ t]
    apply mul_left_cancel₀ hα.ne'
    linear_combination α*(1-s*t)*α^r*h₃-α*(1-s*t)*t^r*h₄
      +(α^r*α-t^r*s)*h₂+((α-t)*s*α)*h₅+((α-t)*s*t^r)*hαt
  constructor
  · exact hform s r hs
  · have H := hform (-s) (r+1) (by rwa [neg_sq])
    rw [show r+1+1=r+2 by omega,show 2*(r+1)+1=2*r+3 by omega] at H
    simpa only [neg_mul,sub_eq_add_neg,neg_neg] using H

/-- Each correction in the even-index factor comparison lies between the
indicated reciprocal bounds and on the side of one prescribed by its sign. -/
theorem small_even_factor_fraction_bounds {t s : ℝ} {n : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hn : 1 < n) (hs : s=1 ∨ s= -1) :
    (1+t)⁻¹ < (1-s*t^n)/(1-s*t) ∧ (1-s*t^n)/(1-s*t) < (1-t)⁻¹ ∧
      (s=1 → 1 < (1-s*t^n)/(1-s*t)) ∧ (s= -1 → (1-s*t^n)/(1-s*t) < 1) := by
  have hpow : 0 < t^n := pow_pos ht _
  have hlt : t^n < t := by
    simpa only [pow_one] using (pow_lt_pow_right_of_lt_one₀ ht ht' hn)
  have hp : 0 < 1+t := by linarith
  have hm : 0 < 1-t := by linarith
  rcases hs with rfl | rfl
  · simp only [one_mul]
    have hM : 1 < (1-t^n)/(1-t) := (lt_div_iff₀ hm).mpr (by linarith)
    have hP : (1+t)⁻¹ < 1 := by
      rw [← one_div]
      exact (div_lt_iff₀ hp).mpr (by linarith)
    refine ⟨hP.trans hM,?_,fun _ => hM,?_⟩
    · rw [← one_div]
      exact div_lt_div_of_pos_right (by linarith) hm
    · norm_num
  · simp only [neg_one_mul,sub_neg_eq_add]
    have hM : (1+t^n)/(1+t) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    have hP : 1 < (1-t)⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff₀ hm).mpr (by linarith)
    refine ⟨?_,hM.trans hP,?_,fun _ => hM⟩
    · rw [← one_div]
      exact div_lt_div_of_pos_right (by linarith) hp
    · norm_num

/-- Positive corrections with opposite signs around one produce unequal
normalized powers. Their distance is bounded by the two endpoint powers. -/
theorem small_even_normalized_comparison {t u v A B C : ℝ} (ht : 0 < t) (ht' : t < 1)
    (huv : v ≤ u) (hv : 0 < v) (hC : 0 < C) (hAl : (1+t)⁻¹ < A) (hAu : A < (1-t)⁻¹)
    (hBl : (1+t)⁻¹ < B) (hBu : B < (1-t)⁻¹) (hAB : (1 < A ∧ B < 1) ∨ (A < 1 ∧ 1 < B)) :
    0 < |C*A^u-C*B^v| ∧ |C*A^u-C*B^v| ≤ C*((1-t)^(-u)-(1+t)^(-u)) := by
  have hP : 0 < 1+t := by positivity
  have hM : 0 < 1-t := by linarith
  have hu : 0 < u := hv.trans_le huv
  have hA : 0 < A := (inv_pos.mpr hP).trans hAl
  have hB : 0 < B := (inv_pos.mpr hP).trans hBl
  have hL : (1+t)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hP).mpr (by linarith)
  have hR : 1 ≤ (1-t)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hM).mpr (by linarith)
  have hLa := Real.rpow_le_rpow (inv_pos.mpr hP).le hAl.le hu.le
  have hRa := Real.rpow_le_rpow hA.le hAu.le hu.le
  have hLb := (Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hP) hL huv).trans
    (Real.rpow_le_rpow (inv_pos.mpr hP).le hBl.le hv.le)
  have hRb := (Real.rpow_le_rpow hB.le hBu.le hv.le).trans (Real.rpow_le_rpow_of_exponent_le hR huv)
  have H : |A^u-B^v| ≤ ((1-t)⁻¹)^u-((1+t)⁻¹)^u := by
    rw [abs_le]
    constructor <;> linarith only [hLa,hRa,hLb,hRb]
  rw [← mul_sub,abs_mul,abs_of_pos hC]
  refine ⟨mul_pos hC (abs_pos.mpr ?_),?_⟩
  · apply sub_ne_zero.mpr
    rcases hAB with ⟨hA',hB'⟩ | ⟨hA',hB'⟩
    · have h₁ := Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by norm_num) hA' hu
      have h₂ := Real.rpow_lt_rpow hB.le hB' hv
      rw [Real.one_rpow] at h₁ h₂
      exact ne_of_gt (h₂.trans h₁)
    · have h₁ := Real.rpow_lt_rpow hA.le hA' hu
      have h₂ := Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by norm_num) hB' hv
      rw [Real.one_rpow] at h₁ h₂
      exact ne_of_lt (h₁.trans h₂)
  · rw [Real.inv_rpow hM.le, Real.inv_rpow hP.le] at H
    rw [Real.rpow_neg hM.le,Real.rpow_neg hP.le]
    exact mul_le_mul_of_nonneg_left H hC.le

/-- The binomial-series upper bound used by the large-prime comparison. -/
def SmallEvenBinomialBound : Prop :=
  ∀ t u : ℝ, 0 < t → t < 1/3 → 0 < u → u ≤ 1 →
    (1-t)^(-u)-(1+t)^(-u) ≤ 2*u*t/(1-t^2)

/-- The large-prime estimate follows from the single binomial-series bound.
The Pell formulas, positivity, nonvanishing, root conversion and normalization
are checked here. -/
theorem small_even_large_prime_estimate_of_binomial (hseries : SmallEvenBinomialBound) :
    SmallEvenLargePrimeEstimate := by
  intro y s a b n p hy hs hn hn₉ hp hpN hA hB
  let r := n-1
  have hrn : r+1=n := by dsimp [r]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2-1)
  let t := α⁻¹
  have hα : 3 < α := by
    have H := (Real.lt_sqrt (show 0 ≤ (y : ℝ)-1 by linarith)).mpr
      (show ((y : ℝ)-1)^2 < (y : ℝ)^2-1 by nlinarith)
    dsimp [α]
    linarith
  have hα₀ : 0 < α := by linarith
  have hαt : α*t=1 := mul_inv_cancel₀ hα₀.ne'
  have ht : 0 < t := inv_pos.mpr hα₀
  have htt : t < 1/3 := by
    dsimp [t]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hα
  have ht' : t < 1 := by linarith
  have hyt : α+t=2*(y : ℝ) := by
    have htα : t=(y : ℝ)-Real.sqrt ((y : ℝ)^2-1) := by
      apply inv_eq_of_mul_eq_one_right
      dsimp [α]
      linear_combination -(Real.sq_sqrt (show 0 ≤ (y : ℝ)^2-1 by nlinarith))
    rw [htα]
    dsimp [α]
    ring
  have hs' : (s : ℝ)=1 ∨ (s : ℝ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hss : (s : ℝ)^2=1 := by rcases hs' with he | he <;> rw [he] <;> norm_num
  let A := (1-(s : ℝ)*t^(2*r+1))/(1-(s : ℝ)*t)
  let B := (1+(s : ℝ)*t^(2*r+3))/(1+(s : ℝ)*t)
  obtain ⟨hl,hu,hAplus,hAminus⟩ := small_even_factor_fraction_bounds ht ht' (show 1 < 2*r+1 by omega) hs'
  change (1+t)⁻¹ < A at hl
  change A < (1-t)⁻¹ at hu
  obtain ⟨hl',hu',hBplus,hBminus⟩ := small_even_factor_fraction_bounds ht ht'
    (show 1 < 2*r+3 by omega) (s := -(s : ℝ)) (by rcases hs' with he | he <;> rw [he] <;> norm_num)
  simp only [neg_mul,sub_neg_eq_add] at hl' hu' hBplus hBminus
  change (1+t)⁻¹ < B at hl'
  change B < (1-t)⁻¹ at hu'
  have hA0 : 0 < A := (inv_pos.mpr (by positivity)).trans hl
  have hB0 : 0 < B := (inv_pos.mpr (by positivity)).trans hl'
  have hsign : (1 < A ∧ B < 1) ∨ (A < 1 ∧ 1 < B) := by
    rcases hs' with he | he
    · exact Or.inl ⟨hAplus he,hBminus (by rw [he])⟩
    · exact Or.inr ⟨hAminus he,hBplus (by rw [he,neg_neg])⟩
  obtain ⟨hfa,hfb⟩ := small_even_pell_factors_formula y α t s r hαt hyt ht ht' hss
  rw [hrn] at hfa hfb
  rw [show r+2=n+1 by omega] at hfb
  have haEq : (a : ℝ)^p=α^r*A := by
    have H := congrArg (Int.castRingHom ℝ) hA
    change ((↑(second y n+s*second y (n-1)) : ℝ)) = ↑(a^p) at H
    push_cast at H
    exact H.symm.trans (by simpa only [A,r,mul_div_assoc] using hfa)
  have hbEq : (b : ℝ)^p=α^n*B := by
    have H := congrArg (Int.castRingHom ℝ) hB
    change ((↑(second y (n+1)-s*second y n) : ℝ)) = ↑(b^p) at H
    push_cast at H
    exact H.symm.trans (by simpa only [B,mul_div_assoc] using hfb)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : p ≠ 2 := by
    have H₁ := Nat.mul_le_mul_right (n-1) hn
    have H₂ := Nat.mul_le_mul_left 3 (show 2 ≤ n-1 by omega)
    omega
  have hpo : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have hapos : 0 < (a : ℝ) := hpo.pow_lt_pow.mp (by rw [zero_pow hp.ne_zero,haEq]; positivity)
  have hbpos : 0 < (b : ℝ) := hpo.pow_lt_pow.mp (by rw [zero_pow hp.ne_zero,hbEq]; positivity)
  let u := (n : ℝ)/p
  let v := (r : ℝ)/p
  let e := (r : ℝ)*u
  let C := α^e
  have huv : v ≤ u := by
    dsimp [v,u]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show r ≤ n by omega)) hp0.le
  have hV : 0 < v := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    exact div_pos hr' hp0
  have hU : 0 < u := hV.trans_le huv
  have he1 : e ≤ 1 := by
    have H : (r : ℝ)*(n : ℝ) ≤ p := by
      exact_mod_cast (show r*n ≤ p by rw [mul_comm]; exact hpN)
    dsimp [e,u]
    rw [← mul_div_assoc]
    exact (div_le_one hp0).mpr H
  have hu1 : u ≤ 1 := by
    have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (by nlinarith only [mul_nonneg (sub_nonneg.mpr hR) hU.le] : u ≤ e).trans he1
  have hC : 0 < C := Real.rpow_pos_of_pos hα₀ _
  have hCt : C*t ≤ 1 := by
    have H := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ α by linarith) he1
    rw [Real.rpow_one] at H
    exact (mul_le_mul_of_nonneg_right H ht.le).trans_eq hαt
  have hrpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (x^p)^((q : ℝ)/p)=x^q := by
    rw [← Real.rpow_natCast_mul hx, mul_div_cancel₀ _ hp0.ne',Real.rpow_natCast]
  have ha₁ : (a : ℝ)^n=C*A^u := by
    rw [← hrpow _ hapos.le n,haEq,Real.mul_rpow (by positivity) hA0.le,← Real.rpow_natCast_mul hα₀.le]
  have hb₁ : (b : ℝ)^r=C*B^v := by
    rw [← hrpow _ hbpos.le r,hbEq,Real.mul_rpow (by positivity) hB0.le,← Real.rpow_natCast_mul hα₀.le]
    have he : (n : ℝ)*((r : ℝ)/p)=e := by dsimp [e,u]; ring
    rw [he]
  obtain ⟨hpos,hgap⟩ := small_even_normalized_comparison ht ht' huv hV hC hl hu hl' hu' hsign
  have H := mul_le_mul_of_nonneg_left (hseries t u ht htt hU hu1) hC.le
  refine ⟨t,C*t,ht,htt,by positivity,hCt,?_,?_⟩
  · push_cast
    rwa [show n-1=r by rfl,ha₁,hb₁]
  · push_cast
    rw [show n-1=r by rfl,ha₁,hb₁]
    calc
      |C*A^u-C*B^v| ≤ C*((1-t)^(-u)-(1+t)^(-u)) := hgap
      _ ≤ C*(2*u*t/(1-t^2)) := H
      _ = 2*u*(C*t)/(1-t^2) := by ring

/-- The binomial-series identity at the two arguments used by Appendix I.
The recurrence is the one for the coefficients of `(1-X)^(-u)`. -/
def SmallEvenBinomialSeries : Prop :=
  ∀ t u : ℝ, 0 < t → t < 1/3 → 0 < u → u ≤ 1 →
    ∃ c : ℕ → ℝ, c 1=u ∧ (∀ n : ℕ, c (n+2)=(u+(n : ℝ)+1)/((n : ℝ)+2)*c (n+1)) ∧
      HasSum (fun n : ℕ => c n * t^n) ((1-t)^(-u)) ∧
      HasSum (fun n : ℕ => c n * (-t)^n) ((1+t)^(-u))

/-- The binomial-series bound follows by majorizing the odd coefficients with a
geometric series. The recurrence suffices for the uniform coefficient bound. -/
theorem small_even_binomial_bound_of_series (H : SmallEvenBinomialSeries) : SmallEvenBinomialBound := by
  intro t u ht ht' hu hu'
  obtain ⟨c,hc₁,hrec,hts,hnts⟩ := H t u ht ht' hu hu'
  have hc : ∀ n : ℕ, 0 ≤ c (n+1) ∧ c (n+1) ≤ u := by
    intro n
    induction n with
    | zero => simpa [hc₁] using hu.le
    | succ n ih =>
      change 0 ≤ c (n+2) ∧ c (n+2) ≤ u
      rw [hrec]
      have hn : (0 : ℝ) ≤ n := by positivity
      have H₀ : 0 ≤ (u+(n : ℝ)+1)/((n : ℝ)+2) := div_nonneg (by linarith) (by linarith)
      have H₁ : (u+(n : ℝ)+1)/((n : ℝ)+2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      exact ⟨mul_nonneg H₀ ih.1,(mul_le_of_le_one_left ih.1 H₁).trans ih.2⟩
  have htp : ‖t‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos ht]; linarith
  have htn : ‖-t‖ < 1 := by simpa only [norm_neg] using htp
  have hTs := (hts.sub hnts)
  have hB := ((hasSum_geometric_of_norm_lt_one htp).sub (hasSum_geometric_of_norm_lt_one htn)).mul_left u
  have hpoint (n : ℕ) : c n*t^n-c n*(-t)^n ≤ u*(t^n-(-t)^n) := by
    cases n with
    | zero => simp
    | succ n =>
      rcases Nat.even_or_odd (n+1) with he | ho
      · rw [he.neg_pow]; ring_nf; exact le_rfl
      · rw [ho.neg_pow, ← mul_sub]
        exact mul_le_mul_of_nonneg_right (hc n).2 (by linarith only [pow_nonneg ht.le (n+1)])
  have hB' := Summable.tsum_le_tsum hpoint hTs.summable hB.summable
  rw [hTs.tsum_eq,hB.tsum_eq,sub_neg_eq_add] at hB'
  have hp : (1+t) ≠ 0 := by linarith
  have hm : (1-t) ≠ 0 := by linarith
  have hpm : 1-t^2 ≠ 0 := by nlinarith only [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+t by linarith)]
  have he : u*((1-t)⁻¹-(1+t)⁻¹) = 2*u*t/(1-t^2) := by field_simp; ring
  rwa [he] at hB'

/-- The binomial series needed by the small even-index comparison is Mathlib's
real binomial expansion with alternating signs removed. -/
theorem small_even_binomial_series : SmallEvenBinomialSeries := by
  intro t u ht ht' hu hu'
  let c (n : ℕ) := (-1 : ℝ)^n*Ring.choose (-u) n
  refine ⟨c,by simp [c],?_,?_,?_⟩
  · intro n
    unfold c
    rw [show n+2=n+1+1 by omega,pow_succ (-1 : ℝ),choose_succ_eq_mul_div,Nat.cast_succ]
    ring
  · have H := hasSum_real_choose_mul_pow (a := -u) (x := -t) (by rw [abs_neg,abs_of_pos ht]; linarith)
    rw [← sub_eq_add_neg] at H
    apply H.congr_fun
    intro n
    simp only [c,show -t=(-1 : ℝ)*t by ring,mul_pow]
    ring
  · have H := hasSum_real_choose_mul_pow (a := -u) (x := t) (by rw [abs_of_pos ht]; linarith)
    apply H.congr_fun
    intro n
    change (-1 : ℝ)^n*Ring.choose (-u) n*(-t)^n=Ring.choose (-u) n*t^n
    rw [mul_comm ((-1 : ℝ)^n),mul_assoc,← mul_pow]
    ring

/-- The large-prime input to Appendix I follows from the actual real binomial series. -/
theorem small_even_large_prime_estimate : SmallEvenLargePrimeEstimate :=
  small_even_large_prime_estimate_of_binomial (small_even_binomial_bound_of_series small_even_binomial_series)

end HaiWalsh.DiscriminantMinus
