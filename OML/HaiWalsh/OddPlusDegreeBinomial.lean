import OML.HaiWalsh.PellBinomialSeries
import OML.HaiWalsh.OddPlusDegreeGap
import OML.HaiWalsh.OddPlusDegreeAnalytic
import Mathlib.Algebra.GCDMonoid.Finset

/-! The common-prime binomial tail in the above-square Pell comparison. -/

namespace HaiWalsh

/-- The rational coefficients of `(1+X)^(-1/p)`. -/
noncomputable def oddPlusDegreeCoeff (p n : ℕ) : ℚ := Ring.choose (-(1/(p : ℚ))) n

@[simp] theorem oddPlusDegreeCoeff_zero (p : ℕ) : oddPlusDegreeCoeff p 0=1 := by
  simp [oddPlusDegreeCoeff]

/-- The recurrence used in the coefficient table. -/
theorem oddPlusDegreeCoeff_succ {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    oddPlusDegreeCoeff p (n+1) = -(((p : ℚ)*n+1)/((p : ℚ)*(n+1)))*oddPlusDegreeCoeff p n := by
  unfold oddPlusDegreeCoeff
  rw [choose_succ_eq_mul_div]
  have hP : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hN : (n : ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

@[simp] theorem oddPlusDegreeCoeff_cast (p n : ℕ) :
    (oddPlusDegreeCoeff p n : ℝ) = Ring.choose (-(1/(p : ℝ))) n := by
  simpa [oddPlusDegreeCoeff] using Ring.map_choose (Rat.castHom ℝ) (-(1/(p : ℚ))) n

/-- The real coefficient absolute values are bounded by one. -/
theorem oddPlusDegreeCoeff_abs_le_one {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |(oddPlusDegreeCoeff p n : ℝ)| ≤ 1 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddPlusDegreeCoeff_succ hp.ne']
    push_cast
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity)]
    have he : (((p : ℝ)*n+1)/((p : ℝ)*(n+1))) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith only [hp']
    exact mul_le_of_le_one_left (abs_nonneg _) he |>.trans ih

/-- The nonzero binomial coefficients decrease strictly in absolute value
when the exponent denominator is at least two. -/
theorem odd_plus_degree_coeff_abs_succ_lt {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    |(oddPlusDegreeCoeff p (n+1) : ℝ)| < |(oddPlusDegreeCoeff p n : ℝ)| := by
  have hp0 : p ≠ 0 := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hN (n : ℕ) : oddPlusDegreeCoeff p n ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [oddPlusDegreeCoeff_succ hp0]
      exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by positivity) (by positivity))) ih
  have hPos : 0 < |(oddPlusDegreeCoeff p n : ℝ)| := abs_pos.mpr (by exact_mod_cast hN n)
  rw [oddPlusDegreeCoeff_succ hp0]
  push_cast
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity)]
  have he : (((p : ℝ)*n+1)/((p : ℝ)*(n+1))) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith only [hp']
  simpa only [one_mul] using mul_lt_mul_of_pos_right he hPos

/-- The trace expression used for the rational comparison in Appendix I. -/
noncomputable def oddPlusDegreeTraceApprox (p h : ℕ) (α t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (h+1), (oddPlusDegreeCoeff p l : ℝ)*(α^(2*(h-l)+1)-t^(2*(h-l)+1))

private theorem oddPlusDegree_tail_majorant {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    HasSum (fun n : ℕ => t^3*(t^2)^n) (t^3/(1-t^2)) := by
  have h₁ : t^2 < 1 := by nlinarith only [mul_pos ht (show 0 < 1/2-t by linarith),ht']
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (sq_nonneg t) h₁).mul_left (t^3)

private theorem oddPlusDegree_tail_prefix_bound {t : ℝ} (ht : 0 < t) (ht' : t < 1/2)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ 1) (h : ℕ) :
    |∑ l ∈ Finset.range h, c l*t^(2*(h-l)+1)| ≤ t^3/(1-t^2) := by
  have hmajor := oddPlusDegree_tail_majorant ht ht'
  calc
    |∑ l ∈ Finset.range h, c l*t^(2*(h-l)+1)| ≤ ∑ l ∈ Finset.range h, |c l*t^(2*(h-l)+1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range h, t^(2*(h-l)+1) := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht.le _)]
      exact mul_le_of_le_one_left (pow_nonneg ht.le _) (hc l)
    _ = ∑ l ∈ Finset.range h, t^3*(t^2)^l := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l < h := Finset.mem_range.mp hl
      rw [← pow_mul,← pow_add]
      congr 1
      omega
    _ ≤ t^3/(1-t^2) := by
      rw [← hmajor.tsum_eq]
      exact Summable.sum_le_tsum _ (fun n _ => by positivity) hmajor.summable

private theorem oddPlusDegree_tail_series_bound {α t : ℝ} (ht : 0 < t) (ht' : t < 1/2)
    (hαt : α*t=1) (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ 1) (h : ℕ)
    (hs : Summable (fun n : ℕ => c n*(t^2)^n)) :
    |α^(2*h+1)*(∑' n : ℕ, c (n+(h+2))*(t^2)^(n+(h+2)))| ≤ t^3/(1-t^2) := by
  have hmajor := oddPlusDegree_tail_majorant ht ht'
  have hA := ((summable_nat_add_iff (h+2)).mpr hs).mul_left (α^(2*h+1))
  rw [← tsum_mul_left]
  change ‖(∑' n : ℕ, α^(2*h+1)*(c (n+(h+2))*(t^2)^(n+(h+2))))‖ ≤ _
  refine (norm_tsum_le_tsum_norm hA.norm).trans ?_
  rw [← hmajor.tsum_eq]
  apply Summable.tsum_le_tsum _ hA.norm hmajor.summable
  intro n
  have H : α^(2*h+1)*(t^2)^(n+(h+2))=t^3*(t^2)^n := by
    rw [← pow_mul t,show 2*(n+(h+2))=(2*h+1)+(3+2*n) by omega,pow_add t,
      ← mul_assoc,← mul_pow,hαt,one_pow,one_mul,pow_add,pow_mul]
  rw [Real.norm_eq_abs,mul_left_comm,H,abs_mul,abs_of_nonneg (show 0 ≤ t^3*(t^2)^n by positivity)]
  exact mul_le_of_le_one_left (by positivity) (hc _)

/-- The nonconstant terms of the normalized binomial expansion left after the
trace subtraction have absolute sum at most `2t³/(1−t²)`. -/
theorem odd_plus_degree_binomial_tail {p h : ℕ} (hp : 0 < p) {α t : ℝ}
    (ht : 0 < t) (ht' : t < 1/2) (hαt : α*t=1) :
    |α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))-oddPlusDegreeTraceApprox p h α t
      -((oddPlusDegreeCoeff p h : ℝ)+(oddPlusDegreeCoeff p (h+1) : ℝ))*t| ≤ 2*t^3/(1-t^2) := by
  let c (n : ℕ) := (oddPlusDegreeCoeff p n : ℝ)
  have hc : ∀ n : ℕ, |c n| ≤ 1 := oddPlusDegreeCoeff_abs_le_one hp
  have ht2 : |t^2| < 1 := by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith only [ht,ht']
  have hsum : HasSum (fun n : ℕ => c n*(t^2)^n) ((1+t^2)^(-(1/(p : ℝ)))) := by
    simpa only [c,oddPlusDegreeCoeff_cast] using hasSum_real_choose_mul_pow ht2
  have hs := hsum.summable
  have hpfx (l : ℕ) (hl : l ≤ h) : α^(2*h+1)*(t^2)^l=α^(2*(h-l)+1) := by
    rw [← pow_mul,show 2*h+1=2*(h-l)+1+2*l by omega,pow_add,mul_assoc,← mul_pow,hαt,one_pow,mul_one]
  have hlin : α^(2*h+1)*(t^2)^(h+1)=t := by
    rw [← pow_mul t,show 2*(h+1)=(2*h+1)+1 by omega,pow_add t,← mul_assoc,← mul_pow,hαt,one_pow,one_mul,pow_one]
  have hprefix : α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ))) =
      (∑ l ∈ Finset.range (h+1), c l*α^(2*(h-l)+1))+c (h+1)*t
        +α^(2*h+1)*(∑' n : ℕ, c (n+(h+2))*(t^2)^(n+(h+2))) := by
    rw [← hsum.tsum_eq,← hs.sum_add_tsum_nat_add (h+2),mul_add]
    congr 1
    rw [show h+2=h+1+1 by omega,Finset.sum_range_succ,mul_add,Finset.mul_sum,mul_left_comm,hlin]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [mul_left_comm,hpfx l (by have := Finset.mem_range.mp hl; omega)]
  have htrace : (∑ l ∈ Finset.range (h+1), c l*α^(2*(h-l)+1)) = oddPlusDegreeTraceApprox p h α t
      +(∑ l ∈ Finset.range (h+1), c l*t^(2*(h-l)+1)) := by
    unfold oddPlusDegreeTraceApprox
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [c]
    ring
  have he : α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))-oddPlusDegreeTraceApprox p h α t-(c h+c (h+1))*t =
      (∑ l ∈ Finset.range h, c l*t^(2*(h-l)+1))
        +α^(2*h+1)*(∑' n : ℕ, c (n+(h+2))*(t^2)^(n+(h+2))) := by
    rw [hprefix,htrace,Finset.sum_range_succ]
    simp only [Nat.sub_self, mul_zero, zero_add,pow_one]
    ring
  change |α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))-oddPlusDegreeTraceApprox p h α t-(c h+c (h+1))*t| ≤ _
  rw [he]
  have ht₁ := oddPlusDegree_tail_prefix_bound ht ht' c hc h
  have ht₂ := oddPlusDegree_tail_series_bound ht ht' hαt c hc h hs
  refine (abs_add_le _ _).trans ?_
  convert add_le_add ht₁ ht₂ using 1; ring

/-- The normalized binomial tail and the shifted-root perturbation give the
strict error bound in the manuscript. -/
theorem odd_plus_degree_error_from_perturbation {p h : ℕ} (hp : 0 < p) {α t Q : ℝ}
    (ht : 0 < t) (ht' : t < 1/2) (hαt : α*t=1)
    (H : |Q-α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))| < 3*t^2/2) :
    |Q-oddPlusDegreeTraceApprox p h α t
      -((oddPlusDegreeCoeff p h : ℝ)+(oddPlusDegreeCoeff p (h+1) : ℝ))*t| < 3*t^2 := by
  have htail := odd_plus_degree_binomial_tail (h := h) hp ht ht' hαt
  have ht2 : t^2 < 1/4 := by nlinarith only [mul_pos (sub_pos.mpr ht') (show 0 < 1/2+t by linarith)]
  have hd : 0 < 1-t^2 := by linarith
  have hb : 2*t^3/(1-t^2) < 4*t^2/3 := by
    rw [div_lt_iff₀ hd]
    nlinarith only [mul_pos (show 0 < 1/2-t by linarith) (sq_pos_of_pos ht),
      mul_pos (show 0 < 1/4-t^2 by linarith) (sq_pos_of_pos ht)]
  have he := abs_add_le (Q-α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ))))
    (α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))-oddPlusDegreeTraceApprox p h α t
      -((oddPlusDegreeCoeff p h : ℝ)+(oddPlusDegreeCoeff p (h+1) : ℝ))*t)
  rw [show (Q-α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ))))+
      (α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))-oddPlusDegreeTraceApprox p h α t
        -((oddPlusDegreeCoeff p h : ℝ)+(oddPlusDegreeCoeff p (h+1) : ℝ))*t) =
        Q-oddPlusDegreeTraceApprox p h α t-((oddPlusDegreeCoeff p h : ℝ)+(oddPlusDegreeCoeff p (h+1) : ℝ))*t by ring] at he
  linarith only [H,htail,hb,he,sq_pos_of_pos ht]

/-- A common denominator for the coefficients clears the truncated trace
whenever the individual odd unit traces are integers. -/
theorem odd_plus_degree_trace_cleared_integral (p h D : ℕ) {α t : ℝ}
    (hD : ∀ l ≤ h, (oddPlusDegreeCoeff p l).den ∣ D)
    (hTrace : ∀ l ≤ h, ∃ z : ℤ, (z : ℝ)=α^(2*(h-l)+1)-t^(2*(h-l)+1)) :
    ∃ Z : ℤ, (Z : ℝ)=(D : ℝ)*oddPlusDegreeTraceApprox p h α t := by
  classical
  have H (l : ℕ) (hl : l ∈ Finset.range (h+1)) : ∃ Z : ℤ, (Z : ℝ) =
      (D : ℝ)*((oddPlusDegreeCoeff p l : ℝ)*(α^(2*(h-l)+1)-t^(2*(h-l)+1))) := by
    have hl' : l ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨v,hv⟩ := rational_cleared_integral (oddPlusDegreeCoeff p l) D (hD l hl')
    obtain ⟨z,hz⟩ := hTrace l hl'
    exact ⟨v*z,by push_cast; rw [hv,hz]; ring⟩
  choose! Z hZ using H
  refine ⟨∑ l ∈ Finset.range (h+1), Z l,?_⟩
  rw [Int.cast_sum,oddPlusDegreeTraceApprox,Finset.mul_sum]
  exact Finset.sum_congr rfl hZ

/-- The least common denominator of the retained rational coefficients. -/
noncomputable def oddPlusDegreeDenominator (p h : ℕ) : ℕ :=
  (Finset.range (h+1)).lcm (fun l => (oddPlusDegreeCoeff p l).den)

theorem odd_plus_degree_denominator_pos (p h : ℕ) : 0 < oddPlusDegreeDenominator p h := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun l _ => (oddPlusDegreeCoeff p l).den_nz)

theorem odd_plus_degree_denominator_dvd (p : ℕ) {l h : ℕ} (H : l ≤ h) :
    (oddPlusDegreeCoeff p l).den ∣ oddPlusDegreeDenominator p h :=
  Finset.dvd_lcm (Finset.mem_range.mpr (by omega))

/-- The coefficient bounds from the finite table in the common-prime lemma. -/
def OddPlusDegreeCoefficientBounds : Prop :=
  ∀ (m p h : ℕ), 2 ≤ m → m ≤ 16 → p.Prime → 2*m-1=p*(2*h+1) →
    let D := oddPlusDegreeDenominator p h
    let c : ℝ := oddPlusDegreeCoeff p h+oddPlusDegreeCoeff p (h+1)
    D ≤ 243 ∧ (14 : ℝ)/729 ≤ |c| ∧ (D : ℝ)*|c| ≤ 14/3

private theorem root_of_nat_pow {Q : ℝ} (hQ : 0 ≤ Q) {p : ℕ} (hp : p ≠ 0) :
    (Q^p)^((1 : ℝ)/p)=Q := by
  rw [← Real.rpow_natCast_mul hQ,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp),Real.rpow_one]

/-- The exact Pell root formula supplies the shifted-root perturbation in the
common-prime comparison. -/
theorem odd_plus_degree_perturbation {y Q s : ℤ} {m p h : ℕ} (hy : 1 ≤ y) (hQ : 1 ≤ Q)
    (hs : s= -1 ∨ s=1) (hm : 2 ≤ m) (hp : p.Prime) (hd : 2*m-1=p*(2*h+1))
    (H : V y m=Q^p+s) :
    let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2+1)
    let t := α⁻¹
    |(Q : ℝ)-α^(2*h+1)*(1+t^2)^(-(1/(p : ℝ)))| < 3*t^2/2 := by
  intro α t
  let r := 2*h+1
  let d := 2*m-1
  have hy' : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hα : 0 < α := by dsimp [α]; positivity
  have ht : 0 < t := inv_pos.mpr hα
  have ht' : t < 1/2 := by
    have H := odd_plus_unit_inverse_lt hy'
    have he : (2 : ℝ) ≤ 2*y := by
      have H : (1 : ℝ) ≤ y := by exact_mod_cast hy
      linarith
    exact H.trans_le (by rw [one_div]; exact inv_anti₀ (by norm_num) he)
  have hαt : α*t=1 := mul_inv_cancel₀ hα.ne'
  have hd' : d=p*r := hd
  have hp2 := hp.two_le
  have hrd : r+2 ≤ d := by
    have hr : 1 ≤ r := by dsimp [r]; omega
    have H₂ := Nat.mul_le_mul_right r hp2
    by_cases hr1 : r=1
    · have hdo : Odd d := by
        rw [Nat.odd_iff]
        dsimp [d]
        omega
      rw [hd',hr1,mul_one] at hdo
      have hnp : p ≠ 2 := by intro H; subst p; exact (by decide : ¬ Odd 2) hdo
      omega
    · omega
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hse : |(s : ℝ)|=1 := by rcases hs with rfl | rfl <;> norm_num
  let v := 1-(s : ℝ)*t^d*(1+t^2)-t^(2*d+2)
  have hC : 0 < α^d/(1+t^2) := by positivity
  have hV : V (y : ℝ) m = (α^(d+1)-t^(d+1))/(α+t) := by
    have H := odd_plus_coefficient_of_pell_unit (y := (y : ℝ)) (r := Real.sqrt ((y : ℝ)^2+1))
      hy' (by positivity) (Real.sq_sqrt (by positivity)) m
    have he : d+1=2*m := by dsimp [d]; omega
    rw [he]
    exact H
  have hVR : V (y : ℝ) m=(Q : ℝ)^p+s := by
    have H := congrArg (Int.castRingHom ℝ) H
    rw [V, map_W] at H
    simpa [V] using H
  have hαsum : α+t=α*(1+t^2) := by linear_combination -t*hαt
  have hpw : α^d*t^d=1 := by rw [← mul_pow,hαt,one_pow]
  have hpw' : α^(d+1)*t^(2*d+2)=t^(d+1) := by
    have he : α^(d+1)*t^(d+1)=1 := by rw [← mul_pow,hαt,one_pow]
    rw [show 2*d+2=(d+1)+(d+1) by omega,pow_add t,← mul_assoc,he,one_mul]
  have he : (α^d/(1+t^2))*v=(Q : ℝ)^p := by
    have hαsum₀ : α+t ≠ 0 := by positivity
    apply mul_right_cancel₀ hαsum₀
    have H₁ : α^d/(1+t^2)*v*(α+t)=α^(d+1)*v := by
      rw [hαsum,pow_succ α d]
      field_simp
    rw [H₁]
    rw [hV,div_eq_iff hαsum₀] at hVR
    dsimp [v]
    have hpw₁ : α^(d+1)*t^d=α := by rw [pow_succ,mul_right_comm,hpw,one_mul]
    linear_combination hVR-(s : ℝ)*(1+t^2)*hpw₁-hpw'+(s : ℝ)*hαsum
  have hv : 0 < v := by
    have H : 0 < (α^d/(1+t^2))*v := he.symm ▸ pow_pos hQ' p
    exact pos_of_mul_pos_right H hC.le
  have hQeq : (Q : ℝ) = α^r*(1+t^2)^(-(1/(p : ℝ)))*v^((1 : ℝ)/p) := by
    have h := root_of_nat_pow hQ'.le hp.ne_zero
    rw [← he,Real.mul_rpow hC.le hv.le,Real.div_rpow (by positivity) (by positivity)] at h
    have h' : (α^d)^((1 : ℝ)/p)=α^r := by rw [hd',mul_comm p r,pow_mul,root_of_nat_pow (by positivity) hp.ne_zero]
    rw [h'] at h
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv]
    exact h.symm
  have hDrop := odd_plus_degree_drop_last_factor ht ht' (by positivity : 0 ≤ (1 : ℝ)/p)
    ((div_le_one hP).mpr (by exact_mod_cast hp.one_lt.le)) hse hrd hv
  have htinv : t⁻¹=α := inv_inv α
  rw [hQeq,show 2*h+1=r by rfl]
  rw [show α^r*(1+t^2)^(-(1/(p : ℝ)))*v^((1 : ℝ)/p)-α^r*(1+t^2)^(-(1/(p : ℝ))) =
      (α^r*(1+t^2)^(-(1/(p : ℝ))))*(v^((1 : ℝ)/p)-1) by ring,
    abs_mul,abs_of_nonneg (by positivity)]
  rw [htinv] at hDrop
  linarith only [hDrop]

/-- The noncomputational implication from the exact coefficient extrema to
the common-prime approximation used by the final integer gap. -/
theorem odd_plus_degree_approximation_of_coefficients (Hc : OddPlusDegreeCoefficientBounds) :
    OddPlusDegreeApproximation := by
  intro y Q s m p hy hQ hs hm hm' hp hdiv H
  obtain ⟨r,hr⟩ := hdiv
  have hd : Odd (2*m-1) := by rw [Nat.odd_iff]; omega
  rw [hr] at hd
  obtain ⟨h,hh⟩ := (Nat.odd_mul.mp hd).2
  rw [hh] at hr
  let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2+1)
  let t := α⁻¹
  let R := oddPlusDegreeTraceApprox p h α t
  let D := oddPlusDegreeDenominator p h
  let c : ℝ := oddPlusDegreeCoeff p h+oddPlusDegreeCoeff p (h+1)
  have hy₀ : 0 < y := by omega
  have hα : 0 < α := by
    have H : (0 : ℝ) < y := by exact_mod_cast hy₀
    dsimp [α]
    positivity
  have ht : 0 < t := inv_pos.mpr hα
  have htt : t < 1/160 := odd_plus_unit_inverse_lt_one_div_160 hy
  have ht' : t < 1/2 := by linarith
  have hαt : α*t=1 := mul_inv_cancel₀ hα.ne'
  have hTrace (l : ℕ) (hl : l ≤ h) : ∃ z : ℤ, (z : ℝ)=α^(2*(h-l)+1)-t^(2*(h-l)+1) :=
    ⟨oddPlusUnitTrace y (2*(h-l)+1),odd_plus_unit_trace_odd hy₀ (show Odd (2*(h-l)+1) by exact ⟨h-l,rfl⟩)⟩
  obtain ⟨Z,hZ⟩ := odd_plus_degree_trace_cleared_integral p h D
    (fun l hl => odd_plus_degree_denominator_dvd p hl) hTrace
  obtain ⟨hD,hc,hDc⟩ := Hc m p h hm hm' hp hr
  have Hpert := odd_plus_degree_perturbation (by omega : 1 ≤ y) hQ hs hm hp hr H
  have herr := odd_plus_degree_error_from_perturbation (h := h) hp.pos ht ht' hαt Hpert
  exact ⟨D,Z,R,c,t,odd_plus_degree_denominator_pos p h,hD,ht,htt,hc,hDc,hZ,herr⟩

/-- The paper's above-square common-prime lemma, leaving only the two exact
tables as explicit inputs. -/
theorem odd_plus_coprime_degree_of_coefficients (hsmall : OddPlusSmallDegreeExclusion)
    (hcoeff : OddPlusDegreeCoefficientBounds) {y z s : ℤ} {m k : ℕ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s= -1 ∨ s=1) (hm : 2 ≤ m) (hm' : m ≤ 16)
    (H : V y m=z^k+s) : Nat.Coprime k (2*m-1) :=
  odd_plus_coprime_degree hsmall (odd_plus_degree_approximation_of_coefficients hcoeff) hy hz hs hm hm' H

end HaiWalsh
