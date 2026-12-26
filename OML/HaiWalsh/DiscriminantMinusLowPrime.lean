import OML.HaiWalsh.DiscriminantMinusSmallEvenFactors
import OML.HaiWalsh.OddPlusDegreeAnalytic

/-! The two binomial series in the small-prime discriminant-minus approximation. -/

namespace HaiWalsh.DiscriminantMinus

open Finset Finset.Nat

/-- Coefficients of `(1-X)^(-u)`. -/
noncomputable def negativeBinomialCoeff {K : Type*} [Field K] [CharZero K] (u : K) (n : ℕ) : K :=
  (-1)^n*Ring.choose (-u) n

private theorem negativeBinomialCoeff_succ {K : Type*} [Field K] [CharZero K] (u : K) (n : ℕ) :
    negativeBinomialCoeff u (n+1)=((u+(n : K))/((n : K)+1))*negativeBinomialCoeff u n := by
  unfold negativeBinomialCoeff
  rw [pow_succ (-1 : K),choose_succ_eq_mul_div]
  ring

@[simp] theorem negativeBinomialCoeff_zero {K : Type*} [Field K] [CharZero K] (u : K) :
    negativeBinomialCoeff u 0=1 := by simp [negativeBinomialCoeff]

private theorem negativeBinomialCoeff_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ negativeBinomialCoeff u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [negativeBinomialCoeff_succ]; positivity

private theorem negativeBinomialCoeff_le_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    negativeBinomialCoeff u n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [negativeBinomialCoeff_succ]
    have h₀ : 0 ≤ (u+(n : ℝ))/((n : ℝ)+1) := by positivity
    have hd : (u+(n : ℝ))/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_right h₀ ih).trans hd

private theorem abs_choose_neg_eq_negativeBinomialCoeff {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    |Ring.choose (-u) n|=negativeBinomialCoeff u n := by
  have H := abs_of_nonneg (negativeBinomialCoeff_nonneg hu n)
  unfold negativeBinomialCoeff at H
  simpa only [negativeBinomialCoeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using H

private theorem negativeBinomialCoeff_add (u v : ℝ) (n : ℕ) :
    negativeBinomialCoeff (u+v) n =
      ∑ ij ∈ antidiagonal n, negativeBinomialCoeff u ij.1*negativeBinomialCoeff v ij.2 := by
  unfold negativeBinomialCoeff
  rw [neg_add, Ring.add_choose_eq _ (Commute.all _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hi := mem_antidiagonal.mp hij
  rw [← hi,pow_add]
  ring

/-- The coefficient of `X^n` in `(1-X)^(-u) (1+X)^(-v)`. -/
noncomputable def twoBinomialCoeff {K : Type*} [Field K] [CharZero K] (u v : K) (n : ℕ) : K :=
  ∑ ij ∈ antidiagonal n, negativeBinomialCoeff u ij.1*Ring.choose (-v) ij.2

/-- The absolute coefficients of the product are bounded by the positive
coefficients of the series with exponent `-(u+v)`. -/
theorem twoBinomialCoeff_abs_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    |twoBinomialCoeff u v n| ≤ negativeBinomialCoeff (u+v) n := by
  unfold twoBinomialCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  rw [negativeBinomialCoeff_add]
  apply Finset.sum_congr rfl
  intro ij _
  rw [abs_mul,abs_of_nonneg (negativeBinomialCoeff_nonneg hu _),abs_choose_neg_eq_negativeBinomialCoeff hv]

/-- When the sum of the exponents has magnitude at most one, the convolution
coefficients have absolute value at most one. -/
theorem twoBinomialCoeff_abs_le_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) (n : ℕ) :
    |twoBinomialCoeff u v n| ≤ 1 :=
  (twoBinomialCoeff_abs_le hu hv n).trans (negativeBinomialCoeff_le_one (add_nonneg hu hv) h n)

/-- The real sum of the two-factor binomial series. -/
theorem hasSum_twoBinomialCoeff {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1)
    (hx : |x| < 1) : HasSum (fun n : ℕ => twoBinomialCoeff u v n*x^n) ((1-x)^(-u)*(1+x)^(-v)) := by
  let f (n : ℕ) := negativeBinomialCoeff u n*x^n
  let g (n : ℕ) := Ring.choose (-v) n*x^n
  have hF : HasSum f ((1-x)^(-u)) := by
    have H := hasSum_real_choose_mul_pow (a := -u) (x := -x) (by rwa [abs_neg])
    rw [← sub_eq_add_neg] at H
    apply H.congr_fun
    intro n
    simp only [f,negativeBinomialCoeff,show -x=(-1 : ℝ)*x by ring,mul_pow]
    ring
  have hG : HasSum g ((1+x)^(-v)) := hasSum_real_choose_mul_pow hx
  have hgeom := (hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable
  have hf : Summable (fun n : ℕ => ‖f n‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul,abs_of_nonneg (negativeBinomialCoeff_nonneg hu n),abs_pow]
    exact mul_le_of_le_one_left (by positivity) (negativeBinomialCoeff_le_one hu (by linarith) n)
  have hg : Summable (fun n : ℕ => ‖g n‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul,abs_choose_neg_eq_negativeBinomialCoeff hv,abs_pow]
    exact mul_le_of_le_one_left (by positivity) (negativeBinomialCoeff_le_one hv (by linarith) n)
  have he (n : ℕ) : (∑ ij ∈ antidiagonal n, f ij.1*g ij.2) = twoBinomialCoeff u v n*x^n := by
    rw [twoBinomialCoeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij,pow_add]
    dsimp [f,g]
    ring
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hf hF.summable hg hG.summable
  have H := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [hF.tsum_eq,hG.tsum_eq] at H
  rw [H]
  exact hsum.hasSum.congr_fun (fun n => (he n).symm)

/-- The trace expression obtained by retaining the constant coefficient and
replacing the positive powers of the unit by their traces. -/
noncomputable def lowPrimeTraceApprox (b : ℕ → ℝ) (r : ℕ) (α t : ℝ) : ℝ :=
  b r+∑ l ∈ range r, b l*(α^(r-l)+t^(r-l))

private theorem lowPrimeTrace_prefix (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (b : ℕ → ℝ) (hb : ∀ l, |b l| ≤ 1) {r : ℕ} (hr : 0 < r) :
    |∑ l ∈ range (r-1), b l*t^(r-l)| ≤ t^2/(1-t) := by
  have hSum := (hasSum_geometric_of_lt_one ht.le ht').mul_left (t^2)
  calc
    |∑ l ∈ range (r-1), b l*t^(r-l)| ≤ ∑ l ∈ range (r-1), |b l*t^(r-l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range (r-1), t^(r-l) := by
      apply sum_le_sum
      intro l _
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht.le _)]
      exact mul_le_of_le_one_left (pow_nonneg ht.le _) (hb l)
    _ = ∑ l ∈ range (r-1), t^2*t^l := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro l hl
      have hl' := mem_range.mp hl
      rw [← pow_add]
      congr 1
      omega
    _ ≤ t^2/(1-t) := by
      rw [div_eq_mul_inv,← hSum.tsum_eq]
      exact hSum.summable.sum_le_tsum _ (fun n _ => by positivity)

private theorem lowPrimeTrace_tail {α t : ℝ} (ht : 0 < t) (ht' : t < 1) (hαt : α*t=1)
    (b : ℕ → ℝ) (hb : ∀ l, |b l| ≤ 1) (r : ℕ) (hs : Summable (fun n : ℕ => b n*t^n)) :
    |α^r*(∑' n : ℕ, b (n+(r+2))*t^(n+(r+2)))| ≤ t^2/(1-t) := by
  have hSum := (hasSum_geometric_of_lt_one ht.le ht').mul_left (t^2)
  have hA := ((summable_nat_add_iff (r+2)).mpr hs).mul_left (α^r)
  rw [← tsum_mul_left]
  change ‖(∑' n : ℕ, α^r*(b (n+(r+2))*t^(n+(r+2))))‖ ≤ _
  refine (norm_tsum_le_tsum_norm hA.norm).trans ?_
  rw [div_eq_mul_inv,← hSum.tsum_eq]
  apply Summable.tsum_le_tsum _ hA.norm hSum.summable
  intro n
  have H : α^r*t^(n+(r+2))=t^2*t^n := by
    rw [show n+(r+2)=r+(2+n) by omega,pow_add t,← mul_assoc,← mul_pow,hαt,one_pow,one_mul,pow_add]
  rw [Real.norm_eq_abs,mul_left_comm,H,abs_mul,abs_of_nonneg (show 0 ≤ t^2*t^n by positivity)]
  exact mul_le_of_le_one_left (by positivity) (hb _)

/-- The difference between the series and the positive trace subtracts the
conjugate linear term. The remaining error has the two geometric bounds. -/
theorem low_prime_trace_series_error {α t F : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hαt : α*t=1) (b : ℕ → ℝ) (hb : ∀ l, |b l| ≤ 1) {r : ℕ} (hr : 0 < r)
    (H : HasSum (fun n : ℕ => b n*t^n) F) :
    |α^r*F-lowPrimeTraceApprox b r α t-(b (r+1)-b (r-1))*t| ≤ 2*t^2/(1-t) := by
  have hpfx (l : ℕ) (hl : l ≤ r) : α^r*t^l=α^(r-l) := by
    nth_rw 1 [show r=r-l+l by omega]
    rw [pow_add α,mul_assoc,← mul_pow,hαt,one_pow,mul_one]
  have hlin : α^r*t^(r+1)=t := by
    rw [pow_succ t,← mul_assoc,← mul_pow,hαt,one_pow,one_mul]
  have hConst : α^r*t^r=1 := by rw [← mul_pow,hαt,one_pow]
  have he : α^r*F = (∑ l ∈ range r, b l*α^(r-l))+b r+b (r+1)*t
      +α^r*(∑' n : ℕ, b (n+(r+2))*t^(n+(r+2))) := by
    rw [← H.tsum_eq,← H.summable.sum_add_tsum_nat_add (r+2),mul_add]
    congr 1
    rw [show r+2=r+1+1 by omega,sum_range_succ,sum_range_succ,mul_add,mul_add,
      Finset.mul_sum,mul_left_comm _ (b r),hConst,mul_one,mul_left_comm _ (b (r+1)),hlin]
    congr 2
    apply sum_congr rfl
    intro l hl
    rw [mul_left_comm,hpfx l (Finset.mem_range.mp hl).le]
  have htrace : lowPrimeTraceApprox b r α t = b r+(∑ l ∈ range r, b l*α^(r-l))
      +(∑ l ∈ range r, b l*t^(r-l)) := by
    unfold lowPrimeTraceApprox
    simp only [mul_add,sum_add_distrib,add_assoc]
  have hlast : (∑ l ∈ range r, b l*t^(r-l)) = (∑ l ∈ range (r-1), b l*t^(r-l))+b (r-1)*t := by
    nth_rw 1 [show r=(r-1)+1 by omega]
    rw [sum_range_succ,show r-(r-1)=1 by omega,pow_one]
  rw [he,htrace,hlast]
  have hsplit : (∑ l ∈ range r,b l*α^(r-l))+b r+b (r+1)*t
        +α^r*(∑' n : ℕ,b (n+(r+2))*t^(n+(r+2)))
      -(b r+(∑ l ∈ range r,b l*α^(r-l))+((∑ l ∈ range (r-1), b l*t^(r-l))+b (r-1)*t))
      -(b (r+1)-b (r-1))*t =
      α^r*(∑' n : ℕ,b (n+(r+2))*t^(n+(r+2)))-(∑ l ∈ range (r-1),b l*t^(r-l)) := by ring
  rw [hsplit]
  have h₁ := lowPrimeTrace_prefix t ht ht' b hb hr
  have h₂ := lowPrimeTrace_tail ht ht' hαt b hb r H.summable
  rw [mul_div_assoc]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

/-- The dropped factors in the low-prime Pell root contribute at most the
cubic geometric error used in Appendix I. -/
theorem low_prime_drop_factors {α t s u v : ℝ} {n r : ℕ} (ht : 0 < t) (ht' : t < 1/3)
    (hαt : α*t=1) (hs : s=1 ∨ s= -1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1)
    (hn : 3 ≤ n) (hr : r < n) :
    let F := (1-s*t)^(-u)*(1+s*t)^(-v)
    |α^r*F*(1-s*t^(2*n-1))^u*(1+s*t^(2*n+1))^v-α^r*F| ≤ t^3/(1-t) := by
  intro F
  let A := (1-s*t^(2*n-1))^u
  let B := (1+s*t^(2*n+1))^v
  have ht1 : t ≤ 1 := by linarith
  have hp₁₀ := pow_nonneg ht.le (2*n-1)
  have hp₂₀ := pow_nonneg ht.le (2*n+1)
  have hp₁ : t^(2*n-1) < 1 := pow_lt_one₀ ht.le (by linarith) (by omega)
  have hp₂ : t^(2*n+1) < 1 := pow_lt_one₀ ht.le (by linarith) (by omega)
  have hp12 : t^(2*n+1) ≤ t^(2*n-1) := pow_le_pow_of_le_one ht.le ht1 (by omega)
  have ha0 : 0 < 1-s*t^(2*n-1) := by rcases hs with rfl | rfl <;> linarith
  have hb0 : 0 < 1+s*t^(2*n+1) := by rcases hs with rfl | rfl <;> linarith
  have hA := Real.rpow_pos_of_pos ha0 u
  have hB := Real.rpow_pos_of_pos hb0 v
  have hDistA : |A-1| ≤ t^(2*n-1) := by
    have H := odd_plus_root_distance_le ha0 hu (show u ≤ 1 by linarith)
    rw [show 1-s*t^(2*n-1)-1= -(s*t^(2*n-1)) by ring,abs_neg,abs_mul,abs_of_nonneg hp₁₀] at H
    have hs' : |s|=1 := by rcases hs with rfl | rfl <;> norm_num
    simpa only [hs',one_mul] using H
  have hDistB : |B-1| ≤ t^(2*n-1) := by
    have H := odd_plus_root_distance_le hb0 hv (show v ≤ 1 by linarith)
    rw [show 1+s*t^(2*n+1)-1=s*t^(2*n+1) by ring,abs_mul,abs_of_nonneg hp₂₀] at H
    have hs' : |s|=1 := by rcases hs with rfl | rfl <;> norm_num
    have H' : |B-1| ≤ t^(2*n+1) := by simpa only [hs',one_mul] using H
    exact H'.trans hp12
  have hSides : (A ≤ 1 ∧ 1 ≤ B) ∨ (B ≤ 1 ∧ 1 ≤ A) := by
    rcases hs with rfl | rfl
    · exact Or.inl ⟨Real.rpow_le_one ha0.le (by linarith) hu,Real.one_le_rpow (by linarith) hv⟩
    · exact Or.inr ⟨Real.rpow_le_one hb0.le (by linarith) hv,Real.one_le_rpow (by linarith) hu⟩
  have hDist : |A*B-1| ≤ t^(2*n-1) := by
    rw [abs_le] at hDistA hDistB ⊢
    rcases hSides with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hM := mul_le_mul_of_nonneg_left h₂ hA.le
      have hN := mul_le_mul_of_nonneg_right h₁ hB.le
      constructor <;> linarith only [hDistA.1,hDistB.2,hM,hN]
    · have hM := mul_le_mul_of_nonneg_right h₂ hB.le
      have hN := mul_le_mul_of_nonneg_left h₁ hA.le
      constructor <;> linarith only [hDistB.1,hDistA.2,hM,hN]
  have hm : 0 < 1-t := by linarith
  have hm₁ : 1-t ≤ 1 := by linarith
  have hsmall₁ : 1-t ≤ 1-s*t := by rcases hs with rfl | rfl <;> linarith
  have hsmall₂ : 1-t ≤ 1+s*t := by rcases hs with rfl | rfl <;> linarith
  have hL₁ := Real.rpow_nonneg (hm.trans_le hsmall₁).le (-u)
  have hL₂ := Real.rpow_nonneg (hm.trans_le hsmall₂).le (-v)
  have hF0 : 0 ≤ F := mul_nonneg hL₁ hL₂
  have hF : F ≤ (1-t)⁻¹ := by
    have h₁ := Real.rpow_le_rpow_of_nonpos hm hsmall₁ (neg_nonpos.mpr hu)
    have h₂ := Real.rpow_le_rpow_of_nonpos hm hsmall₂ (neg_nonpos.mpr hv)
    calc
      F ≤ (1-t)^(-u)*(1-t)^(-v) := mul_le_mul h₁ h₂ hL₂ (Real.rpow_nonneg hm.le _)
      _ = (1-t)^(-(u+v)) := by rw [← Real.rpow_add hm,neg_add]
      _ ≤ (1-t)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by linarith)
  have hα : 0 < α := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h ht.le
    linarith
  have hpow : α^r*t^(2*n-1) ≤ t^3 := by
    have H := pow_le_pow_of_le_one ht.le ht1 (show r+3 ≤ 2*n-1 by omega)
    have H' := mul_le_mul_of_nonneg_left H (pow_nonneg hα.le r)
    rwa [pow_add t,← mul_assoc,← mul_pow,hαt,one_pow,one_mul] at H'
  change |α^r*F*A*B-α^r*F| ≤ _
  rw [show α^r*F*A*B-α^r*F = α^r*F*(A*B-1) by ring,abs_mul,abs_of_nonneg (by positivity)]
  calc
    α^r*F*|A*B-1| ≤ α^r*F*t^(2*n-1) := mul_le_mul_of_nonneg_left hDist (by positivity)
    _ = (α^r*t^(2*n-1))*F := by ring
    _ ≤ t^3*(1-t)⁻¹ := mul_le_mul hpow hF hF0 (pow_nonneg ht.le _)
    _ = t^3/(1-t) := by rw [div_eq_mul_inv]

/-- The rational coefficients of the low-prime product at exponents `i/p` and `j/p`. -/
noncomputable def lowPrimeCoeff (p i j n : ℕ) : ℚ :=
  twoBinomialCoeff ((i : ℚ)/p) ((j : ℚ)/p) n

@[simp] theorem lowPrimeCoeff_cast (p i j n : ℕ) :
    (lowPrimeCoeff p i j n : ℝ)=twoBinomialCoeff ((i : ℝ)/p) ((j : ℝ)/p) n := by
  have hn (u : ℚ) (l : ℕ) : ((negativeBinomialCoeff (K := ℚ) u l : ℚ) : ℝ)=
      negativeBinomialCoeff (u : ℝ) l := by
    simp only [negativeBinomialCoeff,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
    rw [show (↑(Ring.choose (-u) l) : ℝ) = Ring.choose ((Rat.castHom ℝ) (-u)) l by
      exact Ring.map_choose (Rat.castHom ℝ) (-u) l]
    simp
  unfold lowPrimeCoeff twoBinomialCoeff
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro l _
  have H := Ring.map_choose (Rat.castHom ℝ) (-((j : ℚ)/p)) l.2
  change (↑(Ring.choose (-((j : ℚ)/p)) l.2) : ℝ)=Ring.choose (↑(-((j : ℚ)/p)) : ℝ) l.2 at H
  rw [Rat.cast_mul,hn,H]
  push_cast
  rfl

/-- The least common denominator of the retained rational coefficients. -/
noncomputable def lowPrimeDenominator (p i j r : ℕ) : ℕ :=
  (range (r+1)).lcm (fun l => (lowPrimeCoeff p i j l).den)

theorem low_prime_denominator_pos (p i j r : ℕ) : 0 < lowPrimeDenominator p i j r :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun l _ => (lowPrimeCoeff p i j l).den_nz))

private theorem lowPrimeDenominator_dvd (p i j : ℕ) {l r : ℕ} (H : l ≤ r) :
    (lowPrimeCoeff p i j l).den ∣ lowPrimeDenominator p i j r :=
  Finset.dvd_lcm (Finset.mem_range.mpr (by omega))

/-- The power trace associated with the inverse conjugates below a square is
an integer. -/
theorem minus_unit_trace_integral (y : ℤ) {α t : ℝ} (hαt : α*t=1)
    (hαsum : α+t=2*(y : ℝ)) (n : ℕ) : (↑(2*first y n) : ℝ)=α^n+t^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa using hαsum.symm
  | more n ih ih' =>
    have he : first y (n+2)=2*y*first y (n+1)-first y n := by
      rw [show n+2=n+1+1 by omega,first_succ y (n+1),first_succ y n,second_succ]
      ring
    have HA : α^(n+2)=2*(y : ℝ)*α^(n+1)-α^n := by
      rw [show n+2=n+1+1 by omega,pow_succ α (n+1),pow_succ α n]
      linear_combination α^n*α*hαsum-α^n*hαt
    have HB : t^(n+2)=2*(y : ℝ)*t^(n+1)-t^n := by
      rw [show n+2=n+1+1 by omega,pow_succ t (n+1),pow_succ t n]
      linear_combination t^n*t*hαsum-t^n*hαt
    rw [he]
    push_cast at ih ih' ⊢
    linear_combination (2*(y : ℝ))*ih'-ih-HA-HB

/-- The denominator of the retained coefficient list clears the constant term
and signed trace sum. -/
theorem low_prime_trace_cleared_integral (y s : ℤ) (p i j r : ℕ) {α t : ℝ}
    (hαt : α*t=1) (hαsum : α+t=2*(y : ℝ)) :
    let b (l : ℕ) := (s : ℝ)^l*(lowPrimeCoeff p i j l : ℝ)
    let D := lowPrimeDenominator p i j r
    ∃ Z : ℤ, (Z : ℝ)=(D : ℝ)*lowPrimeTraceApprox b r α t := by
  classical
  intro b D
  have H (l : ℕ) (hl : l ≤ r) : ∃ Z : ℤ, (Z : ℝ)=(D : ℝ)*b l := by
    obtain ⟨w,hw⟩ := rational_cleared_integral (lowPrimeCoeff p i j l) D (lowPrimeDenominator_dvd p i j hl)
    refine ⟨s^l*w,?_⟩
    dsimp [b]
    push_cast
    rw [hw]
    ring
  obtain ⟨v,hv⟩ := H r le_rfl
  have HS (l : ℕ) (hl : l ∈ range r) : ∃ Z : ℤ, (Z : ℝ)=
      (D : ℝ)*(b l*(α^(r-l)+t^(r-l))) := by
    obtain ⟨z,hz⟩ := H l (mem_range.mp hl).le
    exact ⟨z*(2*first y (r-l)),by rw [Int.cast_mul,hz,minus_unit_trace_integral y hαt hαsum]; ring⟩
  choose! Z hZ using HS
  refine ⟨v+∑ l ∈ range r, Z l,?_⟩
  rw [Int.cast_add,Int.cast_sum,lowPrimeTraceApprox,mul_add,Finset.mul_sum,hv]
  exact congrArg _ (sum_congr rfl hZ)

/-- The manuscript's three bounds for the coefficient table for the sixty-eight pairs. -/
def LowPrimeCoefficientBounds : Prop :=
  ∀ (n p : ℕ), 3 ≤ n → n ≤ 9 → p.Prime → (hp : 3 ≤ p) → p < n*(n-1) →
    let h := leastIndexChoice n p (by omega : 2 ≤ p)
    let i := (n*h)%p
    let j := h-i
    let r := (n*h)/p
    let D := lowPrimeDenominator p i j r
    let δ := |(lowPrimeCoeff p i j (r+1) : ℝ)-(lowPrimeCoeff p i j (r-1) : ℝ)|
    D ≤ 16807 ∧ 1/100 < δ ∧ (D : ℝ)*δ < 882

private theorem root_ratio_factor {a α x y : ℝ} {d i p : ℕ} (hp : p ≠ 0)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (H : a^p=α^d*(x/y)) : a^i=α^((d : ℝ)*((i : ℝ)/p))*y^(-((i : ℝ)/p))*x^((i : ℝ)/p) := by
  have Hp : (a^p)^((i : ℝ)/p)=a^i := by
    rw [← Real.rpow_natCast_mul ha,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp),Real.rpow_natCast]
  rw [← Hp,H,Real.mul_rpow (pow_nonneg hα _) (div_nonneg hx hy),Real.div_rpow hx hy,
    ← Real.rpow_natCast_mul hα,Real.rpow_neg hy,div_eq_mul_inv]
  ring

/-- The combined integer root has the leading unit exponent selected by the
least-index construction and the two binomial factors of Appendix I. -/
theorem low_prime_root_formula {a b α t s : ℝ} {n i j p r : ℕ} (hp : p ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) (ht : 0 < t) (ht' : t < 1)
    (hs : s=1 ∨ s= -1) (hr : r*p=(n-1)*i+n*j)
    (HA : a^p=α^(n-1)*((1-s*t^(2*n-1))/(1-s*t)))
    (HB : b^p=α^n*((1+s*t^(2*n+1))/(1+s*t))) :
    a^i*b^j=α^r*((1-s*t)^(-((i : ℝ)/p))*(1+s*t)^(-((j : ℝ)/p)))
      *(1-s*t^(2*n-1))^((i : ℝ)/p)*(1+s*t^(2*n+1))^((j : ℝ)/p) := by
  have h₁ : t^(2*n-1) ≤ 1 := pow_le_one₀ ht.le ht'.le
  have h₂ : t^(2*n+1) ≤ 1 := pow_le_one₀ ht.le ht'.le
  have hA₁ : 0 ≤ 1-s*t^(2*n-1) := by
    have H := pow_nonneg ht.le (2*n-1)
    rcases hs with rfl | rfl <;> linarith
  have hA₂ : 0 ≤ 1-s*t := by rcases hs with rfl | rfl <;> linarith
  have hB₁ : 0 ≤ 1+s*t^(2*n+1) := by
    have H := pow_nonneg ht.le (2*n+1)
    rcases hs with rfl | rfl <;> linarith
  have hB₂ : 0 ≤ 1+s*t := by rcases hs with rfl | rfl <;> linarith
  rw [root_ratio_factor hp ha hα.le hA₁ hA₂ HA,root_ratio_factor hp hb hα.le hB₁ hB₂ HB]
  have he : ((n-1 : ℕ) : ℝ)*((i : ℝ)/p)+(n : ℝ)*((j : ℝ)/p)=(r : ℝ) := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff (Nat.cast_ne_zero.mpr hp)]
    exact_mod_cast hr.symm
  rw [← Real.rpow_natCast α r,← he,Real.rpow_add hα]
  ring

/-- The noncomputational low-prime estimate follows from the indicated
coefficient extrema for the least-index choices in Appendix I. -/
theorem small_even_low_prime_estimate_of_coefficients (Hc : LowPrimeCoefficientBounds) :
    SmallEvenLowPrimeEstimate := by
  intro y s a b n p hy hs hn hn₉ hp hp₃ hp' hA hB
  let h := leastIndexChoice n p (by omega : 2 ≤ p)
  let i := (n*h)%p
  let j := h-i
  let r := (n*h)/p
  let u := (i : ℝ)/p
  let v := (j : ℝ)/p
  let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2-1)
  let t := α⁻¹
  let c (l : ℕ) := (lowPrimeCoeff p i j l : ℝ)
  let B (l : ℕ) := (s : ℝ)^l*c l
  let D := lowPrimeDenominator p i j r
  let R := lowPrimeTraceApprox B r α t
  let δ := |c (r+1)-c (r-1)|
  let d := (s : ℝ)^(r+1)*(c (r+1)-c (r-1))
  let F := (1-(s : ℝ)*t)^(-u)*(1+(s : ℝ)*t)^(-v)
  obtain ⟨_,hhp,hij,hr,hrn,he⟩ := leastIndexChoice_arithmetic n p (by omega) (by omega)
  change h < p at hhp
  change i+j=h at hij
  change 0 < r at hr
  change r < n at hrn
  change r*p=(n-1)*i+n*j at he
  have hy' : (501 : ℝ) ≤ y := by exact_mod_cast (show 501 ≤ y by omega)
  have hα : 3 < α := by dsimp [α]; linarith only [hy',Real.sqrt_nonneg ((y : ℝ)^2-1)]
  have hα₀ : 0 < α := by linarith
  have hαt : α*t=1 := mul_inv_cancel₀ hα₀.ne'
  have ht : 0 < t := inv_pos.mpr hα₀
  have htt : t < 1/3 := by
    dsimp [t]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hα
  have ht' : t < 1 := by linarith
  have hαsum : α+t=2*(y : ℝ) := by
    have H : t=(y : ℝ)-Real.sqrt ((y : ℝ)^2-1) := by
      apply inv_eq_of_mul_eq_one_right
      dsimp [α]
      linear_combination -(Real.sq_sqrt (show 0 ≤ (y : ℝ)^2-1 by nlinarith))
    rw [H]
    dsimp [α]
    ring
  have hs' : (s : ℝ)=1 ∨ (s : ℝ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : (s : ℝ)^2=1 := by rcases hs' with h | h <;> rw [h] <;> norm_num
  have hsabs : |(s : ℝ)|=1 := by rcases hs' with h | h <;> rw [h] <;> norm_num
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have huv : u+v ≤ 1 := by
    dsimp [u,v]
    rw [← add_div,← Nat.cast_add,hij]
    exact (div_le_one hp0).mpr (by exact_mod_cast hhp.le)
  obtain ⟨hfa,hfb⟩ := small_even_pell_factors_formula y α t s (n-1) hαt hαsum ht ht' hs2
  simp only [show n-1+1=n by omega,show n-1+2=n+1 by omega,show 2*(n-1)+1=2*n-1 by omega,
    show 2*(n-1)+3=2*n+1 by omega,mul_div_assoc] at hfa hfb
  have hAE : (a : ℝ)^p=α^(n-1)*((1-(s : ℝ)*t^(2*n-1))/(1-(s : ℝ)*t)) := by
    have H := congrArg (Int.castRingHom ℝ) hA
    change (↑(second y n+s*second y (n-1)) : ℝ)=↑(a^p) at H
    push_cast at H
    exact H.symm.trans hfa
  have hBE : (b : ℝ)^p=α^n*((1+(s : ℝ)*t^(2*n+1))/(1+(s : ℝ)*t)) := by
    have H := congrArg (Int.castRingHom ℝ) hB
    change (↑(second y (n+1)-s*second y n) : ℝ)=↑(b^p) at H
    push_cast at H
    exact H.symm.trans hfb
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hAp : 0 < (a : ℝ)^p := by
    have H := pow_lt_one₀ ht.le ht' (show 2*n-1 ≠ 0 by omega)
    have H₀ := pow_nonneg ht.le (2*n-1)
    rw [hAE]
    apply mul_pos (pow_pos hα₀ _)
    apply div_pos <;> rcases hs' with h | h <;> rw [h] <;> linarith
  have hBp : 0 < (b : ℝ)^p := by
    have H := pow_lt_one₀ ht.le ht' (show 2*n+1 ≠ 0 by omega)
    have H₀ := pow_nonneg ht.le (2*n+1)
    rw [hBE]
    apply mul_pos (pow_pos hα₀ _)
    apply div_pos <;> rcases hs' with h | h <;> rw [h] <;> linarith
  have hAp' : 0 < (a : ℝ) := hpodd.pow_lt_pow.mp (by simpa only [zero_pow hp.ne_zero] using hAp)
  have hBp' : 0 < (b : ℝ) := hpodd.pow_lt_pow.mp (by simpa only [zero_pow hp.ne_zero] using hBp)
  have hQE := low_prime_root_formula hp.ne_zero hAp'.le hBp'.le hα₀ ht ht' hs' he hAE hBE
  have hDrop := low_prime_drop_factors ht htt hαt hs' hu hv huv hn hrn
  change |α^r*F*(1-(s : ℝ)*t^(2*n-1))^u*(1+(s : ℝ)*t^(2*n+1))^v-α^r*F| ≤ t^3/(1-t) at hDrop
  change (a : ℝ)^i*(b : ℝ)^j = α^r*F*(1-(s : ℝ)*t^(2*n-1))^u*(1+(s : ℝ)*t^(2*n+1))^v at hQE
  rw [← hQE] at hDrop
  have hCoeff (l : ℕ) : |B l| ≤ 1 := by
    dsimp [B,c]
    rw [abs_mul,abs_pow,hsabs,one_pow,one_mul,lowPrimeCoeff_cast]
    exact twoBinomialCoeff_abs_le_one hu hv huv l
  have hSeries : HasSum (fun l : ℕ => B l*t^l) F := by
    have h := hasSum_twoBinomialCoeff hu hv huv (x := (s : ℝ)*t)
      (by rw [abs_mul,hsabs,one_mul,abs_of_pos ht]; exact ht')
    apply h.congr_fun
    intro l
    dsimp [B,c]
    rw [lowPrimeCoeff_cast,mul_pow]
    ring
  have hTail := low_prime_trace_series_error ht ht' hαt B hCoeff hr hSeries
  have hlin : B (r+1)-B (r-1)=d := by
    have hsp : (s : ℝ)^(r+1)=(s : ℝ)^(r-1) := by
      nth_rw 1 [show r+1=(r-1)+2 by omega]
      rw [pow_add,hs2,mul_one]
    dsimp [B,d]
    rw [← hsp]
    ring
  rw [hlin] at hTail
  have hErr : |(a : ℝ)^i*(b : ℝ)^j-R-d*t| < 4*t^2 := by
    have H := abs_add_le ((a : ℝ)^i*(b : ℝ)^j-α^r*F) (α^r*F-R-d*t)
    have He : (a : ℝ)^i*(b : ℝ)^j-α^r*F+(α^r*F-R-d*t)=(a : ℝ)^i*(b : ℝ)^j-R-d*t := by ring
    rw [He] at H
    have hh : t^3/(1-t)+2*t^2/(1-t) < 4*t^2 := by
      rw [← add_div,div_lt_iff₀ (by linarith)]
      nlinarith only [mul_pos (show 0 < 2-5*t by linarith) (sq_pos_of_pos ht)]
    exact H.trans_lt ((add_le_add hDrop hTail).trans_lt hh)
  obtain ⟨hD,hδ,hδD⟩ := Hc n p hn hn₉ hp hp₃ hp'
  obtain ⟨Z,hZ⟩ := low_prime_trace_cleared_integral y s p i j r hαt hαsum
  have hdabs : |d|=δ := by dsimp [d,δ]; rw [abs_mul,abs_pow,hsabs,one_pow,one_mul]
  refine ⟨D,Z,R,δ,d,low_prime_denominator_pos p i j r,hD,hδ,hδD,hdabs,hZ.symm,?_⟩
  push_cast
  exact hErr

end HaiWalsh.DiscriminantMinus
