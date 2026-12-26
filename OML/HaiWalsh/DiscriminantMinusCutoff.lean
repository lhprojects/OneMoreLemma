import OML.HaiWalsh.DiscriminantMinusFactors
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Polynomial divisibility and local valuation arithmetic in the even-index cutoff. -/

namespace HaiWalsh.DiscriminantMinus

open Polynomial
open scoped Polynomial

/-- The recurrence polynomial evaluated at twice the Pell parameter. -/
noncomputable def cutoffPolynomial : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => X*cutoffPolynomial (n+1)-cutoffPolynomial n

@[simp] theorem cutoffPolynomial_zero : cutoffPolynomial 0=0 := rfl
@[simp] theorem cutoffPolynomial_one : cutoffPolynomial 1=1 := rfl

theorem cutoffPolynomial_recurrence (n : ℕ) :
    cutoffPolynomial (n+2)=X*cutoffPolynomial (n+1)-cutoffPolynomial n := rfl

theorem cutoffPolynomial_eval (y : ℤ) (m : ℕ) :
    (cutoffPolynomial m).eval (2*y)=second y m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih ih' =>
    rw [cutoffPolynomial_recurrence,eval_sub,eval_mul,eval_X,ih,ih',second_recurrence]

private def stepEvaluation (a : ℤ) (t : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (t.2,(a*t.2.1-t.1.1,t.2.1+a*t.2.2-t.1.2))

private def evalAtStep (a : ℤ) (n : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (stepEvaluation a)^[n] ((0,0),(1,0))

private theorem evalAtStep_eq (a : ℤ) (m : ℕ) :
    evalAtStep a m = (((cutoffPolynomial m).eval a,(cutoffPolynomial m).derivative.eval a),
      ((cutoffPolynomial (m+1)).eval a,(cutoffPolynomial (m+1)).derivative.eval a)) := by
  induction m with
  | zero => simp [evalAtStep]
  | succ m ih =>
    rw [evalAtStep, Function.iterate_succ_apply', ← evalAtStep, ih]
    rw [show m+1+1=m+2 by omega, cutoffPolynomial_recurrence]
    simp [stepEvaluation, derivative_mul]

/-- The two evaluations and derivatives used to restrict the cutoff search. -/
theorem cutoffPolynomial_eval_twenty_twentyTwo {s : ℤ} (hs : s=1 ∨ s= -1) :
    (cutoffPolynomial 20).eval s=s ∧ (cutoffPolynomial 20).derivative.eval s=7 ∧
    (cutoffPolynomial 22).eval (-s)=s ∧ (cutoffPolynomial 22).derivative.eval (-s)=7 := by
  have h (a : ℤ) (m : ℕ) := congrArg Prod.fst (evalAtStep_eq a m)
  rcases hs with rfl | rfl
  · have H₁ : evalAtStep 1 20 = ((1,7),(0,14)) := by decide
    have H₂ : evalAtStep (-1) 22 = ((1,7),(-1,8)) := by decide
    have he₁ := h 1 20
    have he₂ := h (-1) 22
    rw [H₁] at he₁
    rw [H₂] at he₂
    exact ⟨(congrArg Prod.fst he₁).symm,(congrArg Prod.snd he₁).symm,
      (congrArg Prod.fst he₂).symm,(congrArg Prod.snd he₂).symm⟩
  · have H₁ : evalAtStep (-1) 20 = ((-1,7),(0,-14)) := by decide
    have H₂ : evalAtStep 1 22 = ((-1,7),(-1,-8)) := by decide
    have he₁ := h (-1) 20
    have he₂ := h 1 22
    rw [H₁] at he₁
    rw [H₂] at he₂
    exact ⟨(congrArg Prod.fst he₁).symm,(congrArg Prod.snd he₁).symm,
      (congrArg Prod.fst he₂).symm,(congrArg Prod.snd he₂).symm⟩

/-- Polynomial division at the prescribed cutoff argument determines the cofactor
modulo the first factor by the derivative. -/
theorem polynomial_cofactor_congruence (f : ℤ[X]) (a x : ℤ) :
    ∃ B : ℤ, f.eval x-f.eval a=(x-a)*B ∧ (x-a) ∣ B-f.derivative.eval a := by
  have H : X-C a ∣ f-C (f.eval a) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨g,hg⟩ := H
  have Hx := congrArg (eval x) hg
  have Ha := congrArg (fun p : ℤ[X] => p.derivative.eval a) hg
  simp [derivative_mul] at Ha
  exact ⟨g.eval x,by simpa using Hx,by rw [Ha]; exact sub_dvd_eval_sub x a g⟩

open Nat in
private theorem ordCompl_pow (a p k : ℕ) : ordCompl[p] (a^k) = (ordCompl[p] a)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.ordCompl_mul,ih,pow_succ]

open Nat in
/-- A cofactor congruent to seven forces the positive first factor to be
seven to some exponent times a perfect power, with the power root prime to seven. -/
theorem factor_seven_mul_power {a b z : ℤ} {k : ℕ} (ha : 0 < a) (hz : z ≠ 0) (hk : k ≠ 0)
    (H : a*b=z^k) (H₇ : a ∣ b-7) :
    ∃ e A : ℕ, 0 < A ∧ ¬ 7 ∣ A ∧ a=(7 : ℤ)^e*(A : ℤ)^k := by
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.ne'
  have hb0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rintro rfl; exact pow_ne_zero k hz (by simpa using H.symm))
  have hp₇ : Nat.Prime 7 := by decide
  have hcop : Nat.Coprime (ordCompl[7] a.natAbs) (ordCompl[7] b.natAbs) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have Hpa := Int.natCast_dvd.mpr (hpa.trans (Nat.ordCompl_dvd _ 7))
    have Hpb := Int.natCast_dvd.mpr (hpb.trans (Nat.ordCompl_dvd _ 7))
    have H7 : (p : ℤ) ∣ 7 := by
      have H' := dvd_sub Hpb (Hpa.trans H₇)
      simpa using H'
    have hp7 : p ∣ 7 := by simpa using Int.natCast_dvd.mp H7
    have hpe : p=7 := (Nat.prime_dvd_prime_iff_eq hp hp₇).mp hp7
    subst p
    exact Nat.not_dvd_ordCompl hp₇ ha0 hpa
  have Habs := congrArg (fun q : ℤ => q.natAbs) H
  simp only [Int.natAbs_mul,Int.natAbs_pow] at Habs
  have hpw := congrArg (fun n : ℕ => ordCompl[7] n) Habs
  rw [Nat.ordCompl_mul,ordCompl_pow] at hpw
  obtain ⟨A,hA⟩ := exists_eq_pow_of_mul_eq_pow (by rw [_root_.gcd_eq_nat_gcd,hcop]; exact isUnit_one) hpw
  have HA : 0 < A := by
    by_contra! h
    have hA0 : A=0 := by omega
    subst A
    cases k with
    | zero => exact hk rfl
    | succ k => exact (Nat.ordCompl_pos 7 ha0).ne' (by simpa using hA)
  have hn : a.natAbs=7^(a.natAbs.factorization 7)*A^k := by
    rw [← hA]
    exact (Nat.ordProj_mul_ordCompl_eq_self a.natAbs 7).symm
  have hnot : ¬7 ∣ A := by
    intro h
    exact Nat.not_dvd_ordCompl hp₇ ha0 (hA.symm ▸ h.trans (dvd_pow_self _ hk))
  refine ⟨a.natAbs.factorization 7,A,HA,hnot,?_⟩
  have hn' := congrArg Int.ofNat hn
  change (↑a.natAbs : ℤ) = ↑(7^(a.natAbs.factorization 7)*A^k) at hn'
  rwa [Int.natAbs_of_nonneg ha.le,Int.natCast_mul,Int.natCast_pow,Int.natCast_pow] at hn'

/-- The noncomputational restriction on possible inputs at indices twenty and
twenty-two in the Appendix H cutoff search. -/
theorem cutoff_candidates_twenty_twentyTwo {y z s : ℤ} {m k : ℕ} (hy : 2 ≤ y) (hz : z ≠ 0)
    (hk : k ≠ 0) (hs : s=1 ∨ s= -1) (hm : m=20 ∨ m=22) (H : second y m=z^k+s) :
    ∃ a : ℤ, ((m=20 ∧ a=s) ∨ (m=22 ∧ a= -s)) ∧
      ∃ e A : ℕ, 0 < A ∧ Odd A ∧ ¬7 ∣ A ∧ 2*y-a=(7 : ℤ)^e*(A : ℤ)^k := by
  obtain ⟨a,ha,ha',hvalue,hder⟩ : ∃ a : ℤ, ((m=20 ∧ a=s) ∨ (m=22 ∧ a= -s)) ∧
      (a=1 ∨ a= -1) ∧ (cutoffPolynomial m).eval a=s ∧ (cutoffPolynomial m).derivative.eval a=7 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := cutoffPolynomial_eval_twenty_twentyTwo hs
    rcases hm with rfl | rfl
    · exact ⟨s,Or.inl ⟨rfl,rfl⟩,hs,h₁,h₂⟩
    · exact ⟨-s,Or.inr ⟨rfl,rfl⟩,by rcases hs with rfl | rfl <;> norm_num,h₃,h₄⟩
  obtain ⟨B,hB,hB'⟩ := polynomial_cofactor_congruence (cutoffPolynomial m) a (2*y)
  rw [cutoffPolynomial_eval,hvalue,H] at hB
  rw [hder] at hB'
  have hp : 0 < 2*y-a := by rcases ha' with rfl | rfl <;> omega
  obtain ⟨e,A,hA,hA₇,he⟩ := factor_seven_mul_power hp hz hk (by linear_combination -hB) hB'
  refine ⟨a,ha,e,A,hA,?_,hA₇,he⟩
  rcases Nat.even_or_odd A with h | h
  · have H' := h.two_dvd
    have H'' : (2 : ℤ) ∣ (A : ℤ) := by exact_mod_cast H'
    have he' : (2 : ℤ) ∣ 2*y-a := he ▸ dvd_mul_of_dvd_right (H''.trans (dvd_pow_self _ hk)) _
    rcases ha' with rfl | rfl <;> obtain ⟨b,hb⟩ := he' <;> omega
  · exact h

/-- The defining real logarithm in the even-index cutoff. -/
noncomputable def cutoffLog (y : ℤ) : ℝ := Real.log ((y : ℝ)+Real.sqrt ((y : ℝ)^2-1))

/-- The exact endpoint lower bounds for the logarithm in the manuscript table. -/
def CutoffLogLowerBounds : Prop :=
  (∀ y : ℤ, 2 ≤ y → 1.31 ≤ cutoffLog y) ∧
  (∀ y : ℤ, 1000 ≤ y → 7.60 ≤ cutoffLog y) ∧
  (∀ y : ℤ, 20000 ≤ y → 10.5 ≤ cutoffLog y) ∧
  (∀ y : ℤ, 300000 ≤ y → 13.3 ≤ cutoffLog y) ∧
  (∀ y : ℤ, 10^8 ≤ y → 19 ≤ cutoffLog y) ∧
  (∀ y : ℤ, 3*10^13 ≤ y → 31 ≤ cutoffLog y)

private theorem cutoffLog_mono {y₀ y : ℤ} (hy₀ : 2 ≤ y₀) (h : y₀ ≤ y) : cutoffLog y₀ ≤ cutoffLog y := by
  have hy₀' : (2 : ℝ) ≤ y₀ := by exact_mod_cast hy₀
  have hy : (y₀ : ℝ) ≤ y := by exact_mod_cast h
  have hh : (y₀ : ℝ)^2-1 ≤ (y : ℝ)^2-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ (y : ℝ)+(y₀ : ℝ) by linarith)]
  unfold cutoffLog
  exact Real.log_le_log (by linarith only [hy₀', Real.sqrt_nonneg ((y₀ : ℝ)^2-1)])
    (add_le_add hy (Real.sqrt_le_sqrt hh))

private theorem log_lower_bound_by_exp_one {a : ℝ} {q r : ℕ} (ha : 0 < a) (hr : r ≠ 0)
    (H : (2.7182818286 : ℝ)^q ≤ a^r) : (q : ℝ)/r ≤ Real.log a := by
  apply (Real.le_log_iff_exp_le ha).mpr
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le ha.le hr).mp
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hr', ← mul_one (q : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le q).trans H

private theorem cutoffLog_ge_log_twice_sub_one {y : ℤ} (hy : 2 ≤ y) :
    Real.log (2*(y : ℝ)-1) ≤ cutoffLog y := by
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hs : (y : ℝ)-1 ≤ Real.sqrt ((y : ℝ)^2-1) := by
    apply (Real.le_sqrt (by linarith) (by nlinarith)).mpr
    nlinarith
  exact Real.log_le_log (by linarith) (by linarith)

/-- The six logarithm bounds in the Appendix H cutoff table. -/
theorem cutoffLogLowerBounds : CutoffLogLowerBounds := by
  have h₁ : 1.31 ≤ cutoffLog 2 := by
    have H := log_lower_bound_by_exp_one (q := 131) (r := 100) (a := 3.72) (by norm_num) (by decide) (by norm_num)
    have he : (1.72 : ℝ) ≤ Real.sqrt 3 := by
      apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      norm_num
    have hs : Real.log 3.72 ≤ cutoffLog 2 := by
      unfold cutoffLog
      norm_num only [Int.cast_ofNat]
      apply Real.log_le_log (by norm_num)
      norm_num at *
      linarith
    exact (by norm_num at H hs ⊢; exact H.trans hs)
  have h₂ : 7.60 ≤ cutoffLog 1000 := by
    have H := log_lower_bound_by_exp_one (q := 38) (r := 5) (a := 1999) (by norm_num) (by decide) (by norm_num)
    have hs := cutoffLog_ge_log_twice_sub_one (y := 1000) (by norm_num)
    norm_num at H hs ⊢
    exact H.trans hs
  have h₃ : 10.5 ≤ cutoffLog 20000 := by
    have H := log_lower_bound_by_exp_one (q := 21) (r := 2) (a := 39999) (by norm_num) (by decide) (by norm_num)
    have hs := cutoffLog_ge_log_twice_sub_one (y := 20000) (by norm_num)
    norm_num at H hs ⊢
    exact H.trans hs
  have h₄ : 13.3 ≤ cutoffLog 300000 := by
    have H := log_lower_bound_by_exp_one (q := 133) (r := 10) (a := 599999) (by norm_num) (by decide) (by norm_num)
    have hs := cutoffLog_ge_log_twice_sub_one (y := 300000) (by norm_num)
    norm_num at H hs ⊢
    exact H.trans hs
  have h₅ : 19 ≤ cutoffLog (10^8) := by
    have H := log_lower_bound_by_exp_one (q := 19) (r := 1) (a := 199999999) (by norm_num) (by decide) (by norm_num)
    have hs := cutoffLog_ge_log_twice_sub_one (y := 10^8) (by norm_num)
    norm_num at H hs ⊢
    exact H.trans hs
  have h₆ : 31 ≤ cutoffLog (3*10^13) := by
    have H := log_lower_bound_by_exp_one (q := 31) (r := 1) (a := 59999999999999) (by norm_num) (by decide) (by norm_num)
    have hs := cutoffLog_ge_log_twice_sub_one (y := 3*10^13) (by norm_num)
    norm_num at H hs ⊢
    exact H.trans hs
  exact ⟨fun _ h => h₁.trans (cutoffLog_mono (by norm_num) h),
    fun _ h => h₂.trans (cutoffLog_mono (by norm_num) h),
    fun _ h => h₃.trans (cutoffLog_mono (by norm_num) h),
    fun _ h => h₄.trans (cutoffLog_mono (by norm_num) h),
    fun _ h => h₅.trans (cutoffLog_mono (by norm_num) h),
    fun _ h => h₆.trans (cutoffLog_mono (by norm_num) h)⟩

/-- The explicit real inequality supplied by the large-height part of Appendix H. -/
def LargeHeightCutoff : Prop :=
  ∀ (y z s : ℤ) (m k : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) → 3 ≤ k →
    Even m → 20 ≤ m → second y m=z^k+s → 200 ≤ ((m : ℝ)+1)*cutoffLog y →
    (0.09355*((m : ℝ)+1)-1.69189)*cutoffLog y < 8.40+0.75*Real.exp (-(cutoffLog y))

/-- The rectangular domains verified by the finite check. The first two cases
are restricted further by the seven-part of the polynomial factor. -/
def CutoffFiniteDomain (y s : ℤ) (m k : ℕ) : Prop :=
  (m=20 ∧ y ≤ 3*10^13 ∧ ∃ e A : ℕ, 0 < A ∧ Odd A ∧ ¬7 ∣ A ∧ 2*y-s=(7 : ℤ)^e*(A : ℤ)^k) ∨
  (m=22 ∧ y ≤ 10^8 ∧ ∃ e A : ℕ, 0 < A ∧ Odd A ∧ ¬7 ∣ A ∧ 2*y+s=(7 : ℤ)^e*(A : ℤ)^k) ∨
  (m=24 ∧ y ≤ 300000) ∨
  (26 ≤ m ∧ m ≤ 38 ∧ y ≤ 20000) ∨
  (40 ≤ m ∧ m ≤ 198 ∧ y ≤ 1000)

/-- The manuscript's remaining finite exclusion, stated with the actual domain restriction. -/
def CutoffFiniteExclusion : Prop :=
  ∀ (y z s : ℤ) (m k : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) → 3 ≤ k →
    Even m → CutoffFiniteDomain y s m k → second y m ≠ z^k+s

private theorem cutoff_row {m₀ m : ℕ} {t₀ t : ℝ} (hm : m₀ ≤ m) (ht : t₀ ≤ t) (ht₀ : 0 < t₀)
    (hc : 0 ≤ 0.09355*((m₀ : ℝ)+1)-1.69189) (hprod : 200 ≤ ((m₀ : ℝ)+1)*t₀)
    (hgap : 8.40+0.75*(1/(1+t₀)) ≤ (0.09355*((m₀ : ℝ)+1)-1.69189)*t₀) :
    200 ≤ ((m : ℝ)+1)*t ∧ 8.40+0.75*Real.exp (-t) ≤ (0.09355*((m : ℝ)+1)-1.69189)*t := by
  have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have ht' : 0 ≤ t := ht₀.le.trans ht
  have HC : 0.09355*((m₀ : ℝ)+1)-1.69189 ≤ 0.09355*((m : ℝ)+1)-1.69189 := by linarith
  have hL := mul_le_mul HC ht ht₀.le (hc.trans HC)
  have he : Real.exp (-t) ≤ 1/(1+t₀) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith only [ht,Real.add_one_le_exp t])
  exact ⟨hprod.trans (mul_le_mul (by linarith only [hm']) ht ht₀.le (by positivity)),
    by linarith only [hgap,hL,he]⟩

/-- The even-index bound from the spectral cutoff and
the numerical exclusion on the stated finite domain. -/
theorem even_index_bound_from_cutoff (hlarge : LargeHeightCutoff)
    (hfinite : CutoffFiniteExclusion) : EvenIndexBound := by
  intro y z s m k hy hz hs hk hm H
  by_contra! hM
  have hm20 : 20 ≤ m := by obtain ⟨n,hn⟩ := hm; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := cutoffLogLowerBounds
  have hforbid {m₀ : ℕ} {t₀ : ℝ} (ha : m₀ ≤ m) (hb : t₀ ≤ cutoffLog y)
      (hc : 0 < t₀) (hd : 0 ≤ 0.09355*((m₀ : ℝ)+1)-1.69189)
      (he : 200 ≤ ((m₀ : ℝ)+1)*t₀)
      (hf : 8.40+0.75*(1/(1+t₀)) ≤ (0.09355*((m₀ : ℝ)+1)-1.69189)*t₀) : False := by
    obtain ⟨hH,hmax⟩ := cutoff_row ha hb hc hd he hf
    exact (not_lt_of_ge hmax) (hlarge y z s m k hy hz hs hk hm hm20 H hH)
  have hm198 : m ≤ 198 := by
    by_contra! h
    have Hm : 200 ≤ m := by obtain ⟨r,hr⟩ := hm; omega
    exact hforbid Hm (h₁ y hy) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply hfinite y z s m k hy hz hs hk hm _ H
  have hsmall : m=20 ∨ m=22 ∨ m=24 ∨ (26 ≤ m ∧ m ≤ 38) ∨ 40 ≤ m := by
    obtain ⟨r,hr⟩ := hm
    omega
  rcases hsmall with rfl | rfl | rfl | ⟨hlo,hhi⟩ | hlo
  · have hy' : y ≤ 3*10^13 := by
      by_contra! h
      exact hforbid (m₀ := 20) (by norm_num) (h₆ y h.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨a,ha,e,A,hA,hAo,hA₇,he⟩ := cutoff_candidates_twenty_twentyTwo hy hz.ne' (by omega) hs (Or.inl rfl) H
    have he' : a=s := by rcases ha with ⟨_,h⟩ | ⟨h,_⟩ <;> omega
    exact Or.inl ⟨rfl,hy',e,A,hA,hAo,hA₇,he' ▸ he⟩
  · have hy' : y ≤ 10^8 := by
      by_contra! h
      exact hforbid (m₀ := 22) (by norm_num) (h₅ y h.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨a,ha,e,A,hA,hAo,hA₇,he⟩ := cutoff_candidates_twenty_twentyTwo hy hz.ne' (by omega) hs (Or.inr rfl) H
    have he' : a= -s := by rcases ha with ⟨h,_⟩ | ⟨_,h⟩ <;> omega
    exact Or.inr (Or.inl ⟨rfl,hy',e,A,hA,hAo,hA₇,by rw [he'] at he; linarith only [he]⟩)
  · have hy' : y ≤ 300000 := by
      by_contra! h
      exact hforbid (m₀ := 24) (by norm_num) (h₄ y h.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hy'⟩))
  · have hy' : y ≤ 20000 := by
      by_contra! h
      exact hforbid hlo (h₃ y h.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlo,hhi,hy'⟩)))
  · have hy' : y ≤ 1000 := by
      by_contra! h
      exact hforbid hlo (h₂ y h.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlo,hm198,hy'⟩)))

end HaiWalsh.DiscriminantMinus
