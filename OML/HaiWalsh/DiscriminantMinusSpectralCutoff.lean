import OML.HaiWalsh.DiscriminantMinusCutoff

/-! Combining the spectral inequality and prime losses in the minus-index cutoff. -/

namespace HaiWalsh.DiscriminantMinus

private theorem cutoff_sqrt_log_le (y : ℤ) (hy : 2 ≤ y) :
    Real.log (Real.sqrt ((y : ℝ)^2-1)) ≤ cutoffLog y-Real.log 2 := by
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hd : 0 < (y : ℝ)^2-1 := by nlinarith
  have hs : Real.sqrt ((y : ℝ)^2-1) ≤ y := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold cutoffLog
  rw [← Real.log_div (by positivity) (by norm_num)]
  exact Real.log_le_log (Real.sqrt_pos.mpr hd) (by linarith)

private theorem cutoff_log_y_add_one (y : ℤ) (hy : 2 ≤ y) :
    Real.log ((y : ℝ)+1) = cutoffLog y-Real.log 2+2*Real.log (1+Real.exp (-(cutoffLog y))) := by
  let d := Real.sqrt ((y : ℝ)^2-1)
  let α := (y : ℝ)+d
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d^2=(y : ℝ)^2-1 := Real.sq_sqrt (by nlinarith)
  have hα : 0 < α := by dsimp [α]; linarith
  have hα' : α⁻¹ = (y : ℝ)-d := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [α]
    linear_combination -hd₂
  have hprod : (y : ℝ)+1 = α/2*(1+α⁻¹)^2 := by
    have H := mul_inv_cancel₀ hα.ne'
    have he : α*(α⁻¹)^2 = α⁻¹ := by linear_combination α⁻¹*H
    have hsum : α+α⁻¹=2*(y : ℝ) := by rw [hα']; dsimp [α]; ring
    linear_combination -(1/2:ℝ)*hsum-H-(1/2:ℝ)*he
  change Real.log ((y : ℝ)+1) = Real.log α-Real.log 2+2*Real.log (1+Real.exp (-Real.log α))
  conv_lhs => rw [hprod]
  rw [Real.exp_neg,Real.exp_log hα,Real.log_mul (by positivity) (by positivity),
    Real.log_div hα.ne' (by norm_num),Real.log_pow]
  norm_num

private theorem exp_neg_thirteen_lt : Real.exp (-13) < 1/8192 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  rw [show (13 : ℝ) = (13 : ℕ)*1 by norm_num,Real.exp_nat_mul]
  have H := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0 : ℝ) ≤ 2) (by decide : (13 : ℕ) ≠ 0)
  norm_num only [show (2 : ℝ)^13=8192 by norm_num] at H
  exact H

private theorem minus_norm_log_lower {H s : ℝ} (hH : 200 ≤ H) (hs : s=1 ∨ s= -1) :
    -(1/4096 : ℝ) ≤ Real.log (1+s*Real.exp (-H)) := by
  have hE₀ := Real.exp_pos (-H)
  have he : Real.exp (-H) < 1/8192 :=
  (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_thirteen_lt
  rcases hs with rfl | rfl
  · have h := Real.log_nonneg (show 1 ≤ 1+1*Real.exp (-H) by linarith only [hE₀])
    linarith
  · set u := Real.exp (-H) with hu
    have hu₀ : 0 < 1-u := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu₀)
    rw [Real.log_inv, ← one_div] at h
    have H' : (1 / (1-u)) - 1 ≤ 2*u := by
      rw [sub_le_iff_le_add,div_le_iff₀ hu₀]
      nlinarith only [mul_nonneg hE₀.le (show 0 ≤ 1-2*u by linarith)]
    rw [show 1+(-1 : ℝ)*u=1-u by ring]
    linarith only [h,H',he]

private theorem spectral_errors_lt {R G H s : ℝ} (hR' : R ≤ 9.22370)
    (hG : 0 ≤ G) (hG' : G ≤ 1.49935) (hH : 200 ≤ H) (hs : s=1 ∨ s= -1) :
    R/2*Real.exp (-H/15)-G/2*Real.log (1+s*Real.exp (-H)) < 0.001 := by
  have hr : Real.exp (-H/15) < 1/8192 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_thirteen_lt
  have hlog := minus_norm_log_lower hH hs
  have H₁ := mul_le_mul hR' hr.le (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 9.22370)
  have H₂ := mul_le_mul_of_nonneg_left (show -Real.log (1+s*Real.exp (-H)) ≤ 1/4096 by linarith) hG
  have H₃ := mul_le_mul_of_nonneg_right hG' (by norm_num : (0 : ℝ) ≤ 1/4096)
  nlinarith only [H₁,H₂,H₃]

private theorem log_nineHundred_lt : Real.log 900 < 6.803 := by
  rw [show (900 : ℝ)= (3*10)^2 by norm_num,Real.log_pow,Real.log_mul (by norm_num) (by norm_num),Real.log_ten_eq]
  norm_num
  linarith only [Real.log_three_lt_d9,Real.log_two_lt_d9,Real.log_five_lt_d9]

/-- The arithmetic bounds on the spectral constants used by Appendix H. -/
structure MinusCutoffConstants where
  R : ℝ
  RH : ℝ
  Q : ℝ
  G : ℝ
  C : ℝ
  J : ℝ
  R_upper : R ≤ 9.22370
  RH_upper : RH ≤ 16.87668
  Q_lower : 1.31704 ≤ Q
  Q_upper : Q ≤ 1.31705
  G_lower : 1.49934 ≤ G
  G_upper : G ≤ 1.49935
  C_upper : C ≤ 1.589
  J_lower : 2.156 ≤ J

/-- At odd residue characteristic an active signed factor over a prime of the
discriminant forces `y+s` to vanish and `y-s` to be a unit in the residue field. -/
theorem minus_active_odd_residue {F : Type*} [Field F] {y α τ s : F} {N : ℕ}
    (h2 : (2 : F) ≠ 0) (hs : s^2=1) (hN : Odd N) (hD : y^2=1)
    (hτ : τ^2=y^2-1) (hα : α=y+τ) (hactive : α^N+s=0) :
    y+s=0 ∧ y-s ≠ 0 := by
  have hτ' : τ=0 := eq_zero_of_pow_eq_zero (by rw [hτ,hD,sub_self] : τ^2=0)
  have he : α=y := by simpa [hτ'] using hα
  obtain ⟨n,rfl⟩ := hN
  rw [he,pow_succ,pow_mul,hD,one_pow,one_mul] at hactive
  refine ⟨hactive,?_⟩
  intro hh
  have he' : s*2=0 := by linear_combination hactive-hh
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  exact (mul_ne_zero hs0 h2) he'

/-- The factor left after dividing by the first signed unit factor has residue
one in characteristic two when the power exponent is odd. -/
theorem minus_dyadic_factor {R F : Type*} [CommRing R] [Field F] [CharP F 2]
    (red : R →+* F) {α s : R} {N : ℕ} (hα : red α=1) (hs : s=1 ∨ s= -1)
    (hN : Odd N) : ∃ U : R, α^N+s=(α+s)*U ∧ red U=1 := by
  have hneg : red (-s)=1 := by
    rcases hs with rfl | rfl
    · rw [map_neg,map_one,CharTwo.neg_eq]
    · rw [neg_neg,map_one]
  refine ⟨∑ i ∈ Finset.range N, α^i*(-s)^(N-1-i),?_,?_⟩
  · have H := geom_sum₂_mul α (-s) N
    have Hs : s^N=s := by rcases hs with rfl | rfl <;> simp [hN.neg_one_pow]
    rw [sub_neg_eq_add, hN.neg_pow, Hs, sub_neg_eq_add] at H
    exact H.symm.trans (mul_comm _ _)
  · rw [map_sum]
    simp only [map_mul,map_pow,hα,hneg,one_pow,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_one]
    obtain ⟨n,rfl⟩ := hN
    push_cast
    rw [show (2 : F)=0 by exact CharP.cast_eq_zero F 2,zero_mul,zero_add]

/-- The archimedean expression for half the logarithm of the absolute norm
in the minus-discriminant bound. The two conjugates are inverse units. -/
theorem minus_norm_log_identity {H s : ℝ} (hH : 0 < H) (hs : s=1 ∨ s= -1) :
    Real.log |2+s*(Real.exp H+Real.exp (-H))|/2 =
      H/2+Real.log (1+s*Real.exp (-H)) := by
  have hE : Real.exp H*Real.exp (-H)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hs2 : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hsabs : |s|=1 := by rcases hs with rfl | rfl <;> norm_num
  have hPos : 0 < 1+s*Real.exp (-H) := by
    rcases hs with rfl | rfl
    · positivity
    · have hlt : Real.exp (-H) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  have he : s*(2+s*(Real.exp H+Real.exp (-H))) = Real.exp H*(1+s*Real.exp (-H))^2 := by
    linear_combination -(2*s+s^2*Real.exp (-H))*hE+(Real.exp H)*hs2
  have habs := congrArg abs he
  rw [abs_mul,hsabs,one_mul] at habs
  have hePos : 0 ≤ Real.exp H*(1+s*Real.exp (-H))^2 := mul_nonneg (Real.exp_pos H).le (sq_nonneg _)
  rw [abs_of_nonneg hePos] at habs
  rw [habs,Real.log_mul (Real.exp_pos H).ne' (pow_ne_zero _ hPos.ne'),Real.log_exp,Real.log_pow]
  norm_num
  ring

/-- The arithmetic valuation conditions used for the prime-loss sum. The two
contact cases at three and five record exactly the retained loss there. -/
def MinusLocalLossData (p : ℕ) (j b L gap : ℝ) : Prop :=
  0 ≤ j ∧ 0 ≤ b ∧
  (p=2 → L=3 ∧ gap=(1+b)/2) ∧
  (p=3 ∨ p=5 → (L=2 ∧ gap ≤ b/2) ∨ (L=4/3 ∧ gap=1)) ∧
  (p ≠ 2 → p ≠ 3 → p ≠ 5 → L ≤ j/2 ∧ gap ≤ b/2)

/-- The contact exponent of Appendix H. -/
noncomputable def minusContactExponent (p : ℕ) (d ell : ℝ) : ℝ :=
  if p=2 ∨ d=0 ∨ ell=0 then 0 else if p=3 ∨ p=5 then ell-1 else ell

/-- The local bound on the loss from the different term. -/
noncomputable def minusDifferentLoss (p : ℕ) (j contact : ℝ) : ℝ :=
  if p=2 then 3 else if p=3 ∨ p=5 then if contact=0 then 2 else 4/3 else j/2

/-- The contact and different-loss formula give the local inequalities as soon
as the claimed valuation identity holds at two and at each active odd prime. -/
theorem minus_local_loss_data_of_valuations (p : ℕ) (j b d ell : ℝ)
    (hj : 0 ≤ j) (hb : 0 ≤ b) (hd : d ≠ 0 → 3 ≤ d)
    (h2 : p=2 → ell=(1+b)/2) (hodd : p ≠ 2 → ell ≠ 0 → ell=d+b/2) :
    MinusLocalLossData p j b (minusDifferentLoss p j (minusContactExponent p d ell))
      (ell-minusContactExponent p d ell) := by
  refine ⟨hj,hb,?_,?_,?_⟩
  · rintro rfl
    simp [minusContactExponent,minusDifferentLoss,h2 rfl]
  · intro h35
    have hp2 : p ≠ 2 := by rcases h35 with rfl | rfl <;> decide
    by_cases h : d=0 ∨ ell=0
    · have he : ell ≤ b/2 := by
        by_cases he : ell=0
        · linarith
        · have hd0 := h.resolve_right he
          linarith only [hodd hp2 he,hd0]
      simp only [minusContactExponent,minusDifferentLoss,hp2,h,h35,false_or,ite_true,ite_false,
        sub_zero]
      exact Or.inl ⟨trivial,he⟩
    · have hd0 : d ≠ 0 := fun h' => h (Or.inl h')
      have he0 : ell ≠ 0 := fun h' => h (Or.inr h')
      have he1 : ell-1 ≠ 0 := by have := hd hd0; linarith only [this,hodd hp2 he0,hb]
      simp [minusContactExponent,minusDifferentLoss,hp2,h35,hd0,he0,he1]
  · intro hp2 hp3 hp5
    by_cases he : ell=0
    · simp [minusContactExponent,minusDifferentLoss,hp2,hp3,hp5,he]
      positivity
    · by_cases hd0 : d=0
      · have hell : ell=b/2 := by linarith only [hodd hp2 he,hd0]
        simpa [minusContactExponent,minusDifferentLoss,hp2,hp3,hp5,hd0] using hell.le
      · simp [minusContactExponent,minusDifferentLoss,hp2,hp3,hp5,he,hd0]
        positivity

/-- A supplied prime-power factorization yields the corresponding logarithmic sum. -/
theorem sum_log_of_factorization {S : Finset ℕ} (a : ℕ → ℕ) (n : ℝ)
    (hp : ∀ p ∈ S, p.Prime) (H : ∏ p ∈ S, (p : ℝ)^(a p) = n) :
    ∑ p ∈ S, (a p : ℝ)*Real.log p = Real.log n := by
  rw [← H,Real.log_prod]
  · simp [Real.log_pow]
  · intro p hp'
    exact pow_ne_zero _ (by exact_mod_cast (hp p hp').ne_zero)

private theorem prime_loss_le (P : MinusCutoffConstants) {p : ℕ} {j b L gap : ℝ}
    (H : MinusLocalLossData p j b L gap) :
    P.Q*L+P.G/2*gap ≤ P.Q/2*j+P.G/4*b
      +P.Q*(if p=2 then 3 else 0)+P.Q*(if p=3 then 2 else 0)+P.Q*(if p=5 then 2 else 0)
      +P.G/4*(if p=2 then 1 else 0) := by
  obtain ⟨hj,hb,h2,h35,hrest⟩ := H
  have hQ : 0 ≤ P.Q := by linarith only [P.Q_lower]
  have hG : 0 ≤ P.G := by linarith only [P.G_lower]
  have hj' := mul_nonneg hQ hj
  have hb' := mul_nonneg hG hb
  have hc : 4*P.Q/3+P.G/2 ≤ 2*P.Q := by linarith only [P.Q_lower,P.G_upper]
  by_cases hp2 : p=2
  · subst p
    obtain ⟨rfl,rfl⟩ := h2 rfl
    norm_num
    nlinarith only [hj']
  by_cases hp3 : p=3
  · subst p
    rcases h35 (Or.inl rfl) with ⟨rfl,hgap⟩ | ⟨rfl,rfl⟩
    · have h' := mul_le_mul_of_nonneg_left hgap hG
      norm_num
      nlinarith only [h',hj']
    · norm_num
      nlinarith only [hc,hj',hb']
  by_cases hp5 : p=5
  · subst p
    rcases h35 (Or.inr rfl) with ⟨rfl,hgap⟩ | ⟨rfl,rfl⟩
    · have h' := mul_le_mul_of_nonneg_left hgap hG
      norm_num
      nlinarith only [h',hj']
    · norm_num
      nlinarith only [hc,hj',hb']
  obtain ⟨hL,hgap⟩ := hrest hp2 hp3 hp5
  simp only [hp2,hp3,hp5,ite_false,mul_zero,add_zero]
  have h₁ := mul_le_mul_of_nonneg_left hL hQ
  have h₂ := mul_le_mul_of_nonneg_left hgap hG
  nlinarith only [h₁,h₂]

/-- The local prime bounds sum to the exact global prime-loss expression used
by the spectral cutoff. The two norm factorizations are explicit inputs. -/
theorem prime_loss_sum_le (P : MinusCutoffConstants) {y : ℤ} (S : Finset ℕ)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (hp : ∀ p ∈ S, p.Prime)
    (j b L gap : ℕ → ℝ) (H : ∀ p ∈ S, MinusLocalLossData p (j p) (b p) (L p) (gap p))
    (hj : ∑ p ∈ S, j p*Real.log p = 2*Real.log (Real.sqrt ((y : ℝ)^2-1)))
    (hb : ∑ p ∈ S, b p*Real.log p ≤ Real.log ((y : ℝ)+1)) :
    ∑ p ∈ S, (P.Q*L p+P.G/2*gap p)*Real.log p ≤
      P.Q*Real.log (Real.sqrt ((y : ℝ)^2-1))+P.G/4*Real.log ((y : ℝ)+1)
      +P.Q*Real.log 1800+P.G/4*Real.log 2 := by
  have he (p : ℕ) :
      (P.Q/2*j p+P.G/4*b p+P.Q*(if p=2 then 3 else 0)+P.Q*(if p=3 then 2 else 0)
        +P.Q*(if p=5 then 2 else 0)+P.G/4*(if p=2 then 1 else 0))*Real.log p =
      P.Q/2*(j p*Real.log p)+P.G/4*(b p*Real.log p)
        +(if p=2 then P.Q*3*Real.log 2 else 0)
        +(if p=3 then P.Q*2*Real.log 3 else 0)
        +(if p=5 then P.Q*2*Real.log 5 else 0)
        +(if p=2 then P.G/4*Real.log 2 else 0) := by
    by_cases h₂ : p=2 <;> by_cases h₃ : p=3 <;> by_cases h₅ : p=5
    all_goals (first | subst p; norm_num at *; ring | simp [h₂,h₃,h₅]; ring)
  have hL := Finset.sum_le_sum (s := S) (fun p hp' => (mul_le_mul_of_nonneg_right
    (prime_loss_le P (H p hp')) (Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast (hp p hp').one_lt.le))))
  simp_rw [he] at hL
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hj] at hL
  simp only [Finset.sum_ite_eq',h2,h3,h5,ite_true] at hL
  have hh : Real.log 1800=3*Real.log 2+2*Real.log 3+2*Real.log 5 := by
    rw [show (1800 : ℝ)=2^3*3^2*5^2 by norm_num,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
  rw [hh]
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ P.G/4 by linarith only [P.G_lower])
  nlinarith only [hL,hb']

/-- The factor containing the dyadic contact has the stated signed norm. -/
theorem minus_dyadic_factor_norm {K : Type*} [Field K] {α y s : K}
    (hα : α ≠ 0) (hy : α+α⁻¹=2*y) (hs : s^2=1) :
    (α+s)*(α⁻¹+s)=2*s*(y+s) := by
  linear_combination mul_inv_cancel₀ hα+s*hy-hs

/-- The contact mass discarded in Appendix H is controlled by the signed
factor `y+s` and the small-prime adjustments. -/
theorem minus_contact_deficit_lt {y : ℤ} (hy : 2 ≤ y) (S : Finset ℕ)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (hp : ∀ p ∈ S, p.Prime)
    (j b L gap : ℕ → ℝ) (H : ∀ p ∈ S, MinusLocalLossData p (j p) (b p) (L p) (gap p))
    (hb : ∑ p ∈ S, b p*Real.log p ≤ Real.log ((y : ℝ)+1)) :
    ∑ p ∈ S, gap p*Real.log p < cutoffLog y/2+4 := by
  have hw (p : ℕ) (hp' : p ∈ S) :
      gap p ≤ b p/2+(if p=2 then 1/2 else 0)+(if p=3 then 1 else 0)+(if p=5 then 1 else 0) := by
    obtain ⟨_,hb,h2,h35,hrest⟩ := H p hp'
    by_cases h : p=2
    · subst p
      have he := (h2 rfl).2
      norm_num
      linarith
    by_cases h' : p=3
    · subst p
      rcases h35 (Or.inl rfl) with ⟨_,hg⟩ | ⟨_,hg⟩ <;> norm_num <;> linarith
    by_cases h'' : p=5
    · subst p
      rcases h35 (Or.inr rfl) with ⟨_,hg⟩ | ⟨_,hg⟩ <;> norm_num <;> linarith
    · simpa [h,h',h''] using (hrest h h' h'').2
  have hsplit (p : ℕ) :
      (b p/2+(if p=2 then 1/2 else 0)+(if p=3 then 1 else 0)+(if p=5 then 1 else 0))*Real.log p =
      (1/2)*(b p*Real.log p)+(if p=2 then Real.log 2/2 else 0)
        +(if p=3 then Real.log 3 else 0)+(if p=5 then Real.log 5 else 0) := by
    by_cases h₂ : p=2 <;> by_cases h₃ : p=3 <;> by_cases h₅ : p=5
    all_goals (first | subst p; norm_num at *; ring | simp [h₂,h₃,h₅]; ring)
  have hineq := Finset.sum_le_sum (s := S) (fun p hp' => mul_le_mul_of_nonneg_right (hw p hp')
    (Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast (hp p hp').one_lt.le)))
  simp_rw [hsplit] at hineq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hineq
  simp only [Finset.sum_ite_eq',h2,h3,h5,ite_true] at hineq
  rw [cutoff_log_y_add_one y hy] at hb
  have hT : 0 ≤ cutoffLog y := (by norm_num : (0 : ℝ) ≤ 1.31).trans (cutoffLogLowerBounds.1 y hy)
  have hExp : Real.exp (-(cutoffLog y)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-(cutoffLog y)) by positivity)
  linarith only [hineq,hb,hlog,hExp,Real.log_three_lt_d9,Real.log_five_lt_d9]

/-- The two inequalities for stability of the minus-discriminant flags, from
the norm formula, the contact deficit, and the normalization of half the total
flag mass. -/
theorem minus_stability_inequalities {H T N R s loss halfFlagMass : ℝ}
    (hH : 200 ≤ H) (hT : 0 ≤ T) (hN : 21 ≤ N) (hHT : H=N*T)
    (hR : R ≤ 9.22370) (hs : s=1 ∨ s= -1) (hloss : loss < T/2+4)
    (hMass : halfFlagMass=(H/2+Real.log (1+s*Real.exp (-H))-loss)/4) :
    R/4 < halfFlagMass ∧ (H/60+Real.log 2)/2 < halfFlagMass := by
  have h := mul_le_mul_of_nonneg_right hN hT
  have h₁ : T/2 ≤ H/42 := by linarith only [h,hHT]
  have h₂ := minus_norm_log_lower hH hs
  have h₃ := Real.log_two_lt_d9
  constructor <;> linarith only [hH,hR,hloss,hMass,h₁,h₂,h₃]

/-- The manuscript's raw spectral estimate together with the displayed prime-loss bound. -/
structure MinusCutoffSpectralData (P : MinusCutoffConstants) (y s : ℤ) (m : ℕ) : Prop where
  exists_loss : ∃ L : ℝ,
    let T := cutoffLog y
    let H := ((m : ℝ)+1)*T
    (P.G/4-P.RH/60)*H ≤ P.C-P.J+P.R/2*Real.exp (-H/15)
      -P.G/2*Real.log (1+(s : ℝ)*Real.exp (-H))+L ∧
    L ≤ P.Q*Real.log (Real.sqrt ((y : ℝ)^2-1))+P.G/4*Real.log ((y : ℝ)+1)
      +P.Q*Real.log 1800+P.G/4*Real.log 2

/-- The raw spectral witness assembled from the weighted inequality, local
valuation inequalities, and the two prime factorizations. -/
theorem minus_cutoff_spectral_data_of_local (P : MinusCutoffConstants) {y s : ℤ} {m : ℕ}
    (S : Finset ℕ) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (hp : ∀ p ∈ S, p.Prime) (j b L gap : ℕ → ℝ)
    (H : ∀ p ∈ S, MinusLocalLossData p (j p) (b p) (L p) (gap p))
    (hj : ∑ p ∈ S, j p*Real.log p = 2*Real.log (Real.sqrt ((y : ℝ)^2-1)))
    (hb : ∑ p ∈ S, b p*Real.log p ≤ Real.log ((y : ℝ)+1))
    (hEstimate : let T := cutoffLog y; let H := ((m : ℝ)+1)*T
      (P.G/4-P.RH/60)*H ≤ P.C-P.J+P.R/2*Real.exp (-H/15)
        -P.G/2*Real.log (1+(s : ℝ)*Real.exp (-H))
        +∑ p ∈ S, (P.Q*L p+P.G/2*gap p)*Real.log p) : MinusCutoffSpectralData P y s m :=
  ⟨⟨_,hEstimate,prime_loss_sum_le P S h2 h3 h5 hp j b L gap H hj hb⟩⟩

/-- The numerical cutoff from the exact spectral estimate and prime-loss bound. -/
theorem minus_spectral_data_implies_cutoff (P : MinusCutoffConstants) {y s : ℤ} {m : ℕ}
    (hy : 2 ≤ y) (hs : s=1 ∨ s= -1) (hH : 200 ≤ ((m : ℝ)+1)*cutoffLog y)
    (H : MinusCutoffSpectralData P y s m) :
    (0.09355*((m : ℝ)+1)-1.69189)*cutoffLog y < 8.40+0.75*Real.exp (-(cutoffLog y)) := by
  obtain ⟨L,hA,hL⟩ := H.exists_loss
  have hG : 0 ≤ P.G := by linarith only [P.G_lower]
  have hs' : (s : ℝ)=1 ∨ (s : ℝ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have he := spectral_errors_lt P.R_upper hG P.G_upper hH hs'
  have hQ : 0 ≤ P.Q := by linarith only [P.Q_lower]
  have ha := mul_le_mul_of_nonneg_left (cutoff_sqrt_log_le y hy) hQ
  have hb := cutoff_log_y_add_one y hy
  rw [hb] at hL
  have h900 : Real.log 1800-Real.log 2 = Real.log 900 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hq := mul_le_mul_of_nonneg_left log_nineHundred_lt.le hQ
  have hq' := mul_le_mul_of_nonneg_right P.Q_upper (show (0 : ℝ) ≤ 6.803 by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-(cutoffLog y)) by positivity)
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ P.G/2 by linarith)
  have hg := mul_le_mul_of_nonneg_right (show P.G/2 ≤ 0.75 by linarith only [P.G_upper])
    (Real.exp_pos (-(cutoffLog y))).le
  have ht : 0 ≤ cutoffLog y := (by norm_num : (0 : ℝ) ≤ 1.31).trans (cutoffLogLowerBounds.1 y hy)
  have hi := mul_le_mul_of_nonneg_right (show P.Q+P.G/4 ≤ 1.69189 by linarith only [P.Q_upper,P.G_upper]) ht
  have hj := mul_le_mul_of_nonneg_right (show 0.09355 ≤ P.G/4-P.RH/60 by
    linarith only [P.G_lower,P.RH_upper]) (show 0 ≤ ((m : ℝ)+1)*cutoffLog y by linarith)
  have hk : P.Q*Real.log 1800-P.Q*Real.log 2 = P.Q*Real.log 900 := by rw [← mul_sub,h900]
  nlinarith only [hA,hL,he,ha,hk,hq,hq',hh,hg,hi,hj,P.C_upper,P.J_lower]

/-- The Appendix H cutoff assumption follows from the raw spectral witness
at each proposed solution of large logarithmic height. -/
theorem large_height_cutoff_of_spectral (P : MinusCutoffConstants)
    (H : ∀ (y z s : ℤ) (m k : ℕ), 2 ≤ y → 0 < z → (s=1 ∨ s= -1) → 3 ≤ k →
      Even m → 20 ≤ m → second y m=z^k+s → 200 ≤ ((m : ℝ)+1)*cutoffLog y →
      MinusCutoffSpectralData P y s m) : LargeHeightCutoff := by
  intro y z s m k hy hz hs hk hm hm' hp hH
  exact minus_spectral_data_implies_cutoff P hy hs hH (H y z s m k hy hz hs hk hm hm' hp hH)

end HaiWalsh.DiscriminantMinus
