import OML.HaiWalsh.Indices
import Mathlib.RingTheory.Int.Basic

/-! The integer coefficient argument in the index-two classification. -/

namespace HaiWalsh

/-- The coefficient identities in the two norm-one square classes of the cubic
order in Appendix B. -/
def IndexTwoCubicCoefficientClasses : Prop :=
  ∀ t z σ : ℤ, (σ = 1 ∨ σ = -1) → t ^ 3 + 2*t + 1 = σ*z^2 →
    ∃ b c d : ℤ,
      (b^2+2*c^2+2*d*c = 0 ∧ 2*b*d-c^2 = -σ ∧ t = σ*(d^2-2*b*(b+c))) ∨
      (c^2 = 2*b*d ∧ d^2-2*b*(b+c) = σ ∧ σ*t = b^2+2*c^2+2*d*c)

/-- The remaining quartic conclusion from comparison of the two units. -/
def IndexTwoQuarticIdentification : Prop :=
  ∀ p q : ℤ, 0 < p → Odd p → p^4+8*p*q^3-8*q^4 = 1 → q = 0 ∨ q = p

/-- The first square class gives exactly the abscissa one and the positive sign. -/
theorem indexTwo_firstClass {t σ b c d : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h₀ : b^2+2*c^2+2*d*c = 0) (h₁ : 2*b*d-c^2 = -σ)
    (ht : t = σ*(d^2-2*b*(b+c))) : σ = 1 ∧ t = 1 := by
  have hspos : σ = 1 := by
    rcases hσ with hs | hs
    · exact hs
    · rw [hs] at h₁
      have hh₀ := congrArg (Int.castRingHom (ZMod 4)) h₀
      have hh₁ := congrArg (Int.castRingHom (ZMod 4)) h₁
      change (↑(b^2+2*c^2+2*d*c : ℤ) : ZMod 4) = (0 : ℤ) at hh₀
      change (↑(2*b*d-c^2 : ℤ) : ZMod 4) = (↑(-(-1) : ℤ) : ZMod 4) at hh₁
      push_cast at hh₀ hh₁
      have test : ∀ B C D : ZMod 4,
          B^2+2*C^2+2*D*C = 0 → 2*B*D-C^2 ≠ 1 := by decide
      exact False.elim (test _ _ _ hh₀ (by simpa using hh₁))
  rw [hspos] at h₁ ht
  have hcop : IsCoprime c b := ⟨c, -2*d, by linear_combination -h₁⟩
  have hdiv : c ∣ b^2 := ⟨-2*c-2*d, by linear_combination h₀⟩
  have hunit := (hcop.pow_right (n := 2)).isUnit_of_dvd hdiv
  refine ⟨hspos, ?_⟩
  rcases Int.isUnit_iff.mp hunit with hc | hc <;> rw [hc] at h₀ h₁ ht
  all_goals
    have hbd : b*d = 0 := by nlinarith only [h₁]
    rcases mul_eq_zero.mp hbd with hb | hd
    · rw [hb] at h₀ ht
      norm_num at h₀ ht
      first
      | have hd : d = -1 := by linarith only [h₀]
        simpa [hd] using ht
      | have hd : d = 1 := by linarith only [h₀]
        simpa [hd] using ht
    · rw [hd] at h₀
      nlinarith only [h₀, sq_nonneg b]

private theorem isSquare_of_associated_sq {a b : ℤ} (ha : 0 ≤ a)
    (h : Associated (b^2) a) : a = b^2 := by
  have hadd := h.symm
  rw [Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at hadd
  rcases hadd with hadd | hadd
  · exact hadd
  · nlinarith only [hadd, sq_nonneg b, ha]

private theorem square_eq_square_sign {a b : ℤ} (h : a^2 = b^2) : a = b ∨ a = -b :=
  sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- The second square class gives integral variables for the quartic equation,
including the case where the second variable vanishes. -/
theorem indexTwo_secondClass {t σ b c d : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h₀ : c^2 = 2*b*d) (h₁ : d^2-2*b*(b+c) = σ)
    (h₂ : σ*t = b^2+2*c^2+2*d*c) :
    ∃ p q : ℤ, 0 < p ∧ Odd p ∧ σ = 1 ∧ p^4+8*p*q^3-8*q^4 = 1 ∧
      t = (2*q^2)^2+2*(-2*p*q)^2+2*p^2*(-2*p*q) := by
  suffices ∀ b c d : ℤ, c^2 = 2*b*d → d^2-2*b*(b+c) = σ →
      σ*t = b^2+2*c^2+2*d*c → 0 < d →
      ∃ p q : ℤ, 0 < p ∧ Odd p ∧ σ = 1 ∧ p^4+8*p*q^3-8*q^4 = 1 ∧
        t = (2*q^2)^2+2*(-2*p*q)^2+2*p^2*(-2*p*q) by
    rcases lt_trichotomy d 0 with hd | hd | hd
    · exact this (-b) (-c) (-d) (by nlinarith only [h₀]) (by nlinarith only [h₁])
        (by nlinarith only [h₂]) (by omega)
    · rw [hd] at h₁
      have hh : -2*(b*(b+c)) = σ := by linear_combination h₁
      rcases hσ with hs | hs <;> rw [hs] at hh <;> omega
    · exact this b c d h₀ h₁ h₂ hd
  intro b c d he₀ he₁ he₂ hd
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdodd : Odd d := by
    have hc := congrArg (Int.castRingHom (ZMod 2)) he₁
    change (↑(d^2-2*b*(b+c) : ℤ) : ZMod 2) = ↑σ at hc
    push_cast at hc
    have hs : (σ : ZMod 2) = 1 := by rcases hσ with rfl | rfl <;> decide
    rw [hs] at hc
    have hdmod : (d : ZMod 2) = 1 := by
      have test : ∀ D B C : ZMod 2, D^2-2*B*(B+C) = 1 → D = 1 := by decide
      exact test _ _ _ hc
    rw [Int.odd_iff]
    exact (ZMod.intCast_eq_intCast_iff' d 1 2).mp (by simpa using hdmod)
  have hc : IsCoprime b d := ⟨-2*σ*(b+c), σ*d, by linear_combination σ*he₁+hσ2⟩
  have hcop := (Int.isCoprime_two_left.mpr hdodd).mul_left hc
  have hb : 0 ≤ b := by
    by_contra hb
    have hneg : 2*b*d < 0 := mul_neg_of_neg_of_pos (by omega) hd
    nlinarith only [hneg, he₀, sq_nonneg c]
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop he₀.symm
  obtain ⟨p₀, hpp⟩ := exists_associated_pow_of_mul_eq_pow' hcop.symm
    (by simpa only [mul_comm d (2*b)] using he₀.symm)
  have hb₂ : 2*b = w^2 := isSquare_of_associated_sq (by omega) hw
  have hdp : d = |p₀|^2 := by rw [sq_abs]; exact isSquare_of_associated_sq hd.le hpp
  have hwEven : (2 : ℤ) ∣ w := by
    have h := congrArg (Int.castRingHom (ZMod 2)) hb₂
    change (↑(2*b) : ZMod 2) = ↑(w^2) at h
    push_cast at h
    have test : ∀ B W : ZMod 2, 2 * B = W^2 → W = 0 := by decide
    have hm : (w : ZMod 2) = 0 := test _ _ h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd w 2).mp hm
  obtain ⟨q₀, hq₀⟩ := hwEven
  have hbq : b = 2*q₀^2 := by rw [hq₀] at hb₂; nlinarith only [hb₂]
  let p := |p₀|
  have hp : 0 < p := by
    have hpn : 0 ≤ p := abs_nonneg _
    by_contra hp
    have he : p = 0 := by omega
    change d = p^2 at hdp
    rw [he] at hdp
    omega
  have hpodd : Odd p := by
    change d = p^2 at hdp
    rw [hdp] at hdodd
    apply Int.isCoprime_two_left.mp
    apply (IsCoprime.pow_right_iff (m := 2) (by decide)).mp
    exact Int.isCoprime_two_left.mpr hdodd
  have hcq : c = 2*p*q₀ ∨ c = -(2*p*q₀) := by
    apply square_eq_square_sign
    change d = p^2 at hdp
    rw [hbq, hdp] at he₀
    nlinarith only [he₀]
  obtain ⟨q, hq, hcc⟩ : ∃ q : ℤ, b = 2*q^2 ∧ c = -2*p*q := by
    rcases hcq with hcq | hcq
    · refine ⟨-q₀, by simpa using hbq, by rw [hcq]; ring⟩
    · exact ⟨q₀, hbq, by rw [hcq]; ring⟩
  change d = p^2 at hdp
  rw [hq, hcc, hdp] at he₁ he₂
  have hquart : p^4+8*p*q^3-8*q^4 = σ := by linear_combination he₁
  have hs : σ = 1 := by
    rcases hσ with hs | hs
    · exact hs
    · rw [hs] at hquart
      obtain ⟨n, hn⟩ := hpodd
      rw [hn] at hquart
      have hm := congrArg (Int.castRingHom (ZMod 8)) hquart
      change (↑((2*n+1)^4+8*(2*n+1)*q^3-8*q^4 : ℤ) : ZMod 8) = ↑(-1 : ℤ) at hm
      push_cast at hm
      have test : ∀ N Q : ZMod 8, (2*N+1)^4+8*(2*N+1)*Q^3-8*Q^4 ≠ -1 := by decide
      exact False.elim (test _ _ (by simpa [two_mul] using hm))
  exact ⟨p, q, hp, hpodd, hs, hquart.trans hs, by simpa [hs] using he₂⟩

/-- The signed cubic classification under the exact square class and quartic inputs. -/
theorem indexTwo_signed_cubic_of_classes_and_quartic
    (classes : IndexTwoCubicCoefficientClasses) (quartic : IndexTwoQuarticIdentification)
    {t z σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (h : t^3+2*t+1 = σ*z^2) :
    σ = 1 ∧
      ((t = 0 ∧ (z = 1 ∨ z = -1)) ∨
       (t = 1 ∧ (z = 2 ∨ z = -2)) ∨
       (t = 8 ∧ (z = 23 ∨ z = -23))) := by
  obtain ⟨b, c, d, hcase⟩ := classes t z σ hσ h
  have ht : σ = 1 ∧ (t = 0 ∨ t = 1 ∨ t = 8) := by
    rcases hcase with ⟨h₀, h₁, ht⟩ | ⟨h₀, h₁, ht⟩
    · obtain ⟨hs, rfl⟩ := indexTwo_firstClass hσ h₀ h₁ ht
      exact ⟨hs, Or.inr (Or.inl rfl)⟩
    · obtain ⟨p, q, hp, hpo, hs, hq, ht⟩ := indexTwo_secondClass hσ h₀ h₁ ht
      refine ⟨hs, ?_⟩
      rcases quartic p q hp hpo hq with hqzero | hqeq
      · exact Or.inl (by simpa [hqzero] using ht)
      · subst q
        have hp4 : p^4 = 1 := by linear_combination hq
        have hp1 : p = 1 := by
          by_contra hne
          have hlt : 1 < p := by omega
          have hp4lt := pow_lt_pow_left₀ hlt (by decide : (0 : ℤ) ≤ 1) (by decide : (4 : ℕ) ≠ 0)
          norm_num [hp4] at hp4lt
        exact Or.inr (Or.inr (by simpa [hp1] using ht))
  refine ⟨ht.1, ?_⟩
  rw [ht.1] at h
  rcases ht.2 with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, square_eq_square_sign (by linarith only [h])⟩
  · exact Or.inr (Or.inl ⟨rfl, square_eq_square_sign (by linarith only [h])⟩)
  · exact Or.inr (Or.inr ⟨rfl, square_eq_square_sign (by linarith only [h])⟩)

/-- The negative-shift index-two point list under the two arithmetic inputs. -/
theorem indexTwoMinusPointList_of_classes_and_quartic
    (classes : IndexTwoCubicCoefficientClasses) (quartic : IndexTwoQuarticIdentification) :
    IndexTwoMinusPointList := by
  intro t z ht
  exact (indexTwo_signed_cubic_of_classes_and_quartic classes quartic (σ := 1)
    (Or.inl rfl) (by simpa using ht.symm)).2

end HaiWalsh
