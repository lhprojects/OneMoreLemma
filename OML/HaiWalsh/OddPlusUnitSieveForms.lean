import OML.HaiWalsh.OddPlusUnitForms
import OML.HaiWalsh.OddPlusSieveAssembly

/-! Initial sieve rows from the integral unit forms. -/

namespace HaiWalsh

open Polynomial

/-- The noncubic unit conclusion for candidates in the sieve. -/
def OddPlusNoncubicUnitClasses : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 3 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p → p < 3500 →
    ¬ p ∣ 2*m-1 → a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
    (p : ℤ)^2 ∣ a ∧ ∃ γ : AdjoinRoot (shiftedPellCurve m),
      AdjoinRoot.of (shiftedPellCurve m) a-AdjoinRoot.root (shiftedPellCurve m) =
        (-AdjoinRoot.root (shiftedPellCurve m))*γ^p

/-- The cubic unit classes and the two initial congruences at prime five. -/
def OddPlusCubicUnitClasses : Prop :=
  ∀ {a w : ℤ} {p : ℕ}, p.Prime → 5 ≤ p → p < 110 → a ≠ 0 → Even a →
    (shiftedPellCurve 2).eval a = w^p →
    ∃ (i : ℕ) (B : ℤ[X]), i < p ∧
      (p = 5 → (i = 0 ∧ a%50 = 22) ∨ (i = 1 ∧ a%50 = 0)) ∧
      shiftedPellCurve 2 ∣ C a-X-(-X)^i*B^p

/-- The two unit statements supply precisely the starting forms of every
row in the odd-prime residue sieve. -/
theorem odd_plus_sieve_global_forms_of_unit_classes
    (hnoncubic : OddPlusNoncubicUnitClasses) (hcubic : OddPlusCubicUnitClasses) :
    OddPlusSieveGlobalForms := by
  intro a w m p hm hm' hp hp₅ hp3500 hp110 hgap ha he h
  by_cases hm₂ : m = 2
  · subst m
    obtain ⟨i, B, hi, h5, hB⟩ := hcubic hp hp₅ (hp110 rfl) ha he h
    exact ⟨i, B, hi, fun hm => by omega, fun _ => h5, hB⟩
  · have hm₃ : 3 ≤ m := by omega
    obtain ⟨hdiv, γ, hγ⟩ := hnoncubic hm₃ hm' hp hp₅ hp3500 hgap ha he h
    obtain ⟨B, hB⟩ := exists_polynomial_power_form (i := 1) (by simpa using hγ)
    have hodd := hp.odd_of_ne_two (by omega)
    have hcoprime : Nat.Coprime 2 (p^2) := (Nat.coprime_two_left.mpr hodd).pow_right 2
    have H : IsCoprime (2 : ℤ) ((p : ℤ)^2) := by
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hcoprime :
        IsCoprime ((2 : ℕ) : ℤ) ((p^2 : ℕ) : ℤ))
    have h₂ : (2 : ℤ) ∣ a := even_iff_two_dvd.mp he
    exact ⟨1, B, by omega, fun _ => ⟨rfl, H.mul_dvd h₂ hdiv⟩, fun hEq => (hm₂ hEq).elim, hB⟩

end HaiWalsh
