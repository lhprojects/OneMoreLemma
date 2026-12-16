import FourRows.Cyclotomic
import OML.ReciprocalGamma.FractionalParts

/-! Fractional-part identities for reciprocal arguments. -/

namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence.Exponential
open FourRows FourRows.CRT

noncomputable def centered (x : ℚ) (g : GammaGal) : ℚ := cycFrac g x - 1 / 2

noncomputable def reciprocalColumn (n : ℕ) : GammaGal → ℚ := centered (reciprocal n)

theorem reciprocalColumn_double {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    reciprocalColumn (2 * d) = reciprocalColumn d + centered (halfPoint d hd ho).x := by
  funext g
  obtain ⟨u, _, hu⟩ := exists_unit_mul_gammaGal (N := 2 * d) (by omega) g
  have h₂ : 3 ≤ 2 * d := by omega
  have hdiv : d ∣ 2 * d := dvd_mul_left _ _
  change cycFrac g (reciprocal (2 * d)) - 1 / 2 = (cycFrac g (reciprocal d) - 1 / 2) +
    (cycFrac g (halfPoint d hd ho).x - 1 / 2)
  rw [hu _ (reciprocal_den_dvd _ h₂), hu _ ((reciprocal_den_dvd _ hd).trans hdiv),
    hu _ ((halfPoint d hd ho).den_dvd.trans hdiv)]
  simpa only [row, reciprocal, mul_one_div] using doubled_row hd ho u.property

theorem small_relations :
    reciprocalColumn 6 = (2 : ℚ) • reciprocalColumn 3 ∧
      reciprocalColumn 12 = reciprocalColumn 3 + reciprocalColumn 4 ∧
        reciprocalColumn 30 = reciprocalColumn 3 + reciprocalColumn 5 := by
  have h (g : GammaGal) :=
    exists_unit_mul_gammaGal (N := 60) (by decide) g
  have hcol {n : ℕ} (hn : 3 ≤ n) (hdiv : n ∣ 60) (g : GammaGal) :
      reciprocalColumn n g = row n ((h g).choose.val) := by
    unfold reciprocalColumn centered
    rw [(h g).choose_spec.2 _ ((reciprocal_den_dvd n hn).trans hdiv)]
    simp only [row, reciprocal, mul_one_div]
  constructor
  · funext g
    simp only [Pi.smul_apply, smul_eq_mul, hcol (by decide : 3 ≤ 6) (by decide : 6 ∣ 60),
      hcol (by decide : 3 ≤ 3) (by decide : 3 ∣ 60)]
    exact (small_rows _ (h g).choose.property).1
  · constructor
    · funext g
      simp only [Pi.add_apply, hcol (by decide : 3 ≤ 12) (by decide : 12 ∣ 60),
        hcol (by decide : 3 ≤ 3) (by decide : 3 ∣ 60), hcol (by decide : 3 ≤ 4) (by decide : 4 ∣ 60)]
      exact (small_rows _ (h g).choose.property).2.1
    · funext g
      simp only [Pi.add_apply, hcol (by decide : 3 ≤ 30) (by decide : 30 ∣ 60),
        hcol (by decide : 3 ≤ 3) (by decide : 3 ∣ 60), hcol (by decide : 3 ≤ 5) (by decide : 5 ∣ 60)]
      exact (small_rows _ (h g).choose.property).2.2

end ReciprocalGamma
