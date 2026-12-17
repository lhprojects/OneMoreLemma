module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Rat.Encodable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The prime set and the Chinese remainder construction of Section 4

For any finite set of distinct primes and prescribed residues, construct
a rational number in a given interval with unit denominator at these primes.
The proof uses the common denominator congruent to one from `dense`.
-/

@[expose] public section

namespace PolylogDepth.Dense

/-- The set in formula `lambda`. -/
def Lambda : Set ℕ := {p | 2 < p ∧ p.Prime ∧ p % 3 = 2}

instance primeFact (p : Lambda) : Fact p.val.Prime := ⟨p.property.2.1⟩

private theorem factor_two_mod_three (n : ℕ) (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n.Prime
    · exact ⟨n, hn, h, dvd_refl _⟩
    obtain ⟨a, ⟨b, rfl⟩, ha, hal⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hn
    have hbl : b < a * b := lt_mul_of_one_lt_left (by
      by_contra! h0
      have hb : b = 0 := by omega
      simp [hb] at hal) ha
    have hab : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hc
      have ha' : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hb' : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> simp [ha', hb'] at h
    rcases hab with ha' | hb'
    · obtain ⟨p, hp, hr, hd⟩ := ih a hal ha'
      exact ⟨p, hp, hr, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p, hp, hr, hd⟩ := ih b hbl hb'
      exact ⟨p, hp, hr, dvd_mul_of_dvd_right hd _⟩

/-- The number 6P − 1 has a prime factor in Λ not in the proposed list.
Taking P to be a factorial excludes the entire initial segment. -/
theorem lambda_above (b : ℕ) : ∃ p ∈ Lambda, b < p := by
  let n := max b 2
  have hpos : 0 < n.factorial := Nat.factorial_pos _
  obtain ⟨p, hp, hmod, hd⟩ := factor_two_mod_three (6 * n.factorial - 1) (by omega)
  have hn : n < p := by
    by_contra! hl
    have hpd : p ∣ 6 * n.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hl) _
    apply hp.not_dvd_one
    simpa only [Nat.sub_sub_self (show 1 ≤ 6 * n.factorial by omega)] using Nat.dvd_sub hpd hd
  exact ⟨p, ⟨(le_max_right b 2).trans_lt hn, hp, hmod⟩, (le_max_left b 2).trans_lt hn⟩

theorem lambda_infinite : Lambda.Infinite := Set.infinite_iff_exists_gt.mpr lambda_above

/-- Choose distinct primes in Λ beyond any finite bound. -/
theorem choose_primes (ι : Type) [Countable ι] (b : ℕ) :
    ∃ p : ι → Lambda, Function.Injective p ∧ ∀ i, b < (p i).val := by
  let s := {p ∈ Lambda | b < p}
  have hs : s.Infinite := by
    refine Set.infinite_iff_exists_gt.mpr fun k => ?_
    obtain ⟨p, hp, h⟩ := lambda_above (max k b)
    exact ⟨p, ⟨hp, (le_max_right k b).trans_lt h⟩, (le_max_left k b).trans_lt h⟩
  let f := hs.natEmbedding s
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i => ⟨(f (g i)).val, (f (g i)).property.1⟩, ?_, fun i => (f (g i)).property.2⟩
  intro i j he
  exact hg (f.injective (Subtype.ext (congrArg (fun z : Lambda => z.val) he)))

/-- For D = NP + 1 and m = a + kP the admissible points have spacing P/D.
The floor bound leaves room even if a is close to P. -/
private theorem choose_grid {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    {a P : ℕ} (ha : a < P) :
    ∃ N k : ℕ, x < ((a + k * P : ℕ) : ℝ) / ↑(N * P + 1 : ℕ) ∧
      ((a + k * P : ℕ) : ℝ) / ↑(N * P + 1 : ℕ) < y := by
  have hP : 0 < (P : ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hgap := sub_pos.mpr hxy
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (y - x))
  let D : ℝ := N * (P : ℝ) + 1
  have hD : 0 < D := by unfold D; positivity
  have hwidth : 2 * P < D * (y - x) := by
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hgap).mp hN) hP
    unfold D
    nlinarith
  let t := ⌊x * D / P⌋₊
  have hl : x * D < ((t : ℝ) + 1) * P :=
    (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
  have hu : (t : ℝ) * P ≤ x * D :=
    (le_div_iff₀ hP).mp (Nat.floor_le (by positivity))
  have ha' : (a : ℝ) < P := by exact_mod_cast ha
  refine ⟨N, t + 1, ?_⟩
  push_cast
  change x < _ / D ∧ _ / D < y
  rw [lt_div_iff₀ hD, div_lt_iff₀ hD]
  constructor
  · exact hl.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · nlinarith

/-- Simultaneous residue conditions for the next pole. -/
theorem crt_in_interval {ι : Type} [Fintype ι] (p : ι → Lambda)
    (hp : Function.Injective p) (r : ∀ i, ZMod (p i).val)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ q : ℚ, x < q ∧ (q : ℝ) < y ∧
      ∀ i, (q.den : ZMod (p i).val) ≠ 0 ∧ (q : ZMod (p i).val) = r i := by
  let s := fun i => (p i).val
  let a := fun i => (r i).val
  have hne : ∀ i ∈ Finset.univ, s i ≠ 0 := fun i _ => (p i).property.2.1.ne_zero
  have hcop : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → (s i).Coprime (s j) :=
    fun i _ j _ hij => (Nat.coprime_primes (p i).property.2.1 (p j).property.2.1).mpr
      (fun he => hij (hp (Subtype.ext he)))
  let P := ∏ i, s i
  let A := Nat.chineseRemainderOfFinset a s Finset.univ hne hcop
  have ha : A.val < P := Nat.chineseRemainderOfFinset_lt_prod a s hne hcop
  obtain ⟨N, k, hl, hu⟩ := choose_grid hx hxy ha
  let D := N * P + 1
  let m := A.val + k * P
  refine ⟨Rat.divInt m D, ?_, ?_, ?_⟩
  · simpa only [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Int.cast_natCast, Rat.cast_natCast] using hl
  · simpa only [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Int.cast_natCast, Rat.cast_natCast] using hu
  intro i
  have hP : (P : ZMod (p i).val) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (Finset.dvd_prod_of_mem s (Finset.mem_univ i))
  have hD : ((D : ℤ) : ZMod (p i).val) = 1 := by simp [D, hP]
  have hm : ((m : ℤ) : ZMod (p i).val) = r i := by
    have hA : (A.val : ZMod (p i).val) = (a i : ZMod (p i).val) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (A.property i (Finset.mem_univ _))
    simp [m, hP, hA, a]
  constructor
  · intro h
    have hd := (ZMod.natCast_eq_zero_iff ..).mp h
    have hd' := (Int.ofNat_dvd.mpr hd).trans (Rat.den_dvd m D)
    exact one_ne_zero (hD.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd'))
  · rw [Rat.cast_divInt_of_ne_zero _ (by rw [hD]; exact one_ne_zero), hm, hD, div_one]

end PolylogDepth.Dense
