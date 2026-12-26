import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! The modular polynomial-value construction for the sharp radical threshold. -/

open Polynomial UniqueFactorizationMonoid

namespace HaiWalsh

/-- Starting at a simple root modulo a prime, the integral Taylor expansion
gives a root in the same residue class modulo every positive power of that prime. -/
theorem lift_simple_root_to_prime_power (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : (p : ℤ) ∣ f.eval a) (ha' : ¬ (p : ℤ) ∣ f.derivative.eval a)
    (n : ℕ) : ∃ t : ℤ, (t : ZMod p) = (a : ZMod p) ∧ (p : ℤ) ^ (n + 1) ∣ f.eval t := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => exact ⟨a, rfl, by simpa using ha⟩
  | succ n ih =>
    obtain ⟨t, hta, k, hk⟩ := ih
    have hderiv : ((f.derivative.eval t : ℤ) : ZMod p) ≠ 0 := by
      let castToResidue := Int.castRingHom (ZMod p)
      change castToResidue (f.derivative.eval t) ≠ 0
      rw [← eval₂_at_apply castToResidue, show castToResidue t = castToResidue a from hta,
        eval₂_at_apply]
      exact fun he => ha' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
    obtain ⟨c, hc⟩ := ZMod.intCast_surjective (-(k : ZMod p) / ((f.derivative.eval t : ℤ) : ZMod p))
    have hsum : (p : ℤ) ∣ k + c * f.derivative.eval t := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast
      rw [hc, div_mul_cancel₀ _ hderiv, add_neg_cancel]
    obtain ⟨l, hl⟩ := hsum
    let P : ℤ := (p : ℤ) ^ (n + 1)
    have hpow : (P : ZMod p) = 0 := by simp [P, pow_succ]
    refine ⟨t + c * P, by push_cast; simp [hpow, hta], ?_⟩
    obtain ⟨r, hr⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add t (c * P)
    refine ⟨l + r * c ^ 2 * (p : ℤ) ^ n, ?_⟩
    rw [← hr, hk]
    have hstep : (p : ℤ) ^ (n + 1 + 1) = P * p := pow_succ _ _
    rw [hstep, show P = (p : ℤ) ^ n * p from pow_succ _ _]
    linear_combination ((p : ℤ) ^ n * p) * hl

/-- A nonzero integer multiple of a prime power has radical at most the prime
times the remaining factor. Written multiplicatively for use in both branches. -/
theorem radical_mul_prime_power_le {p w : ℕ} (hp : p.Prime) (hw : w ≠ 0)
    {n : ℕ} (hn : 0 < n) (hd : p ^ n ∣ w) :
    radical w * p ^ n ≤ p * w := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at hw
  have hdvd := radical_mul_dvd (a := p ^ n) (b := k)
  rw [radical_pow_of_prime (Nat.prime_iff.mp hp) hn.ne', normalize_eq] at hdvd
  have hrad := Nat.le_of_dvd (mul_pos hp.pos (Nat.radical_pos k)) hdvd
  calc
    _ ≤ (p * radical k) * p ^ n := Nat.mul_le_mul_right _ hrad
    _ ≤ (p * k) * p ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hk))
    _ = _ := by ring

private theorem exists_abs_eval_gt_one {f : ℤ[X]} (hf : 0 < f.natDegree) :
    ∃ a : ℤ, 1 < |f.eval a| := by
  have hd : (1 : ℤ[X]).degree < f.degree := by
    simpa using (natDegree_pos_iff_degree_pos.mp hf)
  have hfinite := finite_abs_eval_le_of_degree_lt hd
  by_contra! h
  have hset : {a : ℤ | |f.eval a| ≤ |(1 : ℤ[X]).eval a|} = Set.univ := by
    ext a
    simpa using h a
  exact Set.infinite_univ (hset ▸ hfinite)

/-- Schur's argument with a prescribed nonzero integer to avoid. -/
theorem exists_prime_dvd_eval_of_not_dvd {f : ℤ[X]} (hf : 0 < f.natDegree)
    {R : ℤ} (hR : R ≠ 0) : ∃ (p : ℕ) (u : ℤ), p.Prime ∧ (p : ℤ) ∣ f.eval u ∧ ¬ (p : ℤ) ∣ R := by
  obtain ⟨a, ha⟩ := exists_abs_eval_gt_one hf
  let F := f.eval a
  have hF : F ≠ 0 := by intro hz; simp [show f.eval a = 0 from hz] at ha
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  let A : ℤ[X] := C (F * R) * X + C a
  let g : ℤ[X] := 1 + C R * X * q.comp A
  have hA : A.natDegree = 1 := by
    have hAX : (C (F * R) * X : ℤ[X]).natDegree = 1 :=
      natDegree_C_mul_X _ (mul_ne_zero hF hR)
    rw [show A = C (F * R) * X + C a from rfl, natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, hAX]; decide), hAX]
  have hg : C F * g = f.comp A := by
    have he : f = (X - C a) * q + C F := by
      exact sub_eq_iff_eq_add.mp hq
    conv_rhs => rw [he]
    simp only [add_comp, mul_comp, sub_comp, X_comp, C_comp, map_mul, g, A]
    ring
  have hgDegree : 0 < g.natDegree := by
    have h := congrArg natDegree hg
    rw [natDegree_C_mul hF, natDegree_comp, hA, mul_one] at h
    exact h ▸ hf
  obtain ⟨b, hb⟩ := exists_abs_eval_gt_one hgDegree
  have hne : (g.eval b).natAbs ≠ 1 := by
    intro he
    rw [← Int.natCast_natAbs, he] at hb
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hne
  have hd : (p : ℤ) ∣ g.eval b := Int.natAbs_dvd_natAbs.mp (by simpa using hpdvd)
  refine ⟨p, A.eval b, hp, ?_, ?_⟩
  · have he := congrArg (fun P : ℤ[X] => P.eval b) hg
    rw [eval_mul, eval_C, eval_comp] at he
    rw [← he]
    exact hd.mul_left F
  · intro hbad
    have hmul := hbad.mul_right (b * q.eval (A.eval b))
    have hgval : g.eval b = 1 + R * (b * q.eval (A.eval b)) := by
      simp only [g, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_comp]
      ring
    have hOne := dvd_sub hd hmul
    rw [hgval, add_sub_cancel_right] at hOne
    have habs : p ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hOne
    exact hp.ne_one (Nat.dvd_one.mp habs)

/-- Clearing a rational Bézout identity gives a nonzero integer combination
of the polynomial and its derivative. -/
private theorem integral_bezout_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ (R : ℤ) (g h : ℤ[X]), R ≠ 0 ∧ g * f + h * f.derivative = C R := by
  let i := Int.castRingHom ℚ
  let F := f.map i
  obtain ⟨G, H, he⟩ := (separable_def' F).mp hf
  let g : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G
  let h : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) H
  obtain ⟨a, ha, hag⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) G
  obtain ⟨b, hb, hbh⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) H
  have ha₀ : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨a * b, C b * g, C a * h, mul_ne_zero ha₀ hb₀, ?_⟩
  apply map_injective i (Int.cast_injective (α := ℚ))
  change g.map i = a • G at hag
  change h.map i = b • H at hbh
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hag, hbh]
  rw [← derivative_map, i.map_mul]
  change C (b : ℚ) * (a • G) * F + C (a : ℚ) * (b • H) * F.derivative = C ((a : ℚ) * b)
  simp only [zsmul_eq_mul, ← C_eq_intCast, map_mul]
  calc
    _ = (C (a : ℚ) * C (b : ℚ)) * (G * F + H * F.derivative) := by ring
    _ = _ := by rw [he, mul_one]

/-- Every nonconstant squarefree polynomial over the integers has a simple
root over some prime field. -/
theorem exists_simple_root_mod_prime {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ (p : ℕ) (u : ℤ), p.Prime ∧ (p : ℤ) ∣ f.eval u ∧ ¬ (p : ℤ) ∣ f.derivative.eval u := by
  obtain ⟨R, g, h, hR, he⟩ := integral_bezout_of_separable hf
  obtain ⟨p, u, hp, hpu, hpR⟩ := exists_prime_dvd_eval_of_not_dvd hd hR
  refine ⟨p, u, hp, hpu, fun hpd => hpR ?_⟩
  have hid := congrArg (fun P : ℤ[X] => P.eval u) he
  rw [eval_add, eval_mul, eval_mul, eval_C] at hid
  exact hid ▸ dvd_add (hpu.mul_left _) (hpd.mul_left _)

/-- Lift a simple root to a parameter between a prime power and twice that
power, preserving the divisibility of the polynomial value. -/
theorem exists_parameter_in_prime_power_interval (f : ℤ[X]) {p : ℕ} (hp : p.Prime)
    {a : ℤ} (ha : (p : ℤ) ∣ f.eval a) (ha' : ¬ (p : ℤ) ∣ f.derivative.eval a)
    (n : ℕ) :
    ∃ t : ℤ, (p : ℤ) ^ (n + 1) ≤ t ∧ t < 2 * (p : ℤ) ^ (n + 1) ∧
      (p : ℤ) ^ (n + 1) ∣ f.eval t := by
  obtain ⟨r, _, hr⟩ := lift_simple_root_to_prime_power f hp ha ha' n
  let P : ℕ := p ^ (n + 1)
  have hP : (0 : ℤ) < P := by exact_mod_cast pow_pos hp.pos (n + 1)
  have hr' : (P : ℤ) ∣ f.eval r := by simpa [P] using hr
  let t : ℤ := r % P + P
  have htLower : (P : ℤ) ≤ t := le_add_of_nonneg_left (Int.emod_nonneg r hP.ne')
  have htUpper : t < 2 * (P : ℤ) := by
    dsimp [t]
    linarith only [Int.emod_lt_of_pos r hP]
  have ht : (t : ZMod P) = (r : ZMod P) := by
    apply (ZMod.intCast_eq_intCast_iff' ..).mpr
    simp [t]
  have hvalue : (P : ℤ) ∣ f.eval t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    let i := Int.castRingHom (ZMod P)
    change i (f.eval t) = 0
    rw [← eval₂_at_apply i, show i t = i r from ht, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hr'
  exact ⟨t, by simpa [P] using htLower, by simpa [P] using htUpper, by simpa [P] using hvalue⟩

open Filter Real

private theorem eventually_two_le_eval {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hpos : 0 < f.leadingCoeff) : ∃ L : ℤ, ∀ t ≥ L, 2 ≤ f.eval t := by
  let i := Int.castRingHom ℝ
  let F := f.map i
  have hD : 0 < F.degree := by
    rw [degree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    exact natDegree_pos_iff_degree_pos.mp hd
  have hC : 0 ≤ F.leadingCoeff := by
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ))]
    change (0 : ℝ) ≤ (f.leadingCoeff : ℝ)
    exact_mod_cast hpos.le
  have ht := (F.tendsto_atTop_of_leadingCoeff_nonneg hD hC).comp
    (tendsto_intCast_atTop_atTop (R := ℝ))
  have hEvent := (tendsto_atTop.mp ht) (2 : ℝ)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hEvent
  refine ⟨L, fun t htL => ?_⟩
  have h := hL t htL
  change (2 : ℝ) ≤ eval (i t) (f.map i) at h
  rw [eval_map, eval₂_at_apply] at h
  change (2 : ℝ) ≤ ((f.eval t : ℤ) : ℝ) at h
  exact_mod_cast h

/-- In the squarefree branch there are arbitrarily large integral parameters
with radical times parameter bounded by a fixed multiple of the value. -/
theorem squarefree_polynomial_radical_bound {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hpos : 0 < f.leadingCoeff) (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℤ) * t ≤ K * f.eval t := by
  obtain ⟨p, a, hp, ha, ha'⟩ := exists_simple_root_mod_prime hd hf
  obtain ⟨L₀, hL₀⟩ := eventually_two_le_eval hd hpos
  refine ⟨2 * p, by have := hp.pos; omega, fun L => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max L₀ (max 1 L))
    (show (1 : ℤ) < p by exact_mod_cast hp.one_lt)
  obtain ⟨t, htl, htu, htd⟩ := exists_parameter_in_prime_power_interval f hp ha ha' n
  have hl := (hn.le.trans (pow_le_pow_right₀ (by exact_mod_cast hp.pos : 1 ≤ (p : ℤ))
    (Nat.le_succ n))).trans htl
  have htl₁ := (le_max_right L₀ (max 1 L)).trans hl
  have htF := hL₀ t ((le_max_left L₀ (max 1 L)).trans hl)
  have hw : (f.eval t).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hDiv : p ^ (n + 1) ∣ (f.eval t).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr htd
  have hr := radical_mul_prime_power_le hp hw (Nat.succ_pos n) hDiv
  have hrZ : ((radical (f.eval t).natAbs : ℕ) : ℤ) * (p : ℤ) ^ (n + 1) ≤ p * f.eval t := by
    rw [← abs_of_nonneg (by omega : 0 ≤ f.eval t), ← Int.natCast_natAbs]
    exact_mod_cast hr
  refine ⟨t, htl₁, htF, ?_⟩
  let r : ℤ := (radical (f.eval t).natAbs : ℕ)
  calc
    r * t ≤ r * (2 * (p : ℤ) ^ (n + 1)) := mul_le_mul_of_nonneg_left htu.le (Int.natCast_nonneg _)
    _ = 2 * (r * (p : ℤ) ^ (n + 1)) := by ring
    _ ≤ 2 * (p * f.eval t) := mul_le_mul_of_nonneg_left hrZ (by norm_num)
    _ = ((2 * p : ℕ) : ℤ) * f.eval t := by push_cast; ring

/-- A polynomial divisible by the square of its parameter attains the
double-root bound on the sequence of powers of two. -/
theorem double_root_polynomial_radical_bound {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hpos : 0 < f.leadingCoeff) (hf : X ^ 2 ∣ f) :
    ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℤ) * t ^ 2 ≤ 2 * f.eval t := by
  obtain ⟨L₀, hL₀⟩ := eventually_two_le_eval hd hpos
  intro L
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max L₀ (max 1 L)) (by decide : (1 : ℤ) < 2)
  let t : ℤ := 2 ^ (n + 1)
  have hLt : max L₀ (max 1 L) ≤ t :=
    hn.le.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ n))
  have hvalue := hL₀ t ((le_max_left L₀ _).trans hLt)
  have hv : (f.eval t).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hdiv : t ^ 2 ∣ f.eval t := by simpa using eval_dvd (x := t) hf
  have hdiv' : 2 ^ ((n + 1) * 2) ∣ (f.eval t).natAbs := by
    simpa [t, pow_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
  have hr := radical_mul_prime_power_le Nat.prime_two hv (by omega : 0 < (n + 1) * 2) hdiv'
  rw [pow_mul] at hr
  refine ⟨t, (le_max_right L₀ _).trans hLt, hvalue, ?_⟩
  conv_rhs => rw [← abs_of_nonneg (by omega : 0 ≤ f.eval t), ← Int.natCast_natAbs]
  have htCast : t = ((2 ^ (n + 1) : ℕ) : ℤ) := by simp [t]
  rw [htCast]
  exact_mod_cast hr

/-- For sufficiently large positive integral parameters, a polynomial of
degree `d` grows at most as a constant times the parameter to the power `d`. -/
private theorem polynomial_power_upper_bound (f : ℤ[X]) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℤ, ∀ t ≥ N, 1 ≤ t →
      ((f.eval t : ℤ) : ℝ) ≤ C * (t : ℝ) ^ f.natDegree := by
  let i := Int.castRingHom ℝ
  let F := f.map i
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp F.isEquivalent_atTop_lead.isBigO
  have ht := (tendsto_intCast_atTop_atTop (R := ℝ)).eventually hC
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨max 1 (C * |F.leadingCoeff|), le_max_left .., N, fun t htN ht₁ => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast (show 0 ≤ t by omega)
  have he := hN t htN
  change ‖eval (i t) (f.map i)‖ ≤ C * ‖F.leadingCoeff * (t : ℝ) ^ F.natDegree‖ at he
  rw [eval_map, eval₂_at_apply, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
    norm_pow, Real.norm_eq_abs, abs_of_nonneg ht0,
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ))] at he
  change |((f.eval t : ℤ) : ℝ)| ≤ _ at he
  exact (le_abs_self _).trans (he.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

/-- A bound of the form `rad(f(t)) * t^k ≤ K * f(t)` on arbitrarily large
parameters yields the radical exponent `1 - k / degree`. -/
theorem radical_exponent_at_polynomial_threshold {f : ℤ[X]} (hd : 0 < f.natDegree)
    {k K : ℕ} (hK : 1 ≤ K)
    (hvalues : ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℤ) * t ^ k ≤ K * f.eval t) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℝ) ≤ B * ((f.eval t : ℤ) : ℝ) ^ (1 - (k : ℝ) / f.natDegree) := by
  obtain ⟨C, hC, N, hN⟩ := polynomial_power_upper_bound f
  let η : ℝ := (k : ℝ) / f.natDegree
  let B : ℝ := (K : ℝ) * C ^ η
  have hη : 0 ≤ η := by positivity
  have hCη : 1 ≤ C ^ η := one_le_rpow hC hη
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨B, one_le_mul_of_one_le_of_one_le hKR hCη, fun L => ?_⟩
  obtain ⟨t, htl, hwt, hrad⟩ := hvalues (max N L)
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans htl
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast (show 0 ≤ t by omega)
  have htN : N ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans htl)
  let w : ℝ := (f.eval t : ℤ)
  let r : ℝ := (radical (f.eval t).natAbs : ℕ)
  have hw : 0 < w := by dsimp [w]; exact_mod_cast (show 0 < f.eval t by omega)
  have hr : r * (t : ℝ) ^ k ≤ K * w := by
    dsimp [r, w]
    exact_mod_cast hrad
  have hW : w ^ η ≤ C ^ η * (t : ℝ) ^ k := by
    have hh := rpow_le_rpow hw.le (hN t htN ht₁) hη
    rw [mul_rpow (by linarith : 0 ≤ C) (pow_nonneg ht0 _),
      ← rpow_natCast_mul ht0, show (f.natDegree : ℝ) * η = k by
        dsimp [η]
        field_simp [show (f.natDegree : ℝ) ≠ 0 by exact_mod_cast hd.ne'],
      rpow_natCast] at hh
    exact hh
  refine ⟨t, (max_le (le_max_left _ _) ((le_max_right N L).trans (le_max_right _ _))).trans htl, hwt, ?_⟩
  change r ≤ B * w ^ (1 - η)
  rw [rpow_sub hw, rpow_one, ← mul_div_assoc]
  apply (le_div_iff₀ (rpow_pos_of_pos hw _)).mpr
  calc
    r * w ^ η ≤ r * (C ^ η * (t : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ = C ^ η * (r * (t : ℝ) ^ k) := by ring
    _ ≤ C ^ η * ((K : ℝ) * w) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = B * w := by dsimp [B]; ring

/-- Sharpness at exponent `1 - 1 / degree` for squarefree polynomials. -/
theorem squarefree_radical_exponent_at_threshold {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hpos : 0 < f.leadingCoeff) (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℝ) ≤ B * ((f.eval t : ℤ) : ℝ) ^ ((1 : ℝ) - 1 / f.natDegree) := by
  obtain ⟨K, hK, hfK⟩ := squarefree_polynomial_radical_bound hd hpos hf
  simpa using radical_exponent_at_polynomial_threshold hd (k := 1) hK
    (by simpa using hfK)

/-- Sharpness at exponent `1 - 2 / degree` when zero is a double root. -/
theorem double_root_radical_exponent_at_threshold {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hpos : 0 < f.leadingCoeff) (hf : X ^ 2 ∣ f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℤ, ∃ t ≥ max 1 L, 2 ≤ f.eval t ∧
      ((radical (f.eval t).natAbs : ℕ) : ℝ) ≤ B * ((f.eval t : ℤ) : ℝ) ^ ((1 : ℝ) - 2 / f.natDegree) := by
  simpa using radical_exponent_at_polynomial_threshold hd (k := 2)
    (K := 2) (by decide) (double_root_polynomial_radical_bound hd hpos hf)

end HaiWalsh
