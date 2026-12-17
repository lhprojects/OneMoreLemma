module

public import OML.PolylogDepth.SpecializationChoices
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Tactic.FieldSimp

/-!
# Rescaling tuples of rational functions

This is the local calculation for the specialization rule in
[CMRR, equation (40), p. 23](https://arxiv.org/pdf/2411.15071v2#page=23).
The residue is defined by a quotient whose denominator is a unit at the
point. This prevents evaluating a rational function at a pole.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Polynomial Finset
variable {K : Type*} [Field K] {n : ℕ}

/-- A regular rational function and its value at a specified point. -/
def Residue (f : RatFunc K) (a b : K) : Prop :=
  ∃ p q : K[X], q.eval a ≠ 0 ∧
    f * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p ∧
    b * q.eval a = p.eval a

theorem Residue.of_polynomial (p : K[X]) (a : K) :
    Residue (algebraMap K[X] (RatFunc K) p) a (p.eval a) :=
  ⟨p, 1, by simp⟩

theorem Residue.zero (a : K) : Residue 0 a (0 : K) :=
  ⟨0, 1, by simp⟩

theorem Residue.unique {f : RatFunc K} {a b c : K}
    (hb : Residue f a b) (hc : Residue f a c) : b = c := by
  obtain ⟨p, q, hq, hp, hb⟩ := hb
  obtain ⟨r, s, hs, hr, hc⟩ := hc
  have he : p*s = r*q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← hp, ← hr, mul_right_comm]
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  rw [← mul_assoc, hb, ← eval_mul, he, eval_mul, ← hc]
  ring

theorem Residue.add {f g : RatFunc K} {a b c : K}
    (hf : Residue f a b) (hg : Residue g a c) : Residue (f+g) a (b+c) := by
  obtain ⟨p, q, hq, hp, hb⟩ := hf
  obtain ⟨r, s, hs, hr, hc⟩ := hg
  refine ⟨p*s + r*q, q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← hp, ← hr]
    ring
  · rw [eval_mul, eval_add, eval_mul, eval_mul, ← hb, ← hc]
    ring

theorem Residue.mul {f g : RatFunc K} {a b c : K}
    (hf : Residue f a b) (hg : Residue g a c) : Residue (f*g) a (b*c) := by
  obtain ⟨p, q, hq, hp, hb⟩ := hf
  obtain ⟨r, s, hs, hr, hc⟩ := hg
  refine ⟨p*r, q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_mul, map_mul, ← hp, ← hr]
    ring
  · rw [eval_mul, eval_mul, ← hb, ← hc]
    ring

theorem Residue.constant (x a : K) : Residue (RatFunc.C x) a x := by
  simpa only [RatFunc.algebraMap_C, eval_C] using Residue.of_polynomial (C x) a

theorem Residue.eval₂ {ι : Type*} {f : ι → RatFunc K} {r : ι → K} {a : K}
    (h : ∀ i, Residue (f i) a (r i)) (P : MvPolynomial ι K) :
    Residue (MvPolynomial.eval₂ RatFunc.C f P) a (MvPolynomial.eval r P) := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    exact .constant _ _
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
    exact hp.mul (h i)

/-- The configuration at one witnesses that the rational functions
satisfy the specified Zariski-open condition over K(t). -/
theorem generic_family {ι : Type*} {f : ι → RatFunc K} {r : ι → K}
    (h : ∀ i, Residue (f i) 1 (r i)) (P : MvPolynomial ι K)
    (hP : MvPolynomial.eval r P ≠ 0) : MvPolynomial.eval₂ RatFunc.C f P ≠ 0 := by
  intro he
  exact hP (Residue.eval₂ h P |>.unique (by rw [he]; exact Residue.zero _))

theorem Residue.mul_X_pow {f : RatFunc K} {a b : K} (h : Residue f a b) (m : ℕ) :
    Residue (RatFunc.X^m * f) a (a^m*b) := by
  obtain ⟨p, q, hq, hf, he⟩ := h
  refine ⟨X^m*p, q, hq, ?_, ?_⟩
  · rw [mul_assoc, hf, map_mul, map_pow, RatFunc.algebraMap_X]
  · rw [mul_assoc, he, eval_mul, eval_pow, eval_X]

/-- Increasing the exponent strictly makes the residue zero. -/
theorem Residue.higher {f : RatFunc K} {b : K} {d e : ℤ}
    (h : Residue (RatFunc.X^d * f) 0 b) (he : d < e) :
    Residue (RatFunc.X^e * f) 0 0 := by
  let m := (e-d).toNat
  have hm : 0 < m := by unfold m; omega
  have hz : e = (m : ℤ) + d := by unfold m; omega
  rw [hz, zpow_add₀ RatFunc.X_ne_zero, zpow_natCast, mul_assoc]
  simpa only [zero_pow hm.ne', zero_mul] using h.mul_X_pow m

private theorem factor_X {p : K[X]} (hp : p ≠ 0) :
    ∃ r : K[X], p = X^p.natTrailingDegree * r ∧ r.eval 0 ≠ 0 := by
  obtain ⟨r, hr⟩ : X^p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  refine ⟨r, hr, ?_⟩
  have he : p.coeff p.natTrailingDegree = r.coeff 0 := by
    calc
      _ = (X^p.natTrailingDegree * r).coeff p.natTrailingDegree :=
        congrArg (fun q : K[X] => q.coeff p.natTrailingDegree) hr
      _ = _ := by simpa using coeff_X_pow_mul r p.natTrailingDegree 0
  rwa [← coeff_zero_eq_eval_zero, ← he, coeff_natTrailingDegree_ne_zero]

/-- The compensating exponent is minus the order at zero. -/
def shift (f : RatFunc K) : ℤ := f.denom.natTrailingDegree - (f.num.natTrailingDegree : ℤ)

theorem leading_residue (f : RatFunc K) (hf : f ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ Residue (RatFunc.X ^ shift f * f) 0 b := by
  obtain ⟨p, hp, h0p⟩ := factor_X (RatFunc.num_ne_zero hf)
  obtain ⟨q, hq, h0q⟩ := factor_X f.denom_ne_zero
  have hd : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr f.denom_ne_zero
  have he := (div_eq_iff hd).mp f.num_div_denom
  rw [show algebraMap K[X] (RatFunc K) f.num =
      RatFunc.X ^ f.num.natTrailingDegree * algebraMap K[X] (RatFunc K) p by
        simpa only [map_mul, map_pow, RatFunc.algebraMap_X] using
          congrArg (algebraMap K[X] (RatFunc K)) hp,
    show algebraMap K[X] (RatFunc K) f.denom =
      RatFunc.X ^ f.denom.natTrailingDegree * algebraMap K[X] (RatFunc K) q by
        simpa only [map_mul, map_pow, RatFunc.algebraMap_X] using
          congrArg (algebraMap K[X] (RatFunc K)) hq] at he
  refine ⟨p.eval 0 / q.eval 0, div_ne_zero h0p h0q, p, q, h0q, ?_, div_mul_cancel₀ _ h0q⟩
  rw [shift, zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero _ RatFunc.X_ne_zero)).mpr
  rw [mul_comm (algebraMap _ _ p), he]
  ring

/-- A tuple has a zero entry and no pole after multiplication by one
common power of t. At least one of its original nonzero entries survives. -/
theorem normalize {ι : Type*} [Fintype ι] (f : ι → RatFunc K)
    (hz : ∃ i, f i = 0) (hn : ∃ i, f i ≠ 0) :
    ∃ (d : ℤ) (r : ι → K), (∀ i, Residue (RatFunc.X^d * f i) 0 (r i)) ∧
      (∀ i, f i = 0 → r i = 0) ∧ ∃ i j, r i ≠ r j := by
  classical
  let s := univ.filter (fun i => f i ≠ 0)
  obtain ⟨j, hj⟩ := hn
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun i => shift (f i))
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let d := shift (f k)
  have he (i : ι) : ∃ b : K, Residue (RatFunc.X^d * f i) 0 b := by
    by_cases hi : f i = 0
    · exact ⟨0, by rw [hi, mul_zero]; exact .zero _⟩
    obtain ⟨a, _, ha⟩ := leading_residue (f i) hi
    rcases (hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)).eq_or_lt with h | h
    · exact ⟨a, by rwa [show d = shift (f i) from h.symm]⟩
    · exact ⟨0, ha.higher h⟩
  choose r hr using he
  have hzero (i : ι) (hi : f i = 0) : r i = 0 :=
    (hr i).unique (by rw [hi, mul_zero]; exact .zero _)
  obtain ⟨i, hi⟩ := hz
  obtain ⟨a, ha, h⟩ := leading_residue (f k) (mem_filter.mp hk).2
  exact ⟨d, r, hr, hzero, k, i, by rw [hzero i hi, (hr k).unique h]; exact ha⟩

end PolylogDepth.Specialization
