module

public import OML.PolylogDepth.OrdinaryProducts
public import OML.PolylogDepth.OrdinaryRank
public import Mathlib.NumberTheory.ZetaValues

/-!
# Recovering lower weights from one weight

In Appendix (smallerbase), a gap of even weight can be filled using
ζ(2). For an odd gap of at least three, first multiply by the weight
three coordinate, which is a nonzero rational multiple of ζ(3).
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Finset IntermediateField
open scoped Topology

variable {e : Atom → ℂ} {n m r j : ℕ} {x : ℂ}

theorem zeta_two : (mzv [2] : ℂ) = (Real.pi : ℂ)^2 / 6 := by
  have ht := harmonic_limit (s := [2]) (by simp [Admissible])
  rw [harmonic_cons,harmonic_nil] at ht
  have hs := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).tendsto_sum_nat
  apply tendsto_nhds_unique ht
  simpa [Function.comp_def, prependSum] using
    (Complex.continuous_ofReal.tendsto _).comp hs

theorem zeta_two_mem : (mzv [2] : ℂ) ∈ L := by
  rw [zeta_two]
  exact L.div_mem piSquare_mem_L (by norm_num)

theorem zeta_two_ne_zero : (mzv [2] : ℂ) ≠ 0 := by
  rw [zeta_two]
  exact div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

theorem zeta_three_ne_zero : (mzv [3] : ℂ) ≠ 0 := by
  have ht := harmonic_limit (s := [3]) (by simp [Admissible])
  rw [harmonic_cons,harmonic_nil] at ht
  have h : (1 : ℝ) ≤ (mzv [3] : ℂ).re := by
    apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    change 1 ≤ (∑ i ∈ range N, (1 / (↑(i+1 : ℕ) : ℂ)^3) * 1).re
    have he : (∑ i ∈ range N, (1 / (↑(i+1 : ℕ) : ℂ)^3) * 1) =
        Complex.ofReal (∑ i ∈ range N, (1 / (↑(i+1 : ℕ) : ℝ)^3)) := by simp
    rw [he,Complex.ofReal_re]
    have h₀ : 0 ∈ range N := mem_range.mpr hN
    convert! single_le_sum (f := fun i : ℕ => (1 / (↑(i+1 : ℕ) : ℝ)^3 : ℝ))
      (fun _ _ => by positivity) h₀ using 1
    norm_num
  intro hz
  norm_num [hz] at h

/-- The unique primitive cyclic class of weight three. -/
def threeWord : Cyclic 3 1 := by
  let w : List ℕ := [3]
  refine ⟨(w : Cycle ℕ),w,rfl,rfl,?_,?_,?_⟩
  · simp [w]
  · simp [Allowed,w]
  · simp [Primitive,w]; omega

def three : Atom := .coordinate 3 1 threeWord

theorem eq_three {a : Atom} (ha : a.weight = 3) : a = three := by
  cases a with
  | piSquare => simp [Atom.weight] at ha
  | coordinate m h u =>
    change m = 3 at ha
    subst m
    have hb := u.bounds
    have he : h = 1 := by omega
    subst h
    apply congrArg (Atom.coordinate 3 1)
    apply Subtype.ext
    obtain ⟨u,w,rfl,hw,hs,_⟩ := u
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hw
    simp at hs
    subst b
    rfl

theorem Coordinates.zeta_three_multiple (hc : Coordinates e) :
    ∃ q : ℚ, q ≠ 0 ∧ (mzv [3] : ℂ) = q • e three := by
  have h : (mzv [3] : ℂ) ∈ ordinaryValues 3 :=
    ⟨[3],by simp [Admissible],by simp,rfl⟩
  have hs : homogeneous e 3 ≤ Submodule.span ℚ {e three} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    have he : l.length = 1 := by
      have := total_ge l
      have hn : l ≠ [] := by rintro rfl; simp [total] at hl
      have := List.length_pos_iff.mpr hn
      omega
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp he
    simp [total] at hl
    simp [eq_three hl]
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (hs (hc.ordinary _ h))
  refine ⟨q,?_,hq.symm⟩
  rintro rfl
  exact zeta_three_ne_zero (by simpa using hq.symm)

theorem Coordinates.three_ne_zero (hc : Coordinates e) : e three ≠ 0 := by
  obtain ⟨q,_,hq⟩ := hc.zeta_three_multiple
  intro h
  exact zeta_three_ne_zero (by simp [hq,h])

theorem Coordinates.in_span (hc : Coordinates e) {h : ℕ} (u : Cyclic n h) :
    e (.coordinate n h u) ∈ Submodule.span ℚ (ordinaryValues n) := by
  have := u.bounds
  exact ordinaryPolynomials_le_span (by omega) (hc.recovered u)

/-- Padding a product by an even weight preserves membership in the
field of weight n because ζ(2) is a nonzero element of the base. -/
theorem fill_even (hx : x ∈ Submodule.span ℚ (ordinaryValues m))
    (hle : m ≤ n) (hp : m % 2 = n % 2) :
    x ∈ adjoin (base r j) (ordinaryValues n) := by
  let B := base r j
  let D := adjoin B (ordinaryValues n)
  have h2 : (mzv [2] : ℂ) ∈ D :=
    base_mem ((show F r ≤ B from le_sup_left) (L_le_F _ zeta_two_mem))
  have hs : (mzv [2] : ℂ) ∈ Submodule.span ℚ (ordinaryValues 2) :=
    Submodule.subset_span ⟨[2], by simp [Admissible], by simp, rfl⟩
  have aux (k : ℕ) : x * (mzv [2] : ℂ)^k ∈ Submodule.span ℚ (ordinaryValues (m+2*k)) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ,← mul_assoc, Nat.mul_succ, ← add_assoc]
      exact span_ordinary_mul ih hs
  let k := (n-m)/2
  have hk : m+2*k=n := by unfold k; omega
  have hy := aux k
  rw [hk] at hy
  have hm : x * (mzv [2] : ℂ)^k ∈ D :=
    (Submodule.span_le (p := (D.toSubalgebra.restrictScalars ℚ).toSubmodule) |>.mpr
      (subset_adjoin B _)) hy
  have hz := D.div_mem hm (pow_mem h2 k)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ zeta_two_ne_zero)] at hz

end PolylogDepth.Ordinary
