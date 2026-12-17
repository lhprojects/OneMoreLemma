module

public import OML.PolylogDepth.Radial
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The harmonic estimate for signed nested sums

The inner sum at outer index N+1 uses the cutoff N. Increasing the
cutoff by one gives precisely the layer whose largest index is N+1.
Bounding the inner sum by a power of the harmonic sum gives the
logarithmic estimate in the proof of (realcoords).
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Finset Radial
open scoped Topology

variable {d : ℕ}

theorem partial_nil (s : Fin 0 → ℕ) (z : Fin 0 → ℂ) (N : ℕ) :
    partialSum s z N = 1 := by
  let m : Chain 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  have he : cutoff 0 N = {m} := by
    ext x
    simp only [mem_cutoff,mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
  simp [partialSum,he,term]

theorem partial_increment (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ) (N : ℕ) :
    partialSum s z (N+1) - partialSum s z N =
      z 0^(N+1) / (↑(N+1 : ℕ) : ℂ)^(s 0) * partialSum (Fin.tail s) (Fin.tail z) N := by
  classical
  have h : cutoff (d+1) N ⊆ cutoff (d+1) (N+1) := by
    intro m hm
    exact mem_cutoff_first.mpr ((mem_cutoff_first.mp hm).trans (Nat.le_succ _))
  let S := cutoff (d+1) (N+1) \ cutoff (d+1) N
  have top (m : Chain (d+1)) : m ∈ S ↔ index m 0 = N+1 := by
    unfold S
    rw [Finset.mem_sdiff,mem_cutoff_first,mem_cutoff_first]
    omega
  unfold partialSum
  rw [← sum_sdiff_eq_sub h,mul_sum]
  refine sum_bij (fun m _ => tail m) ?_ ?_ ?_ ?_
  · intro m hm
    refine mem_cutoff.mpr fun i => ?_
    have ht := m.2 (Fin.succ_pos i)
    have := (top m).mp hm
    change m.val i.succ + 1 ≤ N
    unfold index at this
    omega
  · intro m hm p hp he
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact Nat.succ.inj (((top m).mp hm).trans ((top p).mp hp).symm)
    | succ i => exact congrArg (fun x : Chain d => x.val i) he
  · intro m hm
    have hh : height m ≤ N := by
      unfold height
      split
      · exact mem_cutoff.mp hm _
      · exact Nat.zero_le _
    refine ⟨prepend (N-height m) m,(top _).mpr ?_,tail_prepend ..⟩
    change height (prepend (N-height m) m) = _
    rw [height_prepend,Nat.add_sub_of_le hh]
  · intro m hm
    unfold term
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => (index m i : ℂ)^s i),
      (top m).mp hm, div_mul_div_comm]
    rfl

theorem partial_range (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ) (N : ℕ) :
    partialSum s z N = ∑ i ∈ range N, z 0^(i+1) / (↑(i+1 : ℕ) : ℂ)^(s 0) *
      partialSum (Fin.tail s) (Fin.tail z) i := by
  simp_rw [← partial_increment]
  rw [sum_range_sub]
  have he : cutoff (d+1) 0 = ∅ := by
    ext m
    simp [index]
  simp [partialSum,he]

/-- Real harmonic sums with the same indexing as the inner cutoff. -/
def harm (N : ℕ) : ℝ := ∑ i ∈ range N, (↑(i+1 : ℕ) : ℝ)⁻¹

theorem harm_nonneg (N : ℕ) : 0 ≤ harm N := sum_nonneg fun _ _ => by positivity

theorem harm_mono : Monotone harm :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

theorem harm_log (N : ℕ) : harm N ≤ 1 + Real.log N := by
  simpa [harm,_root_.harmonic] using harmonic_le_one_add_log N

theorem norm_factor_le {i : ℕ} {a : ℕ} {z : ℂ} (ha : 0 < a) (hz : ‖z‖ ≤ 1) :
    ‖z^(i+1) / (↑(i+1 : ℕ) : ℂ)^a‖ ≤ (↑(i+1 : ℕ) : ℝ)⁻¹ := by
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast,← one_div]
  refine div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) hz)
    (by positivity) ?_
  simpa only [pow_one] using pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ ↑(i+1 : ℕ)) ha

theorem partial_bound {s : Fin d → ℕ} {z : Fin d → ℂ}
    (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) (N : ℕ) :
    ‖partialSum s z N‖ ≤ harm N ^ d := by
  induction d generalizing N with
  | zero => simp [partial_nil]
  | succ d ih =>
    rw [partial_range,pow_succ',show harm N * _ = _ from
      (sum_mul (range N) (fun i => (↑(i+1 : ℕ) : ℝ)⁻¹) (harm N ^ d))]
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    refine mul_le_mul (norm_factor_le (hs _) (hz _)) ?_ (norm_nonneg _) (by positivity)
    exact (ih (s := Fin.tail s) (z := Fin.tail z) (fun j => hs j.succ)
      (fun j => hz j.succ) i).trans (pow_le_pow_left₀ (harm_nonneg _)
        (harm_mono (mem_range.mp hi).le) _)

theorem increment_bound {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) (N : ℕ) :
    ‖partialSum s z (N+1) - partialSum s z N‖ ≤ harm N ^ d / ↑(N+1 : ℕ) := by
  rw [partial_increment,norm_mul,div_eq_inv_mul (harm N ^ d)]
  exact mul_le_mul (norm_factor_le (hs _) (hz _))
    (partial_bound (s := Fin.tail s) (z := Fin.tail z) (fun j => hs j.succ)
      (fun j => hz j.succ) N) (norm_nonneg _) (by positivity)

theorem cast_succ_top : Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem harm_log_eventually (d : ℕ) :
    ∀ᶠ n in atTop, harm n ^ d ≤ 2^d * Real.log (↑(n+1 : ℕ)) ^ d := by
  filter_upwards [(Real.tendsto_log_atTop.comp cast_succ_top).eventually (eventually_ge_atTop 1)]
    with n hn
  change 1 ≤ Real.log (↑(n+1 : ℕ)) at hn
  rw [← mul_pow]
  exact pow_le_pow_left₀ (harm_nonneg _)
    ((harm_mono (Nat.le_succ n)).trans ((harm_log _).trans (by linarith))) _

theorem harm_div_tendsto_zero (d : ℕ) :
    Tendsto (fun n => harm n ^ d / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have ht := ((Real.isLittleO_pow_log_id_atTop (n := d)).tendsto_div_nhds_zero.comp
    cast_succ_top).const_mul ((2 : ℝ)^d)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact .of_forall fun n => div_nonneg (pow_nonneg (harm_nonneg n) _) (by positivity)
  · filter_upwards [harm_log_eventually d] with n hn
    simp only [Function.comp_apply,id] at *
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (by positivity)

theorem harm_div_summable (d : ℕ) :
    Summable fun n => harm n ^ d / (↑(n+1 : ℕ) : ℝ)^2 := by
  have hs : Summable fun n : ℕ => (↑(n+1 : ℕ) : ℝ)^(-(3/2 : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^(-(3/2 : ℝ))) 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
  apply (hs.mul_left ((2 : ℝ)^d)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have hl := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [harm_log_eventually d,cast_succ_top.eventually hl] with n hn hlog
  let x : ℝ := ↑(n+1 : ℕ)
  have hx : 0 < x := by unfold x; positivity
  have h₀ : Real.log x ^ d ≤ x ^ (1/2 : ℝ) := by
    change ‖Real.log x ^ (d : ℝ)‖ ≤ 1 * ‖x ^ (1/2 : ℝ)‖ at hlog
    rw [Real.rpow_natCast,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hlog
    exact (le_abs_self _).trans hlog
  change ‖harm n ^ d / x^2‖ ≤ 2^d * x^(-(3/2 : ℝ))
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (harm_nonneg n) _) (by positivity)),
    show -(3/2 : ℝ) = 1/2-(↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_sub hx, Real.rpow_natCast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hn.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))) (by positivity)

end PolylogDepth.Ordinary
