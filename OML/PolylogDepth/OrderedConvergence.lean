module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OML.PolylogDepth.RadialSeries
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ordered convergence when the first argument differs from one

Fix the inner chain and sum over the first gap. The geometric sum
with harmonic denominators is bounded by a constant divided by the
height plus one. This increases the first remaining index by one
in the majorant. Only prefix products need to have norm at most one.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Finset Topology
variable {d : ℕ}

def row (z : ℂ) (r N : ℕ) : ℂ :=
  ∑ h ∈ range N, z^(h+1) / (↑(r+h+1) : ℂ)

theorem row_succ (z : ℂ) (r N : ℕ) :
    row z r (N+1) = z / (↑(r+1) : ℂ) + z * row z (r+1) N := by
  rw [row, sum_range_succ', row, mul_sum, add_comm]
  simp only [Nat.add_zero, Nat.zero_add, pow_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show r+(i+1)+1 = r+1+i+1 by omega, pow_succ' z (i+1), mul_div_assoc]

/-- Centering the partial sum lets the induction telescope the decrease
of the harmonic denominator. -/
theorem row_center {z : ℂ} (hz : ‖z‖ ≤ 1) (r N : ℕ) :
    ‖(1-z) * row z r N - z / (↑(r+1) : ℂ)‖ ≤ 1 / (↑(r+1) : ℝ) := by
  induction N generalizing r with
  | zero =>
    simp only [row,range_zero,sum_empty,mul_zero,zero_sub,norm_neg,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hz (by positivity)
  | succ N ih =>
    let a : ℝ := 1 / (↑(r+1) : ℝ)
    let b : ℝ := 1 / (↑(r+1+1) : ℝ)
    have h : b ≤ a := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ _)
    let u := (1-z) * row z (r+1) N - z / (↑(r+1+1) : ℂ)
    have hu : ‖u‖ ≤ b := ih _
    rw [row_succ, show (1-z) * (z / (↑(r+1) : ℂ) + z * row z (r+1) N) - z / (↑(r+1) : ℂ)
        = z * (u - z * ↑(a-b)) by
          simp only [u,a,b,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
            Complex.ofReal_natCast]; ring, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h)]
    apply (add_le_add hu (mul_le_of_le_one_left (sub_nonneg.mpr h) hz)).trans
    change b + (a-b) ≤ a
    linarith

theorem row_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (r N : ℕ) :
    ‖row z r N‖ ≤ (2 / ‖1-z‖) * (1 / (↑(r+1) : ℝ)) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm, ← norm_mul]
  have h := norm_le_norm_sub_add ((1-z) * row z r N) (z / (↑(r+1) : ℂ))
  apply h.trans
  rw [norm_div,Complex.norm_natCast,two_mul]
  exact add_le_add (row_center hz r N) (div_le_div_of_nonneg_right hz (by positivity))

theorem row_limit {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (r : ℕ) :
    ∃ a, Tendsto (row z r) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => (2 / ‖1-z‖) * (1 / (↑(r+n+1) : ℝ))) atTop (𝓝 0) := by
    simp only [← mul_div_assoc, mul_one]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show n ≤ r+n+1 by omega) tendsto_id))
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : row z r (N+m) = row z r N + z^N * row z (r+N) m := by
    rw [row, sum_range_add, row, row, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← Nat.add_assoc r, Nat.add_assoc N i, pow_add, mul_div_assoc]
  rw [dist_eq_norm, he, add_sub_cancel_left, norm_mul,norm_pow]
  exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hz)).trans (row_bound hz hne _ _)) hN

theorem majorant {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {q : Fin d → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) :
    Summable (fun m => 1 / (↑(height m+1) : ℝ) * ‖coeff s q m‖) := by
  cases d with
  | zero =>
    classical
    exact (hasSum_fintype _).summable
  | succ d =>
    let t : Fin (d+1) → ℕ := Fin.cons (s 0 + 1) (Fin.tail s)
    have ht (i) : 0 < t i := by
      cases i using Fin.cases with
      | zero => simp [t]
      | succ i => exact hs i.succ
    have hu : radial (1 : Fin (d+1) → ℂ) := fun i => by simp [prefixProduct]
    refine (summable_radial ht (by simpa [t] using (show 1 ≤ s 0 from hs 0)) hu).norm.of_nonneg_of_le
      (fun m => by positivity) fun m => ?_
    have hp : (∏ i, ‖q i‖ ^ gap m i) ≤ 1 :=
      prod_le_one₀ (fun _ _ => by positivity) (fun i _ => pow_le_one₀ (norm_nonneg _) (hq i))
    rw [term_norm,coeff,norm_div,norm_prod,norm_prod]
    simp only [norm_pow,Complex.norm_natCast,prefixProduct,Pi.one_apply,
      prod_const_one,norm_one,one_pow,height_succ]
    rw [div_mul_div_comm,one_mul]
    refine div_le_div₀ (by norm_num) hp (by unfold index; positivity) ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => (index m i : ℝ) ^ s i)]
    simp only [t,Fin.cons_zero,Fin.cons_succ,Fin.tail,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)

/-- The regrouping is finite for every outer cutoff. -/
theorem by_rows (s : Fin d → ℕ) (q : Fin d → ℂ) (z : ℂ) (N : ℕ) :
    (∑ m ∈ cutoff (d+1) N, coeff (Fin.cons 1 s) (Fin.cons z q) m) =
      ∑' m, row z (height m) (N-height m) * coeff s q m := by
  classical
  have hc (m : Chain d) : m ∈ cutoff d N ↔ height m ≤ N := by
    cases d with
    | zero => simp
    | succ d => exact mem_cutoff_first
  rw [tsum_eq_sum (s := cutoff d N) (fun m hm => by
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge (mt (hc m).mpr hm))]
    simp [row])]
  symm
  simp only [row,sum_mul]
  rw [sum_sigma']
  refine sum_bij (fun p _ => prepend p.2 p.1) ?_ ?_ ?_ ?_
  · rintro ⟨m,h⟩ hm
    simp only [mem_sigma,mem_range] at hm
    rw [mem_cutoff_first,← height_succ,height_prepend]
    change height m + h + 1 ≤ N
    omega
  · rintro ⟨m,h⟩ _ ⟨k,j⟩ _ he
    have e : (h,m) = (j,k) := (splitGap d).injective he
    cases e
    rfl
  · intro m hm
    obtain ⟨⟨h,m⟩,rfl⟩ := (splitGap d).surjective m
    change prepend h m ∈ cutoff (d+1) N at hm
    rw [mem_cutoff_first, ← height_succ,height_prepend] at hm
    refine ⟨⟨m,h⟩,?_,rfl⟩
    simp only [mem_sigma,mem_range,hc]
    omega
  · rintro ⟨m,h⟩ _
    rw [coeff_prepend,pow_one]

/-- The outer cutoff converges even when the first index is one. -/
theorem converges_first {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    (hs : ∀ i, 0 < s i) (hz : radial z) (hne : z 0 ≠ 1) : Converges s z := by
  by_cases h : 2 ≤ s 0
  · exact (li_of_summable (summable_radial hs h hz)).1
  have he : s 0 = 1 := by have := hs 0; omega
  have hp : prefixProduct z 0 = z 0 := by
    rw [prefixProduct, show Iic (0 : Fin (d+1)) = {0} from Iic_bot, prod_singleton]
  have h0 : ‖z 0‖ ≤ 1 := hp ▸ hz 0
  let t : Fin d → ℕ := Fin.tail s
  let q : Fin d → ℂ := Fin.tail (prefixProduct z)
  have heq : partialSum s z = fun N =>
      ∑' m, row (z 0) (height m) (N-height m) * coeff t q m := by
    funext N
    rw [← by_rows,show Fin.cons 1 t = s by simpa only [he] using Fin.cons_self_tail s,
      show Fin.cons (z 0) q = prefixProduct z from hp ▸ Fin.cons_self_tail (prefixProduct z)]
    simp only [coeff_eq_term,partialSum]
  choose a ha using row_limit h0 hne
  refine ⟨∑' m, a (height m) * coeff t q m, ?_⟩
  rw [heq]
  have hsum := majorant (s := t) (q := q) (fun i => hs i.succ) (fun i => hz i.succ)
  refine tendsto_tsum_of_dominated_convergence (hsum.mul_left (2 / ‖1-z 0‖)) ?_ ?_
  · intro m
    exact ((ha (height m)).comp (tendsto_sub_atTop_nat _)).mul_const _
  · refine Eventually.of_forall fun N m => ?_
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (row_bound h0 hne _ _) (norm_nonneg _)

end PolylogDepth.Radial
