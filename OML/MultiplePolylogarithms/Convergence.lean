module

public import OML.MultiplePolylogarithms.Series

/-!
# Positive gaps and absolute convergence

The gap formula used in Sections 1, 4 and 5 works without division by
any argument. The geometric bound permits first index one. At the closed
boundary we use a product of convergent p-series when the first index
is at least two.
-/

@[expose] public noncomputable section
namespace PolylogDepth
open Finset
variable {d : ℕ}

def gap (m : Chain d) (i : Fin d) : ℕ :=
  index m i - if h : i.val + 1 < d then index m ⟨i.val + 1, h⟩ else 0

@[simp] theorem gap_last (m : Chain (d + 1)) :
    gap m (Fin.last d) = index m (Fin.last d) := by simp [gap]

@[simp] theorem gap_castSucc (m : Chain (d + 1)) (i : Fin d) :
    gap m i.castSucc = index m i.castSucc - index m i.succ := by
  simp [gap, Nat.succ_lt_succ i.isLt]
  rfl

theorem gap_pos (m : Chain d) (i : Fin d) : 0 < gap m i := by
  unfold gap
  split
  · exact Nat.sub_pos_of_lt (Nat.succ_lt_succ (m.property (by exact Nat.lt_succ_self _)))
  · simp [index]

theorem sum_gap (m : Chain d) (i : Fin d) :
    ∑ j ∈ Ici i, gap m j = index m i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    induction i using Fin.reverseInduction with
    | last => rw [show Ici (Fin.last d) = {Fin.last d} from Ici_top, sum_singleton, gap_last]
    | cast i ih =>
      have he : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [he, sum_insert (by simp), ih, gap_castSucc, Nat.sub_add_cancel]
      exact Nat.succ_le_succ (m.property.antitone Fin.castSucc_lt_succ.le)

theorem gap_injective : Function.Injective (gap (d := d)) := by
  intro m m' h
  apply Subtype.ext
  funext i
  apply Nat.succ.inj
  change index m i = index m' i
  rw [← sum_gap, ← sum_gap, h]

/-- The factorization by the positive differences m_j - m_{j+1}. -/
theorem numerator_eq (z : Fin d → ℂ) (m : Chain d) :
    (∏ i, z i ^ index m i) = ∏ j, prefixProduct z j ^ gap m j := by
  have h (i : Fin d) :
      z i ^ index m i = ∏ j, if i ≤ j then z i ^ gap m j else 1 := by
    rw [← prod_filter, show univ.filter (i ≤ ·) = Ici i by ext; simp,
      prod_pow_eq_pow_sum, sum_gap]
  simp_rw [h]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  rw [← prod_filter, show univ.filter (· ≤ j) = Iic j by ext; simp,
    prefixProduct, prod_pow]

theorem term_norm (s : Fin d → ℕ) (z : Fin d → ℂ) (m : Chain d) :
    ‖term s z m‖ =
      (∏ i, ‖prefixProduct z i‖ ^ gap m i) / ∏ i, (index m i : ℝ) ^ s i := by
  rw [term, numerator_eq, norm_div, norm_prod, norm_prod]
  simp only [norm_pow, Complex.norm_natCast]

/-- A finite product of nonnegative summable series is summable on the product index set. -/
theorem summable_product (f : Fin d → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) (hs : ∀ i, Summable (f i)) :
    Summable fun a : Fin d → ℕ => ∏ i, f i (a i) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hs i.succ)
    have h := (hs 0).mul_of_nonneg ht (hf 0) (fun a => prod_nonneg fun i _ => hf _ _)
    apply ((Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).summable_iff).mp
    apply h.congr
    intro a
    simp [Fin.prod_univ_succ]

theorem index_one_le (m : Chain d) (i : Fin d) : 1 ≤ (index m i : ℝ) := by
  exact_mod_cast Nat.succ_pos (m.val i)

/-- All orders of the poles are allowed, even if a ratio exceeds one. -/
theorem summable_strict (s : Fin d → ℕ) {z : Fin d → ℂ}
    (h : ∀ i, ‖prefixProduct z i‖ < 1) : Summable (term s z) := by
  have hg := summable_product (fun i a => ‖prefixProduct z i‖ ^ a)
    (fun _ _ => by positivity) (fun i => summable_geometric_of_lt_one (norm_nonneg _) (h i))
  refine (hg.comp_injective gap_injective).of_norm_bounded fun m => ?_
  rw [term_norm]
  exact div_le_self (by positivity)
    (one_le_prod₀ fun i _ => one_le_pow₀ (index_one_le m i))

private theorem denom_bound (m : Chain (d+1)) (s : Fin (d+1) → ℕ)
    (hs : ∀ i, 0 < s i) (h0 : 2 ≤ s 0) :
    (∏ i, (index m i : ℝ) ^ (1 + 1 / ((d : ℝ) + 1) : ℝ)) ≤
      ∏ i, (index m i : ℝ) ^ s i := by
  let r : ℝ := 1 / ((d : ℝ) + 1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hb : (∏ i, (index m i : ℝ) ^ r) ≤ (index m 0 : ℝ) := by
    calc
      _ ≤ ∏ _i : Fin (d+1), (index m 0 : ℝ) ^ r := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (m.2.antitone (Fin.zero_le i))) hr
      _ = _ := by
        rw [prod_const, card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast (by positivity)]
        have he : r * ↑(d + 1) = (1 : ℝ) := by
          unfold r
          push_cast
          field_simp
        rw [he, Real.rpow_one]
  have he (i : Fin (d+1)) :
      (index m i : ℝ) ^ (1 + r) = index m i * (index m i : ℝ) ^ r := by
    rw [Real.rpow_add (by exact lt_of_lt_of_le zero_lt_one (index_one_le m i)), Real.rpow_one]
  change (∏ i, (index m i : ℝ) ^ (1 + r)) ≤ _
  simp_rw [he]
  rw [prod_mul_distrib]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ∏ i, (index m i : ℝ))).trans
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => (index m i : ℝ) ^ s i),
    mul_right_comm, ← sq]
  apply mul_le_mul (pow_le_pow_right₀ (index_one_le _ _) h0) _ (by positivity) (by positivity)
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  simpa only [pow_one] using pow_le_pow_right₀ (index_one_le m i.succ) (hs i.succ)

/-- Absolute convergence on the closed radial domain with first index
at least two. This includes all ordinary and cyclotomic specializations. -/
theorem summable_radial {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    (hs : ∀ i, 0 < s i) (h0 : 2 ≤ s 0) (hz : radial z) : Summable (term s z) := by
  let p : ℝ := 1 + 1 / ((d : ℝ) + 1)
  have hp : 1 < p := by unfold p; exact lt_add_of_pos_right _ (by positivity)
  have hsum : Summable fun a : ℕ => 1 / ((a + 1 : ℕ) : ℝ) ^ p :=
    (summable_nat_add_iff (f := fun a : ℕ => 1 / (a : ℝ) ^ p) 1).2 (Real.summable_one_div_nat_rpow.mpr hp)
  have hf := summable_product (fun (_ : Fin (d+1)) a => 1 / ((a+1 : ℕ) : ℝ) ^ p)
    (fun _ _ => by positivity) (fun _ => hsum)
  refine (hf.comp_injective (Subtype.val_injective (p := @StrictAnti (Fin (d+1)) ℕ _ _))).of_norm_bounded
    fun m => ?_
  rw [term_norm]
  change _ ≤ ∏ i, 1 / (index m i : ℝ) ^ p
  rw [prod_div_distrib, prod_const_one]
  have hpos (i : Fin (d+1)) : 0 < (index m i : ℝ) :=
    zero_lt_one.trans_le (index_one_le m i)
  exact div_le_div₀ zero_le_one (prod_le_one₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_one₀ (norm_nonneg _) (hz i)))
    (prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _) (denom_bound m s hs h0)

end PolylogDepth

namespace PolylogDepth

theorem summable_mzv {s : List ℕ} (h : Admissible s) :
    Summable (term s.get 1) := by
  obtain ⟨hp, a, t, rfl, ha⟩ := h
  exact summable_radial (s := (a :: t).get)
    (fun i => hp _ (List.get_mem ..)) ha (fun i => by simp [prefixProduct])

theorem li_one_eq_mzv {s : List ℕ} (h : Admissible s) :
    Li s.get 1 = (mzv s : ℂ) :=
  (li_of_summable (summable_mzv h)).2.trans (mzv_eq_tsum s).symm

end PolylogDepth
