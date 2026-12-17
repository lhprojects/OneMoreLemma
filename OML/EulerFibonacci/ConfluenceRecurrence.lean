import OML.EulerFibonacci.LogExpansion
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Solving the moving-pole recurrence by successive deletions -/

namespace EulerFibonacci

open Filter Polynomial Set Topology

noncomputable section

variable {L U : Type*}

section EndpointTerms

variable {K : Type*} [CommRing K]

/-- Each term specifies a deletion string and its scalar, including the
regularized value of the remaining word at zero. -/
def confluenceTerms (labels : List L) (delete : L → U → List (ℤ × U)) (constant : U → K) :
    ℕ → U → List (List L × K)
  | 0, u => [([], constant u)]
  | n + 1, u =>
    ([], constant u) ::
      labels.flatMap fun c => (delete c u).flatMap fun (m, v) =>
        (confluenceTerms labels delete constant n v).map fun (cs, k) => (c :: cs, (m : K) * k)

/-- Evaluation of the finite word sum. -/
def evaluateTerms (terms : List (List L × K)) (f : List L → K) : K :=
  (terms.map fun t => t.2 * f t.1).sum

private theorem evaluateTerms_flatMap {α : Type*} (l : List α)
    (g : α → List (List L × K)) (f : List L → K) :
    evaluateTerms (l.flatMap g) f = (l.map fun a => evaluateTerms (g a) f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [evaluateTerms] at ih ⊢; rw [ih]

private theorem evaluateTerms_prefix (ts : List (List L × K)) (c : L) (m : K) (f : List L → K) :
    evaluateTerms (ts.map fun (cs, k) => (c :: cs, m * k)) f =
      m * evaluateTerms ts (fun cs => f (c :: cs)) := by
  induction ts with
  | nil => simp [evaluateTerms]
  | cons t ts ih =>
    rcases t with ⟨cs, k⟩
    simp only [evaluateTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evaluateConfluenceTerms_succ
    (labels : List L) (delete : L → U → List (ℤ × U)) (constant : U → K)
    (n : ℕ) (u : U) (f : List L → K) :
    evaluateTerms (confluenceTerms labels delete constant (n + 1) u) f =
      constant u * f [] + (labels.map fun c =>
        ((delete c u).map fun (m, v) =>
          (m : K) * evaluateTerms (confluenceTerms labels delete constant n v)
            (fun cs => f (c :: cs))).sum).sum := by
  rw [confluenceTerms]
  simp only [evaluateTerms, List.map_cons, List.sum_cons]
  congr 1
  change evaluateTerms (labels.flatMap _) f = _
  rw [evaluateTerms_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [evaluateTerms_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨m, v⟩ _
  exact evaluateTerms_prefix _ c (m : K) f

end EndpointTerms

private theorem evaluateTerms_smul (ts : List (List L × ℝ)) (a : ℝ) (f : List L → ℝ) :
    evaluateTerms ts (fun q => a * f q) = a * evaluateTerms ts f := by
  induction ts with
  | nil => simp [evaluateTerms]
  | cons t ts ih =>
    simp only [evaluateTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem hasDerivAt_evaluateTerms (ts : List (List L × ℝ)) {f : List L → ℝ → ℝ}
    {d : List L → ℝ} {z : ℝ} (h : ∀ q, HasDerivAt (f q) (d q) z) :
    HasDerivAt (fun x => evaluateTerms ts (fun q => f q x)) (evaluateTerms ts d) z := by
  induction ts with
  | nil => exact hasDerivAt_const _ _
  | cons t ts ih =>
    change HasDerivAt
      ((fun x => t.2 * f t.1 x) + fun x => evaluateTerms ts (fun q => f q x))
      (t.2 * d t.1 + evaluateTerms ts d) z
    exact ((h t.1).const_mul t.2).add ih

private def polynomialTerms (ts : List (List L × ℝ)) (p : List L → ℝ[X]) : ℝ[X] :=
  (ts.map fun t => C t.2 * p t.1).sum

private theorem hasLogExpansion_evaluateTerms {l : Filter ℝ} {coordinate : ℝ → ℝ}
    (ts : List (List L × ℝ)) {f : List L → ℝ → ℝ} {p : List L → ℝ[X]}
    (h : ∀ q, HasLogExpansion l coordinate (f q) (p q)) :
    HasLogExpansion l coordinate (fun z => evaluateTerms ts (fun q => f q z))
      (polynomialTerms ts p) := by
  induction ts with
  | nil => simpa [evaluateTerms, polynomialTerms] using
      (HasLogExpansion.const (l := l) (coordinate := coordinate) 0)
  | cons t ts ih =>
    simpa only [evaluateTerms, polynomialTerms, List.map_cons, List.sum_cons] using
      ((h t.1).const_mul t.2).add ih

private theorem constant_polynomialTerms (ts : List (List L × ℝ)) (p : List L → ℝ[X]) :
    (polynomialTerms ts p).coeff 0 = evaluateTerms ts (fun q => (p q).coeff 0) := by
  induction ts with
  | nil => simp [evaluateTerms, polynomialTerms]
  | cons t ts ih =>
    simp only [evaluateTerms, polynomialTerms, List.map_cons, List.sum_cons, coeff_add, coeff_C_mul]
      at ih ⊢
    rw [ih]

private theorem const_evaluateConfluenceTerms
    (labels : List L) (delete : L → U → List (ℤ × U)) (constant : U → ℝ) (n : ℕ) (u : U)
    (k : List L → ℝ) (hnil : k [] = 1) (hcons : ∀ c q, k (c :: q) = 0) :
    evaluateTerms (confluenceTerms labels delete constant n u) k = constant u := by
  cases n with
  | zero => simp [evaluateTerms, confluenceTerms, hnil]
  | succ n =>
    rw [evaluateConfluenceTerms_succ]
    simp only [hnil, mul_one, hcons]
    have hz (ts : List (List L × ℝ)) : evaluateTerms ts (fun _ => 0) = 0 := by
      simp [evaluateTerms]
    simp [hz]

/-- The finite deletion expansion solves the differential system when each
deletion lowers the rank and the two systems have the required log constants.
The derivative and endpoint expansion hypotheses refer to the unregularized
functions on the interior. -/
theorem confluence_eqOn_of_differential_system
    (labels : List L) (pole : L → ℝ) (delete : L → U → List (ℤ × U))
    (rank : U → ℕ) (constant : U → ℝ) (F : U → ℝ → ℝ) (I : List L → ℝ → ℝ)
    (pF : U → ℝ[X]) (pI : List L → ℝ[X])
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 < rank u)
    (hF : ∀ u z, z ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F u)
      ((labels.map fun c => (z - pole c)⁻¹ *
        ((delete c u).map fun (m, v) => (m : ℝ) * F v z).sum).sum) z)
    (hI : ∀ q z, z ∈ Ioo (0 : ℝ) 1 → HasDerivAt (I q)
      (match q with | [] => 0 | c :: cs => (z - pole c)⁻¹ * I cs z) z)
    (hF_exp : ∀ u, HasLogExpansion (𝓝[>] 0) Real.log (F u) (pF u))
    (hI_exp : ∀ q, HasLogExpansion (𝓝[>] 0) Real.log (I q) (pI q))
    (hF_const : ∀ u, (pF u).coeff 0 = constant u)
    (hI_nil : (pI []).coeff 0 = 1)
    (hI_cons : ∀ c q, (pI (c :: q)).coeff 0 = 0)
    (n : ℕ) (u : U) (hu : rank u ≤ n) :
    EqOn (F u)
      (fun z => evaluateTerms (confluenceTerms labels delete constant n u) (fun q => I q z))
      (Ioo (0 : ℝ) 1) := by
  have hexp (n : ℕ) (u : U) :
      HasLogExpansion (𝓝[>] 0) Real.log
        (fun z => evaluateTerms (confluenceTerms labels delete constant n u) (fun q => I q z))
        (polynomialTerms (confluenceTerms labels delete constant n u) pI) :=
    hasLogExpansion_evaluateTerms _ hI_exp
  have hc (n : ℕ) (u : U) :
      (pF u).coeff 0 = (polynomialTerms (confluenceTerms labels delete constant n u) pI).coeff 0 := by
    rw [hF_const, constant_polynomialTerms, const_evaluateConfluenceTerms _ _ _ _ _ _ hI_nil hI_cons]
  induction n generalizing u with
  | zero =>
    have hd (c : L) : delete c u = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have := hlower c u t ht
      omega
    apply eqOn_of_deriv_and_logConstant_at_zero (slope := fun _ => 0) _ _ (hF_exp u) (hexp 0 u)
      (hc 0 u)
    · intro z hz
      simpa [hd] using hF u z hz
    · intro z hz
      have h := hasDerivAt_evaluateTerms (confluenceTerms labels delete constant 0 u)
        (fun q => hI q z hz)
      simpa [confluenceTerms, evaluateTerms] using h
  | succ n ih =>
    let slope := fun z : ℝ => (labels.map fun c => (z - pole c)⁻¹ *
      ((delete c u).map fun (m, v) => (m : ℝ) * F v z).sum).sum
    refine eqOn_of_deriv_and_logConstant_at_zero (slope := slope) (hF u) ?_
      (hF_exp u) (hexp (n + 1) u) (hc (n + 1) u)
    intro z hz
    have hd := hasDerivAt_evaluateTerms (confluenceTerms labels delete constant (n + 1) u)
      (fun q => hI q z hz)
    have he : evaluateTerms (confluenceTerms labels delete constant (n + 1) u)
        (fun q => match q with | [] => 0 | c :: cs => (z - pole c)⁻¹ * I cs z) = slope z := by
      rw [evaluateConfluenceTerms_succ]
      simp only [mul_zero, zero_add, slope]
      congr 1
      apply List.map_congr_left
      intro c _
      have hstep (t : ℤ × U) (ht : t ∈ delete c u) :
          F t.2 z = evaluateTerms (confluenceTerms labels delete constant n t.2)
            (fun q => I q z) := by
        have hlt := hlower c u t ht
        exact ih t.2 (by omega) hz
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      rintro ⟨m, v⟩ ht
      rw [evaluateTerms_smul, hstep (m, v) ht]
      ring
    rwa [he] at hd

/-- When the moving word converges at one, its limit is obtained by replacing
every fixed-word function in its finite expansion by the constant coefficient
in the logarithm at one. -/
theorem confluence_endpoint_of_log_expansion (ts : List (List L × ℝ))
    {F : ℝ → ℝ} {a : ℝ} {I : List L → ℝ → ℝ} {pI : List L → ℝ[X]}
    (he : EqOn F (fun z => evaluateTerms ts (fun q => I q z)) (Ioo (0 : ℝ) 1))
    (hF : Tendsto F (𝓝[<] 1) (𝓝 a))
    (hI : ∀ q, HasLogExpansion (𝓝[<] 1) (fun z => Real.log (1 - z)) (I q) (pI q)) :
    a = evaluateTerms ts (fun q => (pI q).coeff 0) := by
  have hc : Tendsto (fun z : ℝ => 1 - z) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using
        (((continuous_sub_left (1 : ℝ)).continuousAt (x := (1 : ℝ))).continuousWithinAt.tendsto)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < (1 : ℝ) - z
      exact sub_pos.mpr (mem_Iio.mp hz)
  have hexp : HasLogExpansion (𝓝[<] 1) (fun z => Real.log (1 - z)) F (polynomialTerms ts pI) :=
    (hasLogExpansion_evaluateTerms _ hI).congr (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with z hz
      exact (he hz).symm)
  rw [← constant_polynomialTerms]
  exact (hexp.coeff_zero_of_tendsto (Real.tendsto_log_nhdsGT_zero.comp hc) hF).symm


end

end EulerFibonacci
