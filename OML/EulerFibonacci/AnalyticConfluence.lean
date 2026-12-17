import OML.EulerFibonacci.SignedDeletions
import OML.EulerFibonacci.MovingInitial

/-! # The passage from the moving equations to numerical spanning -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology Polynomial MovingLetter DeletionPoint
open scoped Pointwise

private theorem sum_map_flatMap {α β M : Type*} [AddMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

private theorem completeEndpoint_eq_deletionHistories {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {P : MovingWord → Prop} (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (unsigned : DeletionPoint → MovingWord → List MovingWord)
    (histories : ℕ → MovingWord → List (List DeletionPoint))
    (hbase : histories 0 [] = [[]])
    (hnext : ∀ n w, histories (n + 1) w =
      labels.flatMap fun c => (unsigned c w).flatMap fun v => (histories n v).map (c :: ·))
    (hlower : ∀ c w x, x ∈ delete c w → x.2.val.length + 1 = w.val.length)
    (hstep : ∀ c w (F : MovingWord → M), ((delete c w).map fun x => x.1 • F x.2.val).sum =
      ((unsigned c w.val).map F).sum)
    (f : List DeletionPoint → M) (n : ℕ) (u : {v // P v}) (hu : u.val.length = n)
    (p : List DeletionPoint) :
    completeEndpoint labels delete f n u p =
      ((histories n u.val).map fun q => f (p ++ q)).sum := by
  induction n generalizing u p with
  | zero =>
    have he := List.length_eq_zero_iff.mp hu
    rw [completeEndpoint, he, hbase]
    simp
  | succ n ih =>
    rw [completeEndpoint, hnext, sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [sum_map_flatMap]
    let F (v : MovingWord) : M := ((histories n v).map fun q => f ((p ++ [c]) ++ q)).sum
    have hg :
        ((delete c u).map fun (m, v) => m • completeEndpoint labels delete f n v (p ++ [c])).sum =
          ((delete c u).map fun x => x.1 • F x.2.val).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨m, v⟩ hv
      have hh := hlower c u (m, v) hv
      have hl : v.val.length = n := by simp at hh; omega
      exact congrArg (m • ·) (ih v hl (p ++ [c]))
    rw [hg, hstep]
    simp only [F, List.map_map, Function.comp_def, List.append_assoc, List.singleton_append]

theorem completeEndpoint_first {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    (f : List DeletionPoint → C)
    (u : {v // firstMovingAdmissible v}) :
    completeEndpoint [zero, negOne] signedFirstDeletions f u.val.length u [] =
      ((firstDeletionWords u.val).map f).sum := by
  simpa only [firstDeletionWords, List.nil_append] using
    completeEndpoint_eq_deletionHistories [zero, negOne] signedFirstDeletions firstDeletions
      firstDeletionHistories rfl (fun _ _ => rfl) signedFirstDeletions_length
      signedFirstDeletions_mod_two f u.val.length u rfl []

theorem completeEndpoint_squared {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    (f : List DeletionPoint → C)
    (u : {v // squaredMovingAdmissible v}) :
    completeEndpoint [zero, one, negOne] signedSquaredDeletions f u.val.length u [] =
      ((deletionWords u.val).map f).sum := by
  simpa only [deletionWords, List.nil_append] using
    completeEndpoint_eq_deletionHistories [zero, one, negOne] signedSquaredDeletions squaredDeletions
      deletionHistories rfl (fun _ _ => rfl) signedSquaredDeletions_length
      signedSquaredDeletions_mod_two f u.val.length u rfl []

/-- The deletion differential equation for a family of moving integrals. -/
def MovingDifferentialEquation (P : MovingWord → Prop) (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (F : MovingWord → ℝ → ℝ) : Prop :=
  ∀ (u : {v // P v}) z, z ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F u.val)
    ((labels.map fun c => (z - fixedPole c)⁻¹ *
      ((delete c u).map fun (m, v) => (m : ℝ) * F v.val z).sum).sum) z

/-- Remaining analytic inputs for one moving alphabet. The moving values
are the actual limits of the paper's real cutoffs. The fixed-word inputs,
the signed deletion rule, and the final reduction are supplied separately. -/
structure MovingEndpointData (P : MovingWord → Prop)
    (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (F : MovingWord → ℝ → ℝ) (specialize : MovingLetter → DeletionPoint) where
  lowerPolynomial : {u // P u} → ℝ[X]
  differential : MovingDifferentialEquation P labels delete F
  lowerExpansion : ∀ (u : {v // P v}),
    HasLogExpansion (𝓝[>] 0) Real.log (F u.val) (lowerPolynomial u)
  lowerEmpty : ∀ (u : {v // P v}), u.val = [] → (lowerPolynomial u).coeff 0 = 1
  lowerEven : ∀ (u : {v // P v}), u.val ≠ [] →
    (lowerPolynomial u).coeff 0 ∈
      (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule u.val.length
  upperLimit : ∀ (u : {v // P v}), Tendsto (F u.val) (𝓝[<] 1) (𝓝 (fixedValue (u.val.map specialize)))

private theorem MovingEndpointData.reduceAt {P : MovingWord → Prop}
    {labels : List DeletionPoint} {delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u})}
    {F : MovingWord → ℝ → ℝ} {specialize : MovingLetter → DeletionPoint}
    (h : MovingEndpointData P labels delete F specialize)
    (hLength : ∀ c u t, t ∈ delete c u → t.2.val.length + 1 = u.val.length)
    {w : ℕ} (hw : 0 < w) (u : {v // P v}) (hu : u.val.length = w) :
    reducedFixedValue w hw (u.val.map specialize) =
      completeEndpoint labels delete (reducedFixedValue w hw) w u [] :=
  confluence_reduce_of_differential_system labels delete (fun u => u.val.length)
    (fun u => F u.val) h.lowerPolynomial hLength h.differential h.lowerExpansion
    (fun u hu => h.lowerEmpty u (List.length_eq_zero_iff.mp hu))
    (fun u hlen => h.lowerEven u (List.length_pos_iff.mp hlen))
    hw u hu _ ((List.length_map _).trans hu) (h.upperLimit u)

/-- Once the two moving differential equations and their endpoint data
are established, each Fibonacci family spans the numerical Euler module. -/
theorem numericalSpanningAt_of_moving_endpoint_data {w : ℕ} (hw : 0 < w)
    (hFirst : MovingEndpointData firstMovingAdmissible [zero, negOne]
      signedFirstDeletions firstMovingValue firstFixedLetter)
    (hSquared : MovingEndpointData squaredMovingAdmissible [zero, one, negOne]
      signedSquaredDeletions squaredMovingValue (negativeLetter ∘ collapseMovingLetter)) :
    NumericalSpanningAt w := by
  refine numericalSpanningAt_of_admissible_analytic_confluence hw ?_ ?_
  · intro u hu hlen
    let v : {v // firstMovingAdmissible v} := ⟨u, hu⟩
    have hv : v.val.length = w := hlen
    have h := hFirst.reduceAt signedFirstDeletions_length hw v hv
    have he := completeEndpoint_first (reducedFixedValue w hw) v
    rw [hv] at he
    exact h.trans he
  · intro p a ha hlen
    let v : {v // squaredMovingAdmissible v} :=
      ⟨p ++ [a], by simp [squaredMovingAdmissible, List.getLast?_append, ha]⟩
    have hv : v.val.length = w := hlen
    have h := hSquared.reduceAt signedSquaredDeletions_length hw v hv
    have he := completeEndpoint_squared (reducedFixedValue w hw) v
    rw [hv] at he
    unfold reducedNegativeWord
    rw [List.map_map]
    exact h.trans he

private def endpointData_of_differential {P : MovingWord → Prop}
    {labels : List DeletionPoint}
    {delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u})}
    {F : MovingWord → ℝ → ℝ} {specialize : MovingLetter → DeletionPoint}
    (hdiff : MovingDifferentialEquation P labels delete F)
    (hlower : ∀ w, P w → ∃ p : ℝ[X], HasLogExpansion (𝓝[>] 0) Real.log (F w) p ∧
      (w = [] → p.coeff 0 = 1) ∧
      (w ≠ [] → p.coeff 0 ∈
        (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length))
    (hupper : ∀ w, P w → Tendsto (F w) (𝓝[<] 1) (𝓝 (fixedValue (w.map specialize)))) :
    MovingEndpointData P labels delete F specialize where
  lowerPolynomial w := Classical.choose (hlower w.val w.property)
  differential := hdiff
  lowerExpansion w := (Classical.choose_spec (hlower w.val w.property)).1
  lowerEmpty w := (Classical.choose_spec (hlower w.val w.property)).2.1
  lowerEven w := (Classical.choose_spec (hlower w.val w.property)).2.2
  upperLimit w := hupper w.val w.property

/-- The numerical theorem follows from the two moving differential
equations. Both cutoff limits and their endpoint data are proved for
the actual moving integrals. -/
theorem numericalSpanningAt_of_moving_differentials {w : ℕ} (hw : 0 < w)
    (hFirst : MovingDifferentialEquation firstMovingAdmissible [zero, negOne]
      signedFirstDeletions firstMovingValue)
    (hSquared : MovingDifferentialEquation squaredMovingAdmissible [zero, one, negOne]
      signedSquaredDeletions squaredMovingValue) :
    NumericalSpanningAt w := by
  apply numericalSpanningAt_of_moving_endpoint_data hw
  · exact endpointData_of_differential hFirst firstMovingValue_lower_expansion tendsto_firstMovingValue_one
  · refine endpointData_of_differential hSquared squaredMovingValue_lower_expansion ?_
    intro u hu
    simpa only [List.map_map] using tendsto_squaredMovingValue_one u hu

end

end EulerFibonacci
