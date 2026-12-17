import OML.EulerFibonacci.FixedDictionary

/-! # Removal of endpoint runs over the odd-denominator ring -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth.Ratios.Shuffle
open DeletionPoint

/-- Only the terminal zero letter prevents convergence at the initial endpoint. -/
private def endsNonzero (w : List DeletionPoint) : Prop := w.getLast? ≠ some zero

private theorem fixedWord_endsY (w : List DeletionPoint) :
    EndsY (fixedWord w) ↔ endsNonzero w := by
  unfold EndsY endsNonzero fixedWord
  rw [List.getLast?_map]
  cases h : w.getLast? with
  | none => simp
  | some a => cases a <;> simp [fixedLetter]

private theorem endsNonzero_of_mem_shuffle {u v w : List DeletionPoint}
    (hu : endsNonzero u) (hv : endsNonzero v) (hw : w ∈ shuffles u v) : endsNonzero w := by
  have he := PolylogDepth.Specialization.ShuffleBlock.map_shuffles fixedLetter u v
  have hm : fixedWord w ∈ shuffles (fixedWord u) (fixedWord v) := by
    rw [fixedWord, fixedWord, ← he]
    exact List.mem_map_of_mem hw
  exact (fixedWord_endsY w).mp (endsY_of_mem ((fixedWord_endsY u).mpr hu)
    ((fixedWord_endsY v).mpr hv) hm)

section RunRemoval

variable {R K : Type*} [Ring R] [AddCommGroup K] [Module R K]

private theorem list_sum_mem_submodule (S : Submodule R K) {l : List K}
    (h : ∀ a ∈ l, a ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a l ih =>
    exact S.add_mem (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

variable {P : DeletionPoint → Prop} {S : ℕ → Submodule R K}
variable (value : List DeletionPoint → K)
  (hShuffleZero : ∀ {n : ℕ}, 0 < n → ∀ q, shuffleSum value (List.replicate n zero) q = 0)
  (hShuffleOne : ∀ {n : ℕ}, 0 < n → ∀ q, shuffleSum value (List.replicate n one) q = 0)
  (hZero : ∀ {n : ℕ}, 0 < n → value (List.replicate n zero) = 0)
  (hOne : ∀ {n : ℕ}, 0 < n → value (List.replicate n one) = 0)

include hShuffleOne in
private theorem leading_run_membership
    (hbase : ∀ w, admissibleFixedWord w → (∀ b ∈ w, P b) → value w ∈ S w.length)
    (p : List DeletionPoint) (a : DeletionPoint) (ha : a ≠ one) (q : List DeletionPoint)
    (hp : ∀ b ∈ p, b = one) (hEnd : endsNonzero (p ++ a :: q))
    (hP : ∀ b ∈ p ++ a :: q, P b) :
    value (p ++ a :: q) ∈ S (p ++ a :: q).length := by
  induction p using WellFounded.induction (measure (List.length (α := DeletionPoint))).wf
      generalizing q with
  | h p ih =>
    by_cases hempty : p = []
    · subst p
      exact hbase _ ⟨by simp, by simpa, hEnd⟩ hP
    have hlen : 0 < p.length := List.length_pos_iff.mpr hempty
    have hrep := List.eq_replicate_of_mem hp
    have hEndp : endsNonzero p := by
      unfold endsNonzero
      conv_lhs => rw [hrep]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
      rw [hn, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hEndq : endsNonzero (a :: q) := by
      unfold endsNonzero at *
      rwa [List.getLast?_append_of_ne_nil _ (by simp)] at hEnd
    have ht : ((shuffles p (a :: q)).tail.map value).sum ∈
        S (p ++ a :: q).length := by
      apply list_sum_mem_submodule
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      have hm := List.mem_of_mem_tail hu
      have hlen := (perm_of_mem hm).length_eq
      have hEndu := endsNonzero_of_mem_shuffle hEndp hEndq hm
      have hPu (b : DeletionPoint) (hb : b ∈ u) : P b := hP b ((perm_of_mem hm).subset hb)
      obtain ⟨r, s, hr, hlt, rfl⟩ :=
        PolylogDepth.Specialization.ShuffleBlock.shorter hu
      rw [← hlen]
      exact ih r hlt s (fun b hb => hp b (hr.subset hb)) hEndu hPu
    have hs : shuffleSum value p (a :: q) = 0 := hrep.symm ▸ hShuffleOne hlen (a :: q)
    rw [shuffleSum, shuffles_head, List.map_cons, List.sum_cons] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    exact (S _).neg_mem ht

include hShuffleOne hOne in
private theorem wordValue_mem_of_endsNonzero
    (hbase : ∀ w, admissibleFixedWord w → (∀ b ∈ w, P b) → value w ∈ S w.length)
    {w : List DeletionPoint} (hw : w ≠ []) (h : endsNonzero w) (hP : ∀ b ∈ w, P b) :
    value w ∈ S w.length := by
  classical
  by_cases hp : ∀ a ∈ w, a = one
  · have he := List.eq_replicate_of_mem hp
    have hz : value w = 0 := by
      conv_lhs => rw [he]
      exact hOne (List.length_pos_iff.mpr hw)
    rw [hz]
    exact (S _).zero_mem
  · obtain ⟨p, a, q, hpure, ha, rfl⟩ := split_initial_run (x := one) (by simpa using not_forall.mp hp)
    exact leading_run_membership value hShuffleOne hbase p a ha q hpure h hP

include hShuffleZero hShuffleOne hZero hOne in
/-- The two whole-run eliminations preserve any restriction on the available
letters and extend admissible-word membership in weight-specific submodules. -/
theorem wordValue_mem_of_endpoint_shuffles
    (hbase : ∀ w, admissibleFixedWord w → (∀ b ∈ w, P b) → value w ∈ S w.length)
    {w : List DeletionPoint} (hw : w ≠ []) (hP : ∀ b ∈ w, P b) :
    value w ∈ S w.length := by
  classical
  let T := S w.length
  let F (u : List DeletionPoint) : K ⧸ T :=
    if u.length = w.length ∧ (∀ b ∈ u, P b) then T.mkQ (value u) else 0
  have he : F w = 0 := by
    refine eq_of_terminal_run_shuffles zero F (fun _ => 0) ?_ ?_ ?_ ?_ w
    · intro p a ha
      by_cases h : (p ++ [a]).length = w.length ∧ ∀ b ∈ p ++ [a], P b
      · have ht := wordValue_mem_of_endsNonzero value hShuffleOne hOne hbase (w := p ++ [a]) (by simp)
          (by simp [endsNonzero, List.getLast?_append, ha]) h.2
        rw [h.1] at ht
        change (if (p ++ [a]).length = w.length ∧ ∀ b ∈ p ++ [a], P b then
          T.mkQ (value (p ++ [a])) else 0) = 0
        rw [ite_eq_left h]
        exact (Submodule.Quotient.mk_eq_zero T).mpr ht
      · simp only [F, h, ite_false]
    · intro u hu
      by_cases h : u.length = w.length ∧ ∀ b ∈ u, P b
      · have hn : 0 < u.length := h.1.symm ▸ (List.length_pos_iff.mpr hw)
        have hrep := List.eq_replicate_of_mem hu
        have hzero : value u = 0 := by
          conv_lhs => rw [hrep]
          exact hZero hn
        simp [F, h, hzero]
      · simp only [F, h, ite_false]
    · intro p q hp hx
      have hn : 0 < p.length := List.length_pos_iff.mpr hp
      have hrep := List.eq_replicate_of_mem hx
      have hs : shuffleSum value p q = 0 := hrep.symm ▸ hShuffleZero hn q
      have hc (u : List DeletionPoint) (hu : u ∈ shuffles p q) :
          (u.length = w.length ∧ ∀ b ∈ u, P b) ↔
            (p ++ q).length = w.length ∧ ∀ b ∈ p ++ q, P b := by
        have he := perm_of_mem hu
        simp only [he.length_eq, he.mem_iff]
      by_cases h : (p ++ q).length = w.length ∧ ∀ b ∈ p ++ q, P b
      · have hm : (shuffles p q).map F =
            (shuffles p q).map (fun u => T.mkQ (value u)) := by
          apply List.map_congr_left
          intro u hu
          exact ite_eq_left ((hc u hu).mpr h)
        rw [shuffleSum, hm, ← Function.comp_def, ← List.map_map, ← map_list_sum]
        change T.mkQ (shuffleSum value p q) = 0
        rw [hs, map_zero]
      · have hm : (shuffles p q).map F = (shuffles p q).map (fun _ => 0) := by
          apply List.map_congr_left
          intro u hu
          exact ite_eq_right (mt (hc u hu).mp h)
        rw [shuffleSum, hm]
        simp
    · intro p q _ _
      simp [shuffleSum]
  change (if w.length = w.length ∧ ∀ b ∈ w, P b then T.mkQ (value w) else 0) = 0 at he
  rw [ite_eq_left ⟨rfl, hP⟩] at he
  exact (Submodule.Quotient.mk_eq_zero T).mp he

end RunRemoval

/-- The membership form for a shuffle character with vanishing pure
endpoint runs. -/
theorem wordValue_mem_of_admissible_membership {K : Type*} [CommRing K]
    [Module OddDenominator K] {P : DeletionPoint → Prop}
    {S : ℕ → Submodule OddDenominator K}
    (value : List DeletionPoint → K)
    (hShuffle : ∀ p q, shuffleSum value p q = value p * value q)
    (hZero : ∀ {n : ℕ}, 0 < n → value (List.replicate n zero) = 0)
    (hOne : ∀ {n : ℕ}, 0 < n → value (List.replicate n one) = 0)
    (hbase : ∀ w, admissibleFixedWord w → (∀ b ∈ w, P b) → value w ∈ S w.length)
    {w : List DeletionPoint} (hw : w ≠ []) (hP : ∀ b ∈ w, P b) :
    value w ∈ S w.length :=
  wordValue_mem_of_endpoint_shuffles value
    (fun hn q => by rw [hShuffle, hZero hn, zero_mul])
    (fun hn q => by rw [hShuffle, hOne hn, zero_mul])
    (fun {_} => hZero) (fun {_} => hOne) hbase hw hP

theorem fixedValue_mem_of_admissible_membership {P : DeletionPoint → Prop}
    {S : ℕ → Submodule OddDenominator ℝ}
    (hbase : ∀ w, admissibleFixedWord w → (∀ b ∈ w, P b) → fixedValue w ∈ S w.length)
    {w : List DeletionPoint} (hw : w ≠ []) (hP : ∀ b ∈ w, P b) :
    fixedValue w ∈ S w.length :=
  wordValue_mem_of_admissible_membership fixedValue fixedValue_shuffle
    (fun {_} => fixedValue_replicate_zero) (fun {_} => fixedValue_replicate_one) hbase hw hP

/-- Every nonempty regularized word belongs to its Euler module. -/
theorem fixedValue_mem_eulerModule {w : List DeletionPoint} (hw : w ≠ []) :
    fixedValue w ∈ eulerModule w.length :=
  fixedValue_mem_of_admissible_membership (P := fun _ => True)
    (fun _ h _ => fixedValue_mem_eulerModule_of_admissible h) hw (fun _ _ => trivial)

/-- All fixed regularized words of a given positive weight span the Euler module. -/
theorem eulerModule_eq_span_fixedValues {n : ℕ} (hn : 0 < n) :
    eulerModule n = Submodule.span OddDenominator
      {x | ∃ w : List DeletionPoint, w.length = n ∧ fixedValue w = x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨s, hs, ha, rfl⟩
    obtain ⟨w, hw, hv⟩ := signedValue_as_fixedValue ha
    rw [hv]
    have hm : fixedValue w ∈ Submodule.span OddDenominator
        {x | ∃ u : List DeletionPoint, u.length = n ∧ fixedValue u = x} :=
      Submodule.subset_span ⟨w, hw.trans hs, rfl⟩
    have hc := Submodule.smul_mem _ ((-1 : OddDenominator) ^ s.length) hm
    change oddDenominatorToReal ((-1 : OddDenominator) ^ s.length) * fixedValue w ∈ _ at hc
    rw [map_pow, map_neg, map_one] at hc
    exact hc
  · apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    have hne : w ≠ [] := by
      intro h
      rw [h, List.length_nil] at hw
      omega
    rw [← hw]
    exact fixedValue_mem_eulerModule hne

/-- Multiplication adds weights on the Euler modules of positive weights. -/
theorem mul_mem_eulerModule {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ eulerModule m) (hy : y ∈ eulerModule n) :
    x * y ∈ eulerModule (m + n) := by
  rw [eulerModule_eq_span_fixedValues hm] at hx
  rw [eulerModule_eq_span_fixedValues hn] at hy
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ eulerModule (m + n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← fixedValue_shuffle, shuffleSum]
    suffices ∀ w ∈ shuffles u v, fixedValue w ∈ eulerModule (m + n) by
      generalize shuffles u v = l at this ⊢
      induction l with
      | nil => exact zero_mem _
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        exact add_mem (this a List.mem_cons_self)
          (ih fun b hb => this b (List.mem_cons_of_mem _ hb))
    intro w hw
    have he := (perm_of_mem hw).length_eq.trans List.length_append
    rw [hu, hv] at he
    have hne : w ≠ [] := by
      intro h
      rw [h, List.length_nil] at he
      omega
    rw [← he]
    exact fixedValue_mem_eulerModule hne
  · intros
    simpa only [zero_mul] using (eulerModule (m + n)).zero_mem
  · intros
    simpa only [mul_zero] using (eulerModule (m + n)).zero_mem
  · intro a b c _ _ _ ha hb
    simpa only [add_mul] using add_mem ha hb
  · intro a b c _ _ _ hb hc
    simpa only [mul_add] using add_mem hb hc
  · intro r a b _ _ h
    change (oddDenominatorToReal r * a) * b ∈ _
    rw [mul_assoc]
    exact Submodule.smul_mem _ r h
  · intro r a b _ _ h
    change a * (oddDenominatorToReal r * b) ∈ _
    rw [mul_left_comm]
    exact Submodule.smul_mem _ r h

end

end EulerFibonacci
