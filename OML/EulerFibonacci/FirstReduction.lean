import OML.EulerFibonacci.MovingIntegral
import OML.EulerFibonacci.WeakRowReduction

/-! # The first moving alphabet and generation by the negative words -/

namespace EulerFibonacci

noncomputable section

open MovingLetter DeletionPoint

/-- An active internal edge of the first alphabet deletes either incident letter. -/
def firstInternalDeletions (c : DeletionPoint) : MovingWord → List MovingWord
  | [] | [_] => []
  | a :: b :: w =>
    (if firstInnerOrder c a b = 1 then [a :: w, b :: w] else []) ++
      (firstInternalDeletions c (b :: w)).map (a :: ·)

/-- Reduction modulo two of the difference of the incoming and outgoing
edge orders, with both exterior edges included. -/
def firstDeletions (c : DeletionPoint) (w : MovingWord) : List MovingWord :=
  (match w with
   | [] => []
   | a :: u => if firstOuterOrder c a = 1 then [u] else []) ++
  firstInternalDeletions c w ++
  (match w.getLast? with
   | none => []
   | some a => if firstInnerOrder c a X = 1 then [w.dropLast] else [])

@[simp] theorem firstDeletions_one (w : MovingWord) : firstDeletions one w = [] := by
  have he (v : MovingWord) : firstInternalDeletions one v = [] := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      cases v with
      | nil => rfl
      | cons b v => cases a <;> cases b <;> simp [firstInternalDeletions, firstInnerOrder, ih]
  have hi (a b : MovingLetter) : firstInnerOrder one a b = 0 := by cases a <;> cases b <;> rfl
  have ho (a : MovingLetter) : firstOuterOrder one a = 0 := by cases a <;> rfl
  cases w with
  | nil => rfl
  | cons a w =>
    unfold firstDeletions
    rw [he]
    simp only [ho, Nat.zero_ne_one, ite_false, List.nil_append]
    split <;> simp [hi]

/-- Successful complete deletions of the first alphabet, with multiplicity.
The only contributing labels are zero and minus one. -/
def firstDeletionHistories : ℕ → MovingWord → List (List DeletionPoint)
  | 0, u => if u = [] then [[]] else []
  | n + 1, u => [zero, negOne].flatMap fun c =>
    (firstDeletions c u).flatMap fun v => (firstDeletionHistories n v).map (c :: ·)

def firstDeletionWords (u : MovingWord) : List (List DeletionPoint) :=
  firstDeletionHistories u.length u

theorem mem_firstDeletionHistories {n : ℕ} {u : MovingWord} {q : List DeletionPoint}
    (h : q ∈ firstDeletionHistories n u) : q.length = n ∧ one ∉ q := by
  induction n generalizing u q with
  | zero =>
    by_cases hu : u = []
    · have hq : q = [] := List.mem_singleton.mp (by simpa [firstDeletionHistories, hu] using h)
      simp [hq]
    · simp [firstDeletionHistories, hu] at h
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hc'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    have hh := ih hr
    rcases List.mem_cons.mp hc with rfl | hc <;> simp_all

private abbrev AdmissibleAt (w : ℕ) :=
  {v : List DeletionPoint // v.length = w ∧ admissibleFixedWord v}

private def admissibleFixedGenerator (w : ℕ) (v : AdmissibleAt w) : eulerModule w :=
  ⟨fixedValue v.val, by
    have h := fixedValue_mem_eulerModule_of_admissible v.property.2
    rwa [v.property.1] at h⟩

private def admissibleReducedSpan (w : ℕ) : Submodule (ZMod 2) (ReducedEuler w) :=
  Submodule.span (ZMod 2) (Set.range (fun v => reduceEuler w (admissibleFixedGenerator w v)))

private theorem admissibleReducedSpan_eq_top {w : ℕ} (hw : 0 < w) :
    admissibleReducedSpan w = ⊤ := by
  let S (n : ℕ) : Submodule OddDenominator ℝ :=
    ((admissibleReducedSpan n).comap (reduceEuler n)).map (eulerModule n).subtype
  have hbase (v : List DeletionPoint) (hv : admissibleFixedWord v) : fixedValue v ∈ S v.length := by
    let x := admissibleFixedGenerator v.length ⟨v, rfl, hv⟩
    exact ⟨x, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
  have hle : eulerModule w ≤ S w := by
    rw [eulerModule_eq_span_fixedValues hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hl, rfl⟩
    have hne : v ≠ [] := by intro h; rw [h, List.length_nil] at hl; omega
    rw [← hl]
    exact fixedValue_mem_of_admissible_membership (P := fun _ => True)
      (fun q h _ => hbase q h) hne (fun _ _ => trivial)
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := reduceEuler_surjective w y
  obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp (hle x.property)
  have he : x' = x := Subtype.ext hxx'
  rw [← he]
  exact hx'

private def movingOfFixed : DeletionPoint → MovingLetter
  | zero => X
  | one => D
  | negOne => A

private theorem firstFixedLetter_inverse (v : List DeletionPoint) :
    (v.map movingOfFixed).map firstFixedLetter = v := by
  rw [List.map_map]
  have h : firstFixedLetter ∘ movingOfFixed = id := by
    funext a
    cases a <;> rfl
  rw [h, List.map_id]

private theorem admissible_firstMoving (v : List DeletionPoint) (hv : admissibleFixedWord v) :
    firstMovingAdmissible (v.map movingOfFixed) := by
  constructor
  · rw [List.head?_map]
    intro he
    obtain ⟨a, ha, hr⟩ := Option.mem_map.mp (show D ∈ v.head?.map movingOfFixed from he)
    cases a <;> simp [movingOfFixed] at hr
    exact hv.2.1 ha
  · rw [List.getLast?_map]
    intro he
    obtain ⟨a, ha, hr⟩ := Option.mem_map.mp (show X ∈ v.getLast?.map movingOfFixed from he)
    cases a <;> simp [movingOfFixed] at hr
    exact hv.2.2 ha

/-- The arithmetic part of the first reduction. Its only hypothesis is
admissible confluence for the first moving alphabet in this weight. -/
theorem negativeWords_span_of_first_confluence {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    {w : ℕ} (g : List DeletionPoint → C)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun v : AdmissibleAt w => g v.val) = ⊤)
    (hFirst : ∀ u, firstMovingAdmissible u → u.length = w →
      g (u.map firstFixedLetter) =
        ((firstDeletionWords u).map (g)).sum) :
    Submodule.span (ZMod 2)
      (Set.range (fun q : {q : BinaryWord // q.length = w} => g (q.val.map negativeLetter))) = ⊤ := by
  let H := Submodule.span (ZMod 2)
      (Set.range (fun q : {q : BinaryWord // q.length = w} => g (q.val.map negativeLetter)))
  change H = ⊤
  apply top_unique
  rw [← hSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  let u := v.val.map movingOfFixed
  have hu : u.length = w := (List.length_map _).trans v.property.1
  have he := hFirst u (admissible_firstMoving v.val v.property.2) hu
  rw [firstFixedLetter_inverse] at he
  change g v.val ∈ H
  rw [he]
  have hterm (q : List DeletionPoint) (hq : q ∈ firstDeletionWords u) :
      g q ∈ H := by
    have hx := mem_firstDeletionHistories hq
    let b := q.map (fun p => decide (p = negOne))
    have hb : b.map negativeLetter = q := by
      rw [List.map_map]
      have hmap : q.map (negativeLetter ∘ fun p => decide (p = negOne)) = q.map id := by
        apply List.map_congr_left
        intro p hp
        cases p
        · rfl
        · exact (hx.2 hp).elim
        · rfl
      simpa only [List.map_id] using hmap
    have hlen : b.length = w := (List.length_map _).trans (hx.1.trans hu)
    apply Submodule.subset_span
    refine ⟨⟨b, hlen⟩, ?_⟩
    change g (b.map negativeLetter) = _
    rw [hb]
  generalize he : firstDeletionWords u = l at hterm ⊢
  clear he
  induction l with
  | nil => exact zero_mem _
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_mem (hterm q List.mem_cons_self) (ih fun v hv => hterm v (List.mem_cons_of_mem _ hv))

/-- The arithmetic part of the first reduction. Its only hypothesis is
admissible confluence for the first moving alphabet in this weight. -/
theorem reducedNegativeWords_span_of_first_confluence {w : ℕ} (hw : 0 < w)
    (hFirst : ∀ u, firstMovingAdmissible u → u.length = w →
      reducedFixedValue w hw (u.map firstFixedLetter) =
        ((firstDeletionWords u).map (reducedFixedValue w hw)).sum) :
    Submodule.span (ZMod 2)
      (Set.range (fun q : {q : BinaryWord // q.length = w} => reducedNegativeWord w hw q.val)) = ⊤ := by
  apply negativeWords_span_of_first_confluence (reducedFixedValue w hw) _ hFirst
  rw [← admissibleReducedSpan_eq_top hw]
  unfold admissibleReducedSpan
  congr 2
  funext v
  apply congrArg (reduceEuler w)
  apply Subtype.ext
  exact coe_fixedAtWeight hw v.property.1

/-- The arithmetic proof of numerical spanning, with the two admissible
analytic confluence identities as its only hypotheses. -/
theorem numericalSpanningAt_of_admissible_analytic_confluence {w : ℕ} (hw : 0 < w)
    (hFirst : ∀ u, firstMovingAdmissible u → u.length = w →
      reducedFixedValue w hw (u.map firstFixedLetter) =
        ((firstDeletionWords u).map (reducedFixedValue w hw)).sum)
    (hSquared : ∀ p a, a ≠ X → (p ++ [a]).length = w →
      reducedNegativeWord w hw ((p ++ [a]).map collapseMovingLetter) =
        evaluateDeletions (reducedFixedValue w hw) (p ++ [a])) :
    NumericalSpanningAt w :=
  numericalSpanningAt_of_analytic_confluence hw hSquared
    (reducedNegativeWords_span_of_first_confluence hw hFirst)

end

end EulerFibonacci
