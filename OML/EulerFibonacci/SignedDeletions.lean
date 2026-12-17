import OML.EulerFibonacci.FirstReduction
import OML.EulerFibonacci.ConfluenceParity

/-! # Signed edge deletions in the analytic recurrence -/

namespace EulerFibonacci

open MovingLetter DeletionPoint

/-- Incoming edge order minus outgoing edge order at each position. Equal
neighboring letters have order zero, so this also gives the run formula. -/
def signedEdgePositions (edge : MovingLetter → MovingLetter → ℤ)
    (right : MovingLetter → ℤ) : (MovingLetter → ℤ) → MovingWord → List (ℤ × MovingWord)
  | _, [] => []
  | left, [a] => [(left a - right a, [])]
  | left, a :: b :: w =>
    (left a - edge a b, b :: w) ::
      (signedEdgePositions edge right (edge a) (b :: w)).map (fun x => (x.1, a :: x.2))

theorem signedEdgePositions_length
    (edge : MovingLetter → MovingLetter → ℤ) (right left : MovingLetter → ℤ)
    {w : MovingWord} {t : ℤ × MovingWord} (ht : t ∈ signedEdgePositions edge right left w) :
    t.2.length + 1 = w.length := by
  induction w generalizing left t with
  | nil => simp [signedEdgePositions] at ht
  | cons a w ih =>
    cases w with
    | nil =>
      have he := List.mem_singleton.mp ht
      subst t
      rfl
    | cons b w =>
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        have h := ih (edge a) hx
        simp only [List.length_cons] at h ⊢
        omega

private theorem signedEdgePositions_nonzero_head
    {edge : MovingLetter → MovingLetter → ℤ} {right left : MovingLetter → ℤ} {a : MovingLetter}
    (hl : ∀ b, left b = edge b a)
    {w : MovingWord} (hw : w.head? ≠ some a) {t : ℤ × MovingWord}
    (ht : t ∈ signedEdgePositions edge right left w) (hm : t.1 ≠ 0) :
    t.2.head? ≠ some a := by
  cases w with
  | nil => simp [signedEdgePositions] at ht
  | cons b w =>
    cases w with
    | nil =>
      have he := List.mem_singleton.mp ht
      subst t
      simp
    | cons c w =>
      rcases List.mem_cons.mp ht with rfl | ht
      · intro he
        have hc : c = a := Option.some.inj he
        subst c
        exact hm (sub_eq_zero.mpr (hl b))
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
        exact hw

private theorem signedEdgePositions_nonzero_last
    {edge : MovingLetter → MovingLetter → ℤ} {right left : MovingLetter → ℤ} {a : MovingLetter}
    (hr : ∀ b, right b = edge a b)
    {w : MovingWord} (hw : w.getLast? ≠ some a) {t : ℤ × MovingWord}
    (ht : t ∈ signedEdgePositions edge right left w) (hm : t.1 ≠ 0) :
    t.2.getLast? ≠ some a := by
  induction w generalizing t left with
  | nil => simp [signedEdgePositions] at ht
  | cons b w ih =>
    cases w with
    | nil =>
      have he := List.mem_singleton.mp ht
      subst t
      simp
    | cons c w =>
      rcases List.mem_cons.mp ht with rfl | ht
      · simpa only [List.getLast?_cons_cons] using hw
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        by_cases he : v.2 = []
        · have hl := signedEdgePositions_length edge right (edge b) hv
          rw [he, List.length_nil, List.length_cons] at hl
          have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
          subst w
          have hv' : v = (edge b c - right c, []) := List.mem_singleton.mp hv
          subst v
          intro h
          have hb : b = a := by simpa using h
          subst b
          exact hm (sub_eq_zero.mpr (hr c).symm)
        · rw [List.getLast?_cons_of_ne_nil he]
          exact ih (by simpa only [List.getLast?_cons_cons] using hw) hv hm

/-- Signed deletions for the alphabet with the moving upper endpoint. -/
def signedFirstPositions (c : DeletionPoint) : MovingWord → List (ℤ × MovingWord) :=
  signedEdgePositions (fun a b => firstInnerOrder c a b)
    (fun a => firstInnerOrder c a X) (fun a => firstOuterOrder c a)

private theorem firstOrder_left (c : DeletionPoint) (a : MovingLetter) :
    firstOuterOrder c a = firstInnerOrder c a D := by cases c <;> cases a <;> rfl

private theorem firstOrder_right (c : DeletionPoint) (a : MovingLetter) :
    firstInnerOrder c a X = firstInnerOrder c X a := by cases c <;> cases a <;> rfl

/-- Signed deletions for the alphabet with the negative squared pole. -/
def signedSquaredPositions (c : DeletionPoint) : MovingWord → List (ℤ × MovingWord) :=
  signedEdgePositions (fun a b => innerOrder c a b)
    (fun a => innerOrder c a X) (fun a => outerOrder c a)

private theorem squaredOrder_right (c : DeletionPoint) (a : MovingLetter) :
    innerOrder c a X = innerOrder c X a := by cases c <;> cases a <;> rfl

/-- Nonzero coefficients preserve admissibility in the first alphabet. -/
theorem signedFirstPositions_admissible {c : DeletionPoint} {w : MovingWord}
    (hw : firstMovingAdmissible w) {t : ℤ × MovingWord}
    (ht : t ∈ signedFirstPositions c w) (hm : t.1 ≠ 0) : firstMovingAdmissible t.2 :=
  ⟨signedEdgePositions_nonzero_head (fun b => by rw [firstOrder_left]) hw.1 ht hm,
    signedEdgePositions_nonzero_last (fun b => by rw [firstOrder_right]) hw.2 ht hm⟩

/-- Nonzero coefficients preserve admissibility in the squared alphabet. -/
theorem signedSquaredPositions_admissible {c : DeletionPoint} {w : MovingWord}
    (hw : squaredMovingAdmissible w) {t : ℤ × MovingWord}
    (ht : t ∈ signedSquaredPositions c w) (hm : t.1 ≠ 0) : squaredMovingAdmissible t.2 :=
  signedEdgePositions_nonzero_last (fun b => by rw [squaredOrder_right]) hw ht hm

def restrictPositions (P : MovingWord → Prop) (q : List (ℤ × MovingWord))
    (h : ∀ t ∈ q, t.1 ≠ 0 → P t.2) : List (ℤ × {v // P v}) :=
  q.attach.filterMap fun t =>
    if he : t.val.1 ≠ 0 then some (t.val.1, ⟨t.val.2, h t.val t.property he⟩) else none

/-- The deletion list with zero coefficients omitted and admissibility
proved for each remaining word. -/
def signedFirstDeletions (c : DeletionPoint) (w : {u // firstMovingAdmissible u}) :
    List (ℤ × {u // firstMovingAdmissible u}) :=
  restrictPositions firstMovingAdmissible (signedFirstPositions c w.val)
    (fun _ ht hm => signedFirstPositions_admissible w.property ht hm)

def signedSquaredDeletions (c : DeletionPoint) (w : {u // squaredMovingAdmissible u}) :
    List (ℤ × {u // squaredMovingAdmissible u}) :=
  restrictPositions squaredMovingAdmissible (signedSquaredPositions c w.val)
    (fun _ ht hm => signedSquaredPositions_admissible w.property ht hm)

private theorem restrictPositions_mem {P : MovingWord → Prop} {q : List (ℤ × MovingWord)}
    {h : ∀ t ∈ q, t.1 ≠ 0 → P t.2} {t : ℤ × {v // P v}}
    (ht : t ∈ restrictPositions P q h) : (t.1, t.2.val) ∈ q := by
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp ht
  split at hx
  · rcases Option.some.inj hx with rfl
    exact x.property
  · contradiction

theorem signedFirstDeletions_length (c : DeletionPoint) (w : {u // firstMovingAdmissible u})
    (t : ℤ × {u // firstMovingAdmissible u}) (ht : t ∈ signedFirstDeletions c w) :
    t.2.val.length + 1 = w.val.length :=
  signedEdgePositions_length _ _ _ (restrictPositions_mem ht)

theorem signedSquaredDeletions_length (c : DeletionPoint) (w : {u // squaredMovingAdmissible u})
    (t : ℤ × {u // squaredMovingAdmissible u}) (ht : t ∈ signedSquaredDeletions c w) :
    t.2.val.length + 1 = w.val.length :=
  signedEdgePositions_length _ _ _ (restrictPositions_mem ht)

section FaceSums

variable {M : Type*} [AddCommGroup M]

/-- The two contributions on each adjacent face, in the order of the
deletion of its right and left letters. -/
def signedInternalValue {R : Type*} [SMul R M] (edge : MovingLetter → MovingLetter → R) :
    (MovingWord → M) → MovingWord → M
  | _, [] | _, [_] => 0
  | F, a :: b :: w =>
    edge a b • F (a :: w) - edge a b • F (b :: w) +
      signedInternalValue edge (fun v => F (a :: v)) (b :: w)

theorem signedEdgePositions_eval_faces
    (edge : MovingLetter → MovingLetter → ℤ) (right left : MovingLetter → ℤ)
    (F : MovingWord → M) (w : MovingWord) :
    ((signedEdgePositions edge right left w).map fun x => x.1 • F x.2).sum =
      (match w with | [] => 0 | a :: v => left a • F v) +
      signedInternalValue edge F w -
      (match w.getLast? with | none => 0 | some b => right b • F w.dropLast) := by
  induction w generalizing left F with
  | nil => simp [signedEdgePositions, signedInternalValue]
  | cons a w ih =>
    cases w with
    | nil => simp [signedEdgePositions, signedInternalValue, sub_eq_add_neg, add_zsmul]
    | cons b w =>
      simp only [signedEdgePositions, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, signedInternalValue, List.getLast?_cons_cons, List.dropLast_cons_cons]
      rw [ih (edge a) (fun v => F (a :: v))]
      have hn : (b :: w).getLast? ≠ none := by simp
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
      simp only [hc, sub_zsmul]
      abel

theorem restrictPositions_sum
    (P : MovingWord → Prop) (q : List (ℤ × MovingWord))
    (h : ∀ t ∈ q, t.1 ≠ 0 → P t.2)
    (F : {v // P v} → M) (G : MovingWord → M) (hFG : ∀ v, F v = G v.val) :
    ((restrictPositions P q h).map fun x => x.1 • F x.2).sum =
      (q.map fun x => x.1 • G x.2).sum := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have hq : ∀ t ∈ q, t.1 ≠ 0 → P t.2 :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hz : a.1 = 0
    · simp [restrictPositions, List.attach_cons, List.filterMap_map, hz,
        ← ih hq, restrictPositions]
    · simp [restrictPositions, List.attach_cons, List.filterMap_map, hz,
        hFG, ← ih hq, restrictPositions]

end FaceSums

section Parity

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

private def activeInternalDeletions (active : MovingLetter → MovingLetter → Bool) :
    MovingWord → List MovingWord
  | [] | [_] => []
  | a :: b :: w =>
    (if active a b then [a :: w, b :: w] else []) ++
      (activeInternalDeletions active (b :: w)).map (a :: ·)

private theorem activeInternalValue_eq
    (edge : MovingLetter → MovingLetter → ℤ) (active : MovingLetter → MovingLetter → Bool)
    (h : ∀ a b, (edge a b : ZMod 2) = if active a b then 1 else 0)
    (F : MovingWord → M) (w : MovingWord) :
    signedInternalValue edge F w = ((activeInternalDeletions active w).map F).sum := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      simp only [signedInternalValue, activeInternalDeletions, List.map_append, List.sum_append,
        ← Int.cast_smul_eq_zsmul (R := ZMod 2), h, List.map_map]
      rw [ih]
      cases he : active a b
      · simp [Function.comp_def]
      · rw [sub_eq_add_neg, ← neg_one_smul (ZMod 2)]
        have hn : (-1 : ZMod 2) = 1 := by decide
        simp [hn, Function.comp_def]

private theorem firstInternalDeletions_active (c : DeletionPoint) (w : MovingWord) :
    activeInternalDeletions (fun a b => firstInnerOrder c a b == 1) w =
      firstInternalDeletions c w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp [activeInternalDeletions, firstInternalDeletions, ih]

private theorem squaredInternalDeletions_active (c : DeletionPoint) (w : MovingWord) :
    activeInternalDeletions (fun a b => if c = zero then false else paired a b) w =
      (if c = zero then [] else internalDeletions w) := by
  induction w with
  | nil => simp [activeInternalDeletions, internalDeletions]
  | cons a w ih =>
    cases w with
    | nil => simp [activeInternalDeletions, internalDeletions]
    | cons b w =>
      by_cases h : c = zero
      · have he (x y : MovingLetter) : (if c = zero then false else paired x y) = false := ite_eq_left h
        simp only [he, ite_eq_left h] at ih
        simp only [activeInternalDeletions, he, Bool.false_eq_true, ite_false, List.nil_append,
          ih, List.map_nil, ite_eq_left h]
      · simp only [activeInternalDeletions, internalDeletions]
        rw [ih]
        simp [h]

omit [Module (ZMod 2) M] in

private theorem bit_zsmul (n : ℕ) (hn : n = 0 ∨ n = 1) (x : M) :
    (n : ℤ) • x = if n = 1 then x else 0 := by
  rcases hn with rfl | rfl <;> simp

/-- Modulo two the signed first-alphabet differential is the first
deletion list used in the proof of negative-word generation. -/
theorem signedFirstDeletions_mod_two (c : DeletionPoint) (w : {u // firstMovingAdmissible u})
    (F : MovingWord → M) :
    ((signedFirstDeletions c w).map fun x => x.1 • F x.2.val).sum =
      ((firstDeletions c w.val).map F).sum := by
  rw [signedFirstDeletions, restrictPositions_sum _ _ _ _ F (fun _ => rfl)]
  unfold signedFirstPositions firstDeletions
  rw [signedEdgePositions_eval_faces, activeInternalValue_eq _
    (fun a b => firstInnerOrder c a b == 1) (by intro a b; cases c <;> cases a <;> cases b <;> decide),
    firstInternalDeletions_active]
  simp only [List.map_append, List.sum_append]
  have hn (z : M) : -z = z := by
    rw [← neg_one_smul (ZMod 2)]
    have he : (-1 : ZMod 2) = 1 := by decide
    rw [he, one_smul]
  rw [sub_eq_add_neg, hn]
  have hout (a : MovingLetter) (v : MovingWord) :
      (firstOuterOrder c a : ℤ) • F v = ((if firstOuterOrder c a = 1 then [v] else []).map F).sum := by
    rw [bit_zsmul _ (by cases c <;> cases a <;> decide)]
    split <;> simp
  have hright (a : MovingLetter) (v : MovingWord) :
      (firstInnerOrder c a X : ℤ) • F v =
        ((if firstInnerOrder c a X = 1 then [v] else []).map F).sum := by
    rw [bit_zsmul _ (by cases c <;> cases a <;> decide)]
    split <;> simp
  cases w with
  | mk v hv =>
    cases v with
    | nil => simp
    | cons a v =>
      simp only [hout]
      cases (a :: v).getLast? <;> simp only [hright, List.map_nil, List.sum_nil, add_zero]

/-- Modulo two the signed squared differential is the squared deletion
list used in transposition and the block expansion. -/
theorem signedSquaredDeletions_mod_two (c : DeletionPoint) (w : {u // squaredMovingAdmissible u})
    (F : MovingWord → M) :
    ((signedSquaredDeletions c w).map fun x => x.1 • F x.2.val).sum =
      ((squaredDeletions c w.val).map F).sum := by
  rw [signedSquaredDeletions, restrictPositions_sum _ _ _ _ F (fun _ => rfl)]
  unfold signedSquaredPositions squaredDeletions
  rw [signedEdgePositions_eval_faces,
    activeInternalValue_eq _ (fun a b => if c = zero then false else paired a b)
      (by intro a b; cases c <;> cases a <;> cases b <;> decide),
    squaredInternalDeletions_active]
  simp only [List.map_append, List.sum_append]
  have hright (a : MovingLetter) (v : MovingWord) : ((innerOrder c a X : ℤ) : ℤ) • F v = 0 := by
    rw [← Int.cast_smul_eq_zsmul (R := ZMod 2), Int.cast_natCast, rightEndpointOrder_mod_two, zero_smul]
  have hout (a : MovingLetter) (v : MovingWord) :
      (outerOrder c a : ℤ) • F v = ((if outerOrder c a = 1 then [v] else []).map F).sum := by
    rw [bit_zsmul _ (by cases c <;> cases a <;> decide)]
    split <;> simp
  cases w with
  | mk v hv =>
    cases v with
    | nil => simp
    | cons a v =>
      simp only [hout]
      cases (a :: v).getLast? <;> simp only [hright, sub_zero]

end Parity

end EulerFibonacci
