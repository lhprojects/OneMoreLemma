import OML.EulerFibonacci.StrictRowReduction
import OML.EulerFibonacci.WeakRows

/-! # The merged weak row and the final-letter projection -/

namespace EulerFibonacci

noncomputable section

private def lastTrue (q : BinaryWord) : Bool := q.getLast? == some true

private def acceptedWords (q : BinaryWord) : List BinaryWord :=
  (halfWords q).filter lastTrue

private theorem halfWords_false_prefix (n : ℕ) (q : BinaryWord) :
    halfWords (List.replicate n false ++ q) =
      (halfWords q).map (fun v => List.replicate n false ++ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change (halfWords (List.replicate n false ++ q)).map (false :: ·) = _
    rw [ih, List.map_map]
    congr 1

private theorem filter_lastTrue_prefix (r : BinaryWord) (l : List BinaryWord)
    (hn : ∀ q ∈ l, q ≠ []) :
    (l.map (r ++ ·)).filter lastTrue = (l.filter lastTrue).map (r ++ ·) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have he : lastTrue (r ++ q) = lastTrue q := by
      unfold lastTrue
      rw [List.getLast?_append_of_ne_nil _ (hn q List.mem_cons_self)]
    have ht := ih (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.filter_cons, he, ht]
    split <;> rfl

private theorem acceptedWords_false_prefix (n : ℕ) {q : BinaryWord} (hq : q ≠ []) :
    acceptedWords (List.replicate n false ++ q) =
      (acceptedWords q).map (fun v => List.replicate n false ++ v) := by
  unfold acceptedWords
  rw [halfWords_false_prefix]
  exact filter_lastTrue_prefix _ _ (fun v hv hv' =>
    hq (List.length_eq_zero_iff.mp (by simpa [hv'] using (length_of_mem_halfWords hv).symm)))

private theorem acceptedWords_true_cons {q : BinaryWord} (hq : q ≠ []) :
    acceptedWords (true :: q) =
      (acceptedWords q).map (false :: ·) ++ (acceptedWords q).map (true :: ·) := by
  have hn (r : BinaryWord) (hr : r ∈ halfWords q) : r ≠ [] := by
    intro he
    exact hq (List.length_eq_zero_iff.mp (by simpa [he] using (length_of_mem_halfWords hr).symm))
  unfold acceptedWords
  change (((halfWords q).map (false :: ·)) ++ ((halfWords q).map (true :: ·))).filter lastTrue = _
  rw [List.filter_append]
  exact congrArg₂ List.append (filter_lastTrue_prefix [false] _ hn) (filter_lastTrue_prefix [true] _ hn)

private theorem binaryCompositionWord_cons (a : ℕ+) (t : List ℕ+) :
    binaryCompositionWord (a :: t) =
      List.replicate ((a : ℕ) - 1) false ++ true :: binaryCompositionWord t := by
  simp only [binaryCompositionWord, List.flatMap_cons, List.append_assoc, List.singleton_append]

private theorem binaryCompositionWord_cons_ne_nil (a : ℕ+) (t : List ℕ+) :
    binaryCompositionWord (a :: t) ≠ [] := by
  rw [binaryCompositionWord_cons]
  simp

private theorem acceptedWords_one_part (a : ℕ+) :
    acceptedWords (binaryCompositionWord [a]) = [binaryCompositionWord [a]] := by
  rw [binaryCompositionWord_cons, acceptedWords_false_prefix _ (by simp [binaryCompositionWord])]
  have h : acceptedWords [true] = [[true]] := rfl
  rw [show binaryCompositionWord [] = [] from rfl, h]
  rfl

private theorem replicate_merge (a b : ℕ+) :
    List.replicate (((a + b : ℕ+) : ℕ) - 1) false =
      List.replicate ((a : ℕ) - 1) false ++ false :: List.replicate ((b : ℕ) - 1) false := by
  have ha := a.pos
  have hb := b.pos
  rw [show (((a + b : ℕ+) : ℕ) - 1) = ((a : ℕ) - 1) + (((b : ℕ) - 1) + 1) by
    rw [PNat.add_coe]; omega, List.replicate_add, List.replicate_succ]

/-- Merging a comma replaces the corresponding nonterminal negative
letter by zero. The terminal negative letter survives every merger. -/
theorem coarsenFrom_words_perm (a : ℕ+) (t : List ℕ+) :
    ((coarsenFrom a t).map binaryCompositionWord).Perm (acceptedWords (binaryCompositionWord (a :: t))) := by
  induction t generalizing a with
  | nil => rw [acceptedWords_one_part]; rfl
  | cons b t ih =>
    let q := binaryCompositionWord (b :: t)
    let r := List.replicate ((a : ℕ) - 1) false
    have hq : q ≠ [] := binaryCompositionWord_cons_ne_nil b t
    have hmerge : binaryCompositionWord ((a + b) :: t) = r ++ false :: q := by
      rw [binaryCompositionWord_cons, replicate_merge, List.append_assoc, List.cons_append]
      unfold q r
      rw [binaryCompositionWord_cons]
    have h₀ : acceptedWords (r ++ false :: q) = (acceptedWords q).map (fun v => r ++ false :: v) := by
      change acceptedWords (List.replicate ((a : ℕ) - 1) false ++ false :: q) = _
      rw [show List.replicate ((a : ℕ) - 1) false ++ false :: q =
          List.replicate (((a : ℕ) - 1) + 1) false ++ q by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append],
        acceptedWords_false_prefix _ hq]
      simp only [r, List.replicate_succ', List.append_assoc, List.singleton_append]
    have h₁ : acceptedWords (r ++ true :: q) =
        (acceptedWords q).map (fun v => r ++ false :: v) ++
          (acceptedWords q).map (fun v => r ++ true :: v) := by
      rw [acceptedWords_false_prefix _ (by simp), acceptedWords_true_cons hq, List.map_append,
        List.map_map, List.map_map]
      rfl
    have hkeep := (ih b).map (fun v => r ++ true :: v)
    rw [List.map_map] at hkeep
    have hmerge' := ih (a + b)
    rw [hmerge, h₀] at hmerge'
    rw [coarsenFrom, List.map_append, List.map_map, binaryCompositionWord_cons a (b :: t)]
    change (((coarsenFrom b t).map (fun v => binaryCompositionWord (a :: v))) ++
      (coarsenFrom (a + b) t).map binaryCompositionWord).Perm (acceptedWords (r ++ true :: q))
    simp only [binaryCompositionWord_cons a]
    rw [h₁]
    exact (hkeep.append hmerge').trans List.perm_append_comm

set_option maxHeartbeats 1000000 in
/-- The weak numerical family has the weak row of the coefficient matrix. -/
theorem reducedFamily_weakNegative_eq_row {w : ℕ} (hw : 0 < w) (i : BlockIndex w)
    (h : familySpan w .weakNegative ≤ eulerModule w) :
    reducedFamily w .weakNegative h i =
      ((rowSources .weakNegative i.val).map (reducedNegativeWord w hw)).sum := by
  let s := (blockIndexEquiv w) i
  have hne : s.val ≠ [] := by
    intro he
    have hs := s.property.1
    simp [he] at hs
    omega
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have hweight := s.property.1
  rw [ht, List.map_cons, List.sum_cons] at hweight
  have hcode : binaryCompositionWord (a :: t) = rowWord i.val := by
    rw [← ht]
    exact binaryCompositionWord_decode i.val
  let l := coarsenFrom a t
  let mem (v : List ℕ+) (hv : v ∈ l) : strictValue (-1) v ∈ eulerModule w := by
    have hm := strictValue_negative_mem_eulerModule v (mem_coarsenFrom_ne_nil hv)
    rwa [mem_coarsenFrom_weight hv, hweight] at hm
  let y (v : {v : List ℕ+ // v ∈ l}) : eulerModule w :=
    ⟨strictValue (-1) v.val, mem v.val v.property⟩
  let ys : List (eulerModule w) := l.attach.map y
  have he : reducedFamily w .weakNegative h i = reduceEuler w ys.sum := by
    unfold reducedFamily
    apply congrArg (reduceEuler w)
    apply Subtype.ext
    change weakValue (-1) s.val = (eulerModule w).subtype ys.sum
    rw [ht, weakValue_negative_eq_sum_coarsen, map_list_sum]
    simp only [ys, List.map_map, Function.comp_def, Submodule.subtype_apply, y,
      List.attach_map_val, l]
  have hc (v : {v : List ℕ+ // v ∈ l}) :
      reduceEuler w (y v) = reducedNegativeWord w hw (binaryCompositionWord v.val) :=
    reduce_strictValue_negative hw v.val (mem_coarsenFrom_ne_nil v.property)
      ((mem_coarsenFrom_weight v.property).trans hweight) _
  have hz : ys.map (reduceEuler w) =
      (l.map binaryCompositionWord).map (reducedNegativeWord w hw) := by
    simp only [ys, List.map_map, Function.comp_def]
    calc
      _ = l.attach.map (fun v => reducedNegativeWord w hw (binaryCompositionWord v.val)) :=
        List.map_congr_left (fun v _ => hc v)
      _ = _ := List.attach_map_val (l := l) (f := fun v => reducedNegativeWord w hw (binaryCompositionWord v))
  have hp := (coarsenFrom_words_perm a t).map (reducedNegativeWord w hw)
  rw [hcode] at hp
  rw [he, map_list_sum, hz]
  exact hp.sum_eq

/-- The arithmetic and matrix arguments give the numerical theorem once
the two analytic confluence consequences in this weight are available. -/
theorem numericalSpanningAt_of_analytic_confluence {w : ℕ} (hw : 0 < w)
    (hSquared : ∀ p a, a ≠ MovingLetter.X → (p ++ [a]).length = w →
      reducedNegativeWord w hw ((p ++ [a]).map collapseMovingLetter) =
        evaluateDeletions (reducedFixedValue w hw) (p ++ [a]))
    (hNegative : Submodule.span (ZMod 2)
      (Set.range (fun q : {q : BinaryWord // q.length = w} => reducedNegativeWord w hw q.val)) = ⊤) :
    NumericalSpanningAt w := by
  let hmem (family : Family) : familySpan w family ≤ eulerModule w :=
    match family with
    | .half => halfFamilySpan_le hw
    | .negative => negativeFamilySpan_le hw
    | .weakNegative => weakNegativeFamilySpan_le hw
  refine numericalSpanningAt_of_squared_confluence hw hmem hSquared hNegative ?_
  intro family i
  cases family
  · exact reducedFamily_half_eq_row hw i _
  · exact reducedFamily_negative_eq_row hw i _
  · exact reducedFamily_weakNegative_eq_row hw i _

end

end EulerFibonacci
