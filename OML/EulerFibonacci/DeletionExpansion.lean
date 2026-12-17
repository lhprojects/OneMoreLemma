import OML.EulerFibonacci.CompleteShuffle
import OML.EulerFibonacci.BlockExpansion
import OML.EulerFibonacci.ShuffleExtension

/-! # Complete deletion as a word expansion, and its terminal shuffle extension -/

namespace EulerFibonacci

open MovingLetter DeletionPoint PolylogDepth.Ratios.Shuffle

private def deletionLabels : List DeletionPoint := [zero, one, negOne]

/-- Enumerate successful deletion strings, retaining multiplicity. -/
def deletionHistories : ℕ → MovingWord → List (List DeletionPoint)
  | 0, u => if u = [] then [[]] else []
  | n + 1, u => deletionLabels.flatMap fun c =>
    (squaredDeletions c u).flatMap fun v => (deletionHistories n v).map (c :: ·)

/-- The complete deletion polynomial represented by its list of terms. -/
def deletionWords (u : MovingWord) : List (List DeletionPoint) := deletionHistories u.length u

private theorem length_of_mem_deletionHistories {n : ℕ} {u : MovingWord} {cs : List DeletionPoint}
    (h : cs ∈ deletionHistories n u) : cs.length = n := by
  induction n generalizing u cs with
  | zero =>
    by_cases hu : u = []
    · have : cs = [] := by simpa [deletionHistories, hu] using h
      simp [this]
    · simp [deletionHistories, hu] at h
  | succ n ih =>
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    simp [ih hq]

private theorem count_cons_map (b c : DeletionPoint) (cs : List DeletionPoint)
    (l : List (List DeletionPoint)) :
    (l.map (b :: ·)).count (c :: cs) = if b = c then l.count cs else 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    by_cases h : b = c
    · subst b
      simp [List.count_cons, ih]
    · simp [ih, h]

private theorem deletionHistories_count (cs : List DeletionPoint) (u : MovingWord) :
    (deletionHistories cs.length u).count cs = completeDeletions cs u := by
  induction cs generalizing u with
  | nil =>
    by_cases h : u = [] <;> simp [deletionHistories, completeDeletions, h]
  | cons c cs ih =>
    rw [List.length_cons, deletionHistories, List.count_flatMap]
    cases c <;>
      simp [deletionLabels, List.count_flatMap, Function.comp_def, count_cons_map, ih,
        completeDeletions]

/-- The basis coefficients of the complete deletion expansion are exactly the
previously defined complete-deletion multiplicities. -/
theorem deletionWords_count (cs : List DeletionPoint) (u : MovingWord) :
    (deletionWords u).count cs = completeDeletions cs u := by
  by_cases h : cs.length = u.length
  · rw [deletionWords, ← h, deletionHistories_count]
  · have h₁ : cs ∉ deletionWords u := fun hm => h (length_of_mem_deletionHistories hm)
    have h₂ : u ∉ operatorWords cs := fun hm => h (length_of_mem_operatorWords hm).symm
    rw [List.count_eq_zero.mpr h₁, completeDeletions_eq_count_operatorWords, List.count_eq_zero.mpr h₂]

theorem length_of_mem_deletionWords {u : MovingWord} {cs : List DeletionPoint}
    (h : cs ∈ deletionWords u) : cs.length = u.length := length_of_mem_deletionHistories h

theorem deletionWords_replicate_X (n : ℕ) :
    deletionWords (List.replicate n X) = [List.replicate n zero] := by
  change deletionHistories (List.replicate n X).length (List.replicate n X) = _
  rw [List.length_replicate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [deletionHistories]
    simp only [deletionLabels, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      squaredDeletions_replicate_X, reduceCtorEq, ite_false, ite_true]
    simp [ih, List.replicate_succ]

private def wordPairs {α : Type*} (l r : List α) : List (α × α) :=
  l.flatMap fun a => r.map (a, ·)

private theorem wordPairs_count {α : Type*} [BEq α] [LawfulBEq α]
    (l r : List α) (a b : α) : (wordPairs l r).count (a, b) = l.count a * r.count b := by
  have h (x : α) : ((r.map (x, ·)).count (a, b)) = if x == a then r.count b else 0 := by
    induction r with
    | nil => simp
    | cons y r ih =>
      by_cases hx : x = a
      · subst x
        rw [List.map_cons, List.count_cons, ih, List.count_cons]
        change (if a == a then r.count b else 0) +
              (if ((a == a) && (y == b)) then 1 else 0) =
            if a == a then r.count b + (if y == b then 1 else 0) else 0
        rw [show (a == a) = true from beq_iff_eq.mpr rfl, Bool.true_and]
        rfl
      · simp [ih, hx]
  induction l with
  | nil => simp [wordPairs]
  | cons x l ih =>
    change (((r.map (x, ·)) ++ wordPairs l r).count (a, b)) = (x :: l).count a * r.count b
    rw [List.count_append, ih, h, List.count_cons]
    by_cases hx : x = a <;> simp [hx, add_mul, add_comm]

private theorem shuffleWordPairs_count (l r : List (List DeletionPoint)) (cs : List DeletionPoint) :
    ((wordPairs l r).flatMap (fun x => shuffles x.1 x.2)).count cs =
      ((complementarySubwords cs).map fun (p, q) => l.count p * r.count q).sum := by
  rw [List.count_flatMap]
  have h : (wordPairs l r).map (List.count cs ∘ fun x => shuffles x.1 x.2) =
      (wordPairs l r).map (fun x => (complementarySubwords cs).count x) := by
    apply List.map_congr_left
    rintro ⟨u, v⟩ _
    exact (complementarySubwords_count cs u v).symm
  rw [h, sum_list_count_flip]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, q⟩ _
  exact wordPairs_count l r p q

/-- Deleting all letters commutes with the shuffle product over the field of
two elements. This is the word-polynomial form of the coefficient identity. -/
theorem deletionWords_shuffle (u v : MovingWord) :
    wordPolynomial ((shuffles u v).flatMap deletionWords) =
      wordPolynomial ((wordPairs (deletionWords u) (deletionWords v)).flatMap
        (fun x => shuffles x.1 x.2)) := by
  ext m
  let cs := FreeMonoid.toList m
  change (wordPolynomial ((shuffles u v).flatMap deletionWords)).coeff (FreeMonoid.ofList cs) =
    (wordPolynomial ((wordPairs (deletionWords u) (deletionWords v)).flatMap
      (fun x => shuffles x.1 x.2))).coeff (FreeMonoid.ofList cs)
  rw [wordPolynomial_coeff, wordPolynomial_coeff, List.count_flatMap, shuffleWordPairs_count]
  simp only [Function.comp_def, deletionWords_count, Nat.cast_list_sum, List.map_map,
    Nat.cast_mul]
  exact completeDeletion_shuffle_coeff cs u v

section Evaluate

variable {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]

private noncomputable def evalDeletionPolynomial (g : List DeletionPoint → C) : WordAlgebra DeletionPoint →ₗ[ZMod 2] C :=
  (MonoidAlgebra.basis (FreeMonoid DeletionPoint) (ZMod 2)).constr (ZMod 2)
    (fun m => g (FreeMonoid.toList m))

private theorem evalDeletionPolynomial_eval (g : List DeletionPoint → C) (l : List (List DeletionPoint)) :
    evalDeletionPolynomial g (wordPolynomial l) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change evalDeletionPolynomial g (wordMonomial w + wordPolynomial l) = g w + (l.map g).sum
    rw [map_add, ih]
    change evalDeletionPolynomial g (MonoidAlgebra.basis _ _ (FreeMonoid.ofList w)) + _ = _
    rw [evalDeletionPolynomial, Module.Basis.constr_basis]
    rfl

/-- Complete deletion followed by evaluation of fixed-word coefficients. -/
def evaluateDeletions (g : List DeletionPoint → C) (u : MovingWord) : C :=
  ((deletionWords u).map g).sum

private theorem sum_map_flatMap {α β V : Type*} [AddMonoid V] (f : α → List β)
    (g : β → V) (l : List α) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Pure-zero shuffle vanishing passes through the complete deletion map. -/
theorem evaluateDeletions_kills_zero_shuffle (g : List DeletionPoint → C)
    (hg : ∀ n : ℕ, 0 < n → ∀ q, shuffleSum g (List.replicate n zero) q = 0)
    {n : ℕ} (hn : 0 < n) (v : MovingWord) :
    shuffleSum (evaluateDeletions g) (List.replicate n X) v = 0 := by
  have h := congrArg (evalDeletionPolynomial g) (deletionWords_shuffle (List.replicate n X) v)
  simp only [evalDeletionPolynomial_eval, sum_map_flatMap, deletionWords_replicate_X,
    wordPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def] at h
  have hh : ((deletionWords v).map (fun q => shuffleSum g (List.replicate n zero) q)).sum = 0 := by
    simp [hg n hn]
  exact h.trans hh

/-- Use the same coefficient functional at one fixed weight and set the
other homogeneous components to zero. -/
private def atWeight {α : Type*} (w : ℕ) (g : List α → C) (u : List α) : C :=
  if u.length = w then g u else 0

omit [Module (ZMod 2) C] in
private theorem shuffleSum_atWeight {α : Type*} (w : ℕ) (g : List α → C) (u v : List α) :
    shuffleSum (atWeight w g) u v =
      if u.length + v.length = w then shuffleSum g u v else 0 := by
  have hl (q : List α) (h : q ∈ shuffles u v) : q.length = u.length + v.length :=
    (perm_of_mem h).length_eq.trans List.length_append
  by_cases h : u.length + v.length = w
  · simp only [h, ite_true]
    unfold shuffleSum
    congr 1
    apply List.map_congr_left
    intro q hq
    simp [atWeight, hl q hq, h]
  · simp only [h, ite_false]
    unfold shuffleSum
    have hm : (shuffles u v).map (atWeight w g) = (shuffles u v).map (fun _ => 0) := by
      apply List.map_congr_left
      intro q hq
      simp [atWeight, hl q hq, h]
    rw [hm]
    simp

omit [Module (ZMod 2) C] in
private theorem evaluateDeletions_atWeight (w : ℕ) (g : List DeletionPoint → C) (u : MovingWord) :
    evaluateDeletions (atWeight w g) u = atWeight w (evaluateDeletions g) u := by
  by_cases h : u.length = w
  · have hm : (deletionWords u).map (atWeight w g) = (deletionWords u).map g := by
      apply List.map_congr_left
      intro q hq
      simp [atWeight, length_of_mem_deletionWords hq, h]
    simp [evaluateDeletions, hm, atWeight, h]
  · have hm : (deletionWords u).map (atWeight w g) =
        (deletionWords u).map (fun _ => 0) := by
      apply List.map_congr_left
      intro q hq
      simp [atWeight, length_of_mem_deletionWords hq, h]
    simp [evaluateDeletions, hm, atWeight, h]

/-- The positive-weight confluence identity extends from admissible words
ending at a negative pole to all words of that weight. The hypotheses on the
two fixed-word functionals are the pure zero value and the shuffle relation
with a positive zero run in that weight. -/
theorem confluence_all_words_of_admissible {w : ℕ}
    (f : BinaryWord → C) (g : List DeletionPoint → C)
    (hbase : ∀ p a, a ≠ X → (p ++ [a]).length = w →
      f ((p ++ [a]).map collapseMovingLetter) = evaluateDeletions g (p ++ [a]))
    (hf0 : f (List.replicate w false) = 0)
    (hg0 : g (List.replicate w zero) = 0)
    (hf : ∀ n : ℕ, 0 < n → ∀ q, n + q.length = w → shuffleSum f (List.replicate n false) q = 0)
    (hg : ∀ n : ℕ, 0 < n → ∀ q, n + q.length = w → shuffleSum g (List.replicate n zero) q = 0)
    (u : MovingWord) (hu : u.length = w) :
    f (u.map collapseMovingLetter) = evaluateDeletions g u := by
  let F : MovingWord → C := fun v => atWeight w f (v.map collapseMovingLetter)
  let G : MovingWord → C := evaluateDeletions (atWeight w g)
  have he : F u = G u := by
    refine eq_of_terminal_run_shuffles X F G ?_ ?_ ?_ ?_ u
    · intro p a ha
      rw [show G (p ++ [a]) = atWeight w (evaluateDeletions g) (p ++ [a]) from
        evaluateDeletions_atWeight w g _]
      by_cases hl : (p ++ [a]).length = w
      · simpa [F, atWeight, hl] using hbase p a ha hl
      · have hl' : p.length + 1 ≠ w := by simpa using hl
        simp [F, atWeight, hl']
    · intro q hq
      have hrep := List.eq_replicate_of_mem hq
      have he (n : ℕ) : F (List.replicate n X) = G (List.replicate n X) := by
        simp only [F, G, List.map_replicate, collapseMovingLetter, evaluateDeletions,
          deletionWords_replicate_X, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          atWeight, List.length_replicate]
        split
        · rename_i h
          rw [h, hf0, hg0]
        · rfl
      rw [hrep]
      exact he _
    · intro p q hp hx
      have hrep := List.eq_replicate_of_mem hx
      have hn : 0 < p.length := List.length_pos_iff.mpr hp
      have hmap : p.map collapseMovingLetter = List.replicate p.length false := by
        conv_lhs => rw [hrep, List.map_replicate, collapseMovingLetter]
      have hq : (q.map collapseMovingLetter).length = q.length := List.length_map _
      change ((shuffles p q).map (fun v => atWeight w f (v.map collapseMovingLetter))).sum = 0
      rw [← Function.comp_def, ← List.map_map,
        PolylogDepth.Specialization.ShuffleBlock.map_shuffles]
      change shuffleSum (atWeight w f) (p.map collapseMovingLetter) (q.map collapseMovingLetter) = 0
      rw [shuffleSum_atWeight, hmap, List.length_replicate, hq]
      split
      · rename_i h
        exact hf p.length hn _ (by simpa using h)
      · rfl
    · intro p q hp hx
      have hkill (n : ℕ) (hn : 0 < n) (r : List DeletionPoint) :
          shuffleSum (atWeight w g) (List.replicate n zero) r = 0 := by
        rw [shuffleSum_atWeight, List.length_replicate]
        split
        · exact hg n hn r ‹_›
        · rfl
      have hn : 0 < p.length := List.length_pos_iff.mpr hp
      have hrep := List.eq_replicate_of_mem hx
      have h := evaluateDeletions_kills_zero_shuffle (atWeight w g) hkill hn q
      rwa [← hrep] at h
  change atWeight w f (u.map collapseMovingLetter) = evaluateDeletions (atWeight w g) u at he
  simpa [evaluateDeletions_atWeight, atWeight, hu] using he

instance : Fintype DeletionPoint :=
  Fintype.ofList deletionLabels (fun c => by cases c <;> simp [deletionLabels])

/-- Evaluating the expansion at a fixed weight is the finite sum over all
strings of that length, with their complete-deletion multiplicities. -/
theorem evaluateDeletions_eq_sum (g : List DeletionPoint → C) (u : MovingWord) :
    evaluateDeletions g u =
      ∑ cs : Fin u.length → DeletionPoint,
        (completeDeletions (List.ofFn cs) u : ZMod 2) • g (List.ofFn cs) := by
  classical
  let words := (Finset.univ : Finset (Fin u.length → DeletionPoint)).image List.ofFn
  have hsub : (deletionWords u).toFinset ⊆ words := by
    intro cs hs
    have hm : cs ∈ deletionWords u := List.mem_toFinset.mp hs
    have hl := length_of_mem_deletionWords hm
    let idx (i : Fin u.length) : DeletionPoint := cs[i.val]'(by rw [hl]; exact i.isLt)
    refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [idx, List.getElem_ofFn]
  have hcount (cs : List DeletionPoint) :
      (@List.count _ instBEqOfDecidableEq cs (deletionWords u) : ℕ) = (deletionWords u).count cs := by
    simp [List.count_eq_countP, Bool.beq_eq_decide_eq]
  unfold evaluateDeletions
  rw [Finset.sum_list_map_count]
  simp only [hcount, Nat.cast_smul_eq_nsmul]
  have hzero (cs : List DeletionPoint) (hc : cs ∉ (deletionWords u).toFinset) :
      (deletionWords u).count cs = 0 :=
    List.count_eq_zero.mpr (fun hm => hc (List.mem_toFinset.mpr hm))
  rw [Finset.sum_subset hsub (fun cs _ hc => by rw [hzero cs hc, zero_nsmul])]
  simp only [words, Finset.sum_image (Set.injOn_of_injective List.ofFn_injective),
    deletionWords_count]


/-- The numerical implication now needs confluence only on words with a
nonzero terminal pole. The pure-zero values and shuffle relations supply the
extension before the two-block specialization. -/
theorem numericalSpanningAt_of_admissible_confluence {w : ℕ} (hw : 0 < w)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (f : BinaryWord → ReducedEuler w) (g : List DeletionPoint → ReducedEuler w)
    (hbase : ∀ p a, a ≠ X → (p ++ [a]).length = w →
      f ((p ++ [a]).map collapseMovingLetter) = evaluateDeletions g (p ++ [a]))
    (hf0 : f (List.replicate w false) = 0)
    (hg0 : g (List.replicate w zero) = 0)
    (hf : ∀ n : ℕ, 0 < n → ∀ q, n + q.length = w → shuffleSum f (List.replicate n false) q = 0)
    (hg : ∀ n : ℕ, 0 < n → ∀ q, n + q.length = w → shuffleSum g (List.replicate n zero) q = 0)
    (hSpan : Submodule.span (ZMod 2) (Set.range (fun q : {q : BinaryWord // q.length = w} => f q.val))
      = ⊤)
    (hDictionary : ∀ family (i : BlockIndex w),
      reducedFamily w family (hMembership family) i = ((rowSources family i.val).map f).sum) :
    NumericalSpanningAt w := by
  refine numericalSpanningAt_of_word_confluence hw hMembership
    (J := Fin w → DeletionPoint) List.ofFn (fun _ => List.length_ofFn) f
    (fun cs => g (List.ofFn cs)) ?_ hSpan hDictionary
  intro u hu
  have he := confluence_all_words_of_admissible f g hbase hf0 hg0 hf hg u hu
  rw [evaluateDeletions_eq_sum] at he
  subst w
  exact he


end Evaluate

end EulerFibonacci
