import OML.EulerFibonacci.HomogeneousBlocks
import OML.EulerFibonacci.Reduction

/-! # From the moving-word coefficient identity to the homogeneous block expansion -/

namespace EulerFibonacci

noncomputable section

open MovingLetter

/-- Setting the moving parameter to one identifies the two negative poles. -/
def collapseMovingLetter : MovingLetter → Bool
  | X => false
  | A | D => true

/-- The basis transpose of the substitution `D ↦ X, A ↦ V+X, X ↦ X`. -/
def specializeTranspose : BinaryWord → List MovingWord
  | [] => [[]]
  | true :: q => (specializeTranspose q).map (A :: ·)
  | false :: q =>
    (specializeTranspose q).map (X :: ·) ++ (specializeTranspose q).map (A :: ·) ++
      (specializeTranspose q).map (D :: ·)

private theorem count_cons_map {α : Type*} [DecidableEq α] (a b : α) (u : List α)
    (l : List (List α)) :
    (l.map (a :: ·)).count (b :: u) = if a = b then l.count u else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    by_cases h : a = b
    · subst b
      simp [List.count_cons, ih]
    · simp [ih, h]

private theorem count_nil_map_cons {α : Type*} [DecidableEq α] (a : α) (l : List (List α)) :
    (l.map (a :: ·)).count [] = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ih]

theorem specializeWordList_count (u : MovingWord) (q : BinaryWord) :
    (specializeWordList u).count q = (specializeTranspose q).count u := by
  induction u generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      cases b <;> simp [specializeTranspose, specializeWordList, count_nil_map_cons]
  | cons a u ih =>
    cases q with
    | nil =>
      cases a <;> simp [specializeTranspose, specializeWordList, count_nil_map_cons]
    | cons b q =>
      cases a <;> cases b <;>
        simp [specializeTranspose, specializeWordList, count_cons_map, ih]

theorem length_of_mem_specializeTranspose {u : MovingWord} {q : BinaryWord}
    (h : u ∈ specializeTranspose q) : u.length = q.length := by
  induction q generalizing u with
  | nil =>
    have : u = [] := by simpa [specializeTranspose] using h
    simp [this]
  | cons b q ih =>
    cases b with
    | true =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      rw [List.length_cons, List.length_cons, ih hv]
    | false =>
      simp only [specializeTranspose, List.mem_append] at h
      rcases h with (h | h) | h <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h <;>
        rw [List.length_cons, List.length_cons, ih hv]

variable {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]

/-- Pulling a fixed-word functional back by pole collision, then applying the
transpose of the two-block substitution, recovers that functional. -/
theorem sum_specializeTranspose_collapse (f : BinaryWord → C) (q : BinaryWord) :
    ((specializeTranspose q).map (fun u => f (u.map collapseMovingLetter))).sum = f q := by
  induction q generalizing f with
  | nil => simp [specializeTranspose]
  | cons b q ih =>
    cases b with
    | true => simpa [specializeTranspose, List.map_map, Function.comp_def, collapseMovingLetter]
        using ih (fun q => f (true :: q))
    | false =>
      have hX := ih (fun q => f (false :: q))
      have hV := ih (fun q => f (true :: q))
      simp only [specializeTranspose, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_cons, collapseMovingLetter, hX, hV]
      rw [add_assoc, ZModModule.add_self, add_zero]

private theorem specializeWordAlgebra_coeff (l : List MovingWord) (q : BinaryWord) :
    (specializeWordAlgebra (wordPolynomial l)).coeff (FreeMonoid.ofList q) =
      (((specializeTranspose q).map (fun u => l.count u)).sum : ZMod 2) := by
  rw [specializeWordAlgebra_wordPolynomial, wordPolynomial_coeff, List.count_flatMap]
  simp only [Function.comp_def, specializeWordList_count]
  exact congrArg (fun n : ℕ => (n : ZMod 2)) (sum_list_count_flip (specializeTranspose q) l)

private def wordCoeff (q : BinaryWord) : WordAlgebra Bool →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lapply (FreeMonoid.ofList q) ∘ₗ (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

private theorem wordCoeff_apply (q : BinaryWord) (p : WordAlgebra Bool) :
    wordCoeff q p = p.coeff (FreeMonoid.ofList q) := rfl

/-- The specialized expansion of each operator string can be combined with
the all-word confluence identity to obtain one module-valued block expansion. -/
theorem exists_blockExpansion_of_confluence {J : Type*} [Fintype J] (w : ℕ)
    (seq : J → List DeletionPoint) (hseq : ∀ j, (seq j).length = w)
    (f : BinaryWord → C) (g : J → C)
    (hConfluence : ∀ u : MovingWord, u.length = w →
      f (u.map collapseMovingLetter) = ∑ j, (completeDeletions (seq j) u : ZMod 2) • g j) :
    ∃ coeff : BlockIndex w → C, ∀ q : BinaryWord, q.length = w →
      f q = ∑ t, ((blockWords t.val).count q : ZMod 2) • coeff t := by
  classical
  have hex (j : J) : ∃ a : BlockIndex w → ZMod 2,
      ∑ t, a t • blockProduct t.val =
        specializeWordAlgebra (wordPolynomial (operatorWords (seq j))) := by
    rw [← hseq j]
    exact specialize_operatorWords_exists_coeff (seq j)
  choose a ha using hex
  refine ⟨fun t => ∑ j, a j t • g j, ?_⟩
  intro q hq
  have hpush (j : J) :
      (((specializeTranspose q).map (completeDeletions (seq j))).sum : ZMod 2) =
        ∑ t, a j t * ((blockWords t.val).count q : ZMod 2) := by
    have hh := congrArg (wordCoeff q) (ha j)
    simp only [map_sum, map_smul, smul_eq_mul, wordCoeff_apply, blockProduct, wordPolynomial_coeff,
      specializeWordAlgebra_coeff] at hh
    have hc : completeDeletions (seq j) = fun u => (operatorWords (seq j)).count u :=
      funext (completeDeletions_eq_count_operatorWords (seq j))
    rw [hc]
    exact hh.symm
  have hsum (l : List MovingWord) (hl : ∀ u ∈ l, u.length = w) :
      (l.map (fun u => f (u.map collapseMovingLetter))).sum =
        ∑ j, ((l.map (completeDeletions (seq j))).sum : ZMod 2) • g j := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons, List.sum_cons, hConfluence u (hl u (by simp)),
        ih (fun v hv => hl v (by simp [hv]))]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  calc
    f q = ((specializeTranspose q).map (fun u => f (u.map collapseMovingLetter))).sum :=
      (sum_specializeTranspose_collapse f q).symm
    _ = ∑ j, (((specializeTranspose q).map (completeDeletions (seq j))).sum : ZMod 2) • g j :=
      hsum _ (fun u hu => (length_of_mem_specializeTranspose hu).trans hq)
    _ = ∑ t, ((blockWords t.val).count q : ZMod 2) • (∑ j, a j t • g j) := by
      simp only [hpush, Finset.sum_smul, Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_smul, ← mul_smul, mul_comm]

/-- Source coefficients for a numerical row after transposing the corresponding
letter substitution. For the weak row the projection requires a final `V` in
the source word. -/
def rowSources (family : Family) (s : List Bool) : List BinaryWord :=
  match family with
  | .negative => [rowWord s]
  | .half => weakWords (rowWord s)
  | .weakNegative => (halfWords (rowWord s)).filter fun q => q.getLast? == some true

private theorem length_of_mem_rowSources {family : Family} {q : BinaryWord} {s : List Bool}
    (h : q ∈ rowSources family s) : q.length = blockWeight s := by
  cases family with
  | negative =>
    have : q = rowWord s := List.mem_singleton.mp h
    exact (congrArg List.length this).trans (rowWord_length s)
  | half => exact (length_of_mem_weakWords h).trans (rowWord_length s)
  | weakNegative => exact (length_of_mem_halfWords (List.mem_filter.mp h).1).trans (rowWord_length s)

private theorem sum_count_filter {α : Type*} [BEq α] [LawfulBEq α] (p : α → Bool) (l r : List α) :
    (r.map (fun q => (l.filter p).count q)).sum =
      ((r.filter p).map (fun q => l.count q)).sum := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    by_cases h : p q
    · simp [List.count_filter h, h, ih]
    · have hq : (l.filter p).count q = 0 :=
        List.count_eq_zero.mpr (fun hm => h (List.mem_filter.mp hm).2)
      simp [hq, h, ih]

/-- The entries of all three matrices count the occurrences of source words,
after transposing the substitution at the row. -/
theorem familyMatrix_entry_sum_sources (w : ℕ) (family : Family) (s t : BlockIndex w) :
    familyMatrix w family s t =
      (((rowSources family s.val).map (fun q => (blockWords t.val).count q)).sum : ZMod 2) := by
  cases family with
  | negative => simp [familyMatrix, strictMatrix, strictEntry, rowSources]
  | half =>
    simp only [familyMatrix, halfMatrix, halfEntry, rowSources, List.count_flatMap,
      Function.comp_def, halfWords_count_eq_weakWords_count]
    exact congrArg (fun n : ℕ => (n : ZMod 2)) (sum_list_count_flip _ _)
  | weakNegative =>
    simp only [familyMatrix, weakMatrix, weakEntry, rowSources, List.count_flatMap,
      Function.comp_def, ← halfWords_count_eq_weakWords_count]
    congr 1
    rw [sum_list_count_flip (halfWords (rowWord s.val)), sum_count_filter]

/-- A homogeneous block expansion of a coefficient functional gives the three
matrix rows after the prescribed substitutions. -/
theorem sum_rowSources_eq_matrixRows (w : ℕ) (f : BinaryWord → C) (coeff : BlockIndex w → C)
    (hBlock : ∀ q, q.length = w → f q = ∑ t, ((blockWords t.val).count q : ZMod 2) • coeff t)
    (family : Family) (i : BlockIndex w) :
    ((rowSources family i.val).map f).sum = matrixRows (familyMatrix w family) coeff i := by
  have hsum (l : List BinaryWord) (hl : ∀ q ∈ l, q.length = w) :
      (l.map f).sum = ∑ t, ((l.map (fun q => (blockWords t.val).count q)).sum : ZMod 2) • coeff t := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, List.sum_cons, hBlock q (hl q (by simp)), ih (fun v hv => hl v (by simp [hv]))]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  rw [hsum _ (fun q hq => (length_of_mem_rowSources hq).trans i.property), matrixRows]
  apply Finset.sum_congr rfl
  intro t _
  rw [familyMatrix_entry_sum_sources]

/-- If all fixed negative word coefficients of a weight span a space, the
coefficients of any homogeneous block expansion also span it. -/
theorem span_blockCoefficients_eq_top {w : ℕ} (f : BinaryWord → C) (coeff : BlockIndex w → C)
    (hBlock : ∀ q, q.length = w → f q = ∑ t, ((blockWords t.val).count q : ZMod 2) • coeff t)
    (hSpan : Submodule.span (ZMod 2) (Set.range (fun q : {q : BinaryWord // q.length = w} => f q.val))
      = ⊤) :
    Submodule.span (ZMod 2) (Set.range coeff) = ⊤ := by
  apply top_unique
  rw [← hSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨q, rfl⟩
  change f q.val ∈ Submodule.span (ZMod 2) (Set.range coeff)
  rw [hBlock _ q.property]
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨t, rfl⟩))

/-- The numerical spanning result follows from all-word confluence, the
negative-word spanning result, and the three numerical substitution identities. -/
theorem numericalSpanningAt_of_word_confluence {J : Type*} [Fintype J] {w : ℕ} (hw : 0 < w)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (seq : J → List DeletionPoint) (hseq : ∀ j, (seq j).length = w)
    (f : BinaryWord → ReducedEuler w) (g : J → ReducedEuler w)
    (hConfluence : ∀ u : MovingWord, u.length = w →
      f (u.map collapseMovingLetter) = ∑ j, (completeDeletions (seq j) u : ZMod 2) • g j)
    (hSpan : Submodule.span (ZMod 2) (Set.range (fun q : {q : BinaryWord // q.length = w} => f q.val))
      = ⊤)
    (hDictionary : ∀ family (i : BlockIndex w),
      reducedFamily w family (hMembership family) i = ((rowSources family i.val).map f).sum) :
    NumericalSpanningAt w := by
  obtain ⟨coeff, hBlock⟩ := exists_blockExpansion_of_confluence w seq hseq f g hConfluence
  apply numericalSpanningAt_of_block_rows hw hMembership coeff
    (span_blockCoefficients_eq_top f coeff hBlock hSpan)
  intro family
  funext i
  exact (hDictionary family i).trans (sum_rowSources_eq_matrixRows w f coeff hBlock family i)


end

end EulerFibonacci
