import OML.Zlobin2.Ideal
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Abel

namespace Zlobin2

/-- Commutativity of the enumeration, with multiplicities. -/
theorem products_perm_comm (merge : Option (α → α → α))
    (hm : ∀ f ∈ merge, ∀ a b, f a b = f b a) (u v : List α) :
    (products merge u v).Perm (products merge v u) := by
  cases u with
  | nil => cases v <;> simp [products.eq_1, products_nil_right]
  | cons a u =>
    cases v with
    | nil => simp [products.eq_1, products_nil_right]
    | cons b v =>
      have hl := (products_perm_comm merge hm u (b :: v)).map (a :: ·)
      have hr := (products_perm_comm merge hm (a :: u) v).map (b :: ·)
      have hjoin : (mergedTerms merge a b (products merge u v)).Perm
          (mergedTerms merge b a (products merge v u)) := by
        cases merge with
        | none => simp [mergedTerms]
        | some f =>
          simp only [mergedTerms, hm f (by simp) a b]
          exact (products_perm_comm (some f) hm u v).map _
      rw [products_cons, products_cons]
      apply List.Perm.trans ((hl.append hr).append hjoin)
      exact List.perm_append_comm.append_right _
termination_by u.length + v.length

theorem shuffle_perm_comm (u v : List α) : (shuffle u v).Perm (shuffle v u) :=
  products_perm_comm none (by simp) u v

private theorem shuffle_cons_cons (a : α) (u : List α) (b : α) (v : List α) :
    shuffle (a :: u) (b :: v) =
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) := by
  simp [products_cons, mergedTerms]

private def shuffleThree (u v w : List α) : List (List α) :=
  (shuffle u v).flatMap (shuffle · w)

private theorem flatMap_shuffle_cons (words : List (List α)) (a b : α) (v : List α) :
    ((words.map (a :: ·)).flatMap (shuffle · (b :: v))).Perm
      ((words.flatMap (shuffle · (b :: v))).map (a :: ·) ++
        ((words.map (a :: ·)).flatMap (shuffle · v)).map (b :: ·)) := by
  simp only [List.flatMap_map]
  have h : ∀ l ∈ words, (shuffle (a :: l) (b :: v)).Perm
      ((shuffle l (b :: v)).map (a :: ·) ++ (shuffle (a :: l) v).map (b :: ·)) := by
    intro l _
    rw [shuffle_cons_cons]
  refine (List.Perm.flatMap_left words h).trans ?_
  simpa only [List.flatMap_map, List.map_flatMap, Function.comp_def] using
    (List.flatMap_append_perm words
      (fun l => (shuffle l (b :: v)).map (a :: ·))
      (fun l => (shuffle (a :: l) v).map (b :: ·))).symm

private theorem shuffleThree_cons (a b c : α) (u v w : List α) :
    (shuffleThree (a :: u) (b :: v) (c :: w)).Perm
      ((shuffleThree u (b :: v) (c :: w)).map (a :: ·) ++
        (shuffleThree (a :: u) v (c :: w)).map (b :: ·) ++
        (shuffleThree (a :: u) (b :: v) w).map (c :: ·)) := by
  simp only [shuffleThree, shuffle_cons_cons a u b v, List.flatMap_append, List.map_append]
  apply List.Perm.trans
    ((flatMap_shuffle_cons (shuffle u (b :: v)) a c w).append
      (flatMap_shuffle_cons (shuffle (a :: u) v) b c w))
  simpa only [List.append_assoc] using
    (List.perm_append_comm.append_right
      ((((shuffle (a :: u) v).map (b :: ·)).flatMap (shuffle · w)).map (c :: ·))).append_left
      (((shuffle u (b :: v)).flatMap (shuffle · (c :: w))).map (a :: ·))

@[simp] theorem shuffle_nil_right (w : List α) : shuffle w [] = [w] := by
  cases w <;> simp [products.eq_1, products_nil_right]

private theorem flatMap_shuffle_nil (ws : List (List α)) :
    ws.flatMap (shuffle · []) = ws := by
  induction ws with
  | nil => rfl
  | cons a ws _ => simp

private theorem shuffleThree_reverse (u v w : List α) :
    (shuffleThree u v w).Perm (shuffleThree w v u) := by
  cases u with
  | nil =>
    simpa [shuffleThree, products.eq_1, flatMap_shuffle_nil] using shuffle_perm_comm v w
  | cons a u =>
    cases v with
    | nil => simpa [shuffleThree, products.eq_1] using shuffle_perm_comm (a :: u) w
    | cons b v =>
      cases w with
      | nil =>
        simpa [shuffleThree, products.eq_1, flatMap_shuffle_nil] using shuffle_perm_comm (a :: u) (b :: v)
      | cons c w =>
        apply (shuffleThree_cons a b c u v w).trans
        apply List.Perm.trans _ (shuffleThree_cons c b a w v u).symm
        have ha := (shuffleThree_reverse u (b :: v) (c :: w)).map (a :: ·)
        have hb := (shuffleThree_reverse (a :: u) v (c :: w)).map (b :: ·)
        have hc := (shuffleThree_reverse (a :: u) (b :: v) w).map (c :: ·)
        apply ((ha.append hb).append hc).trans
        exact List.Perm.trans (List.perm_append_comm) (by
          rw [List.append_assoc]
          exact List.perm_append_comm.append_left _)
termination_by u.length + v.length + w.length

/-- Associativity of shuffle on words with multiplicities, before linear extension. -/
theorem shuffle_perm_assoc (u v w : List α) :
    ((shuffle u v).flatMap (shuffle · w)).Perm ((shuffle v w).flatMap (shuffle u ·)) := by
  apply (shuffleThree_reverse u v w).trans
  exact (shuffle_perm_comm w v).flatMap (fun x _ =>
    shuffle_perm_comm x u)

@[simp] theorem shuffleProduct_basis (u v : Word) :
    shuffleProduct (basis u) (basis v) = wordSum (shuffle u v) := by
  simp [shuffleProduct, basis]

theorem shuffleProduct_comm (x y : WordSpace) :
    shuffleProduct x y = shuffleProduct y x := by
  have he : shuffleProduct = shuffleProduct.flip := by
    apply Finsupp.lhom_ext
    intro u a
    apply Finsupp.lhom_ext
    intro v b
    simp only [LinearMap.flip_apply, shuffleProduct, Finsupp.linearCombination_single,
      LinearMap.smul_apply]
    have h : wordSum (shuffle u v) = wordSum (shuffle v u) :=
      ((shuffle_perm_comm u v).map basis).sum_eq
    rw [h, smul_comm a b]
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

private theorem shuffleProduct_flatMap_left (us : List Word) (v : Word) :
    shuffleProduct (wordSum us) (basis v) = wordSum (us.flatMap (shuffle · v)) := by
  induction us with
  | nil => simp [wordSum]
  | cons a us ih =>
    change shuffleProduct (basis a + wordSum us) (basis v) = _
    rw [map_add, LinearMap.add_apply, shuffleProduct_basis, ih, List.flatMap_cons]
    simp [wordSum]

private theorem shuffleProduct_flatMap_right (u : Word) (vs : List Word) :
    shuffleProduct (basis u) (wordSum vs) = wordSum (vs.flatMap (shuffle u ·)) := by
  induction vs with
  | nil => simp [wordSum]
  | cons a vs ih =>
    change shuffleProduct (basis u) (basis a + wordSum vs) = _
    rw [map_add, shuffleProduct_basis, ih, List.flatMap_cons]
    simp [wordSum]

theorem shuffleProduct_basis_assoc (u v w : Word) :
    shuffleProduct (shuffleProduct (basis u) (basis v)) (basis w) =
      shuffleProduct (basis u) (shuffleProduct (basis v) (basis w)) := by
  rw [shuffleProduct_basis, shuffleProduct_basis, shuffleProduct_flatMap_left,
    shuffleProduct_flatMap_right]
  exact ((shuffle_perm_assoc u v w).map basis).sum_eq

private theorem single_eq_smul_basis (w : Word) (c : ℚ) :
    Finsupp.single w c = c • basis w := by simp [basis, Finsupp.smul_single]

theorem shuffleProduct_assoc (x y z : WordSpace) :
    shuffleProduct (shuffleProduct x y) z = shuffleProduct x (shuffleProduct y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single u a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single v b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | single w c =>
        simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply, shuffleProduct_basis_assoc]

@[simp] theorem shuffleProduct_one_left (p : WordSpace) :
    shuffleProduct (basis []) p = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single w c =>
    simp [single_eq_smul_basis, products.eq_1, wordSum]

@[simp] theorem shuffleProduct_one_right (p : WordSpace) :
    shuffleProduct p (basis []) = p := by
  rw [shuffleProduct_comm, shuffleProduct_one_left]

private theorem valid_end_tail (a : Letter) (w : Word)
    (h : (a :: w) = [] ∨ EndsInSign (a :: w)) : w = [] ∨ EndsInSign w := by
  rcases h with he | he
  · contradiction
  · cases he with
    | last => exact Or.inl rfl
    | cons _ ht => exact Or.inr ht

private theorem valid_end_shuffle (u v w : Word)
    (hu : u = [] ∨ EndsInSign u) (hv : v = [] ∨ EndsInSign v) (hw : w ∈ shuffle u v) :
    w = [] ∨ EndsInSign w := by
  cases u with
  | nil => simpa [products.eq_1] using (show w = v from by simpa [products.eq_1] using hw) ▸ hv
  | cons a u =>
    cases v with
    | nil =>
      have he : w = a :: u := by simpa using hw
      exact he ▸ hu
    | cons b v =>
      rw [shuffle_cons_cons] at hw
      rcases List.mem_append.mp hw with hh | hh
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
        obtain he | he := valid_end_shuffle u (b :: v) t (valid_end_tail _ _ hu) hv ht
        · have hl := shuffle_length u (b :: v) t ht
          simp [he] at hl
        · exact Or.inr (.cons _ he)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
        obtain he | he := valid_end_shuffle (a :: u) v t hu (valid_end_tail _ _ hv) ht
        · have hl := shuffle_length (a :: u) v t ht
          simp [he] at hl
          omega
        · exact Or.inr (.cons _ he)
termination_by u.length + v.length

theorem shuffle_valid_end (u v w : Word)
    (hu : u = [] ∨ EndsInSign u) (hv : v = [] ∨ EndsInSign v) (hw : w ∈ shuffle u v) :
    w = [] ∨ EndsInSign w := valid_end_shuffle u v w hu hv hw

theorem admissible_shuffle_word (u v w : Word)
    (hu : u = [] ∨ AdmissibleWord u) (hv : v = [] ∨ AdmissibleWord v) (hw : w ∈ shuffle u v) :
    w = [] ∨ AdmissibleWord w := by
  have he := valid_end_shuffle u v w (hu.imp id And.left) (hv.imp id And.left) hw
  refine he.imp id (fun h => ⟨h, ?_⟩)
  rcases hu with rfl | hu
  · have hh : w = v := by simpa [products.eq_1] using hw
    subst w
    rcases hv with rfl | hv
    · simp
    · exact hv.2
  rcases hv with rfl | hv
  · have hh : w = u := by simpa using hw
    exact hh ▸ hu.2
  cases u with
  | nil => exact (by have := hu.1; contradiction)
  | cons a u =>
    cases v with
    | nil => exact (by have := hv.1; contradiction)
    | cons b v =>
      rw [shuffle_cons_cons] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        exact hu.2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        exact hv.2

theorem wordSum_mem_admissible (ws : List Word)
    (h : ∀ w ∈ ws, w = [] ∨ AdmissibleWord w) : wordSum ws ∈ admissibleSpace := by
  induction ws with
  | nil => simp [wordSum]
  | cons w ws ih =>
    change basis w + wordSum ws ∈ admissibleSpace
    exact admissibleSpace.add_mem
      (Submodule.subset_span ⟨w, h w (by simp), rfl⟩) (ih (fun t ht => h t (by simp [ht])))

private theorem mergeBlock_ne_divergent (a b : Block) : mergeBlock a b ≠ (0, false) := by
  intro h
  have he := congrArg Prod.fst h
  change a.1 + b.1 + 1 = 0 at he
  omega

theorem admissible_stuffle_word (u v t : List Block)
    (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) (ht : t ∈ stuffle u v) :
    AdmissibleBlocks t := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => contradiction
    | cons b v =>
      change t ∈ products (some mergeBlock) (a :: u) (b :: v) at ht
      rw [products_cons] at ht
      simp only [mergedTerms, List.mem_append, List.mem_map] at ht
      rcases ht with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
      · exact hu
      · exact hv
      · exact mergeBlock_ne_divergent a b

theorem admissible_comparison (u v : List Block) (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) :
    comparison u v ∈ admissibleSpace := by
  apply admissibleSpace.sub_mem
  · apply wordSum_mem_admissible
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    exact Or.inr ((admissible_encode_iff t).mpr (admissible_stuffle_word u v t hu hv ht))
  · apply wordSum_mem_admissible
    intro w hw
    exact admissible_shuffle_word _ _ _ (Or.inr ((admissible_encode_iff u).mpr hu))
      (Or.inr ((admissible_encode_iff v).mpr hv)) hw

theorem admissible_mixedComparison (v : List Block) (hv : AdmissibleBlocks v) :
    comparison divergentBlock v ∈ admissibleSpace := by
  have hwe := (admissible_encode_iff v).mpr hv
  cases v with
  | nil => contradiction
  | cons b v =>
    have hterms :
        (stuffle divergentBlock (b :: v)).map encode =
          encode ((0, false) :: b :: v) ::
            (((stuffle divergentBlock v).map (b :: ·) ++
              ((stuffle [] v).map (mergeBlock (0, false) b :: ·))).map encode) := by
      simp [products_cons, products.eq_1, mergedTerms]
    have hstuffle :
        wordSum ((((stuffle divergentBlock v).map (b :: ·) ++
          ((stuffle [] v).map (mergeBlock (0, false) b :: ·))).map encode)) ∈ admissibleSpace := by
      apply wordSum_mem_admissible
      intro w hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
        exact Or.inr ((admissible_encode_iff _).mpr hv)
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
        exact Or.inr ((admissible_encode_iff _).mpr (mergeBlock_ne_divergent (0, false) b))
    unfold comparison
    generalize he : encode (b :: v) = w at hwe ⊢
    cases w with
    | nil => cases hwe.1
    | cons a w =>
      have hfirst : a ≠ Letter.sign false := by simpa using hwe.2
      have htail := valid_end_tail a w (Or.inr hwe.1)
      have hshuffle : wordSum ((shuffle [Letter.sign false] w).map (a :: ·)) ∈ admissibleSpace := by
        apply wordSum_mem_admissible
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hh := valid_end_shuffle [Letter.sign false] w u (Or.inr (.last _)) htail hu
        rcases hh with he | he
        · have hk := shuffle_length [Letter.sign false] w u hu
          simp [he] at hk
          omega
        · exact Or.inr ⟨.cons a he, by simpa using hfirst⟩
      change wordSum _ - wordSum (shuffle [Letter.sign false] (a :: w)) ∈ admissibleSpace
      rw [hterms, shuffle_cons_cons, show shuffle ([] : Word) (a :: w) = [a :: w] by rfl]
      have hhead : encode ((0, false) :: b :: v) = Letter.sign false :: a :: w := by
        change Letter.sign false :: encode (b :: v) = _
        rw [he]
      rw [hhead]
      have hcancel (x y z : WordSpace) : x + y - (x + z) = y - z := by abel
      simp only [wordSum, List.cons_append, List.map_cons, List.sum_cons]
      rw [hcancel]
      exact admissibleSpace.sub_mem hstuffle hshuffle

theorem shuffleProduct_admissible (p q : WordSpace)
    (hp : p ∈ admissibleSpace) (hq : q ∈ admissibleSpace) :
    shuffleProduct p q ∈ admissibleSpace := by
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [shuffleProduct_basis]
    have hsum : ∀ ws : List Word, (∀ w ∈ ws, basis w ∈ admissibleSpace) →
        wordSum ws ∈ admissibleSpace := by
      intro ws
      induction ws with
      | nil => simp [wordSum]
      | cons w ws ih =>
        intro h
        change basis w + wordSum ws ∈ admissibleSpace
        exact admissibleSpace.add_mem (h w (by simp)) (ih (fun t ht => h t (by simp [ht])))
    exact hsum _ (fun w hw => Submodule.subset_span
      ⟨w, admissible_shuffle_word u v w hu hv hw, rfl⟩)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ =>
    exact (by simpa using admissibleSpace.add_mem h₁ h₂)
  | add_right x y z hx hy hz h₁ h₂ =>
    exact (by simpa using admissibleSpace.add_mem h₁ h₂)
  | smul_left r x y hx hy h => exact (by simpa using admissibleSpace.smul_mem r h)
  | smul_right r x y hx hy h => exact (by simpa using admissibleSpace.smul_mem r h)

/-- Remove the initial run of one letter, returning its length and the remainder. -/
def peelLetter [DecidableEq α] (a : α) : List α → ℕ × List α
  | [] => (0, [])
  | b :: w =>
    if b = a then
      let (k, u) := peelLetter a w
      (k + 1, u)
    else (0, b :: w)

theorem peelLetter_join [DecidableEq α] (a : α) (w : List α) :
    List.replicate (peelLetter a w).1 a ++ (peelLetter a w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : b = a
    · subst b
      cases he : peelLetter a w with
      | mk k u => simpa [peelLetter, he, List.replicate_succ] using ih
    · simp [peelLetter, h]

theorem peelLetter_head [DecidableEq α] (a : α) (w : List α) :
    (peelLetter a w).2.head? ≠ some a := by
  induction w with
  | nil => simp [peelLetter]
  | cons b w ih =>
    by_cases h : b = a
    · subst b
      cases he : peelLetter a w with
      | mk k u => simpa [peelLetter, he] using ih
    · simp [peelLetter, h]

theorem peelLetter_replicate [DecidableEq α] (a : α) (n : ℕ) (u : List α)
    (hu : u.head? ≠ some a) :
    peelLetter a (List.replicate n a ++ u) = (n, u) := by
  induction n with
  | zero =>
    cases u with
    | nil => rfl
    | cons b w => simp [peelLetter, show b ≠ a from by simpa using hu]
  | succ n ih => simp [List.replicate_succ, peelLetter, ih]

private abbrev leadingLetter : Letter := .sign false

/-- The two boundary runs and the middle word in the shuffle triangular argument. -/
def boundaryRuns (w : Word) : ℕ × Word × ℕ :=
  let (a, v) := peelLetter leadingLetter w
  let (b, z) := peelLetter .zero v.reverse
  (a, z.reverse, b)

def joinBoundary (a : ℕ) (u : Word) (b : ℕ) : Word :=
  List.replicate a leadingLetter ++ u ++ List.replicate b Letter.zero

theorem boundaryRuns_join (w : Word) :
    joinBoundary (boundaryRuns w).1 (boundaryRuns w).2.1 (boundaryRuns w).2.2 = w := by
  generalize hleft : peelLetter leadingLetter w = left
  obtain ⟨a, v⟩ := left
  generalize hright : peelLetter .zero v.reverse = right
  obtain ⟨b, z⟩ := right
  have ha := peelLetter_join leadingLetter w
  rw [hleft] at ha
  have hb := congrArg List.reverse (peelLetter_join (.zero : Letter) v.reverse)
  rw [hright] at hb
  simp only [List.reverse_append, List.reverse_replicate,
    List.reverse_reverse] at hb
  simp only [boundaryRuns, hleft, hright, joinBoundary, List.append_assoc]
  rw [hb]
  exact ha

private theorem reverse_ends (u : Word) (h : u.head? ≠ some .zero) :
    u.reverse = [] ∨ EndsInSign u.reverse := by
  cases u with
  | nil => exact Or.inl rfl
  | cons a u =>
    cases a with
    | zero => simp at h
    | sign s =>
      rw [List.reverse_cons]
      exact Or.inr (EndsInSign.prepend _ (.last s))

theorem boundaryRuns_middle (w : Word) :
    (boundaryRuns w).2.1 = [] ∨ AdmissibleWord (boundaryRuns w).2.1 := by
  generalize hleft : peelLetter leadingLetter w = left
  obtain ⟨a, v⟩ := left
  generalize hright : peelLetter .zero v.reverse = right
  obtain ⟨b, z⟩ := right
  have hb := congrArg List.reverse (peelLetter_join (.zero : Letter) v.reverse)
  rw [hright] at hb
  simp only [List.reverse_append, List.reverse_replicate,
    List.reverse_reverse] at hb
  have hl := peelLetter_head leadingLetter w
  rw [hleft, Prod.snd, ← hb] at hl
  have hz := peelLetter_head (.zero : Letter) v.reverse
  rw [hright, Prod.snd] at hz
  simp only [boundaryRuns, hleft, hright]
  obtain h | h := reverse_ends z hz
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    cases he : z.reverse with
    | nil => simp
    | cons c u => simpa [he] using hl

private theorem EndsInSign.reverse_head_ne_zero {u : Word} (h : EndsInSign u) :
    u.reverse.head? ≠ some .zero := by
  induction h with
  | last s => simp
  | @cons a u hu ih =>
    rw [List.reverse_cons]
    cases he : u.reverse with
    | nil =>
      have hn : u = [] := by simpa using he
      subst u
      cases hu
    | cons c w => simpa [he] using ih

theorem boundaryRuns_of_join (a : ℕ) (u : Word) (b : ℕ)
    (hu : u = [] ∨ AdmissibleWord u) :
    boundaryRuns (joinBoundary a u b) = (a, u, b) := by
  have hleft : (u ++ List.replicate b Letter.zero).head? ≠ some leadingLetter := by
    rcases hu with rfl | hu
    · cases b <;> simp [List.replicate_succ]
    · cases u with
      | nil => cases hu.1
      | cons c u => exact hu.2
  have hright : u.reverse.head? ≠ some .zero := by
    rcases hu with rfl | hu
    · simp
    · exact hu.1.reverse_head_ne_zero
  have hl := peelLetter_replicate leadingLetter a (u ++ List.replicate b Letter.zero) hleft
  have hr := peelLetter_replicate (.zero : Letter) b u.reverse hright
  simp only [boundaryRuns, joinBoundary, List.append_assoc, hl, List.reverse_append,
    List.reverse_replicate, hr, List.reverse_reverse]

/-- Every word is indexed uniquely by the initial positive-sign run, the admissible
middle (possibly empty), and the terminal zero run. -/
def boundaryEquiv : (ℕ × {u : Word // u = [] ∨ AdmissibleWord u} × ℕ) ≃ Word where
  toFun x := joinBoundary x.1 x.2.1.val x.2.2
  invFun w := ((boundaryRuns w).1, ⟨(boundaryRuns w).2.1, boundaryRuns_middle w⟩,
    (boundaryRuns w).2.2)
  left_inv := by
    rintro ⟨a, ⟨u, hu⟩, b⟩
    have h := boundaryRuns_of_join a u b hu
    apply Prod.ext
    · exact congrArg (fun x : ℕ × Word × ℕ => x.1) h
    · apply Prod.ext
      · exact Subtype.ext (congrArg (fun x : ℕ × Word × ℕ => x.2.1) h)
      · exact congrArg (fun x : ℕ × Word × ℕ => x.2.2) h
  right_inv := boundaryRuns_join

/-- A columnwise triangular endomorphism with nonzero diagonal is invertible
on finitely supported vectors. The rank function may have infinitely many
indices at a given score. -/
theorem triangular_finsupp_bijective (grade : α → ℕ) (d : α → ℚ)
    (T : (α →₀ ℚ) →ₗ[ℚ] (α →₀ ℚ))
    (hdiag : ∀ a, T (Finsupp.single a 1) a = d a) (hnz : ∀ a, d a ≠ 0)
    (htri : ∀ a b, a ≠ b → T (Finsupp.single a 1) b ≠ 0 → grade b < grade a) :
    Function.Bijective T := by
  classical
  have hexpand (x : α →₀ ℚ) : T x = x.sum (fun a c => c • T (Finsupp.single a 1)) := by
    have H : T = Finsupp.linearCombination ℚ (fun a => T (Finsupp.single a 1)) := by
      apply Finsupp.lhom_ext
      intro a c
      rw [Finsupp.linearCombination_single, ← map_smul]
      simp [Finsupp.smul_single]
    exact LinearMap.congr_fun H x
  constructor
  · rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hn
    have hx0 : x ≠ 0 := by simpa using hn
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image x.support grade
      (Finsupp.support_nonempty_iff.mpr hx0)
    have hzero : (T x) a = 0 := by
      have hh : T x = 0 := hx
      simp [hh]
    have hcoeff : (T x) a = x.sum (fun b c => c * T (Finsupp.single b 1) a) := by
      have H := congrArg (Finsupp.lapply a : (α →₀ ℚ) →ₗ[ℚ] ℚ) (hexpand x)
      simpa [Finsupp.sum, Finsupp.lapply_apply, smul_eq_mul] using H
    rw [hcoeff, Finsupp.sum_eq_single a, hdiag] at hzero
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (hnz a)) hzero
    · intro b hb hba
      have hvan : T (Finsupp.single b 1) a = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hmax b (Finsupp.mem_support_iff.mpr hb))) (htri b a hba hn)
      simp [hvan]
    · simp
  · apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    intro x _
    have hb (a : α) : Finsupp.single a 1 ∈ LinearMap.range T := by
      suffices H : ∀ k a, grade a = k → Finsupp.single a 1 ∈ LinearMap.range T by
        exact H _ a rfl
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro a ha
        let r := T (Finsupp.single a 1) - d a • Finsupp.single a 1
        have hlow (b : α) (hb : b ∈ r.support) : grade b < k := by
          have hr := Finsupp.mem_support_iff.mp hb
          by_cases he : a = b
          · subst b
            simp [r, hdiag] at hr
          · have hv : T (Finsupp.single a 1) b ≠ 0 := by simpa [r, Finsupp.single_eq_of_ne (Ne.symm he)] using hr
            exact ha ▸ htri a b he hv
        have hrange : r ∈ LinearMap.range T := by
          rw [← Finsupp.sum_single r]
          refine Submodule.sum_mem _ (fun b hb => ?_)
          have hv := ih (grade b) (hlow b hb) b rfl
          simpa [Finsupp.smul_single] using (LinearMap.range T).smul_mem (r b) hv
        have hdiff := (LinearMap.range T).sub_mem (LinearMap.mem_range_self T (Finsupp.single a 1)) hrange
        have hd : d a • Finsupp.single a (1 : ℚ) ∈ LinearMap.range T := by
          simpa [r] using hdiff
        simpa [smul_smul, inv_mul_cancel₀ (hnz a)] using (LinearMap.range T).smul_mem (d a)⁻¹ hd
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ (fun a ha => ?_)
    simpa [Finsupp.smul_single] using (LinearMap.range T).smul_mem (x a) (hb a)

namespace ShuffleAlgebra

noncomputable scoped instance : CommRing WordSpace where
  __ := (inferInstance : AddCommGroup WordSpace)
  mul x y := shuffleProduct x y
  one := basis []
  mul_assoc := shuffleProduct_assoc
  mul_comm := shuffleProduct_comm
  one_mul := shuffleProduct_one_left
  mul_one := shuffleProduct_one_right
  left_distrib x y z := map_add (shuffleProduct x) y z
  right_distrib x y z := by
    change shuffleProduct (x + y) z = shuffleProduct x z + shuffleProduct y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change shuffleProduct 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (shuffleProduct x)

noncomputable scoped instance : Algebra ℚ WordSpace :=
  Algebra.ofModule (fun r x y => by
    change shuffleProduct (r • x) y = r • shuffleProduct x y
    simp) (fun r x y => map_smul (shuffleProduct x) r y)

/-- The admissible subspace with its inherited shuffle multiplication. -/
noncomputable def admissibleAlgebra : Subalgebra ℚ WordSpace where
  carrier := admissibleSpace
  add_mem' := fun hx hy => admissibleSpace.add_mem hx hy
  mul_mem' := fun {x y} hx hy => shuffleProduct_admissible x y hx hy
  algebraMap_mem' r := by
    change r • basis [] ∈ admissibleSpace
    exact admissibleSpace.smul_mem r (Submodule.subset_span ⟨[], Or.inl rfl, rfl⟩)

/-- Both convergent comparisons and the mixed comparisons with the divergent singleton. -/
def fullGenerators : Set WordSpace :=
  {p | (∃ u v, AdmissibleBlocks u ∧ AdmissibleBlocks v ∧ p = comparison u v) ∨
    (∃ v, AdmissibleBlocks v ∧ p = comparison divergentBlock v)}

noncomputable def fullIdeal : Ideal WordSpace := Ideal.span fullGenerators

theorem fullIdeal_eq_doubleShuffleIdeal :
    (fullIdeal : Submodule WordSpace WordSpace).restrictScalars ℚ = doubleShuffleIdeal := by
  apply le_antisymm
  · let target : Ideal WordSpace :=
      { carrier := doubleShuffleIdeal
        zero_mem' := doubleShuffleIdeal.zero_mem
        add_mem' := fun hx hy => doubleShuffleIdeal.add_mem hx hy
        smul_mem' := fun x _ hy => (doubleShuffleIdeal_closed.2.2 x _ hy).1 }
    have ht : fullIdeal ≤ target := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases hp with ⟨u, v, hu, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact doubleShuffleIdeal_closed.1 u v hu hv
      · exact doubleShuffleIdeal_closed.2.1 v hv
    exact fun _ hp => ht hp
  · apply doubleShuffleIdeal_le
    refine ⟨fun u v hu hv => Ideal.subset_span (Or.inl ⟨u, v, hu, hv, rfl⟩),
      fun v hv => Ideal.subset_span (Or.inr ⟨v, hv, rfl⟩), ?_⟩
    intro x y hy
    exact ⟨fullIdeal.mul_mem_left x hy, fullIdeal.mul_mem_right x hy⟩

theorem fullGenerators_admissible {p : WordSpace} (hp : p ∈ fullGenerators) :
    p ∈ admissibleAlgebra := by
  rcases hp with ⟨u, v, hu, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact admissible_comparison u v hu hv
  · exact admissible_mixedComparison v hv

noncomputable def admissibleIdeal : Ideal admissibleAlgebra :=
  Ideal.span {p | (p : WordSpace) ∈ fullGenerators}

theorem admissibleIdeal_extension :
    admissibleIdeal.map admissibleAlgebra.val = fullIdeal := by
  unfold admissibleIdeal fullIdeal
  change Ideal.map admissibleAlgebra.val.toRingHom (Ideal.span _) = Ideal.span fullGenerators
  rw [Ideal.map_span (f := admissibleAlgebra.val.toRingHom)]
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    exact ⟨⟨x, fullGenerators_admissible hx⟩, hx, rfl⟩

/-- A retraction onto the admissible algebra suffices to contract an extended
ideal back to the original ideal. The triangular basis must supply the retraction. -/
theorem admissible_ideal_contraction_of_retraction
    (J : Ideal admissibleAlgebra)
    (retract : WordSpace →ₐ[ℚ] admissibleAlgebra)
    (h : Function.LeftInverse retract admissibleAlgebra.val) :
    (J.map admissibleAlgebra.val).comap admissibleAlgebra.val = J := by
  apply le_antisymm _ (Ideal.le_comap_map)
  intro x hx
  change admissibleAlgebra.val x ∈ J.map admissibleAlgebra.val at hx
  have hx' := Ideal.mem_map_of_mem retract hx
  have hcomp : retract.comp admissibleAlgebra.val = AlgHom.id ℚ admissibleAlgebra := by
    apply AlgHom.ext
    intro x
    exact h x
  rw [Ideal.map_mapₐ, hcomp] at hx'
  change retract (admissibleAlgebra.val x) ∈ J.map (RingHom.id _) at hx'
  rwa [Ideal.map_id, h x] at hx'

theorem fullIdeal_contraction_of_retraction
    (retract : WordSpace →ₐ[ℚ] admissibleAlgebra)
    (h : Function.LeftInverse retract admissibleAlgebra.val) :
    fullIdeal.comap admissibleAlgebra.val = admissibleIdeal := by
  rw [← admissibleIdeal_extension]
  exact admissible_ideal_contraction_of_retraction admissibleIdeal retract h

end ShuffleAlgebra

end Zlobin2
