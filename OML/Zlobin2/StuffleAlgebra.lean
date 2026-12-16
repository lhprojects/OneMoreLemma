import OML.Zlobin2.StuffleAssociative
import OML.Zlobin2.AdmissibleProductIdeals

namespace Zlobin2.StuffleAlgebra

/-- The rational vector space on signed block lists, including divergent lists. -/
abbrev Space := List Block →₀ ℚ

noncomputable def word (u : List Block) : Space := Finsupp.single u 1

noncomputable def wordList (us : List (List Block)) : Space := (us.map word).sum

noncomputable def product : Space →ₗ[ℚ] Space →ₗ[ℚ] Space :=
  Finsupp.linearCombination ℚ fun u =>
    Finsupp.linearCombination ℚ fun v => wordList (stuffle u v)

@[simp] theorem product_word (u v : List Block) :
    product (word u) (word v) = wordList (stuffle u v) := by
  simp [product, word]

private theorem product_comm (x y : Space) : product x y = product y x := by
  have h : product = product.flip := by
    apply Finsupp.lhom_ext
    intro u a
    apply Finsupp.lhom_ext
    intro v b
    simp only [product, LinearMap.flip_apply, Finsupp.linearCombination_single, LinearMap.smul_apply]
    have hperm := products_perm_comm (some mergeBlock) (by simpa using mergeBlock_comm) u v
    rw [show wordList (stuffle u v) = wordList (stuffle v u) from (hperm.map word).sum_eq,
      smul_comm a b]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

@[simp] theorem wordList_append (us vs : List (List Block)) :
    wordList (us ++ vs) = wordList us + wordList vs := by
  simp [wordList]

private theorem product_wordList_left (us : List (List Block)) (v : List Block) :
    product (wordList us) (word v) = wordList (us.flatMap (stuffle · v)) := by
  induction us with
  | nil => simp [wordList]
  | cons u us ih =>
    change product (word u + wordList us) (word v) = _
    rw [map_add, LinearMap.add_apply, product_word, ih, List.flatMap_cons, wordList_append]

private theorem product_wordList_right (u : List Block) (vs : List (List Block)) :
    product (word u) (wordList vs) = wordList (vs.flatMap (stuffle u ·)) := by
  induction vs with
  | nil => simp [wordList]
  | cons v vs ih =>
    change product (word u) (word v + wordList vs) = _
    rw [map_add, product_word, ih, List.flatMap_cons, wordList_append]

private theorem product_word_assoc (u v w : List Block) :
    product (product (word u) (word v)) (word w) =
      product (word u) (product (word v) (word w)) := by
  rw [product_word, product_word, product_wordList_left, product_wordList_right]
  exact ((stuffle_perm_assoc u v w).map word).sum_eq

private theorem single_eq_smul_word (u : List Block) (c : ℚ) :
    Finsupp.single u c = c • word u := by simp [word, Finsupp.smul_single]

private theorem product_assoc (x y z : Space) : product (product x y) z = product x (product y z) := by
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
        simp only [single_eq_smul_word, map_smul, LinearMap.smul_apply, product_word_assoc]

private theorem product_one_left (p : Space) : product (word []) p = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single u c =>
    rw [single_eq_smul_word, map_smul, product_word]
    simp [wordList, products.eq_1]

noncomputable scoped instance : CommRing Space where
  __ := (inferInstance : AddCommGroup Space)
  mul x y := product x y
  one := word []
  mul_assoc := product_assoc
  mul_comm := product_comm
  one_mul := product_one_left
  mul_one p := (product_comm p _).trans (product_one_left p)
  left_distrib x y z := map_add (product x) y z
  right_distrib x y z := by
    change product (x + y) z = product x z + product y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change product 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (product x)

noncomputable scoped instance : Algebra ℚ Space :=
  Algebra.ofModule (fun r x y => by
    change product (r • x) y = r • product x y
    simp) (fun r x y => map_smul (product x) r y)

noncomputable def admissible : Submodule ℚ Space :=
  Submodule.span ℚ {p | ∃ u : List Block, (u = [] ∨ AdmissibleBlocks u) ∧ p = word u}

theorem word_mem_admissible (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    word u ∈ admissible := Submodule.subset_span ⟨u, hu, rfl⟩

private theorem wordProduct_admissible (u v : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) (hv : v = [] ∨ AdmissibleBlocks v) :
    product (word u) (word v) ∈ admissible := by
  rcases hu with rfl | hu
  · rw [product_one_left]
    exact word_mem_admissible _ hv
  rcases hv with rfl | hv
  · rw [product_comm, product_one_left]
    exact word_mem_admissible _ (Or.inr hu)
  rw [product_word, wordList]
  apply list_sum_mem
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact word_mem_admissible _ (Or.inr (admissible_stuffle_word u v w hu hv hw))

theorem product_admissible (p q : Space) (hp : p ∈ admissible) (hq : q ∈ admissible) :
    product p q ∈ admissible := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨v, hv, rfl⟩ := hq
      exact wordProduct_admissible u v hu hv
    | zero => simp
    | add x y hx hy hx' hy' => simpa only [map_add] using admissible.add_mem hx' hy'
    | smul a x hx hx' => simpa only [map_smul] using admissible.smul_mem a hx'
  | zero => simp
  | add x y hx hy hx' hy' => simpa only [map_add, LinearMap.add_apply] using admissible.add_mem hx' hy'
  | smul a x hx hx' => simpa only [map_smul, LinearMap.smul_apply] using admissible.smul_mem a hx'

/-- The algebra of admissible block lists for the stuffle product. -/
noncomputable def admissibleAlgebra : Subalgebra ℚ Space where
  carrier := admissible
  add_mem' := fun hx hy => admissible.add_mem hx hy
  mul_mem' := fun hx hy => product_admissible _ _ hx hy
  algebraMap_mem' r := by
    change r • word [] ∈ admissible
    exact admissible.smul_mem r (word_mem_admissible [] (Or.inl rfl))

end Zlobin2.StuffleAlgebra
