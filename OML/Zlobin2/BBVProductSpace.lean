import OML.Zlobin2.BBVColumnCounts
import OML.Zlobin2.DistributionComparison

namespace Zlobin2

open MvPolynomial

/-- The selected monomials using only variables of strictly smaller weight. -/
abbrev BBVProductMonomial (n : ℕ) :=
  {d : SelectedMonomial n // ∀ i : Fin 18, n ≤ selectedWeight i → d.val i = 0}

private theorem selectedExponent_entry {n : ℕ} (d : SelectedMonomial n) (i : Fin 18) :
    ((selectedExponentEquiv n d).val[i.val]?).getD 0 = d.val i := by
  change ((List.ofFn d.val)[i.val]?).getD 0 = _
  rw [List.getElem?_eq_getElem (by simp [i.isLt])]
  simp only [Option.getD_some, List.getElem_ofFn]

private theorem selectedExponent_mem_lower {n : ℕ} (d : SelectedMonomial n) :
    (selectedExponentEquiv n d).val ∈ bbvLowerExponents n ↔
      ∀ i : Fin 18, n ≤ selectedWeight i → d.val i = 0 := by
  rw [bbvLowerExponents, List.mem_filter]
  have hm : (selectedExponentEquiv n d).val ∈ selectedExponents n :=
    List.mem_toFinset.mp (selectedExponentEquiv n d).property
  simp only [hm, true_and, List.all_eq_true]
  constructor
  · intro h i hi
    have hc := h i (by simp)
    simpa [not_lt.mpr hi, selectedExponent_entry] using hc
  · intro h i _
    by_cases hw : selectedWeight i < n
    · simp [hw]
    · simp [hw, selectedExponent_entry, h i (Nat.le_of_not_gt hw)]

private noncomputable def bbvProductExponentEquiv (n : ℕ) :
    BBVProductMonomial n ≃ ↥(bbvLowerExponents n).toFinset where
  toFun d := ⟨(selectedExponentEquiv n d.val).val,
    List.mem_toFinset.mpr ((selectedExponent_mem_lower d.val).mpr d.property)⟩
  invFun v := by
    have hv := List.mem_filter.mp (List.mem_toFinset.mp v.property)
    let e : ↥(selectedExponentFinset n) := ⟨v.val, List.mem_toFinset.mpr hv.1⟩
    refine ⟨(selectedExponentEquiv n).symm e, (selectedExponent_mem_lower _).mp ?_⟩
    rw [Equiv.apply_symm_apply]
    exact List.mem_toFinset.mp v.property
  left_inv d := by
    apply Subtype.ext
    apply (selectedExponentEquiv n).injective
    simp only [Equiv.apply_symm_apply]
  right_inv v := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

noncomputable instance (n : ℕ) : Fintype (BBVProductMonomial n) :=
  Fintype.ofEquiv _ (bbvProductExponentEquiv n).symm

theorem bbvProductMonomial_card (n : ℕ) :
    Fintype.card (BBVProductMonomial n) = (bbvLowerExponents n).length := by
  rw [Fintype.card_congr (bbvProductExponentEquiv n), Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((exponentVectors_nodup _ _).filter _)

noncomputable def bbvSelectedClass (n : ℕ) (d : SelectedMonomial n) :
    presentationComponent true n :=
  presentationComponentMk true n (selectedHomogeneous n d)

theorem bbvSelectedClass_linearIndependent (table : CoordinateTable) (n : ℕ)
    (ht : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (hn : checkSelectedNormalization table = true) :
    LinearIndependent ℚ (bbvSelectedClass n) := by
  let f := presentationCoordinateMap table n ht
  have he : f ∘ bbvSelectedClass n = fun d => monomial (selectedCoordinateExponent d) 1 := by
    funext d
    exact (presentationCoordinateMap_mk table n ht (selectedHomogeneous n d)).trans
      (coordinateSubstitution_selectedHomogeneous table hn n d)
  apply LinearIndependent.of_comp f
  rw [he]
  exact (basisMonomials ℕ ℚ).linearIndependent.comp _ (selectedCoordinateExponent_injective n)

noncomputable def bbvSelectedProductSpan (n : ℕ) : Submodule ℚ (presentationComponent true n) :=
  Submodule.span ℚ (Set.range fun d : BBVProductMonomial n => bbvSelectedClass n d.val)

theorem bbvSelectedProductSpan_finrank (table : CoordinateTable) (n : ℕ)
    (ht : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (hn : checkSelectedNormalization table = true) :
    Module.finrank ℚ (bbvSelectedProductSpan n) = (bbvLowerExponents n).length := by
  rw [← bbvProductMonomial_card]
  exact finrank_span_eq_card
    ((bbvSelectedClass_linearIndependent table n ht hn).comp Subtype.val Subtype.val_injective)

private noncomputable def componentMul {i j n : ℕ} (h : i + j = n)
    (x : presentationComponent true i) (y : presentationComponent true j) :
    presentationComponent true n :=
  ⟨x.val * y.val, by
    obtain ⟨p, hp⟩ := presentationComponentMk_surjective true i x
    obtain ⟨q, hq⟩ := presentationComponentMk_surjective true j y
    have he := (congrArg Subtype.val hp).symm
    have he' := (congrArg Subtype.val hq).symm
    refine ⟨p.val * q.val, h ▸ p.property.mul q.property, ?_⟩
    change (Ideal.Quotient.mkₐ ℚ _ (p.val * q.val)) = _
    rw [map_mul, he, he']
    rfl⟩

private noncomputable def addSelected {i j n : ℕ} (h : i + j = n)
    (x : SelectedMonomial i) (y : SelectedMonomial j) : SelectedMonomial n :=
  ⟨x.val + y.val, by rw [map_add, x.property, y.property, h]⟩

private theorem componentMul_selected {i j n : ℕ} (h : i + j = n)
    (x : SelectedMonomial i) (y : SelectedMonomial j) :
    componentMul h (bbvSelectedClass i x) (bbvSelectedClass j y) =
      bbvSelectedClass n (addSelected h x y) := by
  apply Subtype.ext
  change (Ideal.Quotient.mkₐ ℚ _ (rename selectedGenerator (monomial x.val 1))) *
      (Ideal.Quotient.mkₐ ℚ _ (rename selectedGenerator (monomial y.val 1))) =
    Ideal.Quotient.mkₐ ℚ _ (rename selectedGenerator (monomial (x.val + y.val) 1))
  rw [← map_mul, ← map_mul, monomial_mul_monomial, mul_one]

private theorem addSelected_is_product {i j n : ℕ} (h : i + j = n) (hi : 0 < i) (hj : 0 < j)
    (x : SelectedMonomial i) (y : SelectedMonomial j) :
    ∀ a : Fin 18, n ≤ selectedWeight a → (addSelected h x y).val a = 0 := by
  intro a ha
  have hx : x.val a = 0 := by
    by_contra he
    have hw := Finsupp.le_weight_of_ne_zero' selectedWeight he
    rw [x.property] at hw
    omega
  have hy : y.val a = 0 := by
    by_contra he
    have hw := Finsupp.le_weight_of_ne_zero' selectedWeight he
    rw [y.property] at hw
    omega
  simp [addSelected, hx, hy]

private theorem componentMul_mem_productSpan {i j n : ℕ} (h : i + j = n)
    (hi : 0 < i) (hj : 0 < j)
    (hx : Submodule.span ℚ (Set.range (bbvSelectedClass i)) = ⊤)
    (hy : Submodule.span ℚ (Set.range (bbvSelectedClass j)) = ⊤)
    (x : presentationComponent true i) (y : presentationComponent true j) :
    componentMul h x y ∈ bbvSelectedProductSpan n := by
  have hxmem : x ∈ Submodule.span ℚ (Set.range (bbvSelectedClass i)) := by rw [hx]; trivial
  have hymem : y ∈ Submodule.span ℚ (Set.range (bbvSelectedClass j)) := by rw [hy]; trivial
  induction hxmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hymem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [componentMul_selected]
      exact Submodule.subset_span (by
        exact ⟨⟨addSelected h a b, addSelected_is_product h hi hj a b⟩, rfl⟩)
    | zero =>
      have he : componentMul h (bbvSelectedClass i a) 0 = 0 := Subtype.ext (mul_zero _)
      rw [he]
      exact (bbvSelectedProductSpan n).zero_mem
    | add y z hy hz hya hza =>
      have he : componentMul h (bbvSelectedClass i a) (y + z) =
          componentMul h (bbvSelectedClass i a) y + componentMul h (bbvSelectedClass i a) z := by
        apply Subtype.ext
        exact mul_add _ _ _
      rw [he]
      exact (bbvSelectedProductSpan n).add_mem hya hza
    | smul c y hy hya =>
      have he : componentMul h (bbvSelectedClass i a) (c • y) =
          c • componentMul h (bbvSelectedClass i a) y := by
        apply Subtype.ext
        exact mul_smul_comm _ _ _
      rw [he]
      exact (bbvSelectedProductSpan n).smul_mem _ hya
  | zero =>
    have he : componentMul h 0 y = 0 := Subtype.ext (zero_mul _)
    rw [he]
    exact (bbvSelectedProductSpan n).zero_mem
  | add x z hx hz hxa hza =>
    have he : componentMul h (x + z) y = componentMul h x y + componentMul h z y := by
      apply Subtype.ext
      exact add_mul _ _ _
    rw [he]
    exact (bbvSelectedProductSpan n).add_mem hxa hza
  | smul a x hx hxa =>
    have he : componentMul h (a • x) y = a • componentMul h x y := by
      apply Subtype.ext
      exact smul_mul_assoc _ _ _
    rw [he]
    exact (bbvSelectedProductSpan n).smul_mem _ hxa

private theorem bbvSelectedClass_mem_productComponent {n : ℕ} (hn : 0 < n)
    (d : BBVProductMonomial n) : bbvSelectedClass n d.val ∈ productComponent n := by
  have hne : d.val.val ≠ 0 := by
    intro he
    have hw := d.val.property
    rw [he, map_zero] at hw
    omega
  obtain ⟨a, ha⟩ := (Finsupp.support_nonempty_iff.mpr hne)
  have ha0 := Finsupp.mem_support_iff.mp ha
  let i := selectedWeight a
  let j := n - i
  have hi : 0 < i := presentationWeight_pos (selectedGenerator a)
  have hil : i < n := lt_of_not_ge (fun h => ha0 (d.property a h))
  have hj : 0 < j := by dsimp [j]; omega
  have hij : i + j = n := by dsimp [j]; omega
  let x : SelectedMonomial i := ⟨Finsupp.single a 1, by simp [i, Finsupp.weight_single]⟩
  let y : SelectedMonomial j := ⟨d.val.val - Finsupp.single a 1, by
    have he := Finsupp.weight_sub_single_add (w := selectedWeight) ha0
    rw [d.val.property] at he
    dsimp [j, i]
    omega⟩
  have hadd : addSelected hij x y = d.val := by
    apply Subtype.ext
    change Finsupp.single a 1 + (d.val.val - Finsupp.single a 1) = d.val.val
    rw [add_comm, Finsupp.sub_add_single_one_cancel ha0]
  apply Submodule.subset_span
  refine ⟨i, j, hi, hj, hij, bbvSelectedClass i x, bbvSelectedClass j y, ?_⟩
  have he := componentMul_selected hij x y
  rw [hadd] at he
  exact (congrArg Subtype.val he).symm

/-- In positive weight the products are exactly the span of the lower-weight
monomials once the selected classes span the lower components. -/
theorem bbvProductComponent_eq_span (n : ℕ) (hn : 0 < n)
    (hs : ∀ i < n, Submodule.span ℚ (Set.range (bbvSelectedClass i)) = ⊤) :
    productComponent n = bbvSelectedProductSpan n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨i, j, hi, hj, hij, x, y, he⟩
    have hp : p = componentMul hij x y := Subtype.ext he
    rw [hp]
    exact componentMul_mem_productSpan hij hi hj (hs i (by omega)) (hs j (by omega)) x y
  · apply Submodule.span_le.mpr
    rintro p ⟨d, rfl⟩
    exact bbvSelectedClass_mem_productComponent hn d

end Zlobin2
