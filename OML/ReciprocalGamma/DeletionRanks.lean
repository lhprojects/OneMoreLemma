import OML.ReciprocalGamma.GammaBlocks

/-! Independent block generators and the transcendence degree of a finite Gamma subfamily. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence
open Set IntermediateField Cardinal

/-- Prime logarithms, odd zeta values, and even beta values, with separate indices. -/
def auxiliaryValues : (ℕ ⊕ ℕ) ⊕ Nat.Primes → ℂ :=
  Sum.elim PeriodJoin302.values primeLog

def auxiliaryField : IntermediateField qbar ℂ := adjoin qbar (range auxiliaryValues)

abbrev AnchorDen := {n : ℕ // 2 ≤ n ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 12 ∧ n ≠ 30}

def blockGenerators : Option AnchorDen → ℂ :=
  fun i ↦ i.elim gammaRatio (fun n ↦ gammaReciprocal n.val)

private def threeIndex : Option BasisDen := some ⟨3, by decide⟩

private def anchorIndex (n : AnchorDen) : Option BasisDen :=
  if h : n.val = 2 then none
  else some ⟨n.val, by have := n.property; omega⟩

private theorem anchorIndex_ne_three (n : AnchorDen) : anchorIndex n ≠ threeIndex := by
  unfold anchorIndex threeIndex
  split
  · simp
  · intro he
    exact n.property.2.1 (congrArg (fun i : BasisDen ↦ i.val) (Option.some.inj he))

private theorem anchorIndex_injective : Function.Injective anchorIndex := by
  intro n m h
  by_cases hn : n.val = 2 <;> by_cases hm : m.val = 2
  · exact Subtype.ext (hn.trans hm.symm)
  · simp [anchorIndex, hn, hm] at h
  · simp [anchorIndex, hn, hm] at h
  · simp only [anchorIndex, dite_eq_right hn, dite_eq_right hm, Option.some.injEq] at h
    exact Subtype.ext (congrArg (fun i : BasisDen ↦ i.val) h)

private theorem independent_update {F : Type} [Field F] [Algebra F ℂ] {ι : Type}
    [DecidableEq ι] {x : ι → ℂ} (h : AlgebraicIndependent F x) (i : ι) (z : ℂ)
    (hz : Transcendental (adjoin F (x '' {i}ᶜ)) z) :
    AlgebraicIndependent F (Function.update x i z) := by
  have he : Function.update x i z '' {i}ᶜ = x '' {i}ᶜ := by
    apply image_congr
    intro j hj
    exact Function.update_of_ne (by simpa using hj) _ _
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i, he, Function.update_self]
  refine ⟨?_, IntermediateField.transcendental_adjoin_iff.mp hz⟩
  convert (AlgebraicIndependent.iff_transcendental_adjoin_image i |>.mp h).1 using 1
  funext j
  exact Function.update_of_ne j.property _ _

theorem blockGenerators_independent {F : Type} [Field F] [Algebra F ℂ]
    (h : AlgebraicIndependent F (piFamily fun i : BasisDen ↦ reciprocal i.val)) :
    AlgebraicIndependent F blockGenerators := by
  classical
  let x := piFamily fun i : BasisDen ↦ reciprocal i.val
  let y := Function.update x none (gammaReciprocal 2)
  have hy : AlgebraicIndependent F y := by
    apply independent_update h
    intro halg
    apply IntermediateField.transcendental_adjoin_iff.mpr
      ((AlgebraicIndependent.iff_transcendental_adjoin_image none).mp h).2
    change IsAlgebraic _ (Real.pi : ℂ)
    rw [← gamma_two_sq]
    exact halg.pow 2
  have hz : AlgebraicIndependent F (Function.update y threeIndex gammaRatio) := by
    apply independent_update hy
    intro halg
    apply IntermediateField.transcendental_adjoin_iff.mpr
      ((AlgebraicIndependent.iff_transcendental_adjoin_image threeIndex).mp hy).2
    let L := adjoin F (y '' {threeIndex}ᶜ)
    have h₂ : gammaReciprocal 2 ∈ L := by
      apply subset_adjoin F
      exact ⟨none, by simp [threeIndex], by simp [y]⟩
    have hg₂ : IsAlgebraic L (gammaReciprocal 2) :=
      isAlgebraic_algebraMap (A := ℂ) (⟨_, h₂⟩ : L)
    have he : y threeIndex = gammaReciprocal 2 * gammaRatio := by
      have h₂ne := gammaReciprocal_ne_zero (n := 2) (by decide)
      change gammaReciprocal 3 = gammaReciprocal 2 * (gammaReciprocal 3 / gammaReciprocal 2)
      rw [mul_comm, div_mul_cancel₀ _ h₂ne]
    exact he ▸ hg₂.mul halg
  let e : Option AnchorDen → Option BasisDen := fun i ↦ i.elim threeIndex anchorIndex
  have he : Function.Injective e := by
    intro i j h'
    cases i <;> cases j
    · rfl
    · exact (anchorIndex_ne_three _ h'.symm).elim
    · exact (anchorIndex_ne_three _ h').elim
    · exact congrArg some (anchorIndex_injective h')
  have hf : (Function.update y threeIndex gammaRatio) ∘ e = blockGenerators := by
    funext i
    cases i with
    | none => simp [e, blockGenerators]
    | some n =>
      change Function.update y threeIndex gammaRatio (anchorIndex n) = gammaReciprocal n.val
      rw [Function.update_of_ne (anchorIndex_ne_three n)]
      unfold anchorIndex
      split
      · rename_i hn
        simp [y, hn]
      · simp [y, x, piFamily, gammaReciprocal]
  exact hf ▸ hz.comp e he

theorem piFamily_independent_over_auxiliary
    (h : AlgebraicIndependent qbar (FourRows.numerical fun i : BasisDen ↦ reciprocal i.val)) :
    AlgebraicIndependent auxiliaryField (piFamily fun i : BasisDen ↦ reciprocal i.val) := by
  let e : Option BasisDen ⊕ ((ℕ ⊕ ℕ) ⊕ Nat.Primes) →
      (ℕ ⊕ ℕ) ⊕ Nat.Primes ⊕ Option BasisDen :=
    Sum.elim (fun i ↦ Sum.inr (Sum.inr i)) (Sum.elim Sum.inl (fun p ↦ Sum.inr (Sum.inl p)))
  have he : Function.Injective e := by
    rintro (a | a) (b | b) hab
    · simpa [e] using hab
    · cases b <;> simp [e] at hab
    · cases a <;> simp [e] at hab
    · cases a <;> cases b <;> simp_all [e]
  have hf : FourRows.numerical (fun i : BasisDen ↦ reciprocal i.val) ∘ e =
      Sum.elim (piFamily fun i : BasisDen ↦ reciprocal i.val) auxiliaryValues := by
    funext i
    rcases i with i | (i | i) <;> rfl
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hf ▸ h.comp e he)).2

section AdjoinRank

variable (F : Type) [Field F] [Algebra F ℂ] {ι : Type} (x : ι → ℂ)

private def inAdjoin (i : ι) : adjoin F (range x) :=
  ⟨x i, subset_adjoin F _ (mem_range_self i)⟩

private theorem adjoin_inAdjoin_top :
    adjoin F (range (inAdjoin F x)) = ⊤ := by
  let L := adjoin F (range x)
  apply (IntermediateField.map_injective L.val)
  rw [← L.val.fieldRange_eq_map, fieldRange_val, adjoin_map, ← Set.range_comp]
  rfl

private theorem adjoin_algebraic_over_generators :
    Algebra.IsAlgebraic (Algebra.adjoin F (range (inAdjoin F x))) (adjoin F (range x)) := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, adjoin_inAdjoin_top]
  exact ⟨fun y ↦ isAlgebraic_algebraMap (⟨y, mem_top⟩ :
    (⊤ : IntermediateField F (adjoin F (range x))))⟩

private theorem trdeg_adjoin_le :
    Algebra.trdeg F (adjoin F (range x)) ≤ #ι := by
  let := adjoin_algebraic_over_generators F x
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (range (inAdjoin F x))).trans mk_range_le

private theorem le_trdeg_adjoin_iff [Finite ι] :
    #ι ≤ Algebra.trdeg F (adjoin F (range x)) ↔ AlgebraicIndependent F x := by
  let L := adjoin F (range x)
  let := adjoin_algebraic_over_generators F x
  constructor
  · intro h
    have h' : AlgebraicIndependent F (inAdjoin F x) :=
      (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
        F (A := L) (inAdjoin F x) h).1
    exact h'.map' (f := L.val) L.val.injective
  · intro h
    exact (AlgebraicIndependent.of_comp L.val (x := inAdjoin F x) h).cardinalMk_le_trdeg

private theorem trdeg_adjoin_eq_of_independent [Finite ι] (h : AlgebraicIndependent F x) :
    Algebra.trdeg F (adjoin F (range x)) = #ι :=
  le_antisymm (trdeg_adjoin_le F x) ((le_trdeg_adjoin_iff F x).mpr h)

private theorem trdeg_adjoin_singleton_le (z : ℂ) : Algebra.trdeg F (adjoin F {z}) ≤ 1 := by
  have hr : range (fun _ : Unit ↦ z) = {z} := by ext x; simp
  have h := trdeg_adjoin_le F (fun _ : Unit ↦ z)
  have e := congrArg (fun s : Set ℂ ↦ Algebra.trdeg F (adjoin F s)) hr
  rw [← e]
  simpa only [mk_punit] using h

end AdjoinRank

theorem anchor_denominator (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ blockAnchor n ∧ blockAnchor n ≠ 3 ∧ blockAnchor n ≠ 6 ∧
      blockAnchor n ≠ 12 ∧ blockAnchor n ≠ 30 := by
  unfold blockAnchor
  split_ifs <;> omega

private theorem anchor_exponent_injective :
    Function.Injective (fun n ↦ (blockAnchor n, blockExponent n)) := by
  intro i j h
  simp only [Prod.mk.injEq, blockAnchor, blockExponent] at h
  obtain ⟨h₁, h₂⟩ := h
  split_ifs at h₁ h₂ <;> omega

def gammaAdjoin (F : Type) [Field F] [Algebra F ℂ] (s : Finset ℕ) : IntermediateField F ℂ :=
  adjoin F (gammaReciprocal '' (s : Set ℕ))

/-- The number of available block generators, plus the ratio when a block occurs twice. -/
def gammaRank (s : Finset ℕ) : ℕ :=
  (s.image blockAnchor).card + if (s.image blockAnchor).card < s.card then 1 else 0

section RankFormula

variable (F : Type) [Field F] [Algebra F ℂ] [Algebra qbar F] [IsScalarTower qbar F ℂ]

private theorem coeff_mem (L : IntermediateField F ℂ) (c : qbar) : (c : ℂ) ∈ L := by
  have h := L.algebraMap_mem (algebraMap qbar F c)
  rwa [← IsScalarTower.algebraMap_apply] at h

private theorem adjoin_gamma_ratio (s : Finset ℕ)
    (gauss : GaussMultiplication) :
    (adjoin (gammaAdjoin F s) {gammaRatio}).restrictScalars F =
      adjoin F (insert gammaRatio (gammaReciprocal '' (↑(s.image blockAnchor) : Set ℕ))) := by
  obtain ⟨c, hc, hm⟩ := gamma_block_monomials gauss
  rw [gammaAdjoin, adjoin_adjoin_left, union_comm, singleton_union]
  let L := adjoin F (insert gammaRatio (gammaReciprocal '' (↑s : Set ℕ)))
  let M := adjoin F (insert gammaRatio (gammaReciprocal '' (↑(s.image blockAnchor) : Set ℕ)))
  show L = M
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro z (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin F _ (mem_insert _ _)
    · have hq : gammaRatio ∈ M := subset_adjoin F _ (mem_insert _ _)
      have ha : gammaReciprocal (blockAnchor n) ∈ M :=
        subset_adjoin F _ (mem_insert_of_mem _ ⟨blockAnchor n, Finset.mem_image_of_mem _ hn, rfl⟩)
      rw [hm n]
      exact M.mul_mem (coeff_mem F M (c n)) (M.mul_mem ha (M.pow_mem hq (blockExponent n)))
  · rintro z (rfl | ⟨a, ha, rfl⟩)
    · exact subset_adjoin F _ (mem_insert _ _)
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      have hq : gammaRatio ∈ L := subset_adjoin F _ (mem_insert _ _)
      have hg : gammaReciprocal n ∈ L :=
        subset_adjoin F _ (mem_insert_of_mem _ ⟨n, hn, rfl⟩)
      have hcq : (c n : ℂ) * gammaRatio ^ blockExponent n ≠ 0 :=
        mul_ne_zero ((map_ne_zero (algebraMap qbar ℂ)).mpr (hc n)) (pow_ne_zero _ gammaRatio_ne_zero)
      have he : gammaReciprocal (blockAnchor n) =
          gammaReciprocal n / ((c n : ℂ) * gammaRatio ^ blockExponent n) := by
        apply (eq_div_iff hcq).mpr
        rw [hm n]
        ring
      rw [he]
      exact L.div_mem hg (L.mul_mem (coeff_mem F L (c n)) (L.pow_mem hq (blockExponent n)))

private theorem gammaRatio_algebraic_of_collision (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (gauss : GaussMultiplication) (h : (s.image blockAnchor).card < s.card) :
    IsAlgebraic (gammaAdjoin F s) gammaRatio := by
  have hi : ¬ Set.InjOn blockAnchor (s : Set ℕ) := fun hi ↦
    (Finset.card_image_of_injOn hi).not_lt h
  have hp : ∃ i ∈ s, ∃ j ∈ s, blockAnchor i = blockAnchor j ∧ i ≠ j := by
    simpa [Set.InjOn, not_forall, not_imp] using hi
  obtain ⟨i, hi, j, hj, he, hne⟩ := hp
  have hdeg : blockExponent i ≠ blockExponent j :=
    fun h' ↦ hne (anchor_exponent_injective (Prod.ext he h'))
  wlog hlt : blockExponent i < blockExponent j generalizing i j
  · exact this j hj i hi he.symm hne.symm hdeg.symm (lt_of_le_of_ne (by omega) hdeg.symm)
  obtain ⟨c, hc, hm⟩ := gamma_block_monomials gauss
  let L := gammaAdjoin F s
  have hg (n : ℕ) (hn : n ∈ s) : gammaReciprocal n ∈ L :=
    subset_adjoin F _ ⟨n, hn, rfl⟩
  have hc' : (c j : ℂ) ≠ 0 := (map_ne_zero (algebraMap qbar ℂ)).mpr (hc j)
  have hi' : gammaReciprocal i ≠ 0 := gammaReciprocal_ne_zero (by have := hs i hi; omega)
  apply IsAlgebraic.of_pow (n := blockExponent j - blockExponent i) (by omega)
  have eq : gammaRatio ^ (blockExponent j - blockExponent i) =
      (c i : ℂ) * gammaReciprocal j / ((c j : ℂ) * gammaReciprocal i) := by
    apply (eq_div_iff (mul_ne_zero hc' hi')).mpr
    have hpow : gammaRatio ^ (blockExponent j - blockExponent i) *
        gammaRatio ^ blockExponent i = gammaRatio ^ blockExponent j := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hm i, hm j, he, ← hpow]
    ring
  rw [eq]
  exact isAlgebraic_algebraMap (A := ℂ) (⟨_, L.div_mem
    (L.mul_mem (coeff_mem F L (c i)) (hg j hj))
    (L.mul_mem (coeff_mem F L (c j)) (hg i hi))⟩ : L)

theorem gammaAdjoin_trdeg (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) (gauss : GaussMultiplication)
    (h : AlgebraicIndependent F blockGenerators) :
    Algebra.trdeg F (gammaAdjoin F s) = (gammaRank s : Cardinal) := by
  classical
  let A := s.image blockAnchor
  let L := gammaAdjoin F s
  let M := adjoin L {gammaRatio}
  let N := adjoin F (insert gammaRatio (gammaReciprocal '' (↑A : Set ℕ)))
  let x : Option (↑A) → ℂ := fun i ↦ i.elim gammaRatio (fun n ↦ gammaReciprocal n.val)
  let e (i : Option (↑A)) : Option AnchorDen := i.map fun n ↦
    ⟨n.val, by
      obtain ⟨k, hk, hkn⟩ := Finset.mem_image.mp n.property
      rw [← hkn]
      exact anchor_denominator k (hs k hk)⟩
  have hej : Function.Injective e := Option.map_injective fun n m he ↦
    Subtype.ext (congrArg (fun z : AnchorDen ↦ z.val) he)
  have ex : blockGenerators ∘ e = x := by funext i; cases i <;> rfl
  have hx : AlgebraicIndependent F x := ex ▸ h.comp e hej
  have hr : range x = insert gammaRatio (gammaReciprocal '' (↑A : Set ℕ)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact mem_insert _ _
      | some n => exact mem_insert_of_mem _ ⟨n, n.property, rfl⟩
    · rintro (rfl | ⟨n, hn, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨n, hn⟩, rfl⟩
  have hN : Algebra.trdeg F N = (A.card : Cardinal) + 1 := by
    change Algebra.trdeg F (adjoin F (insert gammaRatio (gammaReciprocal '' (↑A : Set ℕ)))) = _
    rw [← hr, trdeg_adjoin_eq_of_independent F x hx, mk_option, mk_coe_finset]
  have he : M.restrictScalars F = N := adjoin_gamma_ratio F s gauss
  have hsum : Algebra.trdeg F L + Algebra.trdeg L M = (A.card : Cardinal) + 1 := by
    rw [trdeg_add_eq F L (A := M)]
    change Algebra.trdeg F (M.restrictScalars F) = _
    rwa [he]
  change Algebra.trdeg F L = ↑(A.card + if A.card < s.card then 1 else 0)
  by_cases hd : A.card < s.card
  · let : Algebra.IsAlgebraic L M :=
      isAlgebraic_adjoin_simple (gammaRatio_algebraic_of_collision F s hs gauss hd).isIntegral
    rw [trdeg_eq_zero (R := L) (A := M), add_zero] at hsum
    simpa [hd] using hsum
  · have hcard : A.card = s.card :=
      le_antisymm Finset.card_image_le (Nat.le_of_not_gt hd)
    have hL : Algebra.trdeg F L ≤ (s.card : Cardinal) := by
      change Algebra.trdeg F (adjoin F (gammaReciprocal '' (↑s : Set ℕ))) ≤ _
      rw [Set.image_eq_range, ← mk_coe_finset]
      exact trdeg_adjoin_le F (fun n : ↑s ↦ gammaReciprocal n.val)
    have hM : Algebra.trdeg L M ≤ 1 := trdeg_adjoin_singleton_le L gammaRatio
    have hLf : Algebra.trdeg F L < ℵ₀ := hL.trans_lt natCast_lt_aleph0
    have hMf : Algebra.trdeg L M < ℵ₀ := hM.trans_lt one_lt_aleph0
    have hnat := congrArg Cardinal.toNat hsum
    rw [toNat_add hLf hMf, ← Nat.cast_one, ← Nat.cast_add, toNat_natCast, hcard] at hnat
    have hMn : (Algebra.trdeg L M).toNat ≤ 1 :=
      by simpa using (toNat_le_iff_le_of_lt_aleph0 hMf one_lt_aleph0).mpr hM
    have hLn : (Algebra.trdeg F L).toNat ≤ s.card :=
      by simpa using (toNat_le_iff_le_of_lt_aleph0 hLf natCast_lt_aleph0).mpr hL
    have hEq : (Algebra.trdeg F L).toNat = s.card := by omega
    simpa [hd, hcard, hEq] using (cast_toNat_of_lt_aleph0 hLf).symm

theorem finite_gamma_independent_iff (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (gauss : GaussMultiplication) (h : AlgebraicIndependent F blockGenerators) :
    AlgebraicIndependent F (fun n : ↑s ↦ gammaReciprocal n.val) ↔
      s.card ≤ (s.image blockAnchor).card + 1 := by
  have he : range (fun n : ↑s ↦ gammaReciprocal n.val) = gammaReciprocal '' (↑s : Set ℕ) := by
    ext z
    exact ⟨fun ⟨n, e⟩ ↦ ⟨n, n.property, e⟩, fun ⟨n, hn, e⟩ ↦ ⟨⟨n, hn⟩, e⟩⟩
  have ht := congrArg (fun t : Set ℂ ↦ Algebra.trdeg F (adjoin F t)) he
  rw [← le_trdeg_adjoin_iff F, ht, ← gammaAdjoin, gammaAdjoin_trdeg F s hs gauss h,
    mk_coe_finset, Nat.cast_le]
  have hc : (s.image blockAnchor).card ≤ s.card := Finset.card_image_le
  unfold gammaRank
  split_ifs <;> omega

end RankFormula
end ReciprocalGamma
