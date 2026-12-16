import OML.ReciprocalGamma.Independence
import OML.ReciprocalGamma.DeletionRanks
import OML.ReciprocalGamma.DeletionPatterns

/-! The finite rank formula, optimal deletions, and the sharp threshold without π. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence
open Set IntermediateField Cardinal

private theorem gammaRank_by_blocks (s : Finset ℕ) :
    gammaRank s = (s \ exceptionalDenominators).card + occupiedBlocks s +
      if doubledBlock s then 1 else 0 := by
  unfold gammaRank
  simp only [duplicate_anchor_iff]
  rw [image_card_by_blocks]

theorem gamma_rank_over_qbar (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    Algebra.trdeg qbar (gammaAdjoin qbar s) =
      ↑((s \ exceptionalDenominators).card + occupiedBlocks s + if doubledBlock s then 1 else 0) := by
  rw [← gammaRank_by_blocks]
  exact gammaAdjoin_trdeg qbar s hs gaussMultiplication
    (blockGenerators_independent basis_pi_independent)

theorem gamma_rank_over_auxiliary (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    Algebra.trdeg auxiliaryField (gammaAdjoin auxiliaryField s) =
      ↑((s \ exceptionalDenominators).card + occupiedBlocks s + if doubledBlock s then 1 else 0) := by
  rw [← gammaRank_by_blocks]
  exact gammaAdjoin_trdeg auxiliaryField s hs gaussMultiplication
    (blockGenerators_independent (piFamily_independent_over_auxiliary basis_joint))

private theorem gamma_set_independent_of_generators (F : Type)
    [Field F] [Algebra F ℂ] [Algebra qbar F] [IsScalarTower qbar F ℂ]
    (h : AlgebraicIndependent F blockGenerators) (S : Set ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
    AlgebraicIndependent F (fun n : S ↦ gammaReciprocal n.val) ↔ fewRepeats (exceptionalPart S) := by
  constructor
  · intro hS
    let e (n : ↑(exceptionalPart S)) : S := ⟨n.val, (mem_exceptionalPart.mp n.property).2⟩
    have he : Function.Injective e := fun _ _ he ↦
      Subtype.ext (congrArg (fun z : S ↦ z.val) he)
    exact (finite_gamma_independent_iff F _ (fun n hn ↦ hs n (mem_exceptionalPart.mp hn).2)
      gaussMultiplication h).mp (hS.comp e he)
  · intro he
    classical
    apply algebraicIndependent_of_finite_type
    intro t ht
    let s := ht.toFinset.image (Subtype.val : S → ℕ)
    have hsub : (↑s : Set ℕ) ⊆ S := by
      intro n hn
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      exact j.property
    have hfin : fewRepeats s := by
      apply (fewRepeats_inter s).mpr (fewRepeats_mono ?_ he)
      intro n hn
      exact mem_exceptionalPart.mpr ⟨(Finset.mem_inter.mp hn).2, hsub (Finset.mem_inter.mp hn).1⟩
    let e (n : t) : ↑s := ⟨n.val.val,
      Finset.mem_image_of_mem _ (ht.mem_toFinset.mpr n.property)⟩
    have hei : Function.Injective e := fun _ _ ee ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↑s ↦ z.val) ee))
    exact ((finite_gamma_independent_iff F s (fun n hn ↦ hs n (hsub hn))
      gaussMultiplication h).mpr hfin).comp e hei

theorem gamma_set_independent_iff (S : Set ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
    AlgebraicIndependent qbar (fun n : S ↦ gammaReciprocal n.val) ↔
      blockSelection (exceptionalPart S) :=
  (gamma_set_independent_of_generators qbar (blockGenerators_independent basis_pi_independent)
    S hs).trans (exceptional_fewRepeats_iff S)

private theorem auxiliaryValues_independent : AlgebraicIndependent qbar auxiliaryValues := by
  let e : (ℕ ⊕ ℕ) ⊕ Nat.Primes → (ℕ ⊕ ℕ) ⊕ Nat.Primes ⊕ Option BasisDen :=
    Sum.elim Sum.inl (fun p ↦ Sum.inr (Sum.inl p))
  have he : Function.Injective e := by
    rintro (a | a) (b | b) he <;> simp_all [e]
  have hr : FourRows.numerical (fun i : BasisDen ↦ reciprocal i.val) ∘ e = auxiliaryValues := by
    funext i
    cases i <;> rfl
  exact hr ▸ basis_joint.comp e he

/-- Adjoin the prime logarithms, odd zeta values and even beta values to a family. -/
def withAuxiliary {ι : Type} (x : ι → ℂ) : ι ⊕ ((ℕ ⊕ ℕ) ⊕ Nat.Primes) → ℂ :=
  Sum.elim x auxiliaryValues

theorem joint_gamma_set_independent_iff (S : Set ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
    AlgebraicIndependent qbar (withAuxiliary fun n : S ↦ gammaReciprocal n.val) ↔
      blockSelection (exceptionalPart S) := by
  unfold withAuxiliary
  rw [AlgebraicIndependent.sumElim_iff, and_iff_right auxiliaryValues_independent,
    ← IntermediateField.algebraicIndependent_adjoin_iff]
  exact (gamma_set_independent_of_generators auxiliaryField
    (blockGenerators_independent (piFamily_independent_over_auxiliary basis_joint)) S hs).trans
    (exceptional_fewRepeats_iff S)

theorem joint_retained_independent_iff (r : Finset ℕ) :
    AlgebraicIndependent qbar (withAuxiliary fun n : retainedDenominators r ↦ gammaReciprocal n.val) ↔
      fewRepeats (exceptionalDenominators \ r) := by
  rw [joint_gamma_set_independent_iff _ (fun _ hn ↦ hn.1), ← exceptional_fewRepeats_iff,
    exceptionalPart_retained]

theorem minimum_deletions (r : Finset ℕ)
    (h : AlgebraicIndependent qbar (withAuxiliary fun n : retainedDenominators r ↦
      gammaReciprocal n.val)) : 3 ≤ r.card :=
  deletions_card_ge_three ((joint_retained_independent_iff r).mp h)

theorem three_deletions_joint_iff (r : Finset ℕ) (hr : r.card = 3) :
    AlgebraicIndependent qbar (withAuxiliary fun n : retainedDenominators r ↦ gammaReciprocal n.val) ↔
      r ⊆ exceptionalDenominators ∧ deletionPattern r := by
  rw [joint_retained_independent_iff, ← mem_minimalDeletionSets_iff r hr,
    minimalDeletionSets_patterns]
  simp [hr]

theorem minimalDeletionSets_exact (r : Finset ℕ) :
    r ∈ minimalDeletionSets ↔ r.card = 3 ∧
      AlgebraicIndependent qbar (withAuxiliary fun n : retainedDenominators r ↦
        gammaReciprocal n.val) := by
  rw [joint_retained_independent_iff]
  refine ⟨?_, fun ⟨hr, h⟩ ↦ (mem_minimalDeletionSets_iff r hr).mpr h⟩
  intro h
  have hr := (minimalDeletionSets_patterns r |>.mp h).2.1
  exact ⟨hr, (mem_minimalDeletionSets_iff r hr).mp h⟩

theorem example_deletions (r : Finset ℕ)
    (hr : r ∈ ({({3, 4, 5} : Finset ℕ), {2, 3, 4}, {6, 12, 30}} : Finset (Finset ℕ))) :
    AlgebraicIndependent qbar (withAuxiliary fun n : retainedDenominators r ↦ gammaReciprocal n.val) := by
  apply (minimalDeletionSets_exact r).mp _ |>.2
  simp at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem tail_five_joint :
    AlgebraicIndependent qbar (withAuxiliary fun n : StartingDen 5 ↦ gammaReciprocal n.val) := by
  have h := example_deletions {2, 3, 4} (by decide)
  let e (n : StartingDen 5) : retainedDenominators {2, 3, 4} := ⟨n.val, by
    have hn := n.property
    simp [retainedDenominators]
    omega⟩
  have he : (withAuxiliary fun n : retainedDenominators {2, 3, 4} ↦ gammaReciprocal n.val) ∘
      Sum.map e id = withAuxiliary (fun n : StartingDen 5 ↦ gammaReciprocal n.val) := by
    funext i
    cases i <;> rfl
  exact he ▸ h.comp (Sum.map e id)
    (Sum.map_injective.mpr ⟨fun _ _ he ↦
      Subtype.ext (congrArg (fun z : retainedDenominators {2, 3, 4} ↦ z.val) he),
      Function.injective_id⟩)

theorem optimal_gamma_start (b : ℕ) :
    AlgebraicIndependent qbar (fun n : StartingDen b ↦ gammaReciprocal n.val) ↔ 5 ≤ b := by
  constructor
  · intro h
    by_contra hb
    let s : Finset ℕ := {4, 5, 12, 30}
    have hs (n : ℕ) (hn : n ∈ s) : 4 ≤ n := by simp [s] at hn; omega
    let e (n : ↑s) : StartingDen b := ⟨n.val, by have := hs n n.property; omega⟩
    have hei : Function.Injective e := fun _ _ he ↦
      Subtype.ext (congrArg (fun z : StartingDen b ↦ z.val) he)
    have hfin := (finite_gamma_independent_iff qbar s (fun n hn ↦ by have := hs n hn; omega)
      gaussMultiplication (blockGenerators_independent basis_pi_independent)).mp (h.comp e hei)
    exact (by decide : ¬ fewRepeats ({4, 5, 12, 30} : Finset ℕ)) hfin
  · intro hb
    let e (n : StartingDen b) : StartingDen 5 ⊕ ((ℕ ⊕ ℕ) ⊕ Nat.Primes) :=
      Sum.inl ⟨n.val, hb.trans n.property⟩
    exact tail_five_joint.comp e
      (fun _ _ he ↦ Subtype.ext (congrArg (fun z : StartingDen 5 ↦ z.val) (Sum.inl.inj he)))

end ReciprocalGamma
