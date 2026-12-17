module

public import OML.PolylogDepth.Series
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Choosing representatives in an additive quotient

These lemmas implement the linear algebra in the proof of Theorem C.
The indices of an independent family are the original complex numbers.
In particular, taking the image of a set in a quotient cannot silently
identify two different prescribed values.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Generators

open Set Submodule

abbrev Base := IntermediateField k ℂ

/-- View the coefficient field as a vector subspace over the algebraic numbers. -/
abbrev space (W : Base) : Submodule k ℂ := W.toSubalgebra.toSubmodule

theorem mem_mod_iff {V : Submodule k ℂ} {s : Set ℂ} {x : ℂ} :
    V.mkQ x ∈ span k (V.mkQ '' s) ↔ x ∈ V ⊔ span k s := by
  rw [← map_span, ← mem_comap, comap_map_eq, ker_mkQ, sup_comm]

theorem span_le_algebra (s : Set ℂ) (A : Subalgebra L ℂ) (hs : s ⊆ A) :
    span k s ≤ (A.restrictScalars k).toSubmodule :=
  span_le.mpr hs

/-- A combination of the representatives modulo W belongs to their
polynomial algebra over W. -/
theorem mem_adjoin_of_mod {W : Base} {s : Set ℂ} {x : ℂ}
    (h : x ∈ space W ⊔ span k s) : x ∈ Algebra.adjoin W s := by
  let A := Algebra.adjoin W s
  have ha : span k s ≤ (A.restrictScalars k).toSubmodule :=
    span_le.mpr Algebra.subset_adjoin
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp h
  exact A.add_mem (A.algebraMap_mem ⟨y, hy⟩) (ha hz)

/-- Algebraic independence over an enlarged coefficient field forces
linear independence in the additive quotient by any k-subspace of it. -/
theorem independent_mod {W : Base} {V : Submodule k ℂ} {s : Set ℂ}
    (hs : AlgebraicIndepOn W id s) (hV : V ≤ space W) :
    LinearIndepOn k V.mkQ s := by
  refine linearIndepOn_iff_notMem_span.mpr fun x hx hsp => ?_
  have h := (AlgebraicIndepOn.insert_iff (show x ∉ s \ {x} by simp)).mp
    (show AlgebraicIndepOn W id (insert x (s \ {x})) by
      rwa [insert_sdiff_singleton, insert_eq_of_mem hx])
  have ht := h.2
  rw [image_id] at ht
  have ha : x ∈ Algebra.adjoin W (s \ {x}) :=
    mem_adjoin_of_mod ((sup_le_sup_right hV (span k (s \ {x}))) (mem_mod_iff.mp hsp))
  exact ht (isAlgebraic_algebraMap (⟨x, ha⟩ : Algebra.adjoin W (s \ {x})))

/-- The basis argument in the second paragraph of the proof of Theorem C.
The hypothesis `lift` is the forward implication from linear independence
in the quotient to algebraic independence in the linear criterion.
Here `B` is a set of series and `C` a set of path coefficients. -/
theorem span_mod_of_polynomial_generation {W : Base} {C B : Set ℂ}
    (hB : B ⊆ span k C) (hgen : C ⊆ Algebra.adjoin W B)
    (lift : ∀ s : Set ℂ, s ⊆ span k C → LinearIndepOn k (space W).mkQ s →
      AlgebraicIndepOn W id s) :
    span k C ≤ space W ⊔ span k B := by
  let V := space W
  let h0 := linearIndepOn_empty k V.mkQ
  let e : (∅ : Set ℂ) ⊆ B := empty_subset _
  let b := h0.extend e
  have hb : b ⊆ B := h0.extend_subset e
  have hi : LinearIndepOn k V.mkQ b := h0.linearIndepOn_extend e
  have ha : Algebra.adjoin W B ≤ Algebra.adjoin W b := by
    refine Algebra.adjoin_le fun y hy => mem_adjoin_of_mod (mem_mod_iff.mp ?_)
    exact h0.image_subset_span_image_extend e ⟨y, hy, rfl⟩
  apply span_le.mpr
  intro x hx
  by_contra h
  have hxb : V.mkQ x ∉ span k (V.mkQ '' b) := fun hm =>
    h ((sup_le_sup_left (span_mono hb) V) (mem_mod_iff.mp hm))
  have hnb : x ∉ b := fun hmem => hxb (subset_span (mem_image_of_mem _ hmem))
  have hin := lift (insert x b)
    (insert_subset (subset_span hx) (hb.trans hB)) (hi.insert hxb)
  have ht := ((AlgebraicIndepOn.insert_iff hnb).mp hin).2
  rw [image_id] at ht
  exact ht (isAlgebraic_algebraMap (⟨x, ha (hgen hx)⟩ : Algebra.adjoin W b))

/-- If the next block is independent modulo V and the preceding
representatives, the union stays independent modulo V. -/
theorem union_mod {V U : Submodule k ℂ} {s t : Set ℂ}
    (hs : LinearIndepOn k V.mkQ s) (ht : LinearIndepOn k U.mkQ t)
    (h : V ⊔ span k s ≤ U) : LinearIndepOn k V.mkQ (s ∪ t) := by
  apply hs.union_of_quotient
  let q := V.liftQ U.mkQ (by rw [ker_mkQ]; exact le_sup_left.trans h)
  let Y := span k (V.mkQ '' s)
  have hY : Y ≤ LinearMap.ker q := by
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change U.mkQ x = 0
    exact (Quotient.mk_eq_zero U).mpr (h (mem_sup_right (subset_span hx)))
  exact LinearIndepOn.of_comp (Y.liftQ q hY) ht

/-- A family with an infinite independent subfamily modulo V cannot
be spanned by finitely many classes. -/
theorem infinite_of_independent_mod {V : Submodule k ℂ} {s t : Set ℂ}
    (ht : t.Infinite) (hi : LinearIndepOn k V.mkQ t)
    (hs : ∀ x ∈ t, x ∈ V ⊔ span k s) : s.Infinite := by
  intro hfin
  have hle : range (fun x : t => V.mkQ x) ⊆ span k (V.mkQ '' s) := by
    rintro _ ⟨x, rfl⟩
    exact mem_mod_iff.mpr (hs x x.property)
  let : Finite (V.mkQ '' s) := (hfin.image V.mkQ).to_subtype
  have hh : Finite t := LinearIndependent.finite_of_le_span_finite
    (fun x : t => V.mkQ x) hi (V.mkQ '' s) hle
  exact ht (Set.finite_coe_iff.mp hh)

/-- Combining independent coordinates in larger weight with the
already chosen coordinates in smaller weight. -/
theorem union_over_field {W : Base} {s t : Set ℂ} (hL : L ≤ W)
    (hs : AlgebraicIndepOn L id s) (hsW : s ⊆ W)
    (ht : AlgebraicIndepOn W id t) : AlgebraicIndepOn L id (s ∪ t) := by
  let _ := (IntermediateField.inclusion hL).toAlgebra
  have : IsScalarTower L W ℂ := .of_algebraMap_eq fun _ => rfl
  have hi : AlgebraicIndependent L (Sum.elim (fun x : t => (x : ℂ)) (fun x : s => (x : ℂ))) :=
    AlgebraicIndependent.sumElim_of_tower (S := W) hs
      (by rintro _ ⟨x, rfl⟩; exact ⟨⟨x.val, hsW x.property⟩, rfl⟩) ht
  refine hi.to_subtype_range' ?_
  ext z
  constructor
  · rintro ⟨x | x, rfl⟩
    · exact Or.inr x.property
    · exact Or.inl x.property
  · rintro (hz | hz)
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩

end PolylogDepth.Generators
