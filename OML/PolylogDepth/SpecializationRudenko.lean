module

public import OML.PolylogDepth.SpecializationBoundary
public import OML.PolylogDepth.SpecializationReplacement
public import OML.PolylogDepth.SpecializationCuts
public import OML.PolylogDepth.SpecializationUpper

/-!
# Reduction using the ambient Hodge integral formulas

The external identities are stated directly on the integral classes
over k and k(t). Correlators are reconstructed by the recurrence in
the reduction section. The algebra of algebraic-label frames, its grading, its
cut filtration and the comparison of the two quotients are derived.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Hopf Finset
open scoped Classical

variable {K H U V : Type*} [Field K] [CommRing H] [Bialgebra ℚ H]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V] {n : ℕ}

/-- A term in the finite formula for a quadrangular polylogarithm.
The set of block starts encodes the generalized indices of (2.14). -/
structure Summand (n : ℕ) (K : Type*) where
  coefficient : ℚ
  starts : Finset (Fin n)
  depth : starts.card ≤ n / 2
  arguments : Fin n → K

def Summand.value (t : Summand n K) (π : K → (Fin n → K) → K → V) : V :=
  (-1 : ℚ)^t.starts.card • π 0 (letters t.starts t.arguments)
    (∏ j ∈ t.starts, t.arguments j)

/-- [Rudenko, Theorem 5.8 and Corollary 5.9](https://arxiv.org/pdf/2012.05599v2#page=49)
on the common open where the cross-ratios and variations are defined.
We retain the disjoint blocks of quadrangles. The condition on
consecutive products in Lemma `spec` follows by shrinking this open. -/
def RudenkoExpansion (π : RatFunc K → (Fin n → RatFunc K) → RatFunc K → U) : Prop :=
  ∃ S : Finset (MvPolynomial (Vertex n) K), (∀ P ∈ S, P ≠ 0) ∧
    ∀ v : Vertex n → RatFunc K, (∀ P ∈ S, MvPolynomial.eval₂ RatFunc.C v P ≠ 0) →
      ∃ L : List (Summand n (RatFunc K)), (∀ t ∈ L, Quad.Blocks v t.starts t.arguments) ∧
        QLi (recursiveCor π) v =
        (L.map fun t => t.coefficient • t.value π).sum

theorem RudenkoExpansion.quadrangulation
    {π : RatFunc K → (Fin n → RatFunc K) → RatFunc K → U}
    (h : RudenkoExpansion π) (hc : CorrelationIdentity π (recursiveCor π)) :
    Quadrangulation (recursiveCor π) := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨∏ P ∈ S ∪ Quad.conditions _ K, P, prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro P hP
    exact (mem_union.mp hP).elim (hS P) (Quad.conditions_ne P)
  intro v hv
  rw [MvPolynomial.eval₂_prod, prod_ne_zero_iff] at hv
  obtain ⟨L, hblocks, hL⟩ := h v (fun P hP => hv P (mem_union_left _ hP))
  rw [hL]
  apply list_sum_mem
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨t.starts, t.arguments, t.depth,
    (hblocks t ht).consecutive RatFunc.C (fun P hP => hv P (mem_union_right _ hP)),
    by rw [generalizedLi, Summand.value, hc.integral_eq]⟩

/-- The projection to the ambient quotient by products in weight n. -/
def ambientIntegral (J : Entry → H) (hn : 2 ≤ n) (x : k) (w : Fin n → k) (z : k) :
    Classes H :=
  Submodule.Quotient.mk (J ⟨n, by omega, x, w, z⟩)

/-- The Hodge input to the proof of specialization. Equations (2.11)
and (2.12) and Example 2.5 refer to [Rudenko](https://arxiv.org/pdf/2012.05599v2#page=18).
The first identity is used both on frames and on variations.
The [specialization of endpoint-regular integrals](https://arxiv.org/pdf/math/0202154v2#page=53)
enters via `Replacement.Laws`. The resulting rational correlator rule is
derived in Lemma `spec` of the manuscript. -/
structure Variations (J : Entry → H) (U : Type*) [AddCommGroup U] [Module ℚ U]
    (n : ℕ) (hn : 2 ≤ n) where
  family : RatFunc k → (Fin n → RatFunc k) → RatFunc k → U
  point_identity : CorrelationIdentity (ambientIntegral J hn) (recursiveCor (ambientIntegral J hn))
  family_identity : CorrelationIdentity family (recursiveCor family)
  cyclic (c : Slot n → k) :
    recursiveCor (ambientIntegral J hn) (fun i => c (i+1)) = recursiveCor (ambientIntegral J hn) c
  repeated (a b : k) :
    recursiveCor (ambientIntegral J hn) (fun i => if i = 0 then a else b) = 0
  expansion : RudenkoExpansion family
  sp : U →ₗ[ℚ] Classes H
  family_cyclic (c : Slot n → RatFunc k) :
    recursiveCor family (fun i => c (i+1)) = recursiveCor family c
  laws : Replacement.Laws family (ambientIntegral J hn) sp hn

variable {J : Entry → H} {hn : 2 ≤ n}

/-- Compatibility with the quotient map needs no further hypothesis
once the smaller algebra is realized inside the ambient one. -/
def Variations.input (v : Variations J U n hn) (D : HodgeCuts J) :
    letI : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
    CorrelatorInput (liftEntry J) ((stable_cuts J D.formula).inclusion Subtype.val_injective) U n hn :=
  letI : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  { cor := recursiveCor (ambientIntegral J hn)
    family := recursiveCor v.family
    sp := v.sp
    laws := ⟨cyclic_of_step v.cyclic, v.repeated⟩
    constant_zero := v.family_identity.recursive_constant 0
    specialization := v.laws.specializes v.family_identity v.point_identity v.family_cyclic v.cyclic
    quadrangulation := v.expansion.quadrangulation v.family_identity
    projection := fun x w z => (v.point_identity.integral_eq x w z).symm }

/-- Restrict a character on the finite subcategory to its intersection
with the subalgebra generated by the algebraic-label frames. -/
theorem FiniteEvaluation.restrict (eval : FiniteEvaluation J) (D : HodgeCuts J) :
    letI : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
    FiniteEvaluation (liftEntry J) := by
  let : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
  intro F
  obtain ⟨B, φ, hφ⟩ := eval F
  let f := (frameAlgebra J).val
  let T := B.comap f
  let g : T →ₐ[ℚ] B := (f.comp T.val).codRestrict B (fun x => x.property)
  refine ⟨T, φ.comp g, ?_⟩
  intro e he
  obtain ⟨hm, hv⟩ := hφ e he
  exact ⟨hm, hv⟩

/-- Proposition (upper) using only ambient framed objects and the geometric
identities of the reduction section. The conclusion is the original rational
congruence for the specified branches. -/
theorem upper_of_hodge (D : HodgeCuts J)
    (C : ∀ n (hn : 2 ≤ n), Variations J U n hn)
    (eval : FiniteEvaluation J) (paths : PathFactorization) : HalfWeightReduction := by
  let : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
  exact upper D.framing (fun n hn => (C n hn).input D) (eval.restrict D) paths

end PolylogDepth.Specialization
