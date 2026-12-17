module

public import OML.PolylogDepth.HopfWeights
public import OML.PolylogDepth.SpecializationFrames

/-!
# The algebraic-label subalgebra from Rudenko's cut coproduct

The formula in [Rudenko, (2.5)](https://arxiv.org/pdf/2012.05599v2#page=17)
is a sum over all subsequences of the inner labels. The complementary
intervals form the left tensor factor, while the retained subsequence
forms the right factor. Empty integrals are units.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Hopf Bialgebra Coalgebra
open scoped TensorProduct

/-- A nonempty gap gives a single integral. An empty gap gives the empty
product, including when its endpoints coincide. -/
def intervalEntry (x : k) (w : List k) (z : k) : List Entry :=
  if h : 0 < w.length then [⟨w.length, h, x, w.get, z⟩] else []

@[simp] theorem interval_weight (x : k) (w : List k) (z : k) :
    total Entry.wt (intervalEntry x w z) = w.length := by
  unfold intervalEntry
  split
  · simp [total]
  · simp only [total, List.map_nil, List.sum_nil]
    omega

/-- For the next inner label a, either continue the current interval
or close it at a and retain a in the right tensor factor. The list
records multiplicity even for repeated labels. -/
def cutWords (z : k) : k → List k → List k → List (List Entry × List k)
  | x, w, [] => [(intervalEntry x w z, [])]
  | x, w, a :: u => cutWords z x (w ++ [a]) u ++
      (cutWords z a [] u).map fun t => (intervalEntry x w a ++ t.1, a :: t.2)

theorem cut_weight (z x : k) (w u : List k) (t : List Entry × List k)
    (ht : t ∈ cutWords z x w u) : total Entry.wt t.1 + t.2.length = w.length + u.length := by
  induction u generalizing x w t with
  | nil =>
    simp only [cutWords, List.mem_singleton] at ht
    rw [ht]
    simp
  | cons a u ih =>
    rw [cutWords, List.mem_append] at ht
    rcases ht with ht | ht
    · have h := ih x (w ++ [a]) t ht
      rw [List.length_append, List.length_singleton] at h
      rw [List.length_cons]
      omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      have h := ih a [] r hr
      have he (l m : List Entry) : total Entry.wt (l ++ m) = total Entry.wt l + total Entry.wt m :=
        by simp [total]
      simp only [List.length_nil, zero_add] at h
      simp only [he, interval_weight, List.length_cons]
      omega

variable {A H : Type*} [CommRing A] [Algebra ℚ A] [CommRing H] [Bialgebra ℚ H]

def cutSum (I : Entry → A) (e : Entry) : A ⊗[ℚ] A :=
  ((cutWords e.target e.source [] (List.ofFn e.labels)).map fun t =>
    monomial I t.1 ⊗ₜ[ℚ] monomial I (intervalEntry e.source t.2 e.target)).sum

theorem map_cutSum (I : Entry → A) (f : A →ₐ[ℚ] H) (e : Entry) :
    TensorProduct.map f.toLinearMap f.toLinearMap (cutSum I e) = cutSum (f ∘ I) e := by
  rw [cutSum, map_list_sum, List.map_map, cutSum]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    monomial, map_list_prod, List.map_map]

theorem cutSum_weight (J : Entry → H) (e : Entry) :
    cutSum J e ∈ cutPairs (byWeight J Entry.wt) e.wt := by
  apply list_sum_mem
  intro t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have hw := cut_weight e.target e.source [] (List.ofFn e.labels) r hr
  rw [List.length_nil, zero_add, List.length_ofFn] at hw
  refine Submodule.subset_span ⟨_, _, _, _, ?_, monomial_mem J Entry.wt r.1,
    monomial_mem J Entry.wt (intervalEntry e.source r.2 e.target), rfl⟩
  rwa [interval_weight]

/-- The subalgebra A is defined in H by the indicated generators. -/
abbrev frameAlgebra (J : Entry → H) := Algebra.adjoin ℚ (Set.range J)

def liftEntry (J : Entry → H) (e : Entry) : frameAlgebra J :=
  ⟨J e, Algebra.subset_adjoin ⟨e, rfl⟩⟩

theorem lifted_generate (J : Entry → H) :
    Algebra.adjoin ℚ (Set.range (liftEntry J)) = ⊤ := by
  let B := frameAlgebra J
  have he : B.val '' Set.range (liftEntry J) = Set.range J :=
    (Set.range_comp B.val (liftEntry J)).symm
  have hm : (Algebra.adjoin ℚ (Set.range (liftEntry J))).map B.val = B := by
    rw [← Algebra.adjoin_image, he]
  apply top_unique
  intro x _
  have hx : B.val x ∈ (Algebra.adjoin ℚ (Set.range (liftEntry J))).map B.val := by
    rw [hm]
    exact x.property
  obtain ⟨y, hy, he⟩ := Subalgebra.mem_map.mp hx
  exact (show y = x from Subtype.ext he) ▸ hy

/-- Rudenko (2.5) on the generators implies stability of the entire
subalgebra, by multiplicativity of the ambient coproduct. -/
theorem stable_cuts (J : Entry → H) (hc : ∀ e, comul (R := ℚ) (J e) = cutSum J e) :
    Stable (frameAlgebra J).val := by
  let B := frameAlgebra J
  let g := Algebra.TensorProduct.map B.val B.val
  rintro ⟨x, hx⟩
  change ∃ t, g t = comul (R := ℚ) x
  induction hx using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨e, rfl⟩ := hy
    refine ⟨cutSum (liftEntry J) e, ?_⟩
    rw [hc]
    exact map_cutSum (liftEntry J) B.val e
  | algebraMap q =>
    exact ⟨algebraMap ℚ _ q, by rw [g.commutes, comul_algebraMap]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s+t, by rw [map_add, hs, ht, map_add]⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s*t, by rw [map_mul, hs, ht, comul_mul]⟩

/-- The ambient connected graded algebra of framed objects, the
homogeneous classes J of the framed integrals and Rudenko's formula.
The smaller algebra and its filtration are constructed below. -/
structure HodgeCuts (J : Entry → H) where
  grading : ℕ → Submodule ℚ H
  graded : GradedAlgebra grading
  connected (x : H) (hx : x ∈ grading 0) : ∃ q : ℚ, x = algebraMap ℚ H q
  comul_graded (n : ℕ) (x : H) (hx : x ∈ grading n) :
    comul (R := ℚ) x ∈ cutPairs grading n
  homogeneous (e : Entry) : J e ∈ grading e.wt
  formula (e : Entry) : comul (R := ℚ) (J e) = cutSum J e

variable {J : Entry → H}

def HodgeCuts.framing (D : HodgeCuts J) :
    letI : Bialgebra ℚ (frameAlgebra J) := (stable_cuts J D.formula).bialgebra Subtype.val_injective
    Framing (liftEntry J) ((stable_cuts J D.formula).inclusion Subtype.val_injective) := by
  let B := frameAlgebra J
  let h := stable_cuts J D.formula
  have hinj : Function.Injective B.val := Subtype.val_injective
  letI : Bialgebra ℚ B := h.bialgebra hinj
  letI := D.graded
  have hc (e : Entry) : comul (R := ℚ) (liftEntry J e) = cutSum (liftEntry J) e := by
    apply tensor_injective B.val.toLinearMap B.val.toLinearMap hinj hinj
    exact (h.map_delta hinj (liftEntry J e)).trans
      ((D.formula e).trans (map_cutSum (liftEntry J) B.val e).symm)
  exact {
    cuts := generatedFiltration (liftEntry J) Entry.wt Entry.positive (lifted_generate J)
      (fun e => by rw [hc]; exact cutSum_weight _ _)
    ambientCuts := ofGrading D.grading
      (DirectSum.Decomposition.isInternal D.grading).submodule_iSup_eq_top D.connected D.comul_graded
    injective := hinj
    grading := byWeight (liftEntry J) Entry.wt
    graded := inducedGrading (liftEntry J) Entry.wt (lifted_generate J) B.val hinj
      D.grading D.homogeneous
    homogeneous := generator_mem _ _
    positive := fun e => mem_positive.mpr
      (counit_positive_weight D.grading e.positive (D.homogeneous e)
        (D.comul_graded _ _ (D.homogeneous e)))
    generated := lifted_generate J }

end PolylogDepth.Specialization
