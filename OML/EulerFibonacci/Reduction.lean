import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Span.Basic
import OML.EulerFibonacci.Matrices
import OML.EulerFibonacci.Values

/-! # The passage from coefficient matrices to numerical spanning -/

namespace EulerFibonacci

noncomputable section

open scoped BigOperators

def decodeParts (s : List Bool) : List ℕ+ :=
  s.map fun a => if a then 2 else 1

private def encodeParts (s : List ℕ+) : List Bool :=
  s.map fun a => a == 2

private theorem decodeParts_weight (s : List Bool) :
    ((decodeParts s).map (fun p : ℕ+ => (p : ℕ))).sum = blockWeight s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [decodeParts, blockWeight, -List.map_map] using ih

private theorem decodeParts_valid (s : List Bool) :
    ∀ a ∈ decodeParts s, a = 1 ∨ a = 2 := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  cases b <;> simp

private theorem encode_decode_parts (s : List Bool) : encodeParts (decodeParts s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [encodeParts, decodeParts, -List.map_map] at ih ⊢ <;> exact ih

private theorem decode_encode_parts {s : List ℕ+} (h : ∀ a ∈ s, a = 1 ∨ a = 2) :
    decodeParts (encodeParts s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a (by simp) with rfl | rfl <;>
      simp [encodeParts, decodeParts, -List.map_map] at ht ⊢ <;> exact ht

/-- Boolean compositions and positive-integer compositions index the same rows. -/
def blockIndexEquiv (w : ℕ) : BlockIndex w ≃ FibonacciIndex w where
  toFun s := ⟨decodeParts s.val, (decodeParts_weight s.val).trans s.property, decodeParts_valid s.val⟩
  invFun s := ⟨encodeParts s.val, (decodeParts_weight (encodeParts s.val)).symm.trans (by
    rw [decode_encode_parts s.property.2, s.property.1])⟩
  left_inv s := Subtype.ext (encode_decode_parts s.val)
  right_inv s := Subtype.ext (decode_encode_parts s.property.2)

/-- The coefficient matrix of the prescribed family. -/
def familyMatrix (w : ℕ) : Family → Matrix (BlockIndex w) (BlockIndex w) (ZMod 2)
  | .half => halfMatrix w
  | .negative => strictMatrix w
  | .weakNegative => weakMatrix w

theorem familyMatrix_det {w : ℕ} (hw : 0 < w) (family : Family) :
    (familyMatrix w family).det = 1 := by
  cases family
  · exact halfMatrix_det w
  · exact strictMatrix_det w
  · exact weakMatrix_det hw

/-- A matrix of scalars acts on a family with values in a module. -/
def matrixRows {ι k C : Type*} [Fintype ι] [CommRing k] [AddCommGroup C] [Module k C]
    (A : Matrix ι ι k) (v : ι → C) (i : ι) : C := ∑ j, A i j • v j

private theorem matrixRows_mul {ι k C : Type*} [Fintype ι] [CommRing k] [AddCommGroup C]
    [Module k C] (A B : Matrix ι ι k) (v : ι → C) (i : ι) :
    matrixRows A (matrixRows B v) i = matrixRows (A * B) v i := by
  simp only [matrixRows, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- An invertible coefficient matrix preserves the span of a family of module elements. -/
theorem span_matrixRows_eq {ι k C : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    [AddCommGroup C] [Module k C] (A : Matrix ι ι k) (hA : IsUnit A.det) (v : ι → C) :
    Submodule.span k (Set.range (matrixRows A v)) = Submodule.span k (Set.range v) := by
  have hle (B : Matrix ι ι k) (u : ι → C) :
      Submodule.span k (Set.range (matrixRows B u)) ≤ Submodule.span k (Set.range u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  apply le_antisymm (hle A v)
  have he : matrixRows A⁻¹ (matrixRows A v) = v := by
    funext i
    rw [matrixRows_mul, Matrix.nonsing_inv_mul _ hA]
    simp [matrixRows, Matrix.one_apply]
  simpa only [he] using hle A⁻¹ (matrixRows A v)

/-- Reduction of an odd-denominator scalar to its residue in the two-element field. -/
def oddDenominatorModTwo : OddDenominator →+* ZMod 2 :=
  IsLocalization.lift (M := twoPrime.primeCompl) (g := Int.castRingHom (ZMod 2)) fun b => by
    apply isUnit_iff_ne_zero.mpr
    change ((b : ℤ) : ZMod 2) ≠ 0
    intro hz
    exact b.property (Ideal.mem_span_singleton.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) 2).mp hz))

instance : RingHomSurjective oddDenominatorModTwo :=
  ⟨ZMod.ringHom_surjective _⟩

private abbrev twoIdeal : Ideal OddDenominator := Ideal.span {(2 : OddDenominator)}

theorem oddDenominatorModTwo_ker : RingHom.ker oddDenominatorModTwo = twoIdeal := by
  change RingHom.ker oddDenominatorModTwo = Ideal.span {(2 : OddDenominator)}
  rw [twoIdeal_eq_maximalIdeal]
  exact IsLocalRing.ker_eq_maximalIdeal _ (ZMod.ringHom_surjective _)

private def residueEquiv : (OddDenominator ⧸ twoIdeal) ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq oddDenominatorModTwo_ker.symm).trans
    (oddDenominatorModTwo.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))

private theorem residueEquiv_mk (r : OddDenominator) :
    residueEquiv (Ideal.Quotient.mk twoIdeal r) = oddDenominatorModTwo r := by
  simp [residueEquiv, Ideal.quotEquivOfEq_mk]

abbrev twiceModule (M : Type*) [AddCommGroup M] [Module OddDenominator M] :
    Submodule OddDenominator M :=
  twoIdeal • (⊤ : Submodule OddDenominator M)

/-- The reduction of the odd-denominator Euler module modulo twice itself. -/
abbrev ReducedAtTwo (M : Type*) [AddCommGroup M] [Module OddDenominator M] :=
  M ⧸ twiceModule M

instance (M : Type*) [AddCommGroup M] [Module OddDenominator M] :
    Module (ZMod 2) (ReducedAtTwo M) :=
  Module.compHom (ReducedAtTwo M) residueEquiv.symm.toRingHom

/-- The quotient map, with scalars reduced by `oddDenominatorModTwo`. -/
def reduceAtTwo (M : Type*) [AddCommGroup M] [Module OddDenominator M] :
    M →ₛₗ[oddDenominatorModTwo] ReducedAtTwo M where
  toFun := (twiceModule M).mkQ
  map_add' := map_add _
  map_smul' r x := by
    change (twiceModule M).mkQ (r • x) =
      residueEquiv.symm (oddDenominatorModTwo r) • (twiceModule M).mkQ x
    rw [← residueEquiv_mk r, RingEquiv.symm_apply_apply]
    rfl

theorem reduceAtTwo_surjective (M : Type*) [AddCommGroup M] [Module OddDenominator M] :
    Function.Surjective (reduceAtTwo M) :=
  Submodule.mkQ_surjective _

private abbrev twiceEuler (w : ℕ) := twiceModule (eulerModule w)

abbrev ReducedEuler (w : ℕ) := ReducedAtTwo (eulerModule w)

abbrev reduceEuler (w : ℕ) := reduceAtTwo (eulerModule w)

theorem reduceEuler_surjective (w : ℕ) : Function.Surjective (reduceEuler w) :=
  reduceAtTwo_surjective (eulerModule w)

/-- Spanning in the residue module lifts to spanning in a finite lattice. -/
theorem span_eq_top_of_reducedAtTwo {M : Type*} [AddCommGroup M] [Module OddDenominator M]
    {J : Type*} (b : J → M) (hFG : (⊤ : Submodule OddDenominator M).FG)
    (hSpan : Submodule.span (ZMod 2) (Set.range (reduceAtTwo M ∘ b)) = ⊤) :
    Submodule.span OddDenominator (Set.range b) = ⊤ := by
  let H := Submodule.span OddDenominator (Set.range b)
  have hmap : H.map (reduceAtTwo M) = ⊤ := by
    simpa only [H, Submodule.map_span, ← Set.range_comp] using hSpan
  refine eq_of_spans_mod_two hFG le_top ?_
  intro x _
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (show reduceAtTwo M x ∈ H.map (reduceAtTwo M) by
    rw [hmap]; exact Submodule.mem_top)
  have hz : (twiceModule M).mkQ (x - y) = 0 := by
    change reduceAtTwo M (x - y) = 0
    rw [map_sub, he, sub_self]
  exact Submodule.mem_sup.mpr ⟨y, hy, x - y, (Submodule.Quotient.mk_eq_zero _).mp hz, by abel⟩

/-- The row of a numerical family in the reduced Euler module. -/
def reducedFamily (w : ℕ) (family : Family) (h : familySpan w family ≤ eulerModule w)
    (i : BlockIndex w) : ReducedEuler w :=
  reduceEuler w ⟨familyValue family ((blockIndexEquiv w) i).val,
    h (Submodule.subset_span ⟨(blockIndexEquiv w) i, rfl⟩)⟩

private theorem spans_mod_two_of_reducedFamily {w : ℕ} {family : Family}
    (h : familySpan w family ≤ eulerModule w)
    (hspan : Submodule.span (ZMod 2) (Set.range (reducedFamily w family h)) = ⊤) :
    eulerModule w ≤ familySpan w family ⊔ twoIdeal • eulerModule w := by
  let H := (familySpan w family).comap (eulerModule w).subtype
  have hmap : H.map (reduceEuler w) = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨_, h (Submodule.subset_span ⟨(blockIndexEquiv w) i, rfl⟩)⟩,
      Submodule.subset_span ⟨(blockIndexEquiv w) i, rfl⟩, rfl⟩
  intro x hx
  let y : eulerModule w := ⟨x, hx⟩
  have hm : reduceEuler w y ∈ H.map (reduceEuler w) := by rw [hmap]; exact Submodule.mem_top
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hm
  have hzero : (twiceEuler w).mkQ (y - z) = 0 := by
    change reduceEuler w (y - z) = 0
    rw [map_sub, he, sub_self]
  have hker : y - z ∈ twiceEuler w := by
    have hh : y - z ∈ LinearMap.ker (twiceEuler w).mkQ := LinearMap.mem_ker.mpr hzero
    rwa [Submodule.ker_mkQ] at hh
  have hsub : (↑(y - z) : ℝ) ∈ twoIdeal • eulerModule w := by
    have hh := Submodule.mem_map_of_mem (f := (eulerModule w).subtype) hker
    rwa [Submodule.map_smul'', Submodule.map_subtype_top] at hh
  exact Submodule.mem_sup.mpr ⟨z.val, hz, (y - z).val, hsub, by change z.val + (x - z.val) = x; abel⟩

/-- The manuscript's matrix step and lift, once the spanning block coefficients
and the three numerical row identities have been obtained. -/
theorem numericalSpanningAt_of_block_rows {w : ℕ} (hw : 0 < w)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (coeff : BlockIndex w → ReducedEuler w)
    (hcoeff : Submodule.span (ZMod 2) (Set.range coeff) = ⊤)
    (hrows : ∀ family, reducedFamily w family (hMembership family) =
      matrixRows (familyMatrix w family) coeff) :
    NumericalSpanningAt w := by
  apply numericalSpanningAt_of_mod_two w hMembership
  intro family
  apply spans_mod_two_of_reducedFamily (hMembership family)
  classical
  rw [hrows, span_matrixRows_eq, hcoeff]
  rw [familyMatrix_det hw]
  exact isUnit_one


end

end EulerFibonacci
