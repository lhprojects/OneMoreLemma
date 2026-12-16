import OML.Zlobin2.FiniteRelations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Zlobin2

/-- Each indeterminate is indexed by a nonempty admissible level-two word. -/
abbrev AdmissibleIndex := {u : List Block // AdmissibleBlocks u}

abbrev Presentation := MvPolynomial AdmissibleIndex ℚ

noncomputable def indexSymbol (u : List Block) : Presentation := by
  classical
  exact if h : AdmissibleBlocks u then MvPolynomial.X ⟨u, h⟩
    else if u = [] then 1 else 0

/-- The extension from word coefficients to singleton symbols, discarding inadmissible
terms of a comparison after their prescribed cancellation. -/
noncomputable def wordSymbol (w : Word) : Presentation :=
  match decodeFrom false 0 w with
  | none => 0
  | some u => indexSymbol u

@[simp] theorem wordSymbol_encode (u : List Block) :
    wordSymbol (encode u) = indexSymbol u := by
  simp [wordSymbol, decode_encodeFrom]

noncomputable def stuffleEquation (u v : AdmissibleIndex) : Presentation :=
  indexSymbol u.val * indexSymbol v.val - ((stuffle u.val v.val).map indexSymbol).sum

noncomputable def shuffleEquation (u v : AdmissibleIndex) : Presentation :=
  indexSymbol u.val * indexSymbol v.val - ((shuffle (encode u.val) (encode v.val)).map wordSymbol).sum

noncomputable def hoffmanEquation (v : AdmissibleIndex) : Presentation :=
  ((stuffle divergentBlock v.val).map indexSymbol).sum -
    ((shuffle (encode divergentBlock) (encode v.val)).map wordSymbol).sum

/-- The two polynomial presentations share all stuffles and Hoffman comparisons.
The restricted presentation includes shuffles with a depth-one factor. -/
inductive PresentationEquation (allShuffles : Bool) : Presentation → Prop where
  | stuffle (u v : AdmissibleIndex) : PresentationEquation allShuffles (stuffleEquation u v)
  | shuffle (u v : AdmissibleIndex)
      (h : allShuffles = true ∨ u.val.length = 1 ∨ v.val.length = 1) :
      PresentationEquation allShuffles (shuffleEquation u v)
  | hoffman (v : AdmissibleIndex) : PresentationEquation allShuffles (hoffmanEquation v)

noncomputable def presentationIdeal (allShuffles : Bool) : Ideal Presentation :=
  Ideal.span {p | PresentationEquation allShuffles p}

theorem presentationIdeal_le : presentationIdeal false ≤ presentationIdeal true := by
  apply Ideal.span_le.mpr
  intro p hp
  apply Ideal.subset_span
  cases (show PresentationEquation false p from hp) with
  | stuffle u v => exact PresentationEquation.stuffle u v
  | shuffle u v _ => exact PresentationEquation.shuffle u v (Or.inl rfl)
  | hoffman v => exact PresentationEquation.hoffman v

/-- The weight component is the image in the quotient of the homogeneous polynomials
of the specified total weight. -/
noncomputable def presentationComponent (allShuffles : Bool) (n : ℕ) :
    Submodule ℚ (Presentation ⧸ presentationIdeal allShuffles) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℚ (fun u : AdmissibleIndex => signedWeight u.val) n).map
    (Ideal.Quotient.mkₐ ℚ (presentationIdeal allShuffles)).toLinearMap

noncomputable def presentationDimension (allShuffles : Bool) (n : ℕ) : ℕ :=
  Module.finrank ℚ (presentationComponent allShuffles n)

/-- Add the convergent distribution for one positive composition. -/
noncomputable def distributionEquation (ns : List ℕ) : Presentation :=
  indexSymbol (ns.map (·, false)) -
    (2 : ℚ) ^ (blockWeight ns - ns.length) •
      ((signedChoices ns).map indexSymbol).sum

theorem distributionEquation_62 :
    distributionEquation [5, 1] =
      indexSymbol [(5, false), (1, false)] - (64 : ℚ) •
        (indexSymbol [(5, false), (1, false)] + indexSymbol [(5, false), (1, true)] +
         indexSymbol [(5, true), (1, false)] + indexSymbol [(5, true), (1, true)]) := by
  norm_num [distributionEquation, signedChoices, blockWeight, add_assoc, add_left_comm]

/-- A nonzero modular minor of an integer relation matrix gives the same lower
bound on rational rank. The coefficient ring for the modular computation may
be any commutative ring, since only nonvanishing of the minor is used here. -/
theorem rank_lower_of_modular_minor
    {m n k S : Type*} [Fintype n] [Fintype k] [DecidableEq k] [CommRing S]
    (A : Matrix m n ℤ) (rows : k → m) (cols : k → n) (reduce : ℤ →+* S)
    (h : ((A.submatrix rows cols).map reduce).det ≠ 0) :
    Fintype.card k ≤ (A.map (Int.castRingHom ℚ)).rank := by
  have hint : (A.submatrix rows cols).det ≠ 0 := by
    intro hz
    apply h
    change (reduce.mapMatrix (A.submatrix rows cols)).det = 0
    rw [← reduce.map_det, hz, map_zero]
  have hrat :
      ((A.map (Int.castRingHom ℚ)).submatrix rows cols).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (A.submatrix rows cols)).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    change ((↑(A.submatrix rows cols).det : ℚ)) ≠ 0
    exact_mod_cast hint
  rw [← Matrix.rank_of_det_ne_zero hrat]
  exact Matrix.rank_submatrix_le _ _ _

end Zlobin2
