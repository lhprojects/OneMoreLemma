module

public import OML.PolylogDepth.OrdinaryCoordinates
public import OML.PolylogDepth.Tower

/-!
# Signed expressions for ordinary values

The hypotheses `Coordinates` isolate the consequences of Lemma
`realcoords` and the indexing by primitive cyclic words used in
Theorem D. The passage from signed sums to the fields uses the
proved radial formula, including conditionally convergent sums.
No independence hypothesis is needed in this file.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open IntermediateField

variable {d n m r j : ℕ} {x : ℂ}

/-- The convergent sums in (signseries), with both cutoffs imposed. -/
def signedValues (r n : ℕ) : Set ℂ :=
  {x | ∃ d ≤ r, ∃ m ≤ n, 0 < d ∧ ∃ (s : Composition d m) (z : Fin d → ℂ),
    (∀ i, z i = 1 ∨ z i = -1) ∧ Converges s.val z ∧ Li s.val z = x}

/-- The polynomial algebra in the unconditional part of (signtest). -/
def signedAlgebra (r n : ℕ) : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ (insert ((Real.pi : ℂ)^2) (signedValues r n))

theorem signedAlgebra_mono (hd : d ≤ r) (hm : m ≤ n) :
    signedAlgebra d m ≤ signedAlgebra r n := by
  apply Algebra.adjoin_mono
  apply Set.insert_subset_insert
  rintro x ⟨e,he,w,hw,h⟩
  exact ⟨e,he.trans hd,w,hw.trans hm,h⟩

theorem signed_series (hx : x ∈ signedValues r n) :
    ∃ d ≤ r, ∃ m ≤ n, x ∈ seriesValues d m := by
  obtain ⟨d,hd,m,hm,hpos,s,z,hz,hconv,rfl⟩ := hx
  refine ⟨d,hd,m,hm,hpos,s,z,?_,?_,hconv,rfl⟩
  · intro i
    rcases hz i with h|h <;> simp [h]
  · have hnorm (i : Fin d) : ‖z i‖ = 1 := by
      rcases hz i with h|h <;> simp [h]
    intro i
    simp [prefixProduct, norm_prod, hnorm]

theorem piSquare_mem_L : (Real.pi : ℂ)^2 ∈ L :=
  pow_mem (show (Real.pi : ℂ) ∈ L from subset_adjoin k _ (Set.mem_insert _ _)) (2 : ℕ)

theorem signedAlgebra_le :
    signedAlgebra r n ≤ ((F r ⊓ W n : FieldInC).toSubalgebra.restrictScalars ℚ) := by
  apply Algebra.adjoin_le
  rintro z (rfl|hz)
  · exact ⟨L_le_F _ piSquare_mem_L, L_le_W _ piSquare_mem_L⟩
  obtain ⟨d,hd,m,hm,h⟩ := signed_series hz
  exact ⟨series_mem Radial.words h _ fun _ hy => coeff_mem_F hy hd,
    series_mem Radial.words h _ fun _ hy => coeff_mem_W hy hm⟩

theorem ordinary_mem_W (hx : x ∈ ordinaryValues m) (hm : m ≤ n) : x ∈ W n := by
  obtain ⟨s,hs,rfl,rfl⟩ := hx
  exact series_mem Radial.words (mzv_mem_seriesValues hs) _ fun _ hy => coeff_mem_W hy hm

/-- An ordinary value marked by its weight. -/
abbrev Input := (n : ℕ) × ↥(ordinaryValues n)

def evaluate (u : Input) : ℂ := u.2.val

/-- Rational homogeneous polynomials of weight n in ordinary values. -/
def ordinaryPolynomials (n : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {x | ∃ l : List Input, (l.map Sigma.fst).sum = n ∧ (l.map evaluate).prod = x}

theorem ordinaryPolynomials_le {A : Subalgebra ℚ ℂ}
    (h : ∀ m ≤ n, ordinaryValues m ⊆ A) : ordinaryPolynomials n ≤ A.toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,rfl⟩
  apply A.list_prod_mem
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h u.1 ((List.le_sum_of_mem (List.mem_map_of_mem (f := Sigma.fst) hu)).trans_eq hl)
    u.2.property

/-- The two homogeneous expressions used from (ordgenerators) with all
ordinary depths allowed, and the signed bound from Lemma (realcoords).
An evaluation e is indexed as in the counting paragraph of Theorem D. -/
structure Coordinates (e : Atom → ℂ) : Prop where
  piSquare : e .piSquare = (Real.pi : ℂ)^2
  ordinary : ∀ n, ordinaryValues n ⊆ (homogeneous e n : Set ℂ)
  recovered : ∀ {n h} (u : Cyclic n h), e (.coordinate n h u) ∈ ordinaryPolynomials n
  signed : ∀ {n h} (u : Cyclic n h), e (.coordinate n h u) ∈ signedAlgebra h n

variable {e : Atom → ℂ}

theorem Coordinates.signed_mem (hc : Coordinates e) (a : Atom)
    (hd : a.height ≤ r) (hm : a.weight ≤ n) : e a ∈ signedAlgebra r n := by
  cases a with
  | piSquare =>
    rw [hc.piSquare]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  | coordinate m h u => exact signedAlgebra_mono hd hm (hc.signed u)

theorem Coordinates.mem_F (hc : Coordinates e) (a : Atom) (ha : a.height ≤ r) :
    e a ∈ F r := by
  have hm : e a ∈ (F r ⊓ W a.weight : FieldInC) :=
    signedAlgebra_le (hc.signed_mem a ha le_rfl)
  exact hm.1

theorem Coordinates.mem_W (hc : Coordinates e) (a : Atom) (ha : a.weight ≤ j) :
    e a ∈ W j := by
  have hm : e a ∈ (F a.height ⊓ W j : FieldInC) :=
    signedAlgebra_le (hc.signed_mem a le_rfl ha)
  exact hm.2

/-- The polynomial assertion of (signtest) from (realcoords). -/
theorem Coordinates.sign_test (hc : Coordinates e) (hd : 2 ≤ d)
    (hn : n < 3*d+2 ∨ n = 3*d+3) : ordinaryValues n ⊆ signedAlgebra (d-1) n := by
  intro z hz
  exact homogeneous_le_shallow hd hn (A := signedAlgebra (d-1) n)
    (fun a h h' => hc.signed_mem a (by omega) h') (hc.ordinary n hz)

/-- The inclusion in Theorem D from (realcoords), before (M) and (Z). -/
theorem Coordinates.below (hc : Coordinates e) (hd : 2 ≤ d)
    (hn : n < 3*d+2 ∨ n = 3*d+3) : ordinaryValues n ⊆ F (d-1) := by
  intro z hz
  have hm : z ∈ (F (d-1) ⊓ W n : FieldInC) := signedAlgebra_le (hc.sign_test hd hn hz)
  exact hm.1

end PolylogDepth.Ordinary
