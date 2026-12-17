module

public import OML.PolylogDepth.OrdinaryPadding
public import OML.PolylogDepth.OrdinaryRealPart

/-!
# Families at the two intervals in Lemma (realcoords)

The three families used here are ordinary multiple zeta values, signed
sums and the coordinates of the comparison logarithm. The cutoff on an
algebra bounds each generator. Homogeneous polynomial expressions impose
the stronger bounds on the sum of depths and the sum of weights.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Generators
open scoped ComplexConjugate Topology

/-- All ordinary values at an exact depth and weight. -/
def ordinary : Family := fun d n =>
  {x | ∃ s : List ℕ, Admissible s ∧ s.length = d ∧ s.sum = n ∧ (mzv s : ℂ) = x}

/-- All signed sums at an exact depth and weight. -/
def signed : Family := fun d n =>
  {x | 0 < d ∧ ∃ (s : Composition d n) (z : Fin d → ℂ),
    (∀ i, z i = 1 ∨ z i = -1) ∧ Converges s.val z ∧ Li s.val z = x}

/-- Index of a basis element at weight n, including its bracket length. -/
abbrev Direction (n : ℕ) := (h : ℕ) × Cyclic n h

def variableAtom {n : ℕ} (u : Direction n) : Atom := .coordinate n u.1 u.2

/-- The basis adapted to the two filtrations is marked by its ordinary
depth δ, which can exceed its bracket length. -/
def coordinateValues (δ : ∀ n, Direction n → ℕ) (e : Atom → ℂ) : Family :=
  fun d n => {x | ∃ u : Direction n, δ n u = d ∧ e (variableAtom u) = x}

def boundedAlgebra (B : Family) (s m : ℕ) : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ {x | ∃ d ≤ s, ∃ n ≤ m, x ∈ B d n}

variable {d n s m : ℕ} {x : ℂ} {B C : Family}
variable {δ : ∀ n, Direction n → ℕ} {e : Atom → ℂ}

theorem ordinary_real : RealFamily ordinary := by
  rintro _ _ _ ⟨_,_,_,_,rfl⟩
  exact Complex.conj_ofReal _

theorem signed_real : RealFamily signed := by
  rintro d n _ ⟨_,u,z,hz,⟨w,hw⟩,rfl⟩
  have he (i : Fin d) : conj (z i) = z i := by
    rcases hz i with h|h <;> simp [h]
  have hs : conj ∘ partialSum u.val z = partialSum u.val z := by
    funext N
    simp [partialSum,term,map_div₀,he]
  have ht := (Complex.continuous_conj.tendsto w).comp hw
  rw [hs] at ht
  rw [Li,hw.limUnder_eq]
  exact tendsto_nhds_unique ht hw

theorem ordinary_forget (h : x ∈ ordinary d n) : x ∈ ordinaryValues n := by
  obtain ⟨t,ht,_,hn,rfl⟩ := h
  exact ⟨t,ht,hn,rfl⟩

theorem bounded_mem (hx : x ∈ B d n) (hd : d ≤ s) (hn : n ≤ m) :
    x ∈ boundedAlgebra B s m :=
  Algebra.subset_adjoin ⟨d,hd,n,hn,hx⟩

theorem products_le_bounded (hd : d ≤ s) (hn : n ≤ m) :
    rationalProducts B d n ≤ (boundedAlgebra B s m).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hx⟩
  replace hd := hi.trans hd
  clear hi
  change _ ∈ boundedAlgebra B s m
  induction hx with
  | one => exact one_mem _
  | factor hx => exact bounded_mem hx hd hn
  | mul _ _ ih ih' => exact mul_mem (ih (by omega) (by omega)) (ih' (by omega) (by omega))

theorem bounded_le_of_products (h : ∀ d n, B d n ⊆ rationalProducts C d n) :
    boundedAlgebra B s m ≤ boundedAlgebra C s m := by
  apply Algebra.adjoin_le
  rintro x ⟨d,hd,n,hn,hx⟩
  exact products_le_bounded hd hn (h d n hx)

theorem signed_bounded (s m : ℕ) :
    boundedAlgebra (withSquare signed) s m ≤ signedAlgebra s m := by
  apply Algebra.adjoin_le
  rintro x ⟨d,hd,n,hn,hx | ⟨_,_,rfl⟩⟩
  · exact Algebra.subset_adjoin (Or.inr ⟨d,hd,n,hn,hx⟩)
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)

theorem piSquare_eq : (Real.pi : ℂ)^2 = (6 : ℚ) • (mzv [2] : ℂ) := by
  rw [zeta_two,Algebra.smul_def,eq_ratCast]
  norm_num
  ring

theorem square_ordinary (hs : 1 ≤ s) (hm : 2 ≤ m) :
    boundedAlgebra (withSquare ordinary) s m ≤ boundedAlgebra ordinary s m := by
  apply Algebra.adjoin_le
  rintro x ⟨d,hd,n,hn,hx | ⟨_,_,rfl⟩⟩
  · exact bounded_mem hx hd hn
  · rw [piSquare_eq]
    exact (boundedAlgebra ordinary s m).smul_mem
      (bounded_mem ⟨[2], by simp [Admissible], rfl, by simp, rfl⟩ hs hm) _

/-- Conversion of homogeneous monomials to the indexing used in Theorem D. -/
theorem variable_products_le (hπ : e .piSquare = (Real.pi : ℂ)^2) :
    rationalProducts (withSquare (coordinateValues δ e)) d n ≤ homogeneous e n := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi,hx⟩
  clear hi
  apply Submodule.subset_span
  induction hx with
  | one => exact ⟨[],by simp [total],by simp⟩
  | @factor i j z hz =>
    rcases hz with ⟨u,_,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨[variableAtom u],by simp [total,variableAtom,Atom.weight],by simp⟩
    · exact ⟨[Atom.piSquare],by simp [total,Atom.weight],by simp [hπ]⟩
  | mul _ _ ih ih' =>
    obtain ⟨l,hl,rfl⟩ := ih
    obtain ⟨t,ht,rfl⟩ := ih'
    exact ⟨l++t,by simp [total] at hl ht ⊢; rw [hl,ht],by simp⟩

/-- Replacing every π² by 6ζ(2) keeps the homogeneous weight. -/
theorem ordinary_products_le :
    rationalProducts (withSquare ordinary) d n ≤ ordinaryPolynomials n := by
  let G (j : ℕ) : Set ℂ :=
    {z | ∃ l : List Input, (l.map Sigma.fst).sum = j ∧ (l.map evaluate).prod = z}
  have aux {a b : ℕ} {z : ℂ} (h : Monomial (withSquare ordinary) a b z) :
      ∃ q : ℚ, ∃ y ∈ G b, z = q • y := by
    induction h with
    | one => exact ⟨1,1,⟨[],by simp,by simp⟩,by simp⟩
    | @factor i j z hz =>
      rcases hz with h | ⟨_,rfl,rfl⟩
      · let u : Input := ⟨j,z,ordinary_forget h⟩
        exact ⟨1,z,⟨[u],by simp [u],by simp [u,evaluate]⟩,by simp⟩
      · let u : Input := ⟨2,mzv [2],⟨[2],by simp [Admissible],by simp,rfl⟩⟩
        exact ⟨6,_,⟨[u],by simp [u],by simp [u,evaluate]⟩,piSquare_eq⟩
    | mul _ _ ih ih' =>
      obtain ⟨q,y,⟨l,hl,rfl⟩,rfl⟩ := ih
      obtain ⟨q',y',⟨t,ht,rfl⟩,rfl⟩ := ih'
      refine ⟨q*q',_,⟨l++t,by simp [hl,ht],List.map_append ▸ List.prod_append⟩,?_⟩
      rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  apply Submodule.span_le.mpr
  rintro x ⟨_,_,hx⟩
  obtain ⟨q,y,hy,rfl⟩ := aux hx
  exact Submodule.smul_mem _ q (Submodule.subset_span hy)

end PolylogDepth.Ordinary
