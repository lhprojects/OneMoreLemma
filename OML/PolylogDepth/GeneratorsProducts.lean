module

public import OML.PolylogDepth.GeneratorsBasis

/-!
# Products in the expansion by length

A monomial records its total depth and weight. Taking a span over k
retains these bounds on every term, including terms containing powers
of the Tate entry.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Generators

open Set Submodule

/-- Monomials in B with exact depth and weight. -/
inductive Monomial (B : Family) : ℕ → ℕ → ℂ → Prop
  | one : Monomial B 0 0 1
  | factor {d n x} (hx : x ∈ B d n) : Monomial B d n x
  | mul {a b d n x y} (hx : Monomial B a b x) (hy : Monomial B d n y) :
    Monomial B (a+d) (b+n) (x*y)

/-- Each term has total weight n and total depth at most r. -/
def productsOver (K : Type) [Field K] [Algebra K ℂ] (B : Family) (r n : ℕ) : Submodule K ℂ :=
  span K {x | ∃ d ≤ r, Monomial B d n x}

abbrev products := productsOver k

section
variable {K : Type} [Field K] [Algebra K ℂ]

theorem products_mono {B : Family} {r s n : ℕ} (hrs : r ≤ s) :
    productsOver K B r n ≤ productsOver K B s n := by
  apply span_mono
  rintro x ⟨d, hd, hx⟩
  exact ⟨d, hd.trans hrs, hx⟩

theorem factor_mem {B : Family} {r n : ℕ} {x : ℂ} (hx : x ∈ B r n) :
    x ∈ productsOver K B r n := subset_span ⟨r, le_rfl, .factor hx⟩

theorem one_mem_products (B : Family) : (1 : ℂ) ∈ productsOver K B 0 0 :=
  subset_span ⟨0, le_rfl, .one⟩

theorem products_mul {B : Family} {a b d n : ℕ} {x y : ℂ}
    (hx : x ∈ productsOver K B a b) (hy : y ∈ productsOver K B d n) :
    x * y ∈ productsOver K B (a+d) (b+n) := by
  induction hx using span_induction with
  | mem u hu =>
    obtain ⟨i, hi, hu⟩ := hu
    induction hy using span_induction with
    | mem v hv =>
      obtain ⟨j, hj, hv⟩ := hv
      exact subset_span ⟨i+j, Nat.add_le_add hi hj, hu.mul hv⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c _ _ h => rw [mul_smul_comm]; exact smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c _ _ h => rw [smul_mul_assoc]; exact smul_mem _ c h

/-- Substitute homogeneous polynomials of no greater depth for all
individual factors. -/
theorem products_subst {B C : Family}
    (h : ∀ d n, B d n ⊆ productsOver K C d n) (r m : ℕ) : productsOver K B r m ≤ productsOver K C r m := by
  apply span_le.mpr
  rintro x ⟨d, hd, hx⟩
  apply products_mono hd
  clear hd
  induction hx with
  | one => exact one_mem_products _
  | factor hx => exact h _ _ hx
  | mul _ _ ih ih' => exact products_mul ih ih'

end

def tate : ℂ := 2 * Real.pi * Complex.I

theorem tate_mem_L : tate ∈ L := by
  refine IntermediateField.subset_adjoin k _ (Or.inr ?_)
  change Complex.exp (2 * Real.pi * Complex.I) ∈ k
  rw [Complex.exp_two_pi_mul_I]
  exact k.one_mem

/-- The factor 2πi counts as weight one and depth zero. -/
def shorter (m : ℕ) : Family := fun d n =>
  {x | 0 < n ∧ n < m ∧ (x ∈ coeffs d n ∨ (d = 0 ∧ n = 1 ∧ x = tate))}

def shorterProducts (r n : ℕ) := products (shorter n) r n

theorem monomial_le_A {m d n : ℕ} {x : ℂ} (hx : Monomial (shorter m) d n x) :
    ∀ r, d ≤ r → x ∈ A r (m-1) := by
  induction hx with
  | one => exact fun _ _ => one_mem _
  | @factor d n x hx =>
    intro r hd
    obtain ⟨_, hn, h | ⟨_, _, rfl⟩⟩ := hx
    · exact Algebra.subset_adjoin ⟨d, n, hd, by omega, h⟩
    · exact (A r (m-1)).algebraMap_mem ⟨_, tate_mem_L⟩
  | mul _ _ ih ih' =>
    intro r hd
    exact mul_mem (ih r (by omega)) (ih' r (by omega))

theorem shorterProducts_le (r n : ℕ) :
    shorterProducts r n ≤ ((A r (n-1)).restrictScalars k).toSubmodule := by
  apply span_le.mpr
  rintro x ⟨d, hd, hx⟩
  exact monomial_le_A hx r hd

theorem A_le_W (r n : ℕ) : (A r n : Set ℂ) ⊆ W n := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨_, _, _, hm, hy⟩ := hy
    exact coeff_mem_W hy hm
  | algebraMap a => exact L_le_W _ a.property
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

theorem shorterProducts_le_W (r n : ℕ) :
    shorterProducts r n ≤ space (W (n-1)) :=
  fun _ hx => A_le_W r _ (shorterProducts_le r n hx)

end PolylogDepth.Generators
