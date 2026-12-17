module

public import OML.PolylogDepth.GeneratorsSeries
public import OML.PolylogDepth.Ratios
public import OML.PolylogDepth.Countability

/-!
# The indexed numerical families in Theorems A and B

All four lists use the summation convention of (series). The indices
are kept even when the complex values have not yet been separated.
The rational sets D are chosen before the depth and weight cutoffs.
-/

@[expose] public noncomputable section
namespace PolylogDepth

open Generators
abbrev RationalSets := (d : ℕ) → Set (Fin d → ℚ)

def ordinaryIndex (d j : ℕ) : List ℕ :=
  if d = 1 then [2*j+3] else (2*d+2*j+2) :: 2 :: List.replicate (d-2) 1

def ordinaryWeight (d j : ℕ) := if d = 1 then 2*j+3 else 3*d+2+2*j

theorem ordinaryIndex_data {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Admissible (ordinaryIndex d j) ∧ (ordinaryIndex d j).length = d ∧
    (ordinaryIndex d j).sum = ordinaryWeight d j ∧ 2 ≤ ordinaryWeight d j := by
  by_cases h : d = 1
  · subst d
    simp [ordinaryIndex, ordinaryWeight, Admissible]
  · simp [ordinaryIndex, ordinaryWeight, h, Admissible, List.sum_replicate]
    omega

theorem ordinaryIndex_formula {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    ordinaryIndex d j = ((2*j+5) + 2*d - 3) :: 2 :: List.replicate (d-2) 1 := by
  simp only [ordinaryIndex, show d ≠ 1 by omega, ↓reduceIte, show 2*d+2*j+2 = 2*j+5+2*d-3 by omega]

/-- The order-eight root in (roots). The second variable supplies the
sign on m₂, rather than a sign on every index. -/
def xi : ℂ := Complex.exp (Real.pi * Complex.I / 4)

theorem xi_sq : xi ^ 2 = Complex.I := by
  rw [xi, sq, ← Complex.exp_add]
  refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_pi_div_two_mul_I
  ring

theorem xi_norm : ‖xi‖ = 1 := by
  rw [xi, Complex.norm_exp]
  simp

theorem I_mem_k : Complex.I ∈ k := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact mem_algebraicClosure_iff.mp (k.neg_mem k.one_mem)

theorem xi_mem_k : xi ∈ k := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [xi_sq]
  exact mem_algebraicClosure_iff.mp I_mem_k

def twos (d a : ℕ) : Fin (d+2) → ℕ := Fin.cons a (fun _ => 2)

def gaussArgs (d : ℕ) : Fin (d+2) → ℂ := Fin.cons Complex.I (fun _ => 1)

def eighthArgs (d : ℕ) : Fin (d+2) → ℂ := Fin.cons xi (Fin.cons (-1) (fun _ => 1))

abbrev Progression := {p : ℕ // p.Prime ∧ p % 3 = 1}

def primeArgs (d : ℕ) (p : Progression) : Fin (d+2) → ℂ :=
  Fin.cons (1/4) (Fin.snoc (fun _ => 1) (4 / ((p.val : ℂ) + 1)))

/-- In the two root families and the prime family the depth is a+2.
The excess e is zero at the first weight allowed in each family. -/
inductive Entry (D : RationalSets) where
  | ordinary (d : ℕ) (hd : 1 ≤ d) (j : ℕ)
  | gauss (a e : ℕ)
  | eighth (a : ℕ)
  | prime (a e : ℕ) (p : Progression)
  | rational (d n : ℕ) (hd : 1 ≤ d) (hn : 2*d ≤ n) (z : D d) (s : Composition d n)

variable {D : RationalSets}

def Entry.depth : Entry D → ℕ
  | ordinary d _ _ => d
  | gauss a _ | eighth a | prime a _ _ => a + 2
  | rational d _ _ _ _ _ => d

def Entry.weight : Entry D → ℕ
  | ordinary d _ j => ordinaryWeight d j
  | gauss a e => 2*(a+2) + 1 + e
  | eighth a => 2*(a+2)
  | prime a e _ => 2*(a+2) + e
  | rational _ n _ _ _ _ => n

def rationalValue {d n : ℕ} (s : Composition d n) (z : Fin d → ℚ) : ℂ :=
  Li s.val fun i => (z i : ℂ)

def Entry.value : Entry D → ℂ
  | ordinary d _ j => (mzv (ordinaryIndex d j) : ℂ)
  | gauss a e => Li (twos a (e+3)) (gaussArgs a)
  | eighth a => Li (twos a 2) (eighthArgs a)
  | prime a e p => Li (twos a (e+2)) (primeArgs a p)
  | rational _ _ _ _ z s => rationalValue s z.val

abbrev Selected (D : RationalSets) (r N : ℕ) :=
  {u : Entry D // r < u.depth ∧ N ≤ u.weight}

def JointIndependence (D : RationalSets) : Prop :=
  ∀ r N : ℕ, 2 ≤ N → AlgebraicIndependent (base r (N-1))
    (fun u : Selected D r N => u.val.value)

def DenseSets (D : RationalSets) : Prop := ∀ d, Ratios.IsDenseFamily (D d)

def prescribed (D : RationalSets) (d n : ℕ) : Set ℂ :=
  {x | ∃ u : Entry D, u.depth = d ∧ u.weight = n ∧ u.value = x}

theorem rational_absolute {d n : ℕ} (h : Ratios.IsDenseFamily (D d)) (hd : 1 ≤ d)
    (s : Composition d n) (z : D d) : rationalValue s z ∈ absoluteSeries d n :=
  ⟨hd, s, (fun i => (z.val i : ℂ)), fun i => SubfieldClass.ratCast_mem k (z.val i),
    fun i => (h.strict z.property i).le, h.summable _ z.property, rfl⟩

theorem ordinary_absolute {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (mzv (ordinaryIndex d j) : ℂ) ∈ absoluteSeries d (ordinaryWeight d j) := by
  obtain ⟨hs, hl, hw, _⟩ := ordinaryIndex_data hd j
  let s := ordinaryIndex d j
  suffices (mzv s : ℂ) ∈ absoluteSeries s.length s.sum by rw [hl, hw] at this; exact this
  exact ⟨hl.symm ▸ hd, ⟨s.get, fun i => hs.1 _ (List.get_mem ..), weight_get s⟩,
    1, fun _ => k.one_mem, fun i => by simp [prefixProduct], summable_mzv hs, li_one_eq_mzv hs⟩

private theorem two_tail {a q n : ℕ} (hq : 2 ≤ q) (hn : q + 2*(a+1) = n)
    (z : Fin (a+2) → ℂ) (hk : ∀ i, z i ∈ k) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Li (twos a q) z ∈ absoluteSeries (a+2) n := by
  have hp : ∀ i, 0 < twos a q i := by
    intro i
    cases i using Fin.cases <;> simp [twos]
    omega
  have hw : weight (twos a q) = n := by
    rw [weight, Fin.sum_univ_succ]
    simp [twos]
    omega
  have hr : radial z := fun i => by
    rw [prefixProduct, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i)
  exact ⟨by omega, ⟨_, hp, hw⟩, z, hk, hr,
    summable_radial hp (by simpa [twos] using hq) hr, rfl⟩

theorem Entry.absolute (h : DenseSets D) (u : Entry D) :
    u.value ∈ absoluteSeries u.depth u.weight := by
  cases u with
  | ordinary _ hd j => exact ordinary_absolute hd j
  | rational d n hd _ z s => exact rational_absolute (h d) hd s z
  | gauss a e =>
    apply two_tail (by omega) (by simp [Entry.weight]; omega)
    · intro i
      cases i using Fin.cases <;> simp [gaussArgs, I_mem_k]
    · intro i
      cases i using Fin.cases <;> simp [gaussArgs]
  | eighth a =>
    apply two_tail (by decide) (by simp [Entry.weight]; omega)
    · intro i
      cases i using Fin.cases with
      | zero => simp [eighthArgs, xi_mem_k]
      | succ i => cases i using Fin.cases <;> simp [eighthArgs]
    · intro i
      cases i using Fin.cases with
      | zero => simp [eighthArgs, xi_norm]
      | succ i => cases i using Fin.cases <;> simp [eighthArgs]
  | prime a e p =>
    apply two_tail (by omega) (by simp [Entry.weight]; omega)
    · intro i
      cases i using Fin.cases with
      | zero => simp [primeArgs]
      | succ i =>
        cases i using Fin.lastCases <;> simp [primeArgs]
        exact k.div_mem (by norm_num) (k.add_mem (k.natCast_mem _) k.one_mem)
    · intro i
      cases i using Fin.cases with
      | zero => norm_num [primeArgs]
      | succ i =>
        cases i using Fin.lastCases with
        | cast i => simp [primeArgs]
        | last =>
          have hp : 3 ≤ p.val := by
            have := p.2.1.two_le
            have := p.2.2
            omega
          have hr : (3 : ℝ) ≤ p.val := by exact_mod_cast hp
          simp only [primeArgs, Fin.cons_succ, Fin.snoc_last, norm_div]
          rw [show (p.val : ℂ) + 1 = ((p.val : ℝ) + 1 : ℝ) by simp,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          norm_num
          exact (div_le_one (by positivity)).mpr (by linarith)

theorem prescribed_absolute (h : DenseSets D) (d n : ℕ) :
    prescribed D d n ⊆ absoluteSeries d n := by
  rintro _ ⟨u, rfl, rfl, rfl⟩
  exact u.absolute h

end PolylogDepth
