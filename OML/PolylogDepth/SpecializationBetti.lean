module

public import OML.PolylogDepth.SpecializationFrames
public import OML.PolylogDepth.SpecializationPaths

/-!
# Betti functionals and the chosen branches

For a fixed algebraic-label entry we translate its source to zero
and reverse the order of its labels, obtaining the word convention
of Definition 1.1. The rational path evaluations spanning the dual
give an affine combination, since the Betti functional is normalized
on the constant one. The path-change formula then applies to any
specified branch.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open scoped Classical

def label : Option Pole → k
  | none => 0
  | some a => (a : k)

def letter (a : k) : Option Pole := if ha : a = 0 then none else some (Units.mk0 a ha)

@[simp] theorem letter_label (b : Option Pole) : letter (label b) = b := by
  cases b with
  | none => simp [label, letter]
  | some b => simp [label, letter, b.ne_zero]

@[simp] theorem letter_isSome (a : k) : (letter a).isSome = true ↔ a ≠ 0 := by
  by_cases h : a = 0 <;> simp [letter, h]

/-- Translation of the starting point is needed in the cuts. -/
def Entry.word (e : Entry) : Word :=
  (List.ofFn fun i => letter (e.labels i - e.source)).reverse

@[simp] theorem Entry.word_length (e : Entry) : e.word.length = e.wt := by
  simp [Entry.word]

theorem depth_labels {n : ℕ} (a : Fin n → k) :
    depth (List.ofFn (fun i => letter (a i))) = nonzeroCount a := by
  induction n with
  | zero => simp [depth, nonzeroCount]
  | succ n ih =>
    rw [List.ofFn_succ, depth, List.countP_cons, ← depth, ih (fun i => a i.succ)]
    conv_rhs => rw [nonzeroCount, Fin.sum_univ_succ]
    by_cases h : a 0 = 0 <;> simp [h, nonzeroCount, Nat.add_comm]

theorem Entry.word_depth {e : Entry} (h : e.source = 0) :
    depth e.word = nonzeroCount e.labels := by
  simp only [Entry.word, h, sub_zero, depth, List.countP_reverse]
  exact depth_labels _

/-- All translated path evaluations, including the permitted tangent
choices and all branches in the definition of the weight fields. -/
def branches (e : Entry) : Set ℂ :=
  {z | ∃ p : PathData, p.b = e.target - e.source ∧ p.allows e.word ∧ HasCoefficient p e.word z}

theorem branch_coeff {e : Entry} {x : ℂ} (hx : x ∈ branches e) :
    x ∈ coeffs (depth e.word) e.wt := by
  obtain ⟨p, _, hw, hv⟩ := hx
  exact ⟨p, e.word, hw, rfl, e.word_length, hv⟩

theorem entry_of_coeff {n d : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ∈ coeffs d n) :
    ∃ e : Entry, e.wt = n ∧ x ∈ branches e := by
  obtain ⟨p, w, hw, _, hl, hz⟩ := hx
  let e : Entry := ⟨w.reverse.length, by simp only [List.length_reverse, hl]; exact hn,
    0, fun i => label (w.reverse.get i), p.b⟩
  have he : e.word = w := by simp only [e, Entry.word, sub_zero, letter_label, List.ofFn_get, List.reverse_reverse]
  refine ⟨e, by simp [e, hl], p, by simp [e], ?_, ?_⟩
  · rwa [he]
  · rwa [he]

/-- The rational vector space underlying the additive group of Wⱼ. -/
def weightSpace (j : ℕ) : Submodule ℚ ℂ where
  carrier := W j
  zero_mem' := (W j).zero_mem
  add_mem' := (W j).add_mem
  smul_mem' q x hx := by
    rw [Algebra.smul_def, eq_ratCast]
    exact (W j).mul_mem (SubfieldClass.ratCast_mem _ _) hx

def shortNumbers (n : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z : ℂ | ∃ d ≤ n/2, z ∈ coeffs d n}

def reducedNumbers (n : ℕ) : Submodule ℚ ℂ := shortNumbers n ⊔ weightSpace (n-1)

/-- The first coordinate counts the sum of the rational coefficients. -/
def Average (e : Entry) (z : ℂ) : Prop :=
  ((1 : ℚ), z) ∈ Submodule.span ℚ {t : ℚ × ℂ | t.1 = 1 ∧ t.2 ∈ branches e}

/-- The normalized rational functional and the path-spanning assertion
from [DG, Proposition 3.4 and §3.12](https://doi.org/10.1016/j.ansens.2004.11.001#page=20).
Here β is the Betti function space and v evaluates the Hodge lift.
Multiplication by (2πi) to the weight is included in v. -/
def Betti (e : Entry) (z : ℂ) : Prop :=
  ∃ (β : Type) (_ : AddCommGroup β) (_ : Module ℚ β)
    (one : β) (v : (β →ₗ[ℚ] ℚ) →ₗ[ℚ] ℂ) (b : β →ₗ[ℚ] ℚ),
    b one = 1 ∧ v b = z ∧
      Submodule.span ℚ {φ : β →ₗ[ℚ] ℚ | φ one = 1 ∧ v φ ∈ branches e} = ⊤

variable {e : Entry} {x z : ℂ} {n : ℕ}

theorem Betti.average (h : Betti e z) : Average e z := by
  obtain ⟨β, _, _, one, v, b, hb, rfl, hspan⟩ := h
  let evalOne : (β →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun φ => φ one, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let P := Submodule.span ℚ {t : ℚ × ℂ | t.1 = 1 ∧ t.2 ∈ branches e}
  have hle : Submodule.span ℚ {φ : β →ₗ[ℚ] ℚ | φ one = 1 ∧ v φ ∈ branches e} ≤
      P.comap (evalOne.prod v) := by
    apply Submodule.span_le.mpr
    intro φ hφ
    exact Submodule.subset_span hφ
  have hh : (b one, v b) ∈ P := hle (by rw [hspan]; exact Submodule.mem_top)
  rw [hb] at hh
  exact hh

theorem Average.span (h : Average e z) : z ∈ Submodule.span ℚ (branches e) := by
  let S := (Submodule.span ℚ (branches e)).comap (LinearMap.snd ℚ ℚ ℂ)
  have hle : Submodule.span ℚ {t : ℚ × ℂ | t.1 = 1 ∧ t.2 ∈ branches e} ≤ S :=
    Submodule.span_le.mpr fun _ ht => Submodule.subset_span ht.2
  exact hle h

theorem Average.short (h : Average e z) (hs : Short n e) : z ∈ shortNumbers n := by
  refine Submodule.span_mono ?_ h.span
  intro y hy
  exact ⟨depth e.word, by rw [Entry.word_depth hs.2.1]; exact hs.2.2,
    by rw [← hs.1]; exact branch_coeff hy⟩

theorem Average.lower (h : Average e z) (he : e.wt < n) : z ∈ W (n-1) := by
  refine rational_span_mem ?_ h.span
  intro y hy
  exact coeff_mem_W (branch_coeff hy) (by omega)

/-- The coefficient of the specified branch cancels because the
functional takes one to one. -/
theorem Average.congruent (h : Average e z) (paths : PathFactorization)
    (hx : x ∈ branches e) : z - x ∈ W (e.wt-1) := by
  let diff := LinearMap.snd ℚ ℚ ℂ - (LinearMap.fst ℚ ℚ ℂ).smulRight x
  have hle : Submodule.span ℚ {t : ℚ × ℂ | t.1 = 1 ∧ t.2 ∈ branches e} ≤
      (weightSpace (e.wt-1)).comap diff := by
    apply Submodule.span_le.mpr
    rintro ⟨a, y⟩ ⟨ha, q, hq, hqw, hy⟩
    obtain ⟨p, hp, hpw, hx⟩ := hx
    change a = 1 at ha
    change y - a • x ∈ W (e.wt-1)
    rw [ha, one_smul, ← e.word_length]
    exact branch_congruence paths (hp.trans hq.symm) hpw hqw hx hy
  have hz : z - (1 : ℚ) • x ∈ W (e.wt-1) := hle h
  rwa [one_smul] at hz

end PolylogDepth.Specialization
