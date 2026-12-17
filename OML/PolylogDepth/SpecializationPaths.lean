module

public import OML.PolylogDepth.Bounds
public import OML.PolylogDepth.ActionSeries

/-!
# Branch comparison in the proof of Proposition (upper)

We expand changes of path as products of conjugated residue exponentials
and changes of tangent. The constant term cancels, leaving products of
shorter words. Each product has total depth bounded by the original depth.
The geometric input `PathFactorization` is separate from this calculation.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Action Finset
open scoped Classical

/-- Polynomials over L in coefficients of weight at most j. The second
index bounds the sum of depths separately in each monomial. -/
inductive DepthPolynomial (j : ℕ) : ℕ → ℂ → Prop where
  | scalar {s : ℕ} {x : ℂ} (h : x ∈ L) : DepthPolynomial j s x
  | coeff {s n : ℕ} {x : ℂ} (hn : n ≤ j) (h : x ∈ coeffs s n) : DepthPolynomial j s x
  | add {s : ℕ} {x y : ℂ} (hx : DepthPolynomial j s x) (hy : DepthPolynomial j s y) :
      DepthPolynomial j s (x+y)
  | mul {s d : ℕ} {x y : ℂ} (hx : DepthPolynomial j s x) (hy : DepthPolynomial j d y) :
      DepthPolynomial j (s+d) (x*y)

namespace DepthPolynomial
variable {s j m : ℕ} {x : ℂ}

theorem mono (h : DepthPolynomial j s x) (hle : j ≤ m) : DepthPolynomial m s x := by
  induction h with
  | scalar h => exact .scalar h
  | coeff hn h => exact .coeff (hn.trans hle) h
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem mem_W (h : DepthPolynomial j s x) : x ∈ W j := by
  induction h with
  | scalar h => exact L_le_W j h
  | coeff hn h => exact coeff_mem_W h hn
  | add _ _ h₁ h₂ => exact (W j).add_mem h₁ h₂
  | mul _ _ h₁ h₂ => exact (W j).mul_mem h₁ h₂

theorem sum {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, DepthPolynomial j s (f i)) : DepthPolynomial j s (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact .scalar L.zero_mem
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun a ha => h a (mem_insert_of_mem ha))

end DepthPolynomial

/-- A series of transports, restricted to any common alphabet. -/
def Transport (g : Series) : Prop :=
  ∃ p : PathData, ∀ w, g w ≠ 0 → p.allows w ∧ HasCoefficient p w (g w)

def reversal (g : Series) : Series := fun w => (-1 : ℂ)^w.length * g w.reverse

def residueExp (a : Option Pole) (r : ℂ) : Series := fun w =>
  if w = List.replicate w.length a then r^w.length / (w.length.factorial : ℂ) else 0

/-- Tangent changes use logarithms of algebraic ratios. Small loops
use ±2πi. In both cases exp(r) is algebraic. -/
inductive Change : Series → Prop where
  | unit : Change (basis [])
  | tangent (a : Option Pole) (r : ℂ) (hr : Complex.exp r ∈ k) : Change (residueExp a r)
  | loop (g : Series) (hg : Transport g) (hinv : concat (reversal g) g = basis [])
      (a : Option Pole) (r : ℂ) (hr : Complex.exp r ∈ k) :
      Change (concat (concat (reversal g) (residueExp a r)) g)
  | product {g h : Series} (hg : Change g) (hh : Change h) : Change (concat g h)

/-- The topological input to branch comparison. Restrict both paths to
the punctures in the word. The new path consists of the original path
and changes at its ends, with the series of inverses given by reversal. -/
def PathFactorization : Prop :=
  ∀ (p q : PathData) (w : Word), p.b = q.b → p.allows w → q.allows w →
    ∃ f l r : Series, Transport f ∧ Change l ∧ Change r ∧
      HasCoefficient p w (f w) ∧ HasCoefficient q w (concat (concat l f) r w)

private def Bounded (f : Series) : Prop :=
  ∀ w, DepthPolynomial w.length (depth w) (f w)

private def Lower (f : Series) : Prop :=
  f [] = 0 ∧ ∀ w, DepthPolynomial (w.length-1) (depth w) (f w)

private theorem depth_split (w : Word) (i : ℕ) :
    depth (w.take i) + depth (w.drop i) = depth w := by
  rw [depth, depth, depth, ← List.countP_append, List.take_append_drop]

private theorem Transport.bounded {f : Series} (h : Transport f) : Bounded f := by
  obtain ⟨p, hp⟩ := h
  intro w
  by_cases hw : f w = 0
  · rw [hw]
    exact .scalar L.zero_mem
  exact .coeff le_rfl ⟨p, w, (hp w hw).1, rfl, rfl, (hp w hw).2⟩

private theorem Bounded.reversal {f : Series} (h : Bounded f) : Bounded (reversal f) := by
  intro w
  have hw := h w.reverse
  rw [List.length_reverse, depth, List.countP_reverse] at hw
  have hs : DepthPolynomial w.length 0 ((-1 : ℂ)^w.length) :=
    .scalar (pow_mem (L.neg_mem L.one_mem) _)
  simpa only [zero_add, depth, Specialization.reversal] using hs.mul hw

private theorem Bounded.concat {f g : Series} (hf : Bounded f) (hg : Bounded g) :
    Bounded (concat f g) := by
  intro w
  apply DepthPolynomial.sum
  intro i _
  rw [← depth_split w i]
  exact ((hf _).mono (by simp)).mul ((hg _).mono (by simp))

private theorem Lower.add {f g : Series} (hf : Lower f) (hg : Lower g) : Lower (f+g) :=
  ⟨by rw [Pi.add_apply, hf.1, hg.1, add_zero], fun w => (hf.2 w).add (hg.2 w)⟩

private theorem Lower.right {f g : Series} (hf : Lower f) (hg : Bounded g) :
    Lower (concat f g) := by
  refine ⟨by simp [concat, hf.1], ?_⟩
  intro w
  apply DepthPolynomial.sum
  intro i _
  by_cases hi : i = 0
  · simp only [hi, List.take_zero, hf.1, zero_mul]
    exact .scalar L.zero_mem
  rw [← depth_split w i]
  exact ((hf.2 _).mono (by rw [List.length_take]; omega)).mul
    ((hg _).mono (by rw [List.length_drop]; omega))

private theorem Lower.left {f g : Series} (hf : Bounded f) (hg : Lower g) :
    Lower (concat f g) := by
  refine ⟨by simp [concat, hg.1], ?_⟩
  intro w
  apply DepthPolynomial.sum
  intro i _
  by_cases hi : w.length ≤ i
  · rw [List.drop_eq_nil_of_le hi, hg.1, mul_zero]
    exact .scalar L.zero_mem
  rw [← depth_split w i]
  exact ((hf _).mono (by rw [List.length_take]; omega)).mul
    ((hg.2 _).mono (by rw [List.length_drop]; omega))

private theorem sub_concat (f g h : Series) :
    concat (f-g) h = concat f h - concat g h := by
  funext w
  simp only [concat, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem concat_sub (f g h : Series) :
    concat f (g-h) = concat f g - concat f h := by
  funext w
  simp only [concat, Pi.sub_apply, mul_sub, sum_sub_distrib]

private theorem lower_exp (a : Option Pole) (r : ℂ) (hr : Complex.exp r ∈ k) :
    Lower (residueExp a r - basis []) := by
  have hrL : r ∈ L := IntermediateField.subset_adjoin k _ (Or.inr hr)
  refine ⟨by simp [residueExp, basis], ?_⟩
  intro w
  apply DepthPolynomial.scalar
  simp only [Pi.sub_apply, residueExp, basis]
  apply L.sub_mem
  · split
    · exact L.div_mem (pow_mem hrL _) (L.natCast_mem _)
    · exact L.zero_mem
  · split
    · exact L.one_mem
    · exact L.zero_mem

private theorem lower_bounded {f : Series} (h : Lower (f - basis [])) : Bounded f := by
  intro w
  have hunit : DepthPolynomial w.length (depth w) (basis [] w) := by
    apply DepthPolynomial.scalar
    unfold basis
    split
    · exact L.one_mem
    · exact L.zero_mem
  have he := ((h.2 w).mono (Nat.sub_le _ _)).add hunit
  rwa [Pi.sub_apply, sub_add_cancel] at he

private theorem Change.lower {f : Series} (h : Change f) : Lower (f - basis []) := by
  induction h with
  | unit =>
    rw [sub_self]
    exact ⟨rfl, fun _ => .scalar L.zero_mem⟩
  | tangent a r hr => exact lower_exp a r hr
  | loop g hg hinv a r hr =>
    have he := (Lower.left hg.bounded.reversal (lower_exp a r hr)).right hg.bounded
    rwa [concat_sub, concat_unit, sub_concat, hinv] at he
  | @product g f _ _ hg hf =>
    have he := Lower.left (lower_bounded hg) hf
    rw [concat_sub, concat_unit] at he
    simpa only [sub_add_sub_cancel] using he.add hg

/-- Expand the two path changes one at a time. Every surviving
exponential consumes a letter, so all path factors are shorter. -/
theorem branch_polynomial (h : PathFactorization) {p q : PathData} {w : Word} {x y : ℂ}
    (hb : p.b = q.b) (hp : p.allows w) (hq : q.allows w)
    (hx : HasCoefficient p w x) (hy : HasCoefficient q w y) :
    DepthPolynomial (w.length-1) (depth w) (y-x) := by
  obtain ⟨f, l, r, hf, hl, hr, h₁, h₂⟩ := h p q w hb hp hq
  have hleft := hl.lower.right hf.bounded
  have hright := Lower.left ((lower_bounded hl.lower).concat hf.bounded) hr.lower
  rw [sub_concat, unit_concat] at hleft
  rw [concat_sub, concat_unit] at hright
  rw [hx.unique h₁, hy.unique h₂]
  simpa only [Pi.add_apply, Pi.sub_apply, sub_add_sub_cancel] using
    (hright.add hleft).2 w

theorem branch_congruence (h : PathFactorization) {p q : PathData} {w : Word} {x y : ℂ}
    (hb : p.b = q.b) (hp : p.allows w) (hq : q.allows w)
    (hx : HasCoefficient p w x) (hy : HasCoefficient q w y) :
    y-x ∈ W (w.length-1) :=
  (branch_polynomial h hb hp hq hx hy).mem_W

end PolylogDepth.Specialization
