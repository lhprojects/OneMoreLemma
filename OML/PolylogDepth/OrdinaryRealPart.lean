module

public import OML.PolylogDepth.GeneratorsProducts

/-!
# Taking real parts in the interval expansions

The period 2πi contributes weight one and no depth. In a monomial
with all other factors real, pairs of these periods contribute −4π².
Unpaired periods give zero on taking real parts. This proves the
homogeneous rational substitution used in Lemma (realcoords).
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Generators
open scoped ComplexConjugate

/-- Rational linearity is needed for the dual coefficient functionals. -/
def realPart : ℂ →ₗ[ℚ] ℂ :=
  (Complex.ofRealCLM.toLinearMap.comp Complex.reCLM.toLinearMap).restrictScalars ℚ

theorem realPart_apply (z : ℂ) : realPart z = (z.re : ℂ) := rfl

theorem realPart_fixed {z : ℂ} (hz : conj z = z) : realPart z = z :=
  Complex.conj_eq_iff_re.mp hz

def RealFamily (B : Family) : Prop := ∀ d n, ∀ x ∈ B d n, conj x = x

def withTate (B : Family) : Family := fun d n =>
  {x | x ∈ B d n ∨ (d = 0 ∧ n = 1 ∧ x = tate)}

def withSquare (B : Family) : Family := fun d n =>
  {x | x ∈ B d n ∨ (d = 0 ∧ n = 2 ∧ x = (Real.pi : ℂ)^2)}

abbrev rationalProducts := productsOver ℚ

variable {B C : Family} {a b d n : ℕ} {x y : ℂ}

theorem rationalProducts_real (h : RealFamily B) (hx : x ∈ rationalProducts B d n) :
    conj x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,hm⟩ := hx
    clear hi
    induction hm with
    | one => exact map_one _
    | factor hx => exact h _ _ _ hx
    | mul _ _ ih ih' => rw [map_mul,ih,ih']
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add,ha,hb]
  | smul q _ _ ha => rw [map_rat_smul,ha]

theorem square_factor (B : Family) : (Real.pi : ℂ)^2 ∈ rationalProducts (withSquare B) 0 2 :=
  factor_mem (Or.inr ⟨rfl,rfl,rfl⟩)

theorem square_subst
    (h : ∀ d n, B d n ⊆ rationalProducts (withSquare C) d n) (r m : ℕ) :
    rationalProducts (withSquare B) r m ≤ rationalProducts (withSquare C) r m := by
  apply products_subst
  rintro d n x (hx | ⟨rfl,rfl,rfl⟩)
  · exact h d n hx
  · exact square_factor C

theorem tate_square : tate * tate = (-4 : ℚ) • (Real.pi : ℂ)^2 := by
  have he : tate * tate = (2 * (Real.pi : ℂ))^2 * Complex.I^2 := by
    unfold tate
    ring
  rw [he,Complex.I_sq,Algebra.smul_def,eq_ratCast]
  norm_num
  ring

/-- A monomial after pairing all possible Tate factors. -/
inductive TateParity (B : Family) : ℕ → ℕ → ℂ → Prop
  | even {d n : ℕ} {x : ℂ} (hr : conj x = x)
      (hx : x ∈ rationalProducts (withSquare B) d n) : TateParity B d n x
  | odd {d n : ℕ} {x : ℂ} (hr : conj x = x)
      (hx : x ∈ rationalProducts (withSquare B) d n) : TateParity B d (n+1) (tate*x)

theorem TateParity.mul (hx : TateParity B a b x) (hy : TateParity B d n y) :
    TateParity B (a+d) (b+n) (x*y) := by
  cases hx with
  | even rx hx =>
    cases hy with
    | even ry hy => exact .even (by rw [map_mul,rx,ry]) (products_mul hx hy)
    | odd ry hy =>
      rw [mul_left_comm,← Nat.add_assoc]
      exact .odd (by rw [map_mul,rx,ry]) (products_mul hx hy)
  | @odd j u rx hx =>
    cases hy with
    | even ry hy =>
      rw [mul_assoc, show j+1+n = j+n+1 by omega]
      exact .odd (by rw [map_mul,rx,ry]) (products_mul hx hy)
    | @odd l v ry hy =>
      rw [mul_mul_mul_comm,tate_square,smul_mul_assoc,
        show j+1+(l+1) = 2+(j+l) by omega]
      apply TateParity.even
      · simp [map_rat_smul,rx,ry]
      · have h := products_mul (square_factor B) (products_mul hx hy)
        rw [zero_add] at h
        exact Submodule.smul_mem _ _ h

theorem tateParity_of_monomial (h : RealFamily B) (hx : Monomial (withTate B) d n x) :
    TateParity B d n x := by
  induction hx with
  | one => exact .even (map_one _) (one_mem_products _)
  | factor hx =>
    rcases hx with hx | ⟨rfl,rfl,rfl⟩
    · exact .even (h _ _ _ hx) (factor_mem (Or.inl hx))
    · simpa only [mul_one] using
        (TateParity.odd (map_one (conj : ℂ →+* ℂ)) (one_mem_products (withSquare B)))
  | mul _ _ ih ih' => exact ih.mul ih'

theorem realPart_products (h : RealFamily B) (hx : x ∈ rationalProducts (withTate B) d n) :
    realPart x ∈ rationalProducts (withSquare B) d n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,hm⟩ := hx
    apply products_mono hi
    cases tateParity_of_monomial h hm with
    | even hr hm => rwa [realPart_fixed hr]
    | odd hr _ =>
      obtain ⟨z,rfl⟩ := Complex.conj_eq_iff_real.mp hr
      simp [realPart_apply,tate]
  | zero => simp
  | add x y _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul q x _ ha => rw [map_smul]; exact Submodule.smul_mem _ q ha

end PolylogDepth.Ordinary
