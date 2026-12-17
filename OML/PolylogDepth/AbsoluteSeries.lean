module

public import OML.PolylogDepth.AbsolutePairs
public import OML.PolylogDepth.GeneratorsSeries
public import OML.PolylogDepth.Logarithms

/-!
# Appendix B. The two filtered algebras and the absolute radial case

The actual series in the smaller generating set give path coefficients
by the radial formula. Conversely every radial word beginning with X and
ending with Y has a unit path whose coefficient lies in the series algebra.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Generators Ratios.Shuffle

def S (r n : ℕ) : Subalgebra L ℂ :=
  Algebra.adjoin L {x | ∃ d m, d ≤ r ∧ m ≤ n ∧ x ∈ strongSeries d m}

def D (d n : ℕ) : Subalgebra L ℂ := A d (n-1) ⊔ A (d-1) n

theorem mem_base {E : Subalgebra L ℂ} {x : ℂ} (h : x ∈ L) : x ∈ E :=
  E.algebraMap_mem ⟨x, h⟩

theorem mem_sign (E : Subalgebra L ℂ) (d : ℕ) : (-1 : ℂ)^d ∈ E :=
  pow_mem (E.neg_mem E.one_mem) _

theorem sign_mem_iff {E : Subalgebra L ℂ} (d : ℕ) (x : ℂ) :
    (-1 : ℂ)^d * x ∈ E ↔ x ∈ E := by
  refine ⟨fun h => ?_, E.mul_mem (mem_sign E d)⟩
  have hh := E.mul_mem (mem_sign E d) h
  rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hh

theorem mem_A {d n : ℕ} {p : PathData} {w : Word} {x : ℂ} (hp : p.allows w)
    (hx : HasCoefficient p w x) (hd : depth w ≤ d) (hn : w.length ≤ n) : x ∈ A d n :=
  Algebra.subset_adjoin ⟨_, _, hd, hn, p, w, hp, rfl, rfl, hx⟩

theorem S_mono {d r m n : ℕ} (hdr : d ≤ r) (hmn : m ≤ n) : S d m ≤ S r n := by
  apply Algebra.adjoin_le
  rintro x ⟨e, l, he, hl, hx⟩
  exact Algebra.subset_adjoin ⟨e, l, he.trans hdr, hl.trans hmn, hx⟩

theorem S_le_A (r n : ℕ) : S r n ≤ A r n := by
  apply Algebra.adjoin_le
  rintro x ⟨d, m, hd, hm, hx⟩
  rcases signed_coeff Radial.words (strong_subset d m hx) with rfl | h
  · exact (A r n).zero_mem
  · exact (sign_mem_iff d x).mp (Algebra.subset_adjoin ⟨d, m, hd, hm, h⟩)

theorem arguments_mem {d : ℕ} (a : Fin (d+1) → Pole) (i : Fin (d+1)) :
    Radial.arguments 1 a i ∈ k ∧ Radial.arguments 1 a i ≠ 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [Radial.arguments, Ratios.ratios_zero]
    exact ⟨k.div_mem k.one_mem (Logarithms.letterPole_mem _),
      div_ne_zero one_ne_zero (Radial.pole_ne _)⟩
  | succ i =>
    rw [Radial.arguments, Ratios.ratios_succ]
    exact ⟨k.div_mem (Logarithms.letterPole_mem _) (Logarithms.letterPole_mem _),
      div_ne_zero (Radial.pole_ne _) (Radial.pole_ne _)⟩

/-- Step 4 after the initial run has been removed. -/
theorem radial_absolute {v : Word} (he : EndsY (none :: v)) (hr : radialPoles (none :: v)) :
    ∃ (p : PathData) (x : ℂ), p.b = 1 ∧ p.allows (none :: v) ∧
      HasCoefficient p (none :: v) x ∧ x ∈ S (depth (none :: v)) (none :: v).length := by
  obtain ⟨d, s, a, hs, h0, hw⟩ := radial_decode he
  rw [← hw] at hr ⊢
  let z := Radial.arguments 1 a
  have ha := radial_code_bound hr
  have hz : radial z := fun i => by rw [show z = _ from rfl, Radial.prefix_arguments]; exact ha i
  have hsum := summable_radial hs h0 hz
  have hcoeff := Radial.unit_coefficient hs hz (li_of_summable hsum).1
    (fun i => (Radial.prefix_arguments 1 a i).symm) ha
  refine ⟨Radial.unitPath a ha, _, rfl, Radial.unitPath_allows a ha s, hcoeff, ?_⟩
  rw [depth_code, length_code s hs, sign_mem_iff]
  apply Algebra.subset_adjoin
  exact ⟨_, _, le_rfl, le_rfl, Nat.succ_pos d, ⟨s, hs, rfl⟩, z, h0,
    fun i => (arguments_mem a i).1, fun i => (arguments_mem a i).2, hz, hsum, rfl⟩

/-- The two strict bounds in D use separate induction hypotheses. -/
theorem smaller_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (ih : ∀ m e, m < n ∨ (m = n ∧ e < d) → coeffs e m ⊆ S e m) :
    D d n ≤ S d n := by
  apply sup_le
  · apply Algebra.adjoin_le
    rintro x ⟨e, m, he, hm, hx⟩
    exact S_mono he (by omega) (ih m e (.inl (by omega)) hx)
  · apply Algebra.adjoin_le
    rintro x ⟨e, m, he, hm, hx⟩
    exact S_mono (by omega) hm (ih m e (by omega) hx)

/-- Induction on weight and then on depth, with the pure and weight-one
cases supplied by the actual regularized logarithms. -/
theorem generation_of_step
    (step : ∀ (d n : ℕ), 0 < d → 1 < n → D d n ≤ S d n → coeffs d n ⊆ S d n) :
    AbsoluteGeneration := by
  have main (n d : ℕ) : coeffs d n ⊆ S d n := by
    induction n using Nat.strong_induction_on generalizing d with
    | h n ih =>
      induction d using Nat.strong_induction_on with
      | h d jh =>
        by_cases hn : n ≤ 1
        · rintro x ⟨p, w, hp, rfl, rfl, hx⟩
          exact mem_base (Logarithms.short_mem hx hp hn)
        by_cases hd : d = 0
        · rintro x ⟨p, w, hp, rfl, rfl, hx⟩
          exact mem_base (Logarithms.pure_mem hx hp hd)
        refine step d n (by omega) (by omega) (smaller_le (by omega) (by omega) ?_)
        rintro m e (hm | ⟨rfl, he⟩)
        · exact ih m hm e
        · exact jh e he
  intro r n
  apply le_antisymm _ (S_le_A r n)
  apply Algebra.adjoin_le
  rintro x ⟨d, m, hd, hm, hx⟩
  exact S_mono hd hm (main m d hx)

end PolylogDepth.Absolute
