module

public import OML.PolylogDepth.Radial
public import OML.PolylogDepth.Ratios

/-!
# Consequences of the radial path formula

Here we write out the consecutive ratios for any endpoint and specialize
the path to the interval from zero to one with one nonzero puncture.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Topology
variable {d : ℕ}

def arguments (b : ℂ) (a : Fin d → Pole) : Fin d → ℂ :=
  Ratios.ratios b (fun i => letterPole (some (a i)))

theorem prefix_arguments (b : ℂ) (a : Fin d → Pole) (i : Fin d) :
    prefixProduct (arguments b a) i = ratio b (a i) :=
  Ratios.prefix_ratios b (a := fun j => letterPole (some (a j))) (fun j => pole_ne (a j)) i

/-- The endpoint b is nonzero and the word uses the specified poles.
The initial logarithm uses the ray parameter. As the inner limit exists,
a constant rescaling of the lower cutoff does not change it. -/
theorem ray_coefficient (b : ℂ) (hb : b ≠ 0) (s : Fin (d+1) → ℕ)
    (a : Fin (d+1) → Pole) (hs : ∀ i, 0 < s i)
    (ha : ∀ i, ‖b / letterPole (some (a i))‖ ≤ 1) (hc : Converges s (arguments b a)) :
    ∃ F : ℝ → ℂ, (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      LogConstant (fun t => raw (line b) (Real.exp (-t)) (code s a) r) (F r)) ∧
      Tendsto (fun t => F (1 - Real.exp (-t))) atTop
        (𝓝 ((-1 : ℂ)^(d+1) * Li s (arguments b a))) ∧
      LogConstant (fun t => F (1 - Real.exp (-t)))
        ((-1 : ℂ)^(d+1) * Li s (arguments b a)) := by
  have hz : radial (arguments b a) := by
    intro i
    rw [prefix_arguments]
    exact ha i
  obtain ⟨hl, hr⟩ := ray_limits hb hs hz hc (fun i => (prefix_arguments b a i).symm)
  exact ⟨fun r => (-1 : ℂ)^(d+1) * series s (prefixProduct (arguments b a)) r,
    fun r h => .of_limit (hl r h), hr, .of_limit hr⟩

theorem mzv_mem_H {s : List ℕ} (h : Admissible s) : (mzv s : ℂ) ∈ H := by
  rw [← li_one_eq_mzv h]
  have hc := (li_of_summable (summable_mzv h)).1
  obtain ⟨hp, b, t, rfl, _⟩ := h
  let a : Fin (t.length+1) → Pole := fun _ => 1
  have ha (i : Fin (t.length+1)) : ‖ratio 1 (a i)‖ ≤ 1 := by simp [a, ratio, letterPole]
  have hs : ∀ i, 0 < (b :: t).get i := fun i => hp _ (List.get_mem ..)
  have he (i) : ratio 1 (a i) = prefixProduct (1 : Fin (t.length+1) → ℂ) i := by
    simp [prefixProduct, a, ratio, letterPole]
  have hz : radial (1 : Fin (t.length+1) → ℂ) := fun i => by simp [prefixProduct]
  have hc' := unit_coefficient (d := t.length) (s := (b :: t).get) hs hz hc he ha
  have hcard : (unitPath a ha).S.card ≤ 1 := by
    change (Finset.univ.image a).card ≤ 1
    exact Finset.card_le_one.mpr (by
      intro c hc e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      rfl)
  have hmem : (-1 : ℂ)^(t.length+1) * Li (b :: t).get 1 ∈ H :=
    overL_mem ⟨_, _, hcard, unitPath_allows a ha (b :: t).get, hc'⟩
  have H' := H.div_mem hmem (pow_mem (H.neg_mem H.one_mem) (t.length+1))
  rwa [mul_div_cancel_left₀ _ (by simp : (-1 : ℂ)^(t.length+1) ≠ 0)] at H'

theorem M_le_H (r : ℕ) : M r ≤ H := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨_, hs, _, rfl⟩
  exact mzv_mem_H hs

end PolylogDepth.Radial
