module

public import OML.PolylogDepth.RadialExpansion
public import OML.PolylogDepth.Fields

/-!
# From words to series (Lemma 1.2)

The two limits in `ray_limits` apply on an arbitrary ray. To realize a
general series as a path coefficient we use the specialization b = 1.
The initial tangent is then the unit tangent and the terminal tangent,
when needed, has scalar −1. Repetitions among poles are permitted.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Topology
variable {d : ℕ}

/-- The family S is the image of the pole list, with repetitions removed. -/
def unitPath (a : Fin d → Pole) (ha : ∀ i, ‖ratio 1 (a i)‖ ≤ 1) : PathData where
  S := Finset.univ.image a
  b := 1
  v := -1
  γ := line 1
  piecewise := by
    refine ⟨1, fun i => (i.val : ℝ), ?_, by simp, by simp, ?_⟩
    · exact fun _ _ h => Nat.cast_lt.mpr h
    · intro i
      have he : line 1 = ⇑Complex.ofRealCLM := by funext t; simp [line]
      rw [he]
      exact Complex.ofRealCLM.contDiff.contDiffOn
  source := by simp [line]
  target := by simp [line]
  avoids := by
    intro t ht
    refine ⟨by simpa [line] using ht.1.ne', ?_⟩
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    intro h
    have hh := norm_mul_lt (ha i) ht.1.le ht.2
    have he : ratio 1 (a i) * (t : ℂ) = 1 := by
      have hx : (t : ℂ) = letterPole (some (a i)) := by simpa [line] using h
      rw [ratio, hx, div_mul_cancel₀ _ (pole_ne _)]
    rw [he, norm_one] at hh
    exact lt_irrefl _ hh
  initial := .of_forall fun _ => by simp [line]
  terminal := fun _ => .of_forall fun _ => by simp [line, letterPole, sub_eq_add_neg]

theorem unitPath_allows (a : Fin d → Pole) (ha : ∀ i, ‖ratio 1 (a i)‖ ≤ 1)
    (s : Fin d → ℕ) : (unitPath a ha).allows (code s a) := by
  intro c hc
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  simp [List.mem_replicate] at hc
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hc.symm⟩

/-- At each singular endpoint the actual limit implies the constant-term
condition, taking the real and imaginary constant polynomials. -/
theorem unit_coefficient {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    {a : Fin (d+1) → Pole} (hs : ∀ i, 0 < s i) (hz : radial z)
    (hc : Converges s z) (hp : ∀ i, ratio 1 (a i) = prefixProduct z i)
    (ha : ∀ i, ‖ratio 1 (a i)‖ ≤ 1) :
    HasCoefficient (unitPath a ha) (code s a) ((-1 : ℂ)^(d+1) * Li s z) := by
  obtain ⟨hstart, hend⟩ := ray_limits one_ne_zero hs hz hc hp
  exact ⟨fun r => (-1 : ℂ)^(d+1) * series s (prefixProduct z) r,
    fun r hr => .of_limit (hstart r hr), fun _ => .of_limit hend, fun _ => hend⟩

/-- The nonzero arguments give algebraic nonzero reciprocal prefix products. -/
theorem poles_exist (z : Fin d → ℂ) (hk : ∀ i, z i ∈ k) (hne : ∀ i, z i ≠ 0) :
    ∃ a : Fin d → Pole, ∀ i, ratio 1 (a i) = prefixProduct z i := by
  have hmem (i : Fin d) : prefixProduct z i ∈ k := k.prod_mem fun j _ => hk j
  have hn (i : Fin d) : prefixProduct z i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  let q (i : Fin d) : k := ⟨prefixProduct z i, hmem i⟩
  have hq (i : Fin d) : q i ≠ 0 := by
    intro h
    exact hn i (congrArg (fun x : k => (x : ℂ)) h)
  refine ⟨fun i => Units.mk0 (q i)⁻¹ (inv_ne_zero (hq i)), ?_⟩
  intro i
  simp [ratio, letterPole, q]

theorem words_of_prefix (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ)
    (hs : ∀ i, 0 < s i) (hz : radial z) (hc : Converges s z)
    (hk : ∀ i, z i ∈ k) (hne : ∀ i, z i ≠ 0) :
    ∃ (p : PathData) (a : Fin (d+1) → Pole), p.allows (code s a) ∧
      HasCoefficient p (code s a) ((-1 : ℂ)^(d+1) * Li s z) := by
  obtain ⟨a, hp⟩ := poles_exist z hk hne
  have ha (i) : ‖ratio 1 (a i)‖ ≤ 1 := (hp i).symm ▸ hz i
  exact ⟨unitPath a ha, a, unitPath_allows a ha s, unit_coefficient hs hz hc hp ha⟩

theorem words : RadialWords := fun s z => words_of_prefix s z

end PolylogDepth.Radial
