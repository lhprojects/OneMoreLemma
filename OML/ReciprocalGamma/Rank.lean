import FourRows.Nonvanishing
import FourRows.Projection
import OML.ReciprocalGamma.Columns
import OML.ReciprocalGamma.EffectiveCharacters

/-! Rank of the reciprocal columns, by primitive odd character projections. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence.Exponential
open FourRows FourRows.CRT DirichletCharacter

abbrev BasisDen := {n : ℕ // 3 ≤ n ∧ n ≠ 6 ∧ n ≠ 12 ∧ n ≠ 30}
abbrev TailDen := {n : ℕ // 6 ≤ n}

def effective (n : ℕ) : ℕ := if n % 4 = 2 then n / 2 else n

private theorem effective_shape (i : BasisDen) :
    (i.val = effective i.val ∧ (Odd (effective i.val) ∨ 4 ∣ effective i.val)) ∨
      (i.val = 2 * effective i.val ∧ Odd (effective i.val) ∧
        effective i.val ≠ 3 ∧ effective i.val ≠ 15) := by
  have h₆ := i.property.2.1
  have h₃₀ := i.property.2.2.2
  unfold effective
  split
  · rename_i h
    right
    exact ⟨by omega, ⟨i.val / 4, by omega⟩, by omega, by omega⟩
  · rename_i h
    left
    refine ⟨rfl, ?_⟩
    by_cases h₄ : i.val % 4 = 0
    · exact Or.inr ⟨i.val / 4, by omega⟩
    · exact Or.inl ⟨i.val / 2, by omega⟩

private theorem effective_ge (i : BasisDen) : 3 ≤ effective i.val := by
  have hi := i.property.1
  rcases effective_shape i with ⟨h, _⟩ | ⟨h, ⟨r, hr⟩, h₃, _⟩
  · omega
  · omega

private theorem effective_ne_twelve (i : BasisDen) : effective i.val ≠ 12 := by
  have hi := i.property.2.2.1
  rcases effective_shape i with ⟨h, _⟩ | ⟨_, ⟨r, hr⟩, _⟩
  · omega
  · omega

private theorem point_projection {d : ℕ} (hd : 3 ≤ d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∃ L : (GammaGal → ℚ) →ₗ[ℚ] ℂ, ∀ i : Point, i.d ≤ d →
      L (centered i.x) = if i.d = d then χ (i.a : ZMod d) else 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨F, hF⟩ := exists_projection_direct hd χ hp ho
    (fun _ hp' ho' => primitive_odd_sum_ne_zero hp' ho')
  let L := F.comp (gammaEval d.factorial (Nat.factorial_pos _))
  refine ⟨L, fun i hi => ?_⟩
  change F (gammaEval _ _ (fun g => cycFrac g i.x - 1 / 2)) = _
  rw [gammaEval_centered _ _ i.x (i.den_dvd.trans (Nat.dvd_factorial (by
    have := i.den_ge
    omega) hi))]
  exact hF i hi

private theorem effective_projection {d : ℕ} (hd : 3 ≤ d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∃ L : (GammaGal → ℚ) →ₗ[ℚ] ℂ, ∀ i : BasisDen, effective i.val ≤ d →
      L (reciprocalColumn i.val) =
        if effective i.val = d then
          if i.val = d then 1 else 1 + χ (halfNumerator d : ZMod d)
        else 0 := by
  obtain ⟨L, hL⟩ := point_projection hd χ hp ho
  refine ⟨L, fun i hi => ?_⟩
  have hg := effective_ge i
  let e := effective i.val
  have hw : L (reciprocalColumn e) = if e = d then 1 else 0 := by
    simpa [e, reciprocalPoint, reciprocalColumn, Point.x, reciprocal] using
      hL (reciprocalPoint e hg) hi
  rcases effective_shape i with ⟨he, _⟩ | ⟨he, ho', _, _⟩
  · change i.val = e at he
    rw [show reciprocalColumn i.val = reciprocalColumn e from congrArg reciprocalColumn he, hw]
    split
    · rename_i h
      simp [he, h]
    · rfl
  · change i.val = 2 * e at he
    rw [show reciprocalColumn i.val = reciprocalColumn (2 * e) from congrArg reciprocalColumn he,
      reciprocalColumn_double hg ho', map_add, hw, hL (halfPoint e hg ho') hi]
    by_cases hh : e = d
    · have hne : i.val ≠ d := by omega
      simp [e] at hh
      simp [e, hh, hne, halfPoint]
    · simp [e] at hh
      simp [e, hh, halfPoint]

private theorem half_evaluation_ne {d : ℕ} (hd : Odd d)
    {χ ψ : DirichletCharacter ℂ d} (hχ : χ.Odd) (hψ : ψ.Odd) (h : χ 2 ≠ ψ 2) :
    χ (halfNumerator d : ZMod d) ≠ ψ (halfNumerator d : ZMod d) := by
  have hz : (2 : ZMod d) * (halfNumerator d : ZMod d) = -1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod d)) (halfNumerator_spec hd)
    push_cast at hh
    rw [ZMod.natCast_self] at hh
    linear_combination hh
  have hχz : χ 2 * χ (halfNumerator d : ZMod d) = -1 := by rw [← map_mul, hz]; exact hχ
  have hψz : ψ 2 * ψ (halfNumerator d : ZMod d) = -1 := by rw [← map_mul, hz]; exact hψ
  intro he
  have hne : ψ (halfNumerator d : ZMod d) ≠ 0 :=
    right_ne_zero_of_mul (hψz.trans_ne (by simp))
  rw [he] at hχz
  exact h (mul_right_cancel₀ hne (hχz.trans hψz.symm))

private theorem isolate (j : BasisDen) :
    ∃ L : (GammaGal → ℚ) →ₗ[ℚ] ℂ, L (reciprocalColumn j.val) ≠ 0 ∧
      ∀ i : BasisDen, i ≠ j → effective i.val ≤ effective j.val →
        L (reciprocalColumn i.val) = 0 := by
  let d := effective j.val
  have hd : 3 ≤ d := effective_ge j
  by_cases hpair : Odd d ∧ d ≠ 3 ∧ d ≠ 15
  · obtain ⟨χ, ψ, hχ, hψ, hχo, hψo, hχψ⟩ :=
      odd_characters_distinguish_two hpair.1 hd hpair.2.1 hpair.2.2
    obtain ⟨L, hL⟩ := effective_projection hd χ hχ hχo
    obtain ⟨M, hM⟩ := effective_projection hd ψ hψ hψo
    let a := 1 + χ (halfNumerator d : ZMod d)
    let b := 1 + ψ (halfNumerator d : ZMod d)
    have hab : a ≠ b := fun he =>
      half_evaluation_ne hpair.1 hχo hψo hχψ (add_left_cancel he)
    have htop : effective j.val = d := rfl
    by_cases hj : j.val = d
    · refine ⟨b • L - a • M, ?_, ?_⟩
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hL j htop.le,
          hM j htop.le, smul_eq_mul, smul_eq_mul]
        simp only [htop, ite_true]
        simpa only [hj, ite_true, mul_one] using sub_ne_zero.mpr hab.symm
      · intro i hin hi
        by_cases hitop : effective i.val = d
        · have hine : i.val ≠ d := fun h => hin (Subtype.ext (h.trans hj.symm))
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hL i hi, hM i hi,
            hitop, hine, ite_true, ite_false]
          change b * a - a * b = 0
          ring
        · simp [hL i hi, hM i hi, hitop]
    · refine ⟨L - M, ?_, ?_⟩
      · simp only [LinearMap.sub_apply, hL j htop.le, hM j htop.le, htop, hj,
          ite_true, ite_false]
        exact sub_ne_zero.mpr hab
      · intro i hin hi
        by_cases hitop : effective i.val = d
        · have hie : i.val = d := by
            rcases effective_shape i with ⟨h, _⟩ | ⟨h, _⟩
            · exact h.trans hitop
            · rcases effective_shape j with ⟨h', _⟩ | ⟨h', _⟩
              · exact (hj h').elim
              · exact (hin (Subtype.ext (h.trans (by rw [hitop, ← htop, ← h'])))).elim
          rw [LinearMap.sub_apply, hL i hi, hM i hi]
          simp only [hie, ite_true, sub_self]
        · simp [hL i hi, hM i hi, hitop]
  · have hs (i : BasisDen) (hi : effective i.val = d) : i.val = d := by
      rcases effective_shape i with ⟨h, _⟩ | ⟨_, ho, h₃, h₁₅⟩
      · exact h.trans hi
      · exact (hpair (hi ▸ ⟨ho, h₃, h₁₅⟩)).elim
    have hc : ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ.Odd := by
      rcases effective_shape j with ⟨_, ho | h₄⟩ | ⟨_, ho, _, _⟩
      · exact odd_primitive_at_odd_level ho hd
      · exact odd_primitive_at_four_dvd h₄ (by omega) (effective_ne_twelve j)
      · exact odd_primitive_at_odd_level ho hd
    obtain ⟨χ, hp, ho⟩ := hc
    obtain ⟨L, hL⟩ := effective_projection hd χ hp ho
    have htop : effective j.val = d := rfl
    refine ⟨L, ?_, ?_⟩
    · rw [hL j htop.le]
      simp only [htop, ite_true]
      simpa only [hs j htop, ite_true] using (one_ne_zero : (1 : ℂ) ≠ 0)
    · intro i hin hi
      have hne : effective i.val ≠ d := fun h =>
        hin (Subtype.ext ((hs i h).trans (hs j htop).symm))
      simp [hL i hi, hne]

theorem basis_independent : LinearIndependent ℚ (fun i : BasisDen => reciprocalColumn i.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s f h i hi
  by_contra hn
  let t := s.filter (fun k => f k ≠ 0)
  obtain ⟨j, hj, hmax⟩ := t.exists_max_image (fun k => effective k.val)
    ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  have ⟨hjs, hnj⟩ := Finset.mem_filter.mp hj
  obtain ⟨L, hL, hz⟩ := isolate j
  have he := congrArg L h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hjs] at he
  · rw [map_smul, smul_eq_zero] at he
    exact he.elim hnj hL
  · intro l hl hne
    rw [map_smul]
    by_cases hfl : f l = 0
    · rw [hfl, zero_smul]
    · rw [hz l hne (hmax _ (Finset.mem_filter.mpr ⟨hl, hfl⟩)), smul_zero]

private def d3 : BasisDen := ⟨3, by decide⟩
private def d4 : BasisDen := ⟨4, by decide⟩
private def d5 : BasisDen := ⟨5, by decide⟩

private def tailIndex (i : TailDen) : BasisDen := by
  by_cases h₆ : i.val = 6
  · exact d3
  by_cases h₁₂ : i.val = 12
  · exact d4
  by_cases h₃₀ : i.val = 30
  · exact d5
  exact ⟨i.val, i.property.trans' (by decide), h₆, h₁₂, h₃₀⟩

private theorem tailIndex_injective : Function.Injective tailIndex := by
  intro i j h
  have hi := i.property
  have hj := j.property
  have hv := congrArg Subtype.val h
  apply Subtype.ext
  simp only [tailIndex] at hv
  split_ifs at hv <;> dsimp [d3, d4, d5] at hv <;> omega

theorem tail_independent : LinearIndependent ℚ (fun i : TailDen => reciprocalColumn i.val) := by
  classical
  let v (i : BasisDen) := reciprocalColumn i.val
  let v₁ := Function.update v d4 (reciprocalColumn 12)
  let v₂ := Function.update v₁ d5 (reciprocalColumn 30)
  let v₃ := Function.update v₂ d3 (reciprocalColumn 6)
  have h₃₄ : d3 ≠ d4 := by decide
  have h₃₅ : d3 ≠ d5 := by decide
  have h₅₄ : d5 ≠ d4 := by decide
  have h₁ : LinearIndependent ℚ v₁ := by
    apply (basis_independent : LinearIndependent ℚ v).update
    refine ⟨1, by simp, Finsupp.single d3 1 + Finsupp.single d4 1, ?_, ?_⟩
    · simp [h₃₄]
    · simpa [v, d3, d4, Finsupp.linearCombination_single] using small_relations.2.1
  have h₂ : LinearIndependent ℚ v₂ := by
    apply h₁.update
    refine ⟨1, by simp, Finsupp.single d3 1 + Finsupp.single d5 1, ?_, ?_⟩
    · simp [h₃₅]
    · simp [v₁, v, h₃₄, h₅₄, Finsupp.linearCombination_single]
      exact small_relations.2.2
  have h₃ : LinearIndependent ℚ v₃ := by
    apply h₂.update
    refine ⟨1, by simp, Finsupp.single d3 2, ?_, ?_⟩
    · norm_num
    · simp [v₂, v₁, v, h₃₅, h₃₄, Finsupp.linearCombination_single]
      exact small_relations.1
  have he : v₃ ∘ tailIndex = fun i : TailDen => reciprocalColumn i.val := by
    funext i
    have hi := i.property
    simp only [Function.comp_apply, tailIndex]
    split_ifs with h₆ h₁₂ h₃₀
    · simp [v₃, h₆]
    · simp [v₃, v₂, v₁, h₁₂, Ne.symm h₃₄, Ne.symm h₅₄]
    · simp [v₃, v₂, h₃₀, Ne.symm h₃₅]
    · have hne₃ : (⟨i.val, i.property.trans' (by decide), h₆, h₁₂, h₃₀⟩ : BasisDen) ≠ d3 :=
        fun h => by have := congrArg Subtype.val h; change i.val = 3 at this; omega
      have hne₄ : (⟨i.val, i.property.trans' (by decide), h₆, h₁₂, h₃₀⟩ : BasisDen) ≠ d4 :=
        fun h => by have := congrArg Subtype.val h; change i.val = 4 at this; omega
      have hne₅ : (⟨i.val, i.property.trans' (by decide), h₆, h₁₂, h₃₀⟩ : BasisDen) ≠ d5 :=
        fun h => by have := congrArg Subtype.val h; change i.val = 5 at this; omega
      simp [v₃, v₂, v₁, v, hne₃, hne₄, hne₅]
  exact he ▸ h₃.comp tailIndex tailIndex_injective

end ReciprocalGamma
