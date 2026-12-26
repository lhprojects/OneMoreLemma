import OML.HaiWalsh.IndexTwoCubicMinkowski
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Dirichlet's theorem gives the cubic norm-one group from the cubic signature. -/

namespace HaiWalsh.IndexTwoCubic

open NumberField
open scoped NumberField

private theorem cyclicNormOneUnits_of_signed_generator (g : Orderˣ)
    (H : ∀ u : Orderˣ, ∃ j : ℤ, u = g^j ∨ u = -(g^j)) : CyclicNormOneUnits := by
  have hn : IsUnit (Algebra.norm ℤ (g : Order)) := g.isUnit.map (Algebra.norm ℤ)
  have hg : ∃ a : Orderˣ, Algebra.norm ℤ (a : Order) = 1 ∧
      ∀ u : Orderˣ, ∃ j : ℤ, u = a^j ∨ u = -(a^j) := by
    rcases Int.isUnit_iff.mp hn with hg | hg
    · exact ⟨g,hg,H⟩
    · refine ⟨-g, ?_, ?_⟩
      · rw [Units.val_neg, ← neg_one_mul, map_mul, norm_neg_one, hg]
        norm_num
      · intro u
        obtain ⟨j,hj⟩ := H u
        refine ⟨j,?_⟩
        rcases Int.even_or_odd j with he | ho
        · rwa [he.neg_zpow]
        · simpa only [ho.neg_zpow,neg_neg,or_comm] using hj
  obtain ⟨a,ha,hgen⟩ := hg
  refine ⟨a,?_⟩
  intro u hu
  obtain ⟨j,hj | hj⟩ := hgen u
  · exact ⟨j,hj⟩
  · have Hnorm : Units.map (Algebra.norm ℤ) a = 1 := Units.ext ha
    have Hpow : Algebra.norm ℤ ((a^j : Orderˣ) : Order) = 1 := by
      exact congrArg (fun w : ℤˣ => (w : ℤ)) (by rw [map_zpow,Hnorm,one_zpow] :
        Units.map (Algebra.norm ℤ) (a^j) = 1)
    rw [hj, Units.val_neg, ← neg_one_mul, map_mul, norm_neg_one, Hpow, mul_one] at hu
    omega

/-- With the full cubic ring of integers and its signature identified,
Dirichlet's theorem gives the cyclic norm-one unit group. -/
theorem cyclicNormOneUnits_of_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) (hdegree : Module.finrank ℚ K = 3)
    (hreal : InfinitePlace.nrRealPlaces K = 1) : CyclicNormOneUnits := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hrank : NumberField.Units.rank K = 1 := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have hOdd : Odd (Module.finrank ℚ K) := by rw [hdegree]; decide
  let i : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  let f : Orderˣ →* (𝓞 K)ˣ := Units.map e.toMonoidHom
  let f' : (𝓞 K)ˣ →* Orderˣ := Units.map e.symm.toMonoidHom
  let g := f' (NumberField.Units.fundSystem K i)
  apply cyclicNormOneUnits_of_signed_generator g
  intro u
  obtain ⟨⟨ζ,p⟩,hp,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K (f u)
  have Hprod : (∏ j, (NumberField.Units.fundSystem K j)^(p j)) =
      (NumberField.Units.fundSystem K i)^(p i) := by
    refine Finset.prod_eq_single i (fun j _ h => (h ?_).elim) (by simp)
    exact Fin.ext (by have := j.isLt; simp [i]; omega)
  simp only [Hprod] at hp
  have hζ := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hOdd ζ
  have Hfu : f' (f u) = u := by
    apply Units.ext
    change e.symm (e (u : Order)) = _
    exact e.symm_apply_apply _
  have Hg := congrArg f' hp
  rw [Hfu,map_mul,map_zpow] at Hg
  change u = f' ζ*g^(p i) at Hg
  refine ⟨p i,?_⟩
  rcases hζ with h | h
  · exact Or.inl (by simpa only [h,map_one,one_mul] using Hg)
  · have Hneg : f' (-1) = -1 := by simp [f']
    exact Or.inr (by simpa only [h,Hneg,neg_one_mul] using Hg)

end HaiWalsh.IndexTwoCubic
