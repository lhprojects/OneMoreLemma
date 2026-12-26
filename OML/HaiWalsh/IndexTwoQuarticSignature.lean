import OML.HaiWalsh.IndexTwoQuarticField

/-! The two real places of the quartic number field. -/

namespace HaiWalsh.IndexTwoQuartic

open Polynomial NumberField
open scoped NumberField

private def quarticValue (x : ℝ) : ℝ := x*(x+2)^3-2

private theorem quartic_nonreal_interval {x : ℝ} (H : quarticValue x = 0) :
    x < -2 ∨ 0 < x := by
  by_contra! h
  have H' := mul_nonpos_of_nonpos_of_nonneg h.2
    (pow_nonneg (by linarith : 0 ≤ x+2) 3)
  unfold quarticValue at H
  linarith

private theorem quartic_strictMono : StrictMonoOn quarticValue (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hpow : (x+2)^3 < (y+2)^3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  unfold quarticValue
  exact sub_lt_sub_right
    ((mul_lt_mul_of_pos_right hxy (pow_pos (by linarith : 0 < x+2) 3)).trans
      (mul_lt_mul_of_pos_left hpow hy)) _

private theorem quartic_strictAnti : StrictAntiOn quarticValue (Set.Iio (-2)) := by
  intro x hx y hy hxy
  change x < -2 at hx
  change y < -2 at hy
  have hpow : (-y-2)^3 < (-x-2)^3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have H : (-y)*(-y-2)^3 < (-x)*(-x-2)^3 :=
    (mul_lt_mul_of_pos_right (neg_lt_neg hxy) (pow_pos (by linarith : 0 < -y-2) 3)).trans
      (mul_lt_mul_of_pos_left hpow (by linarith))
  unfold quarticValue
  linarith only [H]

private theorem rationalPolynomial_eq : rationalPolynomial = X*(X+2)^3-2 := by
  simp [rationalPolynomial,definingPolynomial]

private theorem fieldRoot_eq : fieldRoot*(fieldRoot+2)^3-2 = 0 := by
  have H : rationalPolynomial.eval₂ (AdjoinRoot.of rationalPolynomial) fieldRoot = 0 :=
    AdjoinRoot.eval₂_root rationalPolynomial
  have E := congrArg (fun p : ℚ[X] => p.eval₂ (AdjoinRoot.of rationalPolynomial) fieldRoot)
    rationalPolynomial_eq
  rw [E,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_add,eval₂_X,eval₂_ofNat] at H
  exact H

private abbrev RealEmbeddings := {f : Model →+* ℂ // ComplexEmbedding.IsReal f}

private theorem embedding_root_im (f : RealEmbeddings) : (f.1 fieldRoot).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq,
    ComplexEmbedding.isReal_iff.mp f.2]

private theorem embedding_root_eq (f : RealEmbeddings) : quarticValue ((f.1 fieldRoot).re) = 0 := by
  have H := congrArg f.1 fieldRoot_eq
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_zero] at H
  have hcoe : ((f.1 fieldRoot).re : ℂ) = f.1 fieldRoot :=
    Complex.ext (by simp) (by simpa using (embedding_root_im f).symm)
  rw [← hcoe] at H
  exact_mod_cast H

private theorem embeddings_injective_on_sign :
    Function.Injective (fun f : RealEmbeddings => decide (0 < (f.1 fieldRoot).re)) := by
  intro f g H
  have hf := quartic_nonreal_interval (embedding_root_eq f)
  have hg := quartic_nonreal_interval (embedding_root_eq g)
  have hre : (f.1 fieldRoot).re = (g.1 fieldRoot).re := by
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact quartic_strictAnti.injOn hf hg ((embedding_root_eq f).trans (embedding_root_eq g).symm)
    · simp [show ¬ 0 < (f.1 fieldRoot).re by linarith, hg] at H
    · simp [hf, show ¬ 0 < (g.1 fieldRoot).re by linarith] at H
    · exact quartic_strictMono.injOn hf hg ((embedding_root_eq f).trans (embedding_root_eq g).symm)
  have he : f.1 fieldRoot = g.1 fieldRoot := Complex.ext hre
    ((embedding_root_im f).trans (embedding_root_im g).symm)
  exact Subtype.ext (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) he)

private theorem exists_real_root : ∃ t : ℝ, quarticValue t = 0 := by
  have hcont : Continuous quarticValue := by unfold quarticValue; fun_prop
  have hm : (0 : ℝ) ∈ Set.Icc (quarticValue 0) (quarticValue 1) := by
    norm_num [quarticValue]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn hm
  exact ⟨t,ht⟩

private theorem has_real_embedding : Nonempty RealEmbeddings := by
  obtain ⟨t,ht⟩ := exists_real_root
  let f : Model →+* ℝ := AdjoinRoot.lift (Rat.castHom ℝ) t (by
    rw [rationalPolynomial_eq,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_add,eval₂_X,eval₂_ofNat]
    exact ht)
  refine ⟨⟨Complex.ofRealHom.comp f, ?_⟩⟩
  rw [ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  simp [ComplexEmbedding.conjugate_coe_eq]

/-- The quartic field has precisely two real places and one complex pair. -/
theorem real_places_model : InfinitePlace.nrRealPlaces Model = 2 := by
  classical
  have hu : InfinitePlace.nrRealPlaces Model ≤ 2 := by
    rw [← InfinitePlace.card_real_embeddings]
    simpa using Fintype.card_le_of_injective _ embeddings_injective_on_sign
  have hp : 0 < InfinitePlace.nrRealPlaces Model := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_pos_iff.mpr has_real_embedding
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank Model
  rw [degree_model] at hc
  omega

/-- The manuscript's quartic order has two unit generators up to sign. -/
theorem twoGeneratorUnitGroup_model : TwoGeneratorUnitGroup :=
  twoGeneratorUnitGroup_of_ringOfIntegers_embedding integersEmbedding
    integersEmbedding_injective degree_model real_places_model

end HaiWalsh.IndexTwoQuartic
