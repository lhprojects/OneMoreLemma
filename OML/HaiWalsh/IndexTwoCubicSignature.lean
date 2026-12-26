import OML.HaiWalsh.IndexTwoCubicDirichlet

/-! The degree and unique real place determined by the cubic integral order. -/

namespace HaiWalsh.IndexTwoCubic

open NumberField
open scoped NumberField

/-- A number field with the manuscript's cubic integral order has degree three. -/
theorem degree_of_ringOfIntegers_model {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) : Module.finrank ℚ K = 3 := by
  rw [← RingOfIntegers.rank]
  have H := (AdjoinRoot.powerBasis' definingPolynomial_monic).finrank
  exact e.toIntAlgEquiv.toLinearEquiv.finrank_eq.symm.trans (H.trans definingPolynomial_natDegree)

private theorem cubic_strictMono : StrictMono (fun x : ℝ => x^3+2*x+1) := by
  intro a b hab
  have hn : 0 ≤ a^2+a*b+b^2 := by nlinarith only [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  have H : 0 < (b-a)*(a^2+a*b+b^2+2) := mul_pos (sub_pos.mpr hab) (by linarith)
  nlinarith only [H]

private theorem real_embedding_unique {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K)
    (f g : {f : K →+* ℂ // ComplexEmbedding.IsReal f}) : f = g := by
  let i : Order →+* K := (algebraMap (𝓞 K) K).comp (e : Order →+* 𝓞 K)
  have him (F : {f : K →+* ℂ // ComplexEmbedding.IsReal f}) :
      (F.1 (i theta)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq,
      ComplexEmbedding.isReal_iff.mp F.2]
  have hroot (F : {f : K →+* ℂ // ComplexEmbedding.IsReal f}) :
      (F.1 (i theta)).re^3+2*(F.1 (i theta)).re+1 = 0 := by
    let ψ := F.1.comp i
    have H := congrArg ψ theta_relation
    simp only [map_add,map_mul,map_pow,map_ofNat,map_one,map_zero] at H
    change (F.1 (i theta))^3+2*(F.1 (i theta))+1 = 0 at H
    have hcoe : ((F.1 (i theta)).re : ℂ) = F.1 (i theta) :=
      Complex.ext (by simp) (by simpa using (him F).symm)
    rw [← hcoe] at H
    exact_mod_cast H
  have hre : (f.1 (i theta)).re = (g.1 (i theta)).re :=
    cubic_strictMono.injective ((hroot f).trans (hroot g).symm)
  have hθ : f.1 (i theta) = g.1 (i theta) := Complex.ext hre ((him f).trans (him g).symm)
  have hψ : f.1.comp i = g.1.comp i :=
    AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) hθ
  apply Subtype.ext
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact RingHom.congr_fun hψ y

/-- The cubic integral model supplies the real-place count required by
Dirichlet's theorem and the Minkowski bound. -/
theorem real_places_of_ringOfIntegers_model {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) : InfinitePlace.nrRealPlaces K = 1 := by
  classical
  have hh : InfinitePlace.nrRealPlaces K ≤ 1 := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_le_one_iff.mpr (real_embedding_unique e)
  have hp := InfinitePlace.nrRealPlaces_pos_of_odd_finrank (K := K) (by
    rw [degree_of_ringOfIntegers_model e]
    decide)
  omega

end HaiWalsh.IndexTwoCubic
