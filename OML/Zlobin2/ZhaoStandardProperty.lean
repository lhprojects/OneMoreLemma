import OML.Zlobin2.ZhaoStandardModel

namespace Zlobin2

open Polynomial
open scoped BigOperators ShuffleAlgebra

/-- The coefficient of the regularization operator on a monomial of degree n
is read from the identity on the exponential generating series. -/
noncomputable def zhaoRho {R : Type*} [CommRing R] (A : PowerSeries R)
    (p : Polynomial R) : Polynomial R :=
  p.sum fun n a => ∑ j ∈ Finset.range (n + 1),
    C (a * (n.descFactorial j : R) * PowerSeries.coeff j A) * X ^ (n - j)

@[simp] theorem zhaoRho_one {R : Type*} [CommRing R] (p : Polynomial R) : zhaoRho 1 p = p := by
  conv_rhs => rw [← Polynomial.sum_monomial_eq p]
  change p.sum (fun n a => ∑ j ∈ Finset.range (n + 1),
    C (a * (n.descFactorial j : R) * PowerSeries.coeff j 1) * X ^ (n - j)) =
      (p.sum fun n a => Polynomial.monomial n a)
  congr 1
  funext n a
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one, C_mul_X_pow_eq_monomial]
  · intro j _ hj
    simp [PowerSeries.coeff_one, hj]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- On the coefficients of the exponential in the polynomial parameter,
the operator acts by multiplication by the correction series. -/
theorem zhaoRho_expCoefficients {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : PowerSeries R) (n : ℕ) :
    zhaoRho A (C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) * X ^ n) =
      PowerSeries.coeff n (PowerSeries.map C A * PowerSeries.mk
        (fun k => C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * X ^ k)) := by
  rw [zhaoRho, C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by simp),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have hfact : ((n - j).factorial : ℚ) * n.descFactorial j = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj'
  have hq : (n.factorial : ℚ)⁻¹ * n.descFactorial j = ((n - j).factorial : ℚ)⁻¹ := by
    have hn : (n.factorial : ℚ) ≠ 0 := by positivity
    have hk : ((n - j).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    simpa [mul_comm] using hfact
  have hR : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.descFactorial j : R) =
      algebraMap ℚ R (((n - j).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq]
  rw [hR]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rw [← mul_assoc, ← map_mul, mul_comm (PowerSeries.coeff j A)]

/-- The correction series in the level-two regularized double shuffle relation. -/
noncomputable def zhaoRegularizationSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (χ : Word → R) : PowerSeries R :=
  PowerSeries.subst (PowerSeries.mk fun n =>
    if 2 ≤ n then algebraMap ℚ R (((-1 : ℚ) ^ n) / n) * χ (encode [(n - 1, false)]) else 0)
    (PowerSeries.exp R)

theorem weightElevenRegularizationSeries_eq_one :
    zhaoRegularizationSeries weightElevenCharacterWord = 1 := by
  change PowerSeries.subst weightElevenRegularizationExponent (PowerSeries.exp Dual) = 1
  rw [weightElevenRegularizationExponent_eq_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]
  simp

/-- Level-two standard character data. The two polynomial characters give the
regularized double shuffle relations from the same admissible character. The
normalized full shuffle character supplies the distribution coefficients. -/
structure ZhaoLevelTwoStandardCharacter (R : Type*) [CommRing R] [Algebra ℚ R] where
  value : ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] R
  shuffleSeries : WordSpace →ₐ[ℚ] R
  onAdmissible : ∀ x : ShuffleAlgebra.admissibleAlgebra, shuffleSeries x.val = value x
  onZero : shuffleSeries (basis [.zero]) = 0
  onPositive : shuffleSeries (basis [.sign false]) = 0
  shuffleReg : Word → Polynomial R
  stuffleReg : List Block → Polynomial R
  shuffleMultiplication : ∀ u v, ((shuffle u v).map shuffleReg).sum = shuffleReg u * shuffleReg v
  stuffleMultiplication : ∀ u v, ((stuffle u v).map stuffleReg).sum = stuffleReg u * stuffleReg v
  shuffleOnAdmissible : ∀ w, AdmissibleWord w → shuffleReg w = C (shuffleSeries (basis w))
  stuffleOnAdmissible : ∀ u, AdmissibleBlocks u → stuffleReg u = C (shuffleSeries (basis (encode u)))
  shuffleUnit : shuffleReg [] = 1
  stuffleUnit : stuffleReg [] = 1
  shuffleParameter : shuffleReg [.sign false] = X
  stuffleParameter : stuffleReg divergentBlock = X
  comparison : ∀ u, shuffleReg (encode u) = zhaoRho
    (zhaoRegularizationSeries (fun w => shuffleSeries (basis w))) (stuffleReg u)
  distribution : ∀ w, shuffleSeries (zhaoDistributionRelation w) = 0
  weightOne : ∀ q : ℚ, (q : ℝ) * outerCutoffValue [(0, true)] = 0 →
    algebraMap ℚ R q * shuffleSeries (basis [.sign true]) = 0

theorem ZhaoLevelTwoStandardCharacter.shuffleSeries_unique
    {R : Type*} [CommRing R] [Algebra ℚ R] (f g : ZhaoLevelTwoStandardCharacter R)
    (h : f.value = g.value) : f.shuffleSeries = g.shuffleSeries := by
  apply ShuffleAlgebra.boundaryAlgHom_ext
  · intro x
    rw [f.onAdmissible, g.onAdmissible, h]
  · rw [f.onPositive, g.onPositive]
  · rw [f.onZero, g.onZero]

/-- The polynomial shuffle extension in the standard relations is determined
on the full regularization domain by the admissible character. -/
theorem ZhaoLevelTwoStandardCharacter.shuffleReg_unique
    {R : Type*} [CommRing R] [Algebra ℚ R] (f g : ZhaoLevelTwoStandardCharacter R)
    (h : f.value = g.value) (w : Word) (hw : RegularizationWord w) :
    f.shuffleReg w = g.shuffleReg w := by
  let : IsAddTorsionFree (Polynomial R) := .of_module_rat _
  apply multiplicativeExtension_unique (.sign false) none (by simp) RegularizationWord
    (regularizationWord_tail _) regularizationWord_single_shuffle f.shuffleReg g.shuffleReg
    (fun u _ => f.shuffleMultiplication _ u) (fun u _ => g.shuffleMultiplication _ u)
    (f.shuffleParameter.trans g.shuffleParameter.symm) _ w hw
  intro u hu hb
  cases u with
  | nil => rw [f.shuffleUnit, g.shuffleUnit]
  | cons a u =>
    have hne : a ≠ Letter.sign false := by
      intro he
      simp [leadingCopies, he] at hb
    have ha : AdmissibleWord (a :: u) := ⟨hu.resolve_left (by simp), by simpa using hne⟩
    let x : ShuffleAlgebra.admissibleAlgebra :=
      ⟨basis (a :: u), Submodule.subset_span ⟨a :: u, Or.inr ha, rfl⟩⟩
    rw [f.shuffleOnAdmissible _ ha, g.shuffleOnAdmissible _ ha]
    change C (f.shuffleSeries x.val) = C (g.shuffleSeries x.val)
    rw [f.onAdmissible, g.onAdmissible, h]

/-- The polynomial stuffle extension is forced by its admissible values and
the parameter assigned to the divergent singleton. -/
theorem ZhaoLevelTwoStandardCharacter.stuffleReg_unique
    {R : Type*} [CommRing R] [Algebra ℚ R] (f g : ZhaoLevelTwoStandardCharacter R)
    (h : f.value = g.value) (u : List Block) : f.stuffleReg u = g.stuffleReg u := by
  let : IsAddTorsionFree (Polynomial R) := .of_module_rat _
  apply multiplicativeExtension_unique (0, false) (some mergeBlock) merge_ne_distinguished
    (fun _ => True) (by simp) (by simp) f.stuffleReg g.stuffleReg
    (fun u _ => f.stuffleMultiplication _ u) (fun u _ => g.stuffleMultiplication _ u)
    (f.stuffleParameter.trans g.stuffleParameter.symm) _ u trivial
  intro u _ hb
  cases u with
  | nil => rw [f.stuffleUnit, g.stuffleUnit]
  | cons a u =>
    have ha : AdmissibleBlocks (a :: u) := by
      intro he
      simp [leadingCopies, he] at hb
    let x : ShuffleAlgebra.admissibleAlgebra :=
      ⟨basis (encode (a :: u)), Submodule.subset_span
        ⟨encode (a :: u), Or.inr ((admissible_encode_iff _).mpr ha), rfl⟩⟩
    rw [f.stuffleOnAdmissible _ ha, g.stuffleOnAdmissible _ ha]
    change C (f.shuffleSeries x.val) = C (g.shuffleSeries x.val)
    rw [f.onAdmissible, g.onAdmissible, h]

/-- Expanding by shuffle after multiplying a regularized relation by a lower value
gives the same identity as multiplying the regularized stuffle side. -/
theorem ZhaoLevelTwoStandardCharacter.liftedComparison
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : ZhaoLevelTwoStandardCharacter R)
    (u v : List Block) :
    ((shuffle (encode u) (encode v)).map f.shuffleReg).sum =
      zhaoRho (zhaoRegularizationSeries (fun w => f.shuffleSeries (basis w))) (f.stuffleReg u) *
        f.shuffleReg (encode v) := by
  rw [f.shuffleMultiplication, f.comparison u]

/-- Finite double shuffle is preserved after multiplication by a third stuffle value. -/
theorem ZhaoLevelTwoStandardCharacter.liftedFiniteComparison
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : ZhaoLevelTwoStandardCharacter R)
    (u v w : List Block) (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) :
    ((stuffle u v).map f.stuffleReg).sum * f.stuffleReg w =
      ((shuffle (encode u) (encode v)).map f.shuffleReg).sum * f.stuffleReg w := by
  rw [f.stuffleMultiplication, f.shuffleMultiplication, f.stuffleOnAdmissible _ hu,
    f.stuffleOnAdmissible _ hv, f.shuffleOnAdmissible _ ((admissible_encode_iff _).mpr hu),
    f.shuffleOnAdmissible _ ((admissible_encode_iff _).mpr hv)]

theorem ZhaoLevelTwoStandardCharacter.liftedDistribution
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : ZhaoLevelTwoStandardCharacter R)
    (w : BinaryWord) (p : WordSpace) :
    f.shuffleSeries (zhaoDistributionRelation w * p) = 0 := by
  rw [map_mul, f.distribution, zero_mul]

/-- The character used in the paper satisfies the two regularized product laws
and distribution, once the finite arithmetic checks have been discharged. -/
noncomputable def weightElevenStandardCharacterOfVanishing
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing) :
    ZhaoLevelTwoStandardCharacter Dual where
  value := (weightElevenShuffleHom hs).comp ShuffleAlgebra.admissibleAlgebra.val
  shuffleSeries := weightElevenShuffleHom hs
  onAdmissible := fun _ => rfl
  onZero := by
    change weightElevenCharacterWord [.zero] = 0
    rw [weightElevenCharacterWord_nonempty _ (by simp)]
    simp [weightElevenCoefficient]
  onPositive := weightElevenCharacterWord_depth_one 0 false
  shuffleReg := weightElevenRegularizedWord
  stuffleReg := weightElevenRegularizedWord ∘ encode
  shuffleMultiplication := weightElevenRegularizedWord_shuffle hs
  stuffleMultiplication := weightElevenRegularizedWord_stuffle ht
  shuffleOnAdmissible := weightElevenRegularizedWord_admissible
  stuffleOnAdmissible := fun u hu =>
    weightElevenRegularizedWord_admissible _ ((admissible_encode_iff u).mpr hu)
  shuffleUnit := by simp [weightElevenRegularizedWord]
  stuffleUnit := by simp [weightElevenRegularizedWord, encodeFrom]
  shuffleParameter := weightElevenRegularizedWord_parameter
  stuffleParameter := weightElevenRegularizedWord_parameter
  comparison := by
    intro u
    change weightElevenRegularizedWord (encode u) =
      zhaoRho (zhaoRegularizationSeries weightElevenCharacterWord)
        (weightElevenRegularizedWord (encode u))
    rw [weightElevenRegularizationSeries_eq_one, zhaoRho_one]
  distribution := weightElevenCharacter_kills_distribution hs
  weightOne := fun q h => by simp [(negativeLetter_weightOne_relation q).mp h]

/-- A target algebra together with an admissible evaluation satisfying the
level-two standard relations. -/
structure ZhaoLevelTwoTarget where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra ℚ R]
  character : ZhaoLevelTwoStandardCharacter R

attribute [instance] ZhaoLevelTwoTarget.ring ZhaoLevelTwoTarget.algebra

def ZhaoLevelTwoTarget.ofCharacter {R : Type} [CommRing R] [Algebra ℚ R]
    (character : ZhaoLevelTwoStandardCharacter R) : ZhaoLevelTwoTarget :=
  { R := R, character := character }

/-- Relations in the admissible algebra that vanish in every standard model. -/
noncomputable def zhaoStandardModelIdeal : Ideal ShuffleAlgebra.admissibleAlgebra :=
  sInf (Set.range fun M : ZhaoLevelTwoTarget => RingHom.ker M.character.value.toRingHom)

abbrev ZhaoStandardModelQuotient := ShuffleAlgebra.admissibleAlgebra ⧸ zhaoStandardModelIdeal

noncomputable def zhaoStandardModelClass :
    ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] ZhaoStandardModelQuotient :=
  Ideal.Quotient.mkₐ ℚ zhaoStandardModelIdeal

/-- Every level-two standard character factors through the quotient by the
relations that hold in all such models. -/
noncomputable def ZhaoLevelTwoTarget.lift (M : ZhaoLevelTwoTarget) :
    ZhaoStandardModelQuotient →ₐ[ℚ] M.R :=
  Ideal.Quotient.liftₐ zhaoStandardModelIdeal M.character.value fun _ hx =>
    (sInf_le (Set.mem_range_self M) : zhaoStandardModelIdeal ≤
      RingHom.ker M.character.value.toRingHom) hx

@[simp] theorem ZhaoLevelTwoTarget.lift_class (M : ZhaoLevelTwoTarget)
    (x : ShuffleAlgebra.admissibleAlgebra) : M.lift (zhaoStandardModelClass x) = M.character.value x :=
  rfl

theorem ZhaoLevelTwoTarget.lift_unique (M : ZhaoLevelTwoTarget)
    (f : ZhaoStandardModelQuotient →ₐ[ℚ] M.R)
    (hf : f.comp zhaoStandardModelClass = M.character.value) : f = M.lift := by
  apply AlgHom.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (AlgHom.congr_fun hf x).trans (M.lift_class x).symm

/-- A standard model with Zhao's universal factorization property has exactly the
kernel given by the intersection of standard-model kernels. -/
theorem ZhaoLevelTwoTarget.ker_eq_standardModelIdeal (M : ZhaoLevelTwoTarget)
    (hUniversal : ∀ N : ZhaoLevelTwoTarget, ∃ lift : M.R →ₐ[ℚ] N.R,
      lift.comp M.character.value = N.character.value) :
    RingHom.ker M.character.value.toRingHom = zhaoStandardModelIdeal := by
  apply le_antisymm
  · apply le_sInf
    rintro I ⟨N, rfl⟩ x hx
    obtain ⟨lift, hlift⟩ := hUniversal N
    have he := AlgHom.congr_fun hlift x
    change lift (M.character.value x) = N.character.value x at he
    change M.character.value x = 0 at hx
    change N.character.value x = 0
    rw [← he, hx, map_zero]
  · exact sInf_le (Set.mem_range_self M)

/-- A standard target generated by the admissible values and satisfying the
universal factorization is isomorphic to the quotient by all standard-model kernels. -/
noncomputable def ZhaoLevelTwoTarget.standardModelQuotientEquiv (M : ZhaoLevelTwoTarget)
    (hUniversal : ∀ N : ZhaoLevelTwoTarget, ∃ lift : M.R →ₐ[ℚ] N.R,
      lift.comp M.character.value = N.character.value)
    (hSurj : Function.Surjective M.character.value) :
    ZhaoStandardModelQuotient ≃ₐ[ℚ] M.R :=
  (Ideal.quotientEquivAlgOfEq ℚ (M.ker_eq_standardModelIdeal hUniversal).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hSurj)

@[simp] theorem ZhaoLevelTwoTarget.standardModelQuotientEquiv_class (M : ZhaoLevelTwoTarget)
    (hUniversal : ∀ N : ZhaoLevelTwoTarget, ∃ lift : M.R →ₐ[ℚ] N.R,
      lift.comp M.character.value = N.character.value)
    (hSurj : Function.Surjective M.character.value) (x : ShuffleAlgebra.admissibleAlgebra) :
    M.standardModelQuotientEquiv hUniversal hSurj (zhaoStandardModelClass x) = M.character.value x := by
  change (Ideal.quotientKerAlgEquivOfSurjective hSurj)
    ((Ideal.quotientEquivAlgOfEq ℚ (M.ker_eq_standardModelIdeal hUniversal).symm)
      (Ideal.Quotient.mk zhaoStandardModelIdeal x)) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := M.character.value) hSurj x

noncomputable def weightElevenStandardCharacterOfChecks
    (hs : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (ht : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) : ZhaoLevelTwoStandardCharacter Dual :=
  weightElevenStandardCharacterOfVanishing
    (weightEleven_shuffle_of_short_checks hs) (weightEleven_stuffle_of_short_checks ht)

end Zlobin2
