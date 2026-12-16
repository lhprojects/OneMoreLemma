import OML.Zlobin2.NumericalShuffleAsymptotic
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Zlobin2

open Filter Polynomial
open scoped StuffleAlgebra Topology

private noncomputable def cutoffLinear (N : ℕ) : StuffleAlgebra.Space →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (outerCutoff N)

private theorem cutoffLinear_word (N : ℕ) (u : List Block) :
    cutoffLinear N (StuffleAlgebra.word u) = outerCutoff N u := by
  simp [cutoffLinear, StuffleAlgebra.word]

private theorem cutoffLinear_mul (N : ℕ) (p q : StuffleAlgebra.Space) :
    cutoffLinear N (StuffleAlgebra.product p q) = cutoffLinear N p * cutoffLinear N q := by
  have hs (u : List Block) (r : ℚ) : Finsupp.single u r = r • StuffleAlgebra.word u := by
    simp [Finsupp.smul_single, StuffleAlgebra.word]
  induction p using Finsupp.induction_linear generalizing q with
  | zero => simp
  | add p p' hp hp' => simp [hp, hp', add_mul]
  | single u c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [hq, hq', mul_add]
    | single v d =>
      simp only [hs, map_smul, LinearMap.smul_apply, StuffleAlgebra.product_word,
        StuffleAlgebra.wordList, map_list_sum, List.map_map, Function.comp_def,
        cutoffLinear_word, outerCutoff_stuffle, smul_mul_assoc, mul_smul_comm]

/-- Every finite strict cutoff is a character of the signed stuffle algebra. -/
noncomputable def cutoffStuffleEvaluation (N : ℕ) : StuffleAlgebra.Space →ₐ[ℚ] ℝ :=
  AlgHom.ofLinearMap (cutoffLinear N)
    (by change cutoffLinear N (StuffleAlgebra.word []) = 1; rw [cutoffLinear_word, outerCutoff_nil])
    (cutoffLinear_mul N)

@[simp] theorem cutoffStuffleEvaluation_word (N : ℕ) (u : List Block) :
    cutoffStuffleEvaluation N (StuffleAlgebra.word u) = outerCutoff N u := cutoffLinear_word N u

private theorem harmonic_nonneg_real (N : ℕ) : 0 ≤ (harmonic N : ℝ) := by
  rw [harmonic_real_eq]
  positivity

private theorem tendsto_harmonic_pow_mul_decay (n : ℕ) :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) ^ n * (N : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_rpow_atTop (n : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero).comp hcast
  have hlim : Tendsto (fun N : ℕ => (2 : ℝ) ^ n * (Real.log N ^ n * (N : ℝ) ^ (-(1 / 2) : ℝ)))
      atTop (𝓝 0) := by
    have h := hlog.const_mul ((2 : ℝ) ^ n)
    rw [mul_zero] at h
    apply h.congr
    intro N
    simp [Real.rpow_natCast, Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]
  apply squeeze_zero' (Eventually.of_forall fun N => mul_nonneg
    (pow_nonneg (harmonic_nonneg_real N) _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) _ hlim
  filter_upwards [(Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with N hN
  change 1 ≤ Real.log N at hN
  rw [← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  apply pow_le_pow_left₀ (harmonic_nonneg_real N)
  exact (harmonic_le_one_add_log N).trans (by linarith)

private theorem tendsto_word_cutoff_error (u : List Block)
    (hu : u = [] ∨ AdmissibleBlocks u) (n : ℕ) :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) ^ n * (outerCutoff N u - outerCutoffValue u))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, htail⟩ := outerCutoff_tail u hu
  have hlim := (tendsto_harmonic_pow_mul_decay n).const_mul C
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [htail] with N hN
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (harmonic_nonneg_real N) _), mul_left_comm, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left hN (pow_nonneg (harmonic_nonneg_real N) _)

private theorem admissible_cutoff_error (p : StuffleAlgebra.Space) (hp : p ∈ StuffleAlgebra.admissible)
    (n : ℕ) :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) ^ n *
      (cutoffStuffleEvaluation N p - outerWordEvaluation (StuffleAlgebra.encodeLinear p))) atTop (𝓝 0) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    simpa only [cutoffStuffleEvaluation_word, StuffleAlgebra.encodeLinear_word, outerWordEvaluation_encode]
      using tendsto_word_cutoff_error u hu n
  | zero => simp
  | add p q hp hq hp' hq' =>
    simpa only [map_add, add_sub_add_comm, mul_add, add_zero] using hp'.add hq'
  | smul r p hp hp' =>
    simpa only [map_smul, Rat.smul_def, ← mul_sub, mul_left_comm, mul_zero] using hp'.const_mul (r : ℝ)

/-- Evaluation of the numerical stuffle polynomial at the harmonic number
approximates the finite strict cutoff, including divergent block lists. -/
theorem numericalStufflePolynomial_asymptotic (x : StuffleAlgebra.Space) :
    Tendsto (fun N : ℕ => cutoffStuffleEvaluation N x -
      (numericalStufflePolynomial x).eval (harmonic N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨p, rfl⟩ := StuffleAlgebra.polynomialEquiv.surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, eval_add, add_sub_add_comm, add_zero] using hp.add hq
  | monomial n a =>
    apply (admissible_cutoff_error a.val a.property n).congr
    intro N
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, StuffleAlgebra.polynomialEquiv_C,
      StuffleAlgebra.polynomialEquiv_X, cutoffStuffleEvaluation_word, outerCutoff_harmonic,
      numericalStufflePolynomial_admissible, numericalStufflePolynomial_positive,
      eval_mul, eval_pow, eval_C, eval_X]
    change (harmonic N : ℝ) ^ n *
      (cutoffStuffleEvaluation N a.val - outerWordEvaluation (StuffleAlgebra.encodeLinear a.val)) =
      cutoffStuffleEvaluation N a.val * (harmonic N : ℝ) ^ n -
        outerWordEvaluation (StuffleAlgebra.encodeLinear a.val) * (harmonic N : ℝ) ^ n
    ring

private theorem summable_cutoffStuffle_mul_geom (x : StuffleAlgebra.Space)
    {t : ℝ} (ht : ‖t‖ < 1) :
    Summable (fun n => cutoffStuffleEvaluation n x * t ^ n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add, add_mul] using hx.add hy
  | single u c =>
    have hs : Finsupp.single u c = c • StuffleAlgebra.word u := by
      simp [Finsupp.smul_single, StuffleAlgebra.word]
    simpa only [hs, map_smul, cutoffStuffleEvaluation_word, Rat.smul_def, mul_assoc]
      using (summable_cutoff_mul_geom u t ht).mul_left (c : ℝ)

private theorem encoded_interior_eq_abel (x : StuffleAlgebra.Space)
    {t : ℝ} (ht : ‖t‖ < 1) :
    interiorWordEvaluation t (StuffleAlgebra.encodeLinear x) =
      (1 - t) * ∑' n, cutoffStuffleEvaluation n x * t ^ n := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy,
      (summable_cutoffStuffle_mul_geom x ht).tsum_add (summable_cutoffStuffle_mul_geom y ht), mul_add]
  | single u c =>
    have hs : Finsupp.single u c = c • StuffleAlgebra.word u := by
      simp [Finsupp.smul_single, StuffleAlgebra.word]
    simp only [hs, map_smul, StuffleAlgebra.encodeLinear_word, interiorWordEvaluation_basis,
      wordPowerSeries_encode, outerPowerSeries_eq_abel _ _ ht, cutoffStuffleEvaluation_word,
      Rat.smul_def, mul_assoc, tsum_mul_left]
    rw [mul_left_comm (c : ℝ)]
    congr 2
    apply tsum_congr
    intro n
    ring

private theorem encodeLinear_regularization (x : StuffleAlgebra.Space) :
    StuffleAlgebra.encodeLinear x ∈ ShuffleAlgebra.regularizationSpace := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simpa only [map_add] using ShuffleAlgebra.regularizationSpace.add_mem hx hy
  | single u c =>
    have hs : Finsupp.single u c = c • StuffleAlgebra.word u := by
      simp [Finsupp.smul_single, StuffleAlgebra.word]
    rw [hs, map_smul, StuffleAlgebra.encodeLinear_word]
    apply ShuffleAlgebra.regularizationSpace.smul_mem
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    cases u with
    | nil => exact Or.inl rfl
    | cons a u => exact Or.inr (encodeFrom_ends false _ (by simp))

private theorem eval_real_smul (c t : ℝ) (p : ℝ[X]) : (c • p).eval t = c * p.eval t := by
  rw [← C_mul', eval_mul, eval_C]

/-- Every real linear relation between the numerical stuffle polynomials
persists for the corresponding numerical shuffle polynomials. -/
theorem numericalShufflePolynomial_relation_of_stuffle {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (x : ι → StuffleAlgebra.Space)
    (h : (∑ i ∈ s, c i • numericalStufflePolynomial (x i)) = 0) :
    (∑ i ∈ s, c i • numericalShufflePolynomial (StuffleAlgebra.encodeLinear (x i))) = 0 := by
  let S N := ∑ i ∈ s, c i * cutoffStuffleEvaluation N (x i)
  let I t := ∑ i ∈ s, c i * interiorWordEvaluation t (StuffleAlgebra.encodeLinear (x i))
  let P := ∑ i ∈ s, c i • numericalShufflePolynomial (StuffleAlgebra.encodeLinear (x i))
  change P = 0
  have hcut : Tendsto S atTop (𝓝 0) := by
    have hl := tendsto_finsetSum s (fun i _ =>
      (numericalStufflePolynomial_asymptotic (x i)).const_mul (c i))
    simp only [mul_zero, Finset.sum_const_zero] at hl
    apply hl.congr
    intro N
    have he := congrArg (eval (harmonic N : ℝ)) h
    simp only [eval_finsetSum, eval_real_smul, eval_zero] at he
    simp only [mul_sub, Finset.sum_sub_distrib, he, sub_zero, S]
  have hI : Tendsto I (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply (tendsto_abel_mean S 0 hcut).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hs (i : ι) : Summable (fun n => c i * (cutoffStuffleEvaluation n (x i) * t ^ n)) :=
      (summable_cutoffStuffle_mul_geom (x i) ht').mul_left (c i)
    unfold I S
    simp_rw [encoded_interior_eq_abel _ ht', mul_left_comm (c _) (1 - t)]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i _ => hs i)]
    apply tsum_congr
    intro N
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hp : Tendsto (fun t => I t - P.eval (harmonicParameter t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hl := tendsto_finsetSum s (fun i _ =>
      (numericalShufflePolynomial_asymptotic
        ⟨StuffleAlgebra.encodeLinear (x i), encodeLinear_regularization (x i)⟩).const_mul (c i))
    simpa only [mul_zero, Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib, I, P,
      eval_finsetSum, eval_real_smul, Function.comp_apply] using hl
  apply polynomial_eq_of_harmonicParameter_error
  simpa only [eval_zero, sub_zero, sub_sub_cancel, I, zero_sub, neg_zero]
    using hI.sub hp

noncomputable def normalizedStuffleWord (u : List Block) : ℝ :=
  (numericalStufflePolynomial (StuffleAlgebra.word u)).eval 0

theorem numericalStufflePolynomial_eq_deletion (u : List Block) :
    numericalStufflePolynomial (StuffleAlgebra.word u) =
      polynomialExtension (0, false) normalizedStuffleWord u := by
  let b : Block := (0, false)
  let χ := normalizedStuffleWord
  let F v := numericalStufflePolynomial (StuffleAlgebra.word v)
  let G := polynomialExtension b χ
  let : IsAddTorsionFree ℝ := .of_module_rat _
  let : IsAddTorsionFree ℝ[X] := .of_module_rat _
  have hunit : χ [] = 1 := by
    change (numericalStufflePolynomial 1).eval 0 = 1
    simp
  have hparameter : F [b] = X := numericalStufflePolynomial_positive
  have hm (f : Block → Block → Block) (hf : f ∈ some mergeBlock) (a c : Block) :
      f a c ≠ b := by
    have he : mergeBlock = f := by simpa using hf
    subst f
    intro he
    have hn := congrArg Prod.fst he
    change a.1 + c.1 + 1 = 0 at hn
    omega
  have hF (v w : List Block) : ((stuffle v w).map F).sum = F v * F w := by
    have h := numericalStufflePolynomial.map_mul (StuffleAlgebra.word v) (StuffleAlgebra.word w)
    change numericalStufflePolynomial (StuffleAlgebra.product (StuffleAlgebra.word v) (StuffleAlgebra.word w)) =
      F v * F w at h
    simpa only [StuffleAlgebra.product_word, StuffleAlgebra.wordList, map_list_sum, List.map_map,
      Function.comp_def, F] using h
  have hχ (v w : List Block) : ((stuffle v w).map χ).sum = χ v * χ w := by
    change ((stuffle v w).map (fun z => (F z).eval 0)).sum = (F v).eval 0 * (F w).eval 0
    have h := congrArg (evalRingHom (0 : ℝ)) (hF v w)
    simpa only [map_list_sum, List.map_map, map_mul, Function.comp_def, coe_evalRingHom,
      F, χ, normalizedStuffleWord] using h
  have hG := polynomialExtension_product b χ (some mergeBlock) hm hunit hχ
  change F u = G u
  apply multiplicativeExtension_unique b (some mergeBlock) hm (fun _ => True) (by simp) (by simp) F G
    (fun v _ => hF [b] v) (fun v _ => hG [b] v) _ _ u trivial
  · rw [hparameter]
    exact (polynomialExtension_parameter b χ hunit (by
      change (F [b]).eval 0 = 0
      rw [hparameter, eval_X])).symm
  · intro v _ hv
    cases v with
    | nil =>
      change numericalStufflePolynomial 1 = G []
      simp [G, hunit]
    | cons a v =>
      have ha : a ≠ b := by
        intro he
        simp [leadingCopies, he] at hv
      let x : StuffleAlgebra.admissibleAlgebra :=
        ⟨StuffleAlgebra.word (a :: v), StuffleAlgebra.word_mem_admissible _ (.inr ha)⟩
      rw [show G (a :: v) = C (χ (a :: v)) from polynomialExtension_of_head_ne b a χ v ha]
      change numericalStufflePolynomial x.val = C ((numericalStufflePolynomial x.val).eval 0)
      simp

/-- The numerical stuffle polynomial of a pure run of divergent singletons. -/
noncomputable def numericalStufflePure (n : ℕ) : ℝ[X] :=
  numericalStufflePolynomial (StuffleAlgebra.word (List.replicate n (0, false)))

theorem numericalStufflePure_leading (n : ℕ) :
    (numericalStufflePure n).coeff n = factorialScale ℝ n := by
  rw [numericalStufflePure, numericalStufflePolynomial_eq_deletion, polynomialExtension_coeff]
  have hd : deletedValue (0, false) normalizedStuffleWord n (List.replicate n (0, false)) = 1 := by
    induction n with
    | zero =>
      change (numericalStufflePolynomial 1).eval 0 = 1
      simp
    | succ n ih => simpa [List.replicate_succ, deletedValue] using ih
  rw [hd, mul_one]

theorem numericalStufflePure_degree (n : ℕ) : (numericalStufflePure n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [numericalStufflePure, numericalStufflePolynomial_eq_deletion, polynomialExtension_coeff,
    deletedValue_eq_zero _ _ _ _ (by simpa using hj), mul_zero]

private theorem numericalStufflePure_spanning :
    Function.Surjective (Finsupp.linearCombination ℝ numericalStufflePure) := by
  let S := Submodule.span ℝ (Set.range numericalStufflePure)
  have hm : ∀ n : ℕ, (monomial n 1 : ℝ[X]) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let a := factorialScale ℝ n
      let d := numericalStufflePure n - monomial n a
      have ha : a ≠ 0 := by
        unfold a factorialScale
        exact (map_ne_zero (algebraMap ℚ ℝ)).mpr (inv_ne_zero (by positivity))
      have hcoeff (j : ℕ) (hj : n ≤ j) : d.coeff j = 0 := by
        change (numericalStufflePure n - monomial n a).coeff j = 0
        rcases hj.eq_or_lt with rfl | hj'
        · rw [coeff_sub, numericalStufflePure_leading, coeff_monomial, ite_eq_left rfl, sub_self]
        · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt ((numericalStufflePure_degree _).trans_lt hj'),
            coeff_monomial, ite_eq_right (ne_of_lt hj'), sub_self]
      have hd : d ∈ S := by
        rw [← sum_monomial_eq d]
        apply Submodule.sum_mem
        intro j hj
        have hlt : j < n := by
          by_contra hn
          exact (mem_support_iff.mp hj) (hcoeff j (Nat.le_of_not_gt hn))
        have he := S.smul_mem (d.coeff j) (ih j hlt)
        simpa [Polynomial.smul_monomial] using he
      have hp : numericalStufflePure n ∈ S := Submodule.subset_span (Set.mem_range_self _)
      have hd' := S.sub_mem hp hd
      change numericalStufflePure n - (numericalStufflePure n - monomial n a) ∈ S at hd'
      rw [sub_sub_cancel] at hd'
      simpa [Polynomial.smul_monomial, inv_mul_cancel₀ ha] using S.smul_mem a⁻¹ hd'
  apply LinearMap.range_eq_top.mp
  rw [Finsupp.range_linearCombination]
  apply eq_top_iff.mpr
  intro p hp
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact S.add_mem hp hq
  | monomial n c => simpa [Polynomial.smul_monomial] using S.smul_mem c (hm n)

/-- It suffices to compare the two polynomial regularizations on pure divergent
runs. Any proposed real-linear comparison operator is then forced on all
signed block lists. -/
theorem numericalComparison_of_pure (L : ℝ[X] →ₗ[ℝ] ℝ[X])
    (h : ∀ n : ℕ, numericalShufflePolynomial (basis (List.replicate n positiveLetter)) =
      L (numericalStufflePure n)) (x : StuffleAlgebra.Space) :
    numericalShufflePolynomial (StuffleAlgebra.encodeLinear x) = L (numericalStufflePolynomial x) := by
  classical
  obtain ⟨r, hr⟩ := numericalStufflePure_spanning (numericalStufflePolynomial x)
  let someEmb : ℕ ↪ Option ℕ := ⟨some, Option.some_injective _⟩
  let s := insert none (r.support.map someEmb)
  let c (i : Option ℕ) := i.elim (-1) r
  let v (i : Option ℕ) := i.elim x (fun n => StuffleAlgebra.word (List.replicate n (0, false)))
  have hn : none ∉ r.support.map someEmb := by simp [someEmb]
  have hz : (∑ i ∈ s, c i • numericalStufflePolynomial (v i)) = 0 := by
    dsimp only [s]
    rw [Finset.sum_insert hn, Finset.sum_map]
    change (-1 : ℝ) • numericalStufflePolynomial x +
      (∑ j ∈ r.support, r j • numericalStufflePure j) = 0
    rw [← show _ = ∑ j ∈ r.support, r j • numericalStufflePure j from
      Finsupp.linearCombination_apply _ _, hr, neg_one_smul, neg_add_cancel]
  have he := numericalShufflePolynomial_relation_of_stuffle s c v hz
  dsimp only [s] at he
  rw [Finset.sum_insert hn, Finset.sum_map] at he
  change (-1 : ℝ) • numericalShufflePolynomial (StuffleAlgebra.encodeLinear x) +
    (∑ j ∈ r.support, r j • numericalShufflePolynomial
      (StuffleAlgebra.encodeLinear (StuffleAlgebra.word (List.replicate j (0, false))))) = 0 at he
  have hencode (j : ℕ) : encode (List.replicate j (0, false)) = List.replicate j positiveLetter := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (positiveLetter :: ·) ih
  simp_rw [StuffleAlgebra.encodeLinear_word, hencode, h, ← map_smul, ← map_sum] at he
  change (-1 : ℝ) • numericalShufflePolynomial (StuffleAlgebra.encodeLinear x) +
    L (Finsupp.linearCombination ℝ numericalStufflePure r) = 0 at he
  rw [hr, neg_one_smul, neg_add_eq_sub, sub_eq_zero] at he
  exact he.symm

noncomputable def zhaoRhoLinear (A : PowerSeries ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun n => LinearMap.id.smulRight
    (∑ j ∈ Finset.range (n + 1), C ((n.descFactorial j : ℝ) * PowerSeries.coeff j A) * X ^ (n - j))

theorem zhaoRhoLinear_apply (A : PowerSeries ℝ) (P : ℝ[X]) :
    zhaoRhoLinear A P = zhaoRho A P := by
  unfold zhaoRhoLinear zhaoRho
  rw [Polynomial.lsum_apply]
  congr 1
  funext n a
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finset.smul_sum, ← C_mul']
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, ← C_mul, mul_assoc a]

/-- The analytical comparison for all signed lists follows from the comparison
on the pure divergent runs. -/
theorem numericalZhaoComparison_of_pure
    (h : ∀ n : ℕ, numericalShufflePolynomial (basis (List.replicate n positiveLetter)) =
      zhaoRho (zhaoRegularizationSeries (fun w => numericalNormalizedShuffle (basis w)))
        (numericalStufflePure n)) : NumericalZhaoComparison := by
  intro u
  let A := zhaoRegularizationSeries (fun w => numericalNormalizedShuffle (basis w))
  have he := numericalComparison_of_pure (zhaoRhoLinear A)
    (fun n => (h n).trans (zhaoRhoLinear_apply A _).symm) (StuffleAlgebra.word u)
  simpa only [StuffleAlgebra.encodeLinear_word, zhaoRhoLinear_apply, A] using he

end Zlobin2
