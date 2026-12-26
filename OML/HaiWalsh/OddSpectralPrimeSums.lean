import OML.HaiWalsh.OddSpectralExactCost
import OML.HaiWalsh.OddSpectralAssembly
import OML.HaiWalsh.SpectralPrimeSupport

/-! Summing the Appendix G bounds over rational primes. -/

namespace HaiWalsh

open Real

/-- The Appendix G version of the normalized local pivot lower bound. -/
def OddSpectralPrimeLowerBound
    (a : SpectralIndexCoefficients) (y z k p : ℕ) (pivot : ℝ) : Prop :=
  (k : ℝ)*a.gain/4*spectralPrimeLog z p+spectralPrimeSavings a p-
      a.secondOrderMass*(spectralFirstCoefficientPrimeAllowance y p-spectralDifferentPrime p)
    ≤ pivot

theorem odd_spectral_global_lower_bound_of_all_primes
    {a : SpectralIndexCoefficients} {y z k : ℕ} (pivot : ℕ → ℝ)
    (hJF : a.frobeniusGain = a.mass 7*log 7+a.mass 11*log 11+a.mass 13*log 13)
    (hlocal : ∀ p : ℕ, p.Prime → OddSpectralPrimeLowerBound a y z k p (pivot p)) :
    (k : ℝ)*a.gain/4*log z+a.frobeniusGain+a.gainTwo+a.gainThree+a.gainFive-
      a.secondOrderMass*(spectralFirstCoefficientAllowance y-log 1125/4) ≤
      ∑ p ∈ spectralPrimeSupport y z, pivot p := by
  let b : SpectralIndexCoefficients := {a with gain := a.gain/2, discriminantGain := 0}
  let P := spectralPrimeSupport y z
  have H := spectralPrimeSupport_spec y z
  have hb : SpectralPrimeSupport y (z^k) P := by
    refine ⟨?_, H.discriminant, H.discriminantProduct, H.smallPrimes⟩
    rw [Nat.factorization_pow]
    exact Finsupp.support_smul.trans H.squareRoot
  have hb' (p : ℕ) (hp : p ∈ P) : SpectralPrimeLowerBound b y (z^k) p (pivot p) := by
    have H := hlocal p (prime_of_mem_spectralPrimeSupport hp)
    unfold OddSpectralPrimeLowerBound at H
    unfold SpectralPrimeLowerBound
    unfold spectralPrimeSavings spectralPrimeLog at H ⊢
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
    dsimp [b]
    linarith only [H]
  have H' := spectral_global_lower_bound_of_primes hb (a := b) (by change (0 : ℝ) ≤ 0; exact le_rfl)
    hJF pivot hb'
  dsimp [b] at H'
  rw [Nat.cast_pow, log_pow] at H'
  linarith only [H']

/-- The exact upper inequality for the Appendix G profile. -/
def OddSpectralExactUpperBound (y z : ℕ) (v u : ℝ) (pivot : ℕ → ℝ) : Prop :=
  let a := oddSpectralExactCoefficients oddSpectralExactCost
  (∑ p ∈ spectralPrimeSupport y z, pivot p)-oddSpectralScalarContactCost/2-
    (log 1125/4)*(a.totalMass+2*a.secondOrderMass)/4 ≤
    a.heightMass/60*log u+(∑ i ∈ spectralEmbeddings, a.mass i*(2/v)^((i : ℝ)/15))/2+
      (oddSpectralSameMarkCost+oddSpectralReflectionCost)/2

/-- The local-sum record of Appendix G from the explicit prime lower
bounds and the external exact-profile upper bound. -/
noncomputable def oddSpectralExactLocalSums {y z k : ℕ} {u v : ℝ} (hz : 0 < z)
    (pivot : ℕ → ℝ) (hupper : OddSpectralExactUpperBound y z v u pivot)
    (hlower : ∀ p : ℕ, p.Prime →
      OddSpectralPrimeLowerBound (oddSpectralExactCoefficients oddSpectralExactCost) y z k p (pivot p)) :
    OddSpectralLocalSums (oddSpectralExactCoefficients oddSpectralExactCost) y v z u k where
  pivotSum := ∑ p ∈ spectralPrimeSupport y z, pivot p
  scalarContact := oddSpectralScalarContactCost
  differentSum := log 1125/4
  archimedeanDiagonal := oddSpectralSameMarkCost
  archimedeanReflection := oddSpectralReflectionCost
  different_eq := rfl
  cost_eq := odd_spectral_exact_cost_identity
  upper := hupper
  lower := by
    have H := odd_spectral_global_lower_bound_of_all_primes pivot rfl hlower
    have hz' : (0 : ℝ) < z := by exact_mod_cast hz
    rw [log_rpow hz']
    change (oddSpectralExactCoefficients oddSpectralExactCost).gain/2*
          ((k : ℝ)/2*log z)+0/8*log (((y : ℝ)^2+1)/10)+
        (oddSpectralExactCoefficients oddSpectralExactCost).frobeniusGain+
        (oddSpectralExactCoefficients oddSpectralExactCost).gainTwo+
        (oddSpectralExactCoefficients oddSpectralExactCost).gainThree+
        (oddSpectralExactCoefficients oddSpectralExactCost).gainFive-
        (oddSpectralExactCoefficients oddSpectralExactCost).secondOrderMass*
          (spectralFirstCoefficientAllowance y-log 1125/4) ≤ _
    linarith only [H]


/-- The precise upper and local lower estimates needed throughout the
index range of Appendix G. -/
def HasOddSpectralExactPivotData : Prop :=
  ∀ {x y z s : ℤ} {m k : ℕ}, 1 < x → 1 ≤ y → 1 ≤ z → (s = -1 ∨ s = 1) →
    3 ≤ k → 17 ≤ m → x^2-1 = (y^2+1)*(z^k+s)^2 → z^k+s = V y m →
    let v := (↑(z^k+s) : ℝ)
    ∃ pivot : ℕ → ℝ,
      OddSpectralExactUpperBound y.toNat z.toNat v (spectralPellUnit x y v) pivot ∧
      ∀ p : ℕ, p.Prime →
        OddSpectralPrimeLowerBound (oddSpectralExactCoefficients oddSpectralExactCost)
          y.toNat z.toNat k p (pivot p)

theorem hasOddSpectralLocalSums_of_exactPivotData (h : HasOddSpectralExactPivotData) :
    HasOddSpectralLocalSums (oddSpectralExactCoefficients oddSpectralExactCost) := by
  intro x y z s m k hx hy hz hs hk hm hPell hv
  obtain ⟨pivot, hupper, hlower⟩ := h hx hy hz hs hk hm hPell hv
  have hzInt : (0 : ℤ) < (z.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    omega
  have hz' : 0 < z.toNat := by exact_mod_cast hzInt
  have H := oddSpectralExactLocalSums hz' pivot hupper hlower
  have hy' : (y.toNat : ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ y)
  have hz'' : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  rw [hy', hz''] at H
  exact ⟨H⟩

end HaiWalsh
