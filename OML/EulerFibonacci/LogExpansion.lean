import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic endpoint expansions and uniqueness of the confluence solution -/

namespace EulerFibonacci

open Filter Set Polynomial Topology

/-- An expansion with remainder tending to zero, in a specified logarithmic
coordinate. Use `Real.log` at zero and `fun z => Real.log (1 - z)` at one. -/
def HasLogExpansion (l : Filter ℝ) (coordinate f : ℝ → ℝ) (p : ℝ[X]) : Prop :=
  Tendsto (fun z => f z - p.eval (coordinate z)) l (𝓝 0)

namespace HasLogExpansion

variable {l : Filter ℝ} {coordinate f g : ℝ → ℝ} {p q : ℝ[X]}

theorem const (a : ℝ) : HasLogExpansion l coordinate (fun _ => a) (C a) := by
  simpa [HasLogExpansion] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))

theorem congr (h : HasLogExpansion l coordinate f p) (e : f =ᶠ[l] g) :
    HasLogExpansion l coordinate g p :=
  h.congr' (e.mono fun z hz => by rw [hz])

theorem add (h : HasLogExpansion l coordinate f p) (k : HasLogExpansion l coordinate g q) :
    HasLogExpansion l coordinate (fun z => f z + g z) (p + q) := by
  have hh : Tendsto (fun z => (f z - p.eval (coordinate z)) + (g z - q.eval (coordinate z)))
      l (𝓝 0) := by simpa using Filter.Tendsto.add h k
  apply hh.congr'
  exact Eventually.of_forall fun z => by simp only [eval_add]; ring

theorem const_mul (h : HasLogExpansion l coordinate f p) (a : ℝ) :
    HasLogExpansion l coordinate (fun z => a * f z) (C a * p) := by
  have hh : Tendsto (fun z => a * (f z - p.eval (coordinate z))) l (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul a h
  apply hh.congr'
  exact Eventually.of_forall fun z => by simp only [eval_mul, eval_C]; ring

theorem sub (h : HasLogExpansion l coordinate f p) (k : HasLogExpansion l coordinate g q) :
    HasLogExpansion l coordinate (fun z => f z - g z) (p - q) := by
  have hh : Tendsto (fun z => (f z - p.eval (coordinate z)) - (g z - q.eval (coordinate z)))
      l (𝓝 0) := by simpa using Filter.Tendsto.sub h k
  apply hh.congr'
  exact Eventually.of_forall fun z => by simp only [eval_sub]; ring

/-- A logarithmic expansion is unique when its coordinate diverges to minus infinity. -/
theorem unique [NeBot l] (hc : Tendsto coordinate l atBot)
    (h : HasLogExpansion l coordinate f p) (k : HasLogExpansion l coordinate f q) : p = q := by
  have hz : Tendsto (fun z => (p - q).eval (coordinate z)) l (𝓝 0) := by
    have hh := Filter.Tendsto.sub k h
    convert hh using 1
    · ext z
      simp only [eval_sub]
      ring
    · simp
  by_cases hp : 0 < (p - q).degree
  · have hinf : Tendsto (fun z => |(p - q).eval (coordinate z)|) l atTop :=
      (Polynomial.abs_tendsto_atBot (p - q) hp).comp hc
    exact (not_tendsto_nhds_of_tendsto_atTop hinf 0 (by simpa using hz.abs)).elim
  · have hconst := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hp)
    rw [hconst] at hz
    simp only [eval_C] at hz
    have hzero : (p - q).coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hz
    rw [hzero, C_0] at hconst
    exact sub_eq_zero.mp hconst

/-- If a limit exists at the regularized endpoint, it equals the constant coefficient. -/
theorem coeff_zero_of_tendsto [NeBot l] (hc : Tendsto coordinate l atBot)
    (h : HasLogExpansion l coordinate f p) {a : ℝ} (ha : Tendsto f l (𝓝 a)) :
    p.coeff 0 = a := by
  have hca : HasLogExpansion l coordinate f (C a) := by
    simpa [HasLogExpansion] using ha.sub tendsto_const_nhds (b := a)
  rw [h.unique hc hca, coeff_C_zero]

end HasLogExpansion

/-- The derivative on the open interval and the constant coefficient at zero
determine a function with a logarithmic expansion at zero. -/
theorem eqOn_of_deriv_and_logConstant_at_zero {f g slope : ℝ → ℝ} {p q : ℝ[X]}
    (hf : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (slope z) z)
    (hg : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt g (slope z) z)
    (hp : HasLogExpansion (𝓝[>] 0) Real.log f p)
    (hq : HasLogExpansion (𝓝[>] 0) Real.log g q)
    (hc : p.coeff 0 = q.coeff 0) : EqOn f g (Ioo (0 : ℝ) 1) := by
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm)
  have he : (fun z => f z - g z) =ᶠ[𝓝[>] 0] fun _ => a := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with z hz
    have he := ha hz
    dsimp at he
    linarith
  have h : HasLogExpansion (𝓝[>] 0) Real.log (fun _ => a) (p - q) :=
    (hp.sub hq).congr he
  have hcoeff := h.coeff_zero_of_tendsto Real.tendsto_log_nhdsGT_zero tendsto_const_nhds
  have haz : a = 0 := by simpa [coeff_sub, hc] using hcoeff.symm
  intro z hz
  simpa [haz] using ha hz

end EulerFibonacci
