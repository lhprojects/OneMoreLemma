module

public import OML.PolylogDepth.AbsoluteCoefficients
public import OML.PolylogDepth.OrdinaryIntervals
public import OML.PolylogDepth.OrdinaryAlternating

/-!
# The two endpoint letters on the real interval

The constant terms of X and Y₁ vanish. The proof uses the real
integral, the regularization in Definition 1.1 and the endpoint
exponential ratio of the logarithm.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Absolute Radial
open scoped ComplexConjugate Topology

/-- The same real segment is used for both alphabets. -/
def intervalPath : PathData :=
  unitPath (fun i : Fin 2 => if i = 0 then 1 else -1) (by
    intro i
    split <;> simp [ratio,letterPole])

/-- Words of a given weight using only the allowed nonzero labels. -/
abbrev WordAt (P : Finset Pole) (n : ℕ) :=
  {w : Word // w.length = n ∧ ∀ a, some a ∈ w → a ∈ P}

abbrev value (w : Word) : ℂ := coefficient intervalPath w

theorem interval_labels : intervalPath.S = {1,-1} := by
  ext a
  change a ∈ Finset.univ.image (fun i : Fin 2 => if i = 0 then (1 : Pole) else -1) ↔ _
  simp [Finset.mem_image,Fin.exists_fin_two,eq_comm]

theorem interval_puncture : intervalPath.puncture := by
  refine Or.inr ⟨1,?_,rfl⟩
  rw [interval_labels]
  simp

theorem interval_allows {P : Finset Pole} {w : Word} (hP : P ⊆ {1,-1})
    (hw : ∀ a, some a ∈ w → a ∈ P) : intervalPath.allows w := by
  intro a ha
  rw [interval_labels]
  exact hP (hw a ha)

theorem real_raw_singleton (b : Option Pole) (hb : conj (letterPole b) = letterPole b)
    (u v : ℝ) : conj (raw intervalPath.γ u [b] v) = raw intervalPath.γ u [b] v := by
  change conj (raw (line 1) u [b] v) = raw (line 1) u [b] v
  rw [raw,← intervalIntegral.intervalIntegral_conj]
  simp [raw,deriv_line,line,hb]

theorem endpoint_singleton (b : Option Pole) (hb : conj (letterPole b) = letterPole b)
    (ha : intervalPath.allows [b]) (he : Logarithms.ratio intervalPath (letterPole b) = 1) :
    value [b] = 0 := by
  obtain ⟨l,hl,hr⟩ := Logarithms.repeated_coefficients ha
  have hc : HasCoefficient intervalPath [b] l := by simpa using hr 1
  rw [value,(has_coefficient ha).unique hc]
  obtain ⟨F,hF,hend,_⟩ := hc
  have him (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : (F v).im = 0 := by
    refine (hF v hv).2.unique (.of_limit ?_)
    apply tendsto_const_nhds.congr'
    exact .of_forall fun t => by
      obtain ⟨r,h⟩ := Complex.conj_eq_iff_real.mp (real_raw_singleton b hb (Real.exp (-t)) v)
      simp [h]
  have hi : l.im = 0 := by
    refine (hend interval_puncture).2.unique (.of_limit ?_)
    exact tendsto_const_nhds.congr' (Logarithms.near_target.mono fun t ht => (him _ ht).symm)
  have hr' : l.re = 0 := by
    apply Real.exp_injective
    rw [← Complex.norm_exp,hl,he,norm_one,Real.exp_zero]
  exact Complex.ext hr' hi

theorem value_X : value [none] = 0 := by
  apply endpoint_singleton
  · simp [letterPole]
  · simp [PathData.allows]
  · simp [Logarithms.ratio,Logarithms.terminalFactor,Logarithms.initialFactor,
      intervalPath,unitPath,letterPole]

theorem value_Y : value [some 1] = 0 := by
  apply endpoint_singleton
  · simp [letterPole]
  · simp [PathData.allows,interval_labels]
  · simp [Logarithms.ratio,Logarithms.terminalFactor,Logarithms.initialFactor,
      intervalPath,unitPath,letterPole]

end PolylogDepth.Ordinary
