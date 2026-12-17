module

public import OML.PolylogDepth.Series

/-!
# Signed Euler sums

The definitions follow Google DeepMind PaperLib commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 in
`PaperLib/NumberTheory/MultipleZeta/{MultipleHarmonic,EulerSum,MotivicEulerSum}.lean`.
Taking `a = SignedIndex.abs` and `sign = SignedIndex.sgn` specializes the
formulas to `multipleHarmonic`, `eulerSum` and `ascEulerSum`, respectively.
-/

@[expose] public noncomputable section
namespace PolylogDepth

open Filter Finset Topology

variable {α : Type*} (a : α → ℕ) (sign : α → ℝ)

def signedHarmonic (n : ℕ) (s : List α) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, sign s[i] ^ ((k.1 i : ℕ) + 1) / (((k.1 i : ℕ) + 1 : ℝ) ^ a s[i])

def signedEulerSum (s : List α) : ℝ :=
  limUnder atTop (fun n => signedHarmonic a sign n s)

def signedAscEulerSum (s : List α) : ℝ :=
  signedEulerSum a sign s.reverse

/-- Bounded strict chains correspond to tuples with values in `Fin n`. -/
theorem partialSum_eq_signedHarmonic (s : List α) (n : ℕ) :
    partialSum (fun i : Fin s.length => a s[i]) (fun i => (sign s[i] : ℂ)) n =
      (signedHarmonic a sign n s : ℂ) := by
  unfold partialSum signedHarmonic
  rw [Complex.ofReal_sum]
  symm
  refine sum_bij (fun k _ => (⟨fun i => (k.val i).val, fun _ _ h => k.property h⟩ :
    Chain s.length)) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_cutoff.mpr fun i => (k.val i).isLt
  · intro k _ l _ h
    exact Subtype.ext (funext fun i => Fin.ext (congrArg (fun m : Chain s.length => m.val i) h))
  · intro m hm
    exact ⟨⟨fun i => ⟨m.val i, mem_cutoff.mp hm i⟩, fun _ _ h => m.property h⟩, mem_univ _, rfl⟩
  · intro k _
    simp [term, index, prod_div_distrib]

theorem Li_eq_of_signedHarmonic_tendsto (s : List α) {x : ℝ}
    (h : Tendsto (fun n => signedHarmonic a sign n s) atTop (𝓝 x)) :
    Li (fun i : Fin s.length => a s[i]) (fun i => (sign s[i] : ℂ)) = (x : ℂ) := by
  rw [Li, funext (partialSum_eq_signedHarmonic a sign s)]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).limUnder_eq

/-- Projecting the complex limit onto its real part supplies real convergence. -/
theorem Li_eq_signedEulerSum (s : List α)
    (h : Converges (fun i : Fin s.length => a s[i]) (fun i => (sign s[i] : ℂ))) :
    Li (fun i : Fin s.length => a s[i]) (fun i => (sign s[i] : ℂ)) =
      (signedEulerSum a sign s : ℂ) := by
  obtain ⟨x, hx⟩ := h
  rw [funext (partialSum_eq_signedHarmonic a sign s)] at hx
  have hr : Tendsto (fun n => signedHarmonic a sign n s) atTop (𝓝 x.re) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto x).comp hx
  rw [signedEulerSum, hr.limUnder_eq]
  exact Li_eq_of_signedHarmonic_tendsto a sign s hr

/-- Reversal acts on the entire signed list, keeping each sign with its weight. -/
theorem Li_eq_signedAscEulerSum (s : List α)
    (h : Converges (fun i : Fin s.reverse.length => a s.reverse[i])
      (fun i => (sign s.reverse[i] : ℂ))) :
    Li (fun i : Fin s.reverse.length => a s.reverse[i]) (fun i => (sign s.reverse[i] : ℂ)) =
      (signedAscEulerSum a sign s : ℂ) :=
  Li_eq_signedEulerSum a sign s.reverse h

end PolylogDepth
