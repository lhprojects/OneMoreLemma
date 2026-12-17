module

public import OML.PolylogDepth.LogarithmsRays

/-!
# Length one and depth zero in Definition 1.1

For every marked form the repeated-letter coefficients are divided
powers of one logarithm. Its exponential is the ratio of the two
algebraic endpoint factors, including the tangent scalars at poles.
No period comparison is used.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Logarithms

open Set Filter Topology Polynomial
variable {p : PathData} {w : Word} {z : ℂ}

/-- Exact polynomial dependence on the negative local logarithm. -/
private def Exact (f : ℝ → ℂ) : Prop :=
  ∃ P Q : ℝ[X], ∀ t, (f t).re = P.eval t ∧ (f t).im = Q.eval t

private theorem Exact.const (c : ℂ) : Exact (fun _ => c) :=
  ⟨C c.re, C c.im, by simp⟩

private theorem Exact.variable : Exact (fun t : ℝ => (t : ℂ)) :=
  ⟨X, 0, by simp⟩

private theorem Exact.sub {f g : ℝ → ℂ} (hf : Exact f) (hg : Exact g) :
    Exact (fun t => f t - g t) := by
  obtain ⟨P,Q,h⟩ := hf
  obtain ⟨R,S,k⟩ := hg
  exact ⟨P-R,Q-S, fun t => by simp [(h t).1, (h t).2, (k t).1, (k t).2]⟩

private theorem Exact.mul {f g : ℝ → ℂ} (hf : Exact f) (hg : Exact g) :
    Exact (fun t => f t * g t) := by
  obtain ⟨P,Q,h⟩ := hf
  obtain ⟨R,S,k⟩ := hg
  exact ⟨P*R-Q*S,P*S+Q*R, fun t => by simp [(h t).1, (h t).2, (k t).1, (k t).2]⟩

private theorem Exact.pow {f : ℝ → ℂ} (hf : Exact f) (n : ℕ) :
    Exact (fun t => f t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Exact.const 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem Exact.divided {f : ℝ → ℂ} (hf : Exact f) (n : ℕ) :
    Exact (fun t => f t ^ n / (n.factorial : ℂ)) := by
  simp only [div_eq_mul_inv]
  exact (hf.pow n).mul (Exact.const _)

private theorem Exact.logConstant {f : ℝ → ℂ} (hf : Exact f) : LogConstant f (f 0) := by
  obtain ⟨P, Q, h⟩ := hf
  refine ⟨⟨P, (h 0).1.symm, ?_⟩, ⟨Q, (h 0).2.symm, ?_⟩⟩
  · simp only [fun t => (h t).1, sub_self]
    exact tendsto_const_nhds
  · simp only [fun t => (h t).2, sub_self]
    exact tendsto_const_nhds

private theorem RayExpansion.transfer {f : ℝ → ℂ} {c : ℂ} (h : RayExpansion f c)
    (g : ℂ → ℂ) (hc : Continuous g) (hep : Exact (fun t : ℝ => g (c - t))) :
    LogConstant (fun t => g (f t)) (g c) := by
  rcases h with h | h
  · exact .of_limit (hc.continuousAt.tendsto.comp h)
  · have hpol := hep.logConstant
    simp only [Complex.ofReal_zero, sub_zero] at hpol
    exact hpol.congr (h.mono fun t ht => by simp only [ht])

private theorem Safe.source_divided {b : Option Pole} (h : Safe p (letterPole b))
    {c : ℂ} (hc : RayExpansion (fun t => lift p (letterPole b) (Real.exp (-t))) c)
    (n : ℕ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    LogConstant (fun t => raw p.γ (Real.exp (-t)) (List.replicate n b) v)
      ((lift p (letterPole b) v - c) ^ n / (n.factorial : ℂ)) := by
  refine (hc.transfer (fun u => (lift p (letterPole b) v - u) ^ n / (n.factorial : ℂ))
    (by fun_prop) (((Exact.const _).sub ((Exact.const _).sub .variable)).divided n)).congr ?_
  filter_upwards [near_source, Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hv.1]
    with t ht ht'
  rw [raw_repeat b n ht.1.le ht'.le hv.2.le
    (fun s hs => h s (Icc_subset_Ioo ht.1 hv.2 hs)), h.primitive_eq ht hv]

def ratio (p : PathData) (a : ℂ) := terminalFactor p a / initialFactor a

/-- The nonzero forms on the path have their poles in the marked set. -/
theorem safe_of_allows {b : Option Pole} (ha : p.allows [b]) : Safe p (letterPole b) := by
  intro t ht
  cases b with
  | none => exact (p.avoids _ ht).1
  | some a => exact (p.avoids _ ht).2 a (ha a (by simp))

private theorem puncture_of_eq {b : Option Pole} (ha : p.allows [b])
    (h : (p.b : ℂ) = letterPole b) : p.puncture := by
  cases b with
  | none => exact .inl (Subtype.ext h)
  | some a => exact .inr ⟨a, ha a (by simp), Subtype.ext h.symm⟩

/-- Simultaneous formula for the regularized powers, with exactly the
same branch for every length. The exponential recovers the endpoint ratio. -/
theorem repeated_coefficients {b : Option Pole} (ha : p.allows [b]) :
    ∃ ℓ : ℂ, Complex.exp ℓ = ratio p (letterPole b) ∧
      ∀ n : ℕ, HasCoefficient p (List.replicate n b) (ℓ ^ n / (n.factorial : ℂ)) := by
  have h := safe_of_allows ha
  obtain ⟨c, hc, hsc⟩ := h.at_source
  obtain ⟨d, hd, htd, htd'⟩ := h.at_target (puncture_of_eq ha)
  refine ⟨d-c, ?_, ?_⟩
  · rw [Complex.exp_sub, hc, hd, ratio,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr (h _ half_interior))]
  intro n
  let g (x : ℂ) := (x - c) ^ n / (n.factorial : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  refine ⟨fun v => g (lift p (letterPole b) v), fun _ hv => h.source_divided hsc n hv, ?_, ?_⟩
  · intro _
    exact htd.transfer g hg
      ((((Exact.const d).sub .variable).sub (Exact.const c)).divided n)
  · intro hnp
    exact hg.continuousAt.tendsto.comp (htd' hnp)

theorem letterPole_mem (b : Option Pole) : letterPole b ∈ k := by
  cases b with
  | none => exact k.zero_mem
  | some a => exact (a : k).property

theorem ratio_mem (p : PathData) (b : Option Pole) : ratio p (letterPole b) ∈ k := by
  apply k.div_mem
  · unfold terminalFactor
    split
    · exact letterPole_mem _
    · exact k.sub_mem p.b.property (letterPole_mem b)
  · unfold initialFactor
    split
    · exact k.one_mem
    · exact k.neg_mem (letterPole_mem b)

/-- A regularized coefficient of a repeated letter lies in the field of
π and all branches of logarithms of nonzero algebraic numbers. -/
theorem repeated_mem {b : Option Pole} {n : ℕ} (h : HasCoefficient p (List.replicate n b) z)
    (ha : p.allows [b]) : z ∈ L := by
  obtain ⟨ℓ, he, hc⟩ := repeated_coefficients ha
  have hℓ : ℓ ∈ L := IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ (show Complex.exp ℓ ∈ k from he.symm ▸ ratio_mem p b))
  rw [h.unique (hc n)]
  exact L.div_mem (pow_mem hℓ _) (by simp)

/-- All coefficients of weight at most one lie in L. -/
theorem short_mem (h : HasCoefficient p w z) (ha : p.allows w) (hl : w.length ≤ 1) :
    z ∈ L := by
  cases w with
  | nil => rw [h.unique (coefficient_nil p)]; exact L.one_mem
  | cons a t =>
    have ht : t = [] := by simpa using hl
    subst t
    exact repeated_mem (n := 1) h ha

theorem pure_word (hd : depth w = 0) : w = List.replicate w.length none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none =>
      simpa only [List.length_cons, List.replicate_succ] using
        congrArg (List.cons none) (ih (by simpa [depth] using hd))
    | some a => simp [depth] at hd

/-- Every pure-X coefficient lies in L, including the empty word. -/
theorem pure_mem (h : HasCoefficient p w z) (_ha : p.allows w) (hd : depth w = 0) :
    z ∈ L := by
  rw [pure_word hd] at h
  exact repeated_mem h (by intro a ha; simp at ha)

end PolylogDepth.Logarithms
