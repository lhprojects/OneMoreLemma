module

public import OML.PolylogDepth.Fields

/-!
# Series representatives for Theorem C

The two classes distinguish the permitted prescribed series from the
series used to extend a basis. Only the latter require first index at
least two and nonzero arguments. The last theorem is the field consequence
of the algebra assertion in Appendix B and Lemma 1.2.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Generators

/-- Absolutely convergent values in Theorem C. Complex summability over
the full chain type is unconditional and hence absolute. -/
def absoluteSeries (d n : ℕ) : Set ℂ :=
  {x | 0 < d ∧ ∃ (s : Composition d n) (z : Fin d → ℂ), (∀ i, z i ∈ k) ∧
    radial z ∧ Summable (term s.val z) ∧ Li s.val z = x}

/-- The more restricted generating set in Appendix B. -/
def strongSeries (d m : ℕ) : Set ℂ :=
  {x | ∃ (hd : 0 < d) (s : Composition d m) (z : Fin d → ℂ),
    2 ≤ s.val ⟨0, hd⟩ ∧ (∀ i, z i ∈ k) ∧ (∀ i, z i ≠ 0) ∧ radial z ∧
    Summable (term s.val z) ∧ Li s.val z = x}

theorem absolute_subset (d n : ℕ) : absoluteSeries d n ⊆ seriesValues d n := by
  rintro _ ⟨hd, s, z, hk, hr, hsum, rfl⟩
  exact ⟨hd, s, z, hk, hr, (li_of_summable hsum).1, rfl⟩

theorem strong_absolute (d m : ℕ) : strongSeries d m ⊆ absoluteSeries d m := by
  rintro _ ⟨hd, s, z, _, hk, _, hr, hsum, rfl⟩
  exact ⟨hd, s, z, hk, hr, hsum, rfl⟩

theorem strong_subset (d m : ℕ) : strongSeries d m ⊆ seriesValues d m :=
  (strong_absolute d m).trans (absolute_subset d m)

/-- The algebra assertion of the proposition labelled `absolute`. -/
def AbsoluteGeneration : Prop := ∀ r n : ℕ,
  A r n = Algebra.adjoin L {x | ∃ d m, d ≤ r ∧ m ≤ n ∧ x ∈ strongSeries d m}

/-- The proof permits an arbitrary upper bound on the weight of each
separate coefficient, so it imposes no common weight bound on F. -/
theorem F_eq_K (words : RadialWords) (absolute : AbsoluteGeneration) (r : ℕ) :
    F r = K r := by
  refine le_antisymm (overL_le_iff.mpr ⟨L_le_K _, ?_⟩) (K_le_F_of_words words r)
  rintro x ⟨d, n, hd, hx⟩
  have ha : x ∈ A r n := Algebra.subset_adjoin ⟨d, n, hd, le_rfl, hx⟩
  rw [absolute] at ha
  clear hx
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨e, m, he, _, hy⟩ := hy
    exact overL_mem ⟨e, m, he, strong_subset e m hy⟩
  | algebraMap a => exact L_le_K r a.property
  | add _ _ _ _ hx hy => exact (K r).add_mem hx hy
  | mul _ _ _ _ hx hy => exact (K r).mul_mem hx hy

end PolylogDepth.Generators
