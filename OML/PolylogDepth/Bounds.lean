module

public import OML.PolylogDepth.Fields
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Reduction from Proposition (upper) to the inclusion and the zero rank in A

The reduction in Proposition (upper) is an additive congruence with
rational coefficients. The induction only uses the field operations
after taking the congruence. No arithmetic orbit hypothesis occurs here.
-/

@[expose] public noncomputable section
namespace PolylogDepth

/-- The assertion of Proposition (upper). -/
def HalfWeightReduction : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, ∀ x ∈ coeffs d n,
    ∃ y ∈ Submodule.span ℚ {z : ℂ | ∃ e ≤ n / 2, z ∈ coeffs e n}, x - y ∈ W (n - 1)

theorem weight_one_of_short
    (short : ∀ {p w z}, HasCoefficient p w z → p.allows w → w.length ≤ 1 → z ∈ L) :
    W 1 = L := by
  refine le_antisymm (overL_le_iff.mpr ⟨le_rfl, ?_⟩) (L_le_W _)
  rintro z ⟨d, n, hn, p, w, hw, _, rfl, hz⟩
  exact short hz hw hn

theorem depth_zero_of_pure
    (pureX : ∀ {p w z}, HasCoefficient p w z → p.allows w → depth w = 0 → z ∈ L) :
    F 0 = L := by
  refine le_antisymm (overL_le_iff.mpr ⟨le_rfl, ?_⟩) (L_le_F _)
  rintro z ⟨d, n, hd, p, w, hw, rfl, _, hz⟩
  exact pureX hz hw (Nat.eq_zero_of_le_zero hd)

theorem rational_span_mem {E : FieldInC} {S : Set ℂ} (h : S ⊆ E)
    {x : ℂ} (hx : x ∈ Submodule.span ℚ S) : x ∈ E := by
  induction hx using Submodule.span_induction with
  | mem _ hy => exact h hy
  | zero => exact E.zero_mem
  | add _ _ _ _ hx hy => exact E.add_mem hx hy
  | smul q y _ hy =>
    rw [Algebra.smul_def, eq_ratCast]
    exact E.mul_mem (SubfieldClass.ratCast_mem E q) hy

theorem half_weight_of_reduction (short : W 1 = L) (red : HalfWeightReduction)
    (j : ℕ) : W j ≤ F (j / 2) := by
  induction j with
  | zero => rw [W_zero]; exact L_le_F _
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      rw [short]
      exact L_le_F _
    have prev : W j ≤ F ((j+1) / 2) :=
      ih.trans (F_mono (Nat.div_le_div_right (Nat.le_succ j)))
    refine overL_le_iff.mpr ⟨L_le_F _, ?_⟩
    rintro x ⟨d, n, hn, hx⟩
    rcases (Nat.le_succ_iff.mp hn) with hn | rfl
    · exact prev (coeff_mem_W hx hn)
    obtain ⟨y, hy, hxy⟩ := red (j+1) (by omega) d x hx
    have hmem : y ∈ F ((j+1) / 2) := by
      refine rational_span_mem ?_ hy
      rintro z ⟨e, he, hz⟩
      exact coeff_mem_F hz he
    simpa using (F ((j+1) / 2)).add_mem (prev hxy) hmem

theorem below_threshold_of_reduction (short : W 1 = L) (red : HalfWeightReduction)
    (d : ℕ) (hd : 1 ≤ d) : W (2*d-1) ≤ F (d-1) :=
  (half_weight_of_reduction short red _).trans (F_mono (by omega))

/-- The rank obtained by adjoining a set of complex values. -/
def relativeRank (B : FieldInC) (S : Set ℂ) : Cardinal :=
  Algebra.trdeg B (IntermediateField.adjoin B S)

/-- The extension E in Theorem A, with its scalars specified. -/
def E (d n : ℕ) : IntermediateField (base (d-1) (n-1)) ℂ :=
  IntermediateField.adjoin (base (d-1) (n-1)) (coeffs d n)

theorem rank_zero_of_subset {B : FieldInC} {S : Set ℂ} (h : S ⊆ B) :
    relativeRank B S = 0 := by
  have he : IntermediateField.adjoin B S = ⊥ :=
    IntermediateField.adjoin_eq_bot_iff.mpr fun x hx =>
      IntermediateField.mem_bot.mpr ⟨⟨x, h hx⟩, rfl⟩
  rw [relativeRank, he, (IntermediateField.botEquiv B ℂ).trdeg_eq]
  exact trdeg_eq_zero

theorem rank_zero_below {d n : ℕ} (ht : W (2*d-1) ≤ F (d-1)) (hn : n < 2*d) :
    Algebra.trdeg (base (d-1) (n-1)) (E d n) = 0 := by
  refine rank_zero_of_subset (B := base (d-1) (n-1)) (S := coeffs d n) fun _ hx => ?_
  exact (show F (d-1) ≤ base (d-1) (n-1) from le_sup_left) (ht (coeff_mem_W hx (by omega)))

end PolylogDepth
