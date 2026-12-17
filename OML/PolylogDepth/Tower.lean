module

public import OML.PolylogDepth.Threshold

/-!
# Consequences of the simultaneous family

This implements the transcendence-degree argument of the corollary
labelled tower. Pure transcendence requires the two polynomial algebra
results in Section 9. The degree argument below does not use them.
-/

@[expose] public noncomputable section
namespace PolylogDepth
open Cardinal IntermediateField

variable {D : RationalSets} {a b d N : ℕ}

theorem JointIndependence.ordinary (hi : JointIndependence D) (hd : 1 ≤ d) (hN : 2 ≤ N)
    (j : ℕ) (hn : N ≤ ordinaryWeight d j) :
    Transcendental (base (d-1) (N-1)) (mzv (ordinaryIndex d j) : ℂ) :=
  (hi (d-1) N hN).transcendental
    ⟨.ordinary d hd j, show d-1 < d by omega, hn⟩

/-- All the explicit ordinary entries of the next depth can be used
at once, even with arbitrary weights in the coefficient field. -/
theorem JointIndependence.next_ordinary (hi : JointIndependence D) (a : ℕ) :
    AlgebraicIndependent (F a) (fun j => (mzv (ordinaryIndex (a+1) j) : ℂ)) := by
  let f (j : ℕ) : Selected D a 2 :=
    ⟨.ordinary (a+1) (Nat.succ_pos a) j, Nat.lt_succ_self _,
      (ordinaryIndex_data (Nat.succ_pos a) j).2.2.2⟩
  have hf : Function.Injective f := by
    intro i j h
    have e : Entry.ordinary (D := D) (a+1) _ i = Entry.ordinary (a+1) _ j :=
      congrArg Subtype.val h
    exact (Entry.ordinary.inj e).2
  exact independent_of_le (B := F a) (D := base a (2-1)) le_sup_left
    ((hi a 2 le_rfl).comp f hf)

theorem next_ordinary_mem (hab : a < b) (j : ℕ) :
    (mzv (ordinaryIndex (a+1) j) : ℂ) ∈ M b := by
  obtain ⟨hs, hl, _⟩ := ordinaryIndex_data (Nat.succ_pos a) j
  exact mzv_mem_M hs (hl.le.trans hab)

theorem JointIndependence.extension (hi : JointIndependence D) (hab : a < b)
    {B C : FieldInC} (h : B ≤ C) (hB : B ≤ F a) (hC : M b ≤ C)
    (hc : Countable C) :
    Algebra.trdeg B (extendScalars h) = ℵ₀ :=
  trdeg_eq_countable _ hc (independent_of_le hB (hi.next_ordinary a))
    (fun j => hC (next_ordinary_mem hab j))

theorem JointIndependence.zeta_degree (hi : JointIndependence D) (hab : a < b) :
    Algebra.trdeg (M a) (extendScalars (M_mono hab.le)) = ℵ₀ :=
  hi.extension hab _ (M_le_F a) le_rfl (countable_M b)

theorem JointIndependence.series_degree (hi : JointIndependence D) (hab : a < b) :
    Algebra.trdeg (K a) (extendScalars (K_mono hab.le)) = ℵ₀ :=
  hi.extension hab _ (K_le_F a) (M_le_K b) (countable_K b)

theorem JointIndependence.path_degree (hi : JointIndependence D)
    (hab : a < b) : Algebra.trdeg (F a) (extendScalars (F_mono hab.le)) = ℵ₀ :=
  hi.extension hab _ le_rfl (M_le_F b) (countable_F b)

theorem JointIndependence.tower_degrees (hi : JointIndependence D)
    (hab : a < b) :
    Algebra.trdeg (M a) (extendScalars (M_mono hab.le)) = ℵ₀ ∧
    Algebra.trdeg (K a) (extendScalars (K_mono hab.le)) = ℵ₀ ∧
    Algebra.trdeg (F a) (extendScalars (F_mono hab.le)) = ℵ₀ :=
  ⟨hi.zeta_degree hab, hi.series_degree hab, hi.path_degree hab⟩

end PolylogDepth
