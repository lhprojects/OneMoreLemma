module

public import OML.PolylogDepth.GeneratorsLinear
public import OML.PolylogDepth.GeneratorsSeries
public import OML.PolylogDepth.Bounds

/-!
# Bases for successive depths in a fixed weight

The quotient of the weight-n space by smaller depths is represented
by taking the quotient of ℂ by W_{n-1} plus the span of the smaller
depths, then restricting to representatives through the current depth.
This is the third isomorphism theorem description of the same classes.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Generators

open Set Submodule

abbrev Family := ℕ → ℕ → Set ℂ

/-- All the specified values at weight n through depth r. -/
def through (B : Family) (r n : ℕ) : Set ℂ := {x | ∃ d ≤ r, x ∈ B d n}

/-- Weight-n combinations before passing to the additive quotient. -/
def combinations (r n : ℕ) := span k (through coeffs r n)

/-- Lower weights plus weight-n combinations through depth r. -/
def lower (r n : ℕ) := space (W (n-1)) ⊔ combinations r n

theorem mem_through {B : Family} {r n : ℕ} {x : ℂ} (h : x ∈ B r n) :
    x ∈ through B r n := ⟨r, le_rfl, h⟩

theorem through_mono (B : Family) {a b n : ℕ} (h : a ≤ b) :
    through B a n ⊆ through B b n := by
  rintro x ⟨d, hd, hx⟩
  exact ⟨d, hd.trans h, hx⟩

@[simp] theorem through_zero (B : Family) (n : ℕ) : through B 0 n = B 0 n := by
  ext
  simp [through]

theorem through_succ (B : Family) (d n : ℕ) :
    through B (d+1) n = through B d n ∪ B (d+1) n := by
  apply Set.Subset.antisymm
  · rintro x ⟨e, he, hx⟩
    rcases Nat.le_succ_iff.mp he with he | rfl
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr hx
  · exact union_subset (through_mono _ (Nat.le_succ _)) (fun _ hx => mem_through hx)

theorem combinations_mono {a b n : ℕ} (h : a ≤ b) :
    combinations a n ≤ combinations b n :=
  span_mono (through_mono _ h)

theorem lower_mono {a b n : ℕ} (h : a ≤ b) : lower a n ≤ lower b n :=
  sup_le_sup_left (combinations_mono h) _

theorem combinations_le_F (r n : ℕ) : combinations r n ≤ space (F r) := by
  apply span_le.mpr
  rintro x ⟨d, hd, hx⟩
  exact coeff_mem_F hx hd

theorem combinations_le_W (r n : ℕ) : combinations r n ≤ space (W n) := by
  apply span_le.mpr
  rintro x ⟨d, _, hx⟩
  exact coeff_mem_W hx le_rfl

theorem lower_le_base (r n : ℕ) : lower r n ≤ space (base r (n-1)) := by
  refine sup_le ?_ ((combinations_le_F r n).trans ?_)
  · exact (show W (n-1) ≤ base r (n-1) from le_sup_right)
  · exact (show F r ≤ base r (n-1) from le_sup_left)

theorem series_combination (words : RadialWords) {d r n : ℕ} {x : ℂ}
    (hd : d ≤ r) (hx : x ∈ seriesValues d n) : x ∈ combinations r n := by
  rcases signed_coeff words hx with rfl | hs
  · exact zero_mem _
  have hm : (-1 : ℂ)^d * x ∈ combinations r n := subset_span ⟨d, hd, hs⟩
  have ha := (combinations r n).smul_mem ((-1 : k)^d) hm
  rw [Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow] at ha
  simpa using ha

/-- The two implications of the proposition `linear` used for the construction.
Only finite sets are required in the algebraic independence hypothesis.
The smaller-weight expression has to be polynomial with depth retained. -/
structure LinearCriterion : Prop where
  lift : ∀ (r n : ℕ), 2 ≤ n → ∀ T : Set ℂ, T.Finite → T ⊆ combinations r n →
    LinearIndepOn k (space (W (n-1))).mkQ T → AlgebraicIndepOn (W (n-1)) id T
  reduce : ∀ (r n : ℕ), 2 ≤ n → ∀ x ∈ combinations r n, x ∈ W (n-1) → x ∈ A r (n-1)

theorem LinearCriterion.lift_set (h : LinearCriterion) (r n : ℕ) (hn : 2 ≤ n)
    (S : Set ℂ) (hs : S ⊆ combinations r n) (hi : LinearIndepOn k (space (W (n-1))).mkQ S) :
    AlgebraicIndepOn (W (n-1)) id S := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  have hb : Subtype.val '' t ⊆ S := image_val_subset
  have hu := h.lift r n hn _ (ht.image Subtype.val) (hb.trans hs) (hi.mono hb)
  exact hu.comp (fun i : t => (⟨i.val.val, mem_image_of_mem _ i.property⟩ : Subtype.val '' t))
    (fun _ _ hxy => Subtype.ext (Subtype.ext (congrArg (fun x : Subtype.val '' t => x.val) hxy)))

/-- Once smaller weights are absorbed in W, only weight-n series
are needed from the generating set of Appendix B. -/
theorem polynomial_generation_at_weight (words : RadialWords) (absolute : AbsoluteGeneration)
    (r n : ℕ) :
    through coeffs r n ⊆ Algebra.adjoin (W (n-1)) (through strongSeries r n) := by
  rintro x ⟨d, hd, hx⟩
  have ha : x ∈ A r n := Algebra.subset_adjoin ⟨d, n, hd, le_rfl, hx⟩
  rw [absolute] at ha
  clear hx
  let B := Algebra.adjoin (W (n-1)) (through strongSeries r n)
  have incl (z : ℂ) (hz : z ∈ W (n-1)) : z ∈ B := B.algebraMap_mem ⟨z, hz⟩
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨e, m, he, hm, hy⟩ := hy
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact incl y (series_mem words (strong_subset e m hy) _ fun _ h =>
        coeff_mem_W h (by omega))
    · exact Algebra.subset_adjoin ⟨e, he, hy⟩
  | algebraMap a => exact incl _ (L_le_W _ a.property)
  | add _ _ _ _ hx hy => exact B.add_mem hx hy
  | mul _ _ _ _ hx hy => exact B.mul_mem hx hy

theorem span_at_weight (words : RadialWords) (absolute : AbsoluteGeneration)
    (linear : LinearCriterion) (r n : ℕ) (hn : 2 ≤ n) :
    combinations r n ≤ space (W (n-1)) ⊔ span k (through strongSeries r n) := by
  refine span_mod_of_polynomial_generation ?_
    (polynomial_generation_at_weight words absolute r n) (linear.lift_set r n hn)
  rintro x ⟨d, hd, hx⟩
  exact series_combination words hd (strong_subset d n hx)

/-- The hypotheses on one set of prescribed representatives. -/
structure Prescribed (S : Family) : Prop where
  absolute : ∀ d n, S d n ⊆ absoluteSeries d n
  admissible : ∀ d n, n < 2*d → S d n = ∅
  independent : ∀ d n, 0 < d → 2 ≤ n → AlgebraicIndepOn (base (d-1) (n-1)) id (S d n)

/-- A basis of the next quotient, recorded as actual series values. -/
structure Slice (d n : ℕ) (s P : Set ℂ) : Prop where
  keep : s ⊆ P
  choose : P ⊆ s ∪ strongSeries d n
  independent : LinearIndepOn k (lower (d-1) n).mkQ P
  covers : combinations d n ≤ lower (d-1) n ⊔ span k P

theorem slice_exists (words : RadialWords) (absolute : AbsoluteGeneration)
    (linear : LinearCriterion) {S : Family} (seed : Prescribed S)
    (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) : ∃ P, Slice d n (S d n) P := by
  let V := lower (d-1) n
  have hi : LinearIndepOn k V.mkQ (S d n) :=
    independent_mod (seed.independent d n hd hn) (lower_le_base _ _)
  let e : S d n ⊆ S d n ∪ strongSeries d n := subset_union_left
  let P := hi.extend e
  refine ⟨P, hi.subset_extend e, hi.extend_subset e, hi.linearIndepOn_extend e, ?_⟩
  refine (span_at_weight words absolute linear d n hn).trans (sup_le ?_ (span_le.mpr ?_))
  · exact le_sup_left.trans le_sup_left
  rintro x ⟨i, hi', hx⟩
  rcases lt_or_eq_of_le hi' with hlt | rfl
  · exact mem_sup_left (mem_sup_right (series_combination words (by omega) (strong_subset _ _ hx)))
  · exact mem_mod_iff.mp (hi.image_subset_span_image_extend e ⟨x, Or.inr hx, rfl⟩)

end PolylogDepth.Generators
