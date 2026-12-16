import OML.ReciprocalGamma.GammaBlocks

/-! The finite counts for the three exceptional blocks. -/

namespace ReciprocalGamma

def blockOne : Finset ℕ := {2, 3, 6}
def blockTwo : Finset ℕ := {4, 12}
def blockThree : Finset ℕ := {5, 30}

/-- There is at most one selected denominator in excess of the number of occupied anchors. -/
abbrev fewRepeats (s : Finset ℕ) : Prop :=
  s.card ≤ (s.image blockAnchor).card + 1

abbrev blockSelection (s : Finset ℕ) : Prop :=
  (s ∩ blockOne).card ≤ 2 ∧ (s ∩ blockTwo).card ≤ 2 ∧ (s ∩ blockThree).card ≤ 2 ∧
  ((s ∩ blockOne).card = 2 → (s ∩ blockTwo).card ≤ 1 ∧ (s ∩ blockThree).card ≤ 1) ∧
  ((s ∩ blockTwo).card = 2 → (s ∩ blockThree).card ≤ 1)

abbrev occupiedBlocks (s : Finset ℕ) : ℕ :=
  (if (s ∩ blockOne).card ≠ 0 then 1 else 0) +
  (if (s ∩ blockTwo).card ≠ 0 then 1 else 0) +
  (if (s ∩ blockThree).card ≠ 0 then 1 else 0)

abbrev doubledBlock (s : Finset ℕ) : Prop :=
  2 ≤ (s ∩ blockOne).card ∨ 2 ≤ (s ∩ blockTwo).card ∨ 2 ≤ (s ∩ blockThree).card

noncomputable def exceptionalPart (S : Set ℕ) : Finset ℕ := by
  classical
  exact exceptionalDenominators.filter (· ∈ S)

theorem mem_exceptionalPart {S : Set ℕ} {n : ℕ} :
    n ∈ exceptionalPart S ↔ n ∈ exceptionalDenominators ∧ n ∈ S := by
  classical
  unfold exceptionalPart
  exact Finset.mem_filter

private theorem fixed_outside_exceptional {n : ℕ} (h : n ∉ exceptionalDenominators) :
    blockAnchor n = n := by
  simp [exceptionalDenominators] at h
  simp [blockAnchor, h]

private theorem anchor_in_exceptional {n : ℕ} (h : n ∈ exceptionalDenominators) :
    blockAnchor n ∈ exceptionalDenominators := by
  simp [exceptionalDenominators] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem split_exceptional (s : Finset ℕ) :
    s = (s ∩ exceptionalDenominators) ∪ (s \ exceptionalDenominators) := by
  ext n
  by_cases hn : n ∈ exceptionalDenominators <;> simp [hn]

theorem card_split_exceptional (s : Finset ℕ) :
    s.card = (s ∩ exceptionalDenominators).card + (s \ exceptionalDenominators).card := by
  have hd : Disjoint (s ∩ exceptionalDenominators) (s \ exceptionalDenominators) := by
    refine Finset.disjoint_left.mpr fun n hn hm ↦ ?_
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp hn).2
  calc
    s.card = _ := congrArg Finset.card (split_exceptional s)
    _ = _ := Finset.card_union_of_disjoint hd

theorem image_card_split_exceptional (s : Finset ℕ) :
    (s.image blockAnchor).card =
      ((s ∩ exceptionalDenominators).image blockAnchor).card + (s \ exceptionalDenominators).card := by
  let a := s ∩ exceptionalDenominators
  let b := s \ exceptionalDenominators
  have hb : b.image blockAnchor = b := by
    ext n
    constructor
    · rintro hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      rwa [fixed_outside_exceptional (Finset.mem_sdiff.mp hm).2]
    · intro hn
      exact Finset.mem_image.mpr ⟨n, hn, fixed_outside_exceptional (Finset.mem_sdiff.mp hn).2⟩
  have hd : Disjoint (a.image blockAnchor) b := by
    refine Finset.disjoint_left.mpr fun n hn hnb ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_sdiff.mp hnb).2 (anchor_in_exceptional (Finset.mem_inter.mp hm).2)
  calc
    (s.image blockAnchor).card = ((a ∪ b).image blockAnchor).card :=
      congrArg (fun t : Finset ℕ ↦ (t.image blockAnchor).card) (split_exceptional s)
    _ = _ := by rw [Finset.image_union, hb, Finset.card_union_of_disjoint hd]

theorem fewRepeats_inter (s : Finset ℕ) :
    fewRepeats s ↔ fewRepeats (s ∩ exceptionalDenominators) := by
  unfold fewRepeats
  rw [card_split_exceptional s, image_card_split_exceptional s]
  omega

theorem fewRepeats_mono {t s : Finset ℕ} (ht : t ⊆ s) (h : fewRepeats s) :
    fewRepeats t := by
  have hu : t ∪ (s \ t) = s := by
    ext n
    by_cases hn : n ∈ t
    · simp [hn, ht hn]
    · simp [hn]
  have hc : t.card + (s \ t).card = s.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint t (s \ t)), hu]
  have hx : (s.image blockAnchor).card ≤ (t.image blockAnchor).card + (s \ t).card := by
    calc
      (s.image blockAnchor).card = ((t ∪ (s \ t)).image blockAnchor).card := by rw [hu]
      _ ≤ _ := by
        rw [Finset.image_union]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  unfold fewRepeats at *
  omega

set_option maxRecDepth 8192 in
private theorem block_counts (s : Finset ℕ) (h : s ⊆ exceptionalDenominators) :
    (s.image blockAnchor).card = occupiedBlocks s ∧
      ((s.image blockAnchor).card < s.card ↔ doubledBlock s) ∧
      (fewRepeats s ↔ blockSelection s) ∧
      (fewRepeats s → s.card ≤ 4) :=
  (show ∀ t ∈ exceptionalDenominators.powerset,
    (t.image blockAnchor).card = occupiedBlocks t ∧
      ((t.image blockAnchor).card < t.card ↔ doubledBlock t) ∧
      (fewRepeats t ↔ blockSelection t) ∧ (fewRepeats t → t.card ≤ 4) from by decide)
    s (Finset.mem_powerset.mpr h)

private theorem inter_block (s b : Finset ℕ) (hb : b ⊆ exceptionalDenominators) :
    s ∩ exceptionalDenominators ∩ b = s ∩ b := by
  ext n
  simp only [Finset.mem_inter]
  exact ⟨fun ⟨⟨hs, _⟩, hb⟩ ↦ ⟨hs, hb⟩, fun ⟨hs, hnb⟩ ↦ ⟨⟨hs, hb hnb⟩, hnb⟩⟩

theorem image_card_by_blocks (s : Finset ℕ) :
    (s.image blockAnchor).card = (s \ exceptionalDenominators).card + occupiedBlocks s := by
  have h := (block_counts (s ∩ exceptionalDenominators) Finset.inter_subset_right).1
  rw [image_card_split_exceptional s, h]
  simp only [occupiedBlocks, inter_block s blockOne (by decide), inter_block s blockTwo (by decide),
    inter_block s blockThree (by decide), Nat.add_comm]

theorem duplicate_anchor_iff (s : Finset ℕ) :
    (s.image blockAnchor).card < s.card ↔ doubledBlock s := by
  have h := (block_counts (s ∩ exceptionalDenominators) Finset.inter_subset_right).2.1
  rw [image_card_split_exceptional s, card_split_exceptional s, Nat.add_lt_add_iff_right, h]
  simp only [doubledBlock, inter_block s blockOne (by decide), inter_block s blockTwo (by decide),
    inter_block s blockThree (by decide)]

theorem exceptional_fewRepeats_iff (S : Set ℕ) :
    fewRepeats (exceptionalPart S) ↔ blockSelection (exceptionalPart S) :=
  (block_counts _ (fun _ hn ↦ (mem_exceptionalPart.mp hn).1)).2.2.1

def retainedDenominators (r : Finset ℕ) : Set ℕ := {n | 2 ≤ n ∧ n ∉ r}

theorem exceptionalPart_retained (r : Finset ℕ) :
    exceptionalPart (retainedDenominators r) = exceptionalDenominators \ r := by
  ext n
  simp only [mem_exceptionalPart, retainedDenominators, Set.mem_ofPred_eq, Finset.mem_sdiff]
  have : n ∈ exceptionalDenominators → 2 ≤ n := by
    simp [exceptionalDenominators]
    omega
  tauto

abbrev deletionPattern (r : Finset ℕ) : Prop :=
  let a := (r ∩ blockOne).card
  let b := (r ∩ blockTwo).card
  let c := (r ∩ blockThree).card
  (a, b, c) = (1, 1, 1) ∨ (a, b, c) = (2, 0, 1) ∨ (a, b, c) = (2, 1, 0)

def minimalDeletionSets : Finset (Finset ℕ) :=
  exceptionalDenominators.powerset.filter fun r ↦ r.card = 3 ∧ fewRepeats (exceptionalDenominators \ r)

theorem minimalDeletionSets_card : minimalDeletionSets.card = 24 := by decide

theorem minimalDeletionSets_pattern_counts :
    (minimalDeletionSets.filter fun r ↦ (r ∩ blockOne).card = 1).card = 12 ∧
    (minimalDeletionSets.filter fun r ↦ (r ∩ blockTwo).card = 0).card = 6 ∧
    (minimalDeletionSets.filter fun r ↦ (r ∩ blockThree).card = 0).card = 6 := by decide

private theorem exceptional_remainder_card {r : Finset ℕ}
    (h : fewRepeats (exceptionalDenominators \ r)) :
    (exceptionalDenominators ∩ r).card ≥ 3 := by
  have h₄ := (block_counts (exceptionalDenominators \ r) Finset.sdiff_subset).2.2.2 h
  have hc := Finset.card_sdiff_add_card_inter exceptionalDenominators r
  have he : exceptionalDenominators.card = 7 := by decide
  omega

theorem deletions_card_ge_three {r : Finset ℕ} (h : fewRepeats (exceptionalDenominators \ r)) :
    3 ≤ r.card :=
  (exceptional_remainder_card h).trans (Finset.card_le_card Finset.inter_subset_right)

theorem mem_minimalDeletionSets_iff (r : Finset ℕ) (hr : r.card = 3) :
    r ∈ minimalDeletionSets ↔ fewRepeats (exceptionalDenominators \ r) := by
  simp only [minimalDeletionSets, Finset.mem_filter, Finset.mem_powerset, hr, true_and]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have hi := exceptional_remainder_card h
  have he : exceptionalDenominators ∩ r = r :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hr ▸ hi)
  intro x hx
  exact (Finset.mem_inter.mp (he ▸ hx)).1

set_option maxRecDepth 8192 in
theorem minimalDeletionSets_patterns (r : Finset ℕ) :
    r ∈ minimalDeletionSets ↔ r ⊆ exceptionalDenominators ∧ r.card = 3 ∧ deletionPattern r := by
  have h := (show ∀ t ∈ exceptionalDenominators.powerset, t.card = 3 →
      (fewRepeats (exceptionalDenominators \ t) ↔ deletionPattern t) from by decide)
  simp only [minimalDeletionSets, Finset.mem_filter, Finset.mem_powerset] at *
  exact ⟨fun ⟨hs, hc, hr⟩ ↦ ⟨hs, hc, (h r hs hc).mp hr⟩,
    fun ⟨hs, hc, hr⟩ ↦ ⟨hs, hc, (h r hs hc).mpr hr⟩⟩

end ReciprocalGamma
