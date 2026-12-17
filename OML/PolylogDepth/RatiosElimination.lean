module

public import OML.PolylogDepth.RatiosShuffle

/-!
# Polynomial generation from the prescribed first pole

This is the generation step in Corollary (perms). Both factors of the
shuffle have smaller depth, so their product lies in the base field.
Only permutations of the original word ending in a nonzero letter are
needed as generators. The result uses no orbit or realization input.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Shuffle
open scoped Classical

variable {B : FieldInC} {A : Subalgebra B ℂ} {c : Word → ℂ}
  {p : Pole} {w : Word}

/-- The elimination uses only
shuffle identities for factorizations of permutations of w. -/
def ShuffleOn (c : Word → ℂ) (w : Word) : Prop :=
  ∀ u v : Word, (u ++ v).Perm w → EndsY u → EndsY v →
    c u * c v = ((shuffles u v).map c).sum

private theorem depth_perm {u v : Word} (h : u.Perm v) : depth u = depth v :=
  h.countP_eq Option.isSome

/-- Eliminate orders by induction on the pair of integers from
Corollary (perms). The lemma does not need distinct X-letters. -/
theorem eliminate (hp : some p ∈ w) (hsh : ShuffleOn c w)
    (small : ∀ u : Word, (∀ a ∈ u, a ∈ w) → EndsY u → depth u < depth w → c u ∈ A)
    (first : ∀ y : Word, y.Perm w → EndsY y → before p y = 0 → c y ∈ A)
    {x : Word} (hx : x.Perm w) (he : EndsY x) : c x ∈ A := by
  suffices ∀ k : ℕ ×ₗ ℕ, ∀ y : Word, rank p y = k → y.Perm w → EndsY y → c y ∈ A from
    this _ x rfl hx he
  intro k
  have wf : WellFounded ((· < ·) : ℕ ×ₗ ℕ → ℕ ×ₗ ℕ → Prop) := wellFounded_lt
  induction k using wf.induction with
  | h k ih =>
    intro y hy hw hyend
    by_cases h0 : before p y = 0
    · exact first y hw hyend h0
    obtain ⟨u, h, v, rfl, hn, hu⟩ := split_marked (hw.mem_iff.mpr hp)
    obtain ⟨hb, hr⟩ := rank_split hu hn h v
    have hu_pos : 0 < depth u := Nat.pos_of_ne_zero (hb ▸ h0)
    have hv_pos : 0 < depth (marked p h v) := by rw [marked_depth]; omega
    have hs : depth w = depth u + depth (marked p h v) := by
      rw [← depth_perm hw, depth, List.countP_append]
      rfl
    have hv : EndsY (marked p h v) := by
      unfold EndsY at hyend
      rwa [List.getLast?_append_of_ne_nil u (marked_ne_nil p h v)] at hyend
    have ha := small u (fun _ ha => hw.mem_iff.mp (List.mem_append.mpr (.inl ha))) hu (by omega)
    have hc := small (marked p h v)
      (fun _ hc => hw.mem_iff.mp (List.mem_append.mpr (.inr hc))) hv (by omega)
    have htail : (((shuffles u (marked p h v)).tail).map c).sum ∈ A := by
      apply A.list_sum_mem
      intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      have hq' : q ∈ shuffles u (marked p h v) := by
        rw [shuffles_head, List.mem_cons]
        exact .inr hq
      have hlt : rank p q < k := by
        rw [← hy]
        unfold rank
        rw [hb, hr]
        exact tail_lt hu hn h v hq
      exact ih _ hlt q rfl ((perm_of_mem hq').trans hw) (endsY_of_mem hu hv hq')
    have hprod := A.mul_mem ha hc
    rw [hsh _ _ hw hu hv, shuffles_head, List.map_cons, List.sum_cons] at hprod
    simpa using A.sub_mem hprod htail

/-- The selected generators for a single multiset of letters and a
specified leading pole. -/
def selected (c : Word → ℂ) (w : Word) (p : Pole) : Set ℂ :=
  {z | ∃ y : Word, y.Perm w ∧ EndsY y ∧ before p y = 0 ∧ c y = z}

def allOrders (c : Word → ℂ) (w : Word) : Set ℂ :=
  {z | ∃ y : Word, y.Perm w ∧ EndsY y ∧ c y = z}

/-- Applying the induction with the precise smaller-depth field.
The two inputs concern the same path and only its permitted words. -/
theorem path_algebra_eq (γ : PathData) (hw : γ.allows w) (hp : some p ∈ w)
    (hB : F (depth w - 1) ≤ B)
    (hc : ∀ u, γ.allows u → HasCoefficient γ u (c u))
    (hsh : ∀ u v, γ.allows u → γ.allows v → c u * c v = ((shuffles u v).map c).sum) :
    Algebra.adjoin B (allOrders c w) = Algebra.adjoin B (selected c w p) := by
  have allowed (u : Word) (h : ∀ a ∈ u, a ∈ w) : γ.allows u :=
    fun a ha => hw a (h _ ha)
  have hs : ShuffleOn c w := fun u v huv _ _ =>
    hsh u v (allowed u (fun _ h => huv.mem_iff.mp (List.mem_append.mpr (.inl h))))
      (allowed v (fun _ h => huv.mem_iff.mp (List.mem_append.mpr (.inr h))))
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z ⟨x, hx, he, rfl⟩
    refine eliminate hp hs ?_ ?_ hx he
    · intro u hu _ hd
      have hu' := allowed u hu
      have huF : c u ∈ F (depth w - 1) :=
        coeff_mem_F (d := depth u) (n := u.length) ⟨γ, u, hu', rfl, rfl, hc u hu'⟩ (by omega)
      exact (Algebra.adjoin B (selected c w p)).algebraMap_mem ⟨_, hB huF⟩
    · intro y hy hye h0
      exact Algebra.subset_adjoin ⟨y, hy, hye, h0, rfl⟩
  · apply Algebra.adjoin_le
    rintro z ⟨y, hy, he, _, rfl⟩
    exact Algebra.subset_adjoin ⟨y, hy, he, rfl⟩

end PolylogDepth.Ratios.Shuffle
