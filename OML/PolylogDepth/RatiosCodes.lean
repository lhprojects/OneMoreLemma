module

public import OML.PolylogDepth.RatiosElimination
public import OML.PolylogDepth.RatiosCount

/-!
# Words for all orders and positive compositions

The words ending in a nonzero letter are precisely the words in the
series formula. When the poles are distinct, the permutations with a
given first nonzero letter give exactly the rows counted in RatiosCount.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Shuffle
open scoped Classical

variable {d n : ℕ} {p : Pole} {w : Word}

private def blocks (L : List (ℕ × Pole)) : Word := L.flatMap fun b =>
  List.replicate (b.1 - 1) none ++ [some b.2]

private theorem blocks_cons (a : ℕ × Pole) (L : List (ℕ × Pole)) :
    blocks (a :: L) = marked a.2 (a.1 - 1) (blocks L) := by
  simp [blocks, marked]

private theorem endsY_blocks (L : List (ℕ × Pole)) : EndsY (blocks L) := by
  induction L with
  | nil => simp [EndsY, blocks]
  | cons a L ih =>
    rw [blocks_cons, marked, EndsY, List.getLast?_append_of_ne_nil _ (by simp)]
    by_cases h : blocks L = []
    · simp [h]
    · rwa [List.getLast?_cons_of_ne_nil h]

theorem endsY_code (s : Fin d → ℕ) (a : Fin d → Pole) : EndsY (code s a) :=
  endsY_blocks (List.ofFn fun i => (s i, a i))

private theorem exists_blocks (he : EndsY w) :
    ∃ L : List (ℕ × Pole), (∀ a ∈ L, 0 < a.1) ∧ blocks L = w := by
  induction w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a w ih =>
    have hw : EndsY w := by
      by_cases hw : w = []
      · simp [hw, EndsY]
      · unfold EndsY at he
        rwa [List.getLast?_cons_of_ne_nil hw] at he
    obtain ⟨L, hL, rfl⟩ := ih hw
    cases a with
    | some p =>
      exact ⟨(1,p) :: L, List.forall_mem_cons.mpr ⟨Nat.zero_lt_one, hL⟩, by rw [blocks_cons]; rfl⟩
    | none =>
      cases L with
      | nil => exact (he rfl).elim
      | cons a L =>
        have ha := hL a List.mem_cons_self
        refine ⟨(a.1 + 1,a.2) :: L, ?_, ?_⟩
        · exact List.forall_mem_cons.mpr ⟨Nat.succ_pos _, (List.forall_mem_cons.mp hL).2⟩
        · rw [blocks_cons, blocks_cons, marked, marked, Nat.add_sub_cancel]
          conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel ha]
          rw [List.replicate_succ, List.cons_append]

/-- Recover a positive composition with the exact weight and depth of the word. -/
theorem exists_code (he : EndsY w) (hd : depth w = d) (hn : w.length = n) :
    ∃ (s : Composition d n) (a : Fin d → Pole), code s.val a = w := by
  obtain ⟨L, hL, rfl⟩ := exists_blocks he
  let s (i : Fin L.length) := (L.get i).1
  let a (i : Fin L.length) := (L.get i).2
  have e : code s a = blocks L := by
    change blocks (List.ofFn L.get) = blocks L
    rw [List.ofFn_get]
  have hs : ∀ i, 0 < s i := fun i => hL _ (List.get_mem L i)
  have heq : L.length = d := by rw [← depth_code s a, e, hd]
  clear hd
  subst d
  exact ⟨⟨s, hs, (length_code s hs a).symm.trans ((congrArg List.length e).trans hn)⟩, a, e⟩

theorem poles_code (s : Fin d → ℕ) (a : Fin d → Pole) :
    (code s a).filterMap id = List.ofFn a := by
  have h (L : List (ℕ × Pole)) : (blocks L).filterMap id = L.map Prod.snd := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      rw [blocks_cons, marked]
      rw [List.filterMap_append, List.filterMap_replicate, List.filterMap_cons]
      change _ :: (blocks L).filterMap id = b.2 :: L.map Prod.snd
      rw [ih]
  exact (h (List.ofFn fun i => (s i, a i))).trans List.map_ofFn

theorem mem_code {s : Fin d → ℕ} {a : Fin d → Pole} :
    some p ∈ code s a ↔ ∃ i, a i = p := by
  rw [← List.mem_ofFn, ← poles_code s a]
  simp [List.mem_filterMap]

theorem before_code (hd : 0 < d) {s : Fin d → ℕ} {a : Fin d → Pole} :
    before p (code s a) = 0 ↔ a ⟨0,hd⟩ = p := by
  have h (u : Word) (q : Pole) (hu : (u.filterMap id).head? = some q) :
      before p u = 0 ↔ q = p := by
    induction u with
    | nil => simp at hu
    | cons b u ih =>
      cases b with
      | none => exact ih hu
      | some b =>
        have he : b = q := by simpa using hu
        subst q
        by_cases hbp : b = p <;> simp [before, hbp]
  apply h
  rw [poles_code, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa)]
  simp

/-- Identify a shuffled word as an actual row, including its weight, depth
and initial pole. The map into the pole alphabet need only be injective. -/
theorem row_of_perm {α : Type*} (ρ : α → Pole) (hρ : Function.Injective ρ)
    (hd : 0 < d) (q : α) (σ : Fin d ≃ α) (s : Composition d n)
    (hw : w.Perm (code s.val (ρ ∘ σ))) (he : EndsY w) (hp : before (ρ q) w = 0) :
    ∃ row : Rows hd q n, code row.2.val (ρ ∘ row.1.val) = w := by
  have hw₁ : depth w = d := (hw.countP_eq Option.isSome).trans (depth_code ..)
  have hw₂ : w.length = n :=
    hw.length_eq.trans ((length_code s.val s.property.1 _).trans s.property.2)
  obtain ⟨t,a,rfl⟩ := exists_code he hw₁ hw₂
  have hc := hw.filterMap id
  rw [poles_code, poles_code] at hc
  have hi := List.nodup_ofFn.mp
    (hc.nodup_iff.mpr (List.nodup_ofFn_ofInjective (hρ.comp σ.injective)))
  have hb (i : Fin d) : ∃ j, ρ (σ j) = a i :=
    List.mem_ofFn.mp (hc.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
  choose b hb using hb
  have hbi : Function.Injective b := by
    intro i j h
    apply hi
    rw [← hb i, ← hb j, h]
  let τ := (Equiv.ofBijective b (Finite.injective_iff_bijective.mp hbi)).trans σ
  have hf : ρ ∘ τ = a := funext hb
  have hτ : τ ⟨0,hd⟩ = q := hρ ((congrFun hf _).trans ((before_code hd).mp hp))
  exact ⟨(⟨τ,hτ⟩, t), congrArg (code t.val) hf⟩

end PolylogDepth.Ratios.Shuffle
