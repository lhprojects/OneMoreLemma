module

public import OML.PolylogDepth.OrdinaryEndpoint

/-!
# Shuffle reduction on the real interval

Shuffle off a trailing X, then a leading Y₁. Each equation is solved
over ℚ by dividing by the multiplicity of the target word. The
remaining terms have exactly the original weight and depth.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Absolute Ratios.Shuffle

def StartsWell (w : Word) : Prop := w.head? ≠ some (some 1)

theorem split_leading (w : Word) :
    ∃ (h : ℕ) (u : Word), w = List.replicate h (some 1) ++ u ∧ StartsWell u := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp [StartsWell]⟩
  | cons a t ih =>
    by_cases h : a = some 1
    · obtain ⟨j,u,rfl,hu⟩ := ih
      exact ⟨j+1,u,by simp [h,List.replicate_succ],hu⟩
    · exact ⟨0,a::t,rfl,by simp [StartsWell,h]⟩

theorem leading_multiplicity (u : Word) (hu : StartsWell u) (h : ℕ) :
    ∃ l : List Word, shuffles [some 1] (List.replicate h (some 1) ++ u) =
      List.replicate (h+1) (List.replicate (h+1) (some 1) ++ u) ++ l ∧
      ∀ x ∈ l, ∃ v, StartsWell v ∧ x = List.replicate h (some 1) ++ v := by
  induction h with
  | zero =>
    cases u with
    | nil => exact ⟨[],by simp [shuffles],by simp⟩
    | cons a t =>
      refine ⟨(shuffles [some 1] t).map (a :: ·),by simp [shuffles],?_⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨a::y,by simpa [StartsWell] using hu,rfl⟩
  | succ h ih =>
    obtain ⟨l,hl,hr⟩ := ih
    refine ⟨l.map (some 1 :: ·),?_,?_⟩
    · conv_lhs => rw [List.replicate_succ,List.cons_append,shuffles,shuffles,hl]
      rw [List.map_append,List.map_replicate]
      simp [List.replicate_succ]
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := hr y hy
      exact ⟨v,hv,by simp [List.replicate_succ]⟩

variable {S : Submodule ℚ ℂ} {w : Word}

theorem mem_of_multiple {n : ℕ} (hn : 0 < n) {z : ℂ} (h : n • z ∈ S) : z ∈ S := by
  have he : (n : ℚ) • z = n • z := by simp [Algebra.smul_def]
  rw [← he] at h
  have hh := S.smul_mem (n : ℚ)⁻¹ h
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at hh

theorem sum_values_mem {l : List Word} (h : ∀ t ∈ l, value t ∈ S) :
    (l.map value).sum ∈ S := by
  apply list_sum_mem
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  exact h t ht

theorem leading_reduction (ha : intervalPath.allows w) (he : EndsY w)
    (hb : ∀ t, t.Perm w → StartsWell t → EndsY t → value t ∈ S) : value w ∈ S := by
  suffices hh : ∀ (h : ℕ) (u : Word), StartsWell u →
      (List.replicate h (some 1) ++ u).Perm w → EndsY (List.replicate h (some 1) ++ u) →
      value (List.replicate h (some 1) ++ u) ∈ S by
    obtain ⟨h,u,hw,hu⟩ := split_leading w
    rw [hw]
    exact hh h u hu (hw.symm ▸ List.Perm.refl _) (by rwa [← hw])
  intro h
  induction h with
  | zero =>
    intro u hu hp he
    exact hb _ hp (by simpa using hu) he
  | succ h ih =>
    intro u hu hp hy
    let v := List.replicate h (some (1 : Pole)) ++ u
    have hp' : ([some 1] ++ v).Perm w := by simpa [v,List.replicate_succ] using hp
    have hf : EndsY v := endsY_of_cons (by simpa [v,List.replicate_succ] using hy)
    have hsum : ((shuffles [some 1] v).map value).sum = 0 := by
      exact (shuffle_coefficient (u := [some 1]) (v := v) (allows_perm ha hp')).symm.trans
        (by rw [show coefficient intervalPath [some 1] = 0 from value_Y,zero_mul])
    obtain ⟨l,hl,hr⟩ := leading_multiplicity u hu h
    have hmem : (l.map value).sum ∈ S := by
      apply sum_values_mem
      intro t ht
      have hm : t ∈ shuffles [some 1] v := by
        unfold v
        rw [hl]
        exact List.mem_append_right _ ht
      have hty := endsY_of_mem (by simp [EndsY] : EndsY [some 1]) hf hm
      obtain ⟨z,hz,rfl⟩ := hr t ht
      exact ih z hz ((perm_of_mem hm).trans hp') hty
    unfold v at hsum
    rw [hl,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate] at hsum
    apply mem_of_multiple (Nat.succ_pos h)
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact S.neg_mem hmem

theorem endpoint_reduction (ha : intervalPath.allows w)
    (hb : ∀ t, t.Perm w → StartsWell t → EndsY t → value t ∈ S) : value w ∈ S := by
  suffices hh : ∀ (h : ℕ) (u : Word), EndsY u → (u ++ List.replicate h none).Perm w →
      value (u ++ List.replicate h none) ∈ S by
    obtain ⟨u,h,hw,hu⟩ := split_terminal w
    rw [hw]
    exact hh h u hu (hw.symm ▸ List.Perm.refl _)
  intro h
  induction h with
  | zero =>
    intro u hu hp
    exact leading_reduction (allows_perm ha hp) (by simpa using hu)
      fun t ht => hb t (ht.trans hp)
  | succ h ih =>
    intro u hu hp
    have hp' : ([none] ++ (u ++ List.replicate h none)).Perm w := by
      rw [List.replicate_succ] at hp
      exact (List.perm_cons_append_cons (l₁ := u) (l₂ := List.replicate h none) none
        (.refl _)).trans hp
    have hsum : ((shuffles [none] (u ++ List.replicate h none)).map value).sum = 0 := by
      exact (shuffle_coefficient (u := [none]) (v := u ++ List.replicate h none)
        (allows_perm ha hp')).symm.trans (by rw [show coefficient intervalPath [none] = 0 from value_X,zero_mul])
    obtain ⟨l,hl,hr⟩ := terminal_multiplicity u hu h
    have hmem : (l.map value).sum ∈ S := by
      apply sum_values_mem
      intro t ht
      have hm : t ∈ shuffles [none] (u ++ List.replicate h none) := by
        rw [hl]
        exact List.mem_append_left _ ht
      obtain ⟨z,_,hz,rfl⟩ := hr t ht
      exact ih z hz ((perm_of_mem hm).trans hp')
    rw [hl,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate] at hsum
    apply mem_of_multiple (Nat.succ_pos h)
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact S.neg_mem hmem

end PolylogDepth.Ordinary
