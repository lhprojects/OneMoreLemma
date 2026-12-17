import OML.EulerFibonacci.StrictRows
import OML.EulerFibonacci.WeakCutoffs

/-! # The weak numerical value as the sum over coarsenings -/

namespace EulerFibonacci

noncomputable section

open Filter Topology

theorem mem_coarsenFrom_ne_nil {a : ℕ+} {t s : List ℕ+} (h : s ∈ coarsenFrom a t) :
    s ≠ [] := by
  induction t generalizing a s with
  | nil =>
    have := List.mem_singleton.mp h
    subst s
    simp
  | cons b t ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      simp
    · exact ih h

theorem mem_coarsenFrom_weight {a : ℕ+} {t s : List ℕ+} (h : s ∈ coarsenFrom a t) :
    (s.map (fun p : ℕ+ => (p : ℕ))).sum = (a : ℕ) + (t.map (fun p : ℕ+ => (p : ℕ))).sum := by
  induction t generalizing a s with
  | nil =>
    have := List.mem_singleton.mp h
    subst s
    simp
  | cons b t ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      simp only [List.map_cons, List.sum_cons, ih hv]
    · simpa only [PNat.add_coe, List.map_cons, List.sum_cons, Nat.add_assoc] using ih h

/-- At the negative outer argument the weak sum converges, and its limit
is the finite sum of the convergent strict values indexed by coarsenings. -/
theorem tendsto_weakPartialSum_negative (a : ℕ+) (t : List ℕ+) :
    Tendsto (weakPartialSum (-1) (a :: t)) atTop
      (𝓝 ((coarsenFrom a t).map (strictValue (-1))).sum) := by
  have h := tendsto_list_sum_map (coarsenFrom a t)
    (fun s hs => tendsto_strictPartialSum_negative s (mem_coarsenFrom_ne_nil hs))
  exact h.congr (fun n => (weakPartialSum_eq_sum_coarsen (-1) a t n).symm)

theorem weakValue_negative_eq_sum_coarsen (a : ℕ+) (t : List ℕ+) :
    weakValue (-1) (a :: t) = ((coarsenFrom a t).map (strictValue (-1))).sum :=
  (tendsto_weakPartialSum_negative a t).limUnder_eq

/-- The weak negative family belongs to the weight Euler module by
the finite coarsening identity and the strict value dictionary. -/
theorem weakNegativeFamilySpan_le {w : ℕ} (hw : 0 < w) :
    familySpan w .weakNegative ≤ eulerModule w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  have hne : s.val ≠ [] := by
    intro he
    have hs := s.property.1
    simp [he] at hs
    omega
  obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil hne
  have hweight := s.property.1
  rw [h, List.map_cons, List.sum_cons] at hweight
  change weakValue (-1) s.val ∈ eulerModule w
  rw [h, weakValue_negative_eq_sum_coarsen]
  have hm (v : List ℕ+) (hv : v ∈ coarsenFrom a t) : strictValue (-1) v ∈ eulerModule w := by
    have ht := strictValue_negative_mem_eulerModule v (mem_coarsenFrom_ne_nil hv)
    rwa [mem_coarsenFrom_weight hv, hweight] at ht
  generalize he : coarsenFrom a t = l at hm ⊢
  clear he
  induction l with
  | nil => exact zero_mem _
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_mem (hm u List.mem_cons_self) (ih fun v hv => hm v (List.mem_cons_of_mem _ hv))

end

end EulerFibonacci
