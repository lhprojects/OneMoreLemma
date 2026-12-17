module

public import OML.PolylogDepth.SpecializationCorrelators
public import OML.PolylogDepth.SpecializationShuffleBlock

/-!
# Replacing individual labels in the specialization of correlators

We prove the specialization rule of [Lemma `spec`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex)
from the specialization of endpoint-regular integrals, the two shuffle
identities, invariance under rescaling and evaluation of constant families.
The inner labels may include repetitions of the zero function.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization.Replacement
open Finset Function ShuffleBlock
open scoped Classical

variable {T K U V : Type*} {n : ℕ} [Field K]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- View the weight-n integral as a list function. All shuffle terms have
length n, so values at other lengths play no role. -/
def value (π : T → (Fin n → T) → T → U) (x z : T) (w : List T) : U :=
  if h : w.length = n then π x (fun i => w[i.val]'(h.symm ▸ i.isLt)) z else 0

omit [Module ℚ U] in
theorem value_ofFn (π : T → (Fin n → T) → T → U) (x z : T) (w : Fin n → T) :
    value π x z (List.ofFn w) = π x w z := by
  simp [value]

/-- The Hodge inputs at fixed weight greater than one. The endpoint law
uses the conditions (98) and (105) of Goncharov's specialization theorem.
Over K(t), inequality of rational functions means that the labels are
distinct on a punctured neighborhood. -/
structure Laws (π : RatFunc K → (Fin n → RatFunc K) → RatFunc K → U)
    (ι : K → (Fin n → K) → K → V) (sp : U →ₗ[ℚ] V) (hn : 2 ≤ n) : Prop where
  scale (f : Slot n → RatFunc K) (d : ℤ) :
    recursiveCor π (fun i => RatFunc.X ^ d * f i) = recursiveCor π f
  constants (r : Slot n → K) :
    sp (recursiveCor π (fun i => RatFunc.C (r i))) = recursiveCor ι r
  family_shuffle (x z : RatFunc K) (w : List (RatFunc K)) (hw : w.length = n) :
    KillsShuffles (value π x z) w
  point_shuffle (a b : K) (w : List K) (hw : w.length = n) :
    KillsShuffles (value ι a b) w
  endpoint (x : RatFunc K) (a b : K) (ρ : RatFunc K → K) (y : RatFunc K)
      (v : List (RatFunc K)) (hw : (y :: v).length = n)
      (hx : Residue x 0 a) (hab : a ≠ b)
      (hinner : ∀ t ∈ y :: v, Residue t 0 (ρ t) ∧ t ≠ x ∧ t ≠ RatFunc.C b)
      (hfirst : ρ y ≠ a) (hlast : ∀ t ∈ (y :: v).getLast?, ρ t ≠ b) :
    sp (value π x (RatFunc.C b) (y :: v)) = value ι a b ((y :: v).map ρ)

variable {π : RatFunc K → (Fin n → RatFunc K) → RatFunc K → U}
  {ι : K → (Fin n → K) → K → V} {sp : U →ₗ[ℚ] V} {hn : 2 ≤ n}

/-- Remove the first-endpoint restriction, preserving all other
hypotheses under permutations. -/
theorem Laws.integral (h : Laws π ι sp hn)
    (x : RatFunc K) (a b : K) (w : Fin n → RatFunc K) (r : Fin n → K)
    (hx : Residue x 0 a) (hab : a ≠ b) (hw : ∀ i, Residue (w i) 0 (r i))
    (havoid : ∀ i, w i ≠ x) (hb : ∀ i, r i ≠ b) (hp : ∃ i, r i ≠ a) :
    sp (π x w (RatFunc.C b)) = ι a r b := by
  let ρ := fun t : RatFunc K => if h : ∃ c, Residue t 0 c then h.choose else 0
  have he (i : Fin n) : ρ (w i) = r i := by
    have hex : ∃ c, Residue (w i) 0 c := ⟨_, hw i⟩
    exact (dite_eq_left hex).trans (hex.choose_spec.unique (hw i))
  have hm : (List.ofFn w).map ρ = List.ofFn r := by
    rw [List.map_ofFn, show ρ ∘ w = r from funext he]
  have hi (t) (ht : t ∈ List.ofFn w) : Residue t 0 (ρ t) ∧ t ≠ x ∧ ρ t ≠ b := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    rw [he]
    exact ⟨hw i, havoid i, hb i⟩
  have hs : (sp ∘ value π x (RatFunc.C b)) (List.ofFn w) =
      value ι a b ((List.ofFn w).map ρ) := by
    apply specialize ρ a b
    · obtain ⟨i, hi⟩ := hp
      exact ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, by rwa [he]⟩
    · exact fun t ht => (hi t ht).2.2
    · intro u v hu hv huv
      rw [← List.map_map, ← map_list_sum, h.family_shuffle _ _ _ (List.length_ofFn) u v hu hv huv,
        map_zero]
    · exact h.point_shuffle a b _ (by simp)
    · intro y v hv hy hz
      apply h.endpoint _ _ _ _ _ _ (hv.length_eq.trans List.length_ofFn) hx hab _ hy hz
      intro t ht
      obtain ⟨hr, htx, htb⟩ := hi t (hv.subset ht)
      exact ⟨hr, htx, fun e => htb (hr.unique (by rw [e]; exact .constant _ _))⟩
  simpa only [hm, comp_apply, value_ofFn] using hs

/-- The inner letters after rotating the label at j to the front. -/
def inner (f : Slot n → T) (j : Slot n) (i : Fin n) : T := f (i.succ + j)

private theorem inner_ne (j : Slot n) (i : Fin n) : i.succ + j ≠ j := by
  simp

theorem difference {p : T → (Fin n → T) → T → U}
    (hid : CorrelationIdentity p (recursiveCor p))
    (hc : ∀ c, recursiveCor p (fun i => c (i+1)) = recursiveCor p c)
    (f : Slot n → T) (j : Slot n) (b : T) :
    (-1 : ℚ)^(n+1) • p (f j) (inner f j) b =
      recursiveCor p (update f j b) - recursiveCor p f := by
  have h₁ : Fin.cons (α := fun _ => T) (f j) (inner f j) = fun i => f (i+j) := by
    funext i
    cases i using Fin.cases <;> simp [inner]
  have h₂ : Fin.snoc (α := fun _ => T) (inner f j) b =
      fun i : Slot n => update f j b ((i+1)+j) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.coeSucc_eq_succ, inner]
  rw [hid, h₁, h₂, hc (fun i => update f j b (i+j)), cyclic_of_step hc, cyclic_of_step hc]

omit [Field K] in
private theorem inner_proper (r : Slot n → K) (j : Slot n) (hr : ∃ i k, r i ≠ r k) :
    ∃ i, inner r j i ≠ r j := by
  by_contra! h
  have he (k : Slot n) : r k = r j := by
    obtain ⟨i, rfl⟩ := (Equiv.addRight j).surjective k
    change r (i+j) = _
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact h i
  obtain ⟨i, k, hk⟩ := hr
  exact hk ((he i).trans (he k).symm)

private theorem update_distinct (f : Slot n → RatFunc K) (r : Slot n → K) (j : Slot n)
    (b : K) (hd : DistinctOffZero f) (hr : ∀ i, Residue (f i) 0 (r i))
    (hb : ∀ i, r i ≠ b) : DistinctOffZero (update f j (RatFunc.C b)) := by
  have hne (i) : f i ≠ RatFunc.C b := fun e =>
    hb i ((hr i).unique (by rw [e]; exact .constant _ _))
  intro i k he hn
  by_cases hi : i = j
  · subst i
    by_contra hk
    rw [update_self, update_of_ne (Ne.symm hk)] at he
    exact hne _ he.symm
  rw [update_of_ne hi] at he hn
  by_cases hk : k = j
  · subst k
    rw [update_self] at he
    exact (hne _ he).elim
  rw [update_of_ne hk] at he
  exact hd i k he hn

variable [Infinite K]

/-- At each step choose a constant outside the original and current
residues. Outside s all functions have already become constant. -/
theorem Laws.regular (h : Laws π ι sp hn)
    (hf : CorrelationIdentity π (recursiveCor π)) (hi : CorrelationIdentity ι (recursiveCor ι))
    (cf : ∀ c, recursiveCor π (fun i => c (i+1)) = recursiveCor π c)
    (ci : ∀ c, recursiveCor ι (fun i => c (i+1)) = recursiveCor ι c)
    (f : Slot n → RatFunc K) (r : Slot n → K) (hd : DistinctOffZero f)
    (hr : ∀ i, Residue (f i) 0 (r i)) (hp : ∃ i j, r i ≠ r j) :
    sp (recursiveCor π f) = recursiveCor ι r := by
  let original := univ.image r
  suffices aux : ∀ (s : Finset (Slot n)) (g : Slot n → RatFunc K) (a : Slot n → K),
      DistinctOffZero g → (∀ i, Residue (g i) 0 (a i)) → (∃ i j, a i ≠ a j) →
      (∀ i ∉ s, g i = RatFunc.C (a i)) → sp (recursiveCor π g) = recursiveCor ι a by
    exact aux univ f r hd hr hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g a _ _ _ hg
    rw [show g = fun i => RatFunc.C (a i) from funext (fun i => hg i (by simp))]
    exact h.constants a
  | @insert j s _ ih =>
    intro g a hdist hreg hproper hg
    by_cases hz : g j = 0
    · apply ih g a hdist hreg hproper
      intro i his
      by_cases he : i = j
      · subst i
        have ha := (hreg j).unique (by rw [hz]; exact Residue.zero _)
        rw [hz, ha, map_zero]
      exact hg i (by simp [he, his])
    obtain ⟨b, hb⟩ := (original ∪ univ.image a).exists_notMem
    have hnew (i) : a i ≠ b := fun e => hb (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, e⟩))
    have step := h.integral (g j) (a j) b (inner g j) (inner a j) (hreg j) (hnew j)
      (fun i => hreg _) (fun i e => inner_ne j i (hdist _ _ e (fun hzero => hz (e.symm.trans hzero))))
      (fun i => hnew _) (inner_proper a j hproper)
    have nextEq : sp (recursiveCor π (update g j (RatFunc.C b))) =
        recursiveCor ι (update a j b) := by
      apply ih _ _ (update_distinct g a j b hdist hreg hnew)
      · intro i
        by_cases he : i = j
        · subst i
          rw [update_self, update_self]
          exact .constant _ _
        rw [update_of_ne he, update_of_ne he]
        exact hreg i
      · obtain ⟨i, _⟩ := inner_proper a j hproper
        refine ⟨i.succ+j, j, ?_⟩
        rw [update_of_ne (inner_ne j i), update_self]
        exact hnew _
      · intro i his
        by_cases he : i = j
        · subst i
          simp
        rw [update_of_ne he, update_of_ne he]
        exact hg i (by simp [he, his])
    have changeEq := congrArg sp (difference hf cf g j (RatFunc.C b))
    rw [map_smul, step, difference hi ci, map_sub, nextEq] at changeEq
    exact sub_right_inj.mp changeEq.symm

/-- Apply the regular replacement argument after the common rescaling.
The nonzero power of X preserves distinctness off zero. -/
theorem Laws.specializes (h : Laws π ι sp hn)
    (hf : CorrelationIdentity π (recursiveCor π)) (hi : CorrelationIdentity ι (recursiveCor ι))
    (cf : ∀ c, recursiveCor π (fun i => c (i+1)) = recursiveCor π c)
    (ci : ∀ c, recursiveCor ι (fun i => c (i+1)) = recursiveCor ι c) :
    Specializes (recursiveCor π) (recursiveCor ι) sp := by
  intro f d r hd hr hp
  rw [← h.scale f d]
  apply h.regular hf hi cf ci _ r _ hr hp
  intro i j he hnz
  exact hd i j (mul_left_cancel₀ (zpow_ne_zero d RatFunc.X_ne_zero) he)
    (fun e => hnz (by simp [e]))

end PolylogDepth.Specialization.Replacement
