module

public import OML.PolylogDepth.RadialLimit

/-!
# Iterating the radial expansion (Lemma 1.2)

The path is parametrized by t ↦ b t. A block with positive index s
starts on the inside with one nonzero residue and is followed on the
outside by s − 1 copies of dt/t. All limits at the start are actual
limits for these words.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Topology
variable {d : ℕ} {b : ℂ}

private theorem prepend_block {w : Word} (hb : b ≠ 0) (s : Fin d → ℕ)
    (q : Fin d → ℂ) (hq : ∀ i, ‖q i‖ ≤ 1) (a : Pole) (ha : ‖ratio b a‖ ≤ 1)
    (h : Expansion b w (fun x => (-1 : ℂ)^d * series s q x)) (n : ℕ) :
    Expansion b (List.replicate n none ++ some a :: w)
      (fun x => (-1 : ℂ)^(d+1) * series (Fin.cons (n+1) s) (Fin.cons (ratio b a) q) x) := by
  induction n with
  | zero =>
    apply h.Y a ha
    intro r hr hr'
    rw [← integral_Y hr hr' s q (ratio b a) hq ha, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [pow_succ]
    ring
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply ih.X hb (by simp)
    intro r hr hr'
    have hh : ∀ i, ‖(Fin.cons (ratio b a) q : Fin (d+1) → ℂ) i‖ ≤ 1 := by
      intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hq i
    rw [← integral_X hr hr' s _ (n+1) hh, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_left_comm _ _ _

theorem expansion (hb : b ≠ 0) (s : Fin d → ℕ) (a : Fin d → Pole)
    (hs : ∀ i, 0 < s i) (ha : ∀ i, ‖ratio b (a i)‖ ≤ 1) :
    Expansion b (code s a) (fun x => (-1 : ℂ)^d * series s (ratio b ∘ a) x) := by
  induction d with
  | zero =>
    simp only [code, List.ofFn_zero, List.flatMap_nil, series_nil, pow_zero, mul_one]
    exact expansion_empty _
  | succ d ih =>
    let s' : Fin d → ℕ := fun i => s i.succ
    let a' : Fin d → Pole := fun i => a i.succ
    have H := prepend_block hb s' (ratio b ∘ a') (fun i => ha i.succ) (a 0) (ha 0)
      (ih s' a' (fun i => hs i.succ) (fun i => ha i.succ)) (s 0 - 1)
    have hw : code s a = List.replicate (s 0 - 1) none ++ some (a 0) :: code s' a' := by
      simp only [code, List.ofFn_succ, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, s', a']
    have hv : (Fin.cons (s 0) s' : Fin (d+1) → ℕ) = s := Fin.cons_self_tail s
    have hq : (Fin.cons (ratio b (a 0)) (ratio b ∘ a') : Fin (d+1) → ℂ) = ratio b ∘ a :=
      Fin.cons_self_tail (ratio b ∘ a)
    rw [Nat.sub_add_cancel (hs 0), hv, hq] at H
    rw [hw]
    exact H

theorem initial_limit : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
    .of_forall fun _ => Real.exp_pos _⟩

theorem terminal_limit : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1,
    .of_forall fun _ => sub_lt_self _ (Real.exp_pos _)⟩

/-- Both endpoint limits on the parametrized ray. This works also
when the boundary series is only conditionally convergent. -/
theorem ray_limits (hb : b ≠ 0) {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    {a : Fin (d+1) → Pole} (hs : ∀ i, 0 < s i) (hz : radial z)
    (hc : Converges s z) (hp : ∀ i, ratio b (a i) = prefixProduct z i) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, Tendsto
      (fun t => raw (line b) (Real.exp (-t)) (code s a) r) atTop
      (𝓝 ((-1 : ℂ)^(d+1) * series s (prefixProduct z) r))) ∧
    Tendsto (fun t => (-1 : ℂ)^(d+1) * series s (prefixProduct z) (1 - Real.exp (-t)))
      atTop (𝓝 ((-1 : ℂ)^(d+1) * Li s z)) := by
  have H := expansion hb s a hs (fun i => (hp i).symm ▸ hz i)
  rw [show ratio b ∘ a = prefixProduct z from funext hp] at H
  exact ⟨fun _ hr => (H.limit hr.1 hr.2).comp initial_limit,
    ((abel hz hc).const_mul ((-1 : ℂ)^(d+1))).comp terminal_limit⟩

end PolylogDepth.Radial
