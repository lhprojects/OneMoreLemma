module

public import OML.PolylogDepth.SpecializationScale

/-!
# Realizing the scaling of an arbitrary path

Multiply the original curve by a smooth transition from one to the
inverse endpoint. A second transition, supported after the cut, extends
each initial piece to a smooth curve in the same disk.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Absolute Ratios.Shuffle Ratios.Disk Filter Set Action
open scoped Classical Topology

private theorem turn_before {z : ℂ} {c t : ℝ} (hc : 0 < c) (ht : t ≤ c / 2) :
    turn z c t = 1 := by
  have he : 2 * t / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hc).mpr (by linarith))
  simp [turn, Real.smoothTransition.zero_of_nonpos he]

private theorem turn_after {z : ℂ} {c t : ℝ} (hz : z ≠ 0) (hc : 0 < c) (ht : c ≤ t) :
    turn z c t = z := by
  have he : 1 ≤ 2 * t / c - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  simp [turn, Real.smoothTransition.one_of_one_le he, Complex.exp_log hz]

/-- A bounded smooth nonvanishing factor times the parameter can be
extended past a sufficiently small cut without leaving the disk. -/
private theorem extend_initial {R M c : ℝ} (hc : Inside c) (hM : 0 < M)
    (hs : M * (2 * c) < R) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hn : ∀ t, f t ≠ 0) (hb : ∀ t, ‖f t‖ ≤ M) :
    ∃ γ, Curve R γ ∧ EqOn γ (fun t => f t * (t : ℂ)) (Icc 0 c) := by
  let g := turn (c : ℂ) (2 * c)
  have hg : ContDiff ℝ 1 g := turn_smooth _ _
  have hp : 0 < 2 * c := by linarith [hc.1]
  have hne := Complex.ofReal_ne_zero.mpr hc.1.ne'
  refine ⟨fun t => f t * g t * (t : ℂ), ⟨(hf.mul hg).mul Complex.ofRealCLM.contDiff,
    ⟨fun t => f t * g t, (hf.mul hg).continuous,
      fun t => mul_ne_zero (hn t) (Complex.exp_ne_zero _), fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro t ht
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul (hb t) ?_ (mul_nonneg (norm_nonneg _) ht.1) hM.le) hs
    rcases le_or_gt (2 * c) t with he | he
    · rw [show g t = (c : ℂ) from turn_after hne hp he, Complex.norm_real,
        Real.norm_of_nonneg hc.1.le]
      exact (mul_le_of_le_one_right hc.1.le ht.2.le).trans (by linarith [hc.1])
    · have h : ‖g t‖ ≤ 1 := by
        simpa [Real.norm_of_nonneg hc.1.le, max_eq_left hc.2.le] using turn_norm hne (2*c) t
      exact (mul_le_of_le_one_left ht.1 h).trans he.le
  · intro t ht
    dsimp only
    rw [show g t = 1 from turn_before hp (by linarith [ht.2]), mul_one]

private theorem common_radius (S : Finset Pole) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ S, R ≤ ‖letterPole (some a)‖ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨R, hR, h⟩ := ih
    refine ⟨min R ‖letterPole (some a)‖, lt_min hR (norm_pos_iff.mpr (Radial.pole_ne a)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h x hx)

variable {p : PathData} {b : Pole} {w : Word}

private theorem scaled_puncture (hb : p.b = (b : k)) :
    p.puncture ↔ ((1 : k) = 0 ∨ ∃ a ∈ p.S.image (· / b), (a : k) = 1) := by
  rw [PathData.puncture, hb]
  constructor
  · rintro (he | ⟨a, ha, he⟩)
    · exact (b.ne_zero he).elim
    · have h : a = b := Units.ext he
      exact Or.inr ⟨a / b, Finset.mem_image_of_mem _ ha, by simp [h]⟩
  · rintro (he | ⟨a, ha, he⟩)
    · exact (one_ne_zero he).elim
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have h : x / b = 1 := Units.ext he
    exact Or.inr ⟨x, hx, congrArg Units.val (div_eq_one.mp h)⟩

private theorem scaled_allows (b : Pole) (hp : p.allows w) :
    ∀ a, some a ∈ scale b w → a ∈ p.S.image (· / b) := by
  intro a ha
  obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
  cases x with
  | none => contradiction
  | some x =>
    change some (x / b) = some a at he
    rw [← Option.some.inj he]
    exact Finset.mem_image_of_mem _ (hp x hx)

/-- One adjusted path works simultaneously for every word on the given alphabet. -/
theorem exists_scaling (hb : p.b = (b : k)) :
    ∃ q : PathData, ∀ w : Word, p.allows w → Nonempty (Scaling p q b w) := by
  obtain ⟨R, hR, hS⟩ := common_radius (p.S.image (· / b))
  let M := max 1 ‖multiplier b‖
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  obtain ⟨ε, hε, hinit⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp p.initial
  obtain ⟨c, hc, hsmall⟩ := exists_cutoff (multiplier_ne b)
    (lt_min hε (half_pos (div_pos hR hM)))
  have hi : Inside c := ⟨hc.pos, hc.lt_one⟩
  have hs : M * (2 * c) < R := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (by linarith [(lt_min_iff.mp hsmall).2])
  have hstart : EqOn p.γ (fun t => (t : ℂ)) (Icc 0 c) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simp [p.source]
    · exact hinit ⟨he, ht.2.trans (lt_min_iff.mp hsmall).1.le⟩
  let f := turn (multiplier b) c
  have hf : ContDiff ℝ 1 f := turn_smooth _ _
  have hn : ∀ t, f t ≠ 0 := fun _ => Complex.exp_ne_zero _
  have htail : ∀ t, c ≤ t → f t = multiplier b :=
    fun _ ht => turn_after (multiplier_ne b) hc.pos ht
  obtain ⟨γ, hγ, heγ⟩ := extend_initial hi hM hs (fun _ => multiplier b) contDiff_const
    (fun _ => multiplier_ne b) (fun _ => le_max_right _ _)
  obtain ⟨η, hη, heη⟩ := extend_initial hi hM hs f hf hn (turn_norm (multiplier_ne b) c)
  have he : multiplier b * (p.b : ℂ) = 1 := by
    rw [hb]
    exact inv_mul_cancel₀ (Radial.pole_ne b)
  have hp := scaled_puncture hb
  let q : PathData := {
    S := p.S.image (· / b)
    b := 1
    v := p.v / b
    γ := fun t => f t * p.γ t
    piecewise := by
      obtain ⟨n,t,ht,h₀,h₁,h⟩ := p.piecewise
      exact ⟨n,t,ht,h₀,h₁, fun i => hf.contDiffOn.mul (h i)⟩
    source := by simp [p.source]
    target := by rw [htail _ hc.lt_one.le, p.target, he]; simp
    avoids := by
      intro t ht
      refine ⟨mul_ne_zero (hn _) (p.avoids t ht).1, ?_⟩
      intro a ha
      rcases le_or_gt c t with h | h
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        rw [htail _ h, show letterPole (some (x / b)) = _ from scale_letter b (some x)]
        exact fun e => (p.avoids t ht).2 x hx (mul_left_cancel₀ (multiplier_ne b) e)
      · have ht' : t ∈ Icc 0 c := ⟨ht.1.le, h.le⟩
        rw [show f t * p.γ t = η t from (congrArg (f t * ·) (hstart ht')).trans (heη ht').symm]
        exact hη.ne_pole (hS a ha) ⟨ht.1.le, ht.2⟩
    initial := by
      filter_upwards [p.initial, Ioo_mem_nhdsGT (half_pos hc.pos)] with t ht ht'
      rw [show f t = 1 from turn_before hc.pos ht'.2.le, ht, one_mul]
    terminal := by
      intro h
      filter_upwards [p.terminal (hp.mpr h), Ioo_mem_nhdsGT (sub_pos.mpr hc.lt_one)] with t ht ht'
      rw [htail _ (by linarith [ht'.2]), ht, mul_add, he,
        show letterPole (some (p.v / b)) = _ from scale_letter b (some p.v)]
      change (1 : ℂ) + _ = 1 + _
      ring
  }
  refine ⟨q, fun w hw => ⟨⟨c, hi, scaled_allows b hw, rfl, hp, ?_, R, hR,
    fun a ha => hS a (scaled_allows b hw a ha), γ, η, hγ, hη, ?_, ?_⟩⟩⟩
  · intro t ht
    exact congrArg (· * p.γ t) (htail t ht.1)
  · intro t ht
    exact (heγ ht).trans (congrArg (multiplier b * ·) (hstart ht).symm)
  · intro t ht
    exact (heη ht).trans (congrArg (f t * ·) (hstart ht).symm)

/-- For words ending in Y the adjusted branch has exactly the original coefficient. -/
theorem scaled_branch (hb : p.b = (b : k)) :
    ∃ q : PathData, q.b = 1 ∧ ∀ w : Word, p.allows w →
      q.allows (scale b w) ∧ (EndsY w → coefficient q (scale b w) = coefficient p w) := by
  obtain ⟨q, hq⟩ := exists_scaling hb
  obtain ⟨h⟩ := hq [] (by simp [PathData.allows])
  refine ⟨q, h.endpoint, fun w hw => ?_⟩
  obtain ⟨h'⟩ := hq w hw
  exact ⟨h'.allows, h'.coefficient_eq hw⟩

/-- Normalization to any branch at one requires only path factorization. -/
theorem normalize_nonzero (paths : PathFactorization) (hb : p.b = (b : k))
    (hp : p.allows w) (he : EndsY w) {r : PathData} (hr : r.b = 1)
    (ha : r.allows (scale b w)) :
    coefficient p w - coefficient r (scale b w) ∈ A (depth w) (w.length-1) := by
  obtain ⟨q,hq⟩ := exists_scaling hb
  obtain ⟨h⟩ := hq w hp
  exact h.normalize paths hp he hr ha

end PolylogDepth.Specialization
