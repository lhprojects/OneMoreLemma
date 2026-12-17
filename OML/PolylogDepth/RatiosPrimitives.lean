module

public import OML.PolylogDepth.RatiosDisk
public import OML.PolylogDepth.RatiosShuffle
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Independence of the source direction for words ending in Y

For the convergent words in Lemma (words), the absence of a terminal
X lets us remove the singularity at zero at each recursive integration.
The resulting primitive works on the whole open disk. Its value gives
the same inner limit along any two curves meeting at the same point.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Disk
open Filter MeasureTheory Metric Set Topology Shuffle

variable {R : ℝ} {γ : ℝ → ℂ} {w : Word} {F G H : ℂ → ℂ} {a : Option Pole}

private theorem integral_of_primitive (h : Curve R γ)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (he : ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → H z = F z / (z - letterPole a))
    (h₀ : G 0 = 0) (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt G (H z) z)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..r, form γ a x * F (γ x)) = G (γ r) := by
  have hm : MapsTo γ (Icc 0 r) (ball 0 R) :=
    fun _ hx => h.mem ⟨hx.1,hx.2.trans_lt hr.2⟩
  have hi : IntervalIntegrable (fun x => H (γ x) * deriv γ x) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1.le
      ((hH.continuousOn.comp h.smooth.continuous.continuousOn hm).mul
        (h.smooth.continuous_deriv le_rfl).continuousOn)
  have hd : ∀ x ∈ uIcc 0 r, HasDerivAt (G ∘ γ) (H (γ x) * deriv γ x) x := by
    rw [uIcc_of_le hr.1.le]
    exact fun x hx => (hg _ (hm hx)).comp x ((h.smooth.differentiable one_ne_zero) x).hasDerivAt
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [Function.comp_apply, Function.comp_apply, h.zero, h₀, sub_zero] at hi'
  rw [← hi']
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun x hx => ?_
  rw [uIoc_of_le hr.1.le] at hx
  dsimp only [form]
  rw [he _ (hm ⟨hx.1.le,hx.2⟩) (h.ne_zero hx.1)]
  ring

private theorem next_derivative (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (h₀ : a = none → F 0 = 0)
    (ha : ∀ p, a = some p → R ≤ ‖letterPole (some p)‖) :
    ∃ H, DifferentiableOn ℂ H (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → H z = F z / (z - letterPole a) := by
  cases a with
  | none =>
    refine ⟨dslope F 0, (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hF, ?_⟩
    intro z _ hz
    rw [dslope_of_ne _ hz, slope_def_field, h₀ rfl, sub_zero, letterPole]
  | some p =>
    refine ⟨fun z => F z / (z - letterPole (some p)),
      hF.div (differentiableOn_id.sub_const _) ?_, fun _ _ _ => rfl⟩
    intro z hz
    apply sub_ne_zero.mpr
    have hlt : ‖z‖ < R := by simpa [mem_ball] using hz
    exact fun he => hlt.not_ge (he.symm ▸ ha p rfl)

/-- A single holomorphic function gives the source limit for all choices
of source direction within the disk. -/
theorem exists_primitive (hR : 0 < R)
    (hw : ∀ p, some p ∈ w → R ≤ ‖letterPole (some p)‖) (he : EndsY w) :
    ∃ F, DifferentiableOn ℂ F (ball 0 R) ∧ (w ≠ [] → F 0 = 0) ∧
      ∀ γ, Curve R γ → Integral γ w F := by
  induction w with
  | nil =>
    refine ⟨fun _ => 1,differentiableOn_const _,fun h => (h rfl).elim,?_⟩
    intro γ _
    exact ⟨fun _ _ _ => continuousOn_const,fun _ _ => ⟨1,zero_le_one,by intros; simp [raw]⟩,
      fun _ _ => tendsto_const_nhds⟩
  | cons a w ih =>
    have htail : EndsY w := by
      by_cases hw : w = []
      · simp [hw, EndsY]
      · unfold EndsY at he
        rwa [List.getLast?_cons_of_ne_nil hw] at he
    have hx : a = none → w ≠ [] := by rintro rfl rfl; exact he rfl
    have ha (p : Pole) (hp : a = some p) := hw p (List.mem_cons.mpr (.inl hp.symm))
    obtain ⟨F,hF,hF₀,hI⟩ := ih (fun p h => hw p (List.mem_cons_of_mem _ h)) htail
    obtain ⟨H,hH,hh⟩ := next_derivative hR hF (fun e => hF₀ (hx e)) ha
    obtain ⟨G,hG₀,hG⟩ := hH.isExactOn_ball.with_val_at 0 0
    refine ⟨G,fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,fun _ => hG₀,?_⟩
    intro γ hγ
    exact (hI γ hγ).prepend hγ ha hx (integral_of_primitive hγ hH hh hG₀ hG)

/-- Matching the endpoints of two initial pieces suffices for equality
of their limiting coefficients. -/
theorem same_endpoint (hR : 0 < R)
    (hw : ∀ p, some p ∈ w → R ≤ ‖letterPole (some p)‖) (he : EndsY w)
    {η : ℝ → ℂ} (hγ : Curve R γ) (hη : Curve R η)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hm : γ r = η r) {z : ℂ}
    (hz : Tendsto (fun u => raw η u w r) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun u => raw γ u w r) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨F,_,_,h⟩ := exists_primitive hR hw he
  rw [tendsto_nhds_unique hz ((h η hη).limit hr.1 hr.2), ← hm]
  exact (h γ hγ).limit hr.1 hr.2

end PolylogDepth.Ratios.Disk
