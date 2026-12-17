module

public import OML.PolylogDepth.SpecializationInversion
public import OML.PolylogDepth.PathClasses

/-!
# Changes of branch with both bounds and loops at zero

For the base branch at zero we construct a path which moves out on
the unit ray, waits before reaching any other puncture, and retraces
its way. Both truncated endpoints coincide in a disk of regularity.
Consequently the series is the unit. This proves the zero-endpoint
case of Step 1 of the absolute convergence appendix.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Absolute PathClasses Filter Set Metric Action
open scoped Classical Topology

theorem DepthPolynomial.mem_A {j s d : ℕ} {x : ℂ} (h : DepthPolynomial j s x)
    (hs : s ≤ d) : x ∈ A d j := by
  induction h with
  | scalar h => exact mem_base h
  | coeff hn h =>
    obtain ⟨p, w, hw, rfl, rfl, hx⟩ := h
    exact Absolute.mem_A hw hx hs hn
  | add _ _ h₁ h₂ => exact (A d j).add_mem (h₁ hs) (h₂ hs)
  | mul _ _ h₁ h₂ => exact (A d j).mul_mem (h₁ (by omega)) (h₂ (by omega))

theorem PathFactorization.branch (h : PathFactorization) {p q : PathData} {w : Word}
    (hb : p.b = q.b) (hp : p.allows w) (hq : q.allows w) :
    coefficient p w - coefficient q w ∈ A (depth w) (w.length-1) :=
  (branch_polynomial h hb.symm hq hp (has_coefficient hq) (has_coefficient hp)).mem_A le_rfl

/-- A disk tangent to zero, disjoint from all nonzero marked points. -/
structure Small (S : Finset Pole) (δ : ℝ) : Prop where
  pos : 0 < δ
  half : δ < 1/2
  avoids : ∀ a ∈ S, 2*δ < ‖letterPole (some a)‖

theorem exists_small (S : Finset Pole) : ∃ δ, Small S δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1/4, by constructor <;> norm_num⟩
  | @insert a S _ ih =>
    obtain ⟨δ, h⟩ := ih
    have ha := norm_pos_iff.mpr (Radial.pole_ne a)
    obtain ⟨r, hr, hδ⟩ := exists_between (lt_min h.pos (half_pos ha))
    obtain ⟨hrδ, hra⟩ := lt_min_iff.mp hδ
    refine ⟨r, hr, hrδ.trans h.half, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · linarith
    · exact lt_trans (by linarith) (h.avoids b hb)

variable {S : Finset Pole} {δ : ℝ} {w : Word}

def rayReturn (δ t : ℝ) : ℂ := ((min δ (min t (1-t)) : ℝ) : ℂ)

theorem rayReturn_inside (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rayReturn δ t ∈ ball (δ : ℂ) δ := by
  rw [mem_ball, dist_eq_norm, rayReturn, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_lt]
  have h := lt_min hδ (lt_min ht.1 (sub_pos.mpr ht.2))
  have hl := min_le_left δ (min t (1-t))
  constructor <;> linarith

theorem Small.safe (h : Small S δ) {z : ℂ} (hz : z ∈ ball (δ : ℂ) δ) :
    z ≠ 0 ∧ ∀ a ∈ S, z ≠ letterPole (some a) := by
  rw [mem_ball, dist_eq_norm] at hz
  have he : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  constructor
  · intro h0
    rw [h0, zero_sub, norm_neg, he] at hz
    exact hz.false
  · intro a ha heq
    have hl := norm_le_norm_sub_add z (δ : ℂ)
    have hm := h.avoids a ha
    rw [← heq] at hm
    linarith

theorem Small.outgoing (h : Small S δ) {t : ℝ} (ht : t ≤ δ) : rayReturn δ t = t := by
  have := h.half
  rw [rayReturn, min_eq_left (show t ≤ 1-t by linarith), min_eq_right ht]

theorem Small.incoming (h : Small S δ) {t : ℝ} (ht : 1-δ ≤ t) :
    rayReturn δ t = (1 : ℂ) - t := by
  have := h.half
  rw [rayReturn, min_eq_right (show 1-t ≤ t by linarith),
    min_eq_right (show 1-t ≤ δ by linarith), Complex.ofReal_sub, Complex.ofReal_one]

def returnPath (h : Small S δ) : PathData where
  S := S
  b := 0
  v := 1
  γ := rayReturn δ
  piecewise := by
    refine ⟨3, ![0, δ, 1-δ, 1], ?_, rfl, rfl, ?_⟩
    · have h₀ := h.pos
      have h₁ := h.half
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> simp <;> linarith
    · intro i
      fin_cases i
      · change ContDiffOn ℝ 1 _ (Icc 0 δ)
        exact Complex.ofRealCLM.contDiff.contDiffOn.congr fun _ ht => h.outgoing ht.2
      · change ContDiffOn ℝ 1 _ (Icc δ (1-δ))
        apply (contDiffOn_const (c := (δ : ℂ))).congr
        intro t ht
        rw [rayReturn, min_eq_left (le_min ht.1 (by linarith [ht.2]))]
      · change ContDiffOn ℝ 1 _ (Icc (1-δ) 1)
        have hd : ContDiff ℝ 1 (fun t : ℝ => (1 : ℂ) - t) :=
          contDiff_const.sub Complex.ofRealCLM.contDiff
        exact hd.contDiffOn.congr fun _ ht => h.incoming ht.1
  source := by rw [h.outgoing h.pos.le, Complex.ofReal_zero]
  target := by rw [h.incoming (by linarith [h.pos]), Complex.ofReal_one, sub_self]; simp
  avoids := fun _ ht => h.safe (rayReturn_inside h.pos ht)
  initial := by
    filter_upwards [Ioo_mem_nhdsGT h.pos] with t ht
    exact h.outgoing ht.2.le
  terminal := by
    intro _
    filter_upwards [Ioo_mem_nhdsGT h.pos] with t ht
    rw [h.incoming (by linarith [ht.2])]
    simp [letterPole]

theorem return_truncated (h : Small S δ) (hw : (returnPath h).allows w)
    {t : ℝ} (ht : 0 < t) (htδ : t < δ) :
    raw (returnPath h).γ t w (1-t) = basis [] w := by
  let p := returnPath h
  have hD (z : ℂ) (hz : z ∈ ball (δ : ℂ) δ) : regular w z := by
    intro a ha
    cases a with
    | none => exact (h.safe hz).1
    | some a => exact (h.safe hz).2 a (hw a ha)
  have ht' : t ≤ 1-t := by linarith [h.half]
  have hs : Segment p w t (1-t) :=
    segment_of_allows hw ht ht' (by linarith) (fun _ => by linarith)
  have hs' : Segment p w t t := hs.restrict le_rfl le_rfl ht'
  have hm : MapsTo p.γ (Icc t (1-t)) (ball (δ : ℂ) δ) :=
    fun _ hu => rayReturn_inside h.pos ⟨ht.trans_le hu.1, by linarith [hu.2]⟩
  have he : p.γ (1-t) = p.γ t := by
    change rayReturn δ (1-t) = rayReturn δ t
    rw [h.incoming (by linarith), h.outgoing htδ.le, Complex.ofReal_sub, Complex.ofReal_one,
      sub_sub_cancel]
  exact (raw_eq_in_disk hD hs hs' hm (hm.mono_left (Icc_subset_Icc le_rfl ht')) rfl he).trans
    (raw_self _ _ _)

theorem return_coefficient (h : Small S δ) (hw : (returnPath h).allows w) :
    coefficient (returnPath h) w = basis [] w := by
  have ht := diagonal_accurate hw (Or.inl rfl) (has_coefficient hw)
  refine (ht.congr ?_).unique (Accurate.const _)
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const h.pos] with t ht
  exact return_truncated h hw (Real.exp_pos _) ht

/-- A loop followed by local transport contributes only shorter factors
with the original depth bound. This includes the empty word. -/
theorem PathFactorization.atZero (h : PathFactorization) {p : PathData} (hp : p.allows w)
    (hb : p.b = 0) : coefficient p w ∈ A (depth w) (w.length-1) := by
  obtain ⟨δ, hs⟩ := exists_small p.S
  have hw : (returnPath hs).allows w := hp
  have hd := h.branch (show p.b = (returnPath hs).b from hb) hp hw
  rw [return_coefficient hs hw] at hd
  apply mem_of_sub hd
  unfold basis
  split
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

end PolylogDepth.Specialization
