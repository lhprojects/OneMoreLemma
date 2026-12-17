module

public import OML.PolylogDepth.Paths
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of one form on a piecewise smooth path

Work first between two ordinary parameters. The derivative of the path
need only exist on the interiors of the given pieces. On each closed
piece, the derivative within that piece supplies a continuous extension
of the integrand used to establish integrability.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Logarithms

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

variable {p : PathData} {u v : ℝ} {a : ℂ}

/-- Glue a statement proved on every smooth subinterval. Cutting the
partition at u and v may create degenerate pieces, covered by refl. -/
theorem onPieces (p : PathData) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (P : ℝ → ℝ → Prop)
    (refl : ∀ x, P x x)
    (join : ∀ x y, u ≤ x → x ≤ y → y ≤ v → P u x → P x y → P u y)
    (piece : ∀ x y, u ≤ x → x < y → y ≤ v → ContDiffOn ℝ 1 p.γ (Icc x y) → P x y) :
    P u v := by
  obtain ⟨n, t, ht, hzero, hone, hs⟩ := p.piecewise
  let c (i : Fin (n+1)) := max u (min v (t i))
  have c1 (i) : u ≤ c i := le_max_left ..
  have c2 (i) : c i ≤ v := max_le huv (min_le_left ..)
  have hc : ∀ i, P u (c i) := by
    intro i
    induction i using Fin.induction with
    | zero => simpa [c, hzero, min_eq_right (hu.trans huv), max_eq_left hu] using refl u
    | succ i ih =>
      have lt := ht (Fin.castSucc_lt_succ (i := i))
      have le : c i.castSucc ≤ c i.succ :=
        max_le_max le_rfl (min_le_min le_rfl lt.le)
      apply join _ _ (c1 _) le (c2 _) ih
      rcases le.eq_or_lt with he | h
      · rw [he]; exact refl _
      apply piece _ _ (c1 _) h (c2 _)
      apply (hs i).mono
      apply Icc_subset_Icc
      · have htv : t i.castSucc ≤ v := by
          by_contra! htv
          have hv' := h.trans_le (c2 i.succ)
          unfold c at hv'
          rw [min_eq_left htv.le] at hv'
          exact hv'.not_ge (le_max_right ..)
        unfold c
        rw [min_eq_right htv]
        exact le_max_right ..
      · have htu : u ≤ t i.succ := by
          by_contra! htu
          have hu' := (c1 i.castSucc).trans_lt h
          exact hu'.not_ge (max_le le_rfl ((min_le_right ..).trans htu.le))
        exact max_le htu (min_le_right ..)
  simpa [c, hone, min_eq_left hv, max_eq_right huv] using hc (Fin.last n)

theorem path_continuous (p : PathData) : ContinuousOn p.γ (Icc 0 1) := by
  apply onPieces p le_rfl zero_le_one le_rfl (fun x y => ContinuousOn p.γ (Icc x y))
  · intro x
    simp
  · intro x y hx hxy _ h₁ h₂
    rw [← Icc_union_Icc_eq_Icc hx hxy]
    exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  · exact fun _ _ _ _ _ h => h.continuousOn

def form (p : PathData) (a : ℂ) (t : ℝ) : ℂ := deriv p.γ t / (p.γ t - a)

def primitive (p : PathData) (a : ℂ) (u v : ℝ) : ℂ := ∫ t in u..v, form p a t

@[simp] theorem primitive_self (p : PathData) (a : ℂ) (u : ℝ) :
    primitive p a u u = 0 := integral_same

theorem form_integrable (hset : [[u, v]] ⊆ Icc (0 : ℝ) 1)
    (ha : ∀ t ∈ [[u, v]], p.γ t ≠ a) :
    IntervalIntegrable (form p a) volume u v := by
  wlog huv : u ≤ v
  · apply IntervalIntegrable.symm
    rw [uIcc_comm] at hset ha
    exact this hset ha (le_of_not_ge huv)
  rw [uIcc_of_le huv] at hset ha
  apply onPieces p (hset (left_mem_Icc.mpr huv)).1 huv (hset (right_mem_Icc.mpr huv)).2
    (fun x y => IntervalIntegrable (form p a) volume x y)
  · exact fun _ => .refl
  · exact fun _ _ _ _ _ hi hj => hi.trans hj
  intro x y hx hxy hy h
  have hc := (h.continuousOn_derivWithin (uniqueDiffOn_Icc hxy) le_rfl).div
    (h.continuousOn.sub continuousOn_const)
    (fun t ht => sub_ne_zero.mpr (ha t (Icc_subset_Icc hx hy ht)))
  rw [← uIcc_of_le hxy.le] at hc
  apply (hc.intervalIntegrable (μ := volume)).congr_uIoo
  rw [uIoo_of_lt hxy]
  intro t ht
  simp only [Pi.div_apply, Pi.sub_apply, form, uIcc_of_le hxy.le, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

theorem primitive_continuous (hi : IntervalIntegrable (form p a) volume u v) :
    ContinuousOn (primitive p a u) [[u, v]] :=
  continuousOn_primitive_interval' hi left_mem_uIcc

/-- Fundamental theorem of calculus with finitely many corners. -/
private theorem pieces_ftc (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (ha : ∀ t ∈ Icc u v, p.γ t ≠ a)
    {F f : ℝ → ℂ} (hF : ContinuousOn F (Icc u v)) (hf : IntervalIntegrable f volume u v)
    (hd : ∀ t ∈ Ioo u v, HasDerivAt p.γ (deriv p.γ t) t →
      HasDerivAt (primitive p a u) (form p a t) t → HasDerivAt F (f t) t) :
    ∫ t in u..v, f t = F v - F u := by
  have hi := form_integrable (p := p) (a := a) (u := u) (v := v)
    (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv) (by rwa [uIcc_of_le huv])
  apply onPieces p hu huv hv (fun x y => ∫ t in x..y, f t = F y - F x)
  · intro x; simp
  · intro x y hx hxy hy h₁ h₂
    have i₁ := hf.mono_set (c := u) (d := x)
      (by rw [uIcc_of_le huv, uIcc_of_le hx]; exact Icc_subset_Icc le_rfl (hxy.trans hy))
    have i₂ := hf.mono_set (c := x) (d := y)
      (by rw [uIcc_of_le huv, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
    rw [← integral_add_adjacent_intervals i₁ i₂, h₁, h₂]
    abel
  intro x y hx hxy hy h
  refine integral_eq_sub_of_hasDerivAt_of_le hxy.le (hF.mono (Icc_subset_Icc hx hy)) ?_
    (hf.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hxy.le]; exact Icc_subset_Icc hx hy))
  intro t ht
  have htu := hx.trans_lt ht.1
  have htv := ht.2.trans_le hy
  have hγ := (h.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  apply hd t ⟨htu, htv⟩ hγ.hasDerivAt
  have hc : ContinuousOn (form p a) (Ioo x y) :=
    ((h.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div
      ((h.continuousOn.mono Ioo_subset_Icc_self).sub continuousOn_const)
      fun s hs => sub_ne_zero.mpr (ha s ⟨hx.trans hs.1.le, hs.2.le.trans hy⟩)
  apply integral_hasDerivAt_right
  · apply hi.mono_set
    rw [uIcc_of_le huv, uIcc_of_le htu.le]
    exact Icc_subset_Icc le_rfl htv.le
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioo t ht
  · exact hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)

/-- Exponentiation recovers the endpoint ratio without choosing a
global branch of the complex logarithm. -/
theorem exp_primitive (hset : [[u, v]] ⊆ Icc (0 : ℝ) 1)
    (ha : ∀ t ∈ [[u, v]], p.γ t ≠ a) :
    Complex.exp (primitive p a u v) = (p.γ v - a) / (p.γ u - a) := by
  wlog huv : u ≤ v
  · have hs : primitive p a u v = -primitive p a v u := integral_symm _ _
    rw [uIcc_comm] at hset ha
    rw [hs, Complex.exp_neg, this hset ha (le_of_not_ge huv), inv_div]
  have hi := form_integrable hset ha
  have hc := (path_continuous p).mono hset
  have hP := primitive_continuous hi
  rw [uIcc_of_le huv] at hset ha hc hP
  let G (t : ℝ) := Complex.exp (-primitive p a u t) * (p.γ t - a)
  have hcG : ContinuousOn G (Icc u v) := hP.neg.cexp.mul (hc.sub continuousOn_const)
  have hG := pieces_ftc (hset (left_mem_Icc.mpr huv)).1 huv (hset (right_mem_Icc.mpr huv)).2
    ha hcG (intervalIntegrable_const (c := (0 : ℂ))) (by
      intro t ht hγ hder
      have hne := sub_ne_zero.mpr (ha t (mem_Icc_of_Ioo ht))
      convert (hder.neg.cexp.mul (hγ.sub_const a)) using 1
      unfold form
      field_simp
      ring)
  have hg : G v = G u := sub_eq_zero.mp (by simpa using hG.symm)
  simp only [G, primitive_self, Complex.exp_zero, Complex.exp_neg, inv_one, one_mul] at hg
  rw [eq_div_iff (sub_ne_zero.mpr (ha u (left_mem_Icc.mpr huv)))]
  rw [← hg, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

/-- Repeated integrals of a single form on a truncated interval give
divided powers. Only ordinary interior parameters are needed. -/
theorem raw_repeat (b : Option Pole) (n : ℕ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (ha : ∀ t ∈ Icc u v, p.γ t ≠ letterPole b) :
    raw p.γ u (List.replicate n b) v =
      (primitive p (letterPole b) u v) ^ n / (n.factorial : ℂ) := by
  induction n generalizing v with
  | zero => simp [raw]
  | succ n ih =>
    let F := primitive p (letterPole b) u
    let D (t : ℝ) := F t ^ (n + 1) / ((n+1).factorial : ℂ)
    let f (t : ℝ) := form p (letterPole b) t * (F t ^ n / (n.factorial : ℂ))
    have hi := form_integrable (p := p) (a := letterPole b) (u := u) (v := v)
      (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv) (by rwa [uIcc_of_le huv])
    have hF : ContinuousOn F [[u, v]] := primitive_continuous hi
    have hf : IntervalIntegrable f volume u v :=
      hi.mul_continuousOn ((hF.pow n).div_const _)
    rw [uIcc_of_le huv] at hF
    have hD : ContinuousOn D (Icc u v) := (hF.pow _).div_const _
    have hftc := pieces_ftc hu huv hv ha hD hf (by
      intro t _ _ hder
      change HasDerivAt F (form p (letterPole b) t) t at hder
      convert (hder.fun_pow (n + 1)).div_const ((n+1).factorial : ℂ) using 1
      unfold f
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      field_simp)
    rw [show D u = 0 by simp [D, F], sub_zero] at hftc
    rw [List.replicate_succ, raw]
    refine Eq.trans ?_ hftc
    apply integral_congr
    rw [uIcc_of_le huv]
    intro t ht
    dsimp only
    rw [ih ht.1 (ht.2.trans hv) (fun s hs => ha s ⟨hs.1, hs.2.trans ht.2⟩)]
    rfl

end PolylogDepth.Logarithms
