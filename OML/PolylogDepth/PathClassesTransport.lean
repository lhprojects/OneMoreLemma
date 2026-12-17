module

public import OML.PolylogDepth.PathClassesPrimitives
public import OML.PolylogDepth.AbsoluteRay

/-!
# Transport along a piecewise smooth path inside a disk

The local system of primitives gives the integrals starting from any
earlier fixed lower cutoff. This also handles a subpath that crosses
finitely many corners of the chosen representative.
-/

@[expose] public noncomputable section
namespace PolylogDepth.PathClasses
open Logarithms MeasureTheory Metric Set Ratios.Shuffle
open scoped Interval

/-- An interval on which all the required letters are nonsingular. -/
structure Segment (p : PathData) (w : Word) (u r : ℝ) : Prop where
  start : 0 ≤ u
  le : u ≤ r
  stop : r ≤ 1
  safe : ∀ t ∈ Icc u r, regular w (p.γ t)

/-- Initial conditions for the analytic functions at time t. -/
def Matches (p : PathData) (w : Word) (u t : ℝ) (F : Family) : Prop :=
  ∀ v : Word, v ⊆ w → F v (p.γ t) = raw p.γ u v t

variable {p q : PathData} {u u' l r t : ℝ} {w v : Word} {U : Set ℂ} {F : Family}

theorem Segment.restrict (h : Segment p w u r) (hul : u ≤ l) (hlt : l ≤ t) (htr : t ≤ r) :
    Segment p w l t :=
  ⟨h.start.trans hul,hlt,htr.trans h.stop,fun _ hx => h.safe _ (Icc_subset_Icc hul htr hx)⟩

theorem Segment.forms (h : Segment p w u r) (hv : v ⊆ w) : Forms p.γ u r v := by
  intro a ha
  apply form_integrable
  · rw [uIcc_of_le h.le]
    exact Icc_subset_Icc h.start h.stop
  · rw [uIcc_of_le h.le]
    exact fun x hx => h.safe x hx _ (hv ha)

theorem Segment.cont (h : Segment p w u r) : ContinuousOn p.γ (Icc u r) :=
  (path_continuous p).mono (Icc_subset_Icc h.start h.stop)

private theorem pieces (h : Segment p w l r) {G : ℂ → ℂ} {f : ℝ → ℂ}
    (hc : ContinuousOn (G ∘ p.γ) (Icc l r)) (hi : IntervalIntegrable f volume l r)
    (hd : ∀ x ∈ Ioo l r, HasDerivAt p.γ (deriv p.γ x) x →
      HasDerivAt (G ∘ p.γ) (f x) x) :
    (∫ x in l..r, f x) = G (p.γ r) - G (p.γ l) := by
  apply onPieces p h.start h.le h.stop (fun a b => (∫ x in a..b, f x) = G (p.γ b) - G (p.γ a))
  · intro x
    simp
  · intro x y hx hxy hy h₁ h₂
    have i₁ := hi.mono_set (c := l) (d := x)
      (by rw [uIcc_of_le h.le, uIcc_of_le hx]; exact Icc_subset_Icc le_rfl (hxy.trans hy))
    have i₂ := hi.mono_set (c := x) (d := y)
      (by rw [uIcc_of_le h.le, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,h₁,h₂]
    abel
  · intro x y hx hxy hy hs
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
      (hc.mono (Icc_subset_Icc hx hy)) ?_
      (hi.mono_set (by rw [uIcc_of_le h.le, uIcc_of_le hxy.le]; exact Icc_subset_Icc hx hy))
    intro t ht
    exact hd t ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩
      ((hs.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

/-- Once initialized at the beginning of a segment, a solution agrees
with all the path integrals at its other endpoint. -/
theorem Solves.propagate (h : Solves w U F) (hp : Segment p w u r)
    (hul : u ≤ l) (hlr : l ≤ r) (hm : MapsTo p.γ (Icc l r) U) (hi : Matches p w u l F) :
    Matches p w u r F := by
  intro v hv
  suffices ∀ t ∈ Icc l r, F v (p.γ t) = raw p.γ u v t from this r (right_mem_Icc.mpr hlr)
  induction v with
  | nil => exact fun _ ht => h.empty _ (hm ht)
  | cons a v ih =>
    obtain ⟨ha,hv'⟩ := List.cons_subset.mp hv
    let f (x : ℝ) := form p (letterPole a) x * raw p.γ u v x
    have hint : IntervalIntegrable f volume u r :=
      (hp.forms hv a List.mem_cons_self).mul_continuousOn
        (Absolute.raw_cont (hp.forms hv') left_mem_uIcc)
    intro t ht
    have hs := hp.restrict hul ht.1 ht.2
    have ht' := Icc_subset_Icc (le_refl l) ht.2
    have hc : ContinuousOn (F (a :: v) ∘ p.γ) (Icc l t) :=
      (show ContinuousOn (F (a :: v)) U from
        fun z hz => (h.step _ _ hv z hz).continuousAt.continuousWithinAt).comp
          hs.cont (hm.mono ht' Subset.rfl)
    have i₁ : IntervalIntegrable f volume u l :=
      hint.mono_set (by rw [uIcc_of_le hp.le, uIcc_of_le hul]; exact Icc_subset_Icc le_rfl hlr)
    have i₂ : IntervalIntegrable f volume l t :=
      hint.mono_set (by rw [uIcc_of_le hp.le, uIcc_of_le ht.1]; exact Icc_subset_Icc hul ht.2)
    have he : (∫ x in l..t, f x) = F (a :: v) (p.γ t) - F (a :: v) (p.γ l) := by
      refine pieces hs hc i₂ ?_
      intro x hx hγ
      have hx' : x ∈ Icc l r := ht' (Ioo_subset_Icc_self hx)
      have hd := (h.step a v hv _ (hm hx')).comp x hγ
      rw [ih hv' x hx'] at hd
      convert hd using 1
      unfold f form
      ring
    rw [hi _ hv] at he
    change F (a :: v) (p.γ t) = ∫ x in u..t, f x
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,he]
    change _ = raw p.γ u (a :: v) l + _
    abel

theorem raw_self (γ : ℝ → ℂ) (u : ℝ) (w : Word) :
    raw γ u w u = if w = [] then 1 else 0 := by
  cases w <;> simp [raw]

/-- Any two subpaths with the same endpoints in a common disk missing
all their letters yield identical word integrals. -/
theorem raw_eq_in_disk {z : ℂ} {R r' : ℝ}
    (hD : ∀ x ∈ ball z R, regular w x)
    (hp : Segment p w u r) (hq : Segment q w u' r')
    (h₁ : MapsTo p.γ (Icc u r) (ball z R)) (h₂ : MapsTo q.γ (Icc u' r') (ball z R))
    (hstart : p.γ u = q.γ u') (hend : p.γ r = q.γ r') :
    raw p.γ u w r = raw q.γ u' w r' := by
  obtain ⟨F,hF,he⟩ := exists_solution hD (p.γ u) (fun v => raw p.γ u v u) rfl
  have hq₀ : Matches q w u' u' F := by
    intro v hv
    rw [← hstart,he _ hv,raw_self,raw_self]
  rw [← hF.propagate hp le_rfl hp.le h₁ he _ (.refl w),
    ← hF.propagate hq le_rfl hq.le h₂ hq₀ _ (.refl w),hend]

end PolylogDepth.PathClasses
