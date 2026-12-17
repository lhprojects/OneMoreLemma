module

public import OML.PolylogDepth.Convergence

/-!
# Ordered poles and the open cube

This is the topological step in the proof of Theorem A in Section 4.
First we telescope the ratios of an arbitrary list of nonzero poles.
At endpoint one the map on strictly increasing real poles exceeding one
is a homeomorphism onto the open cube. We then specialize the map to
a single dense list of rational poles, independently of the weight.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios

open Filter Finset Topology
variable {d : ℕ}

section Telescoping
variable {α : Type*}

/-- Consecutive ratios, using b as the initial numerator. -/
def ratios [Div α] (b : α) (a : Fin d → α) (i : Fin d) : α :=
  Fin.cons (α := fun _ => α) b a i.castSucc / a i

@[simp] theorem ratios_zero [Div α] (b : α) (a : Fin (d+1) → α) :
    ratios b a 0 = b / a 0 := by
  simp [ratios]

@[simp] theorem ratios_succ [Div α] (b : α) (a : Fin (d+1) → α) (i : Fin d) :
    ratios b a i.succ = a i.castSucc / a i.succ := by
  rw [ratios, show i.succ.castSucc = i.castSucc.succ by rfl, Fin.cons_succ]

private theorem prod_first [CommMonoid α] (x : Fin (d+1) → α) :
    (∏ j ∈ Iic (0 : Fin (d+1)), x j) = x 0 := by
  rw [show Iic (0 : Fin (d+1)) = {0} from Iic_bot, prod_singleton]

private theorem prod_next [CommMonoid α] (x : Fin (d+1) → α) (i : Fin d) :
    (∏ j ∈ Iic i.succ, x j) = (∏ j ∈ Iic i.castSucc, x j) * x i.succ := by
  have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [he, prod_insert (by simp), mul_comm]

/-- Every prefix telescopes, regardless of the ordering or multiplicities. -/
theorem prefix_ratios [CommGroupWithZero α] (b : α) {a : Fin d → α} (ha : ∀ i, a i ≠ 0)
    (i : Fin d) : (∏ j ∈ Iic i, ratios b a j) = b / a i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    induction i using Fin.induction with
    | zero => rw [prod_first, ratios_zero]
    | succ i ih => rw [prod_next, ih, ratios_succ, div_mul_div_cancel₀ (ha _)]

theorem cast_ratios [DivisionRing α] [CharZero α] (b : ℚ) (a : Fin d → ℚ) :
    (fun i => ((ratios b a i : ℚ) : α)) = ratios (b : α) (fun i => (a i : α)) := by
  funext i
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => cases i using Fin.cases <;> simp

theorem prefixProduct_ratios (b : ℚ) {a : Fin d → ℚ} (ha : ∀ i, a i ≠ 0)
    (i : Fin d) :
    prefixProduct (fun j => ((ratios b a j : ℚ) : ℂ)) i = (b : ℂ) / (a i : ℂ) := by
  rw [cast_ratios]
  exact prefix_ratios (b : ℂ) (a := fun j => (a j : ℂ)) (fun j => by exact_mod_cast ha j) i

/-- For Section 4 the pole list can be in any order. The same estimate
also permits the repetitions used in Section 5. -/
theorem strict_ratios {b : ℚ} (hb : 0 < b) {a : Fin d → ℚ} (ha : ∀ i, b < a i)
    (i : Fin d) : ‖prefixProduct (fun j => ((ratios b a j : ℚ) : ℂ)) i‖ < 1 := by
  have hp (j : Fin d) := hb.trans (ha j)
  rw [prefixProduct_ratios b (fun j => (hp j).ne'), ← Rat.cast_div, Complex.norm_ratCast,
    abs_of_pos (show (0 : ℝ) < ↑(b / a i) by exact_mod_cast div_pos hb (hp i))]
  exact_mod_cast (div_lt_one (hp i)).mpr (ha i)

theorem summable_ratios (s : Fin d → ℕ) {b : ℚ} (hb : 0 < b)
    {a : Fin d → ℚ} (ha : ∀ i, b < a i) :
    Summable (term s (fun j => ((ratios b a j : ℚ) : ℂ))) :=
  summable_strict s (strict_ratios hb ha)

/-- For each summand the ratios telescope to powers indexed by the
successive gaps. -/
theorem term_ratios (s : Fin d → ℕ) (b : ℚ)
    {a : Fin d → ℚ} (ha : ∀ i, a i ≠ 0) (m : Chain d) :
    term s (fun j => ((ratios b a j : ℚ) : ℂ)) m =
      ∏ i, ((b : ℂ) / (a i : ℂ)) ^ gap m i / (index m i : ℂ) ^ s i := by
  rw [term, numerator_eq, prod_div_distrib]
  simp only [prefixProduct_ratios b ha]

/-- An order of nonzero poles is determined by the ratios. -/
theorem ratios_injective [CommGroupWithZero α] (b : α) (hb : b ≠ 0)
    {a c : Fin d → α} (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (h : ratios b a = ratios b c) : a = c := by
  funext i
  have e := prefix_ratios b ha i
  rw [h, prefix_ratios b hc i, div_eq_mul_inv, div_eq_mul_inv] at e
  exact (inv_injective (mul_left_cancel₀ hb e)).symm

end Telescoping

section Geometry
variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Only the increasing order is needed to put the individual arguments
in the open cube. -/
theorem ratios_inside_of_pos {b : α} (hb : 0 < b) {a : Fin d → α}
    (ha : ∀ i, b < a i) (hs : StrictMono a) (i : Fin d) :
    ratios b a i ∈ Set.Ioo 0 1 := by
  have hp (j : Fin d) := hb.trans (ha j)
  refine ⟨?_, (div_lt_one (hp i)).mpr ?_⟩
  · cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      cases i using Fin.cases with
      | zero => rw [ratios_zero]; exact div_pos hb (hp _)
      | succ i => rw [ratios_succ]; exact div_pos (hp _) (hp _)
  · cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      cases i using Fin.cases with
      | zero => exact ha _
      | succ i =>
        rw [show i.succ.castSucc = i.castSucc.succ by rfl, Fin.cons_succ]
        exact hs Fin.castSucc_lt_succ

theorem ratios_inside {a : Fin d → α} (ha : ∀ i, 1 < a i) (hs : StrictMono a) (i : Fin d) :
    ratios 1 a i ∈ Set.Ioo 0 1 :=
  ratios_inside_of_pos zero_lt_one ha hs i

private theorem prefix_inside {z : Fin d → α} (hz : ∀ i, z i ∈ Set.Ioo 0 1) (i : Fin d) :
    (∏ j ∈ Iic i, z j) ∈ Set.Ioo 0 1 := by
  refine ⟨prod_pos fun j _ => (hz j).1, ?_⟩
  simpa only [prod_const_one] using
    prod_lt_prod₀ (s := Iic i) (f := z) (g := fun _ => (1 : α))
      (fun j _ => (hz j).1) (fun j _ => (hz j).2.le) ⟨i, mem_Iic.mpr le_rfl, (hz i).2⟩

/-- The inverse map in the proof of Theorem A. -/
def poles (z : Fin d → α) (i : Fin d) : α := (∏ j ∈ Iic i, z j)⁻¹

theorem poles_gt_one {z : Fin d → α} (hz : ∀ i, z i ∈ Set.Ioo 0 1) (i : Fin d) :
    1 < poles z i :=
  (one_lt_inv₀ (prefix_inside hz i).1).mpr (prefix_inside hz i).2

theorem poles_strictMono {z : Fin d → α} (hz : ∀ i, z i ∈ Set.Ioo 0 1) :
    StrictMono (poles z) := by
  cases d with
  | zero => exact fun {i} => Fin.elim0 i
  | succ d =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply (inv_lt_inv₀ (prefix_inside hz i.castSucc).1 (prefix_inside hz i.succ).1).mpr
    rw [prod_next]
    exact mul_lt_of_lt_one_right (prefix_inside hz i.castSucc).1 (hz i.succ).2

theorem ratios_poles {z : Fin d → α} (hz : ∀ i, z i ∈ Set.Ioo 0 1) :
    ratios 1 (poles z) = z := by
  funext i
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases i using Fin.cases with
    | zero => rw [ratios_zero, poles, prod_first, one_div, inv_inv]
    | succ j =>
      rw [ratios_succ, poles, poles, prod_next, inv_div_inv, mul_div_cancel_left₀ _
        (prefix_inside hz j.castSucc).1.ne']

theorem poles_ratios {a : Fin d → α} (ha : ∀ i, 1 < a i) :
    poles (ratios 1 a) = a := by
  funext i
  rw [poles, prefix_ratios _ (fun j => (zero_lt_one.trans (ha j)).ne'), one_div, inv_inv]

end Geometry

/-- The chamber of increasing real poles with endpoint one. -/
def chamber (d : ℕ) : Set (Fin d → ℝ) := {a | (∀ i, 1 < a i) ∧ StrictMono a}

/-- The real ambient open cube. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, z i ∈ Set.Ioo 0 1}

theorem continuousAt_ratios {a : Fin d → ℝ} (ha : ∀ i, 1 < a i) :
    ContinuousAt (ratios 1) a := by
  apply continuousAt_pi.mpr
  intro i
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hp (j : Fin (d+1)) : a j ≠ 0 := (zero_lt_one.trans (ha j)).ne'
    cases i using Fin.cases with
    | zero =>
      simp only [ratios_zero]
      exact continuousAt_const.div (continuousAt_apply _ _) (hp _)
    | succ i =>
      simp only [ratios_succ]
      exact (continuousAt_apply _ _).div (continuousAt_apply _ _) (hp _)

theorem continuousAt_poles {z : Fin d → ℝ} (hz : z ∈ cube d) : ContinuousAt poles z := by
  apply continuousAt_pi.mpr
  intro i
  have hc : Continuous fun y : Fin d → ℝ => ∏ j ∈ Iic i, y j :=
    continuous_finsetProd (Iic i) fun j _ => continuous_apply j
  exact hc.continuousAt.inv₀ (prefix_inside hz i).1.ne'

/-- The map and its inverse are continuous on the respective domains. -/
def ratiosHomeomorph (d : ℕ) : chamber d ≃ₜ cube d where
  toFun a := ⟨ratios 1 a.val, ratios_inside a.property.1 a.property.2⟩
  invFun z := ⟨poles z.val, poles_gt_one z.property, poles_strictMono z.property⟩
  left_inv a := Subtype.ext (poles_ratios a.property.1)
  right_inv z := Subtype.ext (ratios_poles z.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun a =>
      (continuousAt_ratios a.property.1).comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun z =>
      (continuousAt_poles z.property).comp continuous_subtype_val.continuousAt

/-- Rational tuples obtained by taking all increasing orders in P. -/
def tuples (P : Set ℚ) (d : ℕ) : Set (Fin d → ℚ) :=
  {z | ∃ a : Fin d → ℚ, (∀ i, a i ∈ P) ∧ StrictMono a ∧ ratios 1 a = z}

def realize (q : Fin d → ℚ) : Fin d → ℝ := fun i => (q i : ℝ)

/-- The density of the rational family is measured in real coordinates. -/
structure IsDenseFamily (D : Set (Fin d → ℚ)) : Prop where
  countable : D.Countable
  inside : ∀ z ∈ D, ∀ i, z i ∈ Set.Ioo 0 1
  dense : cube d ⊆ closure (realize '' D)

private theorem increasing_near {a : Fin d → ℝ} (ha : StrictMono a) :
    {b : Fin d → ℝ | StrictMono b} ∈ 𝓝 a := by
  have e : ∀ᶠ b in 𝓝 a, ∀ i j, i < j → b i < b j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have hlt : ∀ᶠ b in 𝓝 a, b i < b j :=
        (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds (ha h)
      exact hlt.mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact e.mono fun _ h _ _ => h _ _

/-- Pick poles in an arbitrary neighborhood in the increasing chamber.
The argument uses density separately for each coordinate. -/
theorem approximate_poles {P : Set ℚ}
    (hD : ∀ x y : ℝ, 1 < x → x < y → ∃ p ∈ P, x < (p : ℝ) ∧ (p : ℝ) < y)
    {a : Fin d → ℝ} (ha : a ∈ chamber d) {U : Set (Fin d → ℝ)} (hU : U ∈ 𝓝 a) :
    ∃ q : Fin d → ℚ, (∀ i, q i ∈ P) ∧ StrictMono q ∧ realize q ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (increasing_near ha.2))
  choose q hq hq' using fun i => hD (a i) (a i + ε) (ha.1 i) (lt_add_of_pos_right _ hε)
  have he : realize q ∈ Metric.ball a ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    rw [realize, Real.dist_eq, abs_of_pos (sub_pos.mpr (hq' i).1)]
    exact sub_lt_iff_lt_add'.mpr (hq' i).2
  obtain ⟨hu, hs⟩ := hb he
  exact ⟨q, hq, fun _ _ h => Rat.cast_lt.mp (hs h), hu⟩

/-- Theorem A uses the same countable dense set for every weight. -/
theorem dense_tuples {P : Set ℚ} (hP : ∀ p ∈ P, 1 < p)
    (hD : ∀ x y : ℝ, 1 < x → x < y → ∃ p ∈ P, x < (p : ℝ) ∧ (p : ℝ) < y)
    (d : ℕ) : IsDenseFamily (tuples P d) := by
  refine ⟨Set.to_countable _, ?_, ?_⟩
  · rintro _ ⟨a, ha, hs, rfl⟩
    exact ratios_inside (fun i => hP _ (ha i)) hs
  · intro z hz
    have ha : poles z ∈ chamber d := ⟨poles_gt_one hz, poles_strictMono hz⟩
    apply mem_closure_iff_nhds.mpr
    intro U hU
    have hp : ratios 1 ⁻¹' U ∈ 𝓝 (poles z) :=
      (continuousAt_ratios ha.1).preimage_mem_nhds (by rw [ratios_poles hz]; exact hU)
    obtain ⟨q, hq, hs, hu⟩ := approximate_poles hD ha hp
    refine ⟨realize (ratios 1 q), ?_, _, ⟨q, hq, hs, rfl⟩, rfl⟩
    unfold realize
    rw [cast_ratios, Rat.cast_one]
    exact hu

theorem cube_open (d : ℕ) : IsOpen (cube d) := by
  apply isOpen_pi_iff'.mpr
  intro z hz
  exact ⟨fun _ => Set.Ioo 0 1, fun i => ⟨isOpen_Ioo, hz i⟩, fun _ h i => h i (Set.mem_univ _)⟩

theorem IsDenseFamily.infinite {D : Set (Fin d → ℚ)} (h : IsDenseFamily D)
    (hd : 0 < d) : D.Infinite := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let x : Fin d → ℝ := fun _ => 1/2
  have hx : x ∈ cube d := fun _ => by norm_num [x]
  intro hf
  have hclosed := (hf.image realize).isClosed
  have hsub := h.dense
  rw [hclosed.closure_eq] at hsub
  exact (infinite_of_mem_nhds x (mem_of_superset ((cube_open d).mem_nhds hx) hsub))
    (hf.image realize)

theorem IsDenseFamily.strict {D : Set (Fin d → ℚ)} (h : IsDenseFamily D)
    {z : Fin d → ℚ} (hz : z ∈ D) (i : Fin d) : ‖prefixProduct (fun j => (z j : ℂ)) i‖ < 1 := by
  have hc (j : Fin d) : ‖(z j : ℂ)‖ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hp : 0 < (z j : ℝ) := by exact_mod_cast (h.inside z hz j).1
    rw [Complex.norm_ratCast, abs_of_pos hp]
    exact ⟨hp, by exact_mod_cast (h.inside z hz j).2⟩
  rw [prefixProduct, norm_prod]
  exact (prefix_inside hc i).2

theorem IsDenseFamily.summable {D : Set (Fin d → ℚ)} (h : IsDenseFamily D)
    (s : Fin d → ℕ) {z : Fin d → ℚ} (hz : z ∈ D) : Summable (term s (fun i => (z i : ℂ))) :=
  summable_strict s (h.strict hz)

end PolylogDepth.Ratios
