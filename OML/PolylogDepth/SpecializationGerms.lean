module

public import OML.PolylogDepth.SpecializationResidues
public import OML.PolylogDepth.Series
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Complex germs of the rational paths of specialization

For the curves in [Goncharov, §6, pp. 50–53](https://arxiv.org/pdf/math/0202154v2#page=50)
we use the reduced numerator and denominator. In particular evaluation is
only used for a regular germ or away from the finite set of poles.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Polynomial Filter Topology
variable {K : Type} [Field K] [Algebra K ℂ] {f g : RatFunc K} {b : K}

def germValue (f : RatFunc K) (z : ℂ) : ℂ := RatFunc.eval (algebraMap K ℂ) z f

omit [Algebra K ℂ] in
theorem Residue.reduced (h : Residue f 0 b) :
    f.denom.eval 0 ≠ 0 ∧ b * f.denom.eval 0 = f.num.eval 0 := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  have hn : q ≠ 0 := by intro he; simp [he] at hq
  have he := (eq_div_iff (RatFunc.algebraMap_ne_zero hn)).mpr hf
  have hd := (RatFunc.denom_dvd hn).mpr ⟨p, he⟩
  have hm := (RatFunc.num_mul_eq_mul_denom_iff hn).mpr he
  constructor
  · obtain ⟨r, hr⟩ := hd
    intro hz
    exact hq (by rw [hr, eval_mul, hz, zero_mul])
  · apply mul_right_cancel₀ hq
    rw [mul_right_comm, hb, ← eval_mul, ← eval_mul, hm]

theorem eval_at_zero (p : K[X]) :
    aeval (0 : ℂ) p = algebraMap K ℂ (p.eval 0) := by
  simpa only [map_zero, aeval_def] using
    (Polynomial.eval₂_at_apply (p := p) (algebraMap K ℂ) 0)

theorem Residue.analytic (h : Residue f 0 b) :
    AnalyticAt ℂ (germValue f) 0 ∧ germValue f 0 = algebraMap K ℂ b := by
  obtain ⟨hd,hb⟩ := h.reduced
  have hn : aeval (0 : ℂ) f.denom ≠ 0 := by rw [eval_at_zero]; simpa using hd
  change AnalyticAt ℂ (fun z : ℂ => aeval z f.num / aeval z f.denom) 0 ∧
    aeval (0 : ℂ) f.num / aeval (0 : ℂ) f.denom = _
  constructor
  · exact (analyticAt_id.aeval_polynomial _).div (analyticAt_id.aeval_polynomial _) hn
  · rw [div_eq_iff hn, eval_at_zero, eval_at_zero, ← map_mul, hb]

theorem Residue.limit (h : Residue f 0 b) :
    Tendsto (germValue f) (𝓝 0) (𝓝 (algebraMap K ℂ b)) := by
  rw [← h.analytic.2]
  exact h.analytic.1.continuousAt

theorem polynomial_avoids {p : K[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, aeval z p ≠ 0 := by
  classical
  let q := p.map (algebraMap K ℂ)
  have hn : q ≠ 0 := Polynomial.map_ne_zero hp
  have hh : ∀ᶠ z in cofinite, z ∉ q.roots.toFinset :=
    by simp only [eventually_cofinite, not_not]; exact q.roots.toFinset.finite_toSet
  filter_upwards [hh.filter_mono (nhdsNE_le_cofinite 0)] with z hz he
  exact hz (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (by
    rw [IsRoot.def, show q = _ from rfl, eval_map]; exact he)))

theorem germValue.separate (hne : f ≠ g) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, germValue f z ≠ germValue g z := by
  have hn : f.num * g.denom - g.num * f.denom ≠ 0 := by
    intro h
    exact hne (((RatFunc.num_mul_eq_mul_denom_iff g.denom_ne_zero).mp
      (sub_eq_zero.mp h)).trans g.num_div_denom)
  filter_upwards [polynomial_avoids hn, polynomial_avoids f.denom_ne_zero,
    polynomial_avoids g.denom_ne_zero] with z hz hf hg he
  apply hz
  rw [map_sub, map_mul, map_mul, sub_eq_zero]
  exact (div_eq_div_iff hf hg).mp he

/-- All labels are finite and all distinct rational functions stay
distinct on one punctured neighborhood. Repeated labels are allowed. -/
theorem germValue.finite_family (L : List (RatFunc K)) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ f ∈ L, aeval z f.denom ≠ 0 ∧
      ∀ g ∈ L, f ≠ g → germValue f z ≠ germValue g z := by
  apply (eventually_all_finite L.finite_toSet).mpr
  intro f _
  refine (polynomial_avoids f.denom_ne_zero).and ?_
  apply (eventually_all_finite L.finite_toSet).mpr
  intro g _
  by_cases h : f = g
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  exact (separate h).mono fun _ hz _ => hz

/-- For finite endpoints, the poles of dz/(z-c) at infinity are
irrelevant. Condition (98) concerns only the two adjacent forms. -/
def Adjacent (a b y : K) (w : List K) : Prop :=
  algebraMap K ℂ y ≠ algebraMap K ℂ a ∧
  ∀ c ∈ (y :: w).getLast?, algebraMap K ℂ c ≠ algebraMap K ℂ b

theorem adjacent {a b y : K} {w : List K} (h : y ≠ a)
    (hlast : ∀ t ∈ (y :: w).getLast?, t ≠ b) : Adjacent a b y w :=
  ⟨(algebraMap K ℂ).injective.ne h, fun c hc => (algebraMap K ℂ).injective.ne (hlast c hc)⟩

/-- Conditions (98) and (105) for the moving endpoint and forms.
The second endpoint is constant. -/
structure MovingGerms (x : RatFunc K) (a b : K) (ρ : RatFunc K → K)
    (y : RatFunc K) (v : List (RatFunc K)) : Prop where
  start : AnalyticAt ℂ (germValue x) 0 ∧ germValue x 0 = algebraMap K ℂ a
  forms : ∀ t ∈ y :: v, AnalyticAt ℂ (germValue t) 0 ∧
    germValue t 0 = algebraMap K ℂ (ρ t)
  adjacent : Adjacent a b (ρ y) (v.map ρ)
  avoid : ∀ᶠ z : ℂ in 𝓝[≠] 0, germValue x z ≠ algebraMap K ℂ b ∧
    ∀ t ∈ y :: v, germValue t z ≠ germValue x z ∧ germValue t z ≠ algebraMap K ℂ b

theorem moving_germs {x y : RatFunc K} {a b : K} {ρ : RatFunc K → K}
    {v : List (RatFunc K)} (hx : Residue x 0 a) (hab : a ≠ b)
    (hi : ∀ t ∈ y :: v, Residue t 0 (ρ t) ∧ t ≠ x ∧ t ≠ RatFunc.C b)
    (hy : ρ y ≠ a) (hz : ∀ t ∈ (y :: v).getLast?, ρ t ≠ b) :
    MovingGerms x a b ρ y v := by
  refine ⟨hx.analytic, fun t ht => (hi t ht).1.analytic, adjacent hy ?_, ?_⟩
  · intro c hc
    rw [← List.map_cons, List.getLast?_map] at hc
    cases he : (y :: v).getLast? with
    | none => simp [he] at hc
    | some t =>
      simp [he] at hc
      subst c
      exact hz t he
  · have hxb : x ≠ RatFunc.C b := by
      intro he
      exact hab (hx.unique (by rw [he]; exact Residue.constant _ _))
    filter_upwards [germValue.finite_family (x :: RatFunc.C b :: y :: v)] with z h
    have hc : germValue (RatFunc.C b) z = algebraMap K ℂ b := RatFunc.eval_C _ _
    rw [← hc]
    refine ⟨(h x (by simp)).2 _ (by simp) hxb, ?_⟩
    intro t ht
    have ht' := (h t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))).2
    exact ⟨ht' _ (by simp) (hi t ht).2.1, ht' _ (by simp) (hi t ht).2.2⟩

def displace (a u z : ℂ) : ℂ := a + u * z

theorem displace.derivative (a u : ℂ) : HasDerivAt (displace a u) u 0 := by
  unfold displace
  simpa only [mul_one] using (((hasDerivAt_id' (0 : ℂ)).const_mul u).const_add a)

theorem displace.avoid (a c : ℂ) {u : ℂ} (hu : u ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, displace a u z ≠ c := by
  by_cases h : a = c
  · subst c
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => mul_ne_zero hu (show z ≠ 0 from hz) (add_eq_left.mp he)
  · have hn : displace a u 0 ≠ c := by simpa [displace] using h
    exact ((derivative a u).continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds

/-- Independent nonzero vectors in (106) and the punctured neighborhood
on which their simultaneous displacement avoids every fixed pole. -/
structure FixedGerms (a b : ℂ) (w : List ℂ) (u v : ℂ) : Prop where
  left : u ≠ 0 ∧ displace a u 0 = a ∧ HasDerivAt (displace a u) u 0
  right : v ≠ 0 ∧ displace b v 0 = b ∧ HasDerivAt (displace b v) v 0
  avoid : ∀ᶠ z : ℂ in 𝓝[≠] 0, displace a u z ≠ displace b v z ∧
    ∀ t ∈ w, displace a u z ≠ t ∧ displace b v z ≠ t

theorem fixed_germs {a b u v : ℂ} (hab : a ≠ b) (w : List ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    FixedGerms a b w u v := by
  refine ⟨⟨hu, by simp [displace], displace.derivative _ _⟩,
    ⟨hv, by simp [displace], displace.derivative _ _⟩, ?_⟩
  have he := (displace.derivative a u).continuousAt.sub (displace.derivative b v).continuousAt
  have hn : (displace a u - displace b v) 0 ≠ 0 := by simp [displace, sub_ne_zero.mpr hab]
  have h := (he.eventually_ne hn).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (h.mono fun _ hz => sub_ne_zero.mp hz).and ?_
  apply (eventually_all_finite w.finite_toSet).mpr
  exact fun t _ => (displace.avoid a t hu).and (displace.avoid b t hv)

theorem germValue.product (f g : RatFunc K) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, germValue (f*g) z = germValue f z * germValue g z := by
  filter_upwards [polynomial_avoids f.denom_ne_zero,
    polynomial_avoids g.denom_ne_zero] with z hf hg
  exact RatFunc.eval_mul _ _ hf hg

theorem germValue.power (d : ℤ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, germValue ((RatFunc.X : RatFunc K) ^ d) z = z ^ d := by
  have hn (m : ℕ) (z : ℂ) : germValue ((RatFunc.X : RatFunc K) ^ m) z = z ^ m := by
    rw [germValue, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
    simp
  by_cases hd : 0 ≤ d
  · rw [← Int.toNat_of_nonneg hd]; simp only [zpow_natCast]
    exact Eventually.of_forall (hn _)
  let m := (-d).toNat
  have he : d = -(m : ℤ) := by unfold m; omega
  simp only [he, zpow_neg, zpow_natCast]
  filter_upwards [product ((RatFunc.X : RatFunc K) ^ m)⁻¹ (RatFunc.X ^ m)] with z hz
  rw [inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),hn] at hz
  have h1 : germValue (1 : RatFunc K) z = 1 := RatFunc.eval_one _ _
  rw [h1] at hz
  exact eq_inv_of_mul_eq_one_left hz.symm

/-- The uniform coordinate change on a punctured neighborhood for
all labels of a word, allowing negative orders and poles at zero. -/
theorem germValue.rescale (L : List (RatFunc K)) (d : ℤ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, z ^ d ≠ 0 ∧ ∀ t ∈ L,
      aeval z t.denom ≠ 0 ∧ aeval z (RatFunc.X ^ d * t).denom ≠ 0 ∧
      germValue (RatFunc.X ^ d * t) z = z ^ d * germValue t z := by
  refine (Eventually.and ?_ ((eventually_all_finite L.finite_toSet).mpr ?_))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact zpow_ne_zero d (show z ≠ 0 from hz)
  intro t _
  filter_upwards [polynomial_avoids t.denom_ne_zero,
    polynomial_avoids (RatFunc.X ^ d * t).denom_ne_zero,
    product (RatFunc.X ^ d) t, power (K := K) d] with z ha hb he hd
  exact ⟨ha,hb,by rw [he,hd]⟩

end PolylogDepth.Specialization
