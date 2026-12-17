module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Products at algebraic labels (label `hopf`)

We use the convolution of linear maps on a commutative rational bialgebra.
The proof only needs the counit and coproduct from the Hopf structure.
The filtration used below consists of the sums of homogeneous pieces up
to a given weight. It need not have finite-dimensional pieces.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Hopf

open Polynomial Coalgebra Bialgebra WithConv
open scoped TensorProduct

section Interpolation

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Over any rational algebra the difference between distinct natural
numbers is a unit. Consequently a polynomial is determined by its values
at the natural numbers, even when the algebra has zero divisors. -/
private theorem zero_of_nat_tail (p : A[X]) (k : ℕ)
    (h : ∀ n : ℕ, k ≤ n → p.eval (n : A) = 0) : p = 0 := by
  nontriviality A
  by_contra hp
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (k : A) from h k le_rfl)
  have hn : q ≠ 0 := by
    intro he
    exact hp (by rw [hq, he, mul_zero])
  have hd : q.natDegree < p.natDegree := by
    have hc : (X - C (k : A)).leadingCoeff * q.leadingCoeff ≠ 0 := by
      rwa [(monic_X_sub_C _).leadingCoeff, one_mul, Ne, leadingCoeff_eq_zero]
    rw [hq, natDegree_mul' hc, natDegree_X_sub_C]
    omega
  apply hn
  apply zero_of_nat_tail q (k+1)
  intro n hkn
  have he := h n (by omega)
  rw [hq, eval_mul, eval_sub, eval_X, eval_C] at he
  have hu : IsUnit ((n : A) - k) := by
    have hQ : IsUnit ((n : ℚ) - k) :=
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hkn))
    simpa using hQ.map (algebraMap ℚ A)
  exact hu.mul_right_eq_zero.mp he
termination_by p.natDegree

private theorem eq_of_nat_eval {p q : A[X]} (h : ∀ n : ℕ, p.eval (n : A) = q.eval (n : A)) :
    p = q := by
  apply sub_eq_zero.mp
  exact zero_of_nat_tail _ 0 fun n _ => by rw [eval_sub, h n, sub_self]

/-- The binomial polynomial in the convolution parameter. -/
def binom (A : Type*) [CommRing A] [Algebra ℚ A] (m : ℕ) : A[X] :=
  C (algebraMap ℚ A (m.factorial : ℚ)⁻¹) * descPochhammer A m

private theorem eval_binom (m n : ℕ) :
    (binom A m).eval (n : A) = (n.choose m : A) := by
  have h : algebraMap ℚ A (m.factorial : ℚ)⁻¹ * (m.factorial : A) = 1 := by
    have he := congrArg (algebraMap ℚ A) (inv_mul_cancel₀
      (show (m.factorial : ℚ) ≠ 0 by exact_mod_cast m.factorial_ne_zero))
    rw [map_mul, map_one, map_natCast] at he
    exact he
  rw [binom, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, h, one_mul]

omit [Algebra ℚ A] in
private theorem desc_eval_neg_one (m : ℕ) :
    (descPochhammer A m).eval (-1) = (-1 : A)^m * ↑m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast,
      ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem coeff_binom (m : ℕ) :
    (binom A (m+1)).coeff 1 = algebraMap ℚ A ((-1 : ℚ)^m / (m+1)) := by
  rw [binom, coeff_C_mul, descPochhammer_succ_left, coeff_X_mul _ 0,
    coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_one,
    zero_sub, desc_eval_neg_one]
  have h : (((m+1).factorial : ℚ)⁻¹ * ((-1 : ℚ)^m * m.factorial)) =
      (-1 : ℚ)^m / (m+1) := by
    rw [Nat.factorial_succ]
    push_cast
    have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    field_simp
  rw [← h, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]

omit [Algebra ℚ A] in
private theorem coeff_first_mul (p q : A[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]
  rfl

end Interpolation

variable {A H : Type*} [CommRing A] [Bialgebra ℚ A] [CommRing H] [Bialgebra ℚ H]

/-- The properties of the weight filtration of a connected graded
bialgebra used in the proof. A cut of a word of weight at most d gives
a pair of words of total weight at most d. -/
structure CutFiltration (A : Type*) [CommRing A] [Bialgebra ℚ A] where
  F : ℕ → Submodule ℚ A
  exhaustive : ∀ x : A, ∃ d, x ∈ F d
  connected : ∀ x ∈ F 0, ∃ r : ℚ, x = algebraMap ℚ A r
  cuts : ∀ (d : ℕ) (x : A), x ∈ F d → comul (R := ℚ) x ∈
    Submodule.span ℚ {t | ∃ (a b : ℕ) (u v : A), a + b ≤ d ∧
      u ∈ F a ∧ v ∈ F b ∧ t = u ⊗ₜ[ℚ] v}

/-- Cumulative weights from homogeneous pieces. -/
def through (G : ℕ → Submodule ℚ A) (d : ℕ) : Submodule ℚ A := ⨆ j ≤ d, G j

theorem le_through (G : ℕ → Submodule ℚ A) {j d : ℕ} (h : j ≤ d) :
    G j ≤ through G d := le_iSup_of_le j (le_iSup_of_le h le_rfl)

/-- Construct the filtration from homogeneous pieces, with the usual
graded coproduct. Directness of their sum is unnecessary. -/
def ofGrading (G : ℕ → Submodule ℚ A) (hG : (⨆ j, G j) = ⊤)
    (h0 : ∀ x ∈ G 0, ∃ r : ℚ, x = algebraMap ℚ A r)
    (hcut : ∀ (d : ℕ) (x : A), x ∈ G d → comul (R := ℚ) x ∈
      Submodule.span ℚ {t | ∃ (a b : ℕ) (u v : A), a + b = d ∧
        u ∈ G a ∧ v ∈ G b ∧ t = u ⊗ₜ[ℚ] v}) : CutFiltration A where
  F := through G
  exhaustive x := by
    have hm : Monotone (through G) := by
      intro i j hij
      exact iSup_le fun a => iSup_le fun h => le_through G (h.trans hij)
    apply (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    have he : (⨆ d, through G d) = ⊤ := by
      apply top_unique
      rw [← hG]
      exact iSup_le fun i => le_iSup_of_le i (le_through G le_rfl)
    rw [he]
    exact Submodule.mem_top
  connected x hx := by
    have hle : through G 0 ≤ G 0 :=
      iSup_le fun j => iSup_le fun h => le_of_eq (congrArg G (Nat.eq_zero_of_le_zero h))
    exact h0 x (hle hx)
  cuts d := by
    let T := Submodule.span ℚ {t | ∃ (a b : ℕ) (u v : A), a + b ≤ d ∧
      u ∈ through G a ∧ v ∈ through G b ∧ t = u ⊗ₜ[ℚ] v}
    suffices h : through G d ≤ T.comap (comul (R := ℚ)) from fun _ hx => h hx
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    apply Submodule.mem_comap.mpr
    refine Submodule.span_mono ?_ (hcut j x hx)
    rintro _ ⟨a, b, u, v, rfl, hu, hv, rfl⟩
    exact ⟨a, b, u, v, hj, le_through G le_rfl hu, le_through G le_rfl hv, rfl⟩

/-- The augmentation ideal. -/
def positive (A : Type*) [CommRing A] [Bialgebra ℚ A] : Ideal A :=
  RingHom.ker (counitAlgHom ℚ A)

theorem mem_positive {x : A} : x ∈ positive A ↔ counit (R := ℚ) x = 0 :=
  RingHom.mem_ker

/-- The reduced identity id - ηε in the convolution ring. -/
def reduced (A : Type*) [CommRing A] [Bialgebra ℚ A] : WithConv (A →ₗ[ℚ] A) :=
  toConv LinearMap.id - 1

theorem reduced_apply (x : A) :
    reduced A x = x - algebraMap ℚ A (counit (R := ℚ) x) := rfl

theorem reduced_positive (x : A) : reduced A x ∈ positive A := by
  rw [mem_positive, reduced_apply, map_sub, counit_algebraMap, sub_self]

/-- Local nilpotence in the convolution ring uses only weight on cuts. -/
theorem reduced_pow_zero (W : CutFiltration A) {m d : ℕ} {x : A}
    (hx : x ∈ W.F d) (hm : d < m) : (reduced A ^ m) x = 0 := by
  induction m generalizing d x with
  | zero => omega
  | succ m ih =>
    let T := LinearMap.mul' ℚ A ∘ₗ TensorProduct.map (reduced A ^ m).ofConv (reduced A).ofConv
    rw [pow_succ]
    change T (comul (R := ℚ) x) = 0
    apply LinearMap.mem_ker.mp
    refine Submodule.span_le.mpr ?_ (W.cuts d x hx)
    rintro _ ⟨a, b, u, v, hab, ha, hb, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [show T (u ⊗ₜ[ℚ] v) = (reduced A ^ m) u * reduced A v by
      simp only [T, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]]
    by_cases h : b = 0
    · subst b
      obtain ⟨r, hr⟩ := W.connected _ hb
      rw [hr, reduced_apply, counit_algebraMap, sub_self, mul_zero]
    · rw [ih ha (by omega), zero_mul]

theorem reduced_pow_positive (x : A) (m : ℕ) :
    (reduced A ^ (m+1)) x ∈ positive A := by
  rw [pow_succ, (ℛ ℚ x).convMul_apply]
  exact Submodule.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (reduced_positive _)

theorem higher_powers (x : A) (m : ℕ) :
    (reduced A ^ (m+2)) x ∈ (positive A)^2 := by
  rw [pow_succ (reduced A) (m+1), (ℛ ℚ x).convMul_apply, pow_two]
  exact Submodule.sum_mem _ fun _ _ => Ideal.mul_mem_mul (reduced_pow_positive _ _) (reduced_positive _)

/-- Integer convolution powers of the identity are algebra maps. -/
def adams (n : ℕ) : A →ₐ[ℚ] A := (toConv (AlgHom.id ℚ A) ^ n).ofConv

theorem adams_zero (x : A) :
    adams 0 x = algebraMap ℚ A (counit (R := ℚ) x) := by
  rw [adams, pow_zero, AlgHom.convOne_apply]

theorem adams_natural (ι : A →ₐc[ℚ] H) (n : ℕ) :
    (ι : A →ₐ[ℚ] H).comp (adams n) = (adams n).comp (ι : A →ₐ[ℚ] H) := by
  unfold adams
  induction n with
  | zero =>
    apply AlgHom.ext
    intro x
    change ι (adams 0 x) = adams 0 (ι x)
    rw [adams_zero, adams_zero, CoalgHomClass.counit_comp_apply]
    exact (ι : A →ₐ[ℚ] H).commutes _
  | succ n ih =>
    rw [pow_succ, pow_succ, AlgHom.comp_convMul_distrib,
      AlgHom.convMul_comp_bialgHom_distrib, ih]
    rfl

theorem adams_expansion (n : ℕ) (x : A) :
    adams n x = ∑ m ∈ Finset.range (n+1), (n.choose m : A) * (reduced A ^ m) x := by
  have he : toConv (adams n : A →ₐ[ℚ] A).toLinearMap = (reduced A + 1)^n := by
    rw [reduced, sub_add_cancel]
    exact AlgHom.toLinearMap_convPow (toConv (AlgHom.id ℚ A)) n
  change (toConv (adams n : A →ₐ[ℚ] A).toLinearMap) x = _
  rw [he, (Commute.one_right _).add_pow, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, ofConv_smul,
    LinearMap.smul_apply, nsmul_eq_mul]

/-- The binomial polynomial in each finite weight range. -/
def interpolation (d : ℕ) (x : A) : A[X] :=
  ∑ m ∈ Finset.range (d+1), binom A m * C ((reduced A ^ m) x)

theorem eval_interpolation (W : CutFiltration A) {x : A} {d : ℕ}
    (hx : x ∈ W.F d) (n : ℕ) : (interpolation d x).eval (n : A) = adams n x := by
  rw [interpolation, eval_finsetSum, adams_expansion]
  simp only [eval_mul, eval_C, eval_binom]
  rcases le_total d n with h | h
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro m _ hm
    rw [Finset.mem_range] at hm
    rw [reduced_pow_zero W hx (by omega), mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro m _ hm
    rw [Finset.mem_range] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- Its value is independent of the weight bound by polynomial uniqueness. -/
def powerPolynomial (W : CutFiltration A) (x : A) : A[X] :=
  interpolation (W.exhaustive x).choose x

theorem eval_power (W : CutFiltration A) (x : A) (n : ℕ) :
    (powerPolynomial W x).eval (n : A) = adams n x :=
  eval_interpolation W (W.exhaustive x).choose_spec n

theorem power_add (W : CutFiltration A) (x y : A) :
    powerPolynomial W (x+y) = powerPolynomial W x + powerPolynomial W y := by
  apply eq_of_nat_eval
  intro n
  rw [eval_add, eval_power, eval_power, eval_power, map_add]

theorem power_mul (W : CutFiltration A) (x y : A) :
    powerPolynomial W (x*y) = powerPolynomial W x * powerPolynomial W y := by
  apply eq_of_nat_eval
  intro n
  rw [eval_mul, eval_power, eval_power, eval_power, map_mul]

theorem power_natural (W : CutFiltration A) (V : CutFiltration H) (ι : A →ₐc[ℚ] H) (x : A) :
    (powerPolynomial W x).map (ι : A →+* H) = powerPolynomial V (ι x) := by
  apply eq_of_nat_eval
  intro n
  rw [eval_natCast_map, eval_power, eval_power]
  exact AlgHom.congr_fun (adams_natural ι n) x

theorem power_constant (W : CutFiltration A) (x : A) :
    (powerPolynomial W x).coeff 0 = algebraMap ℚ A (counit (R := ℚ) x) := by
  rw [coeff_zero_eq_eval_zero, ← Nat.cast_zero (R := A), eval_power, adams_zero]

/-- Differentiation at zero is extraction of the linear coefficient.
The next theorem identifies it with the convolution logarithm. -/
def e (W : CutFiltration A) (x : A) : A := (powerPolynomial W x).coeff 1

theorem convolution_log (W : CutFiltration A) {x : A} {d : ℕ} (hx : x ∈ W.F d) :
    e W x = ∑ m ∈ Finset.range d, ((-1 : ℚ)^m / (m+1)) • (reduced A ^ (m+1)) x := by
  have h : powerPolynomial W x = interpolation d x := by
    apply eq_of_nat_eval
    intro n
    rw [eval_power, eval_interpolation W hx]
  rw [e, h, interpolation, finsetSum_coeff, Finset.sum_range_succ']
  simp only [coeff_mul_C, coeff_binom, Algebra.smul_def]
  simp [binom, coeff_one]

theorem e_natural (W : CutFiltration A) (V : CutFiltration H) (ι : A →ₐc[ℚ] H) (x : A) :
    ι (e W x) = e V (ι x) := by
  unfold e
  rw [← power_natural W V ι x, coeff_map]
  rfl

theorem e_add (W : CutFiltration A) (x y : A) :
    e W (x+y) = e W x + e W y := by
  rw [e, power_add, coeff_add]
  rfl

theorem e_product (W : CutFiltration A) (x y : A) :
    e W (x*y) = algebraMap ℚ A (counit (R := ℚ) x) * e W y +
      e W x * algebraMap ℚ A (counit (R := ℚ) y) := by
  rw [e, power_mul, coeff_first_mul, power_constant, power_constant]
  rfl

theorem e_square (W : CutFiltration A) {x : A} (hx : x ∈ (positive A)^2) :
    e W x = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [e_product, mem_positive.mp ha, mem_positive.mp hb, map_zero, zero_mul,
      mul_zero, add_zero]
  · intro a b ha hb
    rw [e_add, ha, hb, add_zero]

theorem e_mod_square (W : CutFiltration A) {x : A} (hx : x ∈ positive A) :
    e W x - x ∈ (positive A)^2 := by
  obtain ⟨d, hd⟩ := W.exhaustive x
  rw [convolution_log W hd]
  cases d with
  | zero =>
    have he := reduced_pow_zero W hd (Nat.zero_lt_one)
    rw [pow_one, reduced_apply, mem_positive.mp hx, map_zero, sub_zero] at he
    rw [Finset.sum_range_zero, he, sub_zero]
    exact zero_mem _
  | succ d =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_smul, pow_one,
      reduced_apply, mem_positive.mp hx, map_zero, sub_zero, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (higher_powers x m)

/-- Products at algebraic labels (label `hopf`).

For every inclusion ι of connected graded commutative rational Hopf
algebras, the intersection with the ambient square, pulled back along
the inclusion, equals the square in the smaller algebra. -/
theorem positive_products (W : CutFiltration A) (V : CutFiltration H)
    (ι : A →ₐc[ℚ] H) (hinj : Function.Injective ι) :
    positive A ⊓ ((positive H)^2).comap ι = (positive A)^2 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxA, hxH⟩ := hx
    have hz : e W x = 0 :=
      hinj (by rw [e_natural W V, e_square V (Ideal.mem_comap.mp hxH), map_zero])
    have hm := e_mod_square W hxA
    rw [hz, zero_sub, neg_mem_iff] at hm
    exact hm
  · refine le_inf (Ideal.pow_le_self (by decide)) ?_
    have hpos : ∀ a ∈ positive A, ι a ∈ positive H := by
      intro a ha
      rw [mem_positive, CoalgHomClass.counit_comp_apply]
      exact mem_positive.mp ha
    rw [pow_two, pow_two]
    refine Ideal.mul_le.mpr fun x hx y hy => Ideal.mem_comap.mpr ?_
    rw [map_mul]
    exact Ideal.mul_mem_mul (hpos x hx) (hpos y hy)

end PolylogDepth.Hopf
