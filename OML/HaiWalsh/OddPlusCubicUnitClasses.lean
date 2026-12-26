import OML.HaiWalsh.OddPlusUnitCubicModel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.ModN

/-! The distinguished rank-one unit in the index-two prime-power sieve. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

/-- The residue witness used to verify that minus theta is not a `p`-th power. -/
structure OddPowerResidueWitness (p : ℕ) where
  q : ℕ
  h : ℕ
  c : ZMod q
  q_prime : q.Prime
  q_eq : q=h*p+1
  root : definingPolynomial.eval₂ (Int.castRingHom (ZMod q)) (-c)=0
  nontrivial : c^h ≠ 1

/-- Reduction at a supplied linear prime of the cubic order excludes a `p`-th
power representative of the distinguished unit. -/
theorem negTheta_not_power_of_residue {p : ℕ} (W : OddPowerResidueWitness p) (x : Order) :
    -theta ≠ x^p := by
  let : Fact W.q.Prime := ⟨W.q_prime⟩
  let φ : Order →+* ZMod W.q := AdjoinRoot.lift (Int.castRingHom (ZMod W.q)) (-W.c) W.root
  have hθ : φ theta = -W.c := AdjoinRoot.lift_root _
  have hc : W.c ≠ 0 := by
    intro H
    have H' := W.root
    rw [H,neg_zero] at H'
    have he : definingPolynomial.eval₂ (Int.castRingHom (ZMod W.q)) 0 = 1 := by
      simp [definingPolynomial]
    rw [he] at H'
    exact one_ne_zero H'
  intro H
  have hpow := congrArg φ H
  rw [map_neg,hθ,neg_neg,map_pow] at hpow
  have hx : φ x ≠ 0 := by
    intro he
    rw [he] at hpow
    cases p with
    | zero =>
      have hn : W.q=1 := by simpa using W.q_eq
      exact W.q_prime.ne_one hn
    | succ p => exact hc (by simpa using hpow)
  apply W.nontrivial
  rw [hpow,← pow_mul,mul_comm p W.h,show W.h*p=W.q-1 by have := W.q_eq; omega]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The linear residue restriction for a known cubic unit class. It allows
zero in the residue field and otherwise removes the unknown `p`-th power. -/
theorem cubic_unit_class_linear_residue {a : ℤ} {γ : Order} {i p q h : ℕ} [Fact q.Prime]
    (hq : q=h*p+1) (c : ZMod q)
    (hc : definingPolynomial.eval₂ (Int.castRingHom (ZMod q)) (-c)=0)
    (H : (a : Order)-theta=(-theta)^i*γ^p) :
    ((a : ZMod q)+c)^h=0 ∨ ((a : ZMod q)+c)^h=c^(i*h) := by
  let φ : Order →+* ZMod q := AdjoinRoot.lift (Int.castRingHom (ZMod q)) (-c) hc
  have hθ : φ theta = -c := AdjoinRoot.lift_root _
  have he := congrArg φ H
  rw [map_sub,map_intCast,hθ,sub_neg_eq_add,map_mul,map_pow,map_pow,map_neg,hθ,neg_neg] at he
  have hp0 : p ≠ 0 := by
    intro H₀
    apply (Fact.out : q.Prime).ne_one
    simpa [H₀] using hq
  have hh0 : h ≠ 0 := by
    intro H₀
    apply (Fact.out : q.Prime).ne_one
    simpa [H₀] using hq
  by_cases hx : φ γ=0
  · exact Or.inl (by rw [he,hx,zero_pow hp0,mul_zero,zero_pow hh0])
  · have hq' : p*h=q-1 := by rw [mul_comm]; omega
    exact Or.inr (by rw [he,mul_pow,← pow_mul,← pow_mul,hq',ZMod.pow_card_sub_one_eq_one hx,mul_one])

/-- A non-power in the cyclic norm-one unit group generates the quotient by
`p`-th powers for a prime `p`. The integer representative has `0 ≤ i < p`. -/
theorem normOne_units_mod_odd_prime (H : CyclicNormOneUnits) {p : ℕ} (hp : p.Prime)
    (hnon : ∀ x : Order, -theta ≠ x^p) (u : Orderˣ) (hu : Algebra.norm ℤ (u : Order)=1) :
    ∃ (i : ℕ) (v : Orderˣ), i < p ∧ u=negThetaUnit^i*v^p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := H
  obtain ⟨k,hk⟩ := hg negThetaUnit norm_negThetaUnit
  obtain ⟨n,hn⟩ := hg u hu
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp he
    have hpow : negThetaUnit=(g^j)^p := by
      rw [hk,hj,mul_comm,zpow_mul,zpow_natCast]
    have h' := congrArg (fun w : Orderˣ => (w : Order)) hpow
    rw [coe_negThetaUnit,Units.val_pow_eq_pow_val] at h'
    exact hnon _ h'
  let i := ((n : ZMod p)/(k : ZMod p)).val
  have hi : i < p := ZMod.val_lt _
  have hi' : (i : ZMod p)=(n : ZMod p)/(k : ZMod p) := ZMod.natCast_zmod_val _
  have hzero : (↑(n-k*(i : ℤ)) : ZMod p)=0 := by
    push_cast
    rw [hi',mul_comm (k : ZMod p),div_mul_cancel₀ _ hk0,sub_self]
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  have he : n=k*(i : ℤ)+p*j := by omega
  refine ⟨i,g^j,hi,?_⟩
  rw [hn,hk,← zpow_natCast (g^k),← zpow_natCast (g^j),← zpow_mul,← zpow_mul,← zpow_add,
    mul_comm j (p : ℤ),he]

/-- Every cubic unit differs from a norm-one unit by a sign, and signs are
odd powers. Thus the same representatives cover the full unit group. -/
theorem cubic_units_mod_odd_prime (H : CyclicNormOneUnits) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hnon : ∀ x : Order, -theta ≠ x^p) (u : Orderˣ) :
    ∃ (i : ℕ) (v : Orderˣ), i < p ∧ u=negThetaUnit^i*v^p := by
  have Hnorm : IsUnit (Algebra.norm ℤ (u : Order)) := u.isUnit.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.mp Hnorm with hu | hu
  · exact normOne_units_mod_odd_prime H hp hnon u hu
  · let U : Orderˣ := (-1 : Orderˣ)*u
    have hU : Algebra.norm ℤ (U : Order)=1 := by
      change Algebra.norm ℤ ((-1 : Order)*(u : Order))=1
      rw [map_mul,norm_neg_one,hu]
      norm_num
    obtain ⟨i,v,hi,hv⟩ := normOne_units_mod_odd_prime H hp hnon U hU
    refine ⟨i,(-1 : Orderˣ)*v,hi,?_⟩
    have hsign : (-1 : Orderˣ)^p=(-1 : Orderˣ) := ho.neg_one_pow
    rw [mul_pow,hsign]
    apply mul_left_cancel (a := (-1 : Orderˣ))
    change U=(-1 : Orderˣ)*(negThetaUnit^i*((-1 : Orderˣ)*v^p))
    rw [hv]
    simp [mul_comm]

/-- The quotient by `p`-th powers of the cubic unit group. -/
abbrev CubicUnitClasses (p : ℕ) := ModN (Additive Orderˣ) p

private theorem unitClass_eq_zero_iff (p : ℕ) (u : Orderˣ) :
    ModN.mkQ p (Additive.ofMul u) = (0 : CubicUnitClasses p) ↔ ∃ v : Orderˣ, u=v^p := by
  change (Submodule.Quotient.mk (Additive.ofMul u) : CubicUnitClasses p)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v.toMul, by simpa [LinearMap.lsmul_apply,zpow_ofNat] using
      (congrArg Additive.toMul hv).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨Additive.ofMul v,?_⟩
    rw [LinearMap.lsmul_apply]
    change Additive.ofMul (v^(p : ℤ))=Additive.ofMul (v^p)
    rw [zpow_natCast]

/-- The rank-one quotient is one-dimensional, with the class of minus theta
as the image of one. -/
noncomputable def cubicUnitClassEquiv (H : CyclicNormOneUnits) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hnon : ∀ x : Order, -theta ≠ x^p) : ZMod p ≃ₗ[ZMod p] CubicUnitClasses p := by
  let : Fact p.Prime := ⟨hp⟩
  let C := ModN.mkQ p (Additive.ofMul negThetaUnit)
  let f := LinearMap.toSpanSingleton (ZMod p) (CubicUnitClasses p) C
  have hC : C ≠ 0 := by
    intro H₀
    obtain ⟨v,hv⟩ := (unitClass_eq_zero_iff p negThetaUnit).mp H₀
    exact hnon _ (by simpa only [coe_negThetaUnit,Units.val_pow_eq_pow_val] using
      (congrArg (fun w : Orderˣ => (w : Order)) hv))
  refine LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton (ZMod p) hC),?_⟩
  intro x
  obtain ⟨u,rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ (Additive Orderˣ) p)).mkQ_surjective x
  change ∃ j, f j=ModN.mkQ p u
  obtain ⟨i,v,_,hi⟩ := cubic_units_mod_odd_prime H hp ho hnon u.toMul
  have H' : u=Additive.ofMul (negThetaUnit^i*v^p) := congrArg Additive.ofMul hi
  have hzero := (unitClass_eq_zero_iff p (v^p)).mpr ⟨v,rfl⟩
  refine ⟨(i : ZMod p),?_⟩
  rw [H',ofMul_mul,map_add,hzero,add_zero,ofMul_pow,map_nsmul]
  exact Nat.cast_smul_eq_nsmul (R := ZMod p) (n := i) C

/-- The nontrivial distinguished class corresponds to one under the cyclic
coordinate isomorphism. -/
theorem cubicUnitClassEquiv_one (H : CyclicNormOneUnits) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hnon : ∀ x : Order, -theta ≠ x^p) :
    cubicUnitClassEquiv H hp ho hnon 1 = ModN.mkQ p (Additive.ofMul negThetaUnit) := by
  change (1 : ZMod p) • (ModN.mkQ p (Additive.ofMul negThetaUnit)) = _
  exact one_smul _ _

/-- The quotient of the cubic unit group by its `p`-th powers has order `p`. -/
theorem cubicUnitClasses_natCard (H : CyclicNormOneUnits) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hnon : ∀ x : Order, -theta ≠ x^p) : Nat.card (CubicUnitClasses p)=p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_congr (cubicUnitClassEquiv H hp ho hnon).toEquiv.symm,Nat.card_eq_fintype_card,ZMod.card]

/-- The finite list of rank-one residue witnesses used in the manuscript. -/
def CubicOddPowerResidueTable : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 109 →
    ∃ W : OddPowerResidueWitness p, 2 ≤ W.h ∧ W.h ≤ 2000

/-- Fifth powers modulo twenty-five depend only on the argument modulo five
in any commutative ring. -/
theorem fifth_power_mod_twentyFive {R : Type*} [CommRing R] {x y : R}
    (H : (5 : R) ∣ x-y) : (25 : R) ∣ x^5-y^5 := by
  obtain ⟨w,hw⟩ := H
  have he : x=y+5*w := by linear_combination hw
  refine ⟨y^4*w+10*y^3*w^2+50*y^2*w^3+125*y*w^4+125*w^5,?_⟩
  rw [he]
  ring

/-- The order polynomial for the fifth power depends only on the three
coefficients reduced modulo five. The finite comparison is a separate input. -/
theorem cubic_unit_class_fifth_local_form {a g₀ g₁ g₂ : ℤ} {i : ℕ}
    (H : (a : Order)-theta=(-theta)^i*((g₀ : Order)+(g₁ : Order)*theta+(g₂ : Order)*theta^2)^5) :
    ∃ (v₀ v₁ v₂ : ℤ), 0 ≤ v₀ ∧ v₀ < 5 ∧ 0 ≤ v₁ ∧ v₁ < 5 ∧ 0 ≤ v₂ ∧ v₂ < 5 ∧
      (25 : Order) ∣ (a : Order)-(theta+(-theta)^i*((v₀ : Order)+(v₁ : Order)*theta+(v₂ : Order)*theta^2)^5) := by
  let v₀ := g₀%5
  let v₁ := g₁%5
  let v₂ := g₂%5
  have H₀ : (g₀ : Order)-(v₀ : Order)=5*(↑(g₀/5) : Order) := by
    have he := congrArg (fun q : ℤ => (q : Order)) (show g₀-v₀=5*(g₀/5) by dsimp [v₀]; omega)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using he
  have H₁ : (g₁ : Order)-(v₁ : Order)=5*(↑(g₁/5) : Order) := by
    have he := congrArg (fun q : ℤ => (q : Order)) (show g₁-v₁=5*(g₁/5) by dsimp [v₁]; omega)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using he
  have H₂ : (g₂ : Order)-(v₂ : Order)=5*(↑(g₂/5) : Order) := by
    have he := congrArg (fun q : ℤ => (q : Order)) (show g₂-v₂=5*(g₂/5) by dsimp [v₂]; omega)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using he
  have Hγ : (5 : Order) ∣ ((g₀ : Order)+(g₁ : Order)*theta+(g₂ : Order)*theta^2)
      -((v₀ : Order)+(v₁ : Order)*theta+(v₂ : Order)*theta^2) := by
    exact ⟨(g₀/5 : ℤ)+(↑(g₁/5) : Order)*theta+(↑(g₂/5) : Order)*theta^2,
      by linear_combination H₀+theta*H₁+theta^2*H₂⟩
  obtain ⟨w,hw⟩ := fifth_power_mod_twentyFive Hγ
  refine ⟨v₀,v₁,v₂,Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
    Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),
    Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide),?_⟩
  exact ⟨(-theta)^i*w,by linear_combination H+(-theta)^i*hw⟩

/-- The two residues and exponents returned by the exact cubic fifth-power table. -/
def CubicFifthLocalTable : Prop :=
  ∀ (a : ℤ) (i : ℕ) (v₀ v₁ v₂ : ℤ), i < 5 →
    0 ≤ v₀ → v₀ < 5 → 0 ≤ v₁ → v₁ < 5 → 0 ≤ v₂ → v₂ < 5 →
    (25 : Order) ∣ (a : Order)-(theta+(-theta)^i*((v₀ : Order)+(v₁ : Order)*theta+(v₂ : Order)*theta^2)^5) →
    (i=0 ∧ v₀=4 ∧ v₁=0 ∧ v₂=4 ∧ a%25=22) ∨ (i=1 ∧ v₀=1 ∧ v₁=0 ∧ v₂=0 ∧ a%25=0)

/-- The basis `1, θ, θ²` supplies the three integral coefficients used by the
fifth-power table. -/
theorem cubic_has_power_basis_coordinates (γ : Order) :
    ∃ (g₀ g₁ g₂ : ℤ), γ=(g₀ : Order)+(g₁ : Order)*theta+(g₂ : Order)*theta^2 := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective γ
  let Q := P %ₘ definingPolynomial
  have hne : definingPolynomial ≠ 1 := by
    intro H
    have H' := definingPolynomial_natDegree
    simp [H] at H'
  have hQ : Q.natDegree < 3 := by
    simpa [Q,definingPolynomial_natDegree] using natDegree_modByMonic_lt P definingPolynomial_monic hne
  have hrep := congrArg (AdjoinRoot.mk definingPolynomial) (Q.as_sum_range_C_mul_X_pow' hQ)
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,mul_one,
    pow_one,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at hrep
  have hmk : AdjoinRoot.mk definingPolynomial P=AdjoinRoot.mk definingPolynomial Q := by
    rw [← AdjoinRoot.mk_leftInverse definingPolynomial_monic (AdjoinRoot.mk definingPolynomial P)]
    rfl
  exact ⟨Q.coeff 0,Q.coeff 1,Q.coeff 2,hmk.trans hrep⟩

/-- With the supplied fifth-power table, the even abscissa belongs to the
corresponding class modulo fifty. -/
theorem cubic_unit_class_fifth_even_lifts (T : CubicFifthLocalTable) {a : ℤ} {γ : Order} {i : ℕ}
    (hi : i < 5) (ha : Even a)
    (H : (a : Order)-theta=(-theta)^i*γ^5) :
    (i=0 ∧ a%50=22) ∨ (i=1 ∧ a%50=0) := by
  obtain ⟨g₀,g₁,g₂,hγ⟩ := cubic_has_power_basis_coordinates γ
  rw [hγ] at H
  obtain ⟨v₀,v₁,v₂,h₀,h₀',h₁,h₁',h₂,h₂',H⟩ := cubic_unit_class_fifth_local_form H
  rcases T a i v₀ v₁ v₂ hi h₀ h₀' h₁ h₁' h₂ h₂' H with ⟨hi',_,_,_,ha'⟩ | ⟨hi',_,_,_,ha'⟩
  · exact Or.inl ⟨hi',by obtain ⟨u,hu⟩ := ha; omega⟩
  · exact Or.inr ⟨hi',by obtain ⟨u,hu⟩ := ha; omega⟩

end HaiWalsh.IndexTwoCubic

namespace HaiWalsh

open Polynomial

/-- The rank-one cubic factorization in Appendix K from its exact residue witness. -/
theorem odd_plus_cubic_negTheta_power {a w : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (W : IndexTwoCubic.OddPowerResidueWitness p) (hw : w ≠ 0)
    (H : IndexTwoCubic.definingPolynomial.eval a=w^p) :
    ∃ (i : ℕ) (γ : IndexTwoCubic.Order), i < p ∧
      (a : IndexTwoCubic.Order)-IndexTwoCubic.theta=(-IndexTwoCubic.theta)^i*γ^p := by
  obtain ⟨u,z,hz⟩ := odd_plus_cubic_exists_normalized_unit_power hw hp.pos H
  obtain ⟨i,v,hi,hv⟩ := IndexTwoCubic.cubic_units_mod_odd_prime odd_plus_cubic_cyclic_norm_one_units
    hp ho (IndexTwoCubic.negTheta_not_power_of_residue W) u
  have he : (u : IndexTwoCubic.Order)=(-IndexTwoCubic.theta)^i*(v : IndexTwoCubic.Order)^p := by
    have H' := congrArg (fun v : IndexTwoCubic.Orderˣ => (v : IndexTwoCubic.Order)) hv
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IndexTwoCubic.coe_negThetaUnit] using H'
  have hbase : (a : IndexTwoCubic.Order)-IndexTwoCubic.theta=
      (-IndexTwoCubic.theta)^(i+1)*((v : IndexTwoCubic.Order)*z)^p := by
    change (a : IndexTwoCubic.Order)-IndexTwoCubic.theta=(-IndexTwoCubic.theta)*(u : IndexTwoCubic.Order)*z^p at hz
    rw [hz,he,pow_succ,mul_pow]
    ring
  by_cases hi' : i+1 < p
  · exact ⟨i+1,(v : IndexTwoCubic.Order)*z,hi',hbase⟩
  · have hip : i+1=p := by omega
    rw [hip,← mul_pow] at hbase
    exact ⟨0,(-IndexTwoCubic.theta)*((v : IndexTwoCubic.Order)*z),hp.pos,by simpa using hbase⟩

/-- The canonical exponent for the rank-one cubic factors throughout the
manuscript's explicitly checked prime range. -/
theorem odd_plus_cubic_negTheta_power_of_table (T : IndexTwoCubic.CubicOddPowerResidueTable)
    {a w : ℤ} {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (hp₁₀₉ : p ≤ 109) (hw : w ≠ 0)
    (H : IndexTwoCubic.definingPolynomial.eval a=w^p) :
    ∃ (i : ℕ) (γ : IndexTwoCubic.Order), i < p ∧
      (a : IndexTwoCubic.Order)-IndexTwoCubic.theta=(-IndexTwoCubic.theta)^i*γ^p := by
  obtain ⟨W,_,_⟩ := T p hp hp₅ hp₁₀₉
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  exact odd_plus_cubic_negTheta_power hp ho W hw H

/-- The order identity yields the polynomial divisibility required by the
residue sieve, with the supplied fifth-power starting table when `p=5`. -/
theorem odd_plus_cubic_global_form (T : IndexTwoCubic.CubicOddPowerResidueTable)
    (T₅ : IndexTwoCubic.CubicFifthLocalTable) {a w : ℤ} {p : ℕ} (hp : p.Prime)
    (hp₅ : 5 ≤ p) (hp₁₀₉ : p ≤ 109) (ha : Even a) (H : (shiftedPellCurve 2).eval a=w^p) :
    ∃ (i : ℕ) (B : ℤ[X]), i < p ∧
      (p=5 → (i=0 ∧ a%50=22) ∨ (i=1 ∧ a%50=0)) ∧ shiftedPellCurve 2 ∣ C a-X-(-X)^i*B^p := by
  rw [shiftedPellCurve_two_eq_cubic] at H ⊢
  have hw : w ≠ 0 := by
    rintro rfl
    rw [IndexTwoCubic.definingPolynomial,eval_add,eval_add,eval_pow,eval_mul,eval_X,
      eval_ofNat,eval_one,zero_pow hp.ne_zero] at H
    obtain ⟨b,hb⟩ := ha
    have H' : (2 : ℤ)*(4*b^3+2*b)+1=0 := by rw [hb] at H; linear_combination H
    omega
  obtain ⟨i,γ,hi,hγ⟩ := odd_plus_cubic_negTheta_power_of_table T hp hp₅ hp₁₀₉ hw H
  obtain ⟨B,hB⟩ := AdjoinRoot.mk_surjective γ
  refine ⟨i,B,hi,?_,?_⟩
  · rintro rfl
    exact IndexTwoCubic.cubic_unit_class_fifth_even_lifts T₅ hi ha hγ
  · apply AdjoinRoot.mk_eq_zero.mp
    have he : AdjoinRoot.of IndexTwoCubic.definingPolynomial a=(a : IndexTwoCubic.Order) :=
      map_intCast (AdjoinRoot.of IndexTwoCubic.definingPolynomial) a
    rw [map_sub,map_sub,map_mul,map_pow,map_pow,map_neg,AdjoinRoot.mk_C,AdjoinRoot.mk_X,hB,he]
    exact sub_eq_zero.mpr hγ


end HaiWalsh
