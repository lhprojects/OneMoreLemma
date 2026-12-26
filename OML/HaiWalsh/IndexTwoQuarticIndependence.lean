import OML.HaiWalsh.IndexTwoQuarticUnitImage

/-! Independence of the two proposed quartic units modulo squares and signs. -/

namespace HaiWalsh.IndexTwoQuartic

private theorem coeff_int_pow_two (a : ℤ) :
    gammaCoeff ((a : Order)*gamma^2) = -2*a ∧ alphaCoeff ((a : Order)*gamma^2) = 0 := by
  rw [coord_mul, coord_mul]
  have hg : gammaCoeff (gamma^2) = -2 := by
    norm_num [gammaCoeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      zsmul_eq_mul, powerCoeff_pow]
  have ha : alphaCoeff (gamma^2) = 0 := by norm_num [alphaCoeff, powerCoeff_pow]
  rw [hg,ha,mul_zero]
  exact ⟨mul_comm _ _,rfl⟩

private theorem square_coords_even (x : Order) :
    (2 : ℤ) ∣ gammaCoeff (x^2) ∧ (2 : ℤ) ∣ alphaCoeff (x^2) := by
  obtain ⟨a,y,hx⟩ := exists_int_add_gamma x
  obtain ⟨b,z,hy⟩ := exists_int_add_gamma y
  have H : UnitCongr 2 (x^2) ((a : Order)^2+(b : Order)^2*gamma^2) := by
    change (2 : Order) ∣ x^2-((a : Order)^2+(b : Order)^2*gamma^2)
    rw [hx,hy]
    convert dvd_add (dvd_mul_of_dvd_left gamma_four_even (z^2))
      (dvd_mul_right (2 : Order) ((a : Order)*gamma*b+(a : Order)*gamma^2*z+
        gamma^3*(b : Order)*z)) using 1
    ring
  have Hg := coord_even gammaCoeff H
  have Ha := coord_even alphaCoeff H
  rw [map_add, ← Int.cast_pow, ← Int.cast_pow, gammaCoeff_intCast,
    (coeff_int_pow_two (b^2)).1, zero_add] at Hg
  rw [map_add, ← Int.cast_pow, ← Int.cast_pow, alphaCoeff_intCast,
    (coeff_int_pow_two (b^2)).2, zero_add, sub_zero] at Ha
  exact ⟨by
    convert dvd_add Hg (show (2 : ℤ) ∣ -2*(b^2) from ⟨-(b^2), by ring⟩) using 1
    ring, Ha⟩

private theorem square_congr_unsigned (x : Orderˣ) (l : ℤ) (i j : ℕ)
    (H : (-1 : Orderˣ)^l * eUnit^i * hUnit^j = x^2) :
    UnitCongr 2 (e^i*h^j) ((x : Order)^2) := by
  have Hneg : (-1 : Orderˣ)^(2 : ℤ) = 1 := by
    apply Units.ext
    norm_num [zpow_ofNat]
  have Hl := zpow_eq_zpow_emod l Hneg
  have He : (eUnit : Order) = e := by simp [eUnit, quarticUnit, e]
  have Hh : (hUnit : Order) = h := rfl
  have hl : l%2 = 0 ∨ l%2 = 1 := Int.emod_two_eq_zero_or_one l
  rcases hl with hzero | hone
  · rw [hzero,zpow_zero] at Hl
    rw [Hl,one_mul] at H
    have H' := congrArg (fun u : Orderˣ => (u : Order)) H
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, He, Hh] at H'
    exact H' ▸ UnitCongr.refl 2 _
  · rw [hone,zpow_one] at Hl
    rw [Hl] at H
    have H' := congrArg (fun u : Orderˣ => (u : Order)) H
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, He, Hh] at H'
    refine ⟨e^i*h^j, ?_⟩
    rw [← H']
    ring

private theorem square_classes_independent (x : Orderˣ) (l : ℤ) {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (H : (-1 : Orderˣ)^l * eUnit^i * hUnit^j = x^2) :
    i = 0 ∧ j = 0 := by
  have HS := square_congr_unsigned x l i j H
  have HG := (coord_even gammaCoeff HS).add (square_coords_even (x : Order)).1
  have HA := (coord_even alphaCoeff HS).add (square_coords_even (x : Order)).2
  rw [sub_add_cancel] at HG HA
  have he : alphaCoeff e = -1 := by
    have hOne : alphaCoeff 1 = 0 := by simpa using alphaCoeff_intCast 1
    rw [e,map_sub,hOne,alphaCoeff_alpha]
    norm_num
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · norm_num [coord_one_h] at HG
  · norm_num [he] at HA
  · have HG' : (2 : ℤ) ∣ gammaCoeff (e*h)-1 := by
      have HC := coord_even gammaCoeff (e_mul_h_pow_congr 1)
      have hz : gammaCoeff (alpha*3) = 0 := by
        rw [mul_comm, ← Int.cast_ofNat (R := Order) 3, coord_mul, gammaCoeff_alpha, mul_zero]
      simpa only [pow_one, map_sub, hz, sub_zero, coord_one_h] using HC
    simp only [pow_one] at HG
    have H₂ := dvd_sub HG HG'
    norm_num at H₂

/-- The order's unit group has two generators up to sign. This is the exact
consequence of the rank bound and real place used in the paper. -/
def TwoGeneratorUnitGroup : Prop :=
  ∃ a b : Orderˣ, ∀ u : Orderˣ, ∃ l i j : ℤ, u = (-1 : Orderˣ)^l*a^i*b^j

private theorem determinant_relation {u v w z : ℤ} (H : ¬ Odd (u*z-v*w)) :
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      Even (u*i+w*j) ∧ Even (v*i+z*j) := by
  have He : (u*z-v*w)%2 = 0 := by
    rcases Int.even_or_odd (u*z-v*w) with h | h
    · obtain ⟨k,hk⟩ := h
      omega
    · exact (H h).elim
  rw [Int.sub_emod, Int.mul_emod u z, Int.mul_emod v w] at He
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv <;>
    rcases Int.emod_two_eq_zero_or_one w with hw | hw <;>
    rcases Int.emod_two_eq_zero_or_one z with hz | hz <;>
    norm_num [hu,hv,hw,hz] at He
  all_goals
    first
    | exact ⟨1,0,by decide,by decide,by decide,⟨u/2, by push_cast; simp; omega⟩,
        ⟨v/2, by push_cast; simp; omega⟩⟩
    | exact ⟨0,1,by decide,by decide,by decide,⟨w/2, by push_cast; simp; omega⟩,
        ⟨z/2, by push_cast; simp; omega⟩⟩
    | exact ⟨1,1,by decide,by decide,by decide,⟨(u+w)/2, by push_cast; simp; omega⟩,
        ⟨(v+z)/2, by push_cast; simp; omega⟩⟩

private theorem determinant_odd {a b : Orderˣ} {l l' u v w z : ℤ}
    (he : eUnit = (-1 : Orderˣ)^l*a^u*b^v) (hh : hUnit = (-1 : Orderˣ)^l'*a^w*b^z) :
    Odd (u*z-v*w) := by
  by_contra H
  obtain ⟨i,j,hi,hj,hij,⟨m,hm⟩,⟨n,hn⟩⟩ := determinant_relation H
  have HS : (-1 : Orderˣ)^(-(l*i+l'*j))*eUnit^i*hUnit^j = (a^m*b^n)^2 := by
    rw [he,hh]
    simp only [mul_pow]
    simp only [← zpow_natCast, ← zpow_mul]
    calc
      _ = (-1 : Orderˣ)^(-(l*i+l'*j)+(l*i+l'*j))*a^(u*i+w*j)*b^(v*i+z*j) := by
        simp only [zpow_add, mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by
        rw [neg_add_cancel, zpow_zero, one_mul, hm, hn]
        rw [show m+m = m*((2 : ℕ) : ℤ) by norm_num; ring,
          show n+n = n*((2 : ℕ) : ℤ) by norm_num; ring]
  obtain ⟨hi',hj'⟩ := square_classes_independent (a^m*b^n) _ hi hj HS
  exact hij.elim (fun h => h hi') (fun h => h hj')

private theorem determinant_pow_eq_one {G : Type*} [CommGroup G] {a b : G} {u v w z : ℤ}
    (h₁ : a^u*b^v = 1) (h₂ : a^w*b^z = 1) :
    a^(u*z-v*w) = 1 ∧ b^(u*z-v*w) = 1 := by
  constructor
  · calc
      a^(u*z-v*w) = (a^u*b^v)^z*(a^w*b^z)^(-v) := by
        simp only [mul_zpow, ← zpow_mul, sub_eq_add_neg, zpow_add, mul_neg]
        rw [mul_comm w v]
        rw [show (a^(u*z)*b^(v*z))*(a^(-(v*w))*b^(-(z*v))) =
          (a^(u*z)*a^(-(v*w)))*(b^(v*z)*b^(-(z*v))) by ac_rfl]
        rw [mul_comm z v, ← zpow_add b (v*z) (-(v*z)), add_neg_cancel, zpow_zero, mul_one]
      _ = 1 := by simp [h₁,h₂]
  · calc
      b^(u*z-v*w) = (a^u*b^v)^(-w)*(a^w*b^z)^u := by
        simp only [mul_zpow, ← zpow_mul, sub_eq_add_neg, zpow_add, mul_neg]
        rw [show (a^(-(u*w))*b^(-(v*w)))*(a^(w*u)*b^(z*u)) =
          (a^(-(u*w))*a^(w*u))*(b^(z*u)*b^(-(v*w))) by ac_rfl]
        rw [mul_comm w u, ← zpow_add a (-(u*w)) (u*w), neg_add_cancel, zpow_zero, one_mul, mul_comm z u]
      _ = 1 := by simp [h₁,h₂]

private theorem order_dvd_abs_of_zpow_eq_one {G : Type*} [Group G] {x : G} {d : ℤ}
    (H : x^d = 1) : x^d.natAbs = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (orderOf_dvd_iff_zpow_eq_one.mpr H))

/-- The manuscript's unit rank input implies that the displayed quartic
generators span a subgroup of odd index. -/
theorem odd_index_of_twoGeneratorUnitGroup (H : TwoGeneratorUnitGroup) :
    Odd quarticGenerators.index := by
  obtain ⟨a,b,gen⟩ := H
  obtain ⟨l,u,v,he⟩ := gen eUnit
  obtain ⟨l',w,z,hh⟩ := gen hUnit
  have hD := determinant_odd he hh
  let f : Orderˣ →* (Orderˣ ⧸ quarticGenerators) := QuotientGroup.mk' quarticGenerators
  have hf : f (-1) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨1,0,0,by simp⟩
  have hfe : f eUnit = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨0,1,0,by simp⟩
  have hfh : f hUnit = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨0,0,1,by simp⟩
  have Ha : (f a)^u*(f b)^v = 1 := by
    have H := congrArg f he
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hf, one_zpow, hfe] at H
    exact (one_mul (f a^u) ▸ H).symm
  have Hb : (f a)^w*(f b)^z = 1 := by
    have H := congrArg f hh
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hf, one_zpow, hfh] at H
    exact (one_mul (f a^w) ▸ H).symm
  obtain ⟨Ha',Hb'⟩ := determinant_pow_eq_one (G := Orderˣ ⧸ quarticGenerators) Ha Hb
  let d := (u*z-v*w).natAbs
  let A := Subgroup.zpowers (f a)
  let B := Subgroup.zpowers (f b)
  let F : A × B →* (Orderˣ ⧸ quarticGenerators) :=
    { toFun := fun x => (x.1 : (Orderˣ ⧸ quarticGenerators)) * (x.2 : (Orderˣ ⧸ quarticGenerators))
      map_one' := by simp
      map_mul' := by
        intro x y
        change _ * _ * (_ * _) = _
        exact mul_mul_mul_comm (x.1 : Orderˣ ⧸ quarticGenerators) y.1 x.2 y.2 }
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective quarticGenerators x
    obtain ⟨l'',i,j,rfl⟩ := gen y
    refine ⟨(⟨(f a)^i,⟨i,rfl⟩⟩,⟨(f b)^j,⟨j,rfl⟩⟩),?_⟩
    change (f a)^i*(f b)^j = f ((-1 : Orderˣ)^l''*a^i*b^j)
    simp only [map_mul,map_zpow,hf,one_zpow]
    exact congrArg (fun x => x * f b^j) (one_mul (f a^i)).symm
  have hcard : Nat.card (A × B) ∣ d^2 := by
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, pow_two]
    exact Nat.mul_dvd_mul (orderOf_dvd_iff_pow_eq_one.mpr (order_dvd_abs_of_zpow_eq_one Ha'))
      (orderOf_dvd_iff_pow_eq_one.mpr (order_dvd_abs_of_zpow_eq_one Hb'))
  exact Odd.of_dvd_nat (hD.natAbs.pow) ((Subgroup.card_dvd_of_surjective F hF).trans hcard)

end HaiWalsh.IndexTwoQuartic

namespace HaiWalsh.IndexTwoCubic

/-- The negative-shift index-two point list from the two remaining structural
inputs in the manuscript's unit comparison. -/
theorem indexTwoMinusPointList_of_squareClasses_and_twoGeneratorUnitGroup
    (hclasses : SquareClasses) (hgroup : IndexTwoQuartic.TwoGeneratorUnitGroup) :
    IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_squareClasses_and_odd_index hclasses
    (IndexTwoQuartic.odd_index_of_twoGeneratorUnitGroup hgroup)

end HaiWalsh.IndexTwoCubic
