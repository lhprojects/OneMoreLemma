import OML.HaiWalsh.OddPellConstant

/-! Reduction modulo the normalized constant coefficient at an odd exponent. -/

namespace HaiWalsh

open QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- Neighboring coefficients and the norm identity in a ring where the odd
constant quotient vanishes. -/
theorem W_neighbors_of_odd_constant_zero (y : R) (h j : ℕ)
    (hc : oddPellConstantQuotient y h = 0) :
    W y ((2*h+1)*(2*j+1)+1) = y*W y (2*h+1) ∧
      W y ((2*h+1)*(2*j+1)-1) = -(y*W y (2*h+1)) ∧
      (y*W y (2*h+1))^2 + W y (2*h+1)^2 = 1 := by
  let B := W y (2*h+1)
  have hcoords : pellUnit y ^ (2*h+1) = ⟨0, B⟩ := by
    ext
    · simp [pell_odd_constant_eq, hc]
    · exact (pell_pow_coords y _).2
  have hn := congrArg (QuadraticAlgebra.norm : PellAlgebra y →* R) hcoords
  rw [map_pow, pellUnit_norm, (show Odd (2*h+1) by exact ⟨h, rfl⟩).neg_one_pow] at hn
  change -1 = 0*0+0*0*B-(y^2+1)*B*B at hn
  have hsq : (y^2+1)*B*B = 1 := by linear_combination hn
  have hsq' : (pellUnit y ^ (2*h+1))^2 = 1 := by
    rw [hcoords, pow_two]
    ext
    · change 0*0+(y^2+1)*B*B = 1
      simpa only [zero_mul, zero_add] using hsq
    · change 0*B+B*0+0*B*B = 0
      simp
  have hp : pellUnit y ^ ((2*h+1)*(2*j+1)) = (⟨0, B⟩ : PellAlgebra y) := by
    rw [pow_mul, pow_succ (pellUnit y ^ (2*h+1)) (2*j), pow_mul, hsq', one_pow, one_mul, hcoords]
  constructor
  · rw [← (pell_pow_coords y _).2, pow_succ (pellUnit y) ((2*h+1)*(2*j+1)), hp]
    change 0*1+B*y+0*B*1 = y*B
    ring
  constructor
  · have hpos : 0 < (2*h+1)*(2*j+1) := by positivity
    rw [← (pell_pow_coords y _).2, pell_pow_pred y hpos, hp]
    change 0*1+B*(-y)+0*B*1 = -(y*B)
    ring
  · change (y*B)^2+B^2 = 1
    linear_combination hsq

/-- The two neighboring integer congruences and the norm congruence modulo
the actual odd constant quotient. -/
theorem W_neighbor_constant_congruences (y : ℤ) (h j : ℕ) :
    let C := oddPellConstantQuotient y h
    let B := W y (2*h+1)
    (W y ((2*h+1)*(2*j+1)+1) ≡ y*B [ZMOD C]) ∧
      (W y ((2*h+1)*(2*j+1)-1) ≡ -(y*B) [ZMOD C]) ∧
      ((y*B)^2+B^2 ≡ 1 [ZMOD C]) := by
  let C := oddPellConstantQuotient y h
  let N := C.natAbs
  have hzero : (C : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd C N).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have hq : (C : ZMod N) = oddPellConstantQuotient (y : ZMod N) h :=
    map_oddPellConstantQuotient (Int.castRingHom (ZMod N)) y h
  have hw (n : ℕ) : (↑(W y n) : ZMod N) = W (y : ZMod N) n :=
    map_W (Int.castRingHom (ZMod N)) y n
  obtain ⟨ha, hb, hn⟩ := W_neighbors_of_odd_constant_zero (y : ZMod N) h j (hq.symm.trans hzero)
  have lift {a b : ℤ} (he : (a : ZMod N) = (b : ZMod N)) : a ≡ b [ZMOD C] :=
    Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he))
  refine ⟨lift ?_, lift ?_, lift ?_⟩
  · push_cast
    simpa only [hw] using ha
  · push_cast
    simpa only [hw] using hb
  · push_cast
    simpa only [hw] using hn

end HaiWalsh
