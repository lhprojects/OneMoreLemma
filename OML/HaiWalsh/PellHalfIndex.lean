import OML.HaiWalsh.NeighborPellCongruence

/-! Half-index factorizations for the odd constant coefficient argument. -/

namespace HaiWalsh

open QuadraticAlgebra

variable {R : Type*} [CommRing R]

theorem pell_even_constant_eq (y : R) (k : ℕ) :
    (pellUnit y ^ (2*k)).re = T y k := (pell_pow_coords y _).1

private theorem pell_even_mul_star (y : R) (k : ℕ) :
    pellUnit y ^ (2*k) * star (pellUnit y ^ (2*k)) = 1 := by
  rw [← algebraMap_norm_eq_mul_star, map_pow, pellUnit_norm, pow_mul, neg_one_sq, one_pow, map_one]

private theorem pell_even_add_star (y : R) (k : ℕ) :
    pellUnit y ^ (2*k) + star (pellUnit y ^ (2*k)) =
      algebraMap R (PellAlgebra y) (2*T y k) := by
  ext
  · simp only [re_add, re_star, algebraMap_re, pell_even_constant_eq]
    ring
  · simp only [im_add, im_star, add_neg_cancel, algebraMap_im]

private theorem pell_half_index_factorization (y : R) (k : ℕ) (hk : 0 < k) :
    let r := 2*k
    (1+W y (2*r+1) = 2*T y k*W y (r+1)) ∧
      (1+W y (2*r-1) = 2*T y k*W y (r-1)) := by
  let r := 2*k
  let u := pellUnit y
  have hn : 1 ≤ r := by dsimp [r]; omega
  have hsum : u^r + star (u^r) = algebraMap R (PellAlgebra y) (2*T y k) :=
    pell_even_add_star y k
  have hnorm : star (u^r) * u^r = 1 := (mul_comm _ _).trans (pell_even_mul_star y k)
  have heplus : u^(2*r+1) + u = (algebraMap R (PellAlgebra y) (2*T y k)) * u^(r+1) := by
    rw [← hsum, add_mul, pow_succ u r]
    simp only [← mul_assoc, ← pow_add, hnorm, one_mul]
    rw [pow_succ u (2*r), show r+r = 2*r by omega]
  have heminus : u^(2*r-1) + pellUnitInverse y =
      (algebraMap R (PellAlgebra y) (2*T y k)) * u^(r-1) := by
    rw [← hsum, add_mul, ← pow_add, show r+(r-1)=2*r-1 by omega]
    have he : star (u^r) * u^(r-1) = pellUnitInverse y := by
      rw [pell_pow_pred y hn, ← mul_assoc, hnorm, one_mul]
    rw [he]
  have him (n : ℕ) : (u^n).im = W y n := (pell_pow_coords y n).2
  have hp := congrArg (QuadraticAlgebra.im : PellAlgebra y → R) heplus
  have hm := congrArg (QuadraticAlgebra.im : PellAlgebra y → R) heminus
  simp only [im_add, im_mul, him, algebraMap_re, algebraMap_im, zero_mul,
    mul_zero, add_zero] at hp hm
  change W y (2*r+1) + 1 = _ at hp
  change W y (2*r-1) + 1 = _ at hm
  exact ⟨(add_comm _ _).trans hp, (add_comm _ _).trans hm⟩

/-- The factorization for the odd exponent one above four times the index. -/
theorem W_half_index_plus (y : R) (k : ℕ) (hk : 0 < k) :
    1+W y (4*k+1) = 2*T y k*W y (2*k+1) := by
  simpa only [show 2*(2*k)+1 = 4*k+1 by omega] using (pell_half_index_factorization y k hk).1

/-- The factorization for the odd exponent one below four times the index. -/
theorem W_half_index_minus (y : R) (k : ℕ) (hk : 0 < k) :
    1+W y (4*k-1) = 2*T y k*W y (2*k-1) := by
  simpa only [show 2*(2*k)-1 = 4*k-1 by omega] using (pell_half_index_factorization y k hk).2

end HaiWalsh
