import OML.Zlobin2.IharaCoderivations
import OML.Zlobin2.IharaActions
import OML.Zlobin2.IharaShift
import OML.Zlobin2.Words

namespace Zlobin2
namespace Ihara

open scoped BigOperators TensorProduct

variable {R : Type*} [CommRing R]

abbrev HarmonicAlgebra (R : Type*) [CommRing R] := FreeAlgebra R Block

/-- Harmonic letters indexed by weight, including the convention at weight zero. -/
def harmonicLetter (n : ℕ) (sign : Bool) : HarmonicAlgebra R :=
  match n with
  | 0 => if sign then 0 else 1
  | k + 1 => FreeAlgebra.ι R (k, sign)

private def harmonicSplit (n : ℕ) (sign : Bool) : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R :=
  ∑ k ∈ Finset.range (n + 1), ∑ color : Bool,
    harmonicLetter (R := R) k color ⊗ₜ[R] harmonicLetter (n - k) (sign ^^ color)

/-- The multiplicative signed harmonic coproduct. -/
noncomputable def harmonicComul : HarmonicAlgebra R →ₐ[R] (HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) :=
  FreeAlgebra.lift R (fun x : Block => harmonicSplit (x.1 + 1) x.2)

theorem harmonicComul_letter (n : ℕ) (sign : Bool) :
    harmonicComul (harmonicLetter (R := R) n sign) = harmonicSplit n sign := by
  cases n with
  | zero =>
    cases sign <;> simp [harmonicSplit, harmonicLetter, Algebra.TensorProduct.one_def]
  | succ k => exact FreeAlgebra.lift_ι_apply _ _

theorem harmonicComul_block (k : ℕ) (s : Bool) :
    harmonicComul (FreeAlgebra.ι R (k, s)) =
      FreeAlgebra.ι R (k, s) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R (k, s) +
        ∑ j ∈ Finset.range k, ∑ e : Bool,
          FreeAlgebra.ι R (j, e) ⊗ₜ[R] FreeAlgebra.ι R (k - (j + 1), s ^^ e) := by
  change harmonicComul (harmonicLetter (k + 1) s) = _
  rw [harmonicComul_letter, harmonicSplit, Finset.sum_range_succ', Finset.sum_range_succ]
  have hleft : (∑ e : Bool, harmonicLetter (R := R) (k + 1) e ⊗ₜ[R]
      harmonicLetter (R := R) (k + 1 - (k + 1)) (s ^^ e)) = FreeAlgebra.ι R (k, s) ⊗ₜ[R] 1 := by
    cases s <;> simp [harmonicLetter]
  have hright : (∑ e : Bool, harmonicLetter (R := R) 0 e ⊗ₜ[R]
      harmonicLetter (R := R) (k + 1 - 0) (s ^^ e)) = 1 ⊗ₜ[R] FreeAlgebra.ι R (k, s) := by
    cases s <;> simp [harmonicLetter]
  rw [hleft, hright]
  have hmid : (∑ j ∈ Finset.range k, ∑ e : Bool, harmonicLetter (R := R) (j + 1) e ⊗ₜ[R]
      harmonicLetter (R := R) (k + 1 - (j + 1)) (s ^^ e)) =
      ∑ j ∈ Finset.range k, ∑ e : Bool, FreeAlgebra.ι R (j, e) ⊗ₜ[R]
        FreeAlgebra.ι R (k - (j + 1), s ^^ e) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show k + 1 - (j + 1) = k - (j + 1) + 1 by have := Finset.mem_range.mp hj; omega]
    rfl
  rw [hmid]
  abel

private def symTensor (a b : HarmonicAlgebra R) : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R :=
  a ⊗ₜ[R] b + b ⊗ₜ[R] a

private theorem sum_reflect_color {M : Type*} [AddCommMonoid M] (n : ℕ) (s : Bool)
    (f : ℕ → Bool → M) :
    (∑ k ∈ Finset.range (n + 1), ∑ c : Bool, f (n - k) (s ^^ c)) =
      ∑ k ∈ Finset.range (n + 1), ∑ c : Bool, f k c := by
  rw [← Finset.sum_range_reflect (fun k => ∑ c : Bool, f k c) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.add_sub_cancel]
  cases s <;> simp [add_comm]

private theorem sum_reflect_tensor (n : ℕ) (s : Bool)
    (f : HarmonicAlgebra R → HarmonicAlgebra R) :
    (∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
      harmonicLetter (R := R) k c ⊗ₜ[R] f (harmonicLetter (n - k) (s ^^ c))) =
    ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
      harmonicLetter (R := R) (n - k) (s ^^ c) ⊗ₜ[R] f (harmonicLetter k c) := by
  convert sum_reflect_color n s
    (fun k c => harmonicLetter (R := R) (n - k) (s ^^ c) ⊗ₜ[R] f (harmonicLetter k c)) using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [Nat.sub_sub_self hkn]

private theorem tensorAction_harmonicSplit (D : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R)
    (n : ℕ) (s : Bool) :
    tensorAction D (harmonicSplit n s) =
      ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
        symTensor (D (harmonicLetter k c)) (harmonicLetter (n - k) (s ^^ c)) := by
  simp only [harmonicSplit, map_sum, tensorAction, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, symTensor, Finset.sum_add_distrib]
  congr 1
  exact sum_reflect_tensor n s D

/-- Primitivity in the signed harmonic free algebra. -/
def HarmonicPrimitive (p : HarmonicAlgebra R) : Prop :=
  harmonicComul p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p

def boundaryTerm (p q : HarmonicAlgebra R) (n : ℕ) (s : Bool) : HarmonicAlgebra R :=
  p * harmonicLetter n s + harmonicLetter n s * q

private theorem harmonicComul_boundaryTerm {p q : HarmonicAlgebra R}
    (hp : HarmonicPrimitive p) (hq : HarmonicPrimitive q) (n : ℕ) (s : Bool) :
    harmonicComul (boundaryTerm p q n s) =
      ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
        symTensor (boundaryTerm p q k c) (harmonicLetter (n - k) (s ^^ c)) := by
  unfold HarmonicPrimitive at hp hq
  simp only [boundaryTerm, map_add, map_mul, hp, hq, harmonicComul_letter, harmonicSplit,
    add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, symTensor, TensorProduct.add_tmul, TensorProduct.tmul_add,
    Finset.sum_add_distrib]
  rw [sum_reflect_tensor n s (p * ·), sum_reflect_tensor n s (· * q)]
  abel

def signedBoundary (p q : ℕ → Bool → HarmonicAlgebra R) (i n : ℕ) (s : Bool) :
    HarmonicAlgebra R :=
  ∑ e : Bool, boundaryTerm (p i e) (q i e) n (s ^^ e)

private theorem harmonicComul_signedBoundary {p q : ℕ → Bool → HarmonicAlgebra R}
    {i : ℕ} (hp : ∀ c, HarmonicPrimitive (p i c)) (hq : ∀ c, HarmonicPrimitive (q i c))
    (n : ℕ) (s : Bool) :
    harmonicComul (signedBoundary p q i n s) =
      ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
        symTensor (signedBoundary p q i k c) (harmonicLetter (n - k) (s ^^ c)) := by
  simp only [signedBoundary, map_sum, harmonicComul_boundaryTerm (hp _) (hq _)]
  calc
    _ = ∑ e : Bool, ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
        symTensor (boundaryTerm (p i e) (q i e) k (c ^^ e))
          (harmonicLetter (n - k) (s ^^ c)) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro k _
      cases e <;> cases s <;> simp [add_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp [symTensor, TensorProduct.add_tmul, TensorProduct.tmul_add, Finset.sum_add_distrib]

private def pairAt (s : Bool) (n : ℕ) :
    (Bool → HarmonicAlgebra R) →+ (HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) where
  toFun f := ∑ c : Bool, symTensor (f c) (harmonicLetter n (s ^^ c))
  map_zero' := by simp [symTensor]
  map_add' f g := by
    simp only [Pi.add_apply, symTensor, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Finset.sum_add_distrib]
    abel

/-- Racinet's generator calculation, with the finitely many terms below the
shift isolated as the diagonal cancellation condition of §4.3.8. -/
theorem shiftedBoundary_isCoderivation
    {D : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R}
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (m : ℕ) (p q : ℕ → Bool → HarmonicAlgebra R)
    (hp : ∀ i < m, ∀ c, HarmonicPrimitive (p i c))
    (hq : ∀ i < m, ∀ c, HarmonicPrimitive (q i c))
    (hshift : ∀ n c, D (harmonicLetter n c) = ∑ i ∈ Finset.range m, signedBoundary p q i (i + n) c)
    (hcancel : ∀ j c,
      (∑ i ∈ Finset.range m, if j < i then signedBoundary p q i (i - 1 - j) c else 0) = 0) :
    IsCoderivation harmonicComul.toLinearMap D := by
  apply IsCoderivation.of_freeAlgebra_generators hD
  rintro ⟨k, s⟩
  let n := k + 1
  change harmonicComul (D (harmonicLetter n s)) = tensorAction D (harmonicComul (harmonicLetter n s))
  rw [hshift, harmonicComul_letter, tensorAction_harmonicSplit, map_sum]
  have hl : (∑ i ∈ Finset.range m, harmonicComul (signedBoundary p q i (i + n) s)) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (n + i + 1),
        pairAt s (n + i - j) (signedBoundary p q i j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [harmonicComul_signedBoundary (hp i (Finset.mem_range.mp hi)) (hq i (Finset.mem_range.mp hi))]
    simp only [Nat.add_comm i n, pairAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hl, sum_shifted_coproduct m n (signedBoundary p q) (pairAt s)]
  · simp only [hshift, pairAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, symTensor,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.range m) (t := Finset.range (n + 1))]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  · intro j
    funext c
    rw [Pi.zero_apply, ← hcancel j c, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : j < i <;> simp [h]

/-- Restriction of the zero-letter derivative to the harmonic alphabet,
where a weight `k+1` letter has `k` initial zeros. -/
noncomputable def lowerHarmonicWeight : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  freeDerivation (fun x : Block => x.1 • harmonicLetter x.1 x.2)

@[simp] theorem lowerHarmonicWeight_letter_zero (s : Bool) :
    lowerHarmonicWeight (harmonicLetter (R := R) 0 s) = 0 := by
  cases s <;> simp [harmonicLetter, lowerHarmonicWeight]

@[simp] theorem lowerHarmonicWeight_letter_succ (n : ℕ) (s : Bool) :
    lowerHarmonicWeight (harmonicLetter (R := R) (n + 1) s) = n • harmonicLetter n s :=
  freeDerivation_ι _ _

private theorem sum_reflect_weight (n : ℕ) (s : Bool) :
    (∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
      k • (harmonicLetter (R := R) (n - k) (s ^^ c) ⊗ₜ[R] harmonicLetter k c)) =
    ∑ k ∈ Finset.range (n + 1), ∑ c : Bool,
      (n - k) • (harmonicLetter (R := R) k c ⊗ₜ[R] harmonicLetter (R := R) (n - k) (s ^^ c)) := by
  convert sum_reflect_color n s
    (fun k c => (n - k) • (harmonicLetter (R := R) k c ⊗ₜ[R]
      harmonicLetter (n - k) (s ^^ c))) using 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem nsmul_tmul (k : ℕ) (a b : HarmonicAlgebra R) :
    (k • a) ⊗ₜ[R] b = k • (a ⊗ₜ[R] b) :=
  map_nsmul ((TensorProduct.mk R (HarmonicAlgebra R) (HarmonicAlgebra R)).flip b) k a

private theorem tmul_nsmul (k : ℕ) (a b : HarmonicAlgebra R) :
    a ⊗ₜ[R] (k • b) = k • (a ⊗ₜ[R] b) :=
  map_nsmul (TensorProduct.mk R (HarmonicAlgebra R) (HarmonicAlgebra R) a) k b

/-- The zero-letter derivative preserves harmonic primitivity, by the
generator calculation suggested in Racinet after Corollary 4.2.6. -/
theorem lowerHarmonicWeight_isCoderivation :
    IsCoderivation (harmonicComul (R := R)).toLinearMap lowerHarmonicWeight := by
  apply IsCoderivation.of_freeAlgebra_generators (freeDerivation_mul _)
  rintro ⟨n, s⟩
  change harmonicComul (lowerHarmonicWeight (harmonicLetter (n + 1) s)) =
    tensorAction lowerHarmonicWeight (harmonicComul (harmonicLetter (n + 1) s))
  rw [lowerHarmonicWeight_letter_succ, map_nsmul, harmonicComul_letter, harmonicComul_letter,
    tensorAction_harmonicSplit, Finset.sum_range_succ']
  simp only [lowerHarmonicWeight_letter_zero, lowerHarmonicWeight_letter_succ,
    symTensor, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, Finset.sum_const_zero,
    show ∀ k, n + 1 - (k + 1) = n - k by intro; omega,
    nsmul_tmul, tmul_nsmul, Finset.sum_add_distrib, harmonicSplit]
  rw [sum_reflect_weight]
  simp only [← Finset.sum_add_distrib, Finset.smul_sum, ← add_nsmul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro c _
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem HarmonicPrimitive.lowerWeight {f : HarmonicAlgebra R} (hf : HarmonicPrimitive f) :
    HarmonicPrimitive (lowerHarmonicWeight f) := by
  have h := LinearMap.congr_fun (lowerHarmonicWeight_isCoderivation (R := R)) f
  have ho : lowerHarmonicWeight (1 : HarmonicAlgebra R) = 0 := freeDerivation_one _
  unfold HarmonicPrimitive at hf ⊢
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf, tensorAction, LinearMap.add_apply,
    map_add, TensorProduct.map_tmul, LinearMap.id_apply, ho, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, add_zero, zero_add] using h

end Ihara
end Zlobin2
