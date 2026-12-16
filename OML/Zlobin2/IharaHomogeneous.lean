import OML.Zlobin2.IharaProjection

namespace Zlobin2
namespace Ihara

open scoped BigOperators

variable {R : Type*} [CommRing R]

instance letterFintype : Fintype Letter where
  elems := {.zero, .sign false, .sign true}
  complete x := by
    cases x with
    | zero => simp
    | sign s => cases s <;> simp

theorem wordCoefficient_mul [DecidableEq X] (w : List X) (p q : FreeAlgebra R X) :
    wordCoefficient w (p * q) = ∑ n ∈ Finset.range (w.length + 1),
      wordCoefficient (w.take n) p * wordCoefficient (w.drop n) q := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, Finset.sum_add_distrib]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha, Finset.smul_sum]
  | hword u =>
    induction q using induction_words with
    | hzero => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, Finset.sum_add_distrib]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha, Finset.smul_sum]
    | hword v =>
      rw [← monomial_append, wordCoefficient_monomial]
      simp only [wordCoefficient_monomial]
      by_cases hw : w = u ++ v
      · subst w
        rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single_of_mem u.length (by simp)]
        · simp
        · intro n hn hne
          have h : (u ++ v).take n ≠ u := by
            intro h
            have he := congrArg List.length h
            simp only [List.length_take, List.length_append] at he
            have hl := Finset.mem_range.mp hn
            simp only [List.length_append] at hl
            omega
          simp [h]
      · rw [ite_eq_right hw, Finset.sum_eq_zero]
        intro n _
        by_cases ht : w.take n = u
        · have hd : w.drop n ≠ v := by
            intro h
            exact hw (by simpa only [ht, h] using (List.take_append_drop n w).symm)
          simp [ht, hd]
        · simp [ht]

/-- A word polynomial supported in a single length. -/
def WordHomogeneous (n : ℕ) (p : FreeAlgebra R X) : Prop :=
  ∀ w, w.length ≠ n → wordCoefficient w p = 0

theorem WordHomogeneous.wordCoefficient_mul [DecidableEq X]
    {m : ℕ} {p q : FreeAlgebra R X} (hp : WordHomogeneous m p)
    (w : List X) : wordCoefficient w (p * q) =
      wordCoefficient (w.take m) p * wordCoefficient (w.drop m) q := by
  rw [Ihara.wordCoefficient_mul]
  by_cases hm : m ≤ w.length
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
    intro j hj hjm
    rw [hp, zero_mul]
    simp only [List.length_take]
    have hj' := Finset.mem_range.mp hj
    omega
  · rw [hp (w.take m) (by simp [List.length_take]; omega), zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [hp (w.take j) (by simp [List.length_take]; omega), zero_mul]

theorem WordHomogeneous.mul [DecidableEq X] {m n : ℕ} {p q : FreeAlgebra R X}
    (hp : WordHomogeneous m p) (hq : WordHomogeneous n q) : WordHomogeneous (m + n) (p * q) := by
  intro w hw
  rw [hp.wordCoefficient_mul]
  by_cases ht : (w.take m).length = m
  · rw [hq (w.drop m) (by
      simp only [List.length_take] at ht
      simp only [List.length_drop]
      omega), mul_zero]
  · rw [hp _ ht, zero_mul]

theorem WordHomogeneous.add {n : ℕ} {p q : FreeAlgebra R X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous n q) : WordHomogeneous n (p + q) := by
  intro w hw
  simp only [map_add, hp w hw, hq w hw, add_zero]

theorem WordHomogeneous.sub {n : ℕ} {p q : FreeAlgebra R X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous n q) : WordHomogeneous n (p - q) := by
  intro w hw
  simp only [map_sub, hp w hw, hq w hw, sub_zero]

theorem WordHomogeneous.smul {n : ℕ} {p : FreeAlgebra R X} (hp : WordHomogeneous n p) (r : R) :
    WordHomogeneous n (r • p) := by
  intro w hw
  simp only [map_smul, hp w hw, smul_zero]

theorem wordHomogeneous_letter [DecidableEq X] (x : X) :
    WordHomogeneous 1 (FreeAlgebra.ι R x) := by
  intro w hw
  rw [← show monomial (R := R) [x] = FreeAlgebra.ι R x by simp, wordCoefficient_monomial, ite_eq_right]
  intro h
  exact hw (by simp [h])

theorem wordHomogeneous_monomial [DecidableEq X] (w : List X) :
    WordHomogeneous w.length (monomial (R := R) w) := by
  intro v hv
  rw [wordCoefficient_monomial, ite_eq_right]
  exact fun h => hv (congrArg List.length h)

@[simp] theorem wordCoefficient_twist (s : Bool) (w : Word) (p : IntegralAlgebra R) :
    wordCoefficient w (twist s p) = wordCoefficient (w.map (twistLetter s)) p := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hword v =>
    simp only [twist_monomial, wordCoefficient_monomial]
    have hfun (u : Word) : (u.map (twistLetter s)).map (twistLetter s) = u := by
      induction u with
      | nil => rfl
      | cons a u ih => cases a with
        | zero => simp [twistLetter, ih]
        | sign c => cases s <;> cases c <;> simp [twistLetter, ih]
    have he : w = v.map (twistLetter s) ↔ w.map (twistLetter s) = v := by
      constructor
      · intro h
        rw [h, hfun]
      · intro h
        rw [← h, hfun]
    simp only [he]

theorem WordHomogeneous.twist {m : ℕ} {p : IntegralAlgebra R} (hp : WordHomogeneous m p) (s : Bool) :
    WordHomogeneous m (Ihara.twist s p) := by
  intro w hw
  rw [wordCoefficient_twist, hp _ (by simpa only [List.length_map] using hw)]

private theorem der_letter_homogeneous {m : ℕ} {f : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (x : Letter) :
    WordHomogeneous (m + 1) (der f (FreeAlgebra.ι R x)) := by
  cases x with
  | zero => intro w _; simp
  | sign c =>
    rw [der_signLetter]
    have hletter := wordHomogeneous_letter (R := R) (Letter.sign c)
    exact (by simpa only [Nat.add_comm 1 m] using hletter.mul (hf.twist c) :
      WordHomogeneous (m + 1) (FreeAlgebra.ι R (Letter.sign c) * twist c f)).sub
        ((hf.twist c).mul hletter)

theorem WordHomogeneous.der_monomial {m : ℕ} {f : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (w : Word) : WordHomogeneous (m + w.length) (der f (monomial w)) := by
  induction w with
  | nil => intro v _; simp
  | cons a w ih =>
    rw [monomial_cons, der_mul]
    have h₁ := (der_letter_homogeneous hf a).mul (wordHomogeneous_monomial (R := R) w)
    have h₂ := (wordHomogeneous_letter (R := R) a).mul ih
    rw [show (m + 1) + w.length = m + (a :: w).length by simp; omega] at h₁
    rw [show 1 + (m + w.length) = m + (a :: w).length by simp; omega] at h₂
    exact h₁.add h₂

private theorem der_monomial_sum (f : IntegralAlgebra R) (v : Word) :
    der f (monomial v) = ∑ j ∈ Finset.range v.length,
      monomial (v.take j) * der f (FreeAlgebra.ι R (v[j]?.getD .zero)) * monomial (v.drop (j + 1)) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ', monomial_cons, der_mul, ih, Finset.mul_sum]
    simp only [List.take_succ_cons, List.getElem?_cons_succ, List.drop_succ_cons, monomial_cons,
      List.take_zero, List.getElem?_cons_zero, Option.getD_some, monomial_nil, one_mul]
    simp only [mul_assoc, add_comm, List.drop_zero]

private def wordsOfLength (X : Type*) [Fintype X] [DecidableEq X] : ℕ → Finset (List X)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion (fun x => (wordsOfLength X n).image (x :: ·))

theorem mem_wordsOfLength [Fintype X] [DecidableEq X] {n : ℕ} {w : List X} :
    w ∈ wordsOfLength X n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ n ih => cases w <;> simp [wordsOfLength, ih]

/-- Construct the homogeneous polynomial with the prescribed word coefficients. -/
noncomputable def homogeneousPolynomial [Fintype X] [DecidableEq X] (n : ℕ)
    (f : List X → R) : FreeAlgebra R X :=
  ∑ w ∈ wordsOfLength X n, f w • monomial w

theorem wordCoefficient_homogeneousPolynomial [Fintype X] [DecidableEq X] (n : ℕ)
    (f : List X → R) (w : List X) :
    wordCoefficient w (homogeneousPolynomial n f) = if w.length = n then f w else 0 := by
  simp only [homogeneousPolynomial, map_sum, map_smul, wordCoefficient_monomial]
  by_cases hw : w.length = n
  · rw [ite_eq_left hw, Finset.sum_eq_single_of_mem w (mem_wordsOfLength.mpr hw)]
    · simp [smul_eq_mul]
    · intro v _ hv
      simp [Ne.symm hv]
  · rw [ite_eq_right hw]
    apply Finset.sum_eq_zero
    intro v hv
    have hne : w ≠ v := fun h => hw (h ▸ mem_wordsOfLength.mp hv)
    simp [hne]

theorem homogeneousPolynomial_eq [Fintype X] [DecidableEq X] {p : FreeAlgebra R X} {n : ℕ}
    (hp : WordHomogeneous n p) : homogeneousPolynomial n (fun w => wordCoefficient w p) = p := by
  apply wordCoefficient_ext
  intro w
  rw [wordCoefficient_homogeneousPolynomial]
  by_cases h : w.length = n
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hp w h]

theorem WordHomogeneous.der {m n : ℕ} {f g : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (hg : WordHomogeneous n g) : WordHomogeneous (m + n) (Ihara.der f g) := by
  intro w hw
  rw [← homogeneousPolynomial_eq hg]
  simp only [homogeneousPolynomial, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro v hv
  have hl := mem_wordsOfLength.mp hv
  have h := hf.der_monomial v
  rw [hl] at h
  rw [h w hw, smul_zero]

theorem WordHomogeneous.bracket {m n : ℕ} {f g : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (hg : WordHomogeneous n g) : WordHomogeneous (m + n) (Ihara.bracket f g) := by
  unfold Ihara.bracket
  have hgf : WordHomogeneous (m + n) (g * f) := by simpa only [Nat.add_comm n m] using hg.mul hf
  have hdgf : WordHomogeneous (m + n) (Ihara.der g f) := by simpa only [Nat.add_comm n m] using hg.der hf
  exact (((hf.mul hg).sub hgf).add (hf.der hg)).sub hdgf

private theorem wordCoefficient_derTerm {m j : ℕ} {f : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (w v : Word) (hj : j < v.length) :
    wordCoefficient w (monomial (v.take j) * der f (FreeAlgebra.ι R (v[j]?.getD .zero)) *
      monomial (v.drop (j + 1))) =
      (if w.take j = v.take j ∧ w.drop (j + m + 1) = v.drop (j + 1) then
        wordCoefficient ((w.drop j).take (m + 1)) (der f (FreeAlgebra.ι R (v[j]?.getD .zero)))
      else 0) := by
  have hl : WordHomogeneous j (monomial (R := R) (v.take j)) := by
    simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] using
      wordHomogeneous_monomial (R := R) (v.take j)
  rw [mul_assoc, hl.wordCoefficient_mul, (der_letter_homogeneous hf _).wordCoefficient_mul,
    List.drop_drop, ← Nat.add_assoc, wordCoefficient_monomial, wordCoefficient_monomial]
  by_cases ha : w.take j = v.take j <;> by_cases hb : w.drop (j + m + 1) = v.drop (j + 1) <;> simp [ha, hb]

private theorem insert_letter_eq_iff (v u z : Word) {j : ℕ} (huj : u.length = j)
    (hj : j < v.length) (x : Letter) :
    v = u ++ x :: z ↔ v.take j = u ∧ v.drop (j + 1) = z ∧ v[j]?.getD .zero = x := by
  constructor
  · intro h
    subst v
    subst j
    simp
  · rintro ⟨hu, hz, hx⟩
    have hv : v = v.take j ++ v[j] :: v.drop (j + 1) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at hx
    simpa only [hu, hz, hx] using hv

/-- Coefficients of an Ihara derivation can be read by deleting one window
of length `m+1` in the output and restoring the differentiated letter. -/
theorem wordCoefficient_der {m n : ℕ} {f g : IntegralAlgebra R}
    (hf : WordHomogeneous m f) (hg : WordHomogeneous n g) (w : Word) (hw : w.length = m + n) :
    wordCoefficient w (Ihara.der f g) = ∑ j ∈ Finset.range n, ∑ x : Letter,
      wordCoefficient (w.take j ++ x :: w.drop (j + m + 1)) g *
        wordCoefficient ((w.drop j).take (m + 1)) (der f (FreeAlgebra.ι R x)) := by
  conv_lhs => rw [← homogeneousPolynomial_eq hg]
  simp only [homogeneousPolynomial, map_sum, map_smul]
  have hsum : (∑ v ∈ wordsOfLength Letter n,
      wordCoefficient v g • wordCoefficient w (der f (monomial v))) =
      ∑ v ∈ wordsOfLength Letter n, ∑ j ∈ Finset.range n,
        wordCoefficient v g * wordCoefficient w
          (monomial (v.take j) * der f (FreeAlgebra.ι R (v[j]?.getD .zero)) * monomial (v.drop (j + 1))) := by
    apply Finset.sum_congr rfl
    intro v hv
    conv_lhs => rw [der_monomial_sum, map_sum, Finset.smul_sum, mem_wordsOfLength.mp hv]
    rfl
  rw [hsum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  let pre := w.take j
  let post := w.drop (j + m + 1)
  let b (v : Word) := wordCoefficient v g
  let a (x : Letter) := wordCoefficient ((w.drop j).take (m + 1)) (der f (FreeAlgebra.ι R x))
  have hpre : pre.length = j := by simp [pre, hw, Nat.min_eq_left (by omega : j ≤ m + n)]
  have hpost : post.length = n - (j + 1) := by simp [post, hw]; omega
  change _ = ∑ x : Letter, b (pre ++ x :: post) * a x
  calc
    _ = ∑ v ∈ wordsOfLength Letter n, ∑ x : Letter,
        if v = pre ++ x :: post then b v * a x else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hjv : j < v.length := (mem_wordsOfLength.mp hv).symm ▸ hjn
      rw [wordCoefficient_derTerm hf w v hjv, Finset.sum_eq_single_of_mem (v[j]?.getD .zero) (Finset.mem_univ _)]
      · simp only [insert_letter_eq_iff v pre post hpre hjv]
        change b v * (if pre = v.take j ∧ post = v.drop (j + 1) then a _ else 0) = _
        by_cases h₁ : v.take j = pre <;> by_cases h₂ : v.drop (j + 1) = post <;>
          simp [h₁, h₂, Ne.symm]
      · intro x _ hx
        simp only [insert_letter_eq_iff v pre post hpre hjv]
        simp [Ne.symm hx]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single_of_mem (pre ++ x :: post)]
      · simp
      · apply mem_wordsOfLength.mpr
        simp only [List.length_append, List.length_cons, hpre, hpost]
        omega
      · intro v _ hv
        simp [hv]

end Ihara
end Zlobin2
