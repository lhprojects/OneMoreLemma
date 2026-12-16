module

public import OML.ZetaBeta.Values
public import OML.ZetaBeta.EulerValues
public import OML.ZetaBeta.Projections
public import OML.ZetaBeta.WeightOne
public import Mathlib.Data.PNat.Equiv
import OAI.NumberTheory.Transcendence.Fields.Pair

/-!
# The change of coordinates over the algebraic numbers

We compare finite subfamilies after adjoining the two weight-one coordinates.
The number of coordinates is preserved, so equality of the generated fields
on these finite sets suffices for algebraic independence in both directions.
-/

@[expose] public noncomputable section

open Complex
open OAI.NumberTheory.Transcendence

namespace ZetaBeta

/-- Equation (2.5) at the even weights. -/
theorem polylog_even (m : ℕ) (hm : m ≠ 0) :
    polylog (2*m) I = I * beta (2*m) +
      (zetaCoefficient (2*m) : ℂ) * bernoulliFactor (2*m) 0 * tatePeriod^(2*m) := by
  rw [polylog_decomposition (by omega), zeta_even_tate m hm]
  ring

/-- Equation (2.5) at the odd weights. -/
theorem polylog_odd (m : ℕ) (hm : m ≠ 0) :
    polylog (2*m+1) I = -(zetaCoefficient (2*m+1) : ℂ) * zetaReal (2*m+1) -
      (bernoulliFactor (2*m+1) (1/4) : ℂ) * tatePeriod^(2*m+1) := by
  rw [polylog_decomposition (by omega), beta_odd_tate m hm]
  ring

private theorem offset_mem (K : IntermediateField qbar ℂ) (hπ : (Real.pi : ℂ) ∈ K)
    (i : ℕ ⊕ ℕ) :
    2 * polylog (weight i) I - factor i * specialValues i ∈ K := by
  have ht := (tatePeriod_mem_iff_pi K).mpr hπ
  have h (c : ℚ) (n : ℕ) : (c : ℂ) * tatePeriod^n ∈ K :=
    K.mul_mem (SubfieldClass.ratCast_mem K c) (pow_mem ht n)
  cases i with
  | inl j =>
    simp only [weight, Sum.elim_inl, factor, specialValues]
    rw [show 2*j + 3 = 2*(j+1) + 1 by omega, polylog_odd (j+1) (by omega), zetaFactor_eq]
    convert h (-2 * bernoulliFactor (2*(j+1)+1) (1/4)) (2*(j+1)+1) using 1
    push_cast
    ring
  | inr j =>
    simp only [weight, Sum.elim_inr, factor, specialValues]
    rw [show 2*j + 2 = 2*(j+1) by omega, polylog_even (j+1) (by omega)]
    convert h (2 * zetaCoefficient (2*(j+1)) * bernoulliFactor (2*(j+1)) 0) (2*(j+1)) using 1
    push_cast
    ring

private theorem polylog_mem_iff (K : IntermediateField qbar ℂ) (hπ : (Real.pi : ℂ) ∈ K)
    (i : ℕ ⊕ ℕ) : polylog (weight i) I ∈ K ↔ specialValues i ∈ K := by
  have hoff := offset_mem K hπ i
  have hf : factor i ∈ K := K.algebraMap_mem ⟨_, factor_mem i⟩
  have ht : (2 : ℂ) ∈ K := by simp
  constructor
  · intro h
    have ha := K.div_mem (K.sub_mem (K.mul_mem ht h) hoff) hf
    rwa [sub_sub_cancel, mul_div_cancel_left₀ _ (factor_ne_zero i)] at ha
  · intro h
    have ha := K.div_mem (K.add_mem hoff (K.mul_mem hf h)) ht
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at ha

abbrev CoordinateIndex := (ℕ ⊕ ℕ) ⊕ Bool

/-- The period coordinates indexed in the order of the real family. -/
def alignedPeriods : CoordinateIndex → ℂ :=
  Sum.elim (fun i => polylog (weight i) I) periods

private theorem align :
    AlgebraicIndependent qbar polylogFamily ↔ AlgebraicIndependent qbar alignedPeriods := by
  let f : CoordinateIndex → ℕ ⊕ Bool := Sum.map (fun i => weight i - 2) id
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) he <;> simp [f] at he ⊢
    · apply weight_injective
      have := weight_ge a
      have := weight_ge b
      omega
    · exact he
  have hsurj : Function.Surjective f := by
    rintro (n | b)
    · obtain ⟨i, hi⟩ := weight_surjective (show 2 ≤ n + 2 by omega)
      exact ⟨.inl i, by simp [f, hi]⟩
    · exact ⟨.inr b, rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : polylogFamily ∘ e = alignedPeriods := by
    funext j
    cases j with
    | inl i =>
      change polylog (weight i - 2 + 2) I = polylog (weight i) I
      rw [Nat.sub_add_cancel (weight_ge i)]
    | inr => rfl
  rw [← he, algebraicIndependent_equiv]

private theorem adjoin_le_of_mem {a b : CoordinateIndex → ℂ}
    {s : Set CoordinateIndex} (hs : ∀ t, Sum.inr t ∈ s)
    (hc : ∀ K : IntermediateField qbar ℂ, (∀ t, b (.inr t) ∈ K) →
      ∀ i, b i ∈ K → a i ∈ K) :
    IntermediateField.adjoin qbar (Set.range fun i : s => a i) ≤
      IntermediateField.adjoin qbar (Set.range fun i : s => b i) := by
  let K := IntermediateField.adjoin qbar (Set.range fun i : s => b i)
  have hb (i : s) : b i ∈ K := IntermediateField.subset_adjoin qbar _ ⟨i, rfl⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  exact hc K (fun t => hb ⟨.inr t, hs t⟩) i (hb i)

/-- The field equality of Proposition 2.2, valid for every selection of weights
once the two weight-one coordinates are included. -/
theorem coordinate_fields_eq (s : Set CoordinateIndex) (hs : ∀ t, Sum.inr t ∈ s) :
    IntermediateField.adjoin qbar (Set.range fun i : s => alignedPeriods i) =
      IntermediateField.adjoin qbar (Set.range fun i : s => family i) := by
  apply le_antisymm
  · apply adjoin_le_of_mem hs
    intro K hb i hi
    have hπ : (Real.pi : ℂ) ∈ K := hb false
    have ht := (tatePeriod_mem_iff_pi K).mpr hπ
    cases i with
    | inl j => exact (polylog_mem_iff K hπ j).mpr hi
    | inr b =>
      cases b with
      | false => exact ht
      | true =>
        change liOne ∈ K
        rw [liOne_eq]
        exact K.add_mem (K.div_mem (K.neg_mem (hb true)) (by simp)) (K.div_mem ht (by simp))
  · apply adjoin_le_of_mem hs
    intro K hb i hi
    have ht : tatePeriod ∈ K := hb false
    have hπ := (tatePeriod_mem_iff_pi K).mp ht
    cases i with
    | inl j => exact (polylog_mem_iff K hπ j).mp hi
    | inr b =>
      cases b with
      | false => exact hπ
      | true =>
        change (Real.log 2 : ℂ) ∈ K
        rw [show (Real.log 2 : ℂ) = 2 * (tatePeriod / 8 - liOne) by rw [liOne_eq]; ring]
        exact K.mul_mem (by simp) (K.sub_mem (K.div_mem ht (by simp)) (hb true))

private theorem transfer {a b : CoordinateIndex → ℂ} (ha : AlgebraicIndependent qbar a)
    (he : ∀ s : Set CoordinateIndex, (∀ t, Sum.inr t ∈ s) →
      IntermediateField.adjoin qbar (Set.range fun i : s => a i) =
        IntermediateField.adjoin qbar (Set.range fun i : s => b i)) :
    AlgebraicIndependent qbar b := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let u := s ∪ Set.range (Sum.inr : Bool → CoordinateIndex)
  have hu : u.Finite := hs.union (Set.finite_range _)
  let : Finite u := hu.to_subtype
  have hbu : AlgebraicIndependent qbar (fun i : u => b i) := by
    apply (ha.comp (fun i : u => i.val) Subtype.val_injective).replace_of_finite
    intro i
    rw [← he u (fun t => .inr ⟨t, rfl⟩)]
    let K := IntermediateField.adjoin qbar (Set.range fun i : u => a i)
    exact isAlgebraic_algebraMap (R := K) (A := ℂ)
      ⟨_, IntermediateField.subset_adjoin qbar _ ⟨i, rfl⟩⟩
  exact hbu.comp (Set.inclusion (show s ⊆ u from Set.subset_union_left))
    (Set.inclusion_injective _)

/-- Independence at i is equivalent to joint independence of the real family. -/
theorem coordinates_iff :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily ↔
    AlgebraicIndependent (algebraicClosure ℚ ℂ) family := by
  rw [align]
  exact ⟨fun h => transfer h coordinate_fields_eq,
    fun h => transfer h (fun s hs => (coordinate_fields_eq s hs).symm)⟩

theorem depthOne_ker_iff :
    RingHom.ker depthOnePeriodMap = ⊥ ↔ AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily := by
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact algebraicIndependent_iff_injective_aeval.symm

/-- The family in (1.1), with the two constants first and m starting at one. -/
def positiveFamily : Bool ⊕ (ℕ+ ⊕ ℕ+) → ℂ :=
  Sum.elim constants (Sum.elim (fun m : ℕ+ => (zetaReal (2*(m : ℕ)+1) : ℂ))
    (fun m : ℕ+ => (beta (2*(m : ℕ)) : ℂ)))

theorem positiveFamily_iff :
    AlgebraicIndependent qbar family ↔ AlgebraicIndependent qbar positiveFamily := by
  let e := (Equiv.sumComm (ℕ ⊕ ℕ) Bool).trans (Equiv.sumCongr (Equiv.refl Bool)
    (Equiv.sumCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm))
  apply algebraicIndependent_equiv' e
  funext i
  rcases i with (j | j) | b
  · change (zetaReal (2*(j+1)+1) : ℂ) = zetaReal (2*j+3)
    rw [show 2*(j+1)+1 = 2*j+3 by omega]
  · change (beta (2*(j+1)) : ℂ) = beta (2*j+2)
    rw [show 2*(j+1) = 2*j+2 by omega]
  · rfl

/-- The images of T₀, T₁, T₂, ... in (4.1). -/
def periodByWeight : ℕ → ℂ
  | 0 => tatePeriod
  | 1 => liOne
  | n+2 => polylog (n+2) I

theorem periodByWeight_eq :
    periodByWeight = fun n : ℕ =>
      if n = 0 then 2 * (Real.pi : ℂ) * I
      else if n = 1 then -Complex.log (1 - I)
      else ∑' a : ℕ, I^(a+1) / (a+1 : ℂ)^n := by
  funext n
  rcases n with (_ | _ | n)
  · rfl
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact polylog_series (by omega) norm_I

private def periodIndex : ℕ ≃ ℕ ⊕ Bool where
  toFun
    | 0 => .inr false
    | 1 => .inr true
    | n+2 => .inl n
  invFun
    | .inr false => 0
    | .inr true => 1
    | .inl n => n+2
  left_inv := by rintro (_ | _ | n) <;> rfl
  right_inv := by rintro (n | (_ | _)) <;> rfl

/-- Theorem 4.2 with polynomial variables numbered exactly as in (4.1). -/
theorem depthOne_by_weight_iff :
    RingHom.ker (MvPolynomial.aeval (R := qbar) periodByWeight) = ⊥ ↔
      RingHom.ker depthOnePeriodMap = ⊥ := by
  rw [depthOne_ker_iff, ← RingHom.injective_iff_ker_eq_bot,
    ← algebraicIndependent_iff_injective_aeval]
  apply algebraicIndependent_equiv' periodIndex
  funext n
  rcases n with (_ | _ | n) <;> rfl

end ZetaBeta
