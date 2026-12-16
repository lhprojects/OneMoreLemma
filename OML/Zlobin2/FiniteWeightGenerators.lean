import OML.Zlobin2.GradedPresentation
import Mathlib.Tactic.FinCases

namespace Zlobin2

/-- The selected variables of the comparison, in increasing weight. An integer
records the exponent and the negativity of each series sign. -/
def selectedSeriesIndices : Vector (List ℤ) 18 :=
  ⟨#[[-1], [2], [-3], [-3, 1], [-5], [-3, 1, 1], [-5, 1], [-3, 1, 1, 1],
    [-7], [-5, 1, 1], [-3, 3, 1], [-3, 1, 1, 1, 1], [-7, 1], [-5, 3], [-5, 1, 1, 1],
    [-3, 3, 1, 1], [-3, 1, 1, 1, 1, 1], [6, 2]], rfl⟩

def blocksOfSignedIndices (u : List ℤ) : List Block :=
  u.map fun k => (k.natAbs - 1, decide (k < 0))

/-- The selected variables implementing the generator list in the proof. -/
def selectedGenerator (i : Fin 18) : AdmissibleIndex :=
  ⟨blocksOfSignedIndices selectedSeriesIndices[i.val], by
    apply (admissibleBlocksBool_eq_true _).mp
    fin_cases i <;> decide +kernel⟩

def selectedWeights : List ℕ := List.ofFn (fun i => presentationWeight (selectedGenerator i))

theorem selectedWeights_eq :
    selectedWeights = [1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8] := by
  decide +kernel

/-- Exponent vectors of monomials of the given weight, using a fixed order on variables. -/
def exponentVectors : List ℕ → ℕ → List (List ℕ)
  | [], n => if n = 0 then [[]] else []
  | w :: ws, n =>
    (List.range (n / w + 1)).flatMap fun k =>
      (exponentVectors ws (n - w * k)).map (k :: ·)

def weightedExponents (ws es : List ℕ) : ℕ := (ws.zipWith (· * ·) es).sum

theorem mem_exponentVectors_iff (ws es : List ℕ) (n : ℕ) (hp : ∀ w ∈ ws, 0 < w) :
    es ∈ exponentVectors ws n ↔ es.length = ws.length ∧ weightedExponents ws es = n := by
  induction ws generalizing es n with
  | nil =>
    cases es <;> simp [exponentVectors, weightedExponents, eq_comm]
  | cons w ws ih =>
    have hw := hp w (by simp)
    have hws : ∀ v ∈ ws, 0 < v := fun v hv => hp v (by simp [hv])
    cases es with
    | nil =>
      simp [exponentVectors, List.mem_flatMap, List.mem_map]
    | cons k es =>
      constructor
      · intro h
        obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp h
        obtain ⟨t, ht, he⟩ := List.mem_map.mp hj'
        injection he with hej het
        subst j
        subst t
        obtain ⟨hl, hs⟩ := (ih es _ hws).mp ht
        have hle : w * k ≤ n := by
          rw [List.mem_range] at hj
          exact Nat.mul_comm k w ▸ (Nat.le_div_iff_mul_le hw).mp (by omega : k ≤ n / w)
        simp [weightedExponents, hl] at hs ⊢
        omega
      · rintro ⟨hl, hh⟩
        have he : weightedExponents (w :: ws) (k :: es) = w * k + weightedExponents ws es := rfl
        have hle : k * w ≤ n := by rw [he, Nat.mul_comm] at hh; omega
        have hj := (Nat.le_div_iff_mul_le hw).mpr hle
        refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨es, ?_, rfl⟩⟩
        apply (ih es _ hws).mpr
        refine ⟨by simpa using hl, ?_⟩
        rw [he] at hh
        omega

/-- Exponent vectors in the selected variables of weight at most eight. -/
def selectedExponents (n : ℕ) : List (List ℕ) := exponentVectors selectedWeights n

/-- Keep only lower-weight variables, as required for the product columns. -/
def productExponents (n : ℕ) : List (List ℕ) :=
  exponentVectors (selectedWeights.filter (· < n)) n

theorem selectedExponents_counts :
    (List.range 8).map (fun n => (selectedExponents (n + 1)).length) =
      [1, 2, 3, 5, 8, 13, 21, 35] := by
  decide +kernel

theorem productExponents_counts :
    (List.range 8).map (fun n => (productExponents (n + 1)).length) =
      [0, 1, 2, 4, 6, 11, 17, 29] := by
  decide +kernel

theorem exponentVectors_nodup (ws : List ℕ) (n : ℕ) : (exponentVectors ws n).Nodup := by
  induction ws generalizing n with
  | nil => by_cases h : n = 0 <;> simp [exponentVectors, h]
  | cons w ws ih =>
    rw [exponentVectors, List.nodup_flatMap]
    refine ⟨fun k _ => (ih _).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    refine List.nodup_range.imp ?_
    intro k j hn t hk hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    obtain ⟨y, _, he⟩ := List.mem_map.mp hj
    exact hn ((List.cons.inj he).1.symm)

def selectedWeight (i : Fin 18) : ℕ := presentationWeight (selectedGenerator i)

def selectedExponentFinset (n : ℕ) : Finset (List ℕ) := (selectedExponents n).toFinset

/-- Finite exponent lists are the monomials of the indicated weight in the
chosen polynomial variables. -/
noncomputable def selectedExponentEquiv (n : ℕ) :
    {d : Fin 18 →₀ ℕ // Finsupp.weight selectedWeight d = n} ≃ ↥(selectedExponentFinset n) where
  toFun d := ⟨List.ofFn d.val, List.mem_toFinset.mpr (by
    apply (mem_exponentVectors_iff selectedWeights _ n (by rw [selectedWeights_eq]; decide)).mpr
    constructor
    · simp [selectedWeights]
    · have hzip : selectedWeights.zipWith (· * ·) (List.ofFn d.val) =
          List.ofFn (fun i : Fin 18 => selectedWeight i * d.val i) := by
        apply List.ext_getElem <;> simp [selectedWeights, selectedWeight]
      change (List.zipWith (· * ·) selectedWeights (List.ofFn d.val)).sum = n
      rw [hzip, List.sum_ofFn]
      calc
        _ = Finsupp.weight selectedWeight d.val := by rw [Finsupp.weight_eq_sum]; simp [mul_comm]
        _ = n := d.property)⟩
  invFun es := by
    have H := (mem_exponentVectors_iff selectedWeights es.val n
      (by rw [selectedWeights_eq]; decide)).mp (List.mem_toFinset.mp es.property)
    have hlen : es.val.length = 18 := by simpa [selectedWeights] using H.1
    let d : Fin 18 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => es.val.get (Fin.cast hlen.symm i))
    have hd : List.ofFn d = es.val := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi hj
        simp only [List.getElem_ofFn, d, Finsupp.equivFunOnFinite_symm_apply_apply,
          List.get_eq_getElem, Fin.val_cast]
    refine ⟨d, ?_⟩
    have hzip : selectedWeights.zipWith (· * ·) (List.ofFn d) =
          List.ofFn (fun i : Fin 18 => selectedWeight i * d i) := by
      apply List.ext_getElem <;> simp [selectedWeights, selectedWeight]
    rw [Finsupp.weight_eq_sum]
    have hh := H.2
    change (selectedWeights.zipWith (· * ·) (es.val)).sum = n at hh
    rw [← hd, hzip, List.sum_ofFn] at hh
    simpa [mul_comm, nsmul_eq_mul] using hh
  left_inv d := by
    apply Subtype.ext
    ext i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
  right_inv es := by
    apply Subtype.ext
    apply List.ext_getElem
    · have H := (mem_exponentVectors_iff selectedWeights es.val n
        (by rw [selectedWeights_eq]; decide)).mp (List.mem_toFinset.mp es.property)
      simpa [selectedWeights] using H.1.symm
    · intro i hi hj
      simp only [List.getElem_ofFn, Finsupp.equivFunOnFinite_symm_apply_apply, List.get_eq_getElem, Fin.val_cast]

theorem selectedExponentFinset_card (n : ℕ) :
    (selectedExponentFinset n).card = (selectedExponents n).length := by
  exact List.toFinset_card_of_nodup (exponentVectors_nodup selectedWeights n)

end Zlobin2
