import FourRows.Tower
import OML.ReciprocalGamma.GammaRelations
import OML.ReciprocalGamma.Rank

/-! Reciprocal Gamma results with the joint criterion and multiplication formula as parameters. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence
open FourRows

abbrev StartingDen (b : ℕ) := {n : ℕ // b ≤ n}

def piFamily {ι : Type} (x : ι → ℚ) : Option ι → ℂ :=
  fun i => i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (x j))

/-- The sufficient direction of Li Xiang's joint criterion. -/
def JointCriterion : Prop :=
  ∀ (ι : Type) (x : ι → ℚ), (∀ i, Int.fract (x i) ≠ 0) →
    LinearIndependent ℚ (fun i => centered (x i)) → AlgebraicIndependent qbar (numerical x)

theorem piFamily_of_joint {ι : Type} {x : ι → ℚ} (h : AlgebraicIndependent qbar (numerical x)) :
    AlgebraicIndependent qbar (piFamily x) :=
  h.comp (fun i : Option ι => Sum.inr (Sum.inr i))
    (fun _ _ he => Sum.inr.inj (Sum.inr.inj he))

theorem tail_joint_of_criterion (h : JointCriterion) :
    AlgebraicIndependent qbar (numerical fun i : TailDen => reciprocal i.val) :=
  h _ _ (fun i => reciprocal_not_integral _ (by have := i.property; omega)) tail_independent

theorem basis_joint_of_criterion (h : JointCriterion) :
    AlgebraicIndependent qbar (numerical fun i : BasisDen => reciprocal i.val) :=
  h _ _ (fun i => reciprocal_not_integral _ i.property.1) basis_independent

theorem matrix_full_rank_tail (s : Finset TailDen) (N : ℕ) (hN : 0 < N)
    (hd : ∀ i : ↥s, (reciprocal i.val.val).den ∣ N) :
    LinearIndependent ℚ (fun (i : ↥s) (u : (ZMod N)ˣ) =>
      Int.fract (((u : ZMod N).val : ℚ) * reciprocal i.val.val) - 1 / 2) :=
  (centered_li_iff_zmod_weights (fun i : ↥s => reciprocal i.val.val) hN hd).mp
    (tail_independent.comp Subtype.val Subtype.val_injective)

theorem matrix_full_rank_basis (s : Finset BasisDen) (N : ℕ) (hN : 0 < N)
    (hd : ∀ i : ↥s, (reciprocal i.val.val).den ∣ N) :
    LinearIndependent ℚ (fun (i : ↥s) (u : (ZMod N)ˣ) =>
      Int.fract (((u : ZMod N).val : ℚ) * reciprocal i.val.val) - 1 / 2) :=
  (centered_li_iff_zmod_weights (fun i : ↥s => reciprocal i.val.val) hN hd).mp
    (basis_independent.comp Subtype.val Subtype.val_injective)

/-- The polynomial relation applies to every tail containing the four indicated coordinates. -/
theorem dependent_start_of_gauss (gauss : GaussMultiplication) {b : ℕ} (hb : b ≤ 5) :
    ¬ AlgebraicIndependent qbar (piFamily fun i : StartingDen b => reciprocal i.val) := by
  intro ha
  let e : Fin 4 → Option (StartingDen b) :=
    ![none, some ⟨5, hb⟩, some ⟨6, by omega⟩, some ⟨30, by omega⟩]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e, Subtype.ext_iff] at hij ⊢
  have hcomp : piFamily (fun i : StartingDen b => reciprocal i.val) ∘ e = obstructionTuple := by
    funext i
    fin_cases i <;> rfl
  have hr := hcomp ▸ ha.comp e he
  obtain ⟨P, hP, hzero⟩ := polynomial_obstruction_of_gauss gauss
  exact hP (hr.eq_zero_of_aeval_eq_zero P hzero)

theorem optimal_start_of_criterion (h : JointCriterion) (gauss : GaussMultiplication) (b : ℕ) :
    AlgebraicIndependent qbar (piFamily fun i : StartingDen b => reciprocal i.val) ↔ 6 ≤ b := by
  constructor
  · intro hb
    by_contra hb'
    exact dependent_start_of_gauss gauss (by omega) hb
  · intro hb
    let e (i : StartingDen b) : TailDen := ⟨i.val, hb.trans i.property⟩
    have he : Function.Injective e :=
      fun _ _ he => Subtype.ext (congrArg (fun i : TailDen => i.val) he)
    have hcomp : piFamily (fun i : TailDen => reciprocal i.val) ∘ Option.map e =
        piFamily (fun i : StartingDen b => reciprocal i.val) := by
      funext i
      cases i <;> rfl
    exact hcomp ▸ (piFamily_of_joint (tail_joint_of_criterion h)).comp (Option.map e) (Option.map_injective he)

end ReciprocalGamma
