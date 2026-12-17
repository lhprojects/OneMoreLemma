module

public import OML.PolylogDepth.OrdinaryShuffle
public import OML.PolylogDepth.RadialApplications
public import OML.PolylogDepth.RatiosCodes

/-!
# Convergent words after endpoint reduction

At level one the first index is at least two. At level two, when
the first index is one the first pole must be −1. The convergence
proof for this case is in `OrdinaryAlternating`.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Generators Radial Ratios.Shuffle Absolute

variable {d n : ℕ} {P : Finset Pole} {B : Family}

/-- The values of the endpoint-reduced nonempty words. -/
def ReducedWords (P : Finset Pole) (B : Family) : Prop :=
  ∀ d (s : Fin (d+1) → ℕ) (a : Fin (d+1) → Pole),
    (∀ i, 0 < s i) → (∀ i, a i ∈ P) → (s 0 = 1 → a 0 ≠ 1) →
    value (code s a) ∈ rationalProducts B (d+1) (weight s)

theorem signed_radial {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) : radial z := by
  intro i
  rw [prefixProduct,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hz j)

theorem value_code {s : Fin (d+1) → ℕ} {a : Fin (d+1) → Pole} {z : Fin (d+1) → ℂ}
    (hs : ∀ i, 0 < s i) (ha : ∀ i, a i ∈ ({1,-1} : Finset Pole))
    (hz : radial z) (hc : Converges s z) (hp : ∀ i, ratio 1 (a i) = prefixProduct z i) :
    value (code s a) = ((-1 : ℚ)^(d+1)) • Li s z := by
  have hw : intervalPath.allows (code s a) := by
    apply interval_allows (P := {1,-1}) le_rfl
    intro b hb
    obtain ⟨i,rfl⟩ := mem_code.mp hb
    exact ha i
  rw [Algebra.smul_def,eq_ratCast,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
  apply (has_coefficient hw).unique
  obtain ⟨hstart,hend⟩ := ray_limits one_ne_zero hs hz hc hp
  exact ⟨fun r => (-1 : ℂ)^(d+1) * series s (prefixProduct z) r,
    fun r hr => .of_limit (hstart r hr),fun _ => .of_limit hend,fun _ => hend⟩

theorem ordinary_series {s : Fin (d+1) → ℕ} (hs : ∀ i, 0 < s i) (h₀ : 2 ≤ s 0) :
    Li s 1 ∈ ordinary (d+1) (weight s) := by
  have h : Admissible (List.ofFn s) := by
    constructor
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hs i
    · rw [List.ofFn_succ]
      exact ⟨_,_,rfl,h₀⟩
  refine ⟨List.ofFn s,h,List.length_ofFn,List.sum_ofFn,?_⟩
  suffices aux : ∀ j (t : Fin j → ℕ) (l : List ℕ), List.ofFn t = l → Admissible l →
      (mzv l : ℂ) = Li t 1 from aux _ _ _ rfl h
  intro j t l he hl
  have hj : j = l.length := (List.length_ofFn.symm.trans (congrArg List.length he))
  subst j
  have ht : t = l.get := List.ofFn_injective (he.trans (List.ofFn_get _).symm)
  rw [ht,li_one_eq_mzv hl]

theorem reduced_ordinary : ReducedWords {1} ordinary := by
  intro d s a hs ha hfirst
  have h₁ (i) : a i = 1 := Finset.mem_singleton.mp (ha i)
  have h₀ : 2 ≤ s 0 := by
    have := hs 0
    have hne : s 0 ≠ 1 := fun h => hfirst h (h₁ 0)
    omega
  have hz : radial (1 : Fin (d+1) → ℂ) := signed_radial fun _ => by simp
  have hc := (li_of_summable (summable_radial hs h₀ hz)).1
  rw [value_code hs (fun i => by simp [h₁]) hz hc
    (fun i => by simp [prefixProduct,ratio,letterPole,h₁])]
  exact Submodule.smul_mem _ _ (factor_mem (ordinary_series hs h₀))

theorem signed_arguments {a : Fin (d+1) → Pole}
    (ha : ∀ i, a i ∈ ({1,-1} : Finset Pole)) (i) :
    arguments 1 a i = 1 ∨ arguments 1 a i = -1 := by
  have h (j) : a j = 1 ∨ a j = -1 := by simpa using ha j
  cases i using Fin.cases with
  | zero => rcases h 0 with h|h <;> simp [arguments,h,letterPole]
  | succ i =>
    rcases h i.castSucc with h₁|h₁ <;> rcases h i.succ with h₂|h₂ <;>
      simp [arguments,h₁,h₂,letterPole]

theorem reduced_signed : ReducedWords {1,-1} signed := by
  intro d s a hs ha hfirst
  have hz := signed_arguments ha
  have hb (i) : ‖arguments 1 a i‖ ≤ 1 := by
    rcases hz i with h|h <;> simp [h]
  have hr := signed_radial hb
  have hc : Converges s (arguments 1 a) := by
    by_cases h : s 0 = 1
    · have h₀ : a 0 = -1 := by simpa [hfirst h] using ha 0
      exact converges_alternating hs hb h (by simp [arguments,h₀,letterPole])
    · have := hs 0
      exact (li_of_summable (summable_radial hs (by omega) hr)).1
  rw [value_code hs ha hr hc (fun i => (prefix_arguments 1 a i).symm)]
  exact Submodule.smul_mem _ _ (factor_mem ⟨Nat.succ_pos _,⟨s,hs,rfl⟩,_,hz,hc,rfl⟩)

theorem ReducedWords.all (h : ReducedWords P B) (hP : P ⊆ {1,-1}) (w : WordAt P n) :
    value w.val ∈ rationalProducts B (depth w.val) n := by
  apply endpoint_reduction (interval_allows hP w.property.2)
  intro t ht hs he
  have hp (a) (ha : some a ∈ t) := w.property.2 a (ht.subset ha)
  have hd : depth t = depth w.val := ht.countP_eq _
  have hn := ht.length_eq.trans w.property.1
  rw [← hd,← hn]
  obtain ⟨s,a,heq⟩ := exists_code he (show depth t = depth t from rfl) rfl
  suffices aux : ∀ m (s : Fin m → ℕ) (a : Fin m → Pole), (∀ i, 0 < s i) → code s a = t →
      value t ∈ rationalProducts B (depth t) t.length from aux _ s.val a s.property.1 heq
  intro m u b hu hb
  cases m with
  | zero =>
    have he : t = [] := by simpa [code] using hb.symm
    rw [he,value,(has_coefficient (p := intervalPath) (w := []) (by simp [PathData.allows])).unique
      (coefficient_nil intervalPath)]
    exact one_mem_products _
  | succ m =>
    have ha (i) : b i ∈ P := hp _ (hb ▸ mem_code.mpr ⟨i,rfl⟩)
    have hfirst (hs₀ : u 0 = 1) : b 0 ≠ 1 := by
      intro h₀
      apply hs
      simp [← hb,code,List.ofFn_succ,hs₀,h₀]
    rw [← hb,depth_code,length_code _ hu]
    exact h m u b hu ha hfirst

end PolylogDepth.Ordinary
