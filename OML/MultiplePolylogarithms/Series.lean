module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The series in Section 1

The entries of a chain are stored one below their positive values.
The cutoffs keep the largest index at most N. In particular the
definition of Li also handles conditional convergence in the outer sum.
-/

@[expose] public noncomputable section
namespace PolylogDepth

open Filter Finset Topology
variable {d n : ℕ}

def weight (s : Fin d → ℕ) := ∑ i, s i

abbrev Composition (d n : ℕ) := {s : Fin d → ℕ // (∀ i, 0 < s i) ∧ weight s = n}

abbrev Chain (d : ℕ) := {m : Fin d → ℕ // StrictAnti m}

def index (m : Chain d) (i : Fin d) : ℕ := m.val i + 1

def prefixProduct (z : Fin d → ℂ) (i : Fin d) : ℂ := ∏ j ∈ Iic i, z j

def radial (z : Fin d → ℂ) : Prop := ∀ i, ‖prefixProduct z i‖ ≤ 1

def term (s : Fin d → ℕ) (z : Fin d → ℂ) (m : Chain d) : ℂ :=
  (∏ i, z i ^ index m i) / ∏ i, (index m i : ℂ) ^ s i

theorem finite_cutoff (d N : ℕ) :
    {m : Chain d | ∀ i, index m i ≤ N}.Finite :=
  ((Set.Finite.pi fun _ : Fin d => Set.finite_Iio N).preimage
    (Subtype.val_injective (p := StrictAnti)).injOn).subset fun _ h i _ => h i

def cutoff (d N : ℕ) := (finite_cutoff d N).toFinset

@[simp] theorem mem_cutoff {m : Chain d} {N : ℕ} :
    m ∈ cutoff d N ↔ ∀ i, index m i ≤ N := Set.Finite.mem_toFinset _

theorem mem_cutoff_first {m : Chain (d + 1)} {N : ℕ} :
    m ∈ cutoff (d + 1) N ↔ index m 0 ≤ N :=
  mem_cutoff.trans ⟨fun h => h 0, fun h i =>
    (Nat.succ_le_succ (m.property.antitone (Fin.zero_le i))).trans h⟩

theorem tendsto_cutoff (d : ℕ) : Tendsto (cutoff d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ N in atTop, ∀ m ∈ s, m ∈ cutoff d N
  simp only [eventually_all_finset, mem_cutoff]
  exact fun m _ => eventually_all.mpr fun i => eventually_ge_atTop _

def partialSum (s : Fin d → ℕ) (z : Fin d → ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ cutoff d N, term s z m

def Converges (s : Fin d → ℕ) (z : Fin d → ℂ) : Prop :=
  ∃ x, Tendsto (partialSum s z) atTop (𝓝 x)

def Li (s : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  limUnder atTop (partialSum s z)

theorem li_of_summable {s : Fin d → ℕ} {z : Fin d → ℂ} (h : Summable (term s z)) :
    Converges s z ∧ Li s z = ∑' m, term s z m := by
  have ht : Tendsto (partialSum s z) atTop (𝓝 (∑' m, term s z m)) :=
    h.hasSum.comp (tendsto_cutoff d)
  exact ⟨⟨_, ht⟩, ht.limUnder_eq⟩

/-- In an ordinary index the first entry must be at least two. -/
def Admissible (s : List ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∃ a t, s = a :: t ∧ 2 ≤ a

def mzv (s : List ℕ) : ℝ :=
  ∑' m : Chain s.length, ∏ i, 1 / (index m i : ℝ) ^ s.get i

theorem mzv_eq_tsum (s : List ℕ) :
    (mzv s : ℂ) = ∑' m, term s.get 1 m := by
  simp [mzv, term, Complex.ofReal_tsum]

/-- Reindex from the paper's order to strictly increasing tuples. -/
def reverseChain (d : ℕ) : Chain d ≃ {m : Fin d → ℕ // StrictMono m} where
  toFun m := ⟨fun i => m.val i.rev, fun _ _ h => m.2 (Fin.rev_lt_rev.mpr h)⟩
  invFun m := ⟨fun i => m.val i.rev, fun _ _ h => m.2 (Fin.rev_lt_rev.mpr h)⟩
  left_inv m := Subtype.ext (by funext i; simp)
  right_inv m := Subtype.ext (by funext i; simp)

/-- Reversing the chain requires reversing both input vectors.
This identity is termwise, so no sum is rearranged. -/
theorem term_reverse (s : Fin d → ℕ) (z : Fin d → ℂ) (m : Chain d) :
    term s z m =
      (∏ i, z i.rev ^ ((reverseChain d m).val i + 1)) /
        ∏ i, (((reverseChain d m).val i + 1 : ℕ) : ℂ) ^ s i.rev := by
  unfold term
  rw [← Equiv.prod_comp Fin.revPerm (fun i => z i ^ index m i),
    ← Equiv.prod_comp Fin.revPerm (fun i => (index m i : ℂ) ^ s i)]
  rfl

/-- Increasing-index formula, in exactly the convention of
OpenAI's MixedTate.Hoffman.mzv. This conversion is independent of
the optional package. -/
theorem mzv_reverse (s : List ℕ) :
    mzv s = ∑' m : {m : Fin s.reverse.length → ℕ // StrictMono m},
      ∏ i, 1 / ((m.val i : ℝ) + 1) ^ s.reverse.get i := by
  let e := finCongr s.length_reverse
  let a : Fin s.length → ℕ := fun i => s.reverse.get (e.symm i)
  have he : ∀ i, a i = s.get i.rev := by
    intro i
    simp [a, e, List.get_eq_getElem, List.getElem_reverse, Fin.val_rev]
    congr 1
    omega
  let g (l : ℕ) (u : Fin l → ℕ) :=
    ∑' m : {m : Fin l → ℕ // StrictMono m}, ∏ i, 1 / ((m.val i : ℝ) + 1) ^ u i
  have cast_eq (l l' : ℕ) (h : l = l') (u : Fin l → ℕ) :
      g l' (fun i => u ((finCongr h).symm i)) = g l u := by subst l'; rfl
  change _ = g _ s.reverse.get
  rw [← cast_eq _ _ s.length_reverse s.reverse.get]
  change _ = g _ a
  unfold mzv g
  rw [← (reverseChain s.length).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [← Equiv.prod_comp Fin.revPerm (fun i => 1 / (index m i : ℝ) ^ s.get i)]
  simp [he, index, reverseChain, Fin.revPerm]

end PolylogDepth
