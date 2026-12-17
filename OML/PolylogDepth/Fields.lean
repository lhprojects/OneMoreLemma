module

public import OML.PolylogDepth.Paths
public import OML.PolylogDepth.Convergence

/-!
# The fields and algebras of Sections 1 and 9

All composita are taken inside ℂ. Using the same base k for the
intermediate fields makes inclusions between M, K and F literal.
-/

@[expose] public noncomputable section
namespace PolylogDepth
open IntermediateField

abbrev FieldInC := IntermediateField k ℂ

def coeffs (d n : ℕ) : Set ℂ :=
  {z | ∃ (p : PathData) (w : Word), p.allows w ∧ depth w = d ∧ w.length = n ∧
    HasCoefficient p w z}

def overL (S : Set ℂ) : FieldInC := L ⊔ adjoin k S

def F (r : ℕ) : FieldInC := overL {z | ∃ d n, d ≤ r ∧ z ∈ coeffs d n}

def W (j : ℕ) : FieldInC := overL {z | ∃ d n, n ≤ j ∧ z ∈ coeffs d n}

def H : FieldInC := overL {z | ∃ (p : PathData) (w : Word),
  p.S.card ≤ 1 ∧ p.allows w ∧ HasCoefficient p w z}

def base (r j : ℕ) : FieldInC := F r ⊔ W j

/-- A pair of predicates also permits either cutoff to be unbounded. -/
def pathAlgebra (D N : ℕ → Prop) : Subalgebra L ℂ :=
  Algebra.adjoin L {z | ∃ d n, D d ∧ N n ∧ z ∈ coeffs d n}

def A (r j : ℕ) := pathAlgebra (· ≤ r) (· ≤ j)

def seriesValues (d n : ℕ) : Set ℂ :=
  {x | 0 < d ∧ ∃ (s : Composition d n) (z : Fin d → ℂ), (∀ i, z i ∈ k) ∧
    radial z ∧ Converges s.val z ∧ Li s.val z = x}

def K (r : ℕ) : FieldInC := overL {x | ∃ d n, d ≤ r ∧ x ∈ seriesValues d n}

def ordinaryValues (n : ℕ) : Set ℂ :=
  {x | ∃ s : List ℕ, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = x}

def M (r : ℕ) : FieldInC :=
  adjoin k {x | ∃ s : List ℕ, Admissible s ∧ s.length ≤ r ∧ (mzv s : ℂ) = x}

theorem overL_le_iff {S : Set ℂ} {E : FieldInC} :
    overL S ≤ E ↔ L ≤ E ∧ S ⊆ E := by rw [overL, sup_le_iff, adjoin_le_iff]

theorem overL_mem {S : Set ℂ} {x : ℂ} (h : x ∈ S) : x ∈ overL S :=
  (overL_le_iff.mp le_rfl).2 h

theorem overL_mono : Monotone overL := by
  intro S T h
  exact overL_le_iff.mpr ⟨le_sup_left, fun _ hx => overL_mem (h hx)⟩

theorem L_le_F (r : ℕ) : L ≤ F r := le_sup_left
theorem L_le_W (j : ℕ) : L ≤ W j := le_sup_left
theorem L_le_K (r : ℕ) : L ≤ K r := le_sup_left

theorem F_mono : Monotone F := by
  intro a b h
  apply overL_mono
  rintro z ⟨d, n, hd, hz⟩
  exact ⟨d, n, hd.trans h, hz⟩

theorem W_mono : Monotone W := by
  intro a b h
  apply overL_mono
  rintro z ⟨d, n, hn, hz⟩
  exact ⟨d, n, hn.trans h, hz⟩

theorem K_mono : Monotone K := by
  intro a b h
  apply overL_mono
  rintro z ⟨d, n, hd, hz⟩
  exact ⟨d, n, hd.trans h, hz⟩

theorem M_mono : Monotone M := by
  intro a b h
  apply adjoin_le_iff.mpr
  rintro z ⟨s, hs, hd, rfl⟩
  exact subset_adjoin k _ ⟨s, hs, hd.trans h, rfl⟩

theorem coeff_mem_F {d n r : ℕ} {x : ℂ} (h : x ∈ coeffs d n) (hd : d ≤ r) : x ∈ F r :=
  overL_mem ⟨d, n, hd, h⟩

theorem coeff_mem_W {d n j : ℕ} {x : ℂ} (h : x ∈ coeffs d n) (hn : n ≤ j) : x ∈ W j :=
  overL_mem ⟨d, n, hn, h⟩

theorem W_le_F (j : ℕ) : W j ≤ F j := by
  refine overL_le_iff.mpr ⟨L_le_F _, ?_⟩
  rintro z ⟨d, n, hn, p, w, hw, rfl, rfl, hz⟩
  exact coeff_mem_F (n := w.length) ⟨p, w, hw, rfl, rfl, hz⟩ ((depth_le_length w).trans hn)

theorem W_zero : W 0 = L := by
  refine le_antisymm (overL_le_iff.mpr ⟨le_rfl, ?_⟩) (L_le_W _)
  rintro z ⟨d, n, hn, p, w, _, _, rfl, hz⟩
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  rw [hz.unique (coefficient_nil p)]
  exact L.one_mem

theorem K_zero : K 0 = L := by
  refine le_antisymm (overL_le_iff.mpr ⟨le_rfl, ?_⟩) (L_le_K _)
  rintro z ⟨d, _, hd, h, _⟩
  exact (h.not_ge hd).elim

theorem M_zero : M 0 = ⊥ := by
  apply adjoin_eq_bot_iff.mpr
  rintro z ⟨s, ⟨_, a, t, rfl, _⟩, h, _⟩
  simp at h

theorem mzv_mem_M {s : List ℕ} {r : ℕ} (hs : Admissible s) (hr : s.length ≤ r) :
    (mzv s : ℂ) ∈ M r :=
  subset_adjoin k _ ⟨s, hs, hr, rfl⟩

theorem weight_get (s : List ℕ) : weight s.get = s.sum := by
  rw [weight, ← List.sum_ofFn, List.ofFn_get]

theorem mzv_mem_seriesValues {s : List ℕ} (hs : Admissible s) :
    (mzv s : ℂ) ∈ seriesValues s.length s.sum := by
  have hd : 0 < s.length := by obtain ⟨_, a, t, rfl, _⟩ := hs; simp
  exact ⟨hd, ⟨s.get, fun i => hs.1 _ (List.get_mem ..), weight_get s⟩, 1,
    fun _ => k.one_mem, fun i => by simp [prefixProduct],
    (li_of_summable (summable_mzv hs)).1, li_one_eq_mzv hs⟩

theorem M_le_K (r : ℕ) : M r ≤ K r := by
  apply adjoin_le_iff.mpr
  rintro z ⟨s, hs, hd, rfl⟩
  exact overL_mem ⟨s.length, s.sum, hd, mzv_mem_seriesValues hs⟩

theorem li_zero_argument {d : ℕ} (s : Fin d → ℕ) (z : Fin d → ℂ) (i : Fin d)
    (hi : z i = 0) : Li s z = 0 := by
  have ht (m : Chain d) : term s z m = 0 := by
    rw [term, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, index]), zero_div]
  have hp : partialSum s z = (fun _ => 0) := by funext N; simp [partialSum, ht]
  rw [Li, hp]
  exact tendsto_const_nhds.limUnder_eq

/-- The nonzero-argument specialization of Lemma 1.2 used for
the field inclusions. The radial path and its code are witnesses. -/
def RadialWords : Prop :=
  ∀ {d : ℕ} (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ),
    (∀ i, 0 < s i) → radial z → Converges s z → (∀ i, z i ∈ k) → (∀ i, z i ≠ 0) →
    ∃ (p : PathData) (a : Fin (d+1) → Pole), p.allows (code s a) ∧
      HasCoefficient p (code s a) ((-1 : ℂ)^(d+1) * Li s z)

theorem signed_coeff (words : RadialWords) {d n : ℕ} {x : ℂ} (h : x ∈ seriesValues d n) :
    x = 0 ∨ (-1 : ℂ)^d * x ∈ coeffs d n := by
  obtain ⟨hd, s, z, hk, hr, hc, rfl⟩ := h
  cases d with
  | zero => omega
  | succ d =>
    by_cases hz : ∀ i, z i ≠ 0
    · obtain ⟨p, a, ha, hp⟩ := words s.val z s.2.1 hr hc hk hz
      exact Or.inr ⟨p, _, ha, depth_code .., (length_code _ s.2.1 _).trans s.2.2, hp⟩
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    exact Or.inl (li_zero_argument _ _ i hi)

theorem series_mem (words : RadialWords) {d n : ℕ} {x : ℂ} (h : x ∈ seriesValues d n)
    (E : FieldInC) (hE : coeffs d n ⊆ E) : x ∈ E := by
  rcases signed_coeff words h with rfl | hx
  · exact E.zero_mem
  have ht := E.div_mem (hE hx) (pow_mem (E.neg_mem E.one_mem) d)
  rwa [mul_div_cancel_left₀ _ (by simp : (-1 : ℂ)^d ≠ 0)] at ht

theorem K_le_F_of_words (words : RadialWords) (r : ℕ) : K r ≤ F r := by
  refine overL_le_iff.mpr ⟨L_le_F r, ?_⟩
  rintro z ⟨d, n, hd, hz⟩
  exact series_mem words hz _ fun _ h => coeff_mem_F h hd

end PolylogDepth
