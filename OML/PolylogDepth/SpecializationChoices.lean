module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Preorder.Finite
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring

/-!
# Quadrangular polylogarithms and finite differences

[the reduction section, label `spec`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex).
The sign and the index conditions are those in
[Rudenko, Definition 5.2, p. 44](https://arxiv.org/pdf/2012.05599v2#page=44).
We take independent differences in the first n + 1 vertices, including
when the prescribed limiting labels have repetitions.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Finset
variable {n : ℕ}

abbrev Slot (n : ℕ) := Fin (n+1)
abbrev Vertex (n : ℕ) := Fin (2*(n / 2)+2)
abbrev Selection (n : ℕ) := Finset (Slot n)

/-- There is one extra vertex in even weight and none in odd weight. -/
def first (i : Slot n) : Vertex n := ⟨i.val, by omega⟩

theorem first_injective : Function.Injective (first (n := n)) :=
  fun i j h => Fin.ext (show (first i).val = (first j).val from congrArg Fin.val h)

/-- The weakly increasing sequences in Rudenko's Definition 5.2. -/
def Allowed (f : Slot n → Vertex n) : Prop :=
  Monotone f ∧ (∀ i j, Even (f i).val → f i = f j → i = j) ∧
  ∀ r ≤ n/2, ∃ i, (f i).val = 2*r ∨ (f i).val = 2*r+1

def words (n : ℕ) : Finset (Slot n → Vertex n) := by
  classical
  exact univ.filter Allowed

theorem mem_words {f : Slot n → Vertex n} : f ∈ words n ↔ Allowed f := by
  classical
  simp [words]

theorem first_mem (n : ℕ) : first ∈ words n := by
  refine mem_words.mpr ⟨fun _ _ h => h, fun _ _ _ h => first_injective h, ?_⟩
  intro r hr
  exact ⟨⟨2*r, by omega⟩, Or.inl rfl⟩

/-- A nondecreasing list with every distinguished vertex has no room
for a repetition or for the extra vertex. -/
theorem missing {f : Slot n → Vertex n} (hf : f ∈ words n) (hne : f ≠ first) :
    ∃ i, ∀ j, f j ≠ first i := by
  by_contra! h
  choose g hg using h
  have hm : StrictMono g := by
    intro i j hij
    by_contra! hji
    have e := (mem_words.mp hf).1 hji
    rw [hg, hg] at e
    exact hij.not_ge e
  rw [hm.eq_id] at hg
  exact hne (funext hg)

def sign (f : Slot n → Vertex n) : ℚ := by
  classical
  exact (-1 : ℚ)^(n/2+1) * (-1 : ℚ)^(univ.filter fun i => Even (f i).val).card

theorem sign_ne (f : Slot n → Vertex n) : sign f ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

def marked (s : Selection n) (v : Vertex n) : Bool := decide (v ∈ s.image first)

@[simp] theorem marked_first (s : Selection n) (i : Slot n) :
    marked s (first i) = true ↔ i ∈ s := by
  simp only [marked, decide_eq_true_eq]
  simp only [mem_image, first_injective.eq_iff, exists_eq_right]

def select {T : Type*} (x y : Vertex n → T) (s : Selection n) (v : Vertex n) : T :=
  if marked s v then y v else x v

@[simp] theorem select_first {T : Type*} (x y : Vertex n → T) (s : Selection n) (i : Slot n) :
    select x y s (first i) = if i ∈ s then y (first i) else x (first i) := by
  simp [select]

private def toggle (i : Slot n) (s : Selection n) : Selection n :=
  if i ∈ s then s.erase i else insert i s

private theorem toggle_toggle (i : Slot n) (s : Selection n) : toggle i (toggle i s) = s := by
  by_cases h : i ∈ s
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

private theorem toggle_ne (i : Slot n) (s : Selection n) : toggle i s ≠ s := by
  intro h
  have he : i ∈ toggle i s ↔ i ∈ s := by rw [h]
  by_cases hi : i ∈ s <;> simp [toggle, hi] at he

private theorem toggle_sign (i : Slot n) (s : Selection n) :
    (-1 : ℚ)^(toggle i s).card = -(-1 : ℚ)^s.card := by
  by_cases h : i ∈ s
  · rw [toggle, ite_eq_left h, ← card_erase_add_one h, pow_succ]
    ring
  · rw [toggle, ite_eq_right h, card_insert_of_notMem h, pow_succ]
    ring

private theorem marked_toggle {i : Slot n} {v : Vertex n} (h : v ≠ first i) (s : Selection n) :
    marked (toggle i s) v = marked s v := by
  have aux (j : Slot n) (hj : first j = v) : j ≠ i := by
    rintro rfl
    exact h hj.symm
  have he : v ∈ (toggle i s).image first ↔ v ∈ s.image first := by
    simp only [mem_image]
    apply exists_congr
    intro j
    by_cases hj : first j = v
    · by_cases hi : i ∈ s <;> simp [toggle, hi, aux j hj, hj]
    · simp [hj]
  simp only [marked, he]

variable {T V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Rudenko's signed correlator expansion at weight n. -/
def QLi (cor : (Slot n → T) → V) (x : Vertex n → T) : V :=
  ∑ f ∈ words n, sign f • cor (x ∘ f)

private theorem cancel_missing (cor : (Slot n → T) → V) (x y : Vertex n → T)
    {f : Slot n → Vertex n} (hf : f ∈ words n) (hne : f ≠ first) :
    (∑ s : Selection n, (-1 : ℚ)^s.card • cor (select x y s ∘ f)) = 0 := by
  obtain ⟨i, hi⟩ := missing hf hne
  refine sum_ninvolution (toggle i) ?_ (fun s _ => toggle_ne i s)
    (fun s => mem_univ _) (toggle_toggle i)
  intro s
  have he : select x y (toggle i s) ∘ f = select x y s ∘ f := by
    funext j
    simp only [Function.comp_apply, select, marked_toggle (hi j)]
  rw [he, toggle_sign, neg_smul, add_neg_cancel]

/-- All missing-slot summands cancel before any specialization. -/
theorem finite_difference (cor : (Slot n → T) → V) (x y : Vertex n → T) :
    (∑ s : Selection n, (-1 : ℚ)^s.card • QLi cor (select x y s)) =
      sign (first (n := n)) •
        ∑ s : Selection n, (-1 : ℚ)^s.card • cor (select x y s ∘ first) := by
  simp only [QLi, smul_sum]
  rw [sum_comm]
  have h (f : Slot n → Vertex n) :
      (∑ s : Selection n, (-1 : ℚ)^s.card • sign f • cor (select x y s ∘ f)) =
      sign f • ∑ s : Selection n, (-1 : ℚ)^s.card • cor (select x y s ∘ f) := by
    rw [smul_sum]
    exact sum_congr rfl fun s _ => smul_comm _ _ _
  rw [sum_eq_single_of_mem first (first_mem n), h, smul_sum]
  intro f hf hne
  rw [h f, cancel_missing cor x y hf hne, smul_zero]

section Generic

open MvPolynomial
variable {K : Type*} [Field K] [CharZero K]

/-- Independent values at t = 1 for the two choices of each vertex.
The extra vertex uses only its first coordinate. -/
def atOne (x : Vertex n → K) (p : Vertex n × Bool → ℚ) (s : Selection n) :
    Vertex n → K := select (fun v => x v + p (v, false)) (fun v => p (v, true)) s

private def substAtOne (x : Vertex n → K) (s : Selection n) (v : Vertex n) :
    MvPolynomial (Vertex n × Bool) K :=
  if marked s v then X (v, true) else C (x v) + X (v, false)

omit [CharZero K] in
private theorem subst_nonzero (x : Vertex n → K) (s : Selection n)
    (P : MvPolynomial (Vertex n) K) (hP : P ≠ 0) : bind₁ (substAtOne x s) P ≠ 0 := by
  let g : Vertex n × Bool → MvPolynomial (Vertex n) K :=
    fun u => if u.2 then X u.1 else X u.1 - C (x u.1)
  have he : (fun i => bind₁ g (substAtOne x s i)) = X := by
    funext i
    unfold substAtOne
    split <;> simp [g]
  intro h
  apply hP
  simpa only [bind₁_bind₁, he, bind₁_X_left, AlgHom.id_apply, map_zero] using
    congrArg (bind₁ g) h

omit [CharZero K] in
private theorem eval_subst (x : Vertex n → K) (s : Selection n)
    (P : MvPolynomial (Vertex n) K) (p : Vertex n × Bool → ℚ) :
    eval (fun u => (p u : K)) (bind₁ (substAtOne x s) P) = eval (atOne x p s) P := by
  unfold eval
  rw [eval₂Hom_bind₁]
  congr 2
  funext v
  change MvPolynomial.eval (fun u => (p u : K)) (substAtOne x s v) = atOne x p s v
  unfold substAtOne atOne select
  split <;> simp

/-- A single nonzero polynomial can encode finitely many Zariski-open
conditions by taking their product. Pulling it back for each selection
gives simultaneous nonzero rational parameters, even for equal xᵢ. -/
theorem generic_parameters (x : Vertex n → K) (P : MvPolynomial (Vertex n) K)
    (hP : P ≠ 0) : ∃ p : Vertex n × Bool → ℚ, (∀ u, p u ≠ 0) ∧
      ∀ s : Selection n, eval (atOne x p s) P ≠ 0 := by
  classical
  let : Infinite ℚ := Infinite.of_injective (fun a : ℕ => (a : ℚ)) Nat.cast_injective
  let B : Set K := Set.range (fun q : ℚ => (q : K)) \ {0}
  have hi : B.Infinite :=
    (Set.infinite_range_of_injective Rat.cast_injective).sdiff (Set.finite_singleton 0)
  let Q := ∏ s : Selection n, bind₁ (substAtOne x s) P
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun s _ => subst_nonzero x s P hP
  have hh : ∃ a ∈ Set.pi Set.univ (fun _ : Vertex n × Bool => B), eval a Q ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext_set _ (fun _ => hi) fun a ha => by rw [h a ha, map_zero])
  obtain ⟨a, ha, he⟩ := hh
  choose p hp using fun u => (ha u (Set.mem_univ _)).1
  refine ⟨p, ?_, ?_⟩
  · intro u hu
    apply (ha u (Set.mem_univ _)).2
    exact (hp u).symm.trans (by simp [hu])
  · have hae : a = fun u => (p u : K) := funext fun u => (hp u).symm
    rw [hae, show Q = ∏ s : Selection n, bind₁ (substAtOne x s) P from rfl, map_prod] at he
    intro s
    rw [← eval_subst]
    exact prod_ne_zero_iff.mp he s (mem_univ _)

end Generic

end PolylogDepth.Specialization
