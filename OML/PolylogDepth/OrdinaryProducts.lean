module

public import OML.PolylogDepth.OrdinarySigned
public import OML.PolylogDepth.OrdinaryHarmonic

/-!
# Products of ordinary values

This is the product argument of Appendix (smallerbase). At finite
cutoff the two leading summation indices have three possibilities,
including a tie. After ordering them recursively all leading exponents
remain at least two. Convergence of each resulting series therefore
follows from the ordinary summability theorem.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Finset
open scoped Topology

/-- Finite ordinary sums, allowing tails with first exponent one. -/
def harmonic (s : List ℕ) : ℕ → ℂ := partialSum s.get 1

/-- Prepending a new summation index to an ordinary sum. -/
def prependSum (a : ℕ) : (ℕ → ℂ) →ₗ[ℚ] (ℕ → ℂ) where
  toFun x N := ∑ m ∈ range N, (1 / (↑(m+1 : ℕ) : ℂ)^a) * x m
  map_add' x y := by ext1 N; simp [mul_add, sum_add_distrib]
  map_smul' q x := by ext1 N; simp [Finset.smul_sum]

theorem prependSum_succ (a : ℕ) (x : ℕ → ℂ) (N : ℕ) :
    prependSum a x (N+1) = prependSum a x N + (1 / (↑(N+1 : ℕ) : ℂ)^a) * x N :=
  sum_range_succ _ _

theorem harmonic_nil : harmonic [] = 1 :=
  funext fun N => partial_nil List.nil.get 1 N

theorem harmonic_cons (a : ℕ) (s : List ℕ) :
    harmonic (a :: s) = prependSum a (harmonic s) := by
  ext1 N
  have he := partial_range (d := s.length) (a :: s).get 1 N
  simp only [Pi.one_apply,one_pow] at he
  exact he

/-- Strictly larger first index, strictly smaller first index, or tie. -/
theorem prependSum_mul (a b : ℕ) (x y : ℕ → ℂ) :
    prependSum a x * prependSum b y =
      prependSum a (x * prependSum b y) + prependSum b (prependSum a x * y) +
        prependSum (a+b) (x*y) := by
  ext1 N
  induction N with
  | zero => simp [prependSum]
  | succ N ih =>
    simp only [Pi.mul_apply, Pi.add_apply] at ih
    simp only [Pi.mul_apply, Pi.add_apply, prependSum_succ, pow_add]
    rw [div_mul_eq_div_div, add_mul, mul_add, ih]
    ring

variable {k n m a : ℕ} {s : List ℕ} {x y : ℕ → ℂ}

/-- k = 2 for convergent indices and k = 1 for the tails. The empty
list accounts for the multiplicative identity at weight zero. -/
def Valid (k : ℕ) (s : List ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a t, s = a :: t → k ≤ a

theorem Valid.weaken (h : Valid k s) : Valid 1 s := by
  refine ⟨h.1, ?_⟩
  rintro a t rfl
  exact h.1 a (List.mem_cons_self ..)

theorem Valid.tail (h : Valid k (a :: s)) : Valid 1 s := by
  have hp := fun b hb => h.1 b (List.mem_cons_of_mem a hb)
  refine ⟨hp, ?_⟩
  rintro b t rfl
  exact hp b (List.mem_cons_self ..)

theorem Valid.admissible (h : Valid 2 s) (hs : 0 < s.sum) : Admissible s := by
  refine ⟨h.1, ?_⟩
  cases s with
  | nil => simp at hs
  | cons a t => exact ⟨a,t,rfl,h.2 a t rfl⟩

def finiteSpan (k n : ℕ) : Submodule ℚ (ℕ → ℂ) :=
  Submodule.span ℚ {x | ∃ s : List ℕ, Valid k s ∧ s.sum = n ∧ harmonic s = x}

theorem finiteSpan_mem (h : Valid k s) : harmonic s ∈ finiteSpan k s.sum :=
  Submodule.subset_span ⟨s,h,rfl,rfl⟩

theorem finiteSpan_prepend (hk : k ≤ a) (ha : 0 < a) (hx : x ∈ finiteSpan 1 n) :
    prependSum a x ∈ finiteSpan k (a+n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl,rfl⟩ := hx
    rw [← harmonic_cons]
    have hv : Valid k (a :: s) := ⟨by simp [ha]; exact hs.1, by simp [hk]⟩
    rw [← List.sum_cons]
    exact finiteSpan_mem hv
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx

theorem harmonic_mul {t : List ℕ} (hs : Valid k s) (ht : Valid k t) :
    harmonic s * harmonic t ∈ finiteSpan k (s.sum+t.sum) := by
  induction s generalizing k t with
  | nil => simpa [harmonic_nil] using finiteSpan_mem ht
  | cons a s ih =>
    induction t generalizing k with
    | nil => simpa [harmonic_nil] using finiteSpan_mem hs
    | cons b t ih' =>
      have h₁ := finiteSpan_prepend (hs.2 a s rfl) (hs.1 a (List.mem_cons_self ..))
        (ih hs.tail ht.weaken)
      have h₂ := finiteSpan_prepend (ht.2 b t rfl) (ht.1 b (List.mem_cons_self ..))
        (ih' hs.weaken ht.tail)
      have h₃ := finiteSpan_prepend ((hs.2 a s rfl).trans (Nat.le_add_right a b))
        ((hs.1 a (List.mem_cons_self ..)).trans_le (Nat.le_add_right a b))
        (ih hs.tail ht.tail)
      rw [harmonic_cons] at h₁ h₂
      rw [harmonic_cons, harmonic_cons, prependSum_mul]
      simp only [List.sum_cons] at *
      rw [show a+(s.sum+(b+t.sum)) = a+s.sum+(b+t.sum) by omega] at h₁
      rw [show b+(a+s.sum+t.sum) = a+s.sum+(b+t.sum) by omega] at h₂
      rw [show a+b+(s.sum+t.sum) = a+s.sum+(b+t.sum) by omega] at h₃
      exact Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) h₃

theorem harmonic_limit (h : Admissible s) : Tendsto (harmonic s) atTop (𝓝 (mzv s : ℂ)) := by
  rw [mzv_eq_tsum]
  exact (summable_mzv h).hasSum.comp (tendsto_cutoff _)

theorem finiteSpan_limit (hn : 0 < n) (hx : x ∈ finiteSpan 2 n) :
    ∃ z ∈ Submodule.span ℚ (ordinaryValues n), Tendsto x atTop (𝓝 z) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl,rfl⟩ := hx
    have h := hs.admissible hn
    exact ⟨_, Submodule.subset_span ⟨s,h,rfl,rfl⟩, harmonic_limit h⟩
  | zero => exact ⟨0, Submodule.zero_mem _, tendsto_const_nhds⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hu'⟩ := hx
    obtain ⟨v,hv,hv'⟩ := hy
    exact ⟨_,Submodule.add_mem _ hu hv,hu'.add hv'⟩
  | smul q x _ hx =>
    obtain ⟨u,hu,hu'⟩ := hx
    exact ⟨_,Submodule.smul_mem _ q hu,hu'.const_smul q⟩

theorem admissible_valid (h : Admissible s) : Valid 2 s := by
  obtain ⟨hp,a,s,rfl,ha⟩ := h
  exact ⟨hp, by simp [ha]⟩

theorem admissible_sum (h : Admissible s) : 0 < s.sum := by
  obtain ⟨_,a,s,rfl,ha⟩ := h
  rw [List.sum_cons]
  omega

theorem ordinary_mul {x y : ℂ} (hx : x ∈ ordinaryValues n) (hy : y ∈ ordinaryValues m) :
    x*y ∈ Submodule.span ℚ (ordinaryValues (n+m)) := by
  obtain ⟨s,hs,rfl,rfl⟩ := hx
  obtain ⟨t,ht,rfl,rfl⟩ := hy
  obtain ⟨z,hz,hz'⟩ := finiteSpan_limit (Nat.add_pos_left (admissible_sum hs) _)
    (harmonic_mul (admissible_valid hs) (admissible_valid ht))
  exact tendsto_nhds_unique hz' ((harmonic_limit hs).mul (harmonic_limit ht)) ▸ hz

theorem span_ordinary_mul {x y : ℂ} (hx : x ∈ Submodule.span ℚ (ordinaryValues n))
    (hy : y ∈ Submodule.span ℚ (ordinaryValues m)) :
    x*y ∈ Submodule.span ℚ (ordinaryValues (n+m)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact ordinary_mul hx hy
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul q _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul q _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ha

theorem ordinaryPolynomials_le_span (hn : 0 < n) :
    ordinaryPolynomials n ≤ Submodule.span ℚ (ordinaryValues n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl,rfl⟩
  induction l with
  | nil => simp at hn
  | cons u l ih =>
    cases l with
    | nil => simpa using
        (show evaluate u ∈ Submodule.span ℚ (ordinaryValues u.1) from
          Submodule.subset_span u.2.property)
    | cons v l =>
      have hv : 0 < v.1 := by
        obtain ⟨s,hs,hv,_⟩ := v.2.property
        exact (admissible_sum hs).trans_eq hv
      have hpos : 0 < ((v :: l).map Sigma.fst).sum := by
        simp only [List.map_cons, List.sum_cons]
        omega
      simp only [List.map_cons,List.sum_cons,List.prod_cons]
      exact span_ordinary_mul (Submodule.subset_span u.2.property) (ih hpos)

end PolylogDepth.Ordinary
