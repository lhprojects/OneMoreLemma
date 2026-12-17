module

public import OML.PolylogDepth.HopfSubalgebra

/-!
# Weight grading and cut filtration from generators

The pieces of the smaller algebra are rational spans of monomials of
fixed total weight. Their directness follows from the ambient grading.
It suffices to check the coproduct condition on the generators.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Hopf

open DirectSum Coalgebra Bialgebra
open scoped TensorProduct

variable {A H ι : Type*} [CommRing A] [Bialgebra ℚ A] [CommRing H] [Bialgebra ℚ H]

def byWeight (I : ι → A) (d : ι → ℕ) (n : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ {v | ∃ l, total d l = n ∧ monomial I l = v}

theorem generator_mem (I : ι → A) (d : ι → ℕ) (i : ι) : I i ∈ byWeight I d (d i) :=
  Submodule.subset_span ⟨[i], by simp [total], by simp [monomial]⟩

theorem monomial_mem (I : ι → A) (d : ι → ℕ) (l : List ι) :
    monomial I l ∈ byWeight I d (total d l) :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

theorem byWeight_exhaustive (I : ι → A) (d : ι → ℕ)
    (gen : Algebra.adjoin ℚ (Set.range I) = ⊤) : (⨆ n, byWeight I d n) = ⊤ := by
  apply top_unique
  intro x _
  refine Submodule.span_le.mpr ?_ (generators_span I gen x)
  rintro _ ⟨l, rfl⟩
  exact (le_iSup (byWeight I d) (total d l)) (monomial_mem I d l)

theorem byWeight_independent (I : ι → A) (d : ι → ℕ) (f : A →ₐ[ℚ] H)
    (hinj : Function.Injective f) (G : ℕ → Submodule ℚ H) [GradedAlgebra G]
    (hom : ∀ i, f (I i) ∈ G (d i)) : iSupIndep (byWeight I d) := by
  have yle (n : ℕ) : byWeight I d n ≤ (G n).comap f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl, rfl⟩
    change f (monomial I l) ∈ G (total d l)
    rw [monomial, map_list_prod, List.map_map]
    exact monomial_homogeneous G (f ∘ I) d hom l
  have hi := (Decomposition.isInternal G).submodule_iSupIndep
  refine iSupIndep_def.mpr fun n => Submodule.disjoint_def.mpr ?_
  intro x hx hy
  have hle : (⨆ j, ⨆ _ : j ≠ n, byWeight I d j) ≤
      (⨆ j, ⨆ _ : j ≠ n, G j).comap f.toLinearMap := by
    refine iSup_le fun j => iSup_le fun hj => (yle j).trans ?_
    exact Submodule.comap_mono (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  apply hinj
  rw [map_zero]
  exact Submodule.disjoint_def.mp (iSupIndep_def.mp hi n) (f x) (yle n hx) (hle hy)

instance gradedByWeight (I : ι → A) (d : ι → ℕ) : SetLike.GradedMonoid (byWeight I d) where
  one_mem := monomial_mem I d []
  mul_mem := by
    intro n m x y hx hy
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul ℚ A)
      ?_ x y hx hy
    rintro _ ⟨l, rfl, rfl⟩ _ ⟨r, rfl, rfl⟩
    exact Submodule.subset_span ⟨l ++ r, by simp [total], monomial_append I l r⟩

/-- The subalgebra inherits a genuine direct sum decomposition. -/
@[instance_reducible]
def inducedGrading (I : ι → A) (d : ι → ℕ)
    (gen : Algebra.adjoin ℚ (Set.range I) = ⊤) (f : A →ₐ[ℚ] H)
    (hinj : Function.Injective f) (G : ℕ → Submodule ℚ H) [GradedAlgebra G]
    (hom : ∀ i, f (I i) ∈ G (d i)) : GradedAlgebra (byWeight I d) where
  toDecomposition := IsInternal.chooseDecomposition _
    (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (byWeight_independent I d f hinj G hom)
      (byWeight_exhaustive I d gen))

theorem byWeight_zero (I : ι → A) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (x : A) (hx : x ∈ byWeight I d 0) : ∃ q : ℚ, x = algebraMap ℚ A q := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    cases l with
    | nil => exact ⟨1, (map_one _).symm⟩
    | cons i l =>
      have : 0 < total d (i :: l) := add_pos_of_pos_of_nonneg (hd i) (Nat.zero_le _)
      omega
  | zero => exact ⟨0, (map_zero _).symm⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    exact ⟨q+r, (map_add _ _ _).symm⟩
  | smul q _ _ hy =>
    obtain ⟨r, rfl⟩ := hy
    exact ⟨q*r, by rw [Algebra.smul_def, map_mul]⟩

/-- Elements of total weight n in the tensor square. -/
def cutPairs (G : ℕ → Submodule ℚ A) (n : ℕ) : Submodule ℚ (A ⊗[ℚ] A) :=
  Submodule.span ℚ {t | ∃ (a b : ℕ) (u v : A), a+b = n ∧
    u ∈ G a ∧ v ∈ G b ∧ t = u ⊗ₜ[ℚ] v}

/-- The graded coproduct already forces the counit to vanish on
positive weights. On a homogeneous cut of total weight n, projecting
the first factor to zero and the second to n select the same terms. -/
theorem counit_positive_weight (G : ℕ → Submodule ℚ H) [GradedAlgebra G] {n : ℕ}
    (hn : 0 < n) {x : H} (hx : x ∈ G n)
    (hc : comul (R := ℚ) x ∈ cutPairs G n) : counit (R := ℚ) x = 0 := by
  let ε := counit (R := ℚ) (A := H)
  let p := ε.comp (GradedAlgebra.proj G 0)
  let q := ε.comp (GradedAlgebra.proj G n)
  let L := (p.rTensor ℚ).comp (ε.lTensor H)
  let R := (q.lTensor ℚ).comp (ε.rTensor H)
  have he : L (comul (R := ℚ) x) = R (comul (R := ℚ) x) := by
    refine LinearMap.eqOn_span ?_ hc
    rintro _ ⟨a, b, u, v, hab, hu, hv, rfl⟩
    simp only [L, R, p, q, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, GradedAlgebra.proj_apply]
    by_cases ha : a = 0
    · have hb : b = n := by omega
      rw [ha] at hu
      rw [hb] at hv
      rw [decompose_of_mem_same G hu, decompose_of_mem_same G hv]
    · rw [decompose_of_mem_ne G hu ha, decompose_of_mem_ne G hv (show b ≠ n by omega),
        map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have h := congrArg (TensorProduct.lid ℚ ℚ) he
  simp only [L, R, p, q, ε, LinearMap.comp_apply, lTensor_counit_comul,
    rTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    GradedAlgebra.proj_apply, decompose_of_mem_same G hx, decompose_of_mem_ne G hx hn.ne',
    map_zero, TensorProduct.lid_tmul, smul_eq_mul, one_mul, zero_mul] at h
  exact h.symm

theorem cutPairs_mul (G : ℕ → Submodule ℚ A) [SetLike.GradedMonoid G] {m n : ℕ}
    {x y : A ⊗[ℚ] A} (hx : x ∈ cutPairs G m) (hy : y ∈ cutPairs G n) :
    x*y ∈ cutPairs G (m+n) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _
    (LinearMap.mul ℚ (A ⊗[ℚ] A)) ?_ x y hx hy
  rintro _ ⟨a, b, u, v, rfl, hu, hv, rfl⟩ _ ⟨c, d, w, z, rfl, hw, hz, rfl⟩
  exact Submodule.subset_span ⟨a+c, b+d, u*w, v*z, by omega, SetLike.mul_mem_graded hu hw,
    SetLike.mul_mem_graded hv hz, Algebra.TensorProduct.tmul_mul_tmul u w v z⟩

theorem monomial_cut (I : ι → A) (d : ι → ℕ)
    (hcut : ∀ i, comul (R := ℚ) (I i) ∈ cutPairs (byWeight I d) (d i))
    (l : List ι) : comul (R := ℚ) (monomial I l) ∈ cutPairs (byWeight I d) (total d l) := by
  induction l with
  | nil =>
    change comul (R := ℚ) (1 : A) ∈ cutPairs (byWeight I d) 0
    rw [comul_one]
    exact Submodule.subset_span ⟨0, 0, 1, 1, rfl, SetLike.one_mem_graded _,
      SetLike.one_mem_graded _, rfl⟩
  | cons i l ih =>
    change comul (R := ℚ) (I i * monomial I l) ∈ _
    rw [comul_mul]
    exact cutPairs_mul _ (hcut i) ih

/-- A connected filtration from the generator coproducts alone. -/
def generatedFiltration (I : ι → A) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (gen : Algebra.adjoin ℚ (Set.range I) = ⊤)
    (hcut : ∀ i, comul (R := ℚ) (I i) ∈ cutPairs (byWeight I d) (d i)) :
    CutFiltration A :=
  ofGrading (byWeight I d) (byWeight_exhaustive I d gen) (byWeight_zero I d hd) (by
    intro n x hx
    suffices h : byWeight I d n ≤ (cutPairs (byWeight I d) n).comap (comul (R := ℚ))
      from h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl, rfl⟩
    exact monomial_cut I d hcut l)

end PolylogDepth.Hopf
