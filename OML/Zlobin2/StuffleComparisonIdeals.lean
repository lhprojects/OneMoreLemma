import OML.Zlobin2.StufflePolynomial

namespace Zlobin2.StuffleAlgebra

open scoped Zlobin2.StuffleAlgebra ShuffleAlgebra

/-- Encode each signed block list as an integral word, then extend linearly. -/
noncomputable def encodeLinear : Space →ₗ[ℚ] WordSpace := Finsupp.lmapDomain ℚ ℚ encode

@[simp] theorem encodeLinear_word (u : List Block) : encodeLinear (word u) = basis (encode u) := by
  simp [encodeLinear, word, basis]

theorem encodeLinear_injective : Function.Injective encodeLinear := by
  apply Finsupp.mapDomain_injective
  intro u v h
  have hd := congrArg (decodeFrom false 0) h
  simpa only [decode_encodeFrom, Option.some.injEq] using hd

private theorem encodeLinear_wordList (us : List (List Block)) :
    encodeLinear (wordList us) = wordSum (us.map encode) := by
  simp [wordList, wordSum, map_list_sum, List.map_map, Function.comp_def]

theorem encodeLinear_product (p q : Space) :
    encodeLinear (product p q) = encodedStuffleProduct (encodeLinear p) (encodeLinear q) := by
  have hs (u : List Block) (r : ℚ) : Finsupp.single u r = r • word u := by
    simp [word, Finsupp.smul_single]
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp [hp, hp']
  | single u c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [hq, hq']
    | single v d =>
      simp only [hs, map_smul, LinearMap.smul_apply, product_word, encodeLinear_wordList,
        encodeLinear_word, encodedStuffleProduct_basis]

theorem encodeLinear_map_admissible : admissible.map encodeLinear = admissibleSpace := by
  rw [admissible, Submodule.map_span, admissibleSpace]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [encodeLinear_word]
    refine ⟨encode u, ?_, rfl⟩
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr ((admissible_encode_iff _).mpr hu)
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | hw
    · exact ⟨word [], ⟨[], Or.inl rfl, rfl⟩, encodeLinear_word []⟩
    · obtain ⟨u, hu, rfl⟩ := (admissible_iff_encoded w).mp hw
      exact ⟨word u, ⟨u, Or.inr hu, rfl⟩, encodeLinear_word u⟩

private noncomputable def admissibleEncoder : admissibleAlgebra →ₗ[ℚ] WordSpace :=
  encodeLinear.comp admissibleAlgebra.val.toLinearMap

private theorem admissibleEncoder_range {p : WordSpace} (hp : p ∈ admissibleSpace) :
    ∃ x : admissibleAlgebra, admissibleEncoder x = p := by
  rw [← encodeLinear_map_admissible] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem admissibleEncoder_mem (x : admissibleAlgebra) :
    admissibleEncoder x ∈ admissibleSpace := by
  rw [← encodeLinear_map_admissible]
  exact ⟨x.val, x.property, rfl⟩

/-- Pull back the finite and mixed comparisons to the signed block algebra. -/
noncomputable def fullIdeal : Ideal Space :=
  Ideal.span {p | encodeLinear p ∈ ShuffleAlgebra.fullGenerators}

noncomputable def admissibleIdeal : Ideal admissibleAlgebra :=
  Ideal.span {p | admissibleEncoder p ∈ ShuffleAlgebra.fullGenerators}

theorem admissibleIdeal_extension :
    admissibleIdeal.map admissibleAlgebra.val = fullIdeal := by
  unfold admissibleIdeal fullIdeal
  change Ideal.map admissibleAlgebra.val.toRingHom (Ideal.span _) = Ideal.span _
  rw [Ideal.map_span (f := admissibleAlgebra.val.toRingHom)]
  congr 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hq
    have hg : encodeLinear q ∈ ShuffleAlgebra.fullGenerators := hq
    obtain ⟨x, hx⟩ := admissibleEncoder_range (ShuffleAlgebra.fullGenerators_admissible hg)
    have he : x.val = q := encodeLinear_injective hx
    exact ⟨x, by simpa [hx] using hg, he⟩

theorem fullIdeal_contraction :
    fullIdeal.comap admissibleAlgebra.val = admissibleIdeal := by
  rw [← admissibleIdeal_extension, admissible_ideal_contraction]

noncomputable def admissibleIdealImage : Submodule ℚ WordSpace :=
  (admissibleIdeal.restrictScalars ℚ).map admissibleEncoder

private theorem generator_mem_image {p : WordSpace} (hp : p ∈ ShuffleAlgebra.fullGenerators) :
    p ∈ admissibleIdealImage := by
  obtain ⟨x, rfl⟩ := admissibleEncoder_range (ShuffleAlgebra.fullGenerators_admissible hp)
  exact ⟨x, Ideal.subset_span hp, rfl⟩

private theorem isStuffleComparisonIdeal_image :
    IsAdmissibleComparisonIdeal encodedStuffleProduct admissibleIdealImage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨x, _, rfl⟩
    exact admissibleEncoder_mem x
  · intro u v hu hv
    exact generator_mem_image (Or.inl ⟨u, v, hu, hv, rfl⟩)
  · intro v hv
    exact generator_mem_image (Or.inr ⟨v, hv, rfl⟩)
  · intro p q hp hq
    obtain ⟨x, rfl⟩ := admissibleEncoder_range hp
    obtain ⟨y, hy, rfl⟩ := hq
    refine ⟨x * y, admissibleIdeal.mul_mem_left x hy, ?_⟩
    exact encodeLinear_product x.val y.val

private theorem admissibleIdealImage_le (S : Submodule ℚ WordSpace)
    (hS : IsAdmissibleComparisonIdeal encodedStuffleProduct S) :
    admissibleIdealImage ≤ S := by
  let target : Ideal admissibleAlgebra :=
    { carrier := S.comap admissibleEncoder
      zero_mem' := (S.comap admissibleEncoder).zero_mem
      add_mem' := fun hx hy => (S.comap admissibleEncoder).add_mem hx hy
      smul_mem' := by
        intro x y hy
        change admissibleEncoder y ∈ S at hy
        change encodeLinear (product x.val y.val) ∈ S
        rw [encodeLinear_product]
        exact hS.2.2.2 _ _ (admissibleEncoder_mem x) hy }
  have htarget : admissibleIdeal ≤ target := by
    apply Ideal.span_le.mpr
    intro x hx
    change admissibleEncoder x ∈ S
    rcases hx with ⟨u, v, hu, hv, h⟩ | ⟨v, hv, h⟩
    · rw [h]
      exact hS.2.1 u v hu hv
    · rw [h]
      exact hS.2.2.1 v hv
  rintro p ⟨x, hx, rfl⟩
  exact htarget hx

private noncomputable def shuffleAdmissibleImage : Submodule ℚ WordSpace :=
  (ShuffleAlgebra.admissibleIdeal.restrictScalars ℚ).map
    ShuffleAlgebra.admissibleAlgebra.val.toLinearMap

private theorem isShuffleComparisonIdeal_image :
    IsAdmissibleComparisonIdeal shuffleProduct shuffleAdmissibleImage := by
  have hgen : ∀ p ∈ ShuffleAlgebra.fullGenerators, p ∈ shuffleAdmissibleImage := by
    intro p hp
    exact ⟨⟨p, ShuffleAlgebra.fullGenerators_admissible hp⟩, Ideal.subset_span hp, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨x, _, rfl⟩
    exact x.property
  · intro u v hu hv
    exact hgen _ (Or.inl ⟨u, v, hu, hv, rfl⟩)
  · intro v hv
    exact hgen _ (Or.inr ⟨v, hv, rfl⟩)
  · intro p q hp hq
    obtain ⟨y, hy, rfl⟩ := hq
    let x : ShuffleAlgebra.admissibleAlgebra := ⟨p, hp⟩
    exact ⟨x * y, ShuffleAlgebra.admissibleIdeal.mul_mem_left x hy, rfl⟩

private theorem shuffleAdmissibleImage_le (S : Submodule ℚ WordSpace)
    (hS : IsAdmissibleComparisonIdeal shuffleProduct S) :
    shuffleAdmissibleImage ≤ S := by
  let V := S.comap ShuffleAlgebra.admissibleAlgebra.val.toLinearMap
  let target : Ideal ShuffleAlgebra.admissibleAlgebra :=
    { carrier := V
      zero_mem' := V.zero_mem
      add_mem' := fun hx hy => V.add_mem hx hy
      smul_mem' := fun x y hy => hS.2.2.2 x.val y.val x.property hy }
  have htarget : ShuffleAlgebra.admissibleIdeal ≤ target := by
    apply Ideal.span_le.mpr
    intro x hx
    change x.val ∈ S
    rcases hx with ⟨u, v, hu, hv, h⟩ | ⟨v, hv, h⟩
    · rw [h]
      exact hS.2.1 u v hu hv
    · rw [h]
      exact hS.2.2.1 v hv
  rintro p ⟨x, hx, rfl⟩
  exact htarget hx

private theorem admissibleImages_eq : admissibleIdealImage = shuffleAdmissibleImage :=
  le_antisymm
    (admissibleIdealImage_le _ ((isAdmissibleComparisonIdeal_iff _).mpr isShuffleComparisonIdeal_image))
    (shuffleAdmissibleImage_le _ ((isAdmissibleComparisonIdeal_iff _).mp isStuffleComparisonIdeal_image))

private theorem encode_contracted_eq_image :
    ((fullIdeal.restrictScalars ℚ) ⊓ admissible).map encodeLinear = admissibleIdealImage := by
  ext p
  constructor
  · rintro ⟨x, ⟨hI, ha⟩, rfl⟩
    let a : admissibleAlgebra := ⟨x, ha⟩
    have h : a ∈ fullIdeal.comap admissibleAlgebra.val := hI
    rw [fullIdeal_contraction] at h
    exact ⟨a, h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have h : a ∈ fullIdeal.comap admissibleAlgebra.val := fullIdeal_contraction ▸ ha
    exact ⟨a.val, ⟨h, a.property⟩, rfl⟩

private theorem shuffle_contracted_eq_image :
    doubleShuffleIdeal ⊓ admissibleSpace = shuffleAdmissibleImage := by
  rw [← ShuffleAlgebra.fullIdeal_eq_doubleShuffleIdeal]
  ext p
  constructor
  · rintro ⟨hI, ha⟩
    let a : ShuffleAlgebra.admissibleAlgebra := ⟨p, ha⟩
    have h : a ∈ ShuffleAlgebra.fullIdeal.comap ShuffleAlgebra.admissibleAlgebra.val := hI
    rw [ShuffleAlgebra.fullIdeal_contraction] at h
    exact ⟨a, h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have h : a ∈ ShuffleAlgebra.fullIdeal.comap ShuffleAlgebra.admissibleAlgebra.val :=
      ShuffleAlgebra.fullIdeal_contraction ▸ ha
    exact ⟨h, a.property⟩

/-- On admissible words, the ideal generated under stuffle in all signed block
lists is the same as the ideal generated under shuffle in all integral words. -/
theorem fullComparisonIdeals_contracted_eq :
    ((fullIdeal.restrictScalars ℚ) ⊓ admissible).map encodeLinear =
      doubleShuffleIdeal ⊓ admissibleSpace :=
  encode_contracted_eq_image.trans (admissibleImages_eq.trans shuffle_contracted_eq_image.symm)

end Zlobin2.StuffleAlgebra
