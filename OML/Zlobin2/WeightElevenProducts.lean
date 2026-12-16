import OML.Zlobin2.FiniteRelations
import OML.Zlobin2.ShuffleAlgebra
import OML.Zlobin2.WeightElevenSeparator

namespace Zlobin2

/-- All integral words of the given length, in the order (a,b,c). -/
private def integralWords : ℕ → List Word
  | 0 => [[]]
  | n + 1 =>
    let ws := integralWords n
    ws.map (.zero :: ·) ++ ws.map (.sign false :: ·) ++ ws.map (.sign true :: ·)

private theorem mem_integralWords (w : Word) : w ∈ integralWords w.length := by
  induction w with
  | nil => simp [integralWords]
  | cons x w ih =>
    cases x with
    | zero => simp [integralWords, ih]
    | sign s => cases s <;> simp [integralWords, ih]

/-- Every series word of the given weight, including those with a divergent first block. -/
private def signedWords (n : ℕ) : List (List Block) := (compositions n).flatMap signedChoices

private theorem mem_signedWords (w : List Block) : w ∈ signedWords (signedWeight w) :=
  List.mem_flatMap.mpr ⟨w.map Prod.fst, mem_compositions _, mem_signedChoices w⟩

private theorem signedWeight_stuffle (u v w : List Block) (hw : w ∈ stuffle u v) :
    signedWeight w = signedWeight u + signedWeight v := by
  simpa only [signedWeight, blockWeight, List.map_map, Function.comp_def] using
    products_weight (some mergeBlock) (fun b => b.1 + 1) (by
      simp only [Option.mem_some_iff]
      rintro f rfl a b
      simp only [mergeBlock, mergeSize]
      omega) u v w hw

private theorem signedWeight_pos {u : List Block} (hu : u ≠ []) : 0 < signedWeight u := by
  rw [signedWeight_eq_length]
  exact List.length_pos_iff.mpr ((encode_ne_nil false u).mpr hu)

private theorem coefficientSum_eq_zero_of_length (ws : List Word)
    (h : ∀ w ∈ ws, w.length ≠ 11) : (ws.map weightElevenCoefficient).sum = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (by simp)
    simp only [List.map_cons, List.sum_cons, weightElevenCoefficient, ite_eq_right hw]
    exact zero_add _ |>.trans (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

/-- A coefficient table read by descending through the letters of a word. -/
private inductive CoefficientTrie where
  | leaf (value : ℤ)
  | branch (a b c : CoefficientTrie)

private def CoefficientTrie.step (t : CoefficientTrie) (x : Letter) : CoefficientTrie :=
  match t, x with
  | .branch a _ _, .zero => a
  | .branch _ b _, .sign false => b
  | .branch _ _ c, .sign true => c
  | .leaf _, _ => .leaf 0

private def CoefficientTrie.read (t : CoefficientTrie) : Word → ℤ
  | [] => match t with | .leaf z => z | .branch .. => 0
  | x :: w => (t.step x).read w

private def CoefficientTrie.build : ℕ → (Word → ℤ) → CoefficientTrie
  | 0, f => .leaf (f [])
  | n + 1, f => .branch
    (build n (fun w => f (.zero :: w)))
    (build n (fun w => f (.sign false :: w)))
    (build n (fun w => f (.sign true :: w)))

private theorem CoefficientTrie.read_zero (w : Word) : (leaf 0).read w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => exact ih

private theorem CoefficientTrie.read_build (n : ℕ) (f : Word → ℤ) (w : Word) :
    (build n f).read w = if w.length = n then f w else 0 := by
  induction n generalizing w f with
  | zero => cases w with
    | nil => simp [build, read]
    | cons x w => simp [build, read, step, read_zero]
  | succ n ih => cases w with
    | nil => simp [build, read]
    | cons x w =>
      cases x with
      | zero => simp [build, read, step, ih]
      | sign s => cases s <;> simp [build, read, step, ih]

@[noinline] private def CoefficientTrie.prepare (n : ℕ) (f : Word → ℤ) : PreparedWordCoefficient :=
  let t := build n f
  ⟨fun w => if w.length = n then t.read w else f w⟩

private theorem CoefficientTrie.prepare_eq (n : ℕ) (f : Word → ℤ) :
    (prepare n f).read = f := by
  funext w
  simp only [prepare, read_build]
  split <;> simp_all

private def weightElevenTrie : CoefficientTrie :=
  let inputs := weightElevenPrepare CoefficientTrie.prepare
  .build 11 (weightElevenCoefficientPrepared inputs)

private theorem weightElevenTrie_read (w : Word) :
    weightElevenTrie.read w = weightElevenCoefficient w := by
  rw [weightElevenTrie, CoefficientTrie.read_build,
    weightElevenCoefficientPrepared_eq _ CoefficientTrie.prepare_eq]
  by_cases h : w.length = 11
  · simp [h]
  · simp [weightElevenCoefficient, h]

/-- Sum the interleavings while extending the coefficient-table address one entry at a time. -/
private def productFold (merge : Option (α → α → α)) (emit : σ → α → σ)
    (finish : σ → List α → ℤ) (s : σ) (u v : List α) : ℤ :=
  match u, v with
  | [], v => finish s v
  | a :: u, [] => finish s (a :: u)
  | a :: u, b :: v =>
    productFold merge emit finish (emit s a) u (b :: v) +
      productFold merge emit finish (emit s b) (a :: u) v +
      match merge with
      | none => 0
      | some m => productFold merge emit finish (emit s (m a b)) u v
termination_by u.length + v.length

private theorem productFold_eq (merge : Option (α → α → α)) (emit : σ → α → σ)
    (finish : σ → List α → ℤ) (h : ∀ s a w, finish (emit s a) w = finish s (a :: w))
    (s : σ) (u v : List α) :
    productFold merge emit finish s u v = ((products merge u v).map (finish s)).sum := by
  cases u with
  | nil => simp [productFold, products]
  | cons a u =>
    cases v with
    | nil => simp [productFold, products_nil_right]
    | cons b v =>
      rw [productFold.eq_def, products_cons]
      dsimp only
      rw [productFold_eq merge emit finish h _ u (b :: v),
        productFold_eq merge emit finish h _ (a :: u) v]
      have hf (x : α) : finish (emit s x) = fun w => finish s (x :: w) :=
        funext (h s x)
      cases merge with
      | none => simp [mergedTerms, List.map_map, Function.comp_def, hf]
      | some m =>
        dsimp only
        rw [productFold_eq (some m) emit finish h _ u v]
        simp [mergedTerms, List.map_map, Function.comp_def, hf, add_assoc]
termination_by u.length + v.length

private def emitBlock (s : CoefficientTrie × Bool) (x : Block) : CoefficientTrie × Bool :=
  let sign := s.2 ^^ x.2
  let node := (List.replicate x.1 Letter.zero).foldl CoefficientTrie.step s.1
  (node.step (.sign sign), sign)

private theorem CoefficientTrie.read_foldl (t : CoefficientTrie) (u v : Word) :
    (u.foldl CoefficientTrie.step t).read v = t.read (u ++ v) := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih => simpa [CoefficientTrie.read] using ih (t.step a)

private def finishBlocks (s : CoefficientTrie × Bool) (w : List Block) : ℤ :=
  s.1.read (encodeFrom s.2 w)

private theorem finishBlocks_emit (s : CoefficientTrie × Bool) (a : Block) (w : List Block) :
    finishBlocks (emitBlock s a) w = finishBlocks s (a :: w) := by
  simp only [finishBlocks, emitBlock, encodeFrom]
  change ((List.replicate a.1 Letter.zero).foldl CoefficientTrie.step s.1).read
    (.sign (s.2 ^^ a.2) :: encodeFrom (s.2 ^^ a.2) w) = _
  rw [CoefficientTrie.read_foldl]

private def shufflePairing (u v : Word) : ℤ :=
  productFold none CoefficientTrie.step CoefficientTrie.read weightElevenTrie u v

private def stufflePairing (u v : List Block) : ℤ :=
  productFold (some mergeBlock) emitBlock finishBlocks (weightElevenTrie, false) u v

private theorem shufflePairing_eq (u v : Word) :
    shufflePairing u v = ((shuffle u v).map weightElevenCoefficient).sum := by
  rw [shufflePairing, productFold_eq none _ _ (by intros; rfl)]
  congr 1
  apply List.map_congr_left
  intro w _
  exact weightElevenTrie_read w

private theorem stufflePairing_eq (u v : List Block) :
    stufflePairing u v = (((stuffle u v).map encode).map weightElevenCoefficient).sum := by
  rw [stufflePairing, productFold_eq (some mergeBlock) _ _ finishBlocks_emit]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  exact weightElevenTrie_read (encode w)

/-- Check each ordered shuffle pair in one positive split of weight eleven. -/
def weightElevenCheckShuffleSplit (j : ℕ) : Bool :=
  (integralWords j).all fun u => (integralWords (11 - j)).all fun v => shufflePairing u v == 0

/-- Check each ordered stuffle pair in one positive split of weight eleven. -/
def weightElevenCheckStuffleSplit (j : ℕ) : Bool :=
  (signedWords j).all fun u => (signedWords (11 - j)).all fun v => stufflePairing u v == 0

/-- At odd weight it suffices to check the smaller left weights, by commutativity. -/
theorem weightEleven_shuffle_of_short_checks
    (hcheck : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffle u v).map weightElevenCoefficient).sum = 0 := by
  have hshort (x y : Word) (hx : x ≠ []) (hxy : x.length ≤ y.length)
      (ht : x.length + y.length = 11) : ((shuffle x y).map weightElevenCoefficient).sum = 0 := by
    have hp := List.length_pos_iff.mpr hx
    have hc := List.all_eq_true.mp hcheck (x.length - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hp, weightElevenCheckShuffleSplit] at hc
    have hm : y ∈ integralWords (11 - x.length) := by
      rw [show 11 - x.length = y.length by omega]
      exact mem_integralWords y
    rw [← shufflePairing_eq]
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x (mem_integralWords x)) y hm)
  by_cases ht : u.length + v.length = 11
  · by_cases hle : u.length ≤ v.length
    · exact hshort u v hu hle ht
    · rw [((shuffle_perm_comm u v).map weightElevenCoefficient).sum_eq]
      exact hshort v u hv (by omega) (by omega)
  · exact coefficientSum_eq_zero_of_length _ (fun w hw => shuffle_length u v w hw ▸ ht)

/-- The symmetry reduction for stuffles includes both signs on every block. -/
theorem weightEleven_stuffle_of_short_checks
    (hcheck : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true)
    (u v : List Block) (hu : u ≠ []) (hv : v ≠ []) :
    (((stuffle u v).map encode).map weightElevenCoefficient).sum = 0 := by
  have hshort (x y : List Block) (hx : x ≠ []) (hxy : signedWeight x ≤ signedWeight y)
      (ht : signedWeight x + signedWeight y = 11) :
      (((stuffle x y).map encode).map weightElevenCoefficient).sum = 0 := by
    have hp := signedWeight_pos hx
    have hc := List.all_eq_true.mp hcheck (signedWeight x - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hp, weightElevenCheckStuffleSplit] at hc
    have hm : y ∈ signedWords (11 - signedWeight x) := by
      rw [show 11 - signedWeight x = signedWeight y by omega]
      exact mem_signedWords y
    rw [← stufflePairing_eq]
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x (mem_signedWords x)) y hm)
  by_cases ht : signedWeight u + signedWeight v = 11
  · by_cases hle : signedWeight u ≤ signedWeight v
    · exact hshort u v hu hle ht
    · have hperm := products_perm_comm (some mergeBlock) (by
        simp only [Option.mem_some_iff]
        rintro f rfl a b
        simp [mergeBlock, mergeSize, Nat.add_comm, Bool.xor_comm]) u v
      rw [((hperm.map encode).map weightElevenCoefficient).sum_eq]
      exact hshort v u hv (by omega) (by omega)
  · apply coefficientSum_eq_zero_of_length
    intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    rw [← signedWeight_eq_length, signedWeight_stuffle u v z hz]
    exact ht

/-- The integer check pairs with the same rational-linear functional as the separation theorem. -/
theorem weightElevenPairing_wordSum (ws : List Word) :
    weightElevenPairing (wordSum ws) = ((ws.map weightElevenCoefficient).sum : ℚ) := by
  induction ws with
  | nil => simp [wordSum]
  | cons w ws ih =>
    simp only [wordSum, List.map_cons, List.sum_cons, map_add, weightElevenPairing_basis,
      Int.cast_add]
    simpa [wordSum] using congrArg (fun q : ℚ => (weightElevenCoefficient w : ℚ) + q) ih

end Zlobin2
