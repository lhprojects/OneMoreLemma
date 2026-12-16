import OML.Zlobin2.Separator
import OML.Zlobin2.WeightElevenIdentity

namespace Zlobin2

private abbrev WordCoefficient := Word → ℤ

private def a : Letter := .zero
private def b : Letter := .sign false
private def c : Letter := .sign true

private def coefficientLetter (x : Letter) : WordCoefficient :=
  fun w => if w = [x] then 1 else 0

/-- Concatenation of homogeneous coefficients, at the split of the given degree. -/
private def concatCoefficient (m : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => f (w.take m) * g (w.drop m)

private def bracketCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => concatCoefficient m f g w - concatCoefficient n g f w

private def swapSigns : Letter → Letter
  | .zero => .zero
  | .sign s => .sign (!s)

/-- Contribution with the differentiated letter at the indicated position.
The inserted block has length one more than the degree of the left input. -/
private def derivativeAt (m : ℕ) (f g : WordCoefficient) (w : Word) (j : ℕ) : ℤ :=
  let before := w.take j
  let inserted := (w.drop j).take (m + 1)
  let suffix := w.drop (j + m + 1)
  g (before ++ (b :: suffix)) * bracketCoefficient 1 m (coefficientLetter b) f inserted +
  g (before ++ (c :: suffix)) *
    bracketCoefficient 1 m (coefficientLetter c) (fun v => f (v.map swapSigns)) inserted

private def derivativeCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => ((List.range n).map (derivativeAt m f g w)).sum

private def iharaCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => bracketCoefficient m n f g w +
    derivativeCoefficient m n f g w - derivativeCoefficient n m g f w

/-- The binary cubic A, read in the subalphabet a,b. -/
def zhaoBinaryCubic : WordCoefficient :=
  let A := coefficientLetter a
  let B := coefficientLetter b
  let ab := bracketCoefficient 1 1 A B
  fun w => bracketCoefficient 1 2 A ab w + bracketCoefficient 2 1 ab B w

/-- The cubic G from the manuscript, in the three-letter integral alphabet. -/
def zhaoCubic : WordCoefficient :=
  let A := coefficientLetter a
  let B := coefficientLetter b
  let C := coefficientLetter c
  let ab := bracketCoefficient 1 1 A B
  let ac := bracketCoefficient 1 1 A C
  let cb := bracketCoefficient 1 1 C B
  fun w =>
    8 * bracketCoefficient 1 2 A ab w + 8 * bracketCoefficient 2 1 ab B w -
    6 * bracketCoefficient 1 2 A ac w + bracketCoefficient 2 1 ac C w -
    13 * bracketCoefficient 1 2 A cb w - 5 * bracketCoefficient 2 1 ab C w +
    bracketCoefficient 1 2 C cb w - 7 * bracketCoefficient 2 1 cb B w

def zhaoBinaryRepresentative (w : BinaryWord) : Word :=
  w.map fun s => if s then b else a

private def binarySeparator (w : Word) : ℤ :=
  if c ∈ w then 0 else coefficient (w.map eraseSign)

/-- The coefficient of the substituted binary polynomial P(a,b+c). -/
private def inflatedSeparator (w : Word) : ℤ :=
  coefficient (w.map eraseSign)

/-- The coefficient of the mixed Ihara bracket in the manuscript. -/
def weightElevenMixed : WordCoefficient :=
  iharaCoefficient 8 3 inflatedSeparator zhaoCubic

/-- The coefficient of the weight-eleven binary Ihara bracket. -/
def weightElevenBinaryCoefficient (w : BinaryWord) : ℤ :=
  iharaCoefficient 8 3 binarySeparator zhaoBinaryCubic (zhaoBinaryRepresentative w)

/-- The coefficient of the binary Ihara bracket after substitution. -/
def weightElevenCorrection (w : Word) : ℤ :=
  weightElevenBinaryCoefficient (w.map eraseSign)

/-- The integer coefficient of the weight-eleven polynomial F. -/
def weightElevenCoefficient (w : Word) : ℤ :=
  if w.length = 11 then 2047 * weightElevenMixed w - 2040 * weightElevenCorrection w else 0

structure PreparedWordCoefficient where
  read : Word → ℤ

structure WeightElevenInputs where
  inflated : PreparedWordCoefficient
  cubic : PreparedWordCoefficient
  binary : PreparedWordCoefficient
  binaryCubic : PreparedWordCoefficient

/-- Apply a coefficient cache to each input before forming the two brackets. -/
def weightElevenPrepare (prepare : ℕ → (Word → ℤ) → PreparedWordCoefficient) :
    WeightElevenInputs :=
  ⟨prepare 8 inflatedSeparator, prepare 3 zhaoCubic, prepare 8 binarySeparator,
    prepare 3 zhaoBinaryCubic⟩

def weightElevenCoefficientPrepared (inputs : WeightElevenInputs) (w : Word) : ℤ :=
  if w.length = 11 then
    2047 * iharaCoefficient 8 3 inputs.inflated.read inputs.cubic.read w -
      2040 * iharaCoefficient 8 3 inputs.binary.read inputs.binaryCubic.read
        (zhaoBinaryRepresentative (w.map eraseSign))
  else 0

theorem weightElevenCoefficientPrepared_eq
    (prepare : ℕ → (Word → ℤ) → PreparedWordCoefficient)
    (h : ∀ n f, (prepare n f).read = f) :
    weightElevenCoefficientPrepared (weightElevenPrepare prepare) = weightElevenCoefficient := by
  funext w
  simp only [weightElevenCoefficientPrepared, weightElevenPrepare, h]
  rfl

/-- The sign choices in the inverse image of a binary word under erasure. -/
def zhaoSignLifts : BinaryWord → List Word
  | [] => [[]]
  | false :: w => (zhaoSignLifts w).map (a :: ·)
  | true :: w => (zhaoSignLifts w).map (b :: ·) ++ (zhaoSignLifts w).map (c :: ·)

/-- The binary coefficient of the power map, with `a ↦ 2x` and `b,c ↦ y`. -/
def zhaoPowerCoefficient (f : Word → ℤ) (w : BinaryWord) : ℤ :=
  2 ^ w.count false * ((zhaoSignLifts w).map f).sum

/-- The binary coefficient of the inclusion map, with `a ↦ x`, `b ↦ y`, `c ↦ 0`. -/
def zhaoInclusionCoefficient (f : Word → ℤ) (w : BinaryWord) : ℤ :=
  f (zhaoBinaryRepresentative w)

theorem zhaoSignLift_length {w : BinaryWord} {v : Word} (hv : v ∈ zhaoSignLifts w) :
    v.length = w.length := by
  induction w generalizing v with
  | nil => simpa [zhaoSignLifts] using hv
  | cons s w ih =>
    cases s <;> simp only [zhaoSignLifts, List.mem_append, List.mem_map] at hv
    · obtain ⟨v, hv, rfl⟩ := hv
      simp [ih hv]
    · rcases hv with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih hv]

private theorem sum_zhaoSignLifts_append (f : Word → ℤ) (u v : BinaryWord) :
    ((zhaoSignLifts (u ++ v)).map f).sum =
      ((zhaoSignLifts u).map fun x => ((zhaoSignLifts v).map fun y => f (x ++ y)).sum).sum := by
  induction u generalizing f with
  | nil => simp [zhaoSignLifts]
  | cons s u ih =>
    cases s
    · simpa [zhaoSignLifts, List.map_map, Function.comp_def] using ih (fun w => f (a :: w))
    · simp [zhaoSignLifts, List.map_map, Function.comp_def, ih (fun w => f (b :: w)),
        ih (fun w => f (c :: w))]

private theorem zhaoPowerCoefficient_concat (m : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) (hm : m ≤ w.length) :
    zhaoPowerCoefficient (concatCoefficient m f g) w =
      zhaoPowerCoefficient f (w.take m) * zhaoPowerCoefficient g (w.drop m) := by
  have hsum : ((zhaoSignLifts w).map (concatCoefficient m f g)).sum =
      ((zhaoSignLifts (w.take m)).map f).sum * ((zhaoSignLifts (w.drop m)).map g).sum := by
    conv_lhs => rw [← List.take_append_drop m w, sum_zhaoSignLifts_append]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hlen : x.length = m := by
      rw [zhaoSignLift_length hx, List.length_take, min_eq_left hm]
    simp only [concatCoefficient, ← hlen, List.take_left, List.drop_left,
      List.sum_map_mul_left]
  have hcount : w.count false = (w.take m).count false + (w.drop m).count false := by
    conv_lhs => rw [← List.take_append_drop m w, List.count_append]
  simp only [zhaoPowerCoefficient, hsum, hcount, pow_add]
  ring

private theorem zhaoInclusionCoefficient_concat (m : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) :
    zhaoInclusionCoefficient (concatCoefficient m f g) w =
      zhaoInclusionCoefficient f (w.take m) * zhaoInclusionCoefficient g (w.drop m) := by
  simp only [zhaoInclusionCoefficient, zhaoBinaryRepresentative, concatCoefficient,
    List.map_take, List.map_drop]

private theorem sum_zhaoSignLifts_swap (f : Word → ℤ) (w : BinaryWord) :
    ((zhaoSignLifts w).map fun v => f (v.map swapSigns)).sum = ((zhaoSignLifts w).map f).sum := by
  induction w generalizing f with
  | nil => simp [zhaoSignLifts]
  | cons s w ih =>
    cases s
    · simpa [zhaoSignLifts, List.map_map, Function.comp_def, swapSigns, a] using ih (fun v => f (a :: v))
    · simpa [zhaoSignLifts, List.map_map, Function.comp_def, swapSigns, b, c, add_comm] using
        congrArg₂ (· + ·) (ih (fun v => f (c :: v))) (ih (fun v => f (b :: v)))

/-- Interchanging the two sign letters leaves the power projection unchanged. -/
theorem zhaoPowerCoefficient_swap (f : Word → ℤ) (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => f (v.map swapSigns)) w = zhaoPowerCoefficient f w := by
  unfold zhaoPowerCoefficient
  rw [sum_zhaoSignLifts_swap]

private theorem sum_zhaoSignLifts_erasure (q : BinaryWord → ℤ) (w : BinaryWord) :
    ((zhaoSignLifts w).map (fun v => q (v.map eraseSign))).sum =
      2 ^ w.count true * q w := by
  induction w generalizing q with
  | nil => simp [zhaoSignLifts]
  | cons s w ih =>
    cases s
    · simpa [zhaoSignLifts, List.map_map, Function.comp_def, a, eraseSign] using
        ih (fun v => q (false :: v))
    · simp [zhaoSignLifts, List.map_map, Function.comp_def, b, c, eraseSign,
        ih (fun v => q (true :: v)), pow_succ]
      ring

private theorem count_false_add_count_true (w : BinaryWord) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp <;> omega

/-- Power after sign inflation multiplies the binary coefficient by the power of
two given by the word's degree. -/
theorem zhaoPowerCoefficient_inflate (q : BinaryWord → ℤ) (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => q (v.map eraseSign)) w = 2 ^ w.length * q w := by
  rw [zhaoPowerCoefficient, sum_zhaoSignLifts_erasure, ← mul_assoc, ← pow_add,
    count_false_add_count_true]

/-- Inclusion after sign inflation recovers the binary coefficient. -/
theorem zhaoInclusionCoefficient_inflate (q : BinaryWord → ℤ) (w : BinaryWord) :
    zhaoInclusionCoefficient (fun v => q (v.map eraseSign)) w = q w := by
  have h : (eraseSign ∘ fun s : Bool => if s then b else a) = id := by
    funext s
    cases s <;> rfl
  simp [zhaoInclusionCoefficient, zhaoBinaryRepresentative, List.map_map, h]

/-- The distribution defect of the inflated binary Ihara bracket. -/
theorem weightElevenCorrection_distribution (w : BinaryWord) (hw : w.length = 11) :
    zhaoPowerCoefficient weightElevenCorrection w -
      zhaoInclusionCoefficient weightElevenCorrection w = 2047 * weightElevenBinaryCoefficient w := by
  unfold weightElevenCorrection
  rw [zhaoPowerCoefficient_inflate, zhaoInclusionCoefficient_inflate, hw]
  ring

private theorem zhaoPowerCoefficient_linear (f g : WordCoefficient) (r s : ℤ)
    (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => r * f v - s * g v) w =
      r * zhaoPowerCoefficient f w - s * zhaoPowerCoefficient g w := by
  simp only [zhaoPowerCoefficient, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
    List.sum_map_mul_left]
  ring

private theorem zhaoPowerCoefficient_bracket (m n : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) (hm : m ≤ w.length) (hn : n ≤ w.length) :
    zhaoPowerCoefficient (bracketCoefficient m n f g) w =
      zhaoPowerCoefficient f (w.take m) * zhaoPowerCoefficient g (w.drop m) -
        zhaoPowerCoefficient g (w.take n) * zhaoPowerCoefficient f (w.drop n) := by
  have h := zhaoPowerCoefficient_linear (concatCoefficient m f g) (concatCoefficient n g f) 1 1 w
  change zhaoPowerCoefficient (fun v => concatCoefficient m f g v - concatCoefficient n g f v) w = _
  simpa [zhaoPowerCoefficient_concat, hm, hn] using h

private theorem zhaoInclusionCoefficient_bracket (m n : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) :
    zhaoInclusionCoefficient (bracketCoefficient m n f g) w =
      zhaoInclusionCoefficient f (w.take m) * zhaoInclusionCoefficient g (w.drop m) -
        zhaoInclusionCoefficient g (w.take n) * zhaoInclusionCoefficient f (w.drop n) := by
  change zhaoInclusionCoefficient (concatCoefficient m f g) w -
    zhaoInclusionCoefficient (concatCoefficient n g f) w = _
  simp only [zhaoInclusionCoefficient_concat]

private theorem zhaoPowerCoefficient_sign (s : Bool) (w : BinaryWord) :
    zhaoPowerCoefficient (coefficientLetter (.sign s)) w = if w = [true] then 1 else 0 := by
  by_cases hw : w.length = 1
  · obtain ⟨x, rfl⟩ : ∃ x, w = [x] := List.length_eq_one_iff.mp hw
    cases x <;> cases s <;> decide +kernel
  · have hs : ((zhaoSignLifts w).map (coefficientLetter (.sign s))) =
        (zhaoSignLifts w).map (fun _ => 0) := by
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ [.sign s] := by
        intro he
        apply hw
        simpa [he] using (zhaoSignLift_length hv).symm
      simp [coefficientLetter, hne]
    have hne : w ≠ [true] := fun he => hw (by simp [he])
    simp [zhaoPowerCoefficient, hs, hne]

private theorem zhaoInclusionCoefficient_sign (s : Bool) (w : BinaryWord) :
    zhaoInclusionCoefficient (coefficientLetter (.sign s)) w =
      if s = false ∧ w = [true] then 1 else 0 := by
  by_cases hw : w.length = 1
  · obtain ⟨x, rfl⟩ : ∃ x, w = [x] := List.length_eq_one_iff.mp hw
    cases x <;> cases s <;> decide +kernel
  · have hne : zhaoBinaryRepresentative w ≠ [.sign s] := by
      intro he
      apply hw
      simpa [zhaoBinaryRepresentative] using congrArg List.length he
    have hne' : w ≠ [true] := fun he => hw (by simp [he])
    simp [zhaoInclusionCoefficient, coefficientLetter, hne, hne']

private theorem zhaoPowerCoefficient_bracket_swapped_sign (m : ℕ) (f : WordCoefficient)
    (w : BinaryWord) (hw : w.length = m + 1) :
    zhaoPowerCoefficient
        (bracketCoefficient 1 m (coefficientLetter c) (fun v => f (v.map swapSigns))) w =
      zhaoPowerCoefficient (bracketCoefficient 1 m (coefficientLetter b) f) w := by
  have h₁ : 1 ≤ w.length := by omega
  have hm : m ≤ w.length := by omega
  simp only [zhaoPowerCoefficient_bracket, h₁, hm, zhaoPowerCoefficient_swap,
    b, c, zhaoPowerCoefficient_sign]

private theorem zhaoInclusionCoefficient_bracket_negative (m : ℕ) (f : WordCoefficient)
    (w : BinaryWord) :
    zhaoInclusionCoefficient (bracketCoefficient 1 m (coefficientLetter c) f) w = 0 := by
  simp [zhaoInclusionCoefficient_bracket, c, zhaoInclusionCoefficient_sign]

private def outerSignSum (g : WordCoefficient) (s : Letter) (u z : BinaryWord) : ℤ :=
  ((zhaoSignLifts u).map fun x => ((zhaoSignLifts z).map fun t => g (x ++ (s :: t))).sum).sum

private theorem sum_zhaoSignLifts_insert (g k : WordCoefficient) (s : Letter) (u v z : BinaryWord) :
    ((zhaoSignLifts (u ++ (v ++ z))).map (fun w =>
      g (w.take u.length ++ (s :: w.drop (u.length + v.length))) *
        k ((w.drop u.length).take v.length))).sum =
      outerSignSum g s u z * ((zhaoSignLifts v).map k).sum := by
  rw [sum_zhaoSignLifts_append, outerSignSum, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [sum_zhaoSignLifts_append]
  have hlenx := zhaoSignLift_length hx
  rw [← hlenx]
  simp only [List.take_left, ← List.drop_drop, List.drop_left]
  have hsum : ((zhaoSignLifts v).map (fun y =>
      ((zhaoSignLifts z).map (fun t =>
        g (x ++ (s :: (y ++ t).drop v.length)) * k ((y ++ t).take v.length))).sum)).sum =
      ((zhaoSignLifts v).map (fun y =>
        ((zhaoSignLifts z).map (fun t => g (x ++ (s :: t)))).sum * k y)).sum := by
    congr 1
    apply List.map_congr_left
    intro y hy
    have hleny := zhaoSignLift_length hy
    simp only [← hleny, List.take_left, List.drop_left, List.sum_map_mul_right]
  rw [hsum, List.sum_map_mul_left]

private theorem outerSignSum_add (g : WordCoefficient) (u z : BinaryWord) :
    outerSignSum g b u z + outerSignSum g c u z =
      ((zhaoSignLifts (u ++ true :: z)).map g).sum := by
  rw [sum_zhaoSignLifts_append, outerSignSum, outerSignSum, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [zhaoSignLifts, List.map_map, Function.comp_def]

private def binarySignBracket (m : ℕ) (f : BinaryWord → ℤ) (w : BinaryWord) : ℤ :=
  (if w.take 1 = [true] then 1 else 0) * f (w.drop 1) -
    f (w.take m) * (if w.drop m = [true] then 1 else 0)

private theorem zhaoPowerCoefficient_derivativeAt_split (m : ℕ) (f g : WordCoefficient)
    (u v z : BinaryWord) (hv : v.length = m + 1) :
    zhaoPowerCoefficient (fun w => derivativeAt m f g w u.length) (u ++ (v ++ z)) =
      zhaoPowerCoefficient g (u ++ true :: z) * binarySignBracket m (zhaoPowerCoefficient f) v := by
  have h₁ : 1 ≤ v.length := by omega
  have hm : m ≤ v.length := by omega
  have hb : binarySignBracket m (zhaoPowerCoefficient f) v =
      zhaoPowerCoefficient (bracketCoefficient 1 m (coefficientLetter b) f) v := by
    simp [binarySignBracket, zhaoPowerCoefficient_bracket, h₁, hm, b, zhaoPowerCoefficient_sign]
  have he := zhaoPowerCoefficient_bracket_swapped_sign m f v hv
  unfold zhaoPowerCoefficient at he
  have hs := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v.count false ≠ 0) he
  rw [hb]
  simp only [zhaoPowerCoefficient, derivativeAt, Nat.add_assoc, ← hv,
    List.sum_map_add, sum_zhaoSignLifts_insert, hs, ← add_mul, outerSignSum_add]
  simp [List.count_append, pow_add]
  ring

private theorem zhaoInclusionCoefficient_derivativeAt_split (m : ℕ) (f g : WordCoefficient)
    (u v z : BinaryWord) (hv : v.length = m + 1) :
    zhaoInclusionCoefficient (fun w => derivativeAt m f g w u.length) (u ++ (v ++ z)) =
      zhaoInclusionCoefficient g (u ++ true :: z) *
        binarySignBracket m (zhaoInclusionCoefficient f) v := by
  have hb : binarySignBracket m (zhaoInclusionCoefficient f) v =
      zhaoInclusionCoefficient (bracketCoefficient 1 m (coefficientLetter b) f) v := by
    simp [binarySignBracket, zhaoInclusionCoefficient_bracket, b, zhaoInclusionCoefficient_sign]
  rw [hb]
  have hc := zhaoInclusionCoefficient_bracket_negative m (fun w => f (w.map swapSigns)) v
  simp only [zhaoInclusionCoefficient, zhaoBinaryRepresentative, List.map_append, List.map_cons,
    ite_true] at hc ⊢
  simp only [derivativeAt, Nat.add_assoc, ← hv, ← List.length_map (f := fun s : Bool =>
    if s then b else a) (as := u), ← List.length_map (f := fun s : Bool =>
    if s then b else a) (as := v), List.take_left, ← List.drop_drop, List.drop_left, hc,
    mul_zero, add_zero]

private def binaryDerivativeAt (m : ℕ) (f g : BinaryWord → ℤ) (w : BinaryWord) (j : ℕ) : ℤ :=
  g (w.take j ++ true :: w.drop (j + m + 1)) *
    binarySignBracket m f ((w.drop j).take (m + 1))

private theorem project_derivativeAt
    (project : WordCoefficient → BinaryWord → ℤ)
    (m : ℕ) (f g : WordCoefficient)
    (hsplit : ∀ u v z : BinaryWord, v.length = m + 1 →
      project (fun w => derivativeAt m f g w u.length) (u ++ (v ++ z)) =
        project g (u ++ true :: z) * binarySignBracket m (project f) v)
    (w : BinaryWord) (j : ℕ) (hj : j + m + 1 ≤ w.length) :
    project (fun v => derivativeAt m f g v j) w = binaryDerivativeAt m (project f) (project g) w j := by
  have hu : (w.take j).length = j := by rw [List.length_take, min_eq_left (by omega)]
  have hv : ((w.drop j).take (m + 1)).length = m + 1 := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hwhole : w.take j ++ ((w.drop j).take (m + 1) ++ w.drop (j + (m + 1))) = w := by
    rw [show w.drop (j + (m + 1)) = (w.drop j).drop (m + 1) by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  simpa only [hu, hwhole, Nat.add_assoc, binaryDerivativeAt] using
    hsplit (w.take j) ((w.drop j).take (m + 1)) (w.drop (j + (m + 1))) hv

private theorem zhaoPowerCoefficient_sum {ι : Type} (xs : List ι) (f : ι → WordCoefficient)
    (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => (xs.map (fun x => f x v)).sum) w =
      (xs.map (fun x => zhaoPowerCoefficient (f x) w)).sum := by
  induction xs with
  | nil => simp [zhaoPowerCoefficient]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simpa using zhaoPowerCoefficient_linear (f x) (fun v => (xs.map (fun x => f x v)).sum) 1 (-1) w

private theorem project_derivativeCoefficient
    (project : WordCoefficient → BinaryWord → ℤ)
    (m n : ℕ) (f g : WordCoefficient)
    (hsum : ∀ (xs : List ℕ) (h : ℕ → WordCoefficient) (w : BinaryWord),
      project (fun v => (xs.map (fun j => h j v)).sum) w =
        (xs.map (fun j => project (h j) w)).sum)
    (hsplit : ∀ u v z : BinaryWord, v.length = m + 1 →
      project (fun w => derivativeAt m f g w u.length) (u ++ (v ++ z)) =
        project g (u ++ true :: z) * binarySignBracket m (project f) v)
    (w : BinaryWord) (hw : w.length = m + n) :
    project (derivativeCoefficient m n f g) w =
      ((List.range n).map (binaryDerivativeAt m (project f) (project g) w)).sum := by
  change project (fun v => ((List.range n).map (fun j => derivativeAt m f g v j)).sum) w = _
  rw [hsum]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  exact project_derivativeAt project m f g hsplit w j (by omega)

private def binaryIharaOf (m n : ℕ) (f g : BinaryWord → ℤ) (w : BinaryWord) : ℤ :=
  f (w.take m) * g (w.drop m) - g (w.take n) * f (w.drop n) +
    ((List.range n).map (binaryDerivativeAt m f g w)).sum -
    ((List.range m).map (binaryDerivativeAt n g f w)).sum

private theorem zhaoPowerCoefficient_add (f g : WordCoefficient) (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => f v + g v) w =
      zhaoPowerCoefficient f w + zhaoPowerCoefficient g w := by
  simpa using zhaoPowerCoefficient_linear f g 1 (-1) w

private theorem zhaoPowerCoefficient_sub (f g : WordCoefficient) (w : BinaryWord) :
    zhaoPowerCoefficient (fun v => f v - g v) w =
      zhaoPowerCoefficient f w - zhaoPowerCoefficient g w := by
  simpa using zhaoPowerCoefficient_linear f g 1 1 w

private theorem zhaoPowerCoefficient_ihara (m n : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) (hw : w.length = m + n) :
    zhaoPowerCoefficient (iharaCoefficient m n f g) w =
      binaryIharaOf m n (zhaoPowerCoefficient f) (zhaoPowerCoefficient g) w := by
  have hm : m ≤ w.length := by omega
  have hn : n ≤ w.length := by omega
  have hd := project_derivativeCoefficient zhaoPowerCoefficient m n f g
    zhaoPowerCoefficient_sum (zhaoPowerCoefficient_derivativeAt_split m f g) w hw
  have hd' := project_derivativeCoefficient zhaoPowerCoefficient n m g f
    zhaoPowerCoefficient_sum (zhaoPowerCoefficient_derivativeAt_split n g f) w (by omega)
  change zhaoPowerCoefficient (fun v => bracketCoefficient m n f g v +
    derivativeCoefficient m n f g v - derivativeCoefficient n m g f v) w = _
  simp only [zhaoPowerCoefficient_sub, zhaoPowerCoefficient_add,
    zhaoPowerCoefficient_bracket, hm, hn, hd, hd', binaryIharaOf]

private theorem zhaoInclusionCoefficient_ihara (m n : ℕ) (f g : WordCoefficient)
    (w : BinaryWord) (hw : w.length = m + n) :
    zhaoInclusionCoefficient (iharaCoefficient m n f g) w =
      binaryIharaOf m n (zhaoInclusionCoefficient f) (zhaoInclusionCoefficient g) w := by
  have hd := project_derivativeCoefficient zhaoInclusionCoefficient m n f g
    (fun _ _ _ => rfl) (zhaoInclusionCoefficient_derivativeAt_split m f g) w hw
  have hd' := project_derivativeCoefficient zhaoInclusionCoefficient n m g f
    (fun _ _ _ => rfl) (zhaoInclusionCoefficient_derivativeAt_split n g f) w (by omega)
  change zhaoInclusionCoefficient (bracketCoefficient m n f g) w +
    zhaoInclusionCoefficient (derivativeCoefficient m n f g) w -
    zhaoInclusionCoefficient (derivativeCoefficient n m g f) w = _
  simp only [zhaoInclusionCoefficient_bracket, hd, hd', binaryIharaOf]

private theorem binaryDerivativeAt_congr (m n : ℕ) (f f' g g' : BinaryWord → ℤ)
    (hf : ∀ v, v.length = m → f v = f' v) (hg : ∀ v, v.length = n → g v = g' v)
    (w : BinaryWord) (hw : w.length = m + n) (j : ℕ) (hj : j < n) :
    binaryDerivativeAt m f g w j = binaryDerivativeAt m f' g' w j := by
  have hl : ((w.drop j).take (m + 1)).length = m + 1 := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hpre : (w.take j).length = j := by rw [List.length_take, min_eq_left (by omega)]
  have hg' := hg (w.take j ++ true :: w.drop (j + m + 1)) (by simp [hpre, hw]; omega)
  have hf₁ := hf (((w.drop j).take (m + 1)).drop 1) (by simp [hl])
  have hf₂ := hf (((w.drop j).take (m + 1)).take m) (by simp [hl])
  simp only [binaryDerivativeAt, binarySignBracket, hg', hf₁, hf₂]

private theorem binaryIharaOf_congr (m n : ℕ) (f f' g g' : BinaryWord → ℤ)
    (hf : ∀ v, v.length = m → f v = f' v) (hg : ∀ v, v.length = n → g v = g' v)
    (w : BinaryWord) (hw : w.length = m + n) :
    binaryIharaOf m n f g w = binaryIharaOf m n f' g' w := by
  have hm : (w.take m).length = m := by rw [List.length_take, min_eq_left (by omega)]
  have hn : (w.take n).length = n := by rw [List.length_take, min_eq_left (by omega)]
  have hm' : (w.drop n).length = m := by rw [List.length_drop]; omega
  have hn' : (w.drop m).length = n := by rw [List.length_drop]; omega
  have hd : (List.range n).map (binaryDerivativeAt m f g w) =
      (List.range n).map (binaryDerivativeAt m f' g' w) := by
    apply List.map_congr_left
    intro j hj
    exact binaryDerivativeAt_congr m n f f' g g' hf hg w hw j (List.mem_range.mp hj)
  have hd' : (List.range m).map (binaryDerivativeAt n g f w) =
      (List.range m).map (binaryDerivativeAt n g' f' w) := by
    apply List.map_congr_left
    intro j hj
    exact binaryDerivativeAt_congr n m g g' f f' hg hf w (by omega) j (List.mem_range.mp hj)
  simp only [binaryIharaOf, hf _ hm, hg _ hn, hf _ hm', hg _ hn', hd, hd']

private theorem binaryDerivativeAt_scale (m : ℕ) (r s : ℤ)
    (f g : BinaryWord → ℤ) (w : BinaryWord) (j : ℕ) :
    binaryDerivativeAt m (fun v => r * f v) (fun v => s * g v) w j =
      (r * s) * binaryDerivativeAt m f g w j := by
  simp only [binaryDerivativeAt, binarySignBracket]
  ring

private theorem binaryIharaOf_scale (m n : ℕ) (r s : ℤ) (f g : BinaryWord → ℤ) (w : BinaryWord) :
    binaryIharaOf m n (fun v => r * f v) (fun v => s * g v) w =
      (r * s) * binaryIharaOf m n f g w := by
  have hd (m n : ℕ) (r s : ℤ) (f g : BinaryWord → ℤ) :
      ((List.range n).map (binaryDerivativeAt m (fun v => r * f v) (fun v => s * g v) w)).sum =
        (r * s) * ((List.range n).map (binaryDerivativeAt m f g w)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro j _
    exact binaryDerivativeAt_scale m r s f g w j
  simp only [binaryIharaOf, hd]
  ring

/-- Once the mixed bracket has the defect computed in the manuscript, the
coefficients 2047 and 2040 cancel it against the binary correction. -/
theorem weightEleven_distribution_of_mixed (w : BinaryWord)
    (hMixed : w.length = 11 → zhaoPowerCoefficient weightElevenMixed w -
      zhaoInclusionCoefficient weightElevenMixed w = 2040 * weightElevenBinaryCoefficient w) :
    zhaoPowerCoefficient weightElevenCoefficient w =
      zhaoInclusionCoefficient weightElevenCoefficient w := by
  have hPow (n : ℕ) (hw : w.length = n) :
      ((zhaoSignLifts w).map weightElevenCoefficient) =
        (zhaoSignLifts w).map (fun v =>
          if n = 11 then 2047 * weightElevenMixed v - 2040 * weightElevenCorrection v else 0) := by
    apply List.map_congr_left
    intro v hv
    rw [weightElevenCoefficient, zhaoSignLift_length hv, hw]
  by_cases hw : w.length = 11
  · have hp : zhaoPowerCoefficient weightElevenCoefficient w =
        zhaoPowerCoefficient
          (fun v => 2047 * weightElevenMixed v - 2040 * weightElevenCorrection v) w := by
      unfold zhaoPowerCoefficient
      rw [hPow 11 hw]
      simp
    rw [hp, zhaoPowerCoefficient_linear]
    have hc := weightElevenCorrection_distribution w hw
    have hMixed := hMixed hw
    simp only [zhaoInclusionCoefficient, weightElevenCoefficient, zhaoBinaryRepresentative,
      List.length_map, hw, ite_true] at hc hMixed ⊢
    linarith
  · have hp := hPow w.length rfl
    simp [zhaoPowerCoefficient, hp, hw, zhaoInclusionCoefficient, weightElevenCoefficient,
      zhaoBinaryRepresentative]

private theorem cubicProjections_check :
    (binaryWords 3).all (fun w =>
      let expected := 8 * zhaoInclusionCoefficient zhaoBinaryCubic w
      (zhaoPowerCoefficient zhaoCubic w == expected) &&
      (zhaoInclusionCoefficient zhaoCubic w == expected)) = true := by
  decide +kernel

theorem zhaoCubic_projections (w : BinaryWord) (hw : w.length = 3) :
    zhaoPowerCoefficient zhaoCubic w = 8 * zhaoInclusionCoefficient zhaoBinaryCubic w ∧
      zhaoInclusionCoefficient zhaoCubic w = 8 * zhaoInclusionCoefficient zhaoBinaryCubic w := by
  have hm := mem_binaryWords w
  rw [hw] at hm
  have h := List.all_eq_true.mp cubicProjections_check w hm
  simpa only [Bool.and_eq_true, beq_iff_eq] using h

private theorem zhaoInclusionCoefficient_binarySeparator :
    zhaoInclusionCoefficient binarySeparator = coefficient := by
  funext w
  have h : c ∉ zhaoBinaryRepresentative w := by
    induction w with
    | nil => simp [zhaoBinaryRepresentative]
    | cons s w ih =>
      cases s <;> simp_all [zhaoBinaryRepresentative, a, b, c]
  calc
    _ = zhaoInclusionCoefficient inflatedSeparator w := by
      simp [zhaoInclusionCoefficient, binarySeparator, inflatedSeparator, h]
    _ = _ := zhaoInclusionCoefficient_inflate coefficient w

private theorem weightElevenBinaryCoefficient_eq (w : BinaryWord) (hw : w.length = 11) :
    weightElevenBinaryCoefficient w =
      binaryIharaOf 8 3 coefficient (zhaoInclusionCoefficient zhaoBinaryCubic) w := by
  change zhaoInclusionCoefficient (iharaCoefficient 8 3 binarySeparator zhaoBinaryCubic) w = _
  rw [zhaoInclusionCoefficient_ihara _ _ _ _ _ hw, zhaoInclusionCoefficient_binarySeparator]

private theorem weightElevenMixed_power (w : BinaryWord) (hw : w.length = 11) :
    zhaoPowerCoefficient weightElevenMixed w = 2048 * weightElevenBinaryCoefficient w := by
  have hp (v : BinaryWord) (hv : v.length = 8) :
      zhaoPowerCoefficient inflatedSeparator v = 256 * coefficient v := by
    unfold inflatedSeparator
    rw [zhaoPowerCoefficient_inflate, hv]
    norm_num
  rw [weightElevenMixed, zhaoPowerCoefficient_ihara _ _ _ _ _ hw,
    binaryIharaOf_congr 8 3 _ _ _ _ hp (fun v hv => (zhaoCubic_projections v hv).1) w hw,
    binaryIharaOf_scale, ← weightElevenBinaryCoefficient_eq w hw]
  norm_num

private theorem weightElevenMixed_inclusion (w : BinaryWord) (hw : w.length = 11) :
    zhaoInclusionCoefficient weightElevenMixed w = 8 * weightElevenBinaryCoefficient w := by
  have hi (v : BinaryWord) (_ : v.length = 8) :
      zhaoInclusionCoefficient inflatedSeparator v = 1 * coefficient v := by
    unfold inflatedSeparator
    rw [zhaoInclusionCoefficient_inflate, one_mul]
  rw [weightElevenMixed, zhaoInclusionCoefficient_ihara _ _ _ _ _ hw,
    binaryIharaOf_congr 8 3 _ _ _ _ hi (fun v hv => (zhaoCubic_projections v hv).2) w hw,
    binaryIharaOf_scale, ← weightElevenBinaryCoefficient_eq w hw]
  norm_num

theorem weightElevenMixed_distribution (w : BinaryWord) (hw : w.length = 11) :
    zhaoPowerCoefficient weightElevenMixed w -
      zhaoInclusionCoefficient weightElevenMixed w = 2040 * weightElevenBinaryCoefficient w := by
  rw [weightElevenMixed_power w hw, weightElevenMixed_inclusion w hw]
  ring

/-- The power and inclusion projections of F agree at every binary word. -/
theorem weightEleven_distribution (w : BinaryWord) :
    zhaoPowerCoefficient weightElevenCoefficient w = zhaoInclusionCoefficient weightElevenCoefficient w :=
  weightEleven_distribution_of_mixed w (weightElevenMixed_distribution w)

private def leftPairing (f : WordCoefficient) : ℤ :=
  f (encode (dualityLeftBlocks true)) - f (encode (dualityLeftBlocks false))

private def rightPairing (f : WordCoefficient) : ℤ :=
  f (encode (dualityRightBlocks false false)) - f (encode (dualityRightBlocks false true)) -
    f (encode (dualityRightBlocks true false)) + f (encode (dualityRightBlocks true true))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem weightEleven_component_pairings :
    (leftPairing weightElevenMixed = 28 ∧ rightPairing weightElevenMixed = 0) ∧
    (leftPairing weightElevenCorrection = 0 ∧ rightPairing weightElevenCorrection = 0) := by
  decide +kernel

/-- Rational-linear pairing with the integer coefficients of F. -/
noncomputable def weightElevenPairing : WordSpace →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun w => (weightElevenCoefficient w : ℚ)

@[simp] theorem weightElevenPairing_basis (w : Word) :
    weightElevenPairing (basis w) = (weightElevenCoefficient w : ℚ) := by
  simp [weightElevenPairing, basis]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem weightEleven_pairings_int :
    leftPairing weightElevenCoefficient = 57316 ∧ rightPairing weightElevenCoefficient = 0 := by
  decide +kernel

theorem weightElevenPairing_left_right :
    weightElevenPairing dualityLeft = 57316 ∧ weightElevenPairing dualityRight = 0 := by
  constructor
  · simp only [dualityLeft, map_sub, weightElevenPairing_basis]
    exact_mod_cast weightEleven_pairings_int.1
  · simp only [dualityRight, map_sub, map_add, weightElevenPairing_basis]
    exact_mod_cast weightEleven_pairings_int.2

theorem weightElevenPairing_difference : weightElevenPairing dualityDifference = 57316 := by
  rw [dualityDifference, map_sub, weightElevenPairing_left_right.1,
    weightElevenPairing_left_right.2, sub_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem weightEleven_depthOne :
    weightElevenCoefficient (List.replicate 10 .zero ++ [.sign false]) = 0 ∧
    weightElevenCoefficient (List.replicate 10 .zero ++ [.sign true]) = 0 := by
  decide +kernel

end Zlobin2
