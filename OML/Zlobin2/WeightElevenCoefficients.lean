import OML.Zlobin2.Separator

namespace Zlobin2

abbrev WordCoefficient := Word → ℤ

namespace WeightElevenAlphabet

def a : Letter := .zero
def b : Letter := .sign false
def c : Letter := .sign true

end WeightElevenAlphabet

open WeightElevenAlphabet

def coefficientLetter (x : Letter) : WordCoefficient :=
  fun w => if w = [x] then 1 else 0

/-- Concatenation of homogeneous coefficients, at the split of the given degree. -/
def concatCoefficient (m : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => f (w.take m) * g (w.drop m)

def bracketCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => concatCoefficient m f g w - concatCoefficient n g f w

def swapSigns : Letter → Letter
  | .zero => .zero
  | .sign s => .sign (!s)

/-- Contribution with the differentiated letter at the indicated position.
The inserted block has length one more than the degree of the left input. -/
def derivativeAt (m : ℕ) (f g : WordCoefficient) (w : Word) (j : ℕ) : ℤ :=
  let before := w.take j
  let inserted := (w.drop j).take (m + 1)
  let suffix := w.drop (j + m + 1)
  g (before ++ (b :: suffix)) * bracketCoefficient 1 m (coefficientLetter b) f inserted +
  g (before ++ (c :: suffix)) *
    bracketCoefficient 1 m (coefficientLetter c) (fun v => f (v.map swapSigns)) inserted

def derivativeCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
  fun w => ((List.range n).map (derivativeAt m f g w)).sum

def iharaCoefficient (m n : ℕ) (f g : WordCoefficient) : WordCoefficient :=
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

def binarySeparator (w : Word) : ℤ :=
  if c ∈ w then 0 else coefficient (w.map eraseSign)

/-- The coefficient of the substituted binary polynomial P(a,b+c). -/
def inflatedSeparator (w : Word) : ℤ :=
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

end Zlobin2
