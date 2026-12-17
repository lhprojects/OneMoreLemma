import OML.EulerFibonacci.DeletionExpansion
import OML.EulerFibonacci.FixedWordMembership

/-! # The fixed-word input to complete deletion modulo two -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth.Ratios.Shuffle
open MovingLetter

def fixedAtWeight (n : ℕ) (hn : 0 < n) (w : List DeletionPoint) : eulerModule n :=
  if h : w.length = n then
    ⟨fixedValue w, by
      have hne : w ≠ [] := by
        intro he
        rw [he, List.length_nil] at h
        omega
      rw [← h]
      exact fixedValue_mem_eulerModule hne⟩
  else 0

/-- The reduction of a fixed regularized integral in the specified weight. -/
def reducedFixedValue (n : ℕ) (hn : 0 < n) (w : List DeletionPoint) : ReducedEuler n :=
  reduceEuler n (fixedAtWeight n hn w)

theorem reducedFixedValue_replicate_zero {n : ℕ} (hn : 0 < n) :
    reducedFixedValue n hn (List.replicate n .zero) = 0 := by
  have he : fixedAtWeight n hn (List.replicate n .zero) = 0 := by
    apply Subtype.ext
    simp [fixedAtWeight, fixedValue_replicate_zero hn]
  rw [reducedFixedValue, he, map_zero]

theorem reducedFixedValue_kills_zero_shuffle {n : ℕ} (hn : 0 < n)
    (k : ℕ) (hk : 0 < k) (v : List DeletionPoint) (hw : k + v.length = n) :
    shuffleSum (reducedFixedValue n hn) (List.replicate k .zero) v = 0 := by
  let u := List.replicate k DeletionPoint.zero
  change shuffleSum (reduceEuler n ∘ fixedAtWeight n hn) u v = 0
  have he : shuffleSum (fixedAtWeight n hn) u v = 0 := by
    apply Subtype.ext
    change (eulerModule n).subtype ((shuffleSum (fixedAtWeight n hn) u v : eulerModule n)) = 0
    rw [shuffleSum, map_list_sum, List.map_map]
    change ((shuffles u v).map (fun q => (fixedAtWeight n hn q : ℝ))).sum = 0
    have hm : (shuffles u v).map (fun q => (fixedAtWeight n hn q : ℝ)) =
        (shuffles u v).map fixedValue := by
      apply List.map_congr_left
      intro q hq
      have hl := (perm_of_mem hq).length_eq.trans List.length_append
      rw [show u.length = k by simp [u], hw] at hl
      simp [fixedAtWeight, hl]
    rw [hm]
    change shuffleSum fixedValue u v = 0
    rw [fixedValue_shuffle, fixedValue_replicate_zero hk, zero_mul]
  rw [shuffleSum, ← List.map_map, ← map_list_sum]
  change reduceEuler n (shuffleSum (fixedAtWeight n hn) u v) = 0
  rw [he, map_zero]

/-- With the fixed integrals in the deletion expansion, their two pure-zero
conditions are consequences of endpoint regularization and shuffle. -/
theorem numericalSpanningAt_of_fixed_confluence {w : ℕ} (hw : 0 < w)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (f : BinaryWord → ReducedEuler w)
    (hbase : ∀ p a, a ≠ X → (p ++ [a]).length = w →
      f ((p ++ [a]).map collapseMovingLetter) =
        evaluateDeletions (reducedFixedValue w hw) (p ++ [a]))
    (hf0 : f (List.replicate w false) = 0)
    (hf : ∀ n : ℕ, 0 < n → ∀ q, n + q.length = w → shuffleSum f (List.replicate n false) q = 0)
    (hSpan : Submodule.span (ZMod 2) (Set.range (fun q : {q : BinaryWord // q.length = w} => f q.val))
      = ⊤)
    (hDictionary : ∀ family (i : BlockIndex w),
      reducedFamily w family (hMembership family) i = ((rowSources family i.val).map f).sum) :
    NumericalSpanningAt w :=
  numericalSpanningAt_of_admissible_confluence hw hMembership f (reducedFixedValue w hw) hbase hf0
    (reducedFixedValue_replicate_zero hw) hf (reducedFixedValue_kills_zero_shuffle hw)
    hSpan hDictionary

/-- Embed the fixed alphabet of zero and minus one into the three-pole alphabet. -/
def negativeLetter : Bool → DeletionPoint
  | false => .zero
  | true => .negOne

/-- The actual fixed negative integral of a weight-specific binary word, reduced modulo two. -/
def reducedNegativeWord (n : ℕ) (hn : 0 < n) (w : BinaryWord) : ReducedEuler n :=
  reducedFixedValue n hn (w.map negativeLetter)

theorem reducedNegativeWord_replicate_zero {n : ℕ} (hn : 0 < n) :
    reducedNegativeWord n hn (List.replicate n false) = 0 := by
  simpa only [reducedNegativeWord, List.map_replicate, negativeLetter] using
    reducedFixedValue_replicate_zero hn

theorem reducedNegativeWord_kills_zero_shuffle {n : ℕ} (hn : 0 < n)
    (k : ℕ) (hk : 0 < k) (v : BinaryWord) (hw : k + v.length = n) :
    shuffleSum (reducedNegativeWord n hn) (List.replicate k false) v = 0 := by
  change ((shuffles (List.replicate k false) v).map
    (reducedFixedValue n hn ∘ List.map negativeLetter)).sum = 0
  rw [← List.map_map, PolylogDepth.Specialization.ShuffleBlock.map_shuffles]
  simp only [List.map_replicate, negativeLetter]
  exact reducedFixedValue_kills_zero_shuffle hn k hk (v.map negativeLetter) (by simpa using hw)

/-- The numerical implication with both collections of word values taken
from the actual fixed regularized integrals. -/
theorem numericalSpanningAt_of_squared_confluence {w : ℕ} (hw : 0 < w)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (hbase : ∀ p a, a ≠ X → (p ++ [a]).length = w →
      reducedNegativeWord w hw ((p ++ [a]).map collapseMovingLetter) =
        evaluateDeletions (reducedFixedValue w hw) (p ++ [a]))
    (hSpan : Submodule.span (ZMod 2)
      (Set.range (fun q : {q : BinaryWord // q.length = w} => reducedNegativeWord w hw q.val)) = ⊤)
    (hDictionary : ∀ family (i : BlockIndex w),
      reducedFamily w family (hMembership family) i =
        ((rowSources family i.val).map (reducedNegativeWord w hw)).sum) :
    NumericalSpanningAt w :=
  numericalSpanningAt_of_fixed_confluence hw hMembership (reducedNegativeWord w hw) hbase
    (reducedNegativeWord_replicate_zero hw) (reducedNegativeWord_kills_zero_shuffle hw)
    hSpan hDictionary

end

end EulerFibonacci
