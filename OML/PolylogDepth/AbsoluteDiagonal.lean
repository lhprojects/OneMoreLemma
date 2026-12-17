module

public import OML.PolylogDepth.AbsoluteOrdinary

/-!
# Simultaneous truncation of the rays

Separate regularization agrees with extracting the constant after using
the same logarithmic parameter at both punctures. This follows from
separation at the midpoint and the exponential error bounds, which
permit multiplication of the two expansions.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Filter
open scoped Classical

variable {p q : PathData} {F : Kernel} {w : Word} {z : ℂ}

theorem Separated.diagonal (hs : Separated p F) (hp : p.puncture) :
    ∃ z, Regular p F z ∧ Accurate (fun t => F (Real.exp (-t)) (1 - Real.exp (-t))) z := by
  induction hs with
  | basic f w z hf hw =>
    obtain ⟨y, hy⟩ := raw_accurate hw (target_ray p hp)
    exact ⟨z*y, ⟨fun v => z * raw p.γ (1/2) w v, fun v _ => hf.mul (Accurate.const _),
      fun _ => (Accurate.const z).mul hy, fun h => (h hp).elim⟩, hf.mul hy⟩
  | sub _ _ ih jh =>
    obtain ⟨x, hx, hf⟩ := ih
    obtain ⟨y, hy, hg⟩ := jh
    exact ⟨_, hx.sub hy, hf.sub hg⟩
  | congr _ h ih =>
    obtain ⟨x, hx, hf⟩ := ih
    exact ⟨_, hx.congr (fun v hv => near_source.mono (fun _ ht => h _ v ht hv)),
      hf.congr ((near_source.and near_target).mono fun _ ht => h _ _ ht.1 ht.2)⟩

theorem diagonal_accurate (ha : p.allows w) (h : p.puncture) (hz : HasCoefficient p w z) :
    Accurate (fun t => raw p.γ (Real.exp (-t)) w (1 - Real.exp (-t))) z := by
  obtain ⟨y, hy, hf⟩ := (separated_raw ha).diagonal h
  exact hz.unique hy.has ▸ hf

def truncated (p : PathData) (w : Word) (t : ℝ) : ℂ :=
  raw p.γ (Real.exp (-t)) w (if p.puncture then 1 - Real.exp (-t) else 1)

theorem truncated_accurate (ha : p.allows w) (hz : HasCoefficient p w z) :
    Accurate (truncated p w) z := by
  unfold truncated
  by_cases h : p.puncture
  · simpa only [h, ite_true] using diagonal_accurate ha h hz
  simpa only [h, ite_false] using ordinary_accurate ha h hz

theorem coefficient_eq_of_truncated (ha : p.allows w) (hb : q.allows w)
    (he : truncated p w =ᶠ[atTop] truncated q w) :
    coefficient p w = coefficient q w :=
  ((truncated_accurate ha (has_coefficient ha)).congr he).unique
    (truncated_accurate hb (has_coefficient hb))

end PolylogDepth.Absolute
