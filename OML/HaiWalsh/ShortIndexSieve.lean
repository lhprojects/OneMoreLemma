import OML.HaiWalsh.Indices
import OML.HaiWalsh.ShortSpectralCutoffs
import OML.HaiWalsh.SpectralLocalSums

/-! The transfer from the short modular sieve to the revised spectral index bound. -/

namespace HaiWalsh

/-- The moduli of the revised Appendix C sieve. -/
def shortIndexSieveModuli : Finset ℕ :=
  insert 8 ((Finset.Icc 101 199).filter fun q => q % 2 = 1)

/-- The upper endpoints included by the revised finite sieve. -/
def shortIndexSieveLimit (m : ℕ) : ℤ :=
  if m = 24 then 100000000 else 5000

/-- The modular conditions that survive the short sieve for this index, parameter, and shift. -/
def ShortIndexSievePasses (m : ℕ) (y s : ℤ) : Prop :=
  ∀ q ∈ shortIndexSieveModuli, IsSquare (V (y : ZMod q) m - (s : ZMod q))

/-- The finite check stated in Appendix C, expressed as emptiness of the exact intersection. -/
def ShortIndexSieveEmpty : Prop :=
  ∀ (m : ℕ) (y s : ℤ), 24 ≤ m → m ≤ 69 →
    1 ≤ y → y ≤ shortIndexSieveLimit m → (s = -1 ∨ s = 1) → ¬ ShortIndexSievePasses m y s

/-- The recurrence computes the residue of the integral coefficient from the reduced parameter. -/
theorem short_sieve_coefficient_residue (m q : ℕ) (y : ℤ) :
    (↑(V y m) : ZMod q) = V ((y % q : ℤ) : ZMod q) m := by
  rw [ZMod.intCast_mod]
  exact map_W (Int.castRingHom (ZMod q)) y (2*m)

/-- An integral solution satisfies the modular test at every sieve modulus. -/
theorem short_index_sieve_passes_of_equation {m : ℕ} {y z s : ℤ} (h : z^2+s = V y m) :
    ShortIndexSievePasses m y s := by
  intro q hq
  have hc : (z : ZMod q)^2 + (s : ZMod q) = V (y : ZMod q) m := by
    have hh := congrArg (Int.castRingHom (ZMod q)) h
    rw [map_add, map_pow, show Int.castRingHom (ZMod q) (V y m) = V (y : ZMod q) m from
      map_W (Int.castRingHom (ZMod q)) y (2*m)] at hh
    exact hh
  refine ⟨(z : ZMod q), ?_⟩
  rw [← hc, add_sub_cancel_right, pow_two]

/-- The revised analytical cutoffs and empty finite sieve exclude every index at least 24. -/
theorem haiWalsh_index_bound_of_short_sieve {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsieve : ShortIndexSieveEmpty)
    {x y z s : ℤ} {m : ℕ} (hsol : IsSolution x y z s) (hm : 0 < m)
    (hv : z^2+s = V y m) (hs : 24 ≤ m → a.IndexInequality y (↑(z^2+s) : ℝ)) :
    m ≤ 23 := by
  by_contra hn
  have hm₂₄ : 24 ≤ m := by omega
  obtain ⟨h69, h24, h25⟩ := haiWalsh_short_sieve_cutoffs_of_spectral h hsol hm hv hs
  have hy : 1 ≤ y := by have := hsol.2.1; omega
  have hb : y ≤ shortIndexSieveLimit m := by
    unfold shortIndexSieveLimit
    split
    · exact (h24 (by assumption)).le
    · exact (h25 (by omega)).le
  exact hsieve m y s hm₂₄ h69 hy hb hsol.2.2.2.1 (short_index_sieve_passes_of_equation hv)

/-- The revised index bound from the summed local spectral estimates and the short sieve. -/
theorem haiWalsh_short_spectral_bound_of_local_sums {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsieve : ShortIndexSieveEmpty)
    {x y z s : ℤ} {m : ℕ} (hsol : IsSolution x y z s) (hm : 0 < m) (hv : z^2+s = V y m)
    (hsums : 24 ≤ m → SpectralLocalSums a y (↑(z^2+s) : ℝ) z
      (spectralPellUnit x y (↑(z^2+s) : ℝ))) :
    m ≤ 23 :=
  haiWalsh_index_bound_of_short_sieve h hsieve hsol hm hv
    (fun hlarge => haiWalsh_spectral_index_inequality_of_local_sums h.toEnclosures
      hsol hm hv (hsums hlarge))

end HaiWalsh
