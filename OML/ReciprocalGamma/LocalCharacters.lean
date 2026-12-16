import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Primitive Dirichlet characters at the prime-power factors of an effective denominator. -/

namespace ReciprocalGamma
open DirichletCharacter

private theorem cyclic_character {n : ℕ} [NeZero n] [IsCyclic (ZMod n)ˣ] :
    ∃ χ : DirichletCharacter ℂ n, orderOf χ = n.totient ∧
      ∀ a : (ZMod n)ˣ, χ a = 1 → a = 1 := by
  obtain ⟨e⟩ := mulEquiv_units ℂ n
  have : IsCyclic (DirichletCharacter ℂ n) := e.isCyclic.mpr inferInstance
  obtain ⟨χ, hχ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
    (inferInstance : IsCyclic (DirichletCharacter ℂ n))
  refine ⟨χ, ?_, ?_⟩
  · rw [← Nat.card_zpowers, hχ, Subgroup.card_top,
      card_eq_totient_of_hasEnoughRootsOfUnity ℂ n]
  · intro a ha
    by_contra hne
    have hne' : (a : ZMod n) ≠ 1 := fun h => hne (Units.ext h)
    obtain ⟨ψ, hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne'
    have hm : ψ ∈ Subgroup.zpowers χ := hχ ▸ Subgroup.mem_top ψ
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hm
    exact hψ ((MulChar.pow_apply_coe χ j a).trans (show χ ↑a ^ j = 1 by rw [ha, one_pow]))

private theorem prime_power_unit {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    IsUnit ((1 + p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p hk)).mpr h)

private theorem primitive_of_top_element {p k : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ (p ^ (k + 1))}
    (hu : IsUnit ((1 + p ^ k : ℕ) : ZMod (p ^ (k + 1))))
    (hχ : χ ((1 + p ^ k : ℕ) : ZMod (p ^ (k + 1))) ≠ 1) :
    χ.IsPrimitive := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hd : p ^ k ∣ p ^ (k + 1) := Nat.pow_dvd_pow _ (Nat.le_succ k)
  obtain ⟨j, hj, hjc⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  by_contra hn
  have hj' : j ≤ k := by
    apply Nat.le_of_lt_succ
    exact lt_of_le_of_ne hj (fun h => hn (by simpa [isPrimitive_def, h] using hjc))
  have hf := χ.factorsThrough_conductor.mono χ
    (hjc.symm ▸ Nat.pow_dvd_pow p hj') hd
  obtain ⟨u, hu⟩ := hu
  have hmap : ZMod.unitsMap hd u = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hd]
    simp
  have hker := (factorsThrough_iff_ker_unitsMap hd).mp hf (MonoidHom.mem_ker.mpr hmap)
  apply hχ
  rw [← hu, ← MulChar.coe_toUnitHom, MonoidHom.mem_ker.mp hker, Units.val_one]

private theorem top_element_order {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hpk : k + 2 ≤ p * k) :
    orderOf (((1 + p ^ k : ℕ) : ZMod (p ^ (k + 1)))) = p := by
  have h := ZMod.orderOf_one_add_mul_prime_pow hp k hk hpk 1
    (fun h => hp.not_dvd_one (by exact_mod_cast h)) 1
  rw [Nat.one_add] at h
  simpa using h

private theorem odd_prime_power_cyclic {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ (p ^ (k + 1)), χ.Odd ∧
      (∀ a : (ZMod (p ^ (k + 1)))ˣ, χ a = 1 → a = 1) ∧
      ∀ j : ℕ, (k = 0 → 0 < j ∧ j < p - 1) →
        (k ≠ 0 → ¬ p ∣ j) → (χ ^ j).IsPrimitive := by
  let n := p ^ (k + 1)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp hp₂ (k + 1)
  obtain ⟨χ, hord, hker⟩ := cyclic_character (n := n)
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hn : 3 ≤ n := hp₃.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have ho : χ.Odd := by
    rcases χ.even_or_odd with he | ho
    · have h := hker (-1) he
      have h' : (-(1 : ZMod n)) = 1 := congrArg Units.val h
      have h₂ : (2 : ZMod n) = 0 := by linear_combination -h'
      have hdiv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h₂
      exact ((not_le_of_gt hn) (Nat.le_of_dvd (by decide) hdiv)).elim
    · exact ho
  refine ⟨χ, ho, hker, fun j hj hj' => ?_⟩
  by_cases hk : k = 0
  · obtain ⟨hj₀, hjp⟩ := hj hk
    obtain ⟨e, he, hc⟩ := (Nat.dvd_prime_pow hp).mp (χ ^ j).conductor_dvd_level
    by_cases h : e = k + 1
    · simpa [h, isPrimitive_def, n] using hc
    have he₀ : e = 0 := by omega
    have h_one : χ ^ j = 1 := eq_one_iff_conductor_eq_one.mpr (by simpa [he₀] using hc)
    have hd := orderOf_dvd_of_pow_eq_one h_one
    rw [hord] at hd
    dsimp [n] at hd
    rw [hk, zero_add, pow_one, Nat.totient_prime hp] at hd
    exact (not_le_of_gt hjp (Nat.le_of_dvd hj₀ hd)).elim
  · have hunit := prime_power_unit hp hk
    have hpk : k + 2 ≤ p * k := by
      have := Nat.mul_le_mul_right k hp₃
      omega
    apply primitive_of_top_element hp hunit
    obtain ⟨u, hu⟩ := hunit
    rw [← hu, MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val]
    intro h
    have huj := congrArg Units.val (hker (u ^ j) h)
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu] at huj
    exact hj' hk ((top_element_order hp hk hpk) ▸ orderOf_dvd_of_pow_eq_one huj)

private theorem odd_power {n j : ℕ} {χ : DirichletCharacter ℂ n} (hχ : χ.Odd)
    (hj : Odd j) : (χ ^ j).Odd := by
  have hj₀ : j ≠ 0 := by rcases hj with ⟨r, hr⟩; omega
  rw [DirichletCharacter.Odd, MulChar.pow_apply' _ hj₀, show χ (-1) = -1 from hχ]
  exact hj.neg_one_pow

private theorem even_power {n j : ℕ} {χ : DirichletCharacter ℂ n} (hχ : χ.Odd)
    (hj₀ : j ≠ 0) (hj : Even j) : (χ ^ j).Even := by
  rw [DirichletCharacter.Even, MulChar.pow_apply' _ hj₀, show χ (-1) = -1 from hχ]
  exact hj.neg_one_pow

private theorem value_powers_ne {n i j : ℕ} {χ : DirichletCharacter ℂ n}
    (hker : ∀ a : (ZMod n)ˣ, χ a = 1 → a = 1) (hi : i ≤ j)
    (h₂ : IsUnit (2 : ZMod n)) (h : (2 : ZMod n) ^ (j - i) ≠ 1) :
    (χ ^ i) 2 ≠ (χ ^ j) 2 := by
  obtain ⟨u, hu⟩ := h₂
  rw [← hu, MulChar.pow_apply_coe, MulChar.pow_apply_coe,
    ← Nat.sub_add_cancel hi, pow_add]
  intro he
  have hx : χ (u : ZMod n) ^ (j - i) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero _ (MulChar.apply_ne_zero_iff.mpr u.isUnit))
    simpa [one_mul] using he.symm
  apply h
  have hc := congrArg Units.val (hker (u ^ (j - i)) (by
    simpa only [Units.val_pow_eq_pow_val, map_pow] using hx))
  simpa [hu] using hc

theorem odd_prime_power_odd {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ (p ^ (k + 1)), χ.IsPrimitive ∧ χ.Odd := by
  obtain ⟨χ, ho, _, hprim⟩ := odd_prime_power_cyclic (k := k) hp hp₂
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  exact ⟨χ, by simpa using hprim 1 (fun _ => by omega) (fun _ => hp.not_dvd_one), ho⟩

theorem odd_prime_power_even {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : p ^ (k + 1) ≠ 3) :
    ∃ χ : DirichletCharacter ℂ (p ^ (k + 1)), χ.IsPrimitive ∧ χ.Even := by
  obtain ⟨χ, ho, _, hprim⟩ := odd_prime_power_cyclic (k := k) hp hp₂
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hp₄ (hk : k = 0) : 4 ≤ p := by
    have : p ≠ 3 := by simpa [hk] using h
    omega
  exact ⟨χ ^ 2, hprim 2 (fun hk => by have := hp₄ hk; omega)
    (fun _ hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega),
    even_power ho (by decide) (by decide)⟩

private theorem two_isUnit_of_odd {n : ℕ} (hn : Odd n) : IsUnit (2 : ZMod n) :=
  (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat)

theorem odd_prime_power_varies_odd {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : 5 ≤ p ^ (k + 1)) :
    ∃ χ ψ : DirichletCharacter ℂ (p ^ (k + 1)),
      χ.IsPrimitive ∧ ψ.IsPrimitive ∧ χ.Odd ∧ ψ.Odd ∧ χ 2 ≠ ψ 2 := by
  let n := p ^ (k + 1)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨χ, ho, hker, hpw⟩ := odd_prime_power_cyclic (k := k) hp hp₂
  have hu : IsUnit (2 : ZMod n) := two_isUnit_of_odd (hp.odd_of_ne_two hp₂).pow
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hχ : (χ ^ 1).IsPrimitive := hpw 1 (fun _ => by omega) (fun _ => hp.not_dvd_one)
  by_cases hp_eq : p = 3
  · have hk : k ≠ 0 := by rintro rfl; norm_num [hp_eq] at h
    have hnd : ¬ p ∣ 5 := by norm_num [hp_eq]
    have hψ := hpw 5 (fun he => (hk he).elim) (fun _ => hnd)
    refine ⟨χ, χ ^ 5, by simpa using hχ, hψ, ho, odd_power ho (by decide), ?_⟩
    have hpow : (2 : ZMod n) ^ (5 - 1 : ℕ) ≠ 1 := by
        intro he
        have hcast : ((15 : ℕ) : ZMod n) = 0 := by norm_num at he ⊢; linear_combination he
        have hd := (ZMod.natCast_eq_zero_iff 15 n).mp hcast
        have h₉ : 9 ∣ n := by
          dsimp [n]
          rw [hp_eq, show (9 : ℕ) = 3 ^ 2 by decide]
          exact Nat.pow_dvd_pow _ (by omega)
        exact (by decide : ¬ 9 ∣ 15) (h₉.trans hd)
    simpa using value_powers_ne hker (by decide : 1 ≤ 5) hu hpow
  · have hp₅ : 5 ≤ p := by
      have ho := (hp.odd_of_ne_two hp₂).not_two_dvd_nat
      omega
    have hψ := hpw 3 (fun _ => by omega)
      (fun _ hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
    refine ⟨χ, χ ^ 3, by simpa using hχ, hψ, ho, odd_power ho (by decide), ?_⟩
    have hpow : (2 : ZMod n) ^ (3 - 1 : ℕ) ≠ 1 := by
        intro he
        have hcast : ((3 : ℕ) : ZMod n) = 0 := by norm_num at he ⊢; linear_combination he
        exact (not_le_of_gt (by omega : 3 < n))
          (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 n).mp hcast))
    simpa using value_powers_ne hker (by decide : 1 ≤ 3) hu hpow

theorem odd_prime_power_varies_even {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : 7 ≤ p ^ (k + 1)) :
    ∃ χ ψ : DirichletCharacter ℂ (p ^ (k + 1)),
      χ.IsPrimitive ∧ ψ.IsPrimitive ∧ χ.Even ∧ ψ.Even ∧ χ 2 ≠ ψ 2 := by
  let n := p ^ (k + 1)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨χ, ho, hker, hpw⟩ := odd_prime_power_cyclic (k := k) hp hp₂
  have hu : IsUnit (2 : ZMod n) := two_isUnit_of_odd (hp.odd_of_ne_two hp₂).pow
  have hp₀ (hk : k = 0) : 7 ≤ p := by simpa [hk] using h
  have hnd (hk : k ≠ 0) : ¬ p ∣ 4 := by
    intro hd
    obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (by simpa using hd : p ∣ 2 ^ 2)
    interval_cases e <;> norm_num at heq
    · exact hp.ne_one heq
    · exact hp₂ heq
    · exact (by decide : ¬ Nat.Prime 4) (heq ▸ hp)
  refine ⟨χ ^ 2, χ ^ 4, hpw 2 (fun hk => by have := hp₀ hk; omega)
    (fun hk hd => hnd hk (hd.trans (by decide))), hpw 4 (fun hk => by have := hp₀ hk; omega) hnd,
    even_power ho (by decide) (by decide), even_power ho (by decide) (by decide), ?_⟩
  have hpow : (2 : ZMod n) ^ (4 - 2 : ℕ) ≠ 1 := by
      intro he
      have hcast : ((3 : ℕ) : ZMod n) = 0 := by norm_num at he ⊢; linear_combination he
      exact (not_le_of_gt (by omega : 3 < n))
        (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 n).mp hcast))
  exact value_powers_ne hker (by decide : 2 ≤ 4) hu hpow

theorem four_odd : ∃ χ : DirichletCharacter ℂ 4, χ.IsPrimitive ∧ χ.Odd := by
  have hn : (-1 : ZMod 4) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
  refine ⟨χ, ?_, χ.even_or_odd.resolve_left hχ⟩
  apply primitive_of_top_element (p := 2) (k := 1) Nat.prime_two
    (prime_power_unit Nat.prime_two (by decide))
  convert hχ using 2
  decide

theorem two_power_both_parities (k : ℕ) (hk : 2 ≤ k) :
    (∃ χ : DirichletCharacter ℂ (2 ^ (k + 1)), χ.IsPrimitive ∧ χ.Even) ∧
    (∃ χ : DirichletCharacter ℂ (2 ^ (k + 1)), χ.IsPrimitive ∧ χ.Odd) := by
  let d := 2 ^ (k + 1)
  let t : ZMod d := ((1 + 2 ^ k : ℕ) : ZMod d)
  have : NeZero d := ⟨by positivity⟩
  have hu : IsUnit t := prime_power_unit Nat.prime_two (by omega)
  have htOrder : orderOf t = 2 := top_element_order Nat.prime_two (by omega) (by omega)
  have ht : t ≠ 1 := fun h => by simp [h] at htOrder
  have hsize : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have htNeg : t ≠ -1 := by
    intro h
    have hcast : ((2 + 2 ^ k : ℕ) : ZMod d) = 0 := by
      push_cast
      dsimp [t] at h
      push_cast at h
      linear_combination h
    have hdiv := (ZMod.natCast_eq_zero_iff _ d).mp hcast
    have hle := Nat.le_of_dvd (by positivity : 0 < 2 + 2 ^ k) hdiv
    dsimp [d] at hle
    rw [pow_succ] at hle
    omega
  have hn : (-1 : ZMod d) ≠ 1 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod d) = 0 := by
      norm_num
      linear_combination -h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 d).mp hcast)
    dsimp [d] at hle
    rw [pow_succ] at hle
    omega
  have htSquare : t ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (htOrder ▸ dvd_rfl)
  have eval (χ : DirichletCharacter ℂ d) (h : χ t ≠ 1) : χ t = -1 := by
    have hpow : χ t ^ 2 = 1 := by rw [← map_pow, htSquare, map_one]
    exact (sq_eq_one_iff.mp hpow).resolve_left h
  have evenWitness : ∃ χ : DirichletCharacter ℂ d, χ.Even ∧ χ t ≠ 1 := by
    obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ ht
    rcases χ.even_or_odd with he | ho
    · exact ⟨χ, he, hχ⟩
    · have hne : (-1 : ZMod d) * t ≠ 1 := by simpa [neg_eq_iff_eq_neg] using htNeg
      obtain ⟨ψ, hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne
      rw [map_mul] at hψ
      rcases ψ.even_or_odd with he | hodd
      · exact ⟨ψ, he, by simpa [show ψ (-1) = 1 from he] using hψ⟩
      · have hv : ψ t = 1 := by
          by_contra hv
          exact hψ (by rw [show ψ (-1) = -1 from hodd, eval ψ hv]; norm_num)
        refine ⟨χ * ψ, ?_, ?_⟩
        · rw [DirichletCharacter.Even, MulChar.mul_apply, show χ (-1) = -1 from ho,
            show ψ (-1) = -1 from hodd]
          norm_num
        · simpa [MulChar.mul_apply, hv] using hχ
  obtain ⟨χ, he, hχ⟩ := evenWitness
  refine ⟨⟨χ, primitive_of_top_element Nat.prime_two hu hχ, he⟩, ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
  have hodd : ψ.Odd := ψ.even_or_odd.resolve_left hψ
  by_cases hv : ψ t = 1
  · have hprod : (χ * ψ) t ≠ 1 := by simpa [MulChar.mul_apply, hv] using hχ
    refine ⟨χ * ψ, primitive_of_top_element Nat.prime_two hu hprod, ?_⟩
    rw [DirichletCharacter.Odd, MulChar.mul_apply, show χ (-1) = 1 from he,
      show ψ (-1) = -1 from hodd, one_mul]
  · exact ⟨ψ, primitive_of_top_element Nat.prime_two hu hv, hodd⟩

end ReciprocalGamma
