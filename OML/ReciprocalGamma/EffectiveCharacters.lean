import OML.ReciprocalGamma.LocalCharacters

/-! Combining the local characters at coprime exact prime-power factors. -/

namespace ReciprocalGamma
open DirichletCharacter
open Nat

private noncomputable def combine {a b : ℕ}
    (χ : DirichletCharacter ℂ a) (ψ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (a * b) :=
  χ.changeLevel (dvd_mul_right a b) * ψ.changeLevel (dvd_mul_left b a)

private theorem combine_primitive {a b : ℕ} [NeZero (a * b)] (hab : a.Coprime b)
    {χ : DirichletCharacter ℂ a} {ψ : DirichletCharacter ℂ b}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) : (combine χ ψ).IsPrimitive := by
  let χ' := χ.changeLevel (dvd_mul_right a b)
  let ψ' := ψ.changeLevel (dvd_mul_left b a)
  let η := combine χ ψ
  have hχ' : χ'.conductor = a := (conductor_changeLevel _ _).trans hχ
  have hψ' : ψ'.conductor = b := (conductor_changeLevel _ _).trans hψ
  have ha : a ∣ η.conductor := by
    have he : η * ψ'⁻¹ = χ' := by simp [η, χ', ψ', combine, mul_assoc]
    have h := conductor_mul_dvd_lcm_conductor η ψ'⁻¹
    rw [he, hχ', conductor_inv, hψ'] at h
    exact hab.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))
  have hb : b ∣ η.conductor := by
    have he : η * χ'⁻¹ = ψ' := by simp [η, χ', ψ', combine, mul_comm, mul_left_comm]
    have h := conductor_mul_dvd_lcm_conductor η χ'⁻¹
    rw [he, hψ', conductor_inv, hχ'] at h
    exact hab.symm.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))
  exact Nat.dvd_antisymm η.conductor_dvd_level (hab.mul_dvd_of_dvd_of_dvd ha hb)

private theorem combine_apply {a b : ℕ} (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b) {z : ℤ} (hz : IsCoprime z (↑(a * b) : ℤ)) :
    combine χ ψ z = χ z * ψ z := by
  rw [combine, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ hz,
    changeLevel_eq_cast_of_dvd' _ _ hz]

private theorem combine_sign {a b : ℕ} (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b) : combine χ ψ (-1) = χ (-1) * ψ (-1) := by
  simpa only [Int.cast_neg, Int.cast_one] using combine_apply χ ψ
    (z := -1) (by exact ⟨-1, 0, by ring⟩)

private theorem combine_two {a b : ℕ} (ho : Odd (a * b)) (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b) : combine χ ψ 2 = χ 2 * ψ 2 := by
  simpa only [Int.cast_ofNat] using combine_apply χ ψ (z := 2)
    (Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat))

private theorem exact_factor {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ k r : ℕ, n.factorization p = k + 1 ∧ p ^ (k + 1) * r = n ∧
      (p ^ (k + 1)).Coprime r := by
  have hpos : n.factorization p ≠ 0 :=
    (hp.factorization_pos_of_dvd hn hpn).ne'
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hk' : n.factorization p = k + 1 := hk
  refine ⟨k, ordCompl[p] n, hk', ?_, ?_⟩
  · exact hk' ▸ Nat.ordProj_mul_ordCompl_eq_self n p
  · exact (Nat.coprime_ordCompl hp hn).pow_left _

private theorem odd_level_primitive {n : ℕ} (hn : Odd n) :
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn₁ : n = 1
    · subst n
      exact ⟨1, isPrimitive_one_level_one⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn₁
    have hn₀ : n ≠ 0 := by rintro rfl; norm_num at hn
    have hp₂ : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hpn)
    obtain ⟨k, r, _, hqr, hcop⟩ := exact_factor hn₀ hp hpn
    have hr : r ∣ n := hqr ▸ dvd_mul_left _ _
    have hr₀ : r ≠ 0 := by rintro rfl; simp_all
    have hlt : r < n := by
      have hq : 1 < p ^ (k + 1) := Nat.one_lt_pow (by omega) hp.one_lt
      calc r < p ^ (k + 1) * r := by simpa using Nat.mul_lt_mul_of_pos_right hq hr₀.bot_lt
           _ = n := hqr
    obtain ⟨χ, hχ, _⟩ := odd_prime_power_odd (k := k) hp hp₂
    obtain ⟨ψ, hψ⟩ := ih r hlt (hn.of_dvd_nat hr)
    have : NeZero (p ^ (k + 1) * r) := ⟨hqr ▸ hn₀⟩
    exact hqr ▸ ⟨combine χ ψ, combine_primitive hcop hχ hψ⟩

private theorem odd_large_factor {n : ℕ} (hn : Odd n) (h₁₅ : ¬ n ∣ 15) :
    ∃ p k r : ℕ, p.Prime ∧ p ≠ 2 ∧ 7 ≤ p ^ (k + 1) ∧
      p ^ (k + 1) * r = n ∧ (p ^ (k + 1)).Coprime r := by
  classical
  by_contra! h
  have hn₀ : n ≠ 0 := by rintro rfl; norm_num at hn
  apply h₁₅
  apply (Nat.factorization_le_iff_dvd hn₀ (by decide : 15 ≠ 0)).mp
  intro p
  by_cases hm : p ∈ n.primeFactors
  · obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hm
    have hp₂ : p ≠ 2 := fun he => hn.not_two_dvd_nat (he ▸ hpn)
    have hp₃ : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨k, r, he, hqr, hcop⟩ := exact_factor hn₀ hp hpn
    have hsmall : p ^ (k + 1) < 7 :=
      lt_of_not_ge (fun hlarge => h p k r hp hp₂ hlarge hqr hcop)
    have hple : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) _
    have hk : k = 0 := by
      by_contra hk
      have hsq : p ^ 2 ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have h₉ : 9 ≤ p ^ 2 := Nat.pow_le_pow_left hp₃ 2
      omega
    have hp35 : p = 3 ∨ p = 5 := by
      have hle : p ≤ 6 := by omega
      interval_cases p
      · exact Or.inl rfl
      · exact ((by decide : ¬ Nat.Prime 4) hp).elim
      · exact Or.inr rfl
      · exact ((by decide : ¬ Nat.Prime 6) hp).elim
    rcases hp35 with rfl | rfl
    · rw [he, hk]
      exact Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3) (by decide) (by decide)
    · rw [he, hk]
      exact Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 5) (by decide) (by decide)
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hm
    simp [hm]

private def Varies (n : ℕ) (s : ℂ) : Prop :=
  ∃ χ ψ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ ψ.IsPrimitive ∧
    χ (-1) = s ∧ ψ (-1) = s ∧ χ 2 ≠ ψ 2

private theorem varies_combine {a b : ℕ} [NeZero (a * b)] (hab : a.Coprime b)
    (ho : Odd (a * b)) {s t : ℂ} (ha : Varies a s) {ρ : DirichletCharacter ℂ b}
    (hρ : ρ.IsPrimitive) (ht : ρ (-1) = t) : Varies (a * b) (s * t) := by
  obtain ⟨χ, ψ, hχ, hψ, hχs, hψs, hdiff⟩ := ha
  refine ⟨combine χ ρ, combine ψ ρ, combine_primitive hab hχ hρ, combine_primitive hab hψ hρ,
    by rw [combine_sign, hχs, ht], by rw [combine_sign, hψs, ht], ?_⟩
  have hb : Odd b := ho.of_dvd_nat (dvd_mul_left b a)
  have h₂ : IsUnit (2 : ZMod b) := (ZMod.isUnit_iff_coprime 2 b).mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr hb.not_two_dvd_nat)
  rw [combine_two ho, combine_two ho]
  exact fun h => hdiff (mul_right_cancel₀ (MulChar.apply_ne_zero_iff.mpr h₂) h)

private theorem odd_level_varies {n : ℕ} (hn : Odd n) (h₁₅ : ¬ n ∣ 15) :
    Varies n 1 ∧ Varies n (-1) := by
  obtain ⟨p, k, r, hp, hp₂, hlarge, hqr, hcop⟩ := odd_large_factor hn h₁₅
  subst n
  have hn₀ : p ^ (k + 1) * r ≠ 0 := by rintro h; rw [h] at hn; norm_num at hn
  have : NeZero (p ^ (k + 1) * r) := ⟨hn₀⟩
  obtain ⟨ρ, hρ⟩ := odd_level_primitive (hn.of_dvd_nat (dvd_mul_left _ _))
  have hEven : Varies (p ^ (k + 1)) 1 := odd_prime_power_varies_even hp hp₂ hlarge
  have hOdd : Varies (p ^ (k + 1)) (-1) :=
    odd_prime_power_varies_odd hp hp₂ (by omega)
  rcases ρ.even_or_odd with h | h
  · exact ⟨by simpa using varies_combine hcop hn hEven hρ h,
      by simpa using varies_combine hcop hn hOdd hρ h⟩
  · exact ⟨by simpa using varies_combine hcop hn hOdd hρ h,
      by simpa using varies_combine hcop hn hEven hρ h⟩

private theorem small_odd_levels {n : ℕ} (h : n ∣ 15) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have := Nat.le_of_dvd (by decide : 0 < 15) h
  interval_cases n <;> (try exact False.elim (by omega)) <;> decide

theorem odd_primitive_at_odd_level {n : ℕ} (hn : Odd n) (h₃ : 3 ≤ n) :
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ χ.Odd := by
  by_cases h : n ∣ 15
  · rcases small_odd_levels h with rfl | rfl | rfl | rfl
    · omega
    · exact odd_prime_power_odd (p := 3) (k := 0) (by decide) (by decide)
    · exact odd_prime_power_odd (p := 5) (k := 0) (by decide) (by decide)
    · obtain ⟨χ, hχ, ho⟩ := odd_prime_power_odd (p := 3) (k := 0) (by decide) (by decide)
      obtain ⟨ψ, hψ, he⟩ := odd_prime_power_even (p := 5) (k := 0) (by decide) (by decide) (by decide)
      refine ⟨combine χ ψ, combine_primitive (by decide) hχ hψ, ?_⟩
      rw [DirichletCharacter.Odd, combine_sign, show χ (-1) = -1 from ho, show ψ (-1) = 1 from he,
        mul_one]
  · obtain ⟨χ, _, hp, _, ho, _, _⟩ := (odd_level_varies hn h).2
    exact ⟨χ, hp, ho⟩

private theorem even_primitive_at_odd_level {n : ℕ} (hn : Odd n) (h₃ : n ≠ 3) :
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ χ.Even := by
  by_cases h : n ∣ 15
  · rcases small_odd_levels h with rfl | rfl | rfl | rfl
    · refine ⟨1, isPrimitive_one_level_one, ?_⟩
      rw [DirichletCharacter.Even, Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    · exact (h₃ rfl).elim
    · exact odd_prime_power_even (p := 5) (k := 0) (by decide) (by decide) (by decide)
    · obtain ⟨χ, hχ, ho⟩ := odd_prime_power_odd (p := 3) (k := 0) (by decide) (by decide)
      obtain ⟨ψ, hψ, ho'⟩ := odd_prime_power_odd (p := 5) (k := 0) (by decide) (by decide)
      refine ⟨combine χ ψ, combine_primitive (by decide) hχ hψ, ?_⟩
      rw [DirichletCharacter.Even, combine_sign, show χ (-1) = -1 from ho, show ψ (-1) = -1 from ho']
      norm_num
  · obtain ⟨χ, _, hp, _, he, _, _⟩ := (odd_level_varies hn h).1
    exact ⟨χ, hp, he⟩

theorem odd_characters_distinguish_two {n : ℕ} (hn : Odd n) (h₃ : 3 ≤ n)
    (hne₃ : n ≠ 3) (hne₁₅ : n ≠ 15) :
    ∃ χ ψ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ ψ.IsPrimitive ∧ χ.Odd ∧ ψ.Odd ∧
      χ 2 ≠ ψ 2 := by
  by_cases h : n ∣ 15
  · rcases small_odd_levels h with rfl | rfl | rfl | rfl
    · omega
    · exact (hne₃ rfl).elim
    · exact odd_prime_power_varies_odd (p := 5) (k := 0) (by decide) (by decide) (by decide)
    · exact (hne₁₅ rfl).elim
  · exact (odd_level_varies hn h).2

theorem odd_primitive_at_four_dvd {n : ℕ} (h₄ : 4 ∣ n) (hn : n ≠ 0) (h₁₂ : n ≠ 12) :
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ χ.Odd := by
  obtain ⟨k, r, he, hqr, hcop⟩ := exact_factor hn Nat.prime_two ((by decide : 2 ∣ 4).trans h₄)
  have hk : 1 ≤ k := by
    have h : 2 ≤ n.factorization 2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp h₄
    omega
  have hr : Odd r := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨j, hj⟩
    have hd : 2 ∣ r := ⟨j, by omega⟩
    have h₂ : 2 ∣ 2 ^ (k + 1) := dvd_pow_self _ (by omega)
    have := Nat.dvd_gcd h₂ hd
    rw [hcop.gcd_eq_one] at this
    omega
  have : NeZero (2 ^ (k + 1) * r) := ⟨hqr ▸ hn⟩
  suffices h : ∃ χ : DirichletCharacter ℂ (2 ^ (k + 1) * r), χ.IsPrimitive ∧ χ.Odd from
    hqr ▸ h
  by_cases hk₁ : k = 1
  · subst k
    have hr₃ : r ≠ 3 := fun h => h₁₂ (by simpa [h] using hqr.symm)
    obtain ⟨χ, hχ, ho⟩ := four_odd
    obtain ⟨ψ, hψ, he⟩ := even_primitive_at_odd_level hr hr₃
    refine ⟨combine χ ψ, combine_primitive hcop hχ hψ, ?_⟩
    rw [DirichletCharacter.Odd, combine_sign, show χ (-1) = -1 from ho,
      show ψ (-1) = 1 from he, mul_one]
  · obtain ⟨⟨χ, hχ, he⟩, ⟨ψ, hψ, ho⟩⟩ := two_power_both_parities k (by omega)
    obtain ⟨ρ, hρ⟩ := odd_level_primitive hr
    rcases ρ.even_or_odd with h | h
    · refine ⟨combine ψ ρ, combine_primitive hcop hψ hρ, ?_⟩
      rw [DirichletCharacter.Odd, combine_sign, show ψ (-1) = -1 from ho,
        show ρ (-1) = 1 from h, mul_one]
    · refine ⟨combine χ ρ, combine_primitive hcop hχ hρ, ?_⟩
      rw [DirichletCharacter.Odd, combine_sign, show χ (-1) = 1 from he,
        show ρ (-1) = -1 from h, one_mul]

end ReciprocalGamma
