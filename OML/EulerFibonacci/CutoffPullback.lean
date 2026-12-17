import OML.EulerFibonacci.MovingIntegral

/-! # A letterwise pullback for cut-off iterated integrals -/

namespace EulerFibonacci

noncomputable section

open Set intervalIntegral

/-- Multiply the coefficients and keep the order of the pulled-back letters. -/
def pullbackWords {α β K : Type*} [Monoid K] (letters : α → List (K × β)) :
    List α → List (K × List β)
  | [] => [(1, [])]
  | p :: w => (letters p).flatMap fun (c, q) =>
      (pullbackWords letters w).map fun (d, v) => (c * d, q :: v)

theorem pullbackWords_map {α β γ δ : Type*} (i : α → γ) (j : β → δ)
    {K R : Type*} [Monoid K] [Monoid R] (cast : K →* R)
    (letters : α → List (K × β)) (poles : γ → List (R × δ))
    (h : ∀ a, poles (i a) = (letters a).map (fun x => (cast x.1, j x.2)))
    (w : List α) :
    pullbackWords poles (w.map i) =
      (pullbackWords letters w).map (fun x => (cast x.1, x.2.map j)) := by
  induction w with
  | nil => simp [pullbackWords]
  | cons a w ih =>
    simp only [List.map_cons, pullbackWords, h, ih, List.map_flatMap, List.flatMap_map,
      List.map_map, Function.comp_def, map_mul]

theorem mem_pullbackWords_length {α β K : Type*} [Monoid K] {letters : α → List (K × β)}
    {w : List α} {x : K × List β} (hx : x ∈ pullbackWords letters w) :
    x.2.length = w.length := by
  induction w generalizing x with
  | nil => simp [pullbackWords] at hx; simp [hx]
  | cons p w ih =>
    obtain ⟨⟨c, q⟩, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨d, v⟩, hv, rfl⟩ := List.mem_map.mp h
    simpa only [List.length_cons] using congrArg Nat.succ (ih hv)

theorem mem_letter_of_mem_pullbackWords {α β K : Type*} [Monoid K]
    {letters : α → List (K × β)} {w : List α} {x : K × List β}
    (hx : x ∈ pullbackWords letters w) {q : β} (hq : q ∈ x.2) :
    ∃ p ∈ w, ∃ c, (c, q) ∈ letters p := by
  induction w generalizing x with
  | nil => simp [pullbackWords] at hx; simp [hx] at hq
  | cons p w ih =>
    obtain ⟨⟨c, r⟩, hcr, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨d, v⟩, hv, rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨p, List.mem_cons_self, c, hcr⟩
    · obtain ⟨b, hb, e, he⟩ := ih hv hq
      exact ⟨b, List.mem_cons_of_mem _ hb, e, he⟩

theorem getLast?_of_mem_pullbackWords {α β K : Type*} [Monoid K]
    {letters : α → List (K × β)} {w : List α} {x : K × List β}
    (hx : x ∈ pullbackWords letters w) {p : α} (hp : w.getLast? = some p) :
    ∃ c q, (c, q) ∈ letters p ∧ x.2.getLast? = some q := by
  induction w generalizing x with
  | nil => simp at hp
  | cons a w ih =>
    obtain ⟨⟨c, q⟩, hq, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨d, v⟩, hv, rfl⟩ := List.mem_map.mp hx
    by_cases hn : w = []
    · subst w
      have ha : a = p := by simpa using hp
      subst a
      have hv' : v = [] := congrArg Prod.snd (List.mem_singleton.mp hv)
      exact ⟨c, q, hq, by simp [hv']⟩
    · have hlast : w.getLast? = some p := by rwa [List.getLast?_cons_of_ne_nil hn] at hp
      have hvne : v ≠ [] := by
        intro he
        have hlen := mem_pullbackWords_length hv
        exact hn (List.length_eq_zero_iff.mp (by simpa [he] using hlen.symm))
      simpa only [List.getLast?_cons_of_ne_nil hvne] using ih hv hlast

private theorem integral_list_sum {α : Type*} {a b : ℝ} (l : List α) (f : α → ℝ → ℝ)
    (h : ∀ i ∈ l, ContinuousOn (f i) (uIcc a b)) :
    (∫ t in a..b, (l.map fun i => f i t).sum) =
      (l.map fun i => ∫ t in a..b, f i t).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hc : ∀ j ∈ l, ContinuousOn (f j) (uIcc a b) :=
      fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hsum : ContinuousOn (fun t => (l.map fun j => f j t).sum) (uIcc a b) := by
      clear ih h
      induction l with
      | nil => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
      | cons j l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hc j List.mem_cons_self).add (ih fun k hk => hc k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h i List.mem_cons_self).intervalIntegrable hsum.intervalIntegrable, ih hc]

private theorem sum_mul_expand {α β : Type*} (l : List α) (r : List β)
    (f : α → ℝ) (g : β → ℝ) :
    (l.map f).sum * (r.map g).sum =
      ((l.flatMap fun i => r.map fun j => f i * g j)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, add_mul, ih]
    congr 1
    clear ih l
    induction r with
    | nil => simp
    | cons j r ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Pulling back each differential form on a compact interval gives the
finite linear combination obtained by replacing its letter. -/
theorem cutoffIntegral_pullback {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (uIcc a b)) (hm : MonotoneOn φ (uIcc a b))
    (letters : ℝ → List (ℝ × ℝ)) (w : List ℝ)
    (hSource : ∀ p ∈ w, p ∉ uIcc (φ a) (φ b))
    (hTarget : ∀ p ∈ w, ∀ x ∈ letters p, x.2 ∉ uIcc a b)
    (hKernel : ∀ p ∈ w, ∀ t ∈ uIcc a b,
      φ' t * (φ t - p)⁻¹ = ((letters p).map fun x => x.1 * (t - x.2)⁻¹).sum) :
    cutoffIntegral (φ a) w (φ b) =
      ((pullbackWords letters w).map fun x => x.1 * cutoffIntegral a x.2 b).sum := by
  induction w generalizing b with
  | nil => simp [cutoffIntegral, pullbackWords]
  | cons p w ih =>
    let f (s : ℝ) := (s - p)⁻¹ * cutoffIntegral (φ a) w s
    have hf : ContinuousOn f (uIcc (φ a) (φ b)) := by
      apply ContinuousOn.mul _ (continuousOn_cutoffIntegral w
        (fun q hq => hSource q (List.mem_cons_of_mem _ hq)))
      exact ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ => p)).continuousOn.inv₀
        (fun t ht hz => by
          have he : t = p := sub_eq_zero.mp hz
          exact hSource p List.mem_cons_self (he ▸ ht)))
    have himg := hm.image_uIcc_subset
    have htail (t : ℝ) (ht : t ∈ uIcc a b) :
        cutoffIntegral (φ a) w (φ t) =
          ((pullbackWords letters w).map fun x => x.1 * cutoffIntegral a x.2 t).sum := by
      have hsub := uIcc_subset_uIcc_left ht
      have hpsub := uIcc_subset_uIcc_left (himg (mem_image_of_mem φ ht))
      exact ih (fun s hs => hd s (hsub hs)) (hc.mono hsub) (hm.mono hsub)
        (fun q hq hq' => hSource q (List.mem_cons_of_mem _ hq) (hpsub hq'))
        (fun q hq x hx hx' => hTarget q (List.mem_cons_of_mem _ hq) x hx (hsub hx'))
        (fun q hq s hs => hKernel q (List.mem_cons_of_mem _ hq) s (hsub hs))
    rw [cutoffIntegral]
    change (∫ s in φ a..φ b, f s) = _
    rw [← integral_deriv_smul_comp' hd hc (hf.mono himg)]
    let g (x : ℝ × List ℝ) (t : ℝ) :=
      x.1 * ((t - x.2.headD 0)⁻¹ * cutoffIntegral a x.2.tail t)
    calc
      _ = ∫ t in a..b, ((pullbackWords letters (p :: w)).map fun x => g x t).sum := by
        apply integral_congr
        intro t ht
        change φ' t * ((φ t - p)⁻¹ * cutoffIntegral (φ a) w (φ t)) = _
        rw [← mul_assoc, hKernel p List.mem_cons_self t ht, htail t ht, sum_mul_expand]
        simp only [pullbackWords, List.map_flatMap, List.map_map, Function.comp_def]
        congr 1
        apply List.flatMap_congr
        intro x _
        congr 1
        funext y
        change (x.1 * (t - x.2)⁻¹) * (y.1 * cutoffIntegral a y.2 t) =
          (x.1 * y.1) * ((t - x.2)⁻¹ * cutoffIntegral a y.2 t)
        ring
      _ = _ := by
        rw [integral_list_sum]
        · apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          obtain ⟨⟨c, q⟩, _, h⟩ := List.mem_flatMap.mp hx
          obtain ⟨⟨d, v⟩, _, rfl⟩ := List.mem_map.mp h
          change (∫ t in a..b, (c * d) * ((t - q)⁻¹ * cutoffIntegral a v t)) = _
          rw [integral_const_mul, cutoffIntegral]
        · intro x hx
          obtain ⟨⟨c, q⟩, hq, h⟩ := List.mem_flatMap.mp hx
          obtain ⟨⟨d, v⟩, hv, rfl⟩ := List.mem_map.mp h
          have hq' := hTarget p List.mem_cons_self _ hq
          have hv' (r : ℝ) (hr : r ∈ v) : r ∉ uIcc a b := by
            obtain ⟨s, hs, e, he⟩ := mem_letter_of_mem_pullbackWords hv hr
            exact hTarget s (List.mem_cons_of_mem _ hs) (e, r) he
          have hqCont : ContinuousOn (fun t : ℝ => (t - q)⁻¹) (uIcc a b) :=
            ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ => q)).continuousOn.inv₀
              fun t ht hz => by
                have he : t = q := sub_eq_zero.mp hz
                exact hq' (he ▸ ht))
          exact continuousOn_const.mul (hqCont.mul (continuousOn_cutoffIntegral v hv'))

open Filter Topology in
theorem tendsto_list_sum_map {α ι : Type*} {l : Filter ι} {f : α → ι → ℝ} {g : α → ℝ}
    (xs : List α) (h : ∀ a ∈ xs, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun t => (xs.map fun a => f a t).sum) l (𝓝 (xs.map g).sum) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons a xs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end

end EulerFibonacci
