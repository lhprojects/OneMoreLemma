import OML.EulerFibonacci.ConfluenceRecurrence
import OML.EulerFibonacci.FixedReduction
import OML.EulerFibonacci.FixedInitial

/-! # Reduction of the endpoint expansion modulo twice the Euler module -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology Polynomial
open scoped Pointwise

variable {U : Type*}

private abbrev evenEulerModule (n : ℕ) : Submodule OddDenominator ℝ :=
  (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule n

private theorem list_sum_mem_submodule {K : Type*} [AddCommGroup K]
    [Module OddDenominator K] (S : Submodule OddDenominator K) {l : List K}
    (h : ∀ a ∈ l, a ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact zero_mem _
  | cons a l ih =>
    exact add_mem (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem sum_map_sub {K : Type*} [AddCommGroup K] (l : List U) (f g : U → K) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

private theorem twice_mul_fixedValue {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ evenEulerModule n)
    (q : List DeletionPoint) : x * fixedValue q ∈ evenEulerModule (q.length + n) := by
  by_cases hq : q = []
  · subst q
    simpa using hx
  have hlen := List.length_pos_iff.mpr hq
  unfold evenEulerModule at hx ⊢
  rw [Submodule.ideal_span_singleton_smul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h := mul_mem_eulerModule hlen hn (fixedValue_mem_eulerModule hq) hy
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨fixedValue q * y, h, ?_⟩
  change oddDenominatorToReal 2 * (fixedValue q * y) =
    (oddDenominatorToReal 2 * y) * fixedValue q
  ring

/-- Sum only the deletion histories that take exactly the specified number
of steps. The list records the first deletion on the left. -/
def completeEndpoint {M : Type*} [AddCommGroup M] (labels : List DeletionPoint)
    (delete : DeletionPoint → U → List (ℤ × U)) (value : List DeletionPoint → M) :
    ℕ → U → List DeletionPoint → M
  | 0, _, p => value p
  | n + 1, u, p =>
    (labels.map fun c => ((delete c u).map fun (m, v) =>
      m • completeEndpoint labels delete value n v (p ++ [c])).sum).sum

theorem map_completeEndpoint {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (value : List DeletionPoint → M) (f : M →+ N)
    (n : ℕ) (u : U) (p : List DeletionPoint) :
    f (completeEndpoint labels delete value n u p) =
      completeEndpoint labels delete (f ∘ value) n u p := by
  induction n generalizing u p with
  | zero => rfl
  | succ n ih =>
    simp only [completeEndpoint, map_list_sum, List.map_map, Function.comp_def, map_zsmul, ih]

theorem completeEndpoint_congr_on_weight {M : Type*} [AddCommGroup M]
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    {f g : List DeletionPoint → M} (n : ℕ) (u : U) (p : List DeletionPoint)
    (h : ∀ q, q.length = p.length + n → f q = g q) :
    completeEndpoint labels delete f n u p =
      completeEndpoint labels delete g n u p := by
  induction n generalizing u p with
  | zero => exact h p (by simp)
  | succ n ih =>
    simp only [completeEndpoint]
    congr 1
    apply List.map_congr_left
    intro c _
    congr 1
    apply List.map_congr_left
    rintro ⟨m, v⟩ _
    rw [ih v (p ++ [c]) (fun q hq => h q (by
      simp only [List.length_append, List.length_singleton] at hq
      omega))]

/-- At each weight, the discrepancy between the full endpoint expansion
and its complete-deletion part lies in the prescribed submodule whenever the positive-rank constants
have this property after multiplication by each fixed word. -/
theorem confluenceEndpoint_sub_complete_mem
    {K : Type*} [CommRing K] [Module OddDenominator K]
    (S : ℕ → Submodule OddDenominator K) (value : List DeletionPoint → K)
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (rank : U → ℕ) (constant : U → K)
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 + 1 = rank u)
    (hzero : ∀ u, rank u = 0 → constant u = 1)
    (heven : ∀ u, 0 < rank u → ∀ p, constant u * value p ∈ S (p.length + rank u))
    (u : U) (n : ℕ) (hRank : rank u = n) (p : List DeletionPoint) :
    evaluateTerms (confluenceTerms labels delete constant n u)
      (fun q => value (p ++ q)) - completeEndpoint labels delete value n u p ∈
        S (p.length + n) := by
  induction n generalizing u p with
  | zero =>
    simp [confluenceTerms, evaluateTerms, completeEndpoint, hzero u hRank]
  | succ n ih =>
    rw [evaluateConfluenceTerms_succ, completeEndpoint]
    simp only [List.append_nil, add_sub_assoc]
    apply add_mem
    · rw [← hRank]
      exact heven u (by omega) p
    · rw [sum_map_sub]
      apply list_sum_mem_submodule
      rintro x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      rw [sum_map_sub]
      apply list_sum_mem_submodule
      rintro x hx
      obtain ⟨⟨m, v⟩, hv, rfl⟩ := List.mem_map.mp hx
      have hr : rank v = n := by have hh := hlower c u (m, v) hv; simp at hh; omega
      have he := ih v hr (p ++ [c])
      have hlen : (p ++ [c]).length + n = p.length + (n + 1) := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hlen] at he
      simp only [List.append_assoc, List.singleton_append] at he
      rw [← zsmul_eq_mul, ← smul_sub]
      exact (S _).toAddSubgroup.zsmul_mem he m

/-- At each weight, the discrepancy between the full endpoint expansion
and its complete-deletion part lies in twice the Euler module. -/
theorem confluenceEndpoint_sub_complete_mem_twice
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (rank : U → ℕ) (constant : U → ℝ)
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 + 1 = rank u)
    (hzero : ∀ u, rank u = 0 → constant u = 1)
    (heven : ∀ u, 0 < rank u → constant u ∈ evenEulerModule (rank u))
    (u : U) (n : ℕ) (hRank : rank u = n) (p : List DeletionPoint) :
    evaluateTerms (confluenceTerms labels delete constant n u)
      (fun q => fixedValue (p ++ q)) - completeEndpoint labels delete fixedValue n u p ∈
        evenEulerModule (p.length + n) :=
  confluenceEndpoint_sub_complete_mem evenEulerModule fixedValue labels delete rank constant
    hlower hzero (fun u hu p => twice_mul_fixedValue hu (heven u hu) p) u n hRank p

private theorem fixedAtWeight_coe (w : ℕ) (hw : 0 < w) {q : List DeletionPoint}
    (hq : q.length = w) : (fixedAtWeight w hw q : ℝ) = fixedValue q := by
  simp [fixedAtWeight, hq]

private theorem reduceEuler_eq_of_sub_mem_even {w : ℕ} {a b : eulerModule w}
    (h : (a : ℝ) - (b : ℝ) ∈ evenEulerModule w) :
    reduceEuler w a = reduceEuler w b := by
  unfold evenEulerModule at h
  rw [Submodule.ideal_span_singleton_smul] at h
  obtain ⟨x, hx, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
  let y : eulerModule w := ⟨x, hx⟩
  have hsub : (2 : OddDenominator) • y = a - b := Subtype.ext he
  have hz : reduceEuler w (a - b) = 0 := by
    rw [← hsub, map_smulₛₗ, map_ofNat]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_smul]
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- An endpoint identity over the reals gives the reduced complete-deletion
identity when all positive-weight initial constants are even. -/
theorem confluence_reduce_of_endpoint
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (rank : U → ℕ) (constant : U → ℝ)
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 + 1 = rank u)
    (hzero : ∀ u, rank u = 0 → constant u = 1)
    (heven : ∀ u, 0 < rank u → constant u ∈ evenEulerModule (rank u))
    {w : ℕ} (hw : 0 < w) (u : U) (hu : rank u = w) (q : List DeletionPoint) (hq : q.length = w)
    (hend : fixedValue q = evaluateTerms (confluenceTerms labels delete constant w u) fixedValue) :
    reducedFixedValue w hw q = completeEndpoint labels delete (reducedFixedValue w hw) w u [] := by
  let x := completeEndpoint labels delete (fixedAtWeight w hw) w u []
  have hx : (x : ℝ) = completeEndpoint labels delete fixedValue w u [] := by
    change (eulerModule w).subtype x = _
    change (eulerModule w).subtype.toAddMonoidHom
      (completeEndpoint labels delete (fixedAtWeight w hw) w u []) = _
    rw [map_completeEndpoint]
    exact completeEndpoint_congr_on_weight labels delete w u []
      (fun v hv => fixedAtWeight_coe w hw (by simpa using hv))
  have hd : (fixedAtWeight w hw q : ℝ) - (x : ℝ) ∈ evenEulerModule w := by
    rw [fixedAtWeight_coe w hw hq, hx, hend]
    simpa using confluenceEndpoint_sub_complete_mem_twice labels delete rank constant hlower hzero heven
      u w hu []
  have he := reduceEuler_eq_of_sub_mem_even hd
  change reducedFixedValue w hw q = reduceEuler w x at he
  change reducedFixedValue w hw q = (reduceEuler w).toAddMonoidHom x at he
  dsimp only [x] at he
  rwa [map_completeEndpoint] at he

/-- The unreduced finite endpoint equality for the real solution of the
moving deletion system, including weight zero. -/
theorem confluence_endpoint_of_differential_system
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (rank : U → ℕ) (F : U → ℝ → ℝ) (P : U → ℝ[X])
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 + 1 = rank u)
    (hF : ∀ u z, z ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F u)
      ((labels.map fun c => (z - fixedPole c)⁻¹ *
        ((delete c u).map fun (m, v) => (m : ℝ) * F v z).sum).sum) z)
    (hF_exp : ∀ u, HasLogExpansion (𝓝[>] 0) Real.log (F u) (P u))
    (u : U) (q : List DeletionPoint)
    (hlim : Tendsto (F u) (𝓝[<] 1) (𝓝 (fixedValue q))) :
    fixedValue q =
      evaluateTerms (confluenceTerms labels delete (fun v => (P v).coeff 0) (rank u) u) fixedValue := by
  let lower (v : List DeletionPoint) := Classical.choose (fixedInterior_lower_expansion v)
  let upper (v : List DeletionPoint) := Classical.choose (fixedInterior_upper_expansion v)
  have he := confluence_eqOn_of_differential_system labels fixedPole delete rank (fun v => (P v).coeff 0) F fixedInterior
    P lower (fun c v t ht => by have h := hlower c v t ht; omega) hF
    (by
      intro v z hz
      cases v with
      | nil =>
        apply (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq
        filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
        exact fixedInterior_nil ht
      | cons c cs => exact hasDerivAt_fixedInterior c cs hz)
    hF_exp
    (fun v => (Classical.choose_spec (fixedInterior_lower_expansion v)).2) (fun _ => rfl)
    (by simpa using (Classical.choose_spec (fixedInterior_lower_expansion [])).1)
    (fun c cs => by simpa using (Classical.choose_spec (fixedInterior_lower_expansion (c :: cs))).1)
    (rank u) u le_rfl
  have hend := confluence_endpoint_of_log_expansion (confluenceTerms labels delete (fun v => (P v).coeff 0) (rank u) u) he hlim
    (fun v => (Classical.choose_spec (fixedInterior_upper_expansion v)).2)
  have hcoeff : (fun v => (upper v).coeff 0) = fixedValue :=
    funext fun v => (Classical.choose_spec (fixedInterior_upper_expansion v)).1
  change fixedValue q = evaluateTerms _ (fun v => (upper v).coeff 0) at hend
  rw [hcoeff] at hend
  exact hend

/-- The reduced complete-deletion identity from the moving differential
equation and its endpoint data. The fixed-word analytic inputs are proved
for the actual regularized integrals. -/
theorem confluence_reduce_of_differential_system
    (labels : List DeletionPoint) (delete : DeletionPoint → U → List (ℤ × U))
    (rank : U → ℕ) (F : U → ℝ → ℝ) (P : U → ℝ[X])
    (hlower : ∀ c u t, t ∈ delete c u → rank t.2 + 1 = rank u)
    (hF : ∀ u z, z ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F u)
      ((labels.map fun c => (z - fixedPole c)⁻¹ *
        ((delete c u).map fun (m, v) => (m : ℝ) * F v z).sum).sum) z)
    (hF_exp : ∀ u, HasLogExpansion (𝓝[>] 0) Real.log (F u) (P u))
    (hzero : ∀ u, rank u = 0 → (P u).coeff 0 = 1)
    (heven : ∀ u, 0 < rank u → (P u).coeff 0 ∈ evenEulerModule (rank u))
    {w : ℕ} (hw : 0 < w) (u : U) (hu : rank u = w) (q : List DeletionPoint) (hq : q.length = w)
    (hlim : Tendsto (F u) (𝓝[<] 1) (𝓝 (fixedValue q))) :
    reducedFixedValue w hw q = completeEndpoint labels delete (reducedFixedValue w hw) w u [] := by
  have hend := confluence_endpoint_of_differential_system labels delete rank F P hlower hF hF_exp u q hlim
  rw [hu] at hend
  exact confluence_reduce_of_endpoint labels delete rank (fun v => (P v).coeff 0) hlower hzero heven
    hw u hu q hq hend

end

end EulerFibonacci
