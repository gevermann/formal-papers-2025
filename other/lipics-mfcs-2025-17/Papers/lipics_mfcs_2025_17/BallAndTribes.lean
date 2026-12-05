module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Sensitivity

/-!
# Hamming-Ball Uniqueness (Theorem 11) and Repaired Theorem 3 with `Tribes` Counterexample

This module establishes:
- **Theorem 11**: a hazard-free extension `hfExt f` with `s_u(f) ≤ s` is uniquely determined by
  its values on any Hamming ball of radius `4 s` in `{0, u, 1}^n` (proved at the sharper radius
  `2 s`, `eq_of_hfExt_eq_on_ball_two_mul`).
- **Theorem 3 (repaired)**: linear equivalence of `max(k₁, k₂), s_u(f), bs_u(f), cc_u(f)` together
  with the quadratic relationship `s_u(f) ≤ D_u(f) ≤ 4 s_u(f)²`.
- **Counterexample witness (`theorem_3_linear_du_counterexample`)**: balanced `Tribes_{k, k}` has
  `s_u ≤ cc_u ≤ 2 k - 1` yet `D_u ≥ k²`, refuting the literal claim in Theorem 3 (line 98 of the
  paper) that `D_u(f)` is linearly equivalent to `s_u, bs_u, cc_u, max(k₁, k₂)`.
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Theorem 11: Uniqueness from Any Hamming Ball of Radius `4 s` (Sharper: `2 s`) -/

/-- Standard Hamming distance on `{0, u, 1}^ι`: number of coordinates where `x` and `y` differ. -/
@[expose] def hammingDistU {ι : Type*} [Fintype ι] (x y : ι → Value) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- Pointwise sensitivity lower bound on deterministic u-query complexity:
`s_u(f) ≤ D_u(f)` (every sensitive coordinate at `x` must be queried on `x`). -/
theorem sensitivityU_le_complexityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : sensitivityU f ≤ complexityU f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexityU f
  rw [← hd]
  refine sensitivityU_le_of_forall fun x => ?_
  rw [sensitivityAtU_eq_card]
  refine (Finset.card_le_card fun i hi => ?_).trans (t.card_queries_le_depth x)
  obtain ⟨v, hv⟩ := mem_sensitiveCoordsU.mp hi
  by_contra hnot
  have heq : t.eval (Function.update x i v) = t.eval x :=
    t.eval_eq_of_forall_mem_queries fun j hj => by
      have hji : j ≠ i := fun h => hnot (h ▸ hj)
      simp [hji]
  rw [ht, ht] at heq
  exact hv heq

/-- Every Boolean input `y` admits a small witness agreeing with `y` on at most `s` coordinates
whose definite restriction already determines `f y`. -/
private theorem exists_prime_witness_of_sensitivityU_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {s : ℕ} (hs : sensitivityU f ≤ s) (y : ι → Bool) :
    ∃ S : Finset ι, S.card ≤ s ∧ ∀ z : ι → Bool, (∀ i ∈ S, z i = y i) → f z = f y := by
  have hk := (max_prime_le_sensitivityU f).trans hs
  cases hfy : f y with
  | true =>
    have himp : IsImplicant f (fun i => some (y i)) := fun z hz => by
      have : z = y := funext fun i => hz i (y i) rfl
      rw [this, hfy]
    obtain ⟨q, hqy, hqprime⟩ := exists_primeImplicant_sub himp
    refine ⟨supportBool q,
      (card_le_maxPrimeImplicantSize hqprime).trans ((le_max_left _ _).trans hk), fun z hz => ?_⟩
    exact hqprime.1 z fun i b hqi => by
      have hyb : y i = b := Option.some.inj (hqy i b hqi)
      exact (hz i (mem_supportBool.mpr (by simp [hqi]))).trans hyb
  | false =>
    have himp : IsImplicate f (fun i => some (y i)) := fun z hz => by
      have : z = y := funext fun i => hz i (y i) rfl
      rw [this, hfy]
    obtain ⟨q, hqy, hqprime⟩ := exists_primeImplicate_sub himp
    refine ⟨supportBool q,
      (card_le_maxPrimeImplicateSize hqprime).trans ((le_max_right _ _).trans hk), fun z hz => ?_⟩
    exact hqprime.1 z fun i b hqi => by
      have hyb : y i = b := Option.some.inj (hqy i b hqi)
      exact (hz i (mem_supportBool.mpr (by simp [hqi]))).trans hyb

/-- **Sharper Theorem 11 (radius `2 s`)**: two Boolean functions `f, g` with `s_u(f) ≤ s` and
`s_u(g) ≤ s` whose hazard-free extensions agree on the Hamming ball of radius `2 s` around any
center `c : ι → Value` are identical (`f = g`, hence `hfExt f = hfExt g`). -/
theorem eq_of_hfExt_eq_on_ball_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → Bool} {s : ℕ} (hf : sensitivityU f ≤ s) (hg : sensitivityU g ≤ s)
    (c : ι → Value) (hball : ∀ x, hammingDistU x c ≤ 2 * s → hfExt f x = hfExt g x) :
    f = g := by
  funext y
  obtain ⟨Sf, hSfcard, hSf⟩ := exists_prime_witness_of_sensitivityU_le hf y
  obtain ⟨Sg, hSgcard, hSg⟩ := exists_prime_witness_of_sensitivityU_le hg y
  -- Build a single ternary input `x` matching `Value.ofBool ∘ y` on `Sf ∪ Sg` and `c` elsewhere:
  -- `x` lies in the Hamming ball of radius `2 s` around `c`, yet `Sf` forces `hfExt f x = f y`
  -- and `Sg` forces `hfExt g x = g y`!
  let x : ι → Value := fun i => if i ∈ Sf ∪ Sg then Value.ofBool (y i) else c i
  have hxdist : hammingDistU x c ≤ 2 * s := by
    have hsub : (Finset.univ.filter fun i => x i ≠ c i) ⊆ Sf ∪ Sg := fun i hi => by
      by_contra hnot
      have hne := (Finset.mem_filter.mp hi).2
      simp only [x, hnot, ite_false, ne_eq, not_true_eq_false] at hne
    have hUle : (Sf ∪ Sg).card ≤ 2 * s := (Finset.card_union_le Sf Sg).trans (by omega)
    exact (Finset.card_le_card hsub).trans hUle
  have hfx : hfExt f x = Value.ofBool (f y) := by
    rw [hfExt_eq_ofBool_iff]
    intro z hz
    exact hSf z fun i hi => hz i (y i) (by simp only [x, Finset.mem_union_left _ hi, ite_true])
  have hgx : hfExt g x = Value.ofBool (g y) := by
    rw [hfExt_eq_ofBool_iff]
    intro z hz
    exact hSg z fun i hi => hz i (y i) (by simp only [x, Finset.mem_union_right _ hi, ite_true])
  have heq := hball x hxdist
  rw [hfx, hgx] at heq
  exact Value.ofBool_injective heq

/-- **Theorem 11 (Uniqueness from any radius-`4 s` Hamming ball in `{0, u, 1}^n`)**:
any two Boolean functions with `s_u(f) ≤ s` and `s_u(g) ≤ s` whose hazard-free extensions agree on
a Hamming ball of radius `4 s` around any center `c` have identical hazard-free extensions. -/
theorem theorem_11 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → Bool} {s : ℕ} (hf : sensitivityU f ≤ s) (hg : sensitivityU g ≤ s)
    (c : ι → Value) (hball : ∀ x, hammingDistU x c ≤ 4 * s → hfExt f x = hfExt g x) :
    hfExt f = hfExt g := by
  have hfg : f = g :=
    eq_of_hfExt_eq_on_ball_two_mul hf hg c fun x hx => hball x (hx.trans (by omega))
  rw [hfg]

/-! ### Theorem 3 (Repaired) and Explicit `Tribes` Counterexample to Linear `D_u` -/

/-- **Theorem 3 (Repaired)**: for every Boolean function `f`, the four combinatorial measures
`max(k₁, k₂)`, `s_u(f)`, `bs_u(f)`, and `cc_u(f)` are linearly equivalent (within factor `2`),
while `D_u(f)` satisfies `s_u(f) ≤ D_u(f) ≤ 4 · s_u(f)²` (and is not linearly bounded by `s_u` or
`cc_u`, as witnessed by `theorem_3_linear_du_counterexample`). -/
theorem theorem_3_repaired {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ≤ sensitivityU f ∧
      sensitivityU f ≤ blockSensitivityU f ∧
      blockSensitivityU f ≤ certificateComplexityU f ∧
      certificateComplexityU f ≤ 2 * max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ∧
      sensitivityU f ≤ complexityU f ∧
      complexityU f ≤ 4 * sensitivityU f ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem_19 f
  refine ⟨h1, h2, h3, ?_, sensitivityU_le_complexityU f,
    complexityU_le_four_mul_sensitivityU_sq f⟩
  omega

/-- Balanced `Tribes_{k, k}` function on `k × k` Boolean variables:
`∨_{i : Fin k} ∧_{j : Fin k} x (i, j)`. -/
@[expose] def tribesFun (k : ℕ) (x : (Fin k × Fin k) → Bool) : Bool :=
  decide (∃ i : Fin k, ∀ j : Fin k, x (i, j) = true)

/-- Every prime implicant of `tribesFun k` has size at most `k`. -/
theorem maxPrimeImplicantSize_tribesFun_le (k : ℕ) :
    maxPrimeImplicantSize (tribesFun k) ≤ k := by
  refine maxPrimeImplicantSize_le_of_forall fun p hprime => ?_
  let x₀ : (Fin k × Fin k) → Bool := fun ij => (p ij).getD false
  have hx0ag : AgreesBool p x₀ := fun ij b h => by simp [x₀, h]
  have hx0t : tribesFun k x₀ = true := hprime.1 x₀ hx0ag
  simp only [tribesFun, decide_eq_true_eq] at hx0t
  obtain ⟨i₀, hi₀⟩ := hx0t
  have hrow : ∀ j : Fin k, p (i₀, j) = some true := fun j => by
    have hj := hi₀ j
    cases h : p (i₀, j) with
    | none => simp [x₀, h] at hj
    | some b =>
      cases b
      · simp [x₀, h] at hj
      · rfl
  let q : PartialAssign (Fin k × Fin k) := fun ij => if ij.1 = i₀ then some true else none
  have hqp : SubAssign q p := fun ⟨i, j⟩ b hb => by
    by_cases hi : i = i₀
    · subst hi
      simp only [q, ite_true, Option.some.injEq] at hb
      rw [← hb]
      exact hrow j
    · simp [q, hi] at hb
  have hqimp : IsImplicant (tribesFun k) q := fun y hy => by
    simp only [tribesFun, decide_eq_true_eq]
    exact ⟨i₀, fun j => hy (i₀, j) true (by simp [q])⟩
  have hqp_eq : q = p := hprime.2 q hqp hqimp
  rw [← hqp_eq]
  have hsub : supportBool q ⊆ Finset.univ.image (fun j : Fin k => (i₀, j)) := fun ⟨i, j⟩ hij => by
    rw [mem_supportBool] at hij
    by_cases hi : i = i₀
    · subst hi; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    · simp [q, hi] at hij
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Every prime implicate of `tribesFun k` has size at most `k`. -/
theorem maxPrimeImplicateSize_tribesFun_le (k : ℕ) :
    maxPrimeImplicateSize (tribesFun k) ≤ k := by
  refine maxPrimeImplicateSize_le_of_forall fun p hprime => ?_
  let x₁ : (Fin k × Fin k) → Bool := fun ij => (p ij).getD true
  have hx1ag : AgreesBool p x₁ := fun ij b h => by simp [x₁, h]
  have hx1f : tribesFun k x₁ = false := hprime.1 x₁ hx1ag
  simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall] at hx1f
  choose col hcol using hx1f
  have hpick : ∀ i : Fin k, p (i, col i) = some false := fun i => by
    have hi := hcol i
    cases h : p (i, col i) with
    | none => simp [x₁, h] at hi
    | some b =>
      cases b
      · rfl
      · simp [x₁, h] at hi
  let q : PartialAssign (Fin k × Fin k) := fun ij => if ij.2 = col ij.1 then some false else none
  have hqp : SubAssign q p := fun ⟨i, j⟩ b hb => by
    by_cases hj : j = col i
    · subst hj
      simp only [q, ite_true, Option.some.injEq] at hb
      rw [← hb]
      exact hpick i
    · simp [q, hj] at hb
  have hqimp : IsImplicate (tribesFun k) q := fun y hy => by
    simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall]
    intro i
    refine ⟨col i, ?_⟩
    have := hy (i, col i) false (by simp [q])
    simp [this]
  have hqp_eq : q = p := hprime.2 q hqp hqimp
  rw [← hqp_eq]
  have hsub : supportBool q ⊆ Finset.univ.image (fun i : Fin k => (i, col i)) :=
    fun ⟨i, j⟩ hij => by
    rw [mem_supportBool] at hij
    by_cases hj : j = col i
    · subst hj; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · simp [q, hj] at hij
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- `tribesFun k` is evasive even on Boolean inputs: `k² ≤ D(tribesFun k) ≤ D_u(tribesFun k)`.
Adversary strategy: when querying `(i, j)`, answer `false` if this is the last unqueried coordinate
of row `i`, and `true` otherwise. -/
theorem sq_le_complexityU_tribesFun (k : ℕ) : k ^ 2 ≤ complexityU (tribesFun k) := by
  have hbin : ∀ (t : DecisionTree (Fin k × Fin k) Bool) (S : Finset (Fin k × Fin k))
      (a : (Fin k × Fin k) → Bool),
      (∀ i : Fin k, (∀ j, (i, j) ∈ S) → ∃ j, a (i, j) = false) →
      (∀ i : Fin k, (∃ j, (i, j) ∉ S) → ∀ j, (i, j) ∈ S → a (i, j) = true) →
      (∀ x : (Fin k × Fin k) → Bool, (∀ p ∈ S, x p = a p) → t.eval x = tribesFun k x) →
      k ^ 2 ≤ S.card + t.depth := by
    intro t
    induction t with
    | leaf b =>
      intro S a hfull hpart hcomp
      simp only [DecisionTree.depth_leaf, add_zero]
      by_contra hlt
      have hcard_univ : (Finset.univ : Finset (Fin k × Fin k)).card = k ^ 2 := by simp [sq]
      have hne_univ : S ≠ Finset.univ := fun h => by rw [h, hcard_univ] at hlt; omega
      have hcompl : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hne_univ (Finset.eq_univ_of_forall fun p => by
          by_contra hp
          have : p ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
          rw [h] at this; exact Finset.notMem_empty p this)
      obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hcompl
      have hnotS : (i₀, j₀) ∉ S := (Finset.mem_sdiff.mp hij₀).2
      let x₀ : (Fin k × Fin k) → Bool := fun p => if p ∈ S then a p else false
      have hx0f : tribesFun k x₀ = false := by
        simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall]
        intro i
        by_cases hall : ∀ j, (i, j) ∈ S
        · obtain ⟨j, hj⟩ := hfull i hall
          exact ⟨j, by simp [x₀, hall j, hj]⟩
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          exact ⟨j, by simp [x₀, hj]⟩
      let x₁ : (Fin k × Fin k) → Bool := fun p => if p ∈ S then a p else true
      have hx1t : tribesFun k x₁ = true := by
        simp only [tribesFun, decide_eq_true_eq]
        refine ⟨i₀, fun j => ?_⟩
        by_cases hmem : (i₀, j) ∈ S
        · simp [x₁, hmem, hpart i₀ ⟨j₀, hnotS⟩ j hmem]
        · simp [x₁, hmem]
      have h0 := hcomp x₀ (fun p hp => by simp [x₀, hp])
      have h1 := hcomp x₁ (fun p hp => by simp [x₁, hp])
      simp only [DecisionTree.eval_leaf, hx0f, hx1t] at h0 h1
      rw [h0] at h1
      cases h1
    | node p t₀ t₁ ih₀ ih₁ =>
      intro S a hfull hpart hcomp
      rcases p with ⟨i, j⟩
      by_cases hmem : (i, j) ∈ S
      · cases haij : a (i, j) with
        | false =>
          have hsub := ih₀ S a hfull hpart fun x hx => by
            have := hcomp x hx
            simpa [DecisionTree.eval_node, hx (i, j) hmem, haij] using this
          simp only [DecisionTree.depth_node]
          omega
        | true =>
          have hsub := ih₁ S a hfull hpart fun x hx => by
            have := hcomp x hx
            simpa [DecisionTree.eval_node, hx (i, j) hmem, haij] using this
          simp only [DecisionTree.depth_node]
          omega
      · by_cases hlast : ∀ j', j' ≠ j → (i, j') ∈ S
        · let S' := insert (i, j) S
          let a' := Function.update a (i, j) false
          have hfull' : ∀ i', (∀ j', (i', j') ∈ S') → ∃ j', a' (i', j') = false := fun i' hall => by
            by_cases hi : i' = i
            · subst hi; exact ⟨j, by simp [a']⟩
            · have hallS : ∀ j', (i', j') ∈ S := fun j' => by
                rcases Finset.mem_insert.mp (hall j') with heq | hs
                · exact absurd (congrArg Prod.fst heq) hi
                · exact hs
              obtain ⟨j', hj'⟩ := hfull i' hallS
              have hne : (i', j') ≠ (i, j) := fun h => hi (congrArg Prod.fst h)
              exact ⟨j', by simp [a', hne, hj']⟩
          have hpart' : ∀ i', (∃ j', (i', j') ∉ S') →
              ∀ j', (i', j') ∈ S' → a' (i', j') = true := by
            intro i' ⟨j₁, hj₁⟩ j' hj'
            have hi : i' ≠ i := by
              intro h; subst h
              by_cases hj1j : j₁ = j
              · subst hj1j; exact hj₁ (Finset.mem_insert_self _ _)
              · exact hj₁ (Finset.mem_insert_of_mem (hlast j₁ hj1j))
            have hj1S : (i', j₁) ∉ S := fun h => hj₁ (Finset.mem_insert_of_mem h)
            have hj'S : (i', j') ∈ S := by
              rcases Finset.mem_insert.mp hj' with heq | hs
              · exact absurd (congrArg Prod.fst heq) hi
              · exact hs
            have hne : (i', j') ≠ (i, j) := fun h => hi (congrArg Prod.fst h)
            simp [a', hne, hpart i' ⟨j₁, hj1S⟩ j' hj'S]
          have hcomp' : ∀ x, (∀ q ∈ S', x q = a' q) → t₀.eval x = tribesFun k x := fun x hx => by
            have hxS : ∀ q ∈ S, x q = a q := fun q hq => by
              have hne : q ≠ (i, j) := fun h => hmem (h ▸ hq)
              simpa [a', hne] using hx q (Finset.mem_insert_of_mem hq)
            have hxij : x (i, j) = false := by
              simpa [a'] using hx (i, j) (Finset.mem_insert_self _ _)
            simpa [DecisionTree.eval_node, hxij] using hcomp x hxS
          have hsub := ih₀ S' a' hfull' hpart' hcomp'
          rw [Finset.card_insert_of_notMem hmem] at hsub
          simp only [DecisionTree.depth_node]
          omega
        · push Not at hlast
          obtain ⟨j_other, hj_ne, hj_notS⟩ := hlast
          let S' := insert (i, j) S
          let a' := Function.update a (i, j) true
          have hfull' : ∀ i', (∀ j', (i', j') ∈ S') → ∃ j', a' (i', j') = false := fun i' hall => by
            have hi : i' ≠ i := by
              intro h; subst h
              rcases Finset.mem_insert.mp (hall j_other) with heq | hs
              · exact hj_ne (congrArg Prod.snd heq)
              · exact hj_notS hs
            have hallS : ∀ j', (i', j') ∈ S := fun j' => by
              rcases Finset.mem_insert.mp (hall j') with heq | hs
              · exact absurd (congrArg Prod.fst heq) hi
              · exact hs
            obtain ⟨j', hj'⟩ := hfull i' hallS
            have hne : (i', j') ≠ (i, j) := fun h => hi (congrArg Prod.fst h)
            exact ⟨j', by simp [a', hne, hj']⟩
          have hpart' : ∀ i', (∃ j', (i', j') ∉ S') →
              ∀ j', (i', j') ∈ S' → a' (i', j') = true := by
            intro i' ⟨j₁, hj₁⟩ j' hj'
            by_cases hq : (i', j') = (i, j)
            · rw [hq]; simp [a']
            · have hj1S : (i', j₁) ∉ S := fun h => hj₁ (Finset.mem_insert_of_mem h)
              have hj'S : (i', j') ∈ S := by
                rcases Finset.mem_insert.mp hj' with heq | hs
                · exact absurd heq hq
                · exact hs
              simp [a', hq, hpart i' ⟨j₁, hj1S⟩ j' hj'S]
          have hcomp' : ∀ x, (∀ q ∈ S', x q = a' q) → t₁.eval x = tribesFun k x := fun x hx => by
            have hxS : ∀ q ∈ S, x q = a q := fun q hq => by
              have hne : q ≠ (i, j) := fun h => hmem (h ▸ hq)
              simpa [a', hne] using hx q (Finset.mem_insert_of_mem hq)
            have hxij : x (i, j) = true := by
              simpa [a'] using hx (i, j) (Finset.mem_insert_self _ _)
            simpa [DecisionTree.eval_node, hxij] using hcomp x hxS
          have hsub := ih₁ S' a' hfull' hpart' hcomp'
          rw [Finset.card_insert_of_notMem hmem] at hsub
          simp only [DecisionTree.depth_node]
          omega
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexityU (tribesFun k)
  let tb : DecisionTree (Fin k × Fin k) Bool :=
    (t.toBinary .false).map fun v => match v with | .true => true | _ => false
  have htb : ∀ x, tb.eval x = tribesFun k x := fun x => by
    simp only [tb, DecisionTree.eval_map, TernaryTree.eval_toBinary]
    rw [ht (Value.ofBool ∘ x), hfExt_ofBool]
    cases tribesFun k x <;> rfl
  have hle := hbin tb ∅ (fun _ => false)
    (fun i hall => by
      exfalso
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 i
      · exact Finset.notMem_empty (i, (⟨0, hk⟩ : Fin k)) (hall ⟨0, hk⟩))
    (fun _ _ _ h => absurd h (Finset.notMem_empty _))
    (fun x _ => htb x)
  rw [Finset.card_empty, zero_add] at hle
  have hdepth : tb.depth ≤ complexityU (tribesFun k) := by
    rw [← hd]
    simpa [tb] using t.depth_toBinary_le .false
  exact hle.trans hdepth

/-- **Explicit refutation of the linear `D_u` claim in Theorem 3 (line 98 of source)**:
for every constant `C : ℕ`, taking `k = 2 * C + 2` gives `tribesFun k` with
`s_u(tribesFun k) ≤ cc_u(tribesFun k) ≤ 2 * k - 1` yet `C * cc_u(tribesFun k) < D_u(tribesFun k)`
(hence `D_u` is quadratic, not linear, in `s_u, bs_u, cc_u, max(k₁, k₂)`). -/
theorem theorem_3_linear_du_counterexample (C : ℕ) :
    let k := 2 * C + 2
    let f := tribesFun k
    sensitivityU f ≤ certificateComplexityU f ∧
      certificateComplexityU f ≤ 2 * k - 1 ∧
      C * certificateComplexityU f < complexityU f ∧
      C * sensitivityU f < complexityU f := by
  intro k f
  have hk1 : maxPrimeImplicantSize f ≤ k := maxPrimeImplicantSize_tribesFun_le k
  have hk2 : maxPrimeImplicateSize f ≤ k := maxPrimeImplicateSize_tribesFun_le k
  have hcc : certificateComplexityU f ≤ 2 * k - 1 := by
    have := certificateComplexityU_le_prime_sum_sub_one f
    omega
  have hsle : sensitivityU f ≤ certificateComplexityU f :=
    (sensitivityU_le_blockSensitivityU f).trans (blockSensitivityU_le_certificateComplexityU f)
  have hdu : k ^ 2 ≤ complexityU f := sq_le_complexityU_tribesFun k
  have hlt : C * (2 * k - 1) < k ^ 2 := by
    have hsub : 2 * k - 1 = 4 * C + 3 := by dsimp only [k]; omega
    rw [hsub]
    dsimp only [k]
    nlinarith
  refine ⟨hsle, hcc, ?_, ?_⟩
  · have h1 : C * certificateComplexityU f ≤ C * (2 * k - 1) := Nat.mul_le_mul_left C hcc
    omega
  · have h1 : C * sensitivityU f ≤ C * certificateComplexityU f := Nat.mul_le_mul_left C hsle
    have h2 : C * certificateComplexityU f ≤ C * (2 * k - 1) := Nat.mul_le_mul_left C hcc
    omega

end

end Papers.lipics_mfcs_2025_17
