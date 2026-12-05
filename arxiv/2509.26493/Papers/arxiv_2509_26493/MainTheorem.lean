module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26493.BooleanCase
public import Papers.arxiv_2509_26493.Defs
public import Papers.arxiv_2509_26493.SpecialCasesAndBackground
public import Papers.arxiv_2509_26493.TernaryChainWeights
public import Papers.arxiv_2509_26493.TernaryChains

import Mathlib.Tactic.Linarith

/-!
# Main Theorem for $\{0, 1, 2\}^n$, Uniqueness Characterization, and Non-Vacuity Witnesses

This module proves the main extremal theorem of `arXiv:2509.26493`
under standard Lean axioms:

1. **Unconditional maximality (`0 ≤ k ≤ n` and arbitrary `k, n`)**: for every `n, k : ℕ`,
   `optimalTernarySet n k = {x ∈ {0, 1, 2}^n | |x| ≡ n [MOD 2 * k + 1]}` satisfies
   `IsBoundedWidthAntichain 2 n k` and attains `#A ≤ #(optimalTernarySet n k)` over all
   bounded-width antichains of parameter `k`.
2. **Exact uniqueness threshold (`k ≠ 1`)**: under `k ≤ n`, `optimalTernarySet n k` is the unique
   bounded-width antichain of maximum cardinality if and only if `k ≠ 1` (`k = 0` via the
   full-cube boundary, and `2 ≤ k ≤ n` via strict positivity of `ternaryChainWeight` off
   `[allOnesTernary n]`), while `k = 1` (`1 ≤ n`) admits all `3` modular layers
   `modSumLayer 2 n 3 r` of equal size `3 ^ (n - 1)`, refuting the unqualified uniqueness claim in
   `\label{the_main_theorem}`.
3. **Overlap with the symmetric-chain-product middle layer (`n / 2 ≤ k ≤ n`)**: for `n ≤ 2 * k`,
   `optimalTernarySet n k` coincides with the middle layer `cubeLayer 2 n n`.
4. **Non-vacuity witnesses**: joint satisfiability on genuine non-degenerate instances in both
   the ternary (`n = 5, k = 2`, strictly intermediate regime `2 ≤ k < n / 2`) and Boolean
   (`n = 10, k = 3`) cubes.

## Main declarations

- `Papers.arxiv_2509_26493.the_main_theorem_card_le`,
  `Papers.arxiv_2509_26493.the_main_theorem_of_ne_one`,
  `Papers.arxiv_2509_26493.the_main_theorem`,
  `Papers.arxiv_2509_26493.the_main_theorem_unique_iff`,
  `Papers.arxiv_2509_26493.refutation_main_theorem_literal_uniqueness`,
  `Papers.arxiv_2509_26493.optimalTernarySet_one_of_pos`,
  `Papers.arxiv_2509_26493.nonunique_main_theorem_n_eq_one`,
  `Papers.arxiv_2509_26493.optimalTernarySet_eq_middle_cubeLayer_of_two_mul_ge`.
- `Papers.arxiv_2509_26493.nonvacuity_main_theorem_ternary`,
  `Papers.arxiv_2509_26493.nonvacuity_boolean_case`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.26493`):
- Section 1, `\label{the_main_theorem}` (lines 109–116) and Section 4 (lines 363–936):
  `the_main_theorem_card_le`, `the_main_theorem_of_ne_one`, `the_main_theorem`,
  `the_main_theorem_unique_iff`.
- Section 1, lines 95–106 (`n / 2 ≤ k ≤ n` middle layer):
  `optimalTernarySet_eq_middle_cubeLayer_of_two_mul_ge`.
- Section 3, Figure `\ref{d1_drawing1}` ($n = 10, k = 3$) and Section 4.1 example (line 417,
  $n = 5, k = 2$): `nonvacuity_main_theorem_ternary`, `nonvacuity_boolean_case`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for the `k = 1` (`1 ≤ n`)
uniqueness discrepancy in `\label{the_main_theorem}`, witnessed by
`refutation_main_theorem_literal_uniqueness` and `the_main_theorem_unique_iff`, as well as
`nonunique_main_theorem_n_eq_one` illustrating why `k ≤ n` is sharp for uniqueness when `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-- Maximum cardinality bound for the ternary cube $\{0, 1, 2\}^n$: every bounded-width antichain
`A` of parameter `k` satisfies `#A ≤ #(optimalTernarySet n k)`, proved at `k = 0` from the full
cube and for `1 ≤ k` from non-negative `ternaryChainWeight` values with induced weight `1`. -/
theorem the_main_theorem_card_le (n k : ℕ) {A : Finset (Fin n → Fin 3)}
    (hA : IsBoundedWidthAntichain 2 n k A) : #A ≤ #(optimalTernarySet n k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact card_le_optimalTernarySet_zero n A
  · exact card_le_optimalTernarySet_of_weights (𝕜 := ℚ)
      (fun _ hγ ↦ ternaryChainWeight_nonneg hk_pos hγ)
      (sum_ternaryChainWeight_eq_one n k) hA

/-- Characterization of maximum-cardinality bounded-width antichains in $\{0, 1, 2\}^n$ when
`k ≤ n` and `k ≠ 1`: `optimalTernarySet n k` is the unique extremal set. -/
theorem the_main_theorem_of_ne_one {n k : ℕ} (hkn : k ≤ n) (hk : k ≠ 1)
    {A : Finset (Fin n → Fin 3)} :
    (IsBoundedWidthAntichain 2 n k A ∧ #A = #(optimalTernarySet n k)) ↔
      A = optimalTernarySet n k := by
  refine ⟨fun ⟨hA, hcard⟩ ↦ ?_,
    fun h ↦ by subst h; exact ⟨optimalTernarySet_isBoundedWidthAntichain n k, rfl⟩⟩
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | _
  · obtain rfl : k = 0 := by omega
    exact (eq_optimalTernarySet_zero_iff n A).mp hcard
  · exact absurd hk1 hk
  · have hones : [allOnesTernary n] ∈ ternaryChainFamilyFinset n k :=
      singleton_mem_ternaryChainFamilyFinset (coordSum_allOnesTernary n)
    have hw0 : 0 ≤ ternaryChainWeight n k [allOnesTernary n] :=
      ternaryChainWeight_nonneg (by omega) hones
    have hw_pos : ∀ γ ∈ ternaryChainFamilyFinset n k, γ ≠ [allOnesTernary n] →
        0 < ternaryChainWeight n k γ :=
      fun γ hγ hne ↦ ternaryChainWeight_pos (by omega) (by omega) hγ hne
    exact eq_optimalTernarySet_of_weights (𝕜 := ℚ) (by omega) hw0 hw_pos
      (sum_ternaryChainWeight_eq_one n k) hA hcard

/-- **Main Theorem (Repaired Uniqueness Hypothesis)**: for all `0 ≤ k ≤ n`,
`optimalTernarySet n k` satisfies `IsBoundedWidthAntichain 2 n k`, achieves maximum cardinality
among all such subsets, and is the unique extremal subset whenever `k ≠ 1`. -/
theorem the_main_theorem {n k : ℕ} (hkn : k ≤ n) :
    IsBoundedWidthAntichain 2 n k (optimalTernarySet n k) ∧
      (∀ A : Finset (Fin n → Fin 3),
        IsBoundedWidthAntichain 2 n k A → #A ≤ #(optimalTernarySet n k)) ∧
      (k ≠ 1 → ∀ A : Finset (Fin n → Fin 3),
        IsBoundedWidthAntichain 2 n k A → #A = #(optimalTernarySet n k) →
          A = optimalTernarySet n k) :=
  ⟨optimalTernarySet_isBoundedWidthAntichain n k,
    fun _ hA ↦ the_main_theorem_card_le n k hA,
    fun hk _ hA hcard ↦ (the_main_theorem_of_ne_one hkn hk).mp ⟨hA, hcard⟩⟩

/-- Exact characterization of uniqueness under `k ≤ n`: `optimalTernarySet n k` is the unique
maximum-cardinality `IsBoundedWidthAntichain 2 n k` subset if and only if `k ≠ 1`. -/
theorem the_main_theorem_unique_iff {n k : ℕ} (hkn : k ≤ n) :
    (∀ A : Finset (Fin n → Fin 3),
        IsBoundedWidthAntichain 2 n k A → #A = #(optimalTernarySet n k) →
          A = optimalTernarySet n k) ↔
      k ≠ 1 := by
  refine ⟨fun huniq hk1 ↦ ?_, fun hk A hA hcard ↦
    (the_main_theorem_of_ne_one hkn hk).mp ⟨hA, hcard⟩⟩
  subst hk1
  let r : Fin 3 := if n % 3 = 0 then 1 else 0
  have hr : r.val ≠ n % 3 := by dsimp [r]; split_ifs <;> simp <;> omega
  obtain ⟨hbw, hcard, _, hne⟩ := modSumLayer_ternary_one_ne_optimalTernarySet hkn r hr
  exact hne (huniq _ hbw hcard)

/-- Refutation of the literal uniqueness statement in `\label{the_main_theorem}` at `n = 2, k = 1`,
where `modSumLayer 2 2 3 0` satisfies `IsBoundedWidthAntichain 2 2 1` and equals
`#(optimalTernarySet 2 1) = 3` while differing from `optimalTernarySet 2 1`. -/
theorem refutation_main_theorem_literal_uniqueness :
    ¬ (∀ n k : ℕ, k ≤ n → ∀ A : Finset (Fin n → Fin 3),
        IsBoundedWidthAntichain 2 n k A → #A = #(optimalTernarySet n k) →
          A = optimalTernarySet n k) := by
  intro h
  obtain ⟨hbw, _, hc0, hc_opt, _, hne⟩ := counterexample_main_theorem_unique_k_eq_one
  exact hne (h 2 1 (by decide) _ hbw (hc0.trans hc_opt.symm))

/-- At `n = 1` and `1 ≤ k`, `optimalTernarySet 1 k` reduces to the singleton
`{allOnesTernary 1}`. -/
theorem optimalTernarySet_one_of_pos {k : ℕ} (hk : 1 ≤ k) :
    optimalTernarySet 1 k = {allOnesTernary 1} := by
  ext x
  simp only [mem_optimalTernarySet, Finset.mem_singleton, coordSum_apply, Fin.sum_univ_one]
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by rw [hx]; simp⟩
  rw [Subsingleton.elim i 0]
  have hlt := (x 0).isLt
  have hq : (1 : ℕ) < 2 * k + 1 := by omega
  have hxq : (x 0).val < 2 * k + 1 := by omega
  change (x 0).val % (2 * k + 1) = 1 % (2 * k + 1) at hx
  rw [Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hq] at hx
  exact Fin.ext (by simpa using hx)

/-- Non-uniqueness in $\{0, 1, 2\}^1$ for all `1 ≤ k` (beyond `k ≤ n`), showing why `k ≤ n` is
also sharp for uniqueness when `2 ≤ k`. -/
theorem nonunique_main_theorem_n_eq_one {k : ℕ} (hk : 1 ≤ k) :
    IsBoundedWidthAntichain 2 1 k ({(fun _ : Fin 1 ↦ (0 : Fin 3))} : Finset (Fin 1 → Fin 3)) ∧
      #({(fun _ : Fin 1 ↦ (0 : Fin 3))} : Finset (Fin 1 → Fin 3)) = #(optimalTernarySet 1 k) ∧
      ({(fun _ : Fin 1 ↦ (0 : Fin 3))} : Finset (Fin 1 → Fin 3)) ≠ optimalTernarySet 1 k := by
  have hbw : IsBoundedWidthAntichain 2 1 k
      ({(fun _ : Fin 1 ↦ (0 : Fin 3))} : Finset (Fin 1 → Fin 3)) := by
    rw [isBoundedWidthAntichain_iff]
    intro x hx y hy hne _
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  have hopt := optimalTernarySet_one_of_pos hk
  refine ⟨hbw, by rw [hopt, Finset.card_singleton, Finset.card_singleton], ?_⟩
  rw [hopt]
  intro heq
  have hmem : (fun _ : Fin 1 ↦ (0 : Fin 3)) ∈ ({allOnesTernary 1} : Finset (Fin 1 → Fin 3)) :=
    heq ▸ Finset.mem_singleton_self _
  have := congrFun (Finset.mem_singleton.mp hmem) 0
  simp at this

/-- Overlap with the $n / 2 \le k \le n$ symmetric-chain-product regime: whenever `n ≤ 2 * k`,
`optimalTernarySet n k` coincides with the middle coordinate-sum layer `cubeLayer 2 n n`. -/
theorem optimalTernarySet_eq_middle_cubeLayer_of_two_mul_ge {n k : ℕ} (hnk : n ≤ 2 * k) :
    optimalTernarySet n k = cubeLayer 2 n n := by
  ext x
  rw [mem_optimalTernarySet, mem_cubeLayer]
  refine ⟨fun hmod ↦ ?_, fun hx ↦ by rw [hx]⟩
  have hle : coordSum x ≤ 2 * n := coordSum_le_mul x
  have hlt : n < 2 * k + 1 := by omega
  change coordSum x % (2 * k + 1) = n % (2 * k + 1) at hmod
  rw [Nat.mod_eq_of_lt hlt] at hmod
  have hdiv := Nat.div_add_mod (coordSum x) (2 * k + 1)
  rcases Nat.eq_zero_or_pos (coordSum x / (2 * k + 1)) with hq0 | hq_pos
  · rw [hq0, mul_zero, zero_add, hmod] at hdiv; exact hdiv.symm
  · have hge : (2 * k + 1) * 1 ≤ (2 * k + 1) * (coordSum x / (2 * k + 1)) :=
      Nat.mul_le_mul_left _ hq_pos
    omega

/-- Joint non-vacuity witness on a genuine intermediate ternary instance (`n = 5, k = 2`,
satisfying `2 ≤ k < n / 2` in the strict `2 ≤ k ≤ n` regime): `optimalTernarySet 5 2` is a
proper nonempty subset strictly larger than a singleton and distinct from `cubeLayer 2 5 5`,
`exampleBasicTernaryChain` lies in `ternaryChainFamilyFinset 5 2` with strictly positive
`ternaryChainWeight`, and `the_main_theorem` yields uniqueness and maximality. -/
theorem nonvacuity_main_theorem_ternary :
    (2 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 5 ∧ 2 * (2 : ℕ) < 5) ∧
      IsBoundedWidthAntichain 2 5 2 (optimalTernarySet 5 2) ∧
      1 < #(optimalTernarySet 5 2) ∧ #(optimalTernarySet 5 2) < 3 ^ 5 ∧
      optimalTernarySet 5 2 ≠ cubeLayer 2 5 5 ∧
      exampleBasicTernaryChain ∈ ternaryChainFamilyFinset 5 2 ∧
      0 < ternaryChainWeight 5 2 exampleBasicTernaryChain ∧
      (∀ A : Finset (Fin 5 → Fin 3),
        IsBoundedWidthAntichain 2 5 2 A → #A ≤ #(optimalTernarySet 5 2)) ∧
      (∀ A : Finset (Fin 5 → Fin 3),
        IsBoundedWidthAntichain 2 5 2 A → #A = #(optimalTernarySet 5 2) →
          A = optimalTernarySet 5 2) := by
  let x₀ : Fin 5 → Fin 3 := ![0, 0, 0, 0, 0]
  let x₁ : Fin 5 → Fin 3 := ![1, 0, 0, 0, 0]
  have hx₀_sum : coordSum x₀ = 0 := by rw [coordSum_apply]; decide
  have hx₁_sum : coordSum x₁ = 1 := by rw [coordSum_apply]; decide
  have hx₀_mem : x₀ ∈ optimalTernarySet 5 2 := by
    rw [mem_optimalTernarySet]; change coordSum x₀ % 5 = 5 % 5
    rw [hx₀_sum]
  have hx_ones : allOnesTernary 5 ∈ optimalTernarySet 5 2 := by
    rw [mem_optimalTernarySet, coordSum_allOnesTernary]
  have hne_pts : x₀ ≠ allOnesTernary 5 := by
    intro h
    have h0 := congrFun h 0
    rw [allOnesTernary_apply] at h0
    revert h0; decide
  have hcard_gt1 : 1 < #(optimalTernarySet 5 2) :=
    Finset.one_lt_card.mpr ⟨x₀, hx₀_mem, allOnesTernary 5, hx_ones, hne_pts⟩
  have hx₁_nmem : x₁ ∉ optimalTernarySet 5 2 := by
    rw [mem_optimalTernarySet]; change ¬ (coordSum x₁ % 5 = 5 % 5)
    rw [hx₁_sum]; decide
  have hcard_lt : #(optimalTernarySet 5 2) < 3 ^ 5 := by
    rw [show (3 ^ 5 : ℕ) = #(Finset.univ : Finset (Fin 5 → Fin 3)) by simp]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
        hx₁_nmem (heq.symm ▸ Finset.mem_univ x₁)⟩)
  have hne_mid : optimalTernarySet 5 2 ≠ cubeLayer 2 5 5 := by
    intro heq
    have hm : x₀ ∈ cubeLayer 2 5 5 := heq ▸ hx₀_mem
    rw [mem_cubeLayer, hx₀_sum] at hm
    omega
  have hfam_ex : exampleBasicTernaryChain ∈ ternaryChainFamilyFinset 5 2 := by
    rw [mem_ternaryChainFamilyFinset, isInTernaryChainFamily_iff]
    obtain ⟨hb, hw⟩ := isBasicTernaryChain_exampleBasicTernaryChain
    exact ⟨hb, Or.inl ⟨hw, by rw [hb.length_eq, hw]⟩⟩
  have hne_ex : exampleBasicTernaryChain ≠ [allOnesTernary 5] := by
    intro h
    have hc := congrArg List.length h
    rw [exampleBasicTernaryChain_def] at hc
    simp at hc
  obtain ⟨hbw, hmax, huniq⟩ := the_main_theorem (n := 5) (k := 2) (by decide)
  exact ⟨by decide, hbw, hcard_gt1, hcard_lt, hne_mid, hfam_ex,
    ternaryChainWeight_pos (n := 5) (k := 2) (by decide) (by decide) hfam_ex hne_ex,
    hmax, huniq (by decide)⟩

/-- Joint non-vacuity witness for the Boolean hypercube theorem at `n = 10, k = 3` (Figure 1,
`2 ≤ k < n / 2`, `Even n`), confirming feasibility, strict sub-cube size, unique optimality, and
`boolOptimalFloor 10 3 ≠ cubeLayer 1 10 5`. -/
theorem nonvacuity_boolean_case :
    (2 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 10 ∧ 2 * (3 : ℕ) < 10 ∧ Even (10 : ℕ)) ∧
      IsBoundedWidthAntichain 1 10 3 (boolOptimalFloor 10 3) ∧
      1 < #(boolOptimalFloor 10 3) ∧ #(boolOptimalFloor 10 3) < 2 ^ 10 ∧
      boolOptimalFloor 10 3 ≠ cubeLayer 1 10 5 ∧
      (∀ A : Finset (Fin 10 → Fin 2),
        IsBoundedWidthAntichain 1 10 3 A → #A ≤ #(boolOptimalFloor 10 3)) ∧
      (∀ A : Finset (Fin 10 → Fin 2),
        IsBoundedWidthAntichain 1 10 3 A → #A = #(boolOptimalFloor 10 3) →
          A = boolOptimalFloor 10 3) := by
  let y₀ : Fin 10 → Fin 2 := fun _ ↦ 0
  let y₁ : Fin 10 → Fin 2 := fun i ↦ if i.val < 5 then 1 else 0
  let y₂ : Fin 10 → Fin 2 := fun i ↦ if i.val < 9 then 1 else 0
  have hy₀_sum : coordSum y₀ = 0 := by rw [coordSum_apply]; decide
  have hy₁_sum : coordSum y₁ = 5 := by rw [coordSum_apply]; decide
  have hy₂_sum : coordSum y₂ = 9 := by rw [coordSum_apply]; decide
  have hy₀_nmem : y₀ ∉ boolOptimalFloor 10 3 := by
    rw [mem_boolOptimalFloor]; change ¬ (coordSum y₀ % 4 = 5 % 4)
    rw [hy₀_sum]; decide
  have hy₁_mem : y₁ ∈ boolOptimalFloor 10 3 := by
    rw [mem_boolOptimalFloor]; change coordSum y₁ % 4 = 5 % 4
    rw [hy₁_sum]
  have hy₂_mem : y₂ ∈ boolOptimalFloor 10 3 := by
    rw [mem_boolOptimalFloor]; change coordSum y₂ % 4 = 5 % 4
    rw [hy₂_sum]
  have hne_pts : y₁ ≠ y₂ := by
    intro h
    have h7 := congrFun h 7
    revert h7; decide
  have hcard_gt1 : 1 < #(boolOptimalFloor 10 3) :=
    Finset.one_lt_card.mpr ⟨y₁, hy₁_mem, y₂, hy₂_mem, hne_pts⟩
  have hcard_lt : #(boolOptimalFloor 10 3) < 2 ^ 10 := by
    rw [show (2 ^ 10 : ℕ) = #(Finset.univ : Finset (Fin 10 → Fin 2)) by simp]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
        hy₀_nmem (heq.symm ▸ Finset.mem_univ y₀)⟩)
  have hne_mid : boolOptimalFloor 10 3 ≠ cubeLayer 1 10 5 := by
    intro heq
    have hm : y₂ ∈ cubeLayer 1 10 5 := heq ▸ hy₂_mem
    rw [mem_cubeLayer, hy₂_sum] at hm
    omega
  exact ⟨⟨by decide, by decide, by decide, ⟨5, rfl⟩⟩,
    isBoundedWidthAntichain_boolOptimalFloor 10 3, hcard_gt1, hcard_lt, hne_mid,
    fun _ hA ↦ bool_card_le_optimal (by decide) (by decide) hA,
    fun _ hA hcard ↦ (bool_eq_optimal_iff_of_even ⟨5, rfl⟩ (by decide) (by decide)).mp
      ⟨hA, hcard⟩⟩

end Papers.arxiv_2509_26493
