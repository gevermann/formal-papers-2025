module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.Lemmata
public import Papers.arxiv_2509_11246.Subleading
public import Papers.arxiv_2509_11246.Quotient

import Mathlib.Tactic.IntervalCases

/-!
# Subleading Applications, Classification Theorems, and Generalized $k$-Regular Partitions

Subleading unique- and two-maximizer ($A_E^\star$) applications when $Q_E(n) = 1$, the main
asymptotic log-concavity and log-convexity classification theorems (Section 2), and applications to
generalized $k$-regular partitions ($E_k = \{k^m : m \ge 1\}$, Section 1) in Lean with standard
axioms.

## Main declarations

- **Section 5 ($Q_E(n) = 1$ subleading applications)**:
  - `Papers.arxiv_2509_11246.thm_one_two_three_four_mem_subleading`: subleading log-concavity
    for $1, 2, 3 \notin E$, $4 \in E$, $n \equiv 2 \pmod 3$;
  - `Papers.arxiv_2509_11246.eventually_logConvex_of_one_two_three_four_notMem`,
    `Papers.arxiv_2509_11246.eventually_logConcave_of_one_two_three_four_notMem`: two-maximizer
    ($A_E^\star$) threshold theorems for $1, 2, 3, 4 \notin E$, $n \equiv 2 \pmod 3$;
  - `Papers.arxiv_2509_11246.thm_one_r_succ_mid`: subleading log-concavity for
    $1 \le n \bmod r \le r - 2$.
- **Section 2 & Section 1 (main classification theorems & generalized $k$-regular partitions)**:
  - `Papers.arxiv_2509_11246.thm_one_two_three`,
    `Papers.arxiv_2509_11246.thm_one_two_three_four_mem`,
    `Papers.arxiv_2509_11246.thm_one_two_three_mem`,
    `Papers.arxiv_2509_11246.thm_one_three`,
    `Papers.arxiv_2509_11246.thm_one_three_five`,
    `Papers.arxiv_2509_11246.thm_one_r_succ`;
  - `Papers.arxiv_2509_11246.primePowerExceptions_two_classification`,
    `Papers.arxiv_2509_11246.primePowerExceptions_three_classification`,
    `Papers.arxiv_2509_11246.primePowerExceptions_four_classification`,
    `Papers.arxiv_2509_11246.primePowerExceptions_ge_five_classification`, and
    `powerWeightFamily` specializations.

## Source correspondence

Source file: `GHN14092025.tex`:
- Section 1 (lines 254--302) and Abstract (lines 145--153): generalized $k$-regular partition
  applications ($k = 2, 3, \ge 5$), $4 \in E$ contrast (`four_mem_classification`), and the
  $3, 4 \notin E$, $2 \in E$ specialization (`abstract_three_four_notMem_two_mem`).
- Section 2, Theorems 2.1--2.6: `thm_one_two_three`, `thm_one_two_three_four_mem`,
  `thm_one_two_three_mem`, `thm_one_three`, `thm_one_three_five`, `thm_one_r_succ` (each in both
  `restrictedDiscr` and `IsStrictLogConcaveAt` / `IsStrictLogConvexAt` forms).
- Section 5, Subsections 5.1, 5.2.1, 5.2.2, 5.3 (lines 1305--1376):
  `thm_one_two_three_four_mem_subleading`, `eventually_logConvex_of_one_two_three_four_notMem`,
  `eventually_logConcave_of_one_two_three_four_notMem`, and `thm_one_r_succ_mid`.
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Section 5: $Q_E(n) = 1$ subleading applications -/

/-! #### §5.1: `1, 2, 3 ∉ E`, `4 ∈ E`, `n ≥ 3`, `n % 3 = 2` -/

private lemma one_two_three_four_mem_unique_parts {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E) {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 2) :
    let q := (n - 2) / 3
    IsUniqueMaximizingPartition E n (List.replicate 1 2 ++ List.replicate q 3) ∧
      IsUniqueMaximizingPartition E (n - 1) (List.replicate 2 2 ++ List.replicate (q - 1) 3) ∧
      IsUniqueMaximizingPartition E (n + 1) (List.replicate (q + 1) 3) := by
  intro q
  have hn5 : 5 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ ?_⟩, ?_,
      fun K hK hKp ↦ ?_⟩
    · rcases List.mem_append.mp hm with hm2 | hm3
      · rw [List.eq_of_mem_replicate hm2]; exact ⟨by decide, h2⟩
      · rw [List.eq_of_mem_replicate hm3]; exact ⟨by decide, h3⟩
    · rw [maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 (by omega) hmod]
      simp [q]
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_mod_two h1 h2 h3 (by omega) hmod hK] at hKp
      simpa using hKp
  · refine ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ ?_⟩, ?_,
      fun K hK hKp ↦ ?_⟩
    · rcases List.mem_append.mp hm with hm2 | hm3
      · rw [List.eq_of_mem_replicate hm2]; exact ⟨by decide, h2⟩
      · rw [List.eq_of_mem_replicate hm3]; exact ⟨by decide, h3⟩
    · rw [maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) (by omega),
        show (n - 1 - 4) / 3 = q - 1 by omega]
      simp; ring
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_four_mem h1 h2 h3 h4
        (by omega) (by omega) hK, show (n - 1 - 4) / 3 = q - 1 by omega] at hKp
      simpa using hKp
  · refine ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ ?_⟩, ?_,
      fun K hK hKp ↦ ?_⟩
    · rw [List.eq_of_mem_replicate hm]; exact ⟨by decide, h3⟩
    · rw [maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 (by omega),
        show (n + 1) / 3 = q + 1 by omega]
      simp
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_mod_zero h1 h2 h3 (by omega) hK,
        show (n + 1) / 3 = q + 1 by omega] at hKp
      rw [hKp]

/-- Exact evaluation of $A_E(n)^2 / (A_E(n - 1)\, A_E(n + 1)) = 2 (n + 1) / (n - 2)$ for
$1, 2, 3 \notin E$, $4 \in E$, $n \ge 3$, and $n \equiv 2 \pmod 3$. -/
theorem maxSupportCoeff_ratio_of_one_two_three_four_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E) {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 2) :
    maxSupportCoeff E n ^ 2 / (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) - 2) := by
  set q := (n - 2) / 3
  have hn5 : 5 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨hLx, hLy, hLz⟩ := one_two_three_four_mem_unique_parts h1 h2 h3 h4 hn hmod
  rw [maxSupportCoeff_replicate_append_replicate (by decide : 2 ≠ 3) hLx,
    maxSupportCoeff_replicate_append_replicate (by decide : 2 ≠ 3) hLy,
    maxSupportCoeff_replicate hLz]
  have hq_fac : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
    have hnat : q.factorial = q * (q - 1).factorial := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel hq1]
    exact_mod_cast hnat
  have hq1_fac : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ q
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqf0 : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_cast : (n : ℝ) = 3 * (q : ℝ) + 2 := by
    have hnat : n = 3 * q + 2 := by omega
    exact_mod_cast hnat
  rw [hn_cast, hq1_fac, hq_fac]
  norm_num [Nat.factorial_one, Nat.factorial_two]
  field_simp; ring

/-- Subleading strict log-concavity (`restrictedDiscr` form) when $1, 2, 3 \notin E$, $4 \in E$,
$n \ge 3$, and $n \equiv 2 \pmod 3$. -/
theorem thm_one_two_three_four_mem_subleading {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  set q := (n - 2) / 3
  have hn5 : 5 ≤ n := by omega
  obtain ⟨hLx, hLy, hLz⟩ := one_two_three_four_mem_unique_parts h1 h2 h3 h4 hn hmod
  have heq : ∀ ℓ,
      (((List.replicate 1 2 ++ List.replicate q 3).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2 =
        ((List.replicate 2 2 ++ List.replicate (q - 1) 3).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          ((List.replicate (q + 1) 3).map
            fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
    intro ℓ
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, pow_one]
    have hexp : q * 2 = (q - 1) + (q + 1) := by omega
    rw [mul_pow, ← pow_mul, hexp, pow_add]; ring
  have hequiv :
      (fun ℓ ↦ (((List.replicate 1 2 ++ List.replicate q 3).map
        fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2) ~[atTop]
      (fun ℓ ↦
        ((List.replicate 2 2 ++ List.replicate (q - 1) 3).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          ((List.replicate (q + 1) 3).map
            fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) := by
    simpa only [heq] using (Asymptotics.IsEquivalent.refl (l := atTop))
  have hA : 1 < maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) := by
    rw [maxSupportCoeff_ratio_of_one_two_three_four_mem h1 h2 h3 h4 hn hmod]
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    rw [one_lt_div (by linarith)]; linarith
  exact thm_involved_logConcave hf h1 (n₀ := 2) (by decide)
    (fun m hm ↦ maxSupportProduct_pred_lt_of_one_two_three h1 h2 h3 hm)
    (by omega) hLx hLy hLz hequiv hA

/-- Subleading strict log-concavity (`IsStrictLogConcaveAt` form) when $1, 2, 3 \notin E$,
$4 \in E$, $n \ge 3$, and $n \equiv 2 \pmod 3$. -/
theorem thm_one_two_three_four_mem_subleading_isStrictLogConcaveAt {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (thm_one_two_three_four_mem_subleading hf h1 h2 h3 h4 hn hmod).mono
    fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-! #### §§5.2.1–5.2.2: `1, 2, 3, 4 ∉ E`, `n % 3 = 2` -/

private lemma one_two_three_four_mono_triple {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 4 ≤ n) :
    maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1) ∧
      maxSupportProduct E (n - 1) < maxSupportProduct E n ∧
      maxSupportProduct E n < maxSupportProduct E (n + 1) := by
  refine ⟨?_, maxSupportProduct_pred_lt_of_one_two_three h1 h2 h3 (by omega), ?_⟩
  · simpa only [show n - 1 - 1 = n - 2 by omega] using
      maxSupportProduct_pred_lt_of_one_two_three h1 h2 h3 (m := n - 1) (by omega)
  · simpa only [Nat.add_sub_cancel] using
      maxSupportProduct_pred_lt_of_one_two_three h1 h2 h3 (m := n + 1) (by omega)

private lemma maxSupportKostantSum_one_two_three_four_notMem_eval {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) (ℓ : ℕ) :
    let q := (n - 5) / 3
    let u2 := (restrictedDivisorSum E f ℓ 2 : ℝ) / 2
    let u3 := (restrictedDivisorSum E f ℓ 3 : ℝ) / 3
    let u4 := (restrictedDivisorSum E f ℓ 4 : ℝ) / 4
    maxSupportKostantSum E f ℓ (n - 1) =
        (1 / (2 * (q.factorial : ℝ))) * (2 * u4 + u2 ^ 2) * u3 ^ q ∧
      maxSupportKostantSum E f ℓ n =
        (1 / (((q + 1).factorial : ℝ))) * u2 * u3 ^ (q + 1) ∧
      maxSupportKostantSum E f ℓ (n + 1) =
        (1 / (((q + 2).factorial : ℝ))) * u3 ^ (q + 2) := by
  intro q u2 u3 u4
  let L₁ := List.replicate 1 4 ++ List.replicate q 3
  let L₂ := List.replicate 2 2 ++ List.replicate q 3
  have hL₁_mem : L₁ ∈ supportCompositions E (n - 1) := by
    rw [mem_supportCompositions_iff]
    refine ⟨by simp [L₁]; omega, fun m hm ↦ ?_⟩
    rcases List.mem_append.mp hm with hm4 | hm3
    · rw [List.eq_of_mem_replicate hm4]; exact ⟨by decide, h4⟩
    · rw [List.eq_of_mem_replicate hm3]; exact ⟨by decide, h3⟩
  have hL₂_mem : L₂ ∈ supportCompositions E (n - 1) := by
    rw [mem_supportCompositions_iff]
    refine ⟨by simp [L₂]; omega, fun m hm ↦ ?_⟩
    rcases List.mem_append.mp hm with hm2 | hm3
    · rw [List.eq_of_mem_replicate hm2]; exact ⟨by decide, h2⟩
    · rw [List.eq_of_mem_replicate hm3]; exact ⟨by decide, h3⟩
  have htwo : IsTwoMaximizingPartitions E (n - 1) L₁ L₂ := by
    refine ⟨hL₁_mem, ?_, hL₂_mem, ?_, ?_, fun K hK hKp ↦ ?_⟩
    · rw [maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) (by omega),
        show (n - 1 - 4) / 3 = q by omega]
      simp [L₁]
    · rw [maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 (by omega) (by omega),
        show (n - 1 - 4) / 3 = q by omega]
      simp [L₂]; ring
    · intro hperm
      have hc := hperm.count_eq (a := 4)
      have hc1 : L₁.count 4 = 1 := by
        dsimp only [L₁]; rw [List.count_append, List.count_replicate, List.count_replicate]; simp
      have hc2 : L₂.count 4 = 0 := by
        dsimp only [L₂]; rw [List.count_append, List.count_replicate, List.count_replicate]; simp
      omega
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_four_notMem h1 h2 h3
        (by omega) (by omega) hK, show (n - 1 - 4) / 3 = q by omega] at hKp
      simpa [L₁, L₂] using hKp
  let Lx := List.replicate 1 2 ++ List.replicate (q + 1) 3
  have hLx : IsUniqueMaximizingPartition E n Lx := by
    refine ⟨mem_supportCompositions_iff.mpr ⟨by simp [Lx]; omega, fun m hm ↦ ?_⟩, ?_,
      fun K hK hKp ↦ ?_⟩
    · rcases List.mem_append.mp hm with hm2 | hm3
      · rw [List.eq_of_mem_replicate hm2]; exact ⟨by decide, h2⟩
      · rw [List.eq_of_mem_replicate hm3]; exact ⟨by decide, h3⟩
    · rw [maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 (by omega) hmod,
        show (n - 2) / 3 = q + 1 by omega]
      simp [Lx]
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_mod_two h1 h2 h3
        (by omega) hmod hK, show (n - 2) / 3 = q + 1 by omega] at hKp
      simpa [Lx] using hKp
  let Lz := List.replicate (q + 2) 3
  have hLz : IsUniqueMaximizingPartition E (n + 1) Lz := by
    refine ⟨mem_supportCompositions_iff.mpr ⟨by simp [Lz]; omega, fun m hm ↦ ?_⟩, ?_,
      fun K hK hKp ↦ ?_⟩
    · rw [List.eq_of_mem_replicate hm]; exact ⟨by decide, h3⟩
    · rw [maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 (by omega),
        show (n + 1) / 3 = q + 2 by omega]
      simp [Lz]
    · rw [prod_eq_maxSupportProduct_iff_of_one_two_three_mod_zero h1 h2 h3 (by omega) hK,
        show (n + 1) / 3 = q + 2 by omega] at hKp
      rw [hKp]
  refine ⟨?_, ?_, ?_⟩
  · rw [maxSupportKostantSum_of_two f ℓ (n - 1) htwo,
      permPartitionCoeff_replicate_append_replicate (by decide : 4 ≠ 3) hL₁_mem,
      permPartitionCoeff_replicate_append_replicate (by decide : 2 ≠ 3) hL₂_mem]
    simp only [L₁, L₂, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
      pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, one_mul]
    change 1 / (q.factorial : ℝ) * (u4 * u3 ^ q) +
        1 / (2 * (q.factorial : ℝ)) * (u2 ^ 2 * u3 ^ q) =
      1 / (2 * (q.factorial : ℝ)) * (2 * u4 + u2 ^ 2) * u3 ^ q
    have hqf0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · rw [maxSupportKostantSum_of_unique f ℓ n hLx,
      maxSupportCoeff_replicate_append_replicate (by decide : 2 ≠ 3) hLx]
    simp only [Lx, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
      pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
    change 1 / ((q + 1).factorial : ℝ) * (u2 * u3 ^ (q + 1)) =
      1 / ((q + 1).factorial : ℝ) * u2 * u3 ^ (q + 1)
    ring
  · rw [maxSupportKostantSum_of_unique f ℓ (n + 1) hLz, maxSupportCoeff_replicate hLz]
    simp only [Lz, List.map_replicate, List.prod_replicate]
    rfl

private lemma restrictedDivisorSum_two_four_pos {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h2 : 2 ∉ E) (h4 : 4 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < (restrictedDivisorSum E f ℓ 2 : ℝ) ∧ 0 < (restrictedDivisorSum E f ℓ 4 : ℝ) := by
  classical
  have h2d : 2 ∈ (2 : ℕ).divisors.filter (· ∉ E) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl 2, by decide⟩, h2⟩
  have h4d : 4 ∈ (4 : ℕ).divisors.filter (· ∉ E) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl 4, by decide⟩, h4⟩
  have h2le : 2 * f ℓ 2 ≤ restrictedDivisorSum E f ℓ 2 := by
    rw [restrictedDivisorSum_def]
    exact Finset.single_le_sum (f := fun c ↦ c * f ℓ c) (fun _ _ ↦ Nat.zero_le _) h2d
  have h4le : 4 * f ℓ 4 ≤ restrictedDivisorSum E f ℓ 4 := by
    rw [restrictedDivisorSum_def]
    exact Finset.single_le_sum (f := fun c ↦ c * f ℓ c) (fun _ _ ↦ Nat.zero_le _) h4d
  have hf2 : 1 ≤ f ℓ 2 := hf.one_le hℓ (by decide)
  have hf4 : 1 ≤ f ℓ 4 := hf.one_le hℓ (by decide)
  exact ⟨by exact_mod_cast (by omega : 0 < restrictedDivisorSum E f ℓ 2),
    by exact_mod_cast (by omega : 0 < restrictedDivisorSum E f ℓ 4)⟩

private lemma kostant_two_max_identity (q : ℕ) (δ u2 u3 _u4 : ℝ) (hδ0 : 1 + δ ≠ 0) :
    (1 / (((q + 1).factorial : ℝ)) * u2 * u3 ^ (q + 1)) ^ 2 =
      ((2 / (1 + δ)) * ((3 * (q : ℝ) + 6) / (3 * (q : ℝ) + 3))) *
        (((1 + δ) / (2 * (q.factorial : ℝ))) * u2 ^ 2 * u3 ^ q *
          ((1 / ((q + 2).factorial : ℝ)) * u3 ^ (q + 2))) := by
  have hq1_fac : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ q
  have hq2_fac : ((q + 2).factorial : ℝ) = ((q : ℝ) + 2) * (((q : ℝ) + 1) * (q.factorial : ℝ)) := by
    have hnat : (q + 2).factorial = (q + 2) * ((q + 1) * q.factorial) := by
      rw [Nat.factorial_succ (q + 1), Nat.factorial_succ q]
    exact_mod_cast hnat
  have hpow : u3 ^ (q + 1) * u3 ^ (q + 1) = u3 ^ q * u3 ^ (q + 2) := by
    rw [← pow_add, ← pow_add, show (q + 1) + (q + 1) = q + (q + 2) by omega]
  have hqf0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℝ) + 2 ≠ 0 := by positivity
  have h3q : 3 * (q : ℝ) + 3 ≠ 0 := by positivity
  rw [mul_pow, mul_pow, pow_two (u3 ^ (q + 1)), hpow, hq1_fac, hq2_fac]
  field_simp; ring

/-- Threshold strict log-convexity (`restrictedDiscr` form) when $1, 2, 3, 4 \notin E$,
$n \equiv 2 \pmod 3$, $2\, g_{E, \ell}(4) > \delta\, g_{E, \ell}(2)^2$ eventually for some
$\delta > 1$, and $n > 2 (\delta + 2) / (\delta - 1)$. -/
theorem eventually_logConvex_of_one_two_three_four_notMem {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n ℓ₀ : ℕ} {δ : ℝ} (hδ : 1 < δ)
    (hdom : ∀ ℓ, ℓ₀ ≤ ℓ → δ * (restrictedDivisorSum E f ℓ 2 : ℝ) ^ 2 <
      2 * (restrictedDivisorSum E f ℓ 4 : ℝ))
    (hmod : n % 3 = 2) (hn_gt : 2 * (δ + 2) / (δ - 1) < (n : ℝ)) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  have hδ2 : (2 : ℝ) < 2 * (δ + 2) / (δ - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hn3 : 3 ≤ n := by
    have hnR : (2 : ℝ) < (n : ℝ) := hδ2.trans hn_gt
    by_contra hlt
    have hnR_le : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    linarith
  have hn5 : 5 ≤ n := by omega
  have hnR5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  set q := (n - 5) / 3
  let c : ℝ := (2 / (1 + δ)) * (((n : ℝ) + 1) / ((n : ℝ) - 2))
  have hc_lt : c < 1 := by
    have hnum : 2 * ((n : ℝ) + 1) < (1 + δ) * ((n : ℝ) - 2) := by
      have hmul := (div_lt_iff₀ (by linarith : 0 < δ - 1)).mp hn_gt
      linarith
    have hden_pos : 0 < (1 + δ) * ((n : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    dsimp only [c]
    rw [div_mul_div_comm, div_lt_one hden_pos]
    exact hnum
  obtain ⟨hm1, hm2, hm3⟩ := one_two_three_four_mono_triple h1 h2 h3 (n := n) (by omega)
  refine eventually_logConvex_of_kostantSum_ratio hf h1 (by omega) hm1 hm2 hm3 hc_lt ?_
  filter_upwards [eventually_ge_atTop (max ℓ₀ 1)] with ℓ hℓ
  have hℓ₀ : ℓ₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  obtain ⟨hprev, hcur, hnext⟩ :=
    maxSupportKostantSum_one_two_three_four_notMem_eval (f := f) h1 h2 h3 h4 hn5 hmod ℓ
  set u2 : ℝ := (restrictedDivisorSum E f ℓ 2 : ℝ) / 2
  set u3 : ℝ := (restrictedDivisorSum E f ℓ 3 : ℝ) / 3
  set u4 : ℝ := (restrictedDivisorSum E f ℓ 4 : ℝ) / 4
  have h2u4_gt : δ * u2 ^ 2 ≤ 2 * u4 := by
    have h_ineq := hdom ℓ hℓ₀; dsimp only [u2, u4]; linarith
  have hprev_ge :
      ((1 + δ) / (2 * (q.factorial : ℝ))) * u2 ^ 2 * u3 ^ q ≤
        maxSupportKostantSum E f ℓ (n - 1) := by
    rw [hprev]
    have hmid : (1 + δ) * u2 ^ 2 ≤ 2 * u4 + u2 ^ 2 := by linarith
    have hqf_nonneg : 0 ≤ 1 / (2 * (q.factorial : ℝ)) := by positivity
    calc ((1 + δ) / (2 * (q.factorial : ℝ))) * u2 ^ 2 * u3 ^ q
        = (1 / (2 * (q.factorial : ℝ))) * ((1 + δ) * u2 ^ 2) * u3 ^ q := by ring
      _ ≤ (1 / (2 * (q.factorial : ℝ))) * (2 * u4 + u2 ^ 2) * u3 ^ q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hqf_nonneg) (by positivity)
  have hn_cast : (n : ℝ) = 3 * (q : ℝ) + 5 := by
    exact_mod_cast (show n = 3 * q + 5 by omega)
  have hc_eq : c = (2 / (1 + δ)) * ((3 * (q : ℝ) + 6) / (3 * (q : ℝ) + 3)) := by
    dsimp only [c]; rw [hn_cast]
    have h1' : (3 * (q : ℝ) + 5) + 1 = 3 * (q : ℝ) + 6 := by ring
    have h2' : (3 * (q : ℝ) + 5) - 2 = 3 * (q : ℝ) + 3 := by ring
    rw [h1', h2']
  have hc_pos : 0 ≤ c := mul_nonneg (div_nonneg (by norm_num) (by linarith))
    (div_nonneg (by linarith) (by linarith))
  have hid := kostant_two_max_identity q δ u2 u3 u4 (by linarith)
  rw [← hc_eq] at hid
  rw [hcur, hid, hnext]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hprev_ge (by positivity)) hc_pos

/-- Threshold strict log-convexity (`IsStrictLogConvexAt` form) when $1, 2, 3, 4 \notin E$,
$n \equiv 2 \pmod 3$, $2\, g_{E, \ell}(4) > \delta\, g_{E, \ell}(2)^2$ eventually for some
$\delta > 1$, and $n > 2 (\delta + 2) / (\delta - 1)$. -/
theorem eventually_isStrictLogConvexAt_of_one_two_three_four_notMem {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n ℓ₀ : ℕ} {δ : ℝ} (hδ : 1 < δ)
    (hdom : ∀ ℓ, ℓ₀ ≤ ℓ → δ * (restrictedDivisorSum E f ℓ 2 : ℝ) ^ 2 <
      2 * (restrictedDivisorSum E f ℓ 4 : ℝ))
    (hmod : n % 3 = 2) (hn_gt : 2 * (δ + 2) / (δ - 1) < (n : ℝ)) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_logConvex_of_one_two_three_four_notMem hf h1 h2 h3 h4 hδ hdom hmod hn_gt).mono
    fun _ h ↦ restrictedDiscr_neg_iff.mp h

/-- Threshold strict log-concavity (`restrictedDiscr` form) when $1, 2, 3, 4 \notin E$, $n > 3$,
$n \equiv 2 \pmod 3$, and $2\, g_{E, \ell}(4) < \delta\, g_{E, \ell}(2)^2$ eventually for some
$\delta < 1$. -/
theorem eventually_logConcave_of_one_two_three_four_notMem {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n ℓ₀ : ℕ} {δ : ℝ} (hn : 3 < n) (hmod : n % 3 = 2) (hδ : δ < 1)
    (hdom : ∀ ℓ, ℓ₀ ≤ ℓ → 2 * (restrictedDivisorSum E f ℓ 4 : ℝ) <
      δ * (restrictedDivisorSum E f ℓ 2 : ℝ) ^ 2) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  have hn5 : 5 ≤ n := by omega
  have hδ_pos : 0 < δ := by
    obtain ⟨hg2_pos, _⟩ := restrictedDivisorSum_two_four_pos hf h2 h4 (le_max_right ℓ₀ 1)
    have hineq := hdom (max ℓ₀ 1) (le_max_left _ _)
    have hsq_pos : 0 < (restrictedDivisorSum E f (max ℓ₀ 1) 2 : ℝ) ^ 2 := sq_pos_of_pos hg2_pos
    nlinarith
  set q := (n - 5) / 3
  let c : ℝ := (2 / (1 + δ)) * (((n : ℝ) + 1) / ((n : ℝ) - 2))
  have hc_gt : 1 < c := by
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have h1' : 1 < 2 / (1 + δ) := (one_lt_div (by linarith)).mpr (by linarith)
    have h2' : 1 < ((n : ℝ) + 1) / ((n : ℝ) - 2) := (one_lt_div (by linarith)).mpr (by linarith)
    dsimp only [c]; nlinarith
  obtain ⟨hm1, hm2, hm3⟩ := one_two_three_four_mono_triple h1 h2 h3 (n := n) (by omega)
  refine eventually_logConcave_of_kostantSum_ratio hf h1 (by omega) hm1 hm2 hm3 hc_gt ?_
  filter_upwards [eventually_ge_atTop (max ℓ₀ 1)] with ℓ hℓ
  have hℓ₀ : ℓ₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  obtain ⟨hprev, hcur, hnext⟩ :=
    maxSupportKostantSum_one_two_three_four_notMem_eval (f := f) h1 h2 h3 h4 hn5 hmod ℓ
  set u2 : ℝ := (restrictedDivisorSum E f ℓ 2 : ℝ) / 2
  set u3 : ℝ := (restrictedDivisorSum E f ℓ 3 : ℝ) / 3
  set u4 : ℝ := (restrictedDivisorSum E f ℓ 4 : ℝ) / 4
  have h2u4_lt : 2 * u4 ≤ δ * u2 ^ 2 := by
    have h_ineq := hdom ℓ hℓ₀; dsimp only [u2, u4]; linarith
  have hprev_le :
      maxSupportKostantSum E f ℓ (n - 1) ≤
        ((1 + δ) / (2 * (q.factorial : ℝ))) * u2 ^ 2 * u3 ^ q := by
    rw [hprev]
    have hmid : 2 * u4 + u2 ^ 2 ≤ (1 + δ) * u2 ^ 2 := by linarith
    have hqf_nonneg : 0 ≤ 1 / (2 * (q.factorial : ℝ)) := by positivity
    calc (1 / (2 * (q.factorial : ℝ))) * (2 * u4 + u2 ^ 2) * u3 ^ q
        ≤ (1 / (2 * (q.factorial : ℝ))) * ((1 + δ) * u2 ^ 2) * u3 ^ q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hqf_nonneg) (by positivity)
      _ = ((1 + δ) / (2 * (q.factorial : ℝ))) * u2 ^ 2 * u3 ^ q := by ring
  have hn_cast : (n : ℝ) = 3 * (q : ℝ) + 5 := by
    exact_mod_cast (show n = 3 * q + 5 by omega)
  have hc_eq : c = (2 / (1 + δ)) * ((3 * (q : ℝ) + 6) / (3 * (q : ℝ) + 3)) := by
    dsimp only [c]; rw [hn_cast]
    have h1' : (3 * (q : ℝ) + 5) + 1 = 3 * (q : ℝ) + 6 := by ring
    have h2' : (3 * (q : ℝ) + 5) - 2 = 3 * (q : ℝ) + 3 := by ring
    rw [h1', h2']
  have hc_pos : 0 ≤ c := zero_le_one.trans hc_gt.le
  have hid := kostant_two_max_identity q δ u2 u3 u4 (by linarith)
  rw [← hc_eq] at hid
  rw [hcur, hid, hnext]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hprev_le (by positivity)) hc_pos

/-- Threshold strict log-concavity (`IsStrictLogConcaveAt` form) when $1, 2, 3, 4 \notin E$,
$n > 3$, $n \equiv 2 \pmod 3$, and $2\, g_{E, \ell}(4) < \delta\, g_{E, \ell}(2)^2$ eventually for
some $\delta < 1$. -/
theorem eventually_isStrictLogConcaveAt_of_one_two_three_four_notMem {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n ℓ₀ : ℕ} {δ : ℝ} (hn : 3 < n) (hmod : n % 3 = 2) (hδ : δ < 1)
    (hdom : ∀ ℓ, ℓ₀ ≤ ℓ → 2 * (restrictedDivisorSum E f ℓ 4 : ℝ) <
      δ * (restrictedDivisorSum E f ℓ 2 : ℝ) ^ 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_logConcave_of_one_two_three_four_notMem hf h1 h2 h3 h4 hn hmod hδ hdom).mono
    fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-! #### §5.3: `r ≥ 3`, `1, r, r + 1 ∉ E`, `2, ..., r - 1 ∈ E`, `1 ≤ n % r ≤ r - 2` -/

private lemma threshold_add_four_div_two {r : ℕ} :
    (r * (r - 1) * (3 * r - 1) + 4) / 2 = r * (r - 1) * (3 * r - 1) / 2 + 2 := by
  have hev := succ_notMem_threshold_even (r := r)
  omega

private lemma succ_notMem_mid_unique_parts {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n)
    (hlo : 1 ≤ n % r) (hhi : n % r ≤ r - 2) :
    let j := n % r
    let q := (n - j * (r + 1)) / r
    2 ≤ q ∧ n - j * (r + 1) = r * q ∧
      IsUniqueMaximizingPartition E n (List.replicate j (r + 1) ++ List.replicate q r) ∧
      IsUniqueMaximizingPartition E (n - 1)
        (List.replicate (j - 1) (r + 1) ++ List.replicate (q + 1) r) ∧
      IsUniqueMaximizingPartition E (n + 1)
        (List.replicate (j + 1) (r + 1) ++ List.replicate (q - 1) r) := by
  intro j q
  have hn_th : r * (r - 1) * (3 * r - 1) / 2 + 2 ≤ n := by
    rwa [threshold_add_four_div_two] at hn
  have hsq : r * r + 2 ≤ n :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 2).trans hn_th
  set t := n / r
  have hjr : j < r := Nat.mod_lt n (by omega)
  have hdiv : n = r * t + j := (Nat.div_add_mod n r).symm
  have htr : r ≤ t := by nlinarith
  have hj_le_t : j ≤ t := by omega
  have hjt_le : j * (r + 1) ≤ n := by nlinarith
  have hsub_c : n - j * (r + 1) = r * (t - j) := by
    calc n - j * (r + 1) = (r * t + j) - (j * r + j) := by rw [hdiv, mul_add, mul_one]
      _ = r * t - r * j := by rw [mul_comm j r]; omega
      _ = r * (t - j) := (Nat.mul_sub_left_distrib r t j).symm
  have hq_eq : q = t - j := by dsimp only [q]; rw [hsub_c, Nat.mul_div_right _ (by omega)]
  have hq2 : 2 ≤ q := by omega
  have hrq_nat : n - j * (r + 1) = r * q := by rw [hsub_c, hq_eq]
  have hn_eq : j * (r + 1) + q * r = n := by rw [← mul_comm r q, ← hrq_nat]; omega
  have hmodp : (n - 1) % r = j - 1 := by
    rw [hdiv, show r * t + j - 1 = r * t + (j - 1) by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmodn : (n + 1) % r = j + 1 := by
    rw [hdiv, show r * t + j + 1 = r * t + (j + 1) by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hnp_eq : (j - 1) * (r + 1) + (q + 1) * r = n - 1 := by
    have h1' : (j - 1) * (r + 1) + (r + 1) = j * (r + 1) := by
      calc (j - 1) * (r + 1) + (r + 1) = ((j - 1) + 1) * (r + 1) := by ring
        _ = j * (r + 1) := by rw [Nat.sub_add_cancel hlo]
    have h2' : (q + 1) * r = q * r + r := by ring
    omega
  have hnn_eq : (j + 1) * (r + 1) + (q - 1) * r = n + 1 := by
    have h1' : (j + 1) * (r + 1) = j * (r + 1) + (r + 1) := by ring
    have h2' : (q - 1) * r + r = q * r := by
      calc (q - 1) * r + r = ((q - 1) + 1) * r := by ring
        _ = q * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    omega
  have hsub_p : (n - 1 - (j - 1) * (r + 1)) / r = q + 1 := by
    have h1' : n - 1 - (j - 1) * (r + 1) = r * (q + 1) := by
      rw [← hnp_eq, mul_comm (q + 1) r]; omega
    rw [h1', Nat.mul_div_right _ (by omega)]
  have hsub_n : (n + 1 - (j + 1) * (r + 1)) / r = q - 1 := by
    have h1' : n + 1 - (j + 1) * (r + 1) = r * (q - 1) := by
      rw [← hnn_eq, mul_comm (q - 1) r]; omega
    rw [h1', Nat.mul_div_right _ (by omega)]
  have hpartS : ∀ {a b m : ℕ},
      a * (r + 1) + b * r = m →
        List.replicate a (r + 1) ++ List.replicate b r ∈ supportCompositions E m := by
    intro a b m hsum
    rw [mem_supportCompositions_iff]
    refine ⟨by simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; exact hsum,
      fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with h4' | h3'
    · rw [List.eq_of_mem_replicate h4']; exact ⟨by omega, hr1⟩
    · rw [List.eq_of_mem_replicate h3']; exact ⟨by omega, hr⟩
  refine ⟨hq2, hrq_nat, ?_, ?_, ?_⟩
  · refine ⟨hpartS hn_eq, ?_, fun K hK hKp ↦ ?_⟩
    · rw [maxSupportProduct_eq_of_succ_notMem h1 hr hr1 hr_ge hgap (by omega)]; simp [j, q]
    · rw [prod_eq_maxSupportProduct_iff_perm_of_succ_notMem h1 hr hr1 hr_ge hgap
        (by omega) hK] at hKp
      exact hKp
  · refine ⟨hpartS hnp_eq, ?_, fun K hK hKp ↦ ?_⟩
    · rw [maxSupportProduct_eq_of_succ_notMem h1 hr hr1 hr_ge hgap (by omega), hmodp, hsub_p]
      simp
    · rw [prod_eq_maxSupportProduct_iff_perm_of_succ_notMem h1 hr hr1 hr_ge hgap
        (by omega) hK, hmodp, hsub_p] at hKp
      exact hKp
  · refine ⟨hpartS hnn_eq, ?_, fun K hK hKp ↦ ?_⟩
    · rw [maxSupportProduct_eq_of_succ_notMem h1 hr hr1 hr_ge hgap (by omega), hmodn, hsub_n]
      simp
    · rw [prod_eq_maxSupportProduct_iff_perm_of_succ_notMem h1 hr hr1 hr_ge hgap
        (by omega) hK, hmodn, hsub_n] at hKp
      exact hKp

/-- Exact evaluation of
$A_E(n)^2 / (A_E(n - 1)\, A_E(n + 1)) = \frac{j + 1}{j}\, \frac{n - j (r + 1) + r}{n - j (r + 1)}$
when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$,
$n \ge (r (r - 1) (3 r - 1) + 4) / 2$, and $n \bmod r = j$ with $1 \le j \le r - 2$. -/
theorem maxSupportCoeff_ratio_of_succ_notMem_mid {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n)
    (hlo : 1 ≤ n % r) (hhi : n % r ≤ r - 2) :
    let j := n % r
    maxSupportCoeff E n ^ 2 / (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) =
      ((j : ℝ) + 1) / (j : ℝ) *
        (((n - j * (r + 1) + r : ℕ) : ℝ) / ((n - j * (r + 1) : ℕ) : ℝ)) := by
  intro j
  set q := (n - j * (r + 1)) / r
  obtain ⟨hq2, hrq_nat, hLx, hLy, hLz⟩ :=
    succ_notMem_mid_unique_parts h1 hr hr1 hr_ge hgap hn hlo hhi
  rw [maxSupportCoeff_replicate_append_replicate (by omega : r + 1 ≠ r) hLx,
    maxSupportCoeff_replicate_append_replicate (by omega : r + 1 ≠ r) hLy,
    maxSupportCoeff_replicate_append_replicate (by omega : r + 1 ≠ r) hLz]
  have hj_sub : (j - 1) + 1 = j := Nat.sub_add_cancel hlo
  have hq_sub : (q - 1) + 1 = q := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hq2)
  have hj_fac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    exact_mod_cast (show j.factorial = j * (j - 1).factorial by
      conv_lhs => rw [← hj_sub, Nat.factorial_succ, hj_sub])
  have hj1_fac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hq_fac : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
    exact_mod_cast (show q.factorial = q * (q - 1).factorial by
      conv_lhs => rw [← hq_sub, Nat.factorial_succ, hq_sub])
  have hq1_fac : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ q
  have hrq_eq : ((n - j * (r + 1) : ℕ) : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hrq_nat
  have hrq1_eq : ((n - j * (r + 1) + r : ℕ) : ℝ) = (r : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast (show n - j * (r + 1) + r = r * (q + 1) by rw [hrq_nat]; ring)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact Nat.ne_of_gt hlo)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact Nat.ne_of_gt (by omega))
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hjf0 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hqf0 : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hrq_eq, hrq1_eq, hj1_fac, hj_fac, hq1_fac, hq_fac]
  field_simp; ring

/-- Subleading strict log-concavity (`restrictedDiscr` form) for $r \ge 3$, $1, r, r + 1 \notin E$,
$2, \ldots, r - 1 \in E$, $n \ge (r (r - 1) (3 r - 1) + 4) / 2$, and $1 \le n \bmod r \le r - 2$. -/
theorem thm_one_r_succ_mid {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n)
    (hlo : 1 ≤ n % r) (hhi : n % r ≤ r - 2) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  have hn_th : r * (r - 1) * (3 * r - 1) / 2 + 2 ≤ n := by
    rwa [threshold_add_four_div_two] at hn
  set j := n % r
  set q := (n - j * (r + 1)) / r
  obtain ⟨hq2, hrq_nat, hLx, hLy, hLz⟩ :=
    succ_notMem_mid_unique_parts h1 hr hr1 hr_ge hgap hn hlo hhi
  have heq : ∀ ℓ,
      (((List.replicate j (r + 1) ++ List.replicate q r).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2 =
        ((List.replicate (j - 1) (r + 1) ++ List.replicate (q + 1) r).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          ((List.replicate (j + 1) (r + 1) ++ List.replicate (q - 1) r).map
            fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
    intro ℓ
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    have hj_exp : j * 2 = (j - 1) + (j + 1) := by
      have h1' := Nat.sub_add_cancel hlo; omega
    have hq_exp : q * 2 = (q + 1) + (q - 1) := by
      have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq2
      have h2' := Nat.sub_add_cancel hq1; omega
    rw [mul_pow, ← pow_mul, ← pow_mul, hj_exp, hq_exp, pow_add, pow_add]; ring
  have hequiv :
      (fun ℓ ↦ (((List.replicate j (r + 1) ++ List.replicate q r).map
        fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2) ~[atTop]
      (fun ℓ ↦
        ((List.replicate (j - 1) (r + 1) ++ List.replicate (q + 1) r).map
          fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          ((List.replicate (j + 1) (r + 1) ++ List.replicate (q - 1) r).map
            fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) := by
    simpa only [heq] using (Asymptotics.IsEquivalent.refl (l := atTop))
  have hA : 1 < maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) := by
    rw [maxSupportCoeff_ratio_of_succ_notMem_mid h1 hr hr1 hr_ge hgap hn hlo hhi]
    have h1j : 1 < ((j : ℝ) + 1) / (j : ℝ) :=
      (one_lt_div (Nat.cast_pos.mpr hlo)).mpr (by linarith)
    have hden_pos : (0 : ℝ) < ((n - j * (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - j * (r + 1) by
        rw [hrq_nat]; exact Nat.mul_pos (by omega) (by omega))
    have hnum_gt : ((n - j * (r + 1) : ℕ) : ℝ) < ((n - j * (r + 1) + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - j * (r + 1) < n - j * (r + 1) + r)
    have h2q : 1 < ((n - j * (r + 1) + r : ℕ) : ℝ) / ((n - j * (r + 1) : ℕ) : ℝ) :=
      (one_lt_div hden_pos).mpr hnum_gt
    nlinarith
  set n₀ := r * (r - 1) * (3 * r - 1) / 2 + 1
  have hn₀1 : 1 ≤ n₀ := by omega
  have hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m :=
    fun _ hm ↦ maxSupportProduct_pred_lt_of_succ_notMem h1 hr hr1 hr_ge hgap hm
  exact thm_involved_logConcave hf h1 hn₀1 hmono (by omega) hLx hLy hLz hequiv hA

/-- Subleading strict log-concavity (`IsStrictLogConcaveAt` form) for $r \ge 3$,
$1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$, $n \ge (r (r - 1) (3 r - 1) + 4) / 2$, and
$1 \le n \bmod r \le r - 2$. -/
theorem thm_one_r_succ_mid_isStrictLogConcaveAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n)
    (hlo : 1 ≤ n % r) (hhi : n % r ≤ r - 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (thm_one_r_succ_mid hf h1 hr hr1 hr_ge hgap hn hlo hhi).mono
    fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-! ### 2. Section 2: Main classification theorems -/

/-! #### §2.1: The case `1, 2, 3 ∈ S` (`1, 2, 3 ∉ E`) -/

/-- Main classification when $1, 2, 3 \notin E$, $n \ge 3$, and $n \not\equiv 2 \pmod 3$
(`restrictedDiscr` form): $\Delta_{E, \ell}(n) > 0$ for $n \equiv 0 \pmod 3$ and
$\Delta_{E, \ell}(n) < 0$ for $n \equiv 1 \pmod 3$, for all sufficiently large $\ell$. -/
theorem thm_one_two_three {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 ≠ 2) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0) := by
  refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
  · refine thm_basic_logConcave hf h1 (by omega) ?_
    rw [quotientQ_of_one_two_three_mod_zero h1 h2 h3 hn h0]; norm_num
  · refine thm_basic_logConvex hf h1 (by omega) ?_
    rw [quotientQ_of_one_two_three_mod_one h1 h2 h3 hn (by omega)]; norm_num

/-- Main classification when $1, 2, 3 \notin E$, $n \ge 3$, and $n \not\equiv 2 \pmod 3$
(`IsStrictLogConcaveAt` / `IsStrictLogConvexAt` form). -/
theorem thm_one_two_three_strict {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 ≠ 2) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  obtain ⟨hc, hv⟩ := thm_one_two_three hf h1 h2 h3 hn hmod
  exact ⟨fun h0 ↦ (hc h0).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h,
    fun hne ↦ (hv hne).mono fun _ h ↦ restrictedDiscr_neg_iff.mp h⟩

/-- Main classification when $1, 2, 3 \notin E$, $4 \in E$, $n \ge 3$, and $n \equiv 2 \pmod 3$
(`restrictedDiscr` form): $\Delta_{E, \ell}(n) > 0$ for all sufficiently large $\ell$. -/
theorem thm_one_two_three_four_mem {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n :=
  thm_one_two_three_four_mem_subleading hf h1 h2 h3 h4 hn hmod

/-- Main classification when $1, 2, 3 \notin E$, $4 \in E$, $n \ge 3$, and $n \equiv 2 \pmod 3$
(`IsStrictLogConcaveAt` form). -/
theorem thm_one_two_three_four_mem_isStrictLogConcaveAt {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  thm_one_two_three_four_mem_subleading_isStrictLogConcaveAt hf h1 h2 h3 h4 hn hmod

/-! #### §2.2: The case `1, 2 ∈ S` and `3 ∈ E` -/

/-- Main classification when $1, 2 \notin E$, $3 \in E$, and $n \ge 5$ (`restrictedDiscr` form):
$\Delta_{E, \ell}(n) > 0$ for even $n$ and $\Delta_{E, \ell}(n) < 0$ for odd $n$, for all
sufficiently large $\ell$. -/
theorem thm_one_two_three_mem {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 5 ≤ n) :
    (n % 2 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n) ∧
      (n % 2 = 1 → ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0) := by
  by_cases h5 : 5 ∈ E
  · refine ⟨fun h0 ↦ ?_, fun h1' ↦ ?_⟩
    · refine thm_basic_logConcave hf h1 (by omega) ?_
      rw [quotientQ_of_three_five_mem_even h1 h2 h3 h5 (by omega) h0]; norm_num
    · refine thm_basic_logConvex hf h1 (by omega) ?_
      rw [quotientQ_of_three_five_mem_odd h1 h2 h3 h5 h1']; norm_num
  · refine ⟨fun h0 ↦ ?_, fun h1' ↦ ?_⟩
    · refine thm_basic_logConcave hf h1 (by omega) ?_
      rw [quotientQ_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hn h0]; norm_num
    · refine thm_basic_logConvex hf h1 (by omega) ?_
      rw [quotientQ_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 hn h1']; norm_num

/-- Main classification when $1, 2 \notin E$, $3 \in E$, and $n \ge 5$
(`IsStrictLogConcaveAt` / `IsStrictLogConvexAt` form). -/
theorem thm_one_two_three_mem_strict {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 5 ≤ n) :
    (n % 2 = 0 → ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∧
      (n % 2 = 1 → ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  obtain ⟨hc, hv⟩ := thm_one_two_three_mem hf h1 h2 h3 hn
  exact ⟨fun h0 ↦ (hc h0).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h,
    fun h1' ↦ (hv h1').mono fun _ h ↦ restrictedDiscr_neg_iff.mp h⟩

/-! #### §2.3: The case `1, 3 ∈ S` and `2, 4 ∈ E` -/

/-- Main classification when $1, 3 \notin E$, $2, 4 \in E$, $n \ge 4$, and $n \not\equiv 1 \pmod 3$
(`restrictedDiscr` form): $\Delta_{E, \ell}(n) > 0$ for $n \equiv 0 \pmod 3$ and
$\Delta_{E, \ell}(n) < 0$ for $n \equiv 2 \pmod 3$, for all sufficiently large $\ell$. -/
theorem thm_one_three {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 ≠ 1) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0) := by
  by_cases h5 : 5 ∈ E
  · refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
    · refine thm_basic_logConcave hf h1 (by omega) ?_
      rw [quotientQ_of_mem_two_four_five_mod_zero h1 h3 h2 h4 h5 (by omega) h0]; norm_num
    · refine thm_basic_logConvex hf h1 (by omega) ?_
      rw [quotientQ_of_mem_two_four_five_mod_two h1 h3 h2 h4 h5 (by omega)]; norm_num
  · refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
    · refine thm_basic_logConcave hf h1 (by omega) ?_
      rw [quotientQ_of_one_three_five_mod_zero h1 h3 h5 h2 h4 hn h0]; norm_num
    · refine thm_basic_logConvex hf h1 (by omega) ?_
      rw [quotientQ_of_one_three_five_mod_two h1 h3 h5 h2 h4 hn (by omega)]; norm_num

/-- Main classification when $1, 3 \notin E$, $2, 4 \in E$, $n \ge 4$, and $n \not\equiv 1 \pmod 3$
(`IsStrictLogConcaveAt` / `IsStrictLogConvexAt` form). -/
theorem thm_one_three_strict {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 ≠ 1) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  obtain ⟨hc, hv⟩ := thm_one_three hf h1 h3 h2 h4 hn hmod
  exact ⟨fun h0 ↦ (hc h0).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h,
    fun hne ↦ (hv hne).mono fun _ h ↦ restrictedDiscr_neg_iff.mp h⟩

/-- Main classification when $1, 3, 5 \notin E$, $2, 4 \in E$, $n \ge 4$, and $n \equiv 1 \pmod 3$
(`restrictedDiscr` form): $\Delta_{E, \ell}(n) < 0$ for all sufficiently large $\ell$. -/
theorem thm_one_three_five {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  refine thm_basic_logConvex hf h1 (by omega) ?_
  rw [quotientQ_of_one_three_five_mod_one h1 h3 h5 h2 h4 hn hmod]; norm_num

/-- Main classification when $1, 3, 5 \notin E$, $2, 4 \in E$, $n \ge 4$, and $n \equiv 1 \pmod 3$
(`IsStrictLogConvexAt` form). -/
theorem thm_one_three_five_isStrictLogConvexAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (thm_one_three_five hf h1 h3 h5 h2 h4 hn hmod).mono fun _ h ↦ restrictedDiscr_neg_iff.mp h

/-! #### §2.4: The case `r ≥ 3`, `1, r, r + 1 ∈ S`, `2, ..., r - 1 ∈ E` -/

/-- Main classification when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$, and
$n \ge (r (r - 1) (3 r - 1) + 4) / 2$ (`restrictedDiscr` form): $\Delta_{E, \ell}(n) > 0$ for
$n \not\equiv r - 1 \pmod r$ and $\Delta_{E, \ell}(n) < 0$ for $n \equiv r - 1 \pmod r$, for all
sufficiently large $\ell$. -/
theorem thm_one_r_succ {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n) :
    (n % r ≠ r - 1 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n) ∧
      (n % r = r - 1 → ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0) := by
  have hn_th : r * (r - 1) * (3 * r - 1) / 2 + 1 ≤ n := by
    rw [threshold_add_four_div_two] at hn; omega
  have hsq : r * r + 2 ≤ n :=
    (Nat.add_le_add_right (succ_notMem_threshold_ge_sq hr_ge) 2).trans
      (by rwa [threshold_add_four_div_two] at hn)
  refine ⟨fun hne ↦ ?_, fun hr1' ↦ ?_⟩
  · by_cases h0 : n % r = 0
    · refine thm_basic_logConcave hf h1 (by omega) ?_
      rw [quotientQ_of_succ_notMem_mod_zero h1 hr hr1 hr_ge hgap hn_th h0]
      exact (one_lt_div (by positivity)).mpr (real_succ_pow_lt_pow_succ hr_ge)
    · have hlt : n % r < r := Nat.mod_lt n (by omega)
      exact thm_one_r_succ_mid hf h1 hr hr1 hr_ge hgap hn (by omega) (by omega)
  · refine thm_basic_logConvex hf h1 (by omega) ?_
    rw [quotientQ_of_succ_notMem_mod_sub_one h1 hr hr1 hr_ge hgap hn_th hr1']
    exact (div_lt_one (by positivity)).mpr (real_succ_pow_lt_pow_succ hr_ge)

/-- Main classification when $r \ge 3$, $1, r, r + 1 \notin E$, $2, \ldots, r - 1 \in E$, and
$n \ge (r (r - 1) (3 r - 1) + 4) / 2$ (`IsStrictLogConcaveAt` / `IsStrictLogConvexAt` form). -/
theorem thm_one_r_succ_strict {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : (r * (r - 1) * (3 * r - 1) + 4) / 2 ≤ n) :
    (n % r ≠ r - 1 →
        ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∧
      (n % r = r - 1 →
        ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  obtain ⟨hc, hv⟩ := thm_one_r_succ hf h1 hr hr1 hr_ge hgap hn
  exact ⟨fun hne ↦ (hc hne).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h,
    fun hr1' ↦ (hv hr1').mono fun _ h ↦ restrictedDiscr_neg_iff.mp h⟩

/-! ### 3. Section 1: Generalized $k$-regular partitions and contrast applications -/

private lemma two_mem_primePowerExceptions_two : 2 ∈ primePowerExceptions 2 :=
  ⟨1, le_rfl, by decide⟩

private lemma four_mem_primePowerExceptions_two : 4 ∈ primePowerExceptions 2 :=
  ⟨2, by decide, by decide⟩

private lemma notMem_primePowerExceptions_two_of_odd {m : ℕ} (hm : m % 2 = 1) :
    m ∉ primePowerExceptions 2 := by
  rintro ⟨j, hj, rfl⟩
  have hev : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  omega

private lemma three_mem_primePowerExceptions_three : 3 ∈ primePowerExceptions 3 :=
  ⟨1, le_rfl, by decide⟩

private lemma lt_notMem_primePowerExceptions {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    m ∉ primePowerExceptions k := by
  rintro ⟨j, hj, rfl⟩
  have hge : k ≤ k ^ j := le_self_pow₀ (by omega) (by omega)
  omega

/-- Generalized $2$-regular partitions ($E_2 = \{2^m : m \ge 1\}$) for any normalized weight family
and $n \ge 4$: strictly log-concave for $3 \mid n$ and strictly log-convex for $3 \nmid n$, for all
sufficiently large $\ell$. -/
theorem primePowerExceptions_two_classification {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 4 ≤ n) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 2) f ℓ n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 2) f ℓ n < 0) := by
  have h1 : 1 ∉ primePowerExceptions 2 := notMem_primePowerExceptions_two_of_odd (by decide)
  have h3 : 3 ∉ primePowerExceptions 2 := notMem_primePowerExceptions_two_of_odd (by decide)
  have h5 : 5 ∉ primePowerExceptions 2 := notMem_primePowerExceptions_two_of_odd (by decide)
  have h2 : 2 ∈ primePowerExceptions 2 := two_mem_primePowerExceptions_two
  have h4 : 4 ∈ primePowerExceptions 2 := four_mem_primePowerExceptions_two
  refine ⟨fun h0 ↦ (thm_one_three hf h1 h3 h2 h4 hn (by omega)).1 h0, fun hne ↦ ?_⟩
  have hmod3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod3 with h1' | h2'
  · exact thm_one_three_five hf h1 h3 h5 h2 h4 hn h1'
  · exact (thm_one_three hf h1 h3 h2 h4 hn (by omega)).2 (by omega)

/-- Generalized $2$-regular partitions specialized to `powerWeightFamily` ($f_\ell(n) =
n^{\ell - 1}$): for $n \ge 4$, strictly log-concave when $3 \mid n$ and strictly log-convex
otherwise for all sufficiently large $\ell$. -/
theorem primePowerExceptions_two_powerWeightFamily {n : ℕ} (hn : 4 ≤ n) :
    (n % 3 = 0 →
        ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 2) powerWeightFamily ℓ n) ∧
      (n % 3 ≠ 0 →
        ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 2) powerWeightFamily ℓ n < 0) :=
  primePowerExceptions_two_classification isNormalizedWeightFamily_powerWeightFamily hn

/-- When $1, 2, 3 \notin E$ and $4 \in E$, $p_{E, \ell}(n)$ for any $n \ge 3$ is eventually strictly
log-concave if $n \not\equiv 1 \pmod 3$ and eventually strictly log-convex if $n \equiv 1 \pmod 3$.
-/
theorem four_mem_classification {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E) {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 ≠ 1 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n) ∧
      (n % 3 = 1 → ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0) := by
  refine ⟨fun hne ↦ ?_, fun h1' ↦ (thm_one_two_three hf h1 h2 h3 hn (by omega)).2 (by omega)⟩
  have hmod3 : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hmod3 with h0 | h2'
  · exact (thm_one_two_three hf h1 h2 h3 hn (by omega)).1 h0
  · exact thm_one_two_three_four_mem hf h1 h2 h3 h4 hn h2'

/-- Generalized $3$-regular partitions ($E_3 = \{3^m : m \ge 1\}$) for any normalized weight family
and $n \ge 5$: strictly log-concave for even $n$ and strictly log-convex for odd $n$, for all
sufficiently large $\ell$. -/
theorem primePowerExceptions_three_classification {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 5 ≤ n) :
    (n % 2 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 3) f ℓ n) ∧
      (n % 2 = 1 → ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 3) f ℓ n < 0) :=
  thm_one_two_three_mem hf
    (lt_notMem_primePowerExceptions le_rfl (by decide))
    (lt_notMem_primePowerExceptions (by decide) (by decide))
    three_mem_primePowerExceptions_three hn

/-- Generalized $3$-regular partitions specialized to `powerWeightFamily` ($f_\ell(n) =
n^{\ell - 1}$): for $n \ge 5$, strictly log-concave for even $n$ and strictly log-convex for odd
$n$ for all sufficiently large $\ell$. -/
theorem primePowerExceptions_three_powerWeightFamily {n : ℕ} (hn : 5 ≤ n) :
    (n % 2 = 0 →
        ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 3) powerWeightFamily ℓ n) ∧
      (n % 2 = 1 →
        ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 3) powerWeightFamily ℓ n < 0) :=
  primePowerExceptions_three_classification isNormalizedWeightFamily_powerWeightFamily hn

/-- Generalized $4$-regular partitions ($E_4 = \{4^m : m \ge 1\}$): since $1, 2, 3 \notin E_4$ and
$4 \in E_4$, for every $n \ge 3$ $p_{E_4, \ell}(n)$ is eventually strictly log-concave for
$n \not\equiv 1 \pmod 3$ and eventually strictly log-convex for $n \equiv 1 \pmod 3$. -/
theorem primePowerExceptions_four_classification {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 ≠ 1 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions 4) f ℓ n) ∧
      (n % 3 = 1 → ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions 4) f ℓ n < 0) :=
  four_mem_classification hf
    (lt_notMem_primePowerExceptions le_rfl (by decide))
    (lt_notMem_primePowerExceptions (by decide) (by decide))
    (lt_notMem_primePowerExceptions (by decide) (by decide))
    ⟨1, le_rfl, by decide⟩ hn

/-- Generalized $k$-regular partitions for $k \ge 5$ ($E_k = \{k^m : m \ge 1\}$), for any
normalized weight family, $n \ge 3$, and $n \not\equiv 2 \pmod 3$: strictly log-concave for
$n \equiv 0 \pmod 3$ and strictly log-convex for $n \equiv 1 \pmod 3$, for all sufficiently large
$\ell$. -/
theorem primePowerExceptions_ge_five_classification {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (hmod : n % 3 ≠ 2) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions k) f ℓ n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions k) f ℓ n < 0) :=
  thm_one_two_three hf
    (lt_notMem_primePowerExceptions le_rfl (by omega))
    (lt_notMem_primePowerExceptions (by decide) (by omega))
    (lt_notMem_primePowerExceptions (by decide) (by omega))
    hn hmod

/-- Generalized $k$-regular partitions for $k \ge 5$ specialized to `powerWeightFamily`
($f_\ell(n) = n^{\ell - 1}$). -/
theorem primePowerExceptions_ge_five_powerWeightFamily {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (hmod : n % 3 ≠ 2) :
    (n % 3 = 0 →
        ∀ᶠ ℓ in atTop, 0 < restrictedDiscr (primePowerExceptions k) powerWeightFamily ℓ n) ∧
      (n % 3 ≠ 0 →
        ∀ᶠ ℓ in atTop, restrictedDiscr (primePowerExceptions k) powerWeightFamily ℓ n < 0) :=
  primePowerExceptions_ge_five_classification isNormalizedWeightFamily_powerWeightFamily hk hn hmod

/-- Unrestricted specialization ($E = \emptyset$) for $n \ge 3$ and $n \not\equiv 2 \pmod 3$:
$p_{\emptyset, \ell}(n)$ is eventually strictly log-concave for $n \equiv 0 \pmod 3$ and eventually
strictly log-convex for $n \equiv 1 \pmod 3$. -/
theorem empty_exceptions_classification_ne_two {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 ≠ 2) :
    (n % 3 = 0 → ∀ᶠ ℓ in atTop, 0 < restrictedDiscr ∅ f ℓ n) ∧
      (n % 3 ≠ 0 → ∀ᶠ ℓ in atTop, restrictedDiscr ∅ f ℓ n < 0) :=
  thm_one_two_three hf (by simp) (by simp) (by simp) hn hmod

/-- Abstract application ($r = 3$ specialization): when $1, 3, 4 \notin E$, $2 \in E$, $n \ge 26$,
and $n \equiv 2 \pmod 3$, $\Delta_{E, \ell}(n) < 0$ for all sufficiently large $\ell$,
independently of any parts $k > 4$ in $S$. -/
theorem abstract_three_four_notMem_two_mem {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∈ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n : ℕ} (hn : 26 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 :=
  (thm_one_r_succ hf h1 h3 h4 (by decide) (fun x hx2 hx3 ↦ by
    obtain rfl : x = 2 := by omega
    exact h2) ((by decide : (3 * (3 - 1) * (3 * 3 - 1) + 4) / 2 = 26) ▸ hn)).2 hmod

/-- Strict log-convexity variant of `abstract_three_four_notMem_two_mem`. -/
theorem abstract_three_four_notMem_two_mem_strict {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h1 : 1 ∉ E) (h2 : 2 ∈ E) (h3 : 3 ∉ E) (h4 : 4 ∉ E)
    {n : ℕ} (hn : 26 ≤ n) (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (abstract_three_four_notMem_two_mem hf h1 h2 h3 h4 hn hmod).mono fun _ h ↦
    restrictedDiscr_neg_iff.mp h

end Papers.arxiv_2509_11246
