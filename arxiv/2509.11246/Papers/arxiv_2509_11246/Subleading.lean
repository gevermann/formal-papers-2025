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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2509_11246.Basic

import Mathlib.Data.Finset.Powerset

/-!
# Subleading Kostant Bounds, Unique-Maximizer Asymptotics, and $Q_E(n) = 1$ Criteria

General subleading asymptotic theory for restricted weighted partition numbers $p_{E, \ell}(n)$
when the leading-product quotient satisfies $Q_E(n) = 1$, under standard Lean axioms.

Under the subleading monotonicity assumption $M_E(m - 1) < M_E(m)$, separating the maximal-product
Kostant sum `maxSupportKostantSum` from the remaining compositions yields a two-sided sandwich
controlled by the second-largest support product $\tilde{M}_E(n)$ (`secondMaxSupportProduct`).
Since $\tilde{M}_E(n) < M_E(n)$, this implies the exact asymptotic equivalence
$p_{E, \ell}(n) \sim \mathrm{maxSupportKostantSum}(E, f, \ell, n)$, which yields both the
unique-maximizer asymptotic log-behavior theorem and general comparison criteria for non-unique
maximizing partitions.

## Main declarations

- `Papers.arxiv_2509_11246.secondMaxSupportProduct`,
  `Papers.arxiv_2509_11246.secondMaxSupportProduct_lt_maxSupportProduct`,
  `Papers.arxiv_2509_11246.maxSupportProduct_pred_le_secondMaxSupportProduct`: the second-largest
  support product $\tilde{M}_E(n)$ and its fundamental bounds.
- `Papers.arxiv_2509_11246.maxSupportKostantSum`,
  `Papers.arxiv_2509_11246.maxSupportKostantSum_le_restrictedPartitionCount`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_le_maxSupportKostantSum_add`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_isEquivalent_maxSupportKostantSum`: leading
  Kostant sum, general subleading sandwich bounds, and exact asymptotic equivalence.
- `Papers.arxiv_2509_11246.maxSupportCoeff`, `Papers.arxiv_2509_11246.permPartitionCoeff`,
  `Papers.arxiv_2509_11246.IsUniqueMaximizingPartition`,
  `Papers.arxiv_2509_11246.IsTwoMaximizingPartitions`,
  `Papers.arxiv_2509_11246.maxSupportCoeff_replicate`,
  `Papers.arxiv_2509_11246.maxSupportCoeff_replicate_append_replicate`: factorial-weighted
  coefficients $A_E(n)$, unique and two-family maximizing partitions, and combinatorial formulas.
- `Papers.arxiv_2509_11246.quotientQ_eq_one_of_isEquivalent`,
  `Papers.arxiv_2509_11246.thm_involved_tendsto_ratio`,
  `Papers.arxiv_2509_11246.thm_involved_logConcave`,
  `Papers.arxiv_2509_11246.thm_involved_logConvex`: automatic deduction of $Q_E(n) = 1$ from
  the divisor-product equivalence, exact limit ratio, and asymptotic strict log-concavity /
  log-convexity criterion.
- `Papers.arxiv_2509_11246.eventually_logConcave_of_kostantSum_ratio`,
  `Papers.arxiv_2509_11246.eventually_logConvex_of_kostantSum_ratio`: general comparison criteria
  for non-unique maximizing partitions ($A_E^\star$ method).

## Source correspondence

Source file: `GHN14092025.tex`, Section 5 (lines 1083--1377):
- Subleading product $\tilde{M}_E(n)$ (lines 1144--1156): `secondMaxSupportProduct`,
  `prod_le_secondMaxSupportProduct_of_ne`, `secondMaxSupportProduct_lt_maxSupportProduct`,
  `maxSupportProduct_pred_le_secondMaxSupportProduct`, `one_le_secondMaxSupportProduct`.
- General Kostant sandwich bounds (lines 1108--1190): `maxSupportKostantSum`,
  `maxSupportKostantSum_le_restrictedPartitionCount`,
  `restrictedPartitionCount_le_maxSupportKostantSum_add`,
  `tendsto_restrictedPartitionCount_div_maxSupportKostantSum`,
  `restrictedPartitionCount_isEquivalent_maxSupportKostantSum`.
- Equation (5.2) (`\label{def: A_E(n)}`, lines 1193--1200): `maxSupportCoeff`,
  `permPartitionCoeff`, `IsUniqueMaximizingPartition`, `maxSupportCoeff_eq_card_div_factorial`,
  `maxSupportKostantSum_of_unique`, `maxSupportCoeff_mul_prod_le_restrictedPartitionCount`,
  `restrictedPartitionCount_le_maxSupportCoeff_mul_prod_add`, `maxSupportCoeff_replicate`,
  `maxSupportCoeff_replicate_append_replicate`.
- Theorem 5.1 (`\label{thm: involved}`, lines 1203--1294): `quotientQ_eq_one_of_isEquivalent`,
  `tendsto_restrictedPartitionCount_ratio_of_unique`, `thm_involved_tendsto_ratio`,
  `thm_involved_inv_tendsto_ratio`, `thm_involved_logConcave`, `thm_involved_isStrictLogConcaveAt`,
  `thm_involved_logConvex`, `thm_involved_isStrictLogConvexAt`.
- Non-unique maximizer / $A_E^\star$ framework (lines 1319--1360): `IsTwoMaximizingPartitions`,
  `maxSupportKostantSum_of_two`, `eventually_logConcave_of_kostantSum_ratio`,
  `eventually_isStrictLogConcaveAt_of_kostantSum_ratio`,
  `eventually_logConvex_of_kostantSum_ratio`,
  `eventually_isStrictLogConvexAt_of_kostantSum_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Second-largest support product -/

/-- The second-largest product $\tilde{M}_E(n)$ over $S$-compositions of $n$ whose product is
strictly different from $M_E(n)$ (equal to $0$ if every $S$-composition of $n$ achieves
$M_E(n)$). -/
noncomputable def secondMaxSupportProduct (E : Set ℕ) (n : ℕ) : ℕ :=
  by
    classical
    exact ((supportCompositions E n).filter (fun K ↦ K.prod ≠ maxSupportProduct E n)).sup
      List.prod

/-- Definitional unfolding of `secondMaxSupportProduct`. -/
theorem secondMaxSupportProduct_def (E : Set ℕ) (n : ℕ) :
    secondMaxSupportProduct E n =
      by
        classical
        exact ((supportCompositions E n).filter (fun K ↦ K.prod ≠ maxSupportProduct E n)).sup
          List.prod :=
  rfl

/-- At $n = 0$, every $S$-composition is empty and achieves $M_E(0) = 1$, so
$\tilde{M}_E(0) = 0$. -/
@[simp, grind =]
theorem secondMaxSupportProduct_zero (E : Set ℕ) : secondMaxSupportProduct E 0 = 0 := by
  classical
  rw [secondMaxSupportProduct_def]
  simp

/-- At $n = 1$ with $1 \notin E$, $[1]$ is the sole $S$-composition of $1$, so
$\tilde{M}_E(1) = 0$. -/
@[simp]
theorem secondMaxSupportProduct_one {E : Set ℕ} (h1 : 1 ∉ E) :
    secondMaxSupportProduct E 1 = 0 := by
  classical
  rw [secondMaxSupportProduct_def]
  have hemp :
      (supportCompositions E 1).filter (fun K ↦ K.prod ≠ maxSupportProduct E 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro K hK
    have hpos : K ∈ Combinatorics.posCompositions 1 := by
      rcases mem_supportCompositions_iff.mp hK with ⟨hsum, hS⟩
      exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
    rw [Combinatorics.posCompositions_one, Finset.mem_singleton] at hpos
    subst hpos
    simp [maxSupportProduct_one h1]
  rw [hemp, Finset.sup_empty, bot_eq_zero]

/-- Any $S$-composition $K$ of $n$ with $\prod K \ne M_E(n)$ satisfies
$\prod K \le \tilde{M}_E(n)$. -/
theorem prod_le_secondMaxSupportProduct_of_ne {E : Set ℕ} {n : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) (hne : K.prod ≠ maxSupportProduct E n) :
    K.prod ≤ secondMaxSupportProduct E n := by
  classical
  rw [secondMaxSupportProduct_def]
  exact Finset.le_sup (f := List.prod) (Finset.mem_filter.mpr ⟨hK, hne⟩)

/-- Always $\tilde{M}_E(n) \le M_E(n)$. -/
theorem secondMaxSupportProduct_le_maxSupportProduct (E : Set ℕ) (n : ℕ) :
    secondMaxSupportProduct E n ≤ maxSupportProduct E n := by
  classical
  rw [secondMaxSupportProduct_def]
  exact Finset.sup_le fun K hK ↦ prod_le_maxSupportProduct (Finset.mem_filter.mp hK).1

/-- When $1 \notin E$, $\tilde{M}_E(n) < M_E(n)$ for every $n \in \mathbb{N}$. -/
theorem secondMaxSupportProduct_lt_maxSupportProduct {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    secondMaxSupportProduct E n < maxSupportProduct E n := by
  classical
  have hpos : 0 < maxSupportProduct E n := maxSupportProduct_pos h1 n
  have hle : secondMaxSupportProduct E n ≤ maxSupportProduct E n - 1 := by
    rw [secondMaxSupportProduct_def]
    refine Finset.sup_le fun K hK ↦ ?_
    obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
    have hKle : K.prod ≤ maxSupportProduct E n := prod_le_maxSupportProduct hKS
    omega
  omega

/-- Key subleading lower bound: if $1 \notin E$, $1 \le n$, and $M_E(n - 1) < M_E(n)$, then
$M_E(n - 1) \le \tilde{M}_E(n)$ (obtained by prepending a part $1$ to a maximizer for $n - 1$). -/
theorem maxSupportProduct_pred_le_secondMaxSupportProduct {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ}
    (hn : 1 ≤ n) (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    maxSupportProduct E (n - 1) ≤ secondMaxSupportProduct E n := by
  obtain ⟨K₀, hK₀, hprod₀⟩ := exists_mem_supportCompositions_prod_eq h1 (n - 1)
  have h1K₀ : 1 :: K₀ ∈ supportCompositions E n := by
    rw [mem_supportCompositions_iff] at hK₀ ⊢
    refine ⟨by simp only [List.sum_cons, hK₀.1]; omega, fun m hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm₀
    · exact one_mem_partSupport h1
    · exact hK₀.2 m hm₀
  have hprod : (1 :: K₀).prod = maxSupportProduct E (n - 1) := by
    simpa only [List.prod_cons, one_mul] using hprod₀
  rw [← hprod]
  exact prod_le_secondMaxSupportProduct_of_ne h1K₀ (hprod ▸ hmono.ne)

/-- When $1 \notin E$, $1 \le n$, and $M_E(n - 1) < M_E(n)$, we have $1 \le \tilde{M}_E(n)$. -/
theorem one_le_secondMaxSupportProduct {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    1 ≤ secondMaxSupportProduct E n :=
  (one_le_maxSupportProduct h1 (n - 1)).trans
    (maxSupportProduct_pred_le_secondMaxSupportProduct h1 hn hmono)

/-- When $1 \notin E$, $1 \le n$, and $M_E(n - 1) < M_E(n)$, we have $0 < \tilde{M}_E(n)$. -/
theorem secondMaxSupportProduct_pos {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    0 < secondMaxSupportProduct E n :=
  one_le_secondMaxSupportProduct h1 hn hmono

/-! ### 2. Leading Kostant sum and subleading sandwich bounds -/

/-- The leading Kostant sum
$$\sum_{\substack{K \in \mathrm{supportCompositions}(E, n) \\ \prod K = M_E(n)}}
  \frac{1}{|K|!} \prod_{m \in K} \frac{g_{E, \ell}(m)}{m}$$
isolated from the ordered-composition expansion of $p_{E, \ell}(n)$. -/
noncomputable def maxSupportKostantSum (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  by
    classical
    exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n),
      (1 / (K.length.factorial : ℝ)) *
        (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod

/-- Definitional unfolding of `maxSupportKostantSum`. -/
theorem maxSupportKostantSum_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    maxSupportKostantSum E f ℓ n =
      by
        classical
        exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n),
          (1 / (K.length.factorial : ℝ)) *
            (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod :=
  rfl

private lemma list_prod_map_nonneg (L : List ℕ) (u : ℕ → ℝ) (hu : ∀ m, 0 ≤ u m) :
    0 ≤ (L.map u).prod :=
  List.prod_nonneg fun y hy ↦ by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy; exact hu m

private lemma list_prod_mul_eq (L : List ℕ) (u v : ℕ → ℝ) :
    (L.map fun m ↦ u m * v m).prod = (L.map u).prod * (L.map v).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private lemma list_prod_rpow_natCast (L : List ℕ) (x : ℝ) :
    (L.map fun m : ℕ ↦ (m : ℝ) ^ x).prod = ((L.prod : ℕ) : ℝ) ^ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
    exact (Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg L.prod)).symm

private lemma list_prod_map_le {L : List ℕ} {u v : ℕ → ℝ} (hpos : ∀ m ∈ L, 1 ≤ m)
    (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) (hle : ∀ m, 1 ≤ m → u m ≤ v m) :
    (L.map u).prod ≤ (L.map v).prod := by
  induction L with
  | nil => simp
  | cons m L' ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hle m (hpos m List.mem_cons_self))
      (ih fun x hx ↦ hpos x (List.mem_cons_of_mem m hx))
      (list_prod_map_nonneg L' u hu) (hv m)

private lemma list_prod_rpow_le_div {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {L : List ℕ} (hS : ∀ m ∈ L, m ∈ partSupport E) :
    ((L.prod : ℕ) : ℝ) ^ Φ ℓ ≤
      (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  rw [← list_prod_rpow_natCast L (Φ ℓ)]
  induction L with
  | nil => simp
  | cons m L' ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨hm1, hmE⟩ := hS m List.mem_cons_self
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hhead : (m : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, ← Real.rpow_add_one hm_pos.ne']
      have hbound := rpow_largestAllowedDivisor_le_restrictedDivisorSum hf h1 hℓ hm1
      rwa [largestAllowedDivisor_eq_self_of_notMem hm1 hmE] at hbound
    exact mul_le_mul hhead (ih fun x hx ↦ hS x (List.mem_cons_of_mem m hx))
      (list_prod_map_nonneg L' _ fun z ↦ Real.rpow_nonneg (Nat.cast_nonneg z) _)
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le)

private lemma list_prod_div_le_sigma_mul_rpow {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {L : List ℕ}
    (hS : ∀ m ∈ L, m ∈ partSupport E) :
    (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod ≤
      (L.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod *
        ((L.prod : ℕ) : ℝ) ^ Ψ ℓ := by
  have h1_term :
      (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod ≤
        (L.map fun m ↦ ((restrictedSigma E 1 m : ℝ) / (m : ℝ)) * (m : ℝ) ^ Ψ ℓ).prod := by
    refine list_prod_map_le (fun m hm ↦ (hS m hm).1) (fun _ ↦ by positivity)
      (fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    intro m hm1
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    exact (restrictedDivisorSum_le_restrictedSigma_mul_rpow (E := E) hf hℓ hm1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast largestAllowedDivisor_le_self E m) (hf.psi_nonneg hℓ))
        (Nat.cast_nonneg _))
  refine h1_term.trans_eq ?_
  rw [list_prod_mul_eq, list_prod_rpow_natCast]

private lemma restrictedSigma_one_pos {E : Set ℕ} {m : ℕ} (hm : m ∈ partSupport E) :
    0 < restrictedSigma E 1 m := by
  classical
  have hm1 : 1 ≤ m := hm.1
  have hm_mem : m ∈ m.divisors.filter (· ∉ E) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩, hm.2⟩
  have hm_le : m ^ 1 ≤ restrictedSigma E 1 m := by
    rw [restrictedSigma_def]
    exact Finset.single_le_sum (f := fun d ↦ d ^ 1) (fun _ _ ↦ Nat.zero_le _) hm_mem
  rw [pow_one] at hm_le
  omega

private lemma list_prod_sigma_div_pos {E : Set ℕ} {L : List ℕ}
    (hS : ∀ m ∈ L, m ∈ partSupport E) :
    0 < (L.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons m L' ih =>
    simp only [List.map_cons, List.prod_cons]
    have hm := hS m List.mem_cons_self
    exact mul_pos (div_pos (Nat.cast_pos.mpr (restrictedSigma_one_pos hm)) (Nat.cast_pos.mpr hm.1))
      (ih fun x hx ↦ hS x (List.mem_cons_of_mem m hx))

private lemma prod_div_bounds_of_mem_support {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    {L : List ℕ} (hLS : L ∈ supportCompositions E m) (hLp : L.prod = maxSupportProduct E m) :
    (maxSupportProduct E m : ℝ) ^ Φ ℓ ≤
        (L.map fun k ↦ (restrictedDivisorSum E f ℓ k : ℝ) / (k : ℝ)).prod ∧
      (L.map fun k ↦ (restrictedDivisorSum E f ℓ k : ℝ) / (k : ℝ)).prod ≤
        (L.map fun k ↦ (restrictedSigma E 1 k : ℝ) / (k : ℝ)).prod *
          (maxSupportProduct E m : ℝ) ^ Ψ ℓ := by
  have hmem := (mem_supportCompositions_iff.mp hLS).2
  exact ⟨hLp ▸ list_prod_rpow_le_div hf h1 hℓ hmem,
    hLp ▸ list_prod_div_le_sigma_mul_rpow hf hℓ hmem⟩

private lemma prod_div_pos_of_mem_support {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    {L : List ℕ} (hLS : L ∈ supportCompositions E m) (hLp : L.prod = maxSupportProduct E m) :
    0 < (L.map fun k ↦ (restrictedDivisorSum E f ℓ k : ℝ) / (k : ℝ)).prod := by
  have hM : 0 < (maxSupportProduct E m : ℝ) := Nat.cast_pos.mpr (maxSupportProduct_pos h1 m)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hM _)
    (prod_div_bounds_of_mem_support hf h1 hℓ hLS hLp).1

/-- `maxSupportKostantSum E f ℓ n` is always nonnegative. -/
theorem maxSupportKostantSum_nonneg (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    0 ≤ maxSupportKostantSum E f ℓ n := by
  classical
  rw [maxSupportKostantSum_def]
  exact Finset.sum_nonneg fun K _ ↦
    mul_nonneg (by positivity) (list_prod_map_nonneg K _ fun _ ↦ by positivity)

/-- Lower bound on `maxSupportKostantSum`:
$\mathrm{maxSupportWeightSum}(E, n)\, M_E(n)^{\Phi(\ell)} \le \mathrm{maxSupportKostantSum}(E, f,
\ell, n)$. -/
theorem mul_rpow_le_maxSupportKostantSum {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    maxSupportWeightSum E n * (maxSupportProduct E n : ℝ) ^ Φ ℓ ≤
      maxSupportKostantSum E f ℓ n := by
  classical
  rw [maxSupportWeightSum_def, Finset.sum_mul, maxSupportKostantSum_def]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  obtain ⟨hKS, hKprod⟩ := Finset.mem_filter.mp hK
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hKprod]
  exact list_prod_rpow_le_div hf h1 hℓ (mem_supportCompositions_iff.mp hKS).2

/-- When $1 \notin E$ and $1 \le \ell$, `maxSupportKostantSum E f ℓ n` is strictly positive. -/
theorem maxSupportKostantSum_pos {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    0 < maxSupportKostantSum E f ℓ n := by
  have hw : 0 < maxSupportWeightSum E n := maxSupportWeightSum_pos h1 n
  have hM : 0 < (maxSupportProduct E n : ℝ) := Nat.cast_pos.mpr (maxSupportProduct_pos h1 n)
  exact lt_of_lt_of_le (mul_pos hw (Real.rpow_pos_of_pos hM _))
    (mul_rpow_le_maxSupportKostantSum hf h1 hℓ n)

/-- General subleading lower bound:
$$\mathrm{maxSupportKostantSum}(E, f, \ell, n) \le p_{E, \ell}(n).$$ -/
theorem maxSupportKostantSum_le_restrictedPartitionCount (E : Set ℕ) (f : ℕ → ℕ → ℕ)
    (ℓ n : ℕ) :
    maxSupportKostantSum E f ℓ n ≤ (restrictedPartitionCount E f ℓ n : ℝ) := by
  classical
  let Mset := (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n)
  have hsub : Mset ⊆ Combinatorics.posCompositions n := fun K hK ↦ by
    rcases mem_supportCompositions_iff.mp (Finset.mem_filter.mp hK).1 with ⟨hsum, hS⟩
    exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
  rw [maxSupportKostantSum_def, restrictedPartitionCount_eq_sum_posCompositions E f ℓ n]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun K _ _ ↦
    mul_nonneg (by positivity) (list_prod_map_nonneg K _ fun _ ↦ by positivity)

/-- General subleading upper bound: whenever $1 \notin E$, $1 \le \ell$, $1 \le n$, and
$M_E(n - 1) < M_E(n)$,
$$p_{E, \ell}(n) \le \mathrm{maxSupportKostantSum}(E, f, \ell, n) + p_{E, 1}(n)\,
  \tilde{M}_E(n)^{\Psi(\ell)}.$$ -/
theorem restrictedPartitionCount_le_maxSupportKostantSum_add {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    (restrictedPartitionCount E f ℓ n : ℝ) ≤
      maxSupportKostantSum E f ℓ n +
        (restrictedPartitionCount E f 1 n : ℝ) * (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := by
  classical
  let Mset := (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n)
  have hsub : Mset ⊆ Combinatorics.posCompositions n := fun K hK ↦ by
    rcases mem_supportCompositions_iff.mp (Finset.mem_filter.mp hK).1 with ⟨hsum, hS⟩
    exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
  let term : ℕ → List ℕ → ℝ := fun k K ↦
    (1 / (K.length.factorial : ℝ)) *
      (K.map fun m ↦ (restrictedDivisorSum E f k m : ℝ) / (m : ℝ)).prod
  rw [restrictedPartitionCount_eq_sum_posCompositions E f ℓ n,
    restrictedPartitionCount_eq_sum_posCompositions E f 1 n, maxSupportKostantSum_def]
  change ∑ K ∈ Combinatorics.posCompositions n, term ℓ K ≤
    ∑ K ∈ Mset, term ℓ K +
      (∑ K ∈ Combinatorics.posCompositions n, term 1 K) *
        (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ
  have hsdiff :
      ∑ K ∈ Combinatorics.posCompositions n, term ℓ K =
        ∑ K ∈ Mset, term ℓ K + ∑ K ∈ Combinatorics.posCompositions n \ Mset, term ℓ K := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  rw [hsdiff]
  refine add_le_add le_rfl ?_
  have hterm_le : ∀ K ∈ Combinatorics.posCompositions n \ Mset,
      term ℓ K ≤ term 1 K * (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := by
    intro K hKmem
    obtain ⟨hKpos, hKnotM⟩ := Finset.mem_sdiff.mp hKmem
    have hpos : ∀ m ∈ K, 1 ≤ m := (Combinatorics.mem_posCompositions_iff.mp hKpos).1
    have hKsum : K.sum = n := (Combinatorics.mem_posCompositions_iff.mp hKpos).2
    dsimp only [term]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1_term :
        (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod ≤
          (K.map fun m ↦ ((restrictedSigma E 1 m : ℝ) / (m : ℝ)) *
            (largestAllowedDivisor E m : ℝ) ^ Ψ ℓ).prod :=
      list_prod_map_le hpos (fun _ ↦ by positivity)
        (fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        fun m hm1 ↦ by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (restrictedDivisorSum_le_restrictedSigma_mul_rpow (E := E) hf hℓ hm1)
            (Nat.cast_nonneg m)
    refine h1_term.trans ?_
    rw [list_prod_mul_eq]
    have hsig : (K.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod =
        (K.map fun m ↦ (restrictedDivisorSum E f 1 m : ℝ) / (m : ℝ)).prod :=
      congrArg List.prod (List.map_congr_left fun m _ ↦ by
        rw [restrictedDivisorSum_one_eq_restrictedSigma E (fun _ hd ↦ hf.init_eq_one hd)])
    rw [hsig]
    refine mul_le_mul_of_nonneg_left ?_ (list_prod_map_nonneg K _ fun _ ↦ by positivity)
    have hrp : (K.map fun m ↦ (largestAllowedDivisor E m : ℝ) ^ Ψ ℓ).prod =
        (((K.map (largestAllowedDivisor E)).prod : ℕ) : ℝ) ^ Ψ ℓ := by
      rw [← list_prod_rpow_natCast (K.map (largestAllowedDivisor E)) (Ψ ℓ), List.map_map]; rfl
    rw [hrp]
    have hprod_le : (K.map (largestAllowedDivisor E)).prod ≤ secondMaxSupportProduct E n := by
      by_cases hS : ∀ m ∈ K, m ∈ partSupport E
      · have hKS : K ∈ supportCompositions E n := mem_supportCompositions_iff.mpr ⟨hKsum, hS⟩
        have hmap : K.map (largestAllowedDivisor E) = K :=
          (List.map_congr_left fun m hm ↦
            largestAllowedDivisor_eq_self_of_notMem (hS m hm).1 (hS m hm).2).trans (List.map_id K)
        rw [hmap]
        exact prod_le_secondMaxSupportProduct_of_ne hKS
          (fun hp ↦ hKnotM (Finset.mem_filter.mpr ⟨hKS, hp⟩))
      · push Not at hS
        obtain ⟨m₀, hm₀, hm₀S⟩ := hS
        have hm₀E : m₀ ∈ E := by
          by_contra hm₀notE
          exact hm₀S ⟨hpos m₀ hm₀, hm₀notE⟩
        exact (prod_map_largestAllowedDivisor_le_pred_of_exists_mem h1 hKpos ⟨m₀, hm₀, hm₀E⟩).trans
          (maxSupportProduct_pred_le_secondMaxSupportProduct h1 hn hmono)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod_le) (hf.psi_nonneg hℓ)
  calc ∑ K ∈ Combinatorics.posCompositions n \ Mset, term ℓ K
      ≤ ∑ K ∈ Combinatorics.posCompositions n \ Mset,
          term 1 K * (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := Finset.sum_le_sum hterm_le
    _ = (∑ K ∈ Combinatorics.posCompositions n \ Mset, term 1 K) *
          (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ K ∈ Combinatorics.posCompositions n, term 1 K) *
          (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun K _ _ ↦
          mul_nonneg (by positivity) (list_prod_map_nonneg K _ fun _ ↦ by positivity)

/-- Whenever $1 \notin E$, $1 \le n$, and $M_E(n - 1) < M_E(n)$, the ratio
$p_{E, \ell}(n) / \mathrm{maxSupportKostantSum}(E, f, \ell, n)$ converges to $1$ as
$\ell \to \infty$. -/
theorem tendsto_restrictedPartitionCount_div_maxSupportKostantSum {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    Tendsto (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n)
      atTop (𝓝 1) := by
  obtain ⟨B, _, hB⟩ := hf.exists_gap_bound
  set p1 : ℝ := (restrictedPartitionCount E f 1 n : ℝ)
  set w : ℝ := maxSupportWeightSum E n
  set M : ℝ := (maxSupportProduct E n : ℝ)
  set M2 : ℝ := (secondMaxSupportProduct E n : ℝ)
  have hw : 0 < w := maxSupportWeightSum_pos h1 n
  have hM_one : 1 ≤ M := Nat.one_le_cast.mpr (one_le_maxSupportProduct h1 n)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_one
  have hM2_pos : 0 < M2 := Nat.cast_pos.mpr (secondMaxSupportProduct_pos h1 hn hmono)
  have hM2_lt : M2 < M := Nat.cast_lt.mpr (secondMaxSupportProduct_lt_maxSupportProduct h1 n)
  have htend0 : Tendsto (fun ℓ ↦ (M2 / M) ^ Ψ ℓ) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one (M2 / M) (by linarith [div_pos hM2_pos hM_pos])
      ((div_lt_one hM_pos).mpr hM2_lt)).comp hf.tendsto_psi_atTop
  have htend_ub : Tendsto (fun ℓ ↦ 1 + (p1 * M ^ B / w) * (M2 / M) ^ Ψ ℓ) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (htend0.const_mul (p1 * M ^ B / w))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact (one_le_div (maxSupportKostantSum_pos hf h1 hℓ n)).mpr
      (maxSupportKostantSum_le_restrictedPartitionCount E f ℓ n)
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hK_pos : 0 < maxSupportKostantSum E f ℓ n := maxSupportKostantSum_pos hf h1 hℓ n
    have hup := restrictedPartitionCount_le_maxSupportKostantSum_add hf h1 hℓ hn hmono
    have hK_low := mul_rpow_le_maxSupportKostantSum hf h1 hℓ n
    have hM_sub : M ^ (Ψ ℓ - B) ≤ M ^ Φ ℓ :=
      Real.rpow_le_rpow_of_exponent_le hM_one (by linarith [(hB ℓ hℓ).2])
    have hK_den : w * (M ^ Ψ ℓ / M ^ B) ≤ maxSupportKostantSum E f ℓ n := by
      calc w * (M ^ Ψ ℓ / M ^ B) = w * M ^ (Ψ ℓ - B) := by rw [Real.rpow_sub hM_pos]
        _ ≤ w * M ^ Φ ℓ := mul_le_mul_of_nonneg_left hM_sub hw.le
        _ ≤ maxSupportKostantSum E f ℓ n := hK_low
    have hden_pos : 0 < w * (M ^ Ψ ℓ / M ^ B) :=
      mul_pos hw (div_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hM_pos _))
    calc (restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n
        ≤ (maxSupportKostantSum E f ℓ n + p1 * M2 ^ Ψ ℓ) / maxSupportKostantSum E f ℓ n :=
          div_le_div_of_nonneg_right hup hK_pos.le
      _ = 1 + (p1 * M2 ^ Ψ ℓ) / maxSupportKostantSum E f ℓ n := by
          rw [add_div, div_self hK_pos.ne']
      _ ≤ 1 + (p1 * M2 ^ Ψ ℓ) / (w * (M ^ Ψ ℓ / M ^ B)) := by gcongr
      _ = 1 + (p1 * M ^ B / w) * (M2 / M) ^ Ψ ℓ := by
          rw [Real.div_rpow hM2_pos.le hM_pos.le]
          have hMB : M ^ B ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
          have hMpsi : M ^ Ψ ℓ ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
          have hw0 : w ≠ 0 := hw.ne'
          field_simp

/-- General subleading asymptotic equivalence: whenever $1 \notin E$, $1 \le n$, and
$M_E(n - 1) < M_E(n)$,
$$p_{E, \ell}(n) \sim \mathrm{maxSupportKostantSum}(E, f, \ell, n) \quad (\ell \to \infty).$$ -/
theorem restrictedPartitionCount_isEquivalent_maxSupportKostantSum {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ maxSupportKostantSum E f ℓ n) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_restrictedPartitionCount_div_maxSupportKostantSum hf h1 hn hmono)

/-! ### 3. Factorial coefficients, unique and two-family maximizing partitions -/

/-- The leading combinatorial coefficient $A_E(n)$ summing $1 / |K|!$ over all $S$-compositions
$K$ of $n$ attaining the maximal product $M_E(n)$. -/
noncomputable def maxSupportCoeff (E : Set ℕ) (n : ℕ) : ℝ :=
  maxSupportWeightSum E n

/-- Definitional unfolding of `maxSupportCoeff`. -/
theorem maxSupportCoeff_def (E : Set ℕ) (n : ℕ) :
    maxSupportCoeff E n = maxSupportWeightSum E n := rfl

/-- When $1 \notin E$, $A_E(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem maxSupportCoeff_pos {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) : 0 < maxSupportCoeff E n :=
  maxSupportWeightSum_pos h1 n

/-- The factorial-weighted coefficient $\sum_{K \in \mathrm{supportCompositions}(E, n),\, K \sim L}
\frac{1}{|K|!}$ contributed by the permutation class of a single $S$-partition $L$. -/
noncomputable def permPartitionCoeff (E : Set ℕ) (n : ℕ) (L : List ℕ) : ℝ :=
  by
    classical
    exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.Perm L),
      (1 / (K.length.factorial : ℝ))

/-- Definitional unfolding of `permPartitionCoeff`. -/
theorem permPartitionCoeff_def (E : Set ℕ) (n : ℕ) (L : List ℕ) :
    permPartitionCoeff E n L =
      by
        classical
        exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.Perm L),
          (1 / (K.length.factorial : ℝ)) :=
  rfl

/-- Explicit cardinality formula for `permPartitionCoeff`:
$\mathrm{permPartitionCoeff}(E, n, L) = \#\{K \in \mathrm{supportCompositions}(E, n) : K \sim L\}
/ |L|!$. -/
theorem permPartitionCoeff_eq_card_div_factorial (E : Set ℕ) (n : ℕ) (L : List ℕ) :
    permPartitionCoeff E n L =
      by
        classical
        exact (((supportCompositions E n).filter (fun K ↦ K.Perm L)).card : ℝ) /
          (L.length.factorial : ℝ) := by
  classical
  rw [permPartitionCoeff_def]
  have hcongr :
      ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.Perm L),
          (1 / (K.length.factorial : ℝ)) =
        ∑ _K ∈ (supportCompositions E n).filter (fun K ↦ K.Perm L),
          (1 / (L.length.factorial : ℝ)) :=
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_filter.mp hK).2.length_eq]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Whenever $L \in \mathrm{supportCompositions}(E, n)$, `permPartitionCoeff E n L > 0`. -/
theorem permPartitionCoeff_pos {E : Set ℕ} {n : ℕ} {L : List ℕ}
    (hL : L ∈ supportCompositions E n) : 0 < permPartitionCoeff E n L := by
  classical
  rw [permPartitionCoeff_def]
  have hmem : L ∈ (supportCompositions E n).filter (fun K ↦ K.Perm L) :=
    Finset.mem_filter.mpr ⟨hL, List.Perm.refl L⟩
  have hpos : (0 : ℝ) < 1 / (L.length.factorial : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun K : List ℕ ↦ 1 / (K.length.factorial : ℝ)) (fun _ _ ↦ by positivity) hmem)

private lemma list_count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (f : Fin n → α) (z : α),
      (List.ofFn f).count z = (Finset.univ.filter fun i : Fin n ↦ f i = z).card
  | 0, f, z => by simp
  | n + 1, f, z => by
    rw [List.ofFn_succ, List.count_cons, list_count_ofFn (fun i : Fin n ↦ f i.succ) z,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    rw [add_comm]

private lemma card_filter_perm_replicate {E : Set ℕ} {n a x : ℕ}
    (hmem : List.replicate a x ∈ supportCompositions E n) :
    (by classical exact ((supportCompositions E n).filter
      (fun K ↦ K.Perm (List.replicate a x))).card) = 1 := by
  classical
  have hfilt :
      (supportCompositions E n).filter (fun K ↦ K.Perm (List.replicate a x)) =
        {List.replicate a x} := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_singleton, List.perm_replicate]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hmem, h⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma card_filter_perm_replicate_append_replicate {E : Set ℕ} {n a b x y : ℕ}
    (hxy : x ≠ y) (hmem : List.replicate a x ++ List.replicate b y ∈ supportCompositions E n) :
    (by classical exact ((supportCompositions E n).filter
      (fun K ↦ K.Perm (List.replicate a x ++ List.replicate b y))).card) = (a + b).choose a := by
  classical
  let L := List.replicate a x ++ List.replicate b y
  let P := (supportCompositions E n).filter (fun K ↦ K.Perm L)
  let S := (Finset.univ : Finset (Fin (a + b))).powersetCard a
  have hcard : S.card = P.card := by
    refine Finset.card_bij (fun s _ ↦ List.ofFn (fun i : Fin (a + b) ↦ if i ∈ s then x else y))
      ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
      let K := List.ofFn (fun i : Fin (a + b) ↦ if i ∈ s then x else y)
      have hK_perm : K.Perm L := by
        rw [List.perm_replicate_append_replicate hxy]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [K]
          rw [list_count_ofFn]
          have hfilt : (Finset.univ.filter fun i : Fin (a + b) ↦
              (if i ∈ s then x else y) = x) = s := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with his <;> simp [his, hxy.symm]
          rw [hfilt, hscard]
        · dsimp only [K]
          rw [list_count_ofFn]
          have hfilt : (Finset.univ.filter fun i : Fin (a + b) ↦
              (if i ∈ s then x else y) = y) = Finset.univ \ s := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            split_ifs with his <;> simp [his, hxy]
          rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin, hscard]
          omega
        · intro z hz
          dsimp only [K] at hz
          rw [List.mem_ofFn] at hz
          obtain ⟨i, rfl⟩ := hz
          split_ifs <;> simp
      have hKS : K ∈ supportCompositions E n := by
        rw [mem_supportCompositions_iff] at hmem ⊢
        exact ⟨hK_perm.sum_eq.trans hmem.1, fun m hm ↦ hmem.2 m (hK_perm.mem_iff.mp hm)⟩
      exact Finset.mem_filter.mpr ⟨hKS, hK_perm⟩
    · intro s₁ _ s₂ _ heq
      have hfun := List.ofFn_inj.mp heq
      ext i
      have hi := congrFun hfun i
      split_ifs at hi with h1 h2 h2
      · exact iff_of_true h1 h2
      · exact absurd hi hxy
      · exact absurd hi.symm hxy
      · exact iff_of_false h1 h2
    · intro K hK
      have hK_perm : K.Perm L := (Finset.mem_filter.mp hK).2
      have hK_len : K.length = a + b := by simpa [L] using hK_perm.length_eq
      have hK_cnt : K.count x = a ∧ K.count y = b ∧ K ⊆ [x, y] :=
        (List.perm_replicate_append_replicate hxy).mp hK_perm
      let f : Fin (a + b) → ℕ := fun i ↦ K[i.val]'(by omega)
      have hKf : List.ofFn f = K :=
        List.ext_getElem (by simp [hK_len]) fun i hi1 hi2 ↦ by simp [f]
      let s : Finset (Fin (a + b)) := Finset.univ.filter fun i : Fin (a + b) ↦ f i = x
      have hscard : s.card = a := by
        have hc := list_count_ofFn f x
        rw [hKf, hK_cnt.1] at hc
        exact hc.symm
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩, ?_⟩
      rw [← hKf, List.ofFn_inj]
      funext i
      by_cases hfx : f i = x
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
        rw [ite_eq_left his, hfx]
      · have hnis : i ∉ s := fun h ↦ hfx (Finset.mem_filter.mp h).2
        rw [ite_eq_right hnis]
        have hmem_K : f i ∈ K := List.getElem_mem (l := K) (n := i.val) (by omega)
        have hmem_pair := hK_cnt.2.2 hmem_K
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_pair
        exact hmem_pair.elim (fun h ↦ absurd h hfx) Eq.symm
  rw [← hcard, Finset.card_powersetCard, Finset.card_fin]

/-- Single-part-type evaluation of `permPartitionCoeff`:
$\mathrm{permPartitionCoeff}(E, n, x^a) = \frac{1}{a!}$. -/
theorem permPartitionCoeff_replicate {E : Set ℕ} {n a x : ℕ}
    (hmem : List.replicate a x ∈ supportCompositions E n) :
    permPartitionCoeff E n (List.replicate a x) = 1 / (a.factorial : ℝ) := by
  rw [permPartitionCoeff_eq_card_div_factorial, card_filter_perm_replicate hmem,
    List.length_replicate, Nat.cast_one]

/-- Two-part-type evaluation of `permPartitionCoeff`: for $x \ne y$,
$\mathrm{permPartitionCoeff}(E, n, (x^a, y^b)) = \frac{1}{a!\, b!}$. -/
theorem permPartitionCoeff_replicate_append_replicate {E : Set ℕ} {n a b x y : ℕ}
    (hxy : x ≠ y)
    (hmem : List.replicate a x ++ List.replicate b y ∈ supportCompositions E n) :
    permPartitionCoeff E n (List.replicate a x ++ List.replicate b y) =
      1 / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
  rw [permPartitionCoeff_eq_card_div_factorial,
    card_filter_perm_replicate_append_replicate hxy hmem,
    List.length_append, List.length_replicate, List.length_replicate]
  have hch : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have ha0 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb0 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab0 : ((a + b).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  rw [div_eq_div_iff hab0 (mul_ne_zero ha0 hb0), one_mul]
  linarith [hch]

/-- The maximal product $M_E(n)$ is attained by the unique $S$-partition $L$ if
$L \in \mathrm{supportCompositions}(E, n)$, $\prod L = M_E(n)$, and every $S$-composition of $n$
with product $M_E(n)$ is a permutation of $L$. -/
def IsUniqueMaximizingPartition (E : Set ℕ) (n : ℕ) (L : List ℕ) : Prop :=
  L ∈ supportCompositions E n ∧ L.prod = maxSupportProduct E n ∧
    ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L

/-- Definitional unfolding of `IsUniqueMaximizingPartition`. -/
theorem isUniqueMaximizingPartition_def (E : Set ℕ) (n : ℕ) (L : List ℕ) :
    IsUniqueMaximizingPartition E n L =
      (L ∈ supportCompositions E n ∧ L.prod = maxSupportProduct E n ∧
        ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L) :=
  rfl

/-- Equivalence characterization for `IsUniqueMaximizingPartition`. -/
@[simp, grind =]
theorem isUniqueMaximizingPartition_iff {E : Set ℕ} {n : ℕ} {L : List ℕ} :
    IsUniqueMaximizingPartition E n L ↔
      L ∈ supportCompositions E n ∧ L.prod = maxSupportProduct E n ∧
        ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L :=
  Iff.rfl

private lemma filter_prod_eq_max_eq_filter_perm {E : Set ℕ} {n : ℕ} {L : List ℕ}
    (hL : IsUniqueMaximizingPartition E n L) :
    by
      classical
      exact (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n) =
        (supportCompositions E n).filter (fun K ↦ K.Perm L) := by
  classical
  ext K
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hKS, hKprod⟩ ↦ ⟨hKS, hL.2.2 K hKS hKprod⟩,
    fun ⟨hKS, hKperm⟩ ↦ ⟨hKS, hKperm.prod_eq.trans hL.2.1⟩⟩

/-- Under a unique maximizing $S$-partition $L$, `maxSupportCoeff E n` equals
`permPartitionCoeff E n L`. -/
theorem maxSupportCoeff_eq_permPartitionCoeff_of_unique {E : Set ℕ} {n : ℕ} {L : List ℕ}
    (hL : IsUniqueMaximizingPartition E n L) :
    maxSupportCoeff E n = permPartitionCoeff E n L := by
  classical
  rw [maxSupportCoeff_def, maxSupportWeightSum_def, permPartitionCoeff_def,
    filter_prod_eq_max_eq_filter_perm hL]

/-- Under a unique maximizing $S$-partition $L$, $A_E(n)$ equals the number of maximizing
$S$-compositions of $n$ divided by $|L|!$. -/
theorem maxSupportCoeff_eq_card_div_factorial {E : Set ℕ} {n : ℕ} {L : List ℕ}
    (hL : IsUniqueMaximizingPartition E n L) :
    maxSupportCoeff E n =
      by
        classical
        exact (((supportCompositions E n).filter
          (fun K ↦ K.prod = maxSupportProduct E n)).card : ℝ) / (L.length.factorial : ℝ) := by
  classical
  rw [maxSupportCoeff_eq_permPartitionCoeff_of_unique hL, permPartitionCoeff_eq_card_div_factorial,
    filter_prod_eq_max_eq_filter_perm hL]

/-- Single-part-type formula for $A_E(n)$: if $M_E(n)$ is attained uniquely by $x^a$, then
$A_E(n) = \frac{1}{a!}$. -/
theorem maxSupportCoeff_replicate {E : Set ℕ} {n a x : ℕ}
    (hL : IsUniqueMaximizingPartition E n (List.replicate a x)) :
    maxSupportCoeff E n = 1 / (a.factorial : ℝ) := by
  rw [maxSupportCoeff_eq_permPartitionCoeff_of_unique hL, permPartitionCoeff_replicate hL.1]

/-- Two-part-type formula for $A_E(n)$: if $x \ne y$ and $M_E(n)$ is attained uniquely by
$(x^a, y^b)$, then $A_E(n) = \frac{1}{a!\, b!}$. -/
theorem maxSupportCoeff_replicate_append_replicate {E : Set ℕ} {n a b x y : ℕ}
    (hxy : x ≠ y)
    (hL : IsUniqueMaximizingPartition E n (List.replicate a x ++ List.replicate b y)) :
    maxSupportCoeff E n = 1 / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
  rw [maxSupportCoeff_eq_permPartitionCoeff_of_unique hL,
    permPartitionCoeff_replicate_append_replicate hxy hL.1]

/-- Under a unique maximizing $S$-partition $L$, the leading Kostant sum factors as
$\mathrm{maxSupportKostantSum}(E, f, \ell, n) = A_E(n) \prod_{m \in L} \frac{g_{E, \ell}(m)}{m}$.
-/
theorem maxSupportKostantSum_of_unique {E : Set ℕ} (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) {L : List ℕ}
    (hL : IsUniqueMaximizingPartition E n L) :
    maxSupportKostantSum E f ℓ n =
      maxSupportCoeff E n *
        (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  classical
  rw [maxSupportKostantSum_def, maxSupportCoeff_def, maxSupportWeightSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  obtain ⟨hKS, hKprod⟩ := Finset.mem_filter.mp hK
  rw [((hL.2.2 K hKS hKprod).map _).prod_eq]

/-- Lower half of the unique-maximizer Kostant sandwich bound:
$A_E(n) \prod_{m \in L} \frac{g_{E, \ell}(m)}{m} \le p_{E, \ell}(n)$. -/
theorem maxSupportCoeff_mul_prod_le_restrictedPartitionCount {E : Set ℕ} (f : ℕ → ℕ → ℕ)
    (ℓ n : ℕ) {L : List ℕ} (hL : IsUniqueMaximizingPartition E n L) :
    maxSupportCoeff E n *
        (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod ≤
      (restrictedPartitionCount E f ℓ n : ℝ) := by
  rw [← maxSupportKostantSum_of_unique f ℓ n hL]
  exact maxSupportKostantSum_le_restrictedPartitionCount E f ℓ n

/-- Upper half of the unique-maximizer Kostant sandwich bound: when $1 \notin E$, $1 \le \ell$,
$1 \le n$, and $M_E(n - 1) < M_E(n)$,
$p_{E, \ell}(n) \le A_E(n) \prod_{m \in L} \frac{g_{E, \ell}(m)}{m} +
p_{E, 1}(n)\, \tilde{M}_E(n)^{\Psi(\ell)}$. -/
theorem restrictedPartitionCount_le_maxSupportCoeff_mul_prod_add {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    {L : List ℕ} (hL : IsUniqueMaximizingPartition E n L) :
    (restrictedPartitionCount E f ℓ n : ℝ) ≤
      maxSupportCoeff E n *
          (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod +
        (restrictedPartitionCount E f 1 n : ℝ) * (secondMaxSupportProduct E n : ℝ) ^ Ψ ℓ := by
  rw [← maxSupportKostantSum_of_unique f ℓ n hL]
  exact restrictedPartitionCount_le_maxSupportKostantSum_add hf h1 hℓ hn hmono

/-- Under a unique maximizing $S$-partition $L$ with $1 \notin E$, $1 \le n$, and
$M_E(n - 1) < M_E(n)$,
$p_{E, \ell}(n) / \left(A_E(n) \prod_{m \in L} \frac{g_{E, \ell}(m)}{m}\right) \to 1$ as
$\ell \to \infty$. -/
theorem tendsto_restrictedPartitionCount_div_maxSupportCoeff_mul_prod {E : Set ℕ}
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E)
    {n : ℕ} (hn : 1 ≤ n) (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    {L : List ℕ} (hL : IsUniqueMaximizingPartition E n L) :
    Tendsto
      (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ) /
        (maxSupportCoeff E n *
          (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod))
      atTop (𝓝 1) := by
  simpa only [maxSupportKostantSum_of_unique f _ n hL] using
    tendsto_restrictedPartitionCount_div_maxSupportKostantSum hf h1 hn hmono

/-- Unique-maximizer asymptotic equivalence:
$p_{E, \ell}(n) \sim A_E(n) \prod_{m \in L} \frac{g_{E, \ell}(m)}{m}$ as $\ell \to \infty$. -/
theorem restrictedPartitionCount_isEquivalent_maxSupportCoeff_mul_prod {E : Set ℕ}
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E)
    {n : ℕ} (hn : 1 ≤ n) (hmono : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    {L : List ℕ} (hL : IsUniqueMaximizingPartition E n L) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ maxSupportCoeff E n *
        (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_restrictedPartitionCount_div_maxSupportCoeff_mul_prod hf h1 hn hmono hL)

/-- The maximal product $M_E(n)$ is attained by exactly the two non-permuting $S$-partitions
$L_1$ and $L_2$. -/
def IsTwoMaximizingPartitions (E : Set ℕ) (n : ℕ) (L₁ L₂ : List ℕ) : Prop :=
  L₁ ∈ supportCompositions E n ∧ L₁.prod = maxSupportProduct E n ∧
    L₂ ∈ supportCompositions E n ∧ L₂.prod = maxSupportProduct E n ∧
    ¬ L₁.Perm L₂ ∧
    ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L₁ ∨ K.Perm L₂

/-- Definitional unfolding of `IsTwoMaximizingPartitions`. -/
theorem isTwoMaximizingPartitions_def (E : Set ℕ) (n : ℕ) (L₁ L₂ : List ℕ) :
    IsTwoMaximizingPartitions E n L₁ L₂ =
      (L₁ ∈ supportCompositions E n ∧ L₁.prod = maxSupportProduct E n ∧
        L₂ ∈ supportCompositions E n ∧ L₂.prod = maxSupportProduct E n ∧
        ¬ L₁.Perm L₂ ∧
        ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L₁ ∨ K.Perm L₂) :=
  rfl

/-- Equivalence characterization for `IsTwoMaximizingPartitions`. -/
@[simp, grind =]
theorem isTwoMaximizingPartitions_iff {E : Set ℕ} {n : ℕ} {L₁ L₂ : List ℕ} :
    IsTwoMaximizingPartitions E n L₁ L₂ ↔
      L₁ ∈ supportCompositions E n ∧ L₁.prod = maxSupportProduct E n ∧
        L₂ ∈ supportCompositions E n ∧ L₂.prod = maxSupportProduct E n ∧
        ¬ L₁.Perm L₂ ∧
        ∀ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n → K.Perm L₁ ∨ K.Perm L₂ :=
  Iff.rfl

private lemma filter_prod_eq_max_eq_union_two {E : Set ℕ} {n : ℕ} {L₁ L₂ : List ℕ}
    (h : IsTwoMaximizingPartitions E n L₁ L₂) :
    by
      classical
      exact (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n) =
        (supportCompositions E n).filter (fun K ↦ K.Perm L₁) ∪
          (supportCompositions E n).filter (fun K ↦ K.Perm L₂) := by
  classical
  ext K
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hKS, hKprod⟩
    rcases h.2.2.2.2.2 K hKS hKprod with hp1 | hp2
    · exact Or.inl ⟨hKS, hp1⟩
    · exact Or.inr ⟨hKS, hp2⟩
  · rintro (⟨hKS, hp1⟩ | ⟨hKS, hp2⟩)
    · exact ⟨hKS, hp1.prod_eq.trans h.2.1⟩
    · exact ⟨hKS, hp2.prod_eq.trans h.2.2.2.1⟩

private lemma disjoint_filter_perm_of_not_perm {E : Set ℕ} {n : ℕ} {L₁ L₂ : List ℕ}
    (hne : ¬ L₁.Perm L₂) :
    by
      classical
      exact Disjoint ((supportCompositions E n).filter (fun K ↦ K.Perm L₁))
        ((supportCompositions E n).filter (fun K ↦ K.Perm L₂)) := by
  classical
  rw [Finset.disjoint_left]
  intro K hK₁ hK₂
  exact hne ((Finset.mem_filter.mp hK₁).2.symm.trans (Finset.mem_filter.mp hK₂).2)

/-- When $M_E(n)$ is attained by exactly two non-permuting $S$-partitions $L_1$ and $L_2$,
`maxSupportKostantSum E f ℓ n` splits as the sum of their two `permPartitionCoeff` contributions.
-/
theorem maxSupportKostantSum_of_two {E : Set ℕ} (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) {L₁ L₂ : List ℕ}
    (h : IsTwoMaximizingPartitions E n L₁ L₂) :
    maxSupportKostantSum E f ℓ n =
      permPartitionCoeff E n L₁ *
          (L₁.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod +
        permPartitionCoeff E n L₂ *
          (L₂.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  classical
  rw [maxSupportKostantSum_def, filter_prod_eq_max_eq_union_two h,
    Finset.sum_union (disjoint_filter_perm_of_not_perm h.2.2.2.2.1),
    permPartitionCoeff_def, permPartitionCoeff_def, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun K hK ↦ by
    rw [((Finset.mem_filter.mp hK).2.map _).prod_eq]

/-- When $M_E(n)$ is attained by exactly two non-permuting $S$-partitions $L_1$ and $L_2$,
$A_E(n) = \mathrm{permPartitionCoeff}(E, n, L_1) + \mathrm{permPartitionCoeff}(E, n, L_2)$. -/
theorem maxSupportCoeff_of_two {E : Set ℕ} {n : ℕ} {L₁ L₂ : List ℕ}
    (h : IsTwoMaximizingPartitions E n L₁ L₂) :
    maxSupportCoeff E n = permPartitionCoeff E n L₁ + permPartitionCoeff E n L₂ := by
  classical
  rw [maxSupportCoeff_def, maxSupportWeightSum_def, filter_prod_eq_max_eq_union_two h,
    Finset.sum_union (disjoint_filter_perm_of_not_perm h.2.2.2.2.1),
    permPartitionCoeff_def, permPartitionCoeff_def]

/-! ### 4. Subleading quotient theorem and $A_E^\star$ comparison criteria -/

/-- Any asymptotic equivalence
$\left(\prod_{m \in L_x} \frac{g_{E, \ell}(m)}{m}\right)^2 \sim
\left(\prod_{m \in L_y} \frac{g_{E, \ell}(m)}{m}\right)
\left(\prod_{m \in L_z} \frac{g_{E, \ell}(m)}{m}\right)$
between maximizing compositions for $n$, $n - 1$, and $n + 1$ automatically forces $Q_E(n) = 1$.
-/
theorem quotientQ_eq_one_of_isEquivalent {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} {Lx Ly Lz : List ℕ}
    (hxS : Lx ∈ supportCompositions E n) (hxp : Lx.prod = maxSupportProduct E n)
    (hyS : Ly ∈ supportCompositions E (n - 1)) (hyp : Ly.prod = maxSupportProduct E (n - 1))
    (hzS : Lz ∈ supportCompositions E (n + 1)) (hzp : Lz.prod = maxSupportProduct E (n + 1))
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod)) :
    quotientQ E n = 1 := by
  obtain ⟨B, _, hB⟩ := hf.exists_gap_bound
  set Gx : ℕ → ℝ := fun ℓ ↦ (Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set Gy : ℕ → ℝ := fun ℓ ↦ (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set Gz : ℕ → ℝ := fun ℓ ↦ (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set Cx : ℝ := (Lx.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod
  set Cy : ℝ := (Ly.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod
  set Cz : ℝ := (Lz.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod
  have hCx_pos : 0 < Cx := list_prod_sigma_div_pos (mem_supportCompositions_iff.mp hxS).2
  have hCy_pos : 0 < Cy := list_prod_sigma_div_pos (mem_supportCompositions_iff.mp hyS).2
  have hCz_pos : 0 < Cz := list_prod_sigma_div_pos (mem_supportCompositions_iff.mp hzS).2
  set Mn : ℝ := (maxSupportProduct E n : ℝ)
  set D : ℝ := (maxSupportProduct E (n - 1) : ℝ) * (maxSupportProduct E (n + 1) : ℝ)
  have hMn_one : 1 ≤ Mn := Nat.one_le_cast.mpr (one_le_maxSupportProduct h1 n)
  have hMn_pos : 0 < Mn := lt_of_lt_of_le one_pos hMn_one
  have hD_one : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (maxSupportProduct_pos h1 (n - 1))
      (maxSupportProduct_pos h1 (n + 1))
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_one
  have hGyGz_pos : ∀ᶠ ℓ in atTop, Gy ℓ * Gz ℓ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact (mul_pos (prod_div_pos_of_mem_support hf h1 hℓ hyS hyp)
      (prod_div_pos_of_mem_support hf h1 hℓ hzS hzp)).ne'
  have htend1 : Tendsto (fun ℓ ↦ Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hGyGz_pos).mp hequiv
  have hQ_pos : 0 < quotientQ E n := quotientQ_pos h1 n
  have hbounds : ∀ ℓ, 1 ≤ ℓ →
      (1 / (Cy * Cz * D ^ B)) * quotientQ E n ^ Φ ℓ ≤ Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ) ∧
        Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ) ≤ (Cx ^ 2 * Mn ^ (2 * B)) * quotientQ E n ^ Φ ℓ := by
    intro ℓ hℓ
    obtain ⟨hx_low, hx_up⟩ := prod_div_bounds_of_mem_support hf h1 hℓ hxS hxp
    obtain ⟨hy_low, hy_up⟩ := prod_div_bounds_of_mem_support hf h1 hℓ hyS hyp
    obtain ⟨hz_low, hz_up⟩ := prod_div_bounds_of_mem_support hf h1 hℓ hzS hzp
    have hD_low : D ^ Φ ℓ ≤ Gy ℓ * Gz ℓ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact mul_le_mul hy_low hz_low (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (list_prod_map_nonneg Ly _ fun _ ↦ by positivity)
    have hD_up : Gy ℓ * Gz ℓ ≤ (Cy * Cz) * D ^ Ψ ℓ := by
      calc Gy ℓ * Gz ℓ
          ≤ (Cy * (maxSupportProduct E (n - 1) : ℝ) ^ Ψ ℓ) *
              (Cz * (maxSupportProduct E (n + 1) : ℝ) ^ Ψ ℓ) :=
            mul_le_mul hy_up hz_up (list_prod_map_nonneg Lz _ fun _ ↦ by positivity)
              (mul_nonneg hCy_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = (Cy * Cz) * D ^ Ψ ℓ := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
    have hD_psi : D ^ Ψ ℓ ≤ D ^ (Φ ℓ + B) :=
      Real.rpow_le_rpow_of_exponent_le hD_one (by linarith [(hB ℓ hℓ).2])
    have hMn_psi : Mn ^ (2 * Ψ ℓ) ≤ Mn ^ (2 * Φ ℓ + 2 * B) :=
      Real.rpow_le_rpow_of_exponent_le hMn_one (by linarith [(hB ℓ hℓ).2])
    constructor
    · calc (1 / (Cy * Cz * D ^ B)) * quotientQ E n ^ Φ ℓ
          = (Mn ^ Φ ℓ) ^ 2 / (Cy * Cz * D ^ (Φ ℓ + B)) := by
            rw [quotientQ_def, Real.div_rpow (sq_nonneg _) hD_pos.le,
              ← Real.rpow_two Mn, ← Real.rpow_mul hMn_pos.le, mul_comm (2 : ℝ) (Φ ℓ),
              Real.rpow_mul hMn_pos.le, Real.rpow_two, Real.rpow_add hD_pos]
            ring
        _ ≤ (Mn ^ Φ ℓ) ^ 2 / (Cy * Cz * D ^ Ψ ℓ) :=
            div_le_div_of_nonneg_left (sq_nonneg _)
              (mul_pos (mul_pos hCy_pos hCz_pos) (Real.rpow_pos_of_pos hD_pos _))
              (mul_le_mul_of_nonneg_left hD_psi (mul_pos hCy_pos hCz_pos).le)
        _ ≤ Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ) :=
            div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Real.rpow_nonneg hMn_pos.le _) hx_low 2)
              (lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) hD_low)
              (by simpa only [mul_assoc] using hD_up)
    · calc Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ)
          ≤ (Cx * Mn ^ Ψ ℓ) ^ 2 / D ^ Φ ℓ :=
            div_le_div₀ (by positivity)
              (pow_le_pow_left₀ (list_prod_map_nonneg Lx _ fun _ ↦ by positivity) hx_up 2)
              (Real.rpow_pos_of_pos hD_pos _) hD_low
        _ = Cx ^ 2 * Mn ^ (2 * Ψ ℓ) / D ^ Φ ℓ := by
            rw [mul_pow, ← Real.rpow_two (Mn ^ Ψ ℓ), ← Real.rpow_mul hMn_pos.le, mul_comm (Ψ ℓ) 2]
        _ ≤ Cx ^ 2 * Mn ^ (2 * Φ ℓ + 2 * B) / D ^ Φ ℓ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMn_psi (sq_nonneg _))
              (Real.rpow_nonneg hD_pos.le _)
        _ = (Cx ^ 2 * Mn ^ (2 * B)) * quotientQ E n ^ Φ ℓ := by
            rw [quotientQ_def, Real.div_rpow (sq_nonneg _) hD_pos.le,
              ← Real.rpow_two Mn, ← Real.rpow_mul hMn_pos.le, Real.rpow_add hMn_pos]
            ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htend0 : Tendsto (fun ℓ ↦ (Cx ^ 2 * Mn ^ (2 * B)) * quotientQ E n ^ Φ ℓ) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_atTop_of_base_lt_one (quotientQ E n) (by linarith) hlt).comp
          hf.tendsto_atTop).const_mul (Cx ^ 2 * Mn ^ (2 * B))
    obtain ⟨ℓ, hℓ1, hlt_half, hgt_half⟩ :=
      (eventually_ge_atTop 1 |>.and ((tendsto_order.mp htend0).2 (1 / 2 : ℝ) (by norm_num) |>.and
        ((tendsto_order.mp htend1).1 (1 / 2 : ℝ) (by norm_num)))).exists
    linarith [(hbounds ℓ hℓ1).2]
  · have hc_pos : 0 < 1 / (Cy * Cz * D ^ B) :=
      one_div_pos.mpr (mul_pos (mul_pos hCy_pos hCz_pos) (Real.rpow_pos_of_pos hD_pos _))
    have htend_inf :
        Tendsto (fun ℓ ↦ (1 / (Cy * Cz * D ^ B)) * quotientQ E n ^ Φ ℓ) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos
        ((tendsto_rpow_atTop_of_base_gt_one (quotientQ E n) hgt).comp hf.tendsto_atTop)
    obtain ⟨ℓ, hℓ1, hgt2, hlt2⟩ :=
      (eventually_ge_atTop 1 |>.and (htend_inf.eventually_gt_atTop 2 |>.and
        ((tendsto_order.mp htend1).2 2 (by norm_num)))).exists
    linarith [(hbounds ℓ hℓ1).1]

/-- Local three-point ratio convergence under unique maximizing $S$-partitions at $n - 1$, $n$,
and $n + 1$:
$$\frac{p_{E, \ell}(n)^2}{p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)} \to
  \frac{A_E(n)^2}{A_E(n - 1)\, A_E(n + 1)} \quad (\ell \to \infty).$$ -/
theorem tendsto_restrictedPartitionCount_ratio_of_unique {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1))
    {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod)) :
    Tendsto
      (fun ℓ ↦
        (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
          ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
            (restrictedPartitionCount E f ℓ (n + 1) : ℝ)))
      atTop
      (𝓝 (maxSupportCoeff E n ^ 2 /
        (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)))) := by
  have hprev' : maxSupportProduct E ((n - 1) - 1) < maxSupportProduct E (n - 1) := by
    simpa only [show (n - 1) - 1 = n - 2 by omega] using hprev
  have hnext' : maxSupportProduct E ((n + 1) - 1) < maxSupportProduct E (n + 1) := by
    simpa only [Nat.add_sub_cancel] using hnext
  set Gx : ℕ → ℝ := fun ℓ ↦ (Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set Gy : ℕ → ℝ := fun ℓ ↦ (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set Gz : ℕ → ℝ := fun ℓ ↦ (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod
  set An := maxSupportCoeff E n
  set Ay := maxSupportCoeff E (n - 1)
  set Az := maxSupportCoeff E (n + 1)
  have hRn := tendsto_restrictedPartitionCount_div_maxSupportCoeff_mul_prod hf h1 (by omega) hcur hx
  have hRprev :=
    tendsto_restrictedPartitionCount_div_maxSupportCoeff_mul_prod hf h1 (by omega) hprev' hy
  have hRnext :=
    tendsto_restrictedPartitionCount_div_maxSupportCoeff_mul_prod hf h1 (by omega) hnext' hz
  have hGyGz_pos : ∀ᶠ ℓ in atTop, Gy ℓ * Gz ℓ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact (mul_pos (prod_div_pos_of_mem_support hf h1 hℓ hy.1 hy.2.1)
      (prod_div_pos_of_mem_support hf h1 hℓ hz.1 hz.2.1)).ne'
  have hRG : Tendsto (fun ℓ ↦ Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hGyGz_pos).mp hequiv
  have hcomb :
      Tendsto
        (fun ℓ ↦
          (An ^ 2 / (Ay * Az)) *
            ((((restrictedPartitionCount E f ℓ n : ℝ) / (An * Gx ℓ)) ^ 2 /
              (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) / (Ay * Gy ℓ)) *
                ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) / (Az * Gz ℓ)))) *
              (Gx ℓ ^ 2 / (Gy ℓ * Gz ℓ))))
        atTop (𝓝 ((An ^ 2 / (Ay * Az)) * (((1 : ℝ) ^ 2 / (1 * 1)) * 1))) :=
    tendsto_const_nhds.mul (((hRn.pow 2).div (hRprev.mul hRnext) (by norm_num)).mul hRG)
  rw [show (An ^ 2 / (Ay * Az)) * (((1 : ℝ) ^ 2 / (1 * 1)) * 1) = An ^ 2 / (Ay * Az) by
    norm_num] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hAn0 : An ≠ 0 := (maxSupportCoeff_pos h1 n).ne'
  have hAy0 : Ay ≠ 0 := (maxSupportCoeff_pos h1 (n - 1)).ne'
  have hAz0 : Az ≠ 0 := (maxSupportCoeff_pos h1 (n + 1)).ne'
  have hGx0 : Gx ℓ ≠ 0 := (prod_div_pos_of_mem_support hf h1 hℓ hx.1 hx.2.1).ne'
  have hGy0 : Gy ℓ ≠ 0 := (prod_div_pos_of_mem_support hf h1 hℓ hy.1 hy.2.1).ne'
  have hGz0 : Gz ℓ ≠ 0 := (prod_div_pos_of_mem_support hf h1 hℓ hz.1 hz.2.1).ne'
  field_simp

private lemma restrictedDiscr_pos_of_one_lt_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hlt :
      1 < (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
        ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℝ))) :
    0 < restrictedDiscr E f ℓ n := by
  have hp_prev : 0 < (restrictedPartitionCount E f ℓ (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n - 1))
  have hp_next : 0 < (restrictedPartitionCount E f ℓ (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n + 1))
  exact restrictedDiscr_pos_iff.mpr ((isStrictLogConcaveAt_natCast_iff _ n).mp
    ((one_lt_div_iff_isStrictLogConcaveAt hn (mul_pos hp_prev hp_next)).mp hlt))

private lemma restrictedDiscr_neg_of_ratio_lt_one {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hlt :
      (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
        ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) < 1) :
    restrictedDiscr E f ℓ n < 0 := by
  have hp_prev : 0 < (restrictedPartitionCount E f ℓ (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n - 1))
  have hp_next : 0 < (restrictedPartitionCount E f ℓ (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n + 1))
  exact restrictedDiscr_neg_iff.mpr ((isStrictLogConvexAt_natCast_iff _ n).mp
    ((div_lt_one_iff_isStrictLogConvexAt hn (mul_pos hp_prev hp_next)).mp hlt))

/-- Exact ratio limit under the subleading monotonicity hypotheses of the main criterion:
$$\frac{p_{E, \ell}(n)^2}{p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)} \to
  \frac{A_E(n)^2}{A_E(n - 1)\, A_E(n + 1)} \quad (\ell \to \infty).$$ -/
theorem thm_involved_tendsto_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod)) :
    Tendsto
      (fun ℓ ↦
        (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
          ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
            (restrictedPartitionCount E f ℓ (n + 1) : ℝ)))
      atTop
      (𝓝 (maxSupportCoeff E n ^ 2 /
        (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)))) :=
  tendsto_restrictedPartitionCount_ratio_of_unique hf h1 (by omega)
    (by simpa only [show (n - 1) - 1 = n - 2 by omega] using hmono (n - 1) (by omega))
    (hmono n (by omega))
    (by simpa only [Nat.add_sub_cancel] using hmono (n + 1) (by omega))
    hx hy hz hequiv

/-- Reciprocal ratio limit:
$$\frac{p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)}{p_{E, \ell}(n)^2} \to
  \frac{A_E(n - 1)\, A_E(n + 1)}{A_E(n)^2} \quad (\ell \to \infty).$$ -/
theorem thm_involved_inv_tendsto_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod)) :
    Tendsto
      (fun ℓ ↦
        ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) /
          (restrictedPartitionCount E f ℓ n : ℝ) ^ 2)
      atTop
      (𝓝 ((maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) /
        maxSupportCoeff E n ^ 2)) := by
  have ht := thm_involved_tendsto_ratio hf h1 hn₀ hmono hn hx hy hz hequiv
  have ha := maxSupportCoeff_pos h1 n
  have hb := maxSupportCoeff_pos h1 (n - 1)
  have hc := maxSupportCoeff_pos h1 (n + 1)
  simpa only [inv_div] using ht.inv₀ (by positivity)

/-- Subleading strict log-concavity criterion (`restrictedDiscr` form): if
$A_E(n)^2 / (A_E(n - 1)\, A_E(n + 1)) > 1$, then $\Delta_{E, \ell}(n) > 0$ for all sufficiently
large $\ell$. -/
theorem thm_involved_logConcave {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod))
    (hA : 1 < maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1))) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  have ht := thm_involved_tendsto_ratio hf h1 hn₀ hmono hn hx hy hz hequiv
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp ht).1 1 hA] with ℓ hℓ h1lt
  exact restrictedDiscr_pos_of_one_lt_ratio hf h1 hℓ (by omega) h1lt

/-- Subleading strict log-concavity criterion (`IsStrictLogConcaveAt` form). -/
theorem thm_involved_isStrictLogConcaveAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod))
    (hA : 1 < maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1))) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (thm_involved_logConcave hf h1 hn₀ hmono hn hx hy hz hequiv hA).mono
    fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-- Subleading strict log-convexity criterion (`restrictedDiscr` form): if
$A_E(n)^2 / (A_E(n - 1)\, A_E(n + 1)) < 1$, then $\Delta_{E, \ell}(n) < 0$ for all sufficiently
large $\ell$. -/
theorem thm_involved_logConvex {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod))
    (hA : maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) < 1) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  have ht := thm_involved_tendsto_ratio hf h1 hn₀ hmono hn hx hy hz hequiv
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp ht).2 1 hA] with ℓ hℓ hlt1
  exact restrictedDiscr_neg_of_ratio_lt_one hf h1 hℓ (by omega) hlt1

/-- Subleading strict log-convexity criterion (`IsStrictLogConvexAt` form). -/
theorem thm_involved_isStrictLogConvexAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hmono : ∀ m, n₀ ≤ m → maxSupportProduct E (m - 1) < maxSupportProduct E m)
    (hn : n₀ < n) {Lx Ly Lz : List ℕ}
    (hx : IsUniqueMaximizingPartition E n Lx)
    (hy : IsUniqueMaximizingPartition E (n - 1) Ly)
    (hz : IsUniqueMaximizingPartition E (n + 1) Lz)
    (hequiv :
      (fun ℓ ↦ ((Lx.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod) ^ 2)
        ~[atTop]
      (fun ℓ ↦
        (Ly.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod *
          (Lz.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod))
    (hA : maxSupportCoeff E n ^ 2 /
      (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) < 1) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (thm_involved_logConvex hf h1 hn₀ hmono hn hx hy hz hequiv hA).mono
    fun _ h ↦ restrictedDiscr_neg_iff.mp h

private lemma tendsto_kostantSum_quotient_error {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1)) :
    Tendsto
      (fun ℓ ↦
        ((restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n) ^ 2 /
          (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n - 1)) *
            ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n + 1))))
      atTop (𝓝 1) := by
  have hprev' : maxSupportProduct E ((n - 1) - 1) < maxSupportProduct E (n - 1) := by
    simpa only [show (n - 1) - 1 = n - 2 by omega] using hprev
  have hnext' : maxSupportProduct E ((n + 1) - 1) < maxSupportProduct E (n + 1) := by
    simpa only [Nat.add_sub_cancel] using hnext
  have hRn := tendsto_restrictedPartitionCount_div_maxSupportKostantSum hf h1 (by omega) hcur
  have hRprev := tendsto_restrictedPartitionCount_div_maxSupportKostantSum hf h1 (by omega) hprev'
  have hRnext := tendsto_restrictedPartitionCount_div_maxSupportKostantSum hf h1 (by omega) hnext'
  have hlim : (1 : ℝ) ^ 2 / (1 * 1) = 1 := by norm_num
  rw [← hlim]
  exact ((hRn.pow 2).div (hRprev.mul hRnext) (by norm_num)).congr (fun _ ↦ rfl)

private lemma kostantSum_quotient_error_nonneg {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) :
    0 ≤ ((restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n) ^ 2 /
      (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) / maxSupportKostantSum E f ℓ (n - 1)) *
        ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) / maxSupportKostantSum E f ℓ (n + 1))) :=
  div_nonneg (sq_nonneg _) (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (maxSupportKostantSum_pos hf h1 hℓ (n - 1)).le)
    (div_nonneg (Nat.cast_nonneg _) (maxSupportKostantSum_pos hf h1 hℓ (n + 1)).le))

private lemma ratio_eq_error_mul_kostantSum_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) :
    (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
        ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) =
      (((restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n) ^ 2 /
          (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n - 1)) *
            ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n + 1)))) *
        (maxSupportKostantSum E f ℓ n ^ 2 /
          (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1))) := by
  have hKn0 : maxSupportKostantSum E f ℓ n ≠ 0 := (maxSupportKostantSum_pos hf h1 hℓ n).ne'
  have hKp0 : maxSupportKostantSum E f ℓ (n - 1) ≠ 0 :=
    (maxSupportKostantSum_pos hf h1 hℓ (n - 1)).ne'
  have hKx0 : maxSupportKostantSum E f ℓ (n + 1) ≠ 0 :=
    (maxSupportKostantSum_pos hf h1 hℓ (n + 1)).ne'
  field_simp

/-- General subleading strict log-concavity criterion (covering non-unique maximizing partitions):
if there is a constant $c > 1$ such that eventually
$c \cdot \mathrm{maxSupportKostantSum}(E, f, \ell, n - 1)\,
\mathrm{maxSupportKostantSum}(E, f, \ell, n + 1) \le
\mathrm{maxSupportKostantSum}(E, f, \ell, n)^2$, then $\Delta_{E, \ell}(n) > 0$ for all
sufficiently large $\ell$. -/
theorem eventually_logConcave_of_kostantSum_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1))
    {c : ℝ} (hc : 1 < c)
    (hdom : ∀ᶠ ℓ in atTop,
      c * (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1)) ≤
        maxSupportKostantSum E f ℓ n ^ 2) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  have ht := tendsto_kostantSum_quotient_error hf h1 hn hprev hcur hnext
  have hc_pos : 0 < c := zero_lt_one.trans hc
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp ht).1 (1 / c) ((div_lt_one hc_pos).mpr hc), hdom] with ℓ hℓ hQ_gt hle
  have hK_den_pos :
      0 < maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1) :=
    mul_pos (maxSupportKostantSum_pos hf h1 hℓ (n - 1)) (maxSupportKostantSum_pos hf h1 hℓ (n + 1))
  have hK_le : c ≤ maxSupportKostantSum E f ℓ n ^ 2 /
      (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1)) :=
    (le_div_iff₀ hK_den_pos).mpr hle
  refine restrictedDiscr_pos_of_one_lt_ratio hf h1 hℓ (by omega) ?_
  rw [ratio_eq_error_mul_kostantSum_ratio hf h1 hℓ]
  calc (1 : ℝ) = (1 / c) * c := by field_simp
    _ < (((restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n) ^ 2 /
          (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n - 1)) *
            ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n + 1)))) * c :=
        mul_lt_mul_of_pos_right hQ_gt hc_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left hK_le (kostantSum_quotient_error_nonneg hf h1 hℓ)

/-- General subleading strict log-concavity criterion (`IsStrictLogConcaveAt` form). -/
theorem eventually_isStrictLogConcaveAt_of_kostantSum_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1))
    {c : ℝ} (hc : 1 < c)
    (hdom : ∀ᶠ ℓ in atTop,
      c * (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1)) ≤
        maxSupportKostantSum E f ℓ n ^ 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_logConcave_of_kostantSum_ratio hf h1 hn hprev hcur hnext hc hdom).mono
    fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-- General subleading strict log-convexity criterion (covering non-unique maximizing partitions):
if there is a constant $c < 1$ such that eventually
$\mathrm{maxSupportKostantSum}(E, f, \ell, n)^2 \le c \cdot
\mathrm{maxSupportKostantSum}(E, f, \ell, n - 1)\,
\mathrm{maxSupportKostantSum}(E, f, \ell, n + 1)$, then $\Delta_{E, \ell}(n) < 0$ for all
sufficiently large $\ell$. -/
theorem eventually_logConvex_of_kostantSum_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1))
    {c : ℝ} (hc : c < 1)
    (hdom : ∀ᶠ ℓ in atTop,
      maxSupportKostantSum E f ℓ n ^ 2 ≤
        c * (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1))) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  have hc_pos : 0 < c := by
    obtain ⟨N, hN1, hNdom⟩ := (eventually_ge_atTop 1 |>.and hdom).exists
    have hKn_pos := maxSupportKostantSum_pos hf h1 hN1 n
    have hprod_pos := mul_pos (maxSupportKostantSum_pos hf h1 hN1 (n - 1))
      (maxSupportKostantSum_pos hf h1 hN1 (n + 1))
    nlinarith [sq_pos_of_pos hKn_pos]
  have ht := tendsto_kostantSum_quotient_error hf h1 hn hprev hcur hnext
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp ht).2 (1 / c) ((one_lt_div hc_pos).mpr hc), hdom] with ℓ hℓ hQ_lt hle
  have hK_den_pos :
      0 < maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1) :=
    mul_pos (maxSupportKostantSum_pos hf h1 hℓ (n - 1)) (maxSupportKostantSum_pos hf h1 hℓ (n + 1))
  have hK_le : maxSupportKostantSum E f ℓ n ^ 2 /
      (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1)) ≤ c :=
    (div_le_iff₀ hK_den_pos).mpr hle
  refine restrictedDiscr_neg_of_ratio_lt_one hf h1 hℓ (by omega) ?_
  rw [ratio_eq_error_mul_kostantSum_ratio hf h1 hℓ]
  calc _ ≤ (((restrictedPartitionCount E f ℓ n : ℝ) / maxSupportKostantSum E f ℓ n) ^ 2 /
          (((restrictedPartitionCount E f ℓ (n - 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n - 1)) *
            ((restrictedPartitionCount E f ℓ (n + 1) : ℝ) /
              maxSupportKostantSum E f ℓ (n + 1)))) * c :=
        mul_le_mul_of_nonneg_left hK_le (kostantSum_quotient_error_nonneg hf h1 hℓ)
    _ < (1 / c) * c := mul_lt_mul_of_pos_right hQ_lt hc_pos
    _ = 1 := by field_simp

/-- General subleading strict log-convexity criterion (`IsStrictLogConvexAt` form). -/
theorem eventually_isStrictLogConvexAt_of_kostantSum_ratio {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 2 ≤ n)
    (hprev : maxSupportProduct E (n - 2) < maxSupportProduct E (n - 1))
    (hcur : maxSupportProduct E (n - 1) < maxSupportProduct E n)
    (hnext : maxSupportProduct E n < maxSupportProduct E (n + 1))
    {c : ℝ} (hc : c < 1)
    (hdom : ∀ᶠ ℓ in atTop,
      maxSupportKostantSum E f ℓ n ^ 2 ≤
        c * (maxSupportKostantSum E f ℓ (n - 1) * maxSupportKostantSum E f ℓ (n + 1))) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_logConvex_of_kostantSum_ratio hf h1 hn hprev hcur hnext hc hdom).mono
    fun _ h ↦ restrictedDiscr_neg_iff.mp h

end Papers.arxiv_2509_11246
