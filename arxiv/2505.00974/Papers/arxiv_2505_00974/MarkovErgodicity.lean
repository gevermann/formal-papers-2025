module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Finite Ergodic Markov Chains, Theorem 1, and Mixing Time Equivalence

This module formalizes the first half of Section II-B (`\label{sec:MCMT}`, lines 226–251) of
`arXiv:2505.00974v1`: finite-state Markov chain ergodicity, **Theorem 1** (`\label{thm:fundthm}`,
uniqueness and strict positivity of the stationary distribution together with total-variation and
pointwise convergence from every initial distribution), and the equivalence between the worst-case
$\sup_{\mu_0} \min_t$ mixing time and `Matrix.mixingTime`.

## Main declarations

* `Papers.«arxiv-2505.00974».IsErgodicChain`,
  `Papers.«arxiv-2505.00974».isErgodicChain_iff_isPrimitive`,
  `Papers.«arxiv-2505.00974».existsUnique_stationary_probDist_of_isIrreducible`,
  `Papers.«arxiv-2505.00974».stationary_pos_of_isIrreducible`,
  `Papers.«arxiv-2505.00974».IsErgodicChain.existsUnique_stationary_and_tendsto`: finite
  Markov chain ergodicity and **Theorem 1**.
* `Papers.«arxiv-2505.00974».initMixingTime`,
  `Papers.«arxiv-2505.00974».supInitMixingTime`,
  `Papers.«arxiv-2505.00974».supInitMixingTime_eq_mixingTime`,
  `Papers.«arxiv-2505.00974».tvMixingTime`,
  `Papers.«arxiv-2505.00974».tvMixingTime_le_mixingTime`: initial-state and worst-case
  $\epsilon$-mixing times and standard total-variation mixing time
  $T_{\mathrm{mix}} = T_{\mathrm{mix}}(1/4)$.

## Source correspondence

* `main.tex` (Section II-B `\label{sec:MCMT}`, lines 226–251,
  Theorem 1 `\label{thm:fundthm}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. Ergodic Markov Chains and Theorem 1 -/

section Ergodicity

variable {Ω : Type*} [Fintype Ω]

/-- For a row-stochastic matrix $P$, any positive left Perron eigenvector has eigenvalue $1$. -/
private lemma perron_root_eq_one_of_isStochasticMatrix [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {r : ℝ} {v : Ω → ℝ} (hv : ∀ s, 0 < v s) (hvP : v ᵥ* P = r • v) :
    r = 1 := by
  have hsum_v : 0 < ∑ s : Ω, v s := Finset.sum_pos (fun s _ ↦ hv s) Finset.univ_nonempty
  have h1 : ∑ s₂ : Ω, (v ᵥ* P) s₂ = ∑ s₁ : Ω, v s₁ := by
    simp only [vecMul, dotProduct]; rw [Finset.sum_comm]
    calc ∑ s₁ : Ω, ∑ s₂ : Ω, v s₁ * P s₁ s₂
        = ∑ s₁ : Ω, v s₁ * ∑ s₂ : Ω, P s₁ s₂ :=
          Finset.sum_congr rfl fun s₁ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ s₁ : Ω, v s₁ :=
          Finset.sum_congr rfl fun s₁ _ ↦ by rw [hP.row_sum s₁, mul_one]
  have h2 : ∑ s₂ : Ω, (v ᵥ* P) s₂ = r * ∑ s₂ : Ω, v s₂ := by
    rw [hvP]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_right_cancel₀ hsum_v.ne' (by linarith)

/-- Every irreducible row-stochastic matrix on a nonempty finite state space admits a unique
stationary probability distribution, and all of its coordinates are strictly positive. -/
theorem existsUnique_stationary_probDist_of_isIrreducible [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! μ : Ω → ℝ, IsProbDist μ ∧ IsStationaryMeasure P μ := by
  obtain ⟨r, _, v, hv, hPv⟩ := hIrr.transpose.exists_mulVec_eq_smul
  have hvP : v ᵥ* P = r • v := by simpa only [mulVec_transpose] using hPv
  have hr1 : r = 1 := perron_root_eq_one_of_isStochasticMatrix hP hv hvP
  rw [hr1, one_smul] at hvP hPv
  have hsum_v : 0 < ∑ s : Ω, v s := Finset.sum_pos (fun s _ ↦ hv s) Finset.univ_nonempty
  set μ : Ω → ℝ := (∑ s : Ω, v s)⁻¹ • v
  have hμ_pos : ∀ s : Ω, 0 < μ s := fun s ↦ mul_pos (inv_pos.mpr hsum_v) (hv s)
  have hμ_prob : IsProbDist μ := by
    refine ⟨fun s ↦ (hμ_pos s).le, ?_⟩
    simp only [μ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_v.ne'
  have hμ_stat : IsStationaryMeasure P μ := by
    rw [isStationaryMeasure_iff]; simp only [μ, smul_vecMul, hvP]
  refine ⟨μ, ⟨hμ_prob, hμ_stat⟩, ?_⟩
  rintro ν ⟨hν_prob, hν_stat⟩
  have hPμ : Pᵀ *ᵥ μ = (1 : ℝ) • μ := by rw [mulVec_transpose, one_smul]; exact hμ_stat
  have hPν : Pᵀ *ᵥ ν = (1 : ℝ) • ν := by rw [mulVec_transpose, one_smul]; exact hν_stat
  have hν0 : ν ≠ 0 := fun h0 ↦ by have hsum := hν_prob.sum_eq_one; simp [h0] at hsum
  obtain ⟨c, _, rfl⟩ :=
    hIrr.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hμ_pos hPμ hν_prob.nonneg hν0 hPν
  have hc1 : c = 1 := by
    have hsum := hν_prob.sum_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hμ_prob.sum_eq_one, mul_one] at hsum
    exact hsum
  rw [hc1, one_smul]

/-- Every stationary probability distribution of an irreducible matrix on a finite state space is
strictly positive at every state. -/
theorem stationary_pos_of_isIrreducible {P : Matrix Ω Ω ℝ} (hIrr : P.IsIrreducible)
    {μ : Ω → ℝ} (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ) (s : Ω) :
    0 < μ s := by
  have hμ0 : μ ≠ 0 := fun h0 ↦ by have hsum := hμ_prob.sum_eq_one; simp [h0] at hsum
  have hPμ : Pᵀ *ᵥ μ = (1 : ℝ) • μ := by rw [mulVec_transpose, one_smul]; exact hμ_stat
  exact hIrr.transpose.pos_of_mulVec_eq_smul hμ_prob.nonneg hμ0 hPμ s

/-- Pointwise coordinate difference is bounded by twice the total-variation distance. -/
theorem abs_apply_sub_le_two_mul_tvDistVec (μ ν : Ω → ℝ) (s : Ω) :
    |μ s - ν s| ≤ 2 * tvDistVec μ ν := by
  rw [tvDistVec_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (μ x - ν x)) (Finset.mem_univ s)

variable [DecidableEq Ω]

/-- A transition matrix $P$ on a finite state space $\Omega$ is *ergodic* if its entries are
nonnegative, it is irreducible (for all $s_1, s_2 \in \Omega$, there exists $t \ge 0$ such that
$P^t(s_1, s_2) > 0$), and it is aperiodic (for all $s \in \Omega$, the greatest common divisor of
$\{t \ge 1 : P^t(s, s) > 0\}$ equals $1$). -/
def IsErgodicChain (P : Matrix Ω Ω ℝ) : Prop :=
  (∀ s₁ s₂ : Ω, 0 ≤ P s₁ s₂) ∧
    (∀ s₁ s₂ : Ω, ∃ t : ℕ, 0 < (P ^ t) s₁ s₂) ∧
    (∀ s : Ω, Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s s} = 1)

/-- Definitional unfolding of `IsErgodicChain`. -/
theorem isErgodicChain_def (P : Matrix Ω Ω ℝ) :
    IsErgodicChain P =
      ((∀ s₁ s₂ : Ω, 0 ≤ P s₁ s₂) ∧
        (∀ s₁ s₂ : Ω, ∃ t : ℕ, 0 < (P ^ t) s₁ s₂) ∧
        (∀ s : Ω, Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s s} = 1)) := by rfl

/-- Characterization of `IsErgodicChain` by nonnegativity, reachability, and unit return-time
greatest common divisor. -/
@[simp, grind =]
theorem isErgodicChain_iff (P : Matrix Ω Ω ℝ) :
    IsErgodicChain P ↔
      (∀ s₁ s₂ : Ω, 0 ≤ P s₁ s₂) ∧
        (∀ s₁ s₂ : Ω, ∃ t : ℕ, 0 < (P ^ t) s₁ s₂) ∧
        (∀ s : Ω, Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s s} = 1) := by exact Iff.rfl

/-- Entrywise nonnegativity of an ergodic transition matrix. -/
theorem IsErgodicChain.nonneg {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) (s₁ s₂ : Ω) :
    0 ≤ P s₁ s₂ := hP.1 s₁ s₂

/-- Reachability between any pair of states in an ergodic transition matrix. -/
theorem IsErgodicChain.exists_pow_nonneg_pos {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P)
    (s₁ s₂ : Ω) : ∃ t : ℕ, 0 < (P ^ t) s₁ s₂ := hP.2.1 s₁ s₂

/-- Every state in an ergodic transition matrix has return-time set gcd equal to $1$. -/
theorem IsErgodicChain.setGcd_eq_one {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) (s : Ω) :
    Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s s} = 1 := hP.2.2 s

/-- Every state in an ergodic transition matrix has `Matrix.statePeriod` equal to $1$. -/
theorem IsErgodicChain.statePeriod_eq_one {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) (s : Ω) :
    statePeriod P s = 1 := hP.2.2 s

/-- Every ergodic transition matrix is irreducible in the sense of `Matrix.IsIrreducible`. -/
theorem IsErgodicChain.isIrreducible {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) :
    P.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos hP.nonneg]
  intro s₁ s₂
  by_cases hs : s₁ = s₂
  · subst hs
    have hgcd : Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s₁ s₁} = 1 := hP.setGcd_eq_one s₁
    have hne : {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s₁ s₁}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      have h0 : Nat.setGcd {t : ℕ | 1 ≤ t ∧ 0 < (P ^ t) s₁ s₁} = 0 :=
        Nat.setGcd_eq_zero_iff.mpr (hempty ▸ Set.empty_subset _)
      exact Nat.zero_ne_one (h0.symm.trans hgcd)
    obtain ⟨t, ht1, htpos⟩ := hne
    exact ⟨t, ht1, htpos⟩
  · obtain ⟨t, ht⟩ := hP.exists_pow_nonneg_pos s₁ s₂
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [hs] at ht
    · exact ⟨t, htpos, ht⟩

/-- Every ergodic transition matrix on a nonempty finite state space has `matrixPeriod P = 1`. -/
theorem IsErgodicChain.matrixPeriod_eq_one [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsErgodicChain P) : matrixPeriod P = 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty Ω›
  rw [matrixPeriod_eq_statePeriod hP.isIrreducible s₀, hP.statePeriod_eq_one s₀]

/-- Every ergodic transition matrix on a nonempty finite state space is aperiodic. -/
theorem IsErgodicChain.isAperiodic [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) :
    P.IsAperiodic :=
  (isAperiodic_iff_matrixPeriod_eq_one hP.isIrreducible).mpr hP.matrixPeriod_eq_one

/-- Every ergodic transition matrix on a nonempty finite state space is primitive. -/
theorem IsErgodicChain.isPrimitive [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsErgodicChain P) :
    P.IsPrimitive :=
  (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hP.isIrreducible, hP.isAperiodic⟩

/-- On a nonempty finite state space, `IsErgodicChain` is equivalent to `Matrix.IsPrimitive`. -/
theorem isErgodicChain_iff_isPrimitive [Nonempty Ω] {P : Matrix Ω Ω ℝ} :
    IsErgodicChain P ↔ P.IsPrimitive := by
  refine ⟨IsErgodicChain.isPrimitive, fun hPrim ↦ ?_⟩
  have hIrr : P.IsIrreducible := hPrim.isIrreducible
  have hAp : P.IsAperiodic := ((isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hPrim).2
  have hper : matrixPeriod P = 1 := (isAperiodic_iff_matrixPeriod_eq_one hIrr).mp hAp
  refine ⟨hPrim.nonneg, fun s₁ s₂ ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨t, _, ht⟩ := hIrr.hasAccess s₁ s₂
    exact ⟨t, ht⟩
  · rw [← statePeriod_def, ← matrixPeriod_eq_statePeriod hIrr s, hper]

/-- For a row-stochastic ergodic Markov chain $P$ with stationary probability distribution $\mu$,
the $t$-step distribution $\mu_0 P^t$ from any initial probability distribution $\mu_0$ converges
in total variation distance to $\mu$ as $t \to \infty$. -/
theorem IsErgodicChain.tendsto_tvDistVec_vecMul_pow {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ)
    {μ₀ : Ω → ℝ} (hμ₀ : IsProbDist μ₀) :
    Tendsto (fun t : ℕ ↦ tvDistVec (μ₀ ᵥ* P ^ t) μ) atTop (𝓝 0) := by
  have : Nonempty Ω := hμ_prob.nonempty
  exact squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ tvDistVec_vecMul_pow_le_maxTvDist P μ t hμ₀)
    (hErg.isPrimitive.tendsto_maxTvDist hP hμ_stat hμ_prob)

/-- For a row-stochastic ergodic Markov chain $P$ with stationary probability distribution $\mu$,
the $t$-step distribution $\mu_0 P^t$ from any initial probability distribution $\mu_0$ converges
pointwise to $\mu$ at every state $s \in \Omega$ as $t \to \infty$. -/
theorem IsErgodicChain.tendsto_vecMul_pow_apply {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ)
    {μ₀ : Ω → ℝ} (hμ₀ : IsProbDist μ₀) (s : Ω) :
    Tendsto (fun t : ℕ ↦ (μ₀ ᵥ* P ^ t) s) atTop (𝓝 (μ s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℕ ↦ 2 * tvDistVec (μ₀ ᵥ* P ^ t) μ) atTop (𝓝 0) := by
    simpa using (hErg.tendsto_tvDistVec_vecMul_pow hP hμ_prob hμ_stat hμ₀).const_mul 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_apply_sub_le_two_mul_tvDistVec (μ₀ ᵥ* P ^ t) μ s

/-- **Theorem 1 (`\label{thm:fundthm}`, Levin–Peres Corollary 1.17 & Theorem 4.9)**: an ergodic
row-stochastic Markov chain $P$ on a nonempty finite state space $\Omega$ possesses a unique
stationary probability distribution $\mu$ (strictly positive everywhere), and for every initial
probability distribution $\mu_0$, $\mu_0 P^t$ converges to $\mu$ in total variation and pointwise
at every state $s \in \Omega$ as $t \to \infty$. -/
theorem IsErgodicChain.existsUnique_stationary_and_tendsto [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) :
    (∃! μ : Ω → ℝ, IsProbDist μ ∧ IsStationaryMeasure P μ) ∧
      ∀ μ : Ω → ℝ, IsProbDist μ → IsStationaryMeasure P μ →
        (∀ s : Ω, 0 < μ s) ∧
          ∀ μ₀ : Ω → ℝ, IsProbDist μ₀ →
            Tendsto (fun t : ℕ ↦ tvDistVec (μ₀ ᵥ* P ^ t) μ) atTop (𝓝 0) ∧
              ∀ s : Ω, Tendsto (fun t : ℕ ↦ (μ₀ ᵥ* P ^ t) s) atTop (𝓝 (μ s)) :=
  ⟨existsUnique_stationary_probDist_of_isIrreducible hP hErg.isIrreducible,
    fun _ hμ_prob hμ_stat ↦
      ⟨stationary_pos_of_isIrreducible hErg.isIrreducible hμ_prob hμ_stat,
        fun _ hμ₀ ↦
          ⟨hErg.tendsto_tvDistVec_vecMul_pow hP hμ_prob hμ_stat hμ₀,
            hErg.tendsto_vecMul_pow_apply hP hμ_prob hμ_stat hμ₀⟩⟩⟩

end Ergodicity

/-! ### 2. Initial-State Mixing Time, Worst-Case Mixing Time, and $T_{\mathrm{mix}}$ -/

section MixingTime

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Initial-distribution $\epsilon$-mixing time
$\min\{t \ge 0 : \|\mu_0 P^t - \mu\|_{\mathrm{TV}} \le \epsilon\}$ from a fixed initial
distribution $\mu_0$. -/
def initMixingTime (P : Matrix Ω Ω ℝ) (μ μ₀ : Ω → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | tvDistVec (μ₀ ᵥ* P ^ t) μ ≤ ε}

/-- Definitional unfolding of `initMixingTime`. -/
theorem initMixingTime_def (P : Matrix Ω Ω ℝ) (μ μ₀ : Ω → ℝ) (ε : ℝ) :
    initMixingTime P μ μ₀ ε = sInf {t : ℕ | tvDistVec (μ₀ ᵥ* P ^ t) μ ≤ ε} := by rfl

/-- Worst-case $\epsilon$-mixing time defined as the supremum over initial probability
distributions:
$T_{\mathrm{mix}}(\epsilon) = \sup_{\mu_0} \min\{t \ge 0 : \|\mu_0 P^t - \mu\|_{\mathrm{TV}}
\le \epsilon\}$. -/
def supInitMixingTime (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) (ε : ℝ) : ℕ :=
  sSup {t : ℕ | ∃ μ₀ : Ω → ℝ, IsProbDist μ₀ ∧ t = initMixingTime P μ μ₀ ε}

/-- Definitional unfolding of `supInitMixingTime`. -/
theorem supInitMixingTime_def (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) (ε : ℝ) :
    supInitMixingTime P μ ε =
      sSup {t : ℕ | ∃ μ₀ : Ω → ℝ, IsProbDist μ₀ ∧ t = initMixingTime P μ μ₀ ε} := by rfl

/-- Standard total variation mixing time $T_{\mathrm{mix}} := T_{\mathrm{mix}}(1/4)$. -/
def tvMixingTime (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) : ℕ :=
  P.mixingTime μ (1 / 4)

/-- Definitional unfolding of `tvMixingTime`. -/
theorem tvMixingTime_def (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) :
    tvMixingTime P μ = P.mixingTime μ (1 / 4) := by rfl

/-- For any initial probability distribution $\mu_0$, if `P.maxTvDist μ t ≤ ε`, then
`initMixingTime P μ μ₀ ε ≤ t`. -/
theorem initMixingTime_le_of_maxTvDist_le {P : Matrix Ω Ω ℝ} {μ μ₀ : Ω → ℝ} (hμ₀ : IsProbDist μ₀)
    {ε : ℝ} {t : ℕ} (ht : P.maxTvDist μ t ≤ ε) :
    initMixingTime P μ μ₀ ε ≤ t :=
  Nat.sInf_le ((tvDistVec_vecMul_pow_le_maxTvDist P μ t hμ₀).trans ht)

/-- When `∃ t, P.maxTvDist μ t ≤ ε`, every initial probability distribution $\mu_0$ has
`initMixingTime P μ μ₀ ε ≤ P.mixingTime μ ε`. -/
theorem initMixingTime_le_mixingTime {P : Matrix Ω Ω ℝ} {μ μ₀ : Ω → ℝ} (hμ₀ : IsProbDist μ₀)
    {ε : ℝ} (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ ε) :
    initMixingTime P μ μ₀ ε ≤ P.mixingTime μ ε :=
  initMixingTime_le_of_maxTvDist_le hμ₀ (maxTvDist_mixingTime_le hex)

/-- Equivalence of the paper's $\sup_{\mu_0} \min_t$ definition `supInitMixingTime` and the
$\min_t \sup_{\mu_0}$ definition `Matrix.mixingTime` for any row-stochastic matrix $P$ with
stationary measure $\mu$ on a nonempty finite state space whenever mixing to threshold $\epsilon$
is achieved at some finite time. -/
theorem supInitMixingTime_eq_mixingTime [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {μ : Ω → ℝ} (hμ : IsStationaryMeasure P μ) {ε : ℝ}
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ ε) :
    supInitMixingTime P μ ε = P.mixingTime μ ε := by
  set T := P.mixingTime μ ε
  set A : Set ℕ := {t : ℕ | ∃ μ₀ : Ω → ℝ, IsProbDist μ₀ ∧ t = initMixingTime P μ μ₀ ε}
  have hbdd : BddAbove A := ⟨T, fun _ ⟨_, hμ₀, ht⟩ ↦ ht ▸ initMixingTime_le_mixingTime hμ₀ hex⟩
  have hle : supInitMixingTime P μ ε ≤ T := by
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    have hne : A.Nonempty := ⟨initMixingTime P μ (Pi.single x₀ 1) ε,
      Pi.single x₀ 1, isProbDist_pi_single x₀, rfl⟩
    exact csSup_le hne fun _ ⟨_, hμ₀, ht⟩ ↦ ht ▸ initMixingTime_le_mixingTime hμ₀ hex
  refine le_antisymm hle ?_
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · rw [hT0]; exact Nat.zero_le _
  · have hnot : ¬ P.maxTvDist μ (T - 1) ≤ ε :=
      Nat.notMem_of_lt_sInf (Nat.sub_lt hTpos Nat.one_pos)
    have hgt : ε < P.maxTvDist μ (T - 1) := not_le.mp hnot
    rw [maxTvDist_eq_sup', lt_sup'_iff] at hgt
    obtain ⟨x₀, _, hx₀⟩ := hgt
    set μ₀ : Ω → ℝ := Pi.single x₀ 1
    have hμ₀ : IsProbDist μ₀ := isProbDist_pi_single x₀
    have hdirac (s : ℕ) : μ₀ ᵥ* P ^ s = (P ^ s) x₀ := by
      ext y; simp [μ₀, vecMul, dotProduct, Pi.single_apply]
    have hinit_ge : T ≤ initMixingTime P μ μ₀ ε := by
      have hT_mem : T ∈ {t : ℕ | tvDistVec (μ₀ ᵥ* P ^ t) μ ≤ ε} :=
        (tvDistVec_vecMul_pow_le_maxTvDist P μ T hμ₀).trans (maxTvDist_mixingTime_le hex)
      refine le_csInf ⟨T, hT_mem⟩ fun s hs ↦ ?_
      by_contra! hlt
      have hs_le : s ≤ T - 1 := Nat.le_sub_one_of_lt hlt
      have hant : tvDistVec (μ₀ ᵥ* P ^ (T - 1)) μ ≤ tvDistVec (μ₀ ᵥ* P ^ s) μ :=
        hP.tvDistVec_vecMul_pow_antitone hμ μ₀ hs_le
      rw [hdirac (T - 1)] at hant
      linarith [show tvDistVec (μ₀ ᵥ* P ^ s) μ ≤ ε from hs]
    exact hinit_ge.trans (le_csSup hbdd ⟨μ₀, hμ₀, rfl⟩)

/-- For an ergodic row-stochastic Markov chain $P$ with stationary probability distribution $\mu$
and any $\epsilon > 0$, `supInitMixingTime P μ ε = P.mixingTime μ ε`. -/
theorem IsErgodicChain.supInitMixingTime_eq_mixingTime {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ) {ε : ℝ} (hε : 0 < ε) :
    supInitMixingTime P μ ε = P.mixingTime μ ε := by
  have : Nonempty Ω := hμ_prob.nonempty
  obtain ⟨t, ht⟩ :=
    hErg.isPrimitive.exists_forall_tvDistVec_vecMul_pow_le hP hμ_stat hμ_prob hε
  exact Papers.arxiv_2505_00974.supInitMixingTime_eq_mixingTime hP hμ_stat
    ⟨t, maxTvDist_le_of_forall hε.le ht⟩

/-- Monotonicity of `Matrix.mixingTime`: smaller error tolerance $\epsilon_1 \le \epsilon_2$
requires a larger or equal mixing time. -/
private lemma mixingTime_anti {P : Matrix Ω Ω ℝ} {μ : Ω → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ ε₁) :
    P.mixingTime μ ε₂ ≤ P.mixingTime μ ε₁ :=
  Nat.sInf_le ((maxTvDist_mixingTime_le hex).trans hε)

/-- The standard total variation mixing time $T_{\mathrm{mix}} = T_{\mathrm{mix}}(1/4)$ is a lower
bound for $T_{\mathrm{mix}}(\epsilon)$ for every $\epsilon \le 1/4$ whenever mixing to $\epsilon$
is achieved. -/
theorem tvMixingTime_le_mixingTime {P : Matrix Ω Ω ℝ} {μ : Ω → ℝ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ ε) :
    tvMixingTime P μ ≤ P.mixingTime μ ε :=
  mixingTime_anti hε hex

/-- For an ergodic row-stochastic Markov chain $P$ with stationary probability distribution $\mu$,
$T_{\mathrm{mix}} \le T_{\mathrm{mix}}(\epsilon)$ for all $0 < \epsilon \le 1/4$. -/
theorem IsErgodicChain.tvMixingTime_le_mixingTime {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    tvMixingTime P μ ≤ P.mixingTime μ ε := by
  have : Nonempty Ω := hμ_prob.nonempty
  obtain ⟨t, ht⟩ :=
    hErg.isPrimitive.exists_forall_tvDistVec_vecMul_pow_le hP hμ_stat hμ_prob hε0
  exact Papers.arxiv_2505_00974.tvMixingTime_le_mixingTime hε
    ⟨t, maxTvDist_le_of_forall hε0.le ht⟩

end MixingTime

end Papers.arxiv_2505_00974
