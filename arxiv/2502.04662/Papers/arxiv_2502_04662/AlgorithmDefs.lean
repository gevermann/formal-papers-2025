module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_04662.SteadyState

/-!
# Mixing Times, RUMEM Estimator, and Robust-TD Algorithm Definitions

This module defines the Markov chain mixing time, the `RUMEM` (Robust Univariate Mean Estimator for
Markovian Data) estimator and its hyperparameter schedule, the operator mixing time, and the
`Robust-TD` algorithm with dynamic reward-feature thresholding of Sreejeet Maity and Aritra Mitra,
*Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`).

## Main declarations

- `Papers.arxiv_2502_04662.markovMixingTimeEta`, `Papers.arxiv_2502_04662.markovMixingTime`:
  total-variation mixing time $\tau_{\mathrm{mix}}(\eta)$ and $\tau_{\mathrm{mix}} =
  \tau_{\mathrm{mix}}(1/4)$ built on `ProbabilityTheory.mixingDist`.
- `Papers.arxiv_2502_04662.rumemGap`, `Papers.arxiv_2502_04662.rumemSubsampleCount`,
  `Papers.arxiv_2502_04662.rumemEffectiveCorruption`,
  `Papers.arxiv_2502_04662.rumemBucketCount`, `Papers.arxiv_2502_04662.rumemWithParams`,
  `Papers.arxiv_2502_04662.rumem`:
  subsampled median-of-means estimator `RUMEM` and its parameter choices.
- `Papers.arxiv_2502_04662.condExpectedTDMatrix`,
  `Papers.arxiv_2502_04662.operatorMixingTime`,
  `Papers.arxiv_2502_04662.combinedMixingTime`:
  conditional expected TD operator, operator mixing time $\tau'_{\mathrm{mix}}(\eta)$, and combined
  mixing time $\bar{\tau}_{\mathrm{mix}} = \max\{\tau', \tau_{\mathrm{mix}}\}$.
- `Papers.arxiv_2502_04662.noiseScale`, `Papers.arxiv_2502_04662.instanceScale`,
  `Papers.arxiv_2502_04662.robustTDThreshold`, `Papers.arxiv_2502_04662.rawRobustRewardVec`,
  `Papers.arxiv_2502_04662.robustRewardVec`, `Papers.arxiv_2502_04662.robustTDDirection`,
  `Papers.arxiv_2502_04662.robustTDIter`:
  `Robust-TD` dynamic thresholding and parameter update recursion.

## Source correspondence

- `\label{eqn:mix1}` (`Main.tex:294–297`):
  `markovMixingTimeEta`, `markovMixingTime`, `markovMixingTimeEta_eq_mixingTime`.
- `\label{sec:RobustMeanEst}`, `\label{eqn:paramchoices}` (`Main.tex:300–314`):
  `rumemGap`, `rumemSubsampleCount`, `rumemEffectiveCorruption`, `rumemBucketCount`,
  `rumemWithParams`, `rumem`.
- `\label{algo:algoRobustTD}`, `\label{eqn:threshold}`
  (`Main.tex:323–364`):
  `noiseScale`, `robustTDThreshold`, `rawRobustRewardVec`, `robustRewardVec`,
  `robustTDDirection`, `robustTDIter`.
- `\label{def:mix}`, `\label{thm:main_result}` (`Main.tex:370–385`):
  `condExpectedTDMatrix`, `operatorMixingTime`, `combinedMixingTime`, `instanceScale`,
  `problemComplexityG`, `robustTDStepSize`, `robustTDBurnIn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology
open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Total-Variation Mixing Time -/

section MarkovMixingTime

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Positive-lag total-variation mixing time
$\tau_{\mathrm{mix}}(\eta) = \inf\{t \ge 1 : d_{\mathrm{mix}}(t) \le \eta\}$, where
$d_{\mathrm{mix}}(t)$ is `ProbabilityTheory.mixingDist P π t`. Requiring $t \ge 1$ matches the
positive subsampling gap convention ($\tau = 1$ for i.i.d. data) even when $|S| = 1$, and agrees
with `ProbabilityTheory.mixingTime P π η` on every nontrivial state space when $\eta < 1/2$. -/
noncomputable def markovMixingTimeEta (P : Matrix S S ℝ) (π : S → ℝ) (η : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ mixingDist P π t ≤ η}

lemma markovMixingTimeEta_def (P : Matrix S S ℝ) (π : S → ℝ) (η : ℝ) :
    markovMixingTimeEta P π η = sInf {t : ℕ | 1 ≤ t ∧ mixingDist P π t ≤ η} := by
  rfl

/-- Canonical quarter-TV mixing time $\tau_{\mathrm{mix}} = \tau_{\mathrm{mix}}(1/4)$. -/
noncomputable def markovMixingTime (P : Matrix S S ℝ) (π : S → ℝ) : ℕ :=
  markovMixingTimeEta P π (1 / 4)

lemma markovMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) :
    markovMixingTime P π = markovMixingTimeEta P π (1 / 4) := by
  rfl

/-- Whenever an admissible mixing horizon $t \ge 1$ exists, `markovMixingTimeEta P π η` is at
least $1$ and achieves `mixingDist P π (markovMixingTimeEta P π η) ≤ η`. -/
theorem markovMixingTimeEta_spec {P : Matrix S S ℝ} {π : S → ℝ} {η : ℝ}
    (h : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ η) :
    1 ≤ markovMixingTimeEta P π η ∧ mixingDist P π (markovMixingTimeEta P π η) ≤ η := by
  rw [markovMixingTimeEta_def]
  exact Nat.sInf_mem (show {t : ℕ | 1 ≤ t ∧ mixingDist P π t ≤ η}.Nonempty from h)

/-- Upper bound `markovMixingTimeEta P π η ≤ t` for any $t \ge 1$ with `mixingDist P π t ≤ η`. -/
theorem markovMixingTimeEta_le {P : Matrix S S ℝ} {π : S → ℝ} {η : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hmix : mixingDist P π t ≤ η) :
    markovMixingTimeEta P π η ≤ t := by
  rw [markovMixingTimeEta_def]
  exact Nat.sInf_le ⟨ht, hmix⟩

/-- On any nontrivial finite state space (`Nontrivial S`), `mixingDist P π 0 ≥ 1/2` for any
probability distribution `π`, so `markovMixingTimeEta P π η` coincides with
`ProbabilityTheory.mixingTime P π η` whenever `η < 1 / 2`. -/
theorem markovMixingTimeEta_eq_mixingTime [Nontrivial S] (P : Matrix S S ℝ) {π : S → ℝ}
    (hπ : IsProbDist π) {η : ℝ} (hη : η < 1 / 2) :
    markovMixingTimeEta P π η = mixingTime P π η := by
  rw [markovMixingTimeEta_def, mixingTime_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra ht0
  have ht : t = 0 := by omega
  subst ht
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  have hsum_le : π s₁ + π s₂ ≤ 1 := by
    calc
      π s₁ + π s₂ = ∑ s ∈ ({s₁, s₂} : Finset S), π s := (Finset.sum_pair hne).symm
      _ ≤ ∑ s ∈ (univ : Finset S), π s :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ ↦ hπ.nonneg s
      _ = 1 := hπ.sum_eq_one
  have hmin : π s₁ ≤ 1 / 2 ∨ π s₂ ≤ 1 / 2 := by
    by_contra! hgt
    linarith
  have hex : ∃ s : S, π s ≤ 1 / 2 := hmin.elim (fun h1 ↦ ⟨s₁, h1⟩) (fun h2 ↦ ⟨s₂, h2⟩)
  obtain ⟨s, hs⟩ := hex
  have htv : 1 - π s ≤ tvDistVec (fun y ↦ (P ^ 0) s y) π := by
    have hprob_dirac : IsProbDist (fun y : S ↦ (P ^ 0) s y) :=
      ⟨fun y ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num, by simp [Matrix.one_apply]⟩
    rw [tvDistVec_eq_one_sub_sum_min hprob_dirac.sum_eq_one hπ.sum_eq_one]
    have hsum_min : ∑ y : S, min ((P ^ 0) s y) (π y) ≤ π s := by
      calc
        ∑ y : S, min ((P ^ 0) s y) (π y)
          = ∑ y : S, if s = y then min 1 (π y) else 0 := by
            refine sum_congr rfl fun y _ ↦ ?_
            simp only [pow_zero, Matrix.one_apply]
            split_ifs with hsy
            · rfl
            · exact min_eq_left (hπ.nonneg y)
        _ = min 1 (π s) := by simp
        _ ≤ π s := min_le_right 1 (π s)
    linarith
  have h0 : 1 / 2 ≤ mixingDist P π 0 := by
    calc
      (1 / 2 : ℝ) ≤ 1 - π s := by linarith
      _ ≤ tvDistVec (fun y ↦ (P ^ 0) s y) π := htv
      _ ≤ mixingDist P π 0 := tvDistVec_pow_le_mixingDist P π 0 s
  linarith

end MarkovMixingTime

/-! ### 2. RUMEM Hyperparameters and Estimator -/

section RUMEM

/-- Subsampling gap $\tau = \lceil \log_2(6N/\delta) \tau_{\mathrm{mix}} \rceil$ for `RUMEM`. -/
noncomputable def rumemGap (τMix N : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (6 * (N : ℝ) / δ) * (τMix : ℝ))

lemma rumemGap_def (τMix N : ℕ) (δ : ℝ) :
    rumemGap τMix N δ = Nat.ceil (Real.logb 2 (6 * (N : ℝ) / δ) * (τMix : ℝ)) := by
  rfl

/-- Number of subsampled observations $n = \lfloor (N - 1) / \tau \rfloor + 1$ for `RUMEM`. -/
def rumemSubsampleCount (N τ : ℕ) : ℕ :=
  (N - 1) / τ + 1

lemma rumemSubsampleCount_def (N τ : ℕ) :
    rumemSubsampleCount N τ = (N - 1) / τ + 1 := by
  rfl

/-- Inflated effective corruption fraction
$\epsilon' = \epsilon + \frac{32}{3n}\log(24/\delta)$ for `RUMEM`. -/
noncomputable def rumemEffectiveCorruption (ε δ : ℝ) (n : ℕ) : ℝ :=
  ε + 32 / (3 * (n : ℝ)) * Real.log (24 / δ)

lemma rumemEffectiveCorruption_def (ε δ : ℝ) (n : ℕ) :
    rumemEffectiveCorruption ε δ n = ε + 32 / (3 * (n : ℝ)) * Real.log (24 / δ) := by
  rfl

/-- Number of buckets $L = \lceil 12 \epsilon' n + \frac{256}{7}\log(N/\delta) \rceil$ for
`RUMEM`. -/
noncomputable def rumemBucketCount (ε δ : ℝ) (N n : ℕ) : ℕ :=
  Nat.ceil (12 * rumemEffectiveCorruption ε δ n * (n : ℝ) +
    256 / 7 * Real.log ((N : ℝ) / δ))

lemma rumemBucketCount_def (ε δ : ℝ) (N n : ℕ) :
    rumemBucketCount ε δ N n = Nat.ceil (12 * rumemEffectiveCorruption ε δ n * (n : ℝ) +
      256 / 7 * Real.log ((N : ℝ) / δ)) := by
  rfl

/-- Index bound ensuring that every subsampled bucket entry `(ℓ * B + m) * τ` lies strictly below
the total sample size `N`. -/
lemma subsample_bucket_index_lt {N τ L : ℕ} (hN : 1 ≤ N)
    (ℓ : Fin L) (m : Fin (rumemSubsampleCount N τ / L)) :
    (ℓ.val * (rumemSubsampleCount N τ / L) + m.val) * τ < N := by
  let n := rumemSubsampleCount N τ
  let B := n / L
  have h1 : ℓ.val * B + m.val < L * B := by
    have hℓ : ℓ.val + 1 ≤ L := ℓ.isLt
    calc
      ℓ.val * B + m.val < ℓ.val * B + B := Nat.add_lt_add_left m.isLt _
      _ = (ℓ.val + 1) * B := (Nat.succ_mul ℓ.val B).symm
      _ ≤ L * B := Nat.mul_le_mul_right B hℓ
  have hLB : L * B ≤ n := Nat.mul_div_le n L
  have hj : ℓ.val * B + m.val ≤ (N - 1) / τ := by
    have hlt : ℓ.val * B + m.val < (N - 1) / τ + 1 := lt_of_lt_of_le h1 hLB
    omega
  have hmul : (ℓ.val * B + m.val) * τ ≤ N - 1 :=
    (Nat.mul_le_mul_right τ hj).trans (Nat.div_mul_le_self (N - 1) τ)
  exact lt_of_le_of_lt hmul (by omega)

/-- Subsampled median-of-means estimator `RUMEM` with explicit subsampling gap `τ` and bucket
count `L`: selects every `τ`-th sample $\{y_0, y_\tau, \dots, y_{(n-1)\tau}\}$ where
$n = \lfloor (N - 1)/\tau \rfloor + 1$, partitions into `L` equal buckets of size
$B = \lfloor n / L \rfloor$, and returns `ProbabilityTheory.medianOfMeans` of the bucket means. -/
noncomputable def rumemWithParams (N τ L : ℕ) (y : Fin N → ℝ) : ℝ :=
  if h : 1 ≤ N ∧ 1 ≤ τ ∧ 1 ≤ L then
    have : NeZero L := ⟨by omega⟩
    medianOfMeans (K := L) (b := rumemSubsampleCount N τ / L) fun ℓ m ↦
      y ⟨(ℓ.val * (rumemSubsampleCount N τ / L) + m.val) * τ,
        subsample_bucket_index_lt h.1 ℓ m⟩
  else 0

/-- Unfolding identity for `rumemWithParams` in terms of `ProbabilityTheory.medianOfMeans` whenever
`1 ≤ N`, `1 ≤ τ`, and `1 ≤ L`. -/
@[simp]
theorem rumemWithParams_eq_medianOfMeans {N τ L : ℕ} [NeZero L] (hN : 1 ≤ N) (hτ : 1 ≤ τ)
    (y : Fin N → ℝ) :
    rumemWithParams N τ L y =
      medianOfMeans (K := L) (b := rumemSubsampleCount N τ / L) fun ℓ m ↦
        y ⟨(ℓ.val * (rumemSubsampleCount N τ / L) + m.val) * τ,
          subsample_bucket_index_lt hN ℓ m⟩ := by
  have hL : 1 ≤ L := NeZero.one_le
  simp [rumemWithParams, hN, hτ, hL]

/-- Measurability of `rumemWithParams N τ L` on `(Fin N → ℝ)`. -/
theorem measurable_rumemWithParams (N τ L : ℕ) :
    Measurable (rumemWithParams N τ L) := by
  by_cases h : 1 ≤ N ∧ 1 ≤ τ ∧ 1 ≤ L
  · have : NeZero L := ⟨by omega⟩
    have hfun : rumemWithParams N τ L = fun y : Fin N → ℝ ↦
        medianOfMeans (K := L) (b := rumemSubsampleCount N τ / L) fun ℓ m ↦
          y ⟨(ℓ.val * (rumemSubsampleCount N τ / L) + m.val) * τ,
            subsample_bucket_index_lt h.1 ℓ m⟩ := by
      ext y
      exact rumemWithParams_eq_medianOfMeans h.1 h.2.1 y
    rw [hfun]
    refine measurable_medianOfMeans.comp ?_
    exact Measurable.of_eval fun ℓ ↦ Measurable.of_eval fun m ↦ measurable_pi_apply _
  · have hfun : rumemWithParams N τ L = fun _ : Fin N → ℝ ↦ (0 : ℝ) := by
      ext y
      simp [rumemWithParams, h]
    rw [hfun]
    exact measurable_const

/-- The `RUMEM` estimator configured with the canonical hyperparameter schedule `(τ, n, L)` from
`(τMix, N, ε, δ)`. -/
noncomputable def rumem (τMix N : ℕ) (ε δ : ℝ) (y : Fin N → ℝ) : ℝ :=
  let τ := rumemGap τMix N δ
  let n := rumemSubsampleCount N τ
  let L := rumemBucketCount ε δ N n
  rumemWithParams N τ L y

lemma rumem_def (τMix N : ℕ) (ε δ : ℝ) (y : Fin N → ℝ) :
    rumem τMix N ε δ y =
      rumemWithParams N (rumemGap τMix N δ)
        (rumemBucketCount ε δ N (rumemSubsampleCount N (rumemGap τMix N δ))) y := by
  rfl

/-- Measurability of `rumem τMix N ε δ` as a function of the `N` observations. -/
theorem measurable_rumem (τMix N : ℕ) (ε δ : ℝ) :
    Measurable (rumem τMix N ε δ) :=
  measurable_rumemWithParams N _ _

end RUMEM

/-! ### 3. Operator Mixing Time and Robust-TD Algorithm -/

section OperatorMixing

variable {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}

/-- Conditional expected single-sample TD operator
$\mathbb{E}[A_k(X_k) \mid X_0 = (s_0, s_1, r_0)]$: equals $A(s_0, s_1)$ at $k = 0$ and
$\sum_{u, v \in S} (P_\mu^{k-1})(s_1, u) P_\mu(u, v) A(u, v)$ for $k \ge 1$. -/
noncomputable def condExpectedTDMatrix (P : Matrix S S ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (k : ℕ) (s₀ s₁ : S) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  match k with
  | 0 => tdMatrix ϕ γ s₀ s₁
  | m + 1 => ∑ u : S, ∑ v : S, ((P ^ m) s₁ u * P u v) • tdMatrix ϕ γ u v

@[simp, grind =]
lemma condExpectedTDMatrix_zero (P : Matrix S S ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s₀ s₁ : S) :
    condExpectedTDMatrix P ϕ γ 0 s₀ s₁ = tdMatrix ϕ γ s₀ s₁ := by
  rfl

@[simp, grind =]
lemma condExpectedTDMatrix_succ (P : Matrix S S ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (m : ℕ) (s₀ s₁ : S) :
    condExpectedTDMatrix P ϕ γ (m + 1) s₀ s₁ =
      ∑ u : S, ∑ v : S, ((P ^ m) s₁ u * P u v) • tdMatrix ϕ γ u v := by
  rfl

/-- Operator mixing time
$\tau'_{\mathrm{mix}}(\eta) = \min\{t \ge 1 : \forall k \ge t, \forall s_0\,s_1,
\|\mathbb{E}[A_k(X_k) \mid X_0] - \bar{A}\|_2 \le \eta\}$. -/
noncomputable def operatorMixingTime (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ η : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ s₀ s₁ : S,
    ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η}

lemma operatorMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ η : ℝ) :
    operatorMixingTime P π ϕ γ η =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ s₀ s₁ : S,
        ‖condExpectedTDMatrix P ϕ γ k s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ η} := by
  rfl

end OperatorMixing

section RobustTD

variable {S : Type*} {K : ℕ}

/-- Combined mixing time $\bar{\tau}_{\mathrm{mix}} = \max\{\tau', \tau_{\mathrm{mix}}\}$. -/
def combinedMixingTime (τPrime τMix : ℕ) : ℕ :=
  max τPrime τMix

lemma combinedMixingTime_def (τPrime τMix : ℕ) :
    combinedMixingTime τPrime τMix = max τPrime τMix := by
  rfl

/-- Noise scale parameter $\sigma_1 = \max\{1, \bar{r}, \rho\}$. -/
def noiseScale (rBar ρ : ℝ) : ℝ :=
  max 1 (max rBar ρ)

lemma noiseScale_def (rBar ρ : ℝ) :
    noiseScale rBar ρ = max 1 (max rBar ρ) := by
  rfl

/-- Instance scale parameter $\sigma = \max\{\|\theta^*\|_2, \|\theta_0\|_2, \sigma_1\}$. -/
noncomputable def instanceScale (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) : ℝ :=
  max ‖θStar‖ (max ‖θ₀‖ (noiseScale rBar ρ))

lemma instanceScale_def (θStar θ₀ : EuclideanSpace ℝ (Fin K)) (rBar ρ : ℝ) :
    instanceScale θStar θ₀ rBar ρ = max ‖θStar‖ (max ‖θ₀‖ (noiseScale rBar ρ)) := by
  rfl

/-- Explicit universal constant $C = 150 \ge 1$ for the `RUMEM` error bound and `Robust-TD`
threshold schedule. -/
def rumemUniversalConst : ℝ :=
  150

lemma rumemUniversalConst_def : rumemUniversalConst = 150 := by
  rfl

/-- Dynamic thresholding radius
$G_t = C \sqrt{K} \sigma_1 \left(\sqrt{\epsilon} +
2 \log(12 K T^3) \sqrt{\tau_{\mathrm{mix}} / t}\right)$ used in `Robust-TD`. -/
noncomputable def robustTDThreshold (C : ℝ) (K τMix T t : ℕ) (σ₁ ε : ℝ) : ℝ :=
  C * Real.sqrt (K : ℝ) * σ₁ *
    (Real.sqrt ε + 2 * Real.log (12 * (K : ℝ) * (T : ℝ) ^ 3) * Real.sqrt ((τMix : ℝ) / (t : ℝ)))

lemma robustTDThreshold_def (C : ℝ) (K τMix T t : ℕ) (σ₁ ε : ℝ) :
    robustTDThreshold C K τMix T t σ₁ ε =
      C * Real.sqrt (K : ℝ) * σ₁ *
        (Real.sqrt ε +
          2 * Real.log (12 * (K : ℝ) * (T : ℝ) ^ 3) * Real.sqrt ((τMix : ℝ) / (t : ℝ))) := by
  rfl

/-- Unthresholded componentwise `RUMEM` reward-feature estimate at step `t`:
$[\hat{b}^{\mathrm{raw}}_t]_i = \mathrm{RUMEM}(\{[\phi(s_k)]_i \tilde{r}_k\}_{0 \le k \le t};
\delta = 1/(KT^2))$. -/
noncomputable def rawRobustRewardVec (ϕ : S → EuclideanSpace ℝ (Fin K)) (τMix T : ℕ) (ε : ℝ)
    (s : ℕ → S) (rTilde : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm fun i ↦
    rumem τMix (t + 1) ε (1 / ((K : ℝ) * (T : ℝ) ^ 2))
      (fun k : Fin (t + 1) ↦ ϕ (s k.val) i * rTilde k.val)

@[simp, grind =]
lemma rawRobustRewardVec_coord (ϕ : S → EuclideanSpace ℝ (Fin K)) (τMix T : ℕ) (ε : ℝ)
    (s : ℕ → S) (rTilde : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    rawRobustRewardVec ϕ τMix T ε s rTilde t i =
      rumem τMix (t + 1) ε (1 / ((K : ℝ) * (T : ℝ) ^ 2))
        (fun k : Fin (t + 1) ↦ ϕ (s k.val) i * rTilde k.val) := by
  rfl

/-- Thresholded `Robust-TD` reward-feature estimate $\hat{b}_t$: resets
$\hat{b}^{\mathrm{raw}}_t$ to $0$ whenever $\|\hat{b}^{\mathrm{raw}}_t\|_2 > G_t + \sigma_1$. -/
noncomputable def robustRewardVec (ϕ : S → EuclideanSpace ℝ (Fin K)) (C : ℝ) (τMix T : ℕ)
    (σ₁ ε : ℝ) (s : ℕ → S) (rTilde : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin K) :=
  let bRaw := rawRobustRewardVec ϕ τMix T ε s rTilde t
  if robustTDThreshold C K τMix T t σ₁ ε + σ₁ < ‖bRaw‖ then 0 else bRaw

lemma robustRewardVec_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (C : ℝ) (τMix T : ℕ)
    (σ₁ ε : ℝ) (s : ℕ → S) (rTilde : ℕ → ℝ) (t : ℕ) :
    robustRewardVec ϕ C τMix T σ₁ ε s rTilde t =
      if robustTDThreshold C K τMix T t σ₁ ε + σ₁ <
          ‖rawRobustRewardVec ϕ τMix T ε s rTilde t‖
      then 0 else rawRobustRewardVec ϕ τMix T ε s rTilde t := by
  rfl

/-- When the raw estimate satisfies $\|\hat{b}^{\mathrm{raw}}_t\|_2 \le G_t + \sigma_1$, the
thresholding step is bypassed and `robustRewardVec` equals `rawRobustRewardVec`. -/
theorem robustRewardVec_eq_raw_of_norm_le {ϕ : S → EuclideanSpace ℝ (Fin K)} {C : ℝ}
    {τMix T : ℕ} {σ₁ ε : ℝ} {s : ℕ → S} {rTilde : ℕ → ℝ} {t : ℕ}
    (h : ‖rawRobustRewardVec ϕ τMix T ε s rTilde t‖ ≤
      robustTDThreshold C K τMix T t σ₁ ε + σ₁) :
    robustRewardVec ϕ C τMix T σ₁ ε s rTilde t =
      rawRobustRewardVec ϕ τMix T ε s rTilde t := by
  simp [robustRewardVec_def, not_lt.mpr h]

/-- Deterministic norm bound $\|\hat{b}_t\|_2 \le G_t + \sigma_1$ whenever
$G_t + \sigma_1 \ge 0$. -/
theorem norm_robustRewardVec_le {ϕ : S → EuclideanSpace ℝ (Fin K)} {C : ℝ}
    {τMix T : ℕ} {σ₁ ε : ℝ} {s : ℕ → S} {rTilde : ℕ → ℝ} {t : ℕ}
    (hnonneg : 0 ≤ robustTDThreshold C K τMix T t σ₁ ε + σ₁) :
    ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde t‖ ≤
      robustTDThreshold C K τMix T t σ₁ ε + σ₁ := by
  rw [robustRewardVec_def]
  split_ifs with hgt
  · simpa using hnonneg
  · exact not_lt.mp hgt

/-- `Robust-TD` update direction $\tilde{g}_t(\theta) = A(s, s')\theta + \hat{b}_t$. -/
noncomputable def robustTDDirection (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S)
    (bHat θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  tdMatrix ϕ γ s s' θ + bHat

lemma robustTDDirection_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S)
    (bHat θ : EuclideanSpace ℝ (Fin K)) :
    robustTDDirection ϕ γ s s' bHat θ = tdMatrix ϕ γ s s' θ + bHat := by
  rfl

@[simp, grind =]
lemma robustTDDirection_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s s' : S)
    (bHat θ : EuclideanSpace ℝ (Fin K)) :
    robustTDDirection ϕ γ s s' bHat θ = tdMatrix ϕ γ s s' θ + bHat := by
  rfl

/-- Parameter iterate sequence $\{\theta_t\}_{t \ge 0}$ generated by `Robust-TD`: maintains
$\theta_t = \theta_0$ throughout the burn-in phase $t \le \bar{T}$ and updates via
$\theta_{t+1} = \theta_t + \alpha \tilde{g}_t(\theta_t)$ for all $t \ge \bar{T}$. -/
noncomputable def robustTDIter (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K))
    (s : ℕ → S) (rTilde : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin K)
  | 0 => θ₀
  | t + 1 =>
    if t < TBar then θ₀
    else
      let θt := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde t
      let bHat := robustRewardVec ϕ C τMix T σ₁ ε s rTilde t
      θt + α • robustTDDirection ϕ γ (s t) (s (t + 1)) bHat θt

/-- Burn-in invariance: $\theta_t = \theta_0$ for all $t \le \bar{T}$. -/
@[simp]
theorem robustTDIter_eq_init_of_le (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K))
    (s : ℕ → S) (rTilde : ℕ → ℝ) {t : ℕ} (ht : t ≤ TBar) :
    robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde t = θ₀ := by
  cases t with
  | zero => rfl
  | succ k =>
    have hk : k < TBar := by omega
    simp [robustTDIter, hk]

/-- Post-burn-in update recursion: for all $t \ge \bar{T}$,
$\theta_{t+1} = \theta_t + \alpha \tilde{g}_t(\theta_t)$. -/
theorem robustTDIter_succ_of_ge (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ α C : ℝ)
    (τMix T TBar : ℕ) (σ₁ ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K))
    (s : ℕ → S) (rTilde : ℕ → ℝ) {t : ℕ} (ht : TBar ≤ t) :
    robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde (t + 1) =
      robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde t +
        α • robustTDDirection ϕ γ (s t) (s (t + 1))
          (robustRewardVec ϕ C τMix T σ₁ ε s rTilde t)
          (robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde t) := by
  have hnot : ¬ t < TBar := by omega
  simp [robustTDIter, hnot]

/-- Squared Euclidean error $d_t = \|\theta_t - \theta^*\|_2^2$. -/
noncomputable def tdErrorSq (θ θStar : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ‖θ - θStar‖ ^ 2

lemma tdErrorSq_def (θ θStar : EuclideanSpace ℝ (Fin K)) :
    tdErrorSq θ θStar = ‖θ - θStar‖ ^ 2 := by
  rfl

/-- Problem complexity factor $G = K / (\omega^2 (1 - \gamma)^2)$. -/
noncomputable def problemComplexityG (K : ℕ) (ω γ : ℝ) : ℝ :=
  (K : ℝ) / (ω ^ 2 * (1 - γ) ^ 2)

lemma problemComplexityG_def (K : ℕ) (ω γ : ℝ) :
    problemComplexityG K ω γ = (K : ℝ) / (ω ^ 2 * (1 - γ) ^ 2) := by
  rfl

/-- Canonical `Robust-TD` step-size $\alpha = \frac{4}{\omega(1 - \gamma)} \frac{\log T}{T}$. -/
noncomputable def robustTDStepSize (ω γ : ℝ) (T : ℕ) : ℝ :=
  4 / (ω * (1 - γ)) * (Real.log (T : ℝ) / (T : ℝ))

lemma robustTDStepSize_def (ω γ : ℝ) (T : ℕ) :
    robustTDStepSize ω γ T = 4 / (ω * (1 - γ)) * (Real.log (T : ℝ) / (T : ℝ)) := by
  rfl

/-- Canonical `Robust-TD` burn-in horizon
$\bar{T} = \lceil c_1 \tau_{\mathrm{mix}} \log^2(KT) \rceil$. -/
noncomputable def robustTDBurnIn (c₁ : ℝ) (τMix K T : ℕ) : ℕ :=
  Nat.ceil (c₁ * (τMix : ℝ) * Real.log ((K : ℝ) * (T : ℝ)) ^ 2)

lemma robustTDBurnIn_def (c₁ : ℝ) (τMix K T : ℕ) :
    robustTDBurnIn c₁ τMix K T =
      Nat.ceil (c₁ * (τMix : ℝ) * Real.log ((K : ℝ) * (T : ℝ)) ^ 2) := by
  rfl

end RobustTD

end Papers.arxiv_2502_04662
