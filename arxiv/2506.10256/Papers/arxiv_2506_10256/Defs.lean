module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RegularVariation.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Definitions for Heavy-Tailed Short-Memory Moving Average Large Deviations

This module defines the canonical stochastic objects, rare excursion events, empirical point
processes, cluster exit times, and limiting probability laws for doubly infinite heavy-tailed
short-memory moving average processes (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10256».AsymptoticallyEquivalent`,
  `Papers.«arxiv-2506.10256».AsymptoticallyDominates`: asymptotic sequence equivalence $a_n \sim
  b_n$ and asymptotic dominance $a_n \gg b_n$.
* `Papers.«arxiv-2506.10256».coeffAbsSum`, `Papers.«arxiv-2506.10256».totalCoeff`,
  `Papers.«arxiv-2506.10256».matrixCoeffs`: short-memory $\ell_1$ operator norm sum
  $A_{\mathrm{abs}} = \sum_{i \in \mathbb{Z}} \|A_i\|$, total operator
  $\mathcal{A} = \sum_{i \in \mathbb{Z}} A_i$, and canonical matrix-to-Euclidean-operator lift.
* `Papers.«arxiv-2506.10256».movingAvg`, `Papers.«arxiv-2506.10256».partialSum`,
  `Papers.«arxiv-2506.10256».windowWeight`, `Papers.«arxiv-2506.10256».mainPart`,
  `Papers.«arxiv-2506.10256».secondaryWeight`, `Papers.«arxiv-2506.10256».secondarySum`,
  `Papers.«arxiv-2506.10256».rareEvent`: moving average $X_k$, consecutive window sums $S_j^n$,
  weights $\gamma_{i, n}$ and $\zeta_{i, n}$, decomposition $S_0^n = C_n + D_n$, and rare events
  $B_j(n, \Gamma)$.
* `Papers.«arxiv-2506.10256».IsFailureSet`, `Papers.«arxiv-2506.10256».failureOverlapProb`:
  admissible failure set predicate and conditional overlap probability $\mu(\Psi)$.
* `Papers.«arxiv-2506.10256».singleJumpIndexEvent`, `Papers.«arxiv-2506.10256».singleJumpEvent`:
  single-big-jump events $B_0^{(i, n)}(\Gamma)$ and $B_0^{(1)}(n, \Gamma)$.
* `Papers.«arxiv-2506.10256».rescaledPointProcess`, `Papers.«arxiv-2506.10256».stdUniformMeasure`,
  `Papers.«arxiv-2506.10256».condTailMeasure`, `Papers.«arxiv-2506.10256».singlePointMeasure`,
  `Papers.«arxiv-2506.10256».singleJumpPointProcessLaw`: empirical rescaled Radon point process
  $N_n$ on $\mathbb{R} \times ([-\infty, \infty]^d \setminus \{0\})$ and single-atom limit law
  $\epsilon_{(U, X)}$.
* `Papers.«arxiv-2506.10256».firstExitPos`, `Papers.«arxiv-2506.10256».lastExitNeg`,
  `Papers.«arxiv-2506.10256».firstStopPos`, `Papers.«arxiv-2506.10256».lastStopNeg`,
  `Papers.«arxiv-2506.10256».rescaledClusterExit`,
  `Papers.«arxiv-2506.10256».uniformSimplexMeasure`,
  `Papers.«arxiv-2506.10256».clusterSizeLimitMeasure`,
  `Papers.«arxiv-2506.10256».clusterSizeLimitLaw`: forward and backward cluster exit times
  $(J_n^{\Psi, +}, J_n^{\Psi, -})$ and $(J_n^+, J_n^-)$, rescaled exit pair, and limiting mixture
  law on $\mathbb{R}^2$.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{eq:def_moving_avg}`, `\label{eq:def_coeff1}`, `\label{e:rare.event}`,
  `\label{e:first.stop}`: `movingAvg`, `coeffAbsSum`, `totalCoeff`, `rareEvent`, `firstStopPos`,
  `lastStopNeg`, `AsymptoticallyEquivalent`, `AsymptoticallyDominates`.
* `\label{ass:failure.set}`, `\label{eq:def_Gamma}`: `IsFailureSet`.
* `\label{thm:ptprocess}`: `rescaledPointProcess`, `singlePointMeasure`,
  `singleJumpPointProcessLaw`.
* `\label{thm:cluster_size}`, `\label{rk:spec.psi}`: `partialSum`, `firstExitPos`, `lastExitNeg`,
  `rescaledClusterExit`, `failureOverlapProb`, `clusterSizeLimitMeasure`, `clusterSizeLimitLaw`.
* `\label{e:S0n}`, `\label{e:event.i}`, `\label{e:split.S_n}`: `windowWeight`, `mainPart`,
  `secondaryWeight`, `secondarySum`, `singleJumpIndexEvent`, `singleJumpEvent`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Asymptotic Sequence Relations -/

/-- Two eventually nonvanishing real sequences $(a_n)$ and $(b_n)$ are asymptotically equivalent
($a_n \sim b_n$) if $a_n / b_n \to 1$ as $n \to \infty$. -/
def AsymptoticallyEquivalent (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, a n ≠ 0) ∧ (∀ᶠ n in atTop, b n ≠ 0) ∧
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 1)

theorem asymptoticallyEquivalent_def (a b : ℕ → ℝ) :
    AsymptoticallyEquivalent a b =
      ((∀ᶠ n in atTop, a n ≠ 0) ∧ (∀ᶠ n in atTop, b n ≠ 0) ∧
        Tendsto (fun n ↦ a n / b n) atTop (𝓝 1)) := by rfl

@[simp, grind =]
theorem asymptoticallyEquivalent_iff {a b : ℕ → ℝ} :
    AsymptoticallyEquivalent a b ↔
      (∀ᶠ n in atTop, a n ≠ 0) ∧ (∀ᶠ n in atTop, b n ≠ 0) ∧
        Tendsto (fun n ↦ a n / b n) atTop (𝓝 1) := by
  rw [asymptoticallyEquivalent_def]

/-- Reflexivity of `AsymptoticallyEquivalent` on eventually nonvanishing sequences. -/
theorem AsymptoticallyEquivalent.refl {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    AsymptoticallyEquivalent a a := by
  rw [asymptoticallyEquivalent_iff]
  refine ⟨ha, ha, (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_⟩
  filter_upwards [ha] with n hn
  exact (div_self hn).symm

/-- Symmetry of `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.symm {a b : ℕ → ℝ} (h : AsymptoticallyEquivalent a b) :
    AsymptoticallyEquivalent b a := by
  rw [asymptoticallyEquivalent_iff] at h ⊢
  refine ⟨h.2.1, h.1, ?_⟩
  have hinv := h.2.2.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr' (Filter.Eventually.of_forall fun n ↦ inv_div (a n) (b n))

/-- Transitivity of `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.trans {a b c : ℕ → ℝ}
    (hab : AsymptoticallyEquivalent a b) (hbc : AsymptoticallyEquivalent b c) :
    AsymptoticallyEquivalent a c := by
  rw [asymptoticallyEquivalent_iff] at hab hbc ⊢
  refine ⟨hab.1, hbc.2.1, ?_⟩
  have hmul := hab.2.2.mul hbc.2.2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hab.2.1] with n hbn
  exact div_mul_div_cancel₀ hbn

/-- Conversion from `AsymptoticallyEquivalent` to `Asymptotics.IsEquivalent`. -/
theorem AsymptoticallyEquivalent.isEquivalent {a b : ℕ → ℝ}
    (h : AsymptoticallyEquivalent a b) : a ~[atTop] b := by
  rw [asymptoticallyEquivalent_iff] at h
  rw [Asymptotics.isEquivalent_iff_tendsto_one h.2.1]
  exact h.2.2

/-- A sequence $(a_n)$ asymptotically dominates an eventually nonvanishing sequence $(b_n)$
($a_n \gg b_n$) if $a_n / b_n \to +\infty$ as $n \to \infty$. -/
def AsymptoticallyDominates (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, b n ≠ 0) ∧ Tendsto (fun n ↦ a n / b n) atTop atTop

theorem asymptoticallyDominates_def (a b : ℕ → ℝ) :
    AsymptoticallyDominates a b =
      ((∀ᶠ n in atTop, b n ≠ 0) ∧ Tendsto (fun n ↦ a n / b n) atTop atTop) := by rfl

@[simp, grind =]
theorem asymptoticallyDominates_iff {a b : ℕ → ℝ} :
    AsymptoticallyDominates a b ↔
      (∀ᶠ n in atTop, b n ≠ 0) ∧ Tendsto (fun n ↦ a n / b n) atTop atTop := by
  rw [asymptoticallyDominates_def]

/-! ### 2. Coefficient Operators, Moving Average Process, and Window Partial Sums -/

/-- Absolute operator-norm sum $A_{\mathrm{abs}} \coloneqq \sum_{i \in \mathbb{Z}} \|A_i\|$ of the
moving-average coefficient operators. -/
def coeffAbsSum {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑' i : ℤ, ‖A i‖

theorem coeffAbsSum_def {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    coeffAbsSum A = ∑' i : ℤ, ‖A i‖ := by rfl

/-- Total moving-average operator $\mathcal{A} \coloneqq \sum_{i \in \mathbb{Z}} A_i$. -/
def totalCoeff {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' i : ℤ, A i

theorem totalCoeff_def {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    totalCoeff A = ∑' i : ℤ, A i := by rfl

/-- Canonical lift of deterministic $d \times d$ real matrices $(M_i)_{i \in \mathbb{Z}}$ to
continuous linear operators on `EuclideanSpace ℝ (Fin d)` equipped with the $\ell_2/\ell_2$
operator norm. -/
def matrixCoeffs {d : ℕ} (M : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)

theorem matrixCoeffs_def {d : ℕ} (M : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    matrixCoeffs M = fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M i) := by rfl

@[simp, grind =]
theorem matrixCoeffs_apply {d : ℕ} (M : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixCoeffs M i x = (M i).toEuclideanLin x :=
  Matrix.toEuclideanCLM_apply (M i) x

section ProcessDefs

variable {Ω : Type*} {d : ℕ}

/-- Doubly infinite moving average process $X_k(\omega) \coloneqq \sum_{i \in \mathbb{Z}} A_i
Z_{k - i}(\omega)$ for $k \in \mathbb{Z}$. -/
def movingAvg (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑' i : ℤ, A i (Z (k - i) ω)

theorem movingAvg_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) :
    movingAvg A Z = fun k ω ↦ ∑' i : ℤ, A i (Z (k - i) ω) := by rfl

@[simp, grind =]
theorem movingAvg_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℤ) (ω : Ω) :
    movingAvg A Z k ω = ∑' i : ℤ, A i (Z (k - i) ω) := by rfl

/-- Consecutive block partial sum $S_j^n(\omega) \coloneqq \sum_{k = j}^{n + j - 1} X_k(\omega)$ of
the moving average process starting at $j \in \mathbb{Z}$. -/
def partialSum (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (j : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico j (j + (n : ℤ)), movingAvg A Z k ω

theorem partialSum_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (j : ℤ) :
    partialSum A Z n j = fun ω ↦ ∑ k ∈ Finset.Ico j (j + (n : ℤ)), movingAvg A Z k ω := by rfl

@[simp, grind =]
theorem partialSum_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (j : ℤ) (ω : Ω) :
    partialSum A Z n j ω = ∑ k ∈ Finset.Ico j (j + (n : ℤ)), movingAvg A Z k ω := by rfl

/-- Aggregated innovation weight operator $\gamma_{i, n} \coloneqq \sum_{k = -i}^{n - i - 1} A_k$
appearing in $S_j^n = \sum_{i \in \mathbb{Z}} \gamma_{i - j, n} Z_i$. -/
def windowWeight (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (i : ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Icc (-i) ((n : ℤ) - i - 1), A k

theorem windowWeight_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (i : ℤ) : windowWeight A n i = ∑ k ∈ Finset.Icc (-i) ((n : ℤ) - i - 1), A k := by rfl

@[simp, grind =]
theorem windowWeight_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (i : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    windowWeight A n i x = ∑ k ∈ Finset.Icc (-i) ((n : ℤ) - i - 1), A k x := by
  simp [windowWeight]

/-- Main random-walk part $C_n(\omega) \coloneqq \sum_{i = 0}^{n - 1} \mathcal{A} Z_i(\omega)$ of
$S_0^n$. -/
def mainPart (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω)

theorem mainPart_def (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    mainPart 𝒜 Z n = fun ω ↦ ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) := by rfl

@[simp, grind =]
theorem mainPart_apply (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    mainPart 𝒜 Z n ω = ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) := by rfl

/-- Secondary remainder weight operator $\zeta_{i, n}$, equal to $\gamma_{i, n} - \mathcal{A}$ for
$0 \le i < n$ and $\gamma_{i, n}$ otherwise. -/
def secondaryWeight (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ i ∧ i < (n : ℤ) then windowWeight A n i - 𝒜 else windowWeight A n i

theorem secondaryWeight_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : ℤ) :
    secondaryWeight A 𝒜 n i =
      if 0 ≤ i ∧ i < (n : ℤ) then windowWeight A n i - 𝒜 else windowWeight A n i := by rfl

/-- Secondary remainder series $D_n(\omega) \coloneqq \sum_{i \in \mathbb{Z}} \zeta_{i, n}
Z_i(\omega)$. -/
def secondarySum (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑' i : ℤ, secondaryWeight A 𝒜 n i (Z i ω)

theorem secondarySum_def (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondarySum A 𝒜 Z n = fun ω ↦ ∑' i : ℤ, secondaryWeight A 𝒜 n i (Z i ω) := by rfl

@[simp, grind =]
theorem secondarySum_apply (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    secondarySum A 𝒜 Z n ω = ∑' i : ℤ, secondaryWeight A 𝒜 n i (Z i ω) := by rfl

end ProcessDefs

/-- Rare sample-average excursion event $B_j(n, \Gamma) \coloneqq \{S_j^n \in n \Gamma\}$,
equivalent for $n \ge 1$ to $\bigl\{\frac{1}{n} \sum_{k = j}^{n + j - 1} X_k \in \Gamma\bigr\}$. -/
def rareEvent {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) : Set Ω :=
  {ω | partialSum A Z n j ω ∈ (n : ℝ) • Γ}

theorem rareEvent_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) :
    rareEvent A Z n Γ j = {ω | partialSum A Z n j ω ∈ (n : ℝ) • Γ} := by rfl

@[simp, grind =]
theorem mem_rareEvent_iff {Ω : Type*} {d : ℕ}
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {j : ℤ} {ω : Ω} :
    ω ∈ rareEvent A Z n Γ j ↔ partialSum A Z n j ω ∈ (n : ℝ) • Γ := by rfl

/-- Sample-average characterization of `rareEvent` for $n \ge 1$. -/
theorem rareEvent_eq_inv_smul {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) :
    rareEvent A Z n Γ j = {ω | (n : ℝ)⁻¹ • partialSum A Z n j ω ∈ Γ} := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  ext ω
  simp only [mem_rareEvent_iff, Set.mem_smul_set, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hyn⟩ ↦ by rwa [← hyn, inv_smul_smul₀ hn0],
    fun h ↦ ⟨(n : ℝ)⁻¹ • partialSum A Z n j ω, h, smul_inv_smul₀ hn0 _⟩⟩

/-! ### 3. Failure Set Regularity, Catastrophe Events, Point Processes, and Exit Times -/

/-- Admissible failure set condition: $\Gamma \subset \mathbb{R}^d$ is Borel measurable, bounded
away from the origin ($\Gamma \subset B_0(\delta_0)^c$ for some $\delta_0 > 0$), and satisfies
$\nu_{\mathbb{R}^d}(\mathcal{A}^{-1} \Gamma) > 0$ and
$\nu_{\mathbb{R}^d}(\partial(\mathcal{A}^{-1} \Gamma)) = 0$. -/
def IsFailureSet {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Γ ∧ (∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) ∧
    0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) ∧
    tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0

theorem isFailureSet_def {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsFailureSet ν 𝒜 Γ =
      (MeasurableSet Γ ∧ (∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) ∧
        0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) ∧
        tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) := by rfl

@[simp, grind =]
theorem isFailureSet_iff {d : ℕ} {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsFailureSet ν 𝒜 Γ ↔
      MeasurableSet Γ ∧ (∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) ∧
        0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) ∧
        tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0 := by
  rw [isFailureSet_def]

/-- Conditional tail-measure overlap probability
$\mu(\Psi) \coloneqq \nu_{\mathbb{R}^d}(\mathcal{A}^{-1}(\Psi \cap \Gamma)) /
\nu_{\mathbb{R}^d}(\mathcal{A}^{-1}\Gamma)$. -/
def failureOverlapProb {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ Ψ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Ψ ∩ Γ)) / (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ)

theorem failureOverlapProb_def {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ Ψ : Set (EuclideanSpace ℝ (Fin d))) :
    failureOverlapProb ν 𝒜 Γ Ψ =
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Ψ ∩ Γ)) /
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) := by rfl

/-- When $\Gamma$ is an admissible failure set, $\mu(\Gamma) = 1$. -/
theorem failureOverlapProb_self {d : ℕ} {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    failureOverlapProb ν 𝒜 Γ Γ = 1 := by
  rw [failureOverlapProb_def, Set.inter_self]
  exact div_self hΓ.2.2.1.ne'

/-- For any admissible failure set $\Gamma$ and any set $\Psi$, $\mu(\Psi) \in [0, 1]$. -/
theorem failureOverlapProb_mem_Icc {d : ℕ} {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) :
    failureOverlapProb ν 𝒜 Γ Ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) := hΓ.2.2.1
  have hfin : tailMeasureEuclidean ν (𝒜 ⁻¹' Γ) ≠ ∞ := fun htop ↦ by
    simp [measureReal_def, htop] at hpos
  rw [failureOverlapProb_def]
  refine ⟨div_nonneg measureReal_nonneg hpos.le, (div_le_one hpos).mpr ?_⟩
  exact measureReal_mono (Set.preimage_mono Set.inter_subset_right) hfin

/-- Isolated $i$-th single-big-jump event $B_0^{(i, n)}(\Gamma)$: $S_0^n \in n \Gamma$,
$\mathcal{A} Z_i \in n \Gamma$, and $\|Z_l\| \le n \delta$ for all $l \in [-n M, n M] \cap
\mathbb{Z}$ with $l \ne i$. -/
def singleJumpIndexEvent {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (M δ : ℝ) (n : ℕ) (i : ℤ) : Set Ω :=
  {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧
    ∀ l : ℤ, (-(n : ℝ) * M ≤ (l : ℝ) ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i) →
      ‖Z l ω‖ ≤ (n : ℝ) * δ}

theorem singleJumpIndexEvent_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (M δ : ℝ) (n : ℕ) (i : ℤ) :
    singleJumpIndexEvent A 𝒜 Z Γ M δ n i =
      {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧
        ∀ l : ℤ, (-(n : ℝ) * M ≤ (l : ℝ) ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i) →
          ‖Z l ω‖ ≤ (n : ℝ) * δ} := by rfl

@[simp, grind =]
theorem mem_singleJumpIndexEvent_iff {Ω : Type*} {d : ℕ}
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {M δ : ℝ} {n : ℕ} {i : ℤ} {ω : Ω} :
    ω ∈ singleJumpIndexEvent A 𝒜 Z Γ M δ n i ↔
      partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧
        ∀ l : ℤ, (-(n : ℝ) * M ≤ (l : ℝ) ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i) →
          ‖Z l ω‖ ≤ (n : ℝ) * δ := by rfl

/-- Existential single-big-jump event over an index subset $I_n \subset \mathbb{Z}$
(specializing to $B_0^{(1)}(n, \Gamma)$ when $I_n = \{0, \dots, n - 1\}$). -/
def singleJumpEvent {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (M δ : ℝ) (n : ℕ) (I_n : Finset ℤ) : Set Ω :=
  ⋃ i ∈ I_n, singleJumpIndexEvent A 𝒜 Z Γ M δ n i

theorem singleJumpEvent_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (M δ : ℝ) (n : ℕ) (I_n : Finset ℤ) :
    singleJumpEvent A 𝒜 Z Γ M δ n I_n =
      ⋃ i ∈ I_n, singleJumpIndexEvent A 𝒜 Z Γ M δ n i := by rfl

@[simp, grind =]
theorem mem_singleJumpEvent_iff {Ω : Type*} {d : ℕ}
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {M δ : ℝ} {n : ℕ} {I_n : Finset ℤ} {ω : Ω} :
    ω ∈ singleJumpEvent A 𝒜 Z Γ M δ n I_n ↔
      partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I_n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧
        ∀ l : ℤ, (-(n : ℝ) * M ≤ (l : ℝ) ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i) →
          ‖Z l ω‖ ≤ (n : ℝ) * δ := by
  simp only [singleJumpEvent, Set.mem_iUnion, mem_singleJumpIndexEvent_iff]
  exact ⟨fun ⟨i, hi, hs, hA, hl⟩ ↦ ⟨hs, i, hi, hA, hl⟩,
    fun ⟨hs, i, hi, hA, hl⟩ ↦ ⟨i, hi, hs, hA, hl⟩⟩

/-- Single-atom Radon measure $\epsilon_{(t, x)}$ on $\mathbb{R} \times
([-\infty, \infty]^d \setminus \{0\})$ associated to $(t, x) \in \mathbb{R} \times \mathbb{R}^d$
(equal to the Dirac mass at $(t, x)$ when $x \ne 0$, and the zero measure when $x = 0$ lies outside
the punctured state space). -/
def singlePointMeasure {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    LocallyFiniteMeasure (ℝ × PuncturedERealSpace d) :=
  if hx : p.2 ≠ 0 then LocallyFiniteMeasure.dirac (p.1, ofEuclideanNE ⟨p.2, hx⟩) else 0

theorem singlePointMeasure_def {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    singlePointMeasure p =
      if hx : p.2 ≠ 0 then LocallyFiniteMeasure.dirac (p.1, ofEuclideanNE ⟨p.2, hx⟩) else 0 := by
  rfl

@[simp, grind =]
theorem singlePointMeasure_of_ne_zero {d : ℕ} (t : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    singlePointMeasure (t, x) = LocallyFiniteMeasure.dirac (t, ofEuclideanNE ⟨x, hx⟩) := by
  simp [singlePointMeasure, hx]

@[simp, grind =]
theorem singlePointMeasure_zero {d : ℕ} (t : ℝ) :
    singlePointMeasure (t, (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [singlePointMeasure]

private lemma isLocallyFiniteMeasure_sum_rescaledAtoms {d : ℕ}
    (v : ℤ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyFiniteMeasure
      (Measure.sum fun i : ℤ ↦
        (singlePointMeasure ((i : ℝ) / (n : ℝ), v i) : Measure (ℝ × PuncturedERealSpace d))) := by
  refine ⟨fun q ↦ ?_⟩
  let a : ℤ := ⌊(q.1 - 1) * (n : ℝ)⌋
  let b : ℤ := ⌈(q.1 + 1) * (n : ℝ)⌉
  let U : Set (ℝ × PuncturedERealSpace d) := Set.Ioo (q.1 - 1) (q.1 + 1) ×ˢ Set.univ
  have hU_mem : U ∈ 𝓝 q :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) Filter.univ_mem
  refine ⟨U, hU_mem, ?_⟩
  have hU_meas : MeasurableSet U := isOpen_Ioo.measurableSet.prod MeasurableSet.univ
  rw [Measure.sum_apply _ hU_meas]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hvanish : ∀ i : ℤ, i ∉ Finset.Icc a b →
      (singlePointMeasure ((i : ℝ) / (n : ℝ), v i) : Measure (ℝ × PuncturedERealSpace d)) U = 0 :=
    fun i hi ↦ by
      by_cases hv : v i = 0
      · simp [hv]
      · rw [singlePointMeasure_of_ne_zero _ hv, LocallyFiniteMeasure.toMeasure_dirac,
          Measure.dirac_apply' _ hU_meas]
        refine Set.indicator_of_notMem (fun hmem ↦ hi ?_) 1
        simp only [U, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true] at hmem
        rw [Finset.mem_Icc]
        have h1 : (q.1 - 1) * (n : ℝ) < (i : ℝ) := (lt_div_iff₀ hn_pos).mp hmem.1
        have h2 : (i : ℝ) < (q.1 + 1) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmem.2
        exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  rw [tsum_eq_sum hvanish]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_)
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.one_lt_top)
  by_cases hv : v i = 0
  · simp [hv]
  · rw [singlePointMeasure_of_ne_zero _ hv, LocallyFiniteMeasure.toMeasure_dirac,
      Measure.dirac_apply' _ hU_meas]
    by_cases hmem : ((i : ℝ) / (n : ℝ), ofEuclideanNE ⟨v i, hv⟩) ∈ U <;> simp [hmem]

/-- Empirical rescaled Radon point process
$N_n(\omega) \coloneqq \sum_{i \in \mathbb{Z}} \epsilon_{(i / n,\, \mathcal{A} Z_i(\omega) / n)}$
on $\mathbb{R} \times ([-\infty, \infty]^d \setminus \{0\})$ for $n \ge 1$ (and $0$ at $n = 0$). -/
def rescaledPointProcess {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    LocallyFiniteMeasure (ℝ × PuncturedERealSpace d) :=
  if hn : 1 ≤ n then
    (⟨Measure.sum fun i : ℤ ↦
      (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
        Measure (ℝ × PuncturedERealSpace d)),
      isLocallyFiniteMeasure_sum_rescaledAtoms (fun i ↦ (n : ℝ)⁻¹ • 𝒜 (Z i ω)) hn⟩ :
      LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))
  else 0

theorem rescaledPointProcess_def {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    (rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d)) =
      if 1 ≤ n then
        Measure.sum fun i : ℤ ↦
          (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
            Measure (ℝ × PuncturedERealSpace d))
      else 0 := by
  by_cases hn : 1 ≤ n
  · simp only [rescaledPointProcess, hn, ↓reduceDIte, ↓reduceIte]
    exact LocallyFiniteMeasure.toMeasure_mk _ _
  · simp [rescaledPointProcess, hn]

@[simp, grind =]
theorem toMeasure_rescaledPointProcess_of_one_le {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d)) =
      Measure.sum fun i : ℤ ↦
        (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
          Measure (ℝ × PuncturedERealSpace d)) := by
  simp only [rescaledPointProcess, hn, ↓reduceDIte]
  exact LocallyFiniteMeasure.toMeasure_mk _ _

/-- Standard uniform Borel probability measure on $[0, 1] \subset \mathbb{R}$. -/
def stdUniformMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem stdUniformMeasure_def : stdUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `stdUniformMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureStdUniform : IsProbabilityMeasure stdUniformMeasure :=
  ⟨by rw [stdUniformMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one]⟩

/-- Conditional limiting jump distribution
$B \mapsto \nu_{\mathbb{R}^d}(\mathcal{A}^{-1}(\Gamma \cap B)) /
\nu_{\mathbb{R}^d}(\mathcal{A}^{-1}\Gamma)$ on $\mathbb{R}^d$. -/
def condTailMeasure {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((tailMeasureEuclidean ν).map 𝒜)[|Γ]

theorem condTailMeasure_def {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    condTailMeasure ν 𝒜 Γ = ((tailMeasureEuclidean ν).map 𝒜)[|Γ] := by rfl

/-- `condTailMeasure` is a probability measure whenever `Γ` is an admissible failure set. -/
theorem isProbabilityMeasure_condTailMeasure {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    IsProbabilityMeasure (condTailMeasure ν 𝒜 Γ) := by
  rw [condTailMeasure_def]
  exact isProbabilityMeasure_cond_map_tailMeasureEuclidean ν 𝒜 hΓ.1 hΓ.2.2.1

/-- Borel measurability of `singlePointMeasure`. -/
theorem measurable_singlePointMeasure (d : ℕ) :
    Measurable (singlePointMeasure (d := d)) := by
  have hS : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | p.2 ≠ 0} :=
    (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))).isOpen_compl.preimage continuous_snd
  have hdir : Continuous
      (LocallyFiniteMeasure.dirac :
        (ℝ × PuncturedERealSpace d) → LocallyFiniteMeasure (ℝ × PuncturedERealSpace d)) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simpa [LocallyFiniteMeasure.toMeasure_dirac] using f.continuous.tendsto z
  have hcont_on : Continuous fun q : {p : ℝ × EuclideanSpace ℝ (Fin d) | p.2 ≠ 0} ↦
      LocallyFiniteMeasure.dirac (q.1.1, ofEuclideanNE ⟨q.1.2, q.2⟩) :=
    hdir.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (isOpenEmbedding_ofEuclideanNE.continuous.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q ↦ q.2)))
  exact Measurable.dite
    (s := {p : ℝ × EuclideanSpace ℝ (Fin d) | p.2 ≠ 0})
    (f := fun q ↦ LocallyFiniteMeasure.dirac (q.1.1, ofEuclideanNE ⟨q.1.2, q.2⟩))
    (g := fun _ ↦ 0)
    hcont_on.measurable measurable_const hS.measurableSet

/-- Limiting probability law of the single-atom point process $\epsilon_{(U, X)}$ on
`LocallyFiniteMeasure (ℝ × PuncturedERealSpace d)`, where $U \sim \mathrm{Uniform}[0, 1]$ is
independent of $X \sim \nu_{\mathbb{R}^d}(\mathcal{A}^{-1}(\Gamma \cap \cdot)) /
\nu_{\mathbb{R}^d}(\mathcal{A}^{-1}\Gamma)$. -/
def singleJumpPointProcessLaw {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    ProbabilityMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d)) :=
  let _ : IsProbabilityMeasure (condTailMeasure ν 𝒜 Γ) := isProbabilityMeasure_condTailMeasure hΓ
  ProbabilityMeasure.map
    ⟨stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ), inferInstance⟩
    singlePointMeasure

/-- Underlying `Measure` of `singleJumpPointProcessLaw`. -/
theorem singleJumpPointProcessLaw_toMeasure {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    (singleJumpPointProcessLaw ν 𝒜 hΓ :
      Measure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))) =
      (stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ)).map singlePointMeasure := by
  let _ : IsProbabilityMeasure (condTailMeasure ν 𝒜 Γ) := isProbabilityMeasure_condTailMeasure hΓ
  let μ0 : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    ⟨stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ), inferInstance⟩
  have hm := measurable_singlePointMeasure d
  ext s hs
  change (ProbabilityMeasure.map μ0 singlePointMeasure).toMeasure s = _
  rw [ProbabilityMeasure.map_apply' μ0 hm.aemeasurable hs, Measure.map_apply hm hs]
  rfl

/-- Forward cluster exit time $J_n^{\Psi, +} \coloneqq \inf\{j \ge 0 : S_j^n \in n \Psi^c\}$
valued in $\mathbb{N}_\infty = [0, \infty]$. -/
def firstExitPos {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {j : ℕ | partialSum A Z n (j : ℤ) ω ∉ (n : ℝ) • Ψ})

theorem firstExitPos_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) :
    firstExitPos A Z Ψ n ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {j : ℕ | partialSum A Z n (j : ℤ) ω ∉ (n : ℝ) • Ψ}) := by rfl

/-- Backward cluster exit time $J_n^{\Psi, -} \coloneqq \sup\{j < 0 : S_j^n \in n \Psi^c\}$
valued in $\overline{\mathbb{R}} = [-\infty, \infty]$. -/
def lastExitNeg {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) : EReal :=
  sSup ((fun j : ℤ ↦ ((j : ℝ) : EReal)) '' {j : ℤ | j < 0 ∧ partialSum A Z n j ω ∉ (n : ℝ) • Ψ})

theorem lastExitNeg_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) :
    lastExitNeg A Z Ψ n ω =
      sSup ((fun j : ℤ ↦ ((j : ℝ) : EReal)) ''
        {j : ℤ | j < 0 ∧ partialSum A Z n j ω ∉ (n : ℝ) • Ψ}) := by rfl

/-- Strict-positive forward stopping time $J_n^+ \coloneqq \inf\{j > 0 : B_j(n, \Gamma)^c\}$
from the introduction, agreeing with $J_n^{\Gamma, +}$ on $B_0(n, \Gamma)$. -/
def firstStopPos {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {j : ℕ | 0 < j ∧ ω ∉ rareEvent A Z n Γ (j : ℤ)})

theorem firstStopPos_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) :
    firstStopPos A Z Γ n ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {j : ℕ | 0 < j ∧ ω ∉ rareEvent A Z n Γ (j : ℤ)}) := by rfl

/-- Strict-negative backward stopping time $J_n^- \coloneqq \sup\{j < 0 : B_j(n, \Gamma)^c\}$,
identical to $J_n^{\Gamma, -}$. -/
def lastStopNeg {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) : EReal :=
  lastExitNeg A Z Γ n ω

theorem lastStopNeg_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) :
    lastStopNeg A Z Γ n ω = lastExitNeg A Z Γ n ω := by rfl

@[simp, grind =]
theorem firstExitPos_eq_firstStopPos_of_mem_rareEvent_zero {Ω : Type*} {d : ℕ}
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} {ω : Ω}
    (hω : ω ∈ rareEvent A Z n Γ 0) :
    firstExitPos A Z Γ n ω = firstStopPos A Z Γ n ω := by
  rw [firstExitPos_def, firstStopPos_def]
  congr 2
  ext j
  simp only [Set.mem_ofPred_eq, mem_rareEvent_iff] at hω ⊢
  exact ⟨fun hj ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hj (by simpa [h0] using hω), hj⟩, And.right⟩

/-- Normalized cluster exit vector $(J_n^{\Psi, +} / n,\; -J_n^{\Psi, -} / n) \in \mathbb{R}^2$. -/
def rescaledClusterExit {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  (((firstExitPos A Z Ψ n ω).toNat : ℝ) / (n : ℝ),
    -(lastExitNeg A Z Ψ n ω).toReal / (n : ℝ))

theorem rescaledClusterExit_def {Ω : Type*} {d : ℕ}
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) :
    rescaledClusterExit A Z Ψ n ω =
      (((firstExitPos A Z Ψ n ω).toNat : ℝ) / (n : ℝ),
        -(lastExitNeg A Z Ψ n ω).toReal / (n : ℝ)) := by rfl

/-- Law of $(U, 1 - U)$ on $\mathbb{R}^2$ where $U \sim \mathrm{Uniform}[0, 1]$. -/
def uniformSimplexMeasure : Measure (ℝ × ℝ) :=
  stdUniformMeasure.map fun u : ℝ ↦ (u, 1 - u)

theorem uniformSimplexMeasure_def :
    uniformSimplexMeasure = stdUniformMeasure.map fun u : ℝ ↦ (u, 1 - u) := by rfl

/-- `uniformSimplexMeasure` is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureUniformSimplex : IsProbabilityMeasure uniformSimplexMeasure := by
  rw [uniformSimplexMeasure]
  exact Measure.isProbabilityMeasure_map_iff
    (continuous_id.prodMk (continuous_const.sub continuous_id)).measurable.aemeasurable |>.mpr
    inferInstance

/-- Limiting cluster-size mixture measure
$\mu(\Psi)\,\mathrm{Law}(U, 1 - U) + (1 - \mu(\Psi))\,\delta_{(0, 0)}$ on $\mathbb{R}^2$. -/
def clusterSizeLimitMeasure {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ Ψ : Set (EuclideanSpace ℝ (Fin d))) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (failureOverlapProb ν 𝒜 Γ Ψ) • uniformSimplexMeasure +
    ENNReal.ofReal (1 - failureOverlapProb ν 𝒜 Γ Ψ) • Measure.dirac (0, 0)

theorem clusterSizeLimitMeasure_def {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ Ψ : Set (EuclideanSpace ℝ (Fin d))) :
    clusterSizeLimitMeasure ν 𝒜 Γ Ψ =
      ENNReal.ofReal (failureOverlapProb ν 𝒜 Γ Ψ) • uniformSimplexMeasure +
        ENNReal.ofReal (1 - failureOverlapProb ν 𝒜 Γ Ψ) • Measure.dirac (0, 0) := by rfl

/-- `clusterSizeLimitMeasure` is a probability measure whenever `Γ` is an admissible failure set. -/
theorem isProbabilityMeasure_clusterSizeLimitMeasure {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (clusterSizeLimitMeasure ν 𝒜 Γ Ψ) := by
  obtain ⟨h0, h1⟩ := failureOverlapProb_mem_Icc hΓ Ψ
  refine ⟨?_⟩
  rw [clusterSizeLimitMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

/-- Bundled limiting `ProbabilityMeasure (ℝ × ℝ)` for normalized cluster exit times
$(J_n^{\Psi, +} / n,\; -J_n^{\Psi, -} / n)$ given $B_0(n, \Gamma)$. -/
def clusterSizeLimitLaw {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨clusterSizeLimitMeasure ν 𝒜 Γ Ψ, isProbabilityMeasure_clusterSizeLimitMeasure hΓ Ψ⟩

theorem clusterSizeLimitLaw_toMeasure {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) :
    (clusterSizeLimitLaw ν 𝒜 hΓ Ψ : Measure (ℝ × ℝ)) = clusterSizeLimitMeasure ν 𝒜 Γ Ψ := by rfl

/-- When $\Psi = \Gamma$ is an admissible failure set, the cluster-size limit measure reduces to
`uniformSimplexMeasure`, the law of $(U, 1 - U)$. -/
theorem clusterSizeLimitMeasure_self {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    clusterSizeLimitMeasure ν 𝒜 Γ Γ = uniformSimplexMeasure := by
  rw [clusterSizeLimitMeasure_def, failureOverlapProb_self hΓ, sub_self, ENNReal.ofReal_one,
    ENNReal.ofReal_zero, one_smul, zero_smul, add_zero]

end Papers.arxiv_2506_10256
