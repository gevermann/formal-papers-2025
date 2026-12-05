module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Topological Cost Function Library and Optimization Regularizers

This module formalizes the topological cost function library and gradient-descent optimization
regularizers for dynamical system parameter path navigation (`arXiv:2505.00782v1`) in Lean with
standard axioms.

## Main declarations

- **Maximum, total, average, and top-$n$ persistence summaries**:
  `Papers.arxiv_2505_00782.maxPers`, `Papers.arxiv_2505_00782.diagramMaxPers`,
  `Papers.arxiv_2505_00782.totPers`, `Papers.arxiv_2505_00782.diagramTotPers`,
  `Papers.arxiv_2505_00782.avgPers`, `Papers.arxiv_2505_00782.diagramAvgPers`,
  `Papers.arxiv_2505_00782.topNPers`, `Papers.arxiv_2505_00782.diagramTopNPers`.
- **Persistent entropy and normalized persistent entropy**:
  `Papers.arxiv_2505_00782.persistentProb`, `Papers.arxiv_2505_00782.persistentPMF`,
  `Papers.arxiv_2505_00782.persistentEntropy`,
  `Papers.arxiv_2505_00782.diagramPersistentEntropy`,
  `Papers.arxiv_2505_00782.normalizedPersistentEntropy`.
- **Exponential forbidden-region and box-bound penalties**:
  `Papers.arxiv_2505_00782.defaultPenaltyStiffness`,
  `Papers.arxiv_2505_00782.forbiddenPenalty`,
  `Papers.arxiv_2505_00782.boxLowerBoundFn`, `Papers.arxiv_2505_00782.boxUpperBoundFn`,
  `Papers.arxiv_2505_00782.boxForbiddenPenalty`,
  `Papers.arxiv_2505_00782.lifespanCapFn`, `Papers.arxiv_2505_00782.lifespanCapPenalty`.
- **Multi-objective loss balancing, gradient norm clipping, and learning-rate decay**:
  `Papers.arxiv_2505_00782.weightedLoss`,
  `Papers.arxiv_2505_00782.detachedBalancedLoss`,
  `Papers.arxiv_2505_00782.signedDetachedBalancedLoss`,
  `Papers.arxiv_2505_00782.clipGrad`, `Papers.arxiv_2505_00782.decayedLR`.

## Source correspondence

- `Sections/methods.tex` (`\label{sec:cost_lib}`, Eqs. (5)–(8)):
  - §2.4.1 & §2.4.2 (Eqs. (5)–(6)): `maxPers`, `diagramMaxPers`, `totPers`, `diagramTotPers`,
    `avgPers`, `diagramAvgPers`, `topNPers`, `diagramTopNPers`, comparison bounds
    `avgPers_le_maxPers`, `maxPers_le_totPers`, `lipschitzWith_maxPers`,
    `lipschitzWith_diagramMaxPers`, and noise-bias witness `totPers_noise_bias_witness`.
  - §2.4.3 (Eq. (7)): `persistentProb`, `persistentPMF`, `persistentEntropy`,
    `normalizedPersistentEntropy`, scale invariance `persistentEntropy_smul_pos`, single-loop
    concentration `persistentEntropy_single_pos_eq_zero`, sharp Gibbs upper bound
    `persistentEntropy_le_logb_card`, uniform attainment `persistentEntropy_eq_logb_card_iff` /
    `persistentEntropy_const_eq_logb_card`, continuity `continuousOn_persistentEntropy`,
    strictly-bounded-away-from-zero Lipschitz bound
    `lipschitzOnWith_persistentEntropy_of_ge_pos`, and non-Lipschitz witnesses
    `not_lipschitzOnWith_persistentEntropy_pos` and
    `not_globally_lipschitz_persistentEntropy_at_boundary`.
  - §2.4.4 (`\label{sec:forbidden}`, Eq. (8) `\label{eq:forbidden}`):
    `defaultPenaltyStiffness`, `forbiddenPenalty`, interior/exterior barrier asymptotics,
    Fréchet derivative `hasFDerivAt_forbiddenPenalty`, convexity `convexOn_forbiddenPenalty`,
    coordinate box penalties `boxLowerBoundFn`, `boxUpperBoundFn`, `boxForbiddenPenalty`, and
    lifespan cap penalty `lifespanCapPenalty`.
- `Sections/validation.tex` (`\label{sec:param_opt_experiments}`,
  §4.1, §4.3):
  - Multi-objective loss scaling and detached normalization: `weightedLoss`,
    `detachedBalancedLoss`, `signedDetachedBalancedLoss`, and Fréchet derivative at the detached
    reference point `hasFDerivAt_signedDetachedBalancedLoss`.
  - Gradient norm clipping: `clipGrad`, norm saturation `norm_clipGrad_le` /
    `norm_clipGrad_eq_of_lt`, positive descent inner product `inner_clipGrad_self_pos`, and
    nonexpansiveness `lipschitzWith_clipGrad`.
  - Exponential learning-rate decay and bounded trajectory excursion: `decayedLR`,
    `tsum_decayedLR`, `clipped_step_trajectory_norm_sub_le`, and `clipped_trajectory_converges`.

## Formalization Notes

- In §2.4.3 (`Sections/methods.tex`, line 90, `arXiv:2505.00782v1`), the informal prose states that
  *"if the lifetimes are more unevenly distributed, persistent entropy is larger and for lifetimes
  that are more concentrated, $E$ is smaller"*, and adds that persistent entropy *"is a Lipschitz
  function"*. For the Shannon persistent entropy $E = -\sum_i p_i \log_2 p_i$ defined in Eq. (7),
  concentration on a single loop yields $E = 0$ (`persistentEntropy_single_pos_eq_zero`) while a
  uniform (even) distribution across all $N$ pairs uniquely attains the maximum $\log_2 N$
  (`persistentEntropy_eq_logb_card_iff`), consistent with the observation in §4.1
  (`Sections/validation.tex`, line 56) that normalized persistent entropy approaches $1$ in the
  fixed-point regime where many equal tiny lifetimes appear. Regarding Lipschitz continuity, $E$ is
  continuous on the positive-total-persistence cone (`continuousOn_persistentEntropy`) and
  Lipschitz on every subcone $\{\ell \mid \forall i,\, \delta \le \ell_i\}$ bounded away from zero
  by $\delta > 0$ (`lipschitzOnWith_persistentEntropy_of_ge_pos`), whereas on $(0, \infty)^2$ and on
  the nonnegative cone it is not globally Lipschitz because $-p \log_2 p$ has unbounded derivative
  as a bar length approaches $0^+$ (`not_lipschitzOnWith_persistentEntropy_pos`,
  `not_globally_lipschitz_persistentEntropy_at_boundary`).
- *Formalization note* (§2.4.4, `Sections/methods.tex`, line 99, `arXiv:2505.00782v1`): for the
  exponential penalty $\mathcal{L}_p(\mu) = \exp(a f(\mu))$ in Eq. (8), the prose remarks that *"if
  $a$ is close to zero, $\mu$ will be strongly forced away from $f$"*. In the $a \to 0^+$ limit one
  has $\exp(a f(\mu)) \to 1$ and gradient prefactor $a \exp(a f(\mu)) \to 0$
  (`tendsto_forbiddenPenalty_nhdsGT_zero`), whereas moderate $a > 0$ widens the decay tail across
  $f(\mu) < 0$ and the $a \to +\infty$ limit approaches the sharp indicator barrier ($0$ on
  $f(\mu) < 0$ and $+\infty$ on $f(\mu) > 0$; `tendsto_forbiddenPenalty_atTop_of_neg`,
  `tendsto_forbiddenPenalty_atTop_of_pos`).
-/

@[expose] public section

noncomputable section

open AlgebraicTopology Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_00782

/-! ### 1. Maximum, Total, Average, and Top-$n$ Persistence Summaries -/

section PersistenceSummaries

variable {ι : Type*} [Fintype ι]

/-- Maximum persistence functional $\max_i \ell_i$ of a finite lifetime vector $\ell : \iota \to
\mathbb{R}$, returning $0$ when the index type $\iota$ is empty. -/
def maxPers (ℓ : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h ℓ else 0

lemma maxPers_def (ℓ : ι → ℝ) :
    maxPers ℓ = if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h ℓ else 0 := rfl

@[simp, grind =]
lemma maxPers_of_isEmpty [IsEmpty ι] (ℓ : ι → ℝ) : maxPers ℓ = 0 := by
  simp [maxPers]

lemma maxPers_eq_sup' [Nonempty ι] (ℓ : ι → ℝ) :
    maxPers ℓ = Finset.univ.sup' Finset.univ_nonempty ℓ := by
  simp [maxPers, Finset.univ_nonempty]

/-- Maximum persistence of a finite persistence diagram $D : \iota \to \mathbb{R} \times
\mathbb{R}$, computed from the lifespans $p_2 - p_1$. -/
def diagramMaxPers (D : ι → ℝ × ℝ) : ℝ :=
  maxPers (fun i ↦ persistenceLifespan (D i))

@[simp, grind =]
lemma diagramMaxPers_apply (D : ι → ℝ × ℝ) :
    diagramMaxPers D = maxPers (fun i ↦ persistenceLifespan (D i)) := rfl

/-- Total persistence functional $\sum_i \ell_i$ of a finite lifetime vector $\ell : \iota \to
\mathbb{R}$. -/
def totPers (ℓ : ι → ℝ) : ℝ :=
  ∑ i, ℓ i

@[simp, grind =]
lemma totPers_apply (ℓ : ι → ℝ) : totPers ℓ = ∑ i, ℓ i := rfl

/-- Total persistence of a finite persistence diagram $D : \iota \to \mathbb{R} \times
\mathbb{R}$. -/
def diagramTotPers (D : ι → ℝ × ℝ) : ℝ :=
  totPers (fun i ↦ persistenceLifespan (D i))

@[simp, grind =]
lemma diagramTotPers_apply (D : ι → ℝ × ℝ) :
    diagramTotPers D = totPers (fun i ↦ persistenceLifespan (D i)) := rfl

/-- Average persistence $\frac{1}{|\iota|} \sum_i \ell_i$ of a finite lifetime vector $\ell :
\iota \to \mathbb{R}$ (evaluating to $0$ when $\iota$ is empty). -/
def avgPers (ℓ : ι → ℝ) : ℝ :=
  totPers ℓ / (Fintype.card ι : ℝ)

@[simp, grind =]
lemma avgPers_apply (ℓ : ι → ℝ) : avgPers ℓ = totPers ℓ / (Fintype.card ι : ℝ) := rfl

/-- Average persistence of a finite persistence diagram $D : \iota \to \mathbb{R} \times
\mathbb{R}$. -/
def diagramAvgPers (D : ι → ℝ × ℝ) : ℝ :=
  avgPers (fun i ↦ persistenceLifespan (D i))

@[simp, grind =]
lemma diagramAvgPers_apply (D : ι → ℝ × ℝ) :
    diagramAvgPers D = avgPers (fun i ↦ persistenceLifespan (D i)) := rfl

/-- Every individual lifetime $\ell_i$ is bounded above by `maxPers ℓ`. -/
theorem le_maxPers (ℓ : ι → ℝ) (i : ι) : ℓ i ≤ maxPers ℓ := by
  have _ : Nonempty ι := ⟨i⟩
  rw [maxPers_eq_sup']
  exact Finset.le_sup' ℓ (Finset.mem_univ i)

/-- Upper-bound characterization of `maxPers` on a nonempty finite index type. -/
theorem maxPers_le_iff [Nonempty ι] {ℓ : ι → ℝ} {c : ℝ} :
    maxPers ℓ ≤ c ↔ ∀ i, ℓ i ≤ c := by
  rw [maxPers_eq_sup', Finset.sup'_le_iff]
  simp

/-- Attainment of `maxPers` on a nonempty finite index type. -/
theorem exists_eq_maxPers [Nonempty ι] (ℓ : ι → ℝ) : ∃ i, ℓ i = maxPers ℓ := by
  rw [maxPers_eq_sup']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ℓ
  exact ⟨i, hi.symm⟩

/-- Constant lifetime vector on a nonempty index type evaluates to that constant under `maxPers`. -/
@[simp]
lemma maxPers_const [Nonempty ι] (c : ℝ) : maxPers (fun _ : ι ↦ c) = c := by
  rw [maxPers_eq_sup', Finset.sup'_const]

@[simp, grind =]
lemma maxPers_zero : maxPers (0 : ι → ℝ) = 0 := by
  by_cases h : Nonempty ι
  · exact maxPers_const 0
  · rw [not_nonempty_iff] at h
    exact maxPers_of_isEmpty 0

/-- Total persistence of the zero lifetime vector vanishes. -/
lemma totPers_zero : totPers (0 : ι → ℝ) = 0 := by
  simp [totPers]

/-- Average persistence of the zero lifetime vector vanishes. -/
lemma avgPers_zero : avgPers (0 : ι → ℝ) = 0 := by
  simp [avgPers]

/-- Positive homogeneous scaling of `maxPers` for $0 \le c$ on a nonempty index type. -/
theorem maxPers_smul_nonneg [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (ℓ : ι → ℝ) :
    maxPers (c • ℓ) = c * maxPers ℓ := by
  apply le_antisymm
  · rw [maxPers_le_iff]
    intro i
    exact mul_le_mul_of_nonneg_left (le_maxPers ℓ i) hc
  · obtain ⟨i, hi⟩ := exists_eq_maxPers ℓ
    rw [← hi]
    exact le_maxPers (c • ℓ) i

/-- Linearity of `totPers` under scalar multiplication. -/
theorem totPers_smul (c : ℝ) (ℓ : ι → ℝ) : totPers (c • ℓ) = c * totPers ℓ := by
  simp [totPers, Finset.mul_sum]

/-- Exact reconstruction of `totPers` from `avgPers` on a nonempty finite index type. -/
theorem card_mul_avgPers [Nonempty ι] (ℓ : ι → ℝ) :
    (Fintype.card ι : ℝ) * avgPers ℓ = totPers ℓ := by
  rw [avgPers_apply, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Nonnegativity of `maxPers` for nonnegative lifetime vectors. -/
theorem maxPers_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) : 0 ≤ maxPers ℓ := by
  by_cases h : Nonempty ι
  · obtain ⟨i⟩ := h
    exact (hℓ i).trans (le_maxPers ℓ i)
  · rw [not_nonempty_iff] at h
    simp

/-- Nonnegativity of `totPers` for nonnegative lifetime vectors. -/
theorem totPers_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) : 0 ≤ totPers ℓ :=
  Finset.sum_nonneg fun i _ ↦ hℓ i

/-- Nonnegativity of `avgPers` for nonnegative lifetime vectors. -/
theorem avgPers_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) : 0 ≤ avgPers ℓ :=
  div_nonneg (totPers_nonneg hℓ) (Nat.cast_nonneg _)

/-- On a nonempty finite index type, `avgPers ℓ ≤ maxPers ℓ` for every lifetime vector `ℓ`. -/
theorem avgPers_le_maxPers [Nonempty ι] (ℓ : ι → ℝ) : avgPers ℓ ≤ maxPers ℓ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgPers_apply, div_le_iff₀ hcard]
  calc
    totPers ℓ = ∑ i, ℓ i := rfl
    _ ≤ ∑ _i : ι, maxPers ℓ := Finset.sum_le_sum fun i _ ↦ le_maxPers ℓ i
    _ = maxPers ℓ * Fintype.card ι := by simp [mul_comm]

/-- For nonnegative lifetime vectors, `maxPers ℓ ≤ totPers ℓ`. -/
theorem maxPers_le_totPers {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) : maxPers ℓ ≤ totPers ℓ := by
  by_cases h : Nonempty ι
  · rw [maxPers_le_iff]
    intro i
    exact Finset.single_le_sum (fun j _ ↦ hℓ j) (Finset.mem_univ i)
  · rw [not_nonempty_iff] at h
    simp

/-- For nonnegative lifetime vectors, `totPers ℓ = 0` iff all lifetimes vanish. -/
theorem totPers_eq_zero_iff {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    totPers ℓ = 0 ↔ ∀ i, ℓ i = 0 := by
  rw [totPers_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hℓ i)]
  simp

/-- For nonnegative lifetime vectors, `maxPers ℓ = 0` iff all lifetimes vanish. -/
theorem maxPers_eq_zero_iff {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    maxPers ℓ = 0 ↔ ∀ i, ℓ i = 0 := by
  constructor
  · intro hmax i
    exact le_antisymm ((le_maxPers ℓ i).trans hmax.le) (hℓ i)
  · intro hzero
    have h0 : ℓ = 0 := funext hzero
    rw [h0, maxPers_zero]

/-- For a nonempty diagram of birth-death pairs, `0 ≤ diagramAvgPers D ≤ diagramMaxPers D ≤
diagramTotPers D`. -/
theorem diagram_summaries_chain [Nonempty ι] {D : ι → ℝ × ℝ}
    (hD : ∀ i, IsBirthDeathPair (D i)) :
    0 ≤ diagramAvgPers D ∧ diagramAvgPers D ≤ diagramMaxPers D ∧
      diagramMaxPers D ≤ diagramTotPers D := by
  have hℓ : ∀ i, 0 ≤ persistenceLifespan (D i) := fun i ↦ (hD i).persistenceLifespan_nonneg
  exact ⟨avgPers_nonneg hℓ, avgPers_le_maxPers _, maxPers_le_totPers hℓ⟩

/-- Explicit $1$-Lipschitz bound for `maxPers` with respect to the supremum norm on $\iota \to
\mathbb{R}$. -/
theorem abs_maxPers_sub_le (ℓ₁ ℓ₂ : ι → ℝ) : |maxPers ℓ₁ - maxPers ℓ₂| ≤ ‖ℓ₁ - ℓ₂‖ := by
  by_cases h : Nonempty ι
  · rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, maxPers_le_iff]
      intro i
      linarith [le_maxPers ℓ₂ i, (le_abs_self (ℓ₁ i - ℓ₂ i)).trans (norm_le_pi_norm (ℓ₁ - ℓ₂) i)]
    · rw [sub_le_iff_le_add, maxPers_le_iff]
      intro i
      have hi : ℓ₂ i - ℓ₁ i ≤ ‖ℓ₁ - ℓ₂‖ := by
        have := (le_abs_self (ℓ₂ i - ℓ₁ i)).trans (norm_le_pi_norm (ℓ₂ - ℓ₁) i)
        rwa [norm_sub_rev] at this
      linarith [le_maxPers ℓ₁ i]
  · rw [not_nonempty_iff] at h
    simp

/-- `maxPers` is $1$-Lipschitz on $(\iota \to \mathbb{R})$ equipped with the supremum metric. -/
theorem lipschitzWith_maxPers : LipschitzWith 1 (maxPers : (ι → ℝ) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun ℓ₁ ℓ₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_maxPers_sub_le ℓ₁ ℓ₂

/-- `diagramMaxPers` is $2$-Lipschitz on finite persistence diagrams $\iota \to \mathbb{R} \times
\mathbb{R}$. -/
theorem lipschitzWith_diagramMaxPers :
    LipschitzWith 2 (diagramMaxPers : (ι → ℝ × ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun D₁ D₂ ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, diagramMaxPers_apply, diagramMaxPers_apply]
  refine (abs_maxPers_sub_le _ _).trans ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change |persistenceLifespan (D₁ i) - persistenceLifespan (D₂ i)| ≤ 2 * dist D₁ D₂
  exact (abs_persistenceLifespan_sub_le (D₁ i) (D₂ i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist D₁ D₂ i) zero_le_two)

end PersistenceSummaries

section TopNPersistence

/-- Sum of the $n$ largest lifetimes of an $m$-tuple $\ell : \mathrm{Fin}\,m \to \mathbb{R}$,
defined via the stable descending sort `Tuple.sortDesc ℓ` (clamped at $m$ when $n \ge m$). -/
def topNPers {m : ℕ} (n : ℕ) (ℓ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m with i.1 < n, ℓ (Tuple.sortDesc ℓ i)

lemma topNPers_def {m : ℕ} (n : ℕ) (ℓ : Fin m → ℝ) :
    topNPers n ℓ = ∑ i : Fin m with i.1 < n, ℓ (Tuple.sortDesc ℓ i) := rfl

/-- Sum of the $n$ largest persistence lifespans of an $m$-point diagram. -/
def diagramTopNPers {m : ℕ} (n : ℕ) (D : Fin m → ℝ × ℝ) : ℝ :=
  topNPers n (fun i ↦ persistenceLifespan (D i))

@[simp, grind =]
lemma diagramTopNPers_apply {m : ℕ} (n : ℕ) (D : Fin m → ℝ × ℝ) :
    diagramTopNPers n D = topNPers n (fun i ↦ persistenceLifespan (D i)) := rfl

@[simp, grind =]
theorem topNPers_zero {m : ℕ} (ℓ : Fin m → ℝ) : topNPers 0 ℓ = 0 := by
  simp [topNPers]

/-- When $m \le n$, `topNPers n ℓ` sums all $m$ lifetimes and equals `totPers ℓ`. -/
theorem topNPers_of_le {m n : ℕ} (hmn : m ≤ n) (ℓ : Fin m → ℝ) :
    topNPers n ℓ = totPers ℓ := by
  have hfilter : Finset.filter (fun i : Fin m ↦ i.1 < n) Finset.univ = Finset.univ := by
    ext i
    simp [lt_of_lt_of_le i.2 hmn]
  rw [topNPers_def, hfilter, totPers_apply]
  exact Equiv.sum_comp (Tuple.sortDesc ℓ) ℓ

/-- Taking all $m$ largest lifetimes recovers `totPers ℓ`. -/
@[simp, grind =]
theorem topNPers_self {m : ℕ} (ℓ : Fin m → ℝ) : topNPers m ℓ = totPers ℓ :=
  topNPers_of_le le_rfl ℓ

/-- Taking the single largest lifetime ($n = 1$) on `Fin (m + 1)` recovers `maxPers ℓ`. -/
@[simp, grind =]
theorem topNPers_one {m : ℕ} (ℓ : Fin (m + 1) → ℝ) : topNPers 1 ℓ = maxPers ℓ := by
  have hfilter : Finset.filter (fun i : Fin (m + 1) ↦ i.1 < 1) Finset.univ = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Nat.lt_one_iff]
  rw [topNPers_def, hfilter, Finset.sum_singleton]
  apply le_antisymm
  · exact le_maxPers ℓ _
  · rw [maxPers_le_iff]
    intro j
    obtain ⟨i, rfl⟩ := (Tuple.sortDesc ℓ).surjective j
    exact Tuple.antitone_sortDesc ℓ (Fin.zero_le i)

/-- Permutation invariance of `topNPers`: reordering the lifetime tuple does not change the sum of
its $n$ largest entries. -/
theorem topNPers_comp_perm {m : ℕ} (n : ℕ) (ℓ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    topNPers n (ℓ ∘ σ) = topNPers n ℓ := by
  have hsort := congr_fun (Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := ℓ) (σ := σ))
  simp only [topNPers_def, Function.comp_apply] at hsort ⊢
  exact Finset.sum_congr rfl fun i _ ↦ hsort i

/-- For nonnegative lifetimes, `topNPers n ℓ` is monotone in $n$. -/
theorem topNPers_mono {m : ℕ} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {ℓ : Fin m → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) : topNPers n₁ ℓ ≤ topNPers n₂ ℓ := by
  rw [topNPers_def, topNPers_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hℓ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hn

/-- Noise-bias phenomenon separating `maxPers` from `totPers`: for every arbitrarily small noise
amplitude $\varepsilon > 0$ and arbitrarily large threshold $M$, there exists a nonempty finite
diagram of birth-death pairs near the diagonal whose `diagramMaxPers` is $\varepsilon$ while its
`diagramTotPers` strictly exceeds $M$. -/
theorem totPers_noise_bias_witness {ε M : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (D : Fin N → ℝ × ℝ),
      (∀ i, IsBirthDeathPair (D i)) ∧ diagramMaxPers D = ε ∧ M < diagramTotPers D := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (M / ε))
  have hk_pos : 0 < k := Nat.cast_pos.mp ((le_max_left 0 (M / ε)).trans_lt hk)
  let inst : NeZero k := ⟨hk_pos.ne'⟩
  have _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  refine ⟨k, inst, fun _ ↦ (0, ε), fun _ ↦ (isBirthDeathPair_iff _).mpr hε.le, ?_, ?_⟩
  · simp [diagramMaxPers]
  · simp only [diagramTotPers_apply, totPers_apply, persistenceLifespan_apply, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (div_lt_iff₀ hε).mp ((le_max_right 0 (M / ε)).trans_lt hk)

end TopNPersistence

/-! ### 2. Persistent Entropy and Normalized Persistent Entropy -/

section PersistentEntropy

variable {ι : Type*} [Fintype ι]

/-- Normalized lifetime weight $p_i = \ell_i / \sum_j \ell_j$ of index $i$ in a lifetime vector
$\ell : \iota \to \mathbb{R}$. -/
def persistentProb (ℓ : ι → ℝ) (i : ι) : ℝ :=
  ℓ i / totPers ℓ

@[simp, grind =]
lemma persistentProb_apply (ℓ : ι → ℝ) (i : ι) :
    persistentProb ℓ i = ℓ i / totPers ℓ := rfl

/-- Nonnegativity of `persistentProb` for nonnegative lifetime vectors. -/
theorem persistentProb_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (i : ι) :
    0 ≤ persistentProb ℓ i :=
  div_nonneg (hℓ i) (totPers_nonneg hℓ)

/-- Upper bound `persistentProb ℓ i ≤ 1` for nonnegative lifetime vectors. -/
theorem persistentProb_le_one {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (i : ι) :
    persistentProb ℓ i ≤ 1 := by
  by_cases htot : totPers ℓ = 0
  · rw [persistentProb_apply, htot, div_zero]
    exact zero_le_one
  · have hpos : 0 < totPers ℓ := lt_of_le_of_ne (totPers_nonneg hℓ) (Ne.symm htot)
    rw [persistentProb_apply, div_le_one hpos]
    exact (le_maxPers ℓ i).trans (maxPers_le_totPers hℓ)

/-- The lifetime weights `persistentProb ℓ` sum to $1$ whenever `totPers ℓ ≠ 0`. -/
theorem sum_persistentProb {ℓ : ι → ℝ} (htot : totPers ℓ ≠ 0) :
    ∑ i, persistentProb ℓ i = 1 := by
  simp_rw [persistentProb_apply, ← Finset.sum_div, ← totPers_apply, div_self htot]

/-- Scale invariance of `persistentProb` under positive rescaling $c > 0$. -/
theorem persistentProb_smul_pos {c : ℝ} (hc : 0 < c) (ℓ : ι → ℝ) (i : ι) :
    persistentProb (c • ℓ) i = persistentProb ℓ i := by
  rw [persistentProb_apply, Pi.smul_apply, smul_eq_mul, totPers_smul,
    mul_div_mul_left _ _ hc.ne', persistentProb_apply]

/-- Genuine `PMF ι` probability distribution associated to a nonnegative lifetime vector $\ell$
with strictly positive total persistence. -/
def persistentPMF (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (htot : 0 < totPers ℓ) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (persistentProb ℓ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ persistentProb_nonneg hℓ i),
      sum_persistentProb htot.ne', ENNReal.ofReal_one])

@[simp, grind =]
lemma persistentPMF_apply (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (htot : 0 < totPers ℓ) (i : ι) :
    persistentPMF ℓ hℓ htot i = ENNReal.ofReal (persistentProb ℓ i) := rfl

/-- Base-$2$ persistent Shannon entropy $E(\ell) = -\sum_i p_i \log_2 p_i$ of a finite lifetime
vector $\ell : \iota \to \mathbb{R}$, with $0 \log_2 0 = 0$. -/
def persistentEntropy (ℓ : ι → ℝ) : ℝ :=
  -∑ i, persistentProb ℓ i * Real.logb 2 (persistentProb ℓ i)

lemma persistentEntropy_def (ℓ : ι → ℝ) :
    persistentEntropy ℓ = -∑ i, persistentProb ℓ i * Real.logb 2 (persistentProb ℓ i) := rfl

/-- Persistent entropy of a finite persistence diagram $D : \iota \to \mathbb{R} \times
\mathbb{R}$. -/
def diagramPersistentEntropy (D : ι → ℝ × ℝ) : ℝ :=
  persistentEntropy (fun i ↦ persistenceLifespan (D i))

@[simp, grind =]
lemma diagramPersistentEntropy_apply (D : ι → ℝ × ℝ) :
    diagramPersistentEntropy D = persistentEntropy (fun i ↦ persistenceLifespan (D i)) := rfl

/-- Normalized persistent entropy $E(\ell) / \log_2 |\iota|$, normalizing for the number of
persistence pairs when $1 < |\iota|$. -/
def normalizedPersistentEntropy (ℓ : ι → ℝ) : ℝ :=
  persistentEntropy ℓ / Real.logb 2 (Fintype.card ι : ℝ)

@[simp, grind =]
lemma normalizedPersistentEntropy_apply (ℓ : ι → ℝ) :
    normalizedPersistentEntropy ℓ = persistentEntropy ℓ / Real.logb 2 (Fintype.card ι : ℝ) := rfl

/-- Reformulation of `persistentEntropy` via `Real.negMulLog` divided by $\log 2$. -/
theorem persistentEntropy_eq_sum_negMulLog_div_log_two (ℓ : ι → ℝ) :
    persistentEntropy ℓ = (∑ i, Real.negMulLog (persistentProb ℓ i)) / Real.log 2 := by
  rw [persistentEntropy_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

@[simp, grind =]
lemma persistentEntropy_zero : persistentEntropy (0 : ι → ℝ) = 0 := by
  simp [persistentEntropy, persistentProb]

/-- Scale invariance of `persistentEntropy` under positive rescaling $c > 0$. -/
theorem persistentEntropy_smul_pos {c : ℝ} (hc : 0 < c) (ℓ : ι → ℝ) :
    persistentEntropy (c • ℓ) = persistentEntropy ℓ := by
  simp_rw [persistentEntropy_def, persistentProb_smul_pos hc]

/-- Nonnegativity of `persistentEntropy` for nonnegative lifetime vectors. -/
theorem persistentEntropy_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    0 ≤ persistentEntropy ℓ := by
  rw [persistentEntropy_eq_sum_negMulLog_div_log_two]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Real.log_pos one_lt_two).le
  exact Real.negMulLog_nonneg (persistentProb_nonneg hℓ i) (persistentProb_le_one hℓ i)

/-- Single-loop concentration: when a single index $i_0$ carries strictly positive lifetime and all
other indices have lifetime $0$, `persistentEntropy ℓ = 0`. -/
theorem persistentEntropy_single_pos_eq_zero {ℓ : ι → ℝ} {i₀ : ι} (hi₀ : 0 < ℓ i₀)
    (hother : ∀ j ≠ i₀, ℓ j = 0) : persistentEntropy ℓ = 0 := by
  have htot : totPers ℓ = ℓ i₀ :=
    Finset.sum_eq_single i₀ (fun j _ hj ↦ hother j hj) (fun h ↦ absurd (Finset.mem_univ i₀) h)
  rw [persistentEntropy_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = i₀
  · subst hj
    rw [persistentProb_apply, htot, div_self hi₀.ne', Real.logb_one, mul_zero]
  · rw [persistentProb_apply, hother j hj, zero_div, zero_mul]

private lemma negMulLog_sub_mul_log_card_le [Nonempty ι] {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p - p * Real.log (Fintype.card ι : ℝ) ≤
      (Fintype.card ι : ℝ)⁻¹ - p := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hneg := Real.negMulLog_le_one_sub_self (x := p * Fintype.card ι)
    (mul_nonneg hp hcard_pos.le)
  rw [Real.negMulLog_mul] at hneg
  have hdiv_le := div_le_div_of_nonneg_right hneg hcard_pos.le
  have hlhs : ((Fintype.card ι : ℝ) * Real.negMulLog p +
      p * Real.negMulLog (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) =
      Real.negMulLog p - p * Real.log (Fintype.card ι : ℝ) := by
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    simp only [Real.negMulLog]
    field_simp [hcard_ne]
    ring
  have hrhs : (1 - p * (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ - p := by
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hcard_ne]
  linarith

private lemma negMulLog_sub_mul_log_card_lt [Nonempty ι] {p : ℝ} (hp : 0 ≤ p)
    (hne : p * (Fintype.card ι : ℝ) ≠ 1) :
    Real.negMulLog p - p * Real.log (Fintype.card ι : ℝ) <
      (Fintype.card ι : ℝ)⁻¹ - p := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hstrict := Real.negMulLog_lt_one_sub_self (mul_nonneg hp hcard_pos.le) hne
  rw [Real.negMulLog_mul] at hstrict
  have hdiv_lt := div_lt_div_of_pos_right hstrict hcard_pos
  have hlhs : ((Fintype.card ι : ℝ) * Real.negMulLog p +
      p * Real.negMulLog (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) =
      Real.negMulLog p - p * Real.log (Fintype.card ι : ℝ) := by
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    simp only [Real.negMulLog]
    field_simp [hcard_ne]
    ring
  have hrhs : (1 - p * (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ - p := by
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hcard_ne]
  linarith

/-- Sharp Gibbs upper bound: for any nonnegative lifetime vector $\ell$ on a nonempty finite index
type $\iota$, `persistentEntropy ℓ ≤ Real.logb 2 (Fintype.card ι)`. -/
theorem persistentEntropy_le_logb_card [Nonempty ι] {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    persistentEntropy ℓ ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases htot : totPers ℓ = 0
  · have hzero : persistentEntropy ℓ = 0 := by
      rw [persistentEntropy_def, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [persistentProb_apply, htot, div_zero, zero_mul]
    rw [hzero, Real.logb]
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2.le
  · have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [persistentEntropy_eq_sum_negMulLog_div_log_two, Real.logb,
      div_le_div_iff_of_pos_right hlog2]
    calc
      ∑ i, Real.negMulLog (persistentProb ℓ i)
        ≤ ∑ i, (persistentProb ℓ i * Real.log (Fintype.card ι : ℝ) +
            ((Fintype.card ι : ℝ)⁻¹ - persistentProb ℓ i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [negMulLog_sub_mul_log_card_le (ι := ι) (persistentProb_nonneg hℓ i)]
      _ = (∑ i, persistentProb ℓ i) * Real.log (Fintype.card ι : ℝ) +
            ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ - ∑ i, persistentProb ℓ i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.log (Fintype.card ι : ℝ) := by
          rw [sum_persistentProb htot, mul_inv_cancel₀ hcard_pos.ne']
          ring

/-- Equality characterization in the Gibbs upper bound: for $\ell \ge 0$ with $\sum_i \ell_i > 0$,
`persistentEntropy ℓ = Real.logb 2 (Fintype.card ι)` holds if and only if all lifetimes are equal
to `avgPers ℓ`. -/
theorem persistentEntropy_eq_logb_card_iff [Nonempty ι] {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    (htot : 0 < totPers ℓ) :
    persistentEntropy ℓ = Real.logb 2 (Fintype.card ι : ℝ) ↔
      ∀ i, ℓ i = avgPers ℓ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    rw [persistentEntropy_eq_sum_negMulLog_div_log_two, Real.logb,
      div_eq_div_iff hlog2.ne' hlog2.ne'] at heq
    have hsum_eq : ∑ i, Real.negMulLog (persistentProb ℓ i) = Real.log (Fintype.card ι : ℝ) :=
      mul_right_cancel₀ hlog2.ne' heq
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ((Fintype.card ι : ℝ)⁻¹ - persistentProb ℓ i) -
          (Real.negMulLog (persistentProb ℓ i) -
            persistentProb ℓ i * Real.log (Fintype.card ι : ℝ)) :=
      fun i _ ↦ sub_nonneg.mpr (negMulLog_sub_mul_log_card_le (persistentProb_nonneg hℓ i))
    have hdiff_sum_zero : ∑ i, (((Fintype.card ι : ℝ)⁻¹ - persistentProb ℓ i) -
        (Real.negMulLog (persistentProb ℓ i) -
          persistentProb ℓ i * Real.log (Fintype.card ι : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne',
        ← Finset.sum_mul, sum_persistentProb htot.ne', hsum_eq]
      ring
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum_zero
    intro i
    by_contra hne
    have hpi_ne_one : persistentProb ℓ i * (Fintype.card ι : ℝ) ≠ 1 := by
      intro hmul
      apply hne
      rw [persistentProb_apply, div_mul_eq_mul_div, div_eq_one_iff_eq htot.ne'] at hmul
      rw [avgPers_apply, eq_div_iff hcard_pos.ne']
      exact hmul
    have hstrict := negMulLog_sub_mul_log_card_lt (persistentProb_nonneg hℓ i) hpi_ne_one
    linarith [hall_zero i (Finset.mem_univ i)]
  · intro hunif
    have hprob : ∀ i, persistentProb ℓ i = (Fintype.card ι : ℝ)⁻¹ := by
      intro i
      rw [persistentProb_apply, hunif i, avgPers_apply]
      have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
      have htot_ne : totPers ℓ ≠ 0 := htot.ne'
      field_simp [hcard_ne, htot_ne]
    rw [persistentEntropy_def]
    simp_rw [hprob, Real.logb_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hcard_ne]

/-- A constant positive lifetime vector $(c, \dots, c)$ attains the maximum persistent entropy
$\log_2 |\iota|$. -/
theorem persistentEntropy_const_eq_logb_card [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    persistentEntropy (fun _ : ι ↦ c) = Real.logb 2 (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htot : 0 < totPers (fun _ : ι ↦ c) := by
    simp only [totPers, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    positivity
  rw [persistentEntropy_eq_logb_card_iff (fun _ ↦ hc.le) htot]
  intro i
  simp [avgPers, totPers, mul_div_cancel_left₀ c hcard_pos.ne']

/-- When $1 < |\iota|$, normalized persistent entropy takes values in $[0, 1]$ for all nonnegative
lifetime vectors. -/
theorem normalizedPersistentEntropy_mem_Icc {ℓ : ι → ℝ} (hcard : 1 < Fintype.card ι)
    (hℓ : ∀ i, 0 ≤ ℓ i) :
    0 ≤ normalizedPersistentEntropy ℓ ∧ normalizedPersistentEntropy ℓ ≤ 1 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  have hlog_pos : 0 < Real.logb 2 (Fintype.card ι : ℝ) :=
    div_pos (Real.log_pos (Nat.one_lt_cast.mpr hcard)) (Real.log_pos one_lt_two)
  exact ⟨div_nonneg (persistentEntropy_nonneg hℓ) hlog_pos.le,
    (div_le_one hlog_pos).mpr (persistentEntropy_le_logb_card hℓ)⟩

/-- Equal positive lifetimes $(c, \dots, c)$ achieve normalized persistent entropy $1$ when
$1 < |\iota|$, explaining why normalized persistent entropy approaches $1$ in the fixed-point
regime with many equal low-lifetime pairs. -/
theorem normalizedPersistentEntropy_const_eq_one {c : ℝ} (hcard : 1 < Fintype.card ι)
    (hc : 0 < c) :
    normalizedPersistentEntropy (fun _ : ι ↦ c) = 1 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  have hlog_pos : 0 < Real.logb 2 (Fintype.card ι : ℝ) :=
    div_pos (Real.log_pos (Nat.one_lt_cast.mpr hcard)) (Real.log_pos one_lt_two)
  rw [normalizedPersistentEntropy_apply, persistentEntropy_const_eq_logb_card hc,
    div_self hlog_pos.ne']

/-- Continuity of `persistentEntropy` on the positive-total-persistence cone
$\{\ell : \iota \to \mathbb{R} \mid 0 < \sum_i \ell_i\}$. -/
theorem continuousOn_persistentEntropy :
    ContinuousOn (persistentEntropy : (ι → ℝ) → ℝ) {ℓ | 0 < totPers ℓ} := by
  have htot_cont : Continuous (totPers : (ι → ℝ) → ℝ) := by
    unfold totPers
    fun_prop
  have hprob_cont : ∀ i : ι, ContinuousOn (fun ℓ : ι → ℝ ↦ persistentProb ℓ i)
      {ℓ | 0 < totPers ℓ} := fun i ↦
    (continuous_apply i).continuousOn.div htot_cont.continuousOn (fun _ hℓ ↦ hℓ.ne')
  have hsum_cont : ContinuousOn (fun ℓ : ι → ℝ ↦ ∑ i, Real.negMulLog (persistentProb ℓ i))
      {ℓ | 0 < totPers ℓ} :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      Real.continuous_negMulLog.comp_continuousOn (hprob_cont i)
  have heq : (persistentEntropy : (ι → ℝ) → ℝ) =
      fun ℓ ↦ (∑ i, Real.negMulLog (persistentProb ℓ i)) / Real.log 2 :=
    funext persistentEntropy_eq_sum_negMulLog_div_log_two
  rw [heq]
  exact hsum_cont.div_const _

private lemma norm_le_sum_norm_pi (v : ι → ℝ) : ∑ i, |v i| ≤ Fintype.card ι * ‖v‖ := by
  calc
    ∑ i, |v i| ≤ ∑ _i : ι, ‖v‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm v i
    _ = Fintype.card ι * ‖v‖ := by simp

/-- Explicit Lipschitz continuity of `persistentEntropy` on every strictly positive orthant
$\{\ell : \iota \to \mathbb{R} \mid \forall i,\, \delta \le \ell_i\}$ with $\delta > 0$. -/
theorem lipschitzOnWith_persistentEntropy_of_ge_pos [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith
      (Real.toNNReal ((2 * (Real.log (Fintype.card ι : ℝ) + 1)) / (δ * Real.log 2)))
      (persistentEntropy : (ι → ℝ) → ℝ) {ℓ | ∀ i, δ ≤ ℓ i} := by
  set S : Set (ι → ℝ) := {ℓ | ∀ i, δ ≤ ℓ i}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab i
    calc
      δ = (a + b) * δ := by rw [hab, one_mul]
      _ = a * δ + b * δ := add_mul a b δ
      _ ≤ a * x i + b * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
          (mul_le_mul_of_nonneg_left (hy i) hb)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (2 * (Real.log (Fintype.card ι : ℝ) + 1)) / (δ * Real.log 2)
  have hC_nn : 0 ≤ C := by
    have hlogN : 0 ≤ Real.log (Fintype.card ι : ℝ) := Real.log_nonneg hcard_ge1
    positivity
  have htot_ge : ∀ ℓ ∈ S, (Fintype.card ι : ℝ) * δ ≤ totPers ℓ := fun ℓ hℓ ↦ by
    calc
      (Fintype.card ι : ℝ) * δ = ∑ _i : ι, δ := by simp
      _ ≤ ∑ i, ℓ i := Finset.sum_le_sum fun i _ ↦ hℓ i
  let totL : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, ContinuousLinearMap.proj j
  have htot_fderiv : ∀ ℓ : ι → ℝ, HasFDerivAt totPers totL ℓ := fun ℓ ↦ by
    change HasFDerivAt (fun x : ι → ℝ ↦ ∑ j : ι, x j) totL ℓ
    exact HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
  let probL (ℓ : ι → ℝ) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
    (totPers ℓ ^ 2)⁻¹ •
      (totPers ℓ • ContinuousLinearMap.proj i - ℓ i • totL)
  have hprob_fderiv : ∀ ℓ ∈ S, ∀ i : ι,
      HasFDerivAt (fun x ↦ persistentProb x i) (probL ℓ i) ℓ := by
    intro ℓ hℓ i
    have htot_pos : 0 < totPers ℓ := (mul_pos hcard_pos hδ).trans_le (htot_ge ℓ hℓ)
    have hinv : HasFDerivAt (fun x ↦ (totPers x)⁻¹) (-(totPers ℓ ^ 2)⁻¹ • totL) ℓ := by
      have hcomp := (hasDerivAt_inv htot_pos.ne').comp_hasFDerivAt ℓ (htot_fderiv ℓ)
      refine hcomp.congr_fderiv ?_
      ext v
      simp
    have hmul := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
      (x := ℓ)).mul hinv
    refine hmul.congr_fderiv ?_
    ext v
    simp only [probL, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have htot_ne : totPers ℓ ≠ 0 := htot_pos.ne'
    field_simp [htot_ne]
    ring
  let entL (ℓ : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
    (Real.log 2)⁻¹ • ∑ i : ι, (-Real.log (persistentProb ℓ i) - 1) • probL ℓ i
  have hent_fderiv : ∀ ℓ ∈ S, HasFDerivWithinAt persistentEntropy (entL ℓ) S ℓ := by
    intro ℓ hℓ
    have htot_pos : 0 < totPers ℓ := (mul_pos hcard_pos hδ).trans_le (htot_ge ℓ hℓ)
    have heq : (persistentEntropy : (ι → ℝ) → ℝ) =
        fun x ↦ (Real.log 2)⁻¹ * ∑ i, Real.negMulLog (persistentProb x i) := by
      ext x
      rw [persistentEntropy_eq_sum_negMulLog_div_log_two, div_eq_inv_mul]
    rw [heq]
    have hsum : HasFDerivAt (fun x ↦ ∑ i, Real.negMulLog (persistentProb x i))
        (∑ i, (-Real.log (persistentProb ℓ i) - 1) • probL ℓ i) ℓ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hpi_pos : 0 < persistentProb ℓ i := div_pos (hδ.trans_le (hℓ i)) htot_pos
      exact (Real.hasDerivAt_negMulLog hpi_pos.ne').comp_hasFDerivAt ℓ (hprob_fderiv ℓ hℓ i)
    exact (hsum.const_smul (Real.log 2)⁻¹).hasFDerivWithinAt
  have hbound : ∀ ℓ ∈ S, ‖entL ℓ‖₊ ≤ Real.toNNReal C := by
    intro ℓ hℓ
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC_nn]
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun v ↦ ?_
    have htot_pos : 0 < totPers ℓ := (mul_pos hcard_pos hδ).trans_le (htot_ge ℓ hℓ)
    have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i ↦ hδ.le.trans (hℓ i)
    have hsum_probL : ∑ i : ι, probL ℓ i v = 0 := by
      simp only [probL, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, totL, sum_apply,
        smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← totPers_apply, ← totPers_apply, sub_self, mul_zero]
    have hent_eval : entL ℓ v =
        (Real.log 2)⁻¹ * ∑ i : ι, (-Real.log (persistentProb ℓ i)) * (probL ℓ i v) := by
      simp only [entL, smul_apply, sum_apply, smul_eq_mul]
      congr 1
      have : ∑ i : ι, (-Real.log (persistentProb ℓ i) - 1) * probL ℓ i v =
          (∑ i : ι, (-Real.log (persistentProb ℓ i)) * probL ℓ i v) - ∑ i : ι, probL ℓ i v := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hsum_probL, sub_zero]
    rw [Real.norm_eq_abs, hent_eval, abs_mul, abs_of_pos (inv_pos.mpr hlog2)]
    have hterm_bound : |∑ i : ι, (-Real.log (persistentProb ℓ i)) * probL ℓ i v| ≤
        (2 * (Real.log (Fintype.card ι : ℝ) + 1) / δ) * ‖v‖ := by
      have hsplit : ∀ i : ι, (-Real.log (persistentProb ℓ i)) * probL ℓ i v =
          (Real.negMulLog (persistentProb ℓ i) / ℓ i) * v i -
          Real.negMulLog (persistentProb ℓ i) * ((∑ j, v j) / totPers ℓ) := by
        intro i
        have hℓi_ne : ℓ i ≠ 0 := (hδ.trans_le (hℓ i)).ne'
        have htot_ne : totPers ℓ ≠ 0 := htot_pos.ne'
        simp only [probL, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, totL, sum_apply,
          smul_eq_mul, Real.negMulLog, persistentProb_apply]
        field_simp [htot_ne, hℓi_ne]
        ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum_negMulLog_le : ∑ i : ι, Real.negMulLog (persistentProb ℓ i) ≤
          Real.log (Fintype.card ι : ℝ) := by
        have hpe := persistentEntropy_le_logb_card hℓ_nn
        rw [persistentEntropy_eq_sum_negMulLog_div_log_two, Real.logb,
          div_le_div_iff_of_pos_right hlog2] at hpe
        exact hpe
      have hnegMulLog_nn : ∀ i : ι, 0 ≤ Real.negMulLog (persistentProb ℓ i) := fun i ↦
        Real.negMulLog_nonneg (persistentProb_nonneg hℓ_nn i) (persistentProb_le_one hℓ_nn i)
      have h1 : |∑ i : ι, (Real.negMulLog (persistentProb ℓ i) / ℓ i) * v i| ≤
          (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ := by
        calc
          |∑ i : ι, (Real.negMulLog (persistentProb ℓ i) / ℓ i) * v i|
            ≤ ∑ i : ι, |(Real.negMulLog (persistentProb ℓ i) / ℓ i) * v i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : ι, (Real.negMulLog (persistentProb ℓ i) / ℓ i) * |v i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (div_nonneg (hnegMulLog_nn i) (hℓ_nn i))]
          _ ≤ ∑ i : ι, (Real.negMulLog (persistentProb ℓ i) / δ) * ‖v‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul ?_ (norm_le_pi_norm v i) (abs_nonneg _)
                (div_nonneg (hnegMulLog_nn i) hδ.le)
              exact div_le_div_of_nonneg_left (hnegMulLog_nn i) hδ (hℓ i)
          _ = ((∑ i : ι, Real.negMulLog (persistentProb ℓ i)) / δ) * ‖v‖ := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
          _ ≤ (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ := by gcongr
      have h2 : |(∑ i : ι, Real.negMulLog (persistentProb ℓ i)) * ((∑ j, v j) / totPers ℓ)| ≤
          (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ := by
        have hv_div : |∑ j, v j| / totPers ℓ ≤ ‖v‖ / δ := by
          calc
            |∑ j, v j| / totPers ℓ ≤ (∑ j, |v j|) / totPers ℓ :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) htot_pos.le
            _ ≤ ((Fintype.card ι : ℝ) * ‖v‖) / ((Fintype.card ι : ℝ) * δ) :=
              div_le_div₀ (by positivity) (norm_le_sum_norm_pi v)
                (mul_pos hcard_pos hδ) (htot_ge ℓ hℓ)
            _ = ‖v‖ / δ := mul_div_mul_left ‖v‖ δ hcard_pos.ne'
        rw [abs_mul, abs_div,
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnegMulLog_nn i),
          abs_of_pos htot_pos]
        calc
          (∑ i : ι, Real.negMulLog (persistentProb ℓ i)) * (|∑ j, v j| / totPers ℓ)
            ≤ Real.log (Fintype.card ι : ℝ) * (‖v‖ / δ) :=
              mul_le_mul hsum_negMulLog_le hv_div (by positivity) (Real.log_nonneg hcard_ge1)
          _ = (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ := by ring
      have hsub := abs_sub (∑ i : ι, (Real.negMulLog (persistentProb ℓ i) / ℓ i) * v i)
        ((∑ i : ι, Real.negMulLog (persistentProb ℓ i)) * ((∑ j, v j) / totPers ℓ))
      have hextra : 0 ≤ (2 / δ) * ‖v‖ := by positivity
      linarith [show (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ +
          (Real.log (Fintype.card ι : ℝ) / δ) * ‖v‖ + (2 / δ) * ‖v‖ =
          (2 * (Real.log (Fintype.card ι : ℝ) + 1) / δ) * ‖v‖ by ring]
    calc
      (Real.log 2)⁻¹ * |∑ i : ι, (-Real.log (persistentProb ℓ i)) * probL ℓ i v|
        ≤ (Real.log 2)⁻¹ * ((2 * (Real.log (Fintype.card ι : ℝ) + 1) / δ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hterm_bound (inv_nonneg.mpr hlog2.le)
      _ = C * ‖v‖ := by dsimp [C]; ring
  exact hS_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hent_fderiv hbound

/-- Failure of global Lipschitz continuity at the boundary of the nonnegative orthant: on two-bar
lifetime vectors $\mathrm{Fin}\,2 \to \mathbb{R}$, for every candidate constant $K \ge 0$ there
exists $\varepsilon > 0$ such that the two-bar perturbation $(1, \varepsilon)$ of the single-bar
diagram $(1, 0)$ violates $|E(1, \varepsilon) - E(1, 0)| \le K \|(1, \varepsilon) - (1, 0)\|$. -/
theorem not_globally_lipschitz_persistentEntropy_at_boundary (K : ℝ≥0) :
    ¬ LipschitzOnWith K (persistentEntropy : (Fin 2 → ℝ) → ℝ)
      {ℓ | (∀ i, 0 ≤ ℓ i) ∧ 0 < totPers ℓ} := by
  intro hlip
  set m : ℝ := 2 * (K : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  set ε : ℝ := (2 : ℝ) ^ (-m)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos zero_lt_two _
  let ℓ₀ : Fin 2 → ℝ := ![1, 0]
  let ℓ₁ : Fin 2 → ℝ := ![1, ε]
  have hℓ₀_mem : ℓ₀ ∈ {ℓ : Fin 2 → ℝ | (∀ i, 0 ≤ ℓ i) ∧ 0 < totPers ℓ} := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [ℓ₀]
    · simp [totPers, Fin.sum_univ_two, ℓ₀]
  have hℓ₁_mem : ℓ₁ ∈ {ℓ : Fin 2 → ℝ | (∀ i, 0 ≤ ℓ i) ∧ 0 < totPers ℓ} := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [ℓ₁, hε_pos.le]
    · simp [totPers, Fin.sum_univ_two, ℓ₁]; linarith
  have hdist_le := hlip.dist_le_mul ℓ₁ hℓ₁_mem ℓ₀ hℓ₀_mem
  have hE0 : persistentEntropy ℓ₀ = 0 :=
    persistentEntropy_single_pos_eq_zero (i₀ := 0) (by simp [ℓ₀]) (by
      intro j hj; fin_cases j
      · exact absurd rfl hj
      · simp [ℓ₀])
  have hnorm : dist ℓ₁ ℓ₀ = ε := by
    rw [dist_eq_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hε_pos.le]
      intro i
      fin_cases i
      · simp [ℓ₁, ℓ₀, hε_pos.le]
      · simp [ℓ₁, ℓ₀, abs_of_pos hε_pos]
    · have h1 := norm_le_pi_norm (ℓ₁ - ℓ₀) 1
      simpa [ℓ₁, ℓ₀, abs_of_pos hε_pos] using h1
  have htot₁ : totPers ℓ₁ = 1 + ε := by simp [totPers, Fin.sum_univ_two, ℓ₁]
  have hℓ₁_nn : ∀ i, 0 ≤ ℓ₁ i := hℓ₁_mem.1
  have hterm0_nn : 0 ≤ -(persistentProb ℓ₁ 0 * Real.logb 2 (persistentProb ℓ₁ 0)) := by
    have hp0_nn : 0 ≤ persistentProb ℓ₁ 0 := persistentProb_nonneg hℓ₁_nn 0
    have hp0_le1 : persistentProb ℓ₁ 0 ≤ 1 := persistentProb_le_one hℓ₁_nn 0
    have hlog_np : Real.logb 2 (persistentProb ℓ₁ 0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp0_nn hp0_le1)
        (Real.log_pos one_lt_two).le
    nlinarith
  have hterm1_ge : (K : ℝ) * ε < -(persistentProb ℓ₁ 1 * Real.logb 2 (persistentProb ℓ₁ 1)) := by
    have hε_lt_one : ε < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hm_pos)
    have hp1_eq : persistentProb ℓ₁ 1 = ε / (1 + ε) := by
      rw [persistentProb_apply, htot₁]; simp [ℓ₁]
    rw [hp1_eq]
    have hdiv_pos : 0 < ε / (1 + ε) := by positivity
    have hdiv_lt_eps : ε / (1 + ε) < ε := div_lt_self hε_pos (by linarith)
    have hlog_lt : Real.logb 2 (ε / (1 + ε)) < -m := by
      have h1 : Real.logb 2 (ε / (1 + ε)) < Real.logb 2 ε :=
        div_lt_div_of_pos_right (Real.log_lt_log hdiv_pos hdiv_lt_eps) (Real.log_pos one_lt_two)
      have h2 : Real.logb 2 ε = -m := Real.logb_rpow zero_lt_two (by norm_num)
      linarith
    have hhalf : ε / 2 < ε / (1 + ε) :=
      div_lt_div_of_pos_left hε_pos (by linarith) (by linarith)
    calc
      (K : ℝ) * ε < (ε / 2) * m := by dsimp [m]; nlinarith
      _ < (ε / (1 + ε)) * (-Real.logb 2 (ε / (1 + ε))) :=
          mul_lt_mul hhalf (by linarith) hm_pos hdiv_pos.le
      _ = -(ε / (1 + ε) * Real.logb 2 (ε / (1 + ε))) := by ring
  have hE1_gt : (K : ℝ) * ε < persistentEntropy ℓ₁ := by
    rw [persistentEntropy_def, Fin.sum_univ_two, neg_add]
    linarith
  rw [hE0, Real.dist_eq, sub_zero, hnorm,
    abs_of_pos ((mul_nonneg K.coe_nonneg hε_pos.le).trans_lt hE1_gt)] at hdist_le
  linarith

/-- Failure of global Lipschitz continuity even on strictly positive off-diagonal lifetime
vectors `{ℓ : Fin 2 → ℝ | ∀ i, 0 < ℓ i}`: for every candidate constant `K : ℝ≥0`,
`persistentEntropy` is not `K`-Lipschitz on `(0, ∞)²`. -/
theorem not_lipschitzOnWith_persistentEntropy_pos (K : ℝ≥0) :
    ¬ LipschitzOnWith K (persistentEntropy : (Fin 2 → ℝ) → ℝ) {ℓ | ∀ i, 0 < ℓ i} := by
  intro hlip
  apply not_globally_lipschitz_persistentEntropy_at_boundary K
  have hopen : IsOpen {ℓ : Fin 2 → ℝ | 0 < totPers ℓ} :=
    isOpen_lt continuous_const (by unfold totPers; fun_prop)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let xSeq (n : ℕ) : Fin 2 → ℝ := fun i ↦ x i + δ n
  let ySeq (n : ℕ) : Fin 2 → ℝ := fun i ↦ y i + δ n
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hx_tendsto : Tendsto xSeq atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := x i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hy_tendsto : Tendsto ySeq atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := y i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hx_ent : Tendsto (fun n ↦ persistentEntropy (xSeq n)) atTop (𝓝 (persistentEntropy x)) :=
    (continuousOn_persistentEntropy.continuousAt (hopen.mem_nhds hx.2)).tendsto.comp hx_tendsto
  have hy_ent : Tendsto (fun n ↦ persistentEntropy (ySeq n)) atTop (𝓝 (persistentEntropy y)) :=
    (continuousOn_persistentEntropy.continuousAt (hopen.mem_nhds hy.2)).tendsto.comp hy_tendsto
  refine le_of_tendsto' (hx_ent.dist hy_ent) fun n ↦ ?_
  have hdist : dist (xSeq n) (ySeq n) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp [xSeq, ySeq]
  rw [← hdist]
  exact hlip.dist_le_mul (xSeq n) (fun i ↦ add_pos_of_nonneg_of_pos (hx.1 i) (hδ_pos n))
    (ySeq n) (fun i ↦ add_pos_of_nonneg_of_pos (hy.1 i) (hδ_pos n))

end PersistentEntropy

/-! ### 3. Exponential Forbidden-Region and Box-Bound Penalties -/

section ForbiddenPenalties

/-- Default exponential stiffness parameter $a = 100$ for forbidden-region regularization. -/
def defaultPenaltyStiffness : ℝ := 100

@[simp, grind =]
lemma defaultPenaltyStiffness_eq : defaultPenaltyStiffness = 100 := rfl

/-- Exponential forbidden-region penalty $\mathcal{L}_p(\mu) = \exp(a\, f(\mu))$ for stiffness
$a \in \mathbb{R}$ and signed constraint function $f : P \to \mathbb{R}$ (positive inside the
forbidden region, negative in the allowable interior). -/
def forbiddenPenalty {P : Type*} (a : ℝ) (f : P → ℝ) (μ : P) : ℝ :=
  Real.exp (a * f μ)

@[simp, grind =]
lemma forbiddenPenalty_apply {P : Type*} (a : ℝ) (f : P → ℝ) (μ : P) :
    forbiddenPenalty a f μ = Real.exp (a * f μ) := rfl

/-- `forbiddenPenalty` is strictly positive everywhere. -/
theorem forbiddenPenalty_pos {P : Type*} (a : ℝ) (f : P → ℝ) (μ : P) :
    0 < forbiddenPenalty a f μ :=
  Real.exp_pos _

/-- On the constraint boundary $f(\mu) = 0$, `forbiddenPenalty a f μ = 1`. -/
theorem forbiddenPenalty_eq_one_of_eq_zero {P : Type*} (a : ℝ) {f : P → ℝ} {μ : P}
    (hf : f μ = 0) : forbiddenPenalty a f μ = 1 := by
  simp [forbiddenPenalty, hf]

/-- For stiffness $a > 0$, `1 < forbiddenPenalty a f μ` iff $\mu$ lies strictly inside the
forbidden region ($f(\mu) > 0$). -/
theorem one_lt_forbiddenPenalty_iff {P : Type*} {a : ℝ} (ha : 0 < a) (f : P → ℝ) (μ : P) :
    1 < forbiddenPenalty a f μ ↔ 0 < f μ := by
  rw [forbiddenPenalty_apply, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left ha]

/-- For stiffness $a > 0$, `forbiddenPenalty a f μ < 1` iff $\mu$ lies strictly in the allowable
exterior ($f(\mu) < 0$). -/
theorem forbiddenPenalty_lt_one_iff {P : Type*} {a : ℝ} (ha : 0 < a) (f : P → ℝ) (μ : P) :
    forbiddenPenalty a f μ < 1 ↔ f μ < 0 := by
  rw [forbiddenPenalty_apply, Real.exp_lt_one_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg ha h⟩

/-- Chain-rule Fréchet derivative of `forbiddenPenalty a f`: if $f$ has Fréchet derivative $df$ at
$\mu$, then `forbiddenPenalty a f` has Fréchet derivative $(a \exp(a f(\mu))) \cdot df$ at $\mu$. -/
theorem hasFDerivAt_forbiddenPenalty {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : ℝ) {f : P → ℝ} {df : P →L[ℝ] ℝ} {μ : P} (hf : HasFDerivAt f df μ) :
    HasFDerivAt (forbiddenPenalty a f) ((a * Real.exp (a * f μ)) • df) μ := by
  have hlin : HasFDerivAt (fun x ↦ a * f x) (a • df) μ := hf.const_smul a
  have hexp := (Real.hasDerivAt_exp (a * f μ)).comp_hasFDerivAt μ hlin
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Convexity of `forbiddenPenalty a f` on a convex set $s$ whenever $0 \le a$ and $f$ is convex
on $s$. -/
theorem convexOn_forbiddenPenalty {P : Type*} [AddCommMonoid P] [Module ℝ P] {s : Set P}
    {a : ℝ} (ha : 0 ≤ a) {f : P → ℝ} (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ s (forbiddenPenalty a f) := by
  refine ⟨hf.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [forbiddenPenalty_apply]
  have h1 : a * f (u • x + v • y) ≤ u * (a * f x) + v * (a * f y) := by
    calc
      a * f (u • x + v • y) ≤ a * (u * f x + v * f y) :=
        mul_le_mul_of_nonneg_left (hf.2 hx hy hu hv huv) ha
      _ = u * (a * f x) + v * (a * f y) := by ring
  exact (Real.exp_le_exp.mpr h1).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv)

/-- Exterior barrier limit: when $f(\mu) < 0$, $\exp(a f(\mu)) \to 0$ as $a \to +\infty$. -/
theorem tendsto_forbiddenPenalty_atTop_of_neg {P : Type*} {f : P → ℝ} {μ : P} (hf : f μ < 0) :
    Tendsto (fun a : ℝ ↦ forbiddenPenalty a f μ) atTop (𝓝 0) := by
  simp only [forbiddenPenalty_apply]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hf)

/-- Interior barrier blowup: when $f(\mu) > 0$, $\exp(a f(\mu)) \to +\infty$ as $a \to +\infty$. -/
theorem tendsto_forbiddenPenalty_atTop_of_pos {P : Type*} {f : P → ℝ} {μ : P} (hf : 0 < f μ) :
    Tendsto (fun a : ℝ ↦ forbiddenPenalty a f μ) atTop atTop := by
  simp only [forbiddenPenalty_apply]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hf)

/-- Vanishing-stiffness limit: as $a \to 0^+$, $\exp(a f(\mu)) \to 1$ and the gradient scale factor
$a \exp(a f(\mu)) \to 0$. -/
theorem tendsto_forbiddenPenalty_nhdsGT_zero {P : Type*} (f : P → ℝ) (μ : P) :
    Tendsto (fun a : ℝ ↦ forbiddenPenalty a f μ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun a : ℝ ↦ a * forbiddenPenalty a f μ) (𝓝[>] 0) (𝓝 0) := by
  have hpen : Continuous (fun a : ℝ ↦ forbiddenPenalty a f μ) := by
    simp only [forbiddenPenalty_apply]
    fun_prop
  refine ⟨?_, ?_⟩
  · have h0 := (hpen.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [forbiddenPenalty] using h0
  · have hmul : Continuous (fun a : ℝ ↦ a * forbiddenPenalty a f μ) := continuous_id.mul hpen
    have h0 := (hmul.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [forbiddenPenalty] using h0

/-- Lower-bound coordinate constraint $\mu_{\min, i} - \mu_i$ on $\mathbb{R}^D$. -/
def boxLowerBoundFn {D : ℕ} (μMin : Fin D → ℝ) (i : Fin D) (μ : Fin D → ℝ) : ℝ :=
  μMin i - μ i

@[simp, grind =]
lemma boxLowerBoundFn_apply {D : ℕ} (μMin : Fin D → ℝ) (i : Fin D) (μ : Fin D → ℝ) :
    boxLowerBoundFn μMin i μ = μMin i - μ i := rfl

/-- Upper-bound coordinate constraint $\mu_i - \mu_{\max, i}$ on $\mathbb{R}^D$. -/
def boxUpperBoundFn {D : ℕ} (μMax : Fin D → ℝ) (i : Fin D) (μ : Fin D → ℝ) : ℝ :=
  μ i - μMax i

@[simp, grind =]
lemma boxUpperBoundFn_apply {D : ℕ} (μMax : Fin D → ℝ) (i : Fin D) (μ : Fin D → ℝ) :
    boxUpperBoundFn μMax i μ = μ i - μMax i := rfl

/-- Total exponential box-constraint penalty $\sum_{i=1}^D (\exp(a(\mu_{\min, i} - \mu_i)) +
\exp(a(\mu_i - \mu_{\max, i})))$ keeping parameter paths within $[\mu_{\min}, \mu_{\max}]$. -/
def boxForbiddenPenalty {D : ℕ} (a : ℝ) (μMin μMax μ : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D,
    (forbiddenPenalty a (boxLowerBoundFn μMin i) μ +
      forbiddenPenalty a (boxUpperBoundFn μMax i) μ)

lemma boxForbiddenPenalty_def {D : ℕ} (a : ℝ) (μMin μMax μ : Fin D → ℝ) :
    boxForbiddenPenalty a μMin μMax μ =
      ∑ i : Fin D,
        (forbiddenPenalty a (boxLowerBoundFn μMin i) μ +
          forbiddenPenalty a (boxUpperBoundFn μMax i) μ) := rfl

/-- Inside the open parameter box $\mu_{\min, i} < \mu_i < \mu_{\max, i}$ ($D \ge 1$, $a > 0$),
every coordinate contributes strictly less than $2$, so `boxForbiddenPenalty a μMin μMax μ < 2 * D`.
-/
theorem boxForbiddenPenalty_lt_two_mul_dim {D : ℕ} (hD : 0 < D) {a : ℝ} (ha : 0 < a)
    {μMin μMax μ : Fin D → ℝ} (hlow : ∀ i, μMin i < μ i) (hhigh : ∀ i, μ i < μMax i) :
    boxForbiddenPenalty a μMin μMax μ < 2 * (D : ℝ) := by
  have _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  rw [boxForbiddenPenalty_def]
  calc
    ∑ i : Fin D,
        (forbiddenPenalty a (boxLowerBoundFn μMin i) μ +
          forbiddenPenalty a (boxUpperBoundFn μMax i) μ)
      < ∑ _i : Fin D, (1 + 1 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        have h1 : forbiddenPenalty a (boxLowerBoundFn μMin i) μ < 1 :=
          (forbiddenPenalty_lt_one_iff ha _ _).mpr (sub_neg.mpr (hlow i))
        have h2 : forbiddenPenalty a (boxUpperBoundFn μMax i) μ < 1 :=
          (forbiddenPenalty_lt_one_iff ha _ _).mpr (sub_neg.mpr (hhigh i))
        linarith
    _ = 2 * (D : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Whenever any parameter coordinate exits the closed box $[\mu_{\min, i}, \mu_{\max, i}]$ (for
$a > 0$), `boxForbiddenPenalty a μMin μMax μ > 1`. -/
theorem one_lt_boxForbiddenPenalty_of_outside {D : ℕ} {a : ℝ} (ha : 0 < a)
    {μMin μMax μ : Fin D → ℝ} {i₀ : Fin D} (hout : μ i₀ < μMin i₀ ∨ μMax i₀ < μ i₀) :
    1 < boxForbiddenPenalty a μMin μMax μ := by
  rw [boxForbiddenPenalty_def]
  have hi₀_gt : 1 < forbiddenPenalty a (boxLowerBoundFn μMin i₀) μ +
      forbiddenPenalty a (boxUpperBoundFn μMax i₀) μ := by
    rcases hout with hlt | hgt
    · have h1 : 1 < forbiddenPenalty a (boxLowerBoundFn μMin i₀) μ :=
        (one_lt_forbiddenPenalty_iff ha _ _).mpr (sub_pos.mpr hlt)
      linarith [forbiddenPenalty_pos a (boxUpperBoundFn μMax i₀) μ]
    · have h2 : 1 < forbiddenPenalty a (boxUpperBoundFn μMax i₀) μ :=
        (one_lt_forbiddenPenalty_iff ha _ _).mpr (sub_pos.mpr hgt)
      linarith [forbiddenPenalty_pos a (boxLowerBoundFn μMin i₀) μ]
  exact hi₀_gt.trans_le (Finset.single_le_sum
    (fun i _ ↦ add_nonneg (forbiddenPenalty_pos a _ μ).le (forbiddenPenalty_pos a _ μ).le)
    (Finset.mem_univ i₀))

/-- Persistence-diagram lifespan cap constraint $(d - b) - L_{\max}$ on $\mathbb{R} \times
\mathbb{R}$, positive when a loop's persistence lifespan exceeds $L_{\max}$. -/
def lifespanCapFn (maxLife : ℝ) (p : ℝ × ℝ) : ℝ :=
  persistenceLifespan p - maxLife

@[simp, grind =]
lemma lifespanCapFn_apply (maxLife : ℝ) (p : ℝ × ℝ) :
    lifespanCapFn maxLife p = persistenceLifespan p - maxLife := rfl

/-- Exponential persistence-pair penalty $\exp(a((p_2 - p_1) - L_{\max}))$ deterring persistence
pairs whose lifespan exceeds a target amplitude bound $L_{\max}$. -/
def lifespanCapPenalty (a maxLife : ℝ) (p : ℝ × ℝ) : ℝ :=
  forbiddenPenalty a (lifespanCapFn maxLife) p

@[simp, grind =]
lemma lifespanCapPenalty_apply (a maxLife : ℝ) (p : ℝ × ℝ) :
    lifespanCapPenalty a maxLife p = forbiddenPenalty a (lifespanCapFn maxLife) p := rfl

/-- For $a > 0$, `1 < lifespanCapPenalty a maxLife p` iff `maxLife < persistenceLifespan p`. -/
theorem one_lt_lifespanCapPenalty_iff {a maxLife : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    1 < lifespanCapPenalty a maxLife p ↔ maxLife < persistenceLifespan p := by
  rw [lifespanCapPenalty_apply, one_lt_forbiddenPenalty_iff ha, lifespanCapFn_apply, sub_pos]

end ForbiddenPenalties

/-! ### 4. Detached Multi-Objective Loss Balancing, Gradient Clipping, and LR Decay -/

section OptimizationRegularizers

/-- Weighted multi-objective loss $\mathcal{L}(\mu) = \sum_i w_i \mathcal{L}_i(\mu)$. -/
def weightedLoss {ι P : Type*} [Fintype ι] (w : ι → ℝ) (L : ι → P → ℝ) (μ : P) : ℝ :=
  ∑ i, w i * L i μ

@[simp, grind =]
lemma weightedLoss_apply {ι P : Type*} [Fintype ι] (w : ι → ℝ) (L : ι → P → ℝ) (μ : P) :
    weightedLoss w L μ = ∑ i, w i * L i μ := rfl

/-- Detached magnitude-normalized multi-objective loss $\sum_i \mathcal{L}_i(\mu) /
|\mathcal{L}_i(\mu_0)|$, normalizing each objective by its detached value at the current iterate
$\mu_0$. -/
def detachedBalancedLoss {ι P : Type*} [Fintype ι] (L : ι → P → ℝ) (μ₀ μ : P) : ℝ :=
  ∑ i, L i μ / |L i μ₀|

@[simp, grind =]
lemma detachedBalancedLoss_apply {ι P : Type*} [Fintype ι] (L : ι → P → ℝ) (μ₀ μ : P) :
    detachedBalancedLoss L μ₀ μ = ∑ i, L i μ / |L i μ₀| := rfl

/-- Signed detached multi-objective loss $\sum_i s_i (\mathcal{L}_i(\mu) / |\mathcal{L}_i(\mu_0)|)$,
supporting simultaneous minimization ($s_i = +1$, e.g. persistent entropy) and maximization
($s_i = -1$, e.g. maximum persistence) on unit-normalized feature scales. -/
def signedDetachedBalancedLoss {ι P : Type*} [Fintype ι] (s : ι → ℝ) (L : ι → P → ℝ)
    (μ₀ μ : P) : ℝ :=
  ∑ i, s i * (L i μ / |L i μ₀|)

@[simp, grind =]
lemma signedDetachedBalancedLoss_apply {ι P : Type*} [Fintype ι] (s : ι → ℝ) (L : ι → P → ℝ)
    (μ₀ μ : P) :
    signedDetachedBalancedLoss s L μ₀ μ = ∑ i, s i * (L i μ / |L i μ₀|) := rfl

/-- Expressing `signedDetachedBalancedLoss` as a `weightedLoss` with detached weights
$w_i = s_i / |\mathcal{L}_i(\mu_0)|$. -/
theorem signedDetachedBalancedLoss_eq_weightedLoss {ι P : Type*} [Fintype ι] (s : ι → ℝ)
    (L : ι → P → ℝ) (μ₀ μ : P) :
    signedDetachedBalancedLoss s L μ₀ μ = weightedLoss (fun i ↦ s i / |L i μ₀|) L μ := by
  simp only [signedDetachedBalancedLoss_apply, weightedLoss_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- At the detached reference point $\mu = \mu_0$, every strictly positive objective contributes
unit normalized value $\mathcal{L}_i(\mu_0) / |\mathcal{L}_i(\mu_0)| = 1$, so
`detachedBalancedLoss L μ₀ μ₀ = Fintype.card ι` and
`signedDetachedBalancedLoss s L μ₀ μ₀ = ∑ i, s i`. -/
theorem signedDetachedBalancedLoss_self_of_pos {ι P : Type*} [Fintype ι] (s : ι → ℝ)
    {L : ι → P → ℝ} {μ₀ : P} (hpos : ∀ i, 0 < L i μ₀) :
    detachedBalancedLoss L μ₀ μ₀ = Fintype.card ι ∧
      signedDetachedBalancedLoss s L μ₀ μ₀ = ∑ i, s i := by
  have hunit : ∀ i, L i μ₀ / |L i μ₀| = 1 := fun i ↦ by
    rw [abs_of_pos (hpos i), div_self (hpos i).ne']
  constructor
  · simp [detachedBalancedLoss, hunit]
  · simp [signedDetachedBalancedLoss, hunit]

/-- Fréchet derivative of `signedDetachedBalancedLoss` with respect to $\mu$ (holding the detached
scaling point $\mu_0$ fixed): although the normalized values are equalized to $\pm 1$ at $\mu_0$,
the gradient weights each objective's derivative $d\mathcal{L}_i$ by $s_i / |\mathcal{L}_i(\mu_0)|$.
-/
theorem hasFDerivAt_signedDetachedBalancedLoss {ι P : Type*} [Fintype ι] [NormedAddCommGroup P]
    [NormedSpace ℝ P] (s : ι → ℝ) {L : ι → P → ℝ} {dL : ι → P →L[ℝ] ℝ} (μ₀ : P) {μ : P}
    (hdL : ∀ i, HasFDerivAt (L i) (dL i) μ) :
    HasFDerivAt (signedDetachedBalancedLoss s L μ₀)
      (∑ i, (s i / |L i μ₀|) • dL i) μ := by
  have heq : signedDetachedBalancedLoss s L μ₀ =
      fun x ↦ ∑ i, (s i / |L i μ₀|) * L i x := by
    ext x
    exact signedDetachedBalancedLoss_eq_weightedLoss s L μ₀ x
  rw [heq]
  exact HasFDerivAt.fun_sum fun i _ ↦ (hdL i).const_smul (s i / |L i μ₀|)

/-- Gradient norm clipping operator saturating the norm of a vector $g \in E$ at threshold $c$:
returns $g$ when $\|g\| \le c$ and $(c / \|g\|) g$ when $\|g\| > c$. -/
def clipGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (g : E) : E :=
  if ‖g‖ ≤ c then g else (c / ‖g‖) • g

lemma clipGrad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (g : E) :
    clipGrad c g = if ‖g‖ ≤ c then g else (c / ‖g‖) • g := rfl

/-- When $\|g\| \le c$, `clipGrad c g = g`. -/
theorem clipGrad_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} {g : E}
    (hg : ‖g‖ ≤ c) : clipGrad c g = g := by
  simp [clipGrad, hg]

@[simp, grind =]
lemma clipGrad_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    clipGrad c (0 : E) = 0 := by
  simp [clipGrad, hc]

/-- When $0 \le c < \|g\|$, the clipped gradient has exact norm $\| \mathrm{clipGrad}(c, g) \| = c$.
-/
theorem norm_clipGrad_eq_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    {g : E} (hc : 0 ≤ c) (hg : c < ‖g‖) : ‖clipGrad c g‖ = c := by
  have hpos : 0 < ‖g‖ := hc.trans_lt hg
  rw [clipGrad_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hg (not_lt.mpr hle)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hpos.le), div_mul_cancel₀ c hpos.ne']

/-- For any threshold $0 \le c$ and vector $g \in E$, `‖clipGrad c g‖ ≤ c`. -/
theorem norm_clipGrad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (g : E) : ‖clipGrad c g‖ ≤ c := by
  by_cases hg : ‖g‖ ≤ c
  · rwa [clipGrad_eq_self hg]
  · exact (norm_clipGrad_eq_of_lt hc (not_le.mp hg)).le

/-- Exact norm formula `‖clipGrad c g‖ = min ‖g‖ c` for $0 \le c$. -/
theorem norm_clipGrad_eq_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (g : E) : ‖clipGrad c g‖ = min ‖g‖ c := by
  by_cases hg : ‖g‖ ≤ c
  · rw [clipGrad_eq_self hg, min_eq_left hg]
  · have hlt : c < ‖g‖ := not_le.mp hg
    rw [norm_clipGrad_eq_of_lt hc hlt, min_eq_right hlt.le]

/-- Positive collinearity of `clipGrad`: in a real inner product space, for $c > 0$ and $g \ne 0$,
$\langle \mathrm{clipGrad}(c, g), g \rangle > 0$, ensuring that negative clipped gradients remain
strict first-order descent directions. -/
theorem inner_clipGrad_self_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) {g : E} (hg : g ≠ 0) : 0 < ⟪clipGrad c g, g⟫ := by
  have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  by_cases hle : ‖g‖ ≤ c
  · rw [clipGrad_eq_self hle, real_inner_self_eq_norm_sq]
    positivity
  · rw [clipGrad_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hle), real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity

/-- In a real inner product space, `clipGrad c` ($0 \le c$) is the metric projection onto the
closed ball $\overline{B}(0, c)$ and is $1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_clipGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) : LipschitzWith 1 (clipGrad c : E → E) := by
  have hproj : ∀ x y : E, ‖y‖ ≤ c → ⟪x - clipGrad c x, y - clipGrad c x⟫ ≤ 0 := by
    intro x y hy
    by_cases hx : ‖x‖ ≤ c
    · simp [clipGrad_eq_self hx]
    · have hlt : c < ‖x‖ := not_le.mp hx
      have hx_pos : 0 < ‖x‖ := hc.trans_lt hlt
      have hite : clipGrad c x = (c / ‖x‖) • x := by
        rw [clipGrad_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      have hfactor : 0 ≤ 1 - c / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hlt.le)
      have hdiff : x - clipGrad c x = (1 - c / ‖x‖) • x := by
        rw [hite, sub_smul, one_smul]
      have hinner : ⟪x, y - clipGrad c x⟫ ≤ 0 := by
        rw [hite, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hcs : ⟪x, y⟫ ≤ ‖x‖ * c :=
          (le_abs_self _).trans ((abs_real_inner_le_norm x y).trans
            (mul_le_mul_of_nonneg_left hy hx_pos.le))
        have hxc : c / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * c := by
          have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
          field_simp [hx_ne]
        linarith
      rw [hdiff, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hfactor hinner
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ := clipGrad c x₁
  set p₂ := clipGrad c x₂
  have hp₁ : ‖p₁‖ ≤ c := norm_clipGrad_le hc x₁
  have hp₂ : ‖p₂‖ ≤ c := norm_clipGrad_le hc x₂
  have h1 := hproj x₁ p₂ hp₂
  have h2 := hproj x₂ p₁ hp₁
  have hsum : ‖p₁ - p₂‖ ^ 2 ≤ ⟪x₁ - x₂, p₁ - p₂⟫ := by
    have hlin : ⟪x₁ - x₂, p₁ - p₂⟫ - ‖p₁ - p₂‖ ^ 2 =
        -⟪x₁ - p₁, p₂ - p₁⟫ - ⟪x₂ - p₂, p₁ - p₂⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  by_cases hp : p₁ - p₂ = 0
  · rw [norm_eq_zero.mpr hp]
    exact norm_nonneg _
  · have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr hp
    have hcs : ⟪x₁ - x₂, p₁ - p₂⟫ ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    nlinarith [hsum, hcs]

/-- Exponentially decayed learning rate $\eta_k = \eta_0 \gamma^k$ at optimization epoch $k \in
\mathbb{N}$. -/
def decayedLR (η₀ γ : ℝ) (epoch : ℕ) : ℝ :=
  η₀ * γ ^ epoch

@[simp, grind =]
lemma decayedLR_apply (η₀ γ : ℝ) (epoch : ℕ) : decayedLR η₀ γ epoch = η₀ * γ ^ epoch := rfl

/-- At epoch `0`, `decayedLR` equals the initial learning rate `η₀`. -/
lemma decayedLR_zero (η₀ γ : ℝ) : decayedLR η₀ γ 0 = η₀ := by
  simp [decayedLR]

/-- Strict positivity of `decayedLR` for $\eta_0 > 0$ and $\gamma > 0$. -/
theorem decayedLR_pos {η₀ γ : ℝ} (hη₀ : 0 < η₀) (hγ : 0 < γ) (epoch : ℕ) :
    0 < decayedLR η₀ γ epoch :=
  mul_pos hη₀ (pow_pos hγ epoch)

/-- Strict antitonicity of `decayedLR` across epochs when $\eta_0 > 0$ and $0 < \gamma < 1$. -/
theorem strictAnti_decayedLR {η₀ γ : ℝ} (hη₀ : 0 < η₀) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictAnti (decayedLR η₀ γ) :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hγ₀ hγ₁ hmn) hη₀

/-- Convergence `decayedLR η₀ γ k → 0` as $k \to \infty$ when $|\gamma| < 1$. -/
theorem tendsto_decayedLR_atTop_zero (η₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    Tendsto (decayedLR η₀ γ) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ).const_mul η₀
  rwa [mul_zero] at h

/-- Summability of `decayedLR η₀ γ` when $|\gamma| < 1$. -/
theorem summable_decayedLR (η₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    Summable (decayedLR η₀ γ) := by
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs]
  exact (summable_geometric_iff_norm_lt_one.mpr hnorm).mul_left η₀

/-- Exact closed-form total step budget $\sum_{k=0}^\infty \eta_0 \gamma^k = \eta_0 / (1 - \gamma)$
for $|\gamma| < 1$. -/
theorem tsum_decayedLR (η₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    ∑' k, decayedLR η₀ γ k = η₀ / (1 - γ) := by
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs]
  change ∑' k : ℕ, η₀ * γ ^ k = η₀ / (1 - γ)
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]

/-- Finite-horizon and infinite-horizon excursion bound for any parameter trajectory
$(\mu_k)_{k \in \mathbb{N}}$ driven by gradient-clipped steps $\|\mu_{k+1} - \mu_k\| \le c \eta_k$
with $0 \le c$, $0 \le \eta_0$, and $0 \le \gamma < 1$: for every epoch $N$,
$\|\mu_N - \mu_0\| \le c \eta_0 / (1 - \gamma)$. -/
theorem clipped_step_trajectory_norm_sub_le {P : Type*} [SeminormedAddCommGroup P]
    {μ : ℕ → P} {c η₀ γ : ℝ} (hc : 0 ≤ c) (hη₀ : 0 ≤ η₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hstep : ∀ k, ‖μ (k + 1) - μ k‖ ≤ c * decayedLR η₀ γ k) (N : ℕ) :
    ‖μ N - μ 0‖ ≤ c * η₀ / (1 - γ) := by
  have habs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum_N : ‖μ N - μ 0‖ ≤ ∑ k ∈ Finset.range N, c * decayedLR η₀ γ k := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖μ (n + 1) - μ 0‖ = ‖(μ (n + 1) - μ n) + (μ n - μ 0)‖ := by abel_nf
        _ ≤ ‖μ (n + 1) - μ n‖ + ‖μ n - μ 0‖ := norm_add_le _ _
        _ ≤ c * decayedLR η₀ γ n + ∑ k ∈ Finset.range n, c * decayedLR η₀ γ k :=
          add_le_add (hstep n) ih
        _ = (∑ k ∈ Finset.range n, c * decayedLR η₀ γ k) + c * decayedLR η₀ γ n := add_comm _ _
  calc
    ‖μ N - μ 0‖ ≤ ∑ k ∈ Finset.range N, c * decayedLR η₀ γ k := hsum_N
    _ ≤ ∑' k, c * decayedLR η₀ γ k :=
      ((summable_decayedLR η₀ habs).mul_left c).sum_le_tsum (Finset.range N)
        (fun k _ ↦ mul_nonneg hc (mul_nonneg hη₀ (pow_nonneg hγ₀ k)))
    _ = c * η₀ / (1 - γ) := by
      rw [tsum_mul_left, tsum_decayedLR η₀ habs, mul_div_assoc]

/-- Convergence of any parameter trajectory $(\mu_k)_{k \in \mathbb{N}}$ in a complete normed
parameter space $P$ under gradient norm clipping $\|\mu_{k+1} - \mu_k\| \le c \eta_0 \gamma^k$
with $0 \le c$, $0 \le \eta_0$, and $0 \le \gamma < 1$, together with the distance bound
$\|\mu_\infty - \mu_0\| \le c \eta_0 / (1 - \gamma)$ on the limit parameter $\mu_\infty$. -/
theorem clipped_trajectory_converges {P : Type*} [NormedAddCommGroup P] [CompleteSpace P]
    {μ : ℕ → P} {c η₀ γ : ℝ} (hc : 0 ≤ c) (hη₀ : 0 ≤ η₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hstep : ∀ k, ‖μ (k + 1) - μ k‖ ≤ c * decayedLR η₀ γ k) :
    ∃ μ_lim : P, Tendsto μ atTop (𝓝 μ_lim) ∧ ‖μ_lim - μ 0‖ ≤ c * η₀ / (1 - γ) := by
  have habs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum : Summable (fun k ↦ c * decayedLR η₀ γ k) :=
    (summable_decayedLR η₀ habs).mul_left c
  have hcauchy : CauchySeq μ :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ c * decayedLR η₀ γ k)
      (fun k ↦ by rw [dist_comm, dist_eq_norm]; exact hstep k) hsum
  obtain ⟨μ_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨μ_lim, hlim, ?_⟩
  exact le_of_tendsto ((hlim.sub_const (μ 0)).norm)
    (Eventually.of_forall (clipped_step_trajectory_norm_sub_le hc hη₀ hγ₀ hγ₁ hstep))

end OptimizationRegularizers

end Papers.arxiv_2505_00782
