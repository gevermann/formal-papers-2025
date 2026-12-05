module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian G. Soltes, "QUASAR: An Evolutionary
   Algorithm to Accelerate High-Dimensional Numerical Optimization", arXiv:2511.13843,
   https://arxiv.org/abs/2511.13843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

/-!
# QUASAR Initial Population and Mutation Operators

Formalization of Sections 2.1–2.2 of Julian G. Soltes, "QUASAR: An Evolutionary Algorithm to
Accelerate High-Dimensional Numerical Optimization" (`arXiv:2511.13843`,
`QUASAR.tex:145–188`).

## Main declarations

- **Default hyperparameters and search box (§2.1)**: `defaultPopSize`, `defaultEntangleRate`,
  `defaultLocalStd`, `defaultGlobalMean`, `defaultGlobalStd`, `boxSet`, `mem_boxSet_iff`,
  `nonempty_boxSet_iff`, `convex_boxSet`, `isClosed_boxSet`.
- **Mutation strategies and selection probabilities (§2.2)**: `MutationStrategy`, `strategyProb`,
  `strategyProb_nonneg`, `sum_strategyProb_eq_one`, `strategyProb_one_third_eq`,
  `strategyProb_default_values`.
- **Differential-evolution mutation operators (§2.2)**: `spookyBestMutant`,
  `spookyCurrentMutant`, `spookyRandomMutant`, `applyMutationStrategy`, consensus fixed points
  (`spookyBestMutant_consensus`, `spookyCurrentMutant_consensus`, `spookyRandomMutant_consensus`,
  `applyMutationStrategy_consensus`), scale-`0` and scale-`1` reductions, convex-combination
  representation and `boxSet` preservation for `spookyRandomMutant`
  (`spookyRandomMutant_mem_convex`, `spookyRandomMutant_mem_boxSet`), and Euclidean displacement
  norm identities.
- **Local and global mutation factor laws (§2.2)**: `localMutationVar`, `localMutationMeasure`,
  `isProbabilityMeasure_localMutationMeasure`, `integral_id_localMutationMeasure`,
  `variance_id_localMutationMeasure`, `localMutationMeasure_map_neg`,
  `antitoneOn_localMutationPDF`, `globalComponentVar`, `literalGlobalMeasureSum`,
  `literalGlobalMeasureSum_univ`, `not_isProbabilityMeasure_literalGlobalMeasureSum`,
  `literalGlobalConvolution`, `literalGlobalConvolution_eq`,
  `literalGlobalConvolution_pdf_half_lt_zero`, `antitoneOn_literalGlobalConvolution_pdf`,
  `globalMixtureWeights`, `globalMixtureMeans`, `globalMutationMixture`, `globalMixturePDF`,
  `isProbabilityMeasure_globalMutationMixture`, `integral_id_globalMutationMixture`,
  `integral_sq_globalMutationMixture`, `variance_id_globalMutationMixture`,
  `localMutationVar_lt_globalMixture_var`, `globalMutationMixture_eq_withDensity`,
  `hasPDF_globalMutationMixture`, `hasPDF_of_hasLaw_globalMutationMixture`,
  `globalMixturePDF_neg`, `globalMutationMixture_map_neg`, `globalMixturePDF_zero_lt_half`,
  `globalMixturePDF_zero_lt_neg_half`.

## Source correspondence

- `QUASAR.tex:145–149` (§2.1 Initial Population): `defaultPopSize`, `boxSet` and its geometric
  properties (`mem_boxSet_iff`, `nonempty_boxSet_iff`, `convex_boxSet`, `isClosed_boxSet`).
- `QUASAR.tex:150–188` (§2.2 Mutation): `MutationStrategy`, `strategyProb`, `spookyBestMutant`,
  `spookyCurrentMutant`, `spookyRandomMutant`, `applyMutationStrategy`, `localMutationMeasure`,
  `literalGlobalMeasureSum`, `literalGlobalConvolution`, `globalMutationMixture`, and
  `globalMixturePDF`.

## Formalization Notes

- **Bimodal global scale distribution (`QUASAR.tex:171`)**: Section 2.2 writes that
  $F_{\mathrm{global}}$ is sampled from "a bimodal distribution
  $\mathcal{N}(0.5, 0.25^2) + \mathcal{N}(-0.5, 0.25^2)$".
  Literally, the measure sum $\mathcal{N}(0.5, 0.25^2) + \mathcal{N}(-0.5, 0.25^2)$ has total mass
  $2$ and is not a probability measure (`literalGlobalMeasureSum_univ`,
  `not_isProbabilityMeasure_literalGlobalMeasureSum`), while the convolution of independent normal
  laws $\mathcal{N}(0.5, 0.25^2) * \mathcal{N}(-0.5, 0.25^2)$ is the centered unimodal Gaussian
  $\mathcal{N}(0, 1/8)$ strictly maximized at $0$ (`literalGlobalConvolution_eq`,
  `literalGlobalConvolution_pdf_half_lt_zero`). The intended symmetric bimodal probability law is
  the equal-weight two-component Gaussian mixture
  $\frac{1}{2}\mathcal{N}(0.5, 0.25^2) + \frac{1}{2}\mathcal{N}(-0.5, 0.25^2)$
  (`globalMutationMixture`), whose mean is $0$, variance is $5/16 > 0.33^2$, and density has a
  strict valley at $0$ below its peaks at $\pm 0.5$ (`globalMixturePDF_zero_lt_half`,
  `globalMixturePDF_zero_lt_neg_half`).

## Formalization notes

- **Default entanglement rate (`QUASAR.tex:153`)**: Section 2.2 uses `entangle rate = 0.33` as a
  two-decimal approximation to $1/3$. At `defaultEntangleRate = 33 / 100`, the strategy
  probabilities are `(33 / 100, 67 / 200, 67 / 200)` (`strategyProb_default_values`), whereas
  exact three-way equality `1 / 3` holds at `entangleRate = 1 / 3` (`strategyProb_one_third_eq`).
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2511_13843

/-! ### 1. Default Hyperparameters and Search Box (§2.1) -/

section HyperparametersAndBox

/-- Default QUASAR population size `N = 10 * D` in dimension `D` (`QUASAR.tex:146`). -/
@[simp]
def defaultPopSize (D : ℕ) : ℕ := 10 * D

theorem defaultPopSize_def (D : ℕ) : defaultPopSize D = 10 * D := rfl

/-- Default probability of choosing the local `Spooky-Best` mutation strategy (`0.33`). -/
noncomputable def defaultEntangleRate : ℝ := 33 / 100

theorem defaultEntangleRate_def : defaultEntangleRate = 33 / 100 := rfl

/-- Default standard deviation `0.33` of the local mutation factor `F_local`. -/
noncomputable def defaultLocalStd : ℝ := 33 / 100

theorem defaultLocalStd_def : defaultLocalStd = 33 / 100 := rfl

/-- Default component mean `0.5` of the bimodal global mutation factor `F_global`. -/
noncomputable def defaultGlobalMean : ℝ := 1 / 2

theorem defaultGlobalMean_def : defaultGlobalMean = 1 / 2 := rfl

/-- Default component standard deviation `0.25` of the bimodal global mutation factor `F_global`. -/
noncomputable def defaultGlobalStd : ℝ := 1 / 4

theorem defaultGlobalStd_def : defaultGlobalStd = 1 / 4 := rfl

/-- Coordinate search box `B = [bLow, bHigh]` in `EuclideanSpace ℝ (Fin D)`, defined as the
extended-real box `BoxProjection.extendedBox` with finite bounds `bLow, bHigh`. -/
def boxSet {D : ℕ} (bLow bHigh : Fin D → ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  BoxProjection.extendedBox (fun i ↦ (bLow i : EReal)) (fun i ↦ (bHigh i : EReal))

theorem boxSet_def {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    boxSet bLow bHigh =
      BoxProjection.extendedBox (fun i ↦ (bLow i : EReal)) (fun i ↦ (bHigh i : EReal)) := rfl

/-- Coordinatewise characterization of membership in `boxSet bLow bHigh`. -/
@[simp, grind =]
theorem mem_boxSet_iff {D : ℕ} {bLow bHigh : Fin D → ℝ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ boxSet bLow bHigh ↔ ∀ i, bLow i ≤ x i ∧ x i ≤ bHigh i := by
  rw [boxSet_def, BoxProjection.mem_extendedBox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, mem_Icc]

/-- `boxSet bLow bHigh` is nonempty iff every lower bound is at most its upper bound. -/
theorem nonempty_boxSet_iff {D : ℕ} {bLow bHigh : Fin D → ℝ} :
    (boxSet bLow bHigh).Nonempty ↔ ∀ i, bLow i ≤ bHigh i := by
  rw [boxSet_def, BoxProjection.nonempty_extendedBox_iff, BoxProjection.isExtendedBox_iff]
  refine forall_congr' fun i ↦ ?_
  simp [EReal.coe_le_coe_iff, EReal.coe_ne_top, EReal.coe_ne_bot]

/-- Every search box `boxSet bLow bHigh` is convex in `EuclideanSpace ℝ (Fin D)`. -/
theorem convex_boxSet {D : ℕ} (bLow bHigh : Fin D → ℝ) : Convex ℝ (boxSet bLow bHigh) := by
  rw [boxSet_def]
  exact BoxProjection.convex_extendedBox _ _

/-- Every search box `boxSet bLow bHigh` is closed in `EuclideanSpace ℝ (Fin D)`. -/
theorem isClosed_boxSet {D : ℕ} (bLow bHigh : Fin D → ℝ) : IsClosed (boxSet bLow bHigh) := by
  rw [boxSet_def]
  exact BoxProjection.isClosed_extendedBox _ _

end HyperparametersAndBox

/-! ### 2. Mutation Strategies and Selection Probabilities (§2.2) -/

section MutationStrategies

/-- The three DE-type mutation strategies used by QUASAR (§2.2): local `Spooky-Best` and the two
global exploration strategies `Spooky-Current` and `Spooky-Random`. -/
inductive MutationStrategy : Type
  | spookyBest
  | spookyCurrent
  | spookyRandom
  deriving DecidableEq, Repr

/-- `MutationStrategy` is a three-element finite type. -/
instance instFintypeMutationStrategy : Fintype MutationStrategy where
  elems := {.spookyBest, .spookyCurrent, .spookyRandom}
  complete s := by cases s <;> simp

/-- Selection probability assigned to each `MutationStrategy` given `entangleRate`: `spookyBest`
has weight `entangleRate`, and the remaining `1 - entangleRate` is split equally between
`spookyCurrent` and `spookyRandom`. -/
noncomputable def strategyProb (entangleRate : ℝ) : MutationStrategy → ℝ
  | .spookyBest => entangleRate
  | .spookyCurrent => (1 - entangleRate) / 2
  | .spookyRandom => (1 - entangleRate) / 2

@[simp, grind =]
theorem strategyProb_spookyBest (entangleRate : ℝ) :
    strategyProb entangleRate .spookyBest = entangleRate := rfl

@[simp, grind =]
theorem strategyProb_spookyCurrent (entangleRate : ℝ) :
    strategyProb entangleRate .spookyCurrent = (1 - entangleRate) / 2 := rfl

@[simp, grind =]
theorem strategyProb_spookyRandom (entangleRate : ℝ) :
    strategyProb entangleRate .spookyRandom = (1 - entangleRate) / 2 := rfl

private lemma univ_mutationStrategy :
    (Finset.univ : Finset MutationStrategy) =
      {.spookyBest, .spookyCurrent, .spookyRandom} := by
  ext s
  cases s <;> simp

/-- For `entangleRate ∈ [0, 1]`, all three strategy selection probabilities are nonnegative. -/
theorem strategyProb_nonneg {entangleRate : ℝ} (h : entangleRate ∈ Icc 0 1)
    (s : MutationStrategy) : 0 ≤ strategyProb entangleRate s := by
  cases s <;> simp only [strategyProb_spookyBest, strategyProb_spookyCurrent,
    strategyProb_spookyRandom] <;> linarith [h.1, h.2]

/-- The strategy selection probabilities always sum to `1`. -/
theorem sum_strategyProb_eq_one (entangleRate : ℝ) :
    ∑ s : MutationStrategy, strategyProb entangleRate s = 1 := by
  rw [univ_mutationStrategy]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, strategyProb_spookyBest, strategyProb_spookyCurrent,
    strategyProb_spookyRandom]
  ring

/-- When `entangleRate = 1 / 3`, all three mutation strategies receive equal probability `1 / 3`. -/
theorem strategyProb_one_third_eq {entangleRate : ℝ} (h : entangleRate = 1 / 3)
    (s : MutationStrategy) : strategyProb entangleRate s = 1 / 3 := by
  subst h
  cases s <;> norm_num

/-- At the paper's default `defaultEntangleRate = 33 / 100`, `spookyBest` has probability `33 / 100`
while `spookyCurrent` and `spookyRandom` each have probability `67 / 200`. -/
theorem strategyProb_default_values :
    strategyProb defaultEntangleRate .spookyBest = 33 / 100 ∧
      strategyProb defaultEntangleRate .spookyCurrent = 67 / 200 ∧
      strategyProb defaultEntangleRate .spookyRandom = 67 / 200 := by
  simp only [defaultEntangleRate_def, strategyProb_spookyBest, strategyProb_spookyCurrent,
    strategyProb_spookyRandom]
  norm_num

end MutationStrategies

/-! ### 3. Differential-Evolution Mutation Operators (§2.2) -/

section MutationOperators

variable {D : ℕ}

/-- Local `Spooky-Best` mutation operator:
`v = xBest + fLocal • (x_i - xRand)` (`QUASAR.tex:158`). -/
noncomputable def spookyBestMutant (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fLocal : ℝ) : EuclideanSpace ℝ (Fin D) :=
  xBest + fLocal • (x_i - xRand)

theorem spookyBestMutant_def (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) (fLocal : ℝ) :
    spookyBestMutant xBest x_i xRand fLocal = xBest + fLocal • (x_i - xRand) := rfl

@[simp, grind =]
theorem spookyBestMutant_apply (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fLocal : ℝ) (k : Fin D) :
    spookyBestMutant xBest x_i xRand fLocal k = xBest k + fLocal * (x_i k - xRand k) := by
  simp [spookyBestMutant_def]

/-- Global `Spooky-Current` mutation operator:
`v = x_i + fGlobal • (xBest - xRand)` (`QUASAR.tex:167`). -/
noncomputable def spookyCurrentMutant (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fGlobal : ℝ) : EuclideanSpace ℝ (Fin D) :=
  x_i + fGlobal • (xBest - xRand)

theorem spookyCurrentMutant_def (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    spookyCurrentMutant xBest x_i xRand fGlobal = x_i + fGlobal • (xBest - xRand) := rfl

@[simp, grind =]
theorem spookyCurrentMutant_apply (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fGlobal : ℝ) (k : Fin D) :
    spookyCurrentMutant xBest x_i xRand fGlobal k = x_i k + fGlobal * (xBest k - xRand k) := by
  simp [spookyCurrentMutant_def]

/-- Global `Spooky-Random` mutation operator:
`v = xRand + fGlobal • (x_i - xRand)` (`QUASAR.tex:168`). -/
noncomputable def spookyRandomMutant (x_i xRand : EuclideanSpace ℝ (Fin D))
    (fGlobal : ℝ) : EuclideanSpace ℝ (Fin D) :=
  xRand + fGlobal • (x_i - xRand)

theorem spookyRandomMutant_def (x_i xRand : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    spookyRandomMutant x_i xRand fGlobal = xRand + fGlobal • (x_i - xRand) := rfl

@[simp, grind =]
theorem spookyRandomMutant_apply (x_i xRand : EuclideanSpace ℝ (Fin D))
    (fGlobal : ℝ) (k : Fin D) :
    spookyRandomMutant x_i xRand fGlobal k = xRand k + fGlobal * (x_i k - xRand k) := by
  simp [spookyRandomMutant_def]

/-- Dispatch a `MutationStrategy` to the corresponding mutation operator. -/
noncomputable def applyMutationStrategy (s : MutationStrategy)
    (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) (fScale : ℝ) : EuclideanSpace ℝ (Fin D) :=
  match s with
  | .spookyBest => spookyBestMutant xBest x_i xRand fScale
  | .spookyCurrent => spookyCurrentMutant xBest x_i xRand fScale
  | .spookyRandom => spookyRandomMutant x_i xRand fScale

@[simp, grind =]
theorem applyMutationStrategy_spookyBest (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fScale : ℝ) :
    applyMutationStrategy .spookyBest xBest x_i xRand fScale =
      spookyBestMutant xBest x_i xRand fScale := rfl

@[simp, grind =]
theorem applyMutationStrategy_spookyCurrent (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fScale : ℝ) :
    applyMutationStrategy .spookyCurrent xBest x_i xRand fScale =
      spookyCurrentMutant xBest x_i xRand fScale := rfl

@[simp, grind =]
theorem applyMutationStrategy_spookyRandom (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fScale : ℝ) :
    applyMutationStrategy .spookyRandom xBest x_i xRand fScale =
      spookyRandomMutant x_i xRand fScale := rfl

/-- Consensus fixed point for `spookyBestMutant`: when `xBest = x_i = xRand = x`, the mutant
equals `x`. -/
@[simp]
theorem spookyBestMutant_consensus (x : EuclideanSpace ℝ (Fin D)) (fLocal : ℝ) :
    spookyBestMutant x x x fLocal = x := by
  simp [spookyBestMutant_def]

/-- Consensus fixed point for `spookyCurrentMutant`: when `xBest = x_i = xRand = x`, the mutant
equals `x`. -/
@[simp]
theorem spookyCurrentMutant_consensus (x : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    spookyCurrentMutant x x x fGlobal = x := by
  simp [spookyCurrentMutant_def]

/-- Consensus fixed point for `spookyRandomMutant`: when `x_i = xRand = x`, the mutant equals
`x`. -/
@[simp]
theorem spookyRandomMutant_consensus (x : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    spookyRandomMutant x x fGlobal = x := by
  simp [spookyRandomMutant_def]

/-- Every mutation strategy fixes a unanimous population state `xBest = x_i = xRand = x`. -/
@[simp]
theorem applyMutationStrategy_consensus (s : MutationStrategy)
    (x : EuclideanSpace ℝ (Fin D)) (fScale : ℝ) :
    applyMutationStrategy s x x x fScale = x := by
  cases s <;> simp

/-- Setting `fLocal = 0` collapses `spookyBestMutant` to `xBest`. -/
@[simp]
theorem spookyBestMutant_zero (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) :
    spookyBestMutant xBest x_i xRand 0 = xBest := by
  simp [spookyBestMutant_def]

/-- Setting `fGlobal = 0` collapses `spookyCurrentMutant` to `x_i`. -/
@[simp]
theorem spookyCurrentMutant_zero (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) :
    spookyCurrentMutant xBest x_i xRand 0 = x_i := by
  simp [spookyCurrentMutant_def]

/-- Setting `fGlobal = 0` collapses `spookyRandomMutant` to `xRand`. -/
@[simp]
theorem spookyRandomMutant_zero (x_i xRand : EuclideanSpace ℝ (Fin D)) :
    spookyRandomMutant x_i xRand 0 = xRand := by
  simp [spookyRandomMutant_def]

/-- Setting `fGlobal = 1` reduces `spookyRandomMutant` to `x_i`. -/
@[simp]
theorem spookyRandomMutant_one (x_i xRand : EuclideanSpace ℝ (Fin D)) :
    spookyRandomMutant x_i xRand 1 = x_i := by
  simp [spookyRandomMutant_def]

/-- Affine/convex-combination rewrite of `spookyRandomMutant`:
`xRand + fGlobal • (x_i - xRand) = (1 - fGlobal) • xRand + fGlobal • x_i`. -/
theorem spookyRandomMutant_eq_convexComb (x_i xRand : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    spookyRandomMutant x_i xRand fGlobal = (1 - fGlobal) • xRand + fGlobal • x_i := by
  rw [spookyRandomMutant_def, sub_smul, one_smul, smul_sub]
  abel

/-- For `fGlobal ∈ [0, 1]`, `spookyRandomMutant` preserves membership in any convex set. -/
theorem spookyRandomMutant_mem_convex {C : Set (EuclideanSpace ℝ (Fin D))} (hC : Convex ℝ C)
    {x_i xRand : EuclideanSpace ℝ (Fin D)} (hx : x_i ∈ C) (hy : xRand ∈ C)
    {fGlobal : ℝ} (hf : fGlobal ∈ Icc 0 1) :
    spookyRandomMutant x_i xRand fGlobal ∈ C := by
  rw [spookyRandomMutant_eq_convexComb]
  exact hC hy hx (sub_nonneg.mpr hf.2) hf.1 (by ring)

/-- For `fGlobal ∈ [0, 1]`, `spookyRandomMutant` preserves membership in `boxSet bLow bHigh`. -/
theorem spookyRandomMutant_mem_boxSet {bLow bHigh : Fin D → ℝ}
    {x_i xRand : EuclideanSpace ℝ (Fin D)}
    (hx : x_i ∈ boxSet bLow bHigh) (hy : xRand ∈ boxSet bLow bHigh)
    {fGlobal : ℝ} (hf : fGlobal ∈ Icc 0 1) :
    spookyRandomMutant x_i xRand fGlobal ∈ boxSet bLow bHigh :=
  spookyRandomMutant_mem_convex (convex_boxSet bLow bHigh) hx hy hf

/-- By contrast, `spookyBestMutant` can leave a search box even when all input vectors lie in the
box and `fLocal ∈ (0, 1]`. -/
theorem exists_spookyBestMutant_notMem_boxSet :
    ∃ (bLow bHigh : Fin 1 → ℝ) (xBest x_i xRand : EuclideanSpace ℝ (Fin 1)) (fLocal : ℝ),
      xBest ∈ boxSet bLow bHigh ∧ x_i ∈ boxSet bLow bHigh ∧ xRand ∈ boxSet bLow bHigh ∧
      fLocal ∈ Ioc 0 1 ∧ spookyBestMutant xBest x_i xRand fLocal ∉ boxSet bLow bHigh := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, !₂[1], !₂[1], !₂[0], 1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mem_boxSet_iff]
  · simp [mem_boxSet_iff]
  · simp [mem_boxSet_iff]
  · constructor <;> norm_num
  · intro hmem
    have h0 := (mem_boxSet_iff.mp hmem 0).2
    simp only [spookyBestMutant_apply] at h0
    norm_num at h0

/-- Euclidean displacement norm from `xBest` under `spookyBestMutant`. -/
theorem norm_spookyBestMutant_sub (xBest x_i xRand : EuclideanSpace ℝ (Fin D)) (fLocal : ℝ) :
    ‖spookyBestMutant xBest x_i xRand fLocal - xBest‖ = |fLocal| * ‖x_i - xRand‖ := by
  rw [spookyBestMutant_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- Euclidean displacement norm from `x_i` under `spookyCurrentMutant`. -/
theorem norm_spookyCurrentMutant_sub (xBest x_i xRand : EuclideanSpace ℝ (Fin D))
    (fGlobal : ℝ) :
    ‖spookyCurrentMutant xBest x_i xRand fGlobal - x_i‖ = |fGlobal| * ‖xBest - xRand‖ := by
  rw [spookyCurrentMutant_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- Euclidean displacement norm from `xRand` under `spookyRandomMutant`. -/
theorem norm_spookyRandomMutant_sub (x_i xRand : EuclideanSpace ℝ (Fin D)) (fGlobal : ℝ) :
    ‖spookyRandomMutant x_i xRand fGlobal - xRand‖ = |fGlobal| * ‖x_i - xRand‖ := by
  rw [spookyRandomMutant_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

end MutationOperators

/-! ### 4. Local Mutation Scale Law, Bimodal Erratum, and Repaired Mixture (§2.2) -/

section MutationDistributions

/-- Variance `(33 / 100) ^ 2` of the local mutation factor distribution (`QUASAR.tex:162`). -/
noncomputable def localMutationVar : ℝ≥0 :=
  ⟨(33 / 100 : ℝ) ^ 2, by positivity⟩

theorem localMutationVar_coe : (localMutationVar : ℝ) = (33 / 100 : ℝ) ^ 2 := rfl

private lemma localMutationVar_ne_zero : localMutationVar ≠ 0 := by
  rw [← NNReal.coe_ne_zero, localMutationVar_coe]
  norm_num

/-- Local mutation scale distribution `N(0, 0.33 ^ 2)` (`QUASAR.tex:162`). -/
noncomputable def localMutationMeasure : Measure ℝ :=
  gaussianReal 0 localMutationVar

theorem localMutationMeasure_def :
    localMutationMeasure = gaussianReal 0 localMutationVar := rfl

/-- `localMutationMeasure` is a probability measure. -/
instance isProbabilityMeasure_localMutationMeasure :
    IsProbabilityMeasure localMutationMeasure := by
  rw [localMutationMeasure_def]
  infer_instance

/-- The local mutation scale distribution has mean `0`. -/
theorem integral_id_localMutationMeasure :
    ∫ x, x ∂localMutationMeasure = 0 := by
  rw [localMutationMeasure_def, integral_id_gaussianReal]

/-- The local mutation scale distribution has variance `0.33 ^ 2`. -/
theorem variance_id_localMutationMeasure :
    Var[id; localMutationMeasure] = (33 / 100 : ℝ) ^ 2 := by
  rw [localMutationMeasure_def, variance_id_gaussianReal, localMutationVar_coe]

/-- `localMutationMeasure` is symmetric under negation. -/
theorem localMutationMeasure_map_neg :
    localMutationMeasure.map (-·) = localMutationMeasure := by
  rw [localMutationMeasure_def, gaussianReal_map_neg, neg_zero]

/-- The density of `localMutationMeasure` decreases monotonically on `[0, ∞)`. -/
theorem antitoneOn_localMutationPDF :
    AntitoneOn (gaussianPDFReal 0 localMutationVar) (Ici 0) :=
  TauCeti.Probability.antitoneOn_gaussianPDFReal 0 localMutationVar

/-- Component variance `(1 / 4) ^ 2 = 1 / 16` used in the global mutation distribution
(`QUASAR.tex:171`). -/
noncomputable def globalComponentVar : ℝ≥0 :=
  ⟨(1 / 4 : ℝ) ^ 2, by positivity⟩

theorem globalComponentVar_coe : (globalComponentVar : ℝ) = (1 / 4 : ℝ) ^ 2 := rfl

private lemma globalComponentVar_ne_zero : globalComponentVar ≠ 0 := by
  rw [← NNReal.coe_ne_zero, globalComponentVar_coe]
  norm_num

/-- Literal measure sum `N(0.5, 0.25^2) + N(-0.5, 0.25^2)` from `QUASAR.tex:171`. -/
noncomputable def literalGlobalMeasureSum : Measure ℝ :=
  gaussianReal (1 / 2) globalComponentVar + gaussianReal (-1 / 2) globalComponentVar

theorem literalGlobalMeasureSum_def :
    literalGlobalMeasureSum =
      gaussianReal (1 / 2) globalComponentVar + gaussianReal (-1 / 2) globalComponentVar := rfl

/-- The literal measure sum has total mass `2`. -/
theorem literalGlobalMeasureSum_univ : literalGlobalMeasureSum Set.univ = 2 := by
  rw [literalGlobalMeasureSum_def, add_apply, measure_univ, measure_univ]
  norm_num

/-- Because its total mass is `2`, the literal measure sum is not a probability measure. -/
theorem not_isProbabilityMeasure_literalGlobalMeasureSum :
    ¬ IsProbabilityMeasure literalGlobalMeasureSum := by
  intro h
  have huniv : literalGlobalMeasureSum Set.univ = 1 := h.measure_univ
  rw [literalGlobalMeasureSum_univ] at huniv
  norm_num at huniv

/-- Convolution `N(0.5, 0.25^2) ∗ N(-0.5, 0.25^2)` representing the sum of two independent
Gaussians from the literal expression in `QUASAR.tex:171`. -/
noncomputable def literalGlobalConvolution : Measure ℝ :=
  (gaussianReal (1 / 2) globalComponentVar) ∗ (gaussianReal (-1 / 2) globalComponentVar)

theorem literalGlobalConvolution_def :
    literalGlobalConvolution =
      (gaussianReal (1 / 2) globalComponentVar) ∗
        (gaussianReal (-1 / 2) globalComponentVar) := rfl

/-- The convolution `N(0.5, 0.25^2) ∗ N(-0.5, 0.25^2)` equals the centered Gaussian
`N(0, 1 / 8)`. -/
theorem literalGlobalConvolution_eq :
    literalGlobalConvolution = gaussianReal 0 (1 / 8 : ℝ≥0) := by
  rw [literalGlobalConvolution_def, gaussianReal_conv_gaussianReal]
  have hm : (1 / 2 : ℝ) + -1 / 2 = 0 := by norm_num
  have hv : globalComponentVar + globalComponentVar = (1 / 8 : ℝ≥0) := by
    ext
    simp only [NNReal.coe_add, globalComponentVar_coe]
    norm_num
  rw [hm, hv]

/-- The density of `literalGlobalConvolution = N(0, 1 / 8)` is strictly smaller at `1 / 2` than
at its unique global mode `0`. -/
theorem literalGlobalConvolution_pdf_half_lt_zero :
    gaussianPDFReal 0 (1 / 8 : ℝ≥0) (1 / 2) < gaussianPDFReal 0 (1 / 8 : ℝ≥0) 0 := by
  simp only [gaussianPDFReal_def]
  have hpre : 0 < (√(2 * π * ((1 / 8 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre
  norm_num

/-- The density of `literalGlobalConvolution = N(0, 1 / 8)` decreases monotonically on `[0, ∞)`
and is therefore unimodal rather than bimodal. -/
theorem antitoneOn_literalGlobalConvolution_pdf :
    AntitoneOn (gaussianPDFReal 0 (1 / 8 : ℝ≥0)) (Ici 0) :=
  TauCeti.Probability.antitoneOn_gaussianPDFReal 0 (1 / 8 : ℝ≥0)

/-- Equal `(1 / 2, 1 / 2)` weights on `Fin 2` for the repaired global mutation mixture. -/
noncomputable def globalMixtureWeights : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : ℝ≥0))
  nonneg := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]
    norm_num

@[simp]
theorem globalMixtureWeights_apply (i : Fin 2) :
    globalMixtureWeights.weights i = 1 / 2 := by
  simp [globalMixtureWeights]

/-- Component means `[1 / 2, -1 / 2]` of the repaired global mutation mixture. -/
noncomputable def globalMixtureMeans : Fin 2 → ℝ :=
  ![1 / 2, -1 / 2]

theorem globalMixtureMeans_def : globalMixtureMeans = ![1 / 2, -1 / 2] := rfl

@[simp]
theorem globalMixtureMeans_zero : globalMixtureMeans 0 = 1 / 2 := rfl

@[simp]
theorem globalMixtureMeans_one : globalMixtureMeans 1 = -1 / 2 := rfl

/-- Repaired symmetric bimodal Gaussian mixture probability law
`(1 / 2) • N(0.5, 0.25^2) + (1 / 2) • N(-0.5, 0.25^2)` via
`TauCeti.Probability.finiteMixtureMeasure`. -/
noncomputable def globalMutationMixture : Measure ℝ :=
  TauCeti.Probability.finiteMixtureMeasure globalMixtureWeights
    (fun i ↦ gaussianReal (globalMixtureMeans i) globalComponentVar)

theorem globalMutationMixture_def :
    globalMutationMixture =
      TauCeti.Probability.finiteMixtureMeasure globalMixtureWeights
        (fun i ↦ gaussianReal (globalMixtureMeans i) globalComponentVar) := rfl

/-- Real probability density function of `globalMutationMixture`. -/
noncomputable def globalMixturePDF (x : ℝ) : ℝ :=
  (1 / 2) * gaussianPDFReal (1 / 2) globalComponentVar x +
    (1 / 2) * gaussianPDFReal (-1 / 2) globalComponentVar x

theorem globalMixturePDF_def (x : ℝ) :
    globalMixturePDF x =
      (1 / 2) * gaussianPDFReal (1 / 2) globalComponentVar x +
        (1 / 2) * gaussianPDFReal (-1 / 2) globalComponentVar x := rfl

private lemma globalMutationMixture_eq_gaussianMixture :
    globalMutationMixture =
      TauCeti.Probability.gaussianMixtureMeasure globalMixtureWeights globalMixtureMeans
        (fun _ ↦ globalComponentVar) := by
  rw [globalMutationMixture_def, TauCeti.Probability.gaussianMixtureMeasure_def,
    TauCeti.Probability.finiteMixtureMeasure_def]

private lemma globalMixturePDF_eq_gaussianMixturePDFReal (x : ℝ) :
    globalMixturePDF x =
      TauCeti.Probability.gaussianMixturePDFReal globalMixtureWeights globalMixtureMeans
        (fun _ ↦ globalComponentVar) x := by
  rw [globalMixturePDF_def, TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_two]
  simp only [globalMixtureWeights_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    globalMixtureMeans_zero, globalMixtureMeans_one]

/-- `globalMutationMixture` is a probability measure. -/
instance isProbabilityMeasure_globalMutationMixture :
    IsProbabilityMeasure globalMutationMixture := by
  rw [globalMutationMixture_def]
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure

/-- The repaired bimodal global mutation mixture has mean `0`. -/
theorem integral_id_globalMutationMixture :
    ∫ x, x ∂globalMutationMixture = 0 := by
  rw [globalMutationMixture_eq_gaussianMixture,
    TauCeti.Probability.integral_id_gaussianMixtureMeasure, Fin.sum_univ_two]
  simp only [globalMixtureWeights_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    globalMixtureMeans_zero, globalMixtureMeans_one]
  norm_num

/-- The second moment of `globalMutationMixture` equals `(1 / 4)^2 + (1 / 2)^2 = 5 / 16`. -/
theorem integral_sq_globalMutationMixture :
    ∫ x, x ^ 2 ∂globalMutationMixture = 5 / 16 := by
  rw [globalMutationMixture_eq_gaussianMixture,
    TauCeti.Probability.integral_sq_gaussianMixtureMeasure, Fin.sum_univ_two]
  simp only [globalMixtureWeights_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    globalMixtureMeans_zero, globalMixtureMeans_one, globalComponentVar_coe]
  norm_num

/-- The variance of `globalMutationMixture` equals `5 / 16` (`0.3125`). -/
theorem variance_id_globalMutationMixture :
    Var[id; globalMutationMixture] = 5 / 16 := by
  rw [globalMutationMixture_eq_gaussianMixture,
    TauCeti.Probability.variance_id_gaussianMixtureMeasure, Fin.sum_univ_two]
  simp only [globalMixtureWeights_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    globalMixtureMeans_zero, globalMixtureMeans_one, globalComponentVar_coe]
  norm_num

/-- The global mutation mixture has strictly larger variance than the local mutation law
(`0.33 ^ 2 = 1089 / 10000 < 5 / 16`). -/
theorem localMutationVar_lt_globalMixture_var :
    Var[id; localMutationMeasure] < Var[id; globalMutationMixture] := by
  rw [variance_id_localMutationMeasure, variance_id_globalMutationMixture]
  norm_num

/-- `globalMixturePDF` is nonnegative everywhere. -/
theorem globalMixturePDF_nonneg (x : ℝ) : 0 ≤ globalMixturePDF x := by
  rw [globalMixturePDF_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))

/-- `globalMixturePDF` is positive everywhere. -/
theorem globalMixturePDF_pos (x : ℝ) : 0 < globalMixturePDF x := by
  rw [globalMixturePDF_def]
  exact add_pos
    (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ globalComponentVar_ne_zero))
    (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ globalComponentVar_ne_zero))

/-- `globalMixturePDF` is measurable. -/
@[fun_prop]
theorem measurable_globalMixturePDF : Measurable globalMixturePDF := by
  rw [funext globalMixturePDF_def]
  exact ((measurable_gaussianPDFReal _ _).const_mul _).add
    ((measurable_gaussianPDFReal _ _).const_mul _)

/-- `globalMutationMixture` equals Lebesgue measure weighted by `globalMixturePDF`. -/
theorem globalMutationMixture_eq_withDensity :
    globalMutationMixture =
      volume.withDensity (fun x ↦ ENNReal.ofReal (globalMixturePDF x)) := by
  have hv : ∀ i : Fin 2, 0 < globalMixtureWeights.weights i → globalComponentVar ≠ 0 :=
    fun _ _ ↦ globalComponentVar_ne_zero
  rw [globalMutationMixture_eq_gaussianMixture,
    TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity hv]
  congr 1
  funext x
  rw [TauCeti.Probability.gaussianMixturePDF_eq_ofReal, globalMixturePDF_eq_gaussianMixturePDFReal]

/-- The canonical identity random variable on `(ℝ, globalMutationMixture)` has a Lebesgue PDF. -/
theorem hasPDF_globalMutationMixture :
    HasPDF (id : ℝ → ℝ) globalMutationMixture volume := by
  refine hasPDF_of_map_eq_withDensity aemeasurable_id
    (fun x ↦ ENNReal.ofReal (globalMixturePDF x))
    (measurable_globalMixturePDF.ennreal_ofReal).aemeasurable ?_
  rw [Measure.map_id, globalMutationMixture_eq_withDensity]

/-- Any random variable whose law is `globalMutationMixture` has a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_globalMutationMixture {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X globalMutationMixture P) :
    HasPDF X P volume := by
  refine hasPDF_of_map_eq_withDensity hX.aemeasurable
    (fun x ↦ ENNReal.ofReal (globalMixturePDF x))
    (measurable_globalMixturePDF.ennreal_ofReal).aemeasurable ?_
  rw [hX.map_eq, globalMutationMixture_eq_withDensity]

/-- `globalMixturePDF` is an even function: `globalMixturePDF (-x) = globalMixturePDF x`. -/
theorem globalMixturePDF_neg (x : ℝ) : globalMixturePDF (-x) = globalMixturePDF x := by
  rw [globalMixturePDF_def, globalMixturePDF_def, TauCeti.Probability.gaussianPDFReal_neg,
    TauCeti.Probability.gaussianPDFReal_neg, add_comm]
  have hhalf : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, hneg]

/-- `globalMutationMixture` is invariant under negation. -/
theorem globalMutationMixture_map_neg :
    globalMutationMixture.map (-·) = globalMutationMixture := by
  have hm : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  rw [globalMutationMixture_def, TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable]
  simp only [globalMixtureWeights_apply, globalMixtureMeans_zero, globalMixtureMeans_one,
    gaussianReal_map_neg]
  have hhalf : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, hneg, add_comm]

/-- Genuine bimodality of `globalMixturePDF`: the density at `0` lies strictly below the peak at
`1 / 2` (contrasting with the unimodal convolution `literalGlobalConvolution`). -/
theorem globalMixturePDF_zero_lt_half :
    globalMixturePDF 0 < globalMixturePDF (1 / 2) := by
  rw [globalMixturePDF_def, globalMixturePDF_def]
  simp only [gaussianPDFReal_def, globalComponentVar_coe]
  have hc : 0 < (1 / 2 : ℝ) * (√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹ := by positivity
  have hzero :
      (1 / 2 : ℝ) * ((√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹ *
          rexp (-(0 - 1 / 2 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) +
        (1 / 2 : ℝ) * ((√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹ *
          rexp (-(0 - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) =
      ((1 / 2 : ℝ) * (√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹) * (2 * rexp (-2)) := by
    have h1 : -(0 - 1 / 2 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2) = -2 := by norm_num
    have h2 : -(0 - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2) = -2 := by norm_num
    rw [h1, h2]
    ring
  have hhalf :
      (1 / 2 : ℝ) * ((√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹ *
          rexp (-(1 / 2 - 1 / 2 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) +
        (1 / 2 : ℝ) * ((√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹ *
          rexp (-(1 / 2 - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))) =
      ((1 / 2 : ℝ) * (√(2 * π * (1 / 4 : ℝ) ^ 2))⁻¹) * (1 + rexp (-8)) := by
    have h1 : -(1 / 2 - 1 / 2 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2) = 0 := by norm_num
    have h2 : -(1 / 2 - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2) = -8 := by norm_num
    rw [h1, h2, Real.exp_zero]
    ring
  rw [hzero, hhalf]
  refine mul_lt_mul_of_pos_left ?_ hc
  have hexp2 : (3 : ℝ) ≤ rexp 2 := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexpm2 : rexp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg]
    calc
      (rexp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by positivity) hexp2
      _ = 1 / 3 := by norm_num
  have hexpm8 : 0 < rexp (-8) := Real.exp_pos (-8)
  linarith

/-- Genuine bimodality of `globalMixturePDF`: the density at `0` lies strictly below the peak at
`-1 / 2`. -/
theorem globalMixturePDF_zero_lt_neg_half :
    globalMixturePDF 0 < globalMixturePDF (-1 / 2) := by
  have hneg : globalMixturePDF (-1 / 2) = globalMixturePDF (1 / 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) from by norm_num, globalMixturePDF_neg]
  rw [hneg]
  exact globalMixturePDF_zero_lt_half

end MutationDistributions

end Papers.arxiv_2511_13843
