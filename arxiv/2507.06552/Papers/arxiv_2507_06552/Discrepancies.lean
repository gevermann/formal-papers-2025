module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2507_06552.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# UDA Discrepancy Measures and Unit-Interval Entropy/Risk Integrals

This module defines the comparison discrepancy measures used in Section 3.4 (`sec/4exp.tex`) and
Table 2 of Dong, Liu, and Mao (`arXiv:2507.06552v1`) under standard Lean axioms, wiring them to
`InformationTheory.fDiv`, `TauCeti.wassersteinEDist`, and `measureTargetRisk`, and proves the
fundamental unit-interval integrals used across the four continuous case studies in Appendix F.

## Main declarations

- `Papers.arxiv_2507_06552.fDiv_eq_top_of_pos_measure_zero`: whenever some measurable set has
  nonzero source measure and zero target measure, `InformationTheory.fDiv f μ ν = ⊤`.
- `Papers.arxiv_2507_06552.hDeltaHDiv`, `Papers.arxiv_2507_06552.measureHDeltaHDiv`,
  `Papers.arxiv_2507_06552.yDiscrepancy`, `Papers.arxiv_2507_06552.measureYDiscrepancy`,
  `Papers.arxiv_2507_06552.HasMarginalTransferExponent`,
  `Papers.arxiv_2507_06552.MeasureHasMarginalTransferExponent`:
  $\mathcal{H}\Delta\mathcal{H}$ divergence, $\mathcal{Y}$-discrepancy, and the marginal transfer
  exponent criterion, together with nonnegativity, symmetry, comparison
  (`yDiscrepancy_le_hDeltaHDiv`), and impossibility
  (`not_hasMarginalTransferExponent_of_zero_source_pos_target`).
- `Papers.arxiv_2507_06552.maxBinaryProb`,
  `Papers.arxiv_2507_06552.integral_maxBinaryProb_unit`,
  `Papers.arxiv_2507_06552.integral_negMulLog_unit`,
  `Papers.arxiv_2507_06552.integral_binEntropy_unit`,
  `Papers.arxiv_2507_06552.integral_binEntropyBits_unit`,
  `Papers.arxiv_2507_06552.integral_congr_Ioo`,
  `Papers.arxiv_2507_06552.integral_eq_zero_of_Ioo`,
  `Papers.arxiv_2507_06552.integral_eq_sub_of_Ioo`,
  `Papers.arxiv_2507_06552.intervalIntegrable_of_eq_const_Ioo`,
  `Papers.arxiv_2507_06552.integral_indicator_mid_of_Ioo`: unit-interval integrals
  $\int_0^1 \max(u, 1-u)\,du = 3/4$, $\int_0^1 (-u\ln u)\,du = 1/4$,
  $\int_0^1 H_{\mathrm{b}}(u)\,du = 1/2$,
  $\int_0^1 H_{\mathrm{b},2}(u)\,du = \frac{1}{2\ln 2}$, and interval-integral indicator helpers.

## Source correspondence

- Section 3.4 (`sec/4exp.tex`, comparison items 1–5): `InformationTheory.fDiv`,
  `TauCeti.wassersteinEDist`, `hDeltaHDiv`, `yDiscrepancy`, `HasMarginalTransferExponent`.
- Appendix F (`sec/Apdx.tex`, lines 209–372): `maxBinaryProb` and the unit-interval integrals.

## Formalization Notes

- None in this module.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral

namespace Papers.arxiv_2507_06552

/-! ### Csiszár f-Divergence Non-Absolute-Continuity Criterion -/

/-- If a set `s` has positive measure under `μ` and zero measure under `ν`, then `μ`
is not absolutely continuous with respect to `ν`, so `InformationTheory.fDiv f μ ν = ⊤`. -/
theorem fDiv_eq_top_of_pos_measure_zero {X : Type*} [MeasurableSpace X]
    (f : ℝ → ℝ) {μ ν : Measure X} {s : Set X}
    (hμ : μ s ≠ 0) (hν : ν s = 0) : InformationTheory.fDiv f μ ν = ⊤ :=
  InformationTheory.fDiv_of_not_ac f (fun hac ↦ hμ (hac hν))

/-! ### Hypothesis-Class Discrepancy Measures and Transfer Exponent -/

/-- The $\mathcal{H}\Delta\mathcal{H}$ divergence
$d_{\mathcal{H}\Delta\mathcal{H}}(p \Vert q) =
\sup_{h, h' \in \mathcal{H}} |\Pr_p(h(X) \ne h'(X)) - \Pr_q(h(X) \ne h'(X))|$
with respect to source and target disagreement functionals `pDisagree` and `qDisagree`. -/
def hDeltaHDiv {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) : ℝ :=
  sSup {v : ℝ | ∃ h ∈ H, ∃ h' ∈ H, v = |pDisagree h h' - qDisagree h h'|}

/-- Definitional unfolding of `hDeltaHDiv`. -/
theorem hDeltaHDiv_def {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) :
    hDeltaHDiv pDisagree qDisagree H =
      sSup {v : ℝ | ∃ h ∈ H, ∃ h' ∈ H, v = |pDisagree h h' - qDisagree h h'|} := by rfl

/-- Measure-theoretic $\mathcal{H}\Delta\mathcal{H}$ divergence between `μ` and `ν` on a hypothesis
class `H`. -/
def measureHDeltaHDiv {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) : ℝ :=
  hDeltaHDiv (measureTargetRisk μ) (measureTargetRisk ν) H

/-- Definitional unfolding of `measureHDeltaHDiv`. -/
theorem measureHDeltaHDiv_def {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) :
    measureHDeltaHDiv μ ν H = hDeltaHDiv (measureTargetRisk μ) (measureTargetRisk ν) H := by rfl

/-- The $\mathcal{Y}$-discrepancy
$d_{\mathcal{Y}}(p \Vert q) =
\sup_{h \in \mathcal{H}} |\Pr_p(h(X) \ne f(X)) - \Pr_q(h(X) \ne f(X))|$
for a ground-truth labeling function $f$ and hypothesis class $\mathcal{H}$. -/
def yDiscrepancy {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) : ℝ :=
  sSup {v : ℝ | ∃ h ∈ H, v = |pDisagree h f - qDisagree h f|}

/-- Definitional unfolding of `yDiscrepancy`. -/
theorem yDiscrepancy_def {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) :
    yDiscrepancy pDisagree qDisagree H f =
      sSup {v : ℝ | ∃ h ∈ H, v = |pDisagree h f - qDisagree h f|} := by rfl

/-- Measure-theoretic $\mathcal{Y}$-discrepancy between `μ` and `ν` on a hypothesis class `H` and
ground-truth classifier `f`. -/
def measureYDiscrepancy {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) (f : X → Y) : ℝ :=
  yDiscrepancy (measureTargetRisk μ) (measureTargetRisk ν) H f

/-- Definitional unfolding of `measureYDiscrepancy`. -/
theorem measureYDiscrepancy_def {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) (f : X → Y) :
    measureYDiscrepancy μ ν H f =
      yDiscrepancy (measureTargetRisk μ) (measureTargetRisk ν) H f := by rfl

/-- The marginal transfer exponent condition with exponent $\gamma > 0$: there exists a constant
$C_\gamma \in \mathbb{R}$ such that
$\Pr_q(h(X) \ne f(X))^\gamma \le C_\gamma \Pr_p(h(X) \ne f(X))$ for all $h \in \mathcal{H}$. -/
def HasMarginalTransferExponent {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) (γ : ℝ) :
    Prop :=
  0 < γ ∧ ∃ C : ℝ, ∀ h ∈ H, (qDisagree h f) ^ γ ≤ C * pDisagree h f

/-- Definitional characterization of `HasMarginalTransferExponent`. -/
@[simp, grind =]
theorem hasMarginalTransferExponent_iff {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) (γ : ℝ) :
    HasMarginalTransferExponent pDisagree qDisagree H f γ ↔
      0 < γ ∧ ∃ C : ℝ, ∀ h ∈ H, (qDisagree h f) ^ γ ≤ C * pDisagree h f := Iff.rfl

/-- Measure-theoretic marginal transfer exponent condition between source `μ` and target `ν`. -/
def MeasureHasMarginalTransferExponent {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) (f : X → Y) (γ : ℝ) : Prop :=
  HasMarginalTransferExponent (measureTargetRisk μ) (measureTargetRisk ν) H f γ

/-- Definitional characterization of `MeasureHasMarginalTransferExponent`. -/
@[simp, grind =]
theorem measureHasMarginalTransferExponent_iff {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) (f : X → Y) (γ : ℝ) :
    MeasureHasMarginalTransferExponent μ ν H f γ ↔
      0 < γ ∧ ∃ C : ℝ, ∀ h ∈ H,
        (measureTargetRisk ν h f) ^ γ ≤ C * measureTargetRisk μ h f := Iff.rfl

/-- The $\mathcal{H}\Delta\mathcal{H}$ divergence is always nonnegative. -/
theorem hDeltaHDiv_nonneg {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) :
    0 ≤ hDeltaHDiv pDisagree qDisagree H := by
  rw [hDeltaHDiv_def]
  apply Real.sSup_nonneg; rintro v ⟨h, -, h', -, rfl⟩; exact abs_nonneg _

/-- The $\mathcal{Y}$-discrepancy is always nonnegative. -/
theorem yDiscrepancy_nonneg {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) :
    0 ≤ yDiscrepancy pDisagree qDisagree H f := by
  rw [yDiscrepancy_def]
  apply Real.sSup_nonneg; rintro v ⟨h, -, rfl⟩; exact abs_nonneg _

/-- Symmetry of the $\mathcal{H}\Delta\mathcal{H}$ divergence in the source and target
disagreement functionals. -/
theorem hDeltaHDiv_comm {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) :
    hDeltaHDiv pDisagree qDisagree H = hDeltaHDiv qDisagree pDisagree H := by
  rw [hDeltaHDiv_def, hDeltaHDiv_def]; congr 1; ext v; simp only [mem_ofPred_eq, abs_sub_comm]

/-- Symmetry of `measureHDeltaHDiv`. -/
theorem measureHDeltaHDiv_comm {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) :
    measureHDeltaHDiv μ ν H = measureHDeltaHDiv ν μ H :=
  hDeltaHDiv_comm (measureTargetRisk μ) (measureTargetRisk ν) H

/-- Symmetry of the $\mathcal{Y}$-discrepancy in the source and target disagreement
functionals. -/
theorem yDiscrepancy_comm {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y) :
    yDiscrepancy pDisagree qDisagree H f = yDiscrepancy qDisagree pDisagree H f := by
  rw [yDiscrepancy_def, yDiscrepancy_def]; congr 1; ext v
  simp only [mem_ofPred_eq, abs_sub_comm]

/-- Symmetry of `measureYDiscrepancy`. -/
theorem measureYDiscrepancy_comm {X Y : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (H : Set (X → Y)) (f : X → Y) :
    measureYDiscrepancy μ ν H f = measureYDiscrepancy ν μ H f :=
  yDiscrepancy_comm (measureTargetRisk μ) (measureTargetRisk ν) H f

/-- When the ground-truth labeling function $f$ belongs to $\mathcal{H}$ and the pairwise
disagreement differences are bounded above, the $\mathcal{Y}$-discrepancy is at most the
$\mathcal{H}\Delta\mathcal{H}$ divergence. -/
theorem yDiscrepancy_le_hDeltaHDiv {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ)
    (H : Set (X → Y)) (f : X → Y) (hf : f ∈ H)
    (hBdd : BddAbove {v : ℝ | ∃ h ∈ H, ∃ h' ∈ H, v = |pDisagree h h' - qDisagree h h'|}) :
    yDiscrepancy pDisagree qDisagree H f ≤ hDeltaHDiv pDisagree qDisagree H := by
  rw [yDiscrepancy_def, hDeltaHDiv_def]
  apply csSup_le_csSup hBdd
  · exact ⟨|pDisagree f f - qDisagree f f|, f, hf, rfl⟩
  · rintro v ⟨h, hh, rfl⟩; exact ⟨h, hh, f, hf, rfl⟩

/-- Impossibility criterion for the marginal transfer exponent: if there exists a classifier
$h \in \mathcal{H}$ with zero source disagreement $\Pr_p(h(X) \ne f(X)) = 0$ and strictly positive
target disagreement $\Pr_q(h(X) \ne f(X)) > 0$, then no finite marginal transfer exponent
$\gamma > 0$ exists. -/
theorem not_hasMarginalTransferExponent_of_zero_source_pos_target {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y)
    (h : X → Y) (hh : h ∈ H) (hp : pDisagree h f = 0) (hq : 0 < qDisagree h f) (γ : ℝ) :
    ¬ HasMarginalTransferExponent pDisagree qDisagree H f γ := by
  rintro ⟨_, C, hC⟩
  have hle := hC h hh
  rw [hp, mul_zero] at hle
  exact not_lt_of_ge hle (Real.rpow_pos_of_pos hq γ)

/-- If every classifier in $\mathcal{H}$ has the same nonnegative disagreement with $f$ under the
source and target distributions, then $\gamma = 1$ is a valid marginal transfer exponent. -/
theorem hasMarginalTransferExponent_one_of_eq {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y)
    (heq : ∀ h ∈ H, qDisagree h f = pDisagree h f) :
    HasMarginalTransferExponent pDisagree qDisagree H f 1 := by
  refine ⟨zero_lt_one, 1, fun h hh ↦ ?_⟩
  rw [Real.rpow_one, one_mul, heq h hh]

/-- If every classifier in $\mathcal{H}$ has zero target disagreement with $f$ and nonnegative
source disagreement, then $\gamma = 1$ is a valid marginal transfer exponent. -/
theorem hasMarginalTransferExponent_one_of_target_zero {X Y : Type*}
    (pDisagree qDisagree : (X → Y) → (X → Y) → ℝ) (H : Set (X → Y)) (f : X → Y)
    (hq : ∀ h ∈ H, qDisagree h f = 0) (hp : ∀ h ∈ H, 0 ≤ pDisagree h f) :
    HasMarginalTransferExponent pDisagree qDisagree H f 1 := by
  refine ⟨zero_lt_one, 1, fun h hh ↦ ?_⟩
  rw [Real.rpow_one, hq h hh, one_mul]; exact hp h hh

/-- Helper for evaluating `sSup s = b` when `b ∈ s` is an upper bound of `s`. -/
theorem sSup_eq_of_mem_of_le {s : Set ℝ} {b : ℝ} (hmem : b ∈ s) (hub : ∀ v ∈ s, v ≤ b) :
    sSup s = b :=
  le_antisymm (csSup_le ⟨b, hmem⟩ hub) (le_csSup ⟨b, hub⟩ hmem)

/-! ### Maximum Binary Probability, Binary Entropy API, and Unit-Interval Integrals -/

/-- Pointwise maximum binary probability $M(u) = \max\{u, 1 - u\}$. -/
def maxBinaryProb (u : ℝ) : ℝ := max u (1 - u)

/-- Definitional unfolding of `maxBinaryProb`. -/
theorem maxBinaryProb_def (u : ℝ) : maxBinaryProb u = max u (1 - u) := by rfl

/-- Pointwise evaluation of `maxBinaryProb`. -/
@[simp, grind =] theorem maxBinaryProb_apply (u : ℝ) : maxBinaryProb u = max u (1 - u) := by rfl

/-- Symmetry `maxBinaryProb (1 - u) = maxBinaryProb u`. -/
theorem maxBinaryProb_one_sub (u : ℝ) :
    maxBinaryProb (1 - u) = maxBinaryProb u := by
  simp [max_comm]

/-- On `u ≤ 1 / 2`, `maxBinaryProb u = 1 - u`. -/
theorem maxBinaryProb_eq_one_sub {u : ℝ} (hu : u ≤ 1 / 2) : maxBinaryProb u = 1 - u := by
  rw [maxBinaryProb_def]; exact max_eq_right (by linarith)

/-- On `1 / 2 ≤ u`, `maxBinaryProb u = u`. -/
theorem maxBinaryProb_eq_self {u : ℝ} (hu : 1 / 2 ≤ u) : maxBinaryProb u = u := by
  rw [maxBinaryProb_def]; exact max_eq_left (by linarith)

/-- Continuity of `maxBinaryProb`. -/
@[fun_prop] theorem continuous_maxBinaryProb : Continuous maxBinaryProb := by
  rw [show maxBinaryProb = fun u ↦ max u (1 - u) from funext maxBinaryProb_def]; fun_prop

/-- `binEntropyBits` vanishes at `0`. -/
@[simp, grind =] theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

/-- `binEntropyBits` vanishes at `1`. -/
@[simp, grind =] theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

/-- Symmetry `binEntropyBits (1 - u) = binEntropyBits u`. -/
@[simp, grind =] theorem binEntropyBits_one_sub (u : ℝ) :
    binEntropyBits (1 - u) = binEntropyBits u := by simp [binEntropyBits_def]

/-- Continuity of `binEntropyBits`. -/
@[fun_prop] theorem continuous_binEntropyBits : Continuous binEntropyBits := by
  rw [show binEntropyBits = fun p ↦ Real.binEntropy p / Real.log 2 from funext binEntropyBits_def]
  exact Real.binEntropy_continuous.div_const _

/-- The unit-interval integral of $M(u) = \max\{u, 1 - u\}$ equals $3/4$. -/
theorem integral_maxBinaryProb_unit :
    (∫ u in (0 : ℝ)..1, maxBinaryProb u) = 3 / 4 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_maxBinaryProb.intervalIntegrable (μ := volume) 0 (1 / 2))
    (continuous_maxBinaryProb.intervalIntegrable (μ := volume) (1 / 2) 1)]
  have h1 : (∫ u in (0 : ℝ)..(1 / 2), maxBinaryProb u) =
      ∫ u in (0 : ℝ)..(1 / 2), (1 - u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu; exact maxBinaryProb_eq_one_sub hu.2
  have h2 : (∫ u in (1 / 2 : ℝ)..1, maxBinaryProb u) = ∫ u in (1 / 2 : ℝ)..1, u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu; exact maxBinaryProb_eq_self hu.1
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- The unit-interval integral of $-u \ln u$ (`Real.negMulLog`) equals $1/4$. -/
theorem integral_negMulLog_unit :
    (∫ u in (0 : ℝ)..1, Real.negMulLog u) = 1 / 4 := by
  let F : ℝ → ℝ := fun u ↦ u * Real.negMulLog u / 2 + u ^ 2 / 4
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (Real.negMulLog u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.negMulLog x)
        (1 * Real.negMulLog u + u * (-Real.log u - 1)) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_negMulLog hu.1.ne')
    have hd : HasDerivAt F
        ((1 * Real.negMulLog u + u * (-Real.log u - 1)) / 2 + (2 * u ^ (2 - 1)) / 4) u :=
      (hd1.div_const 2).add ((hasDerivAt_pow 2 u).div_const 4)
    convert hd using 1; simp only [Real.negMulLog]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv
    (Real.continuous_negMulLog.intervalIntegrable (μ := volume) 0 1)]
  simp only [F, Real.negMulLog_zero, Real.negMulLog_one]; norm_num

/-- The unit-interval integral of natural-base binary entropy `Real.binEntropy` equals $1/2$. -/
theorem integral_binEntropy_unit :
    (∫ u in (0 : ℝ)..1, Real.binEntropy u) = 1 / 2 := by
  simp_rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hc1 : Continuous (fun u : ℝ ↦ Real.negMulLog (1 - u)) :=
    Real.continuous_negMulLog.comp (by fun_prop)
  rw [intervalIntegral.integral_add
    (Real.continuous_negMulLog.intervalIntegrable (μ := volume) 0 1)
    (hc1.intervalIntegrable (μ := volume) 0 1)]
  have hsub : (∫ u in (0 : ℝ)..1, Real.negMulLog (1 - u)) =
      ∫ u in (0 : ℝ)..1, Real.negMulLog u := by
    rw [intervalIntegral.integral_comp_sub_left Real.negMulLog (1 : ℝ), sub_self, sub_zero]
  rw [hsub, integral_negMulLog_unit]; norm_num

/-- The unit-interval integral of `binEntropyBits` equals $\frac{1}{2 \ln 2}$. -/
theorem integral_binEntropyBits_unit :
    (∫ u in (0 : ℝ)..1, binEntropyBits u) = 1 / (2 * Real.log 2) := by
  simp_rw [binEntropyBits_def, div_eq_mul_inv, intervalIntegral.integral_mul_const,
    integral_binEntropy_unit]
  ring

/-! ### Interval-Integral Indicator Helpers for Continuous Case Studies -/

/-- Interval integral congruence from agreement on the open interval `(a, b)`. -/
theorem integral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- An interval integral vanishes when the integrand is `0` on `(a, b)`. -/
theorem integral_eq_zero_of_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = 0) :
    (∫ x in a..b, f x) = 0 :=
  (integral_congr_Ioo hab h).trans intervalIntegral.integral_zero

/-- An interval integral equals `b - a` when the integrand is `1` on `(a, b)`. -/
theorem integral_eq_sub_of_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = 1) :
    (∫ x in a..b, f x) = b - a := by
  rw [integral_congr_Ioo hab h]; simp

/-- A function equal to a constant `c` on `(a, b)` is `IntervalIntegrable` on `[a, b]`. -/
theorem intervalIntegrable_of_eq_const_Ioo {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = c) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hc : IntegrableOn (fun _ : ℝ ↦ c) (Ioo a b) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact intervalIntegrable_const
  exact hc.congr_fun (fun x hx ↦ (h x hx).symm) measurableSet_Ioo

/-- Integral of a three-piece `0/1/0` indicator function on `[a, b]`. -/
theorem integral_indicator_mid_of_Ioo {a m₁ m₂ b : ℝ} {f : ℝ → ℝ}
    (ham₁ : a ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂b : m₂ ≤ b)
    (h0l : ∀ x ∈ Ioo a m₁, f x = 0) (h1 : ∀ x ∈ Ioo m₁ m₂, f x = 1)
    (h0r : ∀ x ∈ Ioo m₂ b, f x = 0) :
    (∫ x in a..b, f x) = m₂ - m₁ := by
  have hint1 := intervalIntegrable_of_eq_const_Ioo ham₁ h0l
  have hint2 := intervalIntegrable_of_eq_const_Ioo hm₁₂ h1
  have hint3 := intervalIntegrable_of_eq_const_Ioo hm₂b h0r
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_eq_zero_of_Ioo ham₁ h0l, integral_eq_sub_of_Ioo hm₁₂ h1,
    integral_eq_zero_of_Ioo hm₂b h0r]
  ring

end Papers.arxiv_2507_06552

end
