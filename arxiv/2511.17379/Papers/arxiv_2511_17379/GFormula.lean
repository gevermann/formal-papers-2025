module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2511_17379.Assumptions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Iterated Markov-Kernel $g$-Formula and Backward Iterative Conditional Expectation

Formalizes Robins's iterated Markov-kernel $g$-formula (`newmain.tex:615-617`),
its backward iterative conditional-expectation representation (`gFormulaStage`), its discrete
finite-sum specialization, and `[0, 1]` bounds in Lan Wen, Aaron L. Sarvet, and Jessica G. Young,
*"On treating right-censoring events like treatments"* (`arXiv:2511.17379v1`).

## Main declarations

- `Papers.arxiv_2511_17379.condCovKernel`, `Papers.arxiv_2511_17379.gFormulaCovMeasure`
- `Papers.arxiv_2511_17379.condSurvProb`, `Papers.arxiv_2511_17379.gFormula`,
  `Papers.arxiv_2511_17379.gFormula_succ_eq`, `Papers.arxiv_2511_17379.gFormula_succ_eq_sum`
- `Papers.arxiv_2511_17379.gFormulaStage`,
  `Papers.arxiv_2511_17379.gFormula_succ_eq_integral_gFormulaStage`,
  `Papers.arxiv_2511_17379.gFormula_nonneg`, `Papers.arxiv_2511_17379.gFormula_le_one`

## Source correspondence

- `newmain.tex:614-618`: `condCovKernel`, `gFormulaCovMeasure`,
  `condSurvProb`, `gFormula`, `gFormula_succ_eq`, `gFormula_succ_eq_sum`.
- `newmain.tex:612-619,658-661,733,738`: `gFormulaStage`,
  `gFormula_succ_eq_integral_gFormulaStage`.

## Formalization Notes

None in the $g$-formula functional itself.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Iterated Markov-kernel $g$-formula and finite-sum specialization -/

section GFormulaDefs

variable {Ω J : Type*} [MeasurableSpace Ω] {ℒ 𝒜 : ℕ → Type*}
  [∀ i, MeasurableSpace (ℒ i)] [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]

/-- Conditional covariate transition kernel
$\mathrm{d}P(\mathbf{l}_{m+1} \mid \overline{\mathbf{l}}_m, \overline{Y}_{m+1} = 1,
\overline{A}_m = \overline{g}_m, \overline{\Delta}_{m+1} = 0)$ from `CovHist ℒ m` to `ℒ (m + 1)`. -/
noncomputable def condCovKernel (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) : Kernel (CovHist ℒ m) (ℒ (m + 1)) :=
  condDistrib (L (m + 1)) (covHist L m) (P[|stratumSurvUncens A C Y g (m + 1)])

theorem condCovKernel_def (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) :
    condCovKernel P L A C Y g m =
      condDistrib (L (m + 1)) (covHist L m) (P[|stratumSurvUncens A C Y g (m + 1)]) := by rfl

/-- `condCovKernel` is a Markov kernel at every follow-up interval `m`. -/
instance instIsMarkovKernelCondCovKernel (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) :
    IsMarkovKernel (condCovKernel P L A C Y g m) := by
  rw [condCovKernel_def]; infer_instance

/-- Iterated Markov-kernel covariate-history measure on `CovHist ℒ m` representing
$\mathrm{d}P(\mathbf{l}_0) \prod_{j=1}^m \mathrm{d}P(\mathbf{l}_j \mid \overline{\mathbf{l}}_{j-1},
\overline{Y}_j = 1, \overline{A}_{j-1} = \overline{g}_{j-1}, \overline{\Delta}_j = 0)$. -/
noncomputable def gFormulaCovMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) : (m : ℕ) → Measure (CovHist ℒ m)
  | 0 => P.map (L 0)
  | m + 1 => gFormulaCovMeasure P L A C Y g m ⊗ₘ condCovKernel P L A C Y g m

@[simp]
theorem gFormulaCovMeasure_zero (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) :
    gFormulaCovMeasure P L A C Y g 0 = P.map (L 0) := by rfl

@[simp]
theorem gFormulaCovMeasure_succ (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) (m : ℕ) :
    gFormulaCovMeasure P L A C Y g (m + 1) =
      gFormulaCovMeasure P L A C Y g m ⊗ₘ condCovKernel P L A C Y g m := by rfl

/-- `gFormulaCovMeasure P L A C Y g m` is a finite measure for every `m`. -/
instance instIsFiniteMeasureGFormulaCovMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) :
    ∀ m, IsFiniteMeasure (gFormulaCovMeasure P L A C Y g m)
  | 0 => inferInstanceAs (IsFiniteMeasure (P.map (L 0)))
  | m + 1 =>
      let _ := instIsFiniteMeasureGFormulaCovMeasure P L A C Y g m
      inferInstanceAs
        (IsFiniteMeasure (gFormulaCovMeasure P L A C Y g m ⊗ₘ condCovKernel P L A C Y g m))

/-- When `P` is a probability measure and `L 0` is measurable, `gFormulaCovMeasure` is a
probability measure at every interval `m`. -/
theorem isProbabilityMeasure_gFormulaCovMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} (hL₀ : Measurable (L 0)) (A : (i : ℕ) → Ω → 𝒜 i)
    (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) :
    ∀ m, IsProbabilityMeasure (gFormulaCovMeasure P L A C Y g m)
  | 0 =>
      let _ : IsProbabilityMeasure (P.map (L 0)) :=
        (Measure.isProbabilityMeasure_map_iff hL₀.aemeasurable).mpr inferInstance
      inferInstanceAs (IsProbabilityMeasure (P.map (L 0)))
  | m + 1 =>
      let _ := isProbabilityMeasure_gFormulaCovMeasure P hL₀ A C Y g m
      inferInstanceAs
        (IsProbabilityMeasure (gFormulaCovMeasure P L A C Y g m ⊗ₘ condCovKernel P L A C Y g m))

end GFormulaDefs

section CondSurvProbAndGFormula

variable {Ω J : Type*} [MeasurableSpace Ω] {ℒ 𝒜 : ℕ → Type*} [∀ i, MeasurableSpace (ℒ i)]

/-- Interval-`j` conditional survival probability
$P(Y_j = 1 \mid \overline{Y}_{j-1} = 1, \overline{A}_{j-1} = \overline{g}_{j-1},
\overline{\Delta}_j = 0, \overline{\mathbf{L}}_{j-1} = \overline{\mathbf{l}}_{j-1})$. -/
noncomputable def condSurvProb (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) (lbar : CovHist ℒ (j - 1)) : ℝ :=
  (condDistrib (Y j) (covHist L (j - 1)) (P[|stratumPreOutcome A C Y g j]) lbar).real {true}

theorem condSurvProb_def (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) (lbar : CovHist ℒ (j - 1)) :
    condSurvProb P L A C Y g j lbar =
      (condDistrib (Y j) (covHist L (j - 1)) (P[|stratumPreOutcome A C Y g j]) lbar).real
        {true} := by rfl

/-- `condSurvProb` coincides with the conditional expectation
$E(Y_j \mid \overline{Y}_{j-1} = 1, \overline{A}_{j-1} = \overline{g}_{j-1},
\overline{\Delta}_j = 0, \overline{\mathbf{L}}_{j-1} = \overline{\mathbf{l}}_{j-1})$ of the
$\{0, 1\}$-indicator `boolIndReal`. -/
theorem condSurvProb_eq_integral_boolIndReal (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) (lbar : CovHist ℒ (j - 1)) :
    condSurvProb P L A C Y g j lbar =
      ∫ b, boolIndReal b
        ∂condDistrib (Y j) (covHist L (j - 1)) (P[|stratumPreOutcome A C Y g j]) lbar := by
  symm
  exact integral_boolIndReal_eq_measureReal (Z := fun b ↦ b) measurable_id

/-- Measurability of `condSurvProb P L A C Y g j` on `CovHist ℒ (j - 1)`. -/
theorem measurable_condSurvProb (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) :
    Measurable (condSurvProb P L A C Y g j) := by
  unfold condSurvProb
  simp_rw [measureReal_def]
  exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal

/-- Non-negativity of `condSurvProb`. -/
theorem condSurvProb_nonneg (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) (lbar : CovHist ℒ (j - 1)) :
    0 ≤ condSurvProb P L A C Y g j lbar :=
  ENNReal.toReal_nonneg

/-- Upper bound `condSurvProb ≤ 1`. -/
theorem condSurvProb_le_one (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (j : ℕ) (lbar : CovHist ℒ (j - 1)) :
    condSurvProb P L A C Y g j lbar ≤ 1 := by
  rw [condSurvProb_def, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

section WithStandardBorelCovariates

variable [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]

/-- Robins's longitudinal $g$-formula functional (`newmain.tex:615-617`) for cumulative survival at
interval `k` under regime `g`: baseline mass `P.real univ` at `k = 0`, and at `k + 1` the integral
of $\prod_{j=1}^{k+1} P(Y_j = 1 \mid \overline{Y}_{j-1} = 1,
\overline{A}_{j-1} = \overline{g}_{j-1}, \overline{\Delta}_j = 0,
\overline{\mathbf{L}}_{j-1} = \overline{\mathbf{l}}_{j-1})$ against
`gFormulaCovMeasure P L A C Y g k`. -/
noncomputable def gFormula (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : ℕ → ℝ
  | 0 => P.real univ
  | k + 1 =>
      ∫ lbar, (∏ m : Fin (k + 1),
        condSurvProb P L A C Y g (m.1 + 1)
          (covHistPrefix (Nat.lt_succ_iff.mp m.2) lbar))
        ∂gFormulaCovMeasure P L A C Y g k

@[simp]
theorem gFormula_zero (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) :
    gFormula P L A C Y g 0 = P.real univ := by rfl

theorem gFormula_succ (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (k : ℕ) :
    gFormula P L A C Y g (k + 1) =
      ∫ lbar, (∏ m : Fin (k + 1),
        condSurvProb P L A C Y g (m.1 + 1)
          (covHistPrefix (Nat.lt_succ_iff.mp m.2) lbar))
        ∂gFormulaCovMeasure P L A C Y g k := by rfl

/-- Explicit factorization of `gFormula P L A C Y g (k + 1)` into the leading terminal conditional
expectation $E(Y_{k+1} \mid \dots, \overline{\mathbf{L}}_k = \overline{\mathbf{l}}_k)$ times
$\prod_{j=1}^k P(Y_j = 1 \mid \dots, \overline{\mathbf{L}}_{j-1} = \overline{\mathbf{l}}_{j-1})$,
matching the displayed form of `newmain.tex:615-617` term-for-term. -/
theorem gFormula_succ_eq (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (k : ℕ) :
    gFormula P L A C Y g (k + 1) =
      ∫ lbar, condSurvProb P L A C Y g (k + 1) lbar *
        (∏ m : Fin k, condSurvProb P L A C Y g (m.1 + 1)
          (covHistPrefix (le_of_lt m.2) lbar))
        ∂gFormulaCovMeasure P L A C Y g k := by
  rw [gFormula_succ]
  congr 1 with lbar
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.val_last, covHistPrefix_rfl, Fin.val_castSucc]

/-- Finite-covariate specialization of `gFormula P L A C Y g (k + 1)` as an explicit finite sum over
all covariate trajectories `lbar : CovHist ℒ k`. -/
theorem gFormula_succ_eq_sum [∀ i, Fintype (ℒ i)] [∀ i, MeasurableSingletonClass (ℒ i)]
    (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (k : ℕ) :
    gFormula P L A C Y g (k + 1) =
      ∑ lbar : CovHist ℒ k,
        (gFormulaCovMeasure P L A C Y g k).real {lbar} *
          (∏ m : Fin (k + 1), condSurvProb P L A C Y g (m.1 + 1)
            (covHistPrefix (Nat.lt_succ_iff.mp m.2) lbar)) := by
  rw [gFormula_succ, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun lbar _ ↦ ?_
  rw [smul_eq_mul]

/-! ### 2. Backward iterative conditional-expectation representation (`gFormulaStage`) -/

/-- Backward iterative conditional-expectation stage function for the $g$-formula: `r` denotes the
number of remaining covariate transitions after `m` prior to terminal outcome `Y (m + r + 1)`. -/
noncomputable def gFormulaStage (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : (m r : ℕ) → CovHist ℒ m → ℝ
  | m, 0 => condSurvProb P L A C Y g (m + 1)
  | m, r + 1 => fun lbar ↦
      condSurvProb P L A C Y g (m + 1) lbar *
        ∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
          ∂condCovKernel P L A C Y g m lbar

@[simp]
theorem gFormulaStage_zero (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) :
    gFormulaStage P L A C Y g m 0 = condSurvProb P L A C Y g (m + 1) := by rfl

theorem gFormulaStage_succ (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m r : ℕ) (lbar : CovHist ℒ m) :
    gFormulaStage P L A C Y g m (r + 1) lbar =
      condSurvProb P L A C Y g (m + 1) lbar *
        ∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
          ∂condCovKernel P L A C Y g m lbar := by rfl

/-- Measurability of `gFormulaStage P L A C Y g m r`. -/
theorem measurable_gFormulaStage (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : ∀ (m r : ℕ), Measurable (gFormulaStage P L A C Y g m r)
  | m, 0 => measurable_condSurvProb P L A C Y g (m + 1)
  | m, r + 1 => by
      have ih := (measurable_gFormulaStage P L A C Y g (m + 1) r).stronglyMeasurable
      have hint : Measurable (fun lbar ↦
          ∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
            ∂condCovKernel P L A C Y g m lbar) := by
        rw [condCovKernel_def]
        exact (StronglyMeasurable.integral_condDistrib ih).measurable
      exact (measurable_condSurvProb P L A C Y g (m + 1)).mul hint

/-- Pointwise non-negativity `0 ≤ gFormulaStage P L A C Y g m r lbar`. -/
theorem gFormulaStage_nonneg (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : ∀ (m r : ℕ) (lbar : CovHist ℒ m),
      0 ≤ gFormulaStage P L A C Y g m r lbar
  | m, 0, lbar => condSurvProb_nonneg P L A C Y g (m + 1) lbar
  | m, r + 1, lbar => by
      rw [gFormulaStage_succ]
      exact mul_nonneg (condSurvProb_nonneg P L A C Y g (m + 1) lbar)
        (integral_nonneg fun l_next ↦ gFormulaStage_nonneg P L A C Y g (m + 1) r (lbar, l_next))

/-- Pointwise upper bound `gFormulaStage P L A C Y g m r lbar ≤ 1`. -/
theorem gFormulaStage_le_one (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : ∀ (m r : ℕ) (lbar : CovHist ℒ m),
      gFormulaStage P L A C Y g m r lbar ≤ 1
  | m, 0, lbar => condSurvProb_le_one P L A C Y g (m + 1) lbar
  | m, r + 1, lbar => by
      rw [gFormulaStage_succ]
      have hsub : (∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
          ∂condCovKernel P L A C Y g m lbar) ≤ 1 := by
        have hint : Integrable (fun l_next ↦
            gFormulaStage P L A C Y g (m + 1) r (lbar, l_next))
            (condCovKernel P L A C Y g m lbar) := by
          refine Integrable.of_mem_Icc 0 1
            ((measurable_gFormulaStage P L A C Y g (m + 1) r).comp
              (measurable_const.prodMk measurable_id)).aemeasurable
            (Eventually.of_forall fun l_next ↦
              ⟨gFormulaStage_nonneg P L A C Y g (m + 1) r (lbar, l_next),
               gFormulaStage_le_one P L A C Y g (m + 1) r (lbar, l_next)⟩)
        calc (∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
              ∂condCovKernel P L A C Y g m lbar)
          _ ≤ ∫ _, (1 : ℝ) ∂condCovKernel P L A C Y g m lbar :=
              integral_mono hint (integrable_const 1) fun l_next ↦
                gFormulaStage_le_one P L A C Y g (m + 1) r (lbar, l_next)
          _ = 1 := by simp
      calc condSurvProb P L A C Y g (m + 1) lbar *
            (∫ l_next, gFormulaStage P L A C Y g (m + 1) r (lbar, l_next)
              ∂condCovKernel P L A C Y g m lbar)
        _ ≤ 1 * 1 := mul_le_mul (condSurvProb_le_one P L A C Y g (m + 1) lbar) hsub
            (integral_nonneg fun l_next ↦
              gFormulaStage_nonneg P L A C Y g (m + 1) r (lbar, l_next)) zero_le_one
        _ = 1 := mul_one 1

/-- Integrability of `gFormulaStage` with respect to any finite measure on `CovHist ℒ m`. -/
theorem integrable_gFormulaStage (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m r : ℕ) (μ : Measure (CovHist ℒ m)) [IsFiniteMeasure μ] :
    Integrable (gFormulaStage P L A C Y g m r) μ :=
  Integrable.of_mem_Icc 0 1 (measurable_gFormulaStage P L A C Y g m r).aemeasurable
    (Eventually.of_forall fun lbar ↦
      ⟨gFormulaStage_nonneg P L A C Y g m r lbar, gFormulaStage_le_one P L A C Y g m r lbar⟩)

private noncomputable def gFormulaPartialIntegral (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) (m r : ℕ) : ℝ :=
  ∫ lbar, (∏ i : Fin m, condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) lbar)) *
    gFormulaStage P L A C Y g m r lbar
    ∂gFormulaCovMeasure P L A C Y g m

omit [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)] in
private lemma prod_condSurvProb_measurable (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) :
    Measurable (fun lbar : CovHist ℒ m ↦
      ∏ i : Fin m, condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) lbar)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_condSurvProb P L A C Y g (i.1 + 1)).comp
      (measurable_covHistPrefix (le_of_lt i.2))

omit [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)] in
private lemma prod_condSurvProb_mem_Icc (P : Measure Ω) (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) (m : ℕ) (lbar : CovHist ℒ m) :
    0 ≤ (∏ i : Fin m, condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) lbar)) ∧
      (∏ i : Fin m, condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) lbar)) ≤
        1 := by
  refine ⟨Finset.prod_nonneg fun i _ ↦ condSurvProb_nonneg P L A C Y g (i.1 + 1) _, ?_⟩
  refine Finset.induction_on (s := (Finset.univ : Finset (Fin m))) (by simp) ?_
  intro a s ha hs
  rw [Finset.prod_insert ha]
  exact (mul_le_of_le_one_right (condSurvProb_nonneg P L A C Y g (a.1 + 1) _) hs).trans
    (condSurvProb_le_one P L A C Y g (a.1 + 1) _)

private lemma gFormulaPartialIntegral_step (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) (m r : ℕ) :
    gFormulaPartialIntegral P L A C Y g (m + 1) r =
      gFormulaPartialIntegral P L A C Y g m (r + 1) := by
  unfold gFormulaPartialIntegral
  let μm : Measure (CovHist ℒ m) := gFormulaCovMeasure P L A C Y g m
  let κm : Kernel (CovHist ℒ m) (ℒ (m + 1)) := condCovKernel P L A C Y g m
  let _ : IsFiniteMeasure μm := instIsFiniteMeasureGFormulaCovMeasure P L A C Y g m
  have hmeas_prod := prod_condSurvProb_measurable P L A C Y g (m + 1)
  have hint : Integrable (fun p : CovHist ℒ m × ℒ (m + 1) ↦
      (∏ i : Fin (m + 1),
        condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) p)) *
      gFormulaStage P L A C Y g (m + 1) r p) (μm ⊗ₘ κm) := by
    refine Integrable.of_mem_Icc 0 1
      (hmeas_prod.mul (measurable_gFormulaStage P L A C Y g (m + 1) r)).aemeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hp := prod_condSurvProb_mem_Icc P L A C Y g (m + 1) p
    have hg0 := gFormulaStage_nonneg P L A C Y g (m + 1) r p
    have hg1 := gFormulaStage_le_one P L A C Y g (m + 1) r p
    exact ⟨mul_nonneg hp.1 hg0, by nlinarith⟩
  change (∫ p : CovHist ℒ m × ℒ (m + 1),
      (∏ i : Fin (m + 1), condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) p)) *
      gFormulaStage P L A C Y g (m + 1) r p ∂(μm ⊗ₘ κm)) = _
  rw [Measure.integral_compProd hint]
  congr 1 with lbar
  have hfactor : ∀ l_next : ℒ (m + 1),
      (∏ i : Fin (m + 1), condSurvProb P L A C Y g (i.1 + 1)
        (covHistPrefix (le_of_lt i.2) (lbar, l_next))) =
      (∏ i : Fin m, condSurvProb P L A C Y g (i.1 + 1) (covHistPrefix (le_of_lt i.2) lbar)) *
        condSurvProb P L A C Y g (m + 1) lbar := by
    intro l_next
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc]
      rw [covHistPrefix_succ (le_of_lt i.2) lbar l_next]
    · simp only [Fin.val_last]
      rw [covHistPrefix_succ (le_refl m) lbar l_next, covHistPrefix_rfl]
  simp_rw [hfactor, mul_assoc, integral_const_mul]
  rfl

private lemma gFormulaPartialIntegral_add (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) :
    ∀ (r m : ℕ), gFormulaPartialIntegral P L A C Y g (m + r) 0 =
      gFormulaPartialIntegral P L A C Y g m r
  | 0, m => by simp
  | r + 1, m => by
      have h1 : m + (r + 1) = (m + 1) + r := by omega
      rw [h1, gFormulaPartialIntegral_add P L A C Y g r (m + 1),
        gFormulaPartialIntegral_step P L A C Y g m r]

/-- Fubini / tower identity equating Robins's $g$-formula at interval `k + 1` to the baseline
expectation of the backward recursive conditional expectation `gFormulaStage P L A C Y g 0 k`. -/
theorem gFormula_succ_eq_integral_gFormulaStage (P : Measure Ω) [IsFiniteMeasure P]
    (L : (i : ℕ) → Ω → ℒ i) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) (k : ℕ) :
    gFormula P L A C Y g (k + 1) =
      ∫ l₀, gFormulaStage P L A C Y g 0 k l₀ ∂P.map (L 0) := by
  have htop : gFormula P L A C Y g (k + 1) = gFormulaPartialIntegral P L A C Y g k 0 := by
    rw [gFormula_succ_eq]
    unfold gFormulaPartialIntegral
    congr 1 with lbar
    rw [gFormulaStage_zero, mul_comm]
  have hbot : gFormulaPartialIntegral P L A C Y g 0 k =
      ∫ l₀, gFormulaStage P L A C Y g 0 k l₀ ∂P.map (L 0) := by
    unfold gFormulaPartialIntegral
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  have hchain := gFormulaPartialIntegral_add P L A C Y g k 0
  rw [Nat.zero_add] at hchain
  rw [htop, hchain, hbot]

/-- Non-negativity of `gFormula P L A C Y g k`. -/
theorem gFormula_nonneg (P : Measure Ω) [IsFiniteMeasure P] (L : (i : ℕ) → Ω → ℒ i)
    (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (i : ℕ) → 𝒜 i) : ∀ k, 0 ≤ gFormula P L A C Y g k
  | 0 => measureReal_nonneg
  | k + 1 => by
      rw [gFormula_succ_eq_integral_gFormulaStage]
      exact integral_nonneg fun l₀ ↦ gFormulaStage_nonneg P L A C Y g 0 k l₀

/-- Under a probability measure `P` and measurable `L 0`, `gFormula P L A C Y g k ≤ 1` at every
interval `k`. -/
theorem gFormula_le_one (P : Measure Ω) [IsProbabilityMeasure P] {L : (i : ℕ) → Ω → ℒ i}
    (hL₀ : Measurable (L 0)) (A : (i : ℕ) → Ω → 𝒜 i) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (g : (i : ℕ) → 𝒜 i) : ∀ k, gFormula P L A C Y g k ≤ 1
  | 0 => by simp [gFormula_zero]
  | k + 1 => by
      rw [gFormula_succ_eq_integral_gFormulaStage]
      let _ : IsProbabilityMeasure (P.map (L 0)) :=
        (Measure.isProbabilityMeasure_map_iff hL₀.aemeasurable).mpr inferInstance
      have hint : Integrable (gFormulaStage P L A C Y g 0 k) (P.map (L 0)) :=
        integrable_gFormulaStage P L A C Y g 0 k (gFormulaCovMeasure P L A C Y g 0)
      calc (∫ l₀, gFormulaStage P L A C Y g 0 k l₀ ∂P.map (L 0))
        _ ≤ ∫ _, (1 : ℝ) ∂P.map (L 0) :=
            integral_mono hint (integrable_const 1) fun l₀ ↦
              gFormulaStage_le_one P L A C Y g 0 k l₀
        _ = 1 := by simp

end WithStandardBorelCovariates

end CondSurvProbAndGFormula

end

end Papers.arxiv_2511_17379
