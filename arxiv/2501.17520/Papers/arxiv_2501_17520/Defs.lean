module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.CoordOps
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Importance Targets, Estimators, and Structural Models (`arXiv:2501.17520`)

Generalized Total Sobol Index targets, quadratic-loss conditional-expectation identities,
empirical feature-importance estimators (LOCO, PFI, CPI, Sobol-CPI, and bias-corrected
Sobol-CPI(`nCal`)), and additive innovation / additive noise structural models from Angel
Reyero-Lobo, Pierre Neuvial, and Bertrand Thirion, *Conditional Feature Importance revisited:
Double Robustness, Efficiency and Inference* (`aistat_sobol-CPI.tex`,
`arXiv:2501.17520`).

## Main declarations

- **Importance targets and empirical estimators**:
  `totalSobolIndex`, `totalSobolIndex_sq_eq_integral_sq`, `totalSobolIndex_sq_eq_sub_sq`,
  `totalSobolIndex_sq_nonneg`, `locoEstimator`, `pfiEstimator`, `cpiEstimator`,
  `sobolCpiEstimator`, `sobolCpiCorrected`, `sobolCpiEstimator_one_eq_cpiEstimator`,
  `sobolCpiCorrected_one_eq_half_cpiEstimator`.
- **Additive innovation and additive noise models**:
  `HasAdditiveInnovation`, `HasAdditiveInnovation.condExp_eq`,
  `HasAdditiveNoise`, `HasAdditiveNoise.condExp_eq`,
  `HasAdditiveNoise.integral_sub_sq_eq_add_of_indepFun`,
  `HasAdditiveNoise.integral_sub_sq_eq_add`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 2.1: `totalSobolIndex`, `totalSobolIndex_sq_eq_integral_sq`,
    `totalSobolIndex_sq_eq_sub_sq`, `totalSobolIndex_sq_nonneg`.
  - Section 2.2 & Appendix B: `locoEstimator`, `pfiEstimator`, `cpiEstimator`.
  - Section 3.1: `HasAdditiveInnovation`,
    `HasAdditiveInnovation.condExp_eq`.
  - Section 3.2: `HasAdditiveNoise`,
    `HasAdditiveNoise.condExp_eq`, `HasAdditiveNoise.integral_sub_sq_eq_add_of_indepFun`,
    `HasAdditiveNoise.integral_sub_sq_eq_add`.
  - Section 4 & Section 4.2:
    `sobolCpiEstimator`, `sobolCpiCorrected`, `sobolCpiEstimator_one_eq_cpiEstimator`,
    `sobolCpiCorrected_one_eq_half_cpiEstimator`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Importance targets and empirical estimators -/

section Estimators

variable {ι Ω : Type*}

/-- Generalized Total Sobol Index of coordinate `j` under distribution `P` and loss `ℓ`, comparing
the expected loss of the reduced predictor `mMinus` against the full predictor `m`. -/
noncomputable def totalSobolIndex [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → ℝ) (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) : ℝ :=
  (∫ ω, ℓ (mMinus (dropCoord j (X ω))) (Y ω) ∂P) - ∫ ω, ℓ (m (X ω)) (Y ω) ∂P

/-- Definitional equality for `totalSobolIndex`. -/
theorem totalSobolIndex_def [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → ℝ) (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) :
    totalSobolIndex P X Y j ℓ m mMinus =
      (∫ ω, ℓ (mMinus (dropCoord j (X ω))) (Y ω) ∂P) - ∫ ω, ℓ (m (X ω)) (Y ω) ∂P := rfl

section TotalSobolSq

private lemma memLp_sub_of_memLp [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : MemLp (fun ω ↦ f ω - g ω) 2 P :=
  hf.sub hg

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {j : ι}
  {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}

/-- Under quadratic loss, when `m (X ω)` and `mMinus (dropCoord j (X ω))` represent the
conditional expectations of `Y` given `X` and `dropCoord j ∘ X`, the Total Sobol Index equals
`∫ (m(X) - mMinus(X^{-j}))^2`. -/
theorem totalSobolIndex_sq_eq_integral_sq
    (hX : Measurable X) (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus =
      ∫ ω, (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2 ∂P := by
  let f : Ω → ℝ := fun ω ↦ m (X ω)
  let g : Ω → ℝ := fun ω ↦ mMinus (dropCoord j (X ω))
  have hmL2 : MemLp f 2 P := (hYL2.condExp one_le_two).ae_eq hmEq.symm
  have hgL2 : MemLp g 2 P := (hYL2.condExp one_le_two).ae_eq hmMinusEq.symm
  have hg_sub_f_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ g ω - f ω) :=
    ((hmMinus.comp (measurable_dropCoord j)).sub hm).stronglyMeasurable.comp_measurable
      (comap_measurable X)
  have hY_int : Integrable Y P := hYL2.integrable one_le_two
  have hg_sub_f_L2 : MemLp (fun ω ↦ g ω - f ω) 2 P := hgL2.sub hmL2
  have hprod_Y : Integrable (fun ω ↦ (g ω - f ω) * Y ω) P := hg_sub_f_L2.integrable_mul hYL2
  have hprod_f : Integrable (fun ω ↦ (g ω - f ω) * f ω) P := hg_sub_f_L2.integrable_mul hmL2
  have hcross_eq : ∫ ω, (g ω - f ω) * Y ω ∂P = ∫ ω, (g ω - f ω) * f ω ∂P := by
    calc
      ∫ ω, (g ω - f ω) * Y ω ∂P
          = ∫ ω, P[fun ω' ↦ (g ω' - f ω') * Y ω' |
              MeasurableSpace.comap X inferInstance] ω ∂P :=
        (integral_condExp hX.comap_le).symm
      _ = ∫ ω, (g ω - f ω) * P[Y | MeasurableSpace.comap X inferInstance] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg_sub_f_sm hprod_Y hY_int)
      _ = ∫ ω, (g ω - f ω) * f ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hmEq] with ω hω
        rw [← hω]
  have hcross_zero : ∫ ω, (g ω - f ω) * (f ω - Y ω) ∂P = 0 := by
    have hsub : (fun ω ↦ (g ω - f ω) * (f ω - Y ω)) =
        fun ω ↦ (g ω - f ω) * f ω - (g ω - f ω) * Y ω := by
      ext ω; ring
    rw [hsub, integral_sub hprod_f hprod_Y, hcross_eq, sub_self]
  have hfY_int : Integrable (fun ω ↦ (f ω - Y ω) ^ 2) P :=
    (memLp_sub_of_memLp hmL2 hYL2).integrable_sq
  have hgf_int : Integrable (fun ω ↦ (g ω - f ω) ^ 2) P := hg_sub_f_L2.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * ((g ω - f ω) * (f ω - Y ω))) P := by
    have hmul : (fun ω ↦ 2 * ((g ω - f ω) * (f ω - Y ω))) =
        fun ω ↦ 2 * ((g ω - f ω) * f ω - (g ω - f ω) * Y ω) := by
      ext ω; ring
    rw [hmul]
    exact (hprod_f.sub hprod_Y).const_mul 2
  have hdecomp : (fun ω ↦ (mMinus (dropCoord j (X ω)) - Y ω) ^ 2) =
      fun ω ↦ ((g ω - f ω) ^ 2 + 2 * ((g ω - f ω) * (f ω - Y ω))) + (f ω - Y ω) ^ 2 := by
    ext ω; dsimp [f, g]; ring
  rw [totalSobolIndex_def, hdecomp,
    integral_add (f := fun ω ↦ (g ω - f ω) ^ 2 + 2 * ((g ω - f ω) * (f ω - Y ω)))
      (g := fun ω ↦ (f ω - Y ω) ^ 2) (hgf_int.add hcross_int) hfY_int,
    integral_add (f := fun ω ↦ (g ω - f ω) ^ 2)
      (g := fun ω ↦ 2 * ((g ω - f ω) * (f ω - Y ω))) hgf_int hcross_int,
    integral_const_mul, hcross_zero, mul_zero, add_zero]
  change (∫ ω, (g ω - f ω) ^ 2 ∂P) + (∫ ω, (f ω - Y ω) ^ 2 ∂P) -
      (∫ ω, (f ω - Y ω) ^ 2 ∂P) = _
  rw [add_sub_cancel_right]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp [f, g]
  ring

/-- Under quadratic loss and exact conditional-expectation predictors, the Total Sobol Index
equals `∫ (m(X))^2 - ∫ (mMinus(X^{-j}))^2`. -/
theorem totalSobolIndex_sq_eq_sub_sq
    (hX : Measurable X) (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus =
      (∫ ω, (m (X ω)) ^ 2 ∂P) - ∫ ω, (mMinus (dropCoord j (X ω))) ^ 2 ∂P := by
  let XMinus : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  have hXMinus : Measurable XMinus := (measurable_dropCoord j).comp hX
  have hm_le : MeasurableSpace.comap XMinus inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
    change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤
      MeasurableSpace.comap X inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
  let f : Ω → ℝ := fun ω ↦ m (X ω)
  let g : Ω → ℝ := fun ω ↦ mMinus (XMinus ω)
  have hmL2 : MemLp f 2 P := (hYL2.condExp one_le_two).ae_eq hmEq.symm
  have hgL2 : MemLp g 2 P := (hYL2.condExp one_le_two).ae_eq hmMinusEq.symm
  have hf_ce : P[f | MeasurableSpace.comap XMinus inferInstance] =ᵐ[P] g := by
    have h1 : P[f | MeasurableSpace.comap XMinus inferInstance] =ᵐ[P]
        P[P[Y | MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap XMinus inferInstance] :=
      condExp_congr_ae hmEq
    have h2 : P[P[Y | MeasurableSpace.comap X inferInstance] |
        MeasurableSpace.comap XMinus inferInstance] =ᵐ[P]
        P[Y | MeasurableSpace.comap XMinus inferInstance] :=
      condExp_condExp_of_le hm_le hX.comap_le
    exact h1.trans (h2.trans hmMinusEq.symm)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap XMinus inferInstance] g :=
    hmMinus.stronglyMeasurable.comp_measurable (comap_measurable XMinus)
  have hfg_int : Integrable (fun ω ↦ g ω * f ω) P := hgL2.integrable_mul hmL2
  have hgg_int : Integrable (fun ω ↦ g ω ^ 2) P := hgL2.integrable_sq
  have hff_int : Integrable (fun ω ↦ f ω ^ 2) P := hmL2.integrable_sq
  have hcross : ∫ ω, g ω * f ω ∂P = ∫ ω, g ω ^ 2 ∂P := by
    calc
      ∫ ω, g ω * f ω ∂P =
          ∫ ω, P[fun ω' ↦ g ω' * f ω' | MeasurableSpace.comap XMinus inferInstance] ω ∂P :=
        (integral_condExp hXMinus.comap_le).symm
      _ = ∫ ω, g ω * P[f | MeasurableSpace.comap XMinus inferInstance] ω ∂P :=
        integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hg_sm hfg_int (hmL2.integrable one_le_two))
      _ = ∫ ω, g ω ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ce] with ω hω
        rw [hω, sq]
  rw [totalSobolIndex_sq_eq_integral_sq hX hm hmMinus hYL2 hmEq hmMinusEq]
  have hsq : (fun ω ↦ (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2) =
      fun ω ↦ (f ω ^ 2 - 2 * (g ω * f ω)) + g ω ^ 2 := by
    ext ω; dsimp [f, g, XMinus]; ring
  have h2gf : Integrable (fun ω ↦ 2 * (g ω * f ω)) P := hfg_int.const_mul 2
  rw [hsq,
    integral_add (f := fun ω ↦ f ω ^ 2 - 2 * (g ω * f ω)) (g := fun ω ↦ g ω ^ 2)
      (hff_int.sub h2gf) hgg_int,
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * (g ω * f ω)) hff_int h2gf,
    integral_const_mul, hcross]
  dsimp [f, g, XMinus]
  ring

/-- Nonnegativity of the quadratic-loss Total Sobol Index for conditional-expectation
predictors. -/
theorem totalSobolIndex_sq_nonneg
    (hX : Measurable X) (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    0 ≤ totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus := by
  rw [totalSobolIndex_sq_eq_integral_sq hX hm hmMinus hYL2 hmEq hmMinusEq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end TotalSobolSq

/-- Leave-One-Covariate-Out (LOCO) empirical estimator on `n` test points `(x, y)`. -/
noncomputable def locoEstimator {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (mHat : EuclideanSpace ℝ ι → ℝ) (mMinusHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (ℓ (mMinusHat (dropCoord j (x i))) (y i) - ℓ (mHat (x i)) (y i))

/-- Definitional equality for `locoEstimator`. -/
theorem locoEstimator_def {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (mMinusHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    locoEstimator j ℓ mHat mMinusHat x y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (ℓ (mMinusHat (dropCoord j (x i))) (y i) - ℓ (mHat (x i)) (y i)) := rfl

/-- Permutation Feature Importance (PFI) empirical estimator for permutation `σ` of `Fin n`. -/
noncomputable def pfiEstimator {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (ℓ (mHat (updateCoord j (x i) (x (σ i) j))) (y i) - ℓ (mHat (x i)) (y i))

/-- Definitional equality for `pfiEstimator`. -/
theorem pfiEstimator_def {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    pfiEstimator j ℓ mHat σ x y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (ℓ (mHat (updateCoord j (x i) (x (σ i) j))) (y i) - ℓ (mHat (x i)) (y i)) := rfl

/-- Conditional Permutation Importance (CPI) empirical estimator using conditional samples
`cpiSample j νHat (x i) (x' i)`. -/
noncomputable def cpiEstimator {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (ℓ (mHat (cpiSample j νHat (x i) (x' i))) (y i) - ℓ (mHat (x i)) (y i))

/-- Definitional equality for `cpiEstimator`. -/
theorem cpiEstimator_def {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    cpiEstimator j ℓ mHat νHat x x' y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (ℓ (mHat (cpiSample j νHat (x i) (x' i))) (y i) - ℓ (mHat (x i)) (y i)) := rfl

/-- Uncorrected Sobol-CPI empirical estimator averaging `mHat` over `nCal` conditional samples
per test observation. -/
noncomputable def sobolCpiEstimator {n nCal : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (mHat : EuclideanSpace ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin nCal → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (ℓ ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat (cpiSample j νHat (x i) (xCal i k))) (y i) -
      ℓ (mHat (x i)) (y i))

/-- Definitional equality for `sobolCpiEstimator`. -/
theorem sobolCpiEstimator_def {n nCal : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (mHat : EuclideanSpace ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin nCal → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) :
    sobolCpiEstimator j ℓ mHat νHat x xCal y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (ℓ ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, mHat (cpiSample j νHat (x i) (xCal i k))) (y i) -
          ℓ (mHat (x i)) (y i)) := rfl

/-- Bias-corrected quadratic-loss Sobol-CPI(`nCal`) estimator scaled by `nCal / (nCal + 1)`. -/
noncomputable def sobolCpiCorrected {n nCal : ℕ} (j : ι) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin nCal → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) : ℝ :=
  ((nCal : ℝ) / ((nCal : ℝ) + 1)) *
    sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) mHat νHat x xCal y

/-- Definitional equality for `sobolCpiCorrected`. -/
theorem sobolCpiCorrected_def {n nCal : ℕ} (j : ι) (mHat : EuclideanSpace ℝ ι → ℝ)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin nCal → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) :
    sobolCpiCorrected j mHat νHat x xCal y =
      ((nCal : ℝ) / ((nCal : ℝ) + 1)) *
        sobolCpiEstimator j (fun a b ↦ (a - b) ^ 2) mHat νHat x xCal y := rfl

/-- At calibration size `1`, `sobolCpiEstimator` coincides with `cpiEstimator`. -/
theorem sobolCpiEstimator_one_eq_cpiEstimator {n : ℕ} (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (mHat : EuclideanSpace ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin 1 → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) :
    sobolCpiEstimator j ℓ mHat νHat x xCal y =
      cpiEstimator j ℓ mHat νHat x (fun i ↦ xCal i 0) y := by
  simp [sobolCpiEstimator_def, cpiEstimator_def]

/-- At calibration size `1`, `sobolCpiCorrected` equals half of quadratic-loss `cpiEstimator`. -/
theorem sobolCpiCorrected_one_eq_half_cpiEstimator {n : ℕ} (j : ι)
    (mHat : EuclideanSpace ℝ ι → ℝ) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (xCal : Fin n → Fin 1 → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) :
    sobolCpiCorrected j mHat νHat x xCal y =
      (1 / 2 : ℝ) * cpiEstimator j (fun a b ↦ (a - b) ^ 2) mHat νHat x (fun i ↦ xCal i 0) y := by
  rw [sobolCpiCorrected_def, sobolCpiEstimator_one_eq_cpiEstimator]
  norm_num

end Estimators

/-! ### 2. Additive innovation and additive noise assumptions -/

section Assumptions

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Coordinate `j` satisfies additive innovation with regression function `ν` if `ν` is
measurable and the residual `X^j - ν(X^{-j})` is centered and independent of `X^{-j}`. -/
def HasAdditiveInnovation (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (j : ι)
    (ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) : Prop :=
  Measurable ν ∧
    IndepFun (fun ω ↦ X ω j - ν (dropCoord j (X ω))) (fun ω ↦ dropCoord j (X ω)) P ∧
    ∫ ω, (X ω j - ν (dropCoord j (X ω))) ∂P = 0

/-- Definitional equality for `HasAdditiveInnovation`. -/
theorem hasAdditiveInnovation_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (j : ι)
    (ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) :
    HasAdditiveInnovation P X j ν =
      (Measurable ν ∧
        IndepFun (fun ω ↦ X ω j - ν (dropCoord j (X ω))) (fun ω ↦ dropCoord j (X ω)) P ∧
        ∫ ω, (X ω j - ν (dropCoord j (X ω))) ∂P = 0) := rfl

/-- Characterization of `HasAdditiveInnovation`. -/
@[simp, grind =]
theorem hasAdditiveInnovation_iff (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (j : ι)
    (ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) :
    HasAdditiveInnovation P X j ν ↔
      Measurable ν ∧
        IndepFun (fun ω ↦ X ω j - ν (dropCoord j (X ω))) (fun ω ↦ dropCoord j (X ω)) P ∧
        ∫ ω, (X ω j - ν (dropCoord j (X ω))) ∂P = 0 := Iff.rfl

/-- Under additive innovation, `ν(X^{-j})` equals the conditional expectation `E[X^j | X^{-j}]`
almost surely. -/
theorem HasAdditiveInnovation.condExp_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {j : ι} {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P X j ν) (hX : Measurable X)
    (hXInt : Integrable (fun ω ↦ X ω j) P)
    (hνInt : Integrable (fun ω ↦ ν (dropCoord j (X ω))) P) :
    P[fun ω ↦ X ω j | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ν (dropCoord j (X ω)) := by
  let XMinus : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  have hXMinus : Measurable XMinus := (measurable_dropCoord j).comp hX
  let eps : Ω → ℝ := fun ω ↦ X ω j - ν (XMinus ω)
  have heps_meas : Measurable eps :=
    ((measurable_eval_euclideanSpace j).comp hX).sub (hInn.1.comp hXMinus)
  have heps_ce : P[eps | MeasurableSpace.comap XMinus inferInstance] =ᵐ[P] 0 := by
    refine (condExp_indep_eq heps_meas.comap_le hXMinus.comap_le
      (comap_measurable eps).stronglyMeasurable hInn.2.1).trans ?_
    filter_upwards with ω
    exact hInn.2.2
  have hν_ce : P[fun ω ↦ ν (XMinus ω) | MeasurableSpace.comap XMinus inferInstance] =
      fun ω ↦ ν (XMinus ω) :=
    condExp_of_stronglyMeasurable hXMinus.comap_le
      (hInn.1.stronglyMeasurable.comp_measurable (comap_measurable XMinus)) hνInt
  have hsplit : (fun ω ↦ X ω j) = (fun ω ↦ ν (XMinus ω)) + eps := by
    ext ω; simp [eps, XMinus]
  have heps_int : Integrable eps P := hXInt.sub hνInt
  have hadd : P[fun ω ↦ X ω j | MeasurableSpace.comap XMinus inferInstance] =ᵐ[P]
      P[fun ω ↦ ν (XMinus ω) | MeasurableSpace.comap XMinus inferInstance] +
        P[eps | MeasurableSpace.comap XMinus inferInstance] := by
    rw [hsplit]
    exact condExp_add hνInt heps_int _
  filter_upwards [hadd, heps_ce] with ω h1 h2
  simp [h1, hν_ce, h2, XMinus]

/-- Regression model `(X, Y)` satisfies additive noise with regression function `m` if `m` is
measurable and the noise `Y - m(X)` is centered and independent of `X`. -/
def HasAdditiveNoise (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) : Prop :=
  Measurable m ∧
    IndepFun (fun ω ↦ Y ω - m (X ω)) X P ∧
    ∫ ω, (Y ω - m (X ω)) ∂P = 0

/-- Definitional equality for `HasAdditiveNoise`. -/
theorem hasAdditiveNoise_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) :
    HasAdditiveNoise P X Y m =
      (Measurable m ∧
        IndepFun (fun ω ↦ Y ω - m (X ω)) X P ∧
        ∫ ω, (Y ω - m (X ω)) ∂P = 0) := rfl

/-- Characterization of `HasAdditiveNoise`. -/
@[simp, grind =]
theorem hasAdditiveNoise_iff (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) :
    HasAdditiveNoise P X Y m ↔
      Measurable m ∧
        IndepFun (fun ω ↦ Y ω - m (X ω)) X P ∧
        ∫ ω, (Y ω - m (X ω)) ∂P = 0 := Iff.rfl

/-- Under additive noise, `m(X)` equals the conditional expectation `E[Y | X]` almost surely. -/
theorem HasAdditiveNoise.condExp_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    (hNoise : HasAdditiveNoise P X Y m) (hX : Measurable X) (hY : Measurable Y)
    (hYInt : Integrable Y P) (hmInt : Integrable (fun ω ↦ m (X ω)) P) :
    P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ m (X ω) := by
  let eps : Ω → ℝ := fun ω ↦ Y ω - m (X ω)
  have heps_meas : Measurable eps := hY.sub (hNoise.1.comp hX)
  have heps_ce : P[eps | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
    refine (condExp_indep_eq heps_meas.comap_le hX.comap_le
      (comap_measurable eps).stronglyMeasurable hNoise.2.1).trans ?_
    filter_upwards with ω
    exact hNoise.2.2
  have hm_ce : P[fun ω ↦ m (X ω) | MeasurableSpace.comap X inferInstance] = fun ω ↦ m (X ω) :=
    condExp_of_stronglyMeasurable hX.comap_le
      (hNoise.1.stronglyMeasurable.comp_measurable (comap_measurable X)) hmInt
  have hsplit : Y = (fun ω ↦ m (X ω)) + eps := by
    ext ω; simp [eps]
  have heps_int : Integrable eps P := hYInt.sub hmInt
  have hadd : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap X inferInstance] +
        P[eps | MeasurableSpace.comap X inferInstance] := by
    conv_lhs => rw [hsplit]
    exact condExp_add hmInt heps_int _
  filter_upwards [hadd, heps_ce] with ω h1 h2
  simp [h1, hm_ce, h2]

/-- Orthogonal squared-error decomposition when the noise `Y - m(X)` is independent of the
approximation error `m(X) - Z` (covering predictors `Z` that may depend on auxiliary
independent variables such as conditional permutations). -/
theorem HasAdditiveNoise.integral_sub_sq_eq_add_of_indepFun {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    (hNoise : HasAdditiveNoise P X Y m) {Z : Ω → ℝ}
    (hIndep : IndepFun (fun ω ↦ Y ω - m (X ω)) (fun ω ↦ m (X ω) - Z ω) P)
    (hEpsL2 : MemLp (fun ω ↦ Y ω - m (X ω)) 2 P)
    (hZL2 : MemLp (fun ω ↦ m (X ω) - Z ω) 2 P) :
    ∫ ω, (Y ω - Z ω) ^ 2 ∂P =
      (∫ ω, (Y ω - m (X ω)) ^ 2 ∂P) + ∫ ω, (m (X ω) - Z ω) ^ 2 ∂P := by
  let eps : Ω → ℝ := fun ω ↦ Y ω - m (X ω)
  let diff : Ω → ℝ := fun ω ↦ m (X ω) - Z ω
  have heps_sq : Integrable (fun ω ↦ eps ω ^ 2) P := hEpsL2.integrable_sq
  have hdiff_sq : Integrable (fun ω ↦ diff ω ^ 2) P := hZL2.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * (eps ω * diff ω)) P :=
    (hEpsL2.integrable_mul hZL2).const_mul 2
  have hcross : ∫ ω, eps ω * diff ω ∂P = 0 := by
    rw [hIndep.integral_fun_mul_eq_mul_integral hEpsL2.aestronglyMeasurable
      hZL2.aestronglyMeasurable, hNoise.2.2, zero_mul]
  have hdecomp : (fun ω ↦ (Y ω - Z ω) ^ 2) =
      fun ω ↦ (eps ω ^ 2 + 2 * (eps ω * diff ω)) + diff ω ^ 2 := by
    ext ω; dsimp [eps, diff]; ring
  rw [hdecomp,
    integral_add (f := fun ω ↦ eps ω ^ 2 + 2 * (eps ω * diff ω)) (g := fun ω ↦ diff ω ^ 2)
      (heps_sq.add hcross_int) hdiff_sq,
    integral_add (f := fun ω ↦ eps ω ^ 2) (g := fun ω ↦ 2 * (eps ω * diff ω))
      heps_sq hcross_int,
    integral_const_mul, hcross, mul_zero, add_zero]

/-- Orthogonal squared-error decomposition `E[(Y - g(X))^2] = E[ε^2] + E[(m(X) - g(X))^2]` under
additive noise. -/
theorem HasAdditiveNoise.integral_sub_sq_eq_add {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    (hNoise : HasAdditiveNoise P X Y m) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Measurable g)
    (hEpsL2 : MemLp (fun ω ↦ Y ω - m (X ω)) 2 P)
    (hDiffL2 : MemLp (fun ω ↦ m (X ω) - g (X ω)) 2 P) :
    ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P =
      (∫ ω, (Y ω - m (X ω)) ^ 2 ∂P) + ∫ ω, (m (X ω) - g (X ω)) ^ 2 ∂P := by
  have hIndep : IndepFun (fun ω ↦ Y ω - m (X ω)) (fun ω ↦ m (X ω) - g (X ω)) P := by
    have h := hNoise.2.1.comp measurable_id (hNoise.1.sub hg)
    refine h.congr .rfl (.of_forall fun ω ↦ ?_)
    simp
  exact hNoise.integral_sub_sq_eq_add_of_indepFun hIndep hEpsL2 hDiffL2

end Assumptions

end Papers.arxiv_2501_17520

end
