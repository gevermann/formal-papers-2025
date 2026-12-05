module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.GICAsymptotics
public import Papers.arxiv_2505_06028.MallowsProps

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Applications to Mallows Models and Impartial Culture (`arXiv:2505.06028`)

Formalization of Theorems 2, 4, 5, 7, and 9 (and their companion remarks and limits) from
Sections 4.2, 5.2, 6.2, and 7.2 and Appendices C.1 and C.3 of Emma Caizergues, François Durand,
Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach* (`arXiv:2505.06028v1`), under standard Lean
axioms.

## Main declarations

- **Theorem 2**:
  `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent`,
  `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent_explicit`,
  `mallowsLastCulture_three_weakCondorcetWinnerProb_isEquivalent`,
  `mallowsLastCulture_three_tendsto_zero`.
- **Theorem 4**:
  `impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov`,
  `impartialCulture_cumulantHessian_zero_inv`,
  `impartialCulture_cumulantHessian_zero_det`,
  `impartialCulture_condorcetWinnerProb_tendsto`,
  `impartialCulture_condorcetWinnerProb_tendsto_explicit`.
- **Theorem 5 (`\label{th:impartial}`, May 1971)**:
  `impartialCulture_condorcetWinnerProb_tendsto_erf`,
  `impartialCulture_condorcetWinnerProb_tendsto_stdNormalCDF`.
- **Theorem 7**:
  `mallowsLastCulture_four_condorcetWinnerProb_isEquivalent`,
  `mallowsLastCulture_four_tendsto_zero`.
- **Theorem 9 (`\label{th_mallows-3-first}`, Appendix C.3)**:
  `mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent_candTwo`,
  `mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent`,
  `mallowsFirstCulture_three_tendsto_one`.

## Source correspondence

- `arxiv.tex`:
  - Section 4.2 (`\label{th_mallows-3-last}`, lines 934–982):
    `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent`,
    `mallowsLastCulture_three_condorcetWinnerProb_isEquivalent_explicit`,
    `mallowsLastCulture_three_weakCondorcetWinnerProb_isEquivalent`,
    `mallowsLastCulture_three_tendsto_zero`.
  - Section 5.2 (`\label{th_impartial_culture}`,
    lines 1118–1169) and Appendix C.1 (lines 4568–4648):
    `impartialCulture_cumulantHessian_zero_inv`, `impartialCulture_cumulantHessian_zero_det`,
    `impartialCulture_condorcetWinnerProb_tendsto`,
    `impartialCulture_condorcetWinnerProb_tendsto_explicit`,
    `impartialCulture_condorcetWinnerProb_tendsto_erf`,
    `impartialCulture_condorcetWinnerProb_tendsto_stdNormalCDF`.
  - Section 6.2 (`\label{th_mallows-4-last}`, lines 1265–1272):
    `mallowsLastCulture_four_condorcetWinnerProb_isEquivalent`,
    `mallowsLastCulture_four_tendsto_zero`.
  - Section 7.2 (`\label{th_mallows-3-first}`, lines 1433–1445) and Appendix C.3 (lines
    4708–4756): `mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent_candTwo`,
    `mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent`,
    `mallowsFirstCulture_three_tendsto_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 0. Threshold-Index Arithmetic Helpers -/

private lemma condorcetThreshold_mem_Ioo (m : ℕ) (j : Fin (m - 1)) :
    condorcetThreshold m j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [condorcetThreshold_apply]
  exact ⟨by norm_num, by norm_num⟩

private lemma natFloor_half_eq (n : ℕ) : Nat.floor ((n : ℝ) / 2) = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n < 2 * (n / 2) + 2 := by omega
  have h1' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2' : (n : ℝ) < (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h2
  constructor <;> linarith

private lemma natCeil_half_eq (n : ℕ) : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have h1 : 2 * ((n + 1) / 2 - 1) < n := by omega
    have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
    have h1' : (2 : ℝ) * ((((n + 1) / 2 : ℕ) - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have hsub : ((((n + 1) / 2 : ℕ) - 1 : ℕ) : ℝ) = (((n + 1) / 2 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at h1'
    constructor <;> linarith

private lemma natFloor_half_add_natCeil_half (n : ℕ) :
    Nat.floor ((n : ℝ) / 2) + Nat.ceil ((n : ℝ) / 2) = n := by
  rw [natFloor_half_eq, natCeil_half_eq]; omega

private lemma toNat_ceil_half_sub_one (n : ℕ) :
    Int.toNat (⌈(1 / 2 : ℝ) * (n : ℝ)⌉ - 1) = Nat.ceil ((n : ℝ) / 2) - 1 := by
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  rw [hhalf, ← Int.natCast_ceil_eq_ceil (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  omega

private lemma toNat_floor_half (n : ℕ) :
    Int.toNat ⌊(1 / 2 : ℝ) * (n : ℝ)⌋ = Nat.floor ((n : ℝ) / 2) := by
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  rw [hhalf, ← Int.natCast_floor_eq_floor (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  exact Int.toNat_natCast _

/-! ### 1. Mallows Culture $\mathcal{M}_{3\text{ last}}$ (Theorem 2) -/

private lemma mallowsLastSaddle_three_lt_one {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 2) :
    (mallowsLastCulture 3 ρ).saddlePoint (condorcetThreshold 3) j < 1 := by
  rw [mallowsLastCulture_saddlePoint, mallowsLastSaddle_def, Real.expVec_apply]
  have hj : j ∈ MvPowerSeries.subcriticalSet (mallowsLastLogSaddle 3 ρ) := by
    rw [subcriticalSet_mallowsLastLogSaddle_three hρ]; exact Finset.mem_univ j
  exact MvPowerSeries.mem_subcriticalSet_iff.mp hj

/-- Theorem 2 (`\label{th_mallows-3-last}`, `arxiv.tex` lines 934–938): asymptotic probability
that candidate $3$ is the Condorcet winner under $\mathcal{M}_{3\text{ last}}$ for $\rho > 0$. -/
theorem mallowsLastCulture_three_condorcetWinnerProb_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    let C := mallowsLastCulture 3 ρ
    let τ := mallowsLastLogSaddle 3 ρ
    let ζ := mallowsLastSaddle 3 ρ
    Asymptotics.IsEquivalent atTop C.condorcetWinnerProb
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j : Fin 2, ((1 - ζ j) * ζ j ^ (Nat.ceil ((n : ℝ) / 2) - 1))) *
        (1 / (2 * Real.pi * (n : ℝ) * Real.sqrt (C.cumulantHessian τ).det))) := by
  intro C τ ζ
  have hbase := C.alphaWinnerProb_isEquivalent_of_saddlePoint_lt_one
    (condorcetThreshold_mem_Ioo 3) (mallowsLastSaddle_three_lt_one hρ)
  refine (hbase.congr_left (Eventually.of_forall fun n ↦
    (C.condorcetWinnerProb_def n).symm)).congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [mallowsLastCulture_logSaddlePoint, mallowsLastCulture_saddlePoint]
  simp only [complementThreshold_condorcetThreshold, condorcetThreshold_apply,
    toNat_ceil_half_sub_one]
  congr 2
  have h2pin_nn : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
  change Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ 2 * (C.cumulantHessian τ).det) = _
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2pin_nn]

/-- Explicit closed-form statement of Theorem 2 (`\label{th_mallows-3-last}`, `arxiv.tex`
line 938), substituting $\bm{\zeta} = (e^{-3\rho/2}, e^{-\rho/2})$,
$P(\bm{\zeta}) = 2 \frac{e^{-2\rho}(1 + e^{-\rho/2} + e^{-\rho})}{(1 + e^{-\rho})(1 + e^{-\rho} +
e^{-2\rho})}$, and
$\det(\mathcal{H}_K(\bm{\tau})) = \frac{1}{4}\frac{e^{-\rho/2}(1 + e^{-\rho})}{(1 + e^{-\rho/2} +
e^{-\rho})^2}$. -/
theorem mallowsLastCulture_three_condorcetWinnerProb_isEquivalent_explicit {ρ : ℝ} (hρ : 0 < ρ) :
    let ζ₀ : ℝ := Real.exp (-3 * ρ / 2)
    let ζ₁ : ℝ := Real.exp (-ρ / 2)
    let Pζ : ℝ :=
      2 * Real.exp (-2 * ρ) * (1 + Real.exp (-ρ / 2) + Real.exp (-ρ)) /
        ((1 + Real.exp (-ρ)) * (1 + Real.exp (-ρ) + Real.exp (-2 * ρ)))
    let detH : ℝ :=
      (1 / 4 : ℝ) *
        (Real.exp (-ρ / 2) * (1 + Real.exp (-ρ)) /
          (1 + Real.exp (-ρ / 2) + Real.exp (-ρ)) ^ 2)
    Asymptotics.IsEquivalent atTop (mallowsLastCulture 3 ρ).condorcetWinnerProb
      (fun n : ℕ ↦
        (Pζ ^ n /
          (((1 - ζ₀) * ζ₀ ^ (Nat.ceil ((n : ℝ) / 2) - 1)) *
            ((1 - ζ₁) * ζ₁ ^ (Nat.ceil ((n : ℝ) / 2) - 1)))) *
        (1 / (2 * Real.pi * (n : ℝ) * Real.sqrt detH))) := by
  intro ζ₀ ζ₁ Pζ detH
  refine (mallowsLastCulture_three_condorcetWinnerProb_isEquivalent hρ).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_two, mallowsLastSaddle_def, Real.expVec_apply, Real.expVec_apply,
    mallowsLastLogSaddle_three_zero, mallowsLastLogSaddle_three_one,
    ← mallowsLastSaddle_def, mallowsLastCulture_three_evalReal_saddle,
    mallowsLastCulture_three_det_cumulantHessian]

/-- Weak Condorcet winner counterpart of Theorem 2 (`arxiv.tex`, lines 979–981): replacing
$\lceil n / 2 \rceil - 1$ by $\lfloor n / 2 \rfloor$. -/
theorem mallowsLastCulture_three_weakCondorcetWinnerProb_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    let C := mallowsLastCulture 3 ρ
    let τ := mallowsLastLogSaddle 3 ρ
    let ζ := mallowsLastSaddle 3 ρ
    Asymptotics.IsEquivalent atTop C.weakCondorcetWinnerProb
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j : Fin 2, ((1 - ζ j) * ζ j ^ Nat.floor ((n : ℝ) / 2))) *
        (1 / (2 * Real.pi * (n : ℝ) * Real.sqrt (C.cumulantHessian τ).det))) := by
  intro C τ ζ
  have hbase := C.weakAlphaWinnerProb_isEquivalent_of_saddlePoint_lt_one
    (condorcetThreshold_mem_Ioo 3) (mallowsLastSaddle_three_lt_one hρ)
  refine (hbase.congr_left (Eventually.of_forall fun n ↦
    (C.weakCondorcetWinnerProb_def n).symm)).congr_right
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [mallowsLastCulture_logSaddlePoint, mallowsLastCulture_saddlePoint]
  simp only [complementThreshold_condorcetThreshold, condorcetThreshold_apply, toNat_floor_half]
  congr 2
  have h2pin_nn : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
  change Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ 2 * (C.cumulantHessian τ).det) = _
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2pin_nn]

/-- Exponential decay to $0$ of the Condorcet winner probability under $\mathcal{M}_{3\text{ last}}$
for $\rho > 0$ (`arxiv.tex`, line 977). -/
theorem mallowsLastCulture_three_tendsto_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (mallowsLastCulture 3 ρ).condorcetWinnerProb atTop (𝓝 0) := by
  rw [show (mallowsLastCulture 3 ρ).condorcetWinnerProb =
      (mallowsLastCulture 3 ρ).alphaWinnerProb (condorcetThreshold 3) by
    ext n; exact (mallowsLastCulture 3 ρ).condorcetWinnerProb_def n]
  exact (mallowsLastCulture 3 ρ).tendsto_alphaWinnerProb_zero_of_saddlePoint_lt_one
    (by decide : 2 ≤ 3) (condorcetThreshold_mem_Ioo 3) (mallowsLastSaddle_three_lt_one hρ)

/-! ### 2. Impartial Culture (Theorems 4 and 5) -/

/-- Identification of the Impartial Culture cumulant Hessian $\mathcal{H}_K(\bm{0})$ with the
canonical $(m - 1) \times (m - 1)$ equicorrelated covariance matrix `Matrix.equicorrelatedCov`. -/
theorem impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov (m : ℕ) [NeZero m] :
    (impartialCulture m).cumulantHessian 0 = Matrix.equicorrelatedCov (m - 1) := by
  rw [impartialCulture_cumulantHessian_zero_eq, Matrix.equicorrelatedCov_def]

/-- Equation `\label{eq:mHKIC}` (inverse formula, `arxiv.tex` line 1135): under Impartial Culture
with $m \ge 1$ candidates, $\mathcal{H}_K(\bm{0})^{-1} = 6(I - \frac{1}{m + 1} J)$. -/
theorem impartialCulture_cumulantHessian_zero_inv (m : ℕ) [NeZero m] :
    ((impartialCulture m).cumulantHessian 0)⁻¹ =
      (6 : ℝ) • (1 - (1 / ((m : ℝ) + 1)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  rw [impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov, Matrix.inv_equicorrelatedCov,
    Matrix.equicorrelatedInv_def]
  have hm : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
    rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]; ring
  rw [hm]

/-- Equation `\label{eq:mHKIC}` (determinant formula, `arxiv.tex` line 1137): under Impartial
Culture with $m \ge 1$ candidates,
$\det(\mathcal{H}_K(\bm{0})) = \frac{m + 1}{2} \frac{1}{6^{m-1}}$. -/
theorem impartialCulture_cumulantHessian_zero_det (m : ℕ) [NeZero m] :
    ((impartialCulture m).cumulantHessian 0).det =
      (((m : ℝ) + 1) / 2) * (1 / (6 : ℝ) ^ (m - 1)) := by
  rw [impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov, Matrix.det_equicorrelatedCov]
  have hm : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
    rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]; ring
  rw [hm]; ring

/-- Theorem 4 (`\label{th_impartial_culture}`, `arxiv.tex` lines 1118–1128): limiting Condorcet
winner probability under Impartial Culture expressed via `gaussianOrthantIntegral`. -/
theorem impartialCulture_condorcetWinnerProb_tendsto (m : ℕ) [NeZero m] :
    let H := (impartialCulture m).cumulantHessian 0
    Tendsto (impartialCulture m).condorcetWinnerProb atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral H⁻¹)) := by
  intro H
  have hcrit : ∀ j : Fin (m - 1), (impartialCulture m).saddlePoint (condorcetThreshold m) j = 1 :=
    fun j ↦ by rw [impartialCulture_saddlePoint]
  have hbase := (impartialCulture m).alphaWinnerProb_tendsto_of_saddlePoint_eq_one
    (condorcetThreshold_mem_Ioo m) hcrit
  rw [impartialCulture_logSaddlePoint] at hbase
  exact hbase.congr fun n ↦ ((impartialCulture m).condorcetWinnerProb_def n).symm

/-- Explicit orthant-integral form of Theorem 4 (`\label{th_impartial_culture}` +
`\label{eq:mHKIC}`, `arxiv.tex` lines 1118–1139) with the closed-form inverse and determinant. -/
theorem impartialCulture_condorcetWinnerProb_tendsto_explicit (m : ℕ) [NeZero m] :
    let Hinv : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
      (6 : ℝ) • (1 - (1 / ((m : ℝ) + 1)) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
    let detH : ℝ := (((m : ℝ) + 1) / 2) * (1 / (6 : ℝ) ^ (m - 1))
    Tendsto (impartialCulture m).condorcetWinnerProb atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * detH)) *
        ∫ u in Set.pi Set.univ (fun _ : Fin (m - 1) ↦ Set.Ioi (0 : ℝ)),
          Real.exp (-(dotProduct u (Hinv.mulVec u)) / 2))) := by
  intro Hinv detH
  have h := impartialCulture_condorcetWinnerProb_tendsto m
  dsimp only at h
  rw [MvPowerSeries.gaussianOrthantIntegral_def, impartialCulture_cumulantHessian_zero_det,
    impartialCulture_cumulantHessian_zero_inv] at h
  exact h

/-- Theorem 5 (`\label{th:impartial}`, May 1971, `arxiv.tex` lines 1149–1169): univariate
error-function / normal-CDF integral representation of the limiting Condorcet winner probability
under Impartial Culture. -/
theorem impartialCulture_condorcetWinnerProb_tendsto_erf (m : ℕ) [NeZero m] :
    Tendsto (impartialCulture m).condorcetWinnerProb atTop
      (𝓝 ((1 / Real.sqrt Real.pi) *
        ∫ u : ℝ, Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ (m - 1))) := by
  have h := impartialCulture_condorcetWinnerProb_tendsto m
  dsimp only at h
  rw [impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov,
    MvPowerSeries.equicorrelated_gaussianOrthantIntegral_eq_stdNormalCDF_integral (m - 1)] at h
  exact h

/-- Equivalent form of Theorem 5 obtained by the reflection $u \mapsto -u$ using
`ProbabilityTheory.stdNormalCDF_neg`. -/
theorem impartialCulture_condorcetWinnerProb_tendsto_stdNormalCDF (m : ℕ) [NeZero m] :
    Tendsto (impartialCulture m).condorcetWinnerProb atTop
      (𝓝 ((1 / Real.sqrt Real.pi) *
        ∫ u : ℝ, Real.exp (-(u ^ 2)) * (ProbabilityTheory.stdNormalCDF u) ^ (m - 1))) := by
  have h := impartialCulture_condorcetWinnerProb_tendsto_erf m
  have href :
      (∫ u : ℝ, Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ (m - 1)) =
        ∫ u : ℝ, Real.exp (-(u ^ 2)) * (ProbabilityTheory.stdNormalCDF u) ^ (m - 1) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun u : ℝ ↦ Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ (m - 1)) volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [neg_sq, ProbabilityTheory.stdNormalCDF_neg, sub_sub_cancel]
  rwa [href] at h

/-! ### 3. Mallows Culture $\mathcal{M}_{4\text{ last}}$ (Theorem 7) -/

private lemma mallowsLastSaddle_four_le_one {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 3) :
    (mallowsLastCulture 4 ρ).saddlePoint (condorcetThreshold 4) j ≤ 1 := by
  rw [mallowsLastCulture_saddlePoint, mallowsLastSaddle_def, Real.expVec_apply,
    Real.exp_le_one_iff]
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change mallowsLastLogSaddle 4 ρ 0 ≤ 0
    rw [mallowsLastLogSaddle_four_zero]; linarith
  · change mallowsLastLogSaddle 4 ρ 1 ≤ 0
    rw [mallowsLastLogSaddle_four_one]; linarith
  · change mallowsLastLogSaddle 4 ρ 2 ≤ 0
    rw [mallowsLastLogSaddle_four_two]

/-- Theorem 7 (`\label{th_mallows-4-last}`, `arxiv.tex` lines 1265–1272): asymptotic probability
that candidate $4$ is the Condorcet winner under $\mathcal{M}_{4\text{ last}}$ for $\rho > 0$,
with unique critical adversary `2 : Fin 3` (1-indexed adversary $3$). -/
theorem mallowsLastCulture_four_condorcetWinnerProb_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    let C := mallowsLastCulture 4 ρ
    let τ := mallowsLastLogSaddle 4 ρ
    let ζ := mallowsLastSaddle 4 ρ
    let S := MvPowerSeries.subcriticalSet τ
    let H := C.cumulantHessian τ
    Asymptotics.IsEquivalent atTop C.condorcetWinnerProb
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j ∈ S, ((1 - ζ j) * ζ j ^ (Nat.ceil ((n : ℝ) / 2) - 1))) *
        (1 / (4 * Real.pi * (n : ℝ) * Real.sqrt (H.det * H⁻¹ 2 2)))) := by
  intro C τ ζ S H
  have hbase := C.alphaWinnerProb_isEquivalent_of_saddlePoint_le_one
    (condorcetThreshold_mem_Ioo 4) (mallowsLastSaddle_four_le_one hρ)
  have hCset : MvPowerSeries.criticalSet τ = {2} := criticalSet_mallowsLastLogSaddle_four hρ
  have h2mem : (2 : Fin 3) ∈ MvPowerSeries.criticalSet τ := by rw [hCset]; simp
  let huniq : Unique (MvPowerSeries.criticalSet τ) :=
    { default := ⟨2, h2mem⟩
      uniq := fun x ↦ Subtype.ext (by
        have hx : x.1 ∈ ({2} : Finset (Fin 3)) := hCset ▸ x.2
        exact Finset.mem_singleton.mp hx) }
  have hHinv_pos : 0 < H⁻¹ 2 2 := ((C.posDef_cumulantHessian τ).inv).diag_pos
  have hM_eq : MvPowerSeries.criticalInvSubmatrix H τ huniq.default huniq.default = H⁻¹ 2 2 := by
    rw [MvPowerSeries.criticalInvSubmatrix_apply]; rfl
  have hM_pos : 0 < MvPowerSeries.criticalInvSubmatrix H τ huniq.default huniq.default := by
    rw [hM_eq]; exact hHinv_pos
  have hG : MvPowerSeries.gaussianOrthantIntegral (MvPowerSeries.criticalInvSubmatrix H τ) =
      Real.sqrt (Real.pi / (2 * H⁻¹ 2 2)) := by
    have h := @MvPowerSeries.gaussianOrthantIntegral_unique
      (MvPowerSeries.criticalSet τ) inferInstance huniq
      (MvPowerSeries.criticalInvSubmatrix H τ) hM_pos
    rwa [hM_eq] at h
  have hdet_pos : 0 < H.det := C.det_cumulantHessian_pos τ
  have hScard : S.card = 2 := card_subcriticalSet_mallowsLastLogSaddle_four hρ
  refine (hbase.congr_left (Eventually.of_forall fun n ↦
    (C.condorcetWinnerProb_def n).symm)).congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [mallowsLastCulture_logSaddlePoint, mallowsLastCulture_saddlePoint]
  simp only [complementThreshold_condorcetThreshold, condorcetThreshold_apply,
    toNat_ceil_half_sub_one]
  change (C.charSeries.evalReal ζ ^ n /
      ∏ j ∈ S, ((1 - ζ j) * ζ j ^ (Nat.ceil ((n : ℝ) / 2) - 1))) *
      (1 / Real.sqrt ((2 * Real.pi) ^ (4 - 1) * (n : ℝ) ^ S.card * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral (MvPowerSeries.criticalInvSubmatrix H τ) = _
  rw [mul_assoc, hG, hScard]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_nn : 0 ≤ (1 / Real.sqrt ((2 * Real.pi) ^ (4 - 1) * (n : ℝ) ^ 2 * H.det)) *
      Real.sqrt (Real.pi / (2 * H⁻¹ 2 2)) := by positivity
  have hR_nn : 0 ≤ 1 / (4 * Real.pi * (n : ℝ) * Real.sqrt (H.det * H⁻¹ 2 2)) := by positivity
  rw [← Real.sqrt_sq hL_nn, ← Real.sqrt_sq hR_nn]
  congr 1
  rw [mul_pow, div_pow, div_pow, one_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hn_pos.ne', hdet_pos.ne', hHinv_pos.ne']
  ring

/-- Exponential decay to $0$ of the Condorcet winner probability under $\mathcal{M}_{4\text{ last}}$
for $\rho > 0$ (`arxiv.tex`, line 1210). -/
theorem mallowsLastCulture_four_tendsto_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (mallowsLastCulture 4 ρ).condorcetWinnerProb atTop (𝓝 0) := by
  rw [show (mallowsLastCulture 4 ρ).condorcetWinnerProb =
      (mallowsLastCulture 4 ρ).alphaWinnerProb (condorcetThreshold 4) by
    ext n; exact (mallowsLastCulture 4 ρ).condorcetWinnerProb_def n]
  have h0_lt : (mallowsLastCulture 4 ρ).saddlePoint (condorcetThreshold 4) 0 < 1 := by
    rw [mallowsLastCulture_saddlePoint, mallowsLastSaddle_def, Real.expVec_apply,
      mallowsLastLogSaddle_four_zero, Real.exp_lt_one_iff]
    linarith
  exact (mallowsLastCulture 4 ρ).tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one
    (condorcetThreshold_mem_Ioo 4) (mallowsLastSaddle_four_le_one hρ) ⟨0, h0_lt⟩

/-! ### 4. Mallows Culture $\mathcal{M}_{3\text{ first}}$ (Theorem 9 and Appendix C.3) -/

/-- For any generic $3$-candidate culture and any single adversary $j \in \mathrm{Fin}\,2$, the
$1 \times 1$ transformed cumulant Hessian at the Condorcet log saddle point of $(\emptyset, \{j\})$
has determinant $1 / 4$. -/
private lemma det_transformedCumulantHessian_empty_singleton_eq_quarter
    (C : Culture 3) [C.IsGeneric] (j : Fin 2) :
    (C.transformedCumulantHessian ∅ {j}
      (C.transformedLogSaddlePoint ∅ {j} (condorcetThreshold 3))).det = (1 / 4 : ℝ) := by
  set τ := C.transformedLogSaddlePoint ∅ {j} (condorcetThreshold 3)
  have hjmem : j ∈ (∅ : Finset (Fin 2)) ∪ {j} := by simp
  let huniq : Unique ↥((∅ : Finset (Fin 2)) ∪ {j}) :=
    { default := ⟨j, hjmem⟩
      uniq := fun x ↦ Subtype.ext (by
        have hx : x.1 ∈ ({j} : Finset (Fin 2)) := by simpa using x.2
        exact Finset.mem_singleton.mp hx) }
  have hdet : (C.transformedCumulantHessian ∅ {j} τ).det =
      C.transformedCumulantHessian ∅ {j} τ huniq.default huniq.default :=
    @Matrix.det_unique _ _ _ huniq _ _ _
  rw [hdet, Culture.transformedCumulantHessian_apply, MvPowerSeries.cumulantHessian_apply]
  have hgrad : (C.transformedCharSeries ∅ {j}).cumulantGrad (padActiveZero ∅ {j} τ) j = 1 / 2 := by
    have hsp := C.isTransformedLogSaddlePoint_transformedLogSaddlePoint
      (Finset.disjoint_empty_left {j}) (condorcetThreshold_mem_Ioo 3)
    have h1 := congr_fun (Culture.isTransformedLogSaddlePoint_iff.mp hsp) j
    simpa [τ, transformedThreshold_apply, condorcetThreshold_apply] using h1
  change (∑' n : Fin 2 →₀ ℕ,
    (C.transformedCharSeries ∅ {j}).boltzmannProb (padActiveZero ∅ {j} τ) n *
      ((n j : ℝ) - (C.transformedCharSeries ∅ {j}).cumulantGrad (padActiveZero ∅ {j} τ) j) *
      ((n j : ℝ) - (C.transformedCharSeries ∅ {j}).cumulantGrad (padActiveZero ∅ {j} τ) j)) = 1 / 4
  rw [hgrad]
  have hassoc : (∑' n : Fin 2 →₀ ℕ,
      (C.transformedCharSeries ∅ {j}).boltzmannProb (padActiveZero ∅ {j} τ) n *
        ((n j : ℝ) - 1 / 2) * ((n j : ℝ) - 1 / 2)) =
      ∑' n : Fin 2 →₀ ℕ,
        (C.transformedCharSeries ∅ {j}).boltzmannProb (padActiveZero ∅ {j} τ) n *
          (((n j : ℝ) - 1 / 2) * ((n j : ℝ) - 1 / 2)) :=
    tsum_congr fun n ↦ by ring
  rw [hassoc, C.tsum_boltzmannProb_transformedCharSeries_mul]
  have hsq : ∀ S : Finset (Fin 2),
      ((transformedExponents ∅ {j} S j : ℝ) - 1 / 2) *
        ((transformedExponents ∅ {j} S j : ℝ) - 1 / 2) = 1 / 4 := fun S ↦ by
    rw [transformedExponents_apply]; simp only [Finset.notMem_empty, Finset.mem_singleton,
      ↓reduceIte]; split_ifs <;> norm_num
  simp_rw [hsq, ← Finset.sum_mul]
  have hZ_eq : (∑ S : Finset (Fin 2), C.subsetProb S *
      ∏ k : Fin 2, Real.expVec (padActiveZero ∅ {j} τ) k ^ transformedExponents ∅ {j} S k) =
      (C.transformedCharSeries ∅ {j}).evalReal (Real.expVec (padActiveZero ∅ {j} τ)) := by
    rw [transformedCharSeries_def, MvPowerSeries.evalReal_coe_mvPolynomial,
      C.eval_transformedCharPoly]
  have hZ_pos :
      0 < (C.transformedCharSeries ∅ {j}).evalReal (Real.expVec (padActiveZero ∅ {j} τ)) := by
    rw [← hZ_eq]
    refine Finset.sum_pos (fun S _ ↦ mul_pos (C.subsetProb_pos_of_isGeneric S)
      (Finset.prod_pos fun k _ ↦ pow_pos (Real.expVec_pos _ k) _)) Finset.univ_nonempty
  rw [hZ_eq, mul_div_cancel_left₀ _ hZ_pos.ne']

private lemma mallowsFirstThree_padActiveZero_candOne (ρ : ℝ) :
    Real.expVec (padActiveZero (∅ : Finset (Fin 2)) {0}
      ((mallowsFirstCulture 3 ρ).transformedLogSaddlePoint ∅ {0} (condorcetThreshold 3))) =
    Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (mallowsFirstThreeSaddleOne ρ) := by
  ext j
  rw [Real.expVec_apply]
  fin_cases j
  · have hmem : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) ∪ {0} := by simp
    change Real.exp (padActiveZero (∅ : Finset (Fin 2)) {0} _ 0) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (mallowsFirstThreeSaddleOne ρ) 0
    rw [padActiveZero_of_mem _ _ _ hmem, ← Culture.transformedSaddlePoint_apply,
      mallowsFirstCulture_three_transformedSaddlePoint_candOne, Function.update_self]
  · have hnot : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) ∪ {0} := by decide
    change Real.exp (padActiveZero (∅ : Finset (Fin 2)) {0} _ 1) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (mallowsFirstThreeSaddleOne ρ) 1
    rw [padActiveZero_of_notMem _ _ _ hnot, Real.exp_zero,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

private lemma mallowsFirstThree_padActiveZero_candTwo (ρ : ℝ) :
    Real.expVec (padActiveZero (∅ : Finset (Fin 2)) {1}
      ((mallowsFirstCulture 3 ρ).transformedLogSaddlePoint ∅ {1} (condorcetThreshold 3))) =
    Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ) := by
  ext j
  rw [Real.expVec_apply]
  fin_cases j
  · have hnot : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) ∪ {1} := by decide
    change Real.exp (padActiveZero (∅ : Finset (Fin 2)) {1} _ 0) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ) 0
    rw [padActiveZero_of_notMem _ _ _ hnot, Real.exp_zero,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · have hmem : (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) ∪ {1} := by simp
    change Real.exp (padActiveZero (∅ : Finset (Fin 2)) {1} _ 1) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (mallowsFirstThreeSaddleTwo ρ) 1
    rw [padActiveZero_of_mem _ _ _ hmem, ← Culture.transformedSaddlePoint_apply,
      mallowsFirstCulture_three_transformedSaddlePoint_candTwo, Function.update_self]

private lemma mallowsFirstThree_mixedOutcomeProb_candOne_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    let ξ₁ := mallowsFirstThreeSaddleOne ρ
    let P₁ := MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 ξ₁)
      ((mallowsFirstCulture 3 ρ).transformedCharPoly {1} {0})
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {0})
      (fun n : ℕ ↦
        (P₁ ^ n / ξ₁ ^ Nat.floor ((n : ℝ) / 2)) * (1 / (1 - ξ₁)) *
          Real.sqrt (2 / (Real.pi * (n : ℝ)))) := by
  intro ξ₁ P₁
  set C := mallowsFirstCulture 3 ρ
  have hY_lt : ∀ k : ↥((∅ : Finset (Fin 2)) ∪ {0}), k.1 ∈ ({0} : Finset (Fin 2)) →
      C.transformedSaddlePoint ∅ {0} (condorcetThreshold 3) k < 1 := by
    intro k hk
    have hk0 : k = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hk)
    rw [hk0, mallowsFirstCulture_three_transformedSaddlePoint_candOne]
    exact mallowsFirstThreeSaddleOne_lt_one hρ
  have hbase := C.mixedOutcomeProb_isEquivalent (condorcetThreshold_mem_Ioo 3)
    (Finset.disjoint_empty_left {0}) (fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)) hY_lt
  have hS_empty : C.transformedSubcriticalX (condorcetThreshold 3) ∅ {0} = ∅ := by
    rw [Culture.transformedSubcriticalX_def]; simp
  have hC_empty : C.transformedCriticalX (condorcetThreshold 3) ∅ {0} = ∅ := by
    rw [Culture.transformedCriticalX_def]; simp
  have hC_isEmpty : IsEmpty (C.transformedCriticalX (condorcetThreshold 3) ∅ {0}) :=
    ⟨fun x ↦ by rw [hC_empty] at x; exact Finset.notMem_empty _ x.2⟩
  have hG1 : MvPowerSeries.gaussianOrthantIntegral
      (C.transformedCriticalInvSubmatrix (condorcetThreshold 3) ∅ {0}) = 1 :=
    MvPowerSeries.gaussianOrthantIntegral_of_isEmpty _
  have hdet : (C.transformedCumulantHessian ∅ {0}
      (C.transformedLogSaddlePoint ∅ {0} (condorcetThreshold 3))).det = 1 / 4 :=
    det_transformedCumulantHessian_empty_singleton_eq_quarter C 0
  have heval : (C.transformedCharSeries ∅ {0}).evalReal (Real.expVec (padActiveZero ∅ {0}
      (C.transformedLogSaddlePoint ∅ {0} (condorcetThreshold 3)))) = P₁ := by
    rw [transformedCharSeries_def, MvPowerSeries.evalReal_coe_mvPolynomial,
      mallowsFirstThree_padActiveZero_candOne,
      mallowsFirstCulture_three_eval_transformedCharPoly_empty_candOne,
      ← mallowsFirstCulture_three_eval_transformedCharPoly_candOne]
  refine hbase.congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [hS_empty, hG1, hdet, heval, Finset.empty_union, Finset.prod_empty, one_mul,
    Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton, pow_one, pow_one, mul_one,
    mallowsFirstThree_padActiveZero_candOne, Function.update_self, condorcetThreshold_apply,
    toNat_floor_half]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show 2 * Real.pi * (n : ℝ) * (1 / 4 : ℝ) = Real.pi * (n : ℝ) / 2 by ring,
    Real.sqrt_div (by positivity), one_div_div, Real.sqrt_div (by positivity)]

private lemma mallowsFirstThree_mixedOutcomeProb_candTwo_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    let ξ₂ := mallowsFirstThreeSaddleTwo ρ
    let P₂ := MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ξ₂)
      ((mallowsFirstCulture 3 ρ).transformedCharPoly {0} {1})
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {1})
      (fun n : ℕ ↦
        (P₂ ^ n / ξ₂ ^ Nat.floor ((n : ℝ) / 2)) * (1 / (1 - ξ₂)) *
          Real.sqrt (2 / (Real.pi * (n : ℝ)))) := by
  intro ξ₂ P₂
  set C := mallowsFirstCulture 3 ρ
  have hY_lt : ∀ k : ↥((∅ : Finset (Fin 2)) ∪ {1}), k.1 ∈ ({1} : Finset (Fin 2)) →
      C.transformedSaddlePoint ∅ {1} (condorcetThreshold 3) k < 1 := by
    intro k hk
    have hk1 : k = ⟨1, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hk)
    rw [hk1, mallowsFirstCulture_three_transformedSaddlePoint_candTwo]
    exact mallowsFirstThreeSaddleTwo_lt_one hρ
  have hbase := C.mixedOutcomeProb_isEquivalent (condorcetThreshold_mem_Ioo 3)
    (Finset.disjoint_empty_left {1}) (fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)) hY_lt
  have hS_empty : C.transformedSubcriticalX (condorcetThreshold 3) ∅ {1} = ∅ := by
    rw [Culture.transformedSubcriticalX_def]; simp
  have hC_empty : C.transformedCriticalX (condorcetThreshold 3) ∅ {1} = ∅ := by
    rw [Culture.transformedCriticalX_def]; simp
  have hC_isEmpty : IsEmpty (C.transformedCriticalX (condorcetThreshold 3) ∅ {1}) :=
    ⟨fun x ↦ by rw [hC_empty] at x; exact Finset.notMem_empty _ x.2⟩
  have hG1 : MvPowerSeries.gaussianOrthantIntegral
      (C.transformedCriticalInvSubmatrix (condorcetThreshold 3) ∅ {1}) = 1 :=
    MvPowerSeries.gaussianOrthantIntegral_of_isEmpty _
  have hdet : (C.transformedCumulantHessian ∅ {1}
      (C.transformedLogSaddlePoint ∅ {1} (condorcetThreshold 3))).det = 1 / 4 :=
    det_transformedCumulantHessian_empty_singleton_eq_quarter C 1
  have heval : (C.transformedCharSeries ∅ {1}).evalReal (Real.expVec (padActiveZero ∅ {1}
      (C.transformedLogSaddlePoint ∅ {1} (condorcetThreshold 3)))) = P₂ := by
    rw [transformedCharSeries_def, MvPowerSeries.evalReal_coe_mvPolynomial,
      mallowsFirstThree_padActiveZero_candTwo,
      mallowsFirstCulture_three_eval_transformedCharPoly_empty_candTwo,
      ← mallowsFirstCulture_three_eval_transformedCharPoly_candTwo]
  refine hbase.congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [hS_empty, hG1, hdet, heval, Finset.empty_union, Finset.prod_empty, one_mul,
    Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton, pow_one, pow_one, mul_one,
    mallowsFirstThree_padActiveZero_candTwo, Function.update_self, condorcetThreshold_apply,
    toNat_floor_half]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show 2 * Real.pi * (n : ℝ) * (1 / 4 : ℝ) = Real.pi * (n : ℝ) / 2 by ring,
    Real.sqrt_div (by positivity), one_div_div, Real.sqrt_div (by positivity)]

/-- Domination step of Appendix C.3 (`arxiv.tex`, lines 4740–4747): under
$\mathcal{M}_{3\text{ first}}$ with $\rho > 0$, the probability that candidate $3$ fails to be the
Condorcet winner is asymptotically equivalent to $\mathbb{P}(3 \preccurlyeq_{\bm{1}/2} \{2\})$. -/
theorem mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent_candTwo
    {ρ : ℝ} (hρ : 0 < ρ) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ 1 - (mallowsFirstCulture 3 ρ).condorcetWinnerProb n)
      (fun n : ℕ ↦
        (mallowsFirstCulture 3 ρ).mixedOutcomeProb (condorcetThreshold 3) n ∅ {1}) := by
  set C := mallowsFirstCulture 3 ρ
  set α := condorcetThreshold 3
  set ξ₁ := mallowsFirstThreeSaddleOne ρ
  set ξ₂ := mallowsFirstThreeSaddleTwo ρ
  set P₁ := MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 ξ₁)
    (C.transformedCharPoly {1} {0})
  set P₂ := MvPolynomial.eval (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ξ₂)
    (C.transformedCharPoly {0} {1})
  set A₁ : ℕ → ℝ := fun n ↦
    (P₁ ^ n / ξ₁ ^ Nat.floor ((n : ℝ) / 2)) * (1 / (1 - ξ₁)) *
      Real.sqrt (2 / (Real.pi * (n : ℝ)))
  set A₂ : ℕ → ℝ := fun n ↦
    (P₂ ^ n / ξ₂ ^ Nat.floor ((n : ℝ) / 2)) * (1 / (1 - ξ₂)) *
      Real.sqrt (2 / (Real.pi * (n : ℝ)))
  have h1 := mallowsFirstThree_mixedOutcomeProb_candOne_isEquivalent hρ
  have h2 := mallowsFirstThree_mixedOutcomeProb_candTwo_isEquivalent hρ
  have hξ₁_pos : 0 < ξ₁ := mallowsFirstThreeSaddleOne_pos ρ
  have hξ₂_pos : 0 < ξ₂ := mallowsFirstThreeSaddleTwo_pos ρ
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := mallowsFirstThreeSaddleOne_lt_saddleTwo hρ
  have hξ₁_lt1 : ξ₁ < 1 := mallowsFirstThreeSaddleOne_lt_one hρ
  have hξ₂_lt1 : ξ₂ < 1 := mallowsFirstThreeSaddleTwo_lt_one hρ
  obtain ⟨hb₁_pos, hb_lt, _⟩ := mallowsFirstThreeBaseOne_lt_baseTwo hρ
  have hb₂_pos : 0 < mallowsFirstThreeBaseTwo ρ := hb₁_pos.trans hb_lt
  have hP₁_eq : P₁ = mallowsFirstThreeBaseOne ρ * Real.sqrt ξ₁ := by
    rw [mallowsFirstThreeBaseOne_def, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hξ₁_pos)]
  have hP₂_eq : P₂ = mallowsFirstThreeBaseTwo ρ * Real.sqrt ξ₂ := by
    rw [mallowsFirstThreeBaseTwo_def, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hξ₂_pos)]
  have hratio_zero : Tendsto (fun n : ℕ ↦ A₁ n / A₂ n) atTop (𝓝 0) := by
    set q : ℝ := mallowsFirstThreeBaseOne ρ / mallowsFirstThreeBaseTwo ρ
    have hq_pos : 0 < q := div_pos hb₁_pos hb₂_pos
    have hq_lt1 : q < 1 := (div_lt_one hb₂_pos).mpr hb_lt
    set K : ℝ := (1 - ξ₂) / (1 - ξ₁)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul K))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hP₁_pos : 0 < P₁ := by rw [hP₁_eq]; positivity
    have hP₂_pos : 0 < P₂ := by rw [hP₂_eq]; positivity
    have hsqrt_pos : 0 < Real.sqrt (2 / (Real.pi * (n : ℝ))) :=
      Real.sqrt_pos.mpr (div_pos zero_lt_two (mul_pos Real.pi_pos hn_pos))
    have h1ξ₁ : 0 < 1 - ξ₁ := sub_pos.mpr hξ₁_lt1
    have h1ξ₂ : 0 < 1 - ξ₂ := sub_pos.mpr hξ₂_lt1
    have hA₁_pos : 0 < A₁ n := by dsimp only [A₁]; positivity
    have hA₂_pos : 0 < A₂ n := by dsimp only [A₂]; positivity
    rw [Real.norm_of_nonneg (div_pos hA₁_pos hA₂_pos).le]
    have hrat_eq : A₁ n / A₂ n =
        K * q ^ n * ((Real.sqrt ξ₁ / Real.sqrt ξ₂) ^ n / (ξ₁ / ξ₂) ^ Nat.floor ((n : ℝ) / 2)) := by
      dsimp only [A₁, A₂, K, q]
      rw [hP₁_eq, hP₂_eq, mul_pow, mul_pow, div_pow, div_pow, div_pow]
      field_simp [h1ξ₁.ne', h1ξ₂.ne', hsqrt_pos.ne', (pow_pos hξ₁_pos _).ne',
        (pow_pos hξ₂_pos _).ne', (pow_pos hb₂_pos _).ne',
        (pow_pos (Real.sqrt_pos.mpr hξ₂_pos) _).ne']
    have hexp_le : (Real.sqrt ξ₁ / Real.sqrt ξ₂) ^ n / (ξ₁ / ξ₂) ^ Nat.floor ((n : ℝ) / 2) ≤ 1 := by
      set r : ℝ := ξ₁ / ξ₂
      have hr_pos : 0 < r := div_pos hξ₁_pos hξ₂_pos
      have hr_lt1 : r < 1 := (div_lt_one hξ₂_pos).mpr hξ₁_lt_ξ₂
      have hsr : Real.sqrt ξ₁ / Real.sqrt ξ₂ = Real.sqrt r :=
        (Real.sqrt_div hξ₁_pos.le ξ₂).symm
      rw [hsr, div_le_one (pow_pos hr_pos _)]
      have h2k : 2 * Nat.floor ((n : ℝ) / 2) ≤ n := by
        rw [natFloor_half_eq]; exact Nat.mul_div_le n 2
      calc Real.sqrt r ^ n ≤ Real.sqrt r ^ (2 * Nat.floor ((n : ℝ) / 2)) :=
            pow_le_pow_of_le_one (Real.sqrt_nonneg _)
              (Real.sqrt_le_one.mpr hr_lt1.le) h2k
        _ = (Real.sqrt r ^ 2) ^ Nat.floor ((n : ℝ) / 2) := by rw [pow_mul]
        _ = r ^ Nat.floor ((n : ℝ) / 2) := by rw [Real.sq_sqrt hr_pos.le]
    rw [hrat_eq]
    calc K * q ^ n * ((Real.sqrt ξ₁ / Real.sqrt ξ₂) ^ n / (ξ₁ / ξ₂) ^ Nat.floor ((n : ℝ) / 2))
        ≤ K * q ^ n * 1 := by gcongr
      _ = K * q ^ n := mul_one _
  have hA_littleO : A₁ =o[atTop] A₂ := Asymptotics.isLittleO_iff_tendsto'
    ((eventually_ge_atTop 1).mono fun n hn h0 ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hP₂_pos : 0 < P₂ := by rw [hP₂_eq]; positivity
      have h1ξ₂ : 0 < 1 - ξ₂ := sub_pos.mpr hξ₂_lt1
      have hA₂_pos : 0 < A₂ n := by dsimp only [A₂]; positivity
      exact False.elim (hA₂_pos.ne' h0)) |>.mpr hratio_zero
  have hP_littleO :
      (fun n : ℕ ↦ C.mixedOutcomeProb α n ∅ {0}) =o[atTop]
        (fun n : ℕ ↦ C.mixedOutcomeProb α n ∅ {1}) :=
    h1.isBigO.trans_isLittleO (hA_littleO.trans_isBigO h2.symm.isBigO)
  have hdiff_bigO :
      (fun n : ℕ ↦ (1 - C.condorcetWinnerProb n) - C.mixedOutcomeProb α n ∅ {1}) =O[atTop]
        (fun n : ℕ ↦ C.mixedOutcomeProb α n ∅ {0}) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    have hsub : (1 - C.condorcetWinnerProb n) - C.mixedOutcomeProb α n ∅ {1} =
        C.mixedOutcomeProb α n ∅ {0} - C.mixedOutcomeProb α n ∅ {0, 1} := by
      linarith [mallowsFirstCulture_three_one_sub_condorcetWinnerProb ρ n]
    have hle : C.mixedOutcomeProb α n ∅ {0, 1} ≤ C.mixedOutcomeProb α n ∅ {0} :=
      C.mixedOutcomeProb_anti_right α n ∅ (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})
    have hnn12 : 0 ≤ C.mixedOutcomeProb α n ∅ {0, 1} := C.mixedOutcomeProb_nonneg α n ∅ {0, 1}
    have hnn1 : 0 ≤ C.mixedOutcomeProb α n ∅ {0} := C.mixedOutcomeProb_nonneg α n ∅ {0}
    rw [hsub, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg hnn1]
    linarith
  exact (hdiff_bigO.trans_isLittleO hP_littleO).isEquivalent

/-- Theorem 9 (`\label{th_mallows-3-first}`, `arxiv.tex` lines 1433–1445): asymptotic behavior of
$1 - \mathbb{P}_{\mathcal{M}_{3\text{ first}}}(3\text{ is CW})$ for $\rho > 0$. -/
theorem mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent {ρ : ℝ} (hρ : 0 < ρ) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ 1 - (mallowsFirstCulture 3 ρ).condorcetWinnerProb n)
      (fun n : ℕ ↦
        Real.sqrt (2 / (Real.pi * (n : ℝ))) *
          (Real.exp (-ρ * (Nat.ceil ((n : ℝ) / 2) : ℝ)) / (1 - Real.exp (-ρ))) *
          (2 / (1 + Real.exp (-ρ))) ^ n) := by
  refine (mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent_candTwo hρ).trans ?_
  refine (mallowsFirstThree_mixedOutcomeProb_candTwo_isEquivalent hρ).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [mallowsFirstCulture_three_eval_candTwo_at_saddle, mallowsFirstThreeSaddleTwo_def]
  have hexp_pow : ∀ k : ℕ, Real.exp (-ρ) ^ k = Real.exp (-ρ * (k : ℝ)) := fun k ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum : (Nat.floor ((n : ℝ) / 2) : ℝ) + (Nat.ceil ((n : ℝ) / 2) : ℝ) = (n : ℝ) := by
    exact_mod_cast natFloor_half_add_natCeil_half n
  have hdiv : Real.exp (-ρ) ^ n / Real.exp (-ρ) ^ Nat.floor ((n : ℝ) / 2) =
      Real.exp (-ρ * (Nat.ceil ((n : ℝ) / 2) : ℝ)) := by
    rw [hexp_pow, hexp_pow, ← Real.exp_sub]
    congr 1
    nlinarith [hsum]
  rw [show (2 * Real.exp (-ρ) / (1 + Real.exp (-ρ))) ^ n =
      (2 / (1 + Real.exp (-ρ))) ^ n * Real.exp (-ρ) ^ n by
    rw [← mul_pow]; congr 1; ring]
  rw [mul_div_assoc, hdiv]
  ring

/-- Under $\mathcal{M}_{3\text{ first}}$ with $\rho > 0$, the probability that candidate $3$ is the
Condorcet winner converges to $1$ (`arxiv.tex`, line 1456). -/
theorem mallowsFirstCulture_three_tendsto_one {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (mallowsFirstCulture 3 ρ).condorcetWinnerProb atTop (𝓝 1) := by
  have heq := mallowsFirstCulture_three_one_sub_condorcetWinnerProb_isEquivalent hρ
  set b : ℝ := mallowsFirstThreeBaseTwo ρ
  obtain ⟨_, hb_lt, hb_lt1⟩ := mallowsFirstThreeBaseOne_lt_baseTwo hρ
  have hb_pos : 0 < b := (mallowsFirstThreeBaseOne_lt_baseTwo hρ).1.trans hb_lt
  have h1e_pos : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set K : ℝ := Real.sqrt (2 / Real.pi) / (1 - Real.exp (-ρ))
  have hrhs_zero : Tendsto (fun n : ℕ ↦
      Real.sqrt (2 / (Real.pi * (n : ℝ))) *
        (Real.exp (-ρ * (Nat.ceil ((n : ℝ) / 2) : ℝ)) / (1 - Real.exp (-ρ))) *
        (2 / (1 + Real.exp (-ρ))) ^ n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le hb_lt1).const_mul K))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity)]
    have hsqrt_le : Real.sqrt (2 / (Real.pi * (n : ℝ))) ≤ Real.sqrt (2 / Real.pi) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (mul_pos Real.pi_pos hn_pos) Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hceil_ge : (n : ℝ) / 2 ≤ (Nat.ceil ((n : ℝ) / 2) : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-ρ * (Nat.ceil ((n : ℝ) / 2) : ℝ)) ≤ Real.exp (-ρ / 2) ^ n := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hbn : b ^ n = Real.exp (-ρ / 2) ^ n * (2 / (1 + Real.exp (-ρ))) ^ n := by
      dsimp only [b]
      rw [mallowsFirstThreeBaseTwo_eq_exp, ← mul_pow]
      congr 1; ring
    calc Real.sqrt (2 / (Real.pi * (n : ℝ))) *
            (Real.exp (-ρ * (Nat.ceil ((n : ℝ) / 2) : ℝ)) / (1 - Real.exp (-ρ))) *
            (2 / (1 + Real.exp (-ρ))) ^ n
        ≤ Real.sqrt (2 / Real.pi) *
            (Real.exp (-ρ / 2) ^ n / (1 - Real.exp (-ρ))) *
            (2 / (1 + Real.exp (-ρ))) ^ n := by gcongr
      _ = K * b ^ n := by dsimp only [K]; rw [hbn]; ring
  have hsub_zero : Tendsto (fun n : ℕ ↦ 1 - (mallowsFirstCulture 3 ρ).condorcetWinnerProb n)
      atTop (𝓝 0) := heq.isBigO.trans_tendsto hrhs_zero
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsub_zero
  simpa using h1

end Papers.arxiv_2505_06028

end
