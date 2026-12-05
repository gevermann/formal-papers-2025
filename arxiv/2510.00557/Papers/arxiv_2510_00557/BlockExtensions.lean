module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvyn K. Bladen, D. Richard Cutler, Alan
   Wisler, "Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance
   Measures", arXiv:2510.00557 (v1), https://arxiv.org/abs/2510.00557. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2510_00557.LocoImportance
public import Papers.arxiv_2510_00557.PermuteAndPredict

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collinearity Monotonicity Contrast and Multi-Block Equicorrelated Regression Extensions

Formalization under standard Lean axioms of the comparative collinearity monotonicity and
high-collinearity ($\Delta \to 1^-$) asymptotics contrasting Permute-and-Predict (PaP) and
Leave-One-Covariate-Out (LOCO) variable importance, together with the $K$-block independent
equicorrelated latent regression extension (including the Strobl et al. independent-block
specialization $\Delta_b = 0$) from `arXiv:2510.00557v1`.

## Main declarations

- **Collinearity scaling factors, opposite monotonicities & $\Delta \to 1^-$ asymptotics**:
  `Papers.arxiv_2510_00557.papCollinearityFactor`,
  `Papers.arxiv_2510_00557.locoCollinearityFactor`,
  `Papers.arxiv_2510_00557.strictMonoOn_papCollinearityFactor`,
  `Papers.arxiv_2510_00557.strictMonoOn_popPapImportance_delta`,
  `Papers.arxiv_2510_00557.strictAntiOn_locoCollinearityFactor_Icc`,
  `Papers.arxiv_2510_00557.strictAntiOn_locoCollinearityFactor`,
  `Papers.arxiv_2510_00557.strictAntiOn_popLocoImportance_delta`,
  `Papers.arxiv_2510_00557.tendsto_locoCollinearityFactor_nhdsWithin_one`,
  `Papers.arxiv_2510_00557.tendsto_loco_div_pap_nhdsWithin_one`,
  `Papers.arxiv_2510_00557.tendsto_popLoco_div_popPap_nhdsWithin_one`.
- **$K$-block transformation matrix & Sherman--Morrison inverse diagonal**:
  `Papers.arxiv_2510_00557.blockCollinearityMatrix`,
  `Papers.arxiv_2510_00557.blockCollinearityMatrix_mul_transpose`,
  `Papers.arxiv_2510_00557.isUnit_blockCollinearityMatrix_of_mem_Ico`,
  `Papers.arxiv_2510_00557.inv_blockCollinearityMatrix_mul_transpose`,
  `Papers.arxiv_2510_00557.inv_blockCollinearityMatrix_mul_transpose_diag`.
- **$K$-block latent regression model, covariance structure & Strobl independent blocks**:
  `Papers.arxiv_2510_00557.blockLatentPredictors`,
  `Papers.arxiv_2510_00557.blockLatentResponse`,
  `Papers.arxiv_2510_00557.blockLatentPredictors_block_eq`,
  `Papers.arxiv_2510_00557.IsStandardLatentVector.block`,
  `Papers.arxiv_2510_00557.IsStandardLatentVector.indepFun_blocks`,
  `Papers.arxiv_2510_00557.covMatrix_blockLatentPredictors`,
  `Papers.arxiv_2510_00557.variance_blockLatentPredictors`,
  `Papers.arxiv_2510_00557.covariance_blockLatentPredictors_of_block_ne`,
  `Papers.arxiv_2510_00557.covariance_blockLatentPredictors_of_delta_eq_zero`.
- **Block PaP, intra-block absorption, multi-block population-OLS optimality & block LOCO**:
  `Papers.arxiv_2510_00557.popPapImportance_blockLatentPredictors_eq_abs`,
  `Papers.arxiv_2510_00557.popPapImportance_blockLatentPredictors_of_nonneg`,
  `Papers.arxiv_2510_00557.popPapImportance_blockLatentPredictors_of_delta_eq_zero`,
  `Papers.arxiv_2510_00557.blockAbsorptionDelta`,
  `Papers.arxiv_2510_00557.blockRetrainedCoeffs`,
  `Papers.arxiv_2510_00557.blockRetrainedCoeffs_other_block_ne`,
  `Papers.arxiv_2510_00557.isMinOn_popMseLoss_blockDropFeature_iff`,
  `Papers.arxiv_2510_00557.isMinOn_popMseLoss_blockPermutedFeature_iff`,
  `Papers.arxiv_2510_00557.popLocoImportance_blockLatentPredictors_eq_exact`,
  `Papers.arxiv_2510_00557.popLocoImportance_blockLatentPredictors_eq_simplified`,
  `Papers.arxiv_2510_00557.popLocoImportance_blockLatentPredictors_of_nonneg`,
  `Papers.arxiv_2510_00557.popLocoImportance_block_of_isMinOn_dropFeature`,
  `Papers.arxiv_2510_00557.popLocoImportance_block_of_isMinOn_permutedFeature`,
  `Papers.arxiv_2510_00557.popLocoImportance_blockLatentPredictors_of_delta_eq_zero`.
- **Two-block Strobl Gaussian product-space witness**:
  `Papers.arxiv_2510_00557.stroblSampleSpace`, `Papers.arxiv_2510_00557.stroblMeasure`,
  `Papers.arxiv_2510_00557.two_block_strobl_gaussian_witness`.

## Source correspondence

From `main.tex` (`arXiv:2510.00557v1`):

- `\label{eq:pap}`, `\label{ss3:lin_imp}`
  (Section 3.1) and Section 4 (`Discussion and Conclusion`): `papCollinearityFactor`,
  `locoCollinearityFactor`, `strictMonoOn_papCollinearityFactor`,
  `strictMonoOn_popPapImportance_delta`, `strictAntiOn_locoCollinearityFactor_Icc`,
  `strictAntiOn_locoCollinearityFactor`, `strictAntiOn_popLocoImportance_delta`,
  `tendsto_locoCollinearityFactor_nhdsWithin_one`, `tendsto_loco_div_pap_nhdsWithin_one`,
  `tendsto_popLoco_div_popPap_nhdsWithin_one`.
- Section 4.2 (`Extensions and Applications`, $K$ independent blocks of correlated variables with
  effective block dimensionality $p_b = |\kappa_b|$ and Strobl et al. independent block
  $\Delta_b = 0$): `blockCollinearityMatrix`, `blockCollinearityMatrix_mul_transpose`,
  `isUnit_blockCollinearityMatrix_of_mem_Ico`, `inv_blockCollinearityMatrix_mul_transpose`,
  `inv_blockCollinearityMatrix_mul_transpose_diag`, `blockLatentPredictors`, `blockLatentResponse`,
  `blockLatentPredictors_block_eq`, `IsStandardLatentVector.block`,
  `IsStandardLatentVector.indepFun_blocks`, `covMatrix_blockLatentPredictors`,
  `variance_blockLatentPredictors`, `covariance_blockLatentPredictors_of_block_ne`,
  `covariance_blockLatentPredictors_of_delta_eq_zero`,
  `popPapImportance_blockLatentPredictors_eq_abs`, `blockAbsorptionDelta`, `blockRetrainedCoeffs`,
  `isMinOn_popMseLoss_blockDropFeature_iff`, `isMinOn_popMseLoss_blockPermutedFeature_iff`,
  `popLocoImportance_blockLatentPredictors_eq_exact`,
  `popLocoImportance_blockLatentPredictors_eq_simplified`,
  `popLocoImportance_block_of_isMinOn_dropFeature`,
  `popLocoImportance_block_of_isMinOn_permutedFeature`,
  `popLocoImportance_blockLatentPredictors_of_delta_eq_zero`, `two_block_strobl_gaussian_witness`.

## Formalization Notes

None in the extensions formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2510_00557

/-! ### 1. Collinearity Monotonicity and High-Collinearity Asymptotics ($\Delta \to 1^-$) -/

section CollinearityMonotonicityAndAsymptotics

/-- Dimension-and-collinearity scaling factor $\sqrt{2(1 + (p - 1)\Delta^2)}$ governing
Permute-and-Predict variable importance under the equicorrelated latent model. -/
noncomputable def papCollinearityFactor (p : ℕ) (Δ : ℝ) : ℝ :=
  √(2 * (1 + ((p : ℝ) - 1) * Δ ^ 2))

lemma papCollinearityFactor_def (p : ℕ) (Δ : ℝ) :
    papCollinearityFactor p Δ = √(2 * (1 + ((p : ℝ) - 1) * Δ ^ 2)) := rfl

@[simp, grind =]
lemma papCollinearityFactor_apply (p : ℕ) (Δ : ℝ) :
    papCollinearityFactor p Δ = √(2 * (1 + ((p : ℝ) - 1) * Δ ^ 2)) := rfl

/-- Dimension-and-collinearity scaling factor $(1 - \Delta)\sqrt{1 + c(\Delta, p)}$ governing
simplified Leave-One-Covariate-Out variable importance under the equicorrelated latent model. -/
noncomputable def locoCollinearityFactor (p : ℕ) (Δ : ℝ) : ℝ :=
  (1 - Δ) * √(1 + absorptionCoeff p Δ)

lemma locoCollinearityFactor_def (p : ℕ) (Δ : ℝ) :
    locoCollinearityFactor p Δ = (1 - Δ) * √(1 + absorptionCoeff p Δ) := rfl

@[simp, grind =]
lemma locoCollinearityFactor_apply (p : ℕ) (Δ : ℝ) :
    locoCollinearityFactor p Δ = (1 - Δ) * √(1 + absorptionCoeff p Δ) := rfl

/-- At zero collinearity ($\Delta = 0$), `papCollinearityFactor p 0 = √2`. -/
theorem papCollinearityFactor_zero (p : ℕ) : papCollinearityFactor p 0 = √2 := by
  rw [papCollinearityFactor_def]; norm_num

/-- At unit collinearity ($\Delta = 1$), `papCollinearityFactor p 1 = √(2 * p)`. -/
theorem papCollinearityFactor_one (p : ℕ) : papCollinearityFactor p 1 = √(2 * (p : ℝ)) := by
  rw [papCollinearityFactor_def]; congr 1; ring

/-- `papCollinearityFactor p Δ` is unconditionally nonnegative. -/
lemma papCollinearityFactor_nonneg (p : ℕ) (Δ : ℝ) : 0 ≤ papCollinearityFactor p Δ :=
  Real.sqrt_nonneg _

/-- For $p \ge 1$, `papCollinearityFactor p Δ` is bounded below by $\sqrt{2}$. -/
theorem sqrt_two_le_papCollinearityFactor {p : ℕ} (hp : 1 ≤ p) (Δ : ℝ) :
    √2 ≤ papCollinearityFactor p Δ := by
  rw [papCollinearityFactor_def]
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hp)
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Δ])

/-- Strict positivity of `papCollinearityFactor p Δ` whenever $p \ge 1$. -/
theorem papCollinearityFactor_pos {p : ℕ} (hp : 1 ≤ p) (Δ : ℝ) : 0 < papCollinearityFactor p Δ :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) (sqrt_two_le_papCollinearityFactor hp Δ)

/-- Continuity of `papCollinearityFactor p` on $\mathbb{R}$. -/
theorem continuous_papCollinearityFactor (p : ℕ) : Continuous (papCollinearityFactor p) := by
  rw [funext (papCollinearityFactor_def p)]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))

/-- For $p \ge 2$, the PaP collinearity factor $\Delta \mapsto \sqrt{2(1 + (p - 1)\Delta^2)}$ is
strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_papCollinearityFactor {p : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (papCollinearityFactor p) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy; rw [Set.mem_Ici] at hx hy
  rw [papCollinearityFactor_def, papCollinearityFactor_def]
  have hp1 : 0 < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p from Nat.ofNat_le_cast.mpr hp]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Population PaP importance is strictly increasing in $\Delta$ on $[0, \infty)$ whenever
$|\kappa| \ge 2$ and $\beta_i \ne 0$. -/
theorem strictMonoOn_popPapImportance_delta {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z Z' : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]
    {ε : Ω → ℝ} {β : κ → ℝ} {i : κ} (hp : 2 ≤ Fintype.card κ) (hβi : β i ≠ 0)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    StrictMonoOn
      (fun Δ ↦ popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ β) (latentPredictors Z Δ) i
        (fun ω ↦ latentPredictors Z' Δ ω i) (latentResponse Z Δ β ε) μ)
      (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy; dsimp only
  rw [popPapImportance_twoLatentVectors_eq_abs x i rfl hεL2 hεMean hZZ' hZε hZ'ε,
    popPapImportance_twoLatentVectors_eq_abs y i rfl hεL2 hεMean hZZ' hZε hZ'ε,
    ← papCollinearityFactor_def, ← papCollinearityFactor_def]
  exact mul_lt_mul_of_pos_left (strictMonoOn_papCollinearityFactor hp hx hy hxy) (abs_pos.mpr hβi)

/-- At zero collinearity ($\Delta = 0$), `locoCollinearityFactor p 0 = 1`. -/
theorem locoCollinearityFactor_zero (p : ℕ) : locoCollinearityFactor p 0 = 1 := by
  rw [locoCollinearityFactor_def, absorptionCoeff_zero]; norm_num

/-- At unit collinearity ($\Delta = 1$), `locoCollinearityFactor p 1 = 0`. -/
theorem locoCollinearityFactor_one (p : ℕ) : locoCollinearityFactor p 1 = 0 := by
  rw [locoCollinearityFactor_def, sub_self, zero_mul]

/-- `locoCollinearityFactor p Δ` is nonnegative for all $\Delta \le 1$. -/
lemma locoCollinearityFactor_nonneg_of_le_one (p : ℕ) {Δ : ℝ} (hΔ : Δ ≤ 1) :
    0 ≤ locoCollinearityFactor p Δ := mul_nonneg (sub_nonneg.mpr hΔ) (Real.sqrt_nonneg _)

/-- Strict positivity of `locoCollinearityFactor p Δ` for $p \ge 2$ and $\Delta \in [0, 1)$. -/
theorem locoCollinearityFactor_pos {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    0 < locoCollinearityFactor p Δ :=
  mul_pos (sub_pos.mpr hΔ.2) (Real.sqrt_pos.mpr (by linarith [absorptionCoeff_nonneg hp hΔ.1]))

/-- Exact rational formula for `locoCollinearityFactor p Δ ^ 2` for $p \ge 2$ and $\Delta \ge 0$:
$\mathrm{locoCollinearityFactor}(p, \Delta)^2 =
  \frac{((1 - \Delta)(1 + (p - 1)\Delta))^2}{\mathrm{absorptionDenom}(p, \Delta)}$. -/
theorem sq_locoCollinearityFactor {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : 0 ≤ Δ) :
    locoCollinearityFactor p Δ ^ 2 =
      ((1 - Δ) * (1 + ((p : ℝ) - 1) * Δ)) ^ 2 / absorptionDenom p Δ := by
  have hd : 0 < absorptionDenom p Δ := absorptionDenom_pos hp hΔ
  have h1c : 1 + absorptionCoeff p Δ = (1 + ((p : ℝ) - 1) * Δ) ^ 2 / absorptionDenom p Δ := by
    rw [one_add_absorptionCoeff hd.ne', ← absorptionDenom_eq_add_sq]
  rw [locoCollinearityFactor_def, mul_pow,
    Real.sq_sqrt (h1c ▸ div_nonneg (sq_nonneg _) hd.le), h1c]; ring

/-- Exact positive-term polynomial factorization of the cross-multiplied difference governing
strict antotonicity of `locoCollinearityFactor p` on $[0, 1]$. -/
private lemma loco_sq_cross_sub_factorization (s x y : ℝ) :
    ((1 - x) * (1 + (s + 1) * x)) ^ 2 * ((1 + s * y) ^ 2 + (s + 1) * y ^ 2) -
        ((1 - y) * (1 + (s + 1) * y)) ^ 2 * ((1 + s * x) ^ 2 + (s + 1) * x ^ 2) =
      (s + 1) * (y - x) *
        ((x + y) * ((1 - x ^ 2) + (1 - y ^ 2) + (1 - x ^ 2 * y ^ 2)) +
          s * ((2 - x - y) * (x ^ 2 + y ^ 2) +
            2 * x * y * ((1 - x ^ 2) + (1 - y ^ 2) + (2 - x * y * (x + y)))) +
          s ^ 2 * (2 * x * y * (x * ((1 - x) + (1 - x * y)) + y * ((1 - y) + (1 - x * y)))) +
          s ^ 3 * (x ^ 2 * y ^ 2 * ((1 - x) + (1 - y)))) := by
  ring

/-- Purely algebraic proof that for $p \ge 2$, the LOCO collinearity factor
$\Delta \mapsto (1 - \Delta)\sqrt{1 + c(\Delta, p)}$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_locoCollinearityFactor_Icc {p : ℕ} (hp : 2 ≤ p) :
    StrictAntiOn (locoCollinearityFactor p) (Set.Icc (0 : ℝ) 1) := by
  intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hx_lt1 : x < 1 := lt_of_lt_of_le hxy hy1
  have hdx : 0 < absorptionDenom p x := absorptionDenom_pos hp hx0
  have hdy : 0 < absorptionDenom p y := absorptionDenom_pos hp hy0
  set s : ℝ := (p : ℝ) - 2
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hp)
  have hp1_eq : (p : ℝ) - 1 = s + 1 := by dsimp [s]; ring
  set C₀ : ℝ := (x + y) * ((1 - x ^ 2) + (1 - y ^ 2) + (1 - x ^ 2 * y ^ 2))
  set C₁ : ℝ := (2 - x - y) * (x ^ 2 + y ^ 2) +
    2 * x * y * ((1 - x ^ 2) + (1 - y ^ 2) + (2 - x * y * (x + y)))
  set C₂ : ℝ := 2 * x * y * (x * ((1 - x) + (1 - x * y)) + y * ((1 - y) + (1 - x * y)))
  set C₃ : ℝ := x ^ 2 * y ^ 2 * ((1 - x) + (1 - y))
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  have hy2_le1 : y ^ 2 ≤ 1 := by nlinarith
  have hxy_le1 : x * y ≤ 1 := by nlinarith
  have hx2y2_le1 : x ^ 2 * y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hC0 : 0 < C₀ := mul_pos (by linarith) (by linarith)
  have hC1 : 0 ≤ C₁ := by
    have ht1 : 0 ≤ (2 - x - y) * (x ^ 2 + y ^ 2) :=
      mul_nonneg (by linarith) (add_nonneg (sq_nonneg x) (sq_nonneg y))
    have ht2 : 0 ≤ 2 * x * y * ((1 - x ^ 2) + (1 - y ^ 2) + (2 - x * y * (x + y))) :=
      mul_nonneg (by positivity) (by nlinarith)
    dsimp [C₁]; linarith
  have hC2 : 0 ≤ C₂ :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hx0 (by linarith)) (mul_nonneg hy0 (by linarith)))
  have hC3 : 0 ≤ C₃ := mul_nonneg (by positivity) (by linarith)
  have hsum_pos : 0 < C₀ + s * C₁ + s ^ 2 * C₂ + s ^ 3 * C₃ := by
    have h1 := mul_nonneg hs hC1
    have h2 := mul_nonneg (sq_nonneg s) hC2
    have h3 := mul_nonneg (pow_nonneg hs 3) hC3
    linarith
  have hcross_pos :
      ((1 - y) * (1 + ((p : ℝ) - 1) * y)) ^ 2 * absorptionDenom p x <
        ((1 - x) * (1 + ((p : ℝ) - 1) * x)) ^ 2 * absorptionDenom p y := by
    rw [absorptionDenom_eq_add_sq p x, absorptionDenom_eq_add_sq p y]
    change ((1 - y) * (1 + ((p : ℝ) - 1) * y)) ^ 2 * ((1 + s * x) ^ 2 + ((p : ℝ) - 1) * x ^ 2) <
      ((1 - x) * (1 + ((p : ℝ) - 1) * x)) ^ 2 * ((1 + s * y) ^ 2 + ((p : ℝ) - 1) * y ^ 2)
    rw [hp1_eq]
    have hdiff :
        ((1 - x) * (1 + (s + 1) * x)) ^ 2 * ((1 + s * y) ^ 2 + (s + 1) * y ^ 2) -
          ((1 - y) * (1 + (s + 1) * y)) ^ 2 * ((1 + s * x) ^ 2 + (s + 1) * x ^ 2) =
        (s + 1) * (y - x) * (C₀ + s * C₁ + s ^ 2 * C₂ + s ^ 3 * C₃) :=
      loco_sq_cross_sub_factorization s x y
    have hprod_pos : 0 < (s + 1) * (y - x) * (C₀ + s * C₁ + s ^ 2 * C₂ + s ^ 3 * C₃) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hxy)) hsum_pos
    linarith
  have hsq_lt : locoCollinearityFactor p y ^ 2 < locoCollinearityFactor p x ^ 2 := by
    rw [sq_locoCollinearityFactor hp hy0, sq_locoCollinearityFactor hp hx0,
      div_lt_div_iff₀ hdy hdx]
    exact hcross_pos
  have hfy_nonneg := locoCollinearityFactor_nonneg_of_le_one p hy1
  have hfx_nonneg := locoCollinearityFactor_nonneg_of_le_one p hx1
  by_contra! hle
  nlinarith

/-- Strict antotonicity of `locoCollinearityFactor p` on the standing collinearity domain
$[0, 1)$ for $p \ge 2$. -/
theorem strictAntiOn_locoCollinearityFactor {p : ℕ} (hp : 2 ≤ p) :
    StrictAntiOn (locoCollinearityFactor p) (Set.Ico (0 : ℝ) 1) :=
  (strictAntiOn_locoCollinearityFactor_Icc hp).mono Set.Ico_subset_Icc_self

/-- Simplified population LOCO importance is strictly decreasing in $\Delta$ on $[0, 1)$ whenever
$|\kappa| \ge 2$ and $\beta_i \ne 0$. -/
theorem strictAntiOn_popLocoImportance_delta {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {ε : Ω → ℝ} {β : κ → ℝ} {i : κ}
    (hp : 2 ≤ Fintype.card κ) (hβi : β i ≠ 0)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    StrictAntiOn
      (fun Δ ↦ popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ β)
        (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ))
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ)
      (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [popLocoImportance_eq_simplified_one_add i hx rfl rfl hεL2 hεMean hIndep,
    popLocoImportance_eq_simplified_one_add i hy rfl rfl hεL2 hεMean hIndep,
    mul_assoc, mul_assoc, ← locoCollinearityFactor_def, ← locoCollinearityFactor_def]
  exact mul_lt_mul_of_pos_left (strictAntiOn_locoCollinearityFactor hp hx hy hxy) (abs_pos.mpr hβi)

/-- High-collinearity vanishing of the LOCO scaling factor: for $p > 1$,
$\lim_{\Delta \to 1^-} \mathrm{locoCollinearityFactor}(p, \Delta) = 0$. -/
theorem tendsto_locoCollinearityFactor_nhdsWithin_one {p : ℕ} (hp : 1 < p) :
    Tendsto (locoCollinearityFactor p) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun Δ : ℝ ↦ 1 - Δ) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun Δ : ℝ ↦ (1 : ℝ) - Δ) (𝓝 1) (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun Δ : ℝ ↦ √(1 + absorptionCoeff p Δ)) (𝓝[<] 1)
      (𝓝 (√(1 + 1 / ((p : ℝ) - 1)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_absorptionCoeff_nhdsWithin_one hp))
  have hmul := h1.mul h2
  rw [zero_mul] at hmul
  exact hmul.congr fun Δ ↦ (locoCollinearityFactor_def p Δ).symm

/-- High-collinearity convergence of `papCollinearityFactor p` to $\sqrt{2p}$ as
$\Delta \to 1^-$. -/
theorem tendsto_papCollinearityFactor_nhdsWithin_one (p : ℕ) :
    Tendsto (papCollinearityFactor p) (𝓝[<] 1) (𝓝 (√(2 * (p : ℝ)))) := by
  rw [← papCollinearityFactor_one p]
  exact (continuous_papCollinearityFactor p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic collinearity contrast: for $p \ge 2$, the ratio of the LOCO collinearity factor to
the PaP collinearity factor converges to $0$ as $\Delta \to 1^-$. -/
theorem tendsto_loco_div_pap_nhdsWithin_one {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun Δ ↦ locoCollinearityFactor p Δ / papCollinearityFactor p Δ) (𝓝[<] 1) (𝓝 0) := by
  have hp_pos : √(2 * (p : ℝ)) ≠ 0 := by
    rw [← papCollinearityFactor_one p]
    exact (papCollinearityFactor_pos (by omega) 1).ne'
  have h := (tendsto_locoCollinearityFactor_nhdsWithin_one (by omega : 1 < p)).div
    (tendsto_papCollinearityFactor_nhdsWithin_one p) hp_pos
  rwa [zero_div] at h

/-- Population LOCO-to-PaP ratio vanishes in the high-collinearity limit $\Delta \to 1^-$ for
$|\kappa| \ge 2$. -/
theorem tendsto_popLoco_div_popPap_nhdsWithin_one {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z Z' : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]
    {ε : Ω → ℝ} (hp : 2 ≤ Fintype.card κ) (β : κ → ℝ) (i : κ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    Tendsto
      (fun Δ ↦
        popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ β)
          (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ))
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ /
        popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ β) (latentPredictors Z Δ) i
          (fun ω ↦ latentPredictors Z' Δ ω i) (latentResponse Z Δ β ε) μ)
      (𝓝[<] 1) (𝓝 0) := by
  by_cases hβi : β i = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with Δ hΔ
    rw [popLocoImportance_eq_simplified_one_add i hΔ rfl rfl hεL2 hεMean hZε, hβi, abs_zero,
      zero_mul, zero_mul, zero_div]
  · refine (tendsto_loco_div_pap_nhdsWithin_one hp).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with Δ hΔ
    rw [popLocoImportance_eq_simplified_one_add i hΔ rfl rfl hεL2 hεMean hZε,
      popPapImportance_twoLatentVectors_eq_abs Δ i rfl hεL2 hεMean hZZ' hZε hZ'ε,
      mul_assoc, ← locoCollinearityFactor_def, ← papCollinearityFactor_def,
      mul_div_mul_left _ _ (abs_pos.mpr hβi).ne']

end CollinearityMonotonicityAndAsymptotics

/-! ### 2. $K$-Block Transformation Matrix and Sherman--Morrison Inverse Diagonal -/

section BlockCollinearityMatrix

section BlockMatrixBasic

variable {B : Type*} [DecidableEq B]

/-- Block-diagonal equicorrelated transformation matrix
$\mathbf{A}_{\mathrm{block}} = \mathrm{diag}(\mathbf{A}_1, \dots, \mathbf{A}_K)$ over $K = |B|$
blocks with per-block index types $\kappa : B \to \mathrm{Type}^*$ and per-block collinearity
parameters $\Delta : B \to \mathbb{R}$. -/
def blockCollinearityMatrix (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ) :
    Matrix (Σ b, κ b) (Σ b, κ b) ℝ :=
  Matrix.blockDiagonal' fun b ↦ collinearityMatrix (κ b) (Δ b)

lemma blockCollinearityMatrix_def (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ) :
    blockCollinearityMatrix κ Δ =
      Matrix.blockDiagonal' fun b ↦ collinearityMatrix (κ b) (Δ b) := rfl

@[simp, grind =]
lemma blockCollinearityMatrix_apply_same (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ)
    (b : B) (i j : κ b) :
    blockCollinearityMatrix κ Δ ⟨b, i⟩ ⟨b, j⟩ = collinearityMatrix (κ b) (Δ b) i j := by
  rw [blockCollinearityMatrix_def, Matrix.blockDiagonal'_apply_eq]

/-- Entries of `blockCollinearityMatrix κ Δ` across distinct blocks $b_1 \ne b_2$ vanish. -/
lemma blockCollinearityMatrix_apply_of_ne (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ)
    {b₁ b₂ : B} (hb : b₁ ≠ b₂) (i : κ b₁) (j : κ b₂) :
    blockCollinearityMatrix κ Δ ⟨b₁, i⟩ ⟨b₂, j⟩ = 0 := by
  rw [blockCollinearityMatrix_def, Matrix.blockDiagonal'_apply_ne _ i j hb]

/-- Diagonal entries of `blockCollinearityMatrix κ Δ` equal $1$. -/
lemma blockCollinearityMatrix_apply_diag (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ)
    (u : Σ b, κ b) : blockCollinearityMatrix κ Δ u u = 1 := by
  rcases u with ⟨b, i⟩; simp

@[simp, grind =]
lemma blockCollinearityMatrix_transpose (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ) :
    (blockCollinearityMatrix κ Δ)ᵀ = blockCollinearityMatrix κ Δ := by
  rw [blockCollinearityMatrix_def, Matrix.blockDiagonal'_transpose]
  simp_rw [collinearityMatrix_transpose]

/-- Symmetry of `blockCollinearityMatrix κ Δ`. -/
lemma blockCollinearityMatrix_isSymm (κ : B → Type*) [∀ b, DecidableEq (κ b)] (Δ : B → ℝ) :
    (blockCollinearityMatrix κ Δ).IsSymm :=
  blockCollinearityMatrix_transpose κ Δ

end BlockMatrixBasic

section BlockMatrixFintype

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Block-diagonal Gram identity
$\mathbf{A}_{\mathrm{block}} \mathbf{A}_{\mathrm{block}}^{\mathsf{T}} =
  \mathrm{diag}(\mathbf{A}_b \mathbf{A}_b^{\mathsf{T}})_{b \in B}$. -/
theorem blockCollinearityMatrix_mul_transpose (κ : B → Type*) [∀ b, Fintype (κ b)]
    [∀ b, DecidableEq (κ b)] (Δ : B → ℝ) :
    blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ =
      Matrix.blockDiagonal' fun b ↦
        collinearityMatrix (κ b) (Δ b) * (collinearityMatrix (κ b) (Δ b))ᵀ := by
  rw [blockCollinearityMatrix_def, Matrix.blockDiagonal'_transpose, Matrix.blockDiagonal'_mul]

variable {κ : B → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]

/-- When $\Delta_b \in [0, 1)$ for every block $b \in B$, `blockCollinearityMatrix κ Δ` is
invertible. -/
theorem isUnit_blockCollinearityMatrix_of_mem_Ico {Δ : B → ℝ}
    (hΔ : ∀ b, Δ b ∈ Set.Ico (0 : ℝ) 1) : IsUnit (blockCollinearityMatrix κ Δ) :=
  (Matrix.blockDiagonal'RingHom κ ℝ).isUnit_map
    (Pi.isUnit_iff.mpr fun b ↦ isUnit_collinearityMatrix_of_mem_Ico (hΔ b))

/-- Block-diagonal inversion of
$\mathbf{A}_{\mathrm{block}} \mathbf{A}_{\mathrm{block}}^{\mathsf{T}}$ whenever
$\Delta_b \in [0, 1)$ for every block $b \in B$. -/
theorem inv_blockCollinearityMatrix_mul_transpose {Δ : B → ℝ}
    (hΔ : ∀ b, Δ b ∈ Set.Ico (0 : ℝ) 1) :
    (blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ)⁻¹ =
      Matrix.blockDiagonal' fun b ↦
        (collinearityMatrix (κ b) (Δ b) * (collinearityMatrix (κ b) (Δ b))ᵀ)⁻¹ := by
  rw [blockCollinearityMatrix_mul_transpose]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  have hmul : (fun b : B ↦
      (collinearityMatrix (κ b) (Δ b) * (collinearityMatrix (κ b) (Δ b))ᵀ) *
        (collinearityMatrix (κ b) (Δ b) * (collinearityMatrix (κ b) (Δ b))ᵀ)⁻¹) = 1 := by
    funext b
    exact Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_collinearityMatrix_mul_transpose (hΔ b)).isUnit)
  rw [hmul, Matrix.blockDiagonal'_one]

/-- Closed-form diagonal entries of
$(\mathbf{A}_{\mathrm{block}} \mathbf{A}_{\mathrm{block}}^{\mathsf{T}})^{-1}$ at feature
$\langle b, i \rangle$, governed solely by the effective block dimensionality $p_b = |\kappa_b|$
and block collinearity $\Delta_b$. -/
theorem inv_blockCollinearityMatrix_mul_transpose_diag {Δ : B → ℝ}
    (hΔ : ∀ b, Δ b ∈ Set.Ico (0 : ℝ) 1) (b : B) (i : κ b) :
    (blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ)⁻¹ ⟨b, i⟩ ⟨b, i⟩ =
      ((1 + ((Fintype.card (κ b) : ℝ) - 2) * Δ b) ^ 2 +
          ((Fintype.card (κ b) : ℝ) - 1) * Δ b ^ 2) /
        ((1 - Δ b) ^ 2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * Δ b) ^ 2) := by
  rw [inv_blockCollinearityMatrix_mul_transpose hΔ, Matrix.blockDiagonal'_apply_eq,
    inv_collinearityMatrix_mul_transpose_diag (hΔ b) i]

/-- Off-block entries of
$(\mathbf{A}_{\mathrm{block}} \mathbf{A}_{\mathrm{block}}^{\mathsf{T}})^{-1}$ vanish identically
for $b_1 \ne b_2$. -/
theorem inv_blockCollinearityMatrix_mul_transpose_of_block_ne {Δ : B → ℝ}
    (hΔ : ∀ b, Δ b ∈ Set.Ico (0 : ℝ) 1) {b₁ b₂ : B} (hb : b₁ ≠ b₂) (i : κ b₁) (j : κ b₂) :
    (blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ)⁻¹ ⟨b₁, i⟩ ⟨b₂, j⟩ = 0 := by
  rw [inv_blockCollinearityMatrix_mul_transpose hΔ, Matrix.blockDiagonal'_apply_ne _ i j hb]

end BlockMatrixFintype

end BlockCollinearityMatrix

/-! ### 3. $K$-Block Latent Regression Model, Covariance Structure, and Strobl Independent Blocks -/

section BlockLatentModelAndCovariance

section BlockLatentDefs

variable {Ω B : Type*} [Fintype B] [DecidableEq B] {κ : B → Type*}
  [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]

/-- $K$-block equicorrelated predictor vector
$X(\omega) = Z(\omega) \mathbf{A}_{\mathrm{block}}$ indexed by $\Sigma b, \kappa_b$. -/
def blockLatentPredictors (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (ω : Ω) : (Σ b, κ b) → ℝ :=
  Z ω ᵥ* blockCollinearityMatrix κ Δ

lemma blockLatentPredictors_def (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) :
    blockLatentPredictors Z Δ = fun ω ↦ Z ω ᵥ* blockCollinearityMatrix κ Δ := rfl

@[simp, grind =]
lemma blockLatentPredictors_apply (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (ω : Ω) (u : Σ b, κ b) :
    blockLatentPredictors Z Δ ω u = (Z ω ᵥ* blockCollinearityMatrix κ Δ) u := rfl

/-- $K$-block linear response $Y(\omega) = X(\omega) \cdot \beta + \varepsilon(\omega)$ with
$X = \mathrm{blockLatentPredictors}\,Z\,\Delta$. -/
def blockLatentResponse (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (β : (Σ b, κ b) → ℝ)
    (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  blockLatentPredictors Z Δ ω ⬝ᵥ β + ε ω

lemma blockLatentResponse_def (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (β : (Σ b, κ b) → ℝ)
    (ε : Ω → ℝ) :
    blockLatentResponse Z Δ β ε = fun ω ↦ blockLatentPredictors Z Δ ω ⬝ᵥ β + ε ω := rfl

@[simp, grind =]
lemma blockLatentResponse_apply (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (β : (Σ b, κ b) → ℝ)
    (ε : Ω → ℝ) (ω : Ω) :
    blockLatentResponse Z Δ β ε ω = blockLatentPredictors Z Δ ω ⬝ᵥ β + ε ω := rfl

/-- Restricting `blockLatentPredictors Z Δ` to block $b \in B$ coincides with the single-block
`latentPredictors` transformation applied to the $b$-th latent subvector with parameter
$\Delta_b$. -/
theorem blockLatentPredictors_block_eq (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (ω : Ω) (b : B) :
    (fun i : κ b ↦ blockLatentPredictors Z Δ ω ⟨b, i⟩) =
      latentPredictors (fun ω' i ↦ Z ω' ⟨b, i⟩) (Δ b) ω := by
  ext i
  simp only [blockLatentPredictors_apply, latentPredictors_apply, Matrix.vecMul, dotProduct,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [blockCollinearityMatrix_apply_same]
  · intro b' hb'
    exact Finset.sum_eq_zero fun j _ ↦ by rw [blockCollinearityMatrix_apply_of_ne κ Δ hb' j i,
      mul_zero]

/-- Pointwise coordinate reduction of `blockLatentPredictors Z Δ` at $\langle b, i \rangle$ to
single-block `latentPredictors`. -/
lemma blockLatentPredictors_apply_eq (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ) (ω : Ω) (b : B)
    (i : κ b) :
    blockLatentPredictors Z Δ ω ⟨b, i⟩ =
      latentPredictors (fun ω' j ↦ Z ω' ⟨b, j⟩) (Δ b) ω i :=
  congr_fun (blockLatentPredictors_block_eq Z Δ ω b) i

/-- On an independent block ($\Delta_b = 0$), `blockLatentPredictors Z Δ` equals the raw standard
latent coordinates $Z(\omega)_{\langle b, i \rangle}$. -/
lemma blockLatentPredictors_apply_of_delta_eq_zero (Z : Ω → ((Σ b, κ b) → ℝ)) {Δ : B → ℝ}
    {b : B} (hΔ : Δ b = 0) (ω : Ω) (i : κ b) :
    blockLatentPredictors Z Δ ω ⟨b, i⟩ = Z ω ⟨b, i⟩ := by
  rw [blockLatentPredictors_apply_eq, latentPredictors_apply, hΔ, collinearityMatrix_zero,
    Matrix.vecMul_one]

end BlockLatentDefs

/-- Every block subvector $Z_b(\omega) = (Z(\omega)_{\langle b, i \rangle})_{i \in \kappa_b}$ of a
standard latent vector on $\Sigma b, \kappa_b$ satisfies `IsStandardLatentVector`. -/
theorem IsStandardLatentVector.block {Ω B : Type*} [MeasurableSpace Ω] {κ : B → Type*}
    {Z : Ω → ((Σ b, κ b) → ℝ)} {μ : Measure Ω} [IsStandardLatentVector Z μ] (b : B) :
    IsStandardLatentVector (fun ω (i : κ b) ↦ Z ω ⟨b, i⟩) μ := by
  refine
    { memLp_two := fun i ↦ IsStandardLatentVector.memLp_two (Z := Z) (μ := μ) ⟨b, i⟩
      mean_zero := fun i ↦ IsStandardLatentVector.mean_zero (Z := Z) (μ := μ) ⟨b, i⟩
      var_one := fun i ↦ IsStandardLatentVector.var_one (Z := Z) (μ := μ) ⟨b, i⟩
      indep_coords := ?_ }
  exact (IsStandardLatentVector.indep_coords (Z := Z) (μ := μ)).precomp
    (g := Sigma.mk b) sigma_mk_injective

/-- Distinct block subvectors $b_1 \ne b_2$ of a standard latent vector on $\Sigma b, \kappa_b$ are
mutually independent random vectors. -/
theorem IsStandardLatentVector.indepFun_blocks {Ω B : Type*} [MeasurableSpace Ω]
    {κ : B → Type*} [∀ b, Finite (κ b)] {Z : Ω → ((Σ b, κ b) → ℝ)} {μ : Measure Ω}
    [IsStandardLatentVector Z μ] {b₁ b₂ : B} (hb : b₁ ≠ b₂) :
    (fun ω (i : κ b₁) ↦ Z ω ⟨b₁, i⟩) ⟂ᵢ[μ] (fun ω (j : κ b₂) ↦ Z ω ⟨b₂, j⟩) := by
  classical
  have := Fintype.ofFinite (κ b₁)
  have := Fintype.ofFinite (κ b₂)
  let S : Finset (Σ b, κ b) := Finset.univ.map ⟨Sigma.mk b₁, sigma_mk_injective⟩
  let T : Finset (Σ b, κ b) := Finset.univ.map ⟨Sigma.mk b₂, sigma_mk_injective⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u huS huT
    simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and] at huS huT
    rcases huS with ⟨i, rfl⟩
    rcases huT with ⟨j, heq⟩
    exact hb (congr_arg Sigma.fst heq).symm
  have hind := (IsStandardLatentVector.indep_coords (Z := Z) (μ := μ)).indepFun_finset₀ S T hST
    fun u ↦ (IsStandardLatentVector.memLp_two (Z := Z) (μ := μ) u).aemeasurable
  let φ₁ : (S → ℝ) → (κ b₁ → ℝ) := fun f i ↦
    f ⟨⟨b₁, i⟩, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let φ₂ : (T → ℝ) → (κ b₂ → ℝ) := fun f j ↦
    f ⟨⟨b₂, j⟩, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hφ₁ : Measurable φ₁ := .of_eval fun _ ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := .of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hφ₁ hφ₂

private lemma measurable_vecMul_matrix {α β : Type*} [Fintype α] (M : Matrix α β ℝ) :
    Measurable fun z : α → ℝ ↦ z ᵥ* M :=
  Measurable.of_eval fun _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦ (measurable_pi_apply m).mul measurable_const

section BlockCovarianceProperties

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype B] [DecidableEq B] {κ : B → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
  {Z : Ω → ((Σ b, κ b) → ℝ)} [IsStandardLatentVector Z μ]

/-- Distinct transformed predictor blocks $b_1 \ne b_2$ of `blockLatentPredictors Z Δ` are
independent random vectors. -/
theorem indepFun_blockLatentPredictors_blocks (Δ : B → ℝ) {b₁ b₂ : B} (hb : b₁ ≠ b₂) :
    (fun ω (i : κ b₁) ↦ blockLatentPredictors Z Δ ω ⟨b₁, i⟩) ⟂ᵢ[μ]
      (fun ω (j : κ b₂) ↦ blockLatentPredictors Z Δ ω ⟨b₂, j⟩) := by
  have hZ := IsStandardLatentVector.indepFun_blocks (Z := Z) (μ := μ) hb
  have heq₁ : (fun ω (i : κ b₁) ↦ blockLatentPredictors Z Δ ω ⟨b₁, i⟩) =
      (fun z : κ b₁ → ℝ ↦ z ᵥ* collinearityMatrix (κ b₁) (Δ b₁)) ∘
        fun ω (i : κ b₁) ↦ Z ω ⟨b₁, i⟩ := funext fun ω ↦ funext fun i ↦
    blockLatentPredictors_apply_eq Z Δ ω b₁ i
  have heq₂ : (fun ω (j : κ b₂) ↦ blockLatentPredictors Z Δ ω ⟨b₂, j⟩) =
      (fun z : κ b₂ → ℝ ↦ z ᵥ* collinearityMatrix (κ b₂) (Δ b₂)) ∘
        fun ω (j : κ b₂) ↦ Z ω ⟨b₂, j⟩ := funext fun ω ↦ funext fun j ↦
    blockLatentPredictors_apply_eq Z Δ ω b₂ j
  rw [heq₁, heq₂]
  exact hZ.comp (measurable_vecMul_matrix _) (measurable_vecMul_matrix _)

/-- Every coordinate of `blockLatentPredictors Z Δ` belongs to `L²(μ)` under
`IsStandardLatentVector Z μ`. -/
lemma memLp_two_blockLatentPredictors (Δ : B → ℝ) (u : Σ b, κ b) :
    MemLp (fun ω ↦ blockLatentPredictors Z Δ ω u) 2 μ := by
  rcases u with ⟨b, i⟩
  let _ := IsStandardLatentVector.block (Z := Z) (μ := μ) b
  simp_rw [blockLatentPredictors_apply_eq]
  exact memLp_two_latentPredictors IsStandardLatentVector.memLp_two (Δ b) i

/-- Every coordinate of `blockLatentPredictors Z Δ` has mean zero under
`IsStandardLatentVector Z μ`. -/
lemma integral_blockLatentPredictors_eq_zero [IsFiniteMeasure μ] (Δ : B → ℝ) (u : Σ b, κ b) :
    ∫ ω, blockLatentPredictors Z Δ ω u ∂μ = 0 := by
  rcases u with ⟨b, i⟩
  let _ := IsStandardLatentVector.block (Z := Z) (μ := μ) b
  simp_rw [blockLatentPredictors_apply_eq]
  exact integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
    IsStandardLatentVector.mean_zero (Δ b) i

/-- Predictors across distinct blocks $b_1 \ne b_2$ have zero population covariance. -/
theorem covariance_blockLatentPredictors_of_block_ne (Δ : B → ℝ) {b₁ b₂ : B} (hb : b₁ ≠ b₂)
    (i : κ b₁) (j : κ b₂) :
    covariance (fun ω ↦ blockLatentPredictors Z Δ ω ⟨b₁, i⟩)
      (fun ω ↦ blockLatentPredictors Z Δ ω ⟨b₂, j⟩) μ = 0 := by
  have hind := (indepFun_blockLatentPredictors_blocks (Z := Z) (μ := μ) Δ hb).comp
    (measurable_pi_apply i) (measurable_pi_apply j)
  exact hind.covariance_eq_zero (memLp_two_blockLatentPredictors Δ ⟨b₁, i⟩)
    (memLp_two_blockLatentPredictors Δ ⟨b₂, j⟩)

variable [IsProbabilityMeasure μ]

/-- Block-diagonal population covariance matrix of `blockLatentPredictors Z Δ`:
$\mathrm{cov}(Z \mathbf{A}_{\mathrm{block}}) =
  \mathrm{diag}(\mathbf{A}_b \mathbf{A}_b^{\mathsf{T}})_{b \in B}$. -/
theorem covMatrix_blockLatentPredictors (Δ : B → ℝ) :
    covMatrix (blockLatentPredictors Z Δ) μ =
      Matrix.blockDiagonal' fun b ↦
        collinearityMatrix (κ b) (Δ b) * (collinearityMatrix (κ b) (Δ b))ᵀ := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩; rw [covMatrix_apply]
  by_cases hb : b₁ = b₂
  · subst hb; rw [Matrix.blockDiagonal'_apply_eq]
    let _ := IsStandardLatentVector.block (Z := Z) (μ := μ) b₁
    simp_rw [blockLatentPredictors_apply_eq]
    exact congr_fun (congr_fun (covMatrix_latentPredictors (Δ b₁)) i) j
  · rw [covariance_blockLatentPredictors_of_block_ne Δ hb i j,
      Matrix.blockDiagonal'_apply_ne _ i j hb]

/-- Marginal variance of predictor $\langle b, i \rangle$ in block $b$ depends solely on the
effective block dimensionality $|\kappa_b|$ and $\Delta_b$:
$\mathrm{Var}(X_{\langle b, i \rangle}) = 1 + (|\kappa_b| - 1)\Delta_b^2$. -/
theorem variance_blockLatentPredictors (Δ : B → ℝ) (b : B) (i : κ b) :
    variance (fun ω ↦ blockLatentPredictors Z Δ ω ⟨b, i⟩) μ =
      1 + ((Fintype.card (κ b) : ℝ) - 1) * (Δ b) ^ 2 := by
  let _ := IsStandardLatentVector.block (Z := Z) (μ := μ) b
  simp_rw [blockLatentPredictors_apply_eq]; exact variance_latentPredictors (Δ b) i

/-- Strobl independent-block covariance theorem: if block $b_0$ has $\Delta_{b_0} = 0$, then every
variable $\langle b_0, i \rangle$ in block $b_0$ has zero covariance with every other predictor
$u \ne \langle b_0, i \rangle$ across both its own block and all other blocks. -/
theorem covariance_blockLatentPredictors_of_delta_eq_zero {Δ : B → ℝ} {b₀ : B}
    (hΔ₀ : Δ b₀ = 0) (i : κ b₀) {u : Σ b, κ b} (hu : u ≠ ⟨b₀, i⟩) :
    covariance (fun ω ↦ blockLatentPredictors Z Δ ω ⟨b₀, i⟩)
      (fun ω ↦ blockLatentPredictors Z Δ ω u) μ = 0 := by
  rcases u with ⟨b, j⟩
  by_cases hb : b₀ = b
  · subst hb
    have hij : i ≠ j := fun h ↦ hu (congr_arg (Sigma.mk b₀) h.symm)
    have hcov := congr_fun (congr_fun (covMatrix_blockLatentPredictors (Z := Z) (μ := μ) Δ)
      ⟨b₀, i⟩) ⟨b₀, j⟩
    rw [covMatrix_apply, Matrix.blockDiagonal'_apply_eq,
      collinearityMatrix_mul_transpose_offDiag (Δ b₀) hij, hΔ₀] at hcov
    linarith
  · exact covariance_blockLatentPredictors_of_block_ne Δ hb i j

end BlockCovarianceProperties

end BlockLatentModelAndCovariance

/-! ### 4. Block PaP, Intra-Block Absorption, Multi-Block OLS Optimality, and Block LOCO -/

section BlockPapAndLoco

section BlockPap

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype B] [DecidableEq B] {κ : B → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
  {Z Z' : Ω → ((Σ b, κ b) → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]

/-- Closed-form population PaP importance for feature $\langle b, i \rangle$ in the $K$-block
equicorrelated model given two independent standard latent vectors $Z, Z'$:
$\mathrm{PaP}_{\langle b, i \rangle} =
  |\beta_{\langle b, i \rangle}| \sqrt{2(1 + (|\kappa_b| - 1)\Delta_b^2)}$. -/
theorem popPapImportance_blockLatentPredictors_eq_abs (Δ : B → ℝ) {ε : Ω → ℝ}
    {βHat β : (Σ b, κ b) → ℝ} (b : B) (i : κ b) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat) (blockLatentPredictors Z Δ) ⟨b, i⟩
        (fun ω ↦ blockLatentPredictors Z' Δ ω ⟨b, i⟩) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| * √(2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * (Δ b) ^ 2)) := by
  have hmeas : Measurable fun z : (Σ b', κ b') → ℝ ↦
      (z ᵥ* blockCollinearityMatrix κ Δ) ⟨b, i⟩ :=
    (measurable_pi_apply (⟨b, i⟩ : Σ b', κ b')).comp (measurable_vecMul_matrix _)
  have hVarEq : variance (fun ω ↦ blockLatentPredictors Z' Δ ω ⟨b, i⟩) μ =
      variance (fun ω ↦ blockLatentPredictors Z Δ ω ⟨b, i⟩) μ := by
    rw [variance_blockLatentPredictors (Z := Z') Δ b i,
      variance_blockLatentPredictors (Z := Z) Δ b i]
  rw [blockLatentResponse_def,
    popPapImportance_dotProduct_eq_abs hβ
      (memLp_two_blockLatentPredictors (Z := Z) Δ ⟨b, i⟩)
      (memLp_two_blockLatentPredictors (Z := Z') Δ ⟨b, i⟩) hεL2
      (integral_blockLatentPredictors_eq_zero (Z := Z) Δ ⟨b, i⟩)
      (integral_blockLatentPredictors_eq_zero (Z := Z') Δ ⟨b, i⟩) hεMean hVarEq
      (hZZ'.comp hmeas hmeas) (hZε.comp hmeas measurable_id) (hZ'ε.comp hmeas measurable_id),
    variance_blockLatentPredictors Δ b i]

/-- Nonnegative-coefficient specialization ($0 \le \beta_{\langle b, i \rangle}$) of population
block PaP importance. -/
theorem popPapImportance_blockLatentPredictors_of_nonneg (Δ : B → ℝ) {ε : Ω → ℝ}
    {βHat β : (Σ b, κ b) → ℝ} (b : B) (i : κ b) (hβ : βHat = β) (hβi : 0 ≤ β ⟨b, i⟩)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat) (blockLatentPredictors Z Δ) ⟨b, i⟩
        (fun ω ↦ blockLatentPredictors Z' Δ ω ⟨b, i⟩) (blockLatentResponse Z Δ β ε) μ =
      β ⟨b, i⟩ * √(2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * (Δ b) ^ 2)) := by
  rw [popPapImportance_blockLatentPredictors_eq_abs Δ b i hβ hεL2 hεMean hZZ' hZε hZ'ε,
    abs_of_nonneg hβi]

/-- Strobl independent-block PaP theorem: when $\Delta_b = 0$, population PaP importance of feature
$\langle b, i \rangle$ equals $|\beta_{\langle b, i \rangle}|\sqrt{2}$, independent of both the
block size $|\kappa_b|$ and the collinearity parameters of all other blocks. -/
theorem popPapImportance_blockLatentPredictors_of_delta_eq_zero {Δ : B → ℝ} {ε : Ω → ℝ}
    {βHat β : (Σ b, κ b) → ℝ} (b : B) (i : κ b) (hΔb : Δ b = 0) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat) (blockLatentPredictors Z Δ) ⟨b, i⟩
        (fun ω ↦ blockLatentPredictors Z' Δ ω ⟨b, i⟩) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| * √2 := by
  rw [popPapImportance_blockLatentPredictors_eq_abs Δ b i hβ hεL2 hεMean hZZ' hZε hZ'ε, hΔb]
  norm_num

end BlockPap

section BlockAbsorptionCoeffs

variable {B : Type*} [DecidableEq B] {κ : B → Type*} [∀ b, DecidableEq (κ b)]

/-- Intra-block uniform absorption perturbation on $\Sigma b', \kappa_{b'}$: applies
`absorptionDelta` within block $b$ at feature $i \in \kappa_b$ with parameter $c$, and assigns $0$
to every coordinate in every other block $b' \ne b$. -/
def blockAbsorptionDelta (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ)
    (u : Σ b', κ b') : ℝ :=
  if h : u.1 = b then absorptionDelta (fun j ↦ βHat ⟨b, j⟩) i c (h ▸ u.2) else 0

lemma blockAbsorptionDelta_def (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    blockAbsorptionDelta βHat b i c =
      fun u ↦ if h : u.1 = b then absorptionDelta (fun j ↦ βHat ⟨b, j⟩) i c (h ▸ u.2) else 0 := rfl

@[simp, grind =]
lemma blockAbsorptionDelta_apply (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ)
    (u : Σ b', κ b') :
    blockAbsorptionDelta βHat b i c u =
      if h : u.1 = b then absorptionDelta (fun j ↦ βHat ⟨b, j⟩) i c (h ▸ u.2) else 0 := rfl

/-- Within block $b$, `blockAbsorptionDelta` agrees with single-block `absorptionDelta`. -/
lemma blockAbsorptionDelta_same_block (βHat : (Σ b, κ b) → ℝ) (b : B) (i j : κ b) (c : ℝ) :
    blockAbsorptionDelta βHat b i c ⟨b, j⟩ = absorptionDelta (fun j' ↦ βHat ⟨b, j'⟩) i c j := by
  rw [blockAbsorptionDelta_apply, dite_eq_left rfl]

/-- At the removed or permuted coordinate $\langle b, i \rangle$, `blockAbsorptionDelta` equals
$-\hat{\beta}_{\langle b, i \rangle}$. -/
lemma blockAbsorptionDelta_self (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    blockAbsorptionDelta βHat b i c ⟨b, i⟩ = -βHat ⟨b, i⟩ := by
  rw [blockAbsorptionDelta_same_block, absorptionDelta_self]

/-- At any other coordinate $j \ne i$ in block $b$, `blockAbsorptionDelta` equals
$\hat{\beta}_{\langle b, i \rangle} c$. -/
lemma blockAbsorptionDelta_same_block_ne (βHat : (Σ b, κ b) → ℝ) (b : B) {i j : κ b} (c : ℝ)
    (hji : j ≠ i) :
    blockAbsorptionDelta βHat b i c ⟨b, j⟩ = βHat ⟨b, i⟩ * c := by
  rw [blockAbsorptionDelta_same_block, absorptionDelta_ne _ c hji]

/-- Across any distinct block $b' \ne b$, `blockAbsorptionDelta` vanishes identically. -/
lemma blockAbsorptionDelta_other_block_ne (βHat : (Σ b, κ b) → ℝ) {b b' : B} (i : κ b)
    (j : κ b') (c : ℝ) (hb : b' ≠ b) :
    blockAbsorptionDelta βHat b i c ⟨b', j⟩ = 0 := by
  rw [blockAbsorptionDelta_apply, dite_eq_right hb]

/-- Retrained $K$-block coefficient vector $\hat{\beta}' = \hat{\beta} + \delta_{\mathrm{block}}$
under intra-block uniform absorption parameter $c$. -/
def blockRetrainedCoeffs (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    (Σ b, κ b) → ℝ :=
  βHat + blockAbsorptionDelta βHat b i c

lemma blockRetrainedCoeffs_def (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    blockRetrainedCoeffs βHat b i c = βHat + blockAbsorptionDelta βHat b i c := rfl

@[simp, grind =]
lemma blockRetrainedCoeffs_apply (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ)
    (u : Σ b', κ b') :
    blockRetrainedCoeffs βHat b i c u = βHat u + blockAbsorptionDelta βHat b i c u := rfl

/-- Within block $b$, `blockRetrainedCoeffs` agrees with single-block `retrainedCoeffs`. -/
lemma blockRetrainedCoeffs_same_block (βHat : (Σ b, κ b) → ℝ) (b : B) (i j : κ b) (c : ℝ) :
    blockRetrainedCoeffs βHat b i c ⟨b, j⟩ = retrainedCoeffs (fun j' ↦ βHat ⟨b, j'⟩) i c j := by
  rw [blockRetrainedCoeffs_apply, blockAbsorptionDelta_same_block, retrainedCoeffs_apply]

/-- At the removed or permuted coordinate $\langle b, i \rangle$, `blockRetrainedCoeffs`
vanishes. -/
lemma blockRetrainedCoeffs_self (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    blockRetrainedCoeffs βHat b i c ⟨b, i⟩ = 0 := by
  rw [blockRetrainedCoeffs_same_block, retrainedCoeffs_self]

/-- At any other coordinate $j \ne i$ in block $b$, `blockRetrainedCoeffs` equals
$\hat{\beta}_{\langle b, j \rangle} + \hat{\beta}_{\langle b, i \rangle} c$. -/
lemma blockRetrainedCoeffs_same_block_ne (βHat : (Σ b, κ b) → ℝ) (b : B) {i j : κ b} (c : ℝ)
    (hji : j ≠ i) :
    blockRetrainedCoeffs βHat b i c ⟨b, j⟩ = βHat ⟨b, j⟩ + βHat ⟨b, i⟩ * c := by
  rw [blockRetrainedCoeffs_same_block, retrainedCoeffs_ne _ c hji]

/-- Every coefficient in every other block $b' \ne b$ is left completely unchanged by
`blockRetrainedCoeffs`. -/
theorem blockRetrainedCoeffs_other_block_ne (βHat : (Σ b, κ b) → ℝ) {b b' : B} (i : κ b)
    (j : κ b') (c : ℝ) (hb : b' ≠ b) :
    blockRetrainedCoeffs βHat b i c ⟨b', j⟩ = βHat ⟨b', j⟩ := by
  rw [blockRetrainedCoeffs_apply, blockAbsorptionDelta_other_block_ne βHat i j c hb, add_zero]

/-- Difference between `blockRetrainedCoeffs` and baseline `βHat` equals `blockAbsorptionDelta`. -/
lemma blockRetrainedCoeffs_sub (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (c : ℝ) :
    blockRetrainedCoeffs βHat b i c - βHat = blockAbsorptionDelta βHat b i c :=
  add_sub_cancel_left βHat (blockAbsorptionDelta βHat b i c)

end BlockAbsorptionCoeffs

private lemma blockDiagonal'_mulVec_apply {B : Type*} [Fintype B] [DecidableEq B]
    {κ : B → Type*} [∀ b, Fintype (κ b)] (M : ∀ b, Matrix (κ b) (κ b) ℝ)
    (v : (Σ b, κ b) → ℝ) (b : B) (i : κ b) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨b, i⟩ = (M b *ᵥ fun j ↦ v ⟨b, j⟩) i := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro b' hb'
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_ne _ i j hb'.symm,
      zero_mul]

private lemma dotProduct_blockDiagonal'_mulVec {B : Type*} [Fintype B] [DecidableEq B]
    {κ : B → Type*} [∀ b, Fintype (κ b)] (M : ∀ b, Matrix (κ b) (κ b) ℝ)
    (u v : (Σ b, κ b) → ℝ) :
    u ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ v) =
      ∑ b : B, (fun i ↦ u ⟨b, i⟩) ⬝ᵥ (M b *ᵥ fun j ↦ v ⟨b, j⟩) := by
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockDiagonal'_mulVec_apply]

/-- Independence of $Z$ and $\varepsilon$ implies independence of `blockLatentPredictors Z Δ` and
$\varepsilon$. -/
lemma indepFun_blockLatentPredictors_of_indepFun {Ω B γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [Fintype B] [DecidableEq B] {κ : B → Type*} [∀ b, Fintype (κ b)]
    [∀ b, DecidableEq (κ b)] {Z : Ω → ((Σ b, κ b) → ℝ)} {ε : Ω → γ} {μ : Measure Ω}
    (hIndep : Z ⟂ᵢ[μ] ε) (Δ : B → ℝ) :
    blockLatentPredictors Z Δ ⟂ᵢ[μ] ε := by
  have heq : blockLatentPredictors Z Δ =
      (fun z : (Σ b, κ b) → ℝ ↦ z ᵥ* blockCollinearityMatrix κ Δ) ∘ Z := rfl
  rw [heq]; exact hIndep.comp (measurable_vecMul_matrix _) measurable_id

/-- Baseline validation population MSE under exact parameter recovery ($\hat{\beta} = \beta$) in
the $K$-block model. -/
theorem popMseLoss_blockLatentPredictors_of_eq {Ω B : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype B] [DecidableEq B] {κ : B → Type*} [∀ b, Fintype (κ b)]
    [∀ b, DecidableEq (κ b)] (Z : Ω → ((Σ b, κ b) → ℝ)) (Δ : B → ℝ)
    {βHat β : (Σ b, κ b) → ℝ} {ε : Ω → ℝ} (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) :
    popMseLoss (fun x : (Σ b, κ b) → ℝ ↦ x ⬝ᵥ βHat) (blockLatentPredictors Z Δ)
        (blockLatentResponse Z Δ β ε) μ = variance ε μ := by
  subst hβ; rw [popMseLoss_def]
  have hsq : ∀ ω, (blockLatentPredictors Z Δ ω ⬝ᵥ βHat -
      blockLatentResponse Z Δ βHat ε ω) ^ 2 = ε ω ^ 2 := fun ω ↦ by
    rw [blockLatentResponse_apply]; ring
  simp_rw [hsq]; exact (variance_of_integral_eq_zero hεL2.aemeasurable hεMean).symm

section BlockQuadFormAlgebra

variable {B : Type*} [Fintype B] [DecidableEq B]
  {κ : B → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]

/-- Quadratic form of the $K$-block covariance matrix on `blockAbsorptionDelta βHat b i c` collapses
to the single-block quadratic form on block $b$ with effective dimension $p_b = |\kappa_b|$. -/
theorem blockAbsorptionDelta_quadForm (βHat : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (Δ : B → ℝ)
    (c : ℝ) :
    blockAbsorptionDelta βHat b i c ⬝ᵥ
        ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ
          blockAbsorptionDelta βHat b i c) =
      βHat ⟨b, i⟩ ^ 2 *
        ((1 - Δ b) ^ 2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * c ^ 2) +
          (2 * Δ b + ((Fintype.card (κ b) : ℝ) - 2) * Δ b ^ 2) *
            (((Fintype.card (κ b) : ℝ) - 1) * c - 1) ^ 2) := by
  rw [blockCollinearityMatrix_mul_transpose, dotProduct_blockDiagonal'_mulVec,
    Fintype.sum_eq_single b]
  · have hsame : (fun j : κ b ↦ blockAbsorptionDelta βHat b i c ⟨b, j⟩) =
        absorptionDelta (fun j ↦ βHat ⟨b, j⟩) i c :=
      funext fun j ↦ blockAbsorptionDelta_same_block βHat b i j c
    rw [hsame, absorptionDelta_quadForm]
  · intro b' hb'
    have hzero : (fun j : κ b' ↦ blockAbsorptionDelta βHat b i c ⟨b', j⟩) = 0 :=
      funext fun j ↦ blockAbsorptionDelta_other_block_ne βHat i j c hb'
    rw [hzero, zero_dotProduct]

private lemma quadForm_blockCollinearity_eq_sum_sq (Δ : B → ℝ) (u : (Σ b, κ b) → ℝ) :
    u ⬝ᵥ ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ u) =
      ∑ v : Σ b, κ b, (blockCollinearityMatrix κ Δ *ᵥ u) v ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, blockCollinearityMatrix_transpose,
    ← Matrix.mulVec_transpose, blockCollinearityMatrix_transpose]
  simp [dotProduct, sq]

private lemma quadForm_blockCollinearity_eq_zero_iff {Δ : B → ℝ}
    (hΔ : ∀ b, Δ b ∈ Set.Ico (0 : ℝ) 1) (u : (Σ b, κ b) → ℝ) :
    u ⬝ᵥ ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ u) = 0 ↔ u = 0 := by
  rw [quadForm_blockCollinearity_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg ((blockCollinearityMatrix κ Δ *ᵥ u) v)]
  have hinj : Function.Injective (blockCollinearityMatrix κ Δ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_blockCollinearityMatrix_of_mem_Ico hΔ)
  refine ⟨fun h ↦ hinj ?_, fun hu ↦ by simp [hu]⟩
  ext v; simpa using sq_eq_zero_iff.mp (h v (Finset.mem_univ v))

/-- Exact multi-block Pythagorean covariance decomposition around
`blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))` for any predictor
$\gamma : (\Sigma b', \kappa_{b'}) \to \mathbb{R}$ with $\gamma_{\langle b, i \rangle} = 0$. -/
theorem blockDropFeature_quadForm_decomposition (β : (Σ b, κ b) → ℝ) (b : B) (i : κ b)
    {Δ : B → ℝ} (hd : absorptionDenom (Fintype.card (κ b)) (Δ b) ≠ 0)
    {γ : (Σ b, κ b) → ℝ} (hγ : γ ⟨b, i⟩ = 0) :
    (γ - β) ⬝ᵥ ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ (γ - β)) =
      (blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) - β) ⬝ᵥ
          ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ
            (blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) - β)) +
        (γ - blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))) ⬝ᵥ
          ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ
            (γ - blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)))) := by
  set c₀ : ℝ := absorptionCoeff (Fintype.card (κ b)) (Δ b)
  set γ₀ : (Σ b', κ b') → ℝ := blockRetrainedCoeffs β b i c₀
  rw [blockCollinearityMatrix_mul_transpose, dotProduct_blockDiagonal'_mulVec,
    dotProduct_blockDiagonal'_mulVec, dotProduct_blockDiagonal'_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hb' : b' = b
  · subst hb'
    have h1 : (fun j : κ b' ↦ (γ - β) ⟨b', j⟩) =
        (fun j ↦ γ ⟨b', j⟩) - (fun j ↦ β ⟨b', j⟩) := rfl
    have h2 : (fun j : κ b' ↦ (γ₀ - β) ⟨b', j⟩) =
        retrainedCoeffs (fun j ↦ β ⟨b', j⟩) i c₀ - (fun j ↦ β ⟨b', j⟩) :=
      funext fun j ↦ by simp only [Pi.sub_apply, γ₀, blockRetrainedCoeffs_same_block]
    have h3 : (fun j : κ b' ↦ (γ - γ₀) ⟨b', j⟩) =
        (fun j ↦ γ ⟨b', j⟩) - retrainedCoeffs (fun j ↦ β ⟨b', j⟩) i c₀ :=
      funext fun j ↦ by simp only [Pi.sub_apply, γ₀, blockRetrainedCoeffs_same_block]
    rw [h1, h2, h3]
    exact dropFeature_quadForm_decomposition (fun j ↦ β ⟨b', j⟩) i hd hγ
  · have hzero : (fun j : κ b' ↦ (γ₀ - β) ⟨b', j⟩) = 0 :=
      funext fun j ↦ by
        simp only [Pi.sub_apply, Pi.zero_apply, γ₀,
          blockRetrainedCoeffs_other_block_ne β i j c₀ hb', sub_self]
    have heq : (fun j : κ b' ↦ (γ - γ₀) ⟨b', j⟩) = (fun j : κ b' ↦ (γ - β) ⟨b', j⟩) :=
      funext fun j ↦ by
        simp only [Pi.sub_apply, γ₀, blockRetrainedCoeffs_other_block_ne β i j c₀ hb']
    rw [hzero, zero_dotProduct, zero_add, heq]

end BlockQuadFormAlgebra

section BlockLocoAndOls

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype B] [DecidableEq B] {κ : B → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
  {Z : Ω → ((Σ b, κ b) → ℝ)} [IsStandardLatentVector Z μ]

/-- Population prediction MSE of any coefficient vector $\gamma : (\Sigma b, \kappa_b) \to
\mathbb{R}$ under the $K$-block latent regression model. -/
theorem popMseLoss_blockLatentPredictors_eq_variance_add_quadForm {ε : Ω → ℝ} (Δ : B → ℝ)
    (γ β : (Σ b, κ b) → ℝ) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : (Σ b, κ b) → ℝ ↦ x ⬝ᵥ γ) (blockLatentPredictors Z Δ)
        (blockLatentResponse Z Δ β ε) μ =
      variance ε μ +
        (γ - β) ⬝ᵥ
          ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ (γ - β)) := by
  rw [blockLatentResponse_def,
    popMseLoss_dotProduct_eq_variance_add_quadForm (memLp_two_blockLatentPredictors Δ)
      (integral_blockLatentPredictors_eq_zero Δ) hεL2 hεMean
      (indepFun_blockLatentPredictors_of_indepFun hIndep Δ) γ β,
    covMatrix_blockLatentPredictors Δ, blockCollinearityMatrix_mul_transpose]

/-- First-principles multi-block population-OLS optimality under feature removal: when
$\Delta_{b'} \in [0, 1)$ for every block $b' \in B$, minimizing population MSE over ALL
$(\Sigma b', \kappa_{b'}) \to \mathbb{R}$ linear predictors subject to
$\gamma_{\langle b, i \rangle} = 0$ uniquely selects
`blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))` — proving that zero
cross-block absorption occurs and effective dimensionality is $|\kappa_b|$. -/
theorem isMinOn_popMseLoss_blockDropFeature_iff {ε : Ω → ℝ} {Δ : B → ℝ}
    (hΔ : ∀ b', Δ b' ∈ Set.Ico (0 : ℝ) 1) (hεL2 : MemLp ε 2 μ)
    (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε)
    (β : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (γ : (Σ b, κ b) → ℝ) :
    (γ ⟨b, i⟩ = 0 ∧ IsMinOn (fun γ' : (Σ b', κ b') → ℝ ↦
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ') (blockLatentPredictors Z Δ)
          (blockLatentResponse Z Δ β ε) μ)
      {γ' : (Σ b', κ b') → ℝ | γ' ⟨b, i⟩ = 0} γ) ↔
      γ = blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  have : Nonempty (κ b) := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ b)) (hΔ b)).ne'
  set γ₀ := blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))
  have hγ₀_mem : γ₀ ∈ {γ' : (Σ b', κ b') → ℝ | γ' ⟨b, i⟩ = 0} := blockRetrainedCoeffs_self β b i _
  have hdecomp : ∀ {γ' : (Σ b', κ b') → ℝ}, γ' ⟨b, i⟩ = 0 →
      popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ') (blockLatentPredictors Z Δ)
          (blockLatentResponse Z Δ β ε) μ =
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ₀) (blockLatentPredictors Z Δ)
            (blockLatentResponse Z Δ β ε) μ +
          (γ' - γ₀) ⬝ᵥ
            ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ (γ' - γ₀)) :=
    fun hγ' ↦ by
      rw [popMseLoss_blockLatentPredictors_eq_variance_add_quadForm Δ _ β hεL2 hεMean hIndep,
        popMseLoss_blockLatentPredictors_eq_variance_add_quadForm Δ γ₀ β hεL2 hεMean hIndep,
        blockDropFeature_quadForm_decomposition β b i hd hγ']
      ring
  rw [isMinOn_iff]
  refine ⟨fun ⟨hγ0, hmin⟩ ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hle := hmin γ₀ hγ₀_mem
    rw [hdecomp hγ0] at hle
    have hnonneg : 0 ≤ (γ - γ₀) ⬝ᵥ
        ((blockCollinearityMatrix κ Δ * (blockCollinearityMatrix κ Δ)ᵀ) *ᵥ (γ - γ₀)) := by
      rw [quadForm_blockCollinearity_eq_sum_sq Δ (γ - γ₀)]
      exact Finset.sum_nonneg fun v _ ↦ sq_nonneg _
    exact sub_eq_zero.mp ((quadForm_blockCollinearity_eq_zero_iff hΔ (γ - γ₀)).mp (by linarith))
  · subst hγ_eq
    refine ⟨hγ₀_mem, fun γ' hγ' ↦ ?_⟩
    rw [hdecomp hγ', quadForm_blockCollinearity_eq_sum_sq Δ (γ' - γ₀)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ sq_nonneg _)

/-- Unconstrained multi-block population-OLS optimality under training-feature permutation: when
$\Delta_{b'} \in [0, 1)$ for every block $b' \in B$ and coordinate $\langle b, i \rangle$ is
replaced by a zero-mean `L²` random variable $\tilde{X}$ with $\mathrm{Var}(\tilde{X}) > 0$
independent of $(Z, \varepsilon)$,
`blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))` is the unique
unconstrained minimizer on `Set.univ` of population MSE over all
$\gamma : (\Sigma b', \kappa_{b'}) \to \mathbb{R}$. -/
theorem isMinOn_popMseLoss_blockPermutedFeature_iff {ε xTilde : Ω → ℝ} {Δ : B → ℝ}
    (hΔ : ∀ b', Δ b' ∈ Set.Ico (0 : ℝ) 1) (hεL2 : MemLp ε 2 μ)
    (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε)
    (hxL2 : MemLp xTilde 2 μ) (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde)
    (β : (Σ b, κ b) → ℝ) (b : B) (i : κ b) (γ : (Σ b, κ b) → ℝ) :
    IsMinOn (fun γ' : (Σ b', κ b') → ℝ ↦
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (blockLatentPredictors Z Δ ω) ⟨b, i⟩ (xTilde ω))
          (blockLatentResponse Z Δ β ε) μ) Set.univ γ ↔
      γ = blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  set u₀ : Σ b', κ b' := ⟨b, i⟩
  set γ₀ := blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b))
  have hXL2 := memLp_two_blockLatentPredictors (Z := Z) (μ := μ) Δ
  have hXMean := integral_blockLatentPredictors_eq_zero (Z := Z) (μ := μ) Δ
  have hsplit : ∀ γ' : (Σ b', κ b') → ℝ,
      popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (blockLatentPredictors Z Δ ω) u₀ (xTilde ω))
          (blockLatentResponse Z Δ β ε) μ =
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ Function.update γ' u₀ 0)
            (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ +
          γ' u₀ ^ 2 * variance xTilde μ := fun γ' ↦ by
    let R : Ω → ℝ := fun ω ↦
      blockLatentPredictors Z Δ ω ⬝ᵥ Function.update γ' u₀ 0 - blockLatentResponse Z Δ β ε ω
    let S : Ω → ℝ := fun ω ↦ γ' u₀ * xTilde ω
    have hpt : ∀ ω, (Function.update (blockLatentPredictors Z Δ ω) u₀ (xTilde ω) ⬝ᵥ γ' -
        blockLatentResponse Z Δ β ε ω) ^ 2 = (R + S) ω ^ 2 := fun ω ↦ by
      have hdot : Function.update (blockLatentPredictors Z Δ ω) u₀ (xTilde ω) ⬝ᵥ γ' =
          blockLatentPredictors Z Δ ω ⬝ᵥ Function.update γ' u₀ 0 + γ' u₀ * xTilde ω := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
          dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
        simp only [Function.update_self]
        have hrest : ∀ v ∈ Finset.univ.erase u₀,
            Function.update (blockLatentPredictors Z Δ ω) u₀ (xTilde ω) v * γ' v =
              blockLatentPredictors Z Δ ω v * Function.update γ' u₀ 0 v := fun v hv ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hv),
            Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        rw [Finset.sum_congr rfl hrest]; ring
      rw [Pi.add_apply, hdot]; dsimp [R, S]; ring
    have h1 : MemLp (fun ω ↦ blockLatentPredictors Z Δ ω ⬝ᵥ Function.update γ' u₀ 0) 2 μ :=
      memLp_finsetSum Finset.univ fun v _ ↦ (hXL2 v).mul_const _
    have h2 : MemLp (fun ω ↦ blockLatentPredictors Z Δ ω ⬝ᵥ β) 2 μ :=
      memLp_finsetSum Finset.univ fun v _ ↦ (hXL2 v).mul_const _
    have hRL2 : MemLp R 2 μ := h1.sub (by rw [blockLatentResponse_def]; exact h2.add hεL2)
    have hRMean : ∫ ω, R ω ∂μ = 0 := by
      have hptR : ∀ ω, R ω = (∑ v : Σ b', κ b', blockLatentPredictors Z Δ ω v *
          (Function.update γ' u₀ 0 v - β v)) - ε ω := fun ω ↦ by
        simp only [R, blockLatentResponse_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
      simp_rw [hptR]
      have hsumL2 : MemLp (fun ω ↦ ∑ v : Σ b', κ b', blockLatentPredictors Z Δ ω v *
          (Function.update γ' u₀ 0 v - β v)) 2 μ :=
        memLp_finsetSum Finset.univ fun v _ ↦ (hXL2 v).mul_const _
      rw [integral_sub (hsumL2.integrable one_le_two) (hεL2.integrable one_le_two),
        integral_finsetSum Finset.univ fun v _ ↦ ((hXL2 v).mul_const _).integrable one_le_two,
        hεMean, sub_zero]
      exact Finset.sum_eq_zero fun v _ ↦ by rw [integral_mul_const, hXMean v, zero_mul]
    have hSL2 : MemLp S 2 μ := hxL2.const_mul (γ' u₀)
    have hSMean : ∫ ω, S ω ∂μ = 0 := by dsimp [S]; rw [integral_const_mul, hxMean, mul_zero]
    have hRSMean : ∫ ω, (R + S) ω ∂μ = 0 := by
      change ∫ ω, (R ω + S ω) ∂μ = 0
      rw [integral_add (hRL2.integrable one_le_two) (hSL2.integrable one_le_two), hRMean, hSMean,
        add_zero]
    have hRSIndep : R ⟂ᵢ[μ] S := by
      let φR : (((Σ b', κ b') → ℝ) × ℝ) → ℝ := fun p ↦
        (p.1 ᵥ* blockCollinearityMatrix κ Δ) ⬝ᵥ Function.update γ' u₀ 0 -
          ((p.1 ᵥ* blockCollinearityMatrix κ Δ) ⬝ᵥ β + p.2)
      have hmA : Measurable fun p : ((Σ b', κ b') → ℝ) × ℝ ↦
          p.1 ᵥ* blockCollinearityMatrix κ Δ :=
        (measurable_vecMul_matrix _).comp measurable_fst
      have hφR : Measurable φR :=
        (Finset.measurable_sum Finset.univ fun v _ ↦
          ((measurable_pi_apply v).comp hmA).mul measurable_const).sub
          ((Finset.measurable_sum Finset.univ fun v _ ↦
            ((measurable_pi_apply v).comp hmA).mul measurable_const).add measurable_snd)
      have hR_eq : R = φR ∘ fun ω ↦ (Z ω, ε ω) := rfl
      rw [hR_eq]; exact hxIndep.comp hφR (measurable_const.mul measurable_id)
    rw [popMseLoss_def]; simp_rw [hpt]
    rw [← variance_of_integral_eq_zero (hRL2.add hSL2).aemeasurable hRSMean,
      variance_add hRL2 hSL2, hRSIndep.covariance_eq_zero hRL2 hSL2,
      variance_of_integral_eq_zero hRL2.aemeasurable hRMean]
    change popMseLoss (fun x ↦ x ⬝ᵥ Function.update γ' u₀ 0) (blockLatentPredictors Z Δ)
        (blockLatentResponse Z Δ β ε) μ + 2 * 0 + variance (fun ω ↦ γ' u₀ * xTilde ω) μ = _
    rw [variance_const_mul, mul_zero, add_zero]
  have hγ₀_zero : γ₀ u₀ = 0 := blockRetrainedCoeffs_self β b i _
  have hγ₀_upd : Function.update γ₀ u₀ 0 = γ₀ := Function.update_eq_self_iff.mpr hγ₀_zero.symm
  have h0 := (isMinOn_popMseLoss_blockDropFeature_iff hΔ hεL2 hεMean hIndep β b i γ₀).mpr rfl
  rw [isMinOn_iff] at h0 ⊢
  refine ⟨fun hmin ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hle := hmin γ₀ (Set.mem_univ γ₀)
    rw [hsplit γ, hsplit γ₀, hγ₀_upd, hγ₀_zero, zero_pow two_ne_zero, zero_mul, add_zero] at hle
    have hdrop_le := h0.2 (Function.update γ u₀ 0) (by simp [u₀])
    have hsq_nonneg : 0 ≤ γ u₀ ^ 2 * variance xTilde μ := mul_nonneg (sq_nonneg _) hxVar.le
    have hγu₀_zero : γ u₀ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_right hxVar.ne')
    rw [Function.update_eq_self_iff.mpr hγu₀_zero.symm] at hle
    refine (isMinOn_popMseLoss_blockDropFeature_iff hΔ hεL2 hεMean hIndep β b i γ).mp
      ⟨hγu₀_zero, ?_⟩
    rw [isMinOn_iff]; intro γ' hγ'; linarith [h0.2 γ' hγ']
  · subst hγ_eq; intro γ' _
    rw [hsplit γ₀, hsplit γ', hγ₀_upd, hγ₀_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    linarith [h0.2 (Function.update γ' u₀ 0) (by simp [u₀]),
      mul_nonneg (sq_nonneg (γ' u₀)) hxVar.le]

/-- Closed-form population MSE of `blockRetrainedCoeffs βHat b i c` under $\hat{\beta} = \beta$ and
$Z \perp \varepsilon$. -/
theorem popMseLoss_blockRetrainedCoeffs {βHat β : (Σ b, κ b) → ℝ} {ε : Ω → ℝ}
    (Δ : B → ℝ) (b : B) (i : κ b) (c : ℝ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ blockRetrainedCoeffs βHat b i c)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      variance ε μ +
        β ⟨b, i⟩ ^ 2 *
          ((1 - Δ b) ^ 2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * c ^ 2) +
            (2 * Δ b + ((Fintype.card (κ b) : ℝ) - 2) * Δ b ^ 2) *
              (((Fintype.card (κ b) : ℝ) - 1) * c - 1) ^ 2) := by
  subst hβ
  rw [popMseLoss_blockLatentPredictors_eq_variance_add_quadForm Δ
      (blockRetrainedCoeffs βHat b i c) βHat hεL2 hεMean hIndep,
    blockRetrainedCoeffs_sub, blockAbsorptionDelta_quadForm]

/-- Exact closed-form population LOCO importance for feature $\langle b, i \rangle$ in the
$K$-block model under intra-block absorption parameter $c$. -/
theorem popLocoImportance_blockLatentPredictors_eq_exact {βHat β : (Σ b, κ b) → ℝ}
    {ε : Ω → ℝ} (Δ : B → ℝ) (b : B) (i : κ b) (c : ℝ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ blockRetrainedCoeffs βHat b i c)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| *
        √((1 - Δ b) ^ 2 * (1 + ((Fintype.card (κ b) : ℝ) - 1) * c ^ 2) +
          (2 * Δ b + ((Fintype.card (κ b) : ℝ) - 2) * Δ b ^ 2) *
            (((Fintype.card (κ b) : ℝ) - 1) * c - 1) ^ 2) := by
  rw [popLocoImportance_apply, popMseLoss_blockRetrainedCoeffs Δ b i c hβ hεL2 hεMean hIndep,
    popMseLoss_blockLatentPredictors_of_eq Z Δ hβ hεL2 hεMean, add_sub_cancel_left,
    Real.sqrt_mul (sq_nonneg (β ⟨b, i⟩)), Real.sqrt_sq_eq_abs]

/-- Simplified closed-form population LOCO importance for feature $\langle b, i \rangle$ in block
$b$ under $c = \mathrm{absorptionCoeff}\,|\kappa_b|\,\Delta_b$ and $\Delta_b \in [0, 1)$:
$\mathrm{LOCO}_{\langle b, i \rangle} =
  |\beta_{\langle b, i \rangle}| (1 - \Delta_b) \sqrt{1 + c(\Delta_b, |\kappa_b|)}$. -/
theorem popLocoImportance_blockLatentPredictors_eq_simplified {βHat β : (Σ b, κ b) → ℝ}
    {ε : Ω → ℝ} {Δ : B → ℝ} {c : ℝ} (b : B) (i : κ b) (hΔb : Δ b ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card (κ b)) (Δ b)) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ blockRetrainedCoeffs βHat b i c)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| * (1 - Δ b) * √(1 + absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  have : Nonempty (κ b) := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ b)) hΔb).ne'
  subst hc
  rw [popLocoImportance_blockLatentPredictors_eq_exact Δ b i _ hβ hεL2 hεMean hIndep,
    loco_radicand_eq_mul_one_add hd, Real.sqrt_mul (sq_nonneg (1 - Δ b)),
    Real.sqrt_sq (sub_pos.mpr hΔb.2).le, mul_assoc]

/-- Nonnegative-coefficient specialization ($0 \le \beta_{\langle b, i \rangle}$) of simplified
population block LOCO importance. -/
theorem popLocoImportance_blockLatentPredictors_of_nonneg {βHat β : (Σ b, κ b) → ℝ}
    {ε : Ω → ℝ} {Δ : B → ℝ} {c : ℝ} (b : B) (i : κ b) (hΔb : Δ b ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card (κ b)) (Δ b)) (hβ : βHat = β)
    (hβi : 0 ≤ β ⟨b, i⟩) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ blockRetrainedCoeffs βHat b i c)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      β ⟨b, i⟩ * (1 - Δ b) * √(1 + absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  rw [popLocoImportance_blockLatentPredictors_eq_simplified b i hΔb hc hβ hεL2 hεMean hIndep,
    abs_of_nonneg hβi]

/-- End-to-end multi-block population-OLS LOCO closed form under feature removal: if
$\hat{\gamma} : (\Sigma b', \kappa_{b'}) \to \mathbb{R}$ with
$\hat{\gamma}_{\langle b, i \rangle} = 0$ minimizes population MSE over `{γ' | γ' ⟨b, i⟩ = 0}`
without assuming block-wise or uniform absorption a priori, then population LOCO importance equals
$|\beta_{\langle b, i \rangle}| (1 - \Delta_b) \sqrt{1 + c(\Delta_b, |\kappa_b|)}$. -/
theorem popLocoImportance_block_of_isMinOn_dropFeature {βHat β γHat : (Σ b, κ b) → ℝ}
    {ε : Ω → ℝ} {Δ : B → ℝ} (b : B) (i : κ b) (hΔ : ∀ b', Δ b' ∈ Set.Ico (0 : ℝ) 1)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε)
    (hγ0 : γHat ⟨b, i⟩ = 0)
    (hMin : IsMinOn (fun γ' : (Σ b', κ b') → ℝ ↦
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ') (blockLatentPredictors Z Δ)
          (blockLatentResponse Z Δ β ε) μ)
      {γ' : (Σ b', κ b') → ℝ | γ' ⟨b, i⟩ = 0} γHat) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γHat)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| * (1 - Δ b) * √(1 + absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  have hγ : γHat = blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) :=
    (isMinOn_popMseLoss_blockDropFeature_iff hΔ hεL2 hεMean hIndep β b i γHat).mp ⟨hγ0, hMin⟩
  subst hβ; rw [hγ]
  exact popLocoImportance_blockLatentPredictors_eq_simplified b i (hΔ b) rfl rfl hεL2 hεMean hIndep

/-- End-to-end multi-block population-OLS LOCO closed form under training-feature permutation: if
$\hat{\gamma} : (\Sigma b', \kappa_{b'}) \to \mathbb{R}$ minimizes population MSE on `Set.univ`
after replacing feature $\langle b, i \rangle$ by an independent zero-mean positive-variance `L²`
variable $\tilde{X}$ (without assuming intra-block or uniform absorption a priori), then population
LOCO importance equals
$|\beta_{\langle b, i \rangle}| (1 - \Delta_b) \sqrt{1 + c(\Delta_b, |\kappa_b|)}$. -/
theorem popLocoImportance_block_of_isMinOn_permutedFeature {βHat β γHat : (Σ b, κ b) → ℝ}
    {ε xTilde : Ω → ℝ} {Δ : B → ℝ} (b : B) (i : κ b) (hΔ : ∀ b', Δ b' ∈ Set.Ico (0 : ℝ) 1)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε)
    (hxL2 : MemLp xTilde 2 μ) (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde)
    (hMin : IsMinOn (fun γ' : (Σ b', κ b') → ℝ ↦
        popMseLoss (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (blockLatentPredictors Z Δ ω) ⟨b, i⟩ (xTilde ω))
          (blockLatentResponse Z Δ β ε) μ) Set.univ γHat) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ γHat)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| * (1 - Δ b) * √(1 + absorptionCoeff (Fintype.card (κ b)) (Δ b)) := by
  have hγ : γHat = blockRetrainedCoeffs β b i (absorptionCoeff (Fintype.card (κ b)) (Δ b)) :=
    (isMinOn_popMseLoss_blockPermutedFeature_iff hΔ hεL2 hεMean hIndep hxL2 hxMean hxVar hxIndep
      β b i γHat).mp hMin
  subst hβ; rw [hγ]
  exact popLocoImportance_blockLatentPredictors_eq_simplified b i (hΔ b) rfl rfl hεL2 hεMean hIndep

/-- Strobl independent-block LOCO theorem: when $\Delta_b = 0$ and $c = 0$, population LOCO
importance of feature $\langle b, i \rangle$ equals $|\beta_{\langle b, i \rangle}|$ with zero
collinearity shrinkage and zero absorption across all remaining predictors. -/
theorem popLocoImportance_blockLatentPredictors_of_delta_eq_zero {βHat β : (Σ b, κ b) → ℝ}
    {ε : Ω → ℝ} {Δ : B → ℝ} {c : ℝ} (b : B) (i : κ b) (hΔb : Δ b = 0) (hc : c = 0)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : (Σ b', κ b') → ℝ ↦ x ⬝ᵥ blockRetrainedCoeffs βHat b i c)
        (blockLatentPredictors Z Δ) (blockLatentResponse Z Δ β ε) μ =
      |β ⟨b, i⟩| := by
  subst hc
  rw [popLocoImportance_blockLatentPredictors_eq_exact Δ b i 0 hβ hεL2 hεMean hIndep, hΔb]
  norm_num

end BlockLocoAndOls

end BlockPapAndLoco

/-! ### 5. Concrete Two-Block Strobl Gaussian Product-Space Witness -/

section TwoBlockStroblGaussianWitness

/-- Block sizes $(3, 2)$ for the concrete two-block Strobl regression benchmark: block $0$ has
$p_0 = 3$ correlated predictors and block $1$ has $p_1 = 2$ independent predictors. -/
def stroblBlockDim (b : Fin 2) : ℕ := if b = 0 then 3 else 2

/-- Block variable index family $\kappa : \mathrm{Fin}\,2 \to \mathrm{Type}$ with
$\kappa(0) = \mathrm{Fin}\,3$ and $\kappa(1) = \mathrm{Fin}\,2$. -/
abbrev stroblBlockIdx (b : Fin 2) : Type := Fin (stroblBlockDim b)

/-- Per-block collinearity vector $\Delta = (1/2, 0)$ pairing an equicorrelated block
($\Delta_0 = 1/2$) with a Strobl independent block ($\Delta_1 = 0$). -/
noncomputable def stroblDelta (b : Fin 2) : ℝ := if b = 0 then 1 / 2 else 0

/-- Unit regression slope vector $\beta = \mathbf{1}$ across all $3 + 2 = 5$ predictors. -/
def stroblBeta : (Σ b : Fin 2, stroblBlockIdx b) → ℝ := fun _ ↦ 1

/-- Standard multivariate Gaussian law $\bigotimes_{u} \mathcal{N}(0, 1)$ on the $5$-dimensional
two-block latent space. -/
noncomputable def stroblLatentLaw : Measure ((Σ b : Fin 2, stroblBlockIdx b) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance instIsProbabilityMeasureStroblLatentLaw : IsProbabilityMeasure stroblLatentLaw := by
  rw [stroblLatentLaw]; infer_instance

/-- Gaussian noise law $\mathcal{N}(0, 1/10)$ with $\mathrm{Var}(\varepsilon) = 1/10$. -/
noncomputable def stroblNoiseLaw : Measure ℝ := gaussianReal 0 (1 / 10 : ℝ≥0)

instance instIsProbabilityMeasureStroblNoiseLaw : IsProbabilityMeasure stroblNoiseLaw := by
  rw [stroblNoiseLaw]; infer_instance

/-- Concrete product sample space carrying two independent $5$-dimensional standard Gaussian latent
vectors $(Z, Z')$ and an independent $\mathcal{N}(0, 1/10)$ noise variable $\varepsilon$. -/
abbrev stroblSampleSpace : Type :=
  (((Σ b : Fin 2, stroblBlockIdx b) → ℝ) × ((Σ b : Fin 2, stroblBlockIdx b) → ℝ)) × ℝ

/-- Product probability measure $(\mu_Z \otimes \mu_Z) \otimes \mu_\varepsilon$ on
`stroblSampleSpace`. -/
noncomputable def stroblMeasure : Measure stroblSampleSpace :=
  (stroblLatentLaw.prod stroblLatentLaw).prod stroblNoiseLaw

instance instIsProbabilityMeasureStroblMeasure : IsProbabilityMeasure stroblMeasure := by
  rw [stroblMeasure]; infer_instance

/-- Primary latent vector $Z(\omega) = \omega_{1,1}$ on `stroblSampleSpace`. -/
def stroblZ : stroblSampleSpace → ((Σ b : Fin 2, stroblBlockIdx b) → ℝ) := fun ω ↦ ω.1.1

/-- Permuted-draw latent vector $Z'(\omega) = \omega_{1,2}$ on `stroblSampleSpace`. -/
def stroblZ' : stroblSampleSpace → ((Σ b : Fin 2, stroblBlockIdx b) → ℝ) := fun ω ↦ ω.1.2

/-- Additive Gaussian noise $\varepsilon(\omega) = \omega_2$ on `stroblSampleSpace`. -/
def stroblNoise : stroblSampleSpace → ℝ := Prod.snd

private lemma hasLaw_stroblZ : HasLaw stroblZ stroblLatentLaw stroblMeasure :=
  ((measurePreserving_fst (μ := stroblLatentLaw) (ν := stroblLatentLaw)).comp
    (measurePreserving_fst (μ := stroblLatentLaw.prod stroblLatentLaw)
      (ν := stroblNoiseLaw))).hasLaw

private lemma hasLaw_stroblZ' : HasLaw stroblZ' stroblLatentLaw stroblMeasure :=
  ((measurePreserving_snd (μ := stroblLatentLaw) (ν := stroblLatentLaw)).comp
    (measurePreserving_fst (μ := stroblLatentLaw.prod stroblLatentLaw)
      (ν := stroblNoiseLaw))).hasLaw

private lemma hasLaw_stroblNoise : HasLaw stroblNoise stroblNoiseLaw stroblMeasure :=
  (measurePreserving_snd (μ := stroblLatentLaw.prod stroblLatentLaw) (ν := stroblNoiseLaw)).hasLaw

instance instIsStandardLatentVectorStroblZ : IsStandardLatentVector stroblZ stroblMeasure :=
  IsStandardLatentVector.of_hasLaw_gaussianPi hasLaw_stroblZ

instance instIsStandardLatentVectorStroblZ' : IsStandardLatentVector stroblZ' stroblMeasure :=
  IsStandardLatentVector.of_hasLaw_gaussianPi hasLaw_stroblZ'

private lemma stroblDelta_mem_Ico (b : Fin 2) : stroblDelta b ∈ Set.Ico (0 : ℝ) 1 := by
  fin_cases b <;> norm_num [stroblDelta]

private lemma stroblZ_indep_stroblZ' : stroblZ ⟂ᵢ[stroblMeasure] stroblZ' := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hasLaw_stroblZ.aemeasurable
      hasLaw_stroblZ'.aemeasurable, hasLaw_stroblZ.map_eq, hasLaw_stroblZ'.map_eq]
  exact (measurePreserving_fst (μ := stroblLatentLaw.prod stroblLatentLaw)
    (ν := stroblNoiseLaw)).map_eq

private lemma stroblZ_indep_stroblNoise : stroblZ ⟂ᵢ[stroblMeasure] stroblNoise :=
  indepFun_prod (X := Prod.fst) (Y := id) measurable_fst measurable_id

private lemma stroblZ'_indep_stroblNoise : stroblZ' ⟂ᵢ[stroblMeasure] stroblNoise :=
  indepFun_prod (X := Prod.snd) (Y := id) measurable_snd measurable_id

private lemma memLp_two_stroblNoise : MemLp stroblNoise 2 stroblMeasure :=
  hasLaw_stroblNoise.memLp (memLp_id_gaussianReal 2)

private lemma integral_stroblNoise_eq_zero : ∫ ω, stroblNoise ω ∂stroblMeasure = 0 := by
  rw [hasLaw_stroblNoise.integral_eq, stroblNoiseLaw, integral_id_gaussianReal]

/-- Error variance $\mathrm{Var}(\varepsilon) = 1/10$ on `stroblMeasure`. -/
theorem variance_stroblNoise : variance stroblNoise stroblMeasure = 1 / 10 := by
  rw [hasLaw_stroblNoise.variance_eq, stroblNoiseLaw, variance_id_gaussianReal]; norm_num

/-- Concrete non-vacuity witness on a genuine product Gaussian probability space with $K = 2$
blocks (`κ 0 = Fin 3` with $\Delta_0 = 1/2$, and Strobl independent block `κ 1 = Fin 2` with
$\Delta_1 = 0$), $\mathrm{Var}(\varepsilon) = 1/10$, and $\beta = \mathbf{1}$: simultaneously
verifies $\mathrm{Var}(\varepsilon) = 1/10$, zero cross-block and intra-block-1 covariances, and
exact block PaP and OLS-optimal block LOCO values ($\mathrm{PaP} = \sqrt{3}$ and
$\mathrm{LOCO} = \sqrt{4/11}$ on block $0$; $\mathrm{PaP} = \sqrt{2}$ and $\mathrm{LOCO} = 1$ on
block $1$). -/
theorem two_block_strobl_gaussian_witness (i₀ : stroblBlockIdx 0) (i₁ : stroblBlockIdx 1) :
    variance stroblNoise stroblMeasure = 1 / 10 ∧
    (∀ u : Σ b : Fin 2, stroblBlockIdx b, u ≠ ⟨1, i₁⟩ →
      covariance (fun ω ↦ blockLatentPredictors stroblZ stroblDelta ω ⟨1, i₁⟩)
        (fun ω ↦ blockLatentPredictors stroblZ stroblDelta ω u) stroblMeasure = 0) ∧
    popPapImportance (fun x ↦ x ⬝ᵥ stroblBeta) (blockLatentPredictors stroblZ stroblDelta)
        ⟨0, i₀⟩ (fun ω ↦ blockLatentPredictors stroblZ' stroblDelta ω ⟨0, i₀⟩)
        (blockLatentResponse stroblZ stroblDelta stroblBeta stroblNoise) stroblMeasure = √3 ∧
    popPapImportance (fun x ↦ x ⬝ᵥ stroblBeta) (blockLatentPredictors stroblZ stroblDelta)
        ⟨1, i₁⟩ (fun ω ↦ blockLatentPredictors stroblZ' stroblDelta ω ⟨1, i₁⟩)
        (blockLatentResponse stroblZ stroblDelta stroblBeta stroblNoise) stroblMeasure = √2 ∧
    popLocoImportance (fun x ↦ x ⬝ᵥ stroblBeta)
        (fun x ↦ x ⬝ᵥ blockRetrainedCoeffs stroblBeta 0 i₀
          (absorptionCoeff (Fintype.card (stroblBlockIdx 0)) (stroblDelta 0)))
        (blockLatentPredictors stroblZ stroblDelta)
        (blockLatentResponse stroblZ stroblDelta stroblBeta stroblNoise) stroblMeasure =
      √(4 / 11) ∧
    popLocoImportance (fun x ↦ x ⬝ᵥ stroblBeta)
        (fun x ↦ x ⬝ᵥ blockRetrainedCoeffs stroblBeta 1 i₁
          (absorptionCoeff (Fintype.card (stroblBlockIdx 1)) (stroblDelta 1)))
        (blockLatentPredictors stroblZ stroblDelta)
        (blockLatentResponse stroblZ stroblDelta stroblBeta stroblNoise) stroblMeasure = 1 := by
  have hcard0 : Fintype.card (stroblBlockIdx 0) = 3 := by decide
  have hΔ0 : stroblDelta 0 = 1 / 2 := rfl
  have hΔ1 : stroblDelta 1 = 0 := by simp [stroblDelta]
  refine ⟨variance_stroblNoise, fun u hu ↦
    covariance_blockLatentPredictors_of_delta_eq_zero hΔ1 i₁ hu, ?_, ?_, ?_, ?_⟩
  · rw [popPapImportance_blockLatentPredictors_eq_abs stroblDelta 0 i₀ rfl memLp_two_stroblNoise
      integral_stroblNoise_eq_zero stroblZ_indep_stroblZ' stroblZ_indep_stroblNoise
      stroblZ'_indep_stroblNoise, hcard0, hΔ0]
    simp only [stroblBeta, abs_one, one_mul, Nat.cast_ofNat]; congr 1; norm_num
  · rw [popPapImportance_blockLatentPredictors_of_delta_eq_zero 1 i₁ hΔ1 rfl memLp_two_stroblNoise
      integral_stroblNoise_eq_zero stroblZ_indep_stroblZ' stroblZ_indep_stroblNoise
      stroblZ'_indep_stroblNoise]; simp [stroblBeta]
  · rw [popLocoImportance_blockLatentPredictors_eq_simplified 0 i₀ (stroblDelta_mem_Ico 0) rfl rfl
      memLp_two_stroblNoise integral_stroblNoise_eq_zero stroblZ_indep_stroblNoise, hcard0, hΔ0,
      absorptionCoeff_def, absorptionDenom_def]
    simp only [stroblBeta, abs_one, one_mul, Nat.cast_ofNat]
    have hnum : (1 - (1 / 2 : ℝ)) = √((1 / 4 : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hnum, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; congr 1; norm_num
  · have hc1 : absorptionCoeff (Fintype.card (stroblBlockIdx 1)) (stroblDelta 1) = 0 := by
      rw [hΔ1, absorptionCoeff_zero]
    exact (popLocoImportance_blockLatentPredictors_of_delta_eq_zero 1 i₁ hΔ1 hc1 rfl
      memLp_two_stroblNoise integral_stroblNoise_eq_zero stroblZ_indep_stroblNoise).trans
      (by simp [stroblBeta])

end TwoBlockStroblGaussianWitness

end Papers.arxiv_2510_00557
