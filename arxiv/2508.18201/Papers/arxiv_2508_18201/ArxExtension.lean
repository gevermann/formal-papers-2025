module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-i.i.d. $\mathrm{ARX}(n_a, n_b)$ Compression and Asymptotic Transfer

This module formalizes Section 3.4 (`Discussion on the Non i.i.d. Case`) of Braghadeesh
Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach:
Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **$\mathrm{ARX}(n_a, n_b)$ Regressor Design and Least-Squares Compression**:
   `arxRegressorVec`, `arxRegressorVec_lags_le_of_max_le`, `arxDesignMatrix`,
   `arxDesignMatrix_lags_valid`, `arxResponseVec`, `arxLeastSquaresObjective`,
   `arxFirstStageCompression` bridged to `ProbabilityTheory.multipleOlsEstimate`, normal-equation
   optimality (`isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression`), exact noiseless
   recovery (`arxFirstStageCompression_eq_of_arxModel`), and full-rank witness
   `arx_one_one_full_rank_witness`.
2. **Non-i.i.d. Second-Stage Consistency and Asymptotic Normality Transfer**:
   `arxTsSecondStageMap`, `tendsto_arxTsEstimator_ae`, `hasFDerivAt_arxTsSecondStageMap`,
   `arxTsAsymptoticVariance`, `tendstoInDistribution_arxTsEstimator`, and
   `tendstoInDistribution_arxTsEstimator_id`.

## Main declarations

- `Papers.«arxiv-2508.18201».arxRegressorVec`, `Papers.«arxiv-2508.18201».arxDesignMatrix`,
  `Papers.«arxiv-2508.18201».arxDesignMatrix_lags_valid`,
  `Papers.«arxiv-2508.18201».arxLeastSquaresObjective`,
  `Papers.«arxiv-2508.18201».arxFirstStageCompression`,
  `Papers.«arxiv-2508.18201».isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression`,
  `Papers.«arxiv-2508.18201».arx_one_one_full_rank_witness`
- `Papers.«arxiv-2508.18201».arxTsSecondStageMap`,
  `Papers.«arxiv-2508.18201».tendsto_arxTsEstimator_ae`,
  `Papers.«arxiv-2508.18201».arxTsAsymptoticVariance`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_arxTsEstimator`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_arxTsEstimator_id`

## Source correspondence

- Section 3.4 (`\label{subsec: discussion non iid}`, `main_rough.tex` lines 1215–1251):
  `arxRegressorVec`, `arxDesignMatrix`, `arxLeastSquaresObjective`, `arxFirstStageCompression`,
  `isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression`, `tendsto_arxTsEstimator_ae`,
  `tendstoInDistribution_arxTsEstimator`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2508_18201

/-! ### 1. Non-i.i.d. Case: $\mathrm{ARX}(n_a, n_b)$ Least-Squares Compression & Transfer -/

section NonIIDArxModel

/-- Lagged input-output regressor vector
$\boldsymbol{\phi}_t = (y_{t-1}, \ldots, y_{t-n_a}, u_{t-1}, \ldots, u_{t-n_b})^\top$ of an
$\mathrm{ARX}(n_a, n_b)$ model at time index $t \in \mathbb{N}$, indexed over
`Fin n_a ⊕ Fin n_b`. -/
def arxRegressorVec (n_a n_b : ℕ) (u y : ℕ → ℝ) (t : ℕ) : Fin n_a ⊕ Fin n_b → ℝ :=
  Sum.elim (fun i : Fin n_a ↦ y (t - (i.val + 1))) (fun j : Fin n_b ↦ u (t - (j.val + 1)))

lemma arxRegressorVec_def (n_a n_b : ℕ) (u y : ℕ → ℝ) (t : ℕ) :
    arxRegressorVec n_a n_b u y t =
      Sum.elim (fun i : Fin n_a ↦ y (t - (i.val + 1)))
        (fun j : Fin n_b ↦ u (t - (j.val + 1))) := rfl

@[simp, grind =]
lemma arxRegressorVec_inl (n_a n_b : ℕ) (u y : ℕ → ℝ) (t : ℕ) (i : Fin n_a) :
    arxRegressorVec n_a n_b u y t (Sum.inl i) = y (t - (i.val + 1)) := rfl

@[simp, grind =]
lemma arxRegressorVec_inr (n_a n_b : ℕ) (u y : ℕ → ℝ) (t : ℕ) (j : Fin n_b) :
    arxRegressorVec n_a n_b u y t (Sum.inr j) = u (t - (j.val + 1)) := rfl

/-- When $\max(n_a, n_b) \le t$, every output lag $i.1 + 1$ ($i \in \mathrm{Fin}\ n_a$) and input
lag $j.1 + 1$ ($j \in \mathrm{Fin}\ n_b$) is at most $t$ (zero $\mathbb{N}$-subtraction
underflow). -/
lemma arxRegressorVec_lags_le_of_max_le {n_a n_b t : ℕ} (ht : max n_a n_b ≤ t) :
    (∀ i : Fin n_a, i.val + 1 ≤ t) ∧ (∀ j : Fin n_b, j.val + 1 ≤ t) :=
  ⟨fun i ↦ (Nat.succ_le_of_lt i.isLt).trans ((le_max_left n_a n_b).trans ht),
   fun j ↦ (Nat.succ_le_of_lt j.isLt).trans ((le_max_right n_a n_b).trans ht)⟩

/-- The $\mathrm{ARX}(n_a, n_b)$ design matrix $\Phi \in \mathbb{R}^{M \times (n_a + n_b)}$ over
$M$ active regression equations $t = n_a + 1 + s$ ($s \in \mathrm{Fin}\ M$). -/
def arxDesignMatrix (n_a n_b M : ℕ) (u y : ℕ → ℝ) : Matrix (Fin M) (Fin n_a ⊕ Fin n_b) ℝ :=
  fun s ↦ arxRegressorVec n_a n_b u y (n_a + 1 + s.val)

lemma arxDesignMatrix_def (n_a n_b M : ℕ) (u y : ℕ → ℝ) :
    arxDesignMatrix n_a n_b M u y = fun s ↦ arxRegressorVec n_a n_b u y (n_a + 1 + s.val) := rfl

@[simp, grind =]
lemma arxDesignMatrix_apply (n_a n_b M : ℕ) (u y : ℕ → ℝ) (s : Fin M) (k : Fin n_a ⊕ Fin n_b) :
    arxDesignMatrix n_a n_b M u y s k = arxRegressorVec n_a n_b u y (n_a + 1 + s.val) k := rfl

/-- When $n_b \le n_a + 1$, every regression equation $t = n_a + 1 + s$ ($s \in \mathrm{Fin}\ M$)
in `arxDesignMatrix n_a n_b M u y` satisfies $i.1 + 1 \le t$ and $j.1 + 1 \le t$ for all output
and input lags, ensuring zero $\mathbb{N}$-subtraction truncation. -/
theorem arxDesignMatrix_lags_valid {n_a n_b : ℕ} (hnb : n_b ≤ n_a + 1) (M : ℕ) (s : Fin M) :
    (∀ i : Fin n_a, i.val + 1 ≤ n_a + 1 + s.val) ∧
    (∀ j : Fin n_b, j.val + 1 ≤ n_a + 1 + s.val) :=
  ⟨fun i ↦ by omega, fun j ↦ by omega⟩

/-- The $\mathrm{ARX}(n_a, n_b)$ target response vector
$(y_{n_a+1}, \ldots, y_{n_a+M})^\top \in \mathbb{R}^M$ over $M$ active sample times. -/
def arxResponseVec (n_a M : ℕ) (y : ℕ → ℝ) : Fin M → ℝ := fun s ↦ y (n_a + 1 + s.val)

lemma arxResponseVec_def (n_a M : ℕ) (y : ℕ → ℝ) :
    arxResponseVec n_a M y = fun s ↦ y (n_a + 1 + s.val) := rfl

@[simp, grind =]
lemma arxResponseVec_apply (n_a M : ℕ) (y : ℕ → ℝ) (s : Fin M) :
    arxResponseVec n_a M y s = y (n_a + 1 + s.val) := rfl

/-- The $\mathrm{ARX}(n_a, n_b)$ sum-of-squared-errors objective
$\sum_{s \in \mathrm{Fin}\ M} (y_{n_a+1+s} - \boldsymbol{\phi}_{n_a+1+s}^\top \boldsymbol{\xi})^2$,
defined via `ProbabilityTheory.olsObjective`. -/
def arxLeastSquaresObjective (n_a n_b M : ℕ) (u y : ℕ → ℝ) (ξ : Fin n_a ⊕ Fin n_b → ℝ) : ℝ :=
  ProbabilityTheory.olsObjective (arxDesignMatrix n_a n_b M u y) (arxResponseVec n_a M y) ξ

lemma arxLeastSquaresObjective_def (n_a n_b M : ℕ) (u y : ℕ → ℝ) (ξ : Fin n_a ⊕ Fin n_b → ℝ) :
    arxLeastSquaresObjective n_a n_b M u y ξ =
      ProbabilityTheory.olsObjective (arxDesignMatrix n_a n_b M u y)
        (arxResponseVec n_a M y) ξ := rfl

@[simp, grind =]
lemma arxLeastSquaresObjective_apply (n_a n_b M : ℕ) (u y : ℕ → ℝ) (ξ : Fin n_a ⊕ Fin n_b → ℝ) :
    arxLeastSquaresObjective n_a n_b M u y ξ =
      ∑ s : Fin M,
        (y (n_a + 1 + s.val) - arxRegressorVec n_a n_b u y (n_a + 1 + s.val) ⬝ᵥ ξ) ^ 2 := rfl

/-- Unconditional nonnegativity of the $\mathrm{ARX}(n_a, n_b)$ sum-of-squared-errors objective. -/
lemma arxLeastSquaresObjective_nonneg (n_a n_b M : ℕ) (u y : ℕ → ℝ) (ξ : Fin n_a ⊕ Fin n_b → ℝ) :
    0 ≤ arxLeastSquaresObjective n_a n_b M u y ξ :=
  ProbabilityTheory.olsObjective_nonneg (arxDesignMatrix n_a n_b M u y) (arxResponseVec n_a M y) ξ

/-- Closed-form $\mathrm{ARX}(n_a, n_b)$ first-stage least-squares compression map
$h_N^{\mathrm{ARX}}(\boldsymbol{z}_N) = (\Phi^\top \Phi)^{-1} \Phi^\top \boldsymbol{y}$, defined
via `ProbabilityTheory.multipleOlsEstimate`. -/
noncomputable def arxFirstStageCompression (n_a n_b M : ℕ) (u y : ℕ → ℝ) : Fin n_a ⊕ Fin n_b → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (arxDesignMatrix n_a n_b M u y) (arxResponseVec n_a M y)

lemma arxFirstStageCompression_def (n_a n_b M : ℕ) (u y : ℕ → ℝ) :
    arxFirstStageCompression n_a n_b M u y =
      ProbabilityTheory.multipleOlsEstimate (arxDesignMatrix n_a n_b M u y)
        (arxResponseVec n_a M y) := rfl

@[simp, grind =]
lemma arxFirstStageCompression_apply (n_a n_b M : ℕ) (u y : ℕ → ℝ) (k : Fin n_a ⊕ Fin n_b) :
    arxFirstStageCompression n_a n_b M u y k =
      ((ProbabilityTheory.gramMatrix (arxDesignMatrix n_a n_b M u y))⁻¹ *ᵥ
        ((arxDesignMatrix n_a n_b M u y)ᵀ *ᵥ arxResponseVec n_a M y)) k := rfl

/-- The ARX empirical Gram matrix $\Phi^\top \Phi$ is positive definite if and only if the ARX
design matrix has full column rank (`Function.Injective (arxDesignMatrix n_a n_b M u y).mulVec`,
finite-sample persistent excitation of order $n_a + n_b$). -/
theorem posDef_gramMatrix_arxDesignMatrix_iff (n_a n_b M : ℕ) (u y : ℕ → ℝ) :
    (ProbabilityTheory.gramMatrix (arxDesignMatrix n_a n_b M u y)).PosDef ↔
      Function.Injective (arxDesignMatrix n_a n_b M u y).mulVec :=
  ProbabilityTheory.posDef_gramMatrix_iff_injective (arxDesignMatrix n_a n_b M u y)

/-- Under finite-sample persistent excitation (`Function.Injective` of `.mulVec`), the ARX
first-stage compression vector satisfies the normal equations
$(\Phi^\top \Phi) h_N^{\mathrm{ARX}}(\boldsymbol{z}_N) = \Phi^\top \boldsymbol{y}$. -/
theorem gramMatrix_mulVec_arxFirstStageCompression {n_a n_b M : ℕ} {u y : ℕ → ℝ}
    (hPE : Function.Injective (arxDesignMatrix n_a n_b M u y).mulVec) :
    ProbabilityTheory.gramMatrix (arxDesignMatrix n_a n_b M u y) *ᵥ
        arxFirstStageCompression n_a n_b M u y =
      (arxDesignMatrix n_a n_b M u y)ᵀ *ᵥ arxResponseVec n_a M y :=
  ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (arxDesignMatrix n_a n_b M u y)).mpr hPE) (arxResponseVec n_a M y)

/-- Under finite-sample persistent excitation (`Function.Injective` of `.mulVec`), a parameter
vector $\boldsymbol{\xi}$ globally minimizes `arxLeastSquaresObjective` on `Set.univ` if and only
if $\boldsymbol{\xi} = \mathrm{arxFirstStageCompression}\ n_a\ n_b\ M\ u\ y$. -/
theorem isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression
    {n_a n_b M : ℕ} {u y : ℕ → ℝ}
    (hPE : Function.Injective (arxDesignMatrix n_a n_b M u y).mulVec)
    (ξ : Fin n_a ⊕ Fin n_b → ℝ) :
    IsMinOn (arxLeastSquaresObjective n_a n_b M u y) Set.univ ξ ↔
      ξ = arxFirstStageCompression n_a n_b M u y :=
  ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (arxDesignMatrix n_a n_b M u y)).mpr hPE) (arxResponseVec n_a M y) ξ

/-- Exact noiseless parameter recovery for the $\mathrm{ARX}(n_a, n_b)$ least-squares compression
map under finite-sample persistent excitation. -/
theorem arxFirstStageCompression_eq_of_arxModel {n_a n_b M : ℕ} {u y : ℕ → ℝ}
    (hPE : Function.Injective (arxDesignMatrix n_a n_b M u y).mulVec)
    (ξ₀ : Fin n_a ⊕ Fin n_b → ℝ)
    (hy : ∀ s : Fin M,
      y (n_a + 1 + s.val) = arxRegressorVec n_a n_b u y (n_a + 1 + s.val) ⬝ᵥ ξ₀) :
    arxFirstStageCompression n_a n_b M u y = ξ₀ := by
  have hy_vec : arxResponseVec n_a M y = arxDesignMatrix n_a n_b M u y *ᵥ ξ₀ := funext hy
  rw [arxFirstStageCompression_def, hy_vec]
  exact ProbabilityTheory.multipleOlsEstimate_mulVec
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (arxDesignMatrix n_a n_b M u y)).mpr hPE) ξ₀

/-- Concrete non-vacuity witness for the $\mathrm{ARX}(1, 1)$ least-squares compression model over
$M = 2$ time steps: exhibits input-output sequences $u, y : \mathbb{N} \to \mathbb{R}$ and a
nonzero parameter vector $\boldsymbol{\xi}_0$ such that the $\mathrm{ARX}(1, 1)$ design matrix has
full column rank and `arxFirstStageCompression 1 1 2 u y` uniquely minimizes the least-squares
objective and recovers $\boldsymbol{\xi}_0$. -/
theorem arx_one_one_full_rank_witness :
    ∃ (u y : ℕ → ℝ) (ξ₀ : Fin 1 ⊕ Fin 1 → ℝ),
      ξ₀ ≠ 0 ∧ Function.Injective (arxDesignMatrix 1 1 2 u y).mulVec ∧
      arxFirstStageCompression 1 1 2 u y = ξ₀ ∧
      ∀ ξ : Fin 1 ⊕ Fin 1 → ℝ,
        IsMinOn (arxLeastSquaresObjective 1 1 2 u y) Set.univ ξ ↔ ξ = ξ₀ := by
  let u : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 0
  let ξ₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)
  let y : ℕ → ℝ := fun t ↦ if t = 1 then 1 else if t = 2 then 5 else 10
  have hξ₀_ne : ξ₀ ≠ 0 := fun h ↦ by
    have h0 : ξ₀ (Sum.inl 0) = 0 := congrFun h (Sum.inl 0); norm_num [ξ₀] at h0
  have hinj : Function.Injective (arxDesignMatrix 1 1 2 u y).mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      arxDesignMatrix_apply, arxRegressorVec_inl, arxRegressorVec_inr, Fin.val_zero,
      Fin.val_one] at h0 h1
    norm_num [u, y] at h0 h1
    ext k; rcases k with i | j
    · rw [Subsingleton.elim i 0]; linarith
    · rw [Subsingleton.elim j 0]; linarith
  have hy : ∀ s : Fin 2,
      y (1 + 1 + s.val) = arxRegressorVec 1 1 u y (1 + 1 + s.val) ⬝ᵥ ξ₀ := fun s ↦ by
    fin_cases s <;> simp [dotProduct, Fintype.sum_sum_type, u, y, ξ₀] <;> norm_num
  have hrec : arxFirstStageCompression 1 1 2 u y = ξ₀ :=
    arxFirstStageCompression_eq_of_arxModel hinj ξ₀ hy
  refine ⟨u, y, ξ₀, hξ₀_ne, hinj, hrec, fun ξ ↦ ?_⟩
  rw [isMinOn_arxLeastSquaresObjective_iff_eq_arxFirstStageCompression hinj ξ, hrec]

end NonIIDArxModel

section NonIIDArxAsymptoticTransfer

variable {ι p : Type*} [Fintype p]

/-- Second-stage linear-in-features evaluation map
$g(\boldsymbol{\xi}) = \langle \bar{\boldsymbol{\beta}}, \boldsymbol{J}(\boldsymbol{\xi}) \rangle$
mapping a first-stage summary statistic $\boldsymbol{\xi} \in \mathbb{R}^\iota$ to a scalar
parameter estimate. -/
noncomputable def arxTsSecondStageMap (β_bar : EuclideanSpace ℝ p)
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p) (ξ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪β_bar, J ξ⟫

lemma arxTsSecondStageMap_def (β_bar : EuclideanSpace ℝ p)
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p) (ξ : EuclideanSpace ℝ ι) :
    arxTsSecondStageMap β_bar J ξ = ⟪β_bar, J ξ⟫ := rfl

@[simp, grind =]
lemma arxTsSecondStageMap_apply (β_bar : EuclideanSpace ℝ p)
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p) (ξ : EuclideanSpace ℝ ι) :
    arxTsSecondStageMap β_bar J ξ = ⟪β_bar, J ξ⟫ := rfl

/-- **Non-i.i.d. ARX Two-Stage Strong Consistency Transfer**: if the first-stage ARX estimator
$h_N(\boldsymbol{z}_N^{(0)})$ converges almost surely to $(\boldsymbol{\xi}^{(0)})^\ast$, the
second-stage feature map $\boldsymbol{J}$ is continuous at $(\boldsymbol{\xi}^{(0)})^\ast$, and
$\langle \bar{\boldsymbol{\beta}}, \boldsymbol{J}((\boldsymbol{\xi}^{(0)})^\ast) \rangle =
\theta_0$, then $\langle \bar{\boldsymbol{\beta}}, \boldsymbol{J}(h_N(\boldsymbol{z}_N^{(0)}))
\rangle$ converges almost surely to $\theta_0$. -/
theorem tendsto_arxTsEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_arx : ℕ → Ω → EuclideanSpace ℝ ι} {ξ_star : EuclideanSpace ℝ ι}
    {β_bar : EuclideanSpace ℝ p} {J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p} {θ₀ : ℝ}
    (h_conv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ h_arx N ω) atTop (𝓝 ξ_star))
    (hJ_cont : ContinuousAt J ξ_star)
    (h_ident : arxTsSecondStageMap β_bar J ξ_star = θ₀) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ arxTsSecondStageMap β_bar J (h_arx N ω)) atTop (𝓝 θ₀) := by
  have hg_cont : ContinuousAt (arxTsSecondStageMap β_bar J) ξ_star :=
    continuousAt_const.inner hJ_cont
  filter_upwards [h_conv] with ω hω
  rw [← h_ident]
  exact hg_cont.tendsto.comp hω

variable [Fintype ι] [DecidableEq ι]

/-- Fréchet derivative of `arxTsSecondStageMap β_bar J`: if $\boldsymbol{J}$ has Jacobian matrix
$D \in \mathbb{R}^{p \times \iota}$ at $\boldsymbol{\xi}^\ast$, then `arxTsSecondStageMap β_bar J`
has gradient $D^\top \bar{\boldsymbol{\beta}}$ at $\boldsymbol{\xi}^\ast$. -/
theorem hasFDerivAt_arxTsSecondStageMap (β_bar : EuclideanSpace ℝ p)
    {J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p} {D : Matrix p ι ℝ}
    {ξ_star : EuclideanSpace ℝ ι}
    (hJ : HasFDerivAt J (LinearMap.toContinuousLinearMap D.toEuclideanLin) ξ_star) :
    HasFDerivAt (arxTsSecondStageMap β_bar J)
      (innerSL ℝ (toLp 2 (Dᵀ *ᵥ β_bar.ofLp))) ξ_star := by
  have hcomp : HasFDerivAt (fun ξ ↦ innerSL ℝ β_bar (J ξ))
      ((innerSL ℝ β_bar).comp (LinearMap.toContinuousLinearMap D.toEuclideanLin)) ξ_star :=
    (innerSL ℝ β_bar).hasFDerivAt.comp ξ_star hJ
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  change (D *ᵥ v.ofLp) ⬝ᵥ β_bar.ofLp = v.ofLp ⬝ᵥ (Dᵀ *ᵥ β_bar.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Asymptotic variance
$\Sigma_{\mathrm{TS}}^{\mathrm{ARX}} = \sigma^2 \bar{\boldsymbol{\beta}}^\top D \Gamma^{-1} D^\top
\bar{\boldsymbol{\beta}}$ of the non-i.i.d. ARX two-stage estimator. -/
noncomputable def arxTsAsymptoticVariance (σ : ℝ) (Γ : Matrix ι ι ℝ)
    (D : Matrix p ι ℝ) (β_bar : EuclideanSpace ℝ p) : ℝ :=
  σ ^ 2 * (β_bar.ofLp ⬝ᵥ ((D * Γ⁻¹ * Dᵀ) *ᵥ β_bar.ofLp))

lemma arxTsAsymptoticVariance_def (σ : ℝ) (Γ : Matrix ι ι ℝ)
    (D : Matrix p ι ℝ) (β_bar : EuclideanSpace ℝ p) :
    arxTsAsymptoticVariance σ Γ D β_bar =
      σ ^ 2 * (β_bar.ofLp ⬝ᵥ ((D * Γ⁻¹ * Dᵀ) *ᵥ β_bar.ofLp)) := rfl

/-- The quadratic form of $\sigma^2 \Gamma^{-1}$ evaluated at $D^\top \bar{\boldsymbol{\beta}}$
coincides with `arxTsAsymptoticVariance σ Γ D β_bar`. -/
theorem arxTsAsymptoticVariance_eq (σ : ℝ) (Γ : Matrix ι ι ℝ)
    (D : Matrix p ι ℝ) (β_bar : EuclideanSpace ℝ p) :
    (Dᵀ *ᵥ β_bar.ofLp) ⬝ᵥ ((σ ^ 2 • Γ⁻¹) *ᵥ (Dᵀ *ᵥ β_bar.ofLp)) =
      arxTsAsymptoticVariance σ Γ D β_bar := by
  rw [arxTsAsymptoticVariance_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec β_bar.ofLp D, ← Matrix.mulVec_transpose]

/-- Nonnegativity of `arxTsAsymptoticVariance σ Γ D β_bar` whenever $\sigma^2 \Gamma^{-1}$ is
positive semidefinite. -/
lemma arxTsAsymptoticVariance_nonneg {σ : ℝ} {Γ : Matrix ι ι ℝ}
    (hS : (σ ^ 2 • Γ⁻¹).PosSemidef) (D : Matrix p ι ℝ) (β_bar : EuclideanSpace ℝ p) :
    0 ≤ arxTsAsymptoticVariance σ Γ D β_bar := by
  rw [← arxTsAsymptoticVariance_eq]
  exact hS.dotProduct_mulVec_nonneg (Dᵀ *ᵥ β_bar.ofLp)

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max b 0 ^ 2)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  calc
    b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (hN₀.trans (Nat.cast_le.mpr hN))

/-- **Non-i.i.d. ARX Two-Stage Asymptotic Normality Transfer**: if
$\sqrt{N}(h_N(\boldsymbol{z}_N^{(0)}) - (\boldsymbol{\xi}^{(0)})^\ast)$ converges in distribution
to $\mathcal{N}(\boldsymbol{0}, \sigma^2 \Gamma^{-1})$, the feature map $\boldsymbol{J}$ has
Fréchet derivative $D$ at $(\boldsymbol{\xi}^{(0)})^\ast$, and
$\langle \bar{\boldsymbol{\beta}}, \boldsymbol{J}((\boldsymbol{\xi}^{(0)})^\ast) \rangle =
\theta_0$, then $\sqrt{N}(\langle \bar{\boldsymbol{\beta}},
\boldsymbol{J}(h_N(\boldsymbol{z}_N^{(0)})) \rangle - \theta_0)$ converges in distribution to
$\mathcal{N}(0, \sigma^2 \bar{\boldsymbol{\beta}}^\top D \Gamma^{-1} D^\top
\bar{\boldsymbol{\beta}})$. -/
theorem tendstoInDistribution_arxTsEstimator
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {h_arx : (N : ℕ) → Ω N → EuclideanSpace ℝ ι}
    {ξ_star : EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {σ : ℝ} {Γ : Matrix ι ι ℝ} {D : Matrix p ι ℝ}
    {β_bar : EuclideanSpace ℝ p} {J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p}
    {θ₀ : ℝ} {W : Ω'' → ℝ}
    (hS : (σ ^ 2 • Γ⁻¹).PosSemidef)
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (h_arx N ω - ξ_star)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • Γ⁻¹)) P')
    (h_meas : ∀ N, AEMeasurable (fun ω ↦ arxTsSecondStageMap β_bar J (h_arx N ω)) (P N))
    (hJ_fderiv : HasFDerivAt J (LinearMap.toContinuousLinearMap D.toEuclideanLin) ξ_star)
    (h_ident : arxTsSecondStageMap β_bar J ξ_star = θ₀)
    (hW : HasLaw W
      (gaussianReal 0 ⟨arxTsAsymptoticVariance σ Γ D β_bar,
        arxTsAsymptoticVariance_nonneg hS D β_bar⟩) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (arxTsSecondStageMap β_bar J (h_arx N ω) - θ₀))
      atTop W P P'' := by
  let grad : EuclideanSpace ℝ ι := toLp 2 (Dᵀ *ᵥ β_bar.ofLp)
  have hW_grad : HasLaw W
      (gaussianReal 0 ⟨grad.ofLp ⬝ᵥ (σ ^ 2 • Γ⁻¹).mulVec grad.ofLp,
        hS.dotProduct_mulVec_nonneg grad.ofLp⟩) P'' := by
    have hvar : (⟨grad.ofLp ⬝ᵥ (σ ^ 2 • Γ⁻¹).mulVec grad.ofLp,
        hS.dotProduct_mulVec_nonneg grad.ofLp⟩ : ℝ≥0) =
      ⟨arxTsAsymptoticVariance σ Γ D β_bar,
        arxTsAsymptoticVariance_nonneg hS D β_bar⟩ :=
      Subtype.ext (arxTsAsymptoticVariance_eq σ Γ D β_bar)
    rwa [hvar]
  rw [← h_ident]
  exact ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    hS tendsto_sqrt_natCast_atTop h_clt hZ h_meas
    (hasFDerivAt_arxTsSecondStageMap β_bar hJ_fderiv) hW_grad

local instance instIsProbabilityMeasureGaussianRealMk (μ x : ℝ) (hx : 0 ≤ x) :
    IsProbabilityMeasure (gaussianReal μ ⟨x, hx⟩) :=
  instIsProbabilityMeasureGaussianReal μ ⟨x, hx⟩

/-- Canonical-measure specialization of `tendstoInDistribution_arxTsEstimator` targeting
`id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` under `multivariateGaussian 0 (σ ^ 2 • Γ⁻¹)` and
`id : ℝ → ℝ` under `gaussianReal 0 ⟨arxTsAsymptoticVariance σ Γ D β_bar, ...⟩`. -/
theorem tendstoInDistribution_arxTsEstimator_id
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {h_arx : (N : ℕ) → Ω N → EuclideanSpace ℝ ι}
    {ξ_star : EuclideanSpace ℝ ι} {σ : ℝ} {Γ : Matrix ι ι ℝ} {D : Matrix p ι ℝ}
    {β_bar : EuclideanSpace ℝ p} {J : EuclideanSpace ℝ ι → EuclideanSpace ℝ p} {θ₀ : ℝ}
    (hS : (σ ^ 2 • Γ⁻¹).PosSemidef)
    (h_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (h_arx N ω - ξ_star)) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P (multivariateGaussian 0 (σ ^ 2 • Γ⁻¹)))
    (h_meas : ∀ N, AEMeasurable (fun ω ↦ arxTsSecondStageMap β_bar J (h_arx N ω)) (P N))
    (hJ_fderiv : HasFDerivAt J (LinearMap.toContinuousLinearMap D.toEuclideanLin) ξ_star)
    (h_ident : arxTsSecondStageMap β_bar J ξ_star = θ₀) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (arxTsSecondStageMap β_bar J (h_arx N ω) - θ₀))
      atTop (id : ℝ → ℝ) P
      (gaussianReal 0 ⟨arxTsAsymptoticVariance σ Γ D β_bar,
        arxTsAsymptoticVariance_nonneg hS D β_bar⟩) :=
  tendstoInDistribution_arxTsEstimator hS h_clt HasLaw.id h_meas hJ_fderiv h_ident HasLaw.id

end NonIIDArxAsymptoticTransfer


end Papers.arxiv_2508_18201
