module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonsmoothOptimization.ExtendedWeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Problem Setup, Regularized Objectives, and Projected Variable Smoothing Iterates

Formalizes the variational setup, regularized composite objectives, stationarity distance, and
iterative schemes from Sections 2, 3, and 4 of López-Rivera, Pérez-Aros, and Vilches
(`arXiv:2502.00525`):

- **Weakly convex subdifferential and normal cone**: `weakSubdiff`, equivalence
  `weakSubdiff_eq_innerLimitingSubdiff` with `VariationalAnalysis.innerLimitingSubdiff`,
  subspace normal-cone characterization `normalCone_submodule_of_mem` (`N_V(x) = Vᗮ` for
  canonical `Optimization.normalCone`), and the stationarity residual `criticalityDist` measuring
  `d(-∇h(x), A* ∂g(prox_{μ g}(Ax)) + N_V(x))`.
- **Regularized composite objective**: `pvsMu`, `pvsLipConst`, `pvsGamma`, `regObj`, `regGrad`,
  differentiability (`hasGradientAt_regObj`) and Lipschitz continuity of `regGrad`
  (`hasLipschitzGrad_regObj`).
- **Algorithms 1 and 2**: `pvsSeq` (Projected Variable Smoothing),
  one-step projected gradient descent `regObj_succ_le`, and one-step parameter shift inequality
  `regObj_shift_le` / `regObj_shift_le_of_lipschitz`.

## Main declarations

- `Papers.arxiv_2502_00525.weakSubdiff`,
  `Papers.arxiv_2502_00525.normalCone_submodule_of_mem`,
  `Papers.arxiv_2502_00525.IsCriticalPoint`, `Papers.arxiv_2502_00525.criticalityDist`.
- `Papers.arxiv_2502_00525.pvsMu`, `Papers.arxiv_2502_00525.pvsMuNNReal`,
  `Papers.arxiv_2502_00525.pvsLipConst`, `Papers.arxiv_2502_00525.pvsGamma`,
  `Papers.arxiv_2502_00525.regObj`, `Papers.arxiv_2502_00525.regGrad`.
- `Papers.arxiv_2502_00525.pvsSeq`, `Papers.arxiv_2502_00525.regObj_succ_le`,
  `Papers.arxiv_2502_00525.regObj_shift_le`,
  `Papers.arxiv_2502_00525.regObj_shift_le_of_lipschitz`.

## Source correspondence

- Section 2: `\label{prob_w_conv}`,
  `\label{cons_L_k}`.
- Section 3: Algorithm 1, inequalities
  `\label{des_Fk}`, `\label{des_key_1}`.
- Section 4: Algorithm 2.

## Formalization Notes

- In Algorithm 2, the stopping check tests `‖∇F_{k+1}(x_{k+1})‖ ≤ ε` rather
  than `‖P_V ∇F_{k+1}(x_{k+1})‖ ≤ ε`; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2502_00525

open scoped InnerProductSpace RealInnerProductSpace NNReal Gradient
open Set Filter

public section

section SubdiffAndCriticality

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The weakly convex subdifferential `∂g(y) = ∂(g + (ρ/2)‖·‖²)(y) - ρ y` of a `ρ`-weakly
convex function `g : G → ℝ` (Section 2). -/
def weakSubdiff (ρ : ℝ) (g : G → ℝ) (y : G) : Set G :=
  {v : G | v + ρ • y ∈ TauCeti.subdifferential (innerₗ G)
    (fun z ↦ ((g z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y}

theorem weakSubdiff_def (ρ : ℝ) (g : G → ℝ) (y : G) :
    weakSubdiff ρ g y = {v : G | v + ρ • y ∈ TauCeti.subdifferential (innerₗ G)
      (fun z ↦ ((g z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y} := by
  rfl

@[simp]
theorem mem_weakSubdiff_iff {ρ : ℝ} {g : G → ℝ} {y v : G} :
    v ∈ weakSubdiff ρ g y ↔ v + ρ • y ∈ TauCeti.subdifferential (innerₗ G)
      (fun z ↦ ((g z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y := by
  rfl

/-- Agreement of `weakSubdiff ρ g y` with `VariationalAnalysis.innerLimitingSubdiff` for
`ρ`-weakly convex `g : G → ℝ`. -/
theorem weakSubdiff_eq_innerLimitingSubdiff [CompleteSpace G] {ρ : ℝ} {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (y : G) :
    weakSubdiff ρ g y = VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) y := by
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun z ↦ (g z : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  ext v
  rw [mem_weakSubdiff_iff,
    NonsmoothOptimization.mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq
      (fun _ ↦ EReal.coe_ne_bot _) hwcE]
  simp only [EReal.coe_add]

/-- Characterization of the canonical normal cone `Optimization.normalCone` of a vector
subspace `V ≤ H`: `v ∈ N_V(x)` if and only if `x ∈ V` and `v ∈ Vᗮ`. -/
theorem mem_normalCone_submodule_iff {V : Submodule ℝ H} {x v : H} :
    v ∈ Optimization.normalCone (V : Set H) x ↔ x ∈ V ∧ v ∈ Vᗮ := by
  rw [Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, (Submodule.mem_orthogonal' V v).2 fun w hw ↦ ?_⟩
    have hpos : ⟪v, w⟫ ≤ 0 := by
      have h := hle (x + w) (V.add_mem hx hw)
      rwa [add_sub_cancel_left] at h
    have hneg : ⟪v, -w⟫ ≤ 0 := by
      have h := hle (x - w) (V.sub_mem hx hw)
      have hsub : x - w - x = -w := by abel
      rwa [hsub] at h
    rw [inner_neg_right] at hneg
    linarith
  · rintro ⟨hx, hv⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h0 : ⟪v, y - x⟫ = 0 := (Submodule.mem_orthogonal' V v).1 hv (y - x) (V.sub_mem hy hx)
    exact h0.le

/-- For `x ∈ V`, the canonical normal cone `Optimization.normalCone (V : Set H) x` equals `Vᗮ`
(Section 3). -/
theorem normalCone_submodule_of_mem {V : Submodule ℝ H} {x : H} (hx : x ∈ V) :
    Optimization.normalCone (V : Set H) x = (Vᗮ : Set H) := by
  ext v
  change v ∈ Optimization.normalCone (V : Set H) x ↔ v ∈ Vᗮ
  rw [mem_normalCone_submodule_iff]
  exact and_iff_right hx

section Complete

variable [CompleteSpace H] [CompleteSpace G]

/-- Stationarity condition `0 ∈ ∇h(x) + A* ∂g(Ax) + N_V(x)` for problem `\eqref{prob_w_conv}`. -/
def IsCriticalPoint (V : Submodule ℝ H) (gradH : H → H)
    (A : H →L[ℝ] G) (ρ : ℝ) (g : G → ℝ) (x : H) : Prop :=
  0 ∈ {w : H | ∃ u ∈ weakSubdiff ρ g (A x), ∃ n ∈ Optimization.normalCone (V : Set H) x,
    w = gradH x + ContinuousLinearMap.adjoint A u + n}

theorem isCriticalPoint_def (V : Submodule ℝ H) (gradH : H → H)
    (A : H →L[ℝ] G) (ρ : ℝ) (g : G → ℝ) (x : H) :
    IsCriticalPoint V gradH A ρ g x =
      (0 ∈ {w : H | ∃ u ∈ weakSubdiff ρ g (A x), ∃ n ∈ Optimization.normalCone (V : Set H) x,
        w = gradH x + ContinuousLinearMap.adjoint A u + n}) := by
  rfl

/-- Distance `d(-∇h(x), A* ∂g(prox_{μ g}(Ax)) + N_V(x))` appearing in the approximate
stationarity bounds of Theorems 3.1, 3.2, and 4.1. -/
noncomputable def criticalityDist (V : Submodule ℝ H)
    (gradH : H → H) (A : H →L[ℝ] G) (ρ : ℝ) (g : G → ℝ) (μ : ℝ≥0) (x : H) : ℝ :=
  Metric.infDist (-gradH x)
    {w : H | ∃ u ∈ weakSubdiff ρ g (TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ (A x)),
      ∃ n ∈ Optimization.normalCone (V : Set H) x, w = ContinuousLinearMap.adjoint A u + n}

theorem criticalityDist_def (V : Submodule ℝ H) (gradH : H → H)
    (A : H →L[ℝ] G) (ρ : ℝ) (g : G → ℝ) (μ : ℝ≥0) (x : H) :
    criticalityDist V gradH A ρ g μ x =
      Metric.infDist (-gradH x)
        {w : H | ∃ u ∈ weakSubdiff ρ g (TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ (A x)),
          ∃ n ∈ Optimization.normalCone (V : Set H) x,
            w = ContinuousLinearMap.adjoint A u + n} := by
  rfl

end Complete

/-- Inequality `\label{des_cono_proj}`: for `x ∈ V` (`[V.HasOrthogonalProjection]`) and `z : H`,
`d(-z, N_V(x)) ≤ ‖P_V z‖`. -/
theorem infDist_neg_normalCone_submodule_le {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {x : H} (hx : x ∈ V) (z : H) :
    Metric.infDist (-z) (Optimization.normalCone (V : Set H) x) ≤ ‖V.starProjection z‖ := by
  rw [normalCone_submodule_of_mem hx]
  have horth : -z + V.starProjection z ∈ (Vᗮ : Set H) := by
    have h : -(z - V.starProjection z) ∈ Vᗮ :=
      Submodule.neg_mem Vᗮ (V.sub_starProjection_mem_orthogonal z)
    have heq : -(z - V.starProjection z) = -z + V.starProjection z := by abel
    rwa [← heq]
  calc Metric.infDist (-z) (Vᗮ : Set H)
      ≤ dist (-z) (-z + V.starProjection z) := Metric.infDist_le_dist_of_mem horth
    _ = ‖V.starProjection z‖ := by
      rw [dist_eq_norm]
      have : -z - (-z + V.starProjection z) = -V.starProjection z := by abel
      rw [this, norm_neg]

end SubdiffAndCriticality

section AlgorithmDefs

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Smoothing parameter sequence `μ_k = C * k ^ (-α)` for `k ≥ 1` (Algorithm 1). -/
noncomputable def pvsMu (C α : ℝ) (k : ℕ) : ℝ :=
  C * (k : ℝ) ^ (-α)

theorem pvsMu_def (C α : ℝ) (k : ℕ) :
    pvsMu C α k = C * (k : ℝ) ^ (-α) := by
  rfl

theorem pvsMu_pos {C α : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    0 < pvsMu C α k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  exact mul_pos hC (Real.rpow_pos_of_pos hkpos _)

theorem pvsMu_antitone {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    pvsMu C α k ≤ pvsMu C α j := by
  unfold pvsMu
  apply mul_le_mul_of_nonneg_left _ hC
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.succ_le_iff.1 hj)
  exact Real.rpow_le_rpow_of_nonpos hjpos (Nat.cast_le.2 hjk) (neg_nonpos.2 hα)

theorem pvsMu_le_two_mul_succ {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    pvsMu C α k ≤ 2 * pvsMu C α (k + 1) := by
  unfold pvsMu
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    push_cast
    linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have h2 : ((k + 1 : ℕ) : ℝ) ^ α ≤ (2 * (k : ℝ)) ^ α :=
    Real.rpow_le_rpow hk1pos.le h1 hα0
  have h3 : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 2 := Real.rpow_one 2
  have h4 : (2 * (k : ℝ)) ^ α = (2 : ℝ) ^ α * (k : ℝ) ^ α :=
    Real.mul_rpow (by norm_num) hkpos.le
  have h5 : (k : ℝ) ^ (-α) = ((k : ℝ) ^ α)⁻¹ := Real.rpow_neg hkpos.le α
  have h6 : ((k + 1 : ℕ) : ℝ) ^ (-α) = (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ :=
    Real.rpow_neg hk1pos.le α
  have hkα_pos : 0 < (k : ℝ) ^ α := Real.rpow_pos_of_pos hkpos α
  have hk1α_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hk1pos α
  have hinv : ((k : ℝ) ^ α)⁻¹ ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
    rw [← one_div, ← one_div, div_le_iff₀ hkα_pos]
    have hmul : 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ α) * (k : ℝ) ^ α =
        (2 * (k : ℝ) ^ α) / ((k + 1 : ℕ) : ℝ) ^ α := by ring
    rw [hmul, le_div_iff₀ hk1α_pos, one_mul]
    calc ((k + 1 : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ α * (k : ℝ) ^ α := h4 ▸ h2
      _ ≤ 2 * (k : ℝ) ^ α := by gcongr
  rw [h5, h6]
  nlinarith

/-- Nonnegative real version of `pvsMu C α k`. -/
noncomputable def pvsMuNNReal (C α : ℝ) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (pvsMu C α k)

theorem coe_pvsMuNNReal_of_nonneg {C α : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    (pvsMuNNReal C α k : ℝ) = pvsMu C α k := by
  apply Real.coe_toNNReal
  unfold pvsMu
  exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem pvsMuNNReal_pos {C α : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    0 < pvsMuNNReal C α k := by
  rw [← NNReal.coe_pos, coe_pvsMuNNReal_of_nonneg hC.le]
  exact pvsMu_pos hC hk

/-- Lipschitz constant `L_k = L_∇h + ‖A‖² / μ_k` of `∇F_k`. -/
noncomputable def pvsLipConst (L_h : ℝ) (A : H →L[ℝ] G) (C α : ℝ) (k : ℕ) : ℝ :=
  L_h + ‖A‖ ^ 2 / pvsMu C α k

theorem pvsLipConst_def (L_h : ℝ) (A : H →L[ℝ] G) (C α : ℝ) (k : ℕ) :
    pvsLipConst L_h A C α k = L_h + ‖A‖ ^ 2 / pvsMu C α k := by
  rfl

theorem pvsLipConst_pos {L_h : ℝ} (hLh : 0 ≤ L_h) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {C α : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    0 < pvsLipConst L_h A C α k := by
  unfold pvsLipConst
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hμ : 0 < pvsMu C α k := pvsMu_pos hC hk
  positivity

/-- Step size `γ_k = 1 / L_k` in Algorithm 1. -/
noncomputable def pvsGamma (L_h : ℝ) (A : H →L[ℝ] G) (C α : ℝ) (k : ℕ) : ℝ :=
  1 / pvsLipConst L_h A C α k

theorem pvsGamma_def (L_h : ℝ) (A : H →L[ℝ] G) (C α : ℝ) (k : ℕ) :
    pvsGamma L_h A C α k = 1 / pvsLipConst L_h A C α k := by
  rfl

theorem pvsGamma_pos {L_h : ℝ} (hLh : 0 ≤ L_h) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {C α : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    0 < pvsGamma L_h A C α k :=
  one_div_pos.2 (pvsLipConst_pos hLh hA hC hk)

/-- Inequality `\label{des_gammak}`: `γ_k ≥ k ^ (-α) / (L_∇h + C⁻¹ ‖A‖²)` for `k ≥ 1`. -/
theorem pvsGamma_ge {L_h : ℝ} (hLh : 0 ≤ L_h) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-α) / (L_h + C⁻¹ * ‖A‖ ^ 2) ≤ pvsGamma L_h A C α k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkrpow_le : (k : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα)
  have hkrpow_pos : 0 < (k : ℝ) ^ (-α) := Real.rpow_pos_of_pos hkpos _
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hden1 : 0 < L_h + C⁻¹ * ‖A‖ ^ 2 := by positivity
  have hμ : 0 < pvsMu C α k := pvsMu_pos hC hk
  have hden2 : 0 < pvsLipConst L_h A C α k := pvsLipConst_pos hLh hA hC hk
  change (k : ℝ) ^ (-α) / (L_h + C⁻¹ * ‖A‖ ^ 2) ≤ 1 / pvsLipConst L_h A C α k
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : (k : ℝ) ^ (-α) * pvsLipConst L_h A C α k =
      (k : ℝ) ^ (-α) * L_h + C⁻¹ * ‖A‖ ^ 2 := by
    unfold pvsLipConst pvsMu
    field_simp [hC.ne', hkrpow_pos.ne']
  rw [h1, one_mul]
  nlinarith

/-- Regularized objective `F_k(x) = h(x) + g_{μ_k}(Ax)`. -/
noncomputable def regObj (h : H → ℝ) (A : H →L[ℝ] G) (g : G → ℝ) (μ : ℝ≥0) (x : H) : ℝ :=
  h x + TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ (A x)

theorem regObj_def (h : H → ℝ) (A : H →L[ℝ] G) (g : G → ℝ) (μ : ℝ≥0) (x : H) :
    regObj h A g μ x = h x + TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ (A x) := by
  rfl

section Complete

variable [CompleteSpace H] [CompleteSpace G]

/-- Gradient `∇F_k(x) = ∇h(x) + A* ∇g_{μ_k}(Ax)` of the regularized objective. -/
noncomputable def regGrad (gradH : H → H) (A : H →L[ℝ] G)
    (g : G → ℝ) (μ : ℝ≥0) (x : H) : H :=
  gradH x + ContinuousLinearMap.adjoint A
    (∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) (A x))

theorem regGrad_def (gradH : H → H) (A : H →L[ℝ] G)
    (g : G → ℝ) (μ : ℝ≥0) (x : H) :
    regGrad gradH A g μ x = gradH x + ContinuousLinearMap.adjoint A
      (∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) (A x)) := by
  rfl

/-- Projected Variable Smoothing sequence `(x_k)_{k ≥ 1}` generated by Algorithm 1: `x_1 = x₁`
and `x_{k+1} = P_V(x_k - γ_k ∇F_k(x_k))` for `k ≥ 1`. -/
noncomputable def pvsSeq (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (L_h : ℝ) (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ)
    (C α : ℝ) (x₁ : H) : ℕ → H
  | 0 => x₁
  | 1 => x₁
  | k + 2 =>
    let xk := pvsSeq V L_h gradH A g C α x₁ (k + 1)
    let γk := pvsGamma L_h A C α (k + 1)
    let μk := pvsMuNNReal C α (k + 1)
    V.starProjection (xk - γk • regGrad gradH A g μk xk)

@[simp]
theorem pvsSeq_zero (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (L_h : ℝ) (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ)
    (C α : ℝ) (x₁ : H) :
    pvsSeq V L_h gradH A g C α x₁ 0 = x₁ := by
  rfl

@[simp]
theorem pvsSeq_one (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (L_h : ℝ) (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ)
    (C α : ℝ) (x₁ : H) :
    pvsSeq V L_h gradH A g C α x₁ 1 = x₁ := by
  rfl

theorem pvsSeq_succ_of_pos (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (L_h : ℝ) (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ)
    (C α : ℝ) (x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    pvsSeq V L_h gradH A g C α x₁ (k + 1) =
      V.starProjection (pvsSeq V L_h gradH A g C α x₁ k -
        pvsGamma L_h A C α k • regGrad gradH A g (pvsMuNNReal C α k)
          (pvsSeq V L_h gradH A g C α x₁ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  rfl

theorem pvsSeq_mem (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (L_h : ℝ) (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ)
    (C α : ℝ) {x₁ : H} (hx₁ : x₁ ∈ V) (k : ℕ) :
    pvsSeq V L_h gradH A g C α x₁ k ∈ V := by
  cases k with
  | zero => exact hx₁
  | succ m =>
    cases m with
    | zero => exact hx₁
    | succ n =>
      unfold pvsSeq
      exact Submodule.starProjection_apply_mem _ _

end Complete

end AlgorithmDefs

section SmoothnessAndDescent

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [InnerProductSpace ℝ G] [CompleteSpace G] in
private lemma lowerSemicontinuous_coe_ereal {g : G → ℝ} (hlsc : LowerSemicontinuous g) :
    LowerSemicontinuous (fun w ↦ (g w : EReal)) := by
  intro y a
  cases a with
  | bot => intro _; exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => intro h; exact absurd h not_top_lt
  | coe r =>
    intro h
    exact (hlsc y r (EReal.coe_lt_coe_iff.1 h)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.2 hx

/-- Chain rule for `g_μ ∘ A`: `HasGradientAt (fun x ↦ moreauEnvelope g μ (A x)) (A* ∇g_μ(Ax)) x`. -/
theorem hasGradientAt_moreauEnvelope_comp_clm {ρ : ℝ} {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : 0 < 1 - ρ * (μ : ℝ)) (A : H →L[ℝ] G) (x : H) :
    HasGradientAt (fun z ↦ TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μ (A z))
      (ContinuousLinearMap.adjoint A
        (∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μ) (A x))) x := by
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  have hgrad := NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ hρμ (A x)
  have hgrad' := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ hρμ (A x)
  rw [← hgrad'] at hgrad
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad ⊢
  have hcomp := hgrad.comp x A.hasFDerivAt
  have h_eq :
      innerSL ℝ (ContinuousLinearMap.adjoint A
        (∇ (TauCeti.moreauEnvelope (fun z : G ↦ (g z : EReal)) μ) (A x))) =
      (innerSL ℝ
        (∇ (TauCeti.moreauEnvelope (fun z : G ↦ (g z : EReal)) μ) (A x))).comp A := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    exact ContinuousLinearMap.adjoint_inner_left A v _
  exact h_eq ▸ hcomp

/-- `regObj h A g μ` has gradient `regGrad gradH A g μ` everywhere. -/
theorem hasGradientAt_regObj {h : H → ℝ} {gradH : H → H}
    (hh : ∀ x, HasGradientAt h (gradH x) x)
    {ρ : ℝ} {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    (hlsc : LowerSemicontinuous g) {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : 0 < 1 - ρ * (μ : ℝ))
    (A : H →L[ℝ] G) (x : H) :
    HasGradientAt (regObj h A g μ) (regGrad gradH A g μ x) x := by
  unfold regObj regGrad
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact ((hasGradientAt_iff_hasFDerivAt.1 (hh x)).add
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_moreauEnvelope_comp_clm hwc hlsc hμ hρμ A x)))

/-- When `2 * ρ * μ ≤ 1` (`0 ≤ ρ`, `0 < μ`), `∇g_μ` is `μ⁻¹`-Lipschitz (since
`max μ⁻¹ (|ρ| / (1 - ρ * μ)) = μ⁻¹`). -/
theorem lipschitzWith_gradient_moreauEnvelope_of_two_mul_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    (hlsc : LowerSemicontinuous g) {μ : ℝ≥0} (hμ : 0 < μ) (h2ρμ : 2 * ρ * (μ : ℝ) ≤ 1) :
    LipschitzWith μ⁻¹ (∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μ)) := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hρμ : 0 < 1 - ρ * (μ : ℝ) := by nlinarith
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  have hlip := NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ hρμ
  have hmax : Real.toNNReal (max (μ : ℝ)⁻¹ (|ρ| / (1 - ρ * (μ : ℝ)))) = μ⁻¹ := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
    apply max_eq_left
    rw [abs_of_nonneg hρ, div_le_iff₀ hρμ, ← div_eq_inv_mul, le_div_iff₀' hμ']
    nlinarith
  rwa [hmax] at hlip

/-- `regGrad gradH A g μ_k` is `L_k`-Lipschitz. -/
theorem hasLipschitzGrad_regObj {L_h : ℝ} {h : H → ℝ} {gradH : H → H}
    (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    (hlsc : LowerSemicontinuous g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {C α : ℝ} (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1) (hα : 0 ≤ α)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.HasLipschitzGrad (pvsLipConst L_h A C α k)
      (regObj h A g (pvsMuNNReal C α k)) (regGrad gradH A g (pvsMuNNReal C α k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμk_pos : 0 < pvsMu C α k := pvsMu_pos hC hk
  have hμk_le_C : pvsMu C α k ≤ C := by
    unfold pvsMu
    have := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα)
    nlinarith
  have hμnn_pos : 0 < pvsMuNNReal C α k := pvsMuNNReal_pos hC hk
  have hcoe : (pvsMuNNReal C α k : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
  have h2ρμ : 2 * ρ * (pvsMuNNReal C α k : ℝ) ≤ 1 := by rw [hcoe]; nlinarith
  have hρμ : 0 < 1 - ρ * (pvsMuNNReal C α k : ℝ) := by nlinarith
  have hlip_g := lipschitzWith_gradient_moreauEnvelope_of_two_mul_le hρ hwc hlsc hμnn_pos h2ρμ
  have hh_grad : ∀ x, HasGradientAt h (gradH x) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.2 (hh.2.1 x)
  refine ⟨(pvsLipConst_pos hh.1 hA hC hk).le,
    hasGradientAt_regObj hh_grad hwc hlsc hμnn_pos hρμ A, fun x y ↦ ?_⟩
  unfold regGrad pvsLipConst
  set u₁ := ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) (pvsMuNNReal C α k)) (A x)
  set u₂ := ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) (pvsMuNNReal C α k)) (A y)
  have hsub : (gradH x + ContinuousLinearMap.adjoint A u₁) -
      (gradH y + ContinuousLinearMap.adjoint A u₂) =
      (gradH x - gradH y) + ContinuousLinearMap.adjoint A (u₁ - u₂) := by
    rw [map_sub]; abel
  calc ‖(gradH x + ContinuousLinearMap.adjoint A u₁) -
        (gradH y + ContinuousLinearMap.adjoint A u₂)‖
      = ‖(gradH x - gradH y) + ContinuousLinearMap.adjoint A (u₁ - u₂)‖ := by rw [hsub]
    _ ≤ ‖gradH x - gradH y‖ + ‖ContinuousLinearMap.adjoint A (u₁ - u₂)‖ :=
        norm_add_le _ _
    _ ≤ L_h * ‖x - y‖ + ‖ContinuousLinearMap.adjoint A‖ * ‖u₁ - u₂‖ := by
        gcongr
        · exact hh.2.2 x y
        · exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ L_h * ‖x - y‖ + ‖A‖ * ((pvsMu C α k)⁻¹ * (‖A‖ * ‖x - y‖)) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        have hd := hlip_g.dist_le_mul (A x) (A y)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, hcoe, ← map_sub] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) (by positivity))
    _ = (L_h + ‖A‖ ^ 2 / pvsMu C α k) * ‖x - y‖ := by
        rw [div_eq_mul_inv]; ring

/-- One-step descent inequality `\label{des_Fk}`:
`F_k(x_{k+1}) ≤ F_k(x_k) - (γ_k / 2) ‖P_V ∇F_k(x_k)‖²`. -/
theorem regObj_succ_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    (hlsc : LowerSemicontinuous g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {C α : ℝ} (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1) (hα : 0 ≤ α)
    {x₁ : H} (hx₁ : x₁ ∈ V) {k : ℕ} (hk : 1 ≤ k) :
    let x := pvsSeq V L_h gradH A g C α x₁
    let μk := pvsMuNNReal C α k
    let γk := pvsGamma L_h A C α k
    regObj h A g μk (x (k + 1)) ≤
      regObj h A g μk (x k) - (γk / 2) * ‖V.starProjection (regGrad gradH A g μk (x k))‖ ^ 2 := by
  intro x μk γk
  have hsmooth := hasLipschitzGrad_regObj hh hρ hwc hlsc hA hC h2ρC hα hk
  have hxk_mem : x k ∈ V := pvsSeq_mem V L_h gradH A g C α hx₁ k
  have hxk1 : x (k + 1) = V.starProjection (x k - γk • regGrad gradH A g μk (x k)) :=
    pvsSeq_succ_of_pos V L_h gradH A g C α x₁ hk
  set gk := regGrad gradH A g μk (x k)
  set pk := V.starProjection gk
  have hdiff : x (k + 1) - x k = -(γk • pk) := by
    rw [hxk1, map_sub, map_smul, V.starProjection_eq_self_iff.2 hxk_mem]
    abel
  have hLk_pos : 0 < pvsLipConst L_h A C α k := pvsLipConst_pos hh.1 hA hC hk
  have hγk_pos : 0 < γk := pvsGamma_pos hh.1 hA hC hk
  have hLk_γk : pvsLipConst L_h A C α k = 1 / γk := by
    unfold γk pvsGamma
    rw [one_div_one_div]
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hinner : ⟪gk, x (k + 1) - x k⟫ = -γk * ‖pk‖ ^ 2 := by
    rw [hdiff, inner_neg_right, inner_smul_right]
    have hproj : ⟪gk, pk⟫ = ‖pk‖ ^ 2 := by
      have horth : gk - pk ∈ Vᗮ := V.sub_starProjection_mem_orthogonal gk
      have h0 : ⟪gk - pk, pk⟫ = 0 :=
        (Submodule.mem_orthogonal' V _).1 horth pk (Submodule.starProjection_apply_mem V gk)
      rw [inner_sub_left, sub_eq_zero] at h0
      rw [h0, real_inner_self_eq_norm_sq]
    rw [hproj]
    ring
  have hnorm : ‖x (k + 1) - x k‖ ^ 2 = γk ^ 2 * ‖pk‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγk_pos.le, mul_pow]
  rw [hinner, hnorm, hLk_γk] at hdesc
  have halg : (1 / γk) / 2 * (γk ^ 2 * ‖pk‖ ^ 2) = (γk / 2) * ‖pk‖ ^ 2 := by
    field_simp [hγk_pos.ne']
  linarith

omit [CompleteSpace H] in
/-- One-step smoothing parameter shift inequality (Böhm–Wright Lemma 4.1, used in Theorems 3.1
and 3.2): for `k ≥ 1` and `α ∈ (0, 1]`,
`F_{k+1}(y) ≤ F_k(y) + (μ_k - μ_{k+1}) ‖∇g_{μ_k}(Ay)‖²`. -/
theorem regObj_shift_le (h : H → ℝ) (A : H →L[ℝ] G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g)
    {C α : ℝ} (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (y : H) :
    regObj h A g (pvsMuNNReal C α (k + 1)) y ≤
      regObj h A g (pvsMuNNReal C α k) y +
        (pvsMu C α k - pvsMu C α (k + 1)) *
          ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) (pvsMuNNReal C α k)) (A y)‖ ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_succ_ge : 1 ≤ k + 1 := by omega
  have hμk_pos : 0 < pvsMu C α k := pvsMu_pos hC hk
  have hμk1_pos : 0 < pvsMu C α (k + 1) := pvsMu_pos hC hk_succ_ge
  have hμk_le_C : pvsMu C α k ≤ C := by
    unfold pvsMu
    have := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα0.le)
    nlinarith
  have hμk1_lt_k : pvsMu C α (k + 1) < pvsMu C α k := by
    unfold pvsMu
    apply mul_lt_mul_of_pos_left _ hC
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
    exact Real.rpow_lt_rpow_of_neg hkpos (by exact_mod_cast Nat.lt_succ_self k) (neg_neg_of_pos hα0)
  set μk := pvsMuNNReal C α k
  set μk1 := pvsMuNNReal C α (k + 1)
  have hcoe_k : (μk : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
  have hcoe_k1 : (μk1 : ℝ) = pvsMu C α (k + 1) := coe_pvsMuNNReal_of_nonneg hC.le (k + 1)
  have hμk1_nn_pos : 0 < μk1 := pvsMuNNReal_pos hC hk_succ_ge
  have hρμk : 0 < 1 - ρ * (μk : ℝ) := by rw [hcoe_k]; nlinarith
  have hρμk1 : 0 < 1 - ρ * (μk1 : ℝ) := by
    rw [hcoe_k1]
    nlinarith [hμk1_lt_k.le]
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  set z := TauCeti.proximalMap (fun w ↦ (g w : EReal)) μk (A y)
  have hle_k1 := NonsmoothOptimization.moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμk1_nn_pos hρμk1 (A y) (EReal.coe_ne_top (g z))
  have hgrad := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
    hpropE hlscE hwcE (pvsMuNNReal_pos hC hk) hρμk (A y)
  have hμk_env := NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE (pvsMuNNReal_pos hC hk) hρμk (A y)
  change ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y) =
    (μk : ℝ)⁻¹ • (A y - z) at hgrad
  change TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk (A y) =
    (g z : EReal).toReal + ‖A y - z‖ ^ 2 / (2 * (μk : ℝ)) at hμk_env
  have hgrad_norm : ‖A y - z‖ ^ 2 = (μk : ℝ) ^ 2 *
      ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y)‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg μk)), mul_pow,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (NNReal.coe_pos.2 (pvsMuNNReal_pos hC hk)).ne',
      one_pow, one_mul]
  have hratio : (μk : ℝ) / (μk1 : ℝ) ≤ 2 := by
    rw [hcoe_k, hcoe_k1, div_le_iff₀ hμk1_pos]
    exact pvsMu_le_two_mul_succ hC.le hα0.le hα1 hk
  have hquad_term : ‖A y - z‖ ^ 2 / (2 * (μk1 : ℝ)) - ‖A y - z‖ ^ 2 / (2 * (μk : ℝ)) =
      ((μk : ℝ) - (μk1 : ℝ)) * ((μk : ℝ) / (μk1 : ℝ)) / 2 *
        ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y)‖ ^ 2 := by
    rw [hgrad_norm]
    field_simp [(NNReal.coe_pos.2 (pvsMuNNReal_pos hC hk)).ne',
      (NNReal.coe_pos.2 hμk1_nn_pos).ne']
  unfold regObj
  have hstep1 : TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk1 (A y) ≤
      TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk (A y) +
        ((μk : ℝ) - (μk1 : ℝ)) * ((μk : ℝ) / (μk1 : ℝ)) / 2 *
          ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y)‖ ^ 2 := by
    linarith [hle_k1, hμk_env, hquad_term]
  rw [hcoe_k, hcoe_k1] at hstep1 hratio
  have hstep2 : (pvsMu C α k - pvsMu C α (k + 1)) * (pvsMu C α k / pvsMu C α (k + 1)) / 2 ≤
      pvsMu C α k - pvsMu C α (k + 1) := by
    nlinarith
  have hgnorm_nn : 0 ≤ ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y)‖ ^ 2 :=
    sq_nonneg _
  nlinarith

omit [CompleteSpace H] in
/-- Specialization of `regObj_shift_le` when `g` is `L_g`-Lipschitz, using
`‖∇g_{μ_k}(Ay)‖ ≤ L_g` (`\cite[Lemma~3.3]{bohm2021variable}`). -/
theorem regObj_shift_le_of_lipschitz (h : H → ℝ) (A : H →L[ℝ] G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g)
    {C α : ℝ} (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (y : H) :
    regObj h A g (pvsMuNNReal C α (k + 1)) y ≤
      regObj h A g (pvsMuNNReal C α k) y + (pvsMu C α k - pvsMu C α (k + 1)) * (L_g : ℝ) ^ 2 := by
  have hlsc : LowerSemicontinuous g := hlip.continuous.lowerSemicontinuous
  have hshift := regObj_shift_le h A hρ hwc hlsc hC h2ρC hα0 hα1 hk y
  set μk := pvsMuNNReal C α k
  have hcoe_k : (μk : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμk_le_C : pvsMu C α k ≤ C := by
    unfold pvsMu
    have := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.2 hα0.le)
    nlinarith
  have hρμk : 0 < 1 - ρ * (μk : ℝ) := by rw [hcoe_k]; nlinarith
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  set z := TauCeti.proximalMap (fun w ↦ (g w : EReal)) μk (A y)
  have hgrad := NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
    hpropE hlscE hwcE (pvsMuNNReal_pos hC hk) hρμk (A y)
  have hsub := NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff
    hpropE hlscE hwcE (pvsMuNNReal_pos hC hk) hρμk (A y)
  change ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y) =
    (μk : ℝ)⁻¹ • (A y - z) at hgrad
  set v := ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μk) (A y)
  have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (g w : EReal)) z := by
    rw [show v = (μk : ℝ)⁻¹ • (A y - z) from hgrad]
    exact hsub
  have hquad := (NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
    (fun _ ↦ EReal.coe_ne_bot _) hwcE).1 hv_mem
  have hgrad_le : ‖v‖ ≤ L_g := by
    by_contra hlt
    push Not at hlt
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (NNReal.coe_nonneg L_g) hlt
    set t : ℝ := (‖v‖ - L_g) / (ρ * ‖v‖ + 1)
    have ht_pos : 0 < t := div_pos (sub_pos.2 hlt) (by positivity)
    have hq := hquad.2.2 (z + t • v)
    simp only [add_sub_cancel_left, ← EReal.coe_add] at hq
    have hq' := EReal.coe_le_coe_iff.1 hq
    have hinner : ⟪v, t • v⟫_ℝ = t * ‖v‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_tv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    rw [hinner, hnorm_tv] at hq'
    have hlip_v : g (z + t • v) - g z ≤ (L_g : ℝ) * (t * ‖v‖) := by
      calc g (z + t • v) - g z ≤ dist (g (z + t • v)) (g z) := Real.sub_le_dist _ _
        _ ≤ (L_g : ℝ) * dist (z + t • v) z := hlip.dist_le_mul _ _
        _ = (L_g : ℝ) * ‖t • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ = (L_g : ℝ) * (t * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_mul : t * (ρ * ‖v‖ + 1) = ‖v‖ - L_g :=
      div_mul_cancel₀ _ (by positivity)
    have h_cancel : (t * ‖v‖) * (‖v‖ - (ρ / 2) * (t * ‖v‖)) ≤ (t * ‖v‖) * (L_g : ℝ) := by
      linarith [show t * ‖v‖ ^ 2 - (ρ / 2) * (t ^ 2 * ‖v‖ ^ 2) =
        (t * ‖v‖) * (‖v‖ - (ρ / 2) * (t * ‖v‖)) by ring]
    have h_step : ‖v‖ - (ρ / 2) * (t * ‖v‖) ≤ L_g :=
      le_of_mul_le_mul_left h_cancel (mul_pos ht_pos hv_pos)
    have h_rho_tv : (ρ / 2) * (t * ‖v‖) < ‖v‖ - L_g := by
      have h1 : (ρ / 2) * (t * ‖v‖) ≤ ρ * (t * ‖v‖) := by nlinarith [mul_pos ht_pos hv_pos]
      have h2 : ρ * (t * ‖v‖) < t * (ρ * ‖v‖ + 1) := by nlinarith
      linarith
    linarith
  have hdiff_nn : 0 ≤ pvsMu C α k - pvsMu C α (k + 1) :=
    sub_nonneg.2 (pvsMu_antitone hC.le hα0.le hk (Nat.le_add_right k 1))
  have hsq_le : ‖v‖ ^ 2 ≤ (L_g : ℝ) ^ 2 := by
    nlinarith [norm_nonneg v]
  nlinarith

end SmoothnessAndDescent

end

end Papers.arxiv_2502_00525
