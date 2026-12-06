module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Lucian Toma, and Ion Necoara,
"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis", arXiv:2504.00783 (v1), https://arxiv.org/abs/2504.00783 (DOI:
10.23919/ECC57647.2023.10178179). Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Preliminaries for Modified Projected Gauss–Newton Methods on Constrained Least-Squares

Operator norms, constrained nonlinear least-squares merit functions, Lipschitz-Jacobian quadratic
linearization bounds, $\mu$-parameterized weakly convex Moreau–Yosida regularization, and Hilbert
subdifferential / Kurdyka–Łojasiewicz (`KL`) geometry for `arXiv:2504.00783v1`.

## Main declarations

- `Papers.arxiv_2504_00783.operatorNorm`, `Papers.arxiv_2504_00783.operatorDualNorm`,
  `Papers.arxiv_2504_00783.abs_inner_le_operatorNorm_mul_operatorDualNorm`,
  `constrainedLSObjective`, `constrainedLSSqObjective`,
  `Papers.arxiv_2504_00783.isMinOn_norm_iff_isMinOn_constrainedLSObjective`,
  `Papers.arxiv_2504_00783.isMinOn_constrainedLSObjective_iff_isMinOn_constrainedLSSqObjective`,
  `Papers.arxiv_2504_00783.newtonRaphsonStep`, `Papers.arxiv_2504_00783.pgdStep`.
- `IsLipschitzJacobianOn`, `SatisfiesMPGNAssumption`,
  `Papers.arxiv_2504_00783.norm_sub_fderiv_le_of_isLipschitzJacobianOn`,
  `Papers.arxiv_2504_00783.norm_sub_linearized_le_of_isLipschitzJacobianOn`,
  `Papers.arxiv_2504_00783.norm_linearized_sub_le_of_isLipschitzJacobianOn`,
  `Papers.arxiv_2504_00783.toReal_constrainedLSObjective_le_linearized`.
- `Papers.arxiv_2504_00783.moreauResolventMu`, `Papers.arxiv_2504_00783.proxMu`,
  `Papers.arxiv_2504_00783.moreauEnvMu`,
  `Papers.arxiv_2504_00783.sublevelSet`, `Papers.arxiv_2504_00783.IsWeaklyConvexEReal`,
  `Papers.arxiv_2504_00783.proxMu_charIndicator_eq_metricProj`,
  `Papers.arxiv_2504_00783.isWeaklyConvexEReal_constrainedLSObjective`,
  `Papers.arxiv_2504_00783.existsUnique_mem_moreauResolventMu`,
  `Papers.arxiv_2504_00783.hasGradientAt_moreauEnvMu`,
  `Papers.arxiv_2504_00783.lipschitzWith_gradient_moreauEnvMu`,
  `Papers.arxiv_2504_00783.contDiff_one_moreauEnvMu`.
- `Papers.arxiv_2504_00783.hilbertFrechetSubdiff`, `Papers.arxiv_2504_00783.hilbertLimitingSubdiff`,
  `Papers.arxiv_2504_00783.mem_hilbertLimitingSubdiff_iff`,
  `Papers.arxiv_2504_00783.mem_hilbertFrechetSubdiff_iff_liminf`,
  `Papers.arxiv_2504_00783.neg_smul_sub_mem_hilbertFrechetSubdiff_of_mem_moreauResolventMu`,
  `Papers.arxiv_2504_00783.erratum_def1_lim_not_exists`, `Papers.arxiv_2504_00783.subdiffDistZero`,
  `Papers.arxiv_2504_00783.subdiffSlope`, `Papers.arxiv_2504_00783.HasKLPropertyOn`,
  `Papers.arxiv_2504_00783.exists_mem_norm_sub_le_iff_infDist_le`,
  `Papers.arxiv_2504_00783.hasKLPropertyOn_iff_forall_mem_subdiff`.

## Source correspondence

Anchored to `arXiv:2504.00783v1` (`main.tex`): Section I (Eqs. (1)–(2), lines 83–103), Section II
(Eq. (4) and Eq. (5), Definition 1, Definition 2 with Eq. (6), lines 122–186), and Section III
(Eq. (7), Assumption 1, Lemma 3, lines 195–211, 316–323).
-/

public section

open Filter Set Topology VariationalAnalysis Optimization
open scoped ENNReal NNReal InnerProductSpace Gradient
namespace Papers.arxiv_2504_00783

section OperatorNorms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic seminorm $\langle D x, x \rangle^{1/2}$ induced by `D : E →L[ℝ] E`. -/
@[expose] noncomputable def operatorNorm (D : E →L[ℝ] E) (x : E) : ℝ := Real.sqrt ⟪D x, x⟫_ℝ
theorem operatorNorm_def (D : E →L[ℝ] E) (x : E) : operatorNorm D x = Real.sqrt ⟪D x, x⟫_ℝ := rfl
/-- Conjugate quadratic dual seminorm $\langle g, D^{-1} g \rangle^{1/2}$ via `DInv : E →L[ℝ] E`. -/
@[expose] noncomputable def operatorDualNorm (DInv : E →L[ℝ] E) (g : E) : ℝ :=
  Real.sqrt ⟪g, DInv g⟫_ℝ
theorem operatorDualNorm_def (DInv : E →L[ℝ] E) (g : E) :
    operatorDualNorm DInv g = Real.sqrt ⟪g, DInv g⟫_ℝ := rfl
/-- When `D` is the identity operator, `operatorNorm` reduces to the Euclidean norm `‖x‖`. -/
@[simp, grind =] theorem operatorNorm_id (x : E) : operatorNorm (.id ℝ E) x = ‖x‖ := by
  rw [operatorNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]
/-- When `DInv` is the identity operator, `operatorDualNorm` reduces to `‖g‖`. -/
@[simp, grind =] theorem operatorDualNorm_id (g : E) : operatorDualNorm (.id ℝ E) g = ‖g‖ := by
  rw [operatorDualNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg g)]
/-- `Papers.arxiv_2504_00783.operatorNorm` is everywhere nonnegative. -/
theorem operatorNorm_nonneg (D : E →L[ℝ] E) (x : E) : 0 ≤ operatorNorm D x := Real.sqrt_nonneg _
/-- `Papers.arxiv_2504_00783.operatorDualNorm` is everywhere nonnegative. -/
theorem operatorDualNorm_nonneg (DInv : E →L[ℝ] E) (g : E) : 0 ≤ operatorDualNorm DInv g :=
  Real.sqrt_nonneg _
/-- For a coercive operator `D`, `operatorNorm D x = 0` holds if and only if `x = 0`. -/
theorem operatorNorm_eq_zero_iff {D : E →L[ℝ] E}
    (hcoerc : ∃ c > (0 : ℝ), ∀ x, c * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) (x : E) :
    operatorNorm D x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx, operatorNorm_def]⟩; obtain ⟨c, hc, hle⟩ := hcoerc
  rw [operatorNorm_def, Real.sqrt_eq_zero (le_trans (by positivity) (hle x))] at h
  exact norm_eq_zero.1 (by nlinarith [nonpos_of_mul_nonpos_right (h ▸ hle x) hc, norm_nonneg x])
/-- **Cauchy–Schwarz duality** for symmetric positive-semidefinite `D : E ≃L[ℝ] E`. -/
theorem abs_inner_le_operatorNorm_mul_operatorDualNorm (D : E ≃L[ℝ] E)
    (hsym : (D : E →L[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪D x, x⟫_ℝ) (g x : E) :
    |⟪g, x⟫_ℝ| ≤ operatorNorm (D : E →L[ℝ] E) x * operatorDualNorm (D.symm : E →L[ℝ] E) g := by
  set y : E := D.symm g; have hDy : D y = g := D.apply_symm_apply g
  set a : ℝ := ⟪D x, x⟫_ℝ; set b : ℝ := ⟪g, D.symm g⟫_ℝ; set m : ℝ := ⟪g, x⟫_ℝ
  have hb : 0 ≤ b := by change 0 ≤ ⟪g, y⟫_ℝ; rw [← hDy]; exact hpos y
  have hquad (t : ℝ) : 0 ≤ a + 2 * m * t + b * t ^ 2 := by
    have hsym_xy : ⟪D x, y⟫_ℝ = m := by
      have h1 : ⟪(D : E →L[ℝ] E) x, y⟫_ℝ = ⟪x, (D : E →L[ℝ] E) y⟫_ℝ := hsym x y
      change ⟪(D : E →L[ℝ] E) x, y⟫_ℝ = ⟪g, x⟫_ℝ
      rw [h1, show (D : E →L[ℝ] E) y = g from hDy, real_inner_comm]
    have hexp : ⟪D (x + t • y), x + t • y⟫_ℝ = a + 2 * m * t + b * t ^ 2 := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hsym_xy, hDy, a, b, m, y]; ring
    exact hexp ▸ hpos (x + t • y)
  have hsq : m ^ 2 ≤ a * b := by
    rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · rw [← hb0, mul_zero]; by_contra hm_pos
      have hm_ne : m ≠ 0 := fun hm0 ↦ hm_pos (by simp [hm0])
      have hbad := hquad (-(a + 1) / (2 * m)); rw [← hb0, zero_mul, add_zero] at hbad
      linarith [show a + 2 * m * (-(a + 1) / (2 * m)) = -1 by field_simp [hm_ne]; ring]
    · have hcalc : b * (a + 2 * m * (-m / b) + b * (-m / b) ^ 2) = a * b - m ^ 2 := by
        field_simp [hb_pos.ne']; ring
      nlinarith [mul_nonneg hb_pos.le (hquad (-m / b))]
  rw [operatorNorm_def, operatorDualNorm_def]; change |m| ≤ √a * √b
  rw [← Real.sqrt_mul (hpos x), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
end OperatorNorms

section Objectives
variable {E W : Type*} [SeminormedAddCommGroup W] {F : E → W} {C : Set E}

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.1 h).elim ha hb
private lemma ereal_coe_sq_ne_top (r : ℝ) : (r : EReal) ^ 2 ≠ ⊤ :=
  EReal.coe_pow r 2 ▸ EReal.coe_ne_top (r ^ 2)
/-- Sharp constrained nonlinear least-squares objective `f(x) = ‖F(x)‖ + δ_C(x) : EReal`. -/
@[expose] noncomputable def constrainedLSObjective (F : E → W) (C : Set E) (x : E) : EReal :=
  (‖F x‖ : EReal) + charIndicator C x
theorem constrainedLSObjective_def (F : E → W) (C : Set E) (x : E) :
    constrainedLSObjective F C x = (‖F x‖ : EReal) + charIndicator C x := rfl
@[simp, grind =] theorem constrainedLSObjective_of_mem {x : E} (hx : x ∈ C) :
    constrainedLSObjective F C x = (‖F x‖ : EReal) := by
  rw [constrainedLSObjective_def, charIndicator_of_mem hx, add_zero]
@[simp, grind =] theorem constrainedLSObjective_of_notMem {x : E} (hx : x ∉ C) :
    constrainedLSObjective F C x = ⊤ := by
  rw [constrainedLSObjective_def, charIndicator_of_notMem hx, EReal.coe_add_top]
@[grind =] theorem toReal_constrainedLSObjective_of_mem {x : E} (hx : x ∈ C) :
    (constrainedLSObjective F C x).toReal = ‖F x‖ := by simp [hx]
@[simp] theorem constrainedLSObjective_ne_bot (F : E → W) (C : Set E) (x : E) :
    constrainedLSObjective F C x ≠ ⊥ := by by_cases hx : x ∈ C <;> simp [hx]
theorem constrainedLSObjective_nonneg (F : E → W) (C : Set E) (x : E) :
    0 ≤ constrainedLSObjective F C x := by by_cases hx : x ∈ C <;> simp [hx]
@[simp, grind =] theorem constrainedLSObjective_eq_top_iff {x : E} :
    constrainedLSObjective F C x = ⊤ ↔ x ∉ C := by
  by_cases hx : x ∈ C <;> [rw [constrainedLSObjective_of_mem hx];
    rw [constrainedLSObjective_of_notMem hx]] <;> simp [hx]
/-- Squared constrained least-squares objective `f_sq(x) = ‖F(x)‖ ^ 2 + δ_C(x) : EReal`. -/
@[expose] noncomputable def constrainedLSSqObjective (F : E → W) (C : Set E) (x : E) : EReal :=
  (‖F x‖ ^ 2 : EReal) + charIndicator C x
theorem constrainedLSSqObjective_def (F : E → W) (C : Set E) (x : E) :
    constrainedLSSqObjective F C x = (‖F x‖ ^ 2 : EReal) + charIndicator C x := rfl
@[simp, grind =] theorem constrainedLSSqObjective_of_mem {x : E} (hx : x ∈ C) :
    constrainedLSSqObjective F C x = (‖F x‖ ^ 2 : EReal) := by
  rw [constrainedLSSqObjective_def, charIndicator_of_mem hx, add_zero]
@[simp, grind =] theorem constrainedLSSqObjective_of_notMem {x : E} (hx : x ∉ C) :
    constrainedLSSqObjective F C x = ⊤ := by
  rw [constrainedLSSqObjective_def, charIndicator_of_notMem hx, ← EReal.coe_pow, EReal.coe_add_top]
@[grind =] theorem toReal_constrainedLSSqObjective_of_mem {x : E} (hx : x ∈ C) :
    (constrainedLSSqObjective F C x).toReal = ‖F x‖ ^ 2 := by
  rw [constrainedLSSqObjective_of_mem hx, ← EReal.coe_pow, EReal.toReal_coe]
@[simp] theorem constrainedLSSqObjective_ne_bot (F : E → W) (C : Set E) (x : E) :
    constrainedLSSqObjective F C x ≠ ⊥ := by
  by_cases hx : x ∈ C
  · rw [constrainedLSSqObjective_of_mem hx, ← EReal.coe_pow]; exact EReal.coe_ne_bot _
  · simp [hx]
theorem constrainedLSSqObjective_nonneg (F : E → W) (C : Set E) (x : E) :
    0 ≤ constrainedLSSqObjective F C x := by
  by_cases hx : x ∈ C
  · rw [constrainedLSSqObjective_of_mem hx, ← EReal.coe_pow]; exact EReal.coe_nonneg.2 (sq_nonneg _)
  · simp [hx]
@[simp, grind =] theorem constrainedLSSqObjective_eq_top_iff {x : E} :
    constrainedLSSqObjective F C x = ⊤ ↔ x ∉ C := by
  by_cases hx : x ∈ C
  · rw [constrainedLSSqObjective_of_mem hx]
    exact ⟨fun h ↦ False.elim (ereal_coe_sq_ne_top _ h), fun h ↦ absurd hx h⟩
  · rw [constrainedLSSqObjective_of_notMem hx]; simp [hx]
/-- When `C` is nonempty, `constrainedLSObjective F C` is proper. -/
theorem isProper_constrainedLSObjective (hC : C.Nonempty) :
    TauCeti.IsProper (constrainedLSObjective F C) :=
  let ⟨x₀, hx₀⟩ := hC; TauCeti.isProper_iff.2 ⟨constrainedLSObjective_ne_bot F C, x₀, by simp [hx₀]⟩
/-- Lower semicontinuity of `constrainedLSObjective F C` for closed `C` and `ContinuousOn F C`. -/
theorem lowerSemicontinuous_constrainedLSObjective [TopologicalSpace E] (hC : IsClosed C)
    (hF : ContinuousOn F C) : LowerSemicontinuous (constrainedLSObjective F C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | bot => convert isClosed_empty using 1; ext x; simp [constrainedLSObjective_ne_bot F C x]
  | top => convert isClosed_univ using 1; ext x; simp
  | coe r =>
    have hset : constrainedLSObjective F C ⁻¹' Iic (r : EReal) = C ∩ (‖F ·‖) ⁻¹' Iic r := by
      ext x; by_cases hx : x ∈ C <;> simp [hx]
    rw [hset]
    exact (continuous_norm.comp_continuousOn hF).preimage_isClosed_of_isClosed hC isClosed_Iic
/-- Constrained minimization of `‖F ·‖` on `C` iff global minimization of `f`. -/
theorem isMinOn_norm_iff_isMinOn_constrainedLSObjective (hC : C.Nonempty) {xStar : E} :
    (xStar ∈ C ∧ IsMinOn (fun x ↦ ‖F x‖) C xStar) ↔
      IsMinOn (constrainedLSObjective F C) Set.univ xStar := by
  rw [isMinOn_iff, isMinOn_univ_iff]
  refine ⟨fun ⟨hxStar, hmin⟩ y ↦ by by_cases hy : y ∈ C <;> simp [hxStar, hy, hmin y], fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hC
  have hxStar : xStar ∈ C := by by_contra hnot; have h0 := h x₀; simp [hnot, hx₀] at h0
  exact ⟨hxStar, fun y hy ↦ by simpa [hxStar, hy] using h y⟩
/-- Global minimizers of `constrainedLSObjective F C` and `constrainedLSSqObjective F C` agree. -/
theorem isMinOn_constrainedLSObjective_iff_isMinOn_constrainedLSSqObjective {xStar : E} :
    IsMinOn (constrainedLSObjective F C) Set.univ xStar ↔
      IsMinOn (constrainedLSSqObjective F C) Set.univ xStar := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]; refine forall_congr' fun y ↦ ?_
  by_cases hx : xStar ∈ C <;> by_cases hy : y ∈ C <;>
    try (simp [hx, hy, ereal_coe_sq_ne_top]; done)
  rw [constrainedLSObjective_of_mem hx, constrainedLSObjective_of_mem hy,
    constrainedLSSqObjective_of_mem hx, constrainedLSSqObjective_of_mem hy,
    ← EReal.coe_pow, ← EReal.coe_pow, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm
end Objectives
section ClassicalSteps
/-- One Newton–Raphson update `x - J⁻¹(F x)` at `x : E` for `F : E → W` with `J : E ≃L[ℝ] W`. -/
@[expose] def newtonRaphsonStep {E W : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (F : E → W) (x : E) (J : E ≃L[ℝ] W) : E :=
  x - J.symm (F x)
theorem newtonRaphsonStep_def {E W : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (F : E → W) (x : E) (J : E ≃L[ℝ] W) :
    newtonRaphsonStep F x J = x - J.symm (F x) := rfl
section PGD
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- One projected gradient descent update `Π_C(x - α • (fderiv ℝ F x)† (F x))`. -/
@[expose] noncomputable def pgdStep (F : E → W) (C : Set E) (α : ℝ) (x : E) : E :=
  Optimization.metricProj C (x - α • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) (F x))
theorem pgdStep_def (F : E → W) (C : Set E) (α : ℝ) (x : E) : pgdStep F C α x =
    Optimization.metricProj C (x - α • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) (F x)) := rfl
end PGD
end ClassicalSteps
section LipschitzJacobian
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L_F : ℝ} {F : E → W} {C : Set E}
/-- Global Fréchet differentiability of `F` and `L_F`-Lipschitz `fderiv ℝ F` on `C`. -/
@[expose] def IsLipschitzJacobianOn (L_F : ℝ) (F : E → W) (C : Set E) : Prop :=
  0 ≤ L_F ∧ Differentiable ℝ F ∧ ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖
theorem isLipschitzJacobianOn_def (L_F : ℝ) (F : E → W) (C : Set E) :
    IsLipschitzJacobianOn L_F F C = (0 ≤ L_F ∧ Differentiable ℝ F ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖) := rfl
@[simp, grind =] theorem isLipschitzJacobianOn_iff : IsLipschitzJacobianOn L_F F C ↔
    0 ≤ L_F ∧ Differentiable ℝ F ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖ := Iff.rfl
theorem IsLipschitzJacobianOn.nonneg (h : IsLipschitzJacobianOn L_F F C) : 0 ≤ L_F := h.1
theorem IsLipschitzJacobianOn.differentiable (h : IsLipschitzJacobianOn L_F F C) :
    Differentiable ℝ F := h.2.1
theorem IsLipschitzJacobianOn.norm_fderiv_sub_le (h : IsLipschitzJacobianOn L_F F C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖ := h.2.2 x hx y hy
theorem IsLipschitzJacobianOn.mono {L_F' : ℝ} {C' : Set E} (h : IsLipschitzJacobianOn L_F F C)
    (hL : L_F ≤ L_F') (hC : C' ⊆ C) : IsLipschitzJacobianOn L_F' F C' := ⟨h.1.trans hL, h.2.1,
  fun x hx y hy ↦ (h.2.2 x (hC hx) y (hC hy)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩
/-- Standing assumptions for the Modified Projected Gauss–Newton (`MPG-N`) method. -/
@[expose] def SatisfiesMPGNAssumption (L_F : ℝ) (F : E → W) (C : Set E) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ IsLipschitzJacobianOn L_F F C ∧
    ∃ xStar ∈ C, constrainedLSObjective F C xStar > ⊥
theorem satisfiesMPGNAssumption_def (L_F : ℝ) (F : E → W) (C : Set E) :
    SatisfiesMPGNAssumption L_F F C = (IsClosed C ∧ Convex ℝ C ∧ IsLipschitzJacobianOn L_F F C ∧
      ∃ xStar ∈ C, constrainedLSObjective F C xStar > ⊥) := rfl
@[simp, grind =] theorem satisfiesMPGNAssumption_iff : SatisfiesMPGNAssumption L_F F C ↔
    IsClosed C ∧ Convex ℝ C ∧ IsLipschitzJacobianOn L_F F C ∧
      ∃ xStar ∈ C, constrainedLSObjective F C xStar > ⊥ := Iff.rfl
theorem SatisfiesMPGNAssumption.isClosed (h : SatisfiesMPGNAssumption L_F F C) : IsClosed C := h.1
theorem SatisfiesMPGNAssumption.convex (h : SatisfiesMPGNAssumption L_F F C) : Convex ℝ C := h.2.1
theorem SatisfiesMPGNAssumption.lipschitzJacobian (h : SatisfiesMPGNAssumption L_F F C) :
    IsLipschitzJacobianOn L_F F C := h.2.2.1
theorem SatisfiesMPGNAssumption.nonempty (h : SatisfiesMPGNAssumption L_F F C) : C.Nonempty :=
  let ⟨xStar, hxStar, _⟩ := h.2.2.2; ⟨xStar, hxStar⟩
/-- Equivalence replacing the existential finiteness clause with `C.Nonempty`. -/
theorem satisfiesMPGNAssumption_iff_nonempty : SatisfiesMPGNAssumption L_F F C ↔
    IsClosed C ∧ Convex ℝ C ∧ IsLipschitzJacobianOn L_F F C ∧ C.Nonempty :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, hx, bot_lt_iff_ne_bot.2 (constrainedLSObjective_ne_bot F C x)⟩⟩
/-- **Vector quadratic Taylor error bound** on convex `C`. -/
theorem norm_sub_fderiv_le_of_isLipschitzJacobianOn (hconv : Convex ℝ C)
    (hlip : IsLipschitzJacobianOn L_F F C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖F x - F y - fderiv ℝ F y (x - y)‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2 := by
  let g : ℝ → W := fun t ↦ F (y + t • (x - y)) - F y - t • fderiv ℝ F y (x - y)
  let g' : ℝ → W := fun t ↦ (fderiv ℝ F (y + t • (x - y)) - fderiv ℝ F y) (x - y)
  let B : ℝ → ℝ := fun t ↦ (L_F / 2) * ‖x - y‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L_F * ‖x - y‖ ^ 2 * t
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hF_t : HasDerivAt (fun s : ℝ ↦ F (y + s • (x - y)))
        (fderiv ℝ F (y + t • (x - y)) (x - y)) t :=
      (hlip.differentiable (y + t • (x - y))).hasFDerivAt.comp_hasDerivAt t hline
    exact (hF_t.sub_const (F y)).sub (by simpa using (hasDerivAt_id t).smul_const _)
  have hB_deriv (t : ℝ) : HasDerivAt B (B' t) t := by
    convert (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).const_mul
      ((L_F / 2) * ‖x - y‖ ^ 2) using 1; simp only [B']; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := fun t ht ↦ by
    have hmem : y + t • (x - y) ∈ C := by
      rw [show y + t • (x - y) = (1 - t) • y + t • x by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hconv hy hx (sub_nonneg.2 ht.2.le) ht.1 (sub_add_cancel 1 t)
    calc ‖g' t‖ ≤ ‖fderiv ℝ F (y + t • (x - y)) - fderiv ℝ F y‖ * ‖x - y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_F * ‖(y + t • (x - y)) - y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hlip.norm_fderiv_sub_le hmem hy) (norm_nonneg _)
      _ = B' t := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; simp [B']; ring
  simpa [g, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
    (by simp [g, B]) hB_deriv hbound (right_mem_Icc.2 zero_le_one)
/-- Upper quadratic error bound `‖F x‖ - ‖F y + fderiv ℝ F y (x - y)‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2`. -/
theorem norm_sub_linearized_le_of_isLipschitzJacobianOn (hconv : Convex ℝ C)
    (hlip : IsLipschitzJacobianOn L_F F C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖F x‖ - ‖F y + fderiv ℝ F y (x - y)‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2 :=
  (norm_sub_norm_le _ _).trans <| by
    rw [sub_add_eq_sub_sub]; exact norm_sub_fderiv_le_of_isLipschitzJacobianOn hconv hlip hx hy
/-- Unconstrained (`C = Set.univ`) specialization of linearized upper bound. -/
theorem norm_sub_linearized_le_univ (hlip : IsLipschitzJacobianOn L_F F Set.univ) (x y : E) :
    ‖F x‖ - ‖F y + fderiv ℝ F y (x - y)‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2 :=
  norm_sub_linearized_le_of_isLipschitzJacobianOn convex_univ hlip (mem_univ x) (mem_univ y)
/-- Reverse quadratic bound `‖F y + fderiv ℝ F y (x - y)‖ - ‖F x‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2`. -/
theorem norm_linearized_sub_le_of_isLipschitzJacobianOn (hconv : Convex ℝ C)
    (hlip : IsLipschitzJacobianOn L_F F C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖F y + fderiv ℝ F y (x - y)‖ - ‖F x‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2 :=
  (norm_sub_norm_le _ _).trans <| by
    rw [norm_sub_rev, sub_add_eq_sub_sub]
    exact norm_sub_fderiv_le_of_isLipschitzJacobianOn hconv hlip hx hy
/-- Majorization of `(constrainedLSObjective F C x).toReal` by the linearized quadratic model. -/
theorem toReal_constrainedLSObjective_le_linearized (hconv : Convex ℝ C)
    (hlip : IsLipschitzJacobianOn L_F F C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    (constrainedLSObjective F C x).toReal ≤
      ‖F y + fderiv ℝ F y (x - y)‖ + (L_F / 2) * ‖x - y‖ ^ 2 := by
  rw [toReal_constrainedLSObjective_of_mem hx]
  linarith [norm_sub_linearized_le_of_isLipschitzJacobianOn hconv hlip hx hy]
end LipschitzJacobian

/-- The sublevel set `{x | h x ≤ h x₀}` of an extended-real functional `h : E → EReal` at `x₀`. -/
@[expose] def sublevelSet {E : Type*} (h : E → EReal) (x₀ : E) : Set E := {x | h x ≤ h x₀}
theorem sublevelSet_def {E : Type*} (h : E → EReal) (x₀ : E) :
    sublevelSet h x₀ = {x | h x ≤ h x₀} := rfl
@[simp, grind =] theorem mem_sublevelSet_iff {E : Type*} {h : E → EReal} {x₀ x : E} :
    x ∈ sublevelSet h x₀ ↔ h x ≤ h x₀ := Iff.rfl
section ProxMoreauDefs
variable {E : Type*} [NormedAddCommGroup E]
/-- The `μ`-parameterized Moreau–Yosida resolvent set of `h : E → EReal` at `x : E`. -/
@[expose] noncomputable def moreauResolventMu (μ : ℝ) (h : E → EReal) (x : E) : Set E :=
  TauCeti.moreauYosidaResolvent h (Real.toNNReal μ⁻¹) x
theorem moreauResolventMu_def (μ : ℝ) (h : E → EReal) (x : E) :
    moreauResolventMu μ h x = TauCeti.moreauYosidaResolvent h (Real.toNNReal μ⁻¹) x := rfl
/-- The `μ`-parameterized proximal operator `prox_{μ h}(x)` of `h : E → EReal` at `x : E`. -/
@[expose] noncomputable def proxMu (μ : ℝ) (h : E → EReal) (x : E) : E :=
  TauCeti.proximalMap h (Real.toNNReal μ⁻¹) x
theorem proxMu_def (μ : ℝ) (h : E → EReal) (x : E) :
    proxMu μ h x = TauCeti.proximalMap h (Real.toNNReal μ⁻¹) x := rfl
/-- The `μ`-parameterized real Moreau envelope `h_μ(x)` of `h : E → EReal` at `x : E`. -/
@[expose] noncomputable def moreauEnvMu (μ : ℝ) (h : E → EReal) (x : E) : ℝ :=
  TauCeti.moreauEnvelope h (Real.toNNReal μ⁻¹) x
theorem moreauEnvMu_def (μ : ℝ) (h : E → EReal) (x : E) :
    moreauEnvMu μ h x = TauCeti.moreauEnvelope h (Real.toNNReal μ⁻¹) x := rfl
private lemma coe_edist_sq_div_toNNReal_inv {μ : ℝ} (hμ : 0 < μ) (x z : E) :
    ((edist x z ^ 2 / (2 * ((Real.toNNReal μ⁻¹ : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      (((μ / 2) * ‖z - x‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 (inv_pos.2 hμ)),
    Real.coe_toNNReal μ⁻¹ (inv_pos.2 hμ).le, dist_eq_norm, norm_sub_rev x z]
  congr 1; field_simp [hμ.ne']
/-- Variational characterization of `moreauResolventMu μ h x` for `0 < μ`. -/
theorem mem_moreauResolventMu_iff {μ : ℝ} (hμ : 0 < μ) {h : E → EReal} {x y : E} :
    y ∈ moreauResolventMu μ h x ↔ ∀ z, h y + (((μ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      h z + (((μ / 2) * ‖z - x‖ ^ 2 : ℝ) : EReal) := by
  rw [moreauResolventMu_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  exact forall_congr' fun z ↦ by
    rw [coe_edist_sq_div_toNNReal_inv hμ x y, coe_edist_sq_div_toNNReal_inv hμ x z]
private lemma shifted_proper_lsc {L_F : ℝ} {h : E → EReal}
    (hproper : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h) :
    TauCeti.IsProper (fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨TauCeti.isProper_iff.2 ⟨fun z ↦ ereal_add_ne_bot (hproper.ne_bot z)
      (EReal.coe_ne_bot _), ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hproper.exists_ne_top; exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  · exact hlsc.add' (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
end ProxMoreauDefs
section WeakConvexityEReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Extended-real `μ`-weak convexity: `x ↦ h x + (μ / 2) * ‖x‖ ^ 2` has convex real epigraph. -/
@[expose] def IsWeaklyConvexEReal (μ : ℝ) (h : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | h p.1 + (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)}
theorem isWeaklyConvexEReal_def (μ : ℝ) (h : E → EReal) : IsWeaklyConvexEReal μ h =
    Convex ℝ {p : E × ℝ | h p.1 + (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := rfl
@[simp, grind =] theorem isWeaklyConvexEReal_iff {μ : ℝ} {h : E → EReal} : IsWeaklyConvexEReal μ h ↔
    Convex ℝ {p : E × ℝ | h p.1 + (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := Iff.rfl
/-- For `h` avoiding `⊥`, `IsWeaklyConvexEReal μ h ↔ TauCeti.GeodesicallyConvex (-μ) h`. -/
theorem isWeaklyConvexEReal_iff_geodesicallyConvex {μ : ℝ} {h : E → EReal} (hbot : ∀ x, h x ≠ ⊥) :
    IsWeaklyConvexEReal μ h ↔ TauCeti.GeodesicallyConvex (-μ) h := by
  rw [isWeaklyConvexEReal_iff, TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot]
  have hshift (z : E) : h z - (((-μ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) =
      h z + (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
  simp_rw [hshift]
/-- **Weak convexity of `constrainedLSObjective`** under `SatisfiesMPGNAssumption L_F F C`. -/
theorem isWeaklyConvexEReal_constrainedLSObjective {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {L_F : ℝ} {F : E → W} {C : Set E}
    (hass : SatisfiesMPGNAssumption L_F F C) :
    IsWeaklyConvexEReal L_F (constrainedLSObjective F C) := by
  have hconv := hass.convex; have hlip := hass.lipschitzJacobian
  rw [isWeaklyConvexEReal_iff]; rintro ⟨x, rx⟩ hx_epi ⟨y, ry⟩ hy_epi a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx_epi hy_epi ⊢
  have hmemC {u : E} {ru : ℝ} (hu : constrainedLSObjective F C u +
      (((L_F / 2) * ‖u‖ ^ 2 : ℝ) : EReal) ≤ (ru : EReal)) : u ∈ C := by
    by_contra hnot; rw [constrainedLSObjective_of_notMem hnot, EReal.top_add_coe] at hu
    exact not_le_of_gt (EReal.coe_lt_top ru) hu
  have hxC := hmemC hx_epi; have hyC := hmemC hy_epi
  set z : E := a • x + b • y; have hzC : z ∈ C := hconv hxC hyC ha hb hab
  rw [constrainedLSObjective_of_mem hxC, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_epi
  rw [constrainedLSObjective_of_mem hyC, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_epi
  rw [constrainedLSObjective_of_mem hzC, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hxz : x - z = b • (x - y) := by
    rw [show x - z = (a + b) • x - (a • x + b • y) by rw [hab, one_smul]]; module
  have hyz : y - z = (-a) • (x - y) := by
    rw [show y - z = (a + b) • y - (a • x + b • y) by rw [hab, one_smul]]; module
  let J := fderiv ℝ F z; have hcomb_F : F z = a • (F z + J (x - z)) + b • (F z + J (y - z)) := by
    have hzero : a • (x - z) + b • (y - z) = 0 := by rw [hxz, hyz]; module
    calc F z = (a + b) • F z + J (a • (x - z) + b • (y - z)) := by rw [hab, one_smul, hzero]; simp
      _ = a • (F z + J (x - z)) + b • (F z + J (y - z)) := by
          rw [map_add, map_smul, map_smul, add_smul, smul_add, smul_add]; abel
  have htri : ‖F z‖ ≤ a * ‖F z + J (x - z)‖ + b * ‖F z + J (y - z)‖ := by
    conv_lhs => rw [hcomb_F]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hlin_x := norm_linearized_sub_le_of_isLipschitzJacobianOn hconv hlip hxC hzC
  have hlin_y := norm_linearized_sub_le_of_isLipschitzJacobianOn hconv hlip hyC hzC
  rw [show ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]] at hlin_x
  rw [show ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 by
    rw [hyz, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]] at hlin_y
  have hsec : ‖F z‖ ≤ a * ‖F x‖ + b * ‖F y‖ + (L_F / 2) * a * b * ‖x - y‖ ^ 2 := by
    have hsum : a * ((L_F / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * ((L_F / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) = (L_F / 2) * a * b * (a + b) * ‖x - y‖ ^ 2 := by
      ring
    rw [hab, mul_one] at hsum
    linarith [htri, mul_le_mul_of_nonneg_left hlin_x ha, mul_le_mul_of_nonneg_left hlin_y hb, hsum]
  have hpar : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  change ‖F z‖ + L_F / 2 * ‖z‖ ^ 2 ≤ a * rx + b * ry; rw [show z = a • x + b • y from rfl] at hsec ⊢
  rw [hpar]; nlinarith [mul_le_mul_of_nonneg_left hx_epi ha, mul_le_mul_of_nonneg_left hy_epi hb]
end WeakConvexityEReal
section WeaklyConvexMoreauSmoothness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L_F μ : ℝ} {h : E → EReal}
/-- On nonempty closed convex `C ⊆ E` with `0 < μ`, `proxMu μ (charIndicator C) = metricProj C`. -/
theorem proxMu_charIndicator_eq_metricProj {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (hμ : 0 < μ) (x : E) :
    proxMu μ (VariationalAnalysis.charIndicator C) x = Optimization.metricProj C x := by
  have hprop : TauCeti.IsProper (VariationalAnalysis.charIndicator C) := let ⟨x₀, hx₀⟩ := hne
    TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, by simp [hx₀]⟩
  symm; rw [proxMu_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed)
    (Real.toNNReal_pos.2 (inv_pos.2 hμ)), ← moreauResolventMu_def, mem_moreauResolventMu_iff hμ]
  intro z; set p := Optimization.metricProj C x
  rw [VariationalAnalysis.charIndicator_of_mem (Optimization.metricProj_mem hne hclosed hconv x),
    zero_add]; by_cases hzC : z ∈ C
  · rw [VariationalAnalysis.charIndicator_of_mem hzC, zero_add, EReal.coe_le_coe_iff]
    have hvi : ⟪x - p, z - p⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hzC
    have hid : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪x - p, z - p⟫_ℝ + ‖x - p‖ ^ 2 := by
      rw [show z - x = (z - p) - (x - p) by abel, norm_sub_sq_real, real_inner_comm (z - p) (x - p)]
    exact mul_le_mul_of_nonneg_left
      (by rw [norm_sub_rev p x, hid]; nlinarith [sq_nonneg ‖z - p‖]) (by positivity)
  · rw [charIndicator_of_notMem hzC, EReal.top_add_coe]; exact le_top
omit [CompleteSpace E] in
private lemma quad_shift_real (hdiff : 0 < μ - L_F) (x z : E) :
    (μ / 2) * ‖z - x‖ ^ 2 = (L_F / 2) * ‖z‖ ^ 2 +
      ((μ - L_F) / 2) * ‖z - (μ / (μ - L_F)) • x‖ ^ 2 - (μ * L_F / (2 * (μ - L_F))) * ‖x‖ ^ 2 := by
  have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq
    (a := -(L_F / 2)) (b := μ / 2) (by linarith) x z
  have h1 : -(L_F / 2) + μ / 2 = (μ - L_F) / 2 := by ring
  have h2 : (μ / 2) / ((μ - L_F) / 2) = μ / (μ - L_F) := by field_simp [hdiff.ne']
  have h3 : -(L_F / 2) * (μ / 2) / ((μ - L_F) / 2) = -(μ * L_F / (2 * (μ - L_F))) := by
    field_simp [hdiff.ne']
  rw [h1, h2, h3, norm_sub_rev x z] at hcs; linarith
omit [CompleteSpace E] in
private lemma moreauResolventMu_eq_shifted (hbot : ∀ z, h z ≠ ⊥) (hμ_pos : 0 < μ)
    (hdiff : 0 < μ - L_F) (x : E) : moreauResolventMu μ h x =
      TauCeti.moreauYosidaResolvent (fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (μ - L_F)⁻¹) ((μ / (μ - L_F)) • x) := by
  ext p; rw [← moreauResolventMu_def, mem_moreauResolventMu_iff hμ_pos,
    mem_moreauResolventMu_iff hdiff]; refine forall_congr' fun z ↦ ?_
  have hpen (w : E) : h w + (((μ / 2) * ‖w - x‖ ^ 2 : ℝ) : EReal) =
      ((h w + (((L_F / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) +
        ((((μ - L_F) / 2) * ‖w - (μ / (μ - L_F)) • x‖ ^ 2 : ℝ) : EReal)) -
        (((μ * L_F / (2 * (μ - L_F))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rcases eq_or_ne (h w) ⊤ with hwt | hwt
    · rw [hwt, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe]
    · rw [← EReal.coe_toReal hwt (hbot w), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith [quad_shift_real hdiff x w]
  rw [hpen p, hpen z]; set c : ℝ := (μ * L_F / (2 * (μ - L_F))) * ‖x‖ ^ 2
  refine ⟨fun hpz ↦ ?_, fun hpz ↦ EReal.sub_le_sub hpz le_rfl⟩
  have h' := add_le_add_left hpz (c : EReal)
  rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h'
section Lemma3
variable (hproper : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
  (hwc : IsWeaklyConvexEReal L_F h) (hLF : 0 ≤ L_F) (hμ : L_F < μ)
include hproper hlsc hwc hLF hμ
/-- **Existence and uniqueness of the `μ`-proximal point** when `0 ≤ L_F < μ`. -/
theorem existsUnique_mem_moreauResolventMu (x : E) : ∃! p : E, p ∈ moreauResolventMu μ h x := by
  rw [moreauResolventMu_eq_shifted hproper.ne_bot (lt_of_le_of_lt hLF hμ) (sub_pos.2 hμ) x]
  obtain ⟨hψ_prop, hψ_lsc⟩ := shifted_proper_lsc (L_F := L_F) hproper hlsc
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent hψ_prop (isWeaklyConvexEReal_iff.1 hwc)
    hψ_lsc (Real.toNNReal_pos.2 (inv_pos.2 (sub_pos.2 hμ))) _
/-- Under `0 ≤ L_F < μ`, `proxMu μ h x` belongs to `moreauResolventMu μ h x`. -/
theorem proxMu_mem_moreauResolventMu (x : E) : proxMu μ h x ∈ moreauResolventMu μ h x :=
  TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauResolventMu hproper hlsc hwc hLF hμ x).exists
private lemma apply_proxMu_ne_top (x : E) : h (proxMu μ h x) ≠ ⊤ :=
  TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
    (proxMu_mem_moreauResolventMu hproper hlsc hwc hLF hμ x)
    (TauCeti.moreauYosida_ne_top_of_isProper hproper
      (Real.toNNReal_pos.2 (inv_pos.2 (lt_of_le_of_lt hLF hμ))) x)
private lemma proxMu_eq_shifted (x : E) :
    proxMu μ h x = TauCeti.proximalMap (fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
      (Real.toNNReal (μ - L_F)⁻¹) ((μ / (μ - L_F)) • x) := by
  have huniq := existsUnique_mem_moreauResolventMu hproper hlsc hwc hLF hμ x
  have hres := moreauResolventMu_eq_shifted hproper.ne_bot (lt_of_le_of_lt hLF hμ) (sub_pos.2 hμ) x
  exact huniq.unique (proxMu_mem_moreauResolventMu hproper hlsc hwc hLF hμ x)
    (by rw [hres]; exact TauCeti.proximalMap_mem_of_nonempty (hres ▸ huniq.exists))
/-- **Attainment formula for `moreauEnvMu`** when `0 ≤ L_F < μ`. -/
theorem moreauEnvMu_eq (x : E) :
    moreauEnvMu μ h x = (h (proxMu μ h x)).toReal + (μ / 2) * ‖proxMu μ h x - x‖ ^ 2 := by
  set p := proxMu μ h x; have hp_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proxMu_mem_moreauResolventMu hproper hlsc hwc hLF hμ x)).2
  rw [coe_edist_sq_div_toNNReal_inv (lt_of_le_of_lt hLF hμ) x p,
    ← EReal.coe_toReal (apply_proxMu_ne_top hproper hlsc hwc hLF hμ x) (hproper.ne_bot p),
    ← EReal.coe_add] at hp_eq
  rw [moreauEnvMu_def, TauCeti.moreauEnvelope_def, ← hp_eq, EReal.toReal_coe]
private lemma moreauEnvMu_eq_shifted (x : E) :
    moreauEnvMu μ h x = TauCeti.moreauEnvelope (fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
      (Real.toNNReal (μ - L_F)⁻¹) ((μ / (μ - L_F)) • x) -
      (μ * L_F / (2 * (μ - L_F))) * ‖x‖ ^ 2 := by
  have hdiff : 0 < μ - L_F := sub_pos.2 hμ
  set ψ : E → EReal := fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  set σ : ℝ≥0 := Real.toNNReal (μ - L_F)⁻¹; set x' : E := (μ / (μ - L_F)) • x
  obtain ⟨hψ_prop, hψ_lsc⟩ := shifted_proper_lsc (L_F := L_F) hproper hlsc
  have henv := TauCeti.moreauEnvelope_eq_toReal_add_div hψ_prop (isWeaklyConvexEReal_iff.1 hwc)
    hψ_lsc (Real.toNNReal_pos.2 (inv_pos.2 hdiff)) x'
  rw [← proxMu_eq_shifted hproper hlsc hwc hLF hμ x, Real.coe_toNNReal _ (inv_pos.2 hdiff).le]
    at henv; set p := proxMu μ h x
  have hψp : (ψ p).toReal = (h p).toReal + (L_F / 2) * ‖p‖ ^ 2 := by
    change (h p + (((L_F / 2) * ‖p‖ ^ 2 : ℝ) : EReal)).toReal = _
    rw [← EReal.coe_toReal (apply_proxMu_ne_top hproper hlsc hwc hLF hμ x) (hproper.ne_bot p),
      ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have hdiv : ‖x' - p‖ ^ 2 / (2 * (μ - L_F)⁻¹) = ((μ - L_F) / 2) * ‖p - x'‖ ^ 2 := by
    rw [norm_sub_rev]; field_simp [hdiff.ne']
  rw [moreauEnvMu_eq hproper hlsc hwc hLF hμ x, henv, hψp, hdiv]
  linarith [quad_shift_real hdiff x p]
/-- **Fréchet gradient of `moreauEnvMu`**: `μ • (x - proxMu μ h x)` for `0 ≤ L_F < μ`. -/
theorem hasGradientAt_moreauEnvMu (x : E) :
    HasGradientAt (moreauEnvMu μ h) (μ • (x - proxMu μ h x)) x := by
  have hdiff : 0 < μ - L_F := sub_pos.2 hμ; have hd_ne : μ - L_F ≠ 0 := hdiff.ne'
  set s : ℝ := μ / (μ - L_F); set σ : ℝ≥0 := Real.toNNReal (μ - L_F)⁻¹
  have hσ : 0 < σ := Real.toNNReal_pos.2 (inv_pos.2 hdiff)
  have hσ_coe : (σ : ℝ) = (μ - L_F)⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hdiff).le
  set ψ : E → EReal := fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_lsc⟩ := shifted_proper_lsc (L_F := L_F) hproper hlsc
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop (isWeaklyConvexEReal_iff.1 hwc)
    hψ_lsc hσ (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have hquad : HasFDerivAt (fun y : E ↦ (μ * L_F / (2 * (μ - L_F))) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((μ * L_F / (μ - L_F)) • x)) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
      (μ * L_F / (2 * (μ - L_F))) using 1; ext d
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp [hd_ne]; ring
  rw [show moreauEnvMu μ h = (TauCeti.moreauEnvelope ψ σ ∘ (s • ·)) -
      (fun y : E ↦ (μ * L_F / (2 * (μ - L_F))) * ‖y‖ ^ 2) from
      funext fun y ↦ moreauEnvMu_eq_shifted hproper hlsc hwc hLF hμ y,
    hasGradientAt_iff_hasFDerivAt]; convert hcomp.sub hquad using 1
  rw [proxMu_eq_shifted hproper hlsc hwc hLF hμ x]; set p := TauCeti.proximalMap ψ σ (s • x); ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left]; rw [hσ_coe, inv_inv]; simp only [s]
  field_simp [hd_ne]; ring
/-- Gradient formula `∇ (moreauEnvMu μ h) x = μ • (x - proxMu μ h x)` for `0 ≤ L_F < μ`. -/
theorem gradient_moreauEnvMu (x : E) : ∇ (moreauEnvMu μ h) x = μ • (x - proxMu μ h x) :=
  (hasGradientAt_moreauEnvMu hproper hlsc hwc hLF hμ x).gradient
/-- **Lipschitz continuity of `∇ (moreauEnvMu μ h)`** with constant `max μ (μ * L_F / (μ - L_F))`.
-/
theorem lipschitzWith_gradient_moreauEnvMu :
    LipschitzWith (Real.toNNReal (max μ (μ * L_F / (μ - L_F)))) (∇ (moreauEnvMu μ h)) := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt hLF hμ; have hdiff : 0 < μ - L_F := sub_pos.2 hμ
  set s : ℝ := μ / (μ - L_F); have hs_pos : 0 < s := div_pos hμ_pos hdiff
  set σ : ℝ≥0 := Real.toNNReal (μ - L_F)⁻¹; have hσ : 0 < σ := Real.toNNReal_pos.2 (inv_pos.2 hdiff)
  set ψ : E → EReal := fun z ↦ h z + (((L_F / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_lsc⟩ := shifted_proper_lsc (L_F := L_F) hproper hlsc
  set L : ℝ := max μ (μ * L_F / (μ - L_F))
  have hL_nn : 0 ≤ L := le_trans hμ_pos.le (le_max_left _ _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm,
    gradient_moreauEnvMu hproper hlsc hwc hLF hμ x, gradient_moreauEnvMu hproper hlsc hwc hLF hμ y,
    proxMu_eq_shifted hproper hlsc hwc hLF hμ x, proxMu_eq_shifted hproper hlsc hwc hLF hμ y]
  set p := TauCeti.proximalMap ψ σ (s • x); set q := TauCeti.proximalMap ψ σ (s • y)
  set d : E := x - y; set u : E := p - q; have hfirm : ‖u‖ ^ 2 ≤ s * ⟪u, d⟫_ℝ := by
    have hf := TauCeti.norm_proximalMap_sub_sq_le_inner hψ_prop (isWeaklyConvexEReal_iff.1 hwc)
      hψ_lsc hσ (s • x) (s • y)
    rwa [show s • x - s • y = s • d by simp only [d, smul_sub], real_inner_smul_right] at hf
  have hbound : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2 + (1 - 2 / s) * ‖u‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hfirm (by positivity : (0 : ℝ) ≤ 2 / s)
    rw [← mul_assoc, div_mul_cancel₀ 2 hs_pos.ne'] at hm
    linarith [norm_sub_sq_real d u, real_inner_comm d u]
  rw [show μ • (x - p) - μ • (y - q) = μ • (d - u) by simp only [d, u]; module,
    norm_smul, Real.norm_of_nonneg hμ_pos.le]; have hsq : (μ * ‖d - u‖) ^ 2 ≤ (L * ‖d‖) ^ 2 := by
    rw [mul_pow, mul_pow]; by_cases h12 : 1 - 2 / s ≤ 0
    · exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u‖] : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2)
        (sq_nonneg μ)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hμ_pos.le (le_max_left _ _) 2) (sq_nonneg ‖d‖))
    · push Not at h12
      have hlipP := (TauCeti.lipschitzWith_proximalMap hψ_prop (isWeaklyConvexEReal_iff.1 hwc)
        hψ_lsc hσ).dist_le_mul (s • x) (s • y)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, show s • x - s • y = s • d by
        simp only [d, smul_sub], norm_smul, Real.norm_of_nonneg hs_pos.le] at hlipP
      have hu_sq : ‖u‖ ^ 2 ≤ s ^ 2 * ‖d‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hlipP 2
      have hcoef : μ ^ 2 * (1 + (1 - 2 / s) * s ^ 2) = (μ * L_F / (μ - L_F)) ^ 2 := by
        have hs1 : 1 + (1 - 2 / s) * s ^ 2 = (s - 1) ^ 2 := by field_simp [hs_pos.ne']; ring
        have hs2 : s - 1 = L_F / (μ - L_F) := by simp only [s]; field_simp [hdiff.ne']; ring
        rw [hs1, hs2]; field_simp [hdiff.ne']
      calc μ ^ 2 * ‖d - u‖ ^ 2 ≤ μ ^ 2 * ((1 + (1 - 2 / s) * s ^ 2) * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg μ)
        _ = (μ * L_F / (μ - L_F)) ^ 2 * ‖d‖ ^ 2 := by rw [← mul_assoc, hcoef]
        _ ≤ L ^ 2 * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2) (sq_nonneg ‖d‖)
  exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hL_nn (norm_nonneg d))).2
/-- **`C¹` smoothness of `moreauEnvMu`** (`ContDiff ℝ 1`) when `0 ≤ L_F < μ`. -/
theorem contDiff_one_moreauEnvMu : ContDiff ℝ 1 (moreauEnvMu μ h) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_moreauEnvMu hproper hlsc hwc hLF hμ x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (moreauEnvMu μ h) =
      fun x ↦ InnerProductSpace.toDual ℝ E (∇ (moreauEnvMu μ h) x) := funext fun x ↦ by
    rw [gradient_moreauEnvMu hproper hlsc hwc hLF hμ x]
    exact (hasGradientAt_moreauEnvMu hproper hlsc hwc hLF hμ x).hasFDerivAt.fderiv
  rw [hfderiv]; exact (InnerProductSpace.toDual ℝ E).continuous.comp
    (lipschitzWith_gradient_moreauEnvMu hproper hlsc hwc hLF hμ).continuous
end Lemma3

section ConstrainedLSMoreau
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → W} {C : Set E}
omit [CompleteSpace E] in
private lemma lsData (hass : SatisfiesMPGNAssumption L_F F C) :
    TauCeti.IsProper (constrainedLSObjective F C) ∧
      LowerSemicontinuous (constrainedLSObjective F C) ∧
      IsWeaklyConvexEReal L_F (constrainedLSObjective F C) :=
  ⟨isProper_constrainedLSObjective hass.nonempty, lowerSemicontinuous_constrainedLSObjective
    hass.isClosed hass.lipschitzJacobian.differentiable.continuous.continuousOn,
    isWeaklyConvexEReal_constrainedLSObjective hass⟩
section WithAss
variable (hass : SatisfiesMPGNAssumption L_F F C) (hμ : L_F < μ)
include hass hμ
theorem existsUnique_mem_moreauResolventMu_constrainedLSObjective (x : E) :
    ∃! p : E, p ∈ moreauResolventMu μ (constrainedLSObjective F C) x :=
  existsUnique_mem_moreauResolventMu (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ x
theorem proxMu_mem_moreauResolventMu_constrainedLSObjective (x : E) :
    proxMu μ (constrainedLSObjective F C) x ∈ moreauResolventMu μ (constrainedLSObjective F C) x :=
  proxMu_mem_moreauResolventMu (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ x
/-- Feasibility `proxMu μ (constrainedLSObjective F C) x ∈ C` for `L_F < μ`. -/
theorem proxMu_constrainedLSObjective_mem (x : E) :
    proxMu μ (constrainedLSObjective F C) x ∈ C := by
  by_contra hnot; exact apply_proxMu_ne_top (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ x (constrainedLSObjective_of_notMem hnot)
/-- Real optimality inequality for `proxMu μ (constrainedLSObjective F C) x` against `z ∈ C`. -/
theorem norm_proxMu_constrainedLSObjective_add_le (x : E) {z : E} (hz : z ∈ C) :
    ‖F (proxMu μ (constrainedLSObjective F C) x)‖ +
        (μ / 2) * ‖proxMu μ (constrainedLSObjective F C) x - x‖ ^ 2 ≤
      ‖F z‖ + (μ / 2) * ‖z - x‖ ^ 2 := by
  have hmem := (mem_moreauResolventMu_iff (lt_of_le_of_lt hass.lipschitzJacobian.nonneg hμ)).1
    (proxMu_mem_moreauResolventMu_constrainedLSObjective hass hμ x) z
  rwa [constrainedLSObjective_of_mem (proxMu_constrainedLSObjective_mem hass hμ x),
    constrainedLSObjective_of_mem hz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hmem
theorem moreauEnvMu_constrainedLSObjective_eq (x : E) :
    moreauEnvMu μ (constrainedLSObjective F C) x = ‖F (proxMu μ (constrainedLSObjective F C) x)‖ +
      (μ / 2) * ‖proxMu μ (constrainedLSObjective F C) x - x‖ ^ 2 := by
  rw [moreauEnvMu_eq (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ x,
    toReal_constrainedLSObjective_of_mem (proxMu_constrainedLSObjective_mem hass hμ x)]
theorem hasGradientAt_moreauEnvMu_constrainedLSObjective (x : E) :
    HasGradientAt (moreauEnvMu μ (constrainedLSObjective F C))
      (μ • (x - proxMu μ (constrainedLSObjective F C) x)) x :=
  hasGradientAt_moreauEnvMu (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ x
theorem gradient_moreauEnvMu_constrainedLSObjective (x : E) :
    ∇ (moreauEnvMu μ (constrainedLSObjective F C)) x =
      μ • (x - proxMu μ (constrainedLSObjective F C) x) :=
  (hasGradientAt_moreauEnvMu_constrainedLSObjective hass hμ x).gradient
theorem contDiff_one_moreauEnvMu_constrainedLSObjective :
    ContDiff ℝ 1 (moreauEnvMu μ (constrainedLSObjective F C)) :=
  contDiff_one_moreauEnvMu (lsData hass).1 (lsData hass).2.1 (lsData hass).2.2
    hass.lipschitzJacobian.nonneg hμ
end WithAss
end ConstrainedLSMoreau
end WeaklyConvexMoreauSmoothness

section HilbertSubdifferentials
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → EReal}
/-- Riesz-identified Fréchet (regular) subdifferential $\widehat{\partial} f(x) \subseteq E$. -/
@[expose] def hilbertFrechetSubdiff (f : E → EReal) (x : E) : Set E :=
  {g | InnerProductSpace.toDual ℝ E g ∈ frechetSubdiff f x}
theorem hilbertFrechetSubdiff_def (f : E → EReal) (x : E) :
    hilbertFrechetSubdiff f x = {g | InnerProductSpace.toDual ℝ E g ∈ frechetSubdiff f x} := rfl
@[grind =] theorem toDual_mem_frechetSubdiff_iff {x g : E} :
    InnerProductSpace.toDual ℝ E g ∈ frechetSubdiff f x ↔ g ∈ hilbertFrechetSubdiff f x := Iff.rfl
theorem mem_hilbertFrechetSubdiff_iff_eventually {x g : E} :
    g ∈ hilbertFrechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  rw [hilbertFrechetSubdiff_def, mem_ofPred_eq, mem_frechetSubdiff_iff]
  simp only [InnerProductSpace.toDual_apply_apply]
/-- Riesz-identified Mordukhovich (limiting) subdifferential $\partial f(x) \subseteq E$. -/
@[expose] def hilbertLimitingSubdiff (f : E → EReal) (x : E) : Set E :=
  {g | InnerProductSpace.toDual ℝ E g ∈ limitingSubdiff f x}
theorem hilbertLimitingSubdiff_def (f : E → EReal) (x : E) :
    hilbertLimitingSubdiff f x = {g | InnerProductSpace.toDual ℝ E g ∈ limitingSubdiff f x} := rfl
@[grind =] theorem toDual_mem_limitingSubdiff_iff {x g : E} :
    InnerProductSpace.toDual ℝ E g ∈ limitingSubdiff f x ↔ g ∈ hilbertLimitingSubdiff f x := Iff.rfl
/-- Sequential closure characterization of `hilbertLimitingSubdiff f x`. -/
theorem mem_hilbertLimitingSubdiff_iff {x g : E} :
    g ∈ hilbertLimitingSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u : ℕ → E) (gSeq : ℕ → E), (∀ k, gSeq k ∈ hilbertFrechetSubdiff f (u k)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal) ∧
        Tendsto gSeq atTop (𝓝 g) := by
  rw [hilbertLimitingSubdiff_def, mem_ofPred_eq, mem_limitingSubdiff_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; let e := InnerProductSpace.toDual ℝ E
  refine ⟨fun ⟨u, η, hmem, hu, hval, hη⟩ ↦ ⟨u, fun k ↦ e.symm (η k), fun k ↦ ?_, hu, hval, ?_⟩,
    fun ⟨u, gSeq, hmem, hu, hval, hg⟩ ↦ ⟨u, fun k ↦ e (gSeq k), hmem, hu, hval,
      (e.continuous.tendsto g).comp hg⟩⟩
  · change e (e.symm (η k)) ∈ frechetSubdiff f (u k); simpa using hmem k
  · have hlim := (e.symm.continuous.tendsto (e g)).comp hη
    rwa [LinearIsometryEquiv.symm_apply_apply] at hlim
/-- Sequential graph closure (robustness) of `hilbertLimitingSubdiff`. -/
theorem mem_hilbertLimitingSubdiff_of_tendsto {x g : E} {u gSeq : ℕ → E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmem : ∀ k, gSeq k ∈ hilbertLimitingSubdiff f (u k))
    (hu : Tendsto u atTop (𝓝 x)) (hval : Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal))
    (hg : Tendsto gSeq atTop (𝓝 g)) : g ∈ hilbertLimitingSubdiff f x :=
  mem_limitingSubdiff_of_tendsto hbot htop hmem hu hval
    (((InnerProductSpace.toDual ℝ E).continuous.tendsto g).comp hg)
private lemma coe_le_sub_coe_iff (z : EReal) (A B : ℝ) :
    (B : EReal) ≤ z - (A : EReal) ↔ ((A + B : ℝ) : EReal) ≤ z := by
  induction z with
  | bot | top => simp
  | coe _ =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
/-- **`liminf` difference-quotient characterization of `hilbertFrechetSubdiff`**. -/
theorem mem_hilbertFrechetSubdiff_iff_liminf {x g : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    g ∈ hilbertFrechetSubdiff f x ↔ (0 : EReal) ≤ Filter.liminf (fun y ↦
      (f y - (((f x).toReal + ⟪g, y - x⟫_ℝ : ℝ) : EReal)) / ((‖x - y‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  rw [mem_hilbertFrechetSubdiff_iff_eventually, Filter.le_liminf_iff']
  simp only [hbot, htop, ne_eq, not_false_eq_true, true_and]
  have hpointwise : ∀ {y : E} (hy : y ≠ x) (ε : ℝ), ((-ε : ℝ) : EReal) ≤
      (f y - (((f x).toReal + ⟪g, y - x⟫_ℝ : ℝ) : EReal)) / ((‖x - y‖ : ℝ) : EReal) ↔
      (((f x).toReal + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := fun {y} hy ε ↦ by
    rw [EReal.le_div_iff_mul_le (EReal.coe_pos.2 (norm_sub_pos_iff.2 (Ne.symm hy)))
      (EReal.coe_ne_top _), ← EReal.coe_mul, coe_le_sub_coe_iff, norm_sub_rev x y,
      show (f x).toReal + ⟪g, y - x⟫_ℝ + -ε * ‖y - x‖ =
        (f x).toReal + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ by ring]
  refine ⟨fun h c hc ↦ ?_, fun h ε hε ↦ ?_⟩
  · set c' : EReal := max c ((-1 : ℝ) : EReal)
    have hc'_lt : c' < 0 := max_lt hc (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num)
    have hc'_bot : c' ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right c _)
    have hc'_top : c' ≠ ⊤ := ne_top_of_lt hc'_lt; let ε : ℝ := -c'.toReal
    have hlt0 : ((c'.toReal : ℝ) : EReal) < ((0 : ℝ) : EReal) := by
      rwa [EReal.coe_toReal hc'_top hc'_bot, EReal.coe_zero]
    have hc_le : c ≤ ((-ε : ℝ) : EReal) := by
      rw [show ((-ε : ℝ) : EReal) = c' by simp only [ε, neg_neg, EReal.coe_toReal hc'_top hc'_bot]]
      exact le_max_left _ _
    filter_upwards [eventually_nhdsWithin_iff.2 (by
      filter_upwards [h ε (by linarith [EReal.coe_lt_coe_iff.1 hlt0])] with y hy hy_ne
        using hc_le.trans ((hpointwise hy_ne ε).2 hy))] with y hy using hy
  · have hc : ((-ε : ℝ) : EReal) < 0 := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [eventually_nhdsWithin_iff.1 (h ((-ε : ℝ) : EReal) hc)] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [EReal.coe_toReal htop hbot]
    · exact (hpointwise hyx ε).1 (hy hyx)
/-- Every Hilbert Fréchet subgradient belongs to `hilbertLimitingSubdiff`. -/
theorem hilbertFrechetSubdiff_subset_hilbertLimitingSubdiff (f : E → EReal) (x : E) :
    hilbertFrechetSubdiff f x ⊆ hilbertLimitingSubdiff f x :=
  fun _ hg ↦ frechetSubdiff_subset_limitingSubdiff f x hg
/-- `hilbertFrechetSubdiff f x` is norm-closed. -/
theorem isClosed_hilbertFrechetSubdiff (f : E → EReal) (x : E) :
    IsClosed (hilbertFrechetSubdiff f x) :=
  (isClosed_frechetSubdiff f x).preimage (InnerProductSpace.toDual ℝ E).continuous
/-- `hilbertFrechetSubdiff f x` is convex. -/
theorem convex_hilbertFrechetSubdiff (f : E → EReal) (x : E) :
    Convex ℝ (hilbertFrechetSubdiff f x) := fun _ hg₁ _ hg₂ _ _ ha hb hab ↦ by
  change InnerProductSpace.toDual ℝ E _ ∈ frechetSubdiff f x; rw [map_add, map_smul, map_smul]
  exact convex_frechetSubdiff f x hg₁ hg₂ ha hb hab
/-- `hilbertLimitingSubdiff f x` is norm-closed. -/
theorem isClosed_hilbertLimitingSubdiff (f : E → EReal) (x : E) :
    IsClosed (hilbertLimitingSubdiff f x) :=
  (isClosed_limitingSubdiff f x).preimage (InnerProductSpace.toDual ℝ E).continuous
/-- **Proximal subgradient optimality**: `-(μ • (y - x)) ∈ hilbertFrechetSubdiff f y`. -/
theorem neg_smul_sub_mem_hilbertFrechetSubdiff_of_mem_moreauResolventMu {μ : ℝ} (hμ : 0 < μ)
    {x y : E} (hy : y ∈ moreauResolventMu μ f x) (hbot : f y ≠ ⊥) (htop : f y ≠ ⊤) :
    -(μ • (y - x)) ∈ hilbertFrechetSubdiff f y := by
  rw [mem_hilbertFrechetSubdiff_iff_eventually]; refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  have hmin := (mem_moreauResolventMu_iff hμ).1 hy
  filter_upwards [Metric.ball_mem_nhds y (div_pos (mul_pos two_pos hε) hμ)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz; have hz_le : (μ / 2) * ‖z - y‖ ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left hz.le hμ.le
    rw [mul_div_cancel₀ _ hμ.ne'] at hmul; linarith
  have hz_min := hmin z; rcases eq_or_ne (f z) ⊤ with hzt | hzt
  · rw [hzt]; exact le_top
  · have hzb : f z ≠ ⊥ := fun hzb ↦ ereal_add_ne_bot hbot (EReal.coe_ne_bot _)
      (le_bot_iff.1 (by rwa [hzb, EReal.bot_add] at hz_min))
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt hzb,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz_min
    rw [← EReal.coe_toReal hzt hzb, EReal.coe_le_coe_iff, inner_neg_left, real_inner_smul_left]
    have hid : ‖z - x‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
      rw [show z - x = (y - x) + (z - y) by abel, norm_add_sq_real]
    nlinarith [mul_le_mul_of_nonneg_right hz_le (norm_nonneg (z - y)), hid]
/-- Proximal limiting-subgradient corollary: `-(μ • (y - x)) ∈ hilbertLimitingSubdiff f y`. -/
theorem neg_smul_sub_mem_hilbertLimitingSubdiff_of_mem_moreauResolventMu {μ : ℝ} (hμ : 0 < μ)
    {x y : E} (hy : y ∈ moreauResolventMu μ f x) (hbot : f y ≠ ⊥) (htop : f y ≠ ⊤) :
    -(μ • (y - x)) ∈ hilbertLimitingSubdiff f y :=
  hilbertFrechetSubdiff_subset_hilbertLimitingSubdiff f y
    (neg_smul_sub_mem_hilbertFrechetSubdiff_of_mem_moreauResolventMu hμ hy hbot htop)
end HilbertSubdifferentials

section ErratumWitness
/-- **Counterexample to the unqualified limit in the Fréchet subdifferential quotient**: on
`E = EuclideanSpace ℝ (Fin 1)` with `F = id` and `C = Set.univ`, `g₀ = (1 / 2) • e₀` lies in
`hilbertFrechetSubdiff (constrainedLSObjective id univ) 0` yet has no two-sided difference-quotient
limit along `𝓝[≠] 0`. -/
theorem erratum_def1_lim_not_exists :
    let E := EuclideanSpace ℝ (Fin 1); let f := constrainedLSObjective (id : E → E) Set.univ
    let g₀ : E := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1
    SatisfiesMPGNAssumption 0 (id : E → E) Set.univ ∧ g₀ ∈ hilbertFrechetSubdiff f 0 ∧
      ¬ ∃ L : EReal, Tendsto (fun y : E ↦ (f y - (((f 0).toReal + ⟪g₀, y - 0⟫_ℝ : ℝ) : EReal)) /
        ((‖(0 : E) - y‖ : ℝ) : EReal)) (𝓝[≠] (0 : E)) (𝓝 L) := by
  intro E f g₀; let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hass : SatisfiesMPGNAssumption 0 (id : E → E) Set.univ :=
    satisfiesMPGNAssumption_iff_nonempty.2 ⟨isClosed_univ, convex_univ,
      ⟨le_rfl, differentiable_id, fun _ _ _ _ ↦ by simp⟩, ⟨0, mem_univ 0⟩⟩
  have hg₀_mem : g₀ ∈ hilbertFrechetSubdiff f 0 := by
    rw [mem_hilbertFrechetSubdiff_iff_eventually]
    refine ⟨constrainedLSObjective_ne_bot _ _ 0, by simp [f], fun ε hε ↦ .of_forall fun y ↦ ?_⟩
    simp only [f, constrainedLSObjective_of_mem (mem_univ _), id_eq, norm_zero, EReal.coe_zero,
      EReal.toReal_zero, zero_add, sub_zero, EReal.coe_le_coe_iff]
    have hcs : ⟪g₀, y⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y‖ :=
      (real_inner_le_norm g₀ y).trans_eq (by simp [g₀, e₀, norm_smul, he₀_norm])
    nlinarith [norm_nonneg y, mul_nonneg hε.le (norm_nonneg y)]
  refine ⟨hass, hg₀_mem, fun ⟨L, hL⟩ ↦ ?_⟩
  let uRay (s : ℝ) (n : ℕ) : E := (s * ((1 : ℝ) / ((n : ℝ) + 1))) • e₀
  have ht_lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_nhds {s : ℝ} (hs : s ≠ 0) : Tendsto (uRay s) atTop (𝓝[≠] (0 : E)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [uRay] using (ht_lim.const_mul s).smul_const e₀,
      Eventually.of_forall fun n ↦ mem_compl_singleton_iff.2 fun h0 ↦ ?_⟩
    have hnorm := congrArg norm h0
    rw [norm_zero, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul] at hnorm
    exact mul_ne_zero (abs_ne_zero.2 hs) (abs_ne_zero.2 (by positivity)) hnorm
  let Q : E → EReal := fun y ↦
    (f y - (((f 0).toReal + ⟪g₀, y - 0⟫_ℝ : ℝ) : EReal)) / ((‖(0 : E) - y‖ : ℝ) : EReal)
  have hQ_eval {s : ℝ} (hs : |s| = 1) (n : ℕ) : Q (uRay s n) = (((1 - s / 2) : ℝ) : EReal) := by
    set t : ℝ := 1 / ((n : ℝ) + 1); have ht : 0 < t := by positivity
    have hnorm : ‖uRay s n‖ = t := by
      rw [show uRay s n = (s * t) • e₀ from rfl, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_mul, hs, one_mul, abs_of_pos ht]
    have hinner : ⟪g₀, uRay s n - 0⟫_ℝ = (s / 2) * t := by
      rw [sub_zero, show g₀ = (1 / 2 : ℝ) • e₀ from rfl, show uRay s n = (s * t) • e₀ from rfl,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; ring
    simp only [Q, f, constrainedLSObjective_of_mem (mem_univ _), id_eq, norm_zero, EReal.coe_zero,
      EReal.toReal_zero, zero_add, zero_sub, norm_neg, hnorm, hinner]
    rw [← EReal.coe_sub, ← EReal.coe_div]; congr 1; field_simp [ht.ne']
  have hL_pos : L = ((1 / 2 : ℝ) : EReal) := tendsto_nhds_unique (hL.comp (hu_nhds one_ne_zero))
    (tendsto_const_nhds.congr fun n ↦ by change ((1 / 2 : ℝ) : EReal) = Q (uRay 1 n); rw [
      hQ_eval (s := 1) (by norm_num) n, show (1 - (1 : ℝ) / 2 : ℝ) = 1 / 2 by norm_num])
  have hL_neg : L = ((3 / 2 : ℝ) : EReal) :=
    tendsto_nhds_unique (hL.comp (hu_nhds (s := -1) (by norm_num)))
      (tendsto_const_nhds.congr fun n ↦ by change ((3 / 2 : ℝ) : EReal) = Q (uRay (-1) n); rw [
        hQ_eval (s := -1) (by norm_num) n, show (1 - (-1 : ℝ) / 2 : ℝ) = 3 / 2 by norm_num])
  have heq : (1 / 2 : ℝ) = 3 / 2 := EReal.coe_eq_coe_iff.1 (hL_pos.symm.trans hL_neg)
  norm_num at heq
end ErratumWitness

section SubdiffSlopeAndKL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → EReal}
/-- Real infimal norm `inf_{g ∈ ∂f(x)} ‖g‖` of `hilbertLimitingSubdiff f x`. -/
@[expose] noncomputable def subdiffDistZero (f : E → EReal) (x : E) : ℝ :=
  sInf (norm '' hilbertLimitingSubdiff f x)
theorem subdiffDistZero_def (f : E → EReal) (x : E) :
    subdiffDistZero f x = sInf (norm '' hilbertLimitingSubdiff f x) := rfl
/-- Extended-real minimal-norm subgradient slope `S_f(x) : EReal` (`⊤` when `∂f(x) = ∅`). -/
@[expose] noncomputable def subdiffSlope (f : E → EReal) (x : E) : EReal :=
  @dite EReal (hilbertLimitingSubdiff f x).Nonempty (Classical.propDecidable _)
    (fun _ ↦ ((subdiffDistZero f x : ℝ) : EReal)) (fun _ ↦ ⊤)
theorem subdiffSlope_def (f : E → EReal) (x : E) :
    subdiffSlope f x = @dite EReal (hilbertLimitingSubdiff f x).Nonempty (Classical.propDecidable _)
      (fun _ ↦ ((subdiffDistZero f x : ℝ) : EReal)) (fun _ ↦ ⊤) := rfl
@[simp, grind =] theorem subdiffSlope_of_nonempty {x : E}
    (hne : (hilbertLimitingSubdiff f x).Nonempty) :
    subdiffSlope f x = ((subdiffDistZero f x : ℝ) : EReal) := by
  rw [subdiffSlope_def, dite_eq_left hne]
@[simp, grind =] theorem subdiffSlope_of_empty {x : E}
    (hempty : hilbertLimitingSubdiff f x = ∅) : subdiffSlope f x = ⊤ := by
  rw [subdiffSlope_def, dite_eq_right]; simp [hempty]
/-- Nonnegativity of `subdiffDistZero f x` when `hilbertLimitingSubdiff f x` is nonempty. -/
theorem subdiffDistZero_nonneg_of_nonempty {x : E} (hne : (hilbertLimitingSubdiff f x).Nonempty) :
    0 ≤ subdiffDistZero f x :=
  le_csInf (hne.image norm) (forall_mem_image.2 fun _ _ ↦ norm_nonneg _)
/-- Every `g ∈ hilbertLimitingSubdiff f x` bounds `subdiffDistZero f x` above in norm. -/
theorem subdiffDistZero_le_norm_of_mem {x g : E} (hg : g ∈ hilbertLimitingSubdiff f x) :
    subdiffDistZero f x ≤ ‖g‖ :=
  csInf_le ⟨0, forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩ ⟨g, hg, rfl⟩
/-- Lower-bound characterization of `subdiffDistZero f x` for nonempty `hilbertLimitingSubdiff`. -/
theorem le_subdiffDistZero_iff {x : E} {c : ℝ} (hne : (hilbertLimitingSubdiff f x).Nonempty) :
    c ≤ subdiffDistZero f x ↔ ∀ g ∈ hilbertLimitingSubdiff f x, c ≤ ‖g‖ := by
  rw [subdiffDistZero_def, le_csInf_iff ⟨0, forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩
    (hne.image norm), forall_mem_image]
/-- For nonempty `hilbertLimitingSubdiff f x`, `0 ∈ ∂f(x) ↔ subdiffDistZero f x = 0`. -/
theorem zero_mem_hilbertLimitingSubdiff_iff_subdiffDistZero_eq_zero {x : E}
    (hne : (hilbertLimitingSubdiff f x).Nonempty) :
    (0 : E) ∈ hilbertLimitingSubdiff f x ↔ subdiffDistZero f x = 0 := by
  refine ⟨fun h0 ↦ le_antisymm (by simpa using subdiffDistZero_le_norm_of_mem h0)
    (subdiffDistZero_nonneg_of_nonempty hne), fun h0 ↦ ?_⟩
  rw [← (isClosed_hilbertLimitingSubdiff f x).closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hlt : sInf (norm '' hilbertLimitingSubdiff f x) < ε := by rwa [← subdiffDistZero_def, h0]
  obtain ⟨_, ⟨g, hg, rfl⟩, hrg⟩ := (csInf_lt_iff
    ⟨0, forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩ (hne.image norm)).1 hlt
  exact ⟨g, hg, by simpa [dist_zero_left] using hrg⟩
/-- Kurdyka–Łojasiewicz (`KL`) property of `f` on compact `Ω` at constant level `fStar`. -/
@[expose] def HasKLPropertyOn (f : E → EReal) (Ω : Set E) (fStar δ ε q σ_q : ℝ) : Prop :=
  TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsCompact Ω ∧ (∀ z ∈ Ω, f z = (fStar : EReal)) ∧
    0 < δ ∧ 0 < ε ∧ 0 < q ∧ 0 < σ_q ∧ ∀ x, (∃ z ∈ Ω, ‖x - z‖ ≤ δ) → (fStar : EReal) < f x →
      f x < ((fStar + ε : ℝ) : EReal) → (hilbertLimitingSubdiff f x).Nonempty →
      (f x).toReal - fStar ≤ σ_q * (subdiffDistZero f x) ^ q
theorem hasKLPropertyOn_def (f : E → EReal) (Ω : Set E) (fStar δ ε q σ_q : ℝ) :
    HasKLPropertyOn f Ω fStar δ ε q σ_q = (TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      IsCompact Ω ∧ (∀ z ∈ Ω, f z = (fStar : EReal)) ∧ 0 < δ ∧ 0 < ε ∧ 0 < q ∧ 0 < σ_q ∧
      ∀ x, (∃ z ∈ Ω, ‖x - z‖ ≤ δ) → (fStar : EReal) < f x → f x < ((fStar + ε : ℝ) : EReal) →
        (hilbertLimitingSubdiff f x).Nonempty →
        (f x).toReal - fStar ≤ σ_q * (subdiffDistZero f x) ^ q) := rfl
@[simp, grind =] theorem hasKLPropertyOn_iff {Ω : Set E} {fStar δ ε q σ_q : ℝ} :
    HasKLPropertyOn f Ω fStar δ ε q σ_q ↔ TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      IsCompact Ω ∧ (∀ z ∈ Ω, f z = (fStar : EReal)) ∧ 0 < δ ∧ 0 < ε ∧ 0 < q ∧ 0 < σ_q ∧
      ∀ x, (∃ z ∈ Ω, ‖x - z‖ ≤ δ) → (fStar : EReal) < f x → f x < ((fStar + ε : ℝ) : EReal) →
        (hilbertLimitingSubdiff f x).Nonempty →
        (f x).toReal - fStar ≤ σ_q * (subdiffDistZero f x) ^ q := Iff.rfl
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- On nonempty compact `Ω`, `(∃ z ∈ Ω, ‖x - z‖ ≤ δ) ↔ Metric.infDist x Ω ≤ δ`. -/
theorem exists_mem_norm_sub_le_iff_infDist_le {Ω : Set E} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (x : E) {δ : ℝ} : (∃ z ∈ Ω, ‖x - z‖ ≤ δ) ↔ Metric.infDist x Ω ≤ δ :=
  ⟨fun ⟨_, hz, hle⟩ ↦ (Metric.infDist_le_dist_of_mem hz).trans (by rwa [dist_eq_norm]),
    fun hle ↦ let ⟨z, hz, hdist⟩ := hΩ.exists_infDist_eq_dist hne x
      ⟨z, hz, by rwa [← dist_eq_norm, ← hdist]⟩⟩
/-- Pointwise subgradient reformulation of `HasKLPropertyOn`. -/
theorem hasKLPropertyOn_iff_forall_mem_subdiff {Ω : Set E} {fStar δ ε q σ_q : ℝ} :
    HasKLPropertyOn f Ω fStar δ ε q σ_q ↔ TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      IsCompact Ω ∧ (∀ z ∈ Ω, f z = (fStar : EReal)) ∧ 0 < δ ∧ 0 < ε ∧ 0 < q ∧ 0 < σ_q ∧
      ∀ x, (∃ z ∈ Ω, ‖x - z‖ ≤ δ) → (fStar : EReal) < f x → f x < ((fStar + ε : ℝ) : EReal) →
        ∀ g ∈ hilbertLimitingSubdiff f x, (f x).toReal - fStar ≤ σ_q * ‖g‖ ^ q := by
  rw [hasKLPropertyOn_iff]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hq ↦ and_congr_right fun hσ ↦
    forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlow ↦
    imp_congr_right fun hhigh ↦ ⟨fun h g hg ↦ ?_, fun h hne ↦ ?_⟩
  · have hne : (hilbertLimitingSubdiff f x).Nonempty := ⟨g, hg⟩
    exact (h hne).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (subdiffDistZero_nonneg_of_nonempty hne)
        (subdiffDistZero_le_norm_of_mem hg) hq.le) hσ.le)
  · have hfx_gt : fStar < (f x).toReal := EReal.coe_lt_coe_iff.1
      (hlow.trans_eq (EReal.coe_toReal (ne_top_of_lt hhigh) (ne_bot_of_gt hlow)).symm)
    set t : ℝ := ((f x).toReal - fStar) / σ_q; have ht_pos : 0 < t := div_pos (sub_pos.2 hfx_gt) hσ
    have h_all : ∀ g ∈ hilbertLimitingSubdiff f x, t ^ q⁻¹ ≤ ‖g‖ := fun g hg ↦
      (Real.rpow_le_rpow ht_pos.le ((div_le_iff₀' hσ).2 (h g hg)) (inv_pos.2 hq).le).trans_eq
        (Real.rpow_rpow_inv (norm_nonneg g) hq.ne')
    exact (div_le_iff₀' hσ).1 <| (Real.rpow_inv_rpow ht_pos.le hq.ne').symm.trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _)
        ((le_subdiffDistZero_iff hne).2 h_all) hq.le)
end SubdiffSlopeAndKL
end Papers.arxiv_2504_00783
