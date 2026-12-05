module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# LMI-Based Unit-Vector Controller Design and Finite-Time Stability

Formalization of Section 3.1 of Silva–Coutinho–Oliveira–Krstić, *Multivariable Extremum Seeking
Unit-Vector Control Design* (`arXiv:2504.07251v1`), developing the singular coordinate
transformation, orthogonal rank-one projection geometry, repaired polytopic vertex LMI controller
design condition, Schur-complement and square-completion Lyapunov decay estimate, and finite-time
convergence with non-escape from the origin under standard Lean axioms.

## Main declarations

- **Coordinate change & projection**: `rScale`, `zCoord`, `norm_zCoord_sq`,
  `rScale_sq_mul_norm_zCoord_sq`, `continuous_zCoord`, `projMat`, `isSymm_projMat`,
  `projMat_mul_projMat`, `projMat_nonneg`, `projMat_le_one`, `mul_projMat_sq_mul_le_sq`,
  `norm_projMat_toEuclideanCLM`, `norm_projMat_toEuclideanLin`, `hasDerivAt_zCoord`, `lyapV`,
  `lyapV_zCoord_eq`.
- **Repaired LMI & decay**: `uvcVertexLMI`, `UVCLMICondition`, `uvcLMICondition_congruence`,
  `uvcLMI_polytopic_schur`, `proj_square_completion_le`, `lambdaMin`, `lambdaMin_pos`,
  `lyapV_zCoord_hasDerivAt_add_le`, `lyapV_zCoord_hasDerivAt_le`.
- **Finite-time stability & witnesses**: `uvc_origin_non_escape`,
  `thm_2_finite_time_convergence`, `thm_2_tau_time`, `thm_2_physical_time`,
  `exists_uvcLMICondition_fin_two_witness`, `exists_thm_2_trajectory_witness`.

## Source correspondence

`root.tex`, Section 3.1 (`Controller Design Condition`):
- `\label{eq:L-coordinates}`: `rScale`, `zCoord`, `projMat`, `hasDerivAt_zCoord`.
- `\label{eq:lyapunov_L}`: `lyapV`, `lyapV_zCoord_eq`.
- `\label{thm:2}` (repaired): `uvcVertexLMI`, `UVCLMICondition`, `uvcLMICondition_congruence`,
  `uvcLMI_polytopic_schur`, `proj_square_completion_le`, `lyapV_zCoord_hasDerivAt_add_le`,
  `lyapV_zCoord_hasDerivAt_le`, `uvc_origin_non_escape`, `thm_2_finite_time_convergence`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2504_07251

/-! ### 1. Singular Coordinate Transformation and Rank-One Projection -/

section CoordinateTransform

variable {n : ℕ}

private lemma toEuclideanLin_mul (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Scalar rescaling $r(g) = \|g\|^{-1/2}$ (with totalized value $0$ at $g = 0$) used to
desingularize the unit-vector flow in $z$-coordinates. -/
def rScale (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖g‖ ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `rScale`. -/
lemma rScale_def (g : EuclideanSpace ℝ (Fin n)) :
    rScale g = ‖g‖ ^ (-(1 / 2 : ℝ)) := rfl

@[simp, grind =]
lemma rScale_zero : rScale (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [rScale]

lemma rScale_nonneg (g : EuclideanSpace ℝ (Fin n)) : 0 ≤ rScale g :=
  Real.rpow_nonneg (norm_nonneg g) _

lemma rScale_pos {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) : 0 < rScale g :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _

lemma rScale_sq_eq_inv_of_ne_zero {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    rScale g ^ 2 = ‖g‖⁻¹ := by
  have hpos : 0 ≤ ‖g‖ := (norm_pos_iff.mpr hg).le
  rw [rScale_def, ← Real.rpow_two, ← Real.rpow_mul hpos]
  norm_num [Real.rpow_neg_one]

lemma rScale_sq_eq_inv (g : EuclideanSpace ℝ (Fin n)) : rScale g ^ 2 = ‖g‖⁻¹ := by
  by_cases hg : g = 0
  · subst hg; simp
  · exact rScale_sq_eq_inv_of_ne_zero hg

lemma rScale_eq_inner_rpow (g : EuclideanSpace ℝ (Fin n)) :
    rScale g = ⟪g, g⟫_ℝ ^ (-(1 / 4 : ℝ)) := by
  rw [real_inner_self_eq_norm_sq, rScale_def, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg g)]
  norm_num

/-- Singular coordinate map $z(g) = \|g\|^{-1/2} g$ mapping $\mathbb{R}^n$ continuously onto
itself while squaring radial distances down to $\sqrt{\|g\|}$. -/
def zCoord (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  rScale g • g

/-- Definitional expansion of `zCoord`. -/
lemma zCoord_def (g : EuclideanSpace ℝ (Fin n)) :
    zCoord g = rScale g • g := rfl

@[simp, grind =]
lemma zCoord_zero : zCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [zCoord]

/-- Squared Euclidean norm of the transformed state: $\|z(g)\|^2 = \|g\|$. -/
@[simp, grind =]
theorem norm_zCoord_sq (g : EuclideanSpace ℝ (Fin n)) : ‖zCoord g‖ ^ 2 = ‖g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · rw [zCoord_def, norm_smul, Real.norm_of_nonneg (rScale_nonneg g), mul_pow,
      rScale_sq_eq_inv_of_ne_zero hg, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]

/-- Norm of the transformed state: $\|z(g)\| = \sqrt{\|g\|}$. -/
theorem norm_zCoord (g : EuclideanSpace ℝ (Fin n)) : ‖zCoord g‖ = Real.sqrt ‖g‖ := by
  rw [← norm_zCoord_sq g, Real.sqrt_sq (norm_nonneg _)]

@[simp, grind =]
theorem zCoord_eq_zero_iff (g : EuclideanSpace ℝ (Fin n)) : zCoord g = 0 ↔ g = 0 := by
  constructor
  · intro h
    have hsq : ‖zCoord g‖ ^ 2 = 0 := by simp [h]
    rw [norm_zCoord_sq] at hsq
    exact norm_eq_zero.mp hsq
  · rintro rfl; exact zCoord_zero

/-- Identity $r(g)^2 \|z(g)\|^2 = 1$ for every nonzero $g \in \mathbb{R}^n$. -/
theorem rScale_sq_mul_norm_zCoord_sq {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    rScale g ^ 2 * ‖zCoord g‖ ^ 2 = 1 := by
  rw [rScale_sq_eq_inv_of_ne_zero hg, norm_zCoord_sq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

lemma rScale_smul_zCoord (g : EuclideanSpace ℝ (Fin n)) :
    rScale g • zCoord g = ‖g‖⁻¹ • g := by
  rw [zCoord_def, smul_smul, ← pow_two, rScale_sq_eq_inv]

/-- Continuity of `zCoord` everywhere on `EuclideanSpace ℝ (Fin n)`, including at the origin. -/
theorem continuousAt_zCoord (x : EuclideanSpace ℝ (Fin n)) : ContinuousAt (zCoord (n := n)) x := by
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun {y} hy ↦ ?_⟩
    rw [zCoord_zero, dist_zero_right, norm_zCoord]
    rw [dist_zero_right] at hy
    calc Real.sqrt ‖y‖ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg y) hy
      _ = ε := Real.sqrt_sq hε.le
  · have hr : ContinuousAt (rScale (n := n)) x := by
      rw [show (rScale (n := n)) = fun y ↦ ‖y‖ ^ (-(1 / 2 : ℝ)) from rfl]
      exact continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
    exact hr.smul continuous_id.continuousAt

/-- Global continuity of `zCoord` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_zCoord : Continuous (zCoord (n := n)) :=
  continuous_iff_continuousAt.mpr continuousAt_zCoord

/-- Rank-one orthogonal projection matrix $\Pi_g = g g^\top / \|g\|^2$ onto the line spanned by
$g \in \mathbb{R}^n$ (vanishing at $g = 0$). -/
def projMat (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (‖g‖ ^ 2)⁻¹ • Matrix.vecMulVec g.ofLp g.ofLp

/-- Definitional expansion of `projMat`. -/
lemma projMat_def (g : EuclideanSpace ℝ (Fin n)) :
    projMat g = (‖g‖ ^ 2)⁻¹ • Matrix.vecMulVec g.ofLp g.ofLp := rfl

@[simp, grind =]
lemma projMat_zero : projMat (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [projMat]

/-- Symmetry of the projection matrix $\Pi_g = \Pi_g^\top$. -/
theorem isSymm_projMat (g : EuclideanSpace ℝ (Fin n)) : (projMat g).IsSymm := by
  ext i j
  simp [projMat_def, Matrix.vecMulVec_apply, mul_comm]

/-- Hermitian property of the real projection matrix $\Pi_g$. -/
theorem isHermitian_projMat (g : EuclideanSpace ℝ (Fin n)) : (projMat g).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_projMat g)

/-- Action of $\Pi_g$ on Euclidean vectors: $\Pi_g v = (\langle g, v \rangle / \|g\|^2) g$. -/
theorem projMat_toEuclideanLin_apply (g v : EuclideanSpace ℝ (Fin n)) :
    (projMat g).toEuclideanLin v = (⟪g, v⟫_ℝ / ‖g‖ ^ 2) • g := by
  ext i
  simp only [projMat_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [div_eq_inv_mul, mul_assoc]
  congr 1
  simp only [mul_assoc]
  rw [← Finset.mul_sum, mul_comm (g.ofLp i)]
  exact congrArg (· * g.ofLp i) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Idempotence $\Pi_g^2 = \Pi_g$ for every nonzero vector $g$. -/
theorem projMat_mul_projMat {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    projMat g * projMat g = projMat g := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hnorm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have h1 : (projMat g * projMat g).toEuclideanLin v =
      (projMat g).toEuclideanLin ((projMat g).toEuclideanLin v) :=
    toEuclideanLin_mul (projMat g) (projMat g) v
  have hv : (projMat g).toEuclideanLin v = (⟪g, v⟫_ℝ / ‖g‖ ^ 2) • g :=
    projMat_toEuclideanLin_apply g v
  rw [h1, hv, map_smul, projMat_toEuclideanLin_apply,
    real_inner_self_eq_norm_sq, div_self hnorm, one_smul]

/-- Positive semidefiniteness of $\Pi_g$. -/
theorem projMat_posSemidef (g : EuclideanSpace ℝ (Fin n)) : (projMat g).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_projMat g, fun x ↦ ?_⟩
  simp only [star_trivial, projMat_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ?_
  have hsq : x ⬝ᵥ Matrix.vecMulVec g.ofLp g.ofLp *ᵥ x = (x ⬝ᵥ g.ofLp) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two]
    calc ∑ i, x i * ∑ j, g.ofLp i * g.ofLp j * x j
        = ∑ i, (x i * g.ofLp i) * ∑ j, x j * g.ofLp j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i, x i * g.ofLp i) * (∑ j, x j * g.ofLp j) := (Finset.sum_mul _ _ _).symm
  rw [hsq]
  exact sq_nonneg _

/-- Loewner nonnegativity $0 \le \Pi_g$. -/
theorem projMat_nonneg (g : EuclideanSpace ℝ (Fin n)) : 0 ≤ projMat g := by
  rw [Matrix.le_iff, sub_zero]; exact projMat_posSemidef g

/-- Loewner upper bound $\Pi_g \le I$. -/
theorem projMat_le_one (g : EuclideanSpace ℝ (Fin n)) : projMat g ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (isHermitian_projMat g), fun x ↦ ?_⟩
  let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ (1 - projMat g) *ᵥ x =
      ‖vx‖ ^ 2 - ⟪vx, (projMat g).toEuclideanLin vx⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, vx,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    congr 1; simp [dotProduct, pow_two]
  rw [hinner, projMat_toEuclideanLin_apply, real_inner_smul_right]
  by_cases hg : g = 0
  · subst hg; simp
  · have hcs : ⟪vx, g⟫_ℝ ^ 2 ≤ ‖vx‖ ^ 2 * ‖g‖ ^ 2 := by
      have h := abs_real_inner_le_norm vx g
      calc ⟪vx, g⟫_ℝ ^ 2 = |⟪vx, g⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖vx‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = ‖vx‖ ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ _
    have hnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hnorm]
    simpa only [← pow_two, real_inner_comm g vx, mul_comm] using hcs

/-- Loewner square bound $\Pi_g^2 \le I$ for every $g \in \mathbb{R}^n$. -/
theorem projMat_sq_le_one (g : EuclideanSpace ℝ (Fin n)) : projMat g * projMat g ≤ 1 := by
  by_cases hg : g = 0
  · subst hg; simp only [projMat_zero, Matrix.zero_mul]; rw [Matrix.le_iff, sub_zero]
    exact Matrix.PosSemidef.one
  · rw [projMat_mul_projMat hg]; exact projMat_le_one g

/-- Symmetric congruence bound $P \Pi_g^2 P \le P^2$ for any symmetric matrix $P$. -/
theorem mul_projMat_sq_mul_le_sq {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (g : EuclideanSpace ℝ (Fin n)) : P * projMat g * projMat g * P ≤ P ^ 2 := by
  have hle : projMat g * projMat g - 1 ≤ 0 := by
    have h := projMat_sq_le_one g; rw [Matrix.le_iff] at h ⊢; simpa only [zero_sub, neg_sub] using h
  have hcong := Matrix.transpose_mul_mul_le_zero_of_le_zero hle P
  rw [Matrix.le_iff, zero_sub] at hcong; rw [Matrix.le_iff]
  convert hcong using 1
  rw [hP.eq, pow_two]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, neg_sub,
    Matrix.mul_assoc]

/-- Unit operator norm $\|\Pi_g\|_{\mathrm{op}} = 1$ (as a `ContinuousLinearMap`)
when $g \neq 0$. -/
theorem norm_projMat_toEuclideanCLM {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (projMat g)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, projMat_toEuclideanLin_apply, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (sq_nonneg ‖g‖), one_mul]
    have hcs := abs_real_inner_le_norm g x
    have hnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    calc (|⟪g, x⟫_ℝ| / ‖g‖ ^ 2) * ‖g‖ = |⟪g, x⟫_ℝ| / ‖g‖ := by field_simp [hnorm.ne']
      _ ≤ (‖g‖ * ‖x‖) / ‖g‖ := div_le_div_of_nonneg_right hcs hnorm.le
      _ = ‖x‖ := by field_simp [hnorm.ne']
  · have hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) (projMat g) g = g := by
      rw [Matrix.toEuclideanCLM_apply, projMat_toEuclideanLin_apply, real_inner_self_eq_norm_sq,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)), one_smul]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (projMat g)).le_opNorm g
    rw [hfix] at hle
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hg)).mp (by simpa only [one_mul] using hle)

/-- Unit operator norm of `(projMat g).toEuclideanLin.toContinuousLinearMap` when $g \neq 0$. -/
theorem norm_projMat_toEuclideanLin {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖LinearMap.toContinuousLinearMap (projMat g).toEuclideanLin‖ = 1 := by
  have heq : LinearMap.toContinuousLinearMap (projMat g).toEuclideanLin =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (projMat g) :=
    ContinuousLinearMap.ext fun x ↦ by simp [Matrix.toEuclideanCLM_apply]
  rw [heq]; exact norm_projMat_toEuclideanCLM hg

open scoped Matrix.Norms.L2Operator in
/-- Matrix $L^2$-operator norm $\|\Pi_g\|_2 = 1$ when $g \neq 0$. -/
theorem l2_opNorm_projMat {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) : ‖projMat g‖ = 1 := by
  rw [Matrix.cstar_norm_def]; exact norm_projMat_toEuclideanCLM hg

/-- General chain rule for `zCoord`: if `HasDerivAt g g' t` with `g t ≠ 0`, then
`s ↦ zCoord (g s)` has derivative `rScale (g t) • (1 - (1 / 2) • projMat (g t)) g'` at `t`. -/
theorem hasDerivAt_zCoord_of_hasDerivAt {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {g' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hg : g t ≠ 0) (hg' : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ zCoord (g s))
      (rScale (g t) • ((1 - (1 / 2 : ℝ) • projMat (g t)).toEuclideanLin g')) t := by
  have hu : HasDerivAt (fun s ↦ ⟪g s, g s⟫_ℝ) (2 * ⟪g t, g'⟫_ℝ) t := by
    have h0 := hg'.inner ℝ hg'
    rwa [show ⟪g t, g'⟫_ℝ + ⟪g', g t⟫_ℝ = 2 * ⟪g t, g'⟫_ℝ by rw [real_inner_comm g' (g t)]; ring]
      at h0
  have hnorm_sq_ne : ⟪g t, g t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hr_raw := hu.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hnorm_sq_ne)
  have hr_fun : (fun s ↦ ⟪g s, g s⟫_ℝ ^ (-(1 / 4 : ℝ))) = fun s ↦ rScale (g s) :=
    funext fun s ↦ (rScale_eq_inner_rpow (g s)).symm
  have hnorm_pos : 0 < ‖g t‖ := norm_pos_iff.mpr hg
  have hr_deriv :
      2 * ⟪g t, g'⟫_ℝ * -(1 / 4 : ℝ) * ⟪g t, g t⟫_ℝ ^ (-(1 / 4 : ℝ) - 1) =
        -(1 / 2 : ℝ) * rScale (g t) * (⟪g t, g'⟫_ℝ / ‖g t‖ ^ 2) := by
    rw [real_inner_self_eq_norm_sq, ← Real.rpow_two ‖g t‖, ← Real.rpow_mul hnorm_pos.le]
    have hexp : (2 : ℝ) * (-(1 / 4 : ℝ) - 1) = -(1 / 2 : ℝ) + (-2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hnorm_pos, ← rScale_def, Real.rpow_neg hnorm_pos.le, Real.rpow_two]
    ring
  rw [hr_fun, hr_deriv] at hr_raw
  refine (hr_raw.smul hg').congr_deriv ?_
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  change rScale (g t) • g' + (-(1 / 2 : ℝ) * rScale (g t) * (⟪g t, g'⟫_ℝ / ‖g t‖ ^ 2)) • g t =
    rScale (g t) • (g' - (1 / 2 : ℝ) • (projMat (g t)).toEuclideanLin g')
  rw [projMat_toEuclideanLin_apply, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1; congr 1; ring

/-- Time derivative of $z(g(t))$ along the unit-vector flow
$\dot{g} = c H K g / \|g\|$ when $g(t) \neq 0$:
$\dot{z} = c r(g)^2 (I - \tfrac{1}{2} \Pi_g) H K z$. -/
theorem hasDerivAt_zCoord {g : ℝ → EuclideanSpace ℝ (Fin n)} {H K : Matrix (Fin n) (Fin n) ℝ}
    {c t : ℝ} (hg : g t ≠ 0)
    (hg' : HasDerivAt g (c • (H * K).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    HasDerivAt (fun s ↦ zCoord (g s))
      ((c * rScale (g t) ^ 2) •
        ((1 - (1 / 2 : ℝ) • projMat (g t)) * H * K).toEuclideanLin (zCoord (g t))) t := by
  refine (hasDerivAt_zCoord_of_hasDerivAt hg hg').congr_deriv ?_
  rw [← rScale_smul_zCoord (g t)]
  simp only [map_smul, smul_smul, Matrix.mul_assoc, toEuclideanLin_mul]
  congr 1; ring

/-- Quadratic Lyapunov candidate $V(z) = z^\top P z = \langle z, P z \rangle$. -/
def lyapV (P : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪z, P.toEuclideanLin z⟫_ℝ

/-- Definitional expansion of `lyapV`. -/
lemma lyapV_def (P : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    lyapV P z = ⟪z, P.toEuclideanLin z⟫_ℝ := rfl

@[simp, grind =]
lemma lyapV_zero (P : Matrix (Fin n) (Fin n) ℝ) :
    lyapV P (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lyapV]

/-- Global continuity of `lyapV P` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_lyapV (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (lyapV P) := by
  change Continuous fun z ↦ ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) P z⟫_ℝ
  exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous

/-- Evaluation of the Lyapunov function in original coordinates:
$V(z(g)) = \langle g, P g \rangle / \|g\|$ for $g \neq 0$. -/
theorem lyapV_zCoord_eq (P : Matrix (Fin n) (Fin n) ℝ) {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) :
    lyapV P (zCoord g) = ⟪g, P.toEuclideanLin g⟫_ℝ / ‖g‖ := by
  rw [lyapV_def, zCoord_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← pow_two, rScale_sq_eq_inv_of_ne_zero hg, div_eq_inv_mul]

end CoordinateTransform

/-! ### 2. Repaired LMI Design Condition and Lyapunov Decay Estimate -/

section RepairedLMI

/-- Vertex LMI block matrix for the unit-vector controller design, with repaired bottom-right
block $-\mu I$ and square gain surrogate $L \in \mathbb{R}^{n \times n}$. -/
def uvcVertexLMI {n : ℕ} (H_i L M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (H_i * L + Lᵀ * H_iᵀ + (μ / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + M)
    (Lᵀ * H_iᵀ)
    (H_i * L)
    (-(μ • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- Definitional expansion of `uvcVertexLMI`. -/
lemma uvcVertexLMI_def {n : ℕ} (H_i L M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    uvcVertexLMI H_i L M μ =
      Matrix.fromBlocks
        (H_i * L + Lᵀ * H_iᵀ + (μ / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + M)
        (Lᵀ * H_iᵀ)
        (H_i * L)
        (-(μ • (1 : Matrix (Fin n) (Fin n) ℝ))) := rfl

/-- Repaired LMI feasibility condition for polytopic unit-vector controller synthesis:
$\mu > 0$, $X > 0$, $M > 0$, and every vertex matrix `uvcVertexLMI (H i) L M μ` is negative
definite (`(-uvcVertexLMI (H i) L M μ).PosDef`). -/
def UVCLMICondition {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (X M L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < μ ∧ X.PosDef ∧ M.PosDef ∧ ∀ i, (-(uvcVertexLMI (H i) L M μ)).PosDef

/-- Characterization of `UVCLMICondition`. -/
@[simp, grind =]
theorem uvcLMICondition_iff {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (X M L : Matrix (Fin n) (Fin n) ℝ) :
    UVCLMICondition H μ X M L ↔
      0 < μ ∧ X.PosDef ∧ M.PosDef ∧ ∀ i, (-(uvcVertexLMI (H i) L M μ)).PosDef := Iff.rfl

/-- Positive definiteness of $P = X^{-1}$ under `UVCLMICondition`. -/
lemma uvcP_posDef {N n : ℕ} {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ} (hLMI : UVCLMICondition H μ X M L) :
    X⁻¹.PosDef :=
  hLMI.2.1.inv

/-- Positive definiteness of $Q = X^{-1} M X^{-1}$ under `UVCLMICondition`. -/
lemma uvcQ_posDef {N n : ℕ} {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ} (hLMI : UVCLMICondition H μ X M L) :
    (X⁻¹ * M * X⁻¹).PosDef := by
  have hP := uvcP_posDef hLMI
  have hPsym : star X⁻¹ = X⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, hP.isHermitian.eq]
  have hconj := Matrix.IsUnit.posDef_star_left_conjugate_iff hP.isUnit (x := M)
  rw [hPsym] at hconj
  exact hconj.mpr hLMI.2.2.1

/-- Congruence transformation by $\mathrm{diag}(X^{-1}, I)$: from `UVCLMICondition H μ X M L`,
setting $P = X^{-1}$, $K = L X^{-1}$, and $Q = X^{-1} M X^{-1}$, we obtain $P > 0$, $Q > 0$,
and negative definiteness of the closed-loop vertex block matrices. -/
theorem uvcLMICondition_congruence {N n : ℕ} {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ} (hLMI : UVCLMICondition H μ X M L) :
    let P := X⁻¹
    let K := L * X⁻¹
    let Q := X⁻¹ * M * X⁻¹
    P.PosDef ∧ Q.PosDef ∧ ∀ i,
      (-(Matrix.fromBlocks (P * H i * K + Kᵀ * (H i)ᵀ * P + (μ / 4) • P ^ 2 + Q)
        (Kᵀ * (H i)ᵀ) (H i * K) (-(μ • 1)))).PosDef := by
  dsimp only
  have hX : X.PosDef := hLMI.2.1
  have hP : X⁻¹.PosDef := uvcP_posDef hLMI
  have hQ : (X⁻¹ * M * X⁻¹).PosDef := uvcQ_posDef hLMI
  have hPT : X⁻¹ᵀ = X⁻¹ := hP.isHermitian.eq
  refine ⟨hP, hQ, fun i ↦ ?_⟩
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks X⁻¹ 0 0 1
  let U_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks X 0 0 1
  have hU_mul1 : U * U_inv = 1 := by
    let _ : Invertible X := hX.isUnit.invertible
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.inv_mul_of_invertible, Matrix.fromBlocks_one]
  have hU_mul2 : U_inv * U = 1 := by
    let _ : Invertible X := hX.isUnit.invertible
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_inv_of_invertible, Matrix.fromBlocks_one]
  have hU_unit : IsUnit U := ⟨⟨U, U_inv, hU_mul1, hU_mul2⟩, rfl⟩
  have hU_star : star U = U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hPT, Matrix.transpose_zero, Matrix.transpose_one]
  have hcong := (Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit
    (x := -(uvcVertexLMI (H i) L M μ))).mpr (hLMI.2.2.2 i)
  rw [hU_star, Matrix.mul_neg, Matrix.neg_mul] at hcong
  have hmat : U * uvcVertexLMI (H i) L M μ * U =
      Matrix.fromBlocks (X⁻¹ * H i * (L * X⁻¹) + (L * X⁻¹)ᵀ * (H i)ᵀ * X⁻¹ +
        (μ / 4) • X⁻¹ ^ 2 + X⁻¹ * M * X⁻¹) ((L * X⁻¹)ᵀ * (H i)ᵀ) (H i * (L * X⁻¹))
        (-(μ • 1)) := by
    rw [uvcVertexLMI_def]
    simp only [U, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, pow_two, Matrix.transpose_mul, hPT,
        Matrix.mul_assoc]
    · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, Matrix.mul_one,
        Matrix.transpose_mul, hPT, Matrix.mul_assoc]
    · simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
        Matrix.mul_assoc]
    · simp
  rwa [← hmat]

private lemma smul_one_inv {n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (1 / μ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_right_inv (by simp [hμ])

/-- Convex polytopic combination and Schur complement: for any weight vector $\alpha$ in the
unit simplex ($\alpha_i \ge 0$, $\sum_i \alpha_i = 1$) and $H_\alpha = \sum_i \alpha_i H_i$,
$\frac{1}{\mu} K^\top H_\alpha^\top H_\alpha K + P H_\alpha K + K^\top H_\alpha^\top P
+ \frac{\mu}{4} P^2 + Q < 0$. -/
theorem uvcLMI_polytopic_schur {N n : ℕ} {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {X M L : Matrix (Fin n) (Fin n) ℝ} (hLMI : UVCLMICondition H μ X M L)
    {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    let P := X⁻¹; let K := L * X⁻¹; let Q := X⁻¹ * M * X⁻¹; let Hα := ∑ i, α i • H i
    (-((1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + P * Hα * K + Kᵀ * Hαᵀ * P +
      (μ / 4) • P ^ 2 + Q)).PosDef := by
  dsimp only
  set P := X⁻¹; set K := L * X⁻¹; set Q := X⁻¹ * M * X⁻¹; set Hα := ∑ i, α i • H i
  obtain ⟨-, -, hvert⟩ := uvcLMICondition_congruence hLMI
  let V : Fin N → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun i ↦
    Matrix.fromBlocks (P * H i * K + Kᵀ * (H i)ᵀ * P + (μ / 4) • P ^ 2 + Q)
      (Kᵀ * (H i)ᵀ) (H i * K) (-(μ • 1))
  have hsum_mem : (∑ i ∈ Finset.univ, α i • V i) ∈
      {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ | (-A).PosDef} :=
    Matrix.convex_setOf_neg_posDef.sum_mem (fun i _ ↦ hα_nonneg i) hα_sum fun i _ ↦ hvert i
  have hsum_eq : ∑ i ∈ Finset.univ, α i • V i =
      Matrix.fromBlocks (P * Hα * K + Kᵀ * Hαᵀ * P + (μ / 4) • P ^ 2 + Q)
        (Kᵀ * Hαᵀ) (Hα * K) (-(μ • 1)) := by
    have hfb : ∑ i ∈ Finset.univ, α i • V i =
        Matrix.fromBlocks
          (∑ i, α i • (P * H i * K + Kᵀ * (H i)ᵀ * P + (μ / 4) • P ^ 2 + Q))
          (∑ i, α i • (Kᵀ * (H i)ᵀ)) (∑ i, α i • (H i * K))
          (∑ i : Fin N, α i • (-(μ • (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
      ext (a | a) (b | b) <;> simp [V, Matrix.sum_apply, mul_add]
    have h11 : ∑ i, α i • (P * H i * K + Kᵀ * (H i)ᵀ * P + (μ / 4) • P ^ 2 + Q) =
        P * Hα * K + Kᵀ * Hαᵀ * P + (μ / 4) • P ^ 2 + Q := by
      simp only [Finset.sum_add_distrib, smul_add, ← Finset.sum_smul, hα_sum, one_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl
      · simp only [Hα, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      · simp only [Hα, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul]
    have h12 : ∑ i, α i • (Kᵀ * (H i)ᵀ) = Kᵀ * Hαᵀ := by
      simp only [Hα, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.mul_smul]
    have h21 : ∑ i, α i • (H i * K) = Hα * K := by simp only [Hα, Matrix.sum_mul, Matrix.smul_mul]
    have h22 : ∑ i : Fin N, α i • (-(μ • (1 : Matrix (Fin n) (Fin n) ℝ))) = -(μ • 1) := by
      rw [← Finset.sum_smul, hα_sum, one_smul]
    rw [hfb, h11, h12, h21, h22]
  rw [hsum_eq] at hsum_mem
  have htr : Hα * K = (Kᵀ * Hαᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [htr] at hsum_mem
  have hμ_pos : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hLMI.1
  have hschur := (Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂
    (P * Hα * K + Kᵀ * Hαᵀ * P + (μ / 4) • P ^ 2 + Q) (Kᵀ * Hαᵀ) hμ_pos).mp hsum_mem
  rw [← htr, smul_one_inv hLMI.1.ne'] at hschur
  convert hschur using 2
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Projection square-completion inequality for any symmetric $P$ and symmetric projection
matrix `PiMat` satisfying $P \Pi^2 P \le P^2$:
$-\tfrac{1}{2} K^\top H_\alpha^\top \Pi P - \tfrac{1}{2} P \Pi H_\alpha K
\le \tfrac{1}{\mu} K^\top H_\alpha^\top H_\alpha K + \tfrac{\mu}{4} P^2$. -/
theorem proj_square_completion_le {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {P PiMat Hα K : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hPi : PiMat.IsSymm)
    (hPisq : P * PiMat * PiMat * P ≤ P ^ 2) :
    -(1 / 2 : ℝ) • (Kᵀ * Hαᵀ * PiMat * P) - (1 / 2 : ℝ) • (P * PiMat * Hα * K) ≤
      (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (μ / 4) • P ^ 2 := by
  let W : Matrix (Fin n) (Fin n) ℝ :=
    (Real.sqrt μ)⁻¹ • (Hα * K) + (Real.sqrt μ / 2) • (PiMat * P)
  have hgram : 0 ≤ Wᵀ * W := by
    rw [Matrix.le_iff, sub_zero]; exact Matrix.posSemidef_transpose_mul_self W
  have hWT : Wᵀ = (Real.sqrt μ)⁻¹ • (Kᵀ * Hαᵀ) + (Real.sqrt μ / 2) • (P * PiMat) := by
    simp only [W, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hP.eq, hPi.eq]
  have hsq_sqrt : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hmul1 : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ = 1 / μ := by
    calc (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ = (Real.sqrt μ ^ 2)⁻¹ := by ring
      _ = 1 / μ := by rw [hsq_sqrt, one_div]
  have hmul2 : (Real.sqrt μ)⁻¹ * (Real.sqrt μ / 2) = 1 / 2 := by field_simp [hsqrt_ne]
  have hmul3 : (Real.sqrt μ / 2) * (Real.sqrt μ / 2) = μ / 4 := by
    calc (Real.sqrt μ / 2) * (Real.sqrt μ / 2) = Real.sqrt μ ^ 2 / 4 := by ring
      _ = μ / 4 := by rw [hsq_sqrt]
  have hexp : Wᵀ * W =
      (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (1 / 2 : ℝ) • (Kᵀ * Hαᵀ * PiMat * P) +
        (1 / 2 : ℝ) • (P * PiMat * Hα * K) + (μ / 4) • (P * PiMat * PiMat * P) := by
    rw [hWT]
    simp only [W, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, hmul1, hmul2, hmul3, Matrix.mul_assoc]
    rw [mul_comm (Real.sqrt μ / 2) (Real.sqrt μ)⁻¹, hmul2]; abel
  have hle1 : -(1 / 2 : ℝ) • (Kᵀ * Hαᵀ * PiMat * P) - (1 / 2 : ℝ) • (P * PiMat * Hα * K) ≤
      (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (μ / 4) • (P * PiMat * PiMat * P) := by
    rw [Matrix.le_iff]; rw [hexp, Matrix.le_iff, sub_zero] at hgram
    convert hgram using 1; module
  have hle2 : (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (μ / 4) • (P * PiMat * PiMat * P) ≤
      (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (μ / 4) • P ^ 2 := by
    rw [Matrix.le_iff] at hPisq ⊢
    have hsmul : ((μ / 4) • (P ^ 2 - P * PiMat * PiMat * P)).PosSemidef :=
      hPisq.smul (div_nonneg hμ.le (by norm_num))
    convert hsmul using 1; simp only [smul_sub]; abel
  exact hle1.trans hle2

/-- Projection square-completion corollary for idempotent symmetric projections $\Pi^2 = \Pi$. -/
theorem proj_square_completion_le_of_idempotent {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {P PiMat Hα K : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hPi : PiMat.IsSymm)
    (hPiId : PiMat * PiMat = PiMat) :
    -(1 / 2 : ℝ) • (Kᵀ * Hαᵀ * PiMat * P) - (1 / 2 : ℝ) • (P * PiMat * Hα * K) ≤
      (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + (μ / 4) • P ^ 2 := by
  have hPi_le : PiMat * PiMat ≤ 1 := by
    rw [hPiId, Matrix.le_iff]
    have hsq : 1 - PiMat = (1 - PiMat)ᵀ * (1 - PiMat) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, hPi.eq, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPiId]; abel
    rw [hsq]; exact Matrix.posSemidef_transpose_mul_self (1 - PiMat)
  have hcong : P * PiMat * PiMat * P ≤ P ^ 2 := by
    rw [Matrix.le_iff] at hPi_le ⊢
    convert hPi_le.conjTranspose_mul_mul_same P using 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq, pow_two]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  exact proj_square_completion_le hμ hP hPi hcong

/-- Smallest eigenvalue $\lambda_{\min}(A)$ of a real symmetric matrix
`A : Matrix (Fin n) (Fin n) ℝ` for nonzero dimension `n`. -/
def lambdaMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional expansion of `lambdaMin`. -/
lemma lambdaMin_def {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    lambdaMin hA =
      hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- Strict positivity $\lambda_{\min}(A) > 0$ for every positive-definite real matrix `A`. -/
theorem lambdaMin_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < lambdaMin hA.isHermitian := by
  let k : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have he : hA.isHermitian.eigenvalues (e k) = hA.isHermitian.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [lambdaMin_def, ← he]
  exact hA.eigenvalues_pos _

private lemma lyapV_zCoord_riccati_bound {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {g₀ : EuclideanSpace ℝ (Fin n)} (hg : g₀ ≠ 0) :
    let P := X⁻¹
    let K := L * X⁻¹
    let Hα := ∑ i, α i • H i
    let A := (1 - (1 / 2 : ℝ) • projMat g₀) * Hα * K
    let z := zCoord g₀
    rScale g₀ ^ 2 * ⟪z, (P * A + Aᵀ * P).toEuclideanLin z⟫_ℝ ≤
      -lambdaMin (uvcQ_posDef hLMI).isHermitian := by
  dsimp only
  set P := X⁻¹; set K := L * X⁻¹; set Q := X⁻¹ * M * X⁻¹; set Hα := ∑ i, α i • H i
  set PiMat := projMat g₀; set A := (1 - (1 / 2 : ℝ) • PiMat) * Hα * K; set z := zCoord g₀
  have hP : P.PosDef := uvcP_posDef hLMI
  have hQ : Q.PosDef := uvcQ_posDef hLMI
  have hPT : Pᵀ = P := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPiT : PiMatᵀ = PiMat := (isSymm_projMat g₀).eq
  have hschur := uvcLMI_polytopic_schur hLMI hα_nonneg hα_sum (α := α)
  have hproj := proj_square_completion_le hLMI.1 hPT hPiT
    (mul_projMat_sq_mul_le_sq hPT g₀) (Hα := Hα) (K := K)
  have hRic : P * A + Aᵀ * P + Q ≤ 0 := by
    have hPA_id : P * A + Aᵀ * P =
        -(1 / 2 : ℝ) • (Kᵀ * Hαᵀ * PiMat * P) - (1 / 2 : ℝ) • (P * PiMat * Hα * K) +
          P * Hα * K + Kᵀ * Hαᵀ * P := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.transpose_mul,
        Matrix.transpose_sub, Matrix.transpose_smul, hPiT, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]; module
    have hneg_schur :
        (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + P * Hα * K + Kᵀ * Hαᵀ * P + (μ / 4) • P ^ 2 + Q ≤ 0 := by
      rw [Matrix.le_iff, zero_sub]; exact hschur.posSemidef
    have hdiff : P * A + Aᵀ * P + Q ≤
        (1 / μ) • (Kᵀ * Hαᵀ * Hα * K) + P * Hα * K + Kᵀ * Hαᵀ * P + (μ / 4) • P ^ 2 + Q := by
      rw [hPA_id]; rw [Matrix.le_iff] at hproj ⊢; convert hproj using 1; module
    exact hdiff.trans hneg_schur
  have hquad : ⟪z, (P * A + Aᵀ * P + Q).toEuclideanLin z⟫_ℝ ≤ 0 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact Matrix.dotProduct_mulVec_nonpos_of_le_zero hRic z.ofLp
  have hray : lambdaMin hQ.isHermitian * ‖z‖ ^ 2 ≤ ⟪z, Q.toEuclideanLin z⟫_ℝ :=
    hQ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin z
  have hQ_bound : ⟪z, (P * A + Aᵀ * P).toEuclideanLin z⟫_ℝ ≤ -⟪z, Q.toEuclideanLin z⟫_ℝ := by
    rw [map_add, LinearMap.add_apply, inner_add_right] at hquad; linarith
  calc rScale g₀ ^ 2 * ⟪z, (P * A + Aᵀ * P).toEuclideanLin z⟫_ℝ
      ≤ rScale g₀ ^ 2 * (-⟪z, Q.toEuclideanLin z⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hQ_bound (sq_nonneg _)
    _ ≤ rScale g₀ ^ 2 * (-(lambdaMin hQ.isHermitian * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hray) (sq_nonneg _)
    _ = -(lambdaMin hQ.isHermitian * (rScale g₀ ^ 2 * ‖z‖ ^ 2)) := by ring
    _ = -lambdaMin hQ.isHermitian := by rw [rScale_sq_mul_norm_zCoord_sq hg, mul_one]

/-- Perturbed Lyapunov derivative decay estimate along a perturbed unit-vector flow
$\dot{g}(t) = c H_\alpha K g(t) / \|g(t)\| + \delta$ with $c > 0$ and $g(t) \neq 0$:
$t \mapsto V(z(g(t)))$ is differentiable at $t$ with derivative
$d \le -c \lambda_{\min}(Q) + 3 \|X^{-1}\|_{\mathrm{op}} \|\delta\|$. -/
theorem lyapV_zCoord_hasDerivAt_add_le {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {c t : ℝ} (hc : 0 < c) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {delta : EuclideanSpace ℝ (Fin n)} (hg : g t ≠ 0)
    (hg' : HasDerivAt g
      (c • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t) + delta) t) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ lyapV X⁻¹ (zCoord (g s))) d t ∧
      d ≤ -(c * lambdaMin (uvcQ_posDef hLMI).isHermitian) +
        3 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖delta‖ := by
  set P := X⁻¹; set K := L * X⁻¹; set Hα := ∑ i, α i • H i
  set PiMat := projMat (g t); set J := (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • PiMat
  set A := J * Hα * K; set z := zCoord (g t)
  have hP : P.PosDef := uvcP_posDef hLMI
  have hz_raw := hasDerivAt_zCoord_of_hasDerivAt hg hg'
  set v₁ : EuclideanSpace ℝ (Fin n) := (c * rScale (g t) ^ 2) • A.toEuclideanLin z
  set v₂ : EuclideanSpace ℝ (Fin n) := rScale (g t) • J.toEuclideanLin delta
  have hv1 : rScale (g t) • J.toEuclideanLin (c • (Hα * K).toEuclideanLin (‖g t‖⁻¹ • g t)) =
      v₁ := by
    rw [← rScale_smul_zCoord (g t), map_smul, map_smul, map_smul, smul_smul, smul_smul]
    simp only [v₁, A, Matrix.mul_assoc, toEuclideanLin_mul]
    congr 1; ring
  have hz' : HasDerivAt (fun s ↦ zCoord (g s)) (v₁ + v₂) t := by
    refine hz_raw.congr_deriv ?_
    rw [map_add, smul_add, hv1]
  have hPz' :
      HasDerivAt (fun s ↦ P.toEuclideanLin (zCoord (g s))) (P.toEuclideanLin (v₁ + v₂)) t := by
    have hfun : (fun s ↦ P.toEuclideanLin (zCoord (g s))) =
        fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) P (zCoord (g s)) :=
      funext fun s ↦ (Matrix.toEuclideanCLM_apply P (zCoord (g s))).symm
    rw [hfun, ← Matrix.toEuclideanCLM_apply P]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt.comp_hasDerivAt t hz'
  have hV' := hz'.inner ℝ hPz'
  have hric := lyapV_zCoord_riccati_bound hLMI hα_nonneg hα_sum hg
  have hd1_eq : ⟪z, P.toEuclideanLin v₁⟫_ℝ + ⟪v₁, P.toEuclideanLin z⟫_ℝ =
      c * (rScale (g t) ^ 2 * ⟪z, (P * A + Aᵀ * P).toEuclideanLin z⟫_ℝ) := by
    have hinner1 : ⟪z, P.toEuclideanLin v₁⟫_ℝ =
        (c * rScale (g t) ^ 2) * ⟪z, (P * A).toEuclideanLin z⟫_ℝ := by
      simp only [v₁]; rw [map_smul, real_inner_smul_right, ← toEuclideanLin_mul]
    have hinner2 : ⟪v₁, P.toEuclideanLin z⟫_ℝ =
        (c * rScale (g t) ^ 2) * ⟪z, (Aᵀ * P).toEuclideanLin z⟫_ℝ := by
      simp only [v₁]; rw [real_inner_smul_left]; congr 1
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [← Matrix.vecMul_transpose A z.ofLp, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec z.ofLp Aᵀ]
    rw [hinner1, hinner2, map_add, LinearMap.add_apply, inner_add_right]
    ring
  have hd1_le : ⟪z, P.toEuclideanLin v₁⟫_ℝ + ⟪v₁, P.toEuclideanLin z⟫_ℝ ≤
      -(c * lambdaMin (uvcQ_posDef hLMI).isHermitian) := by
    rw [hd1_eq]
    exact (mul_le_mul_of_nonneg_left hric hc.le).trans_eq (by ring)
  have hPsym : ⟪v₂, P.toEuclideanLin z⟫_ℝ = ⟪z, P.toEuclideanLin v₂⟫_ℝ := by
    rw [real_inner_comm]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian z v₂
  have hr_norm_z : rScale (g t) * ‖z‖ = 1 := by
    have hsq : (rScale (g t) * ‖z‖) ^ 2 = 1 := by
      rw [mul_pow]; exact rScale_sq_mul_norm_zCoord_sq hg
    nlinarith [mul_nonneg (rScale_nonneg (g t)) (norm_nonneg z)]
  have hJ_norm : ‖J.toEuclideanLin delta‖ ≤ (3 / 2 : ℝ) * ‖delta‖ := by
    have hJ_eq : J.toEuclideanLin delta = delta - (1 / 2 : ℝ) • PiMat.toEuclideanLin delta := by
      simp [J, map_sub, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hPi_op : ‖PiMat.toEuclideanLin.toContinuousLinearMap‖ = 1 :=
      norm_projMat_toEuclideanLin hg
    have hPi_le : ‖PiMat.toEuclideanLin delta‖ ≤ ‖delta‖ := by
      have hle := PiMat.toEuclideanLin.toContinuousLinearMap.le_opNorm delta
      rw [hPi_op, one_mul] at hle
      exact hle
    rw [hJ_eq]
    calc ‖delta - (1 / 2 : ℝ) • PiMat.toEuclideanLin delta‖
        ≤ ‖delta‖ + ‖(1 / 2 : ℝ) • PiMat.toEuclideanLin delta‖ := norm_sub_le _ _
      _ = ‖delta‖ + (1 / 2 : ℝ) * ‖PiMat.toEuclideanLin delta‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖delta‖ + (1 / 2 : ℝ) * ‖delta‖ := by linarith
      _ = (3 / 2 : ℝ) * ‖delta‖ := by ring
  have hd2_le : ⟪z, P.toEuclideanLin v₂⟫_ℝ + ⟪v₂, P.toEuclideanLin z⟫_ℝ ≤
      3 * ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖delta‖ := by
    rw [hPsym]
    have h2 : ⟪z, P.toEuclideanLin v₂⟫_ℝ + ⟪z, P.toEuclideanLin v₂⟫_ℝ =
        (2 * rScale (g t)) * ⟪z, P.toEuclideanLin (J.toEuclideanLin delta)⟫_ℝ := by
      simp only [v₂, map_smul, real_inner_smul_right]; ring
    rw [h2]
    calc (2 * rScale (g t)) * ⟪z, P.toEuclideanLin (J.toEuclideanLin delta)⟫_ℝ
        ≤ (2 * rScale (g t)) * |⟪z, P.toEuclideanLin (J.toEuclideanLin delta)⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by norm_num) (rScale_nonneg _))
      _ ≤ (2 * rScale (g t)) * (‖z‖ * ‖P.toEuclideanLin (J.toEuclideanLin delta)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
            (mul_nonneg (by norm_num) (rScale_nonneg _))
      _ = 2 * (rScale (g t) * ‖z‖) *
            ‖P.toEuclideanLin.toContinuousLinearMap (J.toEuclideanLin delta)‖ := by
          change _ = 2 * (rScale (g t) * ‖z‖) * ‖P.toEuclideanLin (J.toEuclideanLin delta)‖; ring
      _ ≤ 2 * 1 * (‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖J.toEuclideanLin delta‖) := by
          rw [hr_norm_z]
          exact mul_le_mul_of_nonneg_left
            (P.toEuclideanLin.toContinuousLinearMap.le_opNorm _) (by norm_num)
      _ ≤ 2 * 1 * (‖P.toEuclideanLin.toContinuousLinearMap‖ * ((3 / 2 : ℝ) * ‖delta‖)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hJ_norm (norm_nonneg _)) (by norm_num)
      _ = 3 * ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖delta‖ := by ring
  let d : ℝ := (⟪z, P.toEuclideanLin v₁⟫_ℝ + ⟪v₁, P.toEuclideanLin z⟫_ℝ) +
    (⟪z, P.toEuclideanLin v₂⟫_ℝ + ⟪v₂, P.toEuclideanLin z⟫_ℝ)
  refine ⟨d, hV'.congr_deriv ?_, add_le_add hd1_le hd2_le⟩
  simp only [d, z, map_add, inner_add_left, inner_add_right]
  ring

/-- Lyapunov derivative decay estimate along the unit-vector flow: if $g(t) \neq 0$ and
$\dot{g}(t) = c H_\alpha K g(t) / \|g(t)\|$ with $c > 0$, then $t \mapsto V(z(g(t)))$ is
differentiable at $t$ with derivative $d \le -c \lambda_{\min}(Q)$. -/
theorem lyapV_zCoord_hasDerivAt_le {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {c t : ℝ} (hc : 0 < c) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : g t ≠ 0)
    (hg' : HasDerivAt g (c • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ lyapV X⁻¹ (zCoord (g s))) d t ∧
      d ≤ -(c * lambdaMin (uvcQ_posDef hLMI).isHermitian) := by
  simpa only [norm_zero, mul_zero, add_zero] using
    lyapV_zCoord_hasDerivAt_add_le hLMI hα_nonneg hα_sum hc hg (delta := 0)
      (by simpa only [add_zero] using hg')

end RepairedLMI

/-! ### 3. Origin Non-Escape and Finite-Time Convergence -/

section FiniteTimeStability

private lemma lyapV_zCoord_nonneg {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (g : EuclideanSpace ℝ (Fin n)) : 0 ≤ lyapV P (zCoord g) :=
  le_trans (mul_nonneg (lambdaMin_pos hP).le (sq_nonneg _))
    (hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (zCoord g))

private lemma lyapV_zCoord_eq_zero_iff {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (g : EuclideanSpace ℝ (Fin n)) : lyapV P (zCoord g) = 0 ↔ g = 0 := by
  constructor
  · intro h0
    have hray := hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (zCoord g)
    have hlam : 0 < lambdaMin hP.isHermitian := lambdaMin_pos hP
    rw [lyapV_def] at h0
    have hnorm_le : ‖zCoord g‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hray.trans h0.le) hlam
    rw [norm_zCoord_sq] at hnorm_le
    exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg g))
  · rintro rfl; simp

private lemma lyapV_zCoord_interval_decay {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {c : ℝ} (hc : 0 < c) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (c • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hne : ∀ x ∈ Ioo a b, g x ≠ 0) :
    lyapV X⁻¹ (zCoord (g b)) ≤
      lyapV X⁻¹ (zCoord (g a)) - c * lambdaMin (uvcQ_posDef hLMI).isHermitian * (b - a) := by
  set v : ℝ → ℝ := fun t ↦ lyapV X⁻¹ (zCoord (g t))
  have hv_cont : ContinuousOn v (Icc a b) :=
    ((continuous_lyapV X⁻¹).comp continuous_zCoord).comp_continuousOn
      (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
  have hv_deriv : ∀ x ∈ Ioo a b, HasDerivAt v (deriv v x) x := fun x hx ↦ by
    obtain ⟨d, hd, _⟩ := lyapV_zCoord_hasDerivAt_le hLMI hα_nonneg hα_sum hc
      (hne x hx) (hg_ode x (ha.trans_lt hx.1) (hne x hx))
    rwa [hd.deriv]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) hab hv_cont hv_deriv
  obtain ⟨d, hd, hd_le⟩ := lyapV_zCoord_hasDerivAt_le hLMI hα_nonneg hα_sum hc
    (hne ξ hξ) (hg_ode ξ (ha.trans_lt hξ.1) (hne ξ hξ))
  rw [hd.deriv] at hslope
  have hbound : (v b - v a) / (b - a) ≤ -(c * lambdaMin (uvcQ_posDef hLMI).isHermitian) := by
    rw [← hslope]; exact hd_le
  rw [div_le_iff₀ (sub_pos.mpr hab)] at hbound; linarith

/-- **Origin non-escape for the average closed-loop UVC dynamics**: any continuous trajectory on
$[0, \infty)$ solving the polytopic unit-vector ODE away from the origin that hits $0$ at some
$t_0 \ge 0$ must remain identically $0$ for all $t \ge t_0$. -/
theorem uvc_origin_non_escape {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {c : ℝ} (hc : 0 < c) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (c • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hg0 : g t₀ = 0) :
    ∀ t ≥ t₀, g t = 0 := by
  intro t ht; by_contra hgt
  let S : Set ℝ := {s ∈ Icc t₀ t | g s = 0}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hg0⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hc_Icc : ContinuousOn g (Icc t₀ t) :=
      hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀))
    exact hc_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ha_lt : a < t := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ hgt (heq ▸ ha_mem.2)
  have hne : ∀ x ∈ Ioo a t, g x ≠ 0 := fun x hx hgx ↦
    not_le_of_gt hx.1 (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hx.1.le, hx.2.le⟩, hgx⟩)
  have hdec := lyapV_zCoord_interval_decay hLMI hα_nonneg hα_sum hc hg_cont hg_ode
    (ht₀.trans ha_mem.1.1) ha_lt hne
  have hVa : lyapV X⁻¹ (zCoord (g a)) = 0 := by rw [ha_mem.2, zCoord_zero, lyapV_zero]
  have hVb : 0 ≤ lyapV X⁻¹ (zCoord (g t)) := lyapV_zCoord_nonneg (uvcP_posDef hLMI) (g t)
  have hdrop : 0 < c * lambdaMin (uvcQ_posDef hLMI).isHermitian * (t - a) :=
    mul_pos (mul_pos hc (lambdaMin_pos (uvcQ_posDef hLMI))) (sub_pos.mpr ha_lt)
  linarith

/-- **Finite-time Lyapunov stability of the average closed-loop UVC system**:
under `UVCLMICondition H μ X M L`, for any polytopic parameter $\alpha$ in the unit simplex, any
speed scale $c > 0$, and any continuous trajectory $g$ on $[0, \infty)$ solving
$\dot{g} = c H_\alpha K g / \|g\|$ whenever $t > 0$ and $g(t) \neq 0$ (with $K = L X^{-1}$ and
$Q = X^{-1} M X^{-1}$), trajectories cannot escape the origin and reach $g(t) = 0$ for all
$t \ge T_r$, where $T_r = V(z(g(0))) / (c \lambda_{\min}(Q))$. -/
theorem thm_2_finite_time_convergence {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {c : ℝ} (hc : 0 < c) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (c • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    let T_r : ℝ :=
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        (c * lambdaMin (uvcQ_posDef hLMI).isHermitian)
    0 ≤ T_r ∧ (∀ t₀ ≥ 0, g t₀ = 0 → ∀ t ≥ t₀, g t = 0) ∧ (∀ t ≥ T_r, g t = 0) := by
  dsimp only
  have hQ : (X⁻¹ * M * X⁻¹).PosDef := uvcQ_posDef hLMI
  have hP : X⁻¹.PosDef := uvcP_posDef hLMI
  have hrate : 0 < c * lambdaMin hQ.isHermitian := mul_pos hc (lambdaMin_pos hQ)
  have hV0_eq : (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) = lyapV X⁻¹ (zCoord (g 0)) := by
    split_ifs with h0
    · rw [h0, zCoord_zero, lyapV_zero]
    · rfl
  have hTr_nonneg : 0 ≤
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) / (c * lambdaMin hQ.isHermitian) := by
    rw [hV0_eq]; exact div_nonneg (lyapV_zCoord_nonneg hP (g 0)) hrate.le
  have hnon_esc : ∀ t₀ ≥ 0, g t₀ = 0 → ∀ t ≥ t₀, g t = 0 := fun t₀ ht₀ hg0 t ht ↦
    uvc_origin_non_escape hLMI hα_nonneg hα_sum hc hg_cont hg_ode ht₀ hg0 t ht
  refine ⟨hTr_nonneg, hnon_esc, fun t ht ↦ ?_⟩
  by_contra hgt
  by_cases ht0 : t = 0
  · subst ht0
    have hTr0 : (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        (c * lambdaMin hQ.isHermitian) = 0 := le_antisymm ht hTr_nonneg
    rw [hV0_eq, div_eq_zero_iff] at hTr0
    rcases hTr0 with hV0 | hrate0
    · exact hgt ((lyapV_zCoord_eq_zero_iff hP (g 0)).mp hV0)
    · exact hrate.ne' hrate0
  · have ht_pos : 0 < t := lt_of_le_of_ne (hTr_nonneg.trans ht) (Ne.symm ht0)
    have hne : ∀ s ∈ Ioo 0 t, g s ≠ 0 := fun s hs hgs ↦ hgt (hnon_esc s hs.1.le hgs t hs.2.le)
    have hdec := lyapV_zCoord_interval_decay hLMI hα_nonneg hα_sum hc hg_cont hg_ode
      le_rfl ht_pos hne
    have hmul : lyapV X⁻¹ (zCoord (g 0)) ≤ c * lambdaMin hQ.isHermitian * t := by
      rwa [ge_iff_le, hV0_eq, div_le_iff₀' hrate] at ht
    have hVt_nonpos : lyapV X⁻¹ (zCoord (g t)) ≤ 0 := by linarith
    have hVt_zero : lyapV X⁻¹ (zCoord (g t)) = 0 :=
      le_antisymm hVt_nonpos (lyapV_zCoord_nonneg hP (g t))
    exact hgt ((lyapV_zCoord_eq_zero_iff hP (g t)).mp hVt_zero)

/-- $\tau$-time specialization of finite-time convergence (`c = 1 / ω` with `ω > 0`), giving
reaching time bound $T_{r,\tau} = \omega V_0 / \lambda_{\min}(Q)$. -/
theorem thm_2_tau_time {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {ω : ℝ} (hω : 0 < ω) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ τ > 0, g τ ≠ 0 →
      HasDerivAt g ((1 / ω) • ((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g τ‖⁻¹ • g τ)) τ) :
    let T_r_tau : ℝ :=
      ω * (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    0 ≤ T_r_tau ∧ (∀ τ₀ ≥ 0, g τ₀ = 0 → ∀ τ ≥ τ₀, g τ = 0) ∧ (∀ τ ≥ T_r_tau, g τ = 0) := by
  have hmain := thm_2_finite_time_convergence hLMI hα_nonneg hα_sum (one_div_pos.mpr hω)
    hg_cont hg_ode
  have hTr_eq :
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
          ((1 / ω) * lambdaMin (uvcQ_posDef hLMI).isHermitian) =
        ω * (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
          lambdaMin (uvcQ_posDef hLMI).isHermitian := by
    field_simp [hω.ne']
  simpa only [hTr_eq] using hmain

/-- Physical $t$-time specialization of finite-time convergence (`c = 1`), giving reaching time
bound $T_r = V_0 / \lambda_{\min}(Q)$. -/
theorem thm_2_physical_time {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_ode : ∀ t > 0, g t ≠ 0 →
      HasDerivAt g (((∑ i, α i • H i) * (L * X⁻¹)).toEuclideanLin (‖g t‖⁻¹ • g t)) t) :
    let T_r : ℝ :=
      (if g 0 = 0 then 0 else lyapV X⁻¹ (zCoord (g 0))) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
    0 ≤ T_r ∧ (∀ t₀ ≥ 0, g t₀ = 0 → ∀ t ≥ t₀, g t = 0) ∧ (∀ t ≥ T_r, g t = 0) := by
  have hmain := thm_2_finite_time_convergence hLMI hα_nonneg hα_sum zero_lt_one hg_cont
    (fun t ht hgt ↦ by simpa only [one_smul] using hg_ode t ht hgt)
  simpa only [one_mul] using hmain

end FiniteTimeStability

/-! ### 4. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

private lemma witness_schur_posDef {c : ℝ} (hc : c = 9 / 10 ∨ c = 11 / 10) :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Hi := c • H₀
    (-(Hi * (-1) + (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Hiᵀ + (3 / 4 : ℝ) • 1 +
      (1 / 4 : ℝ) • 1 + (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Hiᵀ *
      ((1 / 3 : ℝ) • 1) * (Hi * (-1)))).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,
    fun x hx ↦ ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue] <;>
      norm_num <;> ring
  · have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun j ↦ by fin_cases j <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul]
    rcases hc with rfl | rfl <;> norm_num <;>
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]

/-- Concrete non-diagonal `Fin 2` polytopic witness showing `UVCLMICondition` is jointly
inhabited for a non-diagonal matrix polytope $\{0.9 H_0, 1.1 H_0\}$ with $X = I$,
$M = \tfrac{1}{4} I$, $L = -I$, and $\mu = 3$. -/
theorem exists_uvcLMICondition_fin_two_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(9 / 10 : ℝ) • H₀, (11 / 10 : ℝ) • H₀]
    UVCLMICondition H 3 1 ((1 / 4 : ℝ) • 1) (-1) := by
  dsimp only
  refine ⟨by norm_num, Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), fun i ↦ ?_⟩
  have hμ : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  rw [uvcVertexLMI_def]
  have htr :
      (![(9 / 10 : ℝ) • !![2, 1; 1, 2], (11 / 10 : ℝ) • !![2, 1; 1, 2]] i) * (-1) =
        ((-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          (![(9 / 10 : ℝ) • !![2, 1; 1, 2], (11 / 10 : ℝ) • !![2, 1; 1, 2]] i)ᵀ)ᵀ := by
    simp
  rw [htr, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hμ, ← htr, smul_one_inv (by norm_num)]
  fin_cases i
  · exact witness_schur_posDef (Or.inl rfl)
  · exact witness_schur_posDef (Or.inr rfl)

/-- Concrete `Fin 2` trajectory witness satisfying both `UVCLMICondition` and the closed-loop ODE
hypotheses of `thm_2_finite_time_convergence` along an eigenvector ray reaching the origin in
finite time. -/
theorem exists_thm_2_trajectory_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(9 / 10 : ℝ) • H₀, (11 / 10 : ℝ) • H₀]
    let α : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let u : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, -1]
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ max (1 - t) 0 • u
    UVCLMICondition H 3 1 ((1 / 4 : ℝ) • 1) (-1) ∧
      (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ContinuousOn g (Ici 0) ∧
      ∀ t > 0, g t ≠ 0 →
        HasDerivAt g (((∑ i, α i • H i) * ((-1 : Matrix (Fin 2) (Fin 2) ℝ) * 1⁻¹)).toEuclideanLin
          (‖g t‖⁻¹ • g t)) t := by
  dsimp only
  set u : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, -1]
  refine ⟨exists_uvcLMICondition_fin_two_witness, fun i ↦ by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · exact (Continuous.smul ((continuous_const.sub continuous_id).max (continuous_const : Continuous
      fun _ : ℝ ↦ (0 : ℝ))) (continuous_const : Continuous fun _ : ℝ ↦ u)).continuousOn
  · intro t _ hgt
    have ht1 : t < 1 := by
      by_contra hle; push Not at hle
      exact hgt (by simp [max_eq_right (sub_nonpos.mpr hle)])
    have hnorm_v : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
    have hnorm_u : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hnorm_v,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have heig : ((∑ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i •
        ![(9 / 10 : ℝ) • !![2, 1; 1, 2], (11 / 10 : ℝ) • !![2, 1; 1, 2]] i) *
        ((-1 : Matrix (Fin 2) (Fin 2) ℝ) * 1⁻¹)).toEuclideanLin u = (-1 : ℝ) • u := by
      rw [map_smul, smul_comm (-1 : ℝ)]
      congr 1; ext j
      fin_cases j <;> simp [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;>
        norm_num
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hnorm_g : ‖max (1 - t) 0 • u‖ = 1 - t := by
      rw [max_eq_left h1t.le, norm_smul, Real.norm_of_nonneg h1t.le, hnorm_u, mul_one]
    have hderiv_ev : ∀ᶠ s in nhds t, max (1 - s) 0 • u = (1 - s) • u := by
      filter_upwards [eventually_lt_nhds ht1] with s hs
      rw [max_eq_left (sub_pos.mpr hs).le]
    have hbase : HasDerivAt (fun s ↦ (1 - s) • u) ((-1 : ℝ) • u) t :=
      (((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)).smul_const u
    refine (hbase.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
    conv_rhs => rw [hnorm_g, max_eq_left h1t.le, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, heig]

end Witnesses

end Papers.arxiv_2504_07251
