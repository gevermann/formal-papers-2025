module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.Discretization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scaled Discrete Inner Products, Norms, and Stiffness Coercivity for Radial HMHF

This module formalizes the mesh-scaled and diagonally weighted discrete $L^2$ inner products and
norms used throughout Sections 3–5 of Nam Anh Nguyen and Arnold Reusken, *Discretization error
analysis for a radially symmetric harmonic map heat flow problem* (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`), together with Cauchy–Schwarz and the
discrete radial Hardy–Poincaré coercivity inequality for the weighted stiffness matrix $D C$:

1. `scaledL2Inner` ($h \langle u, v \rangle$), `scaledL2Norm` ($\|v\|_{2, h}$), and
   `diagScaledL2Norm` ($\|v\|_{D, h} = \|D^{1/2} v\|_{2, h}$).
2. Squared norm identities, polarization, Cauchy–Schwarz
   (`abs_scaledL2Inner_le_mul_scaledL2Norm`), and the norm hierarchy
   $\|v\|_{D, h} \le \|v\|_{2, h} \le \|v\|_\infty$.
3. `Matrix.Norms.L2Operator` compatibility bounds `scaledL2Norm_mulVec_le` and
   `l2_opNorm_diagonal_le`.
4. Exact difference-square representation of $h \langle D C v, v \rangle$ and discrete radial
   Hardy–Poincaré coercivity
   $h \sum_{i=1}^N x_i^\beta v_i^2 \le \frac{2}{\beta} h \langle D C v, v \rangle$ for
   $\beta \in (0, 2]$ (`meshStep_mul_sum_gridPoint_rpow_mul_sq_le_radialStiffness`).

## Main declarations

* `Papers.arxiv_2503_03525.scaledL2Inner`, `Papers.arxiv_2503_03525.scaledL2Norm`,
  `Papers.arxiv_2503_03525.diagScaledL2Norm`
* `Papers.arxiv_2503_03525.scaledL2Norm_sq`, `Papers.arxiv_2503_03525.diagScaledL2Norm_sq`,
  `Papers.arxiv_2503_03525.two_mul_scaledL2Inner_sub_left`,
  `Papers.arxiv_2503_03525.abs_scaledL2Inner_le_mul_scaledL2Norm`
* `Papers.arxiv_2503_03525.diagScaledL2Norm_le_scaledL2Norm`,
  `Papers.arxiv_2503_03525.scaledL2Norm_le_norm`
* `Papers.arxiv_2503_03525.scaledL2Norm_mulVec_le`,
  `Papers.arxiv_2503_03525.l2_opNorm_diagonal_le`
* `Papers.arxiv_2503_03525.sq_apply_le_one_sub_log_mul_radialStiffness`,
  `Papers.arxiv_2503_03525.meshStep_mul_sum_gridPoint_rpow_mul_sq_le_radialStiffness`

## Source correspondence

`HMHFdiscreteRevision.tex`, Section 3 (lines 337–340) and
Section 5: `scaledL2Inner`, `scaledL2Norm`, `diagScaledL2Norm`,
`diagScaledL2Norm_le_scaledL2Norm`, `scaledL2Norm_le_norm`, `scaledL2Norm_mulVec_le`,
`l2_opNorm_diagonal_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_03525

/-! ### Scaled Euclidean Inner Product and Norms -/

/-- Mesh-scaled discrete `L²` inner product `h * ⟨u, v⟩ = h * ∑ i, u i * v i`. -/
noncomputable def scaledL2Inner {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  meshStep N * (u ⬝ᵥ v)

/-- Definitional unfolding of `scaledL2Inner`. -/
theorem scaledL2Inner_def {N : ℕ} (u v : Fin N → ℝ) :
    scaledL2Inner u v = meshStep N * (u ⬝ᵥ v) := rfl

theorem scaledL2Inner_comm {N : ℕ} (u v : Fin N → ℝ) :
    scaledL2Inner u v = scaledL2Inner v u := by
  simp [scaledL2Inner_def, dotProduct_comm]

/-- Mesh-scaled discrete `L²` norm `‖v‖_{2, h} = √(h * ⟨v, v⟩)`. -/
noncomputable def scaledL2Norm {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (meshStep N * (v ⬝ᵥ v))

/-- Definitional unfolding of `scaledL2Norm`. -/
theorem scaledL2Norm_def {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Norm v = Real.sqrt (meshStep N * (v ⬝ᵥ v)) := rfl

/-- Diagonally weighted discrete norm `‖v‖_{D, h} = ‖D^(1/2) v‖_{2, h}`. -/
noncomputable def diagScaledL2Norm {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  scaledL2Norm (gridDiagPow N (1 / 2) *ᵥ v)

/-- Definitional unfolding of `diagScaledL2Norm`. -/
theorem diagScaledL2Norm_def {N : ℕ} (v : Fin N → ℝ) :
    diagScaledL2Norm v = scaledL2Norm (gridDiagPow N (1 / 2) *ᵥ v) := rfl

theorem scaledL2Norm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ scaledL2Norm v :=
  Real.sqrt_nonneg _

theorem diagScaledL2Norm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ diagScaledL2Norm v :=
  scaledL2Norm_nonneg _

private lemma dotProduct_self_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Squared norm identity `‖v‖_{2, h}^2 = h * (v ⬝ᵥ v)`. -/
theorem scaledL2Norm_sq {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Norm v ^ 2 = meshStep N * (v ⬝ᵥ v) :=
  Real.sq_sqrt (mul_nonneg (meshStep_pos N).le (dotProduct_self_nonneg v))

/-- Squared diagonally weighted norm identity `‖v‖_{D, h}^2 = h * ((D *ᵥ v) ⬝ᵥ v)`. -/
theorem diagScaledL2Norm_sq {N : ℕ} (v : Fin N → ℝ) :
    diagScaledL2Norm v ^ 2 = meshStep N * ((gridDiagMatrix N *ᵥ v) ⬝ᵥ v) := by
  rw [diagScaledL2Norm_def, scaledL2Norm_sq]
  congr 1
  simp only [dotProduct, gridDiagPow_mulVec_apply, gridDiagMatrix_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (gridPoint N i) ^ (1 / 2 : ℝ) * (gridPoint N i) ^ (1 / 2 : ℝ) = gridPoint N i := by
    rw [← Real.rpow_add (gridPoint_pos N i), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one]
  calc
    (gridPoint N i) ^ (1 / 2 : ℝ) * v i * ((gridPoint N i) ^ (1 / 2 : ℝ) * v i)
      = ((gridPoint N i) ^ (1 / 2 : ℝ) * (gridPoint N i) ^ (1 / 2 : ℝ)) * v i * v i := by ring
    _ = gridPoint N i * v i * v i := by rw [hsq]

theorem scaledL2Norm_eq_sqrt_norm_toLp {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Norm v = Real.sqrt (meshStep N) * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [scaledL2Norm_def, Real.sqrt_mul (meshStep_pos N).le, ← hsq,
    Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v))]

theorem scaledL2Norm_eq_zero_iff {N : ℕ} (v : Fin N → ℝ) : scaledL2Norm v = 0 ↔ v = 0 := by
  rw [scaledL2Norm_eq_sqrt_norm_toLp, mul_eq_zero, Real.sqrt_eq_zero (meshStep_pos N).le,
    or_iff_right (meshStep_ne_zero N), norm_eq_zero, WithLp.toLp_eq_zero]

theorem diagScaledL2Norm_eq_zero_iff {N : ℕ} (v : Fin N → ℝ) : diagScaledL2Norm v = 0 ↔ v = 0 := by
  rw [diagScaledL2Norm_def, scaledL2Norm_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    rw [gridDiagPow_mulVec_apply, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (Real.rpow_pos_of_pos (gridPoint_pos N i) (1 / 2)).ne'
  · rintro rfl
    simp

theorem scaledL2Norm_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    scaledL2Norm (c • v) = |c| * scaledL2Norm v := by
  rw [scaledL2Norm_eq_sqrt_norm_toLp, scaledL2Norm_eq_sqrt_norm_toLp, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs]
  ring

theorem diagScaledL2Norm_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    diagScaledL2Norm (c • v) = |c| * diagScaledL2Norm v := by
  rw [diagScaledL2Norm_def, Matrix.mulVec_smul, scaledL2Norm_smul, ← diagScaledL2Norm_def]

theorem scaledL2Norm_add_le {N : ℕ} (u v : Fin N → ℝ) :
    scaledL2Norm (u + v) ≤ scaledL2Norm u + scaledL2Norm v := by
  simp only [scaledL2Norm_eq_sqrt_norm_toLp, WithLp.toLp_add]
  calc
    Real.sqrt (meshStep N) * ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖
      ≤ Real.sqrt (meshStep N) * (‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (meshStep N) * ‖WithLp.toLp 2 u‖ +
          Real.sqrt (meshStep N) * ‖WithLp.toLp 2 v‖ := by ring

theorem diagScaledL2Norm_add_le {N : ℕ} (u v : Fin N → ℝ) :
    diagScaledL2Norm (u + v) ≤ diagScaledL2Norm u + diagScaledL2Norm v := by
  simp only [diagScaledL2Norm_def, Matrix.mulVec_add]
  exact scaledL2Norm_add_le _ _

theorem scaledL2Norm_sub_le {N : ℕ} (u v : Fin N → ℝ) :
    scaledL2Norm (u - v) ≤ scaledL2Norm u + scaledL2Norm v := by
  rw [sub_eq_add_neg]
  calc
    scaledL2Norm (u + -v) ≤ scaledL2Norm u + scaledL2Norm (-v) := scaledL2Norm_add_le u (-v)
    _ = scaledL2Norm u + scaledL2Norm v := by
        have hneg : -v = (-1 : ℝ) • v := by simp
        rw [hneg, scaledL2Norm_smul, abs_neg, abs_one, one_mul]

theorem diagScaledL2Norm_sub_le {N : ℕ} (u v : Fin N → ℝ) :
    diagScaledL2Norm (u - v) ≤ diagScaledL2Norm u + diagScaledL2Norm v := by
  simp only [diagScaledL2Norm_def, Matrix.mulVec_sub]
  exact scaledL2Norm_sub_le _ _

/-- Norm hierarchy `‖v‖_{D, h} ≤ ‖v‖_{2, h}`. -/
theorem diagScaledL2Norm_le_scaledL2Norm {N : ℕ} (v : Fin N → ℝ) :
    diagScaledL2Norm v ≤ scaledL2Norm v := by
  rw [← sq_le_sq₀ (diagScaledL2Norm_nonneg v) (scaledL2Norm_nonneg v), diagScaledL2Norm_sq,
    scaledL2Norm_sq]
  refine mul_le_mul_of_nonneg_left ?_ (meshStep_pos N).le
  simp only [dotProduct, Matrix.mulVec_diagonal, gridDiagMatrix_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    gridPoint N i * v i * v i = gridPoint N i * (v i * v i) := by ring
    _ ≤ 1 * (v i * v i) :=
        mul_le_mul_of_nonneg_right (gridPoint_le_one N i) (mul_self_nonneg (v i))
    _ = v i * v i := one_mul _

/-- Norm hierarchy `‖v‖_{2, h} ≤ ‖v‖_∞`. -/
theorem scaledL2Norm_le_norm {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Norm v ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (scaledL2Norm_nonneg v) (norm_nonneg v), scaledL2Norm_sq, dotProduct]
  have hms : 0 ≤ meshStep N := (meshStep_pos N).le
  calc
    meshStep N * ∑ i : Fin N, v i * v i
      ≤ meshStep N * ∑ _i : Fin N, ‖v‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hms
        have hvi : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
        have hsq : v i ^ 2 ≤ ‖v‖ ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg v)] using hvi)
        simpa [sq] using hsq
    _ = meshStep N * ((N : ℝ) * ‖v‖ ^ 2) := by simp
    _ ≤ meshStep N * (((N : ℝ) + 1) * ‖v‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hms
        nlinarith [sq_nonneg ‖v‖]
    _ = ((N : ℝ) + 1) * meshStep N * ‖v‖ ^ 2 := by ring
    _ = ‖v‖ ^ 2 := by rw [nat_add_one_mul_meshStep, one_mul]

section MatrixL2OpNorm

open scoped Matrix.Norms.L2Operator

/-- Matrix-vector operator bound `‖M *ᵥ v‖_{2, h} ≤ ‖M‖ * ‖v‖_{2, h}` with respect to the
`Matrix.Norms.L2Operator` norm. -/
theorem scaledL2Norm_mulVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    scaledL2Norm (M *ᵥ v) ≤ ‖M‖ * scaledL2Norm v := by
  rw [scaledL2Norm_eq_sqrt_norm_toLp, scaledL2Norm_eq_sqrt_norm_toLp]
  have hop := M.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have hop' : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
    simpa [WithLp.equiv_symm_apply] using hop
  calc
    Real.sqrt (meshStep N) * ‖WithLp.toLp 2 (M *ᵥ v)‖
      ≤ Real.sqrt (meshStep N) * (‖M‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left hop' (Real.sqrt_nonneg _)
    _ = ‖M‖ * (Real.sqrt (meshStep N) * ‖WithLp.toLp 2 v‖) := by ring

/-- Operator norm bound `‖Matrix.diagonal d‖ ≤ ‖d‖` under `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_diagonal_le {N : ℕ} (d : Fin N → ℝ) :
    ‖(Matrix.diagonal d : Matrix (Fin N) (Fin N) ℝ)‖ ≤ ‖d‖ :=
  (Matrix.l2_opNorm_diagonal d).le

end MatrixL2OpNorm

/-! ### Bilinear Algebra, Cauchy–Schwarz, and Discrete Radial Stiffness Coercivity -/

theorem scaledL2Inner_self {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Inner v v = scaledL2Norm v ^ 2 :=
  (scaledL2Norm_sq v).symm

theorem scaledL2Inner_add_left {N : ℕ} (u v w : Fin N → ℝ) :
    scaledL2Inner (u + v) w = scaledL2Inner u w + scaledL2Inner v w := by
  rw [scaledL2Inner_def, scaledL2Inner_def, scaledL2Inner_def, add_dotProduct, mul_add]

theorem scaledL2Inner_sub_left {N : ℕ} (u v w : Fin N → ℝ) :
    scaledL2Inner (u - v) w = scaledL2Inner u w - scaledL2Inner v w := by
  rw [scaledL2Inner_def, scaledL2Inner_def, scaledL2Inner_def, sub_dotProduct, mul_sub]

theorem scaledL2Inner_neg_left {N : ℕ} (u v : Fin N → ℝ) :
    scaledL2Inner (-u) v = -scaledL2Inner u v := by
  rw [scaledL2Inner_def, scaledL2Inner_def, neg_dotProduct, mul_neg]

theorem scaledL2Inner_smul_left {N : ℕ} (c : ℝ) (u v : Fin N → ℝ) :
    scaledL2Inner (c • u) v = c * scaledL2Inner u v := by
  rw [scaledL2Inner_def, scaledL2Inner_def, smul_dotProduct, smul_eq_mul, mul_left_comm]

/-- Polarization identity
`2 * scaledL2Inner (u - v) u = scaledL2Norm u ^ 2 - scaledL2Norm v ^ 2 + scaledL2Norm (u - v) ^ 2`.
-/
theorem two_mul_scaledL2Inner_sub_left {N : ℕ} (u v : Fin N → ℝ) :
    2 * scaledL2Inner (u - v) u =
      scaledL2Norm u ^ 2 - scaledL2Norm v ^ 2 + scaledL2Norm (u - v) ^ 2 := by
  simp only [scaledL2Inner_def, scaledL2Norm_sq, sub_dotProduct, dotProduct_sub,
    dotProduct_comm v u]
  ring

/-- Cauchy–Schwarz inequality `|scaledL2Inner u v| ≤ scaledL2Norm u * scaledL2Norm v`. -/
theorem abs_scaledL2Inner_le_mul_scaledL2Norm {N : ℕ} (u v : Fin N → ℝ) :
    |scaledL2Inner u v| ≤ scaledL2Norm u * scaledL2Norm v := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) u v
  have hms : 0 ≤ meshStep N := (meshStep_pos N).le
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (scaledL2Norm_nonneg u) (scaledL2Norm_nonneg v)),
    sq_abs, mul_pow, scaledL2Norm_sq, scaledL2Norm_sq, scaledL2Inner_def]
  calc
    (meshStep N * (u ⬝ᵥ v)) ^ 2 = meshStep N ^ 2 * (u ⬝ᵥ v) ^ 2 := by ring
    _ ≤ meshStep N ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (meshStep N * (u ⬝ᵥ u)) * (meshStep N * (v ⬝ᵥ v)) := by ring

private noncomputable def extZeroGridVec {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then v ⟨k, hk⟩ else 0

private lemma extZeroGridVec_lt {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    extZeroGridVec v k = v ⟨k, hk⟩ := by
  simp [extZeroGridVec, hk]

private lemma extZeroGridVec_ge {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    extZeroGridVec v k = 0 := by
  have hnot : ¬ k < N := not_lt.mpr hk
  simp [extZeroGridVec, hnot]

private lemma scaledL2Inner_gridDiagMatrix_mul_radialLinearMatrix_eq {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) v =
      (1 / 2) * (extZeroGridVec v 0) ^ 2 +
        ∑ k ∈ Finset.range N,
          ((k : ℝ) + 3 / 2) * (extZeroGridVec v (k + 1) - extZeroGridVec v k) ^ 2 := by
  have hh_ne : meshStep N ≠ 0 := meshStep_ne_zero N
  rw [scaledL2Inner_def, dotProduct, Finset.mul_sum]
  have hrow : ∀ i : Fin N,
      meshStep N * (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) i * v i) =
        2 * ((i : ℕ) + 1 : ℝ) * (extZeroGridVec v i) ^ 2 -
          ((i : ℕ) + 3 / 2 : ℝ) * extZeroGridVec v i * extZeroGridVec v ((i : ℕ) + 1) -
          (if (i : ℕ) = 0 then 0
           else ((i : ℕ) + 1 / 2 : ℝ) * extZeroGridVec v i * extZeroGridVec v ((i : ℕ) - 1)) := by
    intro i
    have hi1_ne : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    rw [Matrix.mulVec, dotProduct]
    have hentry : ∀ j : Fin N,
        (gridDiagMatrix N * radialLinearMatrix N) i j * v j =
          (if i = j then (2 * ((i : ℕ) + 1 : ℝ) / meshStep N) * v j else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then (-(((i : ℕ) + 3 / 2 : ℝ) / meshStep N)) * v j else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then
            (-(((i : ℕ) + 1 / 2 : ℝ) / meshStep N)) * v j else 0) := by
      intro j
      rw [gridDiagMatrix_def, Matrix.diagonal_mul, gridPoint_def, radialLinearMatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, show ¬ ((i : ℕ) + 1 = (i : ℕ)) by omega, add_zero]
        field_simp [hh_ne]
      · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
        · have hsub : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
          simp only [hij, ↓reduceIte, hsup, hsub, zero_add, add_zero]
          field_simp [hh_ne, hi1_ne]
          ring
        · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
          · simp only [hij, ↓reduceIte, hsup, hsub, zero_add]
            field_simp [hh_ne, hi1_ne]
            ring
          · simp [hij, hsup, hsub]
    rw [Finset.sum_congr rfl fun j _ ↦ hentry j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hd : (∑ j : Fin N, if i = j then (2 * ((i : ℕ) + 1 : ℝ) / meshStep N) * v j else 0) =
        (2 * ((i : ℕ) + 1 : ℝ) / meshStep N) * extZeroGridVec v i := by
      simp [extZeroGridVec_lt v i.isLt]
    have hsup_s :
        (∑ j : Fin N,
          if (i : ℕ) + 1 = (j : ℕ) then (-(((i : ℕ) + 3 / 2 : ℝ) / meshStep N)) * v j else 0) =
          (-(((i : ℕ) + 3 / 2 : ℝ) / meshStep N)) * extZeroGridVec v ((i : ℕ) + 1) := by
      by_cases hlt : (i : ℕ) + 1 < N
      · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩
          (fun b _ hb ↦ by simp [show (i : ℕ) + 1 ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)])
          (fun habs ↦ (habs (Finset.mem_univ _)).elim)]
        simp [extZeroGridVec_lt v hlt]
      · rw [Finset.sum_eq_zero fun b _ ↦ by simp [show (i : ℕ) + 1 ≠ (b : ℕ) by omega],
          extZeroGridVec_ge v (by omega), mul_zero]
    have hsub_s :
        (∑ j : Fin N,
          if (j : ℕ) + 1 = (i : ℕ) then (-(((i : ℕ) + 1 / 2 : ℝ) / meshStep N)) * v j else 0) =
          if (i : ℕ) = 0 then 0
          else (-(((i : ℕ) + 1 / 2 : ℝ) / meshStep N)) * extZeroGridVec v ((i : ℕ) - 1) := by
      by_cases hi0 : (i : ℕ) = 0
      · simp only [hi0, ↓reduceIte]
        exact Finset.sum_eq_zero fun b _ ↦ by simp
      · simp only [hi0, ↓reduceIte]
        have hlt : (i : ℕ) - 1 < N := by omega
        rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, hlt⟩
          (fun b _ hb ↦ by
            simp [show (b : ℕ) + 1 ≠ (i : ℕ) from fun h ↦ hb (Fin.ext (by dsimp; omega))])
          (fun habs ↦ (habs (Finset.mem_univ _)).elim)]
        simp [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, extZeroGridVec_lt v hlt]
    rw [hd, hsup_s, hsub_s, ← extZeroGridVec_lt v i.isLt]
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte, add_zero, sub_zero]
      field_simp [hh_ne]
      ring
    · simp only [hi0, ↓reduceIte]
      field_simp [hh_ne]
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Fin.sum_univ_eq_sum_range
    (fun k ↦ 2 * ((k : ℝ) + 1) * (extZeroGridVec v k) ^ 2 -
      ((k : ℝ) + 3 / 2) * extZeroGridVec v k * extZeroGridVec v (k + 1) -
      (if k = 0 then 0
       else ((k : ℝ) + 1 / 2) * extZeroGridVec v k * extZeroGridVec v (k - 1))) N]
  have hsub_shift :
      (∑ k ∈ Finset.range N,
        if k = 0 then (0 : ℝ)
        else ((k : ℝ) + 1 / 2) * extZeroGridVec v k * extZeroGridVec v (k - 1)) =
      ∑ k ∈ Finset.range N,
        ((k : ℝ) + 3 / 2) * extZeroGridVec v k * extZeroGridVec v (k + 1) := by
    rcases N with _ | n
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ, extZeroGridVec_ge v le_rfl]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  rw [Finset.sum_sub_distrib, hsub_shift, ← Finset.sum_sub_distrib]
  have hsq_split :
      (∑ k ∈ Finset.range N,
        ((k : ℝ) + 3 / 2) * (extZeroGridVec v (k + 1) - extZeroGridVec v k) ^ 2) =
      (∑ k ∈ Finset.range N,
        (2 * ((k : ℝ) + 1) * (extZeroGridVec v k) ^ 2 -
          ((k : ℝ) + 3 / 2) * extZeroGridVec v k * extZeroGridVec v (k + 1) -
          ((k : ℝ) + 3 / 2) * extZeroGridVec v k * extZeroGridVec v (k + 1))) +
      ∑ k ∈ Finset.range N,
        ((((k + 1 : ℕ) : ℝ) + 1 / 2) * (extZeroGridVec v (k + 1)) ^ 2 -
          ((k : ℝ) + 1 / 2) * (extZeroGridVec v k) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hsq_split,
    Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * (extZeroGridVec v k) ^ 2) N,
    extZeroGridVec_ge v le_rfl]
  simp only [Nat.cast_zero, zero_add]
  ring

/-- Pointwise discrete radial Poincaré–Hardy bound: for every interior index `i : Fin N`,
`(v i)^2 ≤ (1 - log x_i) * h ⟨D C v, v⟩`. -/
theorem sq_apply_le_one_sub_log_mul_radialStiffness {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    (v i) ^ 2 ≤
      (1 - Real.log (gridPoint N i)) *
        scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) v := by
  let g : ℕ → ℝ := extZeroGridVec v
  have hvi : v i = -(∑ k ∈ Finset.Ico (i : ℕ) N, (g (k + 1) - g k)) := by
    rw [Finset.sum_Ico_sub g i.isLt.le]
    dsimp only [g]
    rw [extZeroGridVec_ge v le_rfl, extZeroGridVec_lt v i.isLt, zero_sub, neg_neg]
  have hcs :
      (∑ k ∈ Finset.Ico (i : ℕ) N, (g (k + 1) - g k)) ^ 2 ≤
        (∑ k ∈ Finset.Ico (i : ℕ) N, (1 : ℝ) / ((k : ℝ) + 1)) *
          (∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 1) * (g (k + 1) - g k) ^ 2) := by
    have hrew : ∑ k ∈ Finset.Ico (i : ℕ) N, (g (k + 1) - g k) =
        ∑ k ∈ Finset.Ico (i : ℕ) N,
          (1 / Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt ((k : ℝ) + 1) * (g (k + 1) - g k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne]
    rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (i : ℕ) N)
      (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1))
      (fun k ↦ Real.sqrt ((k : ℝ) + 1) * (g (k + 1) - g k))).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hstiff_ge :
      ∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 1) * (g (k + 1) - g k) ^ 2 ≤
        scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) v := by
    rw [scaledL2Inner_gridDiagMatrix_mul_radialLinearMatrix_eq]
    have hsub : Finset.Ico (i : ℕ) N ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have h1 : ∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 1) * (g (k + 1) - g k) ^ 2 ≤
        ∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 3 / 2) * (g (k + 1) - g k) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : ∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 3 / 2) * (g (k + 1) - g k) ^ 2 ≤
        ∑ k ∈ Finset.range N, ((k : ℝ) + 3 / 2) * (g (k + 1) - g k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (by positivity) (sq_nonneg _)
    linarith [sq_nonneg (extZeroGridVec v 0)]
  have hharm :
      ∑ k ∈ Finset.Ico (i : ℕ) N, (1 : ℝ) / ((k : ℝ) + 1) ≤
        1 - Real.log (gridPoint N i) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot i.isLt]
    have hfirst : (1 : ℝ) / ((i : ℕ) + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]) (by positivity)
    have hstep : ∀ k : ℕ, (i : ℕ) + 1 ≤ k →
        (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos)
        (show (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) by
          rw [show (k : ℝ) / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) + 1 by
            field_simp [hk1_pos.ne']; ring]
          exact Real.add_one_le_exp _)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
      linarith
    have htail :
        ∑ k ∈ Finset.Ico ((i : ℕ) + 1) N, (1 : ℝ) / ((k : ℝ) + 1) ≤
          -Real.log (gridPoint N i) := by
      have hle_sum :
          ∑ k ∈ Finset.Ico ((i : ℕ) + 1) N, (1 : ℝ) / ((k : ℝ) + 1) ≤
            ∑ k ∈ Finset.Ico ((i : ℕ) + 1) N,
              (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using hstep k (Finset.mem_Ico.mp hk).1
      rw [Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log (m : ℝ)) (Nat.succ_le_of_lt i.isLt)] at hle_sum
      have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · exact (Nat.not_lt_zero i i.isLt).elim
        · exact Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
      have hgp_log : -Real.log (gridPoint N i) =
          Real.log ((N : ℝ) + 1) - Real.log (((i : ℕ) + 1 : ℝ)) := by
        rw [gridPoint_def, meshStep_def, mul_one_div,
          Real.log_div (by positivity) (by positivity)]
        ring
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hle_sum
      linarith
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (i : ℕ) N, (1 : ℝ) / ((k : ℝ) + 1) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hsq_nn : 0 ≤ ∑ k ∈ Finset.Ico (i : ℕ) N, ((k : ℝ) + 1) * (g (k + 1) - g k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have h1mlog_nn : 0 ≤ 1 - Real.log (gridPoint N i) := hsum_nn.trans hharm
  rw [hvi, neg_sq]
  exact hcs.trans (mul_le_mul hharm hstiff_ge hsq_nn h1mlog_nn)

/-- Discrete radial Hardy–Poincaré coercivity: for every `β ∈ (0, 2]` and `v : Fin N → ℝ`,
`h * ∑ i, x_i ^ β * (v i) ^ 2 ≤ (2 / β) * h ⟨D C v, v⟩`. -/
theorem meshStep_mul_sum_gridPoint_rpow_mul_sq_le_radialStiffness {N : ℕ} {β : ℝ}
    (hβ : β ∈ Set.Ioc 0 2) (v : Fin N → ℝ) :
    meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (v i) ^ 2 ≤
      (2 / β) * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) v := by
  set S : ℝ := scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ v) v
  have hS_nn : 0 ≤ S := by
    dsimp [S]
    rw [scaledL2Inner_gridDiagMatrix_mul_radialLinearMatrix_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  have hβ_pos : 0 < β := hβ.1
  have h2divβ_ge_one : 1 ≤ 2 / β := (one_le_div hβ_pos).mpr hβ.2
  have hterm : ∀ i : Fin N, (gridPoint N i) ^ β * (v i) ^ 2 ≤ (2 / β) * S := by
    intro i
    set x_i : ℝ := gridPoint N i
    have hxi_pos : 0 < x_i := gridPoint_pos N i
    have hxi_le : x_i ≤ 1 := gridPoint_le_one N i
    have hy_pos : 0 < x_i ^ (-(β / 2)) := Real.rpow_pos_of_pos hxi_pos _
    have hlog_y : Real.log (x_i ^ (-(β / 2))) ≤ x_i ^ (-(β / 2)) - 1 :=
      Real.log_le_sub_one_of_pos hy_pos
    rw [Real.log_rpow hxi_pos] at hlog_y
    have h1mlog : 1 - Real.log x_i ≤ (2 / β) * x_i ^ (-(β / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_y (div_nonneg zero_le_two hβ_pos.le)
      have hlhs : (2 / β) * (-(β / 2) * Real.log x_i) = -Real.log x_i := by
        field_simp [hβ_pos.ne']
      rw [hlhs, mul_sub, mul_one] at hmul
      linarith
    have hprod_le : x_i ^ β * (1 - Real.log x_i) ≤ 2 / β := by
      have h1 : x_i ^ β * (1 - Real.log x_i) ≤ x_i ^ β * ((2 / β) * x_i ^ (-(β / 2))) :=
        mul_le_mul_of_nonneg_left h1mlog (Real.rpow_nonneg hxi_pos.le β)
      have h2 : x_i ^ β * ((2 / β) * x_i ^ (-(β / 2))) = (2 / β) * x_i ^ (β / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hxi_pos, show β + -(β / 2) = β / 2 by ring]
      have h3 : x_i ^ (β / 2) ≤ 1 :=
        Real.rpow_le_one hxi_pos.le hxi_le (half_pos hβ_pos).le
      exact (h1.trans_eq h2).trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
        (mul_one _))
    calc
      x_i ^ β * (v i) ^ 2 ≤ x_i ^ β * ((1 - Real.log x_i) * S) :=
        mul_le_mul_of_nonneg_left (sq_apply_le_one_sub_log_mul_radialStiffness v i)
          (Real.rpow_nonneg hxi_pos.le β)
      _ = (x_i ^ β * (1 - Real.log x_i)) * S := by ring
      _ ≤ (2 / β) * S := mul_le_mul_of_nonneg_right hprod_le hS_nn
  have hms_nn : 0 ≤ meshStep N := (meshStep_pos N).le
  calc
    meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (v i) ^ 2
      ≤ meshStep N * ∑ _i : Fin N, (2 / β) * S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hms_nn
    _ = (meshStep N * (N : ℝ)) * ((2 / β) * S) := by simp [mul_assoc]
    _ ≤ (((N : ℝ) + 1) * meshStep N) * ((2 / β) * S) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (by positivity) hS_nn)
    _ = (2 / β) * S := by rw [nat_add_one_mul_meshStep, one_mul]

end Papers.arxiv_2503_03525
