module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_11670.ContinuousTheorem1Ansatz
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Classification of Rank-1 Linear Darboux Matrices for Noncommutative NLS (Theorem 1)

Formalization of the Theorem 1 matrix intertwining equivalences, complete four-case rank-1
classification (`eq:T-10`, `eq:T-01`, `eq:T-10-deg`, `eq:T-01-deg`), and concrete noncommutative
`Quaternion ℝ` witnesses in Section 3 of
`Noncommutative_NLS.tex` (`arXiv:2507.11670v1`), using standard
Lean axioms.

## Main declarations

- **Theorem 1 Intertwining Equivalences**:
  `darbouxMatM_intertwine_nlsLaxU_iff` (`eq:T-10`),
  `darbouxMatK_intertwine_nlsLaxU_iff` (`eq:T-01`),
  `darbouxMatMDege_intertwine_nlsLaxU_iff` (`eq:T-10-deg`),
  `darbouxMatKDege_intertwine_nlsLaxU_iff` (`eq:T-01-deg`).
- **Four-Case Classification Theorem (Theorem 1)**:
  `theorem1_rankOne_darboux_classification`.
- **Non-Vacuity Witnesses over `Quaternion ℝ`**:
  `exists_noncomm_quaternion_theorem1_hypotheses`,
  `exists_noncomm_quaternion_isContDarbouxBT10`,
  `exists_noncomm_quaternion_isContDarbouxBT01`,
  `exists_noncomm_quaternion_isContDarbouxBT10Dege`,
  `exists_noncomm_quaternion_isContDarbouxBT01Dege`.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 4. Theorem 1 Matrix Intertwining Equivalences and Classification -/

section Theorem1Equivalences

variable {R : Type*}

private lemma darbouxM1Diag_mul_nlsLaxU1_sub [Ring R] (alpha delta : R) :
    darbouxM1Diag alpha delta * nlsLaxU1 - nlsLaxU1 * darbouxM1Diag alpha delta = 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_00, mat2_mul_apply_01,
       mat2_mul_apply_10, mat2_mul_apply_11, darbouxM1Diag_00, darbouxM1Diag_01,
       darbouxM1Diag_10, darbouxM1Diag_11, nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_10,
       nlsLaxU1_11]; noncomm_ring)

/-- Spatial Darboux intertwining equivalence for
$\mathrm{M}(\bm{f}, \bm{p}, \tilde{\bm{q}}; \lambda)$ (`eq:T-10`, `DT-10`, `BT-10`). -/
theorem darbouxMatM_intertwine_nlsLaxU_iff [Ring R] (dx : RingDerivation R)
    (f p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatM f p qtilde lam) +
        darbouxMatM f p qtilde lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatM f p qtilde lam ↔
      IsContDarbouxBT10 dx f p q ptilde qtilde := by
  have hM :
      darbouxMatM f p qtilde lam =
        contLinearDarbouxM (darbouxM1Diag (1 : R) 0) (darbouxM0 f (1 * p) (qtilde * 1) 1) lam := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [add_comm]
  rw [hM, contLinearDarbouxM_defect_expand dx _ _ p q ptilde qtilde hlam hdx_lam]
  have h2 := darbouxM1Diag_mul_nlsLaxU1_sub (1 : R) 0
  have h1 :
      mapMatrix dx (darbouxM1Diag (1 : R) 0) +
          darbouxM1Diag (1 : R) 0 * nlsLaxU0 p q +
          darbouxM0 f (1 * p) (qtilde * 1) 1 * nlsLaxU1 -
          nlsLaxU1 * darbouxM0 f (1 * p) (qtilde * 1) 1 -
          nlsLaxU0 ptilde qtilde * darbouxM1Diag (1 : R) 0 = 0 :=
    (darboux_lambda_one_iff dx 1 0 f (1 * p) (qtilde * 1) 1 p q ptilde qtilde).mpr
      ⟨dx.map_one, map_zero dx, by noncomm_ring, by noncomm_ring⟩
  rw [h2, h1, smul_zero, smul_zero, zero_add, zero_add]
  rw [darboux_lambda_zero_branch1_iff dx 1 f 1 p q ptilde qtilde dx.map_one, isContDarbouxBT10_iff]
  simp only [dx.map_one, true_and, mul_one, one_mul]

/-- Spatial Darboux intertwining equivalence for
$\mathrm{K}(\bm{g}, \tilde{\bm{p}}, \bm{q}; \lambda)$ (`eq:T-01`, `DT-01`, `BT-01`). -/
theorem darbouxMatK_intertwine_nlsLaxU_iff [Ring R] (dx : RingDerivation R)
    (g p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatK g ptilde q lam) +
        darbouxMatK g ptilde q lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatK g ptilde q lam ↔
      IsContDarbouxBT01 dx g p q ptilde qtilde := by
  have hM :
      darbouxMatK g ptilde q lam =
        contLinearDarbouxM (darbouxM1Diag (0 : R) (-1))
          (darbouxM0 1 (-(ptilde * (-1))) (-((-1) * q)) g) lam := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [add_comm]
  rw [hM, contLinearDarbouxM_defect_expand dx _ _ p q ptilde qtilde hlam hdx_lam]
  have h2 := darbouxM1Diag_mul_nlsLaxU1_sub (0 : R) (-1)
  have h1 :
      mapMatrix dx (darbouxM1Diag (0 : R) (-1)) +
          darbouxM1Diag (0 : R) (-1) * nlsLaxU0 p q +
          darbouxM0 1 (-(ptilde * (-1))) (-((-1) * q)) g * nlsLaxU1 -
          nlsLaxU1 * darbouxM0 1 (-(ptilde * (-1))) (-((-1) * q)) g -
          nlsLaxU0 ptilde qtilde * darbouxM1Diag (0 : R) (-1) = 0 :=
    (darboux_lambda_one_iff dx 0 (-1) 1 (-(ptilde * (-1))) (-((-1) * q)) g p q ptilde qtilde).mpr
      ⟨map_zero dx, by rw [map_neg, dx.map_one, neg_zero], by noncomm_ring, by noncomm_ring⟩
  rw [h2, h1, smul_zero, smul_zero, zero_add, zero_add]
  have hdm1 : dx (-1 : R) = 0 := by rw [map_neg, dx.map_one, neg_zero]
  rw [darboux_lambda_zero_branch2_iff dx (-1) 1 g p q ptilde qtilde hdm1, isContDarbouxBT01_iff]
  simp only [dx.map_one, true_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro h
    · calc
        dx g = 2 * (-1) * q * p - 2 * qtilde * ptilde * (-1) := h
        _ = 2 * qtilde * ptilde - 2 * q * p := by noncomm_ring
    · calc
        dx g = 2 * qtilde * ptilde - 2 * q * p := h
        _ = 2 * (-1) * q * p - 2 * qtilde * ptilde * (-1) := by noncomm_ring
  · constructor <;> intro h
    · calc
        dx ptilde = -(dx ptilde * (-1)) := by noncomm_ring
        _ = -(2 * 1 * p - 2 * ptilde * g) := by rw [h]
        _ = 2 * ptilde * g - 2 * p := by noncomm_ring
    · calc
        dx ptilde * (-1) = -(2 * ptilde * g - 2 * p) := by rw [h]; noncomm_ring
        _ = 2 * 1 * p - 2 * ptilde * g := by noncomm_ring
  · constructor <;> intro h
    · calc
        dx q = -((-1) * dx q) := by noncomm_ring
        _ = -(2 * g * q - 2 * qtilde * 1) := by rw [h]
        _ = 2 * qtilde - 2 * g * q := by noncomm_ring
    · calc
        (-1) * dx q = -(2 * qtilde - 2 * g * q) := by rw [h]; noncomm_ring
        _ = 2 * g * q - 2 * qtilde * 1 := by noncomm_ring

/-- Spatial Darboux intertwining equivalence for the first degenerate Darboux matrix
$\mathrm{M}(\bm{f}, \bm{p}; \lambda)$ (`eq:T-10-deg`, `DT-10-deg`, `BT-10-deg`). -/
theorem darbouxMatMDege_intertwine_nlsLaxU_iff [DivisionRing R] (dx : RingDerivation R)
    (f p q ptilde qtilde lam : R)
    (hp : p ≠ 0) (h2 : (2 : R) ≠ 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatMDege f p lam) +
        darbouxMatMDege f p lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatMDege f p lam ↔
      IsContDarbouxBT10Dege dx f p q ptilde qtilde := by
  have hcl : lam * p = p * lam := mem_center_comm hlam p
  have hcl_pinv : lam * p⁻¹ = p⁻¹ * lam := mem_center_comm hlam p⁻¹
  have hcl_f : lam * (lam + f) = (lam + f) * lam := mem_center_comm hlam (lam + f)
  rw [isContDarbouxBT10Dege_iff]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.add_apply, mapMatrix_apply,
      mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_11,
      darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_10, darbouxMatMDege_11,
      nlsLaxU_00, nlsLaxU_01, nlsLaxU_10, nlsLaxU_11,
      map_add, map_zero, hdx_lam, zero_add, zero_mul, mul_zero, add_zero] at h00 h01 h11
    have hqt : qtilde = p⁻¹ := by
      have h11' : 2 * (p⁻¹ * p) = 2 * (qtilde * p) := by
        calc
          2 * (p⁻¹ * p) = p⁻¹ * (2 * p) := by noncomm_ring
          _ = 2 * qtilde * p := h11
          _ = 2 * (qtilde * p) := by noncomm_ring
      exact mul_right_cancel₀ hp (mul_left_cancel₀ h2 h11').symm
    have hdx_p : dx p = -(2 * f * p) := by
      have h01' : dx p + 2 * f * p = 0 := by
        calc
          dx p + 2 * f * p = dx p + ((lam + f) * (2 * p) + p * -lam) - lam * p := by
            rw [mul_neg, ← hcl]; noncomm_ring
          _ = 0 := by rw [h01, sub_self]
      exact eq_neg_of_add_eq_zero_left h01'
    refine ⟨?_, hqt, ?_⟩
    · have h00' : dx f + 2 * p * q = 2 * ptilde * p⁻¹ := by
        calc
          dx f + 2 * p * q = dx f + ((lam + f) * lam + p * (2 * q)) - lam * (lam + f) := by
            rw [hcl_f]; noncomm_ring
          _ = 2 * ptilde * p⁻¹ := by rw [h00, add_sub_cancel_left]
      calc
        2 * ptilde = (2 * ptilde) * (p⁻¹ * p) := by rw [inv_mul_cancel₀ hp, mul_one]
        _ = (2 * ptilde * p⁻¹) * p := by noncomm_ring
        _ = (2 * p * q + dx f) * p := by rw [← h00', add_comm]
    · rw [hdx_p]
      calc
        f = ((2⁻¹ * 2) * f) * (p * p⁻¹) := by
          rw [inv_mul_cancel₀ h2, mul_inv_cancel₀ hp, one_mul, mul_one]
        _ = -(2⁻¹ * (-(2 * f * p) * p⁻¹)) := by noncomm_ring
  · rintro ⟨hpt, rfl, hf⟩
    have hdx_p : dx p = -(2 * f * p) := by
      calc
        dx p = ((2 * 2⁻¹) * dx p) * (p⁻¹ * p) := by
          rw [mul_inv_cancel₀ h2, inv_mul_cancel₀ hp, one_mul, mul_one]
        _ = -(2 * (-(2⁻¹ * (dx p * p⁻¹))) * p) := by noncomm_ring
        _ = -(2 * f * p) := by rw [← hf]
    have hdx_pinv : dx p⁻¹ = 2 * p⁻¹ * f := by
      rw [derivation_map_inv dx hp, hdx_p]
      calc
        -p⁻¹ * -(2 * f * p) * p⁻¹ = (2 * p⁻¹ * f) * (p * p⁻¹) := by noncomm_ring
        _ = 2 * p⁻¹ * f := by rw [mul_inv_cancel₀ hp, mul_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_00,
        darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_10,
        nlsLaxU_00, nlsLaxU_01, nlsLaxU_10, map_add, hdx_lam, zero_add]
      have hpt' : 2 * ptilde * p⁻¹ = 2 * p * q + dx f := by
        calc
          2 * ptilde * p⁻¹ = (2 * ptilde) * p⁻¹ := by noncomm_ring
          _ = ((2 * p * q + dx f) * p) * p⁻¹ := by rw [hpt]
          _ = (2 * p * q + dx f) * (p * p⁻¹) := by rw [mul_assoc]
          _ = 2 * p * q + dx f := by rw [mul_inv_cancel₀ hp, mul_one]
      rw [hpt', hcl_f]; noncomm_ring
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_01,
        darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_11,
        nlsLaxU_00, nlsLaxU_01, nlsLaxU_11, hdx_p, mul_zero, add_zero]
      calc
        -(2 * f * p) + ((lam + f) * (2 * p) + p * -lam)
          = lam * p + (lam * p - p * lam) := by noncomm_ring
        _ = lam * p := by rw [hcl, sub_self, add_zero]
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_10,
        darbouxMatMDege_00, darbouxMatMDege_10, darbouxMatMDege_11,
        nlsLaxU_00, nlsLaxU_10, nlsLaxU_11, hdx_pinv, zero_mul, add_zero]
      calc
        2 * p⁻¹ * f + p⁻¹ * lam
          = 2 * p⁻¹ * (lam + f) + -lam * p⁻¹ + (lam * p⁻¹ - p⁻¹ * lam) := by noncomm_ring
        _ = 2 * p⁻¹ * (lam + f) + -lam * p⁻¹ := by rw [hcl_pinv, sub_self, add_zero]
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_11,
        darbouxMatMDege_01, darbouxMatMDege_10, darbouxMatMDege_11,
        nlsLaxU_01, nlsLaxU_10, nlsLaxU_11, map_zero, mul_zero, add_zero]
      noncomm_ring

/-- Spatial Darboux intertwining equivalence for the second degenerate Darboux matrix
$\mathrm{K}(\bm{g}, \bm{q}; \lambda)$ (`eq:T-01-deg`, `DT-01-deg`, `BT-01-deg`). -/
theorem darbouxMatKDege_intertwine_nlsLaxU_iff [DivisionRing R] (dx : RingDerivation R)
    (g p q ptilde qtilde lam : R)
    (hq : q ≠ 0) (h2 : (2 : R) ≠ 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatKDege g q lam) +
        darbouxMatKDege g q lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatKDege g q lam ↔
      IsContDarbouxBT01Dege dx g p q ptilde qtilde := by
  have hcl : lam * q = q * lam := mem_center_comm hlam q
  have hcl_qinv : lam * q⁻¹ = q⁻¹ * lam := mem_center_comm hlam q⁻¹
  have hcl_g : lam * (-lam + g) = (-lam + g) * lam := mem_center_comm hlam (-lam + g)
  rw [isContDarbouxBT01Dege_iff]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.add_apply, mapMatrix_apply,
      mat2_mul_apply_00, mat2_mul_apply_10, mat2_mul_apply_11,
      darbouxMatKDege_00, darbouxMatKDege_01, darbouxMatKDege_10, darbouxMatKDege_11,
      nlsLaxU_00, nlsLaxU_01, nlsLaxU_10, nlsLaxU_11,
      map_add, map_neg, map_zero, hdx_lam, neg_zero, zero_add, zero_mul, mul_zero]
      at h00 h10 h11
    have hpt : ptilde = q⁻¹ := by
      have h00' : 2 * (q⁻¹ * q) = 2 * (ptilde * q) := by
        calc
          2 * (q⁻¹ * q) = q⁻¹ * (2 * q) := by noncomm_ring
          _ = 2 * ptilde * q := h00
          _ = 2 * (ptilde * q) := by noncomm_ring
      exact mul_right_cancel₀ hq (mul_left_cancel₀ h2 h00').symm
    have hdx_q : dx q = -(2 * g * q) := by
      have h10' : dx q + 2 * g * q = 0 := by
        calc
          dx q + 2 * g * q = dx q + (q * lam + (-lam + g) * (2 * q)) - -lam * q := by
            rw [← hcl]; noncomm_ring
          _ = 0 := by rw [h10, sub_self]
      exact eq_neg_of_add_eq_zero_left h10'
    refine ⟨hpt, ?_, ?_⟩
    · have h11' : dx g + 2 * q * p = 2 * qtilde * q⁻¹ := by
        calc
          dx g + 2 * q * p = dx g + (q * (2 * p) + (-lam + g) * -lam) - -lam * (-lam + g) := by
            rw [mul_neg, neg_mul, hcl_g]; noncomm_ring
          _ = 2 * qtilde * q⁻¹ := by rw [h11, add_sub_cancel_right]
      calc
        2 * qtilde = (2 * qtilde) * (q⁻¹ * q) := by rw [inv_mul_cancel₀ hq, mul_one]
        _ = (2 * qtilde * q⁻¹) * q := by noncomm_ring
        _ = (2 * q * p + dx g) * q := by rw [← h11', add_comm]
    · rw [hdx_q]
      calc
        g = ((2⁻¹ * 2) * g) * (q * q⁻¹) := by
          rw [inv_mul_cancel₀ h2, mul_inv_cancel₀ hq, one_mul, mul_one]
        _ = -(2⁻¹ * (-(2 * g * q) * q⁻¹)) := by noncomm_ring
  · rintro ⟨rfl, hqt, hg⟩
    have hdx_q : dx q = -(2 * g * q) := by
      calc
        dx q = ((2 * 2⁻¹) * dx q) * (q⁻¹ * q) := by
          rw [mul_inv_cancel₀ h2, inv_mul_cancel₀ hq, one_mul, mul_one]
        _ = -(2 * (-(2⁻¹ * (dx q * q⁻¹))) * q) := by noncomm_ring
        _ = -(2 * g * q) := by rw [← hg]
    have hdx_qinv : dx q⁻¹ = 2 * q⁻¹ * g := by
      rw [derivation_map_inv dx hq, hdx_q]
      calc
        -q⁻¹ * -(2 * g * q) * q⁻¹ = (2 * q⁻¹ * g) * (q * q⁻¹) := by noncomm_ring
        _ = 2 * q⁻¹ * g := by rw [mul_inv_cancel₀ hq, mul_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_00,
        darbouxMatKDege_00, darbouxMatKDege_01, darbouxMatKDege_10,
        nlsLaxU_00, nlsLaxU_01, nlsLaxU_10, map_zero, zero_mul, zero_add]
      noncomm_ring
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_01,
        darbouxMatKDege_00, darbouxMatKDege_01, darbouxMatKDege_11,
        nlsLaxU_00, nlsLaxU_01, nlsLaxU_11, hdx_qinv, zero_mul, zero_add]
      calc
        2 * q⁻¹ * g + q⁻¹ * -lam
          = lam * q⁻¹ + 2 * q⁻¹ * (-lam + g) + (q⁻¹ * lam - lam * q⁻¹) := by noncomm_ring
        _ = lam * q⁻¹ + 2 * q⁻¹ * (-lam + g) := by rw [← hcl_qinv, sub_self, add_zero]
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_10,
        darbouxMatKDege_00, darbouxMatKDege_10, darbouxMatKDege_11,
        nlsLaxU_00, nlsLaxU_10, nlsLaxU_11, hdx_q, mul_zero, zero_add]
      calc
        -(2 * g * q) + (q * lam + (-lam + g) * (2 * q))
          = -lam * q + (q * lam - lam * q) := by noncomm_ring
        _ = -lam * q := by rw [← hcl, sub_self, add_zero]
    · simp only [Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_11,
        darbouxMatKDege_01, darbouxMatKDege_10, darbouxMatKDege_11,
        nlsLaxU_01, nlsLaxU_10, nlsLaxU_11, map_add, map_neg, hdx_lam, neg_zero, zero_add]
      have hqt' : 2 * qtilde * q⁻¹ = 2 * q * p + dx g := by
        calc
          2 * qtilde * q⁻¹ = (2 * qtilde) * q⁻¹ := by noncomm_ring
          _ = ((2 * q * p + dx g) * q) * q⁻¹ := by rw [hqt]
          _ = (2 * q * p + dx g) * (q * q⁻¹) := by rw [mul_assoc]
          _ = 2 * q * p + dx g := by rw [mul_inv_cancel₀ hq, mul_one]
      rw [hqt', mul_neg, neg_mul, hcl_g]; noncomm_ring

end Theorem1Equivalences

/-! ### 5. Four-Case Classification Theorem (Theorem 1) -/

section Theorem1Classification

variable {R : Type*}

private lemma branch1_deg_nonzero_of_isUnit [DivisionRing R] {alpha f p qtilde lam0 : R}
    (hunit : IsUnit (contLinearDarbouxM (darbouxM1Diag alpha 0)
      (darbouxM0 f (alpha * p) (qtilde * alpha) 0) lam0)) :
    p ≠ 0 ∧ qtilde ≠ 0 := by
  rcases hunit with ⟨u, hu⟩
  have hu01 : (↑u : Matrix (Fin 2) (Fin 2) R) 0 1 = alpha * p := by rw [hu]; simp
  have hu10 : (↑u : Matrix (Fin 2) (Fin 2) R) 1 0 = qtilde * alpha := by rw [hu]; simp
  have hu11 : (↑u : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by rw [hu]; simp
  refine ⟨fun hp0 ↦ ?_, fun hqt0 ↦ ?_⟩
  · have h1 := congrFun (congrFun u.inv_mul 1) 1
    rw [mat2_mul_apply_11, hu01, hu11, hp0] at h1
    simp only [mul_zero, add_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  · have h1 := congrFun (congrFun u.mul_inv 1) 1
    rw [mat2_mul_apply_11, hu10, hu11, hqt0] at h1
    simp only [zero_mul, add_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1

private lemma branch2_deg_nonzero_of_isUnit [DivisionRing R] {delta g ptilde q lam0 : R}
    (hunit : IsUnit (contLinearDarbouxM (darbouxM1Diag 0 delta)
      (darbouxM0 0 (-(ptilde * delta)) (-(delta * q)) g) lam0)) :
    q ≠ 0 ∧ ptilde ≠ 0 := by
  rcases hunit with ⟨u, hu⟩
  have hu00 : (↑u : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by rw [hu]; simp
  have hu01 : (↑u : Matrix (Fin 2) (Fin 2) R) 0 1 = -(ptilde * delta) := by rw [hu]; simp
  have hu10 : (↑u : Matrix (Fin 2) (Fin 2) R) 1 0 = -(delta * q) := by rw [hu]; simp
  refine ⟨fun hq0 ↦ ?_, fun hpt0 ↦ ?_⟩
  · have h1 := congrFun (congrFun u.inv_mul 0) 0
    rw [mat2_mul_apply_00, hu00, hu10, hq0] at h1
    simp only [mul_zero, neg_zero, add_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  · have h1 := congrFun (congrFun u.mul_inv 0) 0
    rw [mat2_mul_apply_00, hu00, hu01, hpt0] at h1
    simp only [zero_mul, neg_zero, add_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1

/-- **Theorem 1 (Section 3)**: Classification of invertible rank-1 linear Darboux matrices
$\mathrm{M}(\lambda) = \lambda \mathrm{M}^{(1)} + \mathrm{M}^{(0)}$ associated with the spatial Lax
operator $\mathrm{U}(\bm{p}, \bm{q}; \lambda)$ of the noncommutative NLS equation over a
division ring $R$ with $(2 : R) \ne 0$. Every such matrix has diagonal leading term
$\mathrm{M}^{(1)}_{0, 1} = \mathrm{M}^{(1)}_{1, 0} = 0$ and factors via an invertible constant
diagonal prefactor into one of the four canonical Darboux families (`eq:T-10`, `eq:T-01`,
`eq:T-10-deg`, `eq:T-01-deg`). -/
theorem theorem1_rankOne_darboux_classification [DivisionRing R] (dx : RingDerivation R)
    (M1 M0 : Matrix (Fin 2) (Fin 2) R) (p q ptilde qtilde : R)
    (h2 : (2 : R) ≠ 0)
    (hrank : Module.finrank R (Submodule.span R (Set.range M1)) = 1)
    (hunit : ∃ lam0 ∈ Subring.center R, IsUnit (contLinearDarbouxM M1 M0 lam0))
    (hinter : ∀ lam ∈ Subring.center R, dx lam = 0 →
      mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
          contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
        nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) :
    M1 0 1 = 0 ∧ M1 1 0 = 0 ∧
      ((∃ c1 c2 f' : R,
          c1 ≠ 0 ∧ c2 ≠ 0 ∧ dx c1 = 0 ∧ dx c2 = 0 ∧
          (∀ lam ∈ Subring.center R, contLinearDarbouxM M1 M0 lam =
            darbouxM1Diag c1 c2 * darbouxMatM f' p (c2⁻¹ * qtilde * c1) lam) ∧
          IsContDarbouxBT10 dx f' p q (c1⁻¹ * ptilde * c2) (c2⁻¹ * qtilde * c1)) ∨
       (∃ c1 c2 g' : R,
          c1 ≠ 0 ∧ c2 ≠ 0 ∧ dx c1 = 0 ∧ dx c2 = 0 ∧
          (∀ lam ∈ Subring.center R, contLinearDarbouxM M1 M0 lam =
            darbouxM1Diag c1 c2 * darbouxMatK g' (c1⁻¹ * ptilde * c2) q lam) ∧
          IsContDarbouxBT01 dx g' p q (c1⁻¹ * ptilde * c2) (c2⁻¹ * qtilde * c1)) ∨
       (∃ c1 c2 f' : R,
          c1 ≠ 0 ∧ c2 ≠ 0 ∧ dx c1 = 0 ∧ dx c2 = 0 ∧ p ≠ 0 ∧
          (∀ lam ∈ Subring.center R, contLinearDarbouxM M1 M0 lam =
            darbouxM1Diag c1 c2 * darbouxMatMDege f' p lam) ∧
          IsContDarbouxBT10Dege dx f' p q (c1⁻¹ * ptilde * c2) (c2⁻¹ * qtilde * c1)) ∨
       (∃ c1 c2 g' : R,
          c1 ≠ 0 ∧ c2 ≠ 0 ∧ dx c1 = 0 ∧ dx c2 = 0 ∧ q ≠ 0 ∧
          (∀ lam ∈ Subring.center R, contLinearDarbouxM M1 M0 lam =
            darbouxM1Diag c1 c2 * darbouxMatKDege g' q lam) ∧
          IsContDarbouxBT01Dege dx g' p q (c1⁻¹ * ptilde * c2) (c2⁻¹ * qtilde * c1))) := by
  obtain ⟨h01, h10, hdx_a, hdx_d, hr, hs, hl0⟩ :=
    (contLinearDarbouxM_intertwine_nlsLaxU_iff dx M1 M0 p q ptilde qtilde h2).mp hinter
  have hM1 : M1 = darbouxM1Diag (M1 0 0) (M1 1 1) := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h01, h10]
  have hbranch : (M1 0 0 ≠ 0 ∧ M1 1 1 = 0) ∨ (M1 0 0 = 0 ∧ M1 1 1 ≠ 0) := by
    rw [hM1] at hrank
    exact (finrank_span_darbouxM1Diag_eq_one_iff (M1 0 0) (M1 1 1)).mp hrank
  refine ⟨h01, h10, ?_⟩
  rcases hbranch with ⟨halpha, hdelta⟩ | ⟨halpha, hdelta⟩
  · have hM1' : M1 = darbouxM1Diag (M1 0 0) 0 :=
      hM1.trans (congrArg (darbouxM1Diag (M1 0 0)) hdelta)
    have hM0' : M0 = darbouxM0 (M0 0 0) (M1 0 0 * p) (qtilde * M1 0 0) (M0 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hr, hs, hdelta]
    rw [hM0'] at hl0
    obtain ⟨hdx_g, hf_eq, hp_eq, hqt_eq⟩ :=
      (darboux_lambda_zero_branch1_iff dx (M1 0 0) (M0 0 0) (M0 1 1) p q ptilde qtilde hdx_a).mp hl0
    by_cases hg : M0 1 1 = 0
    · right; right; left
      have hp_eq' : M1 0 0 * dx p = -(2 * M0 0 0 * p) := by rw [hp_eq, hg]; noncomm_ring
      have hqt_eq' : dx qtilde * M1 0 0 = 2 * qtilde * M0 0 0 := by rw [hqt_eq, hg]; noncomm_ring
      rcases hunit with ⟨lam0, _, hu0⟩
      rw [hM1', hM0', hg] at hu0
      obtain ⟨hp0, hqt0⟩ := branch1_deg_nonzero_of_isUnit hu0
      obtain ⟨heps, hdx_eps, hbt⟩ :=
        contDarboux_branch1_deg_normalize h2 halpha hp0 hqt0 hdx_a hf_eq hp_eq' hqt_eq'
      have hbt' : IsContDarbouxBT10Dege dx ((M1 0 0)⁻¹ * M0 0 0) p q
          ((M1 0 0)⁻¹ * ptilde * (qtilde * M1 0 0 * p))
          ((qtilde * M1 0 0 * p)⁻¹ * qtilde * M1 0 0) := by
        simpa only [mul_assoc] using hbt
      refine ⟨M1 0 0, qtilde * M1 0 0 * p, (M1 0 0)⁻¹ * M0 0 0,
        halpha, heps, hdx_a, hdx_eps, hp0, fun lam hlam ↦ ?_, hbt'⟩
      exact (congrFun (congrArg₂ contLinearDarbouxM hM1' (hM0'.trans (congrArg _ hg))) lam).trans
        (contLinearDarbouxM_branch1_deg_eq hp0 halpha hlam)
    · left
      refine ⟨M1 0 0, M0 1 1, (M1 0 0)⁻¹ * M0 0 0,
        halpha, hg, hdx_a, hdx_g, fun lam hlam ↦ ?_,
        contDarboux_branch1_nondeg_left_normalize halpha hg hdx_a hdx_g hf_eq hp_eq hqt_eq⟩
      exact (congrFun (congrArg₂ contLinearDarbouxM hM1' hM0') lam).trans
        (contLinearDarbouxM_branch1_nondeg_eq halpha hg hlam)
  · have hM1' : M1 = darbouxM1Diag 0 (M1 1 1) :=
      hM1.trans (congrFun (congrArg darbouxM1Diag halpha) (M1 1 1))
    have hM0' : M0 = darbouxM0 (M0 0 0) (-(ptilde * M1 1 1)) (-(M1 1 1 * q)) (M0 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hr, hs, halpha]
    rw [hM0'] at hl0
    obtain ⟨hdx_f, hg_eq, hpt_eq, hq_eq⟩ :=
      (darboux_lambda_zero_branch2_iff dx (M1 1 1) (M0 0 0) (M0 1 1) p q ptilde qtilde hdx_d).mp hl0
    by_cases hf : M0 0 0 = 0
    · right; right; right
      have hpt_eq' : dx ptilde * M1 1 1 = -(2 * ptilde * M0 1 1) := by rw [hpt_eq, hf]; noncomm_ring
      have hq_eq' : M1 1 1 * dx q = 2 * M0 1 1 * q := by rw [hq_eq, hf]; noncomm_ring
      rcases hunit with ⟨lam0, _, hu0⟩
      rw [hM1', hM0', hf] at hu0
      obtain ⟨hq0, hpt0⟩ := branch2_deg_nonzero_of_isUnit hu0
      obtain ⟨heps, hdx_eps, hbt⟩ :=
        contDarboux_branch2_deg_normalize h2 hdelta hq0 hpt0 hdx_d hg_eq hpt_eq' hq_eq'
      have hbt' : IsContDarbouxBT01Dege dx (-((M1 1 1)⁻¹ * M0 1 1)) p q
          ((-(ptilde * M1 1 1 * q))⁻¹ * ptilde * (-M1 1 1))
          ((-M1 1 1)⁻¹ * qtilde * -(ptilde * M1 1 1 * q)) := by
        simpa only [mul_neg, inv_neg, neg_mul, neg_neg] using hbt
      refine ⟨-(ptilde * M1 1 1 * q), -M1 1 1, -((M1 1 1)⁻¹ * M0 1 1),
        heps, neg_ne_zero.mpr hdelta, hdx_eps, by rw [map_neg, hdx_d, neg_zero], hq0,
        fun lam hlam ↦ ?_, hbt'⟩
      have hM0'' : M0 = darbouxM0 0 (-(ptilde * M1 1 1)) (-(M1 1 1 * q)) (M0 1 1) :=
        hM0'.trans (by rw [hf])
      exact (congrFun (congrArg₂ contLinearDarbouxM hM1' hM0'') lam).trans
        (contLinearDarbouxM_branch2_deg_eq hq0 hdelta hlam)
    · right; left
      have hbt' : IsContDarbouxBT01 dx (-((M1 1 1)⁻¹ * M0 1 1)) p q
          ((M0 0 0)⁻¹ * ptilde * (-M1 1 1)) ((-M1 1 1)⁻¹ * qtilde * M0 0 0) := by
        simpa only [mul_neg, inv_neg, neg_mul, neg_neg] using
          contDarboux_branch2_nondeg_normalize hdelta hf hdx_d hdx_f hg_eq hpt_eq hq_eq
      refine ⟨M0 0 0, -M1 1 1, -((M1 1 1)⁻¹ * M0 1 1),
        hf, neg_ne_zero.mpr hdelta, hdx_f, by rw [map_neg, hdx_d, neg_zero],
        fun lam hlam ↦ ?_, hbt'⟩
      have hfac := (congrFun (congrArg₂ contLinearDarbouxM hM1' hM0') lam).trans
        (contLinearDarbouxM_branch2_nondeg_eq hdelta hf hlam)
      simpa only [mul_neg] using hfac

end Theorem1Classification

/-! ### 6. Non-Vacuity Witnesses over the Quaternion Division Ring -/

section QuaternionWitnesses

open scoped Quaternion QuaternionAlgebra

private lemma quat_two_inv_thm1 : (2 : Quaternion ℝ)⁻¹ = ⟨2⁻¹, 0, 0, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp

/-- Joint non-vacuity witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ satisfying all
hypotheses of `theorem1_rankOne_darboux_classification` simultaneously with nonzero derivation
$\partial_x$ and noncommuting potentials $\bm{p}\bm{q} \ne \bm{q}\bm{p}$. -/
theorem exists_noncomm_quaternion_theorem1_hypotheses :
    ∃ (dx : RingDerivation (Quaternion ℝ))
      (M1 M0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ))
      (p q ptilde qtilde : Quaternion ℝ),
      (2 : Quaternion ℝ) ≠ 0 ∧ dx ≠ 0 ∧ p * q ≠ q * p ∧
        Module.finrank (Quaternion ℝ) (Submodule.span (Quaternion ℝ) (Set.range M1)) = 1 ∧
        (∃ lam0 ∈ Subring.center (Quaternion ℝ), IsUnit (contLinearDarbouxM M1 M0 lam0)) ∧
        (∀ lam ∈ Subring.center (Quaternion ℝ), dx lam = 0 →
          mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
              contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
            nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, -1, 1, 0⟩
  let ptilde : Quaternion ℝ := ⟨0, 0, -1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 1, 1, 0⟩
  let M1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := darbouxM1Diag 1 0
  let M0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := darbouxM0 0 p qtilde 1
  have hbt : IsContDarbouxBT10 dx 0 p q ptilde qtilde := by
    rw [isContDarbouxBT10_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [dx, a, p, q, ptilde, qtilde, two_mul, Ring.lie_def]
    · ext <;> simp [dx, a, p, ptilde, two_mul, Ring.lie_def] ; norm_num
    · ext <;> simp [dx, a, q, qtilde, two_mul, Ring.lie_def] ; norm_num
  have hM : ∀ lam : Quaternion ℝ, contLinearDarbouxM M1 M0 lam = darbouxMatM 0 p qtilde lam := by
    intro lam
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M1, M0]
  refine ⟨dx, M1, M0, p, q, ptilde, qtilde,
    (fun h ↦ by have h1 := congrArg QuaternionAlgebra.re h; simp at h1), ?_, ?_, ?_, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx p)
    simp [dx, a, p, Ring.lie_def] at h1; norm_num at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1; norm_num at h1
  · exact (finrank_span_darbouxM1Diag_eq_one_iff (1 : Quaternion ℝ) 0).mpr
      (Or.inl ⟨one_ne_zero, rfl⟩)
  · refine ⟨1, Subring.one_mem _, ?_⟩
    rw [hM 1]
    apply isUnit_darbouxMatM
    intro hdet
    have h1 := congrArg QuaternionAlgebra.re hdet
    simp [p, qtilde] at h1
  · intro lam hlam hdx_lam
    rw [hM lam]
    exact (darbouxMatM_intertwine_nlsLaxU_iff dx 0 p q ptilde qtilde lam hlam hdx_lam).mpr hbt

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ for the first
non-degenerate Darboux system `IsContDarbouxBT10` (`BT-10`) with nonzero derivation $\partial_x$
and $\bm{p}\bm{q} \ne \bm{q}\bm{p}$. -/
theorem exists_noncomm_quaternion_isContDarbouxBT10 :
    ∃ (dx : RingDerivation (Quaternion ℝ)) (f p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ p * q ≠ q * p ∧ IsContDarbouxBT10 dx f p q ptilde qtilde := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let f : Quaternion ℝ := ⟨0, 0, 0, 0⟩
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, -1, 1, 0⟩
  let ptilde : Quaternion ℝ := ⟨0, 0, -1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 1, 1, 0⟩
  refine ⟨dx, f, p, q, ptilde, qtilde, ?_, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx p)
    simp [dx, a, p, Ring.lie_def] at h1; norm_num at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1; norm_num at h1
  · rw [isContDarbouxBT10_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [dx, a, f, p, q, ptilde, qtilde, two_mul, Ring.lie_def]
    · ext <;> simp [dx, a, f, p, ptilde, two_mul, Ring.lie_def] ; norm_num
    · ext <;> simp [dx, a, f, q, qtilde, two_mul, Ring.lie_def] ; norm_num

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ for the second
non-degenerate Darboux system `IsContDarbouxBT01` (`BT-01`) with nonzero derivation $\partial_x$
and $\bm{p}\bm{q} \ne \bm{q}\bm{p}$. -/
theorem exists_noncomm_quaternion_isContDarbouxBT01 :
    ∃ (dx : RingDerivation (Quaternion ℝ)) (g p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ p * q ≠ q * p ∧ IsContDarbouxBT01 dx g p q ptilde qtilde := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let g : Quaternion ℝ := ⟨0, 0, 0, 0⟩
  let p : Quaternion ℝ := ⟨0, -1, 1, 0⟩
  let q : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let ptilde : Quaternion ℝ := ⟨0, 1, 1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 0, -1, 0⟩
  refine ⟨dx, g, p, q, ptilde, qtilde, ?_, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx q)
    simp [dx, a, q, Ring.lie_def] at h1; norm_num at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1; norm_num at h1
  · rw [isContDarbouxBT01_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [dx, a, g, p, q, ptilde, qtilde, two_mul, Ring.lie_def]
    · ext <;> simp [dx, a, g, p, ptilde, two_mul, Ring.lie_def] ; norm_num
    · ext <;> simp [dx, a, g, q, qtilde, two_mul, Ring.lie_def] ; norm_num

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ for the first
degenerate Darboux system `IsContDarbouxBT10Dege` (`BT-10-deg`) with nonzero derivation
$\partial_x$, $\bm{p} \ne 0$, and $\bm{p}\bm{q} \ne \bm{q}\bm{p}$. -/
theorem exists_noncomm_quaternion_isContDarbouxBT10Dege :
    ∃ (dx : RingDerivation (Quaternion ℝ)) (f p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ p ≠ 0 ∧ p * q ≠ q * p ∧ IsContDarbouxBT10Dege dx f p q ptilde qtilde := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let f : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let ptilde : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, -1, 0, 0⟩
  have hpinv : p⁻¹ = ⟨0, -1, 0, 0⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [p]
  refine ⟨dx, f, p, q, ptilde, qtilde, ?_, ?_, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx p)
    simp [dx, a, p, Ring.lie_def] at h1; norm_num at h1
  · intro hp
    have h1 := congrArg QuaternionAlgebra.imI hp; simp [p] at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1; norm_num at h1
  · rw [isContDarbouxBT10Dege_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [dx, a, f, p, q, ptilde, two_mul, Ring.lie_def]
    · ext <;> simp [qtilde, hpinv]
    · rw [quat_two_inv_thm1]
      ext <;> simp [dx, a, f, p, hpinv, Ring.lie_def] ; norm_num

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ for the second
degenerate Darboux system `IsContDarbouxBT01Dege` (`BT-01-deg`) with nonzero derivation
$\partial_x$, $\bm{q} \ne 0$, and $\bm{p}\bm{q} \ne \bm{q}\bm{p}$. -/
theorem exists_noncomm_quaternion_isContDarbouxBT01Dege :
    ∃ (dx : RingDerivation (Quaternion ℝ)) (g p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ q ≠ 0 ∧ p * q ≠ q * p ∧ IsContDarbouxBT01Dege dx g p q ptilde qtilde := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let g : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let p : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let q : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let ptilde : Quaternion ℝ := ⟨0, -1, 0, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hqinv : q⁻¹ = ⟨0, -1, 0, 0⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [q]
  refine ⟨dx, g, p, q, ptilde, qtilde, ?_, ?_, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx q)
    simp [dx, a, q, Ring.lie_def] at h1; norm_num at h1
  · intro hq
    have h1 := congrArg QuaternionAlgebra.imI hq; simp [q] at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1; norm_num at h1
  · rw [isContDarbouxBT01Dege_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [ptilde, hqinv]
    · ext <;> simp [dx, a, g, p, q, qtilde, two_mul, Ring.lie_def]
    · rw [quat_two_inv_thm1]
      ext <;> simp [dx, a, g, q, hqinv, Ring.lie_def] ; norm_num

end QuaternionWitnesses

end Papers.arxiv_2507_11670
