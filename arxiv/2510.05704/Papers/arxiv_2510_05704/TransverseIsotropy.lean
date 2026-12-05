module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05704.Kinematics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transversely Isotropic Linear Elasticity, Compliance, and Square Roots

Formalizes the transversely isotropic elasticity tensor $\mathbb{E}$, compliance $\mathbb{K} =
\mathbb{E}^{-1}$, and SPD square roots $\mathbb{E}^{1/2}, \mathbb{K}^{1/2}$ from Sections 3–4
of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) on `Sym2Mat` (standard Lean axioms):
- `structTensor`, `elasticityOp`, `elasticityCLM`: structural tensor $\mathbf{M}$ and $\mathbb{E}$.
- `orthogUnitVec`, `tiBasis1..3`, `sym2Mat_eq_tiBasis_sum`: orthonormal basis $\{S_1, S_2, S_3\}$.
- `IsElasticitySPD`, `elasticityDet`, `elasticityEigPlus`, `elasticityEigMinus`,
  `elasticityLamMin`, `elasticityLamMax`, `isElasticitySPD_iff_posDef`: SPD condition & spectrum.
- `not_posDef_elasticity_of_le_neg_threshold`, `elasticity_not_posDef_witness`: counterexamples.
- `complianceOp`, `elasticitySqrt`, `complianceSqrt`, `eq_elasticitySqrt_of_sq_eq`: inverse, roots.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open Matrix
open scoped InnerProductSpace

/-! ### Structural Tensor $\mathbf{M} = \mathbf{m} \otimes \mathbf{m}$ -/

/-- The rank-one structural tensor $\mathbf{M} = \mathbf{m} \otimes \mathbf{m} \in
\mathrm{Sym}(\mathbb{R}^{2\times 2})$ associated with a fiber vector $\mathbf{m}$. -/
def structTensor (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat :=
  toSym2Mat (Matrix.of fun i j : Fin 2 ↦ m i * m j)
    (Matrix.IsSymm.ext fun _ _ ↦ by simp [mul_comm])

theorem coe_structTensor (m : EuclideanSpace ℝ (Fin 2)) :
    (structTensor m : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun i j ↦ m i * m j := by
  rw [structTensor, coe_toSym2Mat]
@[simp] theorem coe_structTensor_apply (m : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (structTensor m : Matrix (Fin 2) (Fin 2) ℝ) i j = m i * m j := by
  rw [coe_structTensor, Matrix.of_apply]
@[simp] theorem structTensor_neg (m : EuclideanSpace ℝ (Fin 2)) :
    structTensor (-m) = structTensor m := by ext i j; simp

/-- Frobenius inner product on `Sym2Mat` written as an entrywise double sum. -/
theorem sym_inner_eq_sum (A B : Sym2Mat) :
    ⟪A, B⟫_ℝ = ∑ i : Fin 2, ∑ j : Fin 2,
      (A : Matrix (Fin 2) (Fin 2) ℝ) i j * (B : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  simp only [sym_inner_eq_trace_transpose_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]; rw [Finset.sum_comm]

private theorem euclidean_norm_sq_fin2 (m : EuclideanSpace ℝ (Fin 2)) :
    ‖m‖ ^ 2 = m 0 ^ 2 + m 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

theorem symTrace_structTensor (m : EuclideanSpace ℝ (Fin 2)) :
    symTrace (structTensor m) = ‖m‖ ^ 2 := by
  simp only [symTrace_apply, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    coe_structTensor_apply]; rw [euclidean_norm_sq_fin2]; ring

theorem inner_structTensor (A : Sym2Mat) (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪A, structTensor m⟫_ℝ =
      ∑ i : Fin 2, ∑ j : Fin 2, (A : Matrix (Fin 2) (Fin 2) ℝ) i j * m i * m j := by
  simp only [sym_inner_eq_sum, coe_structTensor_apply, mul_assoc]

@[simp] theorem norm_structTensor_sq (m : EuclideanSpace ℝ (Fin 2)) :
    ‖structTensor m‖ ^ 2 = ‖m‖ ^ 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_structTensor]
  simp only [Fin.sum_univ_two, coe_structTensor_apply]
  rw [show ‖m‖ ^ 4 = (‖m‖ ^ 2) ^ 2 by ring, euclidean_norm_sq_fin2]; ring

/-! ### Transversely Isotropic Elasticity Tensor -/

/-- Transversely isotropic fourth-order elasticity tensor
$\mathbb{E}[\boldsymbol{\epsilon}] = 2\mu\boldsymbol{\epsilon} +
\lambda\,\mathrm{tr}(\boldsymbol{\epsilon})\mathbf{I} +
\gamma(\boldsymbol{\epsilon} : \mathbf{M})\mathbf{M}$. -/
def elasticityOp (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →ₗ[ℝ] Sym2Mat where
  toFun ε :=
    (2 * μ) • ε + (lam * symTrace ε) • symEye + (γ * ⟪ε, structTensor m⟫_ℝ) • structTensor m
  map_add' _ _ := by simp only [map_add, inner_add_left, mul_add, smul_add, add_smul]; abel
  map_smul' _ _ := by
    simp only [map_smul, real_inner_smul_left, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    module

@[simp] theorem elasticityOp_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    elasticityOp μ lam γ m ε = (2 * μ) • ε + (lam * symTrace ε) • symEye +
      (γ * ⟪ε, structTensor m⟫_ℝ) • structTensor m := by rfl

theorem elasticityOp_symm (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (A B : Sym2Mat) :
    ⟪elasticityOp μ lam γ m A, B⟫_ℝ = ⟪A, elasticityOp μ lam γ m B⟫_ℝ := by
  simp only [elasticityOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, sym_inner_symEye_left, sym_inner_symEye_right]
  rw [real_inner_comm (structTensor m) B]; ring

theorem coe_elasticityOp (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    (elasticityOp μ lam γ m ε : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 * μ) • (ε : Matrix (Fin 2) (Fin 2) ℝ) + (lam * symTrace ε) • 1 +
        (γ * ⟪ε, structTensor m⟫_ℝ) • (structTensor m : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [elasticityOp_apply, Submodule.coe_add, coe_symEye]

/-- Continuous linear map packaging `elasticityOp`. -/
def elasticityCLM (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →L[ℝ] Sym2Mat :=
  (elasticityOp μ lam γ m).toContinuousLinearMap
@[simp] theorem elasticityCLM_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    elasticityCLM μ lam γ m ε = elasticityOp μ lam γ m ε := by rfl

/-! ### Adapted Orthonormal Eigenbasis `{S₁, S₂, S₃}` -/

/-- Orthogonal $90^\circ$ rotation `!₂[-m 1, m 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def orthogUnitVec (m : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-m 1, m 0]
theorem orthogUnitVec_def (m : EuclideanSpace ℝ (Fin 2)) :
    orthogUnitVec m = !₂[-m 1, m 0] := by rfl
@[simp] theorem orthogUnitVec_apply_zero (m : EuclideanSpace ℝ (Fin 2)) :
    orthogUnitVec m 0 = -m 1 := by rfl
@[simp] theorem orthogUnitVec_apply_one (m : EuclideanSpace ℝ (Fin 2)) :
    orthogUnitVec m 1 = m 0 := by rfl

@[simp] theorem norm_orthogUnitVec (m : EuclideanSpace ℝ (Fin 2)) : ‖orthogUnitVec m‖ = ‖m‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg m),
    euclidean_norm_sq_fin2, euclidean_norm_sq_fin2]; simp; ring_nf

@[simp] theorem inner_self_orthogUnitVec (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪m, orthogUnitVec m⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    orthogUnitVec_apply_zero, orthogUnitVec_apply_one]; ring

/-- First adapted basis tensor $S_1 = \mathbf{m}\otimes\mathbf{m}$. -/
def tiBasis1 (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat := structTensor m
theorem tiBasis1_def (m : EuclideanSpace ℝ (Fin 2)) : tiBasis1 m = structTensor m := by rfl

/-- Second adapted basis tensor $S_2 = \mathbf{m}^\perp\otimes\mathbf{m}^\perp$. -/
def tiBasis2 (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat := structTensor (orthogUnitVec m)
theorem tiBasis2_def (m : EuclideanSpace ℝ (Fin 2)) :
    tiBasis2 m = structTensor (orthogUnitVec m) := by rfl

/-- Third adapted basis tensor $S_3 = \frac{1}{\sqrt{2}}(\mathbf{m}\otimes\mathbf{m}^\perp +
\mathbf{m}^\perp\otimes\mathbf{m})$. -/
def tiBasis3 (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat :=
  toSym2Mat (Matrix.of fun i j : Fin 2 ↦
      (1 / √2) * (m i * orthogUnitVec m j + orthogUnitVec m i * m j))
    (Matrix.IsSymm.ext fun _ _ ↦ by simp; ring)
theorem coe_tiBasis3 (m : EuclideanSpace ℝ (Fin 2)) : (tiBasis3 m : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ (1 / √2) * (m i * orthogUnitVec m j + orthogUnitVec m i * m j) := by
  rw [tiBasis3, coe_toSym2Mat]
@[simp] theorem coe_tiBasis3_apply (m : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (tiBasis3 m : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (1 / √2) * (m i * orthogUnitVec m j + orthogUnitVec m i * m j) := by
  rw [coe_tiBasis3, Matrix.of_apply]

private theorem norm_sq_eq_one_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    m 0 ^ 2 + m 1 ^ 2 = 1 := by rw [← euclidean_norm_sq_fin2, hm, one_pow]

theorem tiBasis1_add_tiBasis2 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    tiBasis1 m + tiBasis2 m = symEye := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tiBasis1_def, tiBasis2_def, Submodule.coe_add, coe_symEye] <;>
    linarith [norm_sq_eq_one_of_norm_eq_one hm]

theorem symTrace_tiBasis1 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    symTrace (tiBasis1 m) = 1 := by rw [tiBasis1_def, symTrace_structTensor, hm, one_pow]
theorem symTrace_tiBasis2 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    symTrace (tiBasis2 m) = 1 := by
  rw [tiBasis2_def, symTrace_structTensor, norm_orthogUnitVec, hm, one_pow]
theorem symTrace_tiBasis3 (m : EuclideanSpace ℝ (Fin 2)) : symTrace (tiBasis3 m) = 0 := by
  simp only [symTrace_apply, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    coe_tiBasis3_apply, orthogUnitVec_apply_zero, orthogUnitVec_apply_one]; ring

theorem inner_tiBasis1_tiBasis1 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ⟪tiBasis1 m, tiBasis1 m⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, tiBasis1_def, norm_structTensor_sq, hm, one_pow]
theorem inner_tiBasis2_tiBasis2 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ⟪tiBasis2 m, tiBasis2 m⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, tiBasis2_def, norm_structTensor_sq, norm_orthogUnitVec, hm,
    one_pow]
theorem inner_tiBasis3_tiBasis3 {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ⟪tiBasis3 m, tiBasis3 m⟫_ℝ = 1 := by
  simp only [sym_inner_eq_sum, Fin.sum_univ_two, coe_tiBasis3_apply, orthogUnitVec_apply_zero,
    orthogUnitVec_apply_one]
  calc _ = (1 / √2 ^ 2) * (2 * (m 0 ^ 2 + m 1 ^ 2) ^ 2) := by ring
    _ = 1 := by rw [Real.sq_sqrt zero_le_two, norm_sq_eq_one_of_norm_eq_one hm]; norm_num

theorem inner_tiBasis1_tiBasis2 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis1 m, tiBasis2 m⟫_ℝ = 0 := by
  simp only [sym_inner_eq_sum, tiBasis1_def, tiBasis2_def, Fin.sum_univ_two,
    coe_structTensor_apply, orthogUnitVec_apply_zero, orthogUnitVec_apply_one]; ring
theorem inner_tiBasis2_tiBasis1 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis2 m, tiBasis1 m⟫_ℝ = 0 := by rw [real_inner_comm, inner_tiBasis1_tiBasis2]
theorem inner_tiBasis1_tiBasis3 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis1 m, tiBasis3 m⟫_ℝ = 0 := by
  simp only [sym_inner_eq_sum, tiBasis1_def, Fin.sum_univ_two, coe_structTensor_apply,
    coe_tiBasis3_apply, orthogUnitVec_apply_zero, orthogUnitVec_apply_one]; ring
theorem inner_tiBasis3_tiBasis1 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis3 m, tiBasis1 m⟫_ℝ = 0 := by rw [real_inner_comm, inner_tiBasis1_tiBasis3]
theorem inner_tiBasis2_tiBasis3 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis2 m, tiBasis3 m⟫_ℝ = 0 := by
  simp only [sym_inner_eq_sum, tiBasis2_def, Fin.sum_univ_two, coe_structTensor_apply,
    coe_tiBasis3_apply, orthogUnitVec_apply_zero, orthogUnitVec_apply_one]; ring
theorem inner_tiBasis3_tiBasis2 (m : EuclideanSpace ℝ (Fin 2)) :
    ⟪tiBasis3 m, tiBasis2 m⟫_ℝ = 0 := by rw [real_inner_comm, inner_tiBasis2_tiBasis3]

private theorem inner_fin2_sym (A B : Sym2Mat) :
    ⟪A, B⟫_ℝ = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      2 * ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1) +
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  have hA := selfAdjoint.coe_apply_comm A 1 0; have hB := selfAdjoint.coe_apply_comm B 1 0
  rw [sym_inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hA, hB]; ring

theorem sym2Mat_eq_tiBasis_sum {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    ε = ⟪ε, tiBasis1 m⟫_ℝ • tiBasis1 m + ⟪ε, tiBasis2 m⟫_ℝ • tiBasis2 m +
      ⟪ε, tiBasis3 m⟫_ℝ • tiBasis3 m := by
  have hm4 : (m 0 ^ 2 + m 1 ^ 2) ^ 2 = 1 := by rw [norm_sq_eq_one_of_norm_eq_one hm, one_pow]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [inner_fin2_sym, tiBasis1_def, tiBasis2_def, coe_structTensor_apply,
      coe_tiBasis3_apply, orthogUnitVec_apply_zero, orthogUnitVec_apply_one] <;>
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two] <;> rw [Real.sq_sqrt zero_le_two]
  all_goals {
    try rw [selfAdjoint.coe_apply_comm ε 1 0]
    (conv_lhs => rw [← mul_one (_ * 2), ← hm4]); ring }

theorem inner_eq_tiBasis_sum {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (A B : Sym2Mat) :
    ⟪A, B⟫_ℝ = ⟪A, tiBasis1 m⟫_ℝ * ⟪B, tiBasis1 m⟫_ℝ +
      ⟪A, tiBasis2 m⟫_ℝ * ⟪B, tiBasis2 m⟫_ℝ + ⟪A, tiBasis3 m⟫_ℝ * ⟪B, tiBasis3 m⟫_ℝ := by
  conv_lhs => rw [sym2Mat_eq_tiBasis_sum hm A, sym2Mat_eq_tiBasis_sum hm B]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_tiBasis1_tiBasis1 hm, inner_tiBasis2_tiBasis2 hm, inner_tiBasis3_tiBasis3 hm,
    inner_tiBasis1_tiBasis2, inner_tiBasis2_tiBasis1, inner_tiBasis1_tiBasis3,
    inner_tiBasis3_tiBasis1, inner_tiBasis2_tiBasis3, inner_tiBasis3_tiBasis2]; ring

theorem norm_sq_eq_tiBasis_sum {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    ‖ε‖ ^ 2 = ⟪ε, tiBasis1 m⟫_ℝ ^ 2 + ⟪ε, tiBasis2 m⟫_ℝ ^ 2 + ⟪ε, tiBasis3 m⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tiBasis_sum hm ε ε]; ring

theorem elasticityOp_tiBasis1 (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    elasticityOp μ lam γ m (tiBasis1 m) = (2 * μ + lam + γ) • tiBasis1 m + lam • tiBasis2 m := by
  rw [elasticityOp_apply, symTrace_tiBasis1 hm, ← tiBasis1_def, inner_tiBasis1_tiBasis1 hm,
    ← tiBasis1_add_tiBasis2 hm]; module
theorem elasticityOp_tiBasis2 (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    elasticityOp μ lam γ m (tiBasis2 m) = lam • tiBasis1 m + (2 * μ + lam) • tiBasis2 m := by
  rw [elasticityOp_apply, symTrace_tiBasis2 hm, ← tiBasis1_def, inner_tiBasis2_tiBasis1,
    ← tiBasis1_add_tiBasis2 hm]; module
theorem elasticityOp_tiBasis3 (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    elasticityOp μ lam γ m (tiBasis3 m) = (2 * μ) • tiBasis3 m := by
  rw [elasticityOp_apply, symTrace_tiBasis3, ← tiBasis1_def, inner_tiBasis3_tiBasis1]; simp

theorem inner_elasticityOp_eq_tiBasis_sum (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)}
    (hm : ‖m‖ = 1) (ε : Sym2Mat) : ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ =
      (2 * μ + lam + γ) * ⟪ε, tiBasis1 m⟫_ℝ ^ 2 + 2 * lam * ⟪ε, tiBasis1 m⟫_ℝ * ⟪ε, tiBasis2 m⟫_ℝ +
      (2 * μ + lam) * ⟪ε, tiBasis2 m⟫_ℝ ^ 2 + (2 * μ) * ⟪ε, tiBasis3 m⟫_ℝ ^ 2 := by
  conv_lhs => rw [sym2Mat_eq_tiBasis_sum hm ε]
  simp only [map_add, map_smul, elasticityOp_tiBasis1 μ lam γ hm,
    elasticityOp_tiBasis2 μ lam γ hm, elasticityOp_tiBasis3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_tiBasis1_tiBasis1 hm,
    inner_tiBasis2_tiBasis2 hm, inner_tiBasis3_tiBasis3 hm, inner_tiBasis1_tiBasis2,
    inner_tiBasis2_tiBasis1, inner_tiBasis1_tiBasis3, inner_tiBasis3_tiBasis1,
    inner_tiBasis2_tiBasis3, inner_tiBasis3_tiBasis2]; ring

/-! ### Sharp SPD Condition, Spectrum, and Counterexamples -/

/-- Exact necessary and sufficient condition for positive definiteness of `elasticityOp`. -/
def IsElasticitySPD (μ lam γ : ℝ) : Prop :=
  0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam)
theorem isElasticitySPD_def (μ lam γ : ℝ) : IsElasticitySPD μ lam γ =
    (0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam)) := by rfl
@[simp] theorem isElasticitySPD_iff {μ lam γ : ℝ} : IsElasticitySPD μ lam γ ↔
    0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam) := by rfl

/-- Determinant of `elasticityOp` restricted to the `span {S₁, S₂}` block. -/
def elasticityDet (μ lam γ : ℝ) : ℝ := 4 * μ * (μ + lam) + γ * (2 * μ + lam)
theorem elasticityDet_def (μ lam γ : ℝ) :
    elasticityDet μ lam γ = 4 * μ * (μ + lam) + γ * (2 * μ + lam) := by rfl

/-- Largest eigenvalue of the `span {S₁, S₂}` block of `elasticityOp`. -/
def elasticityEigPlus (μ lam γ : ℝ) : ℝ := (2 * μ + lam + γ / 2) + √((γ / 2) ^ 2 + lam ^ 2)
theorem elasticityEigPlus_def (μ lam γ : ℝ) :
    elasticityEigPlus μ lam γ = (2 * μ + lam + γ / 2) + √((γ / 2) ^ 2 + lam ^ 2) := by rfl

/-- Smallest eigenvalue of the `span {S₁, S₂}` block of `elasticityOp`. -/
def elasticityEigMinus (μ lam γ : ℝ) : ℝ := (2 * μ + lam + γ / 2) - √((γ / 2) ^ 2 + lam ^ 2)
theorem elasticityEigMinus_def (μ lam γ : ℝ) :
    elasticityEigMinus μ lam γ = (2 * μ + lam + γ / 2) - √((γ / 2) ^ 2 + lam ^ 2) := by rfl

/-- Minimum eigenvalue `min (2 * μ) τ₋` of `elasticityOp`. -/
def elasticityLamMin (μ lam γ : ℝ) : ℝ := min (2 * μ) (elasticityEigMinus μ lam γ)
theorem elasticityLamMin_def (μ lam γ : ℝ) :
    elasticityLamMin μ lam γ = min (2 * μ) (elasticityEigMinus μ lam γ) := by rfl

/-- Maximum eigenvalue `max (2 * μ) τ₊` of `elasticityOp`. -/
def elasticityLamMax (μ lam γ : ℝ) : ℝ := max (2 * μ) (elasticityEigPlus μ lam γ)
theorem elasticityLamMax_def (μ lam γ : ℝ) :
    elasticityLamMax μ lam γ = max (2 * μ) (elasticityEigPlus μ lam γ) := by rfl

theorem elasticityEigPlus_mul_elasticityEigMinus (μ lam γ : ℝ) :
    elasticityEigPlus μ lam γ * elasticityEigMinus μ lam γ = elasticityDet μ lam γ := by
  rw [elasticityEigPlus_def, elasticityEigMinus_def, elasticityDet_def]
  linear_combination -(Real.sq_sqrt (by positivity : 0 ≤ (γ / 2) ^ 2 + lam ^ 2))

theorem elasticityEigMinus_le_elasticityEigPlus (μ lam γ : ℝ) :
    elasticityEigMinus μ lam γ ≤ elasticityEigPlus μ lam γ := by
  rw [elasticityEigMinus_def, elasticityEigPlus_def]
  linarith [Real.sqrt_nonneg ((γ / 2) ^ 2 + lam ^ 2)]
theorem elasticityEigMinus_pos {μ lam γ : ℝ} (h : IsElasticitySPD μ lam γ) :
    0 < elasticityEigMinus μ lam γ := by
  rcases h with ⟨_, hd, hdet⟩
  have hsum_pos : 0 < 2 * μ + lam + γ / 2 := by
    linarith [(mul_pos_iff_of_pos_left hd).mp
      (by nlinarith [sq_nonneg lam] : 0 < (2 * μ + lam) * (2 * μ + lam + γ))]
  have hΔsq : √((γ / 2) ^ 2 + lam ^ 2) ^ 2 < (2 * μ + lam + γ / 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  rw [elasticityEigMinus_def]; linarith [lt_of_pow_lt_pow_left₀ 2 hsum_pos.le hΔsq]
theorem elasticityEigPlus_pos {μ lam γ : ℝ} (h : IsElasticitySPD μ lam γ) :
    0 < elasticityEigPlus μ lam γ :=
  lt_of_lt_of_le (elasticityEigMinus_pos h) (elasticityEigMinus_le_elasticityEigPlus μ lam γ)
theorem elasticityLamMin_pos {μ lam γ : ℝ} (h : IsElasticitySPD μ lam γ) :
    0 < elasticityLamMin μ lam γ := by
  rw [elasticityLamMin_def]; exact lt_min (by linarith [h.1]) (elasticityEigMinus_pos h)
theorem elasticityLamMin_le_elasticityLamMax (μ lam γ : ℝ) :
    elasticityLamMin μ lam γ ≤ elasticityLamMax μ lam γ := by
  rw [elasticityLamMin_def, elasticityLamMax_def]; exact (min_le_left _ _).trans (le_max_left _ _)
theorem elasticityLamMax_pos {μ lam γ : ℝ} (h : IsElasticitySPD μ lam γ) :
    0 < elasticityLamMax μ lam γ :=
  lt_of_lt_of_le (elasticityLamMin_pos h) (elasticityLamMin_le_elasticityLamMax μ lam γ)

private theorem quad_form_between_eigs (μ lam γ c₁ c₂ : ℝ) :
    elasticityEigMinus μ lam γ * (c₁ ^ 2 + c₂ ^ 2) ≤
      (2 * μ + lam + γ) * c₁ ^ 2 + 2 * lam * c₁ * c₂ + (2 * μ + lam) * c₂ ^ 2 ∧
    (2 * μ + lam + γ) * c₁ ^ 2 + 2 * lam * c₁ * c₂ + (2 * μ + lam) * c₂ ^ 2 ≤
      elasticityEigPlus μ lam γ * (c₁ ^ 2 + c₂ ^ 2) := by
  set Δ := √((γ / 2) ^ 2 + lam ^ 2)
  have hΔsq : Δ ^ 2 = (γ / 2) ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ((γ / 2) ^ 2 + lam ^ 2)) with hΔ0 | hΔpos
  · have h0 : γ = 0 ∧ lam = 0 := by
      constructor <;> nlinarith [sq_nonneg (γ / 2), sq_nonneg lam]
    rw [elasticityEigMinus_def, elasticityEigPlus_def, ← hΔ0, h0.1, h0.2]; constructor <;> linarith
  · have hlow : 2 * Δ * (((2 * μ + lam + γ) * c₁ ^ 2 + 2 * lam * c₁ * c₂ +
        (2 * μ + lam) * c₂ ^ 2) - elasticityEigMinus μ lam γ * (c₁ ^ 2 + c₂ ^ 2)) =
        ((Δ + γ / 2) * c₁ + lam * c₂) ^ 2 + (lam * c₁ + (Δ - γ / 2) * c₂) ^ 2 := by
      rw [elasticityEigMinus_def]; linear_combination (c₁ ^ 2 + c₂ ^ 2) * hΔsq
    have hhigh : 2 * Δ * (elasticityEigPlus μ lam γ * (c₁ ^ 2 + c₂ ^ 2) -
        ((2 * μ + lam + γ) * c₁ ^ 2 + 2 * lam * c₁ * c₂ + (2 * μ + lam) * c₂ ^ 2)) =
        ((Δ - γ / 2) * c₁ - lam * c₂) ^ 2 + (-lam * c₁ + (Δ + γ / 2) * c₂) ^ 2 := by
      rw [elasticityEigPlus_def]; linear_combination (c₁ ^ 2 + c₂ ^ 2) * hΔsq
    constructor <;> nlinarith [sq_nonneg ((Δ + γ / 2) * c₁ + lam * c₂),
      sq_nonneg (lam * c₁ + (Δ - γ / 2) * c₂), sq_nonneg ((Δ - γ / 2) * c₁ - lam * c₂),
      sq_nonneg (-lam * c₁ + (Δ + γ / 2) * c₂)]

theorem le_inner_elasticityOp (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (ε : Sym2Mat) : elasticityLamMin μ lam γ * ‖ε‖ ^ 2 ≤ ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ := by
  rw [norm_sq_eq_tiBasis_sum hm ε, inner_elasticityOp_eq_tiBasis_sum μ lam γ hm ε,
    elasticityLamMin_def]
  nlinarith [(quad_form_between_eigs μ lam γ ⟪ε, tiBasis1 m⟫_ℝ ⟪ε, tiBasis2 m⟫_ℝ).1,
    min_le_left (2 * μ) (elasticityEigMinus μ lam γ), sq_nonneg ⟪ε, tiBasis3 m⟫_ℝ,
    min_le_right (2 * μ) (elasticityEigMinus μ lam γ), sq_nonneg ⟪ε, tiBasis1 m⟫_ℝ,
    sq_nonneg ⟪ε, tiBasis2 m⟫_ℝ]
theorem inner_elasticityOp_le (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (ε : Sym2Mat) : ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ ≤ elasticityLamMax μ lam γ * ‖ε‖ ^ 2 := by
  rw [norm_sq_eq_tiBasis_sum hm ε, inner_elasticityOp_eq_tiBasis_sum μ lam γ hm ε,
    elasticityLamMax_def]
  nlinarith [(quad_form_between_eigs μ lam γ ⟪ε, tiBasis1 m⟫_ℝ ⟪ε, tiBasis2 m⟫_ℝ).2,
    le_max_left (2 * μ) (elasticityEigPlus μ lam γ), sq_nonneg ⟪ε, tiBasis3 m⟫_ℝ,
    le_max_right (2 * μ) (elasticityEigPlus μ lam γ), sq_nonneg ⟪ε, tiBasis1 m⟫_ℝ,
    sq_nonneg ⟪ε, tiBasis2 m⟫_ℝ]

theorem isElasticitySPD_iff_gt_neg_threshold {μ lam γ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    IsElasticitySPD μ lam γ ↔ -4 * μ * (μ + lam) / (2 * μ + lam) < γ := by
  have hd : 0 < 2 * μ + lam := by linarith
  rw [isElasticitySPD_iff]
  exact ⟨fun ⟨_, _, hdet⟩ ↦ (div_lt_iff₀ hd).mpr (by linarith),
    fun hγ ↦ ⟨hμ, hd, by have := (div_lt_iff₀ hd).mp hγ; linarith⟩⟩

private theorem schur_witness (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (hd : 0 < 2 * μ + lam) : ∃ ε : Sym2Mat, ε ≠ 0 ∧
      ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ = elasticityDet μ lam γ * (2 * μ + lam) := by
  let ε : Sym2Mat := (2 * μ + lam) • tiBasis1 m - lam • tiBasis2 m
  have hε_ne : ε ≠ 0 := fun h0 ↦ by
    have h1 : ⟪ε, tiBasis1 m⟫_ℝ = 2 * μ + lam := by
      simp only [ε, inner_sub_left, real_inner_smul_left, inner_tiBasis1_tiBasis1 hm,
        inner_tiBasis2_tiBasis1, mul_one, mul_zero, sub_zero]
    rw [h0, inner_zero_left] at h1; linarith
  refine ⟨ε, hε_ne, ?_⟩
  simp only [ε, map_sub, map_smul, elasticityOp_tiBasis1 μ lam γ hm,
    elasticityOp_tiBasis2 μ lam γ hm, inner_sub_left, inner_sub_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, inner_tiBasis1_tiBasis1 hm,
    inner_tiBasis2_tiBasis2 hm, inner_tiBasis1_tiBasis2, inner_tiBasis2_tiBasis1,
    elasticityDet_def]; ring

private theorem norm_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), euclidean_norm_sq_fin2]; norm_num

theorem isElasticitySPD_iff_posDef {μ lam γ : ℝ} :
    IsElasticitySPD μ lam γ ↔ ∀ (m : EuclideanSpace ℝ (Fin 2)), ‖m‖ = 1 →
      ∀ ε : Sym2Mat, ε ≠ 0 → 0 < ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ := by
  constructor
  · intro hSPD m hm ε hε
    exact lt_of_lt_of_le (mul_pos (elasticityLamMin_pos hSPD) (sq_pos_of_pos (norm_pos_iff.mpr hε)))
      (le_inner_elasticityOp μ lam γ hm ε)
  · intro hpd
    let m : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; have hm : ‖m‖ = 1 := norm_e0
    have hμ : 0 < μ := by
      have hp := hpd m hm (tiBasis3 m) fun h0 ↦ by simpa [h0] using inner_tiBasis3_tiBasis3 hm
      rw [elasticityOp_tiBasis3, real_inner_smul_left, inner_tiBasis3_tiBasis3 hm, mul_one] at hp
      linarith
    have hd : 0 < 2 * μ + lam := by
      have hp := hpd m hm (tiBasis2 m) fun h0 ↦ by simpa [h0] using inner_tiBasis2_tiBasis2 hm
      simp only [elasticityOp_tiBasis2 μ lam γ hm, inner_add_left, real_inner_smul_left,
        inner_tiBasis1_tiBasis2, inner_tiBasis2_tiBasis2 hm] at hp; linarith
    obtain ⟨ε, hε_ne, hval⟩ := schur_witness μ lam γ hm hd
    have hpos := hpd m hm ε hε_ne; rw [hval, elasticityDet_def] at hpos
    exact ⟨hμ, hd, (mul_pos_iff_of_pos_right hd).mp hpos⟩

theorem not_posDef_elasticity_of_le_neg_threshold {μ lam γ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hγ : γ ≤ -4 * μ * (μ + lam) / (2 * μ + lam)) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ∃ ε : Sym2Mat, ε ≠ 0 ∧ ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ ≤ 0 := by
  have hd : 0 < 2 * μ + lam := by linarith
  obtain ⟨ε, hε_ne, hval⟩ := schur_witness μ lam γ hm hd
  have hdet_le : elasticityDet μ lam γ ≤ 0 := by
    rw [le_div_iff₀ hd] at hγ; rw [elasticityDet_def]; linarith
  exact ⟨ε, hε_ne, hval ▸ mul_nonpos_of_nonpos_of_nonneg hdet_le hd.le⟩

theorem elasticity_not_posDef_witness :
    ∃ (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat),
      0 < μ ∧ 0 < lam ∧ ‖m‖ = 1 ∧ ε ≠ 0 ∧ ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ < 0 := by
  obtain ⟨ε, hε_ne, hval⟩ := schur_witness 1 1 (-3) norm_e0 (by norm_num)
  exact ⟨1, 1, -3, !₂[1, 0], ε, by norm_num, by norm_num, norm_e0, hε_ne,
    by rw [elasticityDet_def] at hval; linarith⟩

/-! ### Closed-Form Compliance $\mathbb{K}$ and Square Roots $\mathbb{E}^{1/2}, \mathbb{K}^{1/2}$ -/

private def tiLinOp (k₁₁ k₁₂ k₂₂ k₃₃ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    Sym2Mat →ₗ[ℝ] Sym2Mat where
  toFun ε := (k₁₁ * ⟪ε, tiBasis1 m⟫_ℝ + k₁₂ * ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis1 m +
    (k₁₂ * ⟪ε, tiBasis1 m⟫_ℝ + k₂₂ * ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis2 m +
    (k₃₃ * ⟪ε, tiBasis3 m⟫_ℝ) • tiBasis3 m
  map_add' _ _ := by simp only [inner_add_left, mul_add, add_smul]; abel
  map_smul' _ _ := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]; module

private theorem tiLinOp_apply (k₁₁ k₁₂ k₂₂ k₃₃ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    tiLinOp k₁₁ k₁₂ k₂₂ k₃₃ m ε =
      (k₁₁ * ⟪ε, tiBasis1 m⟫_ℝ + k₁₂ * ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis1 m +
      (k₁₂ * ⟪ε, tiBasis1 m⟫_ℝ + k₂₂ * ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis2 m +
      (k₃₃ * ⟪ε, tiBasis3 m⟫_ℝ) • tiBasis3 m := by rfl

private theorem tiLinOp_symm (k₁₁ k₁₂ k₂₂ k₃₃ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (A B : Sym2Mat) : ⟪tiLinOp k₁₁ k₁₂ k₂₂ k₃₃ m A, B⟫_ℝ = ⟪A, tiLinOp k₁₁ k₁₂ k₂₂ k₃₃ m B⟫_ℝ := by
  simp only [tiLinOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (tiBasis1 m) B, real_inner_comm (tiBasis2 m) B]
  rw [real_inner_comm (tiBasis3 m) B]; ring

private theorem tiLinOp_comp (a₁₁ a₁₂ a₂₂ a₃₃ b₁₁ b₁₂ b₂₂ b₃₃ c₁₁ c₁₂ c₂₂ c₃₃ : ℝ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat)
    (h11 : a₁₁ * b₁₁ + a₁₂ * b₁₂ = c₁₁) (h12 : a₁₁ * b₁₂ + a₁₂ * b₂₂ = c₁₂)
    (h21 : a₁₂ * b₁₁ + a₂₂ * b₁₂ = c₁₂) (h22 : a₁₂ * b₁₂ + a₂₂ * b₂₂ = c₂₂)
    (h33 : a₃₃ * b₃₃ = c₃₃) :
    tiLinOp a₁₁ a₁₂ a₂₂ a₃₃ m (tiLinOp b₁₁ b₁₂ b₂₂ b₃₃ m ε) = tiLinOp c₁₁ c₁₂ c₂₂ c₃₃ m ε := by
  simp only [tiLinOp_apply, inner_add_left, real_inner_smul_left, inner_tiBasis1_tiBasis1 hm,
    inner_tiBasis2_tiBasis2 hm, inner_tiBasis3_tiBasis3 hm, inner_tiBasis1_tiBasis2,
    inner_tiBasis2_tiBasis1, inner_tiBasis1_tiBasis3, inner_tiBasis3_tiBasis1,
    inner_tiBasis2_tiBasis3, inner_tiBasis3_tiBasis2, mul_one, mul_zero, add_zero, zero_add]
  rw [← h11, ← h22, ← h33]; nth_rw 1 [← h12]; rw [← h21]; module

private theorem elasticityOp_eq_tiLinOp (μ lam γ : ℝ) {m : EuclideanSpace ℝ (Fin 2)}
    (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    elasticityOp μ lam γ m ε = tiLinOp (2 * μ + lam + γ) lam (2 * μ + lam) (2 * μ) m ε := by
  conv_lhs => rw [sym2Mat_eq_tiBasis_sum hm ε]
  simp only [map_add, map_smul, elasticityOp_tiBasis1 μ lam γ hm,
    elasticityOp_tiBasis2 μ lam γ hm, elasticityOp_tiBasis3, tiLinOp_apply]; module

/-- Closed-form compliance operator $\mathbb{K} = \mathbb{E}^{-1}$ in `{S₁, S₂, S₃}`. -/
def complianceOp (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →ₗ[ℝ] Sym2Mat :=
  let D := elasticityDet μ lam γ
  tiLinOp ((2 * μ + lam) / D) (-lam / D) ((2 * μ + lam + γ) / D) (2 * μ)⁻¹ m
theorem complianceOp_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    complianceOp μ lam γ m σ =
      ((2 * μ + lam) / elasticityDet μ lam γ * ⟪σ, tiBasis1 m⟫_ℝ +
        (-lam / elasticityDet μ lam γ) * ⟪σ, tiBasis2 m⟫_ℝ) • tiBasis1 m +
      ((-lam / elasticityDet μ lam γ) * ⟪σ, tiBasis1 m⟫_ℝ +
        (2 * μ + lam + γ) / elasticityDet μ lam γ * ⟪σ, tiBasis2 m⟫_ℝ) • tiBasis2 m +
      ((2 * μ)⁻¹ * ⟪σ, tiBasis3 m⟫_ℝ) • tiBasis3 m := by rfl

/-- Closed-form symmetric positive definite square root $\mathbb{E}^{1/2}$ via Cayley--Hamilton. -/
def elasticitySqrt (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →ₗ[ℝ] Sym2Mat :=
  let r := √(elasticityDet μ lam γ)
  let s := √(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)
  tiLinOp ((2 * μ + lam + γ + r) / s) (lam / s) ((2 * μ + lam + r) / s) (√(2 * μ)) m
theorem elasticitySqrt_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    elasticitySqrt μ lam γ m ε =
      ((2 * μ + lam + γ + √(elasticityDet μ lam γ)) /
          (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)) * ⟪ε, tiBasis1 m⟫_ℝ +
        lam / (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)) *
          ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis1 m +
      (lam / (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)) * ⟪ε, tiBasis1 m⟫_ℝ +
        (2 * μ + lam + √(elasticityDet μ lam γ)) / (√(elasticityEigPlus μ lam γ) +
          √(elasticityEigMinus μ lam γ)) * ⟪ε, tiBasis2 m⟫_ℝ) • tiBasis2 m +
      (√(2 * μ) * ⟪ε, tiBasis3 m⟫_ℝ) • tiBasis3 m := by rfl

/-- Closed-form symmetric positive definite inverse square root $\mathbb{K}^{1/2} =
\mathbb{E}^{-1/2}$ via Cayley--Hamilton. -/
def complianceSqrt (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →ₗ[ℝ] Sym2Mat :=
  let r := √(elasticityDet μ lam γ)
  let s := √(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)
  tiLinOp ((2 * μ + lam + r) / (r * s)) (-lam / (r * s))
    ((2 * μ + lam + γ + r) / (r * s)) (√(2 * μ))⁻¹ m
theorem complianceSqrt_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    complianceSqrt μ lam γ m σ =
      ((2 * μ + lam + √(elasticityDet μ lam γ)) / (√(elasticityDet μ lam γ) *
          (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ))) * ⟪σ, tiBasis1 m⟫_ℝ +
        (-lam / (√(elasticityDet μ lam γ) * (√(elasticityEigPlus μ lam γ) +
          √(elasticityEigMinus μ lam γ)))) * ⟪σ, tiBasis2 m⟫_ℝ) • tiBasis1 m +
      ((-lam / (√(elasticityDet μ lam γ) * (√(elasticityEigPlus μ lam γ) +
          √(elasticityEigMinus μ lam γ)))) * ⟪σ, tiBasis1 m⟫_ℝ +
        (2 * μ + lam + γ + √(elasticityDet μ lam γ)) / (√(elasticityDet μ lam γ) *
          (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ))) *
          ⟪σ, tiBasis2 m⟫_ℝ) • tiBasis2 m +
      ((√(2 * μ))⁻¹ * ⟪σ, tiBasis3 m⟫_ℝ) • tiBasis3 m := by rfl

/-- Continuous linear map packaging `complianceOp`. -/
def complianceCLM (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →L[ℝ] Sym2Mat :=
  (complianceOp μ lam γ m).toContinuousLinearMap
@[simp] theorem complianceCLM_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    complianceCLM μ lam γ m σ = complianceOp μ lam γ m σ := by rfl

/-- Continuous linear map packaging `elasticitySqrt`. -/
def elasticitySqrtCLM (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →L[ℝ] Sym2Mat :=
  (elasticitySqrt μ lam γ m).toContinuousLinearMap
@[simp] theorem elasticitySqrtCLM_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) : elasticitySqrtCLM μ lam γ m ε = elasticitySqrt μ lam γ m ε := by rfl

/-- Continuous linear map packaging `complianceSqrt`. -/
def complianceSqrtCLM (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Sym2Mat →L[ℝ] Sym2Mat :=
  (complianceSqrt μ lam γ m).toContinuousLinearMap
@[simp] theorem complianceSqrtCLM_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (σ : Sym2Mat) : complianceSqrtCLM μ lam γ m σ = complianceSqrt μ lam γ m σ := by rfl

theorem complianceOp_symm (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (A B : Sym2Mat) :
    ⟪complianceOp μ lam γ m A, B⟫_ℝ = ⟪A, complianceOp μ lam γ m B⟫_ℝ := tiLinOp_symm _ _ _ _ m A B
theorem elasticitySqrt_symm (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (A B : Sym2Mat) :
    ⟪elasticitySqrt μ lam γ m A, B⟫_ℝ = ⟪A, elasticitySqrt μ lam γ m B⟫_ℝ :=
  tiLinOp_symm _ _ _ _ m A B
theorem complianceSqrt_symm (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (A B : Sym2Mat) :
    ⟪complianceSqrt μ lam γ m A, B⟫_ℝ = ⟪A, complianceSqrt μ lam γ m B⟫_ℝ :=
  tiLinOp_symm _ _ _ _ m A B

private theorem sqrt_sum_sq {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ) :
    (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)) ^ 2 =
      (4 * μ + 2 * lam + γ) + 2 * √(elasticityDet μ lam γ) := by
  have hτp := elasticityEigPlus_pos hSPD; have hτm := elasticityEigMinus_pos hSPD
  have hmul : √(elasticityEigPlus μ lam γ) * √(elasticityEigMinus μ lam γ) =
      √(elasticityDet μ lam γ) := by
    rw [← Real.sqrt_mul hτp.le, elasticityEigPlus_mul_elasticityEigMinus]
  rw [add_sq, Real.sq_sqrt hτp.le, Real.sq_sqrt hτm.le, mul_assoc 2, hmul, elasticityEigPlus_def,
    elasticityEigMinus_def]; ring

private theorem sqrt_det_sq {μ lam γ : ℝ} (hdet : 0 < elasticityDet μ lam γ) :
    √(elasticityDet μ lam γ) ^ 2 = (2 * μ + lam + γ) * (2 * μ + lam) - lam ^ 2 := by
  rw [Real.sq_sqrt hdet.le, elasticityDet_def]; ring

private theorem spd_aux {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ) :
    0 < 2 * μ ∧ 0 < elasticityDet μ lam γ ∧ 0 < √(elasticityDet μ lam γ) ∧
      0 < √(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ) ∧ 0 < √(2 * μ) :=
  ⟨by linarith [hSPD.1], hSPD.2.2, Real.sqrt_pos.mpr hSPD.2.2,
    add_pos (Real.sqrt_pos.mpr (elasticityEigPlus_pos hSPD))
      (Real.sqrt_pos.mpr (elasticityEigMinus_pos hSPD)),
    Real.sqrt_pos.mpr (by linarith [hSPD.1])⟩

private theorem tiLinOp_id {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    tiLinOp 1 0 1 1 m ε = ε := by
  rw [tiLinOp_apply]; simp only [one_mul, zero_mul, add_zero, zero_add]
  exact (sym2Mat_eq_tiBasis_sum hm ε).symm

private theorem frac_quad_add (a b c d p q : ℝ) :
    (a / p) * (b / q) + (c / p) * (d / q) = (a * b + c * d) / (p * q) := by ring

theorem elasticityOp_complianceOp {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    elasticityOp μ lam γ m (complianceOp μ lam γ m σ) = σ := by
  obtain ⟨h2μ, hdet, _, _, _⟩ := spd_aux hSPD
  rw [elasticityOp_eq_tiLinOp μ lam γ hm, complianceOp]
  refine (tiLinOp_comp _ _ _ _ _ _ _ _ 1 0 1 1 hm σ ?_ ?_ ?_ ?_
    (mul_inv_cancel₀ h2μ.ne')).trans (tiLinOp_id hm σ)
  all_goals field_simp [hdet.ne']; rw [elasticityDet_def]; ring
theorem complianceOp_elasticityOp {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    complianceOp μ lam γ m (elasticityOp μ lam γ m ε) = ε := by
  obtain ⟨h2μ, hdet, _, _, _⟩ := spd_aux hSPD
  rw [elasticityOp_eq_tiLinOp μ lam γ hm, complianceOp]
  refine (tiLinOp_comp _ _ _ _ _ _ _ _ 1 0 1 1 hm ε ?_ ?_ ?_ ?_
    (inv_mul_cancel₀ h2μ.ne')).trans (tiLinOp_id hm ε)
  all_goals field_simp [hdet.ne']; rw [elasticityDet_def]; ring
theorem elasticityOp_comp_complianceOp {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    (elasticityOp μ lam γ m).comp (complianceOp μ lam γ m) = LinearMap.id :=
  LinearMap.ext fun σ ↦ elasticityOp_complianceOp hSPD hm σ
theorem complianceOp_comp_elasticityOp {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    (complianceOp μ lam γ m).comp (elasticityOp μ lam γ m) = LinearMap.id :=
  LinearMap.ext fun ε ↦ complianceOp_elasticityOp hSPD hm ε

theorem elasticitySqrt_elasticitySqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    elasticitySqrt μ lam γ m (elasticitySqrt μ lam γ m ε) = elasticityOp μ lam γ m ε := by
  obtain ⟨h2μ, hdet, _, hs, _⟩ := spd_aux hSPD
  rw [elasticityOp_eq_tiLinOp μ lam γ hm]; simp only [elasticitySqrt]
  set r := √(elasticityDet μ lam γ)
  set s := √(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)
  have hr2 : r ^ 2 = (2 * μ + lam + γ) * (2 * μ + lam) - lam ^ 2 := sqrt_det_sq hdet
  have hss2 : s * s = 4 * μ + 2 * lam + γ + 2 * r := by rw [← sq, sqrt_sum_sq hSPD]
  have hss : s * s ≠ 0 := mul_ne_zero hs.ne' hs.ne'
  refine tiLinOp_comp _ _ _ _ _ _ _ _ (2 * μ + lam + γ) lam (2 * μ + lam) (2 * μ) hm ε
    ?_ ?_ ?_ ?_ (Real.mul_self_sqrt h2μ.le)
  all_goals rw [frac_quad_add, div_eq_iff hss, hss2]
  all_goals first | (ring_nf; rw [hr2]; ring) | ring

theorem elasticitySqrt_complianceSqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    elasticitySqrt μ lam γ m (complianceSqrt μ lam γ m σ) = σ := by
  obtain ⟨_, hdet, hr, hs, hsq2μ⟩ := spd_aux hSPD
  simp only [elasticitySqrt, complianceSqrt]
  set r := √(elasticityDet μ lam γ)
  set s := √(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ)
  have hr2 : r ^ 2 = (2 * μ + lam + γ) * (2 * μ + lam) - lam ^ 2 := sqrt_det_sq hdet
  have hs2 : s ^ 2 = 4 * μ + 2 * lam + γ + 2 * r := sqrt_sum_sq hSPD
  have hrs : s * (r * s) ≠ 0 := mul_ne_zero hs.ne' (mul_ne_zero hr.ne' hs.ne')
  refine (tiLinOp_comp _ _ _ _ _ _ _ _ 1 0 1 1 hm σ ?_ ?_ ?_ ?_
    (mul_inv_cancel₀ hsq2μ.ne')).trans (tiLinOp_id hm σ)
  all_goals first
    | (rw [frac_quad_add, div_eq_one_iff_eq hrs, show s * (r * s) = r * s ^ 2 by ring, hs2]
       ring_nf; rw [hr2]; ring)
    | ring

theorem complianceSqrt_complianceSqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    complianceSqrt μ lam γ m (complianceSqrt μ lam γ m σ) = complianceOp μ lam γ m σ := by
  have h : elasticitySqrt μ lam γ m (elasticitySqrt μ lam γ m
      (complianceSqrt μ lam γ m (complianceSqrt μ lam γ m σ))) = σ := by
    rw [elasticitySqrt_complianceSqrt hSPD hm, elasticitySqrt_complianceSqrt hSPD hm]
  simpa only [elasticitySqrt_elasticitySqrt hSPD hm, complianceOp_elasticityOp hSPD hm] using
    congrArg (complianceOp μ lam γ m) h
theorem complianceSqrt_elasticitySqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    complianceSqrt μ lam γ m (elasticitySqrt μ lam γ m ε) = ε := by
  have h := congrArg (complianceOp μ lam γ m ∘ elasticitySqrt μ lam γ m)
    (elasticitySqrt_complianceSqrt hSPD hm (elasticitySqrt μ lam γ m ε))
  simpa only [Function.comp_apply, elasticitySqrt_elasticitySqrt hSPD hm,
    complianceOp_elasticityOp hSPD hm] using h

/-! ### Spectral Norm and Coercivity Bounds -/

theorem norm_elasticitySqrt_sq {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    ‖elasticitySqrt μ lam γ m ε‖ ^ 2 = ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, elasticitySqrt_symm, elasticitySqrt_elasticitySqrt hSPD hm,
    real_inner_comm]
theorem norm_complianceSqrt_sq {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    ‖complianceSqrt μ lam γ m σ‖ ^ 2 = ⟪complianceOp μ lam γ m σ, σ⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, complianceSqrt_symm, complianceSqrt_complianceSqrt hSPD hm,
    real_inner_comm]

theorem norm_elasticityOp_le {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (ε : Sym2Mat) :
    ‖elasticityOp μ lam γ m ε‖ ≤ elasticityLamMax μ lam γ * ‖ε‖ := by
  have hlmax := elasticityLamMax_pos hSPD
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlmax.le (norm_nonneg ε))).mp ?_
  have h2 := inner_elasticityOp_le μ lam γ hm (elasticitySqrt μ lam γ m ε)
  rw [norm_elasticitySqrt_sq hSPD hm] at h2
  rw [← elasticitySqrt_elasticitySqrt hSPD hm, norm_elasticitySqrt_sq hSPD hm]
  nlinarith [inner_elasticityOp_le μ lam γ hm ε, hlmax.le,
    mul_pow (elasticityLamMax μ lam γ) ‖ε‖ 2]

theorem norm_complianceSqrt_le {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    ‖complianceSqrt μ lam γ m σ‖ ≤ (√(elasticityLamMin μ lam γ))⁻¹ * ‖σ‖ := by
  have hlmin := elasticityLamMin_pos hSPD
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hlow := le_inner_elasticityOp μ lam γ hm (complianceSqrt μ lam γ m σ)
  rw [← norm_elasticitySqrt_sq hSPD hm, elasticitySqrt_complianceSqrt hSPD hm] at hlow
  rw [mul_pow, inv_pow, Real.sq_sqrt hlmin.le]; exact (le_inv_mul_iff₀ hlmin).mpr hlow
theorem le_norm_complianceSqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    (√(elasticityLamMax μ lam γ))⁻¹ * ‖σ‖ ≤ ‖complianceSqrt μ lam γ m σ‖ := by
  have hlmax := elasticityLamMax_pos hSPD
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  have hup := inner_elasticityOp_le μ lam γ hm (complianceSqrt μ lam γ m σ)
  rw [← norm_elasticitySqrt_sq hSPD hm, elasticitySqrt_complianceSqrt hSPD hm] at hup
  rw [mul_pow, inv_pow, Real.sq_sqrt hlmax.le]; exact (inv_mul_le_iff₀ hlmax).mpr hup

theorem norm_complianceOp_le_mul_norm_complianceSqrt {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    ‖complianceOp μ lam γ m σ‖ ≤
      (√(elasticityLamMin μ lam γ))⁻¹ * ‖complianceSqrt μ lam γ m σ‖ := by
  rw [← complianceSqrt_complianceSqrt hSPD hm]; exact norm_complianceSqrt_le hSPD hm _
theorem norm_complianceOp_le {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) (σ : Sym2Mat) :
    ‖complianceOp μ lam γ m σ‖ ≤ (elasticityLamMin μ lam γ)⁻¹ * ‖σ‖ := by
  refine (norm_complianceOp_le_mul_norm_complianceSqrt hSPD hm σ).trans
    ((mul_le_mul_of_nonneg_left (norm_complianceSqrt_le hSPD hm σ) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (elasticityLamMin_pos hSPD).le]

/-! ### Uniqueness of Symmetric Positive Semidefinite Square Root -/

theorem eq_elasticitySqrt_of_sq_eq {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) {R : Sym2Mat →ₗ[ℝ] Sym2Mat}
    (hR_symm : ∀ A B, ⟪R A, B⟫_ℝ = ⟪A, R B⟫_ℝ) (hR_psd : ∀ A, 0 ≤ ⟪R A, A⟫_ℝ)
    (hR_sq : ∀ A, R (R A) = elasticityOp μ lam γ m A) :
    R = elasticitySqrt μ lam γ m := by
  obtain ⟨h2μ, _, hr, hs, _⟩ := spd_aux hSPD
  have hS3_R : R (tiBasis3 m) = √(2 * μ) • tiBasis3 m := by
    let w := R (tiBasis3 m) - √(2 * μ) • tiBasis3 m
    have h0 : ⟪R w, w⟫_ℝ + √(2 * μ) * ‖w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left,
        show R w + √(2 * μ) • w = 0 by simp only [w, map_sub, map_smul, hR_sq,
          elasticityOp_tiBasis3, smul_sub, smul_smul, Real.mul_self_sqrt h2μ.le]; abel,
        inner_zero_left]
    have hw0 : ‖w‖ ^ 2 = 0 := by nlinarith [hR_psd w, Real.sqrt_pos.mpr h2μ, sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))
  have hS3_S : elasticitySqrt μ lam γ m (tiBasis3 m) = √(2 * μ) • tiBasis3 m := by
    simp only [elasticitySqrt, tiLinOp_apply, inner_tiBasis3_tiBasis1, inner_tiBasis3_tiBasis2,
      inner_tiBasis3_tiBasis3 hm, mul_zero, add_zero, zero_smul, mul_one, zero_add]
  have hR_orth : ∀ z, ⟪z, tiBasis3 m⟫_ℝ = 0 → ⟪R z, tiBasis3 m⟫_ℝ = 0 := fun z hz ↦ by
    rw [hR_symm, hS3_R, real_inner_smul_right, hz, mul_zero]
  have hS_on : ∀ z, ⟪z, tiBasis3 m⟫_ℝ = 0 → elasticitySqrt μ lam γ m z =
      (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ))⁻¹ •
        (elasticityOp μ lam γ m z + √(elasticityDet μ lam γ) • z) := fun z hz ↦ by
    conv_lhs => rw [sym2Mat_eq_tiBasis_sum hm z, hz, zero_smul, add_zero]
    conv_rhs => rw [sym2Mat_eq_tiBasis_sum hm z, hz, zero_smul, add_zero]
    simp only [map_add, map_smul, elasticitySqrt, tiLinOp_apply, inner_tiBasis1_tiBasis1 hm,
      inner_tiBasis2_tiBasis2 hm, inner_tiBasis1_tiBasis2, inner_tiBasis2_tiBasis1,
      inner_tiBasis1_tiBasis3, inner_tiBasis2_tiBasis3, elasticityOp_tiBasis1 μ lam γ hm,
      elasticityOp_tiBasis2 μ lam γ hm, mul_one, mul_zero, add_zero, zero_add, zero_smul,
      smul_add, smul_smul]; module
  have hon : ∀ x, ⟪x, tiBasis3 m⟫_ℝ = 0 → R x = elasticitySqrt μ lam γ m x := fun x hx ↦ by
    let w : Sym2Mat := R x - elasticitySqrt μ lam γ m x
    have hw_orth : ⟪w, tiBasis3 m⟫_ℝ = 0 := by
      rw [inner_sub_left, hR_orth x hx, elasticitySqrt_symm, hS3_S, real_inner_smul_right, hx,
        mul_zero, sub_zero]
    have hRS : R (elasticitySqrt μ lam γ m x) = elasticitySqrt μ lam γ m (R x) := by
      rw [hS_on x hx, hS_on (R x) (hR_orth x hx), map_smul, map_add, map_smul, ← hR_sq x,
        ← hR_sq (R x)]
    have h0 : ⟪R w, w⟫_ℝ + (√(elasticityEigPlus μ lam γ) + √(elasticityEigMinus μ lam γ))⁻¹ *
        (⟪elasticityOp μ lam γ m w, w⟫_ℝ + √(elasticityDet μ lam γ) * ‖w‖ ^ 2) = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left,
        ← real_inner_smul_left, ← hS_on w hw_orth, ← inner_add_left,
        show R w + elasticitySqrt μ lam γ m w = 0 by
          simp only [w, map_sub, hR_sq, elasticitySqrt_elasticitySqrt hSPD hm, hRS]; abel,
        inner_zero_left]
    have hEw := (mul_nonneg (elasticityLamMin_pos hSPD).le (sq_nonneg ‖w‖)).trans
      (le_inner_elasticityOp μ lam γ hm w)
    have hw0 : ‖w‖ ^ 2 = 0 := by
      nlinarith [hR_psd w, inv_pos.mpr hs, mul_nonneg (inv_pos.mpr hs).le hEw,
        mul_pos (inv_pos.mpr hs) hr, sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))
  ext ε; rw [sym2Mat_eq_tiBasis_sum hm ε]
  simp only [map_add, map_smul, hon (tiBasis1 m) (inner_tiBasis1_tiBasis3 m),
    hon (tiBasis2 m) (inner_tiBasis2_tiBasis3 m), hS3_R, hS3_S]

/-! ### Specialization at $\gamma = 0$ (Isotropic Limit) -/

theorem isotropic_elasticityOp (μ lam : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    elasticityOp μ lam 0 m ε = (2 * μ) • ε + (lam * symTrace ε) • symEye := by
  simp [elasticityOp_apply]
theorem isElasticitySPD_zero_right {μ lam : ℝ} :
    IsElasticitySPD μ lam 0 ↔ 0 < μ ∧ 0 < μ + lam := by
  rw [isElasticitySPD_iff]
  exact ⟨fun ⟨hμ, _, hdet⟩ ↦ ⟨hμ, by nlinarith⟩, fun ⟨hμ, h⟩ ↦ ⟨hμ, by linarith, by nlinarith⟩⟩
theorem elasticityEigPlus_zero_right {μ lam : ℝ} (hlam : 0 ≤ lam) :
    elasticityEigPlus μ lam 0 = 2 * (μ + lam) := by
  rw [elasticityEigPlus_def]; norm_num [Real.sqrt_sq hlam]; ring
theorem elasticityEigMinus_zero_right {μ lam : ℝ} (hlam : 0 ≤ lam) :
    elasticityEigMinus μ lam 0 = 2 * μ := by
  rw [elasticityEigMinus_def]; norm_num [Real.sqrt_sq hlam]
theorem elasticityLamMin_zero_right {μ lam : ℝ} (hlam : 0 ≤ lam) :
    elasticityLamMin μ lam 0 = 2 * μ := by
  rw [elasticityLamMin_def, elasticityEigMinus_zero_right hlam, min_self]
theorem elasticityLamMax_zero_right {μ lam : ℝ} (hlam : 0 ≤ lam) :
    elasticityLamMax μ lam 0 = 2 * (μ + lam) := by
  rw [elasticityLamMax_def, elasticityEigPlus_zero_right hlam]; exact max_eq_right (by linarith)

end Papers.arxiv_2510_05704
