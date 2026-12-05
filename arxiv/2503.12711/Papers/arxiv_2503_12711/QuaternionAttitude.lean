module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Kraisler, Mehran Mesbahi, Behcet
   Acikmese, "Intrinsic Successive Convexification: Trajectory Optimization on Smooth
   Manifolds", arXiv:2503.12711, https://arxiv.org/abs/2503.12711. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2503_12711.IntrinsicSCvx

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Quaternion.Basic

/-!
# Unit Quaternions and Constrained Attitude Guidance via iSCvx

This module formalizes Sections III and V of Spencer Kraisler, Mehran Mesbahi, and Behcet
Açikmese, *Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds*
(`arXiv:2503.12711`):

1. **Unit quaternion manifold `Q = S³ ⊂ H`** (Section III):
   `UnitQuaternion := Metric.sphere (0 : ℍ) 1`, tangent space characterization
   `T_q Q = {v ∈ H : ⟪v, q⟫ = 0} = {q * ω : ω ∈ q}`, and orthonormal global frame
   `E_i(q) = q * e_i`.
2. **Quaternion rotation and differential** (`eq:rotation`): `q ↦ q * y_b * q⁻¹` and its
   differential `q * [q⁻¹ * v, y_b] * q⁻¹`.
3. **Quaternion exponential, logarithm, retraction, and closed-form derivatives** (`eq:lie-exp`,
   `eq:lie-retraction`, Section V-A): `quatExp`, `quatLog`, left/right inverse laws, canonical
   retraction `R_q(ω) = q * exp(ω)` and local inverse retraction `R_q⁻¹(p) = log(q⁻¹ * p)`, and
   closed-form derivatives `fderiv ℝ quatExp` and `fderiv ℝ quatLog`.
4. **Constrained attitude guidance, linearizations, and Riemannian gradient/Hessian**
   (Section V-A, `eq:quat-penalty`): discrete attitude kinematics `q_{i+1} = q_i * exp(τ ω_i)`,
   keep-out cone constraint `t_oᵀ (q * y_b * q⁻¹) - cos(θ_max) ≤ 0`, exact differentials
   `A_i^k, B_i^k, S_i^k, D_i^k`, squared geodesic distance stage/terminal costs, Riemannian
   gradient `∇h(q) = q * log(q_d⁻¹ * q)` and Hessian `∇²h(q)[v] = q * d log_{q_d⁻¹ * q}(q_d⁻¹ * v)`,
   and an explicit non-vacuity witness on `UnitQuaternion`.
-/

open scoped InnerProductSpace Quaternion Topology

namespace Papers.arxiv_2503_12711

@[expose] public section
noncomputable section

section UnitQuaternionManifold

/-- The unit quaternion manifold `Q := {q ∈ H : ‖q‖ = 1}` realized as the canonical `Mathlib`
unit sphere `Metric.sphere (0 : ℍ) 1`. -/
abbrev UnitQuaternion : Type := Metric.sphere (0 : ℍ) 1

/-- Embed a 3-vector `ω ∈ ℝ³` as a pure quaternion `(0, ω₁, ω₂, ω₃) ∈ q`. -/
def pureQuat (ω : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  ⟨0, ω 0, ω 1, ω 2⟩

/-- Extract the pure vector part `q_v ∈ ℝ³` of a quaternion `q = (q_0, q_v)`. -/
def quatVec (q : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.imI, q.imJ, q.imK]

@[simp] lemma pureQuat_re (ω : EuclideanSpace ℝ (Fin 3)) : (pureQuat ω).re = 0 := rfl
@[simp] lemma pureQuat_imI (ω : EuclideanSpace ℝ (Fin 3)) : (pureQuat ω).imI = ω 0 := rfl
@[simp] lemma pureQuat_imJ (ω : EuclideanSpace ℝ (Fin 3)) : (pureQuat ω).imJ = ω 1 := rfl
@[simp] lemma pureQuat_imK (ω : EuclideanSpace ℝ (Fin 3)) : (pureQuat ω).imK = ω 2 := rfl

@[simp] lemma quatVec_zero : quatVec 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp] lemma quatVec_pureQuat (ω : EuclideanSpace ℝ (Fin 3)) : quatVec (pureQuat ω) = ω := by
  ext i; fin_cases i <;> rfl

lemma pureQuat_quatVec_of_re_zero {q : ℍ} (hq : q.re = 0) : pureQuat (quatVec q) = q := by
  apply QuaternionAlgebra.ext <;> simp [pureQuat, quatVec, hq]

@[simp] lemma pureQuat_zero : pureQuat 0 = 0 := by
  apply QuaternionAlgebra.ext <;> rfl

@[simp] lemma pureQuat_add (u v : EuclideanSpace ℝ (Fin 3)) :
    pureQuat (u + v) = pureQuat u + pureQuat v := by
  apply QuaternionAlgebra.ext <;> simp [pureQuat]

@[simp] lemma pureQuat_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    pureQuat (u - v) = pureQuat u - pureQuat v := by
  apply QuaternionAlgebra.ext <;> simp [pureQuat]

@[simp] lemma pureQuat_smul (c : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    pureQuat (c • ω) = c • pureQuat ω := by
  apply QuaternionAlgebra.ext <;> simp [pureQuat]

@[simp] lemma quatVec_add (p q : ℍ) : quatVec (p + q) = quatVec p + quatVec q := by
  ext i; fin_cases i <;> rfl

@[simp] lemma quatVec_sub (p q : ℍ) : quatVec (p - q) = quatVec p - quatVec q := by
  ext i; fin_cases i <;> rfl

@[simp] lemma quatVec_smul (c : ℝ) (q : ℍ) : quatVec (c • q) = c • quatVec q := by
  ext i; fin_cases i <;> rfl

lemma quat_inner_eq_coords (p q : ℍ) :
    ⟪p, q⟫_ℝ = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  simp [Quaternion.inner_def]

lemma inner_pureQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪pureQuat u, pureQuat v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [quat_inner_eq_coords, PiLp.inner_apply, Fin.sum_univ_three]
  simp [pureQuat]
  ring

@[simp] lemma norm_pureQuat (ω : EuclideanSpace ℝ (Fin 3)) : ‖pureQuat ω‖ = ‖ω‖ := by
  have hsq : ‖pureQuat ω‖ ^ 2 = ‖ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_pureQuat]
  nlinarith [norm_nonneg (pureQuat ω), norm_nonneg ω]

lemma normSq_eq_re_sq_add_norm_quatVec_sq (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖quatVec q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, quat_inner_eq_coords,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [quatVec]
  ring

lemma norm_quatVec_le (q : ℍ) : ‖quatVec q‖ ≤ ‖q‖ := by
  have h := normSq_eq_re_sq_add_norm_quatVec_sq q
  nlinarith [sq_nonneg q.re, norm_nonneg q, norm_nonneg (quatVec q)]

lemma unitQuat_norm (q : UnitQuaternion) : ‖(q : ℍ)‖ = 1 := by
  simp

lemma unitQuat_ne_zero (q : UnitQuaternion) : (q : ℍ) ≠ 0 := by
  intro h
  have hn := unitQuat_norm q
  simp [h] at hn

lemma unitQuat_normSq (q : UnitQuaternion) : Quaternion.normSq (q : ℍ) = 1 := by
  have h1 : ‖(q : ℍ)‖ ^ 2 = 1 := by rw [unitQuat_norm]; norm_num
  rw [← real_inner_self_eq_norm_sq, quat_inner_eq_coords] at h1
  rw [Quaternion.normSq_def']
  linarith

lemma unitQuat_inv_eq_star (q : UnitQuaternion) : (q : ℍ)⁻¹ = star (q : ℍ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hns := unitQuat_normSq q
  rw [Quaternion.normSq_def'] at hns
  apply QuaternionAlgebra.ext <;> simp <;> linarith

/-- Predicate characterizing ambient tangent vectors `v ∈ T_q Q`: `⟪v, q⟫ = 0`. -/
def isUnitQuatTangent (q : UnitQuaternion) (v : ℍ) : Prop :=
  ⟪v, (q : ℍ)⟫_ℝ = 0

/-- A vector `v ∈ H` is tangent to `UnitQuaternion` at `q` iff `q⁻¹ * v` is a pure quaternion. -/
theorem isUnitQuatTangent_iff_inv_mul_re_zero (q : UnitQuaternion) (v : ℍ) :
    isUnitQuatTangent q v ↔ ((q : ℍ)⁻¹ * v).re = 0 := by
  unfold isUnitQuatTangent
  rw [unitQuat_inv_eq_star, quat_inner_eq_coords]
  simp only [Quaternion.re_mul, Quaternion.re_star, QuaternionAlgebra.imI_star, neg_mul,
    sub_neg_eq_add, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  constructor <;> intro h <;> linarith

/-- Left-translated pure quaternion tangent vector `v = q * ω ∈ T_q Q`. -/
def quatTangentLeftMul (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  (q : ℍ) * pureQuat ω

lemma quatTangentLeftMul_def (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) :
    quatTangentLeftMul q ω = (q : ℍ) * pureQuat ω := rfl

/-- Every left-translated pure quaternion `q * ω` belongs to `T_q Q`. -/
theorem quatTangentLeftMul_isTangent (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) :
    isUnitQuatTangent q (quatTangentLeftMul q ω) := by
  rw [isUnitQuatTangent_iff_inv_mul_re_zero, quatTangentLeftMul, ← mul_assoc,
    inv_mul_cancel₀ (unitQuat_ne_zero q), one_mul, pureQuat_re]

/-- Unique representation of tangent vectors `v ∈ T_q Q` as `v = q * ω` with `ω ∈ ℝ³`. -/
theorem quatTangentLeftMul_eq_iff (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    quatTangentLeftMul q ω = v ↔ isUnitQuatTangent q v ∧ ω = quatVec ((q : ℍ)⁻¹ * v) := by
  constructor
  · rintro rfl
    refine ⟨quatTangentLeftMul_isTangent q ω, ?_⟩
    rw [quatTangentLeftMul, ← mul_assoc, inv_mul_cancel₀ (unitQuat_ne_zero q), one_mul,
      quatVec_pureQuat]
  · rintro ⟨htan, rfl⟩
    rw [isUnitQuatTangent_iff_inv_mul_re_zero] at htan
    rw [quatTangentLeftMul, pureQuat_quatVec_of_re_zero htan, ← mul_assoc,
      mul_inv_cancel₀ (unitQuat_ne_zero q), one_mul]

/-- The global orthonormal frame `E_i(q) := q * e_i` on `Q` (Section IV-D). -/
def quatGlobalFrame (i : Fin 3) (q : UnitQuaternion) : ℍ :=
  quatTangentLeftMul q (EuclideanSpace.single i 1)

theorem quatGlobalFrame_isTangent (i : Fin 3) (q : UnitQuaternion) :
    isUnitQuatTangent q (quatGlobalFrame i q) :=
  quatTangentLeftMul_isTangent q _

theorem quatGlobalFrame_orthonormal (q : UnitQuaternion) (i j : Fin 3) :
    ⟪quatGlobalFrame i q, quatGlobalFrame j q⟫_ℝ = if i = j then 1 else 0 := by
  simp only [quatGlobalFrame, quatTangentLeftMul]
  have hns : Quaternion.normSq (q : ℍ) = 1 := unitQuat_normSq q
  have hmul : ⟪(q : ℍ) * pureQuat (EuclideanSpace.single i 1),
      (q : ℍ) * pureQuat (EuclideanSpace.single j 1)⟫_ℝ =
      ⟪pureQuat (EuclideanSpace.single i 1), pureQuat (EuclideanSpace.single j 1)⟫_ℝ *
        Quaternion.normSq (q : ℍ) := by
    fin_cases i <;> fin_cases j <;> simp only [quat_inner_eq_coords, Quaternion.normSq_def'] <;>
      simp <;> ring
  rw [hmul, hns, mul_one, inner_pureQuat, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

end UnitQuaternionManifold

section QuaternionRotation

/-- Quaternion commutator `[a, b] := a * b - b * a`. -/
def quatCommutator (a b : ℍ) : ℍ :=
  a * b - b * a

lemma quatCommutator_def (a b : ℍ) : quatCommutator a b = a * b - b * a := rfl

/-- Active quaternion rotation `f(q) := q * y_b * q⁻¹` (`eq:rotation`). -/
def quatRotate (y_b q : ℍ) : ℍ :=
  q * y_b * q⁻¹

/-- Fréchet derivative of `q ↦ q * y_b * q⁻¹` at any nonzero quaternion `q`:
`df_q(v) = q * [q⁻¹ * v, y_b] * q⁻¹` (cf. `eq:rotation` and `S_i^k` in Section V-A). -/
theorem hasFDerivAt_quatRotate (y_b : ℍ) {q : ℍ} (hq : q ≠ 0) :
    HasFDerivAt (quatRotate y_b)
      ((q * y_b) • (-ContinuousLinearMap.mulLeftRight ℝ ℍ q⁻¹ q⁻¹) +
       MulOpposite.op q⁻¹ • ((ContinuousLinearMap.mul ℝ ℍ).flip y_b)) q := by
  have h1 : HasFDerivAt (fun x : ℍ ↦ x * y_b) ((ContinuousLinearMap.mul ℝ ℍ).flip y_b) q :=
    ((ContinuousLinearMap.mul ℝ ℍ).flip y_b).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℍ ↦ x⁻¹) (-ContinuousLinearMap.mulLeftRight ℝ ℍ q⁻¹ q⁻¹) q :=
    hasFDerivAt_inv' (𝕜 := ℝ) hq
  exact h1.mul' h2

/-- Evaluating the differential of `q ↦ q * y_b * q⁻¹` at `q ≠ 0` along `v`:
`df_q(v) = q * [q⁻¹ * v, y_b] * q⁻¹`. -/
theorem fderiv_quatRotate_apply (y_b : ℍ) {q : ℍ} (hq : q ≠ 0) (v : ℍ) :
    fderiv ℝ (quatRotate y_b) q v = q * quatCommutator (q⁻¹ * v) y_b * q⁻¹ := by
  rw [(hasFDerivAt_quatRotate y_b hq).fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  have hqv : q * (q⁻¹ * v) = v := by
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  calc q * y_b * -(q⁻¹ * v * q⁻¹) + v * y_b * q⁻¹
      = (q * (q⁻¹ * v)) * y_b * q⁻¹ - q * y_b * (q⁻¹ * v) * q⁻¹ := by
        rw [hqv]; noncomm_ring
    _ = q * quatCommutator (q⁻¹ * v) y_b * q⁻¹ := by
        simp only [quatCommutator]; noncomm_ring

end QuaternionRotation

section QuatExpLogAndRetraction

/-- Quaternion exponential (`eq:lie-exp`):
`exp(ω) = (cos ‖ω‖, sinc(‖ω‖) ω)`. -/
def quatExp (ω : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  Real.cos ‖ω‖ • (1 : ℍ) + Real.sinc ‖ω‖ • pureQuat ω

@[simp] lemma quatExp_re (ω : EuclideanSpace ℝ (Fin 3)) : (quatExp ω).re = Real.cos ‖ω‖ := by
  simp [quatExp]

@[simp] lemma quatExp_imI (ω : EuclideanSpace ℝ (Fin 3)) :
    (quatExp ω).imI = Real.sinc ‖ω‖ * ω 0 := by
  simp [quatExp]

@[simp] lemma quatExp_imJ (ω : EuclideanSpace ℝ (Fin 3)) :
    (quatExp ω).imJ = Real.sinc ‖ω‖ * ω 1 := by
  simp [quatExp]

@[simp] lemma quatExp_imK (ω : EuclideanSpace ℝ (Fin 3)) :
    (quatExp ω).imK = Real.sinc ‖ω‖ * ω 2 := by
  simp [quatExp]

@[simp] lemma quatExp_quatVec (ω : EuclideanSpace ℝ (Fin 3)) :
    quatVec (quatExp ω) = Real.sinc ‖ω‖ • ω := by
  ext i; fin_cases i <;> simp [quatExp, quatVec, pureQuat]

@[simp] lemma quatExp_zero : quatExp 0 = 1 := by
  simp [quatExp]

/-- Every quaternion exponential `exp(ω)` has unit norm (`exp : q → Q`). -/
theorem norm_quatExp (ω : EuclideanSpace ℝ (Fin 3)) : ‖quatExp ω‖ = 1 := by
  have hsq : ‖quatExp ω‖ ^ 2 = 1 := by
    rw [normSq_eq_re_sq_add_norm_quatVec_sq, quatExp_re, quatExp_quatVec, norm_smul,
      Real.norm_eq_abs]
    by_cases hω : ‖ω‖ = 0
    · simp [hω]
    · rw [Real.sinc_of_ne_zero hω]
      have hmul : |Real.sin ‖ω‖ / ‖ω‖| * ‖ω‖ = |Real.sin ‖ω‖| := by
        rw [abs_div, abs_of_nonneg (norm_nonneg ω), div_mul_cancel₀ _ hω]
      rw [hmul, sq_abs]
      exact Real.cos_sq_add_sin_sq ‖ω‖
  nlinarith [norm_nonneg (quatExp ω)]

/-- Unit-quaternion-valued exponential map `ω ↦ exp(ω) ∈ Q`. -/
def unitQuatExp (ω : EuclideanSpace ℝ (Fin 3)) : UnitQuaternion :=
  ⟨quatExp ω, by simp [norm_quatExp]⟩

/-- Quaternion logarithm (`log : Q → q`):
`log(q) = (arccos(q_0) / ‖q_v‖) q_v`. -/
def quatLog (q : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.arccos q.re / ‖quatVec q‖) • quatVec q

@[simp] lemma quatLog_one : quatLog (1 : ℍ) = 0 := by
  simp [quatLog]

/-- Left-inverse identity `log(exp(ω)) = ω` for `‖ω‖ < π`. -/
theorem quatLog_quatExp_of_lt_pi {ω : EuclideanSpace ℝ (Fin 3)} (hω : ‖ω‖ < Real.pi) :
    quatLog (quatExp ω) = ω := by
  by_cases h0 : ω = 0
  · subst h0; simp
  · have hn0 : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hsinc_pos : 0 < Real.sinc ‖ω‖ := by
      apply Real.sinc_pos
      rw [abs_of_nonneg (norm_nonneg ω)]
      exact hω
    have harccos : Real.arccos (quatExp ω).re = ‖ω‖ := by
      rw [quatExp_re]
      exact Real.arccos_cos (norm_nonneg ω) hω.le
    have hnorm_vec : ‖quatVec (quatExp ω)‖ = Real.sinc ‖ω‖ * ‖ω‖ := by
      rw [quatExp_quatVec, norm_smul, Real.norm_of_nonneg hsinc_pos.le]
    rw [quatLog, harccos, hnorm_vec, quatExp_quatVec, smul_smul]
    have hcoeff : ‖ω‖ / (Real.sinc ‖ω‖ * ‖ω‖) * Real.sinc ‖ω‖ = 1 := by
      field_simp [hn0, hsinc_pos.ne']
    rw [hcoeff, one_smul]

/-- Right-inverse identity `exp(log(q)) = q` for `q ∈ Q` away from the antipodal point
`q.re = -1`. -/
theorem quatExp_quatLog_of_re_gt_neg_one {q : ℍ} (hq : ‖q‖ = 1) (hre : -1 < q.re) :
    quatExp (quatLog q) = q := by
  have hre_le : q.re ≤ 1 := by
    have hsq := normSq_eq_re_sq_add_norm_quatVec_sq q
    rw [hq, one_pow] at hsq
    nlinarith [sq_nonneg ‖quatVec q‖]
  by_cases hre1 : q.re = 1
  · have hvec0 : quatVec q = 0 := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq q
      rw [hq, hre1] at hsq
      have hnsq : ‖quatVec q‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
    have hq1 : q = 1 := by
      ext
      · exact hre1
      · have := congrFun (congrArg WithLp.ofLp hvec0) 0; simpa [quatVec] using this
      · have := congrFun (congrArg WithLp.ofLp hvec0) 1; simpa [quatVec] using this
      · have := congrFun (congrArg WithLp.ofLp hvec0) 2; simpa [quatVec] using this
    subst hq1; simp
  · have hre_lt : q.re < 1 := lt_of_le_of_ne hre_le hre1
    have hvec_sq : ‖quatVec q‖ ^ 2 = 1 - q.re ^ 2 := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq q
      rw [hq, one_pow] at hsq
      linarith
    have hvec_pos : 0 < ‖quatVec q‖ := by
      have : 0 < 1 - q.re ^ 2 := by nlinarith
      nlinarith [norm_nonneg (quatVec q)]
    have harccos_pos : 0 < Real.arccos q.re :=
      Real.arccos_pos.mpr hre_lt
    have hlog_norm : ‖quatLog q‖ = Real.arccos q.re := by
      rw [quatLog, norm_smul, Real.norm_of_nonneg (div_nonneg harccos_pos.le hvec_pos.le),
        div_mul_cancel₀ _ hvec_pos.ne']
    have hsin : Real.sin (Real.arccos q.re) = ‖quatVec q‖ := by
      rw [Real.sin_arccos, ← hvec_sq, Real.sqrt_sq hvec_pos.le]
    have hcos : Real.cos (Real.arccos q.re) = q.re :=
      Real.cos_arccos hre.le hre_le
    apply QuaternionAlgebra.ext
    · simp [quatExp, hlog_norm, hcos]
    · dsimp only [quatExp]
      rw [hlog_norm, Real.sinc_of_ne_zero harccos_pos.ne', hsin]
      simp only [quatLog, pureQuat, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imI_one, mul_zero, zero_add, PiLp.smul_apply, smul_eq_mul]
      have h0 : (quatVec q) 0 = q.imI := rfl
      rw [h0]
      field_simp [harccos_pos.ne', hvec_pos.ne']
    · dsimp only [quatExp]
      rw [hlog_norm, Real.sinc_of_ne_zero harccos_pos.ne', hsin]
      simp only [quatLog, pureQuat, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imJ_one, mul_zero, zero_add, PiLp.smul_apply, smul_eq_mul]
      have h1 : (quatVec q) 1 = q.imJ := rfl
      rw [h1]
      field_simp [harccos_pos.ne', hvec_pos.ne']
    · dsimp only [quatExp]
      rw [hlog_norm, Real.sinc_of_ne_zero harccos_pos.ne', hsin]
      simp only [quatLog, pureQuat, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.imK_one, mul_zero, zero_add, PiLp.smul_apply, smul_eq_mul]
      have h2 : (quatVec q) 2 = q.imK := rfl
      rw [h2]
      field_simp [harccos_pos.ne', hvec_pos.ne']

/-- Canonical quaternion retraction (`eq:lie-retraction`):
`R_q(ω) = q * exp(ω)`. -/
def quatRetract (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) : UnitQuaternion :=
  ⟨(q : ℍ) * quatExp ω, by simp [norm_quatExp]⟩

@[simp] lemma quatRetract_coe (q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) :
    (quatRetract q ω : ℍ) = (q : ℍ) * quatExp ω := rfl

/-- Canonical local inverse retraction on `UnitQuaternion`:
`R_q⁻¹(p) = log(q⁻¹ * p)`. -/
def quatInvRetract (q p : UnitQuaternion) : EuclideanSpace ℝ (Fin 3) :=
  quatLog ((q : ℍ)⁻¹ * (p : ℍ))

@[simp] lemma quatRetract_zero (q : UnitQuaternion) : quatRetract q 0 = q := by
  apply Subtype.ext
  simp [quatRetract]

@[simp] lemma quatInvRetract_self (q : UnitQuaternion) : quatInvRetract q q = 0 := by
  simp [quatInvRetract, inv_mul_cancel₀ (unitQuat_ne_zero q)]

theorem quatInvRetract_quatRetract_of_lt_pi (q : UnitQuaternion)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ‖ω‖ < Real.pi) :
    quatInvRetract q (quatRetract q ω) = ω := by
  simp only [quatInvRetract, quatRetract, ← mul_assoc, inv_mul_cancel₀ (unitQuat_ne_zero q),
    one_mul]
  exact quatLog_quatExp_of_lt_pi hω

theorem quatRetract_quatInvRetract_of_re_gt_neg_one (q p : UnitQuaternion)
    (hre : -1 < ((q : ℍ)⁻¹ * (p : ℍ)).re) :
    quatRetract q (quatInvRetract q p) = p := by
  apply Subtype.ext
  have hnorm : ‖(q : ℍ)⁻¹ * (p : ℍ)‖ = 1 := by
    simp
  simp only [quatRetract, quatInvRetract, quatExp_quatLog_of_re_gt_neg_one hnorm hre,
    ← mul_assoc, mul_inv_cancel₀ (unitQuat_ne_zero q), one_mul]

/-- Gradient of `ω ↦ sinc(‖ω‖)` away from `ω = 0` (Section V-A):
`∇ sinc(ω) = (cos ‖ω‖ / ‖ω‖² - sin ‖ω‖ / ‖ω‖³) ω`. -/
def gradSinc (ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos ‖ω‖ / ‖ω‖ ^ 2 - Real.sin ‖ω‖ / ‖ω‖ ^ 3) • ω

private def pureQuatCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ where
  toFun := pureQuat
  map_add' := pureQuat_add
  map_smul' := pureQuat_smul
  cont := by
    have heq : pureQuat = fun ω : EuclideanSpace ℝ (Fin 3) ↦
        ω 0 • (⟨0, 1, 0, 0⟩ : ℍ) + ω 1 • (⟨0, 0, 1, 0⟩ : ℍ) +
          ω 2 • (⟨0, 0, 0, 1⟩ : ℍ) := by
      ext ω <;> simp [pureQuat]
    rw [heq]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).smul continuous_const).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).smul continuous_const)).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).smul continuous_const)

private def quatVecCLM : ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := quatVec
  map_add' := quatVec_add
  map_smul' := quatVec_smul
  cont := by
    have heq : quatVec = fun q : ℍ ↦
        q.imI • EuclideanSpace.single 0 1 + q.imJ • EuclideanSpace.single 1 1 +
          q.imK • EuclideanSpace.single 2 1 := by
      ext q i
      fin_cases i <;> simp [quatVec, EuclideanSpace.single, Fin.isValue]
    rw [heq]
    exact ((Quaternion.continuous_imI.smul continuous_const).add
      (Quaternion.continuous_imJ.smul continuous_const)).add
      (Quaternion.continuous_imK.smul continuous_const)

private def quatReCLM : ℍ →L[ℝ] ℝ where
  toFun := QuaternionAlgebra.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re

private lemma hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  rw [mul_one] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with t ht
  exact Real.sinc_of_ne_zero ht

private lemma hasFDerivAt_quatExp_zero : HasFDerivAt quatExp pureQuatCLM 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hnorm_tendsto : Filter.Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦ ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))
  have hcos_o : (fun h : EuclideanSpace ℝ (Fin 3) ↦ (Real.cos ‖h‖ - 1) • (1 : ℍ))
      =o[𝓝 0] id := by
    have h1 : (fun x : ℝ ↦ Real.cos x - 1) =o[𝓝 0] id := by
      have hd0 := Real.hasDerivAt_cos 0
      have hlo := hd0.isLittleO
      simp only [Real.cos_zero, Real.sin_zero, neg_zero, sub_zero, smul_zero] at hlo
      exact hlo
    have h2 := h1.comp_tendsto hnorm_tendsto
    rw [Asymptotics.isLittleO_iff] at h2 ⊢
    intro c hc
    filter_upwards [h2 hc] with h hh
    simpa [norm_smul, Real.norm_eq_abs] using hh
  have hsinc_ca : ContinuousAt Real.sinc 0 := by
    rw [continuousAt_iff_punctured_nhds, Real.sinc_zero]
    have hsl := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, zero_add] at hsl
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp [Real.sinc_of_ne_zero ht, div_eq_inv_mul]
  have hsinc_tendsto : Filter.Tendsto Real.sinc (𝓝 0) (𝓝 1) := by
    simpa using hsinc_ca.tendsto
  have hsinc_o : (fun h : EuclideanSpace ℝ (Fin 3) ↦ (Real.sinc ‖h‖ - 1) • pureQuat h)
      =o[𝓝 0] id := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Filter.Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦ |Real.sinc ‖h‖ - 1|)
        (𝓝 0) (𝓝 0) := by
      have hcomp : Filter.Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦ Real.sinc ‖h‖) (𝓝 0) (𝓝 1) :=
        hsinc_tendsto.comp hnorm_tendsto
      have hsub : Filter.Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦ Real.sinc ‖h‖ - 1)
          (𝓝 0) (𝓝 0) := by
        simpa only [sub_self] using hcomp.sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto 0).comp hsub
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hc)] with h hh
    rw [dist_zero_right, Real.norm_eq_abs, abs_abs] at hh
    rw [norm_smul, Real.norm_eq_abs, norm_pureQuat, id_eq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hsum := hcos_o.add hsinc_o
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with h
  simp only [quatExp, pureQuatCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, sub_smul, one_smul, norm_zero, Real.cos_zero, Real.sinc_zero, pureQuat_zero,
    smul_zero, add_zero]
  abel_nf

private noncomputable def fderivQuatExpAt (ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ :=
  (((-Real.sin ‖ω‖) • (‖ω‖⁻¹ • innerSL ℝ ω)).smulRight (1 : ℍ)) +
    (Real.sinc ‖ω‖ • pureQuatCLM +
      (((Real.cos ‖ω‖ * ‖ω‖ - Real.sin ‖ω‖) / ‖ω‖ ^ 2) • (‖ω‖⁻¹ • innerSL ℝ ω)).smulRight
        (pureQuat ω))

private lemma hasFDerivAt_quatExp_of_ne {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) :
    HasFDerivAt quatExp (fderivQuatExpAt ω) ω := by
  have hn0 : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr hω
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (‖ω‖⁻¹ • innerSL ℝ ω) ω :=
    TauCeti.hasFDerivAt_norm_of_ne hω
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos ‖x‖)
      ((-Real.sin ‖ω‖) • (‖ω‖⁻¹ • innerSL ℝ ω)) ω :=
    (Real.hasDerivAt_cos ‖ω‖).comp_hasFDerivAt ω hnorm
  have hsinc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sinc ‖x‖)
      (((Real.cos ‖ω‖ * ‖ω‖ - Real.sin ‖ω‖) / ‖ω‖ ^ 2) • (‖ω‖⁻¹ • innerSL ℝ ω)) ω :=
    (hasDerivAt_sinc_of_ne_zero hn0).comp_hasFDerivAt ω hnorm
  have hpart1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos ‖x‖ • (1 : ℍ))
      (((-Real.sin ‖ω‖) • (‖ω‖⁻¹ • innerSL ℝ ω)).smulRight (1 : ℍ)) ω :=
    hcos.smul_const (1 : ℍ)
  have hpart2 := hsinc.smul pureQuatCLM.hasFDerivAt
  exact hpart1.add hpart2

private lemma differentiable_quatExp : Differentiable ℝ quatExp := by
  intro ω
  by_cases hω : ω = 0
  · subst hω; exact hasFDerivAt_quatExp_zero.differentiableAt
  · exact (hasFDerivAt_quatExp_of_ne hω).differentiableAt

/-- Differential of `quatExp` at `0`: `d exp_0(η) = pureQuat η`. -/
theorem fderiv_quatExp_zero (η : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ quatExp 0 η = pureQuat η := by
  rw [hasFDerivAt_quatExp_zero.fderiv]
  rfl

/-- Closed-form Fréchet derivative of `quatExp` away from `ω = 0` (Section V-A):
`d exp_ω(η) = (-sinc(‖ω‖) ⟪ω, η⟫, sinc(‖ω‖) η + ⟪ω, η⟫ ∇ sinc(ω))`. -/
theorem fderiv_quatExp_apply {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0)
    (η : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ quatExp ω η =
      (-Real.sinc ‖ω‖ * ⟪ω, η⟫_ℝ) • (1 : ℍ) +
        pureQuat (Real.sinc ‖ω‖ • η + ⟪ω, η⟫_ℝ • gradSinc ω) := by
  have hn0 : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr hω
  rw [(hasFDerivAt_quatExp_of_ne hω).fderiv]
  simp only [fderivQuatExpAt, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, pureQuatCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, gradSinc, pureQuat_add,
    pureQuat_smul, smul_smul, Real.sinc_of_ne_zero hn0]
  have hc1 : -Real.sin ‖ω‖ * (‖ω‖⁻¹ * ⟪ω, η⟫_ℝ) = -(Real.sin ‖ω‖ / ‖ω‖) * ⟪ω, η⟫_ℝ := by
    field_simp [hn0]
  have hc2 : (Real.cos ‖ω‖ * ‖ω‖ - Real.sin ‖ω‖) / ‖ω‖ ^ 2 * (‖ω‖⁻¹ * ⟪ω, η⟫_ℝ) =
      ⟪ω, η⟫_ℝ * (Real.cos ‖ω‖ / ‖ω‖ ^ 2 - Real.sin ‖ω‖ / ‖ω‖ ^ 3) := by
    field_simp [hn0]
  rw [mul_assoc (-Real.sin ‖ω‖),
    mul_assoc ((Real.cos ‖ω‖ * ‖ω‖ - Real.sin ‖ω‖) / ‖ω‖ ^ 2), hc1, hc2]

/-- Closed-form Fréchet derivative of `quatLog` on `Q` for `-1 < q_0 < 1` (Section V-A):
`d log_q(v) = (-v_0 / (‖q_v‖ √(1 - q_0²))) q_v +
  (arccos(q_0)/‖q_v‖)(v_v - (⟪q_v, v_v⟫/‖q_v‖²) q_v)`. -/
theorem fderiv_quatLog_apply {q : ℍ} (hq : ‖q‖ = 1) (hre1 : -1 < q.re) (hre2 : q.re < 1)
    (v : ℍ) :
    fderiv ℝ quatLog q v =
      (-v.re / (‖quatVec q‖ * Real.sqrt (1 - q.re ^ 2))) • quatVec q +
        (Real.arccos q.re / ‖quatVec q‖) •
          (quatVec v - (⟪quatVec q, quatVec v⟫_ℝ / ‖quatVec q‖ ^ 2) • quatVec q) := by
  have hvec_sq : ‖quatVec q‖ ^ 2 = 1 - q.re ^ 2 := by
    have hsq := normSq_eq_re_sq_add_norm_quatVec_sq q
    rw [hq, one_pow] at hsq
    linarith
  have hvec_pos : 0 < ‖quatVec q‖ := by
    have : 0 < 1 - q.re ^ 2 := by nlinarith
    nlinarith [norm_nonneg (quatVec q)]
  have hvec_ne : quatVec q ≠ 0 := norm_ne_zero_iff.mp hvec_pos.ne'
  have hnorm_v : HasFDerivAt (fun x : ℍ ↦ ‖quatVec x‖)
      ((‖quatVec q‖⁻¹ • innerSL ℝ (quatVec q)).comp quatVecCLM) q :=
    (TauCeti.hasFDerivAt_norm_of_ne hvec_ne).comp q quatVecCLM.hasFDerivAt
  have harccos : HasFDerivAt (fun x : ℍ ↦ Real.arccos x.re)
      ((-(1 / Real.sqrt (1 - q.re ^ 2))) • quatReCLM) q :=
    (Real.hasDerivAt_arccos hre1.ne' hre2.ne).comp_hasFDerivAt q quatReCLM.hasFDerivAt
  have hinv_norm : HasFDerivAt (fun x : ℍ ↦ ‖quatVec x‖⁻¹)
      ((-(‖quatVec q‖ ^ 2)⁻¹) • ((‖quatVec q‖⁻¹ • innerSL ℝ (quatVec q)).comp quatVecCLM)) q :=
    (hasDerivAt_inv hvec_pos.ne').comp_hasFDerivAt q hnorm_v
  have hcoeff := harccos.mul hinv_norm
  have htot := hcoeff.smul quatVecCLM.hasFDerivAt
  have htot_eq : (((fun x : ℍ ↦ Real.arccos x.re) * fun x : ℍ ↦ ‖quatVec x‖⁻¹) •
      (quatVecCLM : ℍ → EuclideanSpace ℝ (Fin 3))) = quatLog := by
    ext x
    rfl
  rw [← htot_eq, htot.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Pi.mul_apply, div_eq_mul_inv, one_mul,
    innerSL_apply_apply, smul_eq_mul, quatReCLM, quatVecCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, smul_sub, smul_smul]
  have ht1 : ‖quatVec q‖⁻¹ * (-(Real.sqrt (1 - q.re ^ 2))⁻¹ * v.re) =
      -v.re * (‖quatVec q‖ * Real.sqrt (1 - q.re ^ 2))⁻¹ := by
    field_simp [hvec_pos.ne']
  have ht2 : Real.arccos q.re *
      (-(‖quatVec q‖ ^ 2)⁻¹ * (‖quatVec q‖⁻¹ * ⟪quatVec q, quatVec v⟫_ℝ)) =
      -(Real.arccos q.re * ‖quatVec q‖⁻¹ * (⟪quatVec q, quatVec v⟫_ℝ * (‖quatVec q‖ ^ 2)⁻¹)) := by
    field_simp [hvec_pos.ne']
  rw [mul_assoc ‖quatVec q‖⁻¹, mul_assoc (Real.arccos q.re), ht1, ht2, add_smul]
  simp only [neg_smul]
  abel

end QuatExpLogAndRetraction

section AttitudeGuidance

/-- Exact penalty function on unit quaternions (`eq:quat-penalty`):
`P(v, s') = ‖q⁻¹ * v‖₁ + max(0, s')`. -/
def quatPenalty (q : UnitQuaternion) (v : ℍ) (s' : ℝ) : ℝ :=
  (∑ i : Fin 3, |quatVec ((q : ℍ)⁻¹ * v) i|) + max 0 s'

theorem quatPenalty_nonneg (q : UnitQuaternion) (v : ℍ) (s' : ℝ) :
    0 ≤ quatPenalty q v s' := by
  unfold quatPenalty
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_left 0 s')

/-- Discretized attitude kinematic step `q_{i+1} = f(q_i, ω_i) := q_i * exp(τ ω_i)`
(Section V-A). -/
def attDynamics (τ : ℝ) (p : UnitQuaternion × EuclideanSpace ℝ (Fin 3)) : UnitQuaternion :=
  quatRetract p.1 (τ • p.2)

/-- Keep-out zone constraint function `s(q) = t_oᵀ (q * y_b * q⁻¹) - cos(θ_max)` (Section V-A). -/
def attKeepOut (t_o y_b : EuclideanSpace ℝ (Fin 3)) (θ_max : ℝ) (q : UnitQuaternion) : ℝ :=
  ⟪pureQuat t_o, quatRotate (pureQuat y_b) (q : ℍ)⟫_ℝ - Real.cos θ_max

/-- State differential of the attitude kinematics (`A_i^k(η_i) = η_i * exp(τ ω_i^k)`,
Section V-A). -/
def attLinDynState (τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) (η : ℍ) : ℍ :=
  η * quatExp (τ • ω)

/-- Control differential of the attitude kinematics
(`B_i^k(ξ_i) = τ q_i^k * d exp_{τ ω_i^k}(ξ_i)`, Section V-A). -/
def attLinDynControl (τ : ℝ) (q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  τ • ((q : ℍ) * fderiv ℝ quatExp (τ • ω) ξ)

/-- State differential of the keep-out constraint
(`S_i^k(η_i) = t_oᵀ (q_i^k * [(q_i^k)⁻¹ * η_i, y_b] * (q_i^k)⁻¹)`, Section V-A). -/
def attLinConState (t_o y_b : EuclideanSpace ℝ (Fin 3)) (q : UnitQuaternion) (η : ℍ) : ℝ :=
  ⟪pureQuat t_o, (q : ℍ) * quatCommutator ((q : ℍ)⁻¹ * η) (pureQuat y_b) * (q : ℍ)⁻¹⟫_ℝ

/-- Curvature operator for the unit quaternion retraction
(`D_i^k(v) = q_{i+1}^k * d log_{(q_{i+1}^k)⁻¹ * z_i^k}((q_{i+1}^k)⁻¹ * v)`, Section V-A). -/
def attCurvatureOp (q_next z : UnitQuaternion) (v : ℍ) : ℍ :=
  (q_next : ℍ) * pureQuat (fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ)) ((q_next : ℍ)⁻¹ * v))

/-- Exact match between `attLinDynState` and the ambient state derivative of `q ↦ q * exp(τ ω)`. -/
theorem fderiv_attDynamics_state (τ : ℝ) (q : UnitQuaternion)
    (ω : EuclideanSpace ℝ (Fin 3)) (η : ℍ) :
    fderiv ℝ (fun p : ℍ ↦ p * quatExp (τ • ω)) (q : ℍ) η = attLinDynState τ ω η := by
  have hd : HasFDerivAt (fun p : ℍ ↦ p * quatExp (τ • ω))
      ((ContinuousLinearMap.mul ℝ ℍ).flip (quatExp (τ • ω))) (q : ℍ) :=
    ((ContinuousLinearMap.mul ℝ ℍ).flip (quatExp (τ • ω))).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Exact match between `attLinDynControl` and the ambient control derivative of
`ω ↦ q * exp(τ ω)`. -/
theorem fderiv_attDynamics_control (τ : ℝ) (q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ (q : ℍ) * quatExp (τ • w)) ω ξ =
      attLinDynControl τ q ω ξ := by
  have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ τ • w)
      (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ω :=
    (hasFDerivAt_id ω).const_smul τ
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ quatExp (τ • w))
      ((fderiv ℝ quatExp (τ • ω)).comp
        (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) ω :=
    (differentiable_quatExp (τ • ω)).hasFDerivAt.comp ω hsmul
  have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (q : ℍ) * quatExp (τ • w))
      ((ContinuousLinearMap.mul ℝ ℍ (q : ℍ)).comp
        ((fderiv ℝ quatExp (τ • ω)).comp
          (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) ω :=
    (ContinuousLinearMap.mul ℝ ℍ (q : ℍ)).hasFDerivAt.comp ω hexp
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul, ContinuousLinearMap.mul_apply',
    attLinDynControl]

/-- Exact match between `attLinConState` and the ambient derivative of the keep-out constraint. -/
theorem fderiv_attKeepOut (t_o y_b : EuclideanSpace ℝ (Fin 3)) (θ_max : ℝ)
    (q : UnitQuaternion) (η : ℍ) :
    fderiv ℝ (fun p : ℍ ↦ ⟪pureQuat t_o, quatRotate (pureQuat y_b) p⟫_ℝ - Real.cos θ_max)
      (q : ℍ) η = attLinConState t_o y_b q η := by
  have hrot : DifferentiableAt ℝ (quatRotate (pureQuat y_b)) (q : ℍ) :=
    (hasFDerivAt_quatRotate (pureQuat y_b) (unitQuat_ne_zero q)).differentiableAt
  have hd : HasFDerivAt
      (fun p : ℍ ↦ ⟪pureQuat t_o, quatRotate (pureQuat y_b) p⟫_ℝ - Real.cos θ_max)
      ((innerSL ℝ (pureQuat t_o)).comp (fderiv ℝ (quatRotate (pureQuat y_b)) (q : ℍ))) (q : ℍ) :=
    ((innerSL ℝ (pureQuat t_o)).hasFDerivAt.comp (q : ℍ) hrot.hasFDerivAt).sub_const _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [fderiv_quatRotate_apply (pureQuat y_b) (unitQuat_ne_zero q) η]
  rfl

/-- Squared geodesic distance `d_g(q, q_d)² := ‖log(q⁻¹ * q_d)‖²` on `UnitQuaternion`
(Section V-A). -/
def attGeodesicDistSq (q q_d : UnitQuaternion) : ℝ :=
  ‖quatLog ((q : ℍ)⁻¹ * (q_d : ℍ))‖ ^ 2

/-- Attitude stage cost `φ(q, ω) = ½ ‖ω‖² + ½ d_g(q, q_d)²` (Section V-A). -/
def attStageCost (q_d q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * attGeodesicDistSq q q_d

/-- Attitude terminal cost `h(q) = ½ d_g(q, q_d)²` (Section V-A). -/
def attTerminalCost (q_d q : UnitQuaternion) : ℝ :=
  (1 / 2 : ℝ) * attGeodesicDistSq q q_d

/-- Riemannian gradient `∇h(q) = q * log(q_d⁻¹ * q) ∈ T_q Q` (Section V-A). -/
def attRiemannianGrad (q_d q : UnitQuaternion) : ℍ :=
  (q : ℍ) * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))

/-- Riemannian Hessian operator `∇²h(q)[v] = q * d log_{q_d⁻¹ * q}(q_d⁻¹ * v) ∈ T_q Q`
(Section V-A). -/
def attRiemannianHess (q_d q : UnitQuaternion) (v : ℍ) : ℍ :=
  (q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v))

theorem attRiemannianGrad_isTangent (q_d q : UnitQuaternion) :
    isUnitQuatTangent q (attRiemannianGrad q_d q) :=
  quatTangentLeftMul_isTangent q _

theorem attRiemannianHess_isTangent (q_d q : UnitQuaternion) (v : ℍ) :
    isUnitQuatTangent q (attRiemannianHess q_d q v) :=
  quatTangentLeftMul_isTangent q _

/-- **Concrete intended-domain non-vacuity witness**: an explicit non-degenerate constrained
attitude guidance configuration on `UnitQuaternion = S³ ⊂ H` where the initial state lies inside the
strongly geodesically convex domain `D = {q : d_g(q, q_d) < π/2}`, the keep-out cone constraint is
strictly satisfied, and the linearized keep-out differential `S_i^k` is nonzero. -/
theorem attitude_guidance_concrete_nonvacuity :
    let q₀ : UnitQuaternion := ⟨1, by simp⟩
    let q_d : UnitQuaternion := unitQuatExp ((Real.pi / 4) • EuclideanSpace.single 0 1)
    let y_b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let t_o : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let θ_max : ℝ := Real.pi / 6
    attGeodesicDistSq q₀ q_d < (Real.pi / 2) ^ 2 ∧
    attKeepOut t_o y_b θ_max q₀ ≤ 0 ∧
    attLinConState t_o y_b q₀ (pureQuat (EuclideanSpace.single 0 1)) ≠ 0 := by
  intro q₀ q_d y_b t_o θ_max
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm_ω : ‖(Real.pi / 4) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = Real.pi / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [attGeodesicDistSq, q₀, q_d, unitQuatExp]
    simp only [inv_one, one_mul]
    rw [quatLog_quatExp_of_lt_pi (by linarith [Real.pi_pos]), hnorm_ω]
    nlinarith [Real.pi_pos]
  · dsimp only [attKeepOut, quatRotate, q₀, y_b, t_o, θ_max]
    simp only [inv_one, one_mul, mul_one]
    have hinner0 : ⟪pureQuat (EuclideanSpace.single (1 : Fin 3) 1),
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1)⟫_ℝ = 0 := by
      rw [inner_pureQuat, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    rw [hinner0, Real.cos_pi_div_six]
    have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  · dsimp only [attLinConState, quatCommutator, q₀, y_b, t_o]
    simp only [inv_one, one_mul, mul_one]
    have hcomm : pureQuat (EuclideanSpace.single (0 : Fin 3) 1) *
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1) -
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1) *
        pureQuat (EuclideanSpace.single (0 : Fin 3) 1) =
        (-2 : ℝ) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1) := by
      (apply QuaternionAlgebra.ext <;> simp [pureQuat, EuclideanSpace.single, Fin.isValue]); ring
    rw [hcomm, inner_smul_right, inner_pureQuat, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]

end AttitudeGuidance

end
end

end Papers.arxiv_2503_12711

