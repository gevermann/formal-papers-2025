module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.Defs
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Conditional Gaussian Predictive Derivations for Bayesian Linear Readout

This module formalizes the Bayesian linear regression derivations of Section 2 (`\label{model}`)
of Fisher and Marzouk (`arXiv:2501.11773v1`), *Can Bayesian Neural Networks Make Confident
Predictions?*:

* **Matrix push-through and Woodbury identities**: equivalence between sample-space
  (`K_n = p⁻¹ X_Lᵀ X_L + γ² I_n`) and feature-space (`K_p = p⁻¹ X_L X_Lᵀ + γ² I_p`)
  regularized inverses via `PaperLib.LinearAlgebra.Matrix.Woodbury`, yielding the dual
  weight-space form of `condPredMean` and the Schur complement form of `condPredVar`.
* **Exact generative-model derivation of Eqs. (6) and (8)**: constructing the joint Gaussian
  covariance `jointDataPredCov` of `(ỹ, Y)` given `Θ` under `w ~ 𝒩(0, p⁻¹ I_p)` and independent
  observation noise `𝒩(0, γ²)`, showing that its `Y`-marginal has density `marginalLikelihood`
  (Eq. (8)) and its Gaussian conditional law `EuclideanSpace.gaussianCondKernel` reproduces
  `condPredMeasure` (Eq. (6)), matching the weight-space posterior
  `w | X_1, Y, Θ^(j) ~ 𝒩(p⁻¹ K_p⁻¹ X_L Y, γ² p⁻¹ K_p⁻¹)`.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_11773

/-! ### Matrix Push-Through and Woodbury Identities -/

/-- Intertwining identity `K_p X_L = X_L K_n` between feature-space and sample-space regularized
Gram matrices. -/
theorem gramKernelP_mul_eq_mul_gramKernelN {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    gramKernelP p γ X_L * X_L = X_L * gramKernelN p γ X_L := by
  rw [gramKernelP_def, gramKernelN_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- Push-through identity `X_L K_n⁻¹ = K_p⁻¹ X_L` for `γ ≠ 0`. -/
theorem mul_gramKernelN_inv_eq_gramKernelP_inv_mul {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    X_L * (gramKernelN p γ X_L)⁻¹ = (gramKernelP p γ X_L)⁻¹ * X_L := by
  have hP : IsUnit (gramKernelP p γ X_L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (gramKernelP_posDef p hγ X_L).isUnit
  have hN : IsUnit (gramKernelN p γ X_L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (gramKernelN_posDef p hγ X_L).isUnit
  calc X_L * (gramKernelN p γ X_L)⁻¹
      = (1 : Matrix (Fin p) (Fin p) ℝ) * (X_L * (gramKernelN p γ X_L)⁻¹) := by
          rw [Matrix.one_mul]
    _ = ((gramKernelP p γ X_L)⁻¹ * gramKernelP p γ X_L) * (X_L * (gramKernelN p γ X_L)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hP]
    _ = (gramKernelP p γ X_L)⁻¹ * ((gramKernelP p γ X_L * X_L) * (gramKernelN p γ X_L)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (gramKernelP p γ X_L)⁻¹ * ((X_L * gramKernelN p γ X_L) * (gramKernelN p γ X_L)⁻¹) := by
          rw [gramKernelP_mul_eq_mul_gramKernelN]
    _ = (gramKernelP p γ X_L)⁻¹ * (X_L * (gramKernelN p γ X_L * (gramKernelN p γ X_L)⁻¹)) := by
          simp only [Matrix.mul_assoc]
    _ = (gramKernelP p γ X_L)⁻¹ * X_L := by
          rw [Matrix.mul_nonsing_inv _ hN, Matrix.mul_one]

/-- Sherman–Morrison–Woodbury identity `γ² K_p⁻¹ = I_p - p⁻¹ X_L K_n⁻¹ X_Lᵀ`. -/
theorem smul_gramKernelP_inv_eq_sub {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    γ ^ 2 • (gramKernelP p γ X_L)⁻¹ =
      1 - (p : ℝ)⁻¹ • (X_L * (gramKernelN p γ X_L)⁻¹ * X_Lᵀ) := by
  have hg2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hP : (γ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hg2
  have hw := hP.woodbury_inv_add_div_smul_self_mul_conjTranspose one_pos
    (inv_nonneg.mpr (Nat.cast_nonneg p)) X_L
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hw
  have hP_inv : (γ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (γ ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul, hg2.ne']
  rw [hP_inv] at hw
  have hK : γ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + (p : ℝ)⁻¹ • (X_L * X_Lᵀ) =
      gramKernelP p γ X_L := by
    rw [gramKernelP_def, add_comm]
  have hcap : (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (p : ℝ)⁻¹ • (X_Lᵀ * ((γ ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) * X_L) =
      (γ ^ 2)⁻¹ • gramKernelN p γ X_L := by
    rw [one_smul, gramKernelN_def, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hg2.ne', one_smul, add_comm]
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  have hcap_inv : ((γ ^ 2)⁻¹ • gramKernelN p γ X_L)⁻¹ = γ ^ 2 • (gramKernelN p γ X_L)⁻¹ := by
    have hN : IsUnit (gramKernelN p γ X_L).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (gramKernelN_posDef p hγ X_L).isUnit
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hN, smul_smul,
      inv_mul_cancel₀ hg2.ne', one_smul]
  rw [hK, hcap, hcap_inv] at hw
  rw [hw, smul_sub, smul_smul, mul_inv_cancel₀ hg2.ne', one_smul]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp [hg2.ne']

/-- Dual feature-space representation `p⁻¹ x̃_Lᵀ K_p⁻¹ X_L Y` of the conditional posterior
predictive mean. -/
theorem condPredMean_eq_featureSpace {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    condPredMean p γ X_L Y x_tilde =
      (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ (X_L *ᵥ Y))) := by
  rw [condPredMean_def, Matrix.mulVec_mulVec,
    mul_gramKernelN_inv_eq_gramKernelP_inv_mul p hγ, ← Matrix.mulVec_mulVec]

/-- Dual Schur-complement representation
`(p⁻¹ x̃_Lᵀ x̃_L + γ²) - (p⁻¹ X_Lᵀ x̃_L)ᵀ K_n⁻¹ (p⁻¹ X_Lᵀ x̃_L)` of the conditional posterior
predictive variance. -/
theorem condPredVar_eq_schurComplement {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    condPredVar p γ X_L x_tilde =
      (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde) + γ ^ 2 -
        (p : ℝ)⁻¹ ^ 2 * ((X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde))) := by
  rw [condPredVar_def]
  have h1 :
      γ ^ 2 * (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((gramKernelP p γ X_L)⁻¹ *ᵥ x_tilde)) =
        (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ ((γ ^ 2 • (gramKernelP p γ X_L)⁻¹) *ᵥ x_tilde)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hdot :
      x_tilde ⬝ᵥ (X_L *ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde))) =
        (X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde)) := by
    rw [Matrix.dotProduct_mulVec x_tilde X_L, Matrix.mulVec_transpose X_L x_tilde]
  rw [h1, smul_gramKernelP_inv_eq_sub p hγ X_L, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdot]
  ring

/-! ### Exact Generative-Model Derivation of Conditional Predictive and Marginal Laws -/

/-- Joint Gaussian covariance matrix of `(ỹ, Y) ∈ ℝ × ℝ^n` given interior features `(x̃_L, X_L)`
under `w ~ 𝒩(0, p⁻¹ I_p)` and independent observation noise `ε̃, ε^{(i)} ~ 𝒩(0, γ²)`. -/
def jointDataPredCov {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit => (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde) + γ ^ 2)
    (Matrix.of fun (_ : Unit) (i : Fin n) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i)
    (Matrix.of fun (i : Fin n) (_ : Unit) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i)
    (gramKernelN p γ X_L)

theorem jointDataPredCov_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) :
    jointDataPredCov p γ X_L x_tilde =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit => (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde) + γ ^ 2)
        (Matrix.of fun (_ : Unit) (i : Fin n) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i)
        (Matrix.of fun (i : Fin n) (_ : Unit) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i)
        (gramKernelN p γ X_L) := (rfl)

@[simp]
theorem jointDataPredCov_submatrix_inl_inl {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inl =
      Matrix.of fun _ _ : Unit => (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde) + γ ^ 2 := (rfl)

@[simp]
theorem jointDataPredCov_submatrix_inl_inr {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr =
      Matrix.of fun (_ : Unit) (i : Fin n) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i := (rfl)

@[simp]
theorem jointDataPredCov_submatrix_inr_inl {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inl =
      Matrix.of fun (i : Fin n) (_ : Unit) => (p : ℝ)⁻¹ * (X_Lᵀ *ᵥ x_tilde) i := (rfl)

@[simp]
theorem jointDataPredCov_submatrix_inr_inr {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inr = gramKernelN p γ X_L := (rfl)

/-- Linear observation operator mapping `(w, ε̃, ε) ∈ ℝ^p × ℝ × ℝ^n` to
`(wᵀ x̃_L + ε̃, X_Lᵀ w + ε) ∈ ℝ × ℝ^n`. -/
def genDesignMatrix {n p : ℕ} (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) : Matrix (Unit ⊕ Fin n) (Fin p ⊕ (Unit ⊕ Fin n)) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl (), Sum.inl r => x_tilde r
    | Sum.inl (), Sum.inr (Sum.inl ()) => 1
    | Sum.inl (), Sum.inr (Sum.inr _) => 0
    | Sum.inr i, Sum.inl r => X_L r i
    | Sum.inr _, Sum.inr (Sum.inl ()) => 0
    | Sum.inr i, Sum.inr (Sum.inr j) => if i = j then 1 else 0

theorem genDesignMatrix_def {n p : ℕ} (X_L : Matrix (Fin p) (Fin n) ℝ)
    (x_tilde : Fin p → ℝ) :
    genDesignMatrix X_L x_tilde =
      Matrix.of fun a b =>
        match a, b with
        | Sum.inl (), Sum.inl r => x_tilde r
        | Sum.inl (), Sum.inr (Sum.inl ()) => 1
        | Sum.inl (), Sum.inr (Sum.inr _) => 0
        | Sum.inr i, Sum.inl r => X_L r i
        | Sum.inr _, Sum.inr (Sum.inl ()) => 0
        | Sum.inr i, Sum.inr (Sum.inr j) => if i = j then 1 else 0 := (rfl)

/-- Block-diagonal prior covariance `(p⁻¹ I_p) ⊕ (γ² I_{1+n})` of `(w, ε̃, ε)`. -/
def priorNoiseCov (n p : ℕ) (γ : ℝ) :
    Matrix (Fin p ⊕ (Unit ⊕ Fin n)) (Fin p ⊕ (Unit ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks
    ((p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
    0
    0
    (γ ^ 2 • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ))

theorem priorNoiseCov_def (n p : ℕ) (γ : ℝ) :
    priorNoiseCov n p γ =
      Matrix.fromBlocks
        ((p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
        0
        0
        (γ ^ 2 • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)) := (rfl)

theorem priorNoiseCov_posSemidef (n p : ℕ) (γ : ℝ) :
    (priorNoiseCov n p γ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    rcases a with r | x <;> rcases b with s | y <;>
      simp [priorNoiseCov_def, Matrix.one_apply, eq_comm]
  · suffices h :
        0 ≤ ∑ r : Fin p, v (Sum.inl r) * ((p : ℝ)⁻¹ * v (Sum.inl r)) +
          (v (Sum.inr (Sum.inl ())) * (γ ^ 2 * v (Sum.inr (Sum.inl ()))) +
            ∑ i : Fin n, v (Sum.inr (Sum.inr i)) * (γ ^ 2 * v (Sum.inr (Sum.inr i)))) by
      simpa [priorNoiseCov_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.one_apply] using h
    refine add_nonneg ?_ (add_nonneg ?_ ?_)
    · refine Finset.sum_nonneg fun r _ => ?_
      have hsq : 0 ≤ (p : ℝ)⁻¹ * v (Sum.inl r) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (sq_nonneg _)
      linarith [show v (Sum.inl r) * ((p : ℝ)⁻¹ * v (Sum.inl r)) =
        (p : ℝ)⁻¹ * v (Sum.inl r) ^ 2 by ring]
    · have hsq : 0 ≤ γ ^ 2 * v (Sum.inr (Sum.inl ())) ^ 2 :=
        mul_nonneg (sq_nonneg γ) (sq_nonneg _)
      linarith [show v (Sum.inr (Sum.inl ())) * (γ ^ 2 * v (Sum.inr (Sum.inl ()))) =
        γ ^ 2 * v (Sum.inr (Sum.inl ())) ^ 2 by ring]
    · refine Finset.sum_nonneg fun i _ => ?_
      have hsq : 0 ≤ γ ^ 2 * v (Sum.inr (Sum.inr i)) ^ 2 :=
        mul_nonneg (sq_nonneg γ) (sq_nonneg _)
      linarith [show v (Sum.inr (Sum.inr i)) * (γ ^ 2 * v (Sum.inr (Sum.inr i))) =
        γ ^ 2 * v (Sum.inr (Sum.inr i)) ^ 2 by ring]

private theorem genDesignMatrix_mul_priorNoiseCov_mul_transpose {n p : ℕ} (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    genDesignMatrix X_L x_tilde * priorNoiseCov n p γ * (genDesignMatrix X_L x_tilde)ᵀ =
      jointDataPredCov p γ X_L x_tilde := by
  ext a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · suffices h :
        ∑ r : Fin p, x_tilde r * (p : ℝ)⁻¹ * x_tilde r =
          (p : ℝ)⁻¹ * ∑ r : Fin p, x_tilde r * x_tilde r by
      simpa [genDesignMatrix_def, priorNoiseCov_def, jointDataPredCov_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, dotProduct] using h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · suffices h :
        ∑ r : Fin p, x_tilde r * (p : ℝ)⁻¹ * X_L r j =
          (p : ℝ)⁻¹ * ∑ r : Fin p, X_L r j * x_tilde r by
      simpa [genDesignMatrix_def, priorNoiseCov_def, jointDataPredCov_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, Matrix.mulVec, dotProduct] using h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · suffices h :
        ∑ r : Fin p, X_L r i * (p : ℝ)⁻¹ * x_tilde r =
          (p : ℝ)⁻¹ * ∑ r : Fin p, X_L r i * x_tilde r by
      simpa [genDesignMatrix_def, priorNoiseCov_def, jointDataPredCov_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, Matrix.mulVec, dotProduct] using h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · suffices h :
        ∑ r : Fin p, X_L r i * (p : ℝ)⁻¹ * X_L r j + (if j = i then γ ^ 2 else 0) =
          (p : ℝ)⁻¹ * ∑ r : Fin p, X_L r i * X_L r j + (if i = j then γ ^ 2 else 0) by
      simpa [genDesignMatrix_def, priorNoiseCov_def, jointDataPredCov_def, gramKernelN_def,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    simp only [eq_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring

theorem jointDataPredCov_posSemidef {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).PosSemidef := by
  rw [← genDesignMatrix_mul_priorNoiseCov_mul_transpose γ X_L x_tilde]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (priorNoiseCov_posSemidef n p γ).mul_mul_conjTranspose_same (genDesignMatrix X_L x_tilde)

theorem jointDataPredCov_posDef {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).PosDef := by
  have hsemidef := jointDataPredCov_posSemidef p γ X_L x_tilde
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsemidef.isHermitian, fun v hv => ?_⟩
  rw [← genDesignMatrix_mul_priorNoiseCov_mul_transpose γ X_L x_tilde,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    star_trivial, Matrix.dotProduct_mulVec v (genDesignMatrix X_L x_tilde),
    ← Matrix.mulVec_transpose (genDesignMatrix X_L x_tilde) v]
  set u := (genDesignMatrix X_L x_tilde)ᵀ *ᵥ v
  have hquad :
      u ⬝ᵥ (priorNoiseCov n p γ *ᵥ u) =
        (p : ℝ)⁻¹ * ∑ r : Fin p, u (Sum.inl r) ^ 2 +
          γ ^ 2 * (u (Sum.inr (Sum.inl ())) ^ 2 + ∑ i : Fin n, u (Sum.inr (Sum.inr i)) ^ 2) := by
    suffices h :
        ∑ r : Fin p, u (Sum.inl r) * ((p : ℝ)⁻¹ * u (Sum.inl r)) +
          (u (Sum.inr (Sum.inl ())) * (γ ^ 2 * u (Sum.inr (Sum.inl ()))) +
            ∑ i : Fin n, u (Sum.inr (Sum.inr i)) * (γ ^ 2 * u (Sum.inr (Sum.inr i)))) =
          (p : ℝ)⁻¹ * ∑ r : Fin p, u (Sum.inl r) ^ 2 +
            γ ^ 2 * (u (Sum.inr (Sum.inl ())) ^ 2 +
              ∑ i : Fin n, u (Sum.inr (Sum.inr i)) ^ 2) by
      simpa [priorNoiseCov_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.one_apply] using h
    rw [Finset.mul_sum, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => by ring
    · congr 1
      · ring
      · refine Finset.sum_congr rfl fun _ _ => by ring
  have hu_inl : u (Sum.inr (Sum.inl ())) = v (Sum.inl ()) := by
    simp [u, genDesignMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hu_inr : ∀ i : Fin n, u (Sum.inr (Sum.inr i)) = v (Sum.inr i) := by
    intro i
    simp [u, genDesignMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hquad, hu_inl]
  simp_rw [hu_inr]
  have h1 : 0 ≤ (p : ℝ)⁻¹ * ∑ r : Fin p, u (Sum.inl r) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv_sq : 0 < v (Sum.inl ()) ^ 2 + ∑ i : Fin n, v (Sum.inr i) ^ 2 := by
    have hnonneg : 0 ≤ v (Sum.inl ()) ^ 2 + ∑ i : Fin n, v (Sum.inr i) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine lt_of_le_of_ne hnonneg fun heq => hv (funext fun x => ?_)
    have hzero := heq.symm
    rcases x with ⟨⟩ | i
    · have h0 : v (Sum.inl ()) ^ 2 = 0 :=
        le_antisymm (hzero ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    · have hsum0 : ∑ j : Fin n, v (Sum.inr j) ^ 2 = 0 :=
        le_antisymm (hzero ▸ le_add_of_nonneg_left (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hi0 : v (Sum.inr i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi0
  have h2 : 0 < γ ^ 2 * (v (Sum.inl ()) ^ 2 + ∑ i : Fin n, v (Sum.inr i) ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hγ) hv_sq
  linarith

/-- Pushing forward independent `w ~ 𝒩(0, p⁻¹ I_p)` and observation noise `ε̃, ε ~ 𝒩(0, γ²)`
through the generative model yields `multivariateGaussian 0 (jointDataPredCov p γ X_L x_tilde)`. -/
theorem map_genDesign_priorNoise_eq_jointDataPred {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p ⊕ (Unit ⊕ Fin n)))
      (priorNoiseCov n p γ)).map (genDesignMatrix X_L x_tilde).toEuclideanLin =
      multivariateGaussian 0 (jointDataPredCov p γ X_L x_tilde) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p ⊕ (Unit ⊕ Fin n)))
    (priorNoiseCov_posSemidef n p γ) (genDesignMatrix X_L x_tilde) 0
  simpa [genDesignMatrix_mul_priorNoiseCov_mul_transpose] using h

/-- Marginal distribution of the training targets `Y` under `jointDataPredCov` is
`multivariateGaussian 0 (gramKernelN p γ X_L)`. -/
theorem map_snd_jointDataPred_eq_marginal {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (multivariateGaussian 0 (jointDataPredCov p γ X_L x_tilde)).map
      (fun z => WithLp.toLp 2 fun i : Fin n => z (Sum.inr i)) =
      multivariateGaussian 0 (gramKernelN p γ X_L) := by
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Unit ⊕ Fin n))
    (jointDataPredCov_posSemidef p γ X_L x_tilde) (Sum.inr : Fin n → Unit ⊕ Fin n)
  exact h

/-- Marginal distribution of `Y` under `jointDataPredCov` has Lebesgue density
`marginalLikelihood p γ X_L`. -/
theorem map_snd_jointDataPred_eq_withDensity {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (multivariateGaussian 0 (jointDataPredCov p γ X_L x_tilde)).map
      (fun z => WithLp.toLp 2 fun i : Fin n => z (Sum.inr i)) =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (marginalLikelihood p γ X_L y.ofLp) := by
  rw [map_snd_jointDataPred_eq_marginal,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (gramKernelN_posDef p hγ X_L) 0]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def, marginalLikelihood_def]

/-- Conditional Gaussian mean of `ỹ` given `Y` under `jointDataPredCov` equals
`condPredMean p γ X_L Y x_tilde`. -/
theorem gaussianCondMean_jointDataPred {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    ((0 : EuclideanSpace ℝ (Unit ⊕ Fin n)).gaussianCondMean
      (jointDataPredCov p γ X_L x_tilde) (WithLp.toLp 2 Y)) () =
      condPredMean p γ X_L Y x_tilde := by
  have hS₂₂ : ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inr).PosDef := by
    simpa using gramKernelN_posDef p hγ X_L
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂]
  have hrow :
      ((((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr) *
        (gramKernelN p γ X_L)⁻¹) *ᵥ Y) () =
        ((p : ℝ)⁻¹ • (X_Lᵀ *ᵥ x_tilde)) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y) := by
    rw [← Matrix.mulVec_mulVec]
    simp [jointDataPredCov_def, Matrix.mulVec, dotProduct]
  have hdot :
      (X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y) =
        x_tilde ⬝ᵥ (X_L *ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y)) := by
    rw [Matrix.dotProduct_mulVec x_tilde X_L, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
  calc (((EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ Fin n))).1 +
          ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr *
            ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (WithLp.toLp 2 Y -
              (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ Fin n))).2))) ()
      = ((((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr) *
          (gramKernelN p γ X_L)⁻¹) *ᵥ Y) () := by
          simp
    _ = ((p : ℝ)⁻¹ • (X_Lᵀ *ᵥ x_tilde)) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y) := hrow
    _ = (p : ℝ)⁻¹ * ((X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y)) := by
          rw [smul_dotProduct, smul_eq_mul]
    _ = (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ (X_L *ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y))) := by
          rw [hdot]
    _ = condPredMean p γ X_L Y x_tilde := (condPredMean_def p γ X_L Y x_tilde).symm

/-- Conditional Gaussian variance of `ỹ` given `Y` under `jointDataPredCov` equals
`condPredVar p γ X_L x_tilde`. -/
theorem gaussianCondCov_jointDataPred {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    (jointDataPredCov p γ X_L x_tilde).gaussianCondCov () () =
      condPredVar p γ X_L x_tilde := by
  have hS₂₂ : ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inr).PosDef := by
    simpa using gramKernelN_posDef p hγ X_L
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, condPredVar_eq_schurComplement p hγ X_L x_tilde]
  have hquad :
      ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr *
        (gramKernelN p γ X_L)⁻¹ *
        (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inl) () () =
        (p : ℝ)⁻¹ ^ 2 * ((X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde))) := by
    have hmul :
        ((jointDataPredCov p γ X_L x_tilde).submatrix Sum.inl Sum.inr *
          (gramKernelN p γ X_L)⁻¹ *
          (jointDataPredCov p γ X_L x_tilde).submatrix Sum.inr Sum.inl) () () =
          ((p : ℝ)⁻¹ • (X_Lᵀ *ᵥ x_tilde)) ⬝ᵥ
            ((gramKernelN p γ X_L)⁻¹ *ᵥ ((p : ℝ)⁻¹ • (X_Lᵀ *ᵥ x_tilde))) := by
      rw [Matrix.mul_assoc]
      simp [jointDataPredCov_def, Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [hmul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Matrix.sub_apply, jointDataPredCov_submatrix_inl_inl,
    jointDataPredCov_submatrix_inr_inr, Matrix.of_apply, hquad]

/-- Pushing forward the Gaussian conditional kernel `gaussianCondKernel 0 (jointDataPredCov ...) Y`
to `ℝ` yields `condPredMeasure p γ X_L Y x_tilde`. -/
theorem map_gaussianCondKernel_jointDataPred {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    ((0 : EuclideanSpace ℝ (Unit ⊕ Fin n)).gaussianCondKernel
      (jointDataPredCov p γ X_L x_tilde) (WithLp.toLp 2 Y)).map
      (fun z : EuclideanSpace ℝ Unit => z ()) =
      condPredMeasure p γ X_L Y x_tilde := by
  rw [EuclideanSpace.gaussianCondKernel_apply]
  have hcov : ((jointDataPredCov p γ X_L x_tilde).gaussianCondCov).PosSemidef :=
    (jointDataPredCov_posSemidef p γ X_L x_tilde).gaussianCondCov
  rw [(measurePreserving_eval_multivariateGaussian hcov (i := ())).map_eq,
    gaussianCondMean_jointDataPred p hγ X_L Y x_tilde,
    gaussianCondCov_jointDataPred p hγ X_L x_tilde,
    condPredMeasure_def]

/-- Posterior mean `w_post = p⁻¹ K_p⁻¹ X_L Y` of the final-layer weights `w` given `(X_1, Y, Θ)`. -/
def weightPosteriorMean {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) : Fin p → ℝ :=
  (p : ℝ)⁻¹ • ((gramKernelP p γ X_L)⁻¹ *ᵥ (X_L *ᵥ Y))

theorem weightPosteriorMean_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    weightPosteriorMean p γ X_L Y = (p : ℝ)⁻¹ • ((gramKernelP p γ X_L)⁻¹ *ᵥ (X_L *ᵥ Y)) := (rfl)

/-- Posterior covariance `Σ_post = γ² p⁻¹ K_p⁻¹` of the final-layer weights `w` given `(X_1, Θ)`. -/
def weightPosteriorCov {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (γ ^ 2 * (p : ℝ)⁻¹) • (gramKernelP p γ X_L)⁻¹

theorem weightPosteriorCov_def {n : ℕ} (p : ℕ) (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    weightPosteriorCov p γ X_L = (γ ^ 2 * (p : ℝ)⁻¹) • (gramKernelP p γ X_L)⁻¹ := (rfl)

theorem weightPosteriorCov_posSemidef {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) : (weightPosteriorCov p γ X_L).PosSemidef := by
  rw [weightPosteriorCov_def]
  exact (gramKernelP_posDef p hγ X_L).posSemidef.inv.smul
    (mul_nonneg (sq_nonneg γ) (inv_nonneg.mpr (Nat.cast_nonneg p)))

/-- Integrating out `w ~ 𝒩(weightPosteriorMean, weightPosteriorCov)` and independent observation
noise `ε̃ ~ 𝒩(0, γ²)` along `(w, ε̃) ↦ wᵀ x̃_L + ε̃` yields `condPredMeasure p γ X_L Y x_tilde`. -/
theorem map_weightPosterior_pred_eq_condPredMeasure {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) (x_tilde : Fin p → ℝ) :
    let mPost : EuclideanSpace ℝ (Fin p ⊕ Unit) :=
      WithLp.toLp 2 (Sum.elim (weightPosteriorMean p γ X_L Y) (fun _ => 0))
    let SPost : Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
      Matrix.fromBlocks (weightPosteriorCov p γ X_L) 0 0
        (Matrix.of fun _ _ : Unit => γ ^ 2)
    (multivariateGaussian mPost SPost).map
      (fun z : EuclideanSpace ℝ (Fin p ⊕ Unit) =>
        (fun r : Fin p => z (Sum.inl r)) ⬝ᵥ x_tilde + z (Sum.inr ())) =
      condPredMeasure p γ X_L Y x_tilde := by
  intro mPost SPost
  have hSPost : SPost.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      rcases a with r | ⟨⟩ <;> rcases b with s | ⟨⟩
      · simp only [SPost, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, star_trivial]
        exact (weightPosteriorCov_posSemidef p hγ X_L).isHermitian.apply r s
      · simp [SPost]
      · simp [SPost]
      · simp [SPost]
    · have hw : 0 ≤ (fun r => v (Sum.inl r)) ⬝ᵥ
          ((weightPosteriorCov p γ X_L) *ᵥ (fun r => v (Sum.inl r))) := by
        simpa using (weightPosteriorCov_posSemidef p hγ X_L).dotProduct_mulVec_nonneg _
      simp only [SPost, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, star_trivial,
        Fintype.sum_unique] at hw ⊢
      refine add_nonneg hw ?_
      have hsq : 0 ≤ γ ^ 2 * v (Sum.inr ()) ^ 2 := mul_nonneg (sq_nonneg γ) (sq_nonneg _)
      linarith [show v (Sum.inr ()) * (γ ^ 2 * v (Sum.inr ())) =
        γ ^ 2 * v (Sum.inr ()) ^ 2 by ring]
  let L : Matrix Unit (Fin p ⊕ Unit) ℝ :=
    Matrix.of fun (_ : Unit) => Sum.elim x_tilde (fun _ : Unit => (1 : ℝ))
  have hL_apply :
      (fun z : EuclideanSpace ℝ (Fin p ⊕ Unit) =>
        (fun r : Fin p => z (Sum.inl r)) ⬝ᵥ x_tilde + z (Sum.inr ())) =
        (fun y : EuclideanSpace ℝ Unit => y ()) ∘ (fun z => L.toEuclideanLin z + 0) := by
    funext z
    simp [L, Matrix.mulVec, Fintype.sum_sum_type, dotProduct, mul_comm]
  have hLSL_posSemidef : (L * SPost * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSPost.mul_mul_conjTranspose_same L
  have hmean : (L.toEuclideanLin mPost + 0) () = condPredMean p γ X_L Y x_tilde := by
    have hL_mPost : (L.toEuclideanLin mPost + 0) () =
        x_tilde ⬝ᵥ weightPosteriorMean p γ X_L Y := by
      simp [L, mPost, Matrix.mulVec, Fintype.sum_sum_type, dotProduct, mul_comm]
    rw [hL_mPost, weightPosteriorMean_def, dotProduct_smul, smul_eq_mul,
      condPredMean_eq_featureSpace p hγ X_L Y x_tilde]
  have hvar : (L * SPost * Lᵀ) () () = condPredVar p γ X_L x_tilde := by
    have hLSL : (L * SPost * Lᵀ) () () =
        γ ^ 2 + x_tilde ⬝ᵥ (weightPosteriorCov p γ X_L *ᵥ x_tilde) := by
      rw [Matrix.mul_assoc]
      simp [L, SPost, Matrix.mul_apply, Fintype.sum_sum_type, dotProduct, Matrix.mulVec, add_comm,
        Function.swap]
    rw [hLSL, weightPosteriorCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      condPredVar_def]
  rw [hL_apply, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian mPost hSPost L 0,
    (measurePreserving_eval_multivariateGaussian hLSL_posSemidef (i := ())).map_eq,
    hmean, hvar, condPredMeasure_def]

end Papers.arxiv_2501_11773
