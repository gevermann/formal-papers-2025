module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Aritra Mitra, Robert W. Heath,
   "Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
   under Markovian Sampling", arXiv:2504.11645 (v1), https://arxiv.org/abs/2504.11645v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2504_11645.Defs

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Asymptotic Heterogeneity Bias of Vanilla `Local SA`

Formalization of Section 2.2 motivation and the Appendix A proof of Proposition 1 for Feng Zhu,
Robert W. Heath Jr., and Aritra Mitra, *"Achieving Tighter
Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian Sampling"*,
`arXiv:2504.11645v1`, under standard Lean axioms.

Even in the noiseless affine linear stochastic approximation regime with $H = 2$ local steps per
communication round and constant step-size $\eta$, client heterogeneity ($\theta_i^\star \ne
\theta^\star$) induces a non-vanishing asymptotic bias $\lim_{t \to \infty} (\bar\theta^{(t)} -
\theta^\star) = \eta v$.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `mulVec_localAffineRoot`, `affineLocalOp_localAffineRoot`, `mulVec_globalAffineRoot`,
    `sum_affineLocalOp_globalAffineRoot`: affine operator root identities.
  * `vanillaLocalStep_succ_sub_ofLp`, `vanillaLocalStep_two_sub_ofLp`,
    `vanillaGlobal_two_sub_step_ofLp`, `avg_two_add_smul_mulVec_root_diff`, `avg_one_add_smul_sq`,
    `vanillaGlobal_two_error_succ_ofLp`, `vanillaGlobal_two_error_ofLp`: local and server-averaged
    error recursions (`\label{eqn::onestep_prop1}`, `\label{eqn::propeq1}`–`\label{eqn::LS}`).
  * `isUnit_one_sub_of_isSchurStable`, `tendsto_geom_sum_of_isSchurStable`,
    `isUnit_two_avgMatrix_add_smul_avgSqMatrix`, `inv_one_sub_transition_eq`, `prop_hetbias`,
    `hetBiasVec_eq_zero_of_localAffineRoot_eq`, `exists_heterogeneous_localSA_nonvanishing_bias`:
    Proposition 1, homogeneous case, and non-vanishing bias witness.

## Source correspondence

`arxiv_v1.tex`:
* Section 2.2, Proposition 1, `\label{prop:hetbias}` (L299–314): `prop_hetbias`,
  `isUnit_two_avgMatrix_add_smul_avgSqMatrix`, `hetBiasVec_eq_zero_of_localAffineRoot_eq`,
  `exists_heterogeneous_localSA_nonvanishing_bias`.
* Appendix A, `\label{eqn::LS}` (L783–847):
  `mulVec_localAffineRoot`, `mulVec_globalAffineRoot`, `vanillaLocalStep_succ_sub_ofLp`,
  `vanillaLocalStep_two_sub_ofLp`, `vanillaGlobal_two_sub_step_ofLp`,
  `avg_two_add_smul_mulVec_root_diff`, `avg_one_add_smul_sq`, `vanillaGlobal_two_error_succ_ofLp`,
  `vanillaGlobal_two_error_ofLp`, `tendsto_geom_sum_of_isSchurStable`, `inv_one_sub_transition_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix Topology
open Filter Finset

/-! ### 1. Local and global affine operator roots and local error recursion (L793–809) -/

section LocalRecursion

variable {d M : ℕ}

private lemma isUnit_and_inv_eq_of_mul_eq_one {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1) :
    IsUnit A ∧ A⁻¹ = B := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hu_det : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  refine ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hu_det, ?_⟩
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul A hu_det, Matrix.one_mul]

/-- If $\bar A_i$ is invertible, the local root $\theta_i^\star = \bar A_i^{-1} \bar b_i$ satisfies
$\bar A_i \theta_i^\star = \bar b_i$. -/
theorem mulVec_localAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) {i : Fin M} (hAi : IsUnit (barA i)) :
    barA i *ᵥ (localAffineRoot barA barB i).ofLp = (barB i).ofLp := by
  have hdet : IsUnit (barA i).det := (Matrix.isUnit_iff_isUnit_det (barA i)).mp hAi
  rw [localAffineRoot_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (barA i) hdet, Matrix.one_mulVec]

/-- If $\bar A_i$ is invertible, $\theta_i^\star = \bar A_i^{-1} \bar b_i$ is a root of the affine
local operator $\bar G_i(\theta) = \bar A_i \theta - \bar b_i$. -/
theorem affineLocalOp_localAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) {i : Fin M} (hAi : IsUnit (barA i)) :
    affineLocalOp barA barB i (localAffineRoot barA barB i) = 0 := by
  rw [affineLocalOp_apply, mulVec_localAffineRoot barA barB hAi, sub_self, WithLp.toLp_zero]

/-- If the average matrix $\bar A$ is invertible, the global root $\theta^\star = \bar A^{-1}\bar b$
satisfies $\bar A \theta^\star = \bar b$. -/
theorem mulVec_globalAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (hAbar : IsUnit (avgMatrix barA)) :
    avgMatrix barA *ᵥ (globalAffineRoot barA barB).ofLp = (avgVec barB).ofLp := by
  have hdet : IsUnit (avgMatrix barA).det :=
    (Matrix.isUnit_iff_isUnit_det (avgMatrix barA)).mp hAbar
  rw [globalAffineRoot_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (avgMatrix barA) hdet, Matrix.one_mulVec]

/-- If $\bar A$ is invertible, $\theta^\star = \bar A^{-1} \bar b$ is a root of the averaged affine
operator $\frac{1}{M} \sum_{i \in [M]} \bar G_i(\theta)$. -/
theorem sum_affineLocalOp_globalAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (hAbar : IsUnit (avgMatrix barA)) :
    (1 / (M : ℝ)) • ∑ i : Fin M, affineLocalOp barA barB i (globalAffineRoot barA barB) = 0 := by
  have havg := mulVec_globalAffineRoot barA barB hAbar
  rw [avgMatrix_apply_eq, avgVec_apply_eq, Matrix.smul_mulVec, Matrix.sum_mulVec,
    WithLp.ofLp_smul, WithLp.ofLp_sum] at havg
  ext j
  have hj := congr_fun havg j
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_zero, affineLocalOp_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, sum_sub_distrib, smul_sub] at hj ⊢
  exact sub_eq_zero.mpr hj

/-- One-step local error recursion relative to any reference vector $\theta^\star$:
$\theta_{i, \ell+1}^{(t)} - \theta^\star = (I + \eta \bar A_i)(\theta_{i, \ell}^{(t)} -
\theta^\star) + \eta (\bar A_i \theta^\star - \bar b_i)$. -/
theorem vanillaLocalStep_succ_sub_ofLp (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ_bar θ_star : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ℓ : ℕ) :
    (vanillaLocalStep barA barB η θ_bar i (ℓ + 1) - θ_star).ofLp =
      (1 + η • barA i) *ᵥ (vanillaLocalStep barA barB η θ_bar i ℓ - θ_star).ofLp +
        η • (barA i *ᵥ θ_star.ofLp - (barB i).ofLp) := by
  rw [vanillaLocalStep_succ, affineLocalOp_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    WithLp.ofLp_sub, Matrix.mulVec_sub]
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Two-step local error identity ($H = 2$) relative to any reference vector $\theta^\star$:
$\theta_{i, 2}^{(t)} - \theta^\star = (I + \eta \bar A_i)^2 (\theta_{i, 0}^{(t)} - \theta^\star)
+ \eta (2 I + \eta \bar A_i)(\bar A_i \theta^\star - \bar b_i)$. -/
theorem vanillaLocalStep_two_sub_ofLp (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ_bar θ_star : EuclideanSpace ℝ (Fin d))
    (i : Fin M) :
    (vanillaLocalStep barA barB η θ_bar i 2 - θ_star).ofLp =
      ((1 + η • barA i) ^ 2) *ᵥ (θ_bar - θ_star).ofLp +
        η • ((2 • (1 : Matrix (Fin d) (Fin d) ℝ) + η • barA i) *ᵥ
          (barA i *ᵥ θ_star.ofLp - (barB i).ofLp)) := by
  rw [vanillaLocalStep_succ_sub_ofLp barA barB η θ_bar θ_star i 1,
    vanillaLocalStep_succ_sub_ofLp barA barB η θ_bar θ_star i 0, vanillaLocalStep_zero,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, Matrix.mulVec_smul, add_assoc]
  congr 1; rw [← smul_add]; congr 1
  rw [Matrix.add_mulVec, Matrix.one_mulVec, two_nsmul, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec]
  abel

end LocalRecursion

/-! ### 2. Server-averaged linear dynamical system for $H = 2$ (L811–837) -/

section ServerRecursion

variable {d M : ℕ}

/-- Server-averaged one-round error decomposition for $H = 2$ relative to any reference vector
$\theta^\star$. -/
theorem vanillaGlobal_two_sub_step_ofLp (hM : 0 < M) (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    (vanillaGlobal barA barB 2 η θ₀ (t + 1) - θ_star).ofLp =
      ((1 / (M : ℝ)) • ∑ i : Fin M, (1 + η • barA i) ^ 2) *ᵥ
        (vanillaGlobal barA barB 2 η θ₀ t - θ_star).ofLp +
      η • ((1 / (M : ℝ)) • ∑ i : Fin M,
        (2 • (1 : Matrix (Fin d) (Fin d) ℝ) + η • barA i) *ᵥ
          (barA i *ᵥ θ_star.ofLp - (barB i).ofLp)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hθ_avg : (vanillaGlobal barA barB 2 η θ₀ (t + 1) - θ_star).ofLp =
      (1 / (M : ℝ)) • ∑ i : Fin M,
        (vanillaLocalStep barA barB η (vanillaGlobal barA barB 2 η θ₀ t) i 2 - θ_star).ofLp := by
    rw [vanillaGlobal_succ, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum]
    simp_rw [WithLp.ofLp_sub]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, one_div_mul_cancel hM_ne, one_smul]
  rw [hθ_avg]
  simp_rw [vanillaLocalStep_two_sub_ofLp barA barB η (vanillaGlobal barA barB 2 η θ₀ t) θ_star]
  rw [sum_add_distrib, smul_add, Matrix.smul_mulVec, Matrix.sum_mulVec, ← smul_sum,
    smul_comm (1 / (M : ℝ)) η]

/-- Simplification of the drift forcing term via $\bar A \theta^\star = \bar b$ and
$\bar b_i = \bar A_i \theta_i^\star$:
$\frac{1}{M}\sum_{i \in [M]}(2I + \eta \bar A_i)(\bar A_i \theta^\star - \bar b_i) =
\frac{\eta}{M}\sum_{i \in [M]} \bar A_i^2 (\theta^\star - \theta_i^\star)$. -/
theorem avg_two_add_smul_mulVec_root_diff (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (hAi : ∀ i : Fin M, IsUnit (barA i))
    (hAbar : IsUnit (avgMatrix barA)) (η : ℝ) :
    ((1 / (M : ℝ)) • ∑ i : Fin M,
      (2 • (1 : Matrix (Fin d) (Fin d) ℝ) + η • barA i) *ᵥ
        (barA i *ᵥ (globalAffineRoot barA barB).ofLp - (barB i).ofLp)) =
      (η / (M : ℝ)) • ∑ i : Fin M, (barA i ^ 2) *ᵥ
        ((globalAffineRoot barA barB).ofLp - (localAffineRoot barA barB i).ofLp) := by
  set θ_star := globalAffineRoot barA barB
  have hzero : (1 / (M : ℝ)) • ∑ i : Fin M, (barA i *ᵥ θ_star.ofLp - (barB i).ofLp) = 0 := by
    have havg := mulVec_globalAffineRoot barA barB hAbar
    rw [avgMatrix_apply_eq, avgVec_apply_eq, Matrix.smul_mulVec, Matrix.sum_mulVec,
      WithLp.ofLp_smul, WithLp.ofLp_sum] at havg
    rw [sum_sub_distrib, smul_sub, havg, sub_self]
  have hterm : ∀ i : Fin M,
      (2 • (1 : Matrix (Fin d) (Fin d) ℝ) + η • barA i) *ᵥ
          (barA i *ᵥ θ_star.ofLp - (barB i).ofLp) =
        2 • (barA i *ᵥ θ_star.ofLp - (barB i).ofLp) +
          η • ((barA i ^ 2) *ᵥ (θ_star.ofLp - (localAffineRoot barA barB i).ofLp)) := fun i ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    congr 2
    rw [← mulVec_localAffineRoot barA barB (hAi i), ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, sq]
  simp_rw [hterm]
  rw [sum_add_distrib, smul_add, ← smul_sum, smul_comm (1 / (M : ℝ)) (2 : ℕ), hzero, smul_zero,
    zero_add, ← smul_sum, smul_smul]
  ring_nf

/-- Expansion of the averaged squared local transition matrix:
$\frac{1}{M}\sum_{i \in [M]}(I + \eta \bar A_i)^2 = I + 2\eta\bar A + \eta^2 \bar A'$. -/
theorem avg_one_add_smul_sq (hM : 0 < M) (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    (1 / (M : ℝ)) • ∑ i : Fin M, (1 + η • barA i) ^ 2 =
      1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hexp : ∀ i : Fin M,
      (1 + η • barA i) ^ 2 = 1 + (2 * η) • barA i + (η ^ 2) • (barA i ^ 2) := fun i ↦ by
    rw [sq (1 + η • barA i), Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq η, ← sq (barA i)]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, smul_add, smul_add, ← smul_sum, ← smul_sum,
    smul_comm (1 / (M : ℝ)) (2 * η), smul_comm (1 / (M : ℝ)) (η ^ 2), ← avgMatrix_apply_eq barA,
    ← avgSqMatrix_apply_eq barA, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, one_div_mul_cancel hM_ne, one_smul]

/-- Server-averaged affine error recursion $e_{t+1} = F e_t + \bar v$ for $H = 2$, where
$F = I + 2\eta\bar A + \eta^2 \bar A'$ and $\bar v = \frac{\eta^2}{M}\sum_{i \in [M]} \bar A_i^2
(\theta^\star - \theta_i^\star)$. -/
theorem vanillaGlobal_two_error_succ_ofLp (hM : 0 < M) (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (hAi : ∀ i : Fin M, IsUnit (barA i))
    (hAbar : IsUnit (avgMatrix barA)) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (vanillaGlobal barA barB 2 η θ₀ (t + 1) - globalAffineRoot barA barB).ofLp =
      (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA) *ᵥ
        (vanillaGlobal barA barB 2 η θ₀ t - globalAffineRoot barA barB).ofLp +
      (η ^ 2 / (M : ℝ)) • ∑ i : Fin M, (barA i ^ 2) *ᵥ
        ((globalAffineRoot barA barB).ofLp - (localAffineRoot barA barB i).ofLp) := by
  rw [vanillaGlobal_two_sub_step_ofLp hM barA barB η θ₀ (globalAffineRoot barA barB) t,
    avg_one_add_smul_sq hM barA η, avg_two_add_smul_mulVec_root_diff barA barB hAi hAbar η,
    smul_smul]
  congr 2; ring

private lemma affine_linear_iter_eq {F : Matrix (Fin d) (Fin d) ℝ} {bar_v : Fin d → ℝ}
    {e : ℕ → Fin d → ℝ} (hstep : ∀ t : ℕ, e (t + 1) = F *ᵥ e t + bar_v) (t : ℕ) :
    e t = (F ^ t) *ᵥ e 0 + (∑ k ∈ range t, F ^ k) *ᵥ bar_v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hstep t, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ' F t, add_assoc]
    congr 1
    rw [sum_range_succ', pow_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      mul_sum]
    simp_rw [← pow_succ' F]

/-- Explicit unrolled trajectory $e_t = F^t e_0 + \left(\sum_{k=0}^{t-1} F^k\right)\bar v$ of the
server-averaged error for $H = 2$. -/
theorem vanillaGlobal_two_error_ofLp (hM : 0 < M) (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (hAi : ∀ i : Fin M, IsUnit (barA i))
    (hAbar : IsUnit (avgMatrix barA)) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (vanillaGlobal barA barB 2 η θ₀ t - globalAffineRoot barA barB).ofLp =
      ((1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA) ^ t) *ᵥ
        (θ₀ - globalAffineRoot barA barB).ofLp +
      (∑ k ∈ range t, (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA) ^ k) *ᵥ
        ((η ^ 2 / (M : ℝ)) • ∑ i : Fin M, (barA i ^ 2) *ᵥ
          ((globalAffineRoot barA barB).ofLp - (localAffineRoot barA barB i).ofLp)) := by
  have h := affine_linear_iter_eq
    (e := fun s ↦ (vanillaGlobal barA barB 2 η θ₀ s - globalAffineRoot barA barB).ofLp)
    (vanillaGlobal_two_error_succ_ofLp hM barA barB hAi hAbar η θ₀) t
  rwa [vanillaGlobal_zero] at h

end ServerRecursion

/-! ### 3. Schur stability, Neumann inverse, and Proposition 1 (L309–312, L834–847) -/

section Proposition1

variable {d M : ℕ}

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    simp_rw [sum_insert his]
    exact (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

private lemma tendsto_mulVec_of_tendsto {G : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hG : Tendsto G atTop (𝓝 L)) (x : Fin d → ℝ) :
    Tendsto (fun t : ℕ ↦ G t *ᵥ x) atTop (𝓝 (L *ᵥ x)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using tendsto_finset_sum_nhds univ fun b _ ↦
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG a) b).mul_const (x b))

private lemma tendsto_pow_mulVec_zero_of_isSchurStable {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (x : Fin d → ℝ) :
    Tendsto (fun t : ℕ ↦ (F ^ t) *ᵥ x) atTop (𝓝 0) := by
  simpa using tendsto_mulVec_of_tendsto (Matrix.isSchurStable_iff.mp hF) x

/-- If $F$ is Schur-stable, then $I - F$ is invertible. -/
theorem isUnit_one_sub_of_isSchurStable {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsSchurStable) :
    IsUnit (1 - F) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hfix : F *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0; exact hv0.symm
  have hpow : ∀ k : ℕ, (F ^ k) *ᵥ v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  exact hv_ne (tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_pow_mulVec_zero_of_isSchurStable hF v).congr hpow))

private lemma one_sub_mul_geom_sum (F : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    (1 - F) * (∑ k ∈ range t, F ^ k) = 1 - F ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ' F t]; abel

/-- If $F$ is Schur-stable, the finite geometric matrix series $\sum_{k=0}^{t-1} F^k$ converges
entrywise to $(I - F)^{-1}$. -/
theorem tendsto_geom_sum_of_isSchurStable {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsSchurStable) :
    Tendsto (fun t : ℕ ↦ ∑ k ∈ range t, F ^ k) atTop (𝓝 (1 - F)⁻¹) := by
  have hu : IsUnit (1 - F).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - F)).mp (isUnit_one_sub_of_isSchurStable hF)
  have hgeom : ∀ t : ℕ, ∑ k ∈ range t, F ^ k = (1 - F)⁻¹ * (1 - F ^ t) := fun t ↦ by
    calc ∑ k ∈ range t, F ^ k
        = ((1 - F)⁻¹ * (1 - F)) * (∑ k ∈ range t, F ^ k) := by
          rw [Matrix.nonsing_inv_mul (1 - F) hu, Matrix.one_mul]
      _ = (1 - F)⁻¹ * ((1 - F) * (∑ k ∈ range t, F ^ k)) := Matrix.mul_assoc _ _ _
      _ = (1 - F)⁻¹ * (1 - F ^ t) := by rw [one_sub_mul_geom_sum]
  have hmul : Tendsto (fun t : ℕ ↦ (1 - F)⁻¹ * (1 - F ^ t)) atTop (𝓝 ((1 - F)⁻¹ * (1 - 0))) :=
    (tendsto_const_nhds.sub (Matrix.isSchurStable_iff.mp hF)).const_mul (1 - F)⁻¹
  rw [sub_zero, Matrix.mul_one] at hmul
  exact hmul.congr fun t ↦ (hgeom t).symm

private lemma one_sub_transition_eq (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    1 - (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA) =
      (-η) • (2 • avgMatrix barA + η • avgSqMatrix barA) := by
  ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, two_nsmul, smul_eq_mul]
  ring

/-- If $F = I + 2\eta\bar A + \eta^2 \bar A'$ is Schur-stable, then $2\bar A + \eta \bar A'$ is
invertible. -/
theorem isUnit_two_avgMatrix_add_smul_avgSqMatrix (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) {η : ℝ}
    (hSchur : (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA).IsSchurStable) :
    IsUnit (2 • avgMatrix barA + η • avgSqMatrix barA) := by
  set F := 1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA
  have hu : IsUnit (1 - F).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - F)).mp (isUnit_one_sub_of_isSchurStable hSchur)
  have hmul : (2 • avgMatrix barA + η • avgSqMatrix barA) * ((-η) • (1 - F)⁻¹) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← one_sub_transition_eq barA η,
      Matrix.mul_nonsing_inv (1 - F) hu]
  exact (isUnit_and_inv_eq_of_mul_eq_one hmul).1

/-- If $F = I + 2\eta\bar A + \eta^2 \bar A'$ is Schur-stable and $\eta \ne 0$, then
$(I - F)^{-1} = -\frac{1}{\eta}(2\bar A + \eta \bar A')^{-1}$. -/
theorem inv_one_sub_transition_eq (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) {η : ℝ}
    (hSchur : (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA).IsSchurStable)
    (hη : η ≠ 0) :
    (1 - (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA))⁻¹ =
      (-1 / η) • (2 • avgMatrix barA + η • avgSqMatrix barA)⁻¹ := by
  set G := 2 • avgMatrix barA + η • avgSqMatrix barA
  have huG : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_two_avgMatrix_add_smul_avgSqMatrix barA hSchur)
  have hmul : (1 - (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA)) *
      ((-1 / η) • G⁻¹) = 1 := by
    rw [one_sub_transition_eq barA η, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_nonsing_inv G huG]
    have hscalar : (-1 / η) * (-η) = 1 := by field_simp [hη]
    rw [hscalar, one_smul]
  exact (isUnit_and_inv_eq_of_mul_eq_one hmul).2

private lemma stepSize_ne_zero_of_isSchurStable (hd : 0 < d)
    (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) {η : ℝ}
    (hSchur : (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA).IsSchurStable) :
    η ≠ 0 := by
  rintro rfl
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).IsSchurStable := by simpa using hSchur
  let i₀ : Fin d := ⟨0, hd⟩
  have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp h1) i₀) i₀
  have hconst : (fun k : ℕ ↦ ((1 : Matrix (Fin d) (Fin d) ℝ) ^ k) i₀ i₀) = fun _ ↦ (1 : ℝ) := by
    ext k; simp [one_pow]
  rw [hconst, Matrix.zero_apply] at hentry
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hentry)

/-- Asymptotic heterogeneity bias of vanilla noiseless `Local SA` for $M > 1$ agents and $H = 2$
local steps per communication round: whenever every $\bar A_i$ and $\bar A$ are invertible and
$F = I + 2\eta\bar A + \eta^2 \bar A'$ is Schur-stable, the global iterate error
$e_t = \bar\theta^{(t)} - \theta^\star$ converges as $t \to \infty$ to $\eta v$, where
$v = \frac{1}{M}(2\bar A + \eta \bar A')^{-1} \sum_{i \in [M]} \bar A_i^2 (\theta_i^\star -
\theta^\star)$. -/
theorem prop_hetbias {d M : ℕ} (hM : 1 < M)
    (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d))
    (hAi : ∀ i : Fin M, IsUnit (barA i))
    (hAbar : IsUnit (avgMatrix barA))
    (η : ℝ)
    (hSchur : (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA).IsSchurStable)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℕ ↦ vanillaGlobal barA barB 2 η θ₀ t - globalAffineRoot barA barB)
      atTop (𝓝 (η • hetBiasVec barA barB η)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    exact tendsto_const_nhds.congr fun t ↦ hsub.elim _ _
  · have hM_pos : 0 < M := zero_lt_one.trans hM
    have hη : η ≠ 0 := stepSize_ne_zero_of_isSchurStable hd barA hSchur
    set F := 1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA
    set θ_star := globalAffineRoot barA barB
    set bar_v : Fin d → ℝ := (η ^ 2 / (M : ℝ)) • ∑ i : Fin M,
      (barA i ^ 2) *ᵥ (θ_star.ofLp - (localAffineRoot barA barB i).ofLp)
    have hlim_sum := (tendsto_pow_mulVec_zero_of_isSchurStable hSchur (θ₀ - θ_star).ofLp).add
      (tendsto_mulVec_of_tendsto (tendsto_geom_sum_of_isSchurStable hSchur) bar_v)
    rw [zero_add] at hlim_sum
    have hlim_ofLp : Tendsto (fun t : ℕ ↦ (vanillaGlobal barA barB 2 η θ₀ t - θ_star).ofLp)
        atTop (𝓝 ((η • hetBiasVec barA barB η).ofLp)) := by
      have htarget : (1 - F)⁻¹ *ᵥ bar_v = (η • hetBiasVec barA barB η).ofLp := by
        rw [inv_one_sub_transition_eq barA hSchur hη, hetBiasVec_def, smul_smul, WithLp.ofLp_smul,
          WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
        have hneg : ∑ i : Fin M, (barA i ^ 2) *ᵥ (θ_star.ofLp - (localAffineRoot barA barB i).ofLp)
            = -(∑ i : Fin M, (barA i ^ 2) *ᵥ
              ((localAffineRoot barA barB i).ofLp - θ_star.ofLp)) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mulVec_neg, neg_sub]
        rw [hneg, Matrix.mulVec_neg, smul_neg, ← neg_smul]
        congr 1; field_simp [hη]
      rw [← htarget]
      exact hlim_sum.congr fun t ↦
        (vanillaGlobal_two_error_ofLp hM_pos barA barB hAi hAbar η θ₀ t).symm
    have htoLp := ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto _).comp hlim_ofLp
    simpa only [Function.comp_def, WithLp.toLp_ofLp] using htoLp

/-- In the homogeneous-root case $\theta_i^\star = \theta^\star$ for all $i \in [M]$, the
asymptotic heterogeneity-bias vector `hetBiasVec` vanishes identically. -/
theorem hetBiasVec_eq_zero_of_localAffineRoot_eq (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (hhom : ∀ i : Fin M, localAffineRoot barA barB i = globalAffineRoot barA barB) :
    hetBiasVec barA barB η = 0 := by
  rw [hetBiasVec_def]
  simp_rw [hhom, sub_self, Matrix.mulVec_zero, sum_const_zero, Matrix.mulVec_zero, WithLp.toLp_zero,
    smul_zero]

end Proposition1

/-! ### 4. Concrete two-agent witness of non-vanishing heterogeneity bias (L314) -/

section Witness

private def witnessBarA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i ↦ if i = 0 then (-1 : ℝ) • 1 else (-3 : ℝ) • 1

private noncomputable def witnessBarB : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) else 0

private lemma isUnit_and_inv_smul_one {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    IsUnit (r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (r • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = r⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine isUnit_and_inv_eq_of_mul_eq_one ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hr, one_smul]

private lemma smul_one_sq {d : ℕ} (r : ℝ) :
    (r • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 = (r ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [sq (r • _), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]

/-- Concrete $M = 2$, $d = 2$ heterogeneous affine `Local SA` instance ($H = 2$, $\eta = 1 / 4$)
satisfying all hypotheses of `prop_hetbias` with distinct local roots $\theta_0^\star \ne
\theta_1^\star$ and strictly non-zero asymptotic error $\eta v \ne 0$, so that for every initial
iterate $\theta_0$, $\bar\theta^{(t)}$ fails to converge to $\theta^\star$. -/
theorem exists_heterogeneous_localSA_nonvanishing_bias :
    ∃ (barA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (barB : Fin 2 → EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i : Fin 2, IsUnit (barA i)) ∧ IsUnit (avgMatrix barA) ∧
      localAffineRoot barA barB 0 ≠ localAffineRoot barA barB 1 ∧
      (1 + (2 * η) • avgMatrix barA + (η ^ 2) • avgSqMatrix barA).IsSchurStable ∧
      η • hetBiasVec barA barB η ≠ 0 ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun t : ℕ ↦ vanillaGlobal barA barB 2 η θ₀ t - globalAffineRoot barA barB)
          atTop (𝓝 (η • hetBiasVec barA barB η)) ∧
        ¬ Tendsto (fun t : ℕ ↦ vanillaGlobal barA barB 2 η θ₀ t)
            atTop (𝓝 (globalAffineRoot barA barB)) := by
  have h0_unit := isUnit_and_inv_smul_one (d := 2) (by norm_num : (-1 : ℝ) ≠ 0)
  have h1_unit := isUnit_and_inv_smul_one (d := 2) (by norm_num : (-3 : ℝ) ≠ 0)
  have havg_unit := isUnit_and_inv_smul_one (d := 2) (by norm_num : (-2 : ℝ) ≠ 0)
  have hG_unit := isUnit_and_inv_smul_one (d := 2) (by norm_num : (-11 / 4 : ℝ) ≠ 0)
  have hAi : ∀ i : Fin 2, IsUnit (witnessBarA i) := fun i ↦ by
    fin_cases i
    · change IsUnit ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)); exact h0_unit.1
    · change IsUnit ((-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)); exact h1_unit.1
  have havgA : avgMatrix witnessBarA = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [avgMatrix_apply_eq, Fin.sum_univ_two, show witnessBarA 0 = (-1 : ℝ) • 1 from rfl,
      show witnessBarA 1 = (-3 : ℝ) • 1 from rfl, ← add_smul, smul_smul]; norm_num
  have havgSqA : avgSqMatrix witnessBarA = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [avgSqMatrix_apply_eq, Fin.sum_univ_two, show witnessBarA 0 = (-1 : ℝ) • 1 from rfl,
      show witnessBarA 1 = (-3 : ℝ) • 1 from rfl, smul_one_sq, smul_one_sq, ← add_smul, smul_smul]
    norm_num
  have hAbar : IsUnit (avgMatrix witnessBarA) := havgA ▸ havg_unit.1
  have hroot0 : (localAffineRoot witnessBarA witnessBarB 0).ofLp = fun _ ↦ (1 : ℝ) := by
    rw [localAffineRoot_apply, WithLp.ofLp_toLp,
      show witnessBarA 0 = (-1 : ℝ) • 1 from rfl, h0_unit.2, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext j; simp [witnessBarB]
  have hroot1 : (localAffineRoot witnessBarA witnessBarB 1).ofLp = 0 := by
    rw [localAffineRoot_apply, WithLp.ofLp_toLp,
      show witnessBarB 1 = 0 from rfl, WithLp.ofLp_zero, Matrix.mulVec_zero]
  have hrootG : (globalAffineRoot witnessBarA witnessBarB).ofLp = fun _ ↦ (1 / 4 : ℝ) := by
    rw [globalAffineRoot_apply, WithLp.ofLp_toLp, havgA, havg_unit.2, Matrix.smul_mulVec,
      Matrix.one_mulVec, avgVec_apply_eq, Fin.sum_univ_two,
      show witnessBarB 0 = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) from rfl,
      show witnessBarB 1 = 0 from rfl, add_zero, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    ext j; simp only [Pi.smul_apply, smul_eq_mul]; norm_num
  have hroots_ne : localAffineRoot witnessBarA witnessBarB 0 ≠
      localAffineRoot witnessBarA witnessBarB 1 := fun heq ↦ by
    have hcongr := congr_fun (congr_arg WithLp.ofLp heq) 0
    rw [hroot0, hroot1] at hcongr; exact one_ne_zero hcongr
  have hSchur : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * (1 / 4 : ℝ)) • avgMatrix witnessBarA +
      ((1 / 4 : ℝ) ^ 2) • avgSqMatrix witnessBarA).IsSchurStable := by
    have hF : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * (1 / 4 : ℝ)) • avgMatrix witnessBarA +
        ((1 / 4 : ℝ) ^ 2) • avgSqMatrix witnessBarA = (5 / 16 : ℝ) • 1 := by
      rw [havgA, havgSqA]; ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hF]; exact Matrix.isSchurStable_smul_one (by norm_num)
  have hbias_ne : (1 / 4 : ℝ) • hetBiasVec witnessBarA witnessBarB (1 / 4) ≠ 0 := by
    have hG : 2 • avgMatrix witnessBarA + (1 / 4 : ℝ) • avgSqMatrix witnessBarA =
        (-11 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [havgA, havgSqA, two_nsmul, ← add_smul, smul_smul, ← add_smul]; norm_num
    have hA0_sq : witnessBarA 0 ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show witnessBarA 0 = (-1 : ℝ) • 1 from rfl, smul_one_sq]; norm_num
    have hA1_sq : witnessBarA 1 ^ 2 = (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show witnessBarA 1 = (-3 : ℝ) • 1 from rfl, smul_one_sq]; norm_num
    have hcoord : (((1 / 4 : ℝ) • hetBiasVec witnessBarA witnessBarB (1 / 4)).ofLp 0) = 3 / 44 := by
      rw [hetBiasVec_def, hG, hG_unit.2, Fin.sum_univ_two, hA0_sq, hA1_sq, hroot0, hroot1, hrootG,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul]; norm_num
    intro hzero
    have h0_eq : (((1 / 4 : ℝ) • hetBiasVec witnessBarA witnessBarB (1 / 4)).ofLp 0) = 0 := by
      rw [hzero]; rfl
    linarith
  refine ⟨witnessBarA, witnessBarB, 1 / 4, ⟨by norm_num, by norm_num⟩, hAi, hAbar, hroots_ne,
    hSchur, hbias_ne, fun θ₀ ↦ ?_⟩
  have hprop := prop_hetbias (by decide : 1 < 2) witnessBarA witnessBarB hAi hAbar (1 / 4) hSchur θ₀
  refine ⟨hprop, fun hconv ↦ hbias_ne ?_⟩
  have hsub0 := hconv.sub (tendsto_const_nhds (x := globalAffineRoot witnessBarA witnessBarB))
  rw [sub_self] at hsub0; exact tendsto_nhds_unique hprop hsub0

end Witness

end Papers.arxiv_2504_11645
