/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Papers.arxiv_2510_05707.Defs
public import Papers.arxiv_2510_05707.SphereAndSolvers
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Three-Stage Training Losses, Experimental Manifolds, and LASA Velocity ODE

This module formalizes the three-stage training loss functions, the experimental manifold carriers
(`\mathcal{S}^2_{++}`, `ℝ^3 × S^3`, and multi-manipulator products), and the continuous
piecewise-linear LASA velocity field from Boetius et al., `arXiv:2510.05707v1`, under standard
Lean axioms using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* **Section 4.4 Training losses**:
  `Papers.arxiv_2510_05707.tangentPretrainLoss`,
  `Papers.arxiv_2510_05707.multipleShootingLoss`,
  `Papers.arxiv_2510_05707.lyapunovDecayLoss`, together with nonnegativity and zero-loss
  characterizations.
* **Section 5.1 & 5.6 Manifolds and LASA velocity ODE**:
  `spd2LyapunovCandidate`, `spd2_traceMetric_pos_of_ne_zero`, `PoseManifold`,
  `MultiPoseManifold`, `finrank_tangentSpace_poseManifold`,
  `finrank_tangentSpace_multiPoseManifold`, `piecewiseLinearVelocity`, `lasaTargetODE`,
  `continuous_piecewiseLinearVelocity`, `continuous_lasaTargetODE`.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 4.4: three-stage losses.
  * Section 5.1, Section 5.6: `\mathcal{S}^2_{++}`,
    `ℝ^3 × S^3`, `(ℝ^3 × S^3)^L`, and LASA target velocity field.

## Formalization notes

* See `Papers/arxiv_2510_05707/README.md` (`## Formalization Notes`, item 4) for the minor
  indexing, tangent-norm, and bound-variable normalizations in `tangentPretrainLoss`
  (`root.tex:885-888`) and `lyapunovDecayLoss` (`root.tex:907-909`).
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal TauCeti

namespace Papers.arxiv_2510_05707


section TrainingLosses

section TangentPretrain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Stage 1a tangent pretraining MSE loss between the base field `g(x_i)` and the logarithmic
tangent estimates `u_i = log_{x_i}(x_{i+1})`. -/
def tangentPretrainLoss {N : ℕ} (x : Fin (N + 1) → M)
    (U : (i : Fin N) → Set (TangentSpace I (x i.castSucc)))
    (g : (y : M) → TangentSpace I y) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    ‖g (x i.castSucc) - TauCeti.Manifold.riemannianLog I M (x i.castSucc) (U i) (x i.succ)‖ ^ 2

/-- Unfolding lemma for `tangentPretrainLoss`. -/
theorem tangentPretrainLoss_def {N : ℕ} (x : Fin (N + 1) → M)
    (U : (i : Fin N) → Set (TangentSpace I (x i.castSucc)))
    (g : (y : M) → TangentSpace I y) :
    tangentPretrainLoss I x U g =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖g (x i.castSucc) -
          TauCeti.Manifold.riemannianLog I M (x i.castSucc) (U i) (x i.succ)‖ ^ 2 := by
  rw [tangentPretrainLoss]

/-- `tangentPretrainLoss` is everywhere nonnegative. -/
theorem tangentPretrainLoss_nonneg {N : ℕ} (x : Fin (N + 1) → M)
    (U : (i : Fin N) → Set (TangentSpace I (x i.castSucc)))
    (g : (y : M) → TangentSpace I y) :
    0 ≤ tangentPretrainLoss I x U g := by
  rw [tangentPretrainLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `N > 0`, `tangentPretrainLoss = 0` iff `g(x_i)` equals `log_{x_i}(x_{i+1})` for every
step `i`. -/
theorem tangentPretrainLoss_eq_zero_iff {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → M)
    (U : (i : Fin N) → Set (TangentSpace I (x i.castSucc)))
    (g : (y : M) → TangentSpace I y) :
    tangentPretrainLoss I x U g = 0 ↔
      ∀ i : Fin N, g (x i.castSucc) =
        TauCeti.Manifold.riemannianLog I M (x i.castSucc) (U i) (x i.succ) := by
  rw [tangentPretrainLoss_def]
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  rw [mul_eq_zero, or_iff_right hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end TangentPretrain

section MultipleShooting

variable {M : Type*} [MetricSpace M]

/-- Stage 1b and Stage 3 multiple-shooting loss `\mathcal{L}_{MS}` with `K` shots of `N_hat + 1`
samples and continuity penalty weight `lambdaMS`. -/
def multipleShootingLoss {K N_hat : ℕ}
    (shots data : Fin K → Fin (N_hat + 1) → M) (lambdaMS : ℝ) : ℝ :=
  (1 / ((K : ℝ) * (N_hat : ℝ))) *
      ∑ k : Fin K, ∑ i : Fin (N_hat + 1), dist (shots k i) (data k i) ^ 2 +
    (lambdaMS / ((K : ℝ) - 1)) *
      ∑ k : Fin (K - 1),
        dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0)

/-- Unfolding lemma for `multipleShootingLoss`. -/
theorem multipleShootingLoss_def {K N_hat : ℕ}
    (shots data : Fin K → Fin (N_hat + 1) → M) (lambdaMS : ℝ) :
    multipleShootingLoss shots data lambdaMS =
      (1 / ((K : ℝ) * (N_hat : ℝ))) *
          ∑ k : Fin K, ∑ i : Fin (N_hat + 1), dist (shots k i) (data k i) ^ 2 +
        (lambdaMS / ((K : ℝ) - 1)) *
          ∑ k : Fin (K - 1),
            dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0) := by
  rw [multipleShootingLoss]

private lemma multipleShootingLoss_penalty_nonneg {K N_hat : ℕ}
    (shots : Fin K → Fin (N_hat + 1) → M) {lambdaMS : ℝ} (hlam : 0 ≤ lambdaMS) :
    0 ≤ (lambdaMS / ((K : ℝ) - 1)) *
      ∑ k : Fin (K - 1),
        dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0) := by
  rcases le_or_gt K 1 with hK | hK
  · have hsum : (∑ k : Fin (K - 1),
        dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0)) = 0 := by
      rw [Finset.sum_eq_zero]
      intro k
      exact absurd k.2 (by omega)
    rw [hsum, mul_zero]
  · have hKpos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      linarith
    exact mul_nonneg (div_nonneg hlam hKpos.le) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- `multipleShootingLoss` is nonnegative whenever `0 ≤ lambdaMS`. -/
theorem multipleShootingLoss_nonneg {K N_hat : ℕ}
    (shots data : Fin K → Fin (N_hat + 1) → M) {lambdaMS : ℝ} (hlam : 0 ≤ lambdaMS) :
    0 ≤ multipleShootingLoss shots data lambdaMS := by
  rw [multipleShootingLoss_def]
  have h1 : 0 ≤ (1 / ((K : ℝ) * (N_hat : ℝ))) *
      ∑ k : Fin K, ∑ i : Fin (N_hat + 1), dist (shots k i) (data k i) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_nonneg h1 (multipleShootingLoss_penalty_nonneg shots hlam)

/-- Zero-loss characterization of `multipleShootingLoss`: when `0 < K`, `0 < N_hat`, and
`0 < lambdaMS`, `multipleShootingLoss = 0` iff every shot matches the data and consecutive shot
endpoints agree. -/
theorem multipleShootingLoss_eq_zero_iff {K N_hat : ℕ} (hK : 0 < K) (hN : 0 < N_hat)
    (shots data : Fin K → Fin (N_hat + 1) → M) {lambdaMS : ℝ} (hlam : 0 < lambdaMS) :
    multipleShootingLoss shots data lambdaMS = 0 ↔
      (∀ k i, shots k i = data k i) ∧
        (∀ k : Fin (K - 1),
          shots ⟨k.1, by omega⟩ (Fin.last N_hat) = shots ⟨k.1 + 1, by omega⟩ 0) := by
  rw [multipleShootingLoss_def]
  have h1_nn : 0 ≤ (1 / ((K : ℝ) * (N_hat : ℝ))) *
      ∑ k : Fin K, ∑ i : Fin (N_hat + 1), dist (shots k i) (data k i) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2_nn := multipleShootingLoss_penalty_nonneg shots hlam.le
  rw [add_eq_zero_iff_of_nonneg h1_nn h2_nn]
  have hc1 : (0 : ℝ) < 1 / ((K : ℝ) * (N_hat : ℝ)) := by
    have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hNR : (0 : ℝ) < N_hat := Nat.cast_pos.mpr hN
    positivity
  have hiff1 : (1 / ((K : ℝ) * (N_hat : ℝ))) *
        ∑ k : Fin K, ∑ i : Fin (N_hat + 1), dist (shots k i) (data k i) ^ 2 = 0 ↔
      ∀ k i, shots k i = data k i := by
    rw [mul_eq_zero, or_iff_right hc1.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hiff2 : (lambdaMS / ((K : ℝ) - 1)) *
        ∑ k : Fin (K - 1),
          dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0) = 0 ↔
      ∀ k : Fin (K - 1),
        shots ⟨k.1, by omega⟩ (Fin.last N_hat) = shots ⟨k.1 + 1, by omega⟩ 0 := by
    rcases le_or_gt K 1 with hK1 | hK1
    · have hsum : (∑ k : Fin (K - 1),
          dist (shots ⟨k.1, by omega⟩ (Fin.last N_hat)) (shots ⟨k.1 + 1, by omega⟩ 0)) = 0 := by
        rw [Finset.sum_eq_zero]
        intro k
        exact absurd k.2 (by omega)
      rw [hsum, mul_zero]
      exact ⟨fun _ k ↦ absurd k.2 (by omega), fun _ ↦ rfl⟩
    · have hc2 : 0 < lambdaMS / ((K : ℝ) - 1) := by
        have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
        exact div_pos hlam (by linarith)
      rw [mul_eq_zero, or_iff_right hc2.ne',
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ dist_nonneg)]
      simp
  rw [hiff1, hiff2]

/-- If `multipleShootingLoss = 0` with `0 < K`, `0 < N_hat`, and `0 ≤ lambdaMS`, then every shot
matches the data; if `0 < lambdaMS`, consecutive shot endpoints also match. -/
theorem multipleShootingLoss_eq_zero_imp {K N_hat : ℕ} (hK : 0 < K) (hN : 0 < N_hat)
    {shots data : Fin K → Fin (N_hat + 1) → M} {lambdaMS : ℝ} (hlam : 0 ≤ lambdaMS)
    (hzero : multipleShootingLoss shots data lambdaMS = 0) :
    (∀ k i, shots k i = data k i) ∧
      (0 < lambdaMS → ∀ k : Fin (K - 1),
        shots ⟨k.1, by omega⟩ (Fin.last N_hat) = shots ⟨k.1 + 1, by omega⟩ 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlampos
  · rw [multipleShootingLoss_def, zero_div, zero_mul, add_zero] at hzero
    have hc1 : (0 : ℝ) < 1 / ((K : ℝ) * (N_hat : ℝ)) := by
      have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hNR : (0 : ℝ) < N_hat := Nat.cast_pos.mpr hN
      positivity
    rw [mul_eq_zero, or_iff_right hc1.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at hzero
    refine ⟨fun k i ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (hzero k (Finset.mem_univ k)) i (Finset.mem_univ i)
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · have hiff := (multipleShootingLoss_eq_zero_iff hK hN shots data hlampos).mp hzero
    exact ⟨hiff.1, fun _ ↦ hiff.2⟩

end MultipleShooting

section LyapunovDecayLoss

/-- Stage 2 Lyapunov exponential-decay loss `\mathcal{L}_V` along a discrete trajectory
`x_hat : Fin (N + 1) → M` with time step `δ_t` and target rate `α`. -/
def lyapunovDecayLoss {M : Type*} {N : ℕ} (V : M → ℝ) (x_hat : Fin (N + 1) → M)
    (α δ_t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    max 0 (V (x_hat i.succ) - Real.exp (-α * (((i : ℕ) + 1 : ℝ) * δ_t)) * V (x_hat 0))

/-- Unfolding lemma for `lyapunovDecayLoss`. -/
theorem lyapunovDecayLoss_def {M : Type*} {N : ℕ} (V : M → ℝ) (x_hat : Fin (N + 1) → M)
    (α δ_t : ℝ) :
    lyapunovDecayLoss V x_hat α δ_t =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        max 0
          (V (x_hat i.succ) - Real.exp (-α * (((i : ℕ) + 1 : ℝ) * δ_t)) * V (x_hat 0)) := by
  rw [lyapunovDecayLoss]

/-- `lyapunovDecayLoss` is everywhere nonnegative. -/
theorem lyapunovDecayLoss_nonneg {M : Type*} {N : ℕ} (V : M → ℝ) (x_hat : Fin (N + 1) → M)
    (α δ_t : ℝ) :
    0 ≤ lyapunovDecayLoss V x_hat α δ_t := by
  rw [lyapunovDecayLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)

/-- For `N > 0`, `lyapunovDecayLoss = 0` iff every step satisfies
`V(x_hat i) ≤ exp (-α * (i * δ_t)) * V(x_hat 0)`. -/
theorem lyapunovDecayLoss_eq_zero_iff {M : Type*} {N : ℕ} (hN : 0 < N) (V : M → ℝ)
    (x_hat : Fin (N + 1) → M) (α δ_t : ℝ) :
    lyapunovDecayLoss V x_hat α δ_t = 0 ↔
      ∀ i : Fin (N + 1),
        V (x_hat i) ≤ Real.exp (-α * ((i : ℕ) * δ_t)) * V (x_hat 0) := by
  rw [lyapunovDecayLoss_def]
  have hc : (0 : ℝ) < 1 / (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  rw [mul_eq_zero, or_iff_right hc.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _)]
  simp only [Finset.mem_univ, forall_true_left, max_eq_left_iff, sub_nonpos]
  constructor
  · intro h i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using h j
  · intro h j
    simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using h j.succ

end LyapunovDecayLoss

end TrainingLosses

/-! ### 4. Experimental Manifolds (`S^2_{++}`, `ℝ^3 × S^3`, Multi-Pose) & LASA ODE -/

section ExperimentalManifolds

section SPD2

open Matrix
open scoped MatrixOrder

/-- Candidate Lyapunov function on the affine-invariant Riemannian manifold `\mathcal{S}^2_{++}`
(`Matrix.PosDefMatrix (Fin 2)`). -/
def spd2LyapunovCandidate {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) (ε : ℝ) (X_e X : Matrix.PosDefMatrix (Fin 2)) : ℝ :=
  lyapunovCandidate Matrix.PosDefMatrix.val F C ε X_e X

/-- Unfolding lemma for `spd2LyapunovCandidate`. -/
theorem spd2LyapunovCandidate_def {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) (ε : ℝ) (X_e X : Matrix.PosDefMatrix (Fin 2)) :
    spd2LyapunovCandidate F C ε X_e X =
      lyapunovCandidate Matrix.PosDefMatrix.val F C ε X_e X := by
  rw [spd2LyapunovCandidate]

/-- `spd2LyapunovCandidate` vanishes at the equilibrium matrix `X_e`. -/
@[simp]
theorem spd2LyapunovCandidate_self {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) (ε : ℝ) (X_e : Matrix.PosDefMatrix (Fin 2)) :
    spd2LyapunovCandidate F C ε X_e X_e = 0 := by
  rw [spd2LyapunovCandidate_def, lyapunovCandidate_self]

/-- `spd2LyapunovCandidate` is nonnegative when `0 ≤ ε`. -/
theorem spd2LyapunovCandidate_nonneg {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (X_e X : Matrix.PosDefMatrix (Fin 2)) :
    0 ≤ spd2LyapunovCandidate F C ε X_e X := by
  rw [spd2LyapunovCandidate_def]
  exact lyapunovCandidate_nonneg Matrix.PosDefMatrix.val F C hε X_e X

/-- `spd2LyapunovCandidate` is strictly positive away from `X_e` when `0 < ε`. -/
theorem spd2LyapunovCandidate_pos {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) {ε : ℝ} (hε : 0 < ε) {X_e X : Matrix.PosDefMatrix (Fin 2)}
    (hX : X ≠ X_e) :
    0 < spd2LyapunovCandidate F C ε X_e X := by
  rw [spd2LyapunovCandidate_def]
  exact lyapunovCandidate_pos Matrix.PosDefMatrix.val F C hε hX

/-- Affine-invariant geodesic quadratic lower bound for `spd2LyapunovCandidate`:
`ε * dist X X_e ^ 2 ≤ spd2LyapunovCandidate F C ε X_e X`. -/
theorem mul_dist_sq_le_spd2LyapunovCandidate {E' : Type*} (F : Matrix (Fin 2) (Fin 2) ℝ → E')
    (C : E' → ℝ) (ε : ℝ) (X_e X : Matrix.PosDefMatrix (Fin 2)) :
    ε * dist X X_e ^ 2 ≤ spd2LyapunovCandidate F C ε X_e X := by
  rw [spd2LyapunovCandidate_def]
  exact mul_dist_sq_le_lyapunovCandidate Matrix.PosDefMatrix.val F C ε X_e X

/-- Explicit Frobenius-logarithm form of the quadratic lower bound via `PosDefMatrix.dist_def`. -/
theorem spd2LyapunovCandidate_ge_frobNorm_log_sq {E' : Type*}
    (F : Matrix (Fin 2) (Fin 2) ℝ → E') (C : E' → ℝ) (ε : ℝ)
    (X_e X : Matrix.PosDefMatrix (Fin 2)) :
    ε * (Matrix.PosDefMatrix.frobNorm (cfc Real.log
        ((X : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ)) *
          (X_e : Matrix (Fin 2) (Fin 2) ℝ) *
          (X : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 ≤
      spd2LyapunovCandidate F C ε X_e X := by
  rw [← Matrix.PosDefMatrix.dist_def]
  exact mul_dist_sq_le_spd2LyapunovCandidate F C ε X_e X

/-- Positive definiteness of the affine-invariant trace metric on `\mathcal{S}^2_{++}`:
for any `Q ∈ PosDefMatrix (Fin 2)` and nonzero symmetric tangent matrix `X`,
`0 < traceMetric Q X X`. -/
theorem spd2_traceMetric_pos_of_ne_zero (Q : Matrix.PosDefMatrix (Fin 2))
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsHermitian) (hXne : X ≠ 0) :
    0 < Matrix.PosDefMatrix.traceMetric Q X X := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (Q.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)
  let R : Matrix (Fin 2) (Fin 2) ℝ := (Q.sqrt : Matrix (Fin 2) (Fin 2) ℝ)
  have hRS : R * S = 1 := Q.sqrt_mul_invSqrt
  have hSR : S * R = 1 := Q.invSqrt_mul_sqrt
  have hSS : S * S = (Q : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      (Q : Matrix (Fin 2) (Fin 2) ℝ) * (S * S) = (R * R) * (S * S) := by
        rw [Q.sqrt_mul_sqrt]
      _ = R * ((R * S) * S) := by simp only [Matrix.mul_assoc]
      _ = R * S := by conv_lhs => rw [hRS, Matrix.one_mul]
      _ = 1 := hRS
  let Y : Matrix (Fin 2) (Fin 2) ℝ := S * X * S
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Q.invSqrt.prop.1.eq
  have hXt : Xᵀ = X := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hX.eq
  have hYt : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_mul, hSt, hXt, Matrix.mul_assoc]
  have htrace : Matrix.PosDefMatrix.traceMetric Q X X =
      Matrix.PosDefMatrix.frobNormSq Y := by
    rw [Matrix.PosDefMatrix.traceMetric_def, Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
      hYt, ← hSS]
    have hmul : S * S * X * (S * S) * X = S * (Y * (S * X)) := by
      simp only [Y, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm S (Y * (S * X))]
    congr 1
    simp only [Y, Matrix.mul_assoc]
  have hYne : Y ≠ 0 := by
    intro hY0
    apply hXne
    calc
      X = (R * S) * X * (S * R) := by rw [hRS, hSR, Matrix.one_mul, Matrix.mul_one]
      _ = R * Y * R := by simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]
  have hfrob : 0 < Matrix.PosDefMatrix.frobNorm Y :=
    lt_of_le_of_ne (Matrix.PosDefMatrix.frobNorm_nonneg Y)
      (Ne.symm (mt (Matrix.PosDefMatrix.frobNorm_eq_zero_iff Y).mp hYne))
  rw [htrace, ← Matrix.PosDefMatrix.frobNorm_sq]
  exact sq_pos_of_pos hfrob

end SPD2

section PoseManifolds

/-- End-effector position-orientation manifold `ℝ^3 × S^3`. -/
abbrev PoseManifold := EuclideanSpace ℝ (Fin 3) × Sphere3

/-- Multi-manipulator joint configuration manifold `(ℝ^3 × S^3)^L` for `L` manipulators. -/
abbrev MultiPoseManifold (L : ℕ) := Fin L → PoseManifold

/-- The tangent space of `PoseManifold = ℝ^3 × S^3` has dimension `6`. -/
theorem finrank_tangentSpace_poseManifold (p : PoseManifold) :
    Module.finrank ℝ
        (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) p) = 6 := by
  rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, finrank_euclideanSpace_fin]

/-- The tangent space of `MultiPoseManifold L = (ℝ^3 × S^3)^L` has dimension `6 * L`. -/
theorem finrank_tangentSpace_multiPoseManifold (L : ℕ) (p : MultiPoseManifold L) :
    Module.finrank ℝ
        (TangentSpace (ModelWithCorners.pi
          (fun _ : Fin L ↦ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3))) p) =
      6 * L := by
  rw [TauCeti.finrank_tangentSpace, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

end PoseManifolds

section LasaVelocity

/-- Continuous piecewise-linear interpolation of the discrete Euclidean velocity estimates
`v_i = pts (i + 1) - pts i` at integer knots `i ∈ {0, ..., N - 1}` (clamped outside `[0, N - 1]`).
-/
def piecewiseLinearVelocity :
    {N : ℕ} → (Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) → ℝ → EuclideanSpace ℝ (Fin 3)
  | 0, _, _ => 0
  | m + 1, pts, t =>
      let vel : Fin (m + 1) → EuclideanSpace ℝ (Fin 3) :=
        fun k ↦ pts k.succ - pts k.castSucc
      vel 0 + ∑ k : Fin m,
        max (0 : ℝ) (min (1 : ℝ) (t - (k : ℝ))) • (vel k.succ - vel k.castSucc)

/-- Scaled target ODE velocity field `-20 * v(t)` used in Section 5.1 to generate high-curvature
Riemannian LASA trajectories via the dynamic-chart method. -/
def lasaTargetODE {N : ℕ} (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (-20 : ℝ) • piecewiseLinearVelocity pts t

/-- Unfolding lemma for `lasaTargetODE`. -/
theorem lasaTargetODE_def {N : ℕ} (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lasaTargetODE pts t = (-20 : ℝ) • piecewiseLinearVelocity pts t := by
  rw [lasaTargetODE]

/-- `piecewiseLinearVelocity pts` is continuous on all of `ℝ`. -/
theorem continuous_piecewiseLinearVelocity {N : ℕ}
    (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    Continuous (piecewiseLinearVelocity pts) := by
  cases N with
  | zero =>
      change Continuous (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      exact continuous_const
  | succ m =>
      change Continuous (fun t : ℝ ↦
        (pts (0 : Fin (m + 1)).succ - pts (0 : Fin (m + 1)).castSucc) +
          ∑ k : Fin m, max (0 : ℝ) (min (1 : ℝ) (t - (k : ℝ))) •
            ((pts k.succ.succ - pts k.succ.castSucc) -
              (pts k.castSucc.succ - pts k.castSucc.castSucc)))
      refine continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
      have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min (1 : ℝ) (t - (k : ℝ)))) :=
        continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
      exact hcont.smul continuous_const

/-- `lasaTargetODE pts` is continuous on all of `ℝ`. -/
theorem continuous_lasaTargetODE {N : ℕ} (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    Continuous (lasaTargetODE pts) := by
  have h : lasaTargetODE pts = fun t ↦ (-20 : ℝ) • piecewiseLinearVelocity pts t :=
    funext (lasaTargetODE_def pts)
  rw [h]
  exact (continuous_piecewiseLinearVelocity pts).const_smul (-20 : ℝ)

private lemma piecewiseLinearVelocity_aux_nat {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {m : ℕ} (vel : Fin (m + 1) → E') (j : Fin (m + 1)) :
    vel 0 + ∑ k : Fin m,
        max (0 : ℝ) (min (1 : ℝ) (((j : ℕ) : ℝ) - (k : ℝ))) •
          (vel k.succ - vel k.castSucc) =
      vel j := by
  let v : ℕ → E' := fun i ↦ vel ⟨min i m, Nat.lt_succ_of_le (min_le_right i m)⟩
  have h1 : ∀ k : Fin m,
      max (0 : ℝ) (min (1 : ℝ) (((j : ℕ) : ℝ) - (k : ℝ))) •
        (vel k.succ - vel k.castSucc) =
      if (k : ℕ) < (j : ℕ) then v ((k : ℕ) + 1) - v (k : ℕ) else 0 := by
    intro k
    have hk_succ : vel k.succ = v ((k : ℕ) + 1) := by
      simp only [v, min_eq_left (by omega : (k : ℕ) + 1 ≤ m)]
      rfl
    have hk_cast : vel k.castSucc = v (k : ℕ) := by
      simp only [v, min_eq_left (by omega : (k : ℕ) ≤ m)]
      rfl
    rw [hk_succ, hk_cast]
    split_ifs with hkj
    · have hk1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - (k : ℝ) := by
        have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
        linarith
      rw [min_eq_left hk1, max_eq_right zero_le_one, one_smul]
    · have hle : ((j : ℕ) : ℝ) - (k : ℝ) ≤ 0 := by
        have : ((j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hkj
        linarith
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle, zero_smul]
  have hsum :
      ∑ k : Fin m,
          max (0 : ℝ) (min (1 : ℝ) (((j : ℕ) : ℝ) - (k : ℝ))) •
            (vel k.succ - vel k.castSucc) =
        v (j : ℕ) - v 0 := by
    simp_rw [h1]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < (j : ℕ) then v (k + 1) - v k else 0) m,
      ← Finset.sum_filter]
    have hfilt : (Finset.range m).filter (fun k ↦ k < (j : ℕ)) = Finset.range (j : ℕ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_range_sub]
  have hvj : v (j : ℕ) = vel j :=
    congrArg vel (Fin.ext (min_eq_left (by omega : (j : ℕ) ≤ m)))
  have hv0 : v 0 = vel 0 :=
    congrArg vel (Fin.ext (min_eq_left (Nat.zero_le m)))
  rw [hsum, hvj, hv0]
  abel

/-- At every integer knot `j : Fin (m + 1)`, `piecewiseLinearVelocity` recovers `x_{j+1} - x_j`. -/
theorem piecewiseLinearVelocity_nat {m : ℕ} (pts : Fin (m + 2) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (m + 1)) :
    piecewiseLinearVelocity pts (j : ℝ) = pts j.succ - pts j.castSucc :=
  piecewiseLinearVelocity_aux_nat (fun k : Fin (m + 1) ↦ pts k.succ - pts k.castSucc) j

end LasaVelocity

end ExperimentalManifolds

end Papers.arxiv_2510_05707
