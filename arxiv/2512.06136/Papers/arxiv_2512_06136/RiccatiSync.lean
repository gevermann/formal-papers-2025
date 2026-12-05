module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.Defs
public import Papers.arxiv_2512_06136.NetworkDynamics
public import Papers.arxiv_2512_06136.ModelSync

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.Compact

/-!
# Modified Riccati Feedback Synthesis for Network Synchronization

This module formalizes the modified discrete-time algebraic Riccati equation (DARE) feedback
synthesis for synchronization of homogeneous multi-agent linear time-invariant (LTI) network
systems from Yongzhang Li and M. Kanat Camlibel, *Data-driven Synchronization for Network Systems
with Noiseless Data* (`arXiv:2512.06136v1`), under standard Lean axioms.

Given an interconnection matrix $C \in \mathbb{R}^{p \times p}$ ($p \ge 2$) satisfying
`IsInterconnectionTopology C μ`, let $\lambda_{\min}$ (`minNonSyncEigenvalue C μ`) and
$\lambda_{\max}$ (`maxNonSyncEigenvalue C μ`) denote the smallest and largest eigenvalues in
$\sigma(C) \setminus \{\mu\}$. We establish:

1. **Extremal non-synchronization eigenvalues**:
   `IsInterconnectionTopology.isLeast_minNonSyncEigenvalue`,
   `IsInterconnectionTopology.isGreatest_maxNonSyncEigenvalue`, positivity
   (`IsInterconnectionTopology.minNonSyncEigenvalue_pos`,
   `IsInterconnectionTopology.maxNonSyncEigenvalue_pos`), and ordering
   (`IsInterconnectionTopology.minNonSyncEigenvalue_le_maxNonSyncEigenvalue`).
2. **Control-Hessian positivity and invertibility**: `posDef_transpose_mul_mul_add` and
   `isUnit_transpose_mul_mul_add` bridging $(B^\top P B + R)$ to canonical
   `Matrix.lqrControlHessian`.
3. **Modified Riccati synchronization synthesis (compiled Proposition 4)**:
   `isSynchronized_riccatiSyncGain`, showing that for $Q \succ 0$, $R \succ 0$, and $P \succ 0$
   solving
   $$P - A^\top P A + \frac{\lambda_{\min}}{\lambda_{\max}}
     A^\top P B (B^\top P B + R)^{-1} B^\top P A - Q = 0,$$
   the gain $K = -\lambda_{\max}^{-1} (B^\top P B + R)^{-1} B^\top P A$ (`riccatiSyncGain`)
   synchronizes the network.
4. **Non-vacuity benchmark**: `exists_openLoopUnstable_synchronized_by_riccatiSyncGain` over a
   three-agent path-graph Laplacian with distinct non-synchronization eigenvalues
   $\lambda_{\min} = 1 < 3 = \lambda_{\max}$ and an open-loop-unstable agent matrix $A$.

## Main declarations

- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.isLeast_minNonSyncEigenvalue`
- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.isGreatest_maxNonSyncEigenvalue`
- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.minNonSyncEigenvalue_pos`
- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.minNonSyncEigenvalue_le_maxNonSyncEigenvalue`
- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.maxNonSyncEigenvalue_pos`
- `Papers.«arxiv-2512.06136».posDef_transpose_mul_mul_add`
- `Papers.«arxiv-2512.06136».isUnit_transpose_mul_mul_add`
- `Papers.«arxiv-2512.06136».isSynchronized_riccatiSyncGain`
- `Papers.«arxiv-2512.06136».exists_openLoopUnstable_synchronized_by_riccatiSyncGain`

## Source correspondence

- Non-synchronization eigenvalue bounds (`ifacconf.tex`, line 237):
  `IsInterconnectionTopology.isLeast_minNonSyncEigenvalue`,
  `IsInterconnectionTopology.isGreatest_maxNonSyncEigenvalue`,
  `IsInterconnectionTopology.minNonSyncEigenvalue_pos`,
  `IsInterconnectionTopology.minNonSyncEigenvalue_le_maxNonSyncEigenvalue`,
  `IsInterconnectionTopology.maxNonSyncEigenvalue_pos`.
- Modified Riccati feedback synthesis (`ifacconf.tex`, Proposition 4, lines 239–274):
  `posDef_transpose_mul_mul_add`, `isUnit_transpose_mul_mul_add`,
  `isSynchronized_riccatiSyncGain`.

## Formalization notes

None.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_06136

/-! ### Extremal Non-Synchronization Eigenvalues -/

/-- Under `IsInterconnectionTopology C μ` with `2 ≤ p`, `minNonSyncEigenvalue C μ` is the least
element of $\sigma(C) \setminus \{\mu\}$. -/
theorem IsInterconnectionTopology.isLeast_minNonSyncEigenvalue {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    IsLeast (spectrum ℝ C \ {μ}) (minNonSyncEigenvalue C μ) := by
  have hcomp : IsCompact (spectrum ℝ C \ {μ}) := Set.Finite.isCompact hC.finite_spectrum_diff
  have hne : (spectrum ℝ C \ {μ}).Nonempty := hC.spectrum_diff_nonempty_iff.mpr hp
  rw [minNonSyncEigenvalue_def]
  exact hcomp.isLeast_sInf hne

/-- Under `IsInterconnectionTopology C μ` with `2 ≤ p`, `maxNonSyncEigenvalue C μ` is the greatest
element of $\sigma(C) \setminus \{\mu\}$. -/
theorem IsInterconnectionTopology.isGreatest_maxNonSyncEigenvalue {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    IsGreatest (spectrum ℝ C \ {μ}) (maxNonSyncEigenvalue C μ) := by
  have hcomp : IsCompact (spectrum ℝ C \ {μ}) := Set.Finite.isCompact hC.finite_spectrum_diff
  have hne : (spectrum ℝ C \ {μ}).Nonempty := hC.spectrum_diff_nonempty_iff.mpr hp
  rw [maxNonSyncEigenvalue_def]
  exact hcomp.isGreatest_sSup hne

/-- Under `IsInterconnectionTopology C μ` with `2 ≤ p`, the smallest non-synchronization
eigenvalue `minNonSyncEigenvalue C μ` is strictly positive. -/
theorem IsInterconnectionTopology.minNonSyncEigenvalue_pos {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    0 < minNonSyncEigenvalue C μ :=
  hC.pos_of_mem_spectrum_diff (hC.isLeast_minNonSyncEigenvalue hp).1

/-- Under `IsInterconnectionTopology C μ` with `2 ≤ p`,
`minNonSyncEigenvalue C μ ≤ maxNonSyncEigenvalue C μ`. -/
theorem IsInterconnectionTopology.minNonSyncEigenvalue_le_maxNonSyncEigenvalue {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    minNonSyncEigenvalue C μ ≤ maxNonSyncEigenvalue C μ :=
  (hC.isGreatest_maxNonSyncEigenvalue hp).2 (hC.isLeast_minNonSyncEigenvalue hp).1

/-- Under `IsInterconnectionTopology C μ` with `2 ≤ p`, the largest non-synchronization
eigenvalue `maxNonSyncEigenvalue C μ` is strictly positive. -/
theorem IsInterconnectionTopology.maxNonSyncEigenvalue_pos {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    0 < maxNonSyncEigenvalue C μ :=
  lt_of_lt_of_le (hC.minNonSyncEigenvalue_pos hp)
    (hC.minNonSyncEigenvalue_le_maxNonSyncEigenvalue hp)

/-! ### Control-Hessian Positivity and Invertibility -/

/-- When `P.PosSemidef` and `R.PosDef`, the matrix $B^\top P B + R$ is positive definite. -/
theorem posDef_transpose_mul_mul_add {n m : Type*} [Fintype n] [Finite m]
    (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    (Bᵀ * P * B + R).PosDef := by
  rw [add_comm]
  exact Matrix.posDef_lqrControlHessian B hR hP

/-- When `P.PosSemidef` and `R.PosDef`, the matrix $B^\top P B + R$ is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_mul_add {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    IsUnit (Bᵀ * P * B + R) := by
  rw [add_comm]
  exact Matrix.isUnit_lqrControlHessian B hR hP

/-! ### Modified Riccati Feedback Synthesis (Proposition 4) -/

private lemma riccatiSync_stein_identity {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q P : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (hP : P.PosDef) (lmin lmax r : ℝ)
    (hRicc : P - Aᵀ * P * A +
      (lmin / lmax) • (Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A) - Q = 0) :
    let Kstar := Matrix.lqrGain A B R P
    let S := Matrix.lqrControlHessian B R P
    let K := -(1 / lmax) • Kstar
    let α := r / lmax
    let αmin := lmin / lmax
    P - (A + r • (B * K))ᵀ * P * (A + r • (B * K)) =
      Q + (2 * α - α ^ 2 - αmin) • (Kstarᵀ * S * Kstar) + (α ^ 2) • (Kstarᵀ * R * Kstar) := by
  intro Kstar S K α αmin
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hSunit : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP.posSemidef
  have hSK : S * Kstar = Bᵀ * P * A :=
    Matrix.lqrControlHessian_mul_lqrGain A B hSunit
  have hKTS : Kstarᵀ * S = Aᵀ * P * B :=
    Matrix.transpose_lqrGain_mul_lqrControlHessian A B hRsymm hPsymm hSunit
  have hS_comm : Bᵀ * P * B + R = S := by
    dsimp only [S]
    rw [Matrix.lqrControlHessian_def, add_comm]
  have hRicc_term : Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A = Kstarᵀ * S * Kstar := by
    rw [hS_comm, ← hKTS]
    have hinv : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSunit)
    calc
      Kstarᵀ * S * S⁻¹ * Bᵀ * P * A
          = Kstarᵀ * (S * S⁻¹) * (Bᵀ * P * A) := by simp only [Matrix.mul_assoc]
      _ = Kstarᵀ * (Bᵀ * P * A) := by rw [hinv, Matrix.mul_one]
      _ = Kstarᵀ * (S * Kstar) := by rw [hSK]
      _ = Kstarᵀ * S * Kstar := by simp only [Matrix.mul_assoc]
  have hP_sub : P - Aᵀ * P * A = Q - αmin • (Kstarᵀ * S * Kstar) := by
    rw [hRicc_term] at hRicc
    have h1 : P - Aᵀ * P * A + αmin • (Kstarᵀ * S * Kstar) = Q := sub_eq_zero.mp hRicc
    exact eq_sub_of_add_eq h1
  let M : Matrix (Fin n) (Fin n) ℝ := B * Kstar
  have hcl : A + r • (B * K) = A - α • M := by
    dsimp only [K, M, α]
    rw [Matrix.mul_smul, smul_smul, mul_neg, mul_one_div, neg_smul, sub_eq_add_neg]
  have hAPM : Aᵀ * P * M = Kstarᵀ * S * Kstar := by
    dsimp only [M]
    rw [← Matrix.mul_assoc (Aᵀ * P) B Kstar, ← hKTS]
  have hMPA : Mᵀ * P * A = Kstarᵀ * S * Kstar := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.mul_assoc Kstarᵀ Bᵀ P,
      Matrix.mul_assoc Kstarᵀ (Bᵀ * P) A, ← hSK, Matrix.mul_assoc]
  have hMPM : Mᵀ * P * M = Kstarᵀ * S * Kstar - Kstarᵀ * R * Kstar := by
    dsimp only [M]
    have hBPB : Bᵀ * P * B = S - R := by
      dsimp only [S]
      rw [Matrix.lqrControlHessian_def, add_sub_cancel_left]
    calc
      (B * Kstar)ᵀ * P * (B * Kstar)
          = Kstarᵀ * (Bᵀ * P * B) * Kstar := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = Kstarᵀ * (S - R) * Kstar := by rw [hBPB]
      _ = Kstarᵀ * S * Kstar - Kstarᵀ * R * Kstar := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hcl]
  have hexp : (A - α • M)ᵀ * P * (A - α • M) =
      Aᵀ * P * A - α • (Aᵀ * P * M) - α • (Mᵀ * P * A) + (α * α) • (Mᵀ * P * M) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    abel
  rw [hexp, hAPM, hMPA, hMPM]
  ext i j
  have hP_ij := congrFun (congrFun hP_sub i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hP_ij ⊢
  linear_combination hP_ij

private lemma posDef_stein_riccatiSyncGain_of_mem_Icc {p n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ r : ℝ}
    {Q P : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hRicc : P - Aᵀ * P * A +
      (minNonSyncEigenvalue C μ / maxNonSyncEigenvalue C μ) •
        (Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A) - Q = 0)
    (hr_min : minNonSyncEigenvalue C μ ≤ r) (hr_max : r ≤ maxNonSyncEigenvalue C μ) :
    (P - (A + r • (B * riccatiSyncGain A B C μ R P))ᵀ * P *
      (A + r • (B * riccatiSyncGain A B C μ R P))).PosDef := by
  let lmin := minNonSyncEigenvalue C μ
  let lmax := maxNonSyncEigenvalue C μ
  let Kstar := Matrix.lqrGain A B R P
  let S := Matrix.lqrControlHessian B R P
  let α := r / lmax
  let αmin := lmin / lmax
  have hlmin_pos : 0 < lmin := hC.minNonSyncEigenvalue_pos hp
  have hlmax_pos : 0 < lmax := hC.maxNonSyncEigenvalue_pos hp
  have hr_pos : 0 < r := lt_of_lt_of_le hlmin_pos hr_min
  have hα_nonneg : 0 ≤ α := div_nonneg hr_pos.le hlmax_pos.le
  have hαmin_le : αmin ≤ α := div_le_div_of_nonneg_right hr_min hlmax_pos.le
  have hα_le_one : α ≤ 1 := div_le_one_of_le₀ hr_max hlmax_pos.le
  have hcoeff : 0 ≤ 2 * α - α ^ 2 - αmin := by nlinarith
  have hS_psd : S.PosSemidef := (Matrix.posDef_lqrControlHessian B hR hP.posSemidef).posSemidef
  have hKSK : (Kstarᵀ * S * Kstar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_psd.conjTranspose_mul_mul_same Kstar
  have hKRK : (Kstarᵀ * R * Kstar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same Kstar
  rw [riccatiSyncGain_def, riccatiSync_stein_identity A B hR hP lmin lmax r hRicc]
  exact (hQ.add_posSemidef (hKSK.smul hcoeff)).add_posSemidef (hKRK.smul (sq_nonneg α))

/-- **Modified Riccati feedback synthesis (Proposition 4)**: if $Q \succ 0$, $R \succ 0$, and
$P \succ 0$ solve the modified discrete-time algebraic Riccati equation
$$P - A^\top P A + \frac{\lambda_{\min}}{\lambda_{\max}}
  A^\top P B (B^\top P B + R)^{-1} B^\top P A - Q = 0,$$
then `riccatiSyncGain A B C μ R P` synchronizes the homogeneous network `IsSynchronized A B C`. -/
theorem isSynchronized_riccatiSyncGain
    {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    {Q P : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hRicc : P - Aᵀ * P * A +
      (minNonSyncEigenvalue C μ / maxNonSyncEigenvalue C μ) •
        (Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A) - Q = 0) :
    IsSynchronized A B C (riccatiSyncGain A B C μ R P) := by
  rw [isSynchronized_iff_forall_isSchurStable hC]
  intro r hr
  refine isSchurStable_of_posDef_stein hP ?_
  exact posDef_stein_riccatiSyncGain_of_mem_Icc hC hp hQ hR hP hRicc
    ((hC.isLeast_minNonSyncEigenvalue hp).2 hr)
    ((hC.isGreatest_maxNonSyncEigenvalue hp).2 hr)

/-! ### Non-Vacuity Witness Over a Three-Agent Path Graph -/

private def pathGraphLaplacian3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]]

@[simp]
private lemma pathGraphLaplacian3_apply (i j : Fin 3) :
    pathGraphLaplacian3 i j =
      (![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] : Fin 3 → Fin 3 → ℝ) i j :=
  rfl

private lemma charpoly_pathGraphLaplacian3 :
    pathGraphLaplacian3.charpoly = X * (X - Polynomial.C 1) * (X - Polynomial.C 3) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [pathGraphLaplacian3_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C]
  norm_num
  ring

private lemma isInterconnectionTopology_pathGraphLaplacian3 :
    IsInterconnectionTopology pathGraphLaplacian3 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three];
      norm_num
  · rw [charpoly_pathGraphLaplacian3, mul_assoc,
      Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero
        (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 3))),
      show (X : ℝ[X]) = X - Polynomial.C 0 by simp, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero]
    · simp
    · simp [Polynomial.IsRoot.def]
  · intro z hz hz0
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
      charpoly_pathGraphLaplacian3] at hz
    simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with (rfl | hz1) | hz3
    · exact absurd rfl hz0
    · have hz_eq : z = 1 := sub_eq_zero.mp hz1
      subst hz_eq
      exact ⟨by simp, by norm_num⟩
    · have hz_eq : z = 3 := sub_eq_zero.mp hz3
      subst hz_eq
      exact ⟨by simp, by norm_num⟩

private lemma mem_spectrum_pathGraphLaplacian3_iff (r : ℝ) :
    r ∈ spectrum ℝ pathGraphLaplacian3 \ {0} ↔ r = 1 ∨ r = 3 := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_pathGraphLaplacian3]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  aesop

private lemma minNonSyncEigenvalue_pathGraphLaplacian3 :
    minNonSyncEigenvalue pathGraphLaplacian3 0 = 1 := by
  have hleast := isInterconnectionTopology_pathGraphLaplacian3.isLeast_minNonSyncEigenvalue
    (by decide)
  have h1 : (1 : ℝ) ∈ spectrum ℝ pathGraphLaplacian3 \ {0} :=
    (mem_spectrum_pathGraphLaplacian3_iff 1).mpr (Or.inl rfl)
  have hmem := (mem_spectrum_pathGraphLaplacian3_iff _).mp hleast.1
  have hle : minNonSyncEigenvalue pathGraphLaplacian3 0 ≤ 1 := hleast.2 h1
  rcases hmem with h | h <;> linarith

private lemma maxNonSyncEigenvalue_pathGraphLaplacian3 :
    maxNonSyncEigenvalue pathGraphLaplacian3 0 = 3 := by
  have hgreat := isInterconnectionTopology_pathGraphLaplacian3.isGreatest_maxNonSyncEigenvalue
    (by decide)
  have h3 : (3 : ℝ) ∈ spectrum ℝ pathGraphLaplacian3 \ {0} :=
    (mem_spectrum_pathGraphLaplacian3_iff 3).mpr (Or.inr rfl)
  have hmem := (mem_spectrum_pathGraphLaplacian3_iff _).mp hgreat.1
  have hge : 3 ≤ maxNonSyncEigenvalue pathGraphLaplacian3 0 := hgreat.2 h3
  rcases hmem with h | h <;> linarith

private lemma inv_smul_one_fin_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [hc]

/-- Non-vacuity benchmark: there exist a $3$-agent path-graph Laplacian topology with distinct
non-synchronization eigenvalues $\lambda_{\min} = 1 < 3 = \lambda_{\max}$, an open-loop-unstable
single-input single-output plant $(A, B)$, and positive definite matrices $(Q, P, R)$ solving the
modified discrete-time algebraic Riccati equation such that `riccatiSyncGain A B C 0 R P`
synchronizes the network. -/
theorem exists_openLoopUnstable_synchronized_by_riccatiSyncGain :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (B : Matrix (Fin 1) (Fin 1) ℝ) (Q P R : Matrix (Fin 1) (Fin 1) ℝ),
      IsInterconnectionTopology C 0 ∧
      Q.PosDef ∧
      R.PosDef ∧
      P.PosDef ∧
      minNonSyncEigenvalue C 0 < maxNonSyncEigenvalue C 0 ∧
      P - Aᵀ * P * A +
        (minNonSyncEigenvalue C 0 / maxNonSyncEigenvalue C 0) •
          (Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A) - Q = 0 ∧
      ¬ A.IsSchurStable ∧
      IsSynchronized A B C (riccatiSyncGain A B C 0 R P) := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := pathGraphLaplacian3
  let A : Matrix (Fin 1) (Fin 1) ℝ := (11 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (111 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let P : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hC : IsInterconnectionTopology C 0 := isInterconnectionTopology_pathGraphLaplacian3
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hmin : minNonSyncEigenvalue C 0 = 1 := minNonSyncEigenvalue_pathGraphLaplacian3
  have hmax : maxNonSyncEigenvalue C 0 = 3 := maxNonSyncEigenvalue_pathGraphLaplacian3
  have hlt_eig : minNonSyncEigenvalue C 0 < maxNonSyncEigenvalue C 0 := by linarith
  have hRicc : P - Aᵀ * P * A +
      (minNonSyncEigenvalue C 0 / maxNonSyncEigenvalue C 0) •
        (Aᵀ * P * B * (Bᵀ * P * B + R)⁻¹ * Bᵀ * P * A) - Q = 0 := by
    have hinv : (Bᵀ * P * B + R)⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hsum : Bᵀ * P * B + R = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [B, P, R]
        norm_num
      rw [hsum]
      exact inv_smul_one_fin_one (by norm_num)
    rw [hmin, hmax, hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [A, B, Q, P]
    norm_num
  have hA_unstable : ¬ A.IsSchurStable := by
    intro hA
    have hspec : ((11 / 10 : ℝ) : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      have htri : (A.map Complex.ofRealHom).IsUpperTriangular := by
        intro i j hij
        fin_cases i
        fin_cases j
        exact absurd hij (lt_irrefl _)
      rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_one]
      simp [A, Polynomial.IsRoot.def]
    have hlt := (isSchurStable_iff_spectrum.mp hA) ((11 / 10 : ℝ) : ℂ) hspec
    norm_num at hlt
  exact ⟨C, A, B, Q, P, R, hC, hQ, hR, hP, hlt_eig, hRicc, hA_unstable,
    isSynchronized_riccatiSyncGain hC (by decide) hQ hR hP hRicc⟩

end Papers.arxiv_2512_06136
