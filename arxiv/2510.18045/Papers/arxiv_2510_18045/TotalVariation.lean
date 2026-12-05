module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ExtrapolatedChambollePock
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2510_18045.CenteredDFT

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 3: Total Variation Reconstruction and Chambolle–Pock Convergence

Formalization of Section 3 (`\label{sec:TV}`, lines 679–855 of `IncompleteFourier_revision.tex`,
`arXiv:2510.18045`): discrete gradient/adjoint (`tvGradCLM`, `tvAdj`, `‖tvGradCLM‖ ^ 2 < 8`),
TV and data-fidelity potentials (`tvPotential` `H`, `tvFidelityPotential` `G`), conjugate `H^*`,
biconjugacy `H^{**} = H`, dual/primal proximals (`tvProjBall`, `tvFourierProx`), saddle-point
existence (`0 ≤ lam`), and global `θ = 1` Chambolle–Pock convergence.

## Main declarations

- `matToEucl`, `euclToMat`, `matPairToDual`, `dualToMatPair`, `tvGradCLM`,
  `tvGradCLM_adjoint_apply`, `inner_tvGrad_eq_tvAdj`, `paperClaimedTVAdj_not_adjoint`,
  `norm_sq_tvGradCLM_lt_eight`.
- `tvPotential`, `fenchelConjugate_tvPotential`, `fenchelConjugate_fenchelConjugate_tvPotential`,
  `proximalOp_fenchelConjugate_tvPotential`, `paperClaimedDualProj_ne_proximalOp`.
- `tvFidelityPotential`, `proximalOp_tvFidelityPotential`, `paperClaimedFix2_not_fixedPoint`,
  `exists_isMinOn_tvObjective`, `exists_isSaddlePoint_tv`, `chambollePockStep_tv_eq`,
  `algTV_converges`, `paperClaimedStepSize_gt_one`, `paperClaimedStepSize_violates_cp_bound`.

## Source correspondence & errata

- Section 3: (\ref{DN})–(\ref{FB}), Algorithm `\label{algTV}`.
- Errata (`README.md#formalization-notes`): L702 missing `√`; L720 `ℝ^{M × N}`; L751/L839
  `paperClaimedTVAdj_not_adjoint`; L760/L839 `paperClaimedFix2_not_fixedPoint`; L821 `F_M` for
  `F_M⁻¹`; L823/L829 `A D_M` for `A D_Mᵀ`; L832 `paperClaimedDualProj_ne_proximalOp`; L843
  overwrite typo; L854 `paperClaimedStepSize_gt_one`, `paperClaimedStepSize_violates_cp_bound`.
-/

public section

open Filter Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal InnerProductSpace

namespace Papers.arxiv_2510_18045

/-! ### 1. Isometric Euclidean Coordinates, Discrete Gradient, Adjoint, and Norm Bound -/

section GradientAndAdjoint

/-- Embed a real `N × M` matrix into `EuclideanSpace ℝ (Fin N × Fin M)`. -/
def matToEucl {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : EuclideanSpace ℝ (Fin N × Fin M) :=
  WithLp.toLp 2 (fun p : Fin N × Fin M ↦ A p.1 p.2)

/-- Extract a real `N × M` matrix from `EuclideanSpace ℝ (Fin N × Fin M)`. -/
def euclToMat {N M : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin M)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ x (i, j)

theorem matToEucl_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    matToEucl A = WithLp.toLp 2 (fun p : Fin N × Fin M ↦ A p.1 p.2) := (rfl)
theorem euclToMat_def {N M : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    euclToMat x = Matrix.of fun i j ↦ x (i, j) := (rfl)
@[simp] theorem euclToMat_matToEucl {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    euclToMat (matToEucl A) = A := by ext i j; rfl
@[simp] theorem matToEucl_euclToMat {N M : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    matToEucl (euclToMat x) = x := by ext ⟨i, j⟩; rfl
@[simp] theorem euclToMat_zero (N M : ℕ) :
    euclToMat (0 : EuclideanSpace ℝ (Fin N × Fin M)) = 0 := by ext i j; rfl
theorem euclToMat_add {N M : ℕ} (x y : EuclideanSpace ℝ (Fin N × Fin M)) :
    euclToMat (x + y) = euclToMat x + euclToMat y := by ext i j; rfl
theorem euclToMat_sub {N M : ℕ} (x y : EuclideanSpace ℝ (Fin N × Fin M)) :
    euclToMat (x - y) = euclToMat x - euclToMat y := by ext i j; rfl
theorem euclToMat_smul {N M : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    euclToMat (c • x) = c • euclToMat x := by ext i j; rfl
@[simp] theorem matToEucl_zero (N M : ℕ) :
    matToEucl (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by ext ⟨i, j⟩; rfl
theorem matToEucl_add {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    matToEucl (A + B) = matToEucl A + matToEucl B := by ext ⟨i, j⟩; rfl
theorem matToEucl_sub {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    matToEucl (A - B) = matToEucl A - matToEucl B := by ext ⟨i, j⟩; rfl
theorem matToEucl_smul {N M : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    matToEucl (c • A) = c • matToEucl A := by ext ⟨i, j⟩; rfl

/-- `matToEucl` preserves the Frobenius inner product. -/
theorem inner_matToEucl {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    ⟪matToEucl A, matToEucl B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [matToEucl_def, mul_comm]

/-- `euclToMat` preserves the Frobenius inner product. -/
theorem inner_euclToMat {N M : ℕ} (x y : EuclideanSpace ℝ (Fin N × Fin M)) :
    ⟪euclToMat x, euclToMat y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simpa using (inner_matToEucl (euclToMat x) (euclToMat y)).symm

private lemma frobenius_norm_sq_real {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin M, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

@[simp] theorem norm_matToEucl {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : ‖matToEucl A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToEucl]
@[simp] theorem norm_euclToMat {N M : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    ‖euclToMat x‖ = ‖x‖ := by simpa using (norm_matToEucl (euclToMat x)).symm

/-- Embed a pair of `N × M` matrices into the dual Hilbert `L²` product space. -/
def matPairToDual {N M : ℕ} (p : Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M)) :=
  WithLp.toLp 2 (matToEucl p.1, matToEucl p.2)

/-- Extract a pair of `N × M` matrices from the dual Hilbert `L²` product space. -/
def dualToMatPair {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ :=
  (euclToMat (WithLp.ofLp y).1, euclToMat (WithLp.ofLp y).2)

@[simp] theorem dualToMatPair_matPairToDual {N M : ℕ}
    (p : Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ) :
    dualToMatPair (matPairToDual p) = p := by ext i j <;> rfl
@[simp] theorem matPairToDual_dualToMatPair {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    matPairToDual (dualToMatPair y) = y := by apply WithLp.ofLp_injective; ext ⟨i, j⟩ <;> rfl
@[simp] theorem tvGrad_zero (N M : ℕ) :
    tvGrad (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by simp [tvGrad_def]
theorem tvGrad_add {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    tvGrad (A + B) = tvGrad A + tvGrad B := by simp [tvGrad_def, Matrix.mul_add, Matrix.add_mul]
theorem tvGrad_sub {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    tvGrad (A - B) = tvGrad A - tvGrad B := by simp [tvGrad_def, Matrix.mul_sub, Matrix.sub_mul]
theorem tvGrad_smul {N M : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    tvGrad (c • A) = c • tvGrad A := by simp [tvGrad_def, Matrix.mul_smul, Matrix.smul_mul]

private lemma dual_inner_eq {N M : ℕ}
    (a b : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    ⟪a, b⟫_ℝ = ⟪(dualToMatPair a).1, (dualToMatPair b).1⟫_ℝ +
      ⟪(dualToMatPair a).2, (dualToMatPair b).2⟫_ℝ := by
  rw [WithLp.prod_inner_apply, ← inner_euclToMat, ← inner_euclToMat]; rfl
private lemma dualToMatPair_sub {N M : ℕ}
    (a b : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    dualToMatPair (a - b) = dualToMatPair a - dualToMatPair b := by ext i j <;> rfl

/-- Frobenius inner product duality between `tvGrad` and the true adjoint `tvAdj`. -/
theorem inner_tvGrad_eq_tvAdj {N M : ℕ} (A X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    ⟪(tvGrad A).1, X₁⟫_ℝ + ⟪(tvGrad A).2, X₂⟫_ℝ = ⟪A, tvAdj X₁ X₂⟫_ℝ := by
  simp only [tvGrad_fst, tvGrad_snd, tvAdj_def, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Finset.sum_mul, mul_add]
  have h1 : (∑ i : Fin N, ∑ j : Fin M, ∑ k : Fin N, diffMatrix N i k * A k j * X₁ i j) =
      ∑ k : Fin N, ∑ j : Fin M, A k j * ∑ i : Fin N, diffMatrix N i k * X₁ i j := by
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans Finset.sum_comm
  have h2 : (∑ i : Fin N, ∑ j : Fin M, ∑ k : Fin M, A i k * diffMatrix M j k * X₂ i j) =
      ∑ i : Fin N, ∑ k : Fin M, A i k * ∑ j : Fin M, X₂ i j * diffMatrix M j k :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm

/-- Concrete `2 × 1` counterexample refuting L751/L839's stated adjoint `D_N X₁ + X₂ D_Mᵀ`. -/
theorem paperClaimedTVAdj_not_adjoint :
    ∃ (A X₁ X₂ : Matrix (Fin 2) (Fin 1) ℝ),
      ⟪(tvGrad A).1, X₁⟫_ℝ + ⟪(tvGrad A).2, X₂⟫_ℝ ≠ ⟪A, paperClaimedTVAdj X₁ X₂⟫_ℝ :=
  ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, Matrix.of fun i _ ↦ if i = 1 then 1 else 0, 0, by
    simp [tvGrad_fst, tvGrad_snd, paperClaimedTVAdj_def, Matrix.mul_apply, diffMatrix_apply]⟩

private lemma diffMatrix_mul_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : (diffMatrix N * A) i j =
      if h : (i : ℕ) + 1 < N then A ⟨(i : ℕ) + 1, h⟩ j - A i j else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · have hne : (i : Fin N) ≠ ⟨(i : ℕ) + 1, h⟩ := fun e ↦ by simp [Fin.ext_iff] at e
    rw [← Finset.sum_subset (Finset.subset_univ {i, ⟨(i : ℕ) + 1, h⟩}), Finset.sum_pair hne]
    · simp [diffMatrix_apply, h, hne.symm]; ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [diffMatrix_apply, h, hk.1, show (k : ℕ) ≠ (i : ℕ) + 1 from fun v ↦ hk.2 (Fin.ext v)]
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [diffMatrix_apply, h]

private lemma sum_diff_sq_vec_le {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc) ^ 2) ≤
      (4 - 1 / ((n + 1 : ℝ) ^ 2)) * ∑ i : Fin (n + 1), v i ^ 2 := by
  let dS := ∑ i : Fin n, (v i.succ - v i.castSucc) ^ 2
  let pS := ∑ i : Fin n, (v i.succ + v i.castSucc) ^ 2
  have hid : dS + pS =
      4 * ∑ i : Fin (n + 1), v i ^ 2 - 2 * v 0 ^ 2 - 2 * v (Fin.last n) ^ 2 := by
    have hp : dS + pS = 2 * ∑ i : Fin n, v i.succ ^ 2 + 2 * ∑ i : Fin n, v i.castSucc ^ 2 := by
      simp only [dS, pS, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hp, Fin.sum_univ_succ (fun i ↦ v i ^ 2), Fin.sum_univ_castSucc (fun i ↦ v i ^ 2)]
  let w : ℕ → ℝ := fun j ↦ if h : j ≤ n then v ⟨j, Nat.lt_succ_of_le h⟩ else 0
  have hw {j : ℕ} (hj : j ≤ n) : w j = v ⟨j, Nat.lt_succ_of_le hj⟩ := by simp [w, hj]
  have hneg (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  let s : ℕ → ℝ := fun j ↦ if j = 0 then w 0 else (-1 : ℝ) ^ j * (w j + w (j - 1))
  have htele (k : ℕ) : (-1 : ℝ) ^ k * w k = ∑ j ∈ Finset.range (k + 1), s j := by
    induction k with
    | zero => simp [s]
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [s, pow_succ]; ring
  have hssq : ∑ j ∈ Finset.range (n + 1), s j ^ 2 = v 0 ^ 2 + pS := by
    rw [Finset.sum_range_succ', add_comm _ (s 0 ^ 2), show s 0 ^ 2 = v 0 ^ 2 by simp [s, hw]]
    refine congrArg (v 0 ^ 2 + ·) <| (Fin.sum_univ_eq_sum_range _ _).symm.trans <|
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show s ((i : ℕ) + 1) = (-1 : ℝ) ^ ((i : ℕ) + 1) * (v i.succ + v i.castSucc) by
      simp only [s, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hw i.isLt,
        hw (Nat.le_of_lt i.isLt)]; rfl, mul_pow, hneg, one_mul]
  have hkb (k : Fin (n + 1)) : v k ^ 2 ≤ (n + 1 : ℝ) * (v 0 ^ 2 + pS) := by
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt; set Rk := Finset.range ((k : ℕ) + 1)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rk s (fun _ ↦ 1)
    simp only [Rk, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hcs
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
      fun j _ _ ↦ sq_nonneg (s j)
    rw [show v k ^ 2 = ((-1 : ℝ) ^ (k : ℕ) * w k) ^ 2 by rw [hw hk, mul_pow, hneg, one_mul],
      htele]
    nlinarith [show (k : ℝ) + 1 ≤ n + 1 by exact_mod_cast Nat.succ_le_succ hk, hssq,
      Finset.sum_nonneg (s := Rk) fun j _ ↦ sq_nonneg (s j),
      mul_comm (∑ j ∈ Rk, s j ^ 2) ((k : ℝ) + 1)]
  have hsum_k : ∑ k : Fin (n + 1), v k ^ 2 ≤ (n + 1 : ℝ) ^ 2 * (v 0 ^ 2 + pS) :=
    (Finset.sum_le_sum fun k _ ↦ hkb k).trans_eq <| by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
  have hdiv := (div_le_iff₀' hpos).2 <| hsum_k.trans <| mul_le_mul_of_nonneg_left
    (by linarith [hid, sq_nonneg (v 0), sq_nonneg (v (Fin.last n))] :
      v 0 ^ 2 + pS ≤ 4 * ∑ i : Fin (n + 1), v i ^ 2 - dS) hpos.le
  linarith [show (∑ k : Fin (n + 1), v k ^ 2) / (n + 1 : ℝ) ^ 2 =
      1 / (n + 1 : ℝ) ^ 2 * ∑ k : Fin (n + 1), v k ^ 2 by ring]

private lemma frobenius_norm_sq_diffMatrix_mul_le {N M : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin M) ℝ) : ‖diffMatrix N * A‖ ^ 2 ≤ (4 - 1 / (N : ℝ) ^ 2) * ‖A‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [frobenius_norm_sq_real, frobenius_norm_sq_real, Finset.sum_comm,
    Finset.sum_comm (f := fun i j ↦ A i j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc, show (diffMatrix (n + 1) * A) (Fin.last n) j ^ 2 = 0 by
      rw [diffMatrix_mul_apply]; simp, add_zero,
    show ∑ i : Fin n, (diffMatrix (n + 1) * A) i.castSucc j ^ 2 =
        ∑ i : Fin n, (A i.succ j - A i.castSucc j) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by simp [diffMatrix_mul_apply, Nat.succ_lt_succ i.isLt]; rfl]
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using sum_diff_sq_vec_le (A · j)

/-- Sharp squared Frobenius bound for `tvGrad` on `N ≥ 1, M ≥ 1` real matrices. -/
theorem norm_sq_tvGrad_le_sub {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖(tvGrad A).1‖ ^ 2 + ‖(tvGrad A).2‖ ^ 2 ≤
      (8 - 1 / (N : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2) * ‖A‖ ^ 2 := by
  simp only [tvGrad_fst, tvGrad_snd]
  have h2 : ‖A * (diffMatrix M)ᵀ‖ ^ 2 ≤ (4 - 1 / (M : ℝ) ^ 2) * ‖A‖ ^ 2 := by
    rw [show A * (diffMatrix M)ᵀ = (diffMatrix M * Aᵀ)ᵀ by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose], Matrix.frobenius_norm_transpose]
    simpa only [Matrix.frobenius_norm_transpose] using frobenius_norm_sq_diffMatrix_mul_le hM Aᵀ
  linarith [frobenius_norm_sq_diffMatrix_mul_le hN A]

/-- For all `N, M`, `‖(tvGrad A).1‖ ^ 2 + ‖(tvGrad A).2‖ ^ 2 ≤ 8 * ‖A‖ ^ 2`. -/
theorem norm_sq_tvGrad_le_eight {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖(tvGrad A).1‖ ^ 2 + ‖(tvGrad A).2‖ ^ 2 ≤ 8 * ‖A‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN <;> rcases Nat.eq_zero_or_pos M with rfl | hM
  <;> try simp [Subsingleton.elim A 0]
  exact (norm_sq_tvGrad_le_sub hN hM A).trans <| mul_le_mul_of_nonneg_right
    (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity,
      show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 by positivity]) (sq_nonneg _)

/-- Strict inequality `‖(tvGrad A).1‖ ^ 2 + ‖(tvGrad A).2‖ ^ 2 < 8 * ‖A‖ ^ 2` for `A ≠ 0`. -/
theorem norm_sq_tvGrad_lt_eight {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : Matrix (Fin N) (Fin M) ℝ} (hA : A ≠ 0) :
    ‖(tvGrad A).1‖ ^ 2 + ‖(tvGrad A).2‖ ^ 2 < 8 * ‖A‖ ^ 2 :=
  (norm_sq_tvGrad_le_sub hN hM A).trans_lt <| mul_lt_mul_of_pos_right
    (by linarith [show (0 : ℝ) < 1 / (N : ℝ) ^ 2 by positivity,
      show (0 : ℝ) < 1 / (M : ℝ) ^ 2 by positivity]) (sq_pos_of_pos (norm_pos_iff.2 hA))

private lemma norm_sq_matPairToDual {N M : ℕ}
    (p : Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ) :
    ‖matPairToDual p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖matToEucl p.1‖ ^ 2 + ‖matToEucl p.2‖ ^ 2 = _
  rw [norm_matToEucl, norm_matToEucl]

/-- Discrete gradient `∇(A) = (D_N A, A D_Mᵀ)` as a continuous linear map on Hilbert spaces. -/
noncomputable def tvGradCLM {N M : ℕ} :
    EuclideanSpace ℝ (Fin N × Fin M) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ matPairToDual (tvGrad (euclToMat x))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective; simp [matPairToDual, euclToMat_add, tvGrad_add, matToEucl_add]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective
        simp [matPairToDual, euclToMat_smul, tvGrad_smul, matToEucl_smul] }
    (Real.sqrt 8) fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 8) (norm_nonneg x))).1 <| by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        change ‖matPairToDual (tvGrad (euclToMat x))‖ ^ 2 ≤ 8 * ‖x‖ ^ 2
        rw [norm_sq_matPairToDual, ← norm_euclToMat x]; exact norm_sq_tvGrad_le_eight _

@[simp] theorem tvGradCLM_apply {N M : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    tvGradCLM x = matPairToDual (tvGrad (euclToMat x)) := (rfl)
theorem tvGradCLM_matToEucl {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    tvGradCLM (matToEucl A) = matPairToDual (tvGrad A) := by simp

/-- Explicit formula for `tvGradCLM.adjoint` via `tvAdj`: `∇^* X = D_Nᵀ X₁ + X₂ D_M`. -/
theorem tvGradCLM_adjoint_apply {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    tvGradCLM.adjoint y =
      matToEucl (tvAdj (euclToMat (WithLp.ofLp y).1) (euclToMat (WithLp.ofLp y).2)) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, tvGradCLM_apply, dual_inner_eq,
    dualToMatPair_matPairToDual, inner_tvGrad_eq_tvAdj, ← matToEucl_euclToMat x, inner_matToEucl,
    matToEucl_euclToMat]; rfl

@[simp] theorem tvGradCLM_adjoint_matPairToDual {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvGradCLM.adjoint (matPairToDual (X₁, X₂)) = matToEucl (tvAdj X₁ X₂) := by
  rw [tvGradCLM_adjoint_apply]; simp [matPairToDual]

/-- Strict operator norm bound `‖tvGradCLM‖ ^ 2 < 8` for `N ≥ 1, M ≥ 1`. -/
theorem norm_sq_tvGradCLM_lt_eight {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ‖tvGradCLM (N := N) (M := M)‖ ^ 2 < 8 := by
  let c : ℝ := 8 - 1 / (N : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2
  have hc_pos : 0 < c := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 N hN
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 M hM
    linarith [div_le_one_of_le₀ hN1 (by positivity : 0 ≤ (N : ℝ) ^ 2),
      div_le_one_of_le₀ hM1 (by positivity : 0 ≤ (M : ℝ) ^ 2)]
  have hop : ‖tvGradCLM (N := N) (M := M)‖ ≤ Real.sqrt c :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).1 <| by
        rw [mul_pow, Real.sq_sqrt hc_pos.le, tvGradCLM_apply, norm_sq_matPairToDual,
          ← norm_euclToMat x]
        exact norm_sq_tvGrad_le_sub hN hM (euclToMat x)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hc_pos.le)).trans_lt
    (by dsimp only [c]; linarith [show (0 : ℝ) < 1 / (N : ℝ) ^ 2 by positivity,
      show (0 : ℝ) < 1 / (M : ℝ) ^ 2 by positivity])

end GradientAndAdjoint

/-! ### 2. Potentials, Conjugate `H^*`, Biconjugate, and Proximal Operators -/

section PotentialsAndProx

private lemma continuous_fin_sum {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : Fin n → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i, f i x) :=
  continuous_multiset_sum Finset.univ.val fun i _ ↦ hf i
private lemma sum_mat_le {N M : ℕ} {f g : Fin N → Fin M → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
private lemma sum_mat_add_le {N M : ℕ} {f g h : Fin N → Fin M → ℝ}
    (hfg : ∀ i j, f i j + g i j ≤ h i j) :
    (∑ i, ∑ j, f i j) + (∑ i, ∑ j, g i j) ≤ ∑ i, ∑ j, h i j := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ hfg i j
private lemma sum_mat_nonpos {N M : ℕ} {f g : Fin N → Fin M → ℝ}
    (hfg : ∀ i j, f i j + g i j ≤ 0) :
    (∑ i, ∑ j, f i j) + (∑ i, ∑ j, g i j) ≤ 0 := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos fun j _ ↦ hfg i j
private lemma mul_sum_mat_add_mul_sum_mat {N M : ℕ} (a b : ℝ) (f g : Fin N → Fin M → ℝ) :
    a * (∑ i, ∑ j, f i j) + b * (∑ i, ∑ j, g i j) = ∑ i, ∑ j, (a * f i j + b * g i j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
private lemma pair_mul_add_mul_le_sqrt (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) :=
  (Real.sqrt_mul (by positivity : 0 ≤ a ^ 2 + b ^ 2) _).symm ▸
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])
private lemma sqrt_add_sq_triangle (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [pair_mul_add_mul_le_sqrt a b c d, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + d ^ 2)]⟩
private lemma sqrt_add_sq_mul (t a b : ℝ) :
    Real.sqrt ((t * a) ^ 2 + (t * b) ^ 2) = |t| * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- Extended-real isotropic TV potential `H(y) = ‖dualToMatPair y‖₁`. -/
noncomputable def tvPotential {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    EReal :=
  let p := dualToMatPair y; (tvNorm1 p.1 p.2 : EReal)

theorem tvPotential_def {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    tvPotential y = (tvNorm1 (dualToMatPair y).1 (dualToMatPair y).2 : EReal) := (rfl)
@[simp] theorem tvPotential_matPairToDual {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvPotential (matPairToDual (X₁, X₂)) = (tvNorm1 X₁ X₂ : EReal) := by simp [tvPotential_def]
theorem tvPotential_ne_bot {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    tvPotential y ≠ ⊥ := EReal.coe_ne_bot _
theorem tvPotential_ne_top {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    tvPotential y ≠ ⊤ := EReal.coe_ne_top _
theorem isProperPotential_tvPotential (N M : ℕ) :
    VariationalAnalysis.IsProperPotential (tvPotential (N := N) (M := M)) :=
  ⟨tvPotential_ne_bot, 0, tvPotential_ne_top 0⟩

/-- `tvNorm1` is convex on the dual Hilbert product space. -/
theorem convexOn_tvNorm1 (N M : ℕ) :
    ConvexOn ℝ Set.univ (fun y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) ×
        EuclideanSpace ℝ (Fin N × Fin M)) ↦
      tvNorm1 (dualToMatPair y).1 (dualToMatPair y).2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [tvNorm1_def, dualToMatPair, euclToMat_def, Matrix.of_apply, smul_eq_mul,
    WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply]; rw [mul_sum_mat_add_mul_sum_mat]
  exact sum_mat_le fun i j ↦ (sqrt_add_sq_triangle _ _ _ _).trans_eq <| by
    rw [sqrt_add_sq_mul, sqrt_add_sq_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The real epigraph of `tvPotential` is convex. -/
theorem convex_epigraph_tvPotential (N M : ℕ) :
    Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) ×
        EuclideanSpace ℝ (Fin N × Fin M)) × ℝ | tvPotential q.1 ≤ q.2} := by
  convert (convexOn_tvNorm1 N M).convex_epigraph using 1
  ext ⟨z, r⟩; simp [tvPotential_def, EReal.coe_le_coe_iff]

/-- `tvNorm1` is continuous on the dual Hilbert product space. -/
theorem continuous_tvNorm1 (N M : ℕ) :
    Continuous (fun y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) ×
        EuclideanSpace ℝ (Fin N × Fin M)) ↦
      tvNorm1 (dualToMatPair y).1 (dualToMatPair y).2) := by
  have hof : Continuous (WithLp.ofLp : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) ×
      EuclideanSpace ℝ (Fin N × Fin M)) → _) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  simp only [tvNorm1_def, dualToMatPair, euclToMat_def, Matrix.of_apply]
  exact continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦ Real.continuous_sqrt.comp
    ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, j)).comp (continuous_fst.comp hof)).pow 2).add
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, j)).comp (continuous_snd.comp hof)).pow 2))

/-- `tvPotential` is lower semicontinuous. -/
theorem lowerSemicontinuous_tvPotential (N M : ℕ) :
    LowerSemicontinuous (tvPotential (N := N) (M := M)) :=
  (continuous_coe_real_ereal.comp (continuous_tvNorm1 N M)).lowerSemicontinuous

theorem tvNormInf_le_iff {N M : ℕ} {X₁ X₂ : Matrix (Fin N) (Fin M) ℝ} {r : ℝ} (hr : 0 ≤ r) :
    tvNormInf X₁ X₂ ≤ r ↔ ∀ i j, Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2) ≤ r := by
  rw [tvNormInf_def]; split_ifs with h
  · exact ⟨fun h' i j ↦ (Finset.sup'_le_iff _ _).1 h' (i, j) (Finset.mem_univ _),
      fun h' ↦ (Finset.sup'_le_iff _ _).2 fun p _ ↦ h' p.1 p.2⟩
  · exact ⟨fun _ i j ↦ absurd ⟨Fin.pos i, Fin.pos j⟩ h, fun _ ↦ hr⟩

theorem lt_tvNormInf_iff {N M : ℕ} {X₁ X₂ : Matrix (Fin N) (Fin M) ℝ} {r : ℝ} (hr : 0 ≤ r) :
    r < tvNormInf X₁ X₂ ↔ ∃ i j, r < Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2) := by
  rw [← not_le, tvNormInf_le_iff hr]; push Not; rfl

private lemma sum_ite_single_matrix {N M : ℕ} (i₀ : Fin N) (j₀ : Fin M) (f : Fin N → Fin M → ℝ) :
    (∑ i : Fin N, ∑ j : Fin M, if i = i₀ ∧ j = j₀ then f i j else 0) = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀] <;> simp +contextual

/-- Conjugate of the TV potential: `H^*(y) = 0` when `‖dualToMatPair y‖_∞ ≤ 1`,
and `⊤` otherwise. -/
theorem fenchelConjugate_tvPotential {N M : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) y =
      if tvNormInf (dualToMatPair y).1 (dualToMatPair y).2 ≤ 1 then (0 : EReal) else ⊤ := by
  split_ifs with hy
  · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun c ↦ ?_)
      (by simpa [tvPotential_def, dualToMatPair, tvNorm1_def] using
        TauCeti.sub_le_fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) 0 y)
    rw [innerₗ_apply_apply, dual_inner_eq, tvPotential_def, ← EReal.coe_sub, ← EReal.coe_zero,
      EReal.coe_le_coe_iff, sub_nonpos]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, tvNorm1_def]
    refine sum_mat_add_le fun i j ↦ ?_
    have hyij : Real.sqrt ((dualToMatPair y).1 i j ^ 2 + (dualToMatPair y).2 i j ^ 2) ≤ 1 :=
      (tvNormInf_le_iff zero_le_one).1 hy i j
    linarith [pair_mul_add_mul_le_sqrt ((dualToMatPair c).1 i j) ((dualToMatPair c).2 i j)
        ((dualToMatPair y).1 i j) ((dualToMatPair y).2 i j),
      mul_le_mul_of_nonneg_left hyij
        (Real.sqrt_nonneg ((dualToMatPair c).1 i j ^ 2 + (dualToMatPair c).2 i j ^ 2))]
  · obtain ⟨i₀, j₀, hij⟩ := (lt_tvNormInf_iff zero_le_one).1 (not_le.1 hy)
    set y₁ := (dualToMatPair y).1; set y₂ := (dualToMatPair y).2
    set r := Real.sqrt (y₁ i₀ j₀ ^ 2 + y₂ i₀ j₀ ^ 2); have hr_gt : 1 < r := hij
    by_contra hne_top
    set M₀ := (TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) y).toReal
    set t := (|M₀| + 1) / (r * (r - 1))
    have ht_pos : 0 < t := div_pos (by positivity) (mul_pos (zero_lt_one.trans hr_gt)
      (sub_pos.2 hr_gt))
    let c := matPairToDual (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then t * y₁ i₀ j₀ else 0,
      Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then t * y₂ i₀ j₀ else 0)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) c y
    rw [← EReal.coe_toReal hne_top (TauCeti.fenchelConjugate_ne_bot (innerₗ _)
      (tvPotential_ne_top 0) y), innerₗ_apply_apply, dual_inner_eq, tvPotential_def,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    have hinner_c : ⟪(dualToMatPair c).1, y₁⟫_ℝ + ⟪(dualToMatPair c).2, y₂⟫_ℝ = t * r ^ 2 := by
      simp only [c, dualToMatPair_matPairToDual, Matrix.frobenius_real_inner_eq_sum_mul,
        Matrix.of_apply, ite_mul, zero_mul, sum_ite_single_matrix]
      rw [show t * y₁ i₀ j₀ * y₁ i₀ j₀ + t * y₂ i₀ j₀ * y₂ i₀ j₀ =
        t * (y₁ i₀ j₀ ^ 2 + y₂ i₀ j₀ ^ 2) by ring, Real.sq_sqrt (by positivity)]
    have hnorm_c : tvNorm1 (dualToMatPair c).1 (dualToMatPair c).2 = t * r := by
      simp only [c, dualToMatPair_matPairToDual, tvNorm1_def, Matrix.of_apply]
      rw [show (∑ i : Fin N, ∑ j : Fin M, Real.sqrt ((if i = i₀ ∧ j = j₀ then t * y₁ i₀ j₀
            else 0) ^ 2 + (if i = i₀ ∧ j = j₀ then t * y₂ i₀ j₀ else 0) ^ 2)) =
          ∑ i : Fin N, ∑ j : Fin M, if i = i₀ ∧ j = j₀
            then Real.sqrt ((t * y₁ i₀ j₀) ^ 2 + (t * y₂ i₀ j₀) ^ 2) else 0
        from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
        sum_ite_single_matrix, sqrt_add_sq_mul, abs_of_nonneg ht_pos.le]
    have hprod : t * (r * (r - 1)) = |M₀| + 1 := by
      dsimp only [t]; field_simp [((mul_pos (zero_lt_one.trans hr_gt) (sub_pos.2 hr_gt))).ne']
    rw [hinner_c, hnorm_c] at hsub; linarith [le_abs_self M₀]

@[simp] theorem fenchelConjugate_tvPotential_matPairToDual {N M : ℕ}
    (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) (matPairToDual (X₁, X₂)) =
      if tvNormInf X₁ X₂ ≤ 1 then (0 : EReal) else ⊤ := by
  rw [fenchelConjugate_tvPotential, dualToMatPair_matPairToDual]

/-- Biconjugacy `H^{**} = H` via Fenchel–Moreau. -/
theorem fenchelConjugate_fenchelConjugate_tvPotential (N M : ℕ) :
    TauCeti.fenchelConjugate (innerₗ _)
        (TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M))) =
      tvPotential (N := N) (M := M) :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_tvPotential N M) (lowerSemicontinuous_tvPotential N M) tvPotential_ne_bot

/-- Dual proximal operator of `H^*`: pixelwise projection onto the `ℓ_∞` unit ball. -/
theorem proximalOp_fenchelConjugate_tvPotential {N M : ℕ} {σ : ℝ≥0} (hσ : 0 < σ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M))) σ y =
      matPairToDual (tvProjBall (dualToMatPair y).1 (dualToMatPair y).2) := by
  have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    (isProperPotential_tvPotential N M) (convex_epigraph_tvPotential N M)
    (lowerSemicontinuous_tvPotential N M)
  symm; rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
    TauCeti.mem_subdifferential_iff]
  set p := matPairToDual (tvProjBall (dualToMatPair y).1 (dualToMatPair y).2)
  have hp_val : TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M)) p = 0 := by
    rw [fenchelConjugate_tvPotential, ite_eq_left ((tvNormInf_le_iff zero_le_one).2 fun i j ↦ by
      simp only [p, dualToMatPair_matPairToDual, tvProjBall_def, Matrix.of_apply]
      set r := Real.sqrt ((dualToMatPair y).1 i j ^ 2 + (dualToMatPair y).2 i j ^ 2)
      have hd : 0 < max 1 r := zero_lt_one.trans_le (le_max_left 1 r)
      rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le,
        div_le_one hd]; exact le_max_right 1 r)]
  refine ⟨hreg.1.ne_bot p, hp_val ▸ EReal.coe_ne_top 0, fun w ↦ ?_⟩
  rw [hp_val, zero_add, fenchelConjugate_tvPotential]; split_ifs with hw
  · have hw' := (tvNormInf_le_iff zero_le_one).1 hw
    rw [innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (NNReal.coe_pos.2 hσ).le) ?_
    rw [dual_inner_eq, dualToMatPair_sub, dualToMatPair_sub]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Prod.fst_sub, Prod.snd_sub,
      Matrix.sub_apply]
    refine sum_mat_nonpos fun i j ↦ ?_
    set y₁ := (dualToMatPair y).1 i j; set y₂ := (dualToMatPair y).2 i j
    set w₁ := (dualToMatPair w).1 i j; set w₂ := (dualToMatPair w).2 i j
    set r := Real.sqrt (y₁ ^ 2 + y₂ ^ 2)
    rw [show (dualToMatPair p).1 i j = y₁ / max 1 r by simp [p, tvProjBall_def, y₁, y₂, r],
      show (dualToMatPair p).2 i j = y₂ / max 1 r by simp [p, tvProjBall_def, y₁, y₂, r]]
    by_cases hr : r ≤ 1
    · rw [max_eq_left hr]; simp
    · have hr_gt : 1 < r := not_le.1 hr; rw [max_eq_right hr_gt.le]
      have hcs := (pair_mul_add_mul_le_sqrt y₁ y₂ w₁ w₂).trans
        (mul_le_of_le_one_right (by positivity) (hw' i j))
      rw [show (w₁ - y₁ / r) * (y₁ - y₁ / r) + (w₂ - y₂ / r) * (y₂ - y₂ / r) =
          (r - 1) / r * ((y₁ * w₁ + y₂ * w₂) - r) by
        field_simp [(zero_lt_one.trans hr_gt).ne']
        nlinarith [(Real.sq_sqrt (by positivity : 0 ≤ y₁ ^ 2 + y₂ ^ 2)).symm]]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 hr_gt.le) (by positivity))
        (sub_nonpos.2 hcs)
  · exact le_top

@[simp] theorem proximalOp_fenchelConjugate_tvPotential_matPairToDual {N M : ℕ} {σ : ℝ≥0}
    (hσ : 0 < σ) (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := N) (M := M))) σ
        (matPairToDual (X₁, X₂)) = matPairToDual (tvProjBall X₁ X₂) := by
  rw [proximalOp_fenchelConjugate_tvPotential hσ, dualToMatPair_matPairToDual]

/-- Global `‖·‖_∞` normalization from Algorithm 3.1 Step 1 (L832) for refutation. -/
noncomputable def paperClaimedDualProj {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ :=
  let s := max 1 (tvNormInf X₁ X₂); (s⁻¹ • X₁, s⁻¹ • X₂)

theorem paperClaimedDualProj_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    paperClaimedDualProj X₁ X₂ =
      ((max 1 (tvNormInf X₁ X₂))⁻¹ • X₁, (max 1 (tvNormInf X₁ X₂))⁻¹ • X₂) := (rfl)

/-- Concrete `2 × 1` counterexample refuting Algorithm 3.1 Step 1 (L832) against `tvProjBall`. -/
theorem paperClaimedDualProj_ne_proximalOp :
    ∃ X₁ X₂ : Matrix (Fin 2) (Fin 1) ℝ, ∀ {σ : ℝ≥0}, 0 < σ →
      matPairToDual (paperClaimedDualProj X₁ X₂) ≠
        VariationalAnalysis.proximalOp
          (TauCeti.fenchelConjugate (innerₗ _) (tvPotential (N := 2) (M := 1))) σ
          (matPairToDual (X₁, X₂)) ∧
      ‖matPairToDual (X₁, X₂) - matPairToDual (tvProjBall X₁ X₂)‖ <
        ‖matPairToDual (X₁, X₂) - matPairToDual (paperClaimedDualProj X₁ X₂)‖ := by
  let X₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
  let X₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
  refine ⟨X₁, X₂, fun {σ} hσ ↦ ?_⟩
  have hnorm_inf : tvNormInf X₁ X₂ = 2 := le_antisymm
    ((tvNormInf_le_iff (by norm_num)).2 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [X₁, X₂])
    (by simp only [tvNormInf_def, Nat.zero_lt_succ, and_self, ↓reduceDIte]
        exact Finset.le_sup' (fun p : Fin 2 × Fin 1 ↦ Real.sqrt (X₁ p.1 p.2 ^ 2 + X₂ p.1 p.2 ^ 2))
          (Finset.mem_univ ((0, 0) : Fin 2 × Fin 1)) |>.trans_eq' (by simp [X₁, X₂]))
  have hsub (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 1) ℝ) :
      ‖matPairToDual (A₁, A₂) - matPairToDual (B₁, B₂)‖ ^ 2 = ‖A₁ - B₁‖ ^ 2 + ‖A₂ - B₂‖ ^ 2 := by
    rw [show matPairToDual (A₁, A₂) - matPairToDual (B₁, B₂) = matPairToDual (A₁ - B₁, A₂ - B₂) by
      apply WithLp.ofLp_injective; simp [matPairToDual, matToEucl_sub], norm_sq_matPairToDual]
  have hdist_proj : ‖matPairToDual (X₁, X₂) - matPairToDual (tvProjBall X₁ X₂)‖ ^ 2 = 1 := by
    rw [hsub, frobenius_norm_sq_real, frobenius_norm_sq_real]
    simp [tvProjBall_def, X₁, X₂, Fin.sum_univ_two]; norm_num
  have hdist_glob :
      ‖matPairToDual (X₁, X₂) - matPairToDual (paperClaimedDualProj X₁ X₂)‖ ^ 2 = 5 / 4 := by
    rw [hsub, frobenius_norm_sq_real, frobenius_norm_sq_real]
    simp [paperClaimedDualProj_def, hnorm_inf, X₁, X₂, Fin.sum_univ_two]; norm_num
  have hlt : ‖matPairToDual (X₁, X₂) - matPairToDual (tvProjBall X₁ X₂)‖ <
      ‖matPairToDual (X₁, X₂) - matPairToDual (paperClaimedDualProj X₁ X₂)‖ := by
    nlinarith [norm_nonneg (matPairToDual (X₁, X₂) - matPairToDual (tvProjBall X₁ X₂)),
      norm_nonneg (matPairToDual (X₁, X₂) - matPairToDual (paperClaimedDualProj X₁ X₂))]
  exact ⟨fun heq ↦ lt_irrefl _ <| by
    rw [proximalOp_fenchelConjugate_tvPotential_matPairToDual hσ] at heq; rwa [heq] at hlt, hlt⟩

/-- Witness showing `tvProjBall` projects onto the `tvNormInf ≤ 1` ball (`L779`), not the
Frobenius norm unit ball (`L781` prose slip): for `X₁ = ![2, 1], X₂ = 0`, `‖tvProjBall‖_F^2 = 2`. -/
theorem tvProjBall_not_frobenius_unit_ball :
    let X₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
    let X₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
    tvNormInf (tvProjBall X₁ X₂).1 (tvProjBall X₁ X₂).2 ≤ 1 ∧
      1 < ‖matPairToDual (tvProjBall X₁ X₂)‖ ^ 2 := by
  let X₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
  let X₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
  refine ⟨(tvNormInf_le_iff zero_le_one).2 fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [tvProjBall_def]
  · rw [norm_sq_matPairToDual, frobenius_norm_sq_real, frobenius_norm_sq_real]
    simp [tvProjBall_def, Fin.sum_univ_two]

/-- Extended-real Fourier data-fidelity potential
`G(x) = tvDataFidelity lam P Ahat (euclToMat x)`. -/
noncomputable def tvFidelityPotential {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N × Fin M)) : EReal :=
  (tvDataFidelity lam P Ahat (euclToMat x) : EReal)

theorem tvFidelityPotential_def {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    tvFidelityPotential lam P Ahat x = (tvDataFidelity lam P Ahat (euclToMat x) : EReal) := (rfl)
@[simp] theorem tvFidelityPotential_matToEucl {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℝ) :
    tvFidelityPotential lam P Ahat (matToEucl Z) = (tvDataFidelity lam P Ahat Z : EReal) := by
  simp [tvFidelityPotential_def]
theorem tvFidelityPotential_ne_bot {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    tvFidelityPotential lam P Ahat x ≠ ⊥ := EReal.coe_ne_bot _
theorem tvFidelityPotential_ne_top {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    tvFidelityPotential lam P Ahat x ≠ ⊤ := EReal.coe_ne_top _
theorem isProperPotential_tvFidelityPotential {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    VariationalAnalysis.IsProperPotential (tvFidelityPotential lam P Ahat) :=
  ⟨tvFidelityPotential_ne_bot lam P Ahat, 0, tvFidelityPotential_ne_top lam P Ahat 0⟩

private lemma ofRealMatrix_add {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    ofRealMatrix (A + B) = ofRealMatrix A + ofRealMatrix B := by ext i j; simp
private lemma ofRealMatrix_sub {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℝ) :
    ofRealMatrix (A - B) = ofRealMatrix A - ofRealMatrix B := by ext i j; simp
private lemma ofRealMatrix_smul {N M : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    ofRealMatrix (c • A) = (c : ℂ) • ofRealMatrix A := by ext i j; simp

private lemma convexOn_complex_norm_sq (a b : ℂ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h1 : 0 ≤ t * (1 - t) * ‖a - b‖ ^ 2 := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1))
    (sq_nonneg _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 ⊢; nlinarith

/-- `tvDataFidelity` is convex on `EuclideanSpace ℝ (Fin N × Fin M)` when `0 ≤ lam`. -/
theorem convexOn_tvDataFidelity {N M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin N × Fin M) ↦
      tvDataFidelity lam P Ahat (euclToMat x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [tvDataFidelity_def, smul_eq_mul]
  rw [show dft2D (ofRealMatrix (euclToMat (a • x + b • y))) =
      (a : ℂ) • dft2D (ofRealMatrix (euclToMat x)) +
        (b : ℂ) • dft2D (ofRealMatrix (euclToMat y)) by
    rw [euclToMat_add, euclToMat_smul, euclToMat_smul, ofRealMatrix_add, ofRealMatrix_smul,
      ofRealMatrix_smul, dft2D_add, dft2D_smul, dft2D_smul],
    show ∀ s₁ s₂ : ℝ, a * (lam / 2 * s₁) + b * (lam / 2 * s₂) = lam / 2 * (a * s₁ + b * s₂) by
      intro _ _; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum_mat_add_mul_sum_mat]; refine sum_mat_le fun i j ↦ ?_
  have ha1 : a = 1 - b := by linarith
  rw [show (P i j : ℂ) * (((a : ℂ) • dft2D (ofRealMatrix (euclToMat x)) +
        (b : ℂ) • dft2D (ofRealMatrix (euclToMat y))) i j - Ahat i j) =
      ((1 - b : ℝ) : ℂ) * ((P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat x)) i j - Ahat i j)) +
        (b : ℂ) * ((P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat y)) i j - Ahat i j)) by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha1, Complex.ofReal_sub,
      Complex.ofReal_one]; ring, ha1]
  exact convexOn_complex_norm_sq _ _ b hb (by linarith)

/-- The real epigraph of `tvFidelityPotential` is convex when `0 ≤ lam`. -/
theorem convex_epigraph_tvFidelityPotential {N M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin N × Fin M) × ℝ |
      tvFidelityPotential lam P Ahat q.1 ≤ q.2} := by
  convert (convexOn_tvDataFidelity hlam P Ahat).convex_epigraph using 1
  ext ⟨z, r⟩; simp [tvFidelityPotential_def, EReal.coe_le_coe_iff]

private lemma continuous_dft2D_entry {N M : ℕ} (i : Fin N) (j : Fin M) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N × Fin M) ↦
      dft2D (ofRealMatrix (euclToMat x)) i j) := by
  simp only [dft2D_def, Matrix.mul_apply, ofRealMatrix_apply, euclToMat_def, Matrix.of_apply]
  exact continuous_multiset_sum Finset.univ.val fun s _ ↦
    (continuous_multiset_sum Finset.univ.val fun r _ ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (r, s)))).mul
      continuous_const

/-- `tvDataFidelity` is continuous on `EuclideanSpace ℝ (Fin N × Fin M)`. -/
theorem continuous_tvDataFidelity {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N × Fin M) ↦
      tvDataFidelity lam P Ahat (euclToMat x)) := by
  simp only [tvDataFidelity_def]
  exact continuous_const.mul <| continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦
    ((continuous_const.mul ((continuous_dft2D_entry i j).sub continuous_const)).norm).pow 2

/-- `tvFidelityPotential` is lower semicontinuous. -/
theorem lowerSemicontinuous_tvFidelityPotential {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    LowerSemicontinuous (tvFidelityPotential lam P Ahat) :=
  (continuous_coe_real_ereal.comp (continuous_tvDataFidelity lam P Ahat)).lowerSemicontinuous

private lemma frobenius_inner_dft2D {N M : ℕ} [NeZero N] [NeZero M]
    (A B : Matrix (Fin N) (Fin M) ℂ) : ⟪dft2D A, dft2D B⟫_ℂ = ⟪A, B⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, dft2D_def, dft2D_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (centeredDFT N)ᴴ (centeredDFT N), centeredDFT_conjTranspose_mul_self N,
    Matrix.one_mul, ← Matrix.mul_assoc Aᴴ B (centeredDFT M),
    ← Matrix.mul_assoc (centeredDFT M)ᴴ (Aᴴ * B) (centeredDFT M),
    Matrix.trace_mul_comm ((centeredDFT M)ᴴ * (Aᴴ * B)) (centeredDFT M),
    ← Matrix.mul_assoc (centeredDFT M) (centeredDFT M)ᴴ, centeredDFT_mul_conjTranspose_self M,
    Matrix.one_mul]

private lemma frobenius_real_inner_eq_re_dft2D {N M : ℕ} [NeZero N] [NeZero M]
    (A B : Matrix (Fin N) (Fin M) ℝ) :
    ⟪A, B⟫_ℝ = (⟪dft2D (ofRealMatrix A), dft2D (ofRealMatrix B)⟫_ℂ).re := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, frobenius_inner_dft2D,
    Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ofRealMatrix_apply]

/-- Fourier-domain closed-form proximal operator of the data-fidelity potential `G`. -/
theorem proximalOp_tvFidelityPotential {N M : ℕ} [NeZero N] [NeZero M]
    {τ : ℝ≥0} (hτ : 0 < τ) {lam : ℝ} (hlam : 0 ≤ lam)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP_bin : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hP_sym : ∀ i j, P (negModIdx N i) (negModIdx M j) = P i j)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hA_sym : ∀ i j, Ahat (negModIdx N i) (negModIdx M j) = star (Ahat i j))
    (Z : Matrix (Fin N) (Fin M) ℝ) :
    VariationalAnalysis.proximalOp (tvFidelityPotential lam P Ahat) τ (matToEucl Z) =
      matToEucl (tvFourierProx τ lam P Ahat Z) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let ZStar := tvFourierProx τ lam P Ahat Z; let Zhat := dft2D (ofRealMatrix Z)
  let Q : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j ↦
    (Zhat i j + (((τ : ℝ) * lam * P i j : ℝ) : ℂ) * Ahat i j) /
      (((1 + (τ : ℝ) * lam * P i j : ℝ) : ℂ))
  have hQ_sym : ∀ i j, Q (negModIdx N i) (negModIdx M j) = star (Q i j) := fun i j ↦ by
    simp only [Q, Matrix.of_apply, Zhat, dft2D_ofRealMatrix_negModIdx, hP_sym, hA_sym,
      star_div₀, star_add, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
  have hZStar_dft : dft2D (ofRealMatrix ZStar) = Q := by
    rw [show ofRealMatrix ZStar = idft2D Q by
      simpa only [ZStar, tvFourierProx_def, Zhat, Q] using
        ofRealMatrix_rePartMatrix_idft2D_of_hermitianSymm hQ_sym, dft2D_idft2D]
  have hgrad_id (i : Fin N) (j : Fin M) : ((τ : ℝ)⁻¹ : ℂ) * (Zhat i j - Q i j) =
      (lam : ℂ) * (P i j : ℂ) ^ 2 * (Q i j - Ahat i j) := by
    have hP : P i j ^ 2 = P i j ∧ 0 ≤ P i j := by rcases hP_bin i j with h | h <;> simp [h]
    have hτc : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ_pos.ne'
    have hden : ((1 + (τ : ℝ) * lam * P i j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| by
      have := mul_nonneg (mul_nonneg hτ_pos.le hlam) hP.2; linarith
    have hPs : (P i j : ℂ) ^ 2 = (P i j : ℂ) := by exact_mod_cast hP.1
    simp only [Q, Matrix.of_apply]; field_simp [hden, hτc]; rw [hPs]; push_cast; ring
  symm; rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_tvFidelityPotential lam P Ahat)
    (convex_epigraph_tvFidelityPotential hlam P Ahat)
    (lowerSemicontinuous_tvFidelityPotential lam P Ahat) hτ, TauCeti.mem_subdifferential_iff]
  refine ⟨tvFidelityPotential_ne_bot _ _ _ _, tvFidelityPotential_ne_top _ _ _ _, fun w ↦ ?_⟩
  simp only [tvFidelityPotential_def, euclToMat_matToEucl]
  rw [innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set dW := dft2D (ofRealMatrix (euclToMat w))
  have hinner : (τ : ℝ)⁻¹ * ⟪w - matToEucl ZStar, matToEucl Z - matToEucl ZStar⟫_ℝ =
      ∑ i : Fin N, ∑ j : Fin M, (lam * P i j ^ 2) *
        (starRingEnd ℂ (dW i j - Q i j) * (Q i j - Ahat i j)).re := by
    rw [← matToEucl_euclToMat w, ← matToEucl_sub, ← matToEucl_sub, inner_matToEucl,
      frobenius_real_inner_eq_re_dft2D, ofRealMatrix_sub, ofRealMatrix_sub, dft2D_sub,
      dft2D_sub, hZStar_dft, Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply]
      rw [show (τ : ℝ)⁻¹ * (starRingEnd ℂ (dW i j - Q i j) * (Zhat i j - Q i j)).re =
          (starRingEnd ℂ (dW i j - Q i j) * (((τ : ℝ)⁻¹ : ℂ) * (Zhat i j - Q i j))).re by
        rw [← Complex.re_ofReal_mul]; congr 1; simp only [Complex.ofReal_inv]; ring, hgrad_id i j,
        show starRingEnd ℂ (dW i j - Q i j) * ((lam : ℂ) * (P i j : ℂ) ^ 2 * (Q i j - Ahat i j)) =
          ((lam * P i j ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (dW i j - Q i j) * (Q i j - Ahat i j)) by
        push_cast; ring, Complex.re_ofReal_mul]
  rw [hinner, tvDataFidelity_def, tvDataFidelity_def, hZStar_dft]; simp_rw [Finset.mul_sum]
  refine sum_mat_add_le fun i j ↦ ?_
  have hP_norm (u : ℂ) : ‖(P i j : ℂ) * u‖ ^ 2 = P i j ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hquad : ‖dW i j - Ahat i j‖ ^ 2 = ‖dW i j - Q i j‖ ^ 2 +
      2 * (starRingEnd ℂ (dW i j - Q i j) * (Q i j - Ahat i j)).re + ‖Q i j - Ahat i j‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hP_norm, hP_norm]; have hc_nn : 0 ≤ lam * P i j ^ 2 := mul_nonneg hlam (sq_nonneg _)
  nlinarith [sq_nonneg ‖dW i j - Q i j‖]

end PotentialsAndProx

/-! ### 3. Saddle-Point Existence, Chambolle–Pock Convergence, and Step-Size Counterexample -/

section SaddlePointAndConvergence

private lemma tvDataFidelity_nonneg {N M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ)
    (Z : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ tvDataFidelity lam P Ahat Z :=
  tvDataFidelity_def lam P Ahat Z ▸ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma tvNorm1_nonneg {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    0 ≤ tvNorm1 X₁ X₂ :=
  tvNorm1_def X₁ X₂ ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
private lemma sum_mat_eq_zero_iff {N M : ℕ} {f : Fin N → Fin M → ℝ} (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i, ∑ j, f i j) = 0 ↔ ∀ i j, f i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j]
  exact ⟨fun h i j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf i j).1
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j),
    fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ h i j⟩

private noncomputable def tvObsLinear {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin N × Fin M) →ₗ[ℝ]
      (Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ) × Matrix (Fin N) (Fin M) ℂ where
  toFun x := (tvGrad (euclToMat x),
    Matrix.of fun i j ↦ (P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x)) i j)
  map_add' x y := by
    ext i j <;> simp [euclToMat_add, tvGrad_add, ofRealMatrix_add, dft2D_add, mul_add]
  map_smul' c x := by
    ext i j <;> simp [euclToMat_smul, tvGrad_smul]
    simp only [ofRealMatrix_smul, dft2D_smul, Matrix.smul_apply, smul_eq_mul]; ring

private noncomputable def tvPNorm {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin M)) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖(P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x)) i j‖ ^ 2)
private noncomputable def tvCNorm {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin M)) : ℝ :=
  tvPNorm P x + tvNorm1 (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2

private lemma continuous_tvCNorm {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) :
    Continuous (tvCNorm P) :=
  (Real.continuous_sqrt.comp (continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦
    ((continuous_const.mul (continuous_dft2D_entry i j)).norm).pow 2)).add
    ((continuous_tvNorm1 N M).comp tvGradCLM.continuous)

private lemma tvCNorm_smul {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin M)) : tvCNorm P (t • x) = |t| * tvCNorm P x := by
  have hp : tvPNorm P (t • x) = |t| * tvPNorm P x := by
    have ht (i : Fin N) (j : Fin M) :
        ‖(P i j : ℂ) * dft2D (ofRealMatrix (euclToMat (t • x))) i j‖ ^ 2 =
          t ^ 2 * ‖(P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x)) i j‖ ^ 2 := by
      rw [euclToMat_smul, ofRealMatrix_smul, dft2D_smul, Matrix.smul_apply, smul_eq_mul,
        mul_left_comm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [tvPNorm, ht, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  have htv : tvNorm1 (dualToMatPair (tvGradCLM (t • x))).1
      (dualToMatPair (tvGradCLM (t • x))).2 =
      |t| * tvNorm1 (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2 := by
    simp only [map_smul, tvNorm1_def, dualToMatPair, euclToMat_def, Matrix.of_apply,
      WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sqrt_add_sq_mul _ _ _
  dsimp only [tvCNorm]; rw [hp, htv, mul_add]

private lemma eq_zero_of_tvCNorm_eq_zero {N M : ℕ} {P : Matrix (Fin N) (Fin M) ℝ}
    {x : EuclideanSpace ℝ (Fin N × Fin M)} (hx_perp : x ∈ (LinearMap.ker (tvObsLinear P))ᗮ)
    (h0 : tvCNorm P x = 0) : x = 0 := by
  have hp_nn : 0 ≤ tvPNorm P x := Real.sqrt_nonneg _
  have htv_nn := tvNorm1_nonneg (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2
  have hp0 : tvPNorm P x = 0 := by dsimp only [tvCNorm] at h0; linarith
  have htv0 : tvNorm1 (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2 = 0 := by
    dsimp only [tvCNorm] at h0; linarith
  have hp_entry := (sum_mat_eq_zero_iff fun _ _ ↦ sq_nonneg _).1 <| by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (congrArg (· ^ 2) hp0).trans (by norm_num)
  have htv_entry := (sum_mat_eq_zero_iff fun _ _ ↦ Real.sqrt_nonneg _).1 (tvNorm1_def _ _ ▸ htv0)
  have hgrad (i : Fin N) (j : Fin M) :
      (tvGrad (euclToMat x)).1 i j = 0 ∧ (tvGrad (euclToMat x)).2 i j = 0 := by
    have hj := htv_entry i j; simp only [tvGradCLM_apply, dualToMatPair_matPairToDual] at hj
    have h2 := congrArg (· ^ 2) hj; rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h2
    exact ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ((tvGrad (euclToMat x)).2 i j)]),
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ((tvGrad (euclToMat x)).1 i j)])⟩
  exact inner_self_eq_zero.1 <| hx_perp x <| LinearMap.mem_ker.2 <| by
    ext i j <;> [exact (hgrad i j).1; exact (hgrad i j).2;
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hp_entry i j))]

private lemma tvPNorm_sq_le {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N × Fin M)) :
    tvPNorm P x ^ 2 ≤
      2 * (∑ i, ∑ j, ‖(P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat x)) i j - Ahat i j)‖ ^ 2) +
        2 * (∑ i, ∑ j, ‖(P i j : ℂ) * Ahat i j‖ ^ 2) := by
  rw [tvPNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_sum_mat_add_mul_sum_mat]; refine sum_mat_le fun i j ↦ ?_
  set a := (P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat x)) i j - Ahat i j)
  set b := (P i j : ℂ) * Ahat i j; have hle := norm_add_le a b
  rw [show a + b = (P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x)) i j by
    dsimp [a, b]; ring] at hle
  nlinarith [sq_nonneg (‖a‖ - ‖b‖),
    norm_nonneg ((P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x)) i j)]

/-- Unconditional global minimizer existence for the TV objective when `0 ≤ lam`. -/
theorem exists_isMinOn_tvObjective {N M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    ∃ xStar : EuclideanSpace ℝ (Fin N × Fin M),
      IsMinOn (fun x ↦ tvDataFidelity lam P Ahat (euclToMat x) +
        tvNorm1 (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2)
        Set.univ xStar := by
  let J : EuclideanSpace ℝ (Fin N × Fin M) → ℝ := fun x ↦
    tvDataFidelity lam P Ahat (euclToMat x) +
      tvNorm1 (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2
  have hJ_cont : Continuous J :=
    (continuous_tvDataFidelity lam P Ahat).add ((continuous_tvNorm1 N M).comp tvGradCLM.continuous)
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · refine ⟨0, isMinOn_univ_iff.2 fun x ↦ ?_⟩
    simpa [J, tvDataFidelity_def, tvNorm1_def] using
      add_nonneg (tvDataFidelity_nonneg le_rfl P Ahat (euclToMat x)) (tvNorm1_nonneg _ _)
  · let V₀ := LinearMap.ker (tvObsLinear P)
    have hV₀_inv (x₁ : EuclideanSpace ℝ (Fin N × Fin M)) {x₀ : EuclideanSpace ℝ (Fin N × Fin M)}
        (hx₀ : x₀ ∈ V₀) : J (x₁ + x₀) = J x₁ := by
      have hL : tvObsLinear P x₀ = 0 := LinearMap.mem_ker.1 hx₀
      have hg : tvGrad (euclToMat (x₁ + x₀)) = tvGrad (euclToMat x₁) := by
        rw [euclToMat_add, tvGrad_add, show tvGrad (euclToMat x₀) = 0 from congrArg Prod.fst hL,
          add_zero]
      have hd (i : Fin N) (j : Fin M) :
          (P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat (x₁ + x₀))) i j - Ahat i j) =
            (P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat x₁)) i j - Ahat i j) := by
        have hd0 : (P i j : ℂ) * dft2D (ofRealMatrix (euclToMat x₀)) i j = 0 := by
          simpa [tvObsLinear] using congrFun₂ (congrArg Prod.snd hL) i j
        rw [euclToMat_add, ofRealMatrix_add, dft2D_add, Matrix.add_apply]; linear_combination hd0
      simp only [J, tvDataFidelity_def, tvGradCLM_apply, dualToMatPair_matPairToDual, hg, hd]
    by_cases htriv : ∀ x ∈ V₀ᗮ, x = 0
    · refine ⟨0, isMinOn_univ_iff.2 fun z ↦ ?_⟩; change J 0 ≤ J z
      have h0 := htriv _ (Submodule.sub_starProjection_mem_orthogonal z); rw [sub_eq_zero] at h0
      have hz_mem : z ∈ V₀ := by simpa only [← h0] using Submodule.starProjection_apply_mem V₀ z
      rw [show J z = J 0 by simpa only [zero_add] using hV₀_inv 0 hz_mem]
    · push Not at htriv; obtain ⟨y₀, hy₀_perp, hy₀_ne⟩ := htriv
      have hS_ne :
          ((V₀ᗮ : Set (EuclideanSpace ℝ (Fin N × Fin M))) ∩ Metric.sphere 0 1).Nonempty :=
        ⟨‖y₀‖⁻¹ • y₀, V₀ᗮ.smul_mem _ hy₀_perp,
          by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy₀_ne)]⟩
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := ((isCompact_sphere 0 1).inter_left
        (Submodule.isClosed_of_finiteDimensional V₀ᗮ)).exists_isMinOn hS_ne
        (continuous_tvCNorm P).continuousOn
      have hc_pos : 0 < tvCNorm P x_min :=
        lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (tvNorm1_nonneg _ _)) fun h0 ↦ by
          have h1 : ‖x_min‖ = 1 := mem_sphere_zero_iff_norm.1 hx_min_mem.2
          rw [eq_zero_of_tvCNorm_eq_zero hx_min_mem.1 h0.symm, norm_zero] at h1; norm_num at h1
      let c := tvCNorm P x_min
      have hcoerc (x : EuclideanSpace ℝ (Fin N × Fin M)) (hx : x ∈ V₀ᗮ) :
          c * ‖x‖ ≤ tvCNorm P x := by
        by_cases hx0 : x = 0
        · simp [hx0, tvCNorm, tvPNorm, tvNorm1_def]
        · have hc_le : c ≤ tvCNorm P (‖x‖⁻¹ • x) := hx_min ⟨V₀ᗮ.smul_mem (‖x‖⁻¹) hx,
            by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]⟩
          rw [tvCNorm_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))] at hc_le
          have := mul_le_mul_of_nonneg_left hc_le (norm_nonneg x)
          rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_mul, mul_comm ‖x‖ c]
            at this
      let b : ℝ := ∑ i : Fin N, ∑ j : Fin M, ‖(P i j : ℂ) * Ahat i j‖ ^ 2
      have hS₀_bdd : Bornology.IsBounded ((V₀ᗮ : Set _) ∩ {x | J x ≤ J 0}) :=
        isBounded_iff_forall_norm_le.2 ⟨(Real.sqrt (4 * J 0 / lam + 2 * b) + J 0) / c, fun x hx ↦ by
          have hJx : J x ≤ J 0 := hx.2; dsimp only [J] at hJx
          have hfid_nn := tvDataFidelity_nonneg hlam_pos.le P Ahat (euclToMat x)
          have htv_nn := tvNorm1_nonneg
            (dualToMatPair (tvGradCLM x)).1 (dualToMatPair (tvGradCLM x)).2
          have hlam_fid : ∑ i, ∑ j, ‖(P i j : ℂ) * (dft2D (ofRealMatrix (euclToMat x)) i j -
              Ahat i j)‖ ^ 2 ≤ 2 * J 0 / lam :=
            (le_div_iff₀' hlam_pos).2 (by rw [tvDataFidelity_def] at hJx; linarith)
          have h4 : 2 * (2 * J 0 / lam) = 4 * J 0 / lam := by ring
          have hp_le : tvPNorm P x ≤ Real.sqrt (4 * J 0 / lam + 2 * b) :=
            Real.le_sqrt_of_sq_le ((tvPNorm_sq_le P Ahat x).trans (by dsimp [b]; linarith))
          exact (le_div_iff₀' hc_pos).2 ((hcoerc x hx.1).trans (by dsimp [tvCNorm]; linarith))⟩
      obtain ⟨xStar, _, hxStar_min⟩ := (Metric.isCompact_of_isClosed_isBounded
        ((Submodule.isClosed_of_finiteDimensional V₀ᗮ).inter (isClosed_le hJ_cont continuous_const))
        hS₀_bdd).exists_isMinOn ⟨0, V₀ᗮ.zero_mem, le_rfl⟩ hJ_cont.continuousOn
      refine ⟨xStar, isMinOn_univ_iff.2 fun z ↦ ?_⟩; change J xStar ≤ J z
      have hz_eq : J z = J (z - V₀.starProjection z) := by
        simpa only [sub_add_cancel] using
          hV₀_inv (z - V₀.starProjection z) (Submodule.starProjection_apply_mem V₀ z)
      rw [hz_eq]; by_cases hz₁ : J (z - V₀.starProjection z) ≤ J 0
      · exact hxStar_min ⟨Submodule.sub_starProjection_mem_orthogonal z, hz₁⟩
      · exact (hxStar_min ⟨V₀ᗮ.zero_mem, show J 0 ≤ J 0 from le_rfl⟩).trans (not_le.1 hz₁).le

/-- Unconditional saddle-point existence for the TV primal–dual problem when `0 ≤ lam`. -/
theorem exists_isSaddlePoint_tv {N M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    ∃ xStar yStar, PrimalDualSplitting.IsSaddlePoint tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) xStar yStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_tvObjective hlam P Ahat
  have hzero_sub : (0 : EuclideanSpace ℝ (Fin N × Fin M)) ∈ TauCeti.subdifferential (innerₗ _)
      (fun x ↦ tvFidelityPotential lam P Ahat x + tvPotential (tvGradCLM x)) xStar :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ _)
      ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨tvFidelityPotential_ne_bot _ _ _ _, tvPotential_ne_bot _⟩,
        0, EReal.add_ne_top (tvFidelityPotential_ne_top _ _ _ _) (tvPotential_ne_top _)⟩).2 <|
      isMinOn_univ_iff.2 fun x ↦ by
        simp only [tvFidelityPotential_def, tvPotential_def, tvGradCLM_apply,
          dualToMatPair_matPairToDual, ← EReal.coe_add, EReal.coe_le_coe_iff]
        simpa only [tvGradCLM_apply, dualToMatPair_matPairToDual] using
          isMinOn_univ_iff.1 hxStar x
  have hqual : ∃ x₀, tvFidelityPotential lam P Ahat x₀ ≠ ⊤ ∧ tvPotential (tvGradCLM x₀) ≠ ⊤ ∧
      ∃ M₀ : ℝ, ∀ᶠ w in 𝓝 (tvGradCLM x₀), tvPotential w ≤ (M₀ : EReal) :=
    ⟨0, tvFidelityPotential_ne_top _ _ _ _, tvPotential_ne_top _, 1, by
      rw [map_zero]; filter_upwards [((continuous_tvNorm1 N M).tendsto 0)
        (Iio_mem_nhds (by simp [dualToMatPair, tvNorm1_def] : _ < (1 : ℝ)))] with w hw
      exact EReal.coe_le_coe_iff.2 hw.le⟩
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq tvGradCLM
    (convex_epigraph_tvFidelityPotential hlam P Ahat) (convex_epigraph_tvPotential N M)
    (tvFidelityPotential_ne_bot lam P Ahat) tvPotential_ne_bot hqual] at hzero_sub
  obtain ⟨u, hu, _, ⟨yStar, hyStar, rfl⟩, huv⟩ := hzero_sub
  rw [eq_neg_of_add_eq_zero_left huv] at hu
  exact ⟨xStar, yStar, (PrimalDualSplitting.isSaddlePoint_iff_mem_subdifferential_apply
    (isProperPotential_tvPotential N M) (convex_epigraph_tvPotential N M)
    (lowerSemicontinuous_tvPotential N M)).2 ⟨hu, hyStar⟩⟩

/-- Primal step identification connecting `chambollePockStep` to `tvFourierProx` and `tvAdj`. -/
theorem chambollePockStep_tv_fst {N M : ℕ} [NeZero N] [NeZero M] {τ σ : ℝ≥0} (hτ : 0 < τ)
    {lam : ℝ} (hlam : 0 ≤ lam) {P : Matrix (Fin N) (Fin M) ℝ}
    (hP_bin : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hP_sym : ∀ i j, P (negModIdx N i) (negModIdx M j) = P i j)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hA_sym : ∀ i j, Ahat (negModIdx N i) (negModIdx M j) = star (Ahat i j))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin M) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    (PrimalDualSplitting.chambollePockStep tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) τ σ θ z).1 =
      matToEucl (tvFourierProx τ lam P Ahat
        (euclToMat z.1 - (τ : ℝ) • tvAdj (dualToMatPair z.2).1 (dualToMatPair z.2).2)) := by
  rw [PrimalDualSplitting.chambollePockStep_fst, tvGradCLM_adjoint_apply,
    show z.1 - (τ : ℝ) • matToEucl (tvAdj (euclToMat (WithLp.ofLp z.2).1)
        (euclToMat (WithLp.ofLp z.2).2)) =
      matToEucl (euclToMat z.1 - (τ : ℝ) • tvAdj (dualToMatPair z.2).1 (dualToMatPair z.2).2)
    by rw [matToEucl_sub, matToEucl_smul, matToEucl_euclToMat]; rfl]
  exact proximalOp_tvFidelityPotential hτ hlam hP_bin hP_sym hA_sym _

/-- Concrete `2 × 1` counterexample refuting the omitted `τ` in `(\ref{fix2})` (L760/L839). -/
theorem paperClaimedFix2_not_fixedPoint :
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
    let X₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
    let X₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
    tvFourierProx 2 1 P 0 (Z - (2 : ℝ) • tvAdj X₁ X₂) = Z ∧
      tvFourierProx 2 1 P 0 (Z - tvAdj X₁ X₂) ≠ Z := by
  intro P Z X₁ X₂
  have hadj : tvAdj X₁ X₂ = -Z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tvAdj_def, Matrix.mul_apply, diffMatrix_apply, X₁, X₂, Z]
  have hprox (c : ℝ) : tvFourierProx 2 1 P 0 (c • Z) = (c / 3) • Z := by
    rw [tvFourierProx_def, show (Matrix.of fun i j ↦ (dft2D (ofRealMatrix (c • Z)) i j +
        ((2 * 1 * P i j : ℝ) : ℂ) * (0 : Matrix (Fin 2) (Fin 1) ℂ) i j) /
        ((1 + 2 * 1 * P i j : ℝ) : ℂ)) = ((c / 3 : ℝ) : ℂ) • dft2D (ofRealMatrix Z) by
      ext i j; rw [ofRealMatrix_smul, dft2D_smul]
      simp only [P, Matrix.of_apply, Matrix.zero_apply, mul_zero, add_zero, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      norm_num; ring, idft2D_smul, idft2D_dft2D]
    ext i j; simp
  rw [hadj, show Z - (2 : ℝ) • (-Z) = (3 : ℝ) • Z by ext i j; simp; ring,
    show Z - -Z = (2 : ℝ) • Z by ext i j; simp; ring, hprox 3, hprox 2]
  refine ⟨by ext i j; simp, fun h ↦ ?_⟩
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h
  norm_num [Z] at h0

/-- Dual step identification connecting `chambollePockStep` to `tvProjBall` and `tvGrad`. -/
theorem chambollePockStep_tv_snd {N M : ℕ} {τ σ : ℝ≥0} (hσ : 0 < σ) (lam : ℝ)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin M) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    let xPlus := (PrimalDualSplitting.chambollePockStep tvGradCLM tvPotential
      (tvFidelityPotential lam P Ahat) τ σ θ z).1
    let xBar := xPlus + θ • (xPlus - z.1)
    (PrimalDualSplitting.chambollePockStep tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) τ σ θ z).2 =
      matPairToDual (tvProjBall
        ((dualToMatPair z.2).1 + (σ : ℝ) • (tvGrad (euclToMat xBar)).1)
        ((dualToMatPair z.2).2 + (σ : ℝ) • (tvGrad (euclToMat xBar)).2)) := by
  rw [PrimalDualSplitting.chambollePockStep_snd,
    ← PrimalDualSplitting.chambollePockStep_fst (F := tvPotential) (σ := σ) (θ := θ),
    proximalOp_fenchelConjugate_tvPotential hσ]
  simp [dualToMatPair, tvGradCLM_apply, matPairToDual, euclToMat_add, euclToMat_smul]

/-- Combined step identification for `chambollePockStep` via `tvFourierProx` and `tvProjBall`. -/
theorem chambollePockStep_tv_eq {N M : ℕ} [NeZero N] [NeZero M] {τ σ : ℝ≥0} (hτ : 0 < τ)
    (hσ : 0 < σ) {lam : ℝ} (hlam : 0 ≤ lam) {P : Matrix (Fin N) (Fin M) ℝ}
    (hP_bin : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hP_sym : ∀ i j, P (negModIdx N i) (negModIdx M j) = P i j)
    {Ahat : Matrix (Fin N) (Fin M) ℂ}
    (hA_sym : ∀ i j, Ahat (negModIdx N i) (negModIdx M j) = star (Ahat i j))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin M) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    let XPlus := tvFourierProx τ lam P Ahat
      (euclToMat z.1 - (τ : ℝ) • tvAdj (dualToMatPair z.2).1 (dualToMatPair z.2).2)
    let XBar := XPlus + θ • (XPlus - euclToMat z.1)
    PrimalDualSplitting.chambollePockStep tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) τ σ θ z =
      (matToEucl XPlus, matPairToDual (tvProjBall
        ((dualToMatPair z.2).1 + (σ : ℝ) • (tvGrad XBar).1)
        ((dualToMatPair z.2).2 + (σ : ℝ) • (tvGrad XBar).2))) := by
  have hfst := chambollePockStep_tv_fst (σ := σ) hτ hlam hP_bin hP_sym hA_sym θ z
  have hsnd := chambollePockStep_tv_snd (τ := τ) hσ lam P Ahat θ z
  exact Prod.ext hfst <| by
    rw [hsnd, hfst, euclToMat_add, euclToMat_smul, euclToMat_sub, euclToMat_matToEucl]

/-- Global convergence of the corrected `θ = 1` Chambolle–Pock iteration: for `N ≥ 1`, `M ≥ 1`,
`0 ≤ lam`, `τ > 0`, `σ > 0`, and `8 * τ * σ ≤ 1` (including `8 * τ * σ < 1`), every trajectory
converges to a saddle point whose primal limit globally minimizes the TV objective. -/
theorem algTV_converges {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Matrix (Fin N) (Fin M) ℝ) (Ahat : Matrix (Fin N) (Fin M) ℂ)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : 8 * (τ : ℝ) * (σ : ℝ) ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin N × Fin M) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin M) × EuclideanSpace ℝ (Fin N × Fin M))) :
    ∃ xHat yHat,
      PrimalDualSplitting.IsSaddlePoint tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) xHat yHat ∧
      Tendsto (PrimalDualSplitting.chambollePockSeq tvGradCLM tvPotential
        (tvFidelityPotential lam P Ahat) τ σ 1 z₀) atTop (𝓝 (xHat, yHat)) ∧
      IsMinOn (fun Z : Matrix (Fin N) (Fin M) ℝ ↦
        tvDataFidelity lam P Ahat Z + tvNorm1 (tvGrad Z).1 (tvGrad Z).2)
        Set.univ (euclToMat xHat) := by
  have hnorm_lt : (τ : ℝ) * (σ : ℝ) * ‖tvGradCLM (N := N) (M := M)‖ ^ 2 < 1 :=
    (mul_lt_mul_of_pos_left (norm_sq_tvGradCLM_lt_eight hN hM)
      (mul_pos (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ))).trans_le (by linarith)
  obtain ⟨xHat, yHat, hsad, hlim⟩ :=
    PrimalDualSplitting.exists_isSaddlePoint_tendsto_chambollePockSeq tvGradCLM
      (isProperPotential_tvPotential N M) (convex_epigraph_tvPotential N M)
      (lowerSemicontinuous_tvPotential N M) (isProperPotential_tvFidelityPotential lam P Ahat)
      (convex_epigraph_tvFidelityPotential hlam P Ahat)
      (lowerSemicontinuous_tvFidelityPotential lam P Ahat)
      hτ hσ hnorm_lt (exists_isSaddlePoint_tv hlam P Ahat) z₀
  refine ⟨xHat, yHat, hsad, hlim, isMinOn_univ_iff.2 fun Z ↦ ?_⟩
  simpa only [tvFidelityPotential_def, tvPotential_def, tvGradCLM_apply,
    dualToMatPair_matPairToDual, euclToMat_matToEucl, ← EReal.coe_add, EReal.coe_le_coe_iff]
    using isMinOn_univ_iff.1 (hsad.isMinOn_primal (isProperPotential_tvPotential N M)
      (convex_epigraph_tvPotential N M) (lowerSemicontinuous_tvPotential N M)
      (isProperPotential_tvFidelityPotential lam P Ahat)) (matToEucl Z)

/-- Refutation of L854's `σ = 0.01 + 1 / (8 * τ)`: for EVERY `τ > 0`, `8 * τ * σ > 1`. -/
theorem paperClaimedStepSize_gt_one {τ : ℝ} (hτ : 0 < τ) :
    1 < (8 : ℝ) * τ * (0.01 + 1 / (8 * τ)) := by
  have : (8 : ℝ) * τ * (0.01 + 1 / (8 * τ)) = 0.08 * τ + 1 := by field_simp [hτ.ne']; ring
  linarith

/-- Concrete `(N = 4, M = 4, τ = 10)` witness showing L854's `σ = 0.01 + 1 / (8 * τ)` violates
both `8 * τ * σ ≤ 1` and `τ * σ * ‖tvGradCLM‖ ^ 2 < 1`. -/
theorem paperClaimedStepSize_violates_cp_bound :
    let τ : ℝ≥0 := 10
    let σ : ℝ≥0 := ⟨0.01 + 1 / (8 * (τ : ℝ)), by norm_num⟩
    1 < (8 : ℝ) * τ * σ ∧ 1 < (τ : ℝ) * (σ : ℝ) * ‖tvGradCLM (N := 4) (M := 4)‖ ^ 2 := by
  let τ : ℝ≥0 := 10; let σ : ℝ≥0 := ⟨0.01 + 1 / (8 * (τ : ℝ)), by norm_num⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1)
  have hAnorm : ‖matToEucl A‖ ^ 2 = 16 := by
    rw [norm_matToEucl, frobenius_norm_sq_real]; simp [A, Fin.sum_univ_four]; norm_num
  have hgrad_norm : ‖tvGradCLM (matToEucl A)‖ ^ 2 = 96 := by
    rw [tvGradCLM_matToEucl, norm_sq_matPairToDual, frobenius_norm_sq_real,
      frobenius_norm_sq_real]
    simp [tvGrad_fst, tvGrad_snd, Matrix.mul_apply, diffMatrix_apply, A, Fin.sum_univ_four]
    norm_num
  have hop : (6 : ℝ) ≤ ‖tvGradCLM (N := 4) (M := 4)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.le_opNorm (tvGradCLM (N := 4) (M := 4)) (matToEucl A)) 2
    rw [mul_pow, hgrad_norm, hAnorm] at hsq; linarith
  refine ⟨paperClaimedStepSize_gt_one (by norm_num : (0 : ℝ) < (τ : ℝ)), ?_⟩
  have hσ_val : (σ : ℝ) = 9 / 400 := by change 0.01 + 1 / (8 * (τ : ℝ)) = 9 / 400; norm_num [τ]
  have hτ_val : (τ : ℝ) = 10 := by norm_num [τ]
  change 1 < (τ : ℝ) * (σ : ℝ) * ‖tvGradCLM (N := 4) (M := 4)‖ ^ 2; rw [hτ_val, hσ_val]; linarith

end SaddlePointAndConvergence

end Papers.arxiv_2510_18045
