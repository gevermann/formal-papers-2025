module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_06137.Analyticity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Coordinate Euclidean Hessian and Pairwise Kernels of DLN Entropy

Euclidean coordinate Hessian of the finite-depth and infinite-depth deep linear network (DLN)
Boltzmann entropies `S_N` and `S_∞`, smooth polynomial representations across repeated singular
values, pairwise `2 × 2` block decomposition, ratio formulas, strict negativity of the pairwise
kernels, and isotropic diagonal limits (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.pStar`, `Papers.arxiv_2512_06137.qStar`,
  `Papers.arxiv_2512_06137.pN`, `Papers.arxiv_2512_06137.qN`,
  `Papers.arxiv_2512_06137.iotaPair`, `Papers.arxiv_2512_06137.hessianBlock`,
  `Papers.arxiv_2512_06137.entropyEuclideanHessian`: pairwise Hessian kernels, isotropic limits,
  pair embeddings, `2 × 2` blocks `B_N^{(ij)}(σ)`, and Euclidean Hessian `∇²_σ S_N(σ)`.
* `Papers.arxiv_2512_06137.polyG`, `Papers.arxiv_2512_06137.polyH`,
  `Papers.arxiv_2512_06137.polyW`, `Papers.arxiv_2512_06137.pNSmooth`,
  `Papers.arxiv_2512_06137.qNSmooth`: smooth polynomial representations across `a = b`.
* `Papers.arxiv_2512_06137.hasFDerivAt_fderiv_dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.entropyEuclideanHessian_apply_diag`,
  `Papers.arxiv_2512_06137.entropyEuclideanHessian_apply_offDiag`,
  `Papers.arxiv_2512_06137.continuousOn_entropyEuclideanHessian_svChamber`,
  `Papers.arxiv_2512_06137.entropyEuclideanHessian_eq_sum_blocks`: coordinate entries,
  continuity on `svChamber d`, and the `2 × 2` block sum identity.
* `Papers.arxiv_2512_06137.pInf`, `Papers.arxiv_2512_06137.qInf`,
  `Papers.arxiv_2512_06137.hasFDerivAt_fderiv_dlnEntropyInfChamber_of_distinct`,
  `Papers.arxiv_2512_06137.pN_eq_ratio`, `Papers.arxiv_2512_06137.qN_eq_ratio`,
  `Papers.arxiv_2512_06137.pN_neg`, `Papers.arxiv_2512_06137.qN_neg`,
  `Papers.arxiv_2512_06137.tendsto_pN_diag`, `Papers.arxiv_2512_06137.tendsto_qN_diag`:
  infinite-depth kernels and ratio, negativity, and diagonal-limit formulas for `p_N` and `q_N`.

## Source correspondence

* Section 4 (`\label{sec:euclid-concavity}`, `chen_kotwal_menon-v2.tex`):
  - Lemma 4.1 (`\label{lem:hess-sigma}`, `\label{eq:HessSN-sigma}`):
    `hasFDerivAt_fderiv_dlnEntropyChamber`, `entropyEuclideanHessian_apply_diag`,
    `entropyEuclideanHessian_apply_offDiag`, `continuousOn_entropyEuclideanHessian_svChamber`,
    `entropyEuclideanHessian_vecDiag_diag`, `entropyEuclideanHessian_vecDiag_offDiag`.
  - Eq. `\label{eq:HessSInf-sigma}`: `pInf`, `qInf`,
    `hasFDerivAt_fderiv_dlnEntropyInfChamber_of_distinct`,
    `fderiv_fderiv_dlnEntropyInfChamber_diag_of_distinct`,
    `fderiv_fderiv_dlnEntropyInfChamber_offDiag_of_distinct`, `tendsto_pInf_diag`,
    `tendsto_qInf_diag`.
  - Lemma 4.2 (`\label{lem:block-sigma}`, `\label{eq:block-sum-sigma}`):
    `pN`, `qN`, `iotaPair`, `hessianBlock`, `entropyEuclideanHessian_eq_sum_blocks`.
  - Lemma 4.3 (`\label{lem:signs}`, `\label{eq:pN-r}`, `\label{eq:qN-r}`, `\label{eq:limits-pair}`):
    `pN_eq_ratio`, `qN_eq_ratio`, `pN_neg`, `qN_neg`, `tendsto_pN_diag`, `tendsto_qN_diag`,
    `pStar_neg`, `qStar_neg`.
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators

/-! ### 1. Pairwise Hessian Kernels, Embeddings, Blocks, and Euclidean Hessian -/

/-- Diagonal limit `-(1 / (6 s^2)) (1 - 1 / N^2)` of `pN` at equal singular values `a = b = s`. -/
noncomputable def pStar (N : ℕ) (s : ℝ) : ℝ := -(1 / (6 * s ^ 2)) * (1 - 1 / (N : ℝ) ^ 2)

/-- Definitional expansion of `pStar`. -/
theorem pStar_def (N : ℕ) (s : ℝ) :
    pStar N s = -(1 / (6 * s ^ 2)) * (1 - 1 / (N : ℝ) ^ 2) := by rfl

/-- Diagonal limit `-(1 / (3 s^2)) (1 - 3 / (2 N) + 1 / (2 N^2))` of `qN` at `a = b = s`. -/
noncomputable def qStar (N : ℕ) (s : ℝ) : ℝ :=
  -(1 / (3 * s ^ 2)) * (1 - 3 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ) ^ 2))

/-- Definitional expansion of `qStar`. -/
theorem qStar_def (N : ℕ) (s : ℝ) :
    qStar N s = -(1 / (3 * s ^ 2)) * (1 - 3 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ) ^ 2)) := by rfl

/-- Off-diagonal pairwise Hessian kernel `p_N(a, b)`, extended by `pStar N a` along `a = b`. -/
noncomputable def pN (N : ℕ) (a b : ℝ) : ℝ :=
  if a = b then pStar N a
  else 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 -
    2 * a ^ ((2 : ℝ) / N - 1) * b ^ ((2 : ℝ) / N - 1) /
      ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2

/-- Definitional expansion of `pN`. -/
theorem pN_def (N : ℕ) (a b : ℝ) :
    pN N a b =
      if a = b then pStar N a
      else 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 -
        2 * a ^ ((2 : ℝ) / N - 1) * b ^ ((2 : ℝ) / N - 1) /
          ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2 := by rfl

/-- Off-diagonal formula for `pN` when `a ≠ b`. -/
theorem pN_of_ne (N : ℕ) {a b : ℝ} (hab : a ≠ b) :
    pN N a b = 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 -
      2 * a ^ ((2 : ℝ) / N - 1) * b ^ ((2 : ℝ) / N - 1) /
        ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2 := by simp [pN_def, hab]

/-- Diagonal value `p_N(a, a) = pStar N a`. -/
@[simp] theorem pN_self (N : ℕ) (a : ℝ) : pN N a a = pStar N a := by simp [pN_def]

/-- Symmetry `p_N(a, b) = p_N(b, a)`. -/
theorem pN_symm (N : ℕ) (a b : ℝ) : pN N a b = pN N b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [pN_of_ne N hab, pN_of_ne N (Ne.symm hab), show (a ^ 2 - b ^ 2) ^ 2 = (b ^ 2 - a ^ 2) ^ 2
      by ring, show ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2 =
      ((N : ℝ) * (b ^ ((2 : ℝ) / N) - a ^ ((2 : ℝ) / N))) ^ 2 by ring]
    ring

/-- Diagonal pairwise Hessian summand kernel `q_N(a, b)`, extended by `qStar N a` along `a = b`. -/
noncomputable def qN (N : ℕ) (a b : ℝ) : ℝ :=
  if a = b then qStar N a
  else -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
    a ^ ((2 : ℝ) / N - 2) * ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) +
      2 * b ^ ((2 : ℝ) / N)) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2

/-- Definitional expansion of `qN`. -/
theorem qN_def (N : ℕ) (a b : ℝ) :
    qN N a b =
      if a = b then qStar N a
      else -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
        a ^ ((2 : ℝ) / N - 2) * ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) +
          2 * b ^ ((2 : ℝ) / N)) /
          ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2 := by rfl

/-- Off-diagonal formula for `qN` when `a ≠ b`. -/
theorem qN_of_ne (N : ℕ) {a b : ℝ} (hab : a ≠ b) :
    qN N a b = -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
      a ^ ((2 : ℝ) / N - 2) * ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) +
        2 * b ^ ((2 : ℝ) / N)) /
        ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2 := by simp [qN_def, hab]

/-- Diagonal value `q_N(a, a) = qStar N a`. -/
@[simp] theorem qN_self (N : ℕ) (a : ℝ) : qN N a a = qStar N a := by simp [qN_def]

/-- Coordinate pair embedding matrix `ι_{ij} : ℝ² → ℝ^d` sending `(u, v)` to `u e_i + v e_j`. -/
def iotaPair {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun k c ↦ if c = 0 then (if k = i then 1 else 0) else (if k = j then 1 else 0)

/-- Definitional expansion of `iotaPair`. -/
theorem iotaPair_def {d : ℕ} (i j : Fin d) :
    iotaPair i j = Matrix.of fun k c ↦
      if c = 0 then (if k = i then 1 else 0) else (if k = j then 1 else 0) := by rfl

/-- Column `0` entry of `iotaPair i j`. -/
@[simp] theorem iotaPair_apply_zero {d : ℕ} (i j k : Fin d) :
    iotaPair i j k 0 = if k = i then 1 else 0 := by rfl

/-- Column `1` entry of `iotaPair i j`. -/
@[simp] theorem iotaPair_apply_one {d : ℕ} (i j k : Fin d) :
    iotaPair i j k 1 = if k = j then 1 else 0 := by rfl

/-- Action of `(iotaPair i j)ᵀ` on `x : Fin d → ℝ`, extracting `![x i, x j]`. -/
theorem iotaPair_transpose_mulVec {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) :
    (iotaPair i j)ᵀ *ᵥ x = ![x i, x j] := by
  ext c; fin_cases c <;> simp [Matrix.mulVec, dotProduct]

/-- Symmetric `2 × 2` pairwise Hessian block `B_N^{(ij)}(σ)`. -/
noncomputable def hessianBlock (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then qN N (σ i) (σ j) else pN N (σ i) (σ j)
    else if c = 0 then pN N (σ i) (σ j) else qN N (σ j) (σ i)

/-- Definitional expansion of `hessianBlock`. -/
theorem hessianBlock_def (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlock N i j σ = Matrix.of fun r c ↦
      if r = 0 then if c = 0 then qN N (σ i) (σ j) else pN N (σ i) (σ j)
      else if c = 0 then pN N (σ i) (σ j) else qN N (σ j) (σ i) := by rfl

/-- `(0, 0)` entry of `hessianBlock`. -/
@[simp] theorem hessianBlock_zero_zero (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlock N i j σ 0 0 = qN N (σ i) (σ j) := by rfl

/-- `(0, 1)` entry of `hessianBlock`. -/
@[simp] theorem hessianBlock_zero_one (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlock N i j σ 0 1 = pN N (σ i) (σ j) := by rfl

/-- `(1, 0)` entry of `hessianBlock`. -/
@[simp] theorem hessianBlock_one_zero (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlock N i j σ 1 0 = pN N (σ i) (σ j) := by rfl

/-- `(1, 1)` entry of `hessianBlock`. -/
@[simp] theorem hessianBlock_one_one (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlock N i j σ 1 1 = qN N (σ j) (σ i) := by rfl

/-- Every `hessianBlock N i j σ` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_hessianBlock (N : ℕ) {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    (hessianBlock N i j σ).IsHermitian := by ext r c; fin_cases r <;> fin_cases c <;> simp

/-- Coordinate Euclidean Hessian matrix `∇²_σ S_N(σ)` of `dlnEntropyChamber N d`. -/
noncomputable def entropyEuclideanHessian (N d : ℕ) (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) σ (Pi.single i 1) (Pi.single j 1)

/-- Definitional expansion of `entropyEuclideanHessian`. -/
theorem entropyEuclideanHessian_def (N d : ℕ) (σ : Fin d → ℝ) :
    entropyEuclideanHessian N d σ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) σ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Coordinate `(i, j)` entry of `entropyEuclideanHessian`. -/
@[simp] theorem entropyEuclideanHessian_apply (N d : ℕ) (σ : Fin d → ℝ) (i j : Fin d) :
    entropyEuclideanHessian N d σ i j =
      fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) σ (Pi.single i 1) (Pi.single j 1) := by rfl

/-! ### 2. Smooth Polynomial Ratio Representation, Derivatives of `r_N`, and Block Sum -/

private lemma hasFDerivAt_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f₁' f₂' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f₁' x) (h : ∀ v, f₁' v = f₂' v) : HasFDerivAt f f₂' x :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (hf : HasDerivAt f d₁ x) (h : d₁ = d₂) : HasDerivAt f d₂ x := h ▸ hf

/-- Geometric sum polynomial `G_N(u) = ∑_{m = 0}^{N - 1} u^m`. -/
def polyG (N : ℕ) (u : ℝ) : ℝ := ∑ m ∈ Finset.range N, u ^ m

/-- Definitional expansion of `polyG`. -/
theorem polyG_def (N : ℕ) (u : ℝ) : polyG N u = ∑ m ∈ Finset.range N, u ^ m := by rfl

/-- Weighted geometric polynomial `H_N(u) = ∑_{k = 0}^{N - 1} k u^k`. -/
def polyH (N : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range N, (k : ℝ) * u ^ k

/-- Definitional expansion of `polyH`. -/
theorem polyH_def (N : ℕ) (u : ℝ) : polyH N u = ∑ k ∈ Finset.range N, (k : ℝ) * u ^ k := by rfl

/-- Squared-index difference polynomial `W_N(u) = ∑_{j, k = 0}^{N - 1} (k - j)^2 u^{j + k}`. -/
def polyW (N : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) - (j : ℝ)) ^ 2 * u ^ (j + k)

/-- Definitional expansion of `polyW`. -/
theorem polyW_def (N : ℕ) (u : ℝ) :
    polyW N u =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) - (j : ℝ)) ^ 2 * u ^ (j + k) := by rfl

/-- Positivity `0 < polyG N u` for `1 ≤ N` and `0 < u`. -/
theorem polyG_pos {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) : 0 < polyG N u :=
  Finset.sum_pos (fun m _ ↦ pow_pos hu m) ⟨0, Finset.mem_range.mpr hN⟩

/-- Closed form `2 ∑_{k = 0}^{K - 1} k = K (K - 1)` in `ℝ`. -/
theorem sum_range_cast_mul_two (K : ℕ) :
    (2 : ℝ) * ∑ k ∈ Finset.range K, (k : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Closed form `6 ∑_{k = 0}^{K - 1} k^2 = K (K - 1) (2 K - 1)` in `ℝ`. -/
theorem sum_range_cast_sq_mul_six (K : ℕ) :
    (6 : ℝ) * ∑ k ∈ Finset.range K, (k : ℝ) ^ 2 =
      (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma polyG_one (N : ℕ) : polyG N 1 = (N : ℝ) := by simp [polyG_def]

private lemma polyH_one (N : ℕ) : polyH N 1 = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  simp only [polyH_def, one_pow, mul_one]; linarith [sum_range_cast_mul_two N]

private lemma polyW_eq_double_sum (N : ℕ) (u : ℝ) :
    polyW N u = 2 * ((∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ k) * polyG N u -
      polyH N u * (∑ j ∈ Finset.range N, (j : ℝ) * u ^ j)) := by
  have h1 : (∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ k) * polyG N u =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (j + k) := by
    rw [polyG_def]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  have h1_symm : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (j + k) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (j : ℝ) ^ 2 * u ^ (j + k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
  have h2 : polyH N u * (∑ j ∈ Finset.range N, (j : ℝ) * u ^ j) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) * (j : ℝ)) * u ^ (j + k) := by
    rw [polyH_def]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  have htwice : 2 * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (j + k)) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) ^ 2 + (j : ℝ) ^ 2) * u ^ (j + k) := by
    rw [two_mul]; nth_rw 2 [h1_symm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, mul_sub, htwice]
  simp_rw [Finset.mul_sum, polyW_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma polyW_one (N : ℕ) : polyW N 1 = (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 6 := by
  rw [polyW_eq_double_sum, polyG_one, polyH_one]; simp only [one_pow, mul_one]
  have h1 : ∑ j ∈ Finset.range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    linarith [sum_range_cast_mul_two N]
  have h2 : ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
    linarith [sum_range_cast_sq_mul_six N]
  rw [h1, h2]; ring

private lemma rN_eq_polyH_div_polyG {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rN N a b = (1 / ((N : ℝ) * a)) *
      (polyH N ((a / b) ^ ((2 : ℝ) / N)) / polyG N ((a / b) ^ ((2 : ℝ) / N))) := by
  rw [rN_eq_dPhiN1 hN ha hb]
  set x := a ^ ((1 : ℝ) / N); set y := b ^ ((1 : ℝ) / N); set u := (a / b) ^ ((2 : ℝ) / N)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos ha _
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hb _
  have hu_eq : u = x ^ 2 / y ^ 2 := by
    dsimp only [u, x, y]; rw [Real.div_rpow ha.le hb.le]
    have hx2 : a ^ ((2 : ℝ) / N) = (a ^ ((1 : ℝ) / N)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
    have hy2 : b ^ ((2 : ℝ) / N) = (b ^ ((1 : ℝ) / N)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; ring
    rw [hx2, hy2]
  have hphi : phiN N x y = y ^ (2 * N - 2) * polyG N u := by
    rw [phiN_def, ← Finset.sum_range_reflect, polyG_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < N := Finset.mem_range.mp hk
    rw [show N - 1 - (N - 1 - k) = k by omega, hu_eq, div_pow, ← pow_mul, ← pow_mul]
    calc x ^ (2 * k) * y ^ (2 * (N - 1 - k))
        = (y ^ (2 * k) * y ^ (2 * (N - 1 - k))) * (x ^ (2 * k) / y ^ (2 * k)) := by
          field_simp [hy_pos.ne']
      _ = y ^ (2 * N - 2) * (x ^ (2 * k) / y ^ (2 * k)) := by
          rw [← pow_add, show 2 * k + 2 * (N - 1 - k) = 2 * N - 2 by omega]
  have hdphi : x * dPhiN1 N x y = 2 * y ^ (2 * N - 2) * polyH N u := by
    rw [dPhiN1_def, ← Finset.sum_range_reflect, Finset.mul_sum, polyH_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < N := Finset.mem_range.mp hk
    rw [show N - 1 - (N - 1 - k) = k by omega]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [hu_eq, div_pow, ← pow_mul, ← pow_mul]
      calc x * (((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1) * y ^ (2 * (N - 1 - k)))
          = 2 * (k : ℝ) * ((x ^ (2 * k - 1) * x) * y ^ (2 * (N - 1 - k))) := by push_cast; ring
        _ = 2 * (k : ℝ) * (x ^ (2 * k) * y ^ (2 * (N - 1 - k))) := by
            rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
        _ = 2 * (k : ℝ) * ((y ^ (2 * k) * y ^ (2 * (N - 1 - k))) *
              (x ^ (2 * k) / y ^ (2 * k))) := by field_simp [hy_pos.ne']
        _ = 2 * y ^ (2 * N - 2) * ((k : ℝ) * (x ^ (2 * k) / y ^ (2 * k))) := by
            rw [← pow_add, show 2 * k + 2 * (N - 1 - k) = 2 * N - 2 by omega]; ring
  have hapow : a ^ ((1 : ℝ) / N - 1) = a⁻¹ * x := by
    dsimp only [x]; rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
  have hdphi' : dPhiN1 N x y = x⁻¹ * (2 * y ^ (2 * N - 2) * polyH N u) := by
    rw [← hdphi, inv_mul_cancel_left₀ hx_pos.ne']
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_ne : polyG N u ≠ 0 := (polyG_pos hN (Real.rpow_pos_of_pos (div_pos ha hb) _)).ne'
  rw [hapow, hdphi', hphi]; field_simp [hx_pos.ne', pow_ne_zero (2 * N - 2) hy_pos.ne', ha.ne',
    hN0, hg_ne]

private lemma hasDerivAt_polyG (N : ℕ) (u : ℝ) :
    HasDerivAt (polyG N) (∑ j ∈ Finset.range N, (j : ℝ) * u ^ (j - 1)) u :=
  (HasDerivAt.sum fun j _ ↦ hasDerivAt_pow j u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [polyG_def])

private lemma hasDerivAt_polyH (N : ℕ) (u : ℝ) :
    HasDerivAt (polyH N) (∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (k - 1)) u :=
  (HasDerivAt.sum fun k _ ↦ hasDerivAt_of_eq ((hasDerivAt_pow k u).const_mul (k : ℝ))
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [polyH_def])

private lemma mul_deriv_polyHG_eq_polyW (N : ℕ) (u : ℝ) :
    2 * u * ((∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (k - 1)) * polyG N u -
      polyH N u * (∑ j ∈ Finset.range N, (j : ℝ) * u ^ (j - 1))) = polyW N u := by
  have hpow : ∀ e : ℕ → ℝ, u * ∑ k ∈ Finset.range N, (k : ℝ) * e k * u ^ (k - 1) =
      ∑ k ∈ Finset.range N, (k : ℝ) * e k * u ^ k := fun e ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [mul_left_comm, ← pow_succ']
  have h1 := hpow fun k ↦ (k : ℝ)
  have h2 := hpow fun _ ↦ 1
  simp only [ ← sq, mul_one] at h1 h2
  rw [polyW_eq_double_sum, ← h1, ← h2]; ring

/-- Smooth polynomial quotient expression for `p_N(a, b)` on `(0, ∞)^2`. -/
noncomputable def pNSmooth (N : ℕ) (a b : ℝ) : ℝ :=
  -polyW N ((a / b) ^ ((2 : ℝ) / N)) /
    ((N : ℝ) ^ 2 * a * b * polyG N ((a / b) ^ ((2 : ℝ) / N)) ^ 2)

/-- Definitional expansion of `pNSmooth`. -/
theorem pNSmooth_def (N : ℕ) (a b : ℝ) :
    pNSmooth N a b = -polyW N ((a / b) ^ ((2 : ℝ) / N)) /
      ((N : ℝ) ^ 2 * a * b * polyG N ((a / b) ^ ((2 : ℝ) / N)) ^ 2) := by rfl

/-- Smooth polynomial quotient expression for `q_N(a, b)` on `(0, ∞)^2`. -/
noncomputable def qNSmooth (N : ℕ) (a b : ℝ) : ℝ :=
  (-(N : ℝ) * polyH N ((a / b) ^ ((2 : ℝ) / N)) * polyG N ((a / b) ^ ((2 : ℝ) / N)) +
      polyW N ((a / b) ^ ((2 : ℝ) / N))) /
    ((N : ℝ) ^ 2 * a ^ 2 * polyG N ((a / b) ^ ((2 : ℝ) / N)) ^ 2)

/-- Definitional expansion of `qNSmooth`. -/
theorem qNSmooth_def (N : ℕ) (a b : ℝ) :
    qNSmooth N a b =
      (-(N : ℝ) * polyH N ((a / b) ^ ((2 : ℝ) / N)) * polyG N ((a / b) ^ ((2 : ℝ) / N)) +
          polyW N ((a / b) ^ ((2 : ℝ) / N))) /
        ((N : ℝ) ^ 2 * a ^ 2 * polyG N ((a / b) ^ ((2 : ℝ) / N)) ^ 2) := by rfl

private lemma hasFDerivAt_rN_smooth {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rN N p.1 p.2)
      (qNSmooth N a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pNSmooth N a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u := (a / b) ^ ((2 : ℝ) / N) with hu_def
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos ha hb) ((2 : ℝ) / N)
  have hg_pos : 0 < polyG N u := polyG_pos hN hu_pos
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (a, b))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (a, b))
  have hdiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / p.2)
      ((1 / b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(a / b ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have hm : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / p.2) _ (a, b) :=
      (hfst.mul ((hasDerivAt_inv hb.ne').comp_hasFDerivAt (a, b) hsnd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦ div_eq_mul_inv p.1 p.2)
    refine hasFDerivAt_of_eq hm fun v ↦ ?_
    simp; field_simp [hb.ne']; ring
  have hu_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ ((2 : ℝ) / N))
      (((2 : ℝ) / ((N : ℝ) * a) * u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((2 : ℝ) / ((N : ℝ) * b) * u)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have hc := (Real.hasDerivAt_rpow_const (x := a / b) (p := (2 : ℝ) / N)
      (Or.inl (div_pos ha hb).ne')).comp_hasFDerivAt (a, b) hdiv
    have hupow : (a / b) ^ ((2 : ℝ) / N - 1) * (a / b) = u := by
      rw [hu_def, ← Real.rpow_add_one (div_pos ha hb).ne']; congr 1; ring
    refine hasFDerivAt_of_eq hc fun v ↦ ?_
    simp only [one_div, neg_smul, smul_add, smul_neg, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, neg_apply, ContinuousLinearMap.coe_snd']
    rw [← hupow]; field_simp [ha.ne', hb.ne', hN0]
  have hcomp_HG := ((hasDerivAt_polyH N u).div (hasDerivAt_polyG N u)
    hg_pos.ne').comp_hasFDerivAt (a, b) hu_fderiv
  have hpref : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 / ((N : ℝ) * p.1))
      ((-1 / ((N : ℝ) * a ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) :=
    ((hasDerivAt_of_eq ((hasDerivAt_inv ha.ne').const_mul ((N : ℝ)⁻¹))
      (show (N : ℝ)⁻¹ * -(a ^ 2)⁻¹ = -1 / ((N : ℝ) * a ^ 2) by
        field_simp [ha.ne', hN0])).comp_hasFDerivAt (a, b) hfst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦ by dsimp; field_simp [hN0])
  have hrN : HasFDerivAt (fun p : ℝ × ℝ ↦ rN N p.1 p.2) _ (a, b) :=
    (hpref.mul hcomp_HG).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩) fun p hp ↦
        rN_eq_polyH_div_polyG hN hp.1 hp.2)
  refine hasFDerivAt_of_eq hrN fun v ↦ ?_
  set D := (∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * u ^ (k - 1)) * polyG N u -
    polyH N u * (∑ j ∈ Finset.range N, (j : ℝ) * u ^ (j - 1))
  change (1 / ((N : ℝ) * a)) * ((D / polyG N u ^ 2) *
      ((2 : ℝ) / ((N : ℝ) * a) * u * v.1 + -((2 : ℝ) / ((N : ℝ) * b) * u) * v.2)) +
      (polyH N u / polyG N u) * ((-1 / ((N : ℝ) * a ^ 2)) * v.1) =
    qNSmooth N a b * v.1 + pNSmooth N a b * v.2
  rw [qNSmooth_def, pNSmooth_def, ← hu_def, ← mul_deriv_polyHG_eq_polyW N u]
  field_simp [ha.ne', hb.ne', hN0, hg_pos.ne']; ring

private lemma hasDerivAt_rN_left_of_ne {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    HasDerivAt (fun u : ℝ ↦ rN N u b) (qN N a b) a := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab_sub : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
  have hrpow_ne : a ^ ((2 : ℝ) / N) ≠ b ^ ((2 : ℝ) / N) := fun h ↦
    hab ((Real.rpow_left_inj ha.le hb.le (div_ne_zero two_ne_zero hN0)).mp h)
  have hrpow_sub : (N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) ≠ 0 :=
    mul_ne_zero hN0 (sub_ne_zero.mpr hrpow_ne)
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / (u ^ 2 - b ^ 2))
      (-(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2) a := by
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 - b ^ 2) (2 * a) a :=
      hasDerivAt_of_eq ((hasDerivAt_pow 2 a).sub_const (b ^ 2)) (by ring)
    exact hasDerivAt_of_eq ((hasDerivAt_id' a).div hden hab_sub) (by field_simp [hab_sub]; ring)
  have hd2 : HasDerivAt
      (fun u : ℝ ↦
        u ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (u ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))))
      (-(a ^ ((2 : ℝ) / N - 2) * ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) +
        2 * b ^ ((2 : ℝ) / N)) /
        ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2)) a := by
    have hnum := Real.hasDerivAt_rpow_const (x := a) (p := (2 : ℝ) / N - 1) (Or.inl ha.ne')
    have hden : HasDerivAt (fun u : ℝ ↦ (N : ℝ) * (u ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)))
        (2 * a ^ ((2 : ℝ) / N - 1)) a :=
      hasDerivAt_of_eq (((Real.hasDerivAt_rpow_const (x := a) (p := (2 : ℝ) / N)
        (Or.inl ha.ne')).sub_const (b ^ ((2 : ℝ) / N))).const_mul (N : ℝ)) (by field_simp [hN0])
    refine hasDerivAt_of_eq (hnum.div hden hrpow_sub) ?_
    have hpow_sq : a ^ ((2 : ℝ) / N - 1) * (2 * a ^ ((2 : ℝ) / N - 1)) =
        2 * a ^ ((2 : ℝ) / N - 2) * a ^ ((2 : ℝ) / N) := by
      calc a ^ ((2 : ℝ) / N - 1) * (2 * a ^ ((2 : ℝ) / N - 1))
          = 2 * (a ^ ((2 : ℝ) / N - 1) * a ^ ((2 : ℝ) / N - 1)) := by ring
        _ = 2 * a ^ (((2 : ℝ) / N - 1) + ((2 : ℝ) / N - 1)) := by rw [← Real.rpow_add ha]
        _ = 2 * a ^ (((2 : ℝ) / N - 2) + (2 : ℝ) / N) := by congr 2; ring
        _ = 2 * a ^ ((2 : ℝ) / N - 2) * a ^ ((2 : ℝ) / N) := by rw [Real.rpow_add ha]; ring
    rw [show (2 : ℝ) / N - 1 - 1 = (2 : ℝ) / N - 2 by ring, hpow_sq]
    field_simp [hrpow_sub, hN0]; ring
  have hsub : HasDerivAt (fun u : ℝ ↦ rN N u b) _ a :=
    (hd1.sub hd2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hab) fun u hu ↦ rN_of_ne N hu)
  rw [qN_of_ne N hab]; exact hasDerivAt_of_eq hsub (by ring)

private lemma hasDerivAt_rN_right_of_ne {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    HasDerivAt (fun v : ℝ ↦ rN N a v) (pN N a b) b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab_sub : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
  have hrpow_ne : a ^ ((2 : ℝ) / N) ≠ b ^ ((2 : ℝ) / N) := fun h ↦
    hab ((Real.rpow_left_inj ha.le hb.le (div_ne_zero two_ne_zero hN0)).mp h)
  have hrpow_sub : (N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)) ≠ 0 :=
    mul_ne_zero hN0 (sub_ne_zero.mpr hrpow_ne)
  have hd1 : HasDerivAt (fun v : ℝ ↦ a / (a ^ 2 - v ^ 2))
      (2 * a * b / (a ^ 2 - b ^ 2) ^ 2) b := by
    have hden : HasDerivAt (fun v : ℝ ↦ a ^ 2 - v ^ 2) (-(2 * b)) b :=
      hasDerivAt_of_eq ((hasDerivAt_pow 2 b).const_sub (a ^ 2)) (by ring)
    exact hasDerivAt_of_eq ((hasDerivAt_const b a).div hden hab_sub) (by field_simp [hab_sub]; ring)
  have hd2 : HasDerivAt
      (fun v : ℝ ↦
        a ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - v ^ ((2 : ℝ) / N))))
      (2 * a ^ ((2 : ℝ) / N - 1) * b ^ ((2 : ℝ) / N - 1) /
        ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) ^ 2) b := by
    have hden : HasDerivAt (fun v : ℝ ↦ (N : ℝ) * (a ^ ((2 : ℝ) / N) - v ^ ((2 : ℝ) / N)))
        (-(2 * b ^ ((2 : ℝ) / N - 1))) b :=
      hasDerivAt_of_eq (((Real.hasDerivAt_rpow_const (x := b) (p := (2 : ℝ) / N)
        (Or.inl hb.ne')).const_sub (a ^ ((2 : ℝ) / N))).const_mul (N : ℝ)) (by field_simp [hN0])
    exact hasDerivAt_of_eq ((hasDerivAt_const b (a ^ ((2 : ℝ) / N - 1))).div hden hrpow_sub)
      (by field_simp [hrpow_sub]; ring)
  have hsub : HasDerivAt (fun v : ℝ ↦ rN N a v) _ b :=
    (hd1.sub hd2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds (Ne.symm hab)) fun v hv ↦
        rN_of_ne N (Ne.symm hv))
  rw [pN_of_ne N hab]; exact hsub

/-- Agreement `qNSmooth N a b = qN N a b` on `(0, ∞)^2` (`1 ≤ N`), across `a = b`. -/
theorem qNSmooth_eq_qN {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    qNSmooth N a b = qN N a b := by
  by_cases hab : a = b
  · subst hab
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [qN_self, qStar_def, qNSmooth_def, div_self ha.ne', Real.one_rpow, polyG_one, polyH_one,
      polyW_one]
    field_simp [hN0, ha.ne']; ring
  · have hpair : HasDerivAt (fun u : ℝ ↦ (u, b)) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have hd : HasDerivAt (fun u : ℝ ↦ rN N u b) (qNSmooth N a b) a := by
      simpa [Function.comp_def] using (hasFDerivAt_rN_smooth hN ha hb).comp_hasDerivAt a hpair
    exact hd.unique (hasDerivAt_rN_left_of_ne hN ha hb hab)

/-- Agreement `pNSmooth N a b = pN N a b` on `(0, ∞)^2` (`1 ≤ N`), across `a = b`. -/
theorem pNSmooth_eq_pN {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pNSmooth N a b = pN N a b := by
  by_cases hab : a = b
  · subst hab
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pN_self, pStar_def, pNSmooth_def, div_self ha.ne', Real.one_rpow, polyG_one, polyW_one]
    field_simp [hN0, ha.ne']
  · have hpair : HasDerivAt (fun v : ℝ ↦ (a, v)) (0, 1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    have hd : HasDerivAt (fun v : ℝ ↦ rN N a v) (pNSmooth N a b) b := by
      simpa [Function.comp_def] using (hasFDerivAt_rN_smooth hN ha hb).comp_hasDerivAt b hpair
    exact hd.unique (hasDerivAt_rN_right_of_ne hN ha hb hab)

/-- Joint Fréchet derivative of `r_N` at `(a, b) ∈ (0, ∞)^2` (`1 ≤ N`), including `a = b`. -/
theorem hasFDerivAt_rN {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rN N p.1 p.2)
      (qN N a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pN N a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  rw [← qNSmooth_eq_qN hN ha hb, ← pNSmooth_eq_pN hN ha hb]
  exact hasFDerivAt_rN_smooth hN ha hb

/-- First partial derivative `∂_a r_N(a, b) = q_N(a, b)` for `1 ≤ N` and `a, b > 0`. -/
theorem hasDerivAt_rN_left {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun u : ℝ ↦ rN N u b) (qN N a b) a := by
  have hpair : HasDerivAt (fun u : ℝ ↦ (u, b)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  simpa [Function.comp_def] using (hasFDerivAt_rN hN ha hb).comp_hasDerivAt a hpair

/-- First-variable Fréchet derivative of `r_N` for `1 ≤ N` and `a, b > 0`. -/
theorem hasFDerivAt_rN_left {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun u : ℝ ↦ rN N u b) (qN N a b • ContinuousLinearMap.id ℝ ℝ) a :=
  hasFDerivAt_of_eq (hasDerivAt_rN_left hN ha hb).hasFDerivAt fun _ ↦ by simp [mul_comm]

/-- Second partial derivative `∂_b r_N(a, b) = p_N(a, b)` for `1 ≤ N` and `a, b > 0`. -/
theorem hasDerivAt_rN_right {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun v : ℝ ↦ rN N a v) (pN N a b) b := by
  have hpair : HasDerivAt (fun v : ℝ ↦ (a, v)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  simpa [Function.comp_def] using (hasFDerivAt_rN hN ha hb).comp_hasDerivAt b hpair

/-- Second-variable Fréchet derivative of `r_N` for `1 ≤ N` and `a, b > 0`. -/
theorem hasFDerivAt_rN_right {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun v : ℝ ↦ rN N a v) (pN N a b • ContinuousLinearMap.id ℝ ℝ) b :=
  hasFDerivAt_of_eq (hasDerivAt_rN_right hN ha hb).hasFDerivAt fun _ ↦ by simp [mul_comm]

private lemma continuousOn_finset_sum {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} {U : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_ratio_rpow (N : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ ((2 : ℝ) / N)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ContinuousOn.rpow
    (continuous_fst.continuousOn.div continuous_snd.continuousOn fun _ hp ↦ hp.2.ne')
    continuousOn_const fun _ hp ↦ Or.inl (div_pos hp.1 hp.2).ne'

private lemma continuousOn_polyGW_ratio (N : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polyG N ((p.1 / p.2) ^ ((2 : ℝ) / N)))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ polyW N ((p.1 / p.2) ^ ((2 : ℝ) / N)))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hu := continuousOn_ratio_rpow N
  refine ⟨by simp only [polyG_def]; exact continuousOn_finset_sum _ fun _ _ ↦ hu.pow _, ?_⟩
  simp only [polyW_def]; exact continuousOn_finset_sum _ fun _ _ ↦
    continuousOn_finset_sum _ fun _ _ ↦ continuousOn_const.mul (hu.pow _)

/-- Continuity of `pN N` on `(0, ∞) × (0, ∞)` (`1 ≤ N`). -/
theorem continuousOn_pN {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ pN N p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  obtain ⟨hG, hW⟩ := continuousOn_polyGW_ratio N
  refine (hW.neg.div (((continuousOn_const.mul continuous_fst.continuousOn).mul
      continuous_snd.continuousOn).mul (hG.pow 2)) fun p hp ↦ ?_).congr
    fun p hp ↦ (pNSmooth_eq_pN hN hp.1 hp.2).symm
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_pos := polyG_pos hN (Real.rpow_pos_of_pos (div_pos hp.1 hp.2) ((2 : ℝ) / N))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN0) hp.1.ne') hp.2.ne')
    (pow_ne_zero 2 hg_pos.ne')

/-- Continuity of `qN N` on `(0, ∞) × (0, ∞)` (`1 ≤ N`). -/
theorem continuousOn_qN {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ qN N p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  obtain ⟨hG, hW⟩ := continuousOn_polyGW_ratio N
  have hH : ContinuousOn (fun p : ℝ × ℝ ↦ polyH N ((p.1 / p.2) ^ ((2 : ℝ) / N)))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simp only [polyH_def]
    exact continuousOn_finset_sum _ fun _ _ ↦
      continuousOn_const.mul ((continuousOn_ratio_rpow N).pow _)
  refine ((((continuousOn_const.mul hH).mul hG).add hW).div
      ((continuousOn_const.mul (continuous_fst.continuousOn.pow 2)).mul (hG.pow 2))
      fun p hp ↦ ?_).congr fun p hp ↦ (qNSmooth_eq_qN hN hp.1 hp.2).symm
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_pos := polyG_pos hN (Real.rpow_pos_of_pos (div_pos hp.1 hp.2) ((2 : ℝ) / N))
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN0) (pow_ne_zero 2 hp.1.ne'))
    (pow_ne_zero 2 hg_pos.ne')

private lemma hasFDerivAt_finset_sum {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset α) {f : α → E → F}
    {f' : α → E →L[ℝ] F} {x : E} (hf : ∀ a ∈ s, HasFDerivAt (f a) (f' a) x) :
    HasFDerivAt (fun y ↦ ∑ a ∈ s, f a y) (∑ a ∈ s, f' a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasFDerivAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hasFDerivAt_sum_erase_proj {d : ℕ} {g : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)}
    {K Q P : ℝ → ℝ → ℝ} {U : Set (Fin d → ℝ)} {σ : Fin d → ℝ} (hU : U ∈ 𝓝 σ)
    (hg : ∀ τ ∈ U, g τ = ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      K (τ j) (τ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
    (hK : ∀ j : Fin d, ∀ k ∈ Finset.univ.erase j,
      HasFDerivAt (fun p : ℝ × ℝ ↦ K p.1 p.2)
        (Q (σ j) (σ k) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          P (σ j) (σ k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ j, σ k)) :
    HasFDerivAt g
      (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        ContinuousLinearMap.smulRight
          (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
  have hterm : ∀ j : Fin d, ∀ k ∈ Finset.univ.erase j,
      HasFDerivAt
        (fun τ : Fin d → ℝ ↦ K (τ j) (τ k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
        (ContinuousLinearMap.smulRight
          (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := fun j k hk ↦ by
    have hpair :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt (x := σ)).prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt (x := σ))
    exact hasFDerivAt_of_eq (((hK j k hk).comp σ hpair).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  exact (hasFDerivAt_finset_sum Finset.univ fun j _ ↦
    hasFDerivAt_finset_sum (Finset.univ.erase j) fun k hk ↦
      hterm j k hk).congr_of_eventuallyEq (Filter.eventually_of_mem hU fun τ hτ ↦ hg τ hτ)

private lemma sum_erase_smulRight_diag {d : ℕ} (Q P : ℝ → ℝ → ℝ) (σ : Fin d → ℝ) (i : Fin d) :
    (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      ContinuousLinearMap.smulRight
        (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
          P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
      (Pi.single i 1) (Pi.single i 1) = ∑ k ∈ Finset.univ.erase i, Q (σ i) (σ k) := by
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, mul_one]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  · intro j _ hji; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_erase_smulRight_offDiag {d : ℕ} (Q P : ℝ → ℝ → ℝ) (σ : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) (hsymm : P (σ j) (σ i) = P (σ i) (σ j)) :
    (∑ m : Fin d, ∑ k ∈ Finset.univ.erase m,
      ContinuousLinearMap.smulRight
        (Q (σ m) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m +
          P (σ m) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m))
      (Pi.single i 1) (Pi.single j 1) = P (σ i) (σ j) := by
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp [hij.symm, hsymm]
    · intro k _ hki; simp [hij.symm, hki]
    · intro hi; exact False.elim (hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  · intro m _ hmj; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Fréchet derivative of `fderiv ℝ (dlnEntropyChamber N d)` at any `σ` with `∀ i, 0 < σ i`
(`1 ≤ N`), expressing the second Fréchet derivative in terms of `qN` and `pN`. -/
theorem hasFDerivAt_fderiv_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    HasFDerivAt (fderiv ℝ (dlnEntropyChamber N d))
      (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        ContinuousLinearMap.smulRight
          (qN N (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            pN N (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
  have hopen : IsOpen {τ : Fin d → ℝ | ∀ i, 0 < τ i} := by
    rw [show {τ : Fin d → ℝ | ∀ i, 0 < τ i} = ⋂ i : Fin d, {τ : Fin d → ℝ | 0 < τ i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  refine hasFDerivAt_sum_erase_proj (hopen.mem_nhds hpos) (fun τ hτ ↦ ?_)
    (fun j k _ ↦ hasFDerivAt_rN hN (hpos j) (hpos k))
  rw [(hasFDerivAt_dlnEntropyChamber hN hτ).fderiv]; simp only [Finset.sum_smul]

/-- Diagonal coordinate entry `(∇²_σ S_N(σ))_{ii} = ∑_{k ≠ i} q_N(σ_i, σ_k)` (`1 ≤ N`). -/
theorem entropyEuclideanHessian_apply_diag {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (i : Fin d) :
    entropyEuclideanHessian N d σ i i = ∑ k ∈ Finset.univ.erase i, qN N (σ i) (σ k) := by
  rw [entropyEuclideanHessian_apply, (hasFDerivAt_fderiv_dlnEntropyChamber hN hpos).fderiv]
  exact sum_erase_smulRight_diag (qN N) (pN N) σ i

/-- Off-diagonal coordinate entry `(∇²_σ S_N(σ))_{ij} = p_N(σ_i, σ_j)` (`i ≠ j`, `1 ≤ N`). -/
theorem entropyEuclideanHessian_apply_offDiag {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) {i j : Fin d} (hij : i ≠ j) :
    entropyEuclideanHessian N d σ i j = pN N (σ i) (σ j) := by
  rw [entropyEuclideanHessian_apply, (hasFDerivAt_fderiv_dlnEntropyChamber hN hpos).fderiv]
  exact sum_erase_smulRight_offDiag (qN N) (pN N) σ hij (pN_symm N (σ j) (σ i))

/-- Symmetry (`IsHermitian` over `ℝ`) of `entropyEuclideanHessian N d σ` (`1 ≤ N`). -/
theorem isHermitian_entropyEuclideanHessian {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) : (entropyEuclideanHessian N d σ).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [entropyEuclideanHessian_apply_offDiag hN hpos hij,
      entropyEuclideanHessian_apply_offDiag hN hpos (Ne.symm hij), pN_symm]

/-- Bilinear second Fréchet derivative of `dlnEntropyChamber N d` as quadratic form of
`entropyEuclideanHessian N d σ`. -/
theorem fderiv_fderiv_dlnEntropyChamber_apply (N d : ℕ) (σ u v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) σ u v =
      ∑ i : Fin d, ∑ j : Fin d, entropyEuclideanHessian N d σ i j * u i * v j := by
  have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, entropyEuclideanHessian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Isotropic diagonal entry `(∇²_σ S_N(vecDiag d s))_{ii} = (d - 1) qStar N s`. -/
theorem entropyEuclideanHessian_vecDiag_diag {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) (i : Fin d) :
    entropyEuclideanHessian N d (vecDiag d s) i i = ((d : ℝ) - 1) * qStar N s := by
  rw [entropyEuclideanHessian_apply_diag hN (fun _ ↦ by simpa using hs) i]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd]

/-- Isotropic off-diagonal entry `(∇²_σ S_N(vecDiag d s))_{ij} = pStar N s` (`i ≠ j`). -/
theorem entropyEuclideanHessian_vecDiag_offDiag {N d : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 < s) {i j : Fin d} (hij : i ≠ j) :
    entropyEuclideanHessian N d (vecDiag d s) i j = pStar N s := by
  rw [entropyEuclideanHessian_apply_offDiag hN (fun _ ↦ by simpa using hs) hij]; simp

/-- Continuity of `entropyEuclideanHessian N d` on `{σ | ∀ i, 0 < σ i}` (`1 ≤ N`). -/
theorem continuousOn_entropyEuclideanHessian {N d : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (entropyEuclideanHessian N d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
  let U : Set (Fin d → ℝ) := {σ | ∀ m, 0 < σ m}
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hcont : ContinuousOn (fun σ : Fin d → ℝ ↦ ∑ k ∈ Finset.univ.erase i, qN N (σ i) (σ k)) U :=
      continuousOn_finset_sum _ fun k _ ↦
        (continuousOn_qN hN).comp (s := U)
          ((continuous_apply i).continuousOn.prodMk (continuous_apply k).continuousOn)
          fun _ hσ ↦ ⟨hσ i, hσ k⟩
    exact hcont.congr fun _ hσ ↦ entropyEuclideanHessian_apply_diag hN hσ i
  · have hcont : ContinuousOn (fun σ : Fin d → ℝ ↦ pN N (σ i) (σ j)) U :=
      (continuousOn_pN hN).comp (s := U)
        ((continuous_apply i).continuousOn.prodMk (continuous_apply j).continuousOn)
        fun _ hσ ↦ ⟨hσ i, hσ j⟩
    exact hcont.congr fun _ hσ ↦ entropyEuclideanHessian_apply_offDiag hN hσ hij

/-- Continuity of `entropyEuclideanHessian N d` on the closed chamber `svChamber d` (`1 ≤ N`). -/
theorem continuousOn_entropyEuclideanHessian_svChamber {N d : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (entropyEuclideanHessian N d) (svChamber d) :=
  (continuousOn_entropyEuclideanHessian hN).mono fun _ h ↦ (mem_svChamber_iff.mp h).2

/-- Pairwise `2 × 2` block decomposition `∇²_σ S_N(σ) = ∑_{i < j} ι_{ij} B_N^{(ij)}(σ) ι_{ij}ᵀ`. -/
theorem entropyEuclideanHessian_eq_sum_blocks {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    entropyEuclideanHessian N d σ =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ := by
  have hblock_entry : ∀ i j k l : Fin d,
      (iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ) k l =
        (if k = i then 1 else 0) * qN N (σ i) (σ j) * (if l = i then 1 else 0) +
        (if k = i then 1 else 0) * pN N (σ i) (σ j) * (if l = j then 1 else 0) +
        (if k = j then 1 else 0) * pN N (σ i) (σ j) * (if l = i then 1 else 0) +
        (if k = j then 1 else 0) * qN N (σ j) (σ i) * (if l = j then 1 else 0) := by
    intro i j k l
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, iotaPair_apply_zero, iotaPair_apply_one,
      hessianBlock_zero_zero, hessianBlock_zero_one, hessianBlock_one_zero, hessianBlock_one_one]
    ring
  have hoff_lt : ∀ a b : Fin d, a < b →
      (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        (iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ) a b) = pN N (σ a) (σ b) := by
    intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    simp only [hblock_entry]; rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hne, hne.symm]
      · intro j _ hjb; simp [hne.symm, Ne.symm hjb]
      · intro hb; exact False.elim (hb (Finset.mem_Ioi.mpr hab))
    · intro i _ hia; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hai : a ≠ i := Ne.symm hia
      by_cases haj : a = j
      · subst haj; simp [hai, ne_of_gt (lt_trans (Finset.mem_Ioi.mp hj) hab), hne.symm]
      · simp [hai, haj]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  ext k l; rw [Matrix.sum_apply]; simp_rw [Matrix.sum_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [hblock_entry]; rw [entropyEuclideanHessian_apply_diag hN hpos k]
    have hsimp : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
        (if k = i then (1 : ℝ) else 0) * qN N (σ i) (σ j) * (if k = i then 1 else 0) +
          (if k = i then 1 else 0) * pN N (σ i) (σ j) * (if k = j then 1 else 0) +
          (if k = j then 1 else 0) * pN N (σ i) (σ j) * (if k = i then 1 else 0) +
          (if k = j then 1 else 0) * qN N (σ j) (σ i) * (if k = j then 1 else 0) =
        (if i = k then qN N (σ k) (σ j) else 0) +
          (if j = k then qN N (σ k) (σ i) else 0) := fun i j hj ↦ by
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      by_cases hik : i = k
      · subst hik; simp [hij, hij.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [hij, hij.symm]
        · simp [Ne.symm hik, Ne.symm hjk, hik, hjk]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hsimp i j hj]
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, if i = k then qN N (σ k) (σ j) else 0) =
        ∑ j ∈ Finset.Ioi k, qN N (σ k) (σ j) := by
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have h2 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, if j = k then qN N (σ k) (σ i) else 0) =
        ∑ i ∈ Finset.Iio k, qN N (σ k) (σ i) := by
      have hinner : ∀ i : Fin d,
          (∑ j ∈ Finset.Ioi i, if j = k then qN N (σ k) (σ i) else 0) =
            if i < k then qN N (σ k) (σ i) else 0 := fun i ↦ by
        by_cases hik : i < k
        · rw [Finset.sum_eq_single k]; · simp [hik]
          · intro j _ hjk; simp [hjk]
          · intro hk; exact False.elim (hk (Finset.mem_Ioi.mpr hik))
        · simp only [hik, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
            simp [show j ≠ k from fun h ↦ hik (h ▸ Finset.mem_Ioi.mp hj)]
      simp_rw [hinner, ← Finset.sum_filter]; congr 1; ext i; simp
    have hunion : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
      ext m; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) :=
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
    rw [h1, h2, ← Finset.sum_union hdisj, hunion]
  · rw [entropyEuclideanHessian_apply_offDiag hN hpos hkl]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact (hoff_lt k l hlt).symm
    · have hsymm_entry : ∀ i j : Fin d,
          (iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ) k l =
            (iotaPair i j * hessianBlock N i j σ * (iotaPair i j)ᵀ) l k := by
        intro i j; simp only [hblock_entry]; ring
      simp_rw [hsymm_entry]; rw [hoff_lt l k hgt, pN_symm]

/-! ### 3. Infinite-Depth Euclidean Hessian Kernels (`S_∞`) -/

/-- Off-diagonal pairwise Euclidean Hessian kernel of `S_∞`, extended by `-1 / (6 a^2)` at
`a = b`. -/
noncomputable def pInf (a b : ℝ) : ℝ :=
  if a = b then -(1 / (6 * a ^ 2))
  else 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 - a⁻¹ * b⁻¹ / (2 * Real.log (a / b) ^ 2)

/-- Definitional expansion of `pInf`. -/
theorem pInf_def (a b : ℝ) :
    pInf a b = if a = b then -(1 / (6 * a ^ 2))
      else 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 - a⁻¹ * b⁻¹ / (2 * Real.log (a / b) ^ 2) := by rfl

/-- Off-diagonal formula for `pInf` when `a ≠ b`. -/
theorem pInf_of_ne {a b : ℝ} (hab : a ≠ b) :
    pInf a b = 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 - a⁻¹ * b⁻¹ / (2 * Real.log (a / b) ^ 2) := by
  simp [pInf_def, hab]

/-- Diagonal value `p_∞(a, a) = -1 / (6 a^2)`. -/
@[simp] theorem pInf_self (a : ℝ) : pInf a a = -(1 / (6 * a ^ 2)) := by simp [pInf_def]

/-- Symmetry `p_∞(a, b) = p_∞(b, a)` for `a, b > 0`. -/
theorem pInf_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : pInf a b = pInf b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [pInf_of_ne hab, pInf_of_ne (Ne.symm hab),
      show Real.log (b / a) ^ 2 = Real.log (a / b) ^ 2 by
        rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring,
      show (b ^ 2 - a ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 by ring]
    ring

/-- Diagonal pairwise Euclidean Hessian summand kernel of `S_∞`, extended by `-1 / (3 a^2)` at
`a = b`. -/
noncomputable def qInf (a b : ℝ) : ℝ :=
  if a = b then -(1 / (3 * a ^ 2))
  else -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
    (a ^ 2)⁻¹ * (Real.log (a / b) + 1) / (2 * Real.log (a / b) ^ 2)

/-- Definitional expansion of `qInf`. -/
theorem qInf_def (a b : ℝ) :
    qInf a b = if a = b then -(1 / (3 * a ^ 2))
      else -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
        (a ^ 2)⁻¹ * (Real.log (a / b) + 1) / (2 * Real.log (a / b) ^ 2) := by rfl

/-- Off-diagonal formula for `qInf` when `a ≠ b`. -/
theorem qInf_of_ne {a b : ℝ} (hab : a ≠ b) :
    qInf a b = -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
      (a ^ 2)⁻¹ * (Real.log (a / b) + 1) / (2 * Real.log (a / b) ^ 2) := by simp [qInf_def, hab]

/-- Diagonal value `q_∞(a, a) = -1 / (3 a^2)`. -/
@[simp] theorem qInf_self (a : ℝ) : qInf a a = -(1 / (3 * a ^ 2)) := by simp [qInf_def]

private lemma euler_rInf_pInf_qInf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    qInf a b = (-rInf a b - b * pInf a b) / a := by
  by_cases hab : a = b
  · subst hab; rw [qInf_self, pInf_self, rInf_self]; field_simp [ha.ne']; ring
  · rw [qInf_of_ne hab, pInf_of_ne hab, rInf_of_ne hab]
    have hab2 : a ^ 2 ≠ b ^ 2 := fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hab_sub : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab2
    have hlog_div : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * Real.log (a / b) := by
      rw [Real.log_pow, Real.log_pow, Real.log_div ha.ne' hb.ne']; push_cast; ring
    have hlog_ne : Real.log (a / b) ≠ 0 := fun h0 ↦
      hab2 ((Real.log_injOn_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb))
        (sub_eq_zero.mp (by rw [hlog_div, h0, mul_zero])))
    rw [hlog_div]; field_simp [ha.ne', hb.ne', hab_sub, hlog_ne]; ring

/-- Joint Fréchet derivative of `r_∞` at any `(a, b)` with `0 < a`, `0 < b`, and `a ≠ b`. -/
theorem hasFDerivAt_rInf_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rInf p.1 p.2)
      (qInf a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pInf a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hab_sub : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
  have hlog_ne : Real.log (a / b) ≠ 0 := fun h0 ↦ by
    have heq := Real.exp_log (div_pos ha hb)
    rw [h0, Real.exp_zero] at heq; exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (a, b))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (a, b))
  have hd_sub : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2)
      ((2 * a) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have h12 := ((hasDerivAt_pow 2 a).comp_hasFDerivAt (a, b) hfst).sub
      ((hasDerivAt_pow 2 b).comp_hasFDerivAt (a, b) hsnd)
    refine hasFDerivAt_of_eq (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      fun _ ↦ by simp
  have hd_q1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / (p.1 ^ 2 - p.2 ^ 2))
      ((-(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * a * b / (a ^ 2 - b ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have hm : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / (p.1 ^ 2 - p.2 ^ 2)) _ (a, b) :=
      (hfst.mul ((hasDerivAt_inv hab_sub).comp_hasFDerivAt (a, b) hd_sub)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ : ℝ × ℝ ↦ div_eq_mul_inv _ _)
    refine hasFDerivAt_of_eq hm fun _ ↦ ?_
    simp; field_simp [hab_sub]; ring
  have hd_log : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.log p.1 - Real.log p.2)
      (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ - b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) :=
    (((Real.hasDerivAt_log ha.ne').comp_hasFDerivAt (a, b) hfst).sub
      ((Real.hasDerivAt_log hb.ne').comp_hasFDerivAt (a, b) hsnd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_den : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1 * (Real.log p.1 - Real.log p.2))
      ((2 * (Real.log (a / b) + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * a * b⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have hm : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1 * (Real.log p.1 - Real.log p.2)) _ (a, b) :=
      (((hfst.const_smul (2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).mul hd_log).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hasFDerivAt_of_eq hm fun _ ↦ ?_
    rw [Real.log_div ha.ne' hb.ne']; simp; field_simp [ha.ne']; ring
  have hden_val : 2 * a * (Real.log a - Real.log b) = 2 * a * Real.log (a / b) := by
    rw [Real.log_div ha.ne' hb.ne']
  have hden_ne : 2 * a * (Real.log a - Real.log b) ≠ 0 := by
    rw [hden_val]; exact mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hlog_ne
  have hd_q2 := (hasDerivAt_inv hden_ne).comp_hasFDerivAt (a, b) hd_den
  let U : Set (ℝ × ℝ) := (Set.Ioi 0 ×ˢ Set.Ioi 0) ∩ {p | p.1 ≠ p.2}
  have hnhd : U ∈ 𝓝 (a, b) :=
    ((isOpen_Ioi.prod isOpen_Ioi).inter (isOpen_ne_fun continuous_fst continuous_snd)).mem_nhds
      ⟨⟨ha, hb⟩, hab⟩
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ rInf p.1 p.2) _ (a, b) :=
    (hd_q1.sub hd_q2).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd fun p hp ↦ by
      change rInf p.1 p.2 =
        p.1 / (p.1 ^ 2 - p.2 ^ 2) - (2 * p.1 * (Real.log p.1 - Real.log p.2))⁻¹
      rw [rInf_of_ne hp.2, Real.log_pow, Real.log_pow]
      have hp1 : p.1 ≠ 0 := hp.1.1.ne'
      push_cast; field_simp [hp1])
  refine hasFDerivAt_of_eq hsub fun v ↦ ?_
  rw [qInf_of_ne hab, pInf_of_ne hab]
  simp [hden_val]; field_simp [ha.ne', hb.ne', hab_sub, hlog_ne]; ring

/-- Fréchet derivative of `fderiv ℝ (dlnEntropyInfChamber d)` on distinct positive singular
values. -/
theorem hasFDerivAt_fderiv_dlnEntropyInfChamber_of_distinct {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) :
    HasFDerivAt (fderiv ℝ (dlnEntropyInfChamber d))
      (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        ContinuousLinearMap.smulRight
          (qInf (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            pInf (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
  let U : Set (Fin d → ℝ) := {τ | ∀ m, 0 < τ m} ∩ {τ | ∀ m n, m ≠ n → τ m ≠ τ n}
  have h1 : IsOpen {τ : Fin d → ℝ | ∀ m, 0 < τ m} := by
    rw [show {τ : Fin d → ℝ | ∀ m, 0 < τ m} = ⋂ m : Fin d, {τ : Fin d → ℝ | 0 < τ m} by ext; simp]
    exact isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_apply m)
  have h2 : IsOpen {τ : Fin d → ℝ | ∀ m n, m ≠ n → τ m ≠ τ n} := by
    have heq : {τ : Fin d → ℝ | ∀ m n, m ≠ n → τ m ≠ τ n} =
        ⋂ m : Fin d, ⋂ n ∈ Finset.univ.erase m, {τ : Fin d → ℝ | τ m ≠ τ n} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h m n hnm ↦ h m n hnm.symm, fun h m n hmn ↦ h m n hmn.symm⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun m ↦
      isOpen_biInter_finset fun n _ ↦ isOpen_ne_fun (continuous_apply m) (continuous_apply n)
  refine hasFDerivAt_sum_erase_proj ((h1.inter h2).mem_nhds ⟨hpos, hdist⟩) (fun τ hτ ↦ ?_)
    fun j k hk ↦ hasFDerivAt_rInf_of_ne (hpos j) (hpos k)
      (hdist j k (Finset.mem_erase.mp hk).1.symm)
  rw [(hasFDerivAt_dlnEntropyInfChamber_of_distinct hτ.1 hτ.2).fderiv]; simp only [Finset.sum_smul]

/-- Diagonal second coordinate derivative `(∇²_σ S_∞(σ))_{ii} = ∑_{k ≠ i} q_∞(σ_i, σ_k)`. -/
theorem fderiv_fderiv_dlnEntropyInfChamber_diag_of_distinct {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) (i : Fin d) :
    fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ (Pi.single i 1) (Pi.single i 1) =
      ∑ k ∈ Finset.univ.erase i, qInf (σ i) (σ k) := by
  rw [(hasFDerivAt_fderiv_dlnEntropyInfChamber_of_distinct hpos hdist).fderiv]
  exact sum_erase_smulRight_diag qInf pInf σ i

/-- Off-diagonal second coordinate derivative `(∇²_σ S_∞(σ))_{ij} = p_∞(σ_i, σ_j)` (`i ≠ j`). -/
theorem fderiv_fderiv_dlnEntropyInfChamber_offDiag_of_distinct {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) {i j : Fin d} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ (Pi.single i 1) (Pi.single j 1) =
      pInf (σ i) (σ j) := by
  rw [(hasFDerivAt_fderiv_dlnEntropyInfChamber_of_distinct hpos hdist).fderiv]
  exact sum_erase_smulRight_offDiag qInf pInf σ hij (pInf_symm (hpos j) (hpos i))

private noncomputable def sinhSlope (t : ℝ) : ℝ :=
  if t = 0 then 2 else (Real.exp t - Real.exp (-t)) / t

private noncomputable def sinhCubicRem (t : ℝ) : ℝ :=
  if t = 0 then (1 / 3 : ℝ) else (Real.exp t - Real.exp (-t) - 2 * t) / t ^ 3

private lemma continuousAt_sinhSlope_zero : ContinuousAt sinhSlope 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) 2 0 := by
    have h := (Real.hasDerivAt_exp 0).sub
      ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg 0))
    exact hasDerivAt_of_eq (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      (by norm_num [Real.exp_zero])
  rw [continuousAt_iff_punctured_nhds, show sinhSlope 0 = 2 by simp [sinhSlope]]
  refine hd.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht; simp [sinhSlope, ht0, div_eq_inv_mul]

private lemma continuousAt_sinhCubicRem_zero : ContinuousAt sinhCubicRem 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht; rw [Real.dist_eq]
  by_cases ht0 : t = 0
  · subst ht0; simpa [sinhCubicRem] using hε
  · have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
    have hb1 := Real.exp_bound ht1 (by decide : 0 < 4)
    have hb2 := Real.exp_bound (show |-t| ≤ 1 by simpa using ht1) (by decide : 0 < 4)
    have hsum1 : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      push_cast; ring
    have hsum2 : ∑ m ∈ Finset.range 4, (-t) ^ m / (m.factorial : ℝ) =
        1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      push_cast; ring
    rw [hsum1] at hb1; rw [hsum2, abs_neg] at hb2
    have hpow_le : |t| ^ 4 * ((4 + 1 : ℕ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) ≤ |t| ^ 4 :=
      mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 4) (by norm_num [Nat.factorial])
    have hb1' := hb1.trans hpow_le; have hb2' := hb2.trans hpow_le
    have hdiff : |(Real.exp t - Real.exp (-t)) - (2 * t + t ^ 3 / 3)| ≤ 2 * |t| ^ 4 := by
      rw [show (Real.exp t - Real.exp (-t)) - (2 * t + t ^ 3 / 3) =
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) -
          (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hrew : sinhCubicRem t - 1 / 3 =
        ((Real.exp t - Real.exp (-t)) - (2 * t + t ^ 3 / 3)) / t ^ 3 := by
      simp only [sinhCubicRem, ht0, ↓reduceIte]; field_simp [ht0]; ring
    rw [show sinhCubicRem 0 = 1 / 3 by simp [sinhCubicRem], hrew, abs_div, abs_pow]
    have hdiv : |(Real.exp t - Real.exp (-t)) - (2 * t + t ^ 3 / 3)| / |t| ^ 3 ≤ 2 * |t| := by
      rw [div_le_iff₀ (pow_pos (abs_pos.mpr ht0) 3)]; exact hdiff.trans_eq (by ring)
    have hlt_half : |t| < ε / 2 := lt_of_lt_of_le ht (min_le_right _ _)
    exact lt_of_le_of_lt hdiv (by linarith)

/-- Diagonal limit `p_∞(s, b) → -1 / (6 s^2)` as `b → s > 0`. -/
theorem tendsto_pInf_diag {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ ↦ pInf s b) (𝓝 s) (𝓝 (-(1 / (6 * s ^ 2)))) := by
  let ker : ℝ → ℝ := fun t ↦ -(sinhCubicRem t * (sinhSlope t + 2)) / (2 * sinhSlope t ^ 2)
  have hker_zero : ContinuousAt ker 0 :=
    (((continuousAt_sinhCubicRem_zero.mul
      (continuousAt_sinhSlope_zero.add continuousAt_const)).neg).div
      (continuousAt_const.mul (continuousAt_sinhSlope_zero.pow 2))) (by simp [sinhSlope])
  have hdiv : Tendsto (fun b : ℝ ↦ s / b) (𝓝 s) (𝓝 1) := by
    rw [← div_self hs.ne']; exact tendsto_const_nhds.div tendsto_id hs.ne'
  have ht_lim : Tendsto (fun b : ℝ ↦ Real.log (s / b)) (𝓝 s) (𝓝 0) := by
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  have hprod : Tendsto (fun b : ℝ ↦ (s * b)⁻¹ * ker (Real.log (s / b)))
      (𝓝 s) (𝓝 ((s * s)⁻¹ * ker 0)) :=
    ((tendsto_const_nhds.mul tendsto_id).inv₀ (mul_ne_zero hs.ne' hs.ne')).mul
      (hker_zero.tendsto.comp ht_lim)
  rw [show (s * s)⁻¹ * ker 0 = -(1 / (6 * s ^ 2)) by
    simp only [ker, sinhCubicRem, sinhSlope, ↓reduceIte]; field_simp [hs.ne']; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with b hb
  by_cases hbs : s = b
  · subst hbs
    simp only [pInf_self, div_self hs.ne', Real.log_one, ker, sinhCubicRem, sinhSlope, ↓reduceIte]
    field_simp [hs.ne']; ring
  · rw [pInf_of_ne hbs]
    set t := Real.log (s / b) with ht_def
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos hs hb)
      rw [← ht_def, h0, Real.exp_zero] at heq
      exact hbs ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    have hexp_t : Real.exp t = s / b := Real.exp_log (div_pos hs hb)
    have hexp_neg : Real.exp (-t) = b / s := by rw [Real.exp_neg, hexp_t, inv_div]
    have hsb2 : s ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hbs ((sq_eq_sq₀ hs.le hb.le).mp h)
    have hdiff_ne : s / b - b / s ≠ 0 := by
      rw [show s / b - b / s = (s ^ 2 - b ^ 2) / (s * b) by field_simp [hs.ne', hb.ne']]
      exact div_ne_zero hsb2 (mul_ne_zero hs.ne' hb.ne')
    dsimp only [ker]
    rw [show sinhCubicRem t = (s / b - b / s - 2 * t) / t ^ 3 by
        simp [sinhCubicRem, ht, hexp_t, hexp_neg],
      show sinhSlope t = (s / b - b / s) / t by simp [sinhSlope, ht, hexp_t, hexp_neg]]
    field_simp [hs.ne', hb.ne', ht, hsb2, hdiff_ne]; ring

/-- Diagonal limit `q_∞(s, b) → -1 / (3 s^2)` as `b → s > 0`. -/
theorem tendsto_qInf_diag {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ ↦ qInf s b) (𝓝 s) (𝓝 (-(1 / (3 * s ^ 2)))) := by
  have hlim : Tendsto (fun b : ℝ ↦ (-rInf s b - b * pInf s b) / s)
      (𝓝 s) (𝓝 ((-((2 * s)⁻¹) - s * -(1 / (6 * s ^ 2))) / s)) :=
    ((tendsto_rInf_diag hs).neg.sub (tendsto_id.mul (tendsto_pInf_diag hs))).div_const s
  rw [show (-((2 * s)⁻¹) - s * -(1 / (6 * s ^ 2))) / s = -(1 / (3 * s ^ 2)) by
    field_simp [hs.ne']; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with b hb
  exact (euler_rInf_pInf_qInf hs hb).symm

/-! ### 4. Ratio Representations, Strict Negativity, and Diagonal Limits -/

private lemma ratio_rpow_identities {N : ℕ} (hN : 1 ≤ N) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hr : r = a ^ ((1 : ℝ) / N) / b ^ ((1 : ℝ) / N)) :
    0 < r ∧ a = b * r ^ N ∧ a ^ ((2 : ℝ) / N) = b ^ ((2 : ℝ) / N) * r ^ 2 ∧
      r ^ (2 * N) - 1 ≠ 0 ∧ r ^ 2 - 1 ≠ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : 0 < r := hr ▸ div_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hrN : r ^ N = a / b := by
    rw [hr, div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hb.le, one_div_mul_cancel hN0, Real.rpow_one, Real.rpow_one]
  have hr2 : r ^ 2 = a ^ ((2 : ℝ) / N) / b ^ ((2 : ℝ) / N) := by
    rw [hr, div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hb.le]
    congr 2 <;> ring
  have hr_ne1 : r ^ N ≠ 1 := by rw [hrN]; exact fun h ↦ hab ((div_eq_one_iff_eq hb.ne').mp h)
  have hr2N_sub : r ^ (2 * N) - 1 ≠ 0 := by
    rw [show r ^ (2 * N) = (r ^ N) ^ 2 by ring]
    exact sub_ne_zero.mpr fun h ↦
      hr_ne1 ((sq_eq_one_iff.mp h).resolve_right (by linarith [pow_pos hr_pos N]))
  have hr2_sub : r ^ 2 - 1 ≠ 0 := by
    rw [hr2]; intro h0
    have heq := (div_eq_one_iff_eq (Real.rpow_pos_of_pos hb _).ne').mp (sub_eq_zero.mp h0)
    exact hab ((Real.rpow_left_inj ha.le hb.le (div_ne_zero two_ne_zero hN0)).mp heq)
  exact ⟨hr_pos, by rw [hrN, mul_div_cancel₀ _ hb.ne'],
    by rw [hr2, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne'], hr2N_sub, hr2_sub⟩

/-- Singular-value ratio representation of `p_N(a, b)` in terms of `r = a^{1/N} / b^{1/N}`
(`1 ≤ N`, `a, b > 0`, `a ≠ b`). -/
theorem pN_eq_ratio {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    let r := a ^ ((1 : ℝ) / N) / b ^ ((1 : ℝ) / N)
    pN N a b = (1 / b ^ 2) * (2 * r ^ N / (r ^ (2 * N) - 1) ^ 2 -
      (2 / (N : ℝ) ^ 2) * (r ^ ((2 : ℝ) - N) / (r ^ 2 - 1) ^ 2)) := by
  intro r; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr_pos, ha_eq, ha2N, hr2N_sub, hr2_sub⟩ :=
    ratio_rpow_identities (r := r) hN ha hb hab rfl
  have hapow : a ^ ((2 : ℝ) / N - 1) = b ^ ((2 : ℝ) / N) * r ^ 2 / a := by
    rw [Real.rpow_sub_one ha.ne', ha2N, div_eq_mul_inv]
  have hbpow : b ^ ((2 : ℝ) / N - 1) = b ^ ((2 : ℝ) / N) / b := by
    rw [Real.rpow_sub_one hb.ne', div_eq_mul_inv]
  have hrpow : r ^ ((2 : ℝ) - N) = r ^ 2 / r ^ N := by
    rw [Real.rpow_sub hr_pos, Real.rpow_two, Real.rpow_natCast]
  have hb2N_ne : b ^ ((2 : ℝ) / N) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  rw [pN_of_ne N hab, hapow, hbpow, hrpow, ha2N]; clear_value r
  set B := b ^ ((2 : ℝ) / N); clear_value B
  have hr2N : r ^ (2 * N) = (r ^ N) ^ 2 := by rw [mul_comm, pow_mul]
  rw [ha_eq, hr2N]; rw [hr2N] at hr2N_sub
  have hrN_ne : r ^ N ≠ 0 := (pow_pos hr_pos N).ne'
  set R := r ^ N; clear_value R
  field_simp [hb.ne', hN0, hb2N_ne, hrN_ne, hr2N_sub, hr2_sub]

/-- Singular-value ratio representation of `q_N(a, b)` in terms of `r = a^{1/N} / b^{1/N}`
(`1 ≤ N`, `a, b > 0`, `a ≠ b`). -/
theorem qN_eq_ratio {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    let r := a ^ ((1 : ℝ) / N) / b ^ ((1 : ℝ) / N)
    qN N a b = (1 / b ^ 2) * (-(r ^ (2 * N) + 1) / (r ^ (2 * N) - 1) ^ 2 +
      (r ^ ((2 : ℝ) - 2 * N) / (N : ℝ) ^ 2) *
        (((N : ℝ) * (r ^ 2 - 1) + 2) / (r ^ 2 - 1) ^ 2)) := by
  intro r; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr_pos, ha_eq, ha2N, hr2N_sub, hr2_sub⟩ :=
    ratio_rpow_identities (r := r) hN ha hb hab rfl
  have hapow : a ^ ((2 : ℝ) / N - 2) = b ^ ((2 : ℝ) / N) * r ^ 2 / a ^ 2 := by
    rw [Real.rpow_sub ha, Real.rpow_two, ha2N]
  have hrpow : r ^ ((2 : ℝ) - 2 * N) = r ^ 2 / r ^ (2 * N) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_two,
      show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hb2N_ne : b ^ ((2 : ℝ) / N) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  rw [qN_of_ne N hab, hapow, hrpow, ha2N]; clear_value r
  set B := b ^ ((2 : ℝ) / N); clear_value B
  have hr2N : r ^ (2 * N) = (r ^ N) ^ 2 := by rw [mul_comm, pow_mul]
  rw [ha_eq, hr2N]; rw [hr2N] at hr2N_sub
  have hrN_ne : r ^ N ≠ 0 := (pow_pos hr_pos N).ne'
  set R := r ^ N; clear_value R
  field_simp [hb.ne', hN0, hb2N_ne, hrN_ne, hr2N_sub, hr2_sub]

/-- Diagonal limit `p_N(a, s) → pStar N s` as `a → s > 0` (`1 ≤ N`). -/
theorem tendsto_pN_diag {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun a : ℝ ↦ pN N a s) (𝓝 s) (𝓝 (pStar N s)) := by
  simpa [Function.comp_def, pN_self] using ((continuousOn_pN hN).continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      (⟨hs, hs⟩ : (s, s) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0))).tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)

/-- Diagonal limit `q_N(a, s) → qStar N s` as `a → s > 0` (`1 ≤ N`). -/
theorem tendsto_qN_diag {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun a : ℝ ↦ qN N a s) (𝓝 s) (𝓝 (qStar N s)) := by
  simpa [Function.comp_def, qN_self] using ((continuousOn_qN hN).continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      (⟨hs, hs⟩ : (s, s) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0))).tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)

/-- Strict negativity `p_N(a, b) < 0` for all `2 ≤ N` and `a, b > 0` (including `a = b`). -/
theorem pN_neg {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : pN N a b < 0 := by
  have hN1 : 1 ≤ N := by omega
  rw [← pNSmooth_eq_pN hN1 ha hb, pNSmooth_def]
  set u := (a / b) ^ ((2 : ℝ) / N)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos ha hb) ((2 : ℝ) / N)
  have hW_pos : 0 < polyW N u := by
    rw [polyW_def]
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (pow_nonneg hu_pos.le _)) ⟨0, Finset.mem_range.mpr hN1, ?_⟩
    exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hu_pos.le _))
      ⟨1, Finset.mem_range.mpr hN, by simpa using hu_pos⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_pos := polyG_pos hN1 hu_pos
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hW_pos) (by positivity)

/-- Strict negativity `pStar N s < 0` for `2 ≤ N` and `0 < s`. -/
theorem pStar_neg {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) : pStar N s < 0 := by
  simpa only [pN_self] using pN_neg hN hs hs

/-- Antidiagonal grouping of a double power sum `∑_{j, k < N} f(j, k) u^{j + k}` (`1 ≤ N`). -/
theorem double_sum_eq_sum_antidiag {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ → ℝ) (u : ℝ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j k * u ^ (j + k) =
      ∑ M ∈ Finset.range (2 * N - 1),
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + k = M then f j k else 0) * u ^ M := by
  have hterm : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N, f j k * u ^ (j + k) =
      ∑ M ∈ Finset.range (2 * N - 1), (if j + k = M then f j k else 0) * u ^ M := fun j hj k hk ↦ by
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single (j + k)]; · simp
    · intro M _ hM; simp [Ne.symm hM]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hterm j hj k hk,
    Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range N) (t := Finset.range (2 * N - 1))]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

/-- Antidiagonal coefficient simplification for `M < N`. -/
theorem antidiag_coeff_of_lt {N M : ℕ} (hM : M < N) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + k = M then f j k else 0) =
      ∑ j ∈ Finset.range (M + 1), f j (M - j) := by
  have hinner : ∀ j ∈ Finset.range N, (∑ k ∈ Finset.range N, if j + k = M then f j k else 0) =
      if j ≤ M then f j (M - j) else 0 := fun j _ ↦ by
    by_cases hjM : j ≤ M
    · rw [Finset.sum_eq_single (M - j)]
      · simp [hjM, show j + (M - j) = M by omega]
      · intro k _ hk; simp [show j + k ≠ M by omega]
      · intro hk; exact False.elim (hk (Finset.mem_range.mpr (by omega)))
    · simp only [hjM, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show j + k ≠ M by omega]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Reflection identity `(j, k) ↦ (N - 1 - j, N - 1 - k)` for antidiagonal coefficients. -/
theorem antidiag_coeff_reflect {N M : ℕ} (hN : 1 ≤ N) (hM : M < 2 * N - 1) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + k = M then f j k else 0) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if j + k = 2 * N - 2 - M then f (N - 1 - j) (N - 1 - k) else 0 := by
  rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hj_lt : j < N := Finset.mem_range.mp hj
  have hk_lt : k < N := Finset.mem_range.mp hk
  simp [show (N - 1 - j) + (N - 1 - k) = M ↔ j + k = 2 * N - 2 - M by omega]

/-- Strict negativity `q_N(a, b) < 0` for all `2 ≤ N` and `a, b > 0` (including `a = b`). -/
theorem qN_neg {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : qN N a b < 0 := by
  have hN1 : 1 ≤ N := by omega
  rw [← qNSmooth_eq_qN hN1 ha hb, qNSmooth_def]
  set u := (a / b) ^ ((2 : ℝ) / N)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos ha hb) ((2 : ℝ) / N)
  let fq : ℕ → ℕ → ℝ := fun j k ↦ -(N : ℝ) * ((j : ℝ) + (k : ℝ)) / 2 + ((k : ℝ) - (j : ℝ)) ^ 2
  have hnum_eq : -(N : ℝ) * polyH N u * polyG N u + polyW N u =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, fq j k * u ^ (j + k) := by
    have hHG : (N : ℝ) * polyH N u * polyG N u =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((N : ℝ) * (k : ℝ)) * u ^ (j + k) := by
      rw [polyH_def, polyG_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
    have hHG_symm :
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((N : ℝ) * (k : ℝ)) * u ^ (j + k) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ((N : ℝ) * (j : ℝ)) * u ^ (j + k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
    have h2HG : 2 * ((N : ℝ) * polyH N u * polyG N u) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((N : ℝ) * ((j : ℝ) + (k : ℝ))) * u ^ (j + k) := by
      rw [hHG, two_mul]; nth_rw 1 [hHG_symm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hhalf : -(N : ℝ) * polyH N u * polyG N u =
        -(1 / 2 : ℝ) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((N : ℝ) * ((j : ℝ) + (k : ℝ))) * u ^ (j + k) := by linarith
    rw [hhalf, polyW_def]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [fq]; ring
  rw [hnum_eq, double_sum_eq_sum_antidiag hN1 fq u]
  let dCoeff : ℕ → ℝ := fun M ↦
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + k = M then fq j k else 0
  have hd_lt : ∀ M : ℕ, M < N →
      dCoeff M = -(M : ℝ) * ((M : ℝ) + 1) * (3 * (N : ℝ) - 2 * (M : ℝ) - 4) / 6 := fun M hM ↦ by
    dsimp only [dCoeff]; rw [antidiag_coeff_of_lt hM fq]
    have hrew : ∀ j ∈ Finset.range (M + 1),
        fq j (M - j) = (-(N : ℝ) * (M : ℝ) / 2 + (M : ℝ) ^ 2) -
          4 * (M : ℝ) * (j : ℝ) + 4 * (j : ℝ) ^ 2 := fun j hj ↦ by
      dsimp only [fq]; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (M + 1), (j : ℝ) = ((M : ℝ) + 1) * (M : ℝ) / 2 := by
      have h := sum_range_cast_mul_two (M + 1); push_cast at h; linarith
    have h2 : ∑ j ∈ Finset.range (M + 1), (j : ℝ) ^ 2 =
        ((M : ℝ) + 1) * (M : ℝ) * (2 * (M : ℝ) + 1) / 6 := by
      have h := sum_range_cast_sq_mul_six (M + 1); push_cast at h; linarith
    rw [h1, h2]; push_cast; ring
  have hd_nonpos_lt : ∀ M : ℕ, M < N → dCoeff M ≤ 0 := fun M hM ↦ by
    rw [hd_lt M hM]
    have hc : ((M + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    push_cast at hc
    have h3 : 0 ≤ 3 * (N : ℝ) - 2 * (M : ℝ) - 4 := by linarith
    have hprod : 0 ≤ (M : ℝ) * ((M : ℝ) + 1) * (3 * (N : ℝ) - 2 * (M : ℝ) - 4) := by positivity
    linarith
  have hd_nonpos : ∀ M ∈ Finset.range (2 * N - 1), dCoeff M ≤ 0 := fun M hM ↦ by
    have hM_lt : M < 2 * N - 1 := Finset.mem_range.mp hM
    by_cases hMN : M < N
    · exact hd_nonpos_lt M hMN
    · set M' := 2 * N - 2 - M
      have hM'_lt : M' < N := by omega
      have hrefl := antidiag_coeff_reflect hN1 hM_lt fq
      change dCoeff M = _ at hrefl; rw [hrefl, antidiag_coeff_of_lt hM'_lt]
      have hshift : ∀ j ∈ Finset.range (M' + 1),
          fq (N - 1 - j) (N - 1 - (M' - j)) =
            fq j (M' - j) - (N : ℝ) * ((N : ℝ) - 1 - (M' : ℝ)) := fun j hj ↦ by
        have hj_le : j ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [fq]
        rw [Nat.cast_sub (by omega : j ≤ N - 1), Nat.cast_sub (by omega : M' - j ≤ N - 1),
          Nat.cast_sub hN1, Nat.cast_sub hj_le]; push_cast; ring
      rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← antidiag_coeff_of_lt hM'_lt fq]
      have hdM' : dCoeff M' ≤ 0 := hd_nonpos_lt M' hM'_lt
      have hc : ((M' + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM'_lt
      push_cast at hc
      have hpos_shift : 0 ≤ ((M' + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N : ℝ) - 1 - (M' : ℝ))) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      change dCoeff M' - _ ≤ 0; linarith
  have hd_top_neg : dCoeff (2 * N - 2) < 0 := by
    have hrefl := antidiag_coeff_reflect hN1 (by omega : 2 * N - 2 < 2 * N - 1) fq
    change dCoeff (2 * N - 2) = _ at hrefl
    rw [hrefl, show 2 * N - 2 - (2 * N - 2) = 0 by omega, antidiag_coeff_of_lt (by omega : 0 < N),
      Finset.sum_range_one]
    dsimp only [fq]; simp only [Nat.sub_zero]; rw [Nat.cast_sub hN1]; push_cast
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    nlinarith
  have hsum_neg : ∑ M ∈ Finset.range (2 * N - 1), dCoeff M * u ^ M < 0 := by
    have hneg_sum : 0 < ∑ M ∈ Finset.range (2 * N - 1), -(dCoeff M * u ^ M) :=
      Finset.sum_pos'
        (fun M hM ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hd_nonpos M hM)
          (pow_nonneg hu_pos.le _)))
        ⟨2 * N - 2, Finset.mem_range.mpr (by omega),
          neg_pos.mpr (mul_neg_of_neg_of_pos hd_top_neg (pow_pos hu_pos _))⟩
    rw [Finset.sum_neg_distrib] at hneg_sum; linarith
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_pos := polyG_pos hN1 hu_pos
  exact div_neg_of_neg_of_pos hsum_neg (by positivity)

/-- Strict negativity `qStar N s < 0` for `2 ≤ N` and `0 < s`. -/
theorem qStar_neg {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) : qStar N s < 0 := by
  simpa only [qN_self] using qN_neg hN hs hs

end Papers.arxiv_2512_06137
