module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu Phu Le, Phuc Hao Do, Vo Hoang Long
   Nguyen, Nang Hung Van Nguyen, "A Non-Monotonic Relationship: An Empirical Analysis of Hybrid
   Quantum Classifiers for Unseen Ransomware Detection", arXiv:2509.07924,
   https://arxiv.org/abs/2509.07924. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.InnerProductSpace.KyFan

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical-Quantum Interface: PCA Optimality & Information Bottleneck (`arXiv:2509.07924`, §3.4.1)

Formalizes the Principal Component Analysis (PCA) dimensionality-reduction optimization problem
from Section 3.4.1, Equations (2)–(3) (`main.tex:163–172`) of Le et al. (`arXiv:2509.07924`):
$$W_n = \arg\max_{W^T W = I_n} \mathrm{Tr}(W^T X^T X W), \qquad X_{\mathrm{pca}} = X W_n.$$

Using `Mathlib.Analysis.Matrix.Spectrum` and Ky Fan's trace inequality from
`TauCeti.Analysis.InnerProductSpace.KyFan`
(`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`), we establish:
* exact Frobenius-norm identity `Tr(Wᵀ Xᵀ X W) = ‖X W‖_F²` and reconstruction error decomposition
  `‖X - X W Wᵀ‖_F² + Tr(Wᵀ Xᵀ X W) = ‖X‖_F²`;
* orthogonal invariance under `W ↦ W Q` for `Qᵀ Q = I_n`;
* the Ky Fan upper bound `Tr(Wᵀ Xᵀ X W) ≤ ∑_{k < n} λ_k(Xᵀ X)` for all orthonormal `W`, and
  existence of a global maximizer `W_n` attaining equality when `n ≤ D`;
* monotonicity, diminishing marginal variance gain (concavity), and strict information loss
  (`EVR(n) < 1`) whenever `n` is smaller than the rank of the scatter matrix `Xᵀ X`.
-/

public section

namespace Papers.arxiv_2509_07924

open Matrix Finset

/-- Squared Frobenius norm `∑_{i,j} A_{i,j}²` of a real matrix `A`. -/
def frobeniusNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2

/-- Scatter (Gram) matrix `Xᵀ X` of a centered data matrix `X ∈ ℝ^{N × D}`
(`main.tex:164–167`). -/
def pcaScatter {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Xᵀ * X

/-- Low-dimensional PCA projection `X_pca = X W` from Equation (3) (`main.tex:169–171`). -/
def pcaProject {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  X * W

/-- PCA retained variance objective `Tr(Wᵀ Xᵀ X W)` from Equation (2) (`main.tex:165–167`). -/
def pcaVariance {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) : ℝ :=
  (Wᵀ * pcaScatter X * W).trace

/-- The scatter matrix `Xᵀ X` is real symmetric (Hermitian). -/
theorem pcaScatter_isHermitian {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    (pcaScatter X).IsHermitian := by
  simpa [pcaScatter, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self X

/-- The scatter matrix `Xᵀ X` is positive semidefinite. -/
theorem pcaScatter_posSemidef {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    (pcaScatter X).PosSemidef := by
  simpa [pcaScatter, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self X

/-- For any real matrix `A`, `Tr(Aᵀ A) = ‖A‖_F²`. -/
theorem trace_transpose_mul_self_eq_frobeniusNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (Aᵀ * A).trace = frobeniusNormSq A := by
  rw [Matrix.trace, frobeniusNormSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Total scatter trace equals the squared Frobenius norm of the data matrix:
`Tr(Xᵀ X) = ‖X‖_F²`. -/
theorem trace_pcaScatter_eq_frobeniusNormSq {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    (pcaScatter X).trace = frobeniusNormSq X :=
  trace_transpose_mul_self_eq_frobeniusNormSq X

/-- The PCA objective equals the squared Frobenius norm of the projected matrix `X W`:
`Tr(Wᵀ Xᵀ X W) = ‖X W‖_F²`. -/
theorem pcaVariance_eq_frobeniusNormSq {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) :
    pcaVariance X W = frobeniusNormSq (pcaProject X W) := by
  rw [pcaVariance, pcaScatter, pcaProject, ← trace_transpose_mul_self_eq_frobeniusNormSq]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The PCA objective `Tr(Wᵀ Xᵀ X W)` is always nonnegative. -/
theorem pcaVariance_nonneg {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) :
    0 ≤ pcaVariance X W := by
  rw [pcaVariance_eq_frobeniusNormSq, frobeniusNormSq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Scaling a matrix scales its squared Frobenius norm quadratically: `‖c • A‖_F² = c² ‖A‖_F²`. -/
theorem frobeniusNormSq_smul {m k : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq (c • A) = c ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The squared Frobenius norm of the `D × D` identity matrix equals `D`. -/
theorem frobeniusNormSq_one (D : ℕ) :
    frobeniusNormSq (1 : Matrix (Fin D) (Fin D) ℝ) = (D : ℝ) := by
  rw [← trace_transpose_mul_self_eq_frobeniusNormSq, Matrix.transpose_one, Matrix.one_mul,
    Matrix.trace_one, Fintype.card_fin]

/-- Scaling the projection matrix scales the PCA objective quadratically:
`pcaVariance X (c • W) = c² * pcaVariance X W`. -/
theorem pcaVariance_smul_right {N D n : ℕ} (c : ℝ) (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) :
    pcaVariance X (c • W) = c ^ 2 * pcaVariance X W := by
  rw [pcaVariance_eq_frobeniusNormSq, pcaVariance_eq_frobeniusNormSq, pcaProject, pcaProject,
    Matrix.mul_smul, frobeniusNormSq_smul]

/-- Taking the identity projection `W = I_D` recovers the full scatter trace `Tr(Xᵀ X)`. -/
theorem pcaVariance_one_right {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    pcaVariance X (1 : Matrix (Fin D) (Fin D) ℝ) = (pcaScatter X).trace := by
  simp [pcaVariance]

/-- Right orthogonal invariance: replacing `W` by `W Q` with `Qᵀ Q = I_n` preserves the PCA
objective `Tr(Wᵀ Xᵀ X W)`. -/
theorem pcaVariance_orthogonal_invariant {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    pcaVariance X (W * Q) = pcaVariance X W := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  simp only [pcaVariance, Matrix.transpose_mul]
  calc
    (Qᵀ * Wᵀ * pcaScatter X * (W * Q)).trace
        = ((Qᵀ * (Wᵀ * pcaScatter X * W)) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * (Qᵀ * (Wᵀ * pcaScatter X * W))).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * Qᵀ) * (Wᵀ * pcaScatter X * W)).trace := by simp only [Matrix.mul_assoc]
    _ = (Wᵀ * pcaScatter X * W).trace := by rw [hQ', Matrix.one_mul]

/-- Pythagorean reconstruction-error decomposition for any orthonormal projection `W`
(`Wᵀ W = I_n`): `‖X - X W Wᵀ‖_F² + Tr(Wᵀ Xᵀ X W) = ‖X‖_F²`. -/
theorem pcaReconstructionError_add_variance {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) (hW : Wᵀ * W = 1) :
    frobeniusNormSq (X - pcaProject X W * Wᵀ) + pcaVariance X W = frobeniusNormSq X := by
  set P : Matrix (Fin D) (Fin D) ℝ := W * Wᵀ
  have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPP : P * P = P := by
    calc
      W * Wᵀ * (W * Wᵀ) = W * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hW, Matrix.mul_one]
  have htr1 : (P * pcaScatter X).trace = pcaVariance X W := by
    calc
      (W * Wᵀ * pcaScatter X).trace = (W * (Wᵀ * pcaScatter X)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((Wᵀ * pcaScatter X) * W).trace := Matrix.trace_mul_comm W _
      _ = pcaVariance X W := rfl
  have htr2 : (pcaScatter X * P).trace = pcaVariance X W := by
    rw [Matrix.trace_mul_comm, htr1]
  have htr3 : (P * pcaScatter X * P).trace = pcaVariance X W := by
    calc
      (P * pcaScatter X * P).trace = (P * (P * pcaScatter X)).trace := Matrix.trace_mul_comm _ P
      _ = ((P * P) * pcaScatter X).trace := by simp only [Matrix.mul_assoc]
      _ = (P * pcaScatter X).trace := by rw [hPP]
      _ = pcaVariance X W := htr1
  have hexp : (X - X * P)ᵀ * (X - X * P) =
      pcaScatter X - pcaScatter X * P - P * pcaScatter X + P * pcaScatter X * P := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, hPT, pcaScatter,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hrec : frobeniusNormSq (X - pcaProject X W * Wᵀ) =
      frobeniusNormSq X - pcaVariance X W := by
    rw [pcaProject, Matrix.mul_assoc, ← trace_transpose_mul_self_eq_frobeniusNormSq]
    change ((X - X * P)ᵀ * (X - X * P)).trace = frobeniusNormSq X - pcaVariance X W
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      trace_pcaScatter_eq_frobeniusNormSq, htr1, htr2, htr3]
    ring
  linarith

/-- The `k`-th largest eigenvalue (0-indexed, in nonincreasing order) of `Xᵀ X`, obtained from
the spectral decomposition of `Matrix.toEuclideanLin (Xᵀ X)`. -/
noncomputable def pcaEigenvalue {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (k : Fin D) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (pcaScatter_isHermitian X)).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) k

/-- The eigenvalues of `Xᵀ X` are ordered nonincreasingly. -/
theorem pcaEigenvalue_antitone {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    Antitone (pcaEigenvalue X) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Every eigenvalue of the positive semidefinite scatter matrix `Xᵀ X` is nonnegative. -/
theorem pcaEigenvalue_nonneg {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (k : Fin D) :
    0 ≤ pcaEigenvalue X k := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pcaScatter_isHermitian X)
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  let v := hT.eigenvectorBasis hdim k
  have hv_norm : ‖v‖ = 1 := (hT.eigenvectorBasis hdim).orthonormal.1 k
  have heig : Matrix.toEuclideanLin (pcaScatter X) v = pcaEigenvalue X k • v :=
    hT.apply_eigenvectorBasis hdim k
  have hinner : inner ℝ v (Matrix.toEuclideanLin (pcaScatter X) v) = pcaEigenvalue X k := by
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
    ring
  have hpsd : 0 ≤ inner ℝ v (Matrix.toEuclideanLin (pcaScatter X) v) := by
    have h1 := (pcaScatter_posSemidef X).re_dotProduct_nonneg v.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      dotProduct_comm] using h1
  linarith

/-- Optimal PCA retained variance for `n` components: the sum of the top `n` eigenvalues of
`Xᵀ X` (`main.tex:165–167`). -/
noncomputable def pcaOptimalVariance {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n), pcaEigenvalue X j

/-- Helper: columns of `W` form an orthonormal family in `EuclideanSpace ℝ (Fin D)` when
`Wᵀ W = I_n`. -/
private lemma orthonormal_cols_of_transpose_mul_self_eq_one {D n : ℕ}
    (W : Matrix (Fin D) (Fin n) ℝ) (hW : Wᵀ * W = 1) :
    Orthonormal ℝ (fun j : Fin n ↦ WithLp.toLp 2 (fun i : Fin D ↦ W i j)) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hjk := congr_fun (congr_fun hW j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simpa [mul_comm] using hjk

/-- Helper: express `Tr(Wᵀ S W)` as the sum of quadratic forms `∑ j, ⟪T (w j), w j⟫`. -/
private lemma pcaVariance_eq_sum_inner {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) :
    pcaVariance X W =
      ∑ j : Fin n,
        inner ℝ (Matrix.toEuclideanLin (pcaScatter X) (WithLp.toLp 2 (fun i ↦ W i j)))
          (WithLp.toLp 2 (fun i ↦ W i j)) := by
  rw [pcaVariance, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.toLpLin_apply,
    dotProduct, star_trivial, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Ky Fan Upper Bound for PCA (Equation (2), `main.tex:165–167`)**: for every orthonormal
projection matrix `W ∈ ℝ^{D × n}` (`Wᵀ W = I_n`), the retained variance `Tr(Wᵀ Xᵀ X W)` is at
most the sum of the top `n` eigenvalues of `Xᵀ X`. -/
theorem pcaVariance_le_optimal {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin n) ℝ) (hW : Wᵀ * W = 1) :
    pcaVariance X W ≤ pcaOptimalVariance X n := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pcaScatter_isHermitian X)
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  have horth := orthonormal_cols_of_transpose_mul_self_eq_one W hW
  have hky := LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues hT hdim horth
  rw [pcaVariance_eq_sum_inner]
  simpa [pcaOptimalVariance, pcaEigenvalue] using hky

/-- **Existence of a Global PCA Maximizer (Equation (2), `main.tex:165–167`)**: whenever
`n ≤ D`, there exists an orthonormal matrix `W ∈ ℝ^{D × n}` (`Wᵀ W = I_n`) achieving the
global maximum variance `pcaOptimalVariance X n` and simultaneously minimizing the squared
Frobenius reconstruction error `‖X - X W Wᵀ‖_F²`. -/
theorem exists_pcaMaximizer {N D n : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (hn : n ≤ D) :
    ∃ W : Matrix (Fin D) (Fin n) ℝ,
      Wᵀ * W = 1 ∧
      pcaVariance X W = pcaOptimalVariance X n ∧
      (∀ V : Matrix (Fin D) (Fin n) ℝ, Vᵀ * V = 1 → pcaVariance X V ≤ pcaVariance X W) ∧
      (∀ V : Matrix (Fin D) (Fin n) ℝ, Vᵀ * V = 1 →
        frobeniusNormSq (X - pcaProject X W * Wᵀ) ≤
          frobeniusNormSq (X - pcaProject X V * Vᵀ)) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pcaScatter_isHermitian X)
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  let e := hT.eigenvectorBasis hdim
  let W : Matrix (Fin D) (Fin n) ℝ := Matrix.of fun i j ↦ (e (Fin.castLE hn j)).ofLp i
  have hW : Wᵀ * W = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, W, Matrix.one_apply]
    have hinner := (orthonormal_iff_ite.mp e.orthonormal) (Fin.castLE hn j) (Fin.castLE hn k)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    have heq : (Fin.castLE hn j = Fin.castLE hn k) ↔ j = k := by
      simp [Fin.ext_iff]
    simp only [heq] at hinner
    simpa [mul_comm] using hinner
  have hvar : pcaVariance X W = pcaOptimalVariance X n := by
    rw [pcaVariance_eq_sum_inner]
    have hterm : ∀ j : Fin n,
        inner ℝ (Matrix.toEuclideanLin (pcaScatter X) (WithLp.toLp 2 (fun i ↦ W i j)))
          (WithLp.toLp 2 (fun i ↦ W i j)) = pcaEigenvalue X (Fin.castLE hn j) := by
      intro j
      have hcol : WithLp.toLp 2 (fun i ↦ W i j) = e (Fin.castLE hn j) := by
        ext i; rfl
      rw [hcol, hT.apply_eigenvectorBasis hdim (Fin.castLE hn j), inner_smul_left,
        real_inner_self_eq_norm_sq, e.orthonormal.1 (Fin.castLE hn j)]
      simp [pcaEigenvalue]
    simp_rw [hterm]
    rw [pcaOptimalVariance]
    symm
    refine Finset.sum_bij (fun (j : Fin D) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congr_arg (fun x : Fin n ↦ x.1) h))
      (fun b _ ↦ ⟨Fin.castLE hn b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩,
        by ext; rfl⟩)
      (fun a _ ↦ rfl)
  refine ⟨W, hW, hvar, ?_, ?_⟩
  · intro V hV
    rw [hvar]
    exact pcaVariance_le_optimal X V hV
  · intro V hV
    have h1 := pcaReconstructionError_add_variance X W hW
    have h2 := pcaReconstructionError_add_variance X V hV
    have h3 : pcaVariance X V ≤ pcaVariance X W := by
      rw [hvar]
      exact pcaVariance_le_optimal X V hV
    linarith

/-- Optimal PCA variance is monotone nondecreasing in the number of retained components `n`. -/
theorem pcaOptimalVariance_mono {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    Monotone (pcaOptimalVariance X) := by
  intro n₁ n₂ hle
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ pcaEigenvalue_nonneg X j)
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩

/-- Retaining all `D` principal components recovers the full scatter trace `Tr(Xᵀ X)`. -/
theorem pcaOptimalVariance_full {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    pcaOptimalVariance X D = (pcaScatter X).trace := by
  obtain ⟨W, hW, hvar, _, _⟩ := exists_pcaMaximizer X le_rfl
  have hW' : W * Wᵀ = 1 := mul_eq_one_comm.mp hW
  rw [← hvar, pcaVariance]
  calc
    (Wᵀ * pcaScatter X * W).trace = (W * (Wᵀ * pcaScatter X)).trace :=
      Matrix.trace_mul_comm _ W
    _ = ((W * Wᵀ) * pcaScatter X).trace := by simp only [Matrix.mul_assoc]
    _ = (pcaScatter X).trace := by rw [hW', Matrix.one_mul]

/-- For every `n`, the optimal `n`-component PCA variance is bounded by `Tr(Xᵀ X)`. -/
theorem pcaOptimalVariance_le_total {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (n : ℕ) :
    pcaOptimalVariance X n ≤ (pcaScatter X).trace := by
  rw [← pcaOptimalVariance_full X]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ pcaEigenvalue_nonneg X j)
  intro j _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩

/-- Step formula: adding the `(n + 1)`-st principal component (`n < D`) increases optimal
retained variance by exactly `λ_n(Xᵀ X)`. -/
theorem pcaOptimalVariance_succ {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (n : ℕ) (hn : n < D) :
    pcaOptimalVariance X (n + 1) = pcaOptimalVariance X n + pcaEigenvalue X ⟨n, hn⟩ := by
  unfold pcaOptimalVariance
  have hsplit : Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨n, hn⟩ : Fin D) ∉ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

/-- Diminishing marginal returns (discrete concavity): each additional principal component
contributes no more variance than the preceding component (`main.tex:172–187`). -/
theorem pcaOptimalVariance_diminishing_returns {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (n₁ n₂ : ℕ) (hle : n₁ ≤ n₂) (hn₂ : n₂ < D) :
    pcaOptimalVariance X (n₂ + 1) - pcaOptimalVariance X n₂ ≤
      pcaOptimalVariance X (n₁ + 1) - pcaOptimalVariance X n₁ := by
  have hn₁ : n₁ < D := lt_of_le_of_lt hle hn₂
  rw [pcaOptimalVariance_succ X n₂ hn₂, pcaOptimalVariance_succ X n₁ hn₁]
  have hmono := pcaEigenvalue_antitone X (show (⟨n₁, hn₁⟩ : Fin D) ≤ ⟨n₂, hn₂⟩ from hle)
  linarith

/-- Cumulative explained variance ratio `EVR(n) = pcaOptimalVariance X n / Tr(Xᵀ X)`
(`main.tex:172–187`). -/
noncomputable def pcaExplainedVarianceRatio {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (n : ℕ) : ℝ :=
  pcaOptimalVariance X n / (pcaScatter X).trace

/-- When the dataset is nonzero (`X ≠ 0`), total variance `Tr(Xᵀ X)` is strictly positive. -/
theorem trace_pcaScatter_pos_of_ne_zero {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (hX : X ≠ 0) :
    0 < (pcaScatter X).trace := by
  rw [trace_pcaScatter_eq_frobeniusNormSq, frobeniusNormSq]
  have hex : ∃ i : Fin N, ∃ j : Fin D, X i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hX
    ext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hpos : 0 < (X i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
  have hle1 : (X i₀ j₀) ^ 2 ≤ ∑ j : Fin D, (X i₀ j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (X i₀ j)) (Finset.mem_univ j₀)
  have hle2 : ∑ j : Fin D, (X i₀ j) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin D, (X i j) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (X i j))
      (Finset.mem_univ i₀)
  linarith

/-- Whenever `X ≠ 0`, `pcaExplainedVarianceRatio X n` lies in `[0, 1]` and is monotone in `n`,
reaching `1` at `n = D`. -/
theorem pcaExplainedVarianceRatio_mem_Icc {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (hX : X ≠ 0) (n : ℕ) :
    pcaExplainedVarianceRatio X n ∈ Set.Icc 0 1 := by
  have htot := trace_pcaScatter_pos_of_ne_zero X hX
  rw [pcaExplainedVarianceRatio, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ pcaEigenvalue_nonneg X j) htot.le,
    (div_le_one htot).mpr (pcaOptimalVariance_le_total X n)⟩

/-- **Information Bottleneck Ceiling (`main.tex:172, 269, 308`)**: whenever an omitted
principal component `k ≥ n` has strictly positive eigenvalue `λ_k(Xᵀ X) > 0`, the explained
variance ratio retained by `n` PCA components is strictly less than `1`. -/
theorem pcaExplainedVarianceRatio_lt_one_of_tail_pos {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (n : ℕ) (k : Fin D) (hk : n ≤ k.1)
    (hpos : 0 < pcaEigenvalue X k) :
    pcaExplainedVarianceRatio X n < 1 := by
  have hsum_le : pcaOptimalVariance X n + pcaEigenvalue X k ≤ (pcaScatter X).trace := by
    rw [← pcaOptimalVariance_full X, pcaOptimalVariance, pcaOptimalVariance]
    have hsub : insert k (Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n)) ⊆
        Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < D) := by
      intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    have hnotmem : k ∉ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) < n) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact hk
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ pcaEigenvalue_nonneg X j)
    rw [Finset.sum_insert hnotmem] at hle
    linarith
  have htot : 0 < (pcaScatter X).trace := by
    have hopt_nn : 0 ≤ pcaOptimalVariance X n :=
      Finset.sum_nonneg fun j _ ↦ pcaEigenvalue_nonneg X j
    linarith
  rw [pcaExplainedVarianceRatio, div_lt_one htot]
  linarith

/-- Non-degenerate intended-domain witness in `ℝ^{3 × 3}` (`X = diag(3, 2, 1)`) showing
`Wᵀ W = I₂` attains `pcaVariance X W = 13 < 14 = Tr(Xᵀ X)`, confirming strict information loss
under `n = 2 < 3 = D`. -/
theorem pca_nonvacuous_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    Wᵀ * W = 1 ∧ pcaVariance X W = 13 ∧ (pcaScatter X).trace = 14 ∧
      frobeniusNormSq (X - pcaProject X W * Wᵀ) = 1 := by
  intro X W
  have hW : Wᵀ * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_three]
  have hvar : pcaVariance X W = 13 := by
    rw [pcaVariance_eq_frobeniusNormSq, frobeniusNormSq, pcaProject]
    simp [X, W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have htot : (pcaScatter X).trace = 14 := by
    rw [trace_pcaScatter_eq_frobeniusNormSq, frobeniusNormSq]
    simp [X, Fin.sum_univ_three]
    norm_num
  have hrec := pcaReconstructionError_add_variance X W hW
  rw [← trace_pcaScatter_eq_frobeniusNormSq X] at hrec
  exact ⟨hW, hvar, htot, by linarith⟩

end Papers.arxiv_2509_07924

end
