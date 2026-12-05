module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Tiep, Duong Thi Viet An, Nguyen
   Thi Ngoc Oanh, Nguyen Thanh Son, "A generalized canonical metric for optimization on the
   indefinite Stiefel manifold", arXiv:2509.16113, https://arxiv.org/abs/2509.16113, DOI:
   https://doi.org/10.1007/s10957-026-02947-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Topology.Algebra.Module.BilinearForm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Preliminaries on the Indefinite Stiefel Manifold

Geometric preliminaries for optimization on $\mathrm{iSt}_{A, J}(k, n) =
\{ X \in \mathbb{R}^{n \times k} \mid X^\top A X = J \}$ where $A \in \mathbb{R}^{n \times n}$
is symmetric nonsingular and $J \in \mathbb{R}^{k \times k}$ satisfies $J^\top = J$ and $J^2 = I_k$:
Sylvester inertia nonemptiness, closedness and smooth embedded submanifold structure of dimension
$nk - k(k+1)/2$, boundedness vs. unboundedness, orthogonal complements $X_\perp$, block-frame
identities, tangent spaces, tractable Riemannian metrics $\mathrm{tr}(Z_1^\top \mathbf{M}_X Z_2)$,
Lyapunov projections $\mathscr{P}_X$, and the explicit Lyapunov formula for
`TauCeti.Manifold.mgradient`.

## Main declarations

* `indefiniteStiefelSet_nonempty_iff_inertia`,
  `isClosed_and_isEmbeddedSubmanifold_indefiniteStiefelSet`,
  `isBounded_indefiniteStiefelSet_of_posDef`, `not_isBounded_indefiniteStiefelSet`.
* `IsSkewSymm`, `exists_orthComplement`, `complementFrame`, `complementFrameInv`,
  `complementMatrix`, `complementMatrixInv`, `complementMatrix_isUnit`, `complementMatrix_inv`,
  `one_eq_complement_proj_add`, `decompose_eq`, `decompose_unique`,
  `orthComplement_component_indep`.
* `mem_tangentSpaceSubmodule_iff_exists_curve`, `mem_tangentSpaceSubmodule_iff_isSkewSymm_mul`,
  `mem_tangentSpaceSubmodule_iff_exists_skew_decompose`.
* `tractableInner`, `tractableNormalSubmodule`, `mem_tractableNormalSubmodule_iff_exists_symm`,
  `tractableCoeff`, `tractableMultiplier`, `tractableTangentProj`, `tractableNormalProj`,
  `isCompl_tangentSpaceSubmodule_tractableNormalSubmodule`, `tractableRiemannianMetric`,
  `tractableGrad`, `mvfderiv_coe_mgradient_tractableRiemannianMetric`.

## Source correspondence

* Section 2, Equations `\eqref{eq:lem_nonempty}` through
  `\eqref{eq:Lyapunov_gradMx}`, of `JOTA_2026_iSt_Canon_Metric.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Function Manifold Module Set Submodule
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

noncomputable section

namespace Papers.arxiv_2509_16113

/-! ### 1. Nonemptiness, Submanifold Structure, Boundedness, and Unboundedness -/

section SubmanifoldAndBoundedness

/-- Sylvester inertia characterization for nonemptiness of $\mathrm{iSt}_{A, J}(k, n)$. -/
theorem indefiniteStiefelSet_nonempty_iff_inertia {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    (IndefiniteStiefel.indefiniteStiefelSet A J).Nonempty ↔
      (Matrix.isHermitian_iff_isSymm.mpr hJ).posInertia ≤
        (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia ∧
      (Matrix.isHermitian_iff_isSymm.mpr hJ).negInertia ≤
        (Matrix.isHermitian_iff_isSymm.mpr hA).negInertia :=
  IndefiniteStiefel.nonempty_indefiniteStiefelSet_iff hA hAdet hJ hJ2

/-- $\mathrm{iSt}_{A, J}(k, n)$ is closed and a $C^\infty$ embedded submanifold of dimension
$nk - k(k+1)/2$. -/
theorem isClosed_and_isEmbeddedSubmanifold_indefiniteStiefelSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) :
    IsClosed (IndefiniteStiefel.indefiniteStiefelSet A J) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
        (n * k - k * (k + 1) / 2) (IndefiniteStiefel.indefiniteStiefelSet A J) :=
  ⟨IndefiniteStiefel.isClosed_indefiniteStiefelSet A J,
    IndefiniteStiefel.isEmbeddedSubmanifold_indefiniteStiefelSet hA hJ hJ2⟩

private lemma eigUnitary_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma eigUnitary_transpose_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma eigUnitary_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hA.eigenvalues := by
  simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjStarAlgAut_star_eigenvectorUnitary

/-- When $A$ is symmetric positive definite, $\mathrm{iSt}_{A, J}(k, n)$ is bounded in
$\mathbb{R}^{n \times k}$. -/
theorem isBounded_indefiniteStiefelSet_of_posDef {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (J : Matrix (Fin k) (Fin k) ℝ) :
    Bornology.IsBounded (IndefiniteStiefel.indefiniteStiefelSet A J) := by
  classical
  let hAh := hA.isHermitian
  by_cases hn : n = 0
  · subst hn; exact isBounded_iff_forall_norm_le.mpr
      ⟨0, fun X _ ↦ by rw [Subsingleton.elim X 0, norm_zero]⟩
  let lamMin : ℝ := Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ hAh.eigenvalues
  have hlam_pos : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by simpa [U,
    Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hAh.spectral_theorem
  refine (Metric.isBounded_closedBall (x := (0 : Matrix (Fin n) (Fin k) ℝ))
    (r := Real.sqrt (max 0 (J.trace / lamMin)))).subset fun X hX ↦ ?_
  rw [IndefiniteStiefel.mem_indefiniteStiefelSet_iff, IndefiniteStiefel.isIndefiniteStiefel_iff]
    at hX
  rw [Metric.mem_closedBall, dist_zero_right]
  let Y : Matrix (Fin n) (Fin k) ℝ := Uᵀ * X
  have hY_norm : ‖Y‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Y, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ X, eigUnitary_mul_transpose hAh, Matrix.one_mul]
  have htr : (Yᵀ * Matrix.diagonal hAh.eigenvalues * Y).trace = J.trace := by
    refine congrArg Matrix.trace ?_
    calc Yᵀ * Matrix.diagonal hAh.eigenvalues * Y
        = Xᵀ * (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) * X := by
            simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = J := by rw [← hspec, hX]
  have hnorm_sum : ‖Y‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin k, (Y i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hdiag_sum : (Yᵀ * Matrix.diagonal hAh.eigenvalues * Y).trace =
      ∑ i : Fin n, ∑ j : Fin k, hAh.eigenvalues i * (Y i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hlam_bound : lamMin * ‖Y‖ ^ 2 ≤ J.trace := by
    rw [← htr, hnorm_sum, hdiag_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_; rw [← hY_norm]
  exact le_trans ((le_div_iff₀ hlam_pos).mpr (by linarith)) (le_max_right 0 _)

private lemma sq_eigenvalue_eq_one {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (j : Fin k) :
    (Matrix.isHermitian_iff_isSymm.mpr hJ).eigenvalues j ^ 2 = 1 := by
  classical
  let hJh := Matrix.isHermitian_iff_isSymm.mpr hJ
  let U : Matrix (Fin k) (Fin k) ℝ := (hJh.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hsq : Matrix.diagonal (fun i ↦ hJh.eigenvalues i ^ 2) = 1 := calc
    Matrix.diagonal (fun i ↦ hJh.eigenvalues i ^ 2) = (Uᵀ * J * U) * (Uᵀ * J * U) := by
      rw [eigUnitary_diag hJh, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    _ = Uᵀ * (J * (U * Uᵀ) * J) * U := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [eigUnitary_mul_transpose hJh, Matrix.mul_one, hJ2, Matrix.mul_one,
        eigUnitary_transpose_mul hJh]
  simpa using congr_fun (congr_fun hsq j) j

private lemma col_dotProduct_mulVec_diag {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hdiag : Uᵀ * A * U = Matrix.diagonal d) (i : Fin n) :
    U.col i ⬝ᵥ (A *ᵥ U.col i) = d i := by
  have hij := congr_fun (congr_fun hdiag i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte] at hij
  rw [← hij]; simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma scale_unit_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v₀ : Fin n → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hq : 0 < s * (v₀ ⬝ᵥ (A *ᵥ v₀))) :
    ∃ r : ℝ, (r • v₀) ⬝ᵥ (A *ᵥ (r • v₀)) = s := by
  let q := s * (v₀ ⬝ᵥ (A *ᵥ v₀)); refine ⟨(Real.sqrt q)⁻¹, ?_⟩
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rcases hs with rfl | rfl
  · rw [show (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * (v₀ ⬝ᵥ (A *ᵥ v₀))) =
        ((Real.sqrt q) ^ 2)⁻¹ * q by dsimp only [q]; ring, Real.sq_sqrt hq.le,
      inv_mul_cancel₀ hq.ne']
  · rw [show (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * (v₀ ⬝ᵥ (A *ᵥ v₀))) =
        -(((Real.sqrt q) ^ 2)⁻¹ * q) by dsimp only [q]; ring, Real.sq_sqrt hq.le,
      inv_mul_cancel₀ hq.ne']

private lemma exists_indefinite_pair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia)
    (hneg : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).negInertia)
    {w : Fin n → ℝ} (hw : w ⬝ᵥ (A *ᵥ w) = 1 ∨ w ⬝ᵥ (A *ᵥ w) = -1) :
    ∃ v₁ v₂ : Fin n → ℝ, v₁ ⬝ᵥ (A *ᵥ v₁) = 1 ∧ v₂ ⬝ᵥ (A *ᵥ v₂) = -1 ∧
      v₁ ⬝ᵥ (A *ᵥ v₂) = 0 ∧ (w = v₁ ∨ w = v₂) := by
  classical
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hdiag : Uᵀ * A * U = Matrix.diagonal hAh.eigenvalues := eigUnitary_diag hAh
  rw [hAh.posInertia_def, Finset.card_pos] at hpos; rw [hAh.negInertia_def, Finset.card_pos] at hneg
  obtain ⟨iPos, hiPos⟩ := hpos; obtain ⟨iNeg, hiNeg⟩ := hneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiPos hiNeg
  rcases hw with hw1 | hw1
  · let c := w ⬝ᵥ (A *ᵥ U.col iNeg); let v₀ := U.col iNeg - c • w
    have horth : w ⬝ᵥ (A *ᵥ v₀) = 0 := by
      simp [v₀, c, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hw1]
    have hq : v₀ ⬝ᵥ (A *ᵥ v₀) = hAh.eigenvalues iNeg - c ^ 2 := by
      simp only [v₀, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hw1]
      rw [col_dotProduct_mulVec_diag hdiag iNeg,
        hA.dotProduct_mulVec_comm (x := U.col iNeg) (y := w)]
      dsimp only [c]; ring
    obtain ⟨r, hr⟩ := scale_unit_quad (A := A) (v₀ := v₀) (Or.inr rfl)
      (by linarith [sq_nonneg c])
    exact ⟨w, r • v₀, hw1, hr, by simp [Matrix.mulVec_smul, dotProduct_smul, horth], Or.inl rfl⟩
  · let c := w ⬝ᵥ (A *ᵥ U.col iPos); let v₀ := U.col iPos + c • w
    have horth : w ⬝ᵥ (A *ᵥ v₀) = 0 := by
      simp [v₀, c, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, hw1]
    have hq : v₀ ⬝ᵥ (A *ᵥ v₀) = hAh.eigenvalues iPos + c ^ 2 := by
      simp only [v₀, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hw1]
      rw [col_dotProduct_mulVec_diag hdiag iPos,
        hA.dotProduct_mulVec_comm (x := U.col iPos) (y := w)]
      dsimp only [c]; ring
    obtain ⟨r, hr⟩ := scale_unit_quad (A := A) (v₀ := v₀) (Or.inl rfl)
      (by linarith [sq_nonneg c])
    exact ⟨r • v₀, w, hr, hw1, by simp [smul_dotProduct, hA.dotProduct_mulVec_comm.trans horth],
      Or.inr rfl⟩

private lemma vecMulVec_mulVec {n : ℕ} (x y z : Fin n → ℝ) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private def hyperbolicBoost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : Fin n → ℝ)
    (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (a - 1) • (Matrix.vecMulVec v₁ (A *ᵥ v₁) - Matrix.vecMulVec v₂ (A *ᵥ v₂)) +
    b • (Matrix.vecMulVec v₂ (A *ᵥ v₁) - Matrix.vecMulVec v₁ (A *ᵥ v₂))
private lemma hyperbolicBoost_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : Fin n → ℝ)
    (a b : ℝ) (z : Fin n → ℝ) : hyperbolicBoost A v₁ v₂ a b *ᵥ z =
      z + ((a - 1) * ((A *ᵥ v₁) ⬝ᵥ z) - b * ((A *ᵥ v₂) ⬝ᵥ z)) • v₁ +
        (b * ((A *ᵥ v₁) ⬝ᵥ z) - (a - 1) * ((A *ᵥ v₂) ⬝ᵥ z)) • v₂ := by
  simp only [hyperbolicBoost, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, vecMulVec_mulVec]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma hyperbolicBoost_isIndefiniteOrthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : v₁ ⬝ᵥ (A *ᵥ v₁) = 1) (hv₂ : v₂ ⬝ᵥ (A *ᵥ v₂) = -1) (hv₁₂ : v₁ ⬝ᵥ (A *ᵥ v₂) = 0)
    {a b : ℝ} (hab : a ^ 2 - b ^ 2 = 1) :
    IndefiniteStiefel.IsIndefiniteOrthogonal A (hyperbolicBoost A v₁ v₂ a b) := by
  rw [IndefiniteStiefel.isIndefiniteOrthogonal_iff]
  have hv₂₁ : v₂ ⬝ᵥ (A *ᵥ v₁) = 0 := hA.dotProduct_mulVec_comm.trans hv₁₂
  have hcomm (u z : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ z) = (A *ᵥ u) ⬝ᵥ z :=
    (hA.dotProduct_mulVec_comm (x := u) (y := z)).trans (dotProduct_comm _ _)
  have hpair (z₁ z₂ : Fin n → ℝ) :
      (hyperbolicBoost A v₁ v₂ a b *ᵥ z₁) ⬝ᵥ (A *ᵥ (hyperbolicBoost A v₁ v₂ a b *ᵥ z₂)) =
        z₁ ⬝ᵥ (A *ᵥ z₂) := by
    rw [hyperbolicBoost_mulVec, hyperbolicBoost_mulVec]
    set α₁ := (A *ᵥ v₁) ⬝ᵥ z₁; set β₁ := (A *ᵥ v₂) ⬝ᵥ z₁
    set α₂ := (A *ᵥ v₁) ⬝ᵥ z₂; set β₂ := (A *ᵥ v₂) ⬝ᵥ z₂
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, hv₁, hv₂, hv₁₂, hv₂₁, dotProduct_comm z₁ (A *ᵥ v₁),
      dotProduct_comm z₁ (A *ᵥ v₂), hcomm v₁ z₂, hcomm v₂ z₂, smul_eq_mul]
    have hkey : ((a - 1) * α₁ - b * β₁) * α₂ + (b * α₁ - (a - 1) * β₁) * β₂ +
        ((a - 1) * α₂ - b * β₂) * (α₁ + ((a - 1) * α₁ - b * β₁)) +
        (b * α₂ - (a - 1) * β₂) * (β₁ - (b * α₁ - (a - 1) * β₁)) =
        (a ^ 2 - b ^ 2 - 1) * (α₁ * α₂ - β₁ * β₂) := by ring
    rw [hab, sub_self, zero_mul] at hkey; linarith
  ext i j
  have hl : (hyperbolicBoost A v₁ v₂ a b *ᵥ Pi.single i 1) ⬝ᵥ
      (A *ᵥ (hyperbolicBoost A v₁ v₂ a b *ᵥ Pi.single j 1)) =
      ((hyperbolicBoost A v₁ v₂ a b)ᵀ * A * hyperbolicBoost A v₁ v₂ a b) i j := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; simp [Matrix.mulVec_single]
  rw [← hl, hpair (Pi.single i 1) (Pi.single j 1)]; simp [Matrix.mulVec_single]

/-- Unboundedness of $\mathrm{iSt}_{A, J}(k, n)$ when $A$ is indefinite ($i_+(A), i_-(A) \ge 1$)
and $k \ge 1$. -/
theorem not_isBounded_indefiniteStiefelSet {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1) (hk : 0 < k)
    (hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).posInertia)
    (hneg : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).negInertia)
    (hne : (IndefiniteStiefel.indefiniteStiefelSet A J).Nonempty) :
    ¬ Bornology.IsBounded (IndefiniteStiefel.indefiniteStiefelSet A J) := by
  classical
  intro hbd; obtain ⟨X, hX⟩ := hne
  let hJh := Matrix.isHermitian_iff_isSymm.mpr hJ
  let UJ : Matrix (Fin k) (Fin k) ℝ := (hJh.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let k0 : Fin k := ⟨0, hk⟩; let u : Fin k → ℝ := UJ.col k0; let w : Fin n → ℝ := X *ᵥ u
  have hwA : w ⬝ᵥ (A *ᵥ w) = hJh.eigenvalues k0 := by
    calc w ⬝ᵥ (A *ᵥ w) = (u ᵥ* Xᵀ) ⬝ᵥ (A *ᵥ (X *ᵥ u)) := by
          dsimp only [w]; rw [← Matrix.vecMul_transpose]
      _ = u ⬝ᵥ ((Xᵀ * A * X) *ᵥ u) := by
          rw [← Matrix.dotProduct_mulVec]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = hJh.eigenvalues k0 := by
          rw [(IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp
            ((IndefiniteStiefel.mem_indefiniteStiefelSet_iff).mp hX),
            col_dotProduct_mulVec_diag (eigUnitary_diag hJh) k0]
  have hw_cases : w ⬝ᵥ (A *ᵥ w) = 1 ∨ w ⬝ᵥ (A *ᵥ w) = -1 := by
    rw [hwA]; exact sq_eq_one_iff.mp (sq_eigenvalue_eq_one hJ hJ2 k0)
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂, hw_mem⟩ := exists_indefinite_pair hA hpos hneg hw_cases
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  let K : ℝ := ∑ i : Fin n, ∑ j : Fin k, max C 0 * |u j| * |(A *ᵥ w) i|
  let t : ℝ := 2 * K + 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have ht_pos : 0 < t := by linarith
  let a : ℝ := (t + t⁻¹) / 2; let b : ℝ := (t - t⁻¹) / 2
  have hab : a ^ 2 - b ^ 2 = 1 := by
    dsimp only [a, b]; have ht0 : t ≠ 0 := ht_pos.ne'; field_simp; ring
  let Q := hyperbolicBoost A v₁ v₂ a b
  have hY_norm : ‖Q * X‖ ≤ max C 0 := (hC (Q * X) (IndefiniteStiefel.isIndefiniteStiefel_mul_left
    (hyperbolicBoost_isIndefiniteOrthogonal hA hv₁ hv₂ hv₁₂ hab) hX)).trans (le_max_left C 0)
  have hdot_bound : |((Q * X) *ᵥ u) ⬝ᵥ (A *ᵥ w)| ≤ K := calc
    |((Q * X) *ᵥ u) ⬝ᵥ (A *ᵥ w)|
        = |∑ i : Fin n, (∑ j : Fin k, (Q * X) i j * u j) * (A *ᵥ w) i| := by
            simp [dotProduct, Matrix.mulVec]
    _ ≤ ∑ i : Fin n, (∑ j : Fin k, |(Q * X) i j * u j|) * |(A *ᵥ w) i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
            (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
              (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
    _ ≤ ∑ i : Fin n, (∑ j : Fin k, max C 0 * |u j|) * |(A *ᵥ w) i| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦
            (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
              ((Matrix.norm_apply_le_frobenius_norm (Q * X) i j).trans hY_norm)
              (abs_nonneg _))) (abs_nonneg _)
    _ = K := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul]
  have hv₂₁ : v₂ ⬝ᵥ (A *ᵥ v₁) = 0 := hA.dotProduct_mulVec_comm.trans hv₁₂
  have hval : |((Q * X) *ᵥ u) ⬝ᵥ (A *ᵥ w)| = a := by
    have ha_pos : 0 < a := by positivity
    rw [← Matrix.mulVec_mulVec]; change |Q *ᵥ w ⬝ᵥ (A *ᵥ w)| = a
    rcases hw_mem with hw1 | hw2
    · rw [hw1]; rw [show Q *ᵥ v₁ = a • v₁ + b • v₂ by
        rw [hyperbolicBoost_mulVec, dotProduct_comm (A *ᵥ v₁) v₁, hv₁,
          dotProduct_comm (A *ᵥ v₂) v₁, hv₁₂]; ext i; simp; ring]
      simp [add_dotProduct, smul_dotProduct, hv₁, hv₂₁, abs_of_pos ha_pos]
    · rw [hw2]; rw [show Q *ᵥ v₂ = b • v₁ + a • v₂ by
        rw [hyperbolicBoost_mulVec, dotProduct_comm (A *ᵥ v₁) v₂, hv₂₁,
          dotProduct_comm (A *ᵥ v₂) v₂, hv₂]; ext i; simp; ring]
      simp [add_dotProduct, smul_dotProduct, hv₁₂, hv₂, abs_of_pos ha_pos]
  linarith [hdot_bound, hval,
    show K + 1 < a from by change K + 1 < (2 * K + 2 + t⁻¹) / 2; linarith [inv_pos.mpr ht_pos]]
end SubmanifoldAndBoundedness
/-! ### 2. Skew-Symmetric Matrices, Orthogonal Complements, and Block-Frame Identities -/
section SkewAndComplement

/-- Predicate asserting that a square real matrix `M` is skew-symmetric ($M^\top = -M$). -/
def IsSkewSymm {m : Type*} (M : Matrix m m ℝ) : Prop := Mᵀ = -M
theorem isSkewSymm_def {m : Type*} (M : Matrix m m ℝ) : IsSkewSymm M ↔ Mᵀ = -M := Iff.rfl
@[simp, grind =] theorem isSkewSymm_iff {m : Type*} (M : Matrix m m ℝ) :
    IsSkewSymm M ↔ Mᵀ = -M := Iff.rfl
theorem isSkewSymm_iff_symPart_eq_zero {m : Type*} (M : Matrix m m ℝ) :
    IsSkewSymm M ↔ Matrix.symPart M = 0 := (Matrix.symPart_eq_zero_iff M).symm
theorem isSkewSymm_iff_skewPart_eq_self {m : Type*} (M : Matrix m m ℝ) :
    IsSkewSymm M ↔ Matrix.skewPart M = M := (Matrix.skewPart_eq_self_iff M).symm

/-- Trace orthogonality of symmetric and skew-symmetric matrices: $\mathrm{tr}(S K) = 0$. -/
theorem trace_mul_eq_zero_of_isSymm_of_isSkewSymm {m : Type*} [Fintype m]
    {S K : Matrix m m ℝ} (hS : S.IsSymm) (hK : IsSkewSymm K) : (S * K).trace = 0 :=
  Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hS ((isSkewSymm_iff K).mp hK)

/-- Full column rank is equivalent to linear independence of columns. -/
theorem injective_mulVec_iff_linearIndependent_col {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    Function.Injective M.mulVec ↔ LinearIndependent ℝ M.col := by
  classical
  have hsum (v : Fin r → ℝ) : M *ᵥ v = ∑ j, v j • M.col j := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hinj v hv i ↦
      congr_fun (hinj ((hsum v).trans hv |>.trans (Matrix.mulVec_zero M).symm)) i,
    fun hli u v huv ↦ funext fun i ↦
      sub_eq_zero.mp (hli (u - v) (by rw [← hsum, Matrix.mulVec_sub, huv, sub_self]) i)⟩

/-- Full column rank (`Function.Injective M.mulVec`) is equivalent to `M.rank = r`. -/
theorem injective_mulVec_iff_rank_eq {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    Function.Injective M.mulVec ↔ M.rank = r := by
  refine ⟨fun hinj ↦ by rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin], fun hrank ↦ ?_⟩
  have hnull := M.mulVecLin.finrank_range_add_finrank_ker
  have hrk : Module.finrank ℝ (LinearMap.range M.mulVecLin) = r := hrank
  rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)

/-- Full column rank is equivalent to positive definiteness of $M^\top M$. -/
theorem injective_mulVec_iff_posDef_transpose_mul {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    Function.Injective M.mulVec ↔ (Mᵀ * M).PosDef := by
  have hsem : (Mᵀ * M).PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M
  rw [hsem.posDef_iff_mulVec_injective]
  refine ⟨fun hinj u v huv ↦ ?_, fun hinj u v huv ↦
    hinj (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv])⟩
  have hMuv : (M *ᵥ (u - v)) ⬝ᵥ (M *ᵥ (u - v)) = 0 := by
    conv_lhs => lhs; rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self,
      dotProduct_zero]
  have hsq : ∑ i : Fin n, ((M *ᵥ (u - v)) i) ^ 2 = 0 := by simpa [dotProduct, sq] using hMuv
  have h0 : M *ᵥ (u - v) = 0 := funext fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))
  exact sub_eq_zero.mp (hinj (h0.trans (Matrix.mulVec_zero M).symm))

/-- Full column rank is equivalent to invertibility of $M^\top M$. -/
theorem injective_mulVec_iff_isUnit_transpose_mul {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    Function.Injective M.mulVec ↔ IsUnit (Mᵀ * M) := by
  have hsem : (Mᵀ * M).PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M
  rw [injective_mulVec_iff_posDef_transpose_mul, hsem.posDef_iff_isUnit]

/-- **Existence of an orthogonal complement $X_\perp$** for $X \in \mathrm{iSt}_{A, J}(k, n)$. -/
theorem exists_orthComplement {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) :
    ∃ Xperp : Matrix (Fin n) (Fin (n - k)) ℝ,
      Function.Injective Xperp.mulVec ∧ Xᵀ * Xperp = 0 := by
  have hk_le : k ≤ n := by simpa using IndefiniteStiefel.card_le_of_isIndefiniteStiefel hJ2 hX
  have hsurj : Function.Surjective Xᵀ.mulVecLin := fun y ↦ ⟨(A * X * J) *ᵥ y, by
    change Xᵀ *ᵥ ((A * X * J) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX, hJ2, Matrix.one_mulVec]⟩
  have hrank_null := Xᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrank_null
  let e := LinearEquiv.ofFinrankEq (Fin (n - k) → ℝ) (LinearMap.ker Xᵀ.mulVecLin)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  let φ := (LinearMap.ker Xᵀ.mulVecLin).subtype.comp e.toLinearMap
  have hlin : (LinearMap.toMatrix' φ).mulVecLin = φ := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨LinearMap.toMatrix' φ, by
    change Function.Injective (LinearMap.toMatrix' φ).mulVecLin
    rw [hlin]; exact (Submodule.subtype_injective _).comp e.injective, ?_⟩
  ext i j
  have h0 : (Xᵀ * LinearMap.toMatrix' φ) *ᵥ Pi.single j 1 = 0 := by
    rw [← Matrix.mulVec_mulVec]; change Xᵀ.mulVecLin ((LinearMap.toMatrix' φ).mulVecLin _) = 0
    rw [hlin]; exact (e (Pi.single j 1)).2
  simpa [Matrix.mulVec_single] using congr_fun h0 i

/-- Rank form of `exists_orthComplement`. -/
theorem exists_orthComplement_rank {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) :
    ∃ Xperp : Matrix (Fin n) (Fin (n - k)) ℝ, Xperp.rank = n - k ∧ Xᵀ * Xperp = 0 :=
  let ⟨Xperp, hinj, horth⟩ := exists_orthComplement hJ2 hX
  ⟨Xperp, (injective_mulVec_iff_rank_eq Xperp).mp hinj, horth⟩

/-- Equivalence identifying `Fin k ⊕ Fin (n - k)` with `Fin n` when `k ≤ n`. -/
def complementSumEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))

/-- The column-partitioned block frame $[X \;\; A^{-1} X_\perp]$. -/
noncomputable def complementFrame {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) :
    Matrix (Fin n) (Fin k ⊕ Fin (n - k)) ℝ := Matrix.fromCols X (A⁻¹ * Xperp)
theorem complementFrame_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) :
    complementFrame A X Xperp = Matrix.fromCols X (A⁻¹ * Xperp) := rfl

/-- The row-partitioned candidate inverse block frame. -/
noncomputable def complementFrameInv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) ℝ :=
  Matrix.fromRows (J * Xᵀ * A) ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ)
theorem complementFrameInv_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : complementFrameInv A J X Xperp =
      Matrix.fromRows (J * Xᵀ * A) ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ) := rfl

/-- The square matrix $E = [X \;\; A^{-1} X_\perp] \in \mathbb{R}^{n \times n}$ when $k \le n$. -/
noncomputable def complementMatrix {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (complementFrame A X Xperp).submatrix id (complementSumEquiv hk).symm
theorem complementMatrix_def {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : complementMatrix hk A
      X Xperp = (complementFrame A X Xperp).submatrix id (complementSumEquiv hk).symm := rfl

/-- The square matrix representing the block inverse of $E = [X \;\; A^{-1} X_\perp]$. -/
noncomputable def complementMatrixInv {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (complementFrameInv A J X Xperp).submatrix (complementSumEquiv hk).symm id
theorem complementMatrixInv_def {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : complementMatrixInv hk A J X Xperp =
      (complementFrameInv A J X Xperp).submatrix (complementSumEquiv hk).symm id := rfl

theorem complementFrame_mulVec {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ)
    (u : Fin k → ℝ) (v : Fin (n - k) → ℝ) : complementFrame A X Xperp *ᵥ Sum.elim u v =
      X *ᵥ u + (A⁻¹ * Xperp) *ᵥ v := by rw [complementFrame_def, Matrix.fromCols_mulVec_sumElim]

/-- Injectivity of `(complementFrame A X Xperp).mulVec`. -/
theorem complementFrame_mulVec_injective {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hAdet : IsUnit A.det) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    Function.Injective (complementFrame A X Xperp).mulVec := by
  change Function.Injective (complementFrame A X Xperp).mulVecLin
  rw [injective_iff_map_eq_zero]; intro y hy
  change complementFrame A X Xperp *ᵥ y = 0 at hy
  rw [← Sum.elim_comp_inl_inr y, complementFrame_mulVec] at hy
  have hAy : (A * X) *ᵥ (y ∘ Sum.inl) + Xperp *ᵥ (y ∘ Sum.inr) = 0 := by
    have h1 := congrArg A.mulVec hy
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
    rwa [← Matrix.mul_assoc A A⁻¹ Xperp, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul] at h1
  have hXAy := congrArg Xᵀ.mulVec hAy
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hXAy
  rw [show Xᵀ * (A * X) = J by rw [← Matrix.mul_assoc,
    (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX], hXperp_orth,
    Matrix.zero_mulVec, add_zero] at hXAy
  have hu0 : y ∘ Sum.inl = 0 := by
    have h3 := congrArg J.mulVec hXAy
    rwa [Matrix.mulVec_mulVec, hJ2, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
  rw [hu0, Matrix.mulVec_zero, zero_add] at hAy
  have hv0 : y ∘ Sum.inr = 0 := hXperp_inj (by simpa [Matrix.mulVec_zero] using hAy)
  ext (i | j) <;> [exact congr_fun hu0 i; exact congr_fun hv0 j]

/-- Nonsingularity of $E = [X \;\; A^{-1} X_\perp]$ (`IsUnit E`). -/
theorem complementMatrix_isUnit {n k : ℕ} (hk : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hAdet : IsUnit A.det) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    IsUnit (complementMatrix hk A X Xperp) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (complementMatrix hk A X Xperp).mulVecLin
  rw [injective_iff_map_eq_zero]; intro z hz
  change complementMatrix hk A X Xperp *ᵥ z = 0 at hz
  have hsub : complementFrame A X Xperp *ᵥ (z ∘ complementSumEquiv hk) = 0 := by
    rw [← hz, complementMatrix_def]; ext i
    change ∑ x, complementFrame A X Xperp i x * z (complementSumEquiv hk x) =
      ∑ y, complementFrame A X Xperp i ((complementSumEquiv hk).symm y) * z y
    rw [← (complementSumEquiv hk).sum_comp]; simp
  have hzero := complementFrame_mulVec_injective hAdet hJ2 hX hXperp_inj hXperp_orth
    (hsub.trans (Matrix.mulVec_zero _).symm)
  ext i; simpa using congr_fun hzero ((complementSumEquiv hk).symm i)

/-- Determinant form of nonsingularity of $E = [X \;\; A^{-1} X_\perp]$. -/
theorem complementMatrix_det_ne_zero {n k : ℕ} (hk : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hAdet : IsUnit A.det) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    (complementMatrix hk A X Xperp).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (complementMatrix_isUnit hk hAdet hJ2 hX hXperp_inj hXperp_orth)).ne_zero

private lemma orthComplement_transpose_mul_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ} (h : Xᵀ * Xperp = 0) : Xperpᵀ * X = 0 := by
  rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, h, Matrix.transpose_zero]

/-- Block congruence identity $E^\top A E = \mathrm{diag}(J, X_\perp^\top A^{-1} X_\perp)$. -/
theorem complementFrame_transpose_mul_mul {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) (hXperp_orth : Xᵀ * Xperp = 0) :
    (complementFrame A X Xperp)ᵀ * A * complementFrame A X Xperp =
      Matrix.fromBlocks J 0 0 (Xperpᵀ * A⁻¹ * Xperp) := by
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA.eq]
  rw [complementFrame_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX,
    show Xᵀ * A * (A⁻¹ * Xperp) = 0 by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mul, hXperp_orth],
    show (A⁻¹ * Xperp)ᵀ * A * X = 0 by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (A⁻¹)ᵀ,
        hAinv, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul,
        orthComplement_transpose_mul_self hXperp_orth],
    show (A⁻¹ * Xperp)ᵀ * A * (A⁻¹ * Xperp) = Xperpᵀ * A⁻¹ * Xperp by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A,
        Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul, ← Matrix.mul_assoc, hAinv]]

/-- Block relation $E^\top A X = \begin{bmatrix} J \\ 0 \end{bmatrix}$. -/
theorem complementFrame_transpose_mul_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) (hXperp_orth : Xᵀ * Xperp = 0) :
    (complementFrame A X Xperp)ᵀ * A * X = Matrix.fromRows J 0 := by
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA.eq]
  rw [complementFrame_def, Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul,
    (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX,
    show (A⁻¹ * Xperp)ᵀ * A * X = 0 by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (A⁻¹)ᵀ,
        hAinv, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul,
        orthComplement_transpose_mul_self hXperp_orth]]

/-- Nonsingularity of $X_\perp^\top A^{-1} X_\perp$ for every full-rank $X_\perp$. -/
theorem isUnit_transpose_inv_mul_orthComplement {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    IsUnit (Xperpᵀ * A⁻¹ * Xperp) := by
  have hk : k ≤ n := by simpa using IndefiniteStiefel.card_le_of_isIndefiniteStiefel hJ2 hX
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Xperpᵀ * A⁻¹ * Xperp).mulVecLin
  rw [injective_iff_map_eq_zero]; intro v hv; change (Xperpᵀ * A⁻¹ * Xperp) *ᵥ v = 0 at hv
  let z : Fin k ⊕ Fin (n - k) → ℝ := Sum.elim 0 v
  have hmul : (complementFrame A X Xperp)ᵀ *ᵥ (A *ᵥ (complementFrame A X Xperp *ᵥ z)) = 0 := by
    have hblock : Matrix.fromBlocks J 0 0 (Xperpᵀ * A⁻¹ * Xperp) *ᵥ z = 0 := by
      rw [Matrix.fromBlocks_mulVec]; simp only [show z ∘ Sum.inl = 0 from rfl,
        show z ∘ Sum.inr = v from rfl, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, hv]
      ext (i | j) <;> simp
    rw [← complementFrame_transpose_mul_mul hA hAdet hX hXperp_orth] at hblock
    simpa only [← Matrix.mulVec_mulVec] using hblock
  have hinj := complementFrame_mulVec_injective hAdet hJ2 hX hXperp_inj hXperp_orth
  have hsurj : Function.Surjective (complementFrame A X Xperp).mulVecLin := by
    have hnull := (complementFrame A X Xperp).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hk] at hnull
    exact LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq
      (hnull.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
  have htr_inj : Function.Injective (complementFrame A X Xperp)ᵀ.mulVec := by
    change Function.Injective (complementFrame A X Xperp)ᵀ.mulVecLin
    rw [injective_iff_map_eq_zero]; intro w hw; ext i; obtain ⟨y, hy⟩ := hsurj (Pi.single i 1)
    have h0 : y ⬝ᵥ ((complementFrame A X Xperp)ᵀ *ᵥ w) = 0 := by
      change y ⬝ᵥ ((complementFrame A X Xperp)ᵀ.mulVecLin w) = 0; rw [hw, dotProduct_zero]
    rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      show (complementFrame A X Xperp) *ᵥ y = Pi.single i 1 from hy, dotProduct_comm,
      dotProduct_single, mul_one] at h0
  have hEz' := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hAdet)
    ((htr_inj (hmul.trans (Matrix.mulVec_zero _).symm)).trans (Matrix.mulVec_zero _).symm)
  ext j; exact congr_fun (hinj (hEz'.trans (Matrix.mulVec_zero _).symm)) (Sum.inr j)

/-- Left-inverse block identity $E_{\mathrm{inv}} E = I_{k + (n-k)}$. -/
theorem complementFrameInv_mul_complementFrame {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    complementFrameInv A J X Xperp * complementFrame A X Xperp = 1 := by
  have hXperp_det : IsUnit (Xperpᵀ * A⁻¹ * Xperp).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_transpose_inv_mul_orthComplement hA hAdet hJ2 hX hXperp_inj hXperp_orth)
  rw [complementFrameInv_def, complementFrame_def, Matrix.fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one,
    show (J * Xᵀ * A) * X = 1 by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ,
        (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX, hJ2],
    show (J * Xᵀ * A) * (A⁻¹ * Xperp) = 0 by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A,
        Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul, hXperp_orth, Matrix.mul_zero],
    show ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ) * X = 0 by
      rw [Matrix.mul_assoc, orthComplement_transpose_mul_self hXperp_orth, Matrix.mul_zero],
    show ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ) * (A⁻¹ * Xperp) = 1 by
      rw [show ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ) * (A⁻¹ * Xperp) =
          (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * A⁻¹ * Xperp) by simp only [Matrix.mul_assoc],
        Matrix.nonsing_inv_mul _ hXperp_det]]

/-- Right-inverse block identity $E E_{\mathrm{inv}} = I_n$ in block-partitioned form. -/
theorem complementFrame_mul_complementFrameInv {n k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    complementFrame A X Xperp * complementFrameInv A J X Xperp = 1 := by
  rw [complementFrame_def, complementFrameInv_def,
    Matrix.fromCols_mul_fromRows_eq_one_comm (complementSumEquiv hk).symm]
  exact complementFrameInv_mul_complementFrame hA hAdet hJ2 hX hXperp_inj hXperp_orth

/-- Explicit inverse formula for $E = [X \;\; A^{-1} X_\perp]$. -/
theorem complementMatrix_inv {n k : ℕ} (hk : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    (complementMatrix hk A X Xperp)⁻¹ = complementMatrixInv hk A J X Xperp := by
  refine Matrix.inv_eq_left_inv ?_; ext i j
  have h1 := congr_fun (congr_fun (complementFrameInv_mul_complementFrame hA hAdet hJ2 hX
    hXperp_inj hXperp_orth) ((complementSumEquiv hk).symm i)) ((complementSumEquiv hk).symm j)
  rw [complementMatrixInv_def, complementMatrix_def]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h1 ⊢
  rw [h1, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, (complementSumEquiv hk).symm.injective.ne]

/-- Resolution of the identity:
$I_n = X J X^\top A + A^{-1} X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top$. -/
theorem one_eq_complement_proj_add {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    (1 : Matrix (Fin n) (Fin n) ℝ) =
      X * J * Xᵀ * A + A⁻¹ * Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ := by
  have hk : k ≤ n := by simpa using IndefiniteStiefel.card_le_of_isIndefiniteStiefel hJ2 hX
  have hmul := complementFrame_mul_complementFrameInv hk hA hAdet hJ2 hX hXperp_inj hXperp_orth
  rw [complementFrame_def, complementFrameInv_def, Matrix.fromCols_mul_fromRows] at hmul
  simpa only [Matrix.mul_assoc] using hmul.symm

/-- Explicit decomposition of any $Z \in \mathbb{R}^{n \times k}$ in $[X \;\; A^{-1} X_\perp]$. -/
theorem decompose_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    Z = X * (J * Xᵀ * A * Z) + A⁻¹ * Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z) := by
  conv_lhs => rw [← Matrix.one_mul Z,
    one_eq_complement_proj_add hA hAdet hJ2 hX hXperp_inj hXperp_orth, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

/-- Uniqueness of the coordinates $(W, K)$ in $Z = X W + A^{-1} X_\perp K$. -/
theorem decompose_unique {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {Z : Matrix (Fin n) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {K : Matrix (Fin (n - k)) (Fin k) ℝ} (hZ : Z = X * W + A⁻¹ * Xperp * K) :
    W = J * Xᵀ * A * Z ∧ K = (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z := by
  have hXperp_det : IsUnit (Xperpᵀ * A⁻¹ * Xperp).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_transpose_inv_mul_orthComplement hA hAdet hJ2 hX hXperp_inj hXperp_orth)
  refine ⟨?_, ?_⟩
  · rw [hZ, Matrix.mul_add, show J * Xᵀ * A * (X * W) = (J * (Xᵀ * A * X)) * W by
      simp only [Matrix.mul_assoc], (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX,
      hJ2, Matrix.one_mul, show J * Xᵀ * A * (A⁻¹ * Xperp * K) =
        J * (Xᵀ * ((A * A⁻¹) * Xperp)) * K by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul, hXperp_orth, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
  · rw [hZ, Matrix.mul_add, show (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * (X * W) =
      (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * X) * W by simp only [Matrix.mul_assoc],
      orthComplement_transpose_mul_self hXperp_orth, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      show (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * (A⁻¹ * Xperp * K) =
        ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * A⁻¹ * Xperp)) * K by simp only [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hXperp_det, Matrix.one_mul]

/-- Independence of $A^{-1} X_\perp K = Z - X W$ from the choice of $X_\perp$. -/
theorem orthComplement_component_indep {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp₁ Xperp₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (h₁_inj : Function.Injective Xperp₁.mulVec) (h₁_orth : Xᵀ * Xperp₁ = 0)
    (h₂_inj : Function.Injective Xperp₂.mulVec) (h₂_orth : Xᵀ * Xperp₂ = 0)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    A⁻¹ * Xperp₁ * ((Xperp₁ᵀ * A⁻¹ * Xperp₁)⁻¹ * Xperp₁ᵀ * Z) =
      A⁻¹ * Xperp₂ * ((Xperp₂ᵀ * A⁻¹ * Xperp₂)⁻¹ * Xperp₂ᵀ * Z) :=
  (eq_sub_of_add_eq' (decompose_eq hA hAdet hJ2 hX h₁_inj h₁_orth Z).symm).trans
    (eq_sub_of_add_eq' (decompose_eq hA hAdet hJ2 hX h₂_inj h₂_orth Z).symm).symm
end SkewAndComplement
/-! ### 3. Tangent Space Characterizations -/
section TangentSpaces

private lemma mem_tangentSpaceSubmodule_iff_mem_range_mvfderiv {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X.1 ↔
      Z ∈ (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) Subtype.val X).range := by
  rw [IndefiniteStiefel.range_mvfderiv_coe_indefiniteStiefelManifold Fact.out Fact.out Fact.out X,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
    IndefiniteStiefel.fderiv_gramMap_apply, ZeroMemClass.coe_zero,
    IndefiniteStiefel.mem_tangentSpaceSubmodule_iff]

/-- Smooth-curve velocity characterization of $T_X \mathrm{iSt}_{A, J}(k, n)$. -/
theorem mem_tangentSpaceSubmodule_iff_exists_curve {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X ∈ IndefiniteStiefel.indefiniteStiefelSet A J)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X ↔
      ∃ ε > (0 : ℝ), ∃ φ : ℝ → Matrix (Fin n) (Fin k) ℝ,
        ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, φ t ∈ IndefiniteStiefel.indefiniteStiefelSet A J) ∧
        φ 0 = X ∧ HasDerivAt φ Z 0 := by
  classical
  constructor
  · intro hZ
    let _ : Fact A.IsSymm := ⟨hA⟩; let _ : Fact J.IsSymm := ⟨hJ⟩; let _ : Fact (J * J = 1) := ⟨hJ2⟩
    let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    let F := Matrix (Fin n) (Fin k) ℝ; let IF := 𝓘(ℝ, F)
    let X' : IndefiniteStiefel.IndefiniteStiefelManifold A J := ⟨X, hX⟩
    obtain ⟨v, hv⟩ := (mem_tangentSpaceSubmodule_iff_mem_range_mvfderiv X' Z).mp hZ
    let e := extChartAt I X'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target X') (e X')
      (e.map_source (mem_extChartAt_source X'))
    let v' : Fin (n * k - k * (k + 1) / 2) → ℝ := v
    let γ : ℝ → IndefiniteStiefel.IndefiniteStiefelManifold A J := fun t ↦ e.symm (e X' + t • v')
    let δ := if ‖v'‖ = 0 then (1 : ℝ) else ε / ‖v'‖
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hv0
      · exact zero_lt_one
      · exact div_pos hε (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv0))
    have hmem_target : ∀ t ∈ Set.Ioo (-δ) δ, e X' + t • v' ∈ e.target := fun t ht ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      by_cases hv0 : ‖v'‖ = 0
      · simpa [hv0] using hε
      · exact (mul_lt_mul_of_pos_right (abs_lt.mpr (by simpa [δ, hv0] using ht))
          (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv0))).trans_eq (div_mul_cancel₀ ε hv0)
    have hι_cmd : ContMDiff I IF ∞
        (Subtype.val : IndefiniteStiefel.IndefiniteStiefelManifold A J → F) :=
      (IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
        Fact.out Fact.out Fact.out).contMDiff
    have hγ0 : γ 0 = X' := by simpa [γ] using e.left_inv (mem_extChartAt_source X')
    refine ⟨δ, hδ, Subtype.val ∘ γ, (contMDiffOn_iff_contDiffOn).mp (hι_cmd.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := I) (x := X')).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn hmem_target)),
      fun t _ ↦ (γ t).2, congrArg Subtype.val hγ0, ?_⟩
    have hline_deriv := ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (e X')
    rw [one_smul] at hline_deriv
    have hsymm_mf : HasMFDerivAt I I e.symm (e X' + (0 : ℝ) • v')
        (ContinuousLinearMap.id ℝ _) := by
      have hderiv : mfderiv I I e.symm (e X') = ContinuousLinearMap.id ℝ _ := by
        rw [← mfderivWithin_univ, ← Set.range_id,
          ← modelWithCornersSelf_coe (𝕜 := ℝ) (E := Fin (n * k - k * (k + 1) / 2) → ℝ)]
        exact mfderivWithin_range_extChartAt_symm
      rw [zero_smul, add_zero]
      exact hderiv ▸ (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := X')).contMDiffAt
        ((isOpen_extChartAt_target X').mem_nhds
          (e.map_source (mem_extChartAt_source X')))).mdifferentiableAt
            (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have hι_mf : HasMFDerivAt I IF Subtype.val (γ 0) (mfderiv I IF Subtype.val X') := by
      rw [hγ0]; exact ((hι_cmd X').mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have hφ_mf := hι_mf.comp 0 (hsymm_mf.comp (0 : ℝ) hline_deriv.hasFDerivAt.hasMFDerivAt)
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hφ_mf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    change (mfderiv I IF Subtype.val X') ((1 : ℝ) • v) = (1 : ℝ) • Z
    rw [one_smul, one_smul, ← hv]
    exact (mvfderiv_apply_eq_mfderiv_apply
      (Subtype.val : IndefiniteStiefel.IndefiniteStiefelManifold A J → F) X' v).symm
  · rintro ⟨ε, hε, φ, -, hmem, hφ0, hderiv⟩
    have hgram_const : (fun t ↦ (φ t)ᵀ * A * φ t) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ J :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)
        fun t ht ↦ (IndefiniteStiefel.isIndefiniteStiefel_iff A J (φ t)).mp (hmem t ht)
    let L : Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ Mᵀ * A
          map_add' := fun _ _ ↦ by simp [Matrix.transpose_add, Matrix.add_mul]
          map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul, Matrix.smul_mul] }
    let B : Matrix (Fin k) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin k) ℝ →L[ℝ]
        Matrix (Fin k) (Fin k) ℝ := LinearMap.toContinuousBilinearMap
      { toFun := fun M₁ ↦
          { toFun := fun M₂ ↦ M₁ * M₂
            map_add' := fun _ _ ↦ Matrix.mul_add M₁ _ _
            map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Matrix.add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Matrix.smul_mul] }
    have heq := ((B.hasFDerivAt.comp_hasDerivAt 0
        (L.hasFDerivAt.comp_hasDerivAt 0 hderiv)).clm_apply hderiv).unique
      ((hasDerivAt_const (0 : ℝ) J).congr_of_eventuallyEq hgram_const)
    change Zᵀ * A * φ 0 + (φ 0)ᵀ * A * Z = 0 at heq
    rw [hφ0] at heq; exact (IndefiniteStiefel.mem_tangentSpaceSubmodule_iff).mpr heq

/-- Matrix skew-symmetry criterion: $Z \in T_X \mathrm{iSt}_{A, J}(k, n) \iff X^\top A Z \in
\mathrm{Skew}(k)$. -/
theorem mem_tangentSpaceSubmodule_iff_isSkewSymm_mul {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X ↔ IsSkewSymm (Xᵀ * A * Z) := by
  rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff, isSkewSymm_iff, show (Xᵀ * A * Z)ᵀ =
    Zᵀ * A * X by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc], add_eq_zero_iff_eq_neg]

/-- Block-frame characterization of $T_X \mathrm{iSt}_{A, J}(k, n)$:
$T_X \mathrm{iSt}_{A, J}(k, n) = \{ X W + A^{-1} X_\perp K \mid J W \in \mathrm{Skew}(k) \}$. -/
theorem mem_tangentSpaceSubmodule_iff_exists_skew_decompose {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X ↔
      ∃ (W : Matrix (Fin k) (Fin k) ℝ) (K : Matrix (Fin (n - k)) (Fin k) ℝ),
        IsSkewSymm (J * W) ∧ Z = X * W + A⁻¹ * Xperp * K := by
  constructor
  · intro hZ
    refine ⟨J * Xᵀ * A * Z, (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z, ?_,
      decompose_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth Z⟩
    rw [isSkewSymm_iff, show J * (J * Xᵀ * A * Z) = Xᵀ * A * Z by
      simp only [← Matrix.mul_assoc]; rw [hJ2, Matrix.one_mul]]
    exact (isSkewSymm_iff _).mp ((mem_tangentSpaceSubmodule_iff_isSkewSymm_mul hA X Z).mp hZ)
  · rintro ⟨W, K, hJW, rfl⟩
    rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff_exists_decompose hA hJ hJ2 hX]
    refine ⟨W, A⁻¹ * Xperp * K,
      by rw [show Wᵀ * J = -(J * W) by
        simpa only [Matrix.transpose_mul, hJ.eq] using (isSkewSymm_iff _).mp hJW, neg_add_cancel],
      ?_, rfl⟩
    rw [show Xᵀ * A * (A⁻¹ * Xperp * K) = Xᵀ * (A * A⁻¹) * (Xperp * K) by
        simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one, ← Matrix.mul_assoc, hXperp_orth,
      Matrix.zero_mul]

/-- Submanifold tangent subspace coincides with `IndefiniteStiefel.tangentSpaceSubmodule A X`. -/
theorem submanifoldTangentSubspace_eq_tangentSpaceSubmodule {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X ∈ IndefiniteStiefel.indefiniteStiefelSet A J) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
        (IndefiniteStiefel.indefiniteStiefelSet A J) X :
      Set (TangentSpace 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) X)) =
        (IndefiniteStiefel.tangentSpaceSubmodule A X : Set (Matrix (Fin n) (Fin k) ℝ)) :=
  IndefiniteStiefel.submanifoldTangentSubspace_indefiniteStiefelSet hA hJ hJ2 hX

end TangentSpaces

/-! ### 4. Tractable Metrics, Normal Space, Projections, and Riemannian Gradient -/

section TractableMetric

/-- Tractable metric pairing $\langle Z_1, Z_2 \rangle_{\mathbf{M}} = \mathrm{tr}(Z_1^\top
\mathbf{M} Z_2)$ on $\mathbb{R}^{n \times k}$. -/
def tractableInner {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) : ℝ := (Z₁ᵀ * M * Z₂).trace
theorem tractableInner_def {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z₁ Z₂ = (Z₁ᵀ * M * Z₂).trace := rfl
theorem tractableInner_eq_weightedFrobInner {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    tractableInner M Z₁ Z₂ = WeightedStiefel.weightedFrobInner M Z₁ Z₂ := rfl

@[simp] theorem tractableInner_one_eq_frobenius_inner {n k : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    tractableInner (1 : Matrix (Fin n) (Fin n) ℝ) Z₁ Z₂ = ⟪Z₁, Z₂⟫_ℝ := by
  rw [tractableInner_def, Matrix.mul_one, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem tractableInner_symm {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z₁ Z₂ = tractableInner M Z₂ Z₁ := by
  rw [tractableInner_def, ← Matrix.trace_transpose]; simp only [tractableInner_def,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

@[simp] theorem tractableInner_add_left {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ W : Matrix (Fin n) (Fin k) ℝ) : tractableInner M (Z₁ + Z₂) W =
    tractableInner M Z₁ W + tractableInner M Z₂ W := by
  simp [tractableInner_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
@[simp] theorem tractableInner_add_right {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z W₁ W₂ : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z (W₁ + W₂) =
    tractableInner M Z W₁ + tractableInner M Z W₂ := by
  simp [tractableInner_def, Matrix.mul_add, Matrix.trace_add]
@[simp] theorem tractableInner_sub_left {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ W : Matrix (Fin n) (Fin k) ℝ) : tractableInner M (Z₁ - Z₂) W =
    tractableInner M Z₁ W - tractableInner M Z₂ W := by
  simp [tractableInner_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
@[simp] theorem tractableInner_sub_right {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z W₁ W₂ : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z (W₁ - W₂) =
    tractableInner M Z W₁ - tractableInner M Z W₂ := by
  simp [tractableInner_def, Matrix.mul_sub, Matrix.trace_sub]
@[simp] theorem tractableInner_smul_left {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Z W : Matrix (Fin n) (Fin k) ℝ) : tractableInner M (c • Z) W =
    c * tractableInner M Z W := by simp [tractableInner_def, Matrix.transpose_smul, Matrix.smul_mul]
@[simp] theorem tractableInner_smul_right {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Z W : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z (c • W) =
    c * tractableInner M Z W := by simp [tractableInner_def, Matrix.mul_smul]
@[simp] theorem tractableInner_zero_left {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : tractableInner M 0 W = 0 := by simp [tractableInner_def]
@[simp] theorem tractableInner_zero_right {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) : tractableInner M Z 0 = 0 := by simp [tractableInner_def]

private lemma posDef_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : M.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.isHermitian

/-- Positive definiteness of `tractableInner M` when `M.PosDef`. -/
theorem tractableInner_pos_of_posDef {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : Z ≠ 0) : 0 < tractableInner M Z Z := by
  rw [tractableInner_eq_weightedFrobInner, ← WeightedStiefel.weightedFrobNormSq_def]
  exact (WeightedStiefel.weightedFrobNormSq_pos_iff hM).mpr hZ

/-- The normal space $T_X \mathrm{iSt}_{A, J}(k, n)^{\perp_{\mathrm{g}_{\mathbf{M}}}}$. -/
def tractableNormalSubmodule {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin k) ℝ) where
  carrier := {N | ∀ Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X, tractableInner M N Z = 0}
  zero_mem' := fun _ _ ↦ tractableInner_zero_left M _
  add_mem' h₁ h₂ Z hZ := by
    change tractableInner M (_ + _) Z = 0; rw [tractableInner_add_left, h₁ Z hZ, h₂ Z hZ, add_zero]
  smul_mem' := by
    intro c x hN Z hZ
    change tractableInner M (c • x) Z = 0; rw [tractableInner_smul_left, hN Z hZ, mul_zero]

@[simp, grind =] theorem mem_tractableNormalSubmodule_iff {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {X N : Matrix (Fin n) (Fin k) ℝ} : N ∈ tractableNormalSubmodule A M X ↔
      ∀ Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X, tractableInner M N Z = 0 := Iff.rfl

/-- Lyapunov coefficient matrix $X^\top A \mathbf{M}^{-1} A X$. -/
noncomputable def tractableCoeff {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ := Xᵀ * A * M⁻¹ * A * X
theorem tractableCoeff_def {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : tractableCoeff A M X = Xᵀ * A * M⁻¹ * A * X := rfl

/-- Positive definiteness of $X^\top A \mathbf{M}^{-1} A X$. -/
theorem posDef_tractableCoeff {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) : (tractableCoeff A M X).PosDef := by
  have hinj_AX : Function.Injective (A * X).mulVec := fun u v huv ↦ by
    have hinjA := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hAdet)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
    exact hX.mulVec_injective_of_sq_eq_one hJ2 (hinjA huv)
  exact (by rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hA.eq,
    tractableCoeff_def]; simp only [Matrix.mul_assoc] :
      (A * X)ᴴ * M⁻¹ * (A * X) = tractableCoeff A M X) ▸ hM.inv.conjTranspose_mul_mul_same hinj_AX

/-- Lyapunov multiplier $U_{X, Y}$ solving $(X^\top A \mathbf{M}^{-1} A X) U +
U (X^\top A \mathbf{M}^{-1} A X) = 2\,\mathrm{sym}(X^\top A Y)$. -/
noncomputable def tractableMultiplier {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.lyapunovSolve (tractableCoeff A M X) ((2 : ℝ) • Matrix.symPart (Xᵀ * A * Y))
theorem tractableMultiplier_def {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) : tractableMultiplier A M X Y =
      Matrix.lyapunovSolve (tractableCoeff A M X) ((2 : ℝ) • Matrix.symPart (Xᵀ * A * Y)) := rfl

theorem isSymm_tractableMultiplier {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y : Matrix (Fin n) (Fin k) ℝ) : (tractableMultiplier A M X Y).IsSymm :=
  (posDef_tractableCoeff hA hAdet hJ2 hX hM).isSymm_lyapunovSolve_of_isSymm
    ((Matrix.isSymm_symPart _).smul (2 : ℝ))

theorem tractableMultiplier_lyapunov_eq {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableCoeff A M X * tractableMultiplier A M X Y +
      tractableMultiplier A M X Y * tractableCoeff A M X =
      (2 : ℝ) • Matrix.symPart (Xᵀ * A * Y) :=
  (posDef_tractableCoeff hA hAdet hJ2 hX hM).mul_lyapunovSolve_add _

theorem tractableMultiplier_unique {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) {Y : Matrix (Fin n) (Fin k) ℝ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : tractableCoeff A M X * U + U * tractableCoeff A M X =
      (2 : ℝ) • Matrix.symPart (Xᵀ * A * Y)) : U = tractableMultiplier A M X Y :=
  ((posDef_tractableCoeff hA hAdet hJ2 hX hM).lyapunovSolve_eq_of_eq hU).symm

/-- Orthogonal projection $\mathscr{P}_X(Y) = Y - \mathbf{M}^{-1} A X U_{X, Y}$ onto
$T_X \mathrm{iSt}_{A, J}(k, n)$. -/
noncomputable def tractableTangentProj {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Y - M⁻¹ * A * X * tractableMultiplier A M X Y
theorem tractableTangentProj_def {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A M X Y = Y - M⁻¹ * A * X * tractableMultiplier A M X Y := rfl

/-- Orthogonal normal projection $\mathscr{P}_X^\perp(Y) = \mathbf{M}^{-1} A X U_{X, Y}$. -/
noncomputable def tractableNormalProj {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  M⁻¹ * A * X * tractableMultiplier A M X Y
theorem tractableNormalProj_def {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableNormalProj A M X Y = M⁻¹ * A * X * tractableMultiplier A M X Y := rfl

theorem tractableTangentProj_add_tractableNormalProj {n k : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A M X Y + tractableNormalProj A M X Y = Y := by
  rw [tractableTangentProj_def, tractableNormalProj_def, sub_add_cancel]

/-- The projection `tractableTangentProj A M X Y` lies in $T_X \mathrm{iSt}_{A, J}(k, n)$. -/
theorem tractableTangentProj_mem_tangentSpaceSubmodule {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A M X Y ∈ IndefiniteStiefel.tangentSpaceSubmodule A X := by
  rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff, tractableTangentProj_def]
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, (posDef_isSymm hM).eq]
  have hU_sym := (isSymm_tractableMultiplier hA hAdet hJ2 hX hM Y).eq
  have h2sym : Yᵀ * A * X + Xᵀ * A * Y = (2 : ℝ) • Matrix.symPart (Xᵀ * A * Y) := by
    rw [show Yᵀ * A * X = (Xᵀ * A * Y)ᵀ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.symPart_apply,
      Matrix.transpose_apply, smul_eq_mul]; ring
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  rw [show (Yᵀ * A * X - (M⁻¹ * A * X * tractableMultiplier A M X Y)ᵀ * A * X) +
        (Xᵀ * A * Y - Xᵀ * A * (M⁻¹ * A * X * tractableMultiplier A M X Y)) =
      (Yᵀ * A * X + Xᵀ * A * Y) -
        ((M⁻¹ * A * X * tractableMultiplier A M X Y)ᵀ * A * X +
          Xᵀ * A * (M⁻¹ * A * X * tractableMultiplier A M X Y)) by abel, h2sym,
    show (M⁻¹ * A * X * tractableMultiplier A M X Y)ᵀ * A * X = tractableMultiplier A M X Y *
        tractableCoeff A M X by
      simp only [Matrix.transpose_mul, hU_sym, hMinv, hA.eq, tractableCoeff_def, Matrix.mul_assoc],
    show Xᵀ * A * (M⁻¹ * A * X * tractableMultiplier A M X Y) = tractableCoeff A M X *
        tractableMultiplier A M X Y by simp only [tractableCoeff_def, Matrix.mul_assoc],
    add_comm (tractableMultiplier A M X Y * _),
    tractableMultiplier_lyapunov_eq hA hAdet hJ2 hX hM Y, sub_self]

/-- Any matrix $\mathbf{M}^{-1} A X U$ with symmetric $U$ belongs to `tractableNormalSubmodule`. -/
theorem inv_mul_mul_mem_tractableNormalSubmodule {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.PosDef) (X : Matrix (Fin n) (Fin k) ℝ)
    {U : Matrix (Fin k) (Fin k) ℝ} (hU : U.IsSymm) :
    M⁻¹ * A * X * U ∈ tractableNormalSubmodule A M X := by
  rw [mem_tractableNormalSubmodule_iff]; intro Z hZ
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, (posDef_isSymm hM).eq]
  rw [tractableInner_def, show (M⁻¹ * A * X * U)ᵀ * M * Z = U * (Xᵀ * A * Z) by
    simp only [Matrix.transpose_mul, hU.eq, hMinv, hA.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M⁻¹ M Z,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mul]]
  exact trace_mul_eq_zero_of_isSymm_of_isSkewSymm hU
    ((mem_tangentSpaceSubmodule_iff_isSkewSymm_mul hA X Z).mp hZ)

/-- The normal projection `tractableNormalProj A M X Y` lies in `tractableNormalSubmodule A M X`. -/
theorem tractableNormalProj_mem_tractableNormalSubmodule {n k : ℕ}
    {A M : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableNormalProj A M X Y ∈ tractableNormalSubmodule A M X :=
  inv_mul_mul_mem_tractableNormalSubmodule hA hM X
    (isSymm_tractableMultiplier hA hAdet hJ2 hX hM Y)

/-- Uniqueness of any orthogonal splitting $Y = Z + N$ with $Z \in T_X$ and $N \in T_X^\perp$. -/
theorem eq_tractableTangentProj_and_tractableNormalProj_of_add_eq {n k : ℕ}
    {A M : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) {Y Z N : Matrix (Fin n) (Fin k) ℝ}
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X)
    (hN : N ∈ tractableNormalSubmodule A M X) (hadd : Z + N = Y) :
    Z = tractableTangentProj A M X Y ∧ N = tractableNormalProj A M X Y := by
  have hP := tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX hM Y
  have hQ := tractableNormalProj_mem_tractableNormalSubmodule hA hAdet hJ2 hX hM Y
  have hPQ := tractableTangentProj_add_tractableNormalProj A M X Y
  have hdiff : Z - tractableTangentProj A M X Y = tractableNormalProj A M X Y - N :=
    sub_eq_sub_iff_add_eq_add.mpr ((hadd.trans hPQ.symm).trans (add_comm _ _))
  have hZP : Z = tractableTangentProj A M X Y := sub_eq_zero.mp <| by
    by_contra hne
    linarith [tractableInner_pos_of_posDef hM hne, (mem_tractableNormalSubmodule_iff.mp
      (hdiff ▸ (tractableNormalSubmodule A M X).sub_mem hQ hN)) _
        ((IndefiniteStiefel.tangentSpaceSubmodule A X).sub_mem hZ hP)]
  exact ⟨hZP, add_left_cancel (hZP ▸ hadd |>.trans hPQ.symm)⟩

/-- Orthogonal direct-sum decomposition
$\mathbb{R}^{n \times k} = T_X \mathrm{iSt}_{A, J}(k, n) \oplus^{\perp_{\mathrm{g}_{\mathbf{M}}}}
T_X \mathrm{iSt}_{A, J}(k, n)^{\perp_{\mathrm{g}_{\mathbf{M}}}}$. -/
theorem isCompl_tangentSpaceSubmodule_tractableNormalSubmodule {n k : ℕ}
    {A M : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) :
    IsCompl (IndefiniteStiefel.tangentSpaceSubmodule A X) (tractableNormalSubmodule A M X) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun W ⟨hWT, hWN⟩ ↦ by
    by_contra hW0
    linarith [tractableInner_pos_of_posDef hM hW0, (mem_tractableNormalSubmodule_iff.mp hWN) W hWT],
    codisjoint_iff.mpr <| eq_top_iff.mpr fun Y _ ↦ Submodule.mem_sup.mpr
      ⟨_, tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX hM Y,
        _, tractableNormalProj_mem_tractableNormalSubmodule hA hAdet hJ2 hX hM Y,
        tractableTangentProj_add_tractableNormalProj A M X Y⟩⟩

/-- Explicit parameterization of the normal space:
$N \in T_X \mathrm{iSt}_{A, J}(k, n)^{\perp_{\mathrm{g}_{\mathbf{M}}}} \iff
\exists U \in \mathrm{Sym}(k), \; N = \mathbf{M}^{-1} A X U$. -/
theorem mem_tractableNormalSubmodule_iff_exists_symm {n k : ℕ}
    {A M : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (N : Matrix (Fin n) (Fin k) ℝ) :
    N ∈ tractableNormalSubmodule A M X ↔
      ∃ U : Matrix (Fin k) (Fin k) ℝ, U.IsSymm ∧ N = M⁻¹ * A * X * U := by
  refine ⟨fun hN ↦ ⟨tractableMultiplier A M X N, isSymm_tractableMultiplier hA hAdet hJ2 hX hM N,
    ?_⟩, by rintro ⟨U, hU, rfl⟩; exact inv_mul_mul_mem_tractableNormalSubmodule hA hM X hU⟩
  simpa [tractableNormalProj_def] using
    (eq_tractableTangentProj_and_tractableNormalProj_of_add_eq hA hAdet hJ2 hX hM
      (IndefiniteStiefel.tangentSpaceSubmodule A X).zero_mem hN (zero_add N)).2

theorem tractableTangentProj_eq_self_of_mem {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) : tractableTangentProj A M X Z = Z :=
  ((eq_tractableTangentProj_and_tractableNormalProj_of_add_eq hA hAdet hJ2 hX hM hZ
    (tractableNormalSubmodule A M X).zero_mem (add_zero Z)).1).symm

theorem tractableTangentProj_idempotent {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A M X (tractableTangentProj A M X Y) = tractableTangentProj A M X Y :=
  tractableTangentProj_eq_self_of_mem hA hAdet hJ2 hX hM
    (tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX hM Y)

/-- Inner-product compatibility: $\langle Z, \mathscr{P}_X(Y) \rangle_{\mathbf{M}} =
\langle Z, Y \rangle_{\mathbf{M}}$ for all $Z \in T_X \mathrm{iSt}_{A, J}(k, n)$. -/
theorem tractableInner_tangentProj_right {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) {Z Y : Matrix (Fin n) (Fin k) ℝ}
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) :
    tractableInner M Z (tractableTangentProj A M X Y) = tractableInner M Z Y := by
  have horth : tractableInner M Z (tractableNormalProj A M X Y) = 0 := by
    rw [tractableInner_symm (posDef_isSymm hM)]
    exact (mem_tractableNormalSubmodule_iff.mp
      (tractableNormalProj_mem_tractableNormalSubmodule hA hAdet hJ2 hX hM Y)) Z hZ
  conv_rhs => rw [← tractableTangentProj_add_tractableNormalProj A M X Y]
  rw [tractableInner_add_right, horth, add_zero]

/-- Self-adjointness of `tractableTangentProj A M X` under `tractableInner M`. -/
theorem tractableInner_tangentProj_selfAdjoint {n k : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M.PosDef) (Y₁ Y₂ : Matrix (Fin n) (Fin k) ℝ) : tractableInner M
      (tractableTangentProj A M X Y₁) Y₂ = tractableInner M Y₁ (tractableTangentProj A M X Y₂) := by
  rw [← tractableInner_tangentProj_right hA hAdet hJ2 hX hM (Y := Y₂)
      (tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX hM Y₁),
    tractableInner_symm (posDef_isSymm hM) (tractableTangentProj A M X Y₁),
    tractableInner_tangentProj_right hA hAdet hJ2 hX hM (Y := Y₁)
      (tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX hM Y₂),
    tractableInner_symm (posDef_isSymm hM) _ Y₁]

/-- Continuous linear map sending $P \in \mathbb{R}^{n \times n}$ to $(Z_1, Z_2) \mapsto
\mathrm{tr}(Z_1^\top P Z_2)$. -/
noncomputable def tractableBilinCLM (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    (Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin n) (Fin k) ℝ →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P ↦ LinearMap.toContinuousBilinearMap
        { toFun := fun Z₁ ↦
            { toFun := fun Z₂ ↦ tractableInner P Z₁ Z₂
              map_add' := fun _ _ ↦ tractableInner_add_right P _ _ _
              map_smul' := fun _ _ ↦ tractableInner_smul_right P _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ tractableInner_add_left P _ _ _
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ tractableInner_smul_left P _ _ _ }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [tractableInner_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [tractableInner_def, Matrix.mul_smul, Matrix.smul_mul] }

@[simp] theorem tractableBilinCLM_apply {n k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    tractableBilinCLM n k P Z₁ Z₂ = tractableInner P Z₁ Z₂ := rfl

/-- The $C^m$ tractable Riemannian metric on `IndefiniteStiefelManifold A J` induced by a $C^m$
symmetric positive-definite matrix field $X \mapsto \mathbf{M}_X \in \mathrm{SPD}(n)$. -/
noncomputable def tractableRiemannianMetric {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (M : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin n) ℝ)
    {m : ℕ∞ω} (hm : m ≤ ∞) (hM_smooth : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) m M) (hM_pos : ∀ X, (M X).PosDef) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :=
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  let F := Matrix (Fin n) (Fin k) ℝ; let IF := 𝓘(ℝ, F)
  let ι : IndefiniteStiefel.IndefiniteStiefelManifold A J → F := Subtype.val
  have hι_emb := IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := n) (k := k) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)
  have hm1 : m + 1 ≤ ∞ := by cases m with
    | top => exact absurd hm (not_le_of_gt (WithTop.coe_lt_top (⊤ : ℕ∞)))
    | coe a => exact_mod_cast (le_top : (a : ℕ∞) + 1 ≤ ⊤)
  let b : ∀ X, TangentSpace IF (ι X) →L[ℝ] TangentSpace IF (ι X) →L[ℝ] ℝ :=
    fun X ↦ tractableBilinCLM n k (M X)
  let g_inner : ∀ X, TangentSpace I X →L[ℝ] TangentSpace I X →L[ℝ] ℝ :=
    fun X ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I IF ι X)).comp ((b X).comp (mfderiv I IF ι X))
  have hg_pos : ∀ X (v : TangentSpace I X), v ≠ 0 → 0 < g_inner X v v := fun X v hv ↦
    tractableInner_pos_of_posDef (hM_pos X) fun h0 ↦
      hv (hι_emb.isImmersion.mfderiv_injective (by simp : (∞ : ℕ∞ω) ≠ 0) X
        (by rw [ContinuousLinearMap.map_zero]; exact h0))
  { inner := g_inner
    symm := fun X v w ↦ tractableInner_symm (by simpa [Matrix.IsSymm, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using (hM_pos X).isHermitian) _ _
    pos := hg_pos
    isVonNBounded := fun X ↦ by
      let _ : NormedAddCommGroup (TangentSpace I X) := inferInstanceAs
        (NormedAddCommGroup (Fin (n * k - k * (k + 1) / 2) → ℝ))
      let _ : NormedSpace ℝ (TangentSpace I X) := inferInstanceAs
        (NormedSpace ℝ (Fin (n * k - k * (k + 1) / 2) → ℝ))
      let _ : FiniteDimensional ℝ (TangentSpace I X) := inferInstanceAs
        (FiniteDimensional ℝ (Fin (n * k - k * (k + 1) / 2) → ℝ))
      exact ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (g_inner X) (hg_pos X)
    contMDiff := fun X₀ ↦ by
      refine Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
        (I := I) (J := IF) (f := ι) (b := b) (L := mfderiv I IF ι) ?_
        (((hι_emb.contMDiff.of_le hm1) X₀).mfderiv_const le_rfl)
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨((hι_emb.contMDiff.of_le hm1) X₀).of_le le_self_add, ?_⟩
      rw [show (fun X ↦ (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
            (fun y : F ↦ TangentSpace IF y →L[ℝ] TangentSpace IF y →L[ℝ] ℝ)
            (ι X₀) ⟨ι X, b X⟩).2) = fun X ↦ tractableBilinCLM n k (M X) by
        funext X; ext v w
        rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := ι X₀) (x := ι X) (by simp)]
        have hcc (u : F) : tangentCoordChange IF (ι X₀) (ι X) (ι X) u = u := by
          simp [IF, tangentCoordChange]
        change (b X) ((tangentCoordChange IF (ι X₀) (ι X) (ι X)) v)
            ((tangentCoordChange IF (ι X₀) (ι X) (ι X)) w) = _
        rw [hcc v, hcc w]; rfl]
      exact (tractableBilinCLM n k).contDiff.contMDiff.contMDiffAt.comp X₀ (hM_smooth X₀) }

/-- Inner-product evaluation formula for `tractableRiemannianMetric`. -/
@[simp, grind =] theorem tractableRiemannianMetric_inner {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (M : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin n) ℝ)
    {m : ℕ∞ω} (hm : m ≤ ∞) (hM_smooth : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) m M) (hM_pos : ∀ X, (M X).PosDef)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v w : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    (tractableRiemannianMetric A J M hm hM_smooth hM_pos).inner X v w = tractableInner (M X)
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) (Subtype.val :
        IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v)
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) (Subtype.val :
        IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X w) := by
  change (tractableBilinCLM n k (M X)) (mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) Subtype.val X v)
    (mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
      Subtype.val X w) = _
  rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]; rfl

/-- Explicit Lyapunov formula for the Riemannian gradient $\mathrm{grad}_{\mathbf{M}_X} f(X) =
\mathbf{M}_X^{-1} \nabla \bar{f}(X) - \mathbf{M}_X^{-1} A X U_{\bar{f}}$. -/
noncomputable def tractableGrad {n k : ℕ} (A M_X : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    Matrix (Fin n) (Fin k) ℝ := tractableTangentProj A M_X X (M_X⁻¹ * gradient fbar X)
theorem tractableGrad_def {n k : ℕ} (A M_X : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    tractableGrad A M_X X fbar = M_X⁻¹ * gradient fbar X -
      M_X⁻¹ * A * X * tractableMultiplier A M_X X (M_X⁻¹ * gradient fbar X) := rfl

theorem tractableGrad_multiplier_lyapunov_eq {n k : ℕ}
    {A M_X : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hM : M_X.PosDef) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    (Xᵀ * A * M_X⁻¹ * A * X) * tractableMultiplier A M_X X (M_X⁻¹ * gradient fbar X) +
      tractableMultiplier A M_X X (M_X⁻¹ * gradient fbar X) * (Xᵀ * A * M_X⁻¹ * A * X) =
      (2 : ℝ) • Matrix.symPart (Xᵀ * A * M_X⁻¹ * gradient fbar X) := by
  simpa only [tractableCoeff_def, Matrix.mul_assoc] using
    tractableMultiplier_lyapunov_eq hA hAdet hJ2 hX hM (M_X⁻¹ * gradient fbar X)

private lemma fderiv_eq_frobenius_inner_gradient {n k : ℕ}
    (f : Matrix (Fin n) (Fin k) ℝ → ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    fderiv ℝ f X Z = ⟪gradient f X, Z⟫_ℝ := by
  let instN : NormedAddCommGroup (Matrix (Fin n) (Fin k) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let instI : InnerProductSpace ℝ (Matrix (Fin n) (Fin k) ℝ) := Matrix.frobeniusInnerProductSpace
  have hmod : instI.toNormedSpace.toModule = Matrix.module := by
    refine Module.ext (funext fun r ↦ funext fun A ↦
      @ext_inner_right ℝ (Matrix (Fin n) (Fin k) ℝ) _ _ instI _ _ fun B ↦ ?_)
    have h0 := @inner_smul_left ℝ _ _ instN.toSeminormedAddCommGroup instI A B r
    rw [starRingEnd_apply, star_trivial] at h0
    refine h0.trans ?_; change r * ⟪A, B⟫_ℝ = ⟪r • A, B⟫_ℝ
    rw [Matrix.frobenius_inner_smul_left]; simp
  change (@fderiv ℝ _ _ instN.toAddCommGroup Matrix.module
    instN.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f X) Z = _
  rw [← hmod]; exact (inner_gradient_left (𝕜 := ℝ) (F := Matrix (Fin n) (Fin k) ℝ)
    (f := f) (x := X) (y := Z)).symm

/-- Equivalence between `TauCeti.Manifold.mgradient` on `TauCeti.WithMetric` and `tractableGrad`. -/
theorem mvfderiv_coe_mgradient_tractableRiemannianMetric {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] (hAdet : IsUnit A.det)
    (M : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin n) ℝ)
    {m : ℕ∞ω} (hm : m ≤ ∞) (hM_smooth : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) m M) (hM_pos : ∀ X, (M X).PosDef)
    (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (hfbar : DifferentiableAt ℝ fbar X.1) :
    let gM := tractableRiemannianMetric A J M hm hM_smooth hM_pos
    let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    mvfderiv I (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric gM X) (TauCeti.Manifold.mgradient I
        (fbar ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gM X)) = tractableGrad A (M X) X.1 fbar := by
  intro gM I
  let _ : IsManifold I 1 (TauCeti.WithMetric gM) := IsManifold.of_le (n := ∞) (by simp)
  let p := TauCeti.WithMetric.toWithMetric gM X
  let φ : TauCeti.WithMetric gM → Matrix (Fin n) (Fin k) ℝ := Subtype.val ∘
    TauCeti.WithMetric.ofWithMetric
  let v_grad := TauCeti.Manifold.mgradient I (fbar ∘ φ) p
  let G : Matrix (Fin n) (Fin k) ℝ := mvfderiv I φ p v_grad
  change G = tractableGrad A (M X) X.1 fbar
  have hφ_md : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) φ p :=
    (((IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold (n := n) (k := k)
      Fact.out Fact.out Fact.out).contMDiff X).mdifferentiableAt
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).comp p
      ((TauCeti.WithMetric.contMDiff_ofWithMetric p).mdifferentiableAt
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
  have hdiff_norm : (M X)⁻¹ * gradient fbar X.1 - G ∈ tractableNormalSubmodule A (M X) X.1 := by
    rw [mem_tractableNormalSubmodule_iff]; intro Z hZ
    obtain ⟨w₀, hw₀⟩ := (mem_tangentSpaceSubmodule_iff_mem_range_mvfderiv X Z).mp hZ
    simp only [ContinuousLinearMap.coe_coe] at hw₀
    let w : TangentSpace I p := mfderiv I I (TauCeti.WithMetric.toWithMetric gM) X w₀
    have hw_eq : mvfderiv I φ p w = Z := by
      rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply Subtype.val p w,
        TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hw₀]
    rw [tractableInner_sub_left, show tractableInner (M X) G Z = inner ℝ v_grad w by
      rw [TauCeti.WithMetric.inner_def, tractableRiemannianMetric_inner,
        ← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply Subtype.val p v_grad,
        ← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply Subtype.val p w, hw_eq],
      show inner ℝ v_grad w = fderiv ℝ fbar X.1 Z by
        change inner ℝ (TauCeti.Manifold.mgradient I (fbar ∘ φ) p) w = fderiv ℝ fbar X.1 Z
        rw [TauCeti.Manifold.inner_mgradient,
          TauCeti.mvfderiv_comp_apply_of_differentiableAt (by simpa [φ, p] using hfbar) hφ_md w,
          hw_eq]; rfl,
      show fderiv ℝ fbar X.1 Z = tractableInner (M X) ((M X)⁻¹ * gradient fbar X.1) Z by
        rw [fderiv_eq_frobenius_inner_gradient, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial, tractableInner_def]
        congr 1; rw [show (gradient fbar X.1)ᵀ * Z = ((M X)⁻¹ * gradient fbar X.1)ᵀ * M X * Z by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, (posDef_isSymm (hM_pos X)).eq,
            Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (M X)⁻¹, Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pos X).isUnit), Matrix.one_mul]], sub_self]
  exact (eq_tractableTangentProj_and_tractableNormalProj_of_add_eq Fact.out hAdet Fact.out X.2
    (hM_pos X) ((mem_tangentSpaceSubmodule_iff_mem_range_mvfderiv X G).mpr
      ⟨mfderiv I I TauCeti.WithMetric.ofWithMetric p v_grad,
        (TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply Subtype.val p v_grad).symm⟩)
    hdiff_norm (by simp)).1
end TractableMetric
/-! ### 5. Concrete Non-Degenerate Witnesses -/
section Witnesses

private lemma minkowski32_J_sq :
    Matrix.diagonal (![1, -1] : Fin 2 → ℝ) * Matrix.diagonal ![1, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma minkowski32_isIndefiniteStiefel :
    IndefiniteStiefel.IsIndefiniteStiefel (Matrix.diagonal ![1, -1, 1])
      (Matrix.diagonal ![1, -1]) !![1, 0; 0, 1; 0, 0] := by
  rw [IndefiniteStiefel.isIndefiniteStiefel_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-degenerate witness on $\mathrm{iSt}_{A, J}(2, 3)$ with $A = \mathrm{diag}(1, -1, 1)$ and
$J = \mathrm{diag}(1, -1)$. -/
theorem minkowskiThreeTwo_preliminaries_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let Xperp : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 3]
    let Y : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 0, 1; 3, 4]
    IndefiniteStiefel.IsIndefiniteStiefel A J X ∧ Function.Injective Xperp.mulVec ∧
      Xᵀ * Xperp = 0 ∧
      1 = X * J * Xᵀ * A + A⁻¹ * Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ ∧
      tractableTangentProj A M X Y ∈ IndefiniteStiefel.tangentSpaceSubmodule A X ∧
      tractableNormalProj A M X Y ∈ tractableNormalSubmodule A M X := by
  intro A J X Xperp M Y
  have hAdet : IsUnit A.det := by
    dsimp only [A]; rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hXperp_inj : Function.Injective Xperp.mulVec := fun u v huv ↦ by
    ext i; fin_cases i; simpa [Xperp, Matrix.mulVec, dotProduct] using congr_fun huv 2
  have hXperp_orth : Xᵀ * Xperp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Xperp, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨minkowski32_isIndefiniteStiefel, hXperp_inj, hXperp_orth,
    one_eq_complement_proj_add (Matrix.isSymm_diagonal _) hAdet minkowski32_J_sq
      minkowski32_isIndefiniteStiefel hXperp_inj hXperp_orth,
    tractableTangentProj_mem_tangentSpaceSubmodule (Matrix.isSymm_diagonal _) hAdet
      minkowski32_J_sq minkowski32_isIndefiniteStiefel
      (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num) Y,
    tractableNormalProj_mem_tractableNormalSubmodule (Matrix.isSymm_diagonal _) hAdet
      minkowski32_J_sq minkowski32_isIndefiniteStiefel
      (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num) Y⟩

/-- Unboundedness witness for $\mathrm{iSt}_{\mathrm{diag}(1,-1,1), \mathrm{diag}(1,-1)}(2, 3)$
in $\mathbb{R}^{3 \times 2}$. -/
theorem minkowskiThreeTwo_not_isBounded :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    ¬ Bornology.IsBounded (IndefiniteStiefel.indefiniteStiefelSet A J) := by
  intro A J
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hAq : A.toQuadraticForm' =
      QuadraticMap.weightedSumSquares ℝ (![1, -1, 1] : Fin 3 → ℝ) := by
    ext y; simp [A, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
      QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  refine not_isBounded_indefiniteStiefelSet hA (Matrix.isSymm_diagonal _) minkowski32_J_sq
    (by decide) ?_ ?_ ⟨_, minkowski32_isIndefiniteStiefel⟩
  · rw [← IndefiniteStiefel.sigPos_toQuadraticForm'_eq_posInertia hA, hAq,
      QuadraticForm.sigPos_weightedSumSquares, Set.ncard_pos]; exact ⟨0, by norm_num⟩
  · rw [← IndefiniteStiefel.sigNeg_toQuadraticForm'_eq_negInertia hA, hAq,
      QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_pos]; exact ⟨1, by norm_num⟩

end Witnesses
end Papers.arxiv_2509_16113
end
