module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Yuji Nakatsukasa,
   "Randomized flexible Krylov methods for $\ell_p$ regularization", arXiv:2510.11237v1,
   https://arxiv.org/abs/2510.11237v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11237.Defs
public import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.RCLike.Basic

/-!
# Randomized Flexible Krylov Subspaces for $\ell_p$ Regularization

Formalization of Section 5 of Malena Sabaté Landman and Yuji Nakatsukasa,
*Randomized flexible Krylov methods for $\ell_p$ regularization* (`arXiv:2510.11237`), covering:

- Flexible Golub–Kahan (FGK), flexible Arnoldi (FA), and $\ell$-truncated flexible Krylov
  factorizations and nested solution subspaces (`eq:flex_exp`, `truncatedGKB`).
- The sketch-and-solve flexible Krylov objective, QR reduction (`eq:R1R2`), and Algorithm 4
  (`alg:sketch-flex`, `sketch_and_solve`).
- Proposition 1 (`eq:mono_cond`): sufficient relative decrease in the sketched functional implies
  monotonicity and nonnegativity of the smoothed objective $f^{p,\tau}$, proved under both
  squared-norm subspace embeddings (`Matrix.IsSubspaceEmbedding`) and linear-norm subspace
  embeddings (`IsNormSubspaceEmbedding`).
- Efficient sketching commutation for diagonal weight matrices (`eq:trick`), instantiated for
  injective leverage-score row sampling (`leverageSamplingMatrix`).
- Projected general-form Tikhonov regularization (`eq:genTik`), projected GCV (`eq:proj_GCV`), and
  weighted GCV ($G^\omega_k$).
- Sketch-to-precondition for flexible Krylov subspaces (`eqn:CandD`, `prec_flex`), Algorithm 5
  (`alg:sketch-prec-flex`), and Proposition 2 (`prop2`): unconditional monotonicity of
  $f^{p,\tau}$ along nested subspaces.

## Main declarations

- `Papers.«arxiv-2510.11237».IsFlexibleKrylovFactorization`: unified flexible Krylov relation
  $\mathbf{A}\mathbf{\Psi}^{-1}\mathbf{Z}_k = \mathbf{U}_{k+1}\mathbf{H}_{k+1,k}$.
- `Papers.«arxiv-2510.11237».flexibleBasisMatrix` and
  `Papers.«arxiv-2510.11237».flexibleBasisMatrix_const_precond`: iteration-dependent
  preconditioned basis matrix $\mathbf{Z}_k = [\mathbf{W}_1^{-1}\mathbf{v}_1,\dots,
  \mathbf{W}_k^{-1}\mathbf{v}_k]$ and its constant-preconditioner factorization.
- `Papers.«arxiv-2510.11237».colSpace` and `Papers.«arxiv-2510.11237».colSpace_prefix_le`:
  column-space nesting $\mathcal{R}(\mathbf{Z}_{k-1}) \subseteq \mathcal{R}(\mathbf{Z}_k)$.
- `Papers.«arxiv-2510.11237».sketchedMajorant`,
  `Papers.«arxiv-2510.11237».sketchedMajorant_qr_reduction`, and
  `Papers.«arxiv-2510.11237».sketchAndSolveFlexStep`: sketched functional, QR reduction, and
  Algorithm 4.
- `Papers.«arxiv-2510.11237».sketchedMajorant_distortion_bounds`,
  `Papers.«arxiv-2510.11237».proposition1_sketch_and_solve_monotone`, and
  `Papers.«arxiv-2510.11237».proposition1_norm_embedding_monotone`: Proposition 1.
- `Papers.«arxiv-2510.11237».row_commutation_iff_proj` and
  `Papers.«arxiv-2510.11237».leverageSampling_commutes_diagonal`: sketching commutation.
- `Papers.«arxiv-2510.11237».projectedGenTikhonovSol`,
  `Papers.«arxiv-2510.11237».projected_gcv_residual_sq_eq`,
  `Papers.«arxiv-2510.11237».projectedGcvFunctional`, and
  `Papers.«arxiv-2510.11237».projectedWeightedGcvFunctional`: projected Tikhonov and (W)GCV.
- `Papers.«arxiv-2510.11237».exists_cholesky_flex_precond`,
  `Papers.«arxiv-2510.11237».sketchToPrecondFlexStep`, and
  `Papers.«arxiv-2510.11237».proposition2_sketch_to_precondition_monotone`: Algorithm 5 and
  Proposition 2.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2510.11237`), Section 5 (`flex_gk_A`, `flex_exp`, `eq:flex_opt`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 5.1 (`truncatedGKB`,
  `eq:min_sketch_about_to_project`, `eq:R1R2`, `sketch_and_solve`, `alg:sketch-flex`,
  `eq:mono_cond`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 5.1.1 (`eq:trick`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 5.1.2 (`eq:genTik`, `eq:proj_GCV`, `G^\omega_k`).
- `main_arxiv.tex` (`arXiv:2510.11237`), Section 5.2 (`eqn:CandD`, `prec_flex`,
  `alg:sketch-prec-flex`, `prop2`).
-/

public section

open scoped ComplexOrder Matrix InnerProductSpace

namespace Papers.arxiv_2510_11237

/-! ### Private Scalar and Quadratic Majorization Helpers -/

section MajorizationHelpers

private lemma scalar_rpow_half_majorize {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 / p) * a ^ (p / 2) ≤ (2 / p) * b ^ (p / 2) + b ^ ((p - 2) / 2) * (a - b) := by
  obtain ⟨hp0, hp2⟩ := hp
  set q : ℝ := p / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  set t : ℝ := a / b
  have ht0 : 0 ≤ t := div_nonneg ha.le hb.le
  have ht_ineq : t ^ q ≤ 1 + q * (t - 1) := by
    rcases eq_or_lt_of_le hq1 with hq_eq | hq_lt
    · rw [hq_eq, Real.rpow_one]; linarith
    · have h1q : 0 ≤ 1 - q := by linarith
      have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le h1q ht0 zero_le_one (by ring)
      rw [Real.one_rpow, mul_one] at hgm; linarith
  have hbq_pos : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hscale : (b ^ q / q) * (t ^ q) ≤ (b ^ q / q) * (1 + q * (t - 1)) :=
    mul_le_mul_of_nonneg_left ht_ineq (div_nonneg hbq_pos.le hq0.le)
  have hbq_ne : b ^ q ≠ 0 := hbq_pos.ne'
  have hq_ne : q ≠ 0 := hq0.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  have hinv : (2 / p) = 1 / q := by dsimp [q]; field_simp
  have hlhs : (b ^ q / q) * (t ^ q) = (2 / p) * a ^ (p / 2) := by
    rw [Real.div_rpow ha.le hb.le q]
    have haq : a ^ q = a ^ (p / 2) := rfl
    rw [hinv, haq]; field_simp
  have hrhs : (b ^ q / q) * (1 + q * (t - 1)) =
      (2 / p) * b ^ (p / 2) + b ^ ((p - 2) / 2) * (a - b) := by
    have hexp : (p - 2) / 2 = q - 1 := by dsimp [q]; ring
    rw [hinv, hexp, Real.rpow_sub_one hb_ne q]; dsimp [t]; field_simp; ring
  linarith

private lemma smoothedObjective_le_quadraticMajorant {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {p τ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ x : EuclideanSpace ℝ n) :
    smoothedObjective p τ A b Ψ lam x ≤ quadraticMajorant p τ A b Ψ lam x₀ x := by
  rw [smoothedObjective_def, quadraticMajorant_def, quadraticMajorantConst_def,
    norm_smoothWeights_toEuclideanLin_sq, norm_smoothWeights_toEuclideanLin_sq]
  have hfactor :
      (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) =
        lam * ∑ i : k, (2 / p) * (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs_eq :
      lam * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
        ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
      ((2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
        lam * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
          ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2) =
        lam * ∑ i : k,
          ((2 / p) * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) +
            (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
              ((((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) -
                (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2))) := by
    calc
      _ = ∑ i : k, (lam * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
            ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
          ((2 * lam / p) * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
            lam * (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
              ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2)) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum :
      (2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) ≤
        lam * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
          ((Ψ.toEuclideanLin x).ofLp i) ^ 2 +
        ((2 * lam / p) * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ (p / 2) -
          lam * ∑ i : k, (((Ψ.toEuclideanLin x₀).ofLp i) ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
            ((Ψ.toEuclideanLin x₀).ofLp i) ^ 2) := by
    rw [hfactor, hrhs_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hlam
    exact scalar_rpow_half_majorize hp
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hτ))
  linarith

end MajorizationHelpers

/-! ### Flexible Krylov Factorizations and Nested Solution Subspaces -/

section FlexibleSubspaces

/-- Unified flexible Krylov factorization relation `A * ΨInv * Z = U * H` covering flexible
Golub–Kahan (FGK), flexible Arnoldi (FA), and their `ℓ`-truncated counterparts
(`eq:flex_exp` and Section 5.1). -/
def IsFlexibleKrylovFactorization {m n k r q : Type*}
    [Fintype n] [Fintype k] [Fintype q]
    (A : Matrix m n ℝ) (ΨInv : Matrix n k ℝ) (Z : Matrix k r ℝ)
    (U : Matrix m q ℝ) (H : Matrix q r ℝ) : Prop :=
  A * ΨInv * Z = U * H

/-- Simplification characterization of `IsFlexibleKrylovFactorization`. -/
@[simp, grind =]
theorem isFlexibleKrylovFactorization_iff {m n k r q : Type*}
    [Fintype n] [Fintype k] [Fintype q]
    {A : Matrix m n ℝ} {ΨInv : Matrix n k ℝ} {Z : Matrix k r ℝ}
    {U : Matrix m q ℝ} {H : Matrix q r ℝ} :
    IsFlexibleKrylovFactorization A ΨInv Z U H ↔ A * ΨInv * Z = U * H :=
  Iff.rfl

/-- Action of a flexible Krylov factorization on coefficient vectors `y`. -/
theorem IsFlexibleKrylovFactorization.toEuclideanLin_eq {m n k r q : Type*}
    [Fintype n] [Fintype k] [Fintype r] [DecidableEq r] [Fintype q]
    {A : Matrix m n ℝ} {ΨInv : Matrix n k ℝ} {Z : Matrix k r ℝ}
    {U : Matrix m q ℝ} {H : Matrix q r ℝ}
    (h : IsFlexibleKrylovFactorization A ΨInv Z U H) (y : EuclideanSpace ℝ r) :
    (A * ΨInv * Z).toEuclideanLin y = (U * H).toEuclideanLin y := by
  rw [isFlexibleKrylovFactorization_iff] at h; rw [h]

/-- The flexible Krylov basis matrix `Z_r = [W_1⁻¹ v_1, ..., W_r⁻¹ v_r]` whose `j`-th column is
`(WInv j) (v j)` (`eq:flex_exp` and Section 5.1). -/
noncomputable def flexibleBasisMatrix {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (WInv : Fin r → Matrix n n ℝ) (v : Fin r → EuclideanSpace ℝ n) : Matrix n (Fin r) ℝ :=
  Matrix.of fun i j ↦ ((WInv j).toEuclideanLin (v j)).ofLp i

/-- Definitional unfolding of `flexibleBasisMatrix`. -/
theorem flexibleBasisMatrix_def {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (WInv : Fin r → Matrix n n ℝ) (v : Fin r → EuclideanSpace ℝ n) :
    flexibleBasisMatrix WInv v =
      Matrix.of fun i j ↦ ((WInv j).toEuclideanLin (v j)).ofLp i := by rfl

/-- Entrywise evaluation of `flexibleBasisMatrix`. -/
@[simp]
theorem flexibleBasisMatrix_apply {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (WInv : Fin r → Matrix n n ℝ) (v : Fin r → EuclideanSpace ℝ n) (i : n) (j : Fin r) :
    flexibleBasisMatrix WInv v i j = ((WInv j).toEuclideanLin (v j)).ofLp i := by rfl

/-- When the preconditioner is fixed across iterations (`∀ j, WInv j = W0Inv`), the flexible basis
matrix factors as `Z_r = W0Inv * V_r` (Section 5, line 276). -/
theorem flexibleBasisMatrix_const_precond {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    {WInv : Fin r → Matrix n n ℝ} {W0Inv : Matrix n n ℝ} (hW : ∀ j, WInv j = W0Inv)
    (v : Fin r → EuclideanSpace ℝ n) :
    flexibleBasisMatrix WInv v = W0Inv * Matrix.of (fun i j ↦ (v j).ofLp i) := by
  ext i j
  rw [flexibleBasisMatrix_apply, hW j, Matrix.mul_apply]
  change (W0Inv *ᵥ (v j).ofLp) i = _
  simp [Matrix.mulVec, dotProduct]

/-- Column space `R(Z)` of a matrix `Z : Matrix n (Fin r) ℝ` in `EuclideanSpace ℝ n`. -/
noncomputable def colSpace {n : Type*} {r : ℕ}
    (Z : Matrix n (Fin r) ℝ) : Submodule ℝ (EuclideanSpace ℝ n) :=
  LinearMap.range Z.toEuclideanLin

/-- Definitional unfolding of `colSpace`. -/
theorem colSpace_def {n : Type*} {r : ℕ}
    (Z : Matrix n (Fin r) ℝ) : colSpace Z = LinearMap.range Z.toEuclideanLin := by rfl

private noncomputable def padRightFin {k r : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j : Fin r ↦ if hj : (j : ℕ) < k then y.ofLp ⟨j, hj⟩ else 0

private lemma submatrix_castLE_toEuclideanLin_eq_padRightFin {n : Type*} {k r : ℕ} (hkr : k ≤ r)
    (Z : Matrix n (Fin r) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    (Z.submatrix id (Fin.castLE hkr)).toEuclideanLin y = Z.toEuclideanLin (padRightFin y) := by
  ext i
  change ((Z.submatrix id (Fin.castLE hkr)) *ᵥ y.ofLp) i = (Z *ᵥ (padRightFin y).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, padRightFin]
  symm
  calc
    ∑ j : Fin r, Z i j * (if hj : (j : ℕ) < k then y.ofLp ⟨j, hj⟩ else 0)
        = ∑ j ∈ Finset.univ.image (Fin.castLE hkr),
            Z i j * (if hj : (j : ℕ) < k then y.ofLp ⟨j, hj⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
          have hnot_lt : ¬ (j : ℕ) < k := fun hlt ↦
            hj_not (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
          split_ifs; ring
    _ = ∑ l : Fin k, Z i (Fin.castLE hkr l) * y.ofLp l := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hkr h)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hj
          · rfl
          · exact (hj l.2).elim

/-- Nested column spaces `R(Z_{k}) ⊆ R(Z_r)` for `k ≤ r` (`eq:sketch_bounds` and `prop2`). -/
theorem colSpace_prefix_le {n : Type*} {k r : ℕ}
    (hkr : k ≤ r) (Z : Matrix n (Fin r) ℝ) :
    colSpace (Z.submatrix id (Fin.castLE hkr)) ≤ colSpace Z := by
  rintro x ⟨y, rfl⟩
  exact ⟨padRightFin y, (submatrix_castLE_toEuclideanLin_eq_padRightFin hkr Z y).symm⟩

end FlexibleSubspaces

/-! ### Sketch-and-Solve Projected Functional, QR Reduction, and Algorithm 4 -/

section SketchAndSolve

/-- The sketched quadratic majorant functional
`Qhat_k^{p,τ}(x) = ‖S₁ (A x - b)‖₂² + lam * ‖S₂ W^{p,τ}(Ψ x₀) Ψ x‖₂²`
from Section 5.1.1 (`eq:sketch_bounds`). -/
noncomputable def sketchedMajorant {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖(S₁ * A).toEuclideanLin x - S₁.toEuclideanLin b‖ ^ 2 +
    lam * ‖(S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x‖ ^ 2

/-- Definitional unfolding of `sketchedMajorant`. -/
theorem sketchedMajorant_def {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ)
    (x : EuclideanSpace ℝ n) :
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x =
      ‖(S₁ * A).toEuclideanLin x - S₁.toEuclideanLin b‖ ^ 2 +
        lam * ‖(S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x‖ ^ 2 := by
  rfl

/-- Rewriting `sketchedMajorant` in terms of `S₁ (A x - b)` and `S₂ (W_k Ψ x)`. -/
theorem sketchedMajorant_eq_apply_sub {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n) (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ)
    (x : EuclideanSpace ℝ n) :
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x =
      ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin
          ((smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x)‖ ^ 2 := by
  rw [sketchedMajorant_def, map_sub, Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
    Matrix.mul_toEuclideanLin_apply]

private lemma orth_proj_norm_sq_sub {s q : Type*}
    [Fintype s] [DecidableEq s] [Fintype q] [DecidableEq q]
    {Q : Matrix s q ℝ} (hQ : Qᵀ * Q = 1) (u : EuclideanSpace ℝ q) (w : EuclideanSpace ℝ s) :
    ‖Q.toEuclideanLin u - w‖ ^ 2 =
      ‖u - Qᵀ.toEuclideanLin w‖ ^ 2 + ‖((1 : Matrix s s ℝ) - Q * Qᵀ).toEuclideanLin w‖ ^ 2 := by
  have hdecomp : Q.toEuclideanLin u - w =
      Q.toEuclideanLin (u - Qᵀ.toEuclideanLin w) -
        ((1 : Matrix s s ℝ) - Q * Qᵀ).toEuclideanLin w := by
    simp only [map_sub, LinearMap.sub_apply, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    abel
  have horth : ⟪Q.toEuclideanLin (u - Qᵀ.toEuclideanLin w),
      -((1 : Matrix s s ℝ) - Q * Qᵀ).toEuclideanLin w⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      ← Matrix.mul_toEuclideanLin_apply]
    have hzero : Qᵀ * ((1 : Matrix s s ℝ) - Q * Qᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
    rw [hzero]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hQnorm :
      ‖Q.toEuclideanLin (u - Qᵀ.toEuclideanLin w)‖ ^ 2 = ‖u - Qᵀ.toEuclideanLin w‖ ^ 2 := by
    rw [← Matrix.inner_transpose_mul_self_toEuclideanLin, hQ, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hdecomp, sub_eq_add_neg, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth,
    norm_neg, ← sq, ← sq, hQnorm]

/-- QR reduction of the sketched functional on the subspace `x = ΨInv * ZBar * y`
(`eq:R1R2` and `sketch_and_solve`). -/
theorem sketchedMajorant_qr_reduction {m n k q₁ q₂ s₁ s₂ : Type*} {r : ℕ}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (ΨInv : Matrix n k ℝ) (hΨ : Ψ * ΨInv = 1)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n)
    (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ) (ZBar : Matrix k (Fin r) ℝ)
    (Q₁ : Matrix s₁ q₁ ℝ) (R₁ : Matrix q₁ (Fin r) ℝ)
    (Q₂ : Matrix s₂ q₂ ℝ) (R₂ : Matrix q₂ (Fin r) ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hQR₁ : S₁ * A * ΨInv * ZBar = Q₁ * R₁)
    (hQR₂ : S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * ZBar = Q₂ * R₂)
    (y : EuclideanSpace ℝ (Fin r)) :
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ ((ΨInv * ZBar).toEuclideanLin y) =
      ‖R₁.toEuclideanLin y - (Q₁ᵀ * S₁).toEuclideanLin b‖ ^ 2 +
        lam * ‖R₂.toEuclideanLin y‖ ^ 2 +
        ‖((1 : Matrix s₁ s₁ ℝ) - Q₁ * Q₁ᵀ).toEuclideanLin (S₁.toEuclideanLin b)‖ ^ 2 := by
  rw [sketchedMajorant_def]
  have h1 : (S₁ * A).toEuclideanLin ((ΨInv * ZBar).toEuclideanLin y) =
      Q₁.toEuclideanLin (R₁.toEuclideanLin y) := by
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
      ← Matrix.mul_assoc, hQR₁]
  have h2 : (S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin
      ((ΨInv * ZBar).toEuclideanLin y) = Q₂.toEuclideanLin (R₂.toEuclideanLin y) := by
    have hmat : S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ * (ΨInv * ZBar) = Q₂ * R₂ := by
      calc
        _ = S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * (Ψ * ΨInv) * ZBar := by
          simp only [Matrix.mul_assoc]
        _ = Q₂ * R₂ := by rw [hΨ, Matrix.mul_one]; exact hQR₂
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, hmat]
  have hQ₂norm : ‖Q₂.toEuclideanLin (R₂.toEuclideanLin y)‖ ^ 2 = ‖R₂.toEuclideanLin y‖ ^ 2 := by
    rw [← Matrix.inner_transpose_mul_self_toEuclideanLin, hQ₂, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [h1, h2, orth_proj_norm_sq_sub hQ₁ (R₁.toEuclideanLin y) (S₁.toEuclideanLin b),
    Matrix.mul_toEuclideanLin_apply, hQ₂norm]
  ring

/-- Projected Tikhonov objective `‖R₁ y - rhs‖₂² + lam * ‖R₂ y‖₂²` minimized at each step of
Algorithm 4 (`sketch_and_solve`). -/
noncomputable def projectedSketchedObjective {q₁ q₂ r : Type*}
    [Fintype q₁] [Fintype q₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix q₁ r ℝ) (R₂ : Matrix q₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ q₁) (y : EuclideanSpace ℝ r) : ℝ :=
  ‖R₁.toEuclideanLin y - rhs‖ ^ 2 + lam * ‖R₂.toEuclideanLin y‖ ^ 2

/-- Definitional unfolding of `projectedSketchedObjective`. -/
theorem projectedSketchedObjective_def {q₁ q₂ r : Type*}
    [Fintype q₁] [Fintype q₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix q₁ r ℝ) (R₂ : Matrix q₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ q₁) (y : EuclideanSpace ℝ r) :
    projectedSketchedObjective R₁ R₂ lam rhs y =
      ‖R₁.toEuclideanLin y - rhs‖ ^ 2 + lam * ‖R₂.toEuclideanLin y‖ ^ 2 := by rfl

/-- Exact minimizer `y_k = argmin_y { ‖R₁ y - rhs‖₂² + lam * ‖R₂ y‖₂² }` of the reduced
projected problem (`sketch_and_solve`). -/
noncomputable def sketchAndSolveProjectedSol {q₁ q₂ r : Type*}
    [Fintype q₁] [Fintype q₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix q₁ r ℝ) (R₂ : Matrix q₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ q₁) : EuclideanSpace ℝ r := by
  classical
  exact if h : ∃ yStar : EuclideanSpace ℝ r, ∀ y : EuclideanSpace ℝ r,
      projectedSketchedObjective R₁ R₂ lam rhs yStar ≤
        projectedSketchedObjective R₁ R₂ lam rhs y then
    Classical.choose h
  else
    0

/-- One iteration of the Sketch-and-Solve Flexible Krylov method (Algorithm 4, `alg:sketch-flex`,
and equation `sketch_and_solve`): computes `x_k = ΨInv * ZBar * y_k` where `y_k` minimizes the
QR-reduced projected objective. -/
noncomputable def sketchAndSolveFlexStep {m n k q₁ q₂ s₁ : Type*} {r : ℕ}
    [Fintype m] [DecidableEq m] [Fintype k]
    [Fintype q₁] [Fintype q₂] [Fintype s₁]
    (ΨInv : Matrix n k ℝ) (ZBar : Matrix k (Fin r) ℝ) (b : EuclideanSpace ℝ m)
    (S₁ : Matrix s₁ m ℝ) (Q₁ : Matrix s₁ q₁ ℝ) (R₁ : Matrix q₁ (Fin r) ℝ)
    (R₂ : Matrix q₂ (Fin r) ℝ) (lam : ℝ) : EuclideanSpace ℝ n :=
  (ΨInv * ZBar).toEuclideanLin
    (sketchAndSolveProjectedSol R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b))

/-- Definitional unfolding of `sketchAndSolveFlexStep`. -/
theorem sketchAndSolveFlexStep_def {m n k q₁ q₂ s₁ : Type*} {r : ℕ}
    [Fintype m] [DecidableEq m] [Fintype k]
    [Fintype q₁] [Fintype q₂] [Fintype s₁]
    (ΨInv : Matrix n k ℝ) (ZBar : Matrix k (Fin r) ℝ) (b : EuclideanSpace ℝ m)
    (S₁ : Matrix s₁ m ℝ) (Q₁ : Matrix s₁ q₁ ℝ) (R₁ : Matrix q₁ (Fin r) ℝ)
    (R₂ : Matrix q₂ (Fin r) ℝ) (lam : ℝ) :
    sketchAndSolveFlexStep ΨInv ZBar b S₁ Q₁ R₁ R₂ lam =
      (ΨInv * ZBar).toEuclideanLin
        (sketchAndSolveProjectedSol R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b)) := by rfl

/-- Optimality of `sketchAndSolveFlexStep` over `R(ΨInv * ZBar)` whenever the projected Tikhonov
problem admits a minimizer (`sketch_and_solve`). -/
theorem sketchAndSolveFlexStep_isMin {m n k q₁ q₂ s₁ s₂ : Type*} {r : ℕ}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    [Fintype s₁] [Fintype s₂]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) (ΨInv : Matrix n k ℝ) (hΨ : Ψ * ΨInv = 1)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ n)
    (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ) (ZBar : Matrix k (Fin r) ℝ)
    (Q₁ : Matrix s₁ q₁ ℝ) (R₁ : Matrix q₁ (Fin r) ℝ)
    (Q₂ : Matrix s₂ q₂ ℝ) (R₂ : Matrix q₂ (Fin r) ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hQR₁ : S₁ * A * ΨInv * ZBar = Q₁ * R₁)
    (hQR₂ : S₂ * smoothWeights p τ (Ψ.toEuclideanLin x₀) * ZBar = Q₂ * R₂)
    (hex : ∃ yStar : EuclideanSpace ℝ (Fin r), ∀ y : EuclideanSpace ℝ (Fin r),
      projectedSketchedObjective R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b) yStar ≤
        projectedSketchedObjective R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b) y)
    {x : EuclideanSpace ℝ n} (hx : x ∈ colSpace (ΨInv * ZBar)) :
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂
        (sketchAndSolveFlexStep ΨInv ZBar b S₁ Q₁ R₁ R₂ lam) ≤
      sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x := by
  classical
  obtain ⟨y, rfl⟩ := hx
  rw [sketchAndSolveFlexStep_def,
    sketchedMajorant_qr_reduction p τ A b Ψ ΨInv hΨ lam x₀ S₁ S₂ ZBar Q₁ R₁ Q₂ R₂
      hQ₁ hQ₂ hQR₁ hQR₂,
    sketchedMajorant_qr_reduction p τ A b Ψ ΨInv hΨ lam x₀ S₁ S₂ ZBar Q₁ R₁ Q₂ R₂
      hQ₁ hQ₂ hQR₁ hQR₂]
  have hyStar :
      projectedSketchedObjective R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b)
          (sketchAndSolveProjectedSol R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b)) ≤
        projectedSketchedObjective R₁ R₂ lam ((Q₁ᵀ * S₁).toEuclideanLin b) y := by
    rw [sketchAndSolveProjectedSol]; split_ifs; exact Classical.choose_spec hex y
  rw [projectedSketchedObjective_def, projectedSketchedObjective_def] at hyStar
  linarith

end SketchAndSolve

/-! ### Proposition 1: Monotonicity of Sketch-and-Solve Flexible Krylov Methods -/

section Proposition1

private lemma sketchedMajorant_sandwich_of_sq_bounds {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ lo hi : ℝ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ n)
    (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ) (x : EuclideanSpace ℝ n)
    (h₁ : lo * ‖A.toEuclideanLin x - b‖ ^ 2 ≤ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 ∧
      ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 ≤ hi * ‖A.toEuclideanLin x - b‖ ^ 2)
    (h₂ : lo * ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x‖ ^ 2 ≤
      ‖S₂.toEuclideanLin ((smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x)‖ ^ 2 ∧
      ‖S₂.toEuclideanLin ((smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x)‖ ^ 2 ≤
        hi * ‖(smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x‖ ^ 2) :
    lo * (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) ≤
      sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ∧
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ≤
      hi * (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) := by
  rw [sketchedMajorant_eq_apply_sub, quadraticMajorant_sub_const,
    ← Matrix.mul_toEuclideanLin_apply]
  have h₂_lo := mul_le_mul_of_nonneg_left h₂.1 hlam
  have h₂_hi := mul_le_mul_of_nonneg_left h₂.2 hlam
  constructor <;> nlinarith

private lemma descent_of_distortion_sandwich {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ lo hi : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₁ : Matrix s₁ m ℝ) (S₂ : Matrix s₂ k ℝ) (xPrev xNext : EuclideanSpace ℝ n)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hPrev : sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev ≤
      hi * (quadraticMajorant p τ A b Ψ lam xPrev xPrev -
        quadraticMajorantConst p τ Ψ lam xPrev))
    (hNext : lo * (quadraticMajorant p τ A b Ψ lam xPrev xNext -
      quadraticMajorantConst p τ Ψ lam xPrev) ≤
      sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext)
    (hpos : 0 < sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext)
    (hdec : (hi - lo) / lo ≤
      (sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev -
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) /
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) :
    smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
      0 ≤ smoothedObjective p τ A b Ψ lam xNext := by
  set QPrev : ℝ := quadraticMajorant p τ A b Ψ lam xPrev xPrev
  set QNext : ℝ := quadraticMajorant p τ A b Ψ lam xPrev xNext
  set c : ℝ := quadraticMajorantConst p τ Ψ lam xPrev
  set QhatPrev : ℝ := sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev
  set QhatNext : ℝ := sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext
  have hrel : (hi - lo) * QhatNext ≤ lo * (QhatPrev - QhatNext) := by
    have hmul : ((hi - lo) / lo) * QhatNext ≤ QhatPrev - QhatNext := (le_div_iff₀ hpos).mp hdec
    have hmul2 := mul_le_mul_of_nonneg_left hmul hlo.le
    have hcancel : lo * (((hi - lo) / lo) * QhatNext) = (hi - lo) * QhatNext := by
      have hne : lo ≠ 0 := hlo.ne'; field_simp
    linarith
  have hcross : hi * QhatNext ≤ lo * QhatPrev := by linarith
  have hdiv : QhatNext / lo ≤ QhatPrev / hi := by rw [div_le_div_iff₀ hlo hhi]; linarith
  have hQNext_le : QNext - c ≤ QhatNext / lo := by rw [le_div_iff₀ hlo]; linarith
  have hQPrev_ge : QhatPrev / hi ≤ QPrev - c := by rw [div_le_iff₀ hhi]; linarith
  have hQ_mono : QNext ≤ QPrev := by linarith
  have hmaj := smoothedObjective_le_quadraticMajorant hp hτ A b Ψ hlam xPrev xNext
  have htang := quadraticMajorant_self p τ A b Ψ lam xPrev
  exact ⟨by linarith, smoothedObjective_nonneg hp.1 τ A b Ψ hlam xNext⟩

/-- Two-sided distortion bounds (`eq:sketch_bounds`) relating the sketched majorant
`Qhat_k^{p,τ}(x)` to `Q_k^{p,τ}(x) - c_k^τ` under squared-norm subspace embeddings. -/
theorem sketchedMajorant_distortion_bounds {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ : ℝ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ n)
    {S₁ : Matrix s₁ m ℝ} {Y₁ : Submodule ℝ (EuclideanSpace ℝ m)} {ε₁ : ℝ}
    (hS₁ : S₁.IsSubspaceEmbedding Y₁ ε₁)
    {S₂ : Matrix s₂ k ℝ} {Y₂ : Submodule ℝ (EuclideanSpace ℝ k)} {ε₂ : ℝ}
    (hS₂ : S₂.IsSubspaceEmbedding Y₂ ε₂)
    {x : EuclideanSpace ℝ n} (hx₁ : A.toEuclideanLin x - b ∈ Y₁)
    (hx₂ : (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x ∈ Y₂) :
    (1 - max ε₁ ε₂) *
        (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) ≤
      sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ∧
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ≤
      (1 + max ε₁ ε₂) *
        (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) := by
  set epsK : ℝ := max ε₁ ε₂
  have heps₁ : ε₁ ≤ epsK := le_max_left ε₁ ε₂
  have heps₂ : ε₂ ≤ epsK := le_max_right ε₁ ε₂
  refine sketchedMajorant_sandwich_of_sq_bounds A b Ψ hlam x₀ S₁ S₂ x ?_ ?_
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hS₁.le_norm_sq hx₁),
      le_trans (hS₁.norm_sq_le hx₁) (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hS₂.le_norm_sq hx₂),
      le_trans (hS₂.norm_sq_le hx₂) (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- **Proposition 1 (`eq:mono_cond`)** under squared-norm subspace embeddings
(`Matrix.IsSubspaceEmbedding`): if the relative decrease of the sketched functional satisfies
`2 * epsK / (1 - epsK) ≤ (Qhat(xPrev) - Qhat(xNext)) / Qhat(xNext)` where `epsK = max ε₁ ε₂`,
then the smoothed objective decreases monotonically:
`smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
0 ≤ smoothedObjective p τ A b Ψ lam xNext`. -/
theorem proposition1_sketch_and_solve_monotone {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {S₁ : Matrix s₁ m ℝ} {Y₁ : Submodule ℝ (EuclideanSpace ℝ m)} {ε₁ : ℝ}
    (hS₁ : S₁.IsSubspaceEmbedding Y₁ ε₁)
    {S₂ : Matrix s₂ k ℝ} {Y₂ : Submodule ℝ (EuclideanSpace ℝ k)} {ε₂ : ℝ}
    (hS₂ : S₂.IsSubspaceEmbedding Y₂ ε₂)
    {VPrev V : Submodule ℝ (EuclideanSpace ℝ n)} (hV : VPrev ≤ V)
    {xPrev xNext : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ VPrev)
    (hxNext : xNext ∈ V ∧ ∀ x ∈ V, sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext ≤
      sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ x)
    (hY₁ : ∀ x ∈ V, A.toEuclideanLin x - b ∈ Y₁)
    (hY₂ : ∀ x ∈ V, (smoothWeights p τ (Ψ.toEuclideanLin xPrev) * Ψ).toEuclideanLin x ∈ Y₂)
    (hpos : 0 < sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext)
    (hdec : 2 * max ε₁ ε₂ / (1 - max ε₁ ε₂) ≤
      (sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev -
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) /
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) :
    smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
      0 ≤ smoothedObjective p τ A b Ψ lam xNext := by
  set epsK : ℝ := max ε₁ ε₂
  have heps0 : 0 ≤ epsK := le_max_of_le_left hS₁.nonneg
  have heps1 : epsK < 1 := max_lt hS₁.lt_one hS₂.lt_one
  have hxPrevV : xPrev ∈ V := hV hxPrev
  obtain ⟨_, hPrev_hi⟩ := sketchedMajorant_distortion_bounds A b Ψ hlam xPrev hS₁ hS₂
    (hY₁ xPrev hxPrevV) (hY₂ xPrev hxPrevV)
  obtain ⟨hNext_lo, _⟩ := sketchedMajorant_distortion_bounds A b Ψ hlam xPrev hS₁ hS₂
    (hY₁ xNext hxNext.1) (hY₂ xNext hxNext.1)
  have hdec' : (1 + epsK - (1 - epsK)) / (1 - epsK) ≤
      (sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev -
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) /
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext := by
    have heq : 1 + epsK - (1 - epsK) = 2 * epsK := by ring
    rw [heq]; exact hdec
  exact descent_of_distortion_sandwich hp hτ A b Ψ hlam S₁ S₂ xPrev xNext
    (by linarith) (by linarith) hPrev_hi hNext_lo hpos hdec'

/-- Two-sided distortion bounds under linear-norm subspace embeddings
(`IsNormSubspaceEmbedding`, eq. 3.1). -/
theorem sketchedMajorant_norm_distortion_bounds {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ : ℝ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ n)
    {S₁ : Matrix s₁ m ℝ} {Y₁ : Submodule ℝ (EuclideanSpace ℝ m)} {ε₁ : ℝ}
    (hS₁ : IsNormSubspaceEmbedding S₁ Y₁ ε₁)
    {S₂ : Matrix s₂ k ℝ} {Y₂ : Submodule ℝ (EuclideanSpace ℝ k)} {ε₂ : ℝ}
    (hS₂ : IsNormSubspaceEmbedding S₂ Y₂ ε₂)
    {x : EuclideanSpace ℝ n} (hx₁ : A.toEuclideanLin x - b ∈ Y₁)
    (hx₂ : (smoothWeights p τ (Ψ.toEuclideanLin x₀) * Ψ).toEuclideanLin x ∈ Y₂) :
    (1 - max ε₁ ε₂) ^ 2 *
        (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) ≤
      sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ∧
    sketchedMajorant p τ A b Ψ lam x₀ S₁ S₂ x ≤
      (1 + max ε₁ ε₂) ^ 2 *
        (quadraticMajorant p τ A b Ψ lam x₀ x - quadraticMajorantConst p τ Ψ lam x₀) := by
  obtain ⟨hS₁_0, hS₁_1, _⟩ := isNormSubspaceEmbedding_iff.mp hS₁
  obtain ⟨hS₂_0, hS₂_1, _⟩ := isNormSubspaceEmbedding_iff.mp hS₂
  set epsK : ℝ := max ε₁ ε₂
  have heps1 : epsK < 1 := max_lt hS₁_1 hS₂_1
  have h1sub : 0 ≤ 1 - epsK := by linarith
  have hsq_lo₁ : (1 - epsK) ^ 2 ≤ (1 - ε₁) ^ 2 :=
    pow_le_pow_left₀ h1sub (by linarith [le_max_left ε₁ ε₂]) 2
  have hsq_lo₂ : (1 - epsK) ^ 2 ≤ (1 - ε₂) ^ 2 :=
    pow_le_pow_left₀ h1sub (by linarith [le_max_right ε₁ ε₂]) 2
  have hsq_hi₁ : (1 + ε₁) ^ 2 ≤ (1 + epsK) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left ε₁ ε₂]) 2
  have hsq_hi₂ : (1 + ε₂) ^ 2 ≤ (1 + epsK) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_right ε₁ ε₂]) 2
  obtain ⟨hS₁_lo, hS₁_hi⟩ := hS₁.sq_bounds hx₁
  obtain ⟨hS₂_lo, hS₂_hi⟩ := hS₂.sq_bounds hx₂
  refine sketchedMajorant_sandwich_of_sq_bounds A b Ψ hlam x₀ S₁ S₂ x ?_ ?_
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right hsq_lo₁ (sq_nonneg _)) hS₁_lo,
      le_trans hS₁_hi (mul_le_mul_of_nonneg_right hsq_hi₁ (sq_nonneg _))⟩
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right hsq_lo₂ (sq_nonneg _)) hS₂_lo,
      le_trans hS₂_hi (mul_le_mul_of_nonneg_right hsq_hi₂ (sq_nonneg _))⟩

/-- **Proposition 1 (sharp linear-norm version)** under `IsNormSubspaceEmbedding` (eq. 3.1):
when `4 * epsK / (1 - epsK) ^ 2 ≤ (Qhat(xPrev) - Qhat(xNext)) / Qhat(xNext)`
for `epsK = max ε₁ ε₂`, the smoothed objective decreases monotonically:
`smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
0 ≤ smoothedObjective p τ A b Ψ lam xNext`. -/
theorem proposition1_norm_embedding_monotone {m n k s₁ s₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype s₁] [Fintype s₂]
    {p τ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {S₁ : Matrix s₁ m ℝ} {Y₁ : Submodule ℝ (EuclideanSpace ℝ m)} {ε₁ : ℝ}
    (hS₁ : IsNormSubspaceEmbedding S₁ Y₁ ε₁)
    {S₂ : Matrix s₂ k ℝ} {Y₂ : Submodule ℝ (EuclideanSpace ℝ k)} {ε₂ : ℝ}
    (hS₂ : IsNormSubspaceEmbedding S₂ Y₂ ε₂)
    {VPrev V : Submodule ℝ (EuclideanSpace ℝ n)} (hV : VPrev ≤ V)
    {xPrev xNext : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ VPrev)
    (hxNext : xNext ∈ V ∧ ∀ x ∈ V, sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext ≤
      sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ x)
    (hY₁ : ∀ x ∈ V, A.toEuclideanLin x - b ∈ Y₁)
    (hY₂ : ∀ x ∈ V, (smoothWeights p τ (Ψ.toEuclideanLin xPrev) * Ψ).toEuclideanLin x ∈ Y₂)
    (hpos : 0 < sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext)
    (hdec : 4 * max ε₁ ε₂ / (1 - max ε₁ ε₂) ^ 2 ≤
      (sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev -
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) /
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) :
    smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
      0 ≤ smoothedObjective p τ A b Ψ lam xNext := by
  obtain ⟨hS₁_0, hS₁_1, _⟩ := isNormSubspaceEmbedding_iff.mp hS₁
  obtain ⟨_, hS₂_1, _⟩ := isNormSubspaceEmbedding_iff.mp hS₂
  set epsK : ℝ := max ε₁ ε₂
  have heps0 : 0 ≤ epsK := le_max_of_le_left hS₁_0
  have heps1 : epsK < 1 := max_lt hS₁_1 hS₂_1
  have hxPrevV : xPrev ∈ V := hV hxPrev
  obtain ⟨_, hPrev_hi⟩ := sketchedMajorant_norm_distortion_bounds A b Ψ hlam xPrev hS₁ hS₂
    (hY₁ xPrev hxPrevV) (hY₂ xPrev hxPrevV)
  obtain ⟨hNext_lo, _⟩ := sketchedMajorant_norm_distortion_bounds A b Ψ hlam xPrev hS₁ hS₂
    (hY₁ xNext hxNext.1) (hY₂ xNext hxNext.1)
  have hdec' : ((1 + epsK) ^ 2 - (1 - epsK) ^ 2) / (1 - epsK) ^ 2 ≤
      (sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xPrev -
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext) /
        sketchedMajorant p τ A b Ψ lam xPrev S₁ S₂ xNext := by
    have heq : (1 + epsK) ^ 2 - (1 - epsK) ^ 2 = 4 * epsK := by ring
    rw [heq]; exact hdec
  exact descent_of_distortion_sandwich hp hτ A b Ψ hlam S₁ S₂ xPrev xNext
    (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)) hPrev_hi hNext_lo hpos hdec'

end Proposition1

/-! ### Efficient Sketching Commutation (`eq:trick`) -/

section EfficientSketching

/-- Characterization of the sketching commutation identity `S₂ * W = WBar * S₂` for
`WBar = S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹` (`eq:trick`, Section 5.1.1). -/
theorem row_commutation_iff_proj {s n : Type*} [Fintype s] [DecidableEq s] [Fintype n]
    (S₂ : Matrix s n ℝ) (W : Matrix n n ℝ) :
    let WBar := S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹
    S₂ * W = WBar * S₂ ↔ S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ * S₂ = S₂ * W := by
  dsimp only; exact eq_comm

/-- Uniqueness of `WBar = S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹` whenever `S₂ * S₂ᵀ` is invertible and
`S₂ * W = WBar * S₂` (`eq:trick`). -/
theorem row_commutation_unique {s n : Type*} [Fintype s] [DecidableEq s] [Fintype n]
    {S₂ : Matrix s n ℝ} (hS₂ : IsUnit (S₂ * S₂ᵀ))
    (W : Matrix n n ℝ) (WBar : Matrix s s ℝ) (hcomm : S₂ * W = WBar * S₂) :
    WBar = S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ := by
  obtain ⟨u, hu⟩ := hS₂
  have hdet : IsUnit (S₂ * S₂ᵀ).det :=
    IsUnit.of_mul_eq_one u.inv.det (by rw [← Matrix.det_mul, ← hu, u.val_inv, Matrix.det_one])
  calc
    WBar = WBar * 1 := (Matrix.mul_one WBar).symm
    _ = WBar * ((S₂ * S₂ᵀ) * (S₂ * S₂ᵀ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (S₂ * S₂ᵀ) hdet]
    _ = (WBar * S₂) * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ := by rw [← hcomm]

/-- Injective leverage-score row sampling `S₂ = leverageSamplingMatrix weights ξ` has
invertible Gram matrix `S₂ * S₂ᵀ` and satisfies the commutation law `eq:trick` with every
diagonal weight matrix `W = Matrix.diagonal d` (Section 5.1.1). -/
theorem leverageSampling_commutes_diagonal {s n : Type*}
    [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]
    {weights : n → ℝ} (hw : ∀ j, 0 < weights j)
    {ξ : s → n} (hξ : Function.Injective ξ) (d : n → ℝ) :
    let S₂ := leverageSamplingMatrix weights ξ
    let W := Matrix.diagonal d
    IsUnit (S₂ * S₂ᵀ) ∧
      S₂ * W = (S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹) * S₂ := by
  dsimp only
  set S₂ : Matrix s n ℝ := leverageSamplingMatrix weights ξ
  set W : Matrix n n ℝ := Matrix.diagonal d
  set c : s → ℝ := fun i ↦
    Real.sqrt ((∑ r : n, weights r) / ((Fintype.card s : ℝ) * weights (ξ i)))
  have hS₂_entry : ∀ (i : s) (j : n), S₂ i j = if j = ξ i then c i else 0 := by
    intro i j; dsimp only [S₂]; rw [leverageSamplingMatrix_apply]
    split_ifs with hj
    · subst hj; rfl
    · rfl
  have hc_sq_ne : ∀ i : s, (c i) ^ 2 ≠ 0 := by
    intro i
    have : Nonempty s := ⟨i⟩
    have : Nonempty n := ⟨ξ i⟩
    have hsum_pos : 0 < ∑ r : n, weights r :=
      Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
    have hquot_pos : 0 < (∑ r : n, weights r) / ((Fintype.card s : ℝ) * weights (ξ i)) :=
      div_pos hsum_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hw (ξ i)))
    exact pow_ne_zero 2 (Real.sqrt_pos.mpr hquot_pos).ne'
  have hGram : S₂ * S₂ᵀ = Matrix.diagonal (fun i : s ↦ (c i) ^ 2) := by
    ext i₁ i₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases h12 : i₁ = i₂
    · subst h12; simp only [Matrix.transpose_apply, hS₂_entry, ite_true]
      rw [Finset.sum_eq_single (ξ i₁)]
      · simp [sq]
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hξ12 : ξ i₁ ≠ ξ i₂ := hξ.ne h12
      rw [ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.transpose_apply, hS₂_entry, hS₂_entry]
      split_ifs with h1 h2
      · exact (hξ12 (h1.symm.trans h2)).elim
      · ring
      · ring
      · ring
  have hGram_inv : (S₂ * S₂ᵀ)⁻¹ = Matrix.diagonal (fun i : s ↦ ((c i) ^ 2)⁻¹) := by
    rw [hGram]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i₁ i₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h12
    · subst h12; exact mul_inv_cancel₀ (hc_sq_ne i₁)
    · rfl
  have hGram_mul_inv : (S₂ * S₂ᵀ) * (S₂ * S₂ᵀ)⁻¹ = 1 := by
    rw [hGram_inv, hGram, Matrix.diagonal_mul_diagonal]
    ext i₁ i₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h12
    · subst h12; exact mul_inv_cancel₀ (hc_sq_ne i₁)
    · rfl
  have hGram_inv_mul : (S₂ * S₂ᵀ)⁻¹ * (S₂ * S₂ᵀ) = 1 := by
    rw [hGram_inv, hGram, Matrix.diagonal_mul_diagonal]
    ext i₁ i₂; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h12
    · subst h12; exact inv_mul_cancel₀ (hc_sq_ne i₁)
    · rfl
  have hunit : IsUnit (S₂ * S₂ᵀ) :=
    ⟨⟨S₂ * S₂ᵀ, (S₂ * S₂ᵀ)⁻¹, hGram_mul_inv, hGram_inv_mul⟩, rfl⟩
  have hSW : S₂ * W = Matrix.diagonal (fun i : s ↦ d (ξ i)) * S₂ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp only [W, Matrix.diagonal_apply, ite_true, hS₂_entry]
      split_ifs with hj
      · subst hj; ring
      · ring
    · intro i' _ hi'
      rw [Matrix.diagonal_apply, ite_eq_right_iff.mpr (fun h ↦ (hi' h.symm).elim), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro j' _ hj'; dsimp only [W]
      rw [Matrix.diagonal_apply, ite_eq_right_iff.mpr (fun h ↦ (hj' h).elim), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hWBar : S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ = Matrix.diagonal (fun i : s ↦ d (ξ i)) := by
    calc
      _ = (Matrix.diagonal (fun i : s ↦ d (ξ i)) * S₂) * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹ := by rw [hSW]
      _ = Matrix.diagonal (fun i : s ↦ d (ξ i)) * ((S₂ * S₂ᵀ) * (S₂ * S₂ᵀ)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i : s ↦ d (ξ i)) := by rw [hGram_mul_inv, Matrix.mul_one]
  exact ⟨hunit, by rw [hWBar, hSW]⟩

end EfficientSketching

/-! ### Projected General Tikhonov, GCV, and Weighted GCV (`eq:genTik`, `eq:proj_GCV`) -/

section ProjectedGCV

/-- Projected general-form Tikhonov pseudoinverse `R_λ^† = (R₁ᵀ R₁ + λ R₂ᵀ R₂)⁻¹ R₁ᵀ`
from equation (5.10) (`eq:genTik`). -/
noncomputable def projectedGenTikhonovMatrix {s₁ s₂ r : Type*}
    [Fintype s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) : Matrix r s₁ ℝ :=
  (R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ

/-- Definitional unfolding of `projectedGenTikhonovMatrix`. -/
theorem projectedGenTikhonovMatrix_def {s₁ s₂ r : Type*}
    [Fintype s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) :
    projectedGenTikhonovMatrix R₁ R₂ lam = (R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ := by rfl

/-- Projected general-form Tikhonov solution `y_k(λ) = (R₁ᵀ R₁ + λ R₂ᵀ R₂)⁻¹ R₁ᵀ rhs`
from equation (5.10) (`eq:genTik`). -/
noncomputable def projectedGenTikhonovSol {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ s₁) : EuclideanSpace ℝ r :=
  ((R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ).toEuclideanLin rhs

/-- Definitional unfolding of `projectedGenTikhonovSol`. -/
theorem projectedGenTikhonovSol_def {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) :
    projectedGenTikhonovSol R₁ R₂ lam rhs =
      ((R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ).toEuclideanLin rhs := by rfl

/-- Residual norm squared identity `‖R₁ y_k(λ) - rhs‖₂² = ‖(I - R₁ R_λ^†) rhs‖₂²`
appearing in equation (5.11) (`eq:proj_GCV`). -/
theorem projected_gcv_residual_sq_eq {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) :
    let R₁Dag := (R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ
    ‖R₁.toEuclideanLin (projectedGenTikhonovSol R₁ R₂ lam rhs) - rhs‖ ^ 2 =
      ‖((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag).toEuclideanLin rhs‖ ^ 2 := by
  dsimp only
  rw [projectedGenTikhonovSol_def,
    ← Matrix.mul_toEuclideanLin_apply R₁ ((R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ) rhs]
  have hvec : (R₁ * ((R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ)).toEuclideanLin rhs - rhs =
      -(((1 : Matrix s₁ s₁ ℝ) - R₁ * ((R₁ᵀ * R₁ + lam • (R₂ᵀ * R₂))⁻¹ * R₁ᵀ)).toEuclideanLin
        rhs) := by
    simp only [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
    abel
  rw [hvec, norm_neg]

/-- Projected generalized cross-validation (GCV) functional
`G_k(λ) = card(r) * ‖(I - R₁ R_λ^†) rhs‖₂² / (tr(I - R₁ R_λ^†))²`
from equation (5.11) (`eq:proj_GCV`). -/
noncomputable def projectedGcvFunctional {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) : ℝ :=
  let R₁Dag := projectedGenTikhonovMatrix R₁ R₂ lam
  (Fintype.card r : ℝ) * ‖((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag).toEuclideanLin rhs‖ ^ 2 /
    (Matrix.trace ((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag)) ^ 2

/-- Definitional unfolding of `projectedGcvFunctional`. -/
theorem projectedGcvFunctional_def {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) :
    projectedGcvFunctional R₁ R₂ lam rhs =
      let R₁Dag := projectedGenTikhonovMatrix R₁ R₂ lam
      (Fintype.card r : ℝ) * ‖((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag).toEuclideanLin rhs‖ ^ 2 /
        (Matrix.trace ((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag)) ^ 2 := by rfl

/-- Equivalent residual form of `projectedGcvFunctional` (`eq:proj_GCV`). -/
theorem projectedGcvFunctional_eq_residual {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) :
    projectedGcvFunctional R₁ R₂ lam rhs =
      (Fintype.card r : ℝ) *
        ‖R₁.toEuclideanLin (projectedGenTikhonovSol R₁ R₂ lam rhs) - rhs‖ ^ 2 /
          (Matrix.trace ((1 : Matrix s₁ s₁ ℝ) -
            R₁ * projectedGenTikhonovMatrix R₁ R₂ lam)) ^ 2 := by
  rw [projectedGcvFunctional_def, projectedGenTikhonovMatrix_def]; dsimp only
  rw [projected_gcv_residual_sq_eq]

/-- Projected weighted generalized cross-validation (WGCV) functional `G^ω_k(λ)` from
Section 5.1.2, where typically `ω = (k + 1) / s` for sketch size `s`. -/
noncomputable def projectedWeightedGcvFunctional {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (ω : ℝ) (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ s₁) : ℝ :=
  let R₁Dag := projectedGenTikhonovMatrix R₁ R₂ lam
  (Fintype.card r : ℝ) * ‖((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag).toEuclideanLin rhs‖ ^ 2 /
    (Matrix.trace ((1 : Matrix s₁ s₁ ℝ) - ω • (R₁ * R₁Dag))) ^ 2

/-- Definitional unfolding of `projectedWeightedGcvFunctional`. -/
theorem projectedWeightedGcvFunctional_def {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (ω : ℝ) (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ)
    (rhs : EuclideanSpace ℝ s₁) :
    projectedWeightedGcvFunctional ω R₁ R₂ lam rhs =
      let R₁Dag := projectedGenTikhonovMatrix R₁ R₂ lam
      (Fintype.card r : ℝ) * ‖((1 : Matrix s₁ s₁ ℝ) - R₁ * R₁Dag).toEuclideanLin rhs‖ ^ 2 /
        (Matrix.trace ((1 : Matrix s₁ s₁ ℝ) - ω • (R₁ * R₁Dag))) ^ 2 := by rfl

/-- For unit weight `ω = 1`, `projectedWeightedGcvFunctional` reduces to
`projectedGcvFunctional`. -/
@[simp]
theorem projectedWeightedGcvFunctional_one {s₁ s₂ r : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [Fintype r] [DecidableEq r]
    (R₁ : Matrix s₁ r ℝ) (R₂ : Matrix s₂ r ℝ) (lam : ℝ) (rhs : EuclideanSpace ℝ s₁) :
    projectedWeightedGcvFunctional 1 R₁ R₂ lam rhs = projectedGcvFunctional R₁ R₂ lam rhs := by
  rw [projectedWeightedGcvFunctional_def, projectedGcvFunctional_def]; simp only [one_smul]

end ProjectedGCV

/-! ### Sketch-to-Precondition for Flexible Krylov and Proposition 2 -/

section SketchToPrecondition

/-- Existence of an upper-triangular Cholesky factor `R` satisfying `Rᵀ * R = C + lam • D`
for `C = Yᵀ * Y`, `D = Zᵀ * Z`, and `0 ≤ lam` (`eqn:CandD` and `prec_flex`, Section 5.2). -/
theorem exists_cholesky_flex_precond {s₁ s₂ r : Type*}
    [Fintype s₁] [Fintype s₂] [Fintype r] [LinearOrder r]
    (Y : Matrix s₁ r ℝ) (Z : Matrix s₂ r ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let C := Yᵀ * Y
    let D := Zᵀ * Z
    (C + lam • D).PosSemidef ∧
      ∃ R : Matrix r r ℝ, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧
        Rᵀ * R = C + lam • D := by
  dsimp only
  have hC : (Yᵀ * Y).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Y
  have hsmul : lam • (Zᵀ * Z) = (Real.sqrt lam • Z)ᵀ * (Real.sqrt lam • Z) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hlam]
  have hD : (lam • (Zᵀ * Z)).PosSemidef := by
    rw [hsmul]; simpa using Matrix.posSemidef_conjTranspose_mul_self (Real.sqrt lam • Z)
  have hM : (Yᵀ * Y + lam • (Zᵀ * Z)).PosSemidef := hC.add hD
  obtain ⟨R, hR_tri, hR_diag, hR_eq⟩ := hM.exists_isUpperTriangular_transpose_mul_self
  exact ⟨hM, R, hR_tri, hR_diag, hR_eq.symm⟩

/-- Solution subspace selection in Algorithm 5 (`alg:sketch-prec-flex`, lines 443–448): uses
`colSpace (ΨInv * ZBar)` while `step < min(m, n)`, and switches to the full space `⊤` once
`min(m, n) ≤ step`. -/
noncomputable def sketchToPrecondFlexSubspace {m n k : Type*} {r : ℕ}
    [Fintype m] [Fintype n] [Fintype k]
    (step : ℕ) (ΨInv : Matrix n k ℝ) (ZBar : Matrix k (Fin r) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ n) :=
  if step < min (Fintype.card m) (Fintype.card n) then colSpace (ΨInv * ZBar) else ⊤

/-- One step of the Sketch-to-Precondition Flexible Krylov method (Algorithm 5,
`alg:sketch-prec-flex`): minimizes the quadratic tangent majorant `Q_k^{p,τ}` at `xPrev` over
the current search subspace `V`. -/
noncomputable def sketchToPrecondFlexStep {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) (lam : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ n)) (xPrev : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n := by
  classical
  exact if h : ∃ xStar ∈ V, ∀ x ∈ V,
      quadraticMajorant p τ A b Ψ lam xPrev xStar ≤ quadraticMajorant p τ A b Ψ lam xPrev x then
    Classical.choose h
  else
    xPrev

/-- `sketchToPrecondFlexStep` remains in the search subspace `V` whenever `xPrev ∈ V`. -/
theorem sketchToPrecondFlexStep_mem {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) (lam : ℝ)
    {V : Submodule ℝ (EuclideanSpace ℝ n)} {xPrev : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ V) :
    sketchToPrecondFlexStep p τ A b Ψ lam V xPrev ∈ V := by
  rw [sketchToPrecondFlexStep]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hxPrev

/-- Optimality of `sketchToPrecondFlexStep` over `V` when a subspace minimizer exists. -/
theorem sketchToPrecondFlexStep_isMin {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (p τ : ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) (lam : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ n)) (xPrev : EuclideanSpace ℝ n)
    (hex : ∃ xStar ∈ V, ∀ x ∈ V,
      quadraticMajorant p τ A b Ψ lam xPrev xStar ≤ quadraticMajorant p τ A b Ψ lam xPrev x)
    {x : EuclideanSpace ℝ n} (hx : x ∈ V) :
    quadraticMajorant p τ A b Ψ lam xPrev (sketchToPrecondFlexStep p τ A b Ψ lam V xPrev) ≤
      quadraticMajorant p τ A b Ψ lam xPrev x := by
  rw [sketchToPrecondFlexStep]; split_ifs; exact (Classical.choose_spec hex).2 x hx

/-- **Proposition 2 (`prop2`)**: for `p ∈ (0, 2]`, `τ ≠ 0`, `0 ≤ lam`, and nested search
subspaces `VPrev ≤ V` with `xPrev ∈ VPrev` and `xNext ∈ V` minimizing the quadratic tangent
majorant `Q_k^{p,τ}` over `V`, the smoothed objective decreases monotonically and stays
nonnegative:
`smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
0 ≤ smoothedObjective p τ A b Ψ lam xNext`. -/
theorem proposition2_sketch_to_precondition_monotone {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {p τ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (hτ : τ ≠ 0)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (Ψ : Matrix k n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {VPrev V : Submodule ℝ (EuclideanSpace ℝ n)} (hV : VPrev ≤ V)
    {xPrev xNext : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ VPrev)
    (hxNext : xNext ∈ V ∧ ∀ x ∈ V, quadraticMajorant p τ A b Ψ lam xPrev xNext ≤
      quadraticMajorant p τ A b Ψ lam xPrev x) :
    smoothedObjective p τ A b Ψ lam xNext ≤ smoothedObjective p τ A b Ψ lam xPrev ∧
      0 ≤ smoothedObjective p τ A b Ψ lam xNext := by
  have hmaj := smoothedObjective_le_quadraticMajorant hp hτ A b Ψ hlam xPrev xNext
  have hsub := hxNext.2 xPrev (hV hxPrev)
  have htang := quadraticMajorant_self p τ A b Ψ lam xPrev
  exact ⟨by linarith, smoothedObjective_nonneg hp.1 τ A b Ψ hlam xNext⟩

end SketchToPrecondition

end Papers.arxiv_2510_11237
