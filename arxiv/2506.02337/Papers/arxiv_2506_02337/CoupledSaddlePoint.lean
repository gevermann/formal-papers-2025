module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrienne M. Propp, Jonas A. Actor, Elise
   Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky, "Discovery of Probabilistic
   Dirichlet-to-Neumann Maps on Graphs", arXiv:2506.02337 (v2),
   https://arxiv.org/abs/2506.02337. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_02337.DiscreteExteriorCalculus
public import Papers.arxiv_2506_02337.OptimalRecovery

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled LCQP Saddle-Point System and Schur Complement Reduction

This module formalizes the linearly constrained quadratic program (LCQP), Karush–Kuhn–Tucker
(KKT) saddle-point system, Schur complement closed-form solution, and reduced outer optimization
objective in Section 3.2 and Appendix B of Propp et al., *Discovery of Probabilistic
Dirichlet-to-Neumann Maps on Graphs* (`arXiv:2506.02337v2`).

## Main declarations

- `rowMajorVec`: row-major vectorization linear equivalence `Matrix m n ℝ ≃ₗ[ℝ] (m × n → ℝ)`.
- `kronecker_one_mulVec_rowMajorVec` and `kronecker_one_transpose_mulVec_rowMajorVec`:
  identities `(D ⊗ₖ I) *ᵥ vec(X) = vec(D * X)` and `(D ⊗ₖ I)ᵀ *ᵥ vec(F) = vec(Dᵀ * F)`.
- `blockDiagCov` and `blockDiagPrecision`: block-diagonal covariance `K̂⁻¹` and precision `K̂`
  across unobserved edges.
- `kktMatrix`, `schurComplementMat`, `kktSolFlow`, `kktSolMult`: KKT saddle-point system and its
  closed-form Schur complement solution `(F*, λ*)`.
- `kktMatrix_mulVec_kktSol` and `kktMatrix_uniqueness`: existence and uniqueness of the KKT
  solution when `K̂` is positive definite and `D̂₀` has full column rank.
- `lcqp_quadForm_ge` and `lcqp_minimizer_val`: constrained quadratic optimality `Fᵀ K̂ F ≥
  bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b` over `{F | D̂₀ᵀ F = b}`.
- `reducedCoupledObj_le` and `reducedCoupledObj_attained`: exact reduction of the inner edge-flux
  minimization in the coupled GP objective.
- `errata_eq_optimization_final_counterexample`: counterexample demonstrating the index/dimension
  typo in Equation (32) of `computation.tex:74-79`.
- `threeEdgeSeriesGraph_fullRank`: non-vacuity check on the 3-edge series circuit of Section 4.1.

## Source correspondence

- `computation.tex:49-60` and `appendix.tex:74-134` (Equations (23)–(29), LCQP and block matrices):
  `rowMajorVec`, `blockDiagCov`, `blockDiagPrecision`, `quadForm_blockDiagPrecision`.
- `computation.tex:65-72` (Equations (30)–(31), KKT system and Schur complement): `kktMatrix`,
  `schurComplementMat`, `kktMatrix_mulVec_kktSol`, `kktMatrix_uniqueness`, `lcqp_quadForm_ge`.
- `computation.tex:44-47` and `computation.tex:74-79` (Equations (22) and (32), reduced objective):
  `coupledRepresenterObj`, `reducedCoupledObj`, `reducedCoupledObj_le`,
  `reducedCoupledObj_attained`, and `errata_eq_optimization_final_counterexample`.
- `experiments.tex:5-15` (Section 4.1, 3-edge series circuit): `threeEdgeSeriesGraph`.

## Formalization notes

In `computation.tex:74-79` (Equation (32)), substituting the optimal unobserved edge flux
`F* = K̂⁻¹ D̂₀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b` back into Equation (22) (`computation.tex:44-47`) produces
`bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b + ∑_{e ∈ E_obs} F_eᵀ (K_e(u_e, u_e) + σ_ε² I)⁻¹ F_e + ∑_{e ∈ E} log det
(K_e(u_e, u_e) + σ_ε² I)`. The published display writes
`∑_{e ∈ E_un} b_eᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b_e + ∑_{e ∈ E_obs} F_eᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ F_e`
instead (summing over `e ∈ E_un` even though `b ∈ ℝ^{V_un · N_data}` is indexed by unobserved
vertices rather than edges, and applying `(D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹` to `F_e ∈ ℝ^{N_data}`). See
`errata_eq_optimization_final_counterexample`.
-/

public section

namespace Papers.arxiv_2506_02337

open scoped Matrix Kronecker

section VectorizationAndKronecker

/-- **Row-major vectorization (`computation.tex:54, 59`, `appendix.tex:75-90`)**:
Linear equivalence mapping a matrix `M : Matrix m n ℝ` to the vector `vec(M) : m × n → ℝ`
with `(i, j)`-entry `M i j`. -/
def rowMajorVec {m n : Type*} : Matrix m n ℝ ≃ₗ[ℝ] (m × n → ℝ) where
  toFun M p := M p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv M := by
    ext i j
    rfl
  right_inv v := by
    ext p
    rfl
  map_add' M N := by
    ext p
    rfl
  map_smul' c M := by
    ext p
    rfl

@[simp]
theorem rowMajorVec_apply {m n : Type*} (M : Matrix m n ℝ) (p : m × n) :
    rowMajorVec M p = M p.1 p.2 := by
  rfl

@[simp]
theorem rowMajorVec_symm_apply {m n : Type*} (v : m × n → ℝ) (i : m) (j : n) :
    rowMajorVec.symm v i j = v (i, j) := by
  rfl

/-- Kronecker action on row-major vectorized matrices (`appendix.tex:99-107`):
`(D ⊗ₖ I) *ᵥ vec(X) = vec(D * X)`. -/
theorem kronecker_one_mulVec_rowMajorVec {m k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    (D : Matrix m k ℝ) (X : Matrix k n ℝ) :
    (D ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ rowMajorVec X = rowMajorVec (D * X) := by
  ext ⟨i, s⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    rowMajorVec_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrew : (∑ b : n, D i a * (if s = b then (1 : ℝ) else 0) * X a b) =
      ∑ b : n, if b = s then D i a * X a b else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b = s
    · subst hb; simp
    · have hb' : s ≠ b := Ne.symm hb
      simp [hb, hb']
  rw [hrew, Finset.sum_ite_eq']
  simp

/-- Transpose Kronecker action on row-major vectorized matrices (`computation.tex:50, 57`):
`(D ⊗ₖ I)ᵀ *ᵥ vec(F) = vec(Dᵀ * F)`. -/
theorem kronecker_one_transpose_mulVec_rowMajorVec {m k n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m k ℝ) (F : Matrix m n ℝ) :
    (D ⊗ₖ (1 : Matrix n n ℝ))ᵀ *ᵥ rowMajorVec F = rowMajorVec (Dᵀ * F) := by
  ext ⟨v, s⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, rowMajorVec_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hrew : (∑ b : n, D e v * (if b = s then (1 : ℝ) else 0) * F e b) =
      ∑ b : n, if b = s then D e v * F e b else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b = s
    · subst hb; simp
    · simp [hb]
  rw [hrew, Finset.sum_ite_eq']
  simp

end VectorizationAndKronecker

section BlockDiagonalKernel

variable {E_un N_data : Type*}

/-- Block-diagonal covariance matrix `K̂⁻¹ = diag(K_e)_{e ∈ E_un}` (`appendix.tex:111-120`). -/
def blockDiagCov [DecidableEq E_un]
    (K_blocks : E_un → Matrix N_data N_data ℝ) :
    Matrix (E_un × N_data) (E_un × N_data) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then K_blocks p.1 p.2 q.2 else 0

@[simp]
theorem blockDiagCov_apply [DecidableEq E_un]
    (K_blocks : E_un → Matrix N_data N_data ℝ) (p q : E_un × N_data) :
    blockDiagCov K_blocks p q = if p.1 = q.1 then K_blocks p.1 p.2 q.2 else 0 := by
  rfl

/-- Block-diagonal precision matrix `K̂ = diag(K_e⁻¹)_{e ∈ E_un}` (`computation.tex:55`). -/
noncomputable def blockDiagPrecision [DecidableEq E_un] [Fintype N_data] [DecidableEq N_data]
    (K_blocks : E_un → Matrix N_data N_data ℝ) :
    Matrix (E_un × N_data) (E_un × N_data) ℝ :=
  blockDiagCov fun e ↦ (K_blocks e)⁻¹

theorem blockDiagCov_posDef [DecidableEq E_un]
    {K_blocks : E_un → Matrix N_data N_data ℝ} (hK : ∀ e : E_un, (K_blocks e).PosDef) :
    (blockDiagCov K_blocks).PosDef := by
  classical
  refine ⟨?_, fun c hc ↦ ?_⟩
  · ext ⟨e₁, s₁⟩ ⟨e₂, s₂⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagCov_apply]
    by_cases he : e₁ = e₂
    · subst he
      simp only [↓reduceIte]
      have hsym : (K_blocks e₁)ᵀ = K_blocks e₁ := (hK e₁).isHermitian.eq
      have h := congr_fun (congr_fun hsym s₁) s₂
      simpa [Matrix.transpose_apply] using h
    · have he' : e₂ ≠ e₁ := Ne.symm he
      simp [he, he']
  · obtain ⟨⟨e₀, s₀⟩, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    let SE : Finset E_un := c.support.image Prod.fst
    let SN : Finset N_data := c.support.image Prod.snd
    let SP : Finset (E_un × N_data) := SE ×ˢ SN
    have hsub : c.support ⊆ SP := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have houter_eq :
        (c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * blockDiagCov K_blocks p q * cq) =
        ∑ p ∈ SP, ∑ q ∈ SP, star (c p) * blockDiagCov K_blocks p q * c q := by
      rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ by simp)
    have hsplit :
        (∑ p ∈ SP, ∑ q ∈ SP, star (c p) * blockDiagCov K_blocks p q * c q) =
        ∑ e ∈ SE, ∑ s₁ ∈ SN, ∑ s₂ ∈ SN,
          c (e, s₁) * K_blocks e s₁ s₂ * c (e, s₂) := by
      simp only [SP, Finset.sum_product, blockDiagCov_apply, star_trivial, mul_ite, mul_zero,
        ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun e he_mem ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_comm (s := SE) (t := SN)]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      have hrew :
          (∑ e' ∈ SE, if e = e' then c (e, s₁) * K_blocks e s₁ s₂ * c (e', s₂) else 0) =
          ∑ e' ∈ SE, if e' = e then c (e, s₁) * K_blocks e s₁ s₂ * c (e', s₂) else 0 := by
        refine Finset.sum_congr rfl fun e' _ ↦ ?_
        simp only [eq_comm]
      rw [hrew, Finset.sum_ite_eq']
      simp [he_mem]
    rw [houter_eq, hsplit]
    have hnonneg : ∀ e ∈ SE,
        0 ≤ ∑ s₁ ∈ SN, ∑ s₂ ∈ SN, c (e, s₁) * K_blocks e s₁ s₂ * c (e, s₂) := by
      intro e _
      let ce : N_data →₀ ℝ := ∑ s ∈ SN, Finsupp.single s (c (e, s))
      have hce : ∀ s : N_data, ce s = if s ∈ SN then c (e, s) else 0 := by
        intro s
        simp [ce, Finsupp.single_apply]
      have hce_sub : ce.support ⊆ SN := by
        intro s hs
        rw [Finsupp.mem_support_iff, hce] at hs
        by_contra hns
        simp [hns] at hs
      have h0 := (hK e).posSemidef.2 ce
      rw [Finsupp.sum_of_support_subset _ hce_sub _ (fun _ _ ↦ by simp)] at h0
      have hinner : ∀ s₁ ∈ SN,
          (ce.sum fun s₂ cj ↦ star (ce s₁) * K_blocks e s₁ s₂ * cj) =
          ∑ s₂ ∈ SN, c (e, s₁) * K_blocks e s₁ s₂ * c (e, s₂) := by
        intro s₁ hs₁
        rw [Finsupp.sum_of_support_subset _ hce_sub _ (fun _ _ ↦ by simp)]
        refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
        simp [hce, hs₁, hs₂]
      simp only [Finset.sum_congr rfl hinner] at h0
      exact h0
    have he₀_mem : e₀ ∈ SE := Finset.mem_image.mpr ⟨(e₀, s₀), hp₀, rfl⟩
    refine Finset.sum_pos' hnonneg ⟨e₀, he₀_mem, ?_⟩
    let ce₀ : N_data →₀ ℝ := ∑ s ∈ SN, Finsupp.single s (c (e₀, s))
    have hce₀ : ∀ s : N_data, ce₀ s = if s ∈ SN then c (e₀, s) else 0 := by
      intro s
      simp [ce₀, Finsupp.single_apply]
    have hce₀_sub : ce₀.support ⊆ SN := by
      intro s hs
      rw [Finsupp.mem_support_iff, hce₀] at hs
      by_contra hns
      simp [hns] at hs
    have hs₀_mem : s₀ ∈ SN := Finset.mem_image.mpr ⟨(e₀, s₀), hp₀, rfl⟩
    have hce₀_ne : ce₀ ≠ 0 := by
      intro hzero
      have hval := DFunLike.congr_fun hzero s₀
      have hval' : c (e₀, s₀) = 0 := by simpa [hce₀, hs₀_mem] using hval
      exact Finsupp.mem_support_iff.mp hp₀ hval'
    have hpos := (hK e₀).2 hce₀_ne
    rw [Finsupp.sum_of_support_subset _ hce₀_sub _ (fun _ _ ↦ by simp)] at hpos
    have hinner₀ : ∀ s₁ ∈ SN,
        (ce₀.sum fun s₂ cj ↦ star (ce₀ s₁) * K_blocks e₀ s₁ s₂ * cj) =
        ∑ s₂ ∈ SN, c (e₀, s₁) * K_blocks e₀ s₁ s₂ * c (e₀, s₂) := by
      intro s₁ hs₁
      rw [Finsupp.sum_of_support_subset _ hce₀_sub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
      simp [hce₀, hs₁, hs₂]
    simp only [Finset.sum_congr rfl hinner₀] at hpos
    exact hpos

theorem blockDiagPrecision_posDef [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    {K_blocks : E_un → Matrix N_data N_data ℝ} (hK : ∀ e : E_un, (K_blocks e).PosDef) :
    (blockDiagPrecision K_blocks).PosDef :=
  blockDiagCov_posDef fun e ↦ (hK e).inv

theorem blockDiagCov_mul_blockDiagPrecision [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    {K_blocks : E_un → Matrix N_data N_data ℝ} (hK : ∀ e : E_un, (K_blocks e).PosDef) :
    blockDiagCov K_blocks * blockDiagPrecision K_blocks = 1 := by
  ext ⟨e₁, s₁⟩ ⟨e₂, s₂⟩
  simp only [Matrix.mul_apply, blockDiagPrecision, blockDiagCov_apply, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases he : e₁ = e₂
  · subst he
    simp only [true_and]
    have hcollapse :
        (∑ a : E_un, ∑ b : N_data,
          (if e₁ = a then K_blocks e₁ s₁ b else 0) *
            (if a = e₁ then (K_blocks a)⁻¹ b s₂ else 0)) =
        ∑ b : N_data, K_blocks e₁ s₁ b * (K_blocks e₁)⁻¹ b s₂ := by
      have houter : ∀ a : E_un,
          (∑ b : N_data,
            (if e₁ = a then K_blocks e₁ s₁ b else 0) *
              (if a = e₁ then (K_blocks a)⁻¹ b s₂ else 0)) =
          if a = e₁ then ∑ b : N_data, K_blocks e₁ s₁ b * (K_blocks e₁)⁻¹ b s₂ else 0 := by
        intro a
        by_cases ha : a = e₁
        · subst ha; simp
        · have ha' : e₁ ≠ a := Ne.symm ha
          simp [ha, ha']
      simp_rw [houter]
      rw [Finset.sum_ite_eq']
      simp
    rw [hcollapse]
    have hdet : IsUnit (K_blocks e₁).det := (Matrix.isUnit_iff_isUnit_det _).mp (hK e₁).isUnit
    have hmul := Matrix.mul_nonsing_inv (K_blocks e₁) hdet
    have hentry := congr_fun (congr_fun hmul s₁) s₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using hentry
  · simp only [he, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : e₁ = a
    · subst ha
      simp [he]
    · simp [ha]

theorem blockDiagPrecision_inv_eq_blockDiagCov [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    {K_blocks : E_un → Matrix N_data N_data ℝ} (hK : ∀ e : E_un, (K_blocks e).PosDef) :
    (blockDiagPrecision K_blocks)⁻¹ = blockDiagCov K_blocks := by
  have hunit := (blockDiagPrecision_posDef hK).isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc
    (blockDiagPrecision K_blocks)⁻¹ =
        (blockDiagCov K_blocks * blockDiagPrecision K_blocks) *
          (blockDiagPrecision K_blocks)⁻¹ := by
      rw [blockDiagCov_mul_blockDiagPrecision hK, Matrix.one_mul]
    _ = blockDiagCov K_blocks *
          (blockDiagPrecision K_blocks * (blockDiagPrecision K_blocks)⁻¹) := by
      rw [Matrix.mul_assoc]
    _ = blockDiagCov K_blocks := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Equivalence between the vectorized quadratic form `Fᵀ K̂ F` and the sum over unobserved edges
`∑_{e ∈ E_un} F_eᵀ K_e⁻¹ F_e` (`computation.tex:45, 50`). -/
theorem quadForm_blockDiagPrecision [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    (K_blocks : E_un → Matrix N_data N_data ℝ) (F_un : Matrix E_un N_data ℝ) :
    dotProduct (rowMajorVec F_un) (blockDiagPrecision K_blocks *ᵥ rowMajorVec F_un) =
      ∑ e : E_un, dotProduct (F_un e) ((K_blocks e)⁻¹ *ᵥ (F_un e)) := by
  simp only [dotProduct, Matrix.mulVec, blockDiagPrecision, blockDiagCov_apply,
    rowMajorVec_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hcollapse :
      (∑ e' : E_un, ∑ s₂ : N_data,
        F_un e s₁ * ((if e = e' then (K_blocks e)⁻¹ s₁ s₂ else 0) * F_un e' s₂)) =
      ∑ s₂ : N_data, F_un e s₁ * ((K_blocks e)⁻¹ s₁ s₂ * F_un e s₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hrew :
        (∑ e' : E_un,
          F_un e s₁ * ((if e = e' then (K_blocks e)⁻¹ s₁ s₂ else 0) * F_un e' s₂)) =
        ∑ e' : E_un,
          if e' = e then F_un e s₁ * ((K_blocks e)⁻¹ s₁ s₂ * F_un e' s₂) else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases he : e' = e
      · subst he; simp
      · have he' : e ≠ e' := Ne.symm he
        simp [he, he']
    rw [hrew, Finset.sum_ite_eq']
    simp
  exact hcollapse

end BlockDiagonalKernel

section KKTSaddlePoint

variable {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r]

/-- **KKT saddle-point block matrix (`computation.tex:66`)**:
`[[K̂, D̂₀], [D̂₀ᵀ, 0]]`. -/
def kktMatrix (Khat : Matrix m m ℝ) (Dhat : Matrix m r ℝ) :
    Matrix (m ⊕ r) (m ⊕ r) ℝ :=
  Matrix.fromBlocks Khat Dhat Dhatᵀ (0 : Matrix r r ℝ)

/-- **Schur complement matrix (`computation.tex:70`)**: `S = D̂₀ᵀ K̂⁻¹ D̂₀`. -/
noncomputable def schurComplementMat (Khat : Matrix m m ℝ) (Dhat : Matrix m r ℝ) :
    Matrix r r ℝ :=
  Dhatᵀ * Khat⁻¹ * Dhat

/-- Closed-form optimal edge-flux vector (`computation.tex:70`):
`F* = K̂⁻¹ D̂₀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`. -/
noncomputable def kktSolFlow [DecidableEq r] (Khat : Matrix m m ℝ) (Dhat : Matrix m r ℝ)
    (b : r → ℝ) : m → ℝ :=
  (Khat⁻¹ * Dhat * (schurComplementMat Khat Dhat)⁻¹) *ᵥ b

/-- Closed-form optimal Lagrange multiplier (`computation.tex:71`):
`λ* = -(D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`. -/
noncomputable def kktSolMult [DecidableEq r] (Khat : Matrix m m ℝ) (Dhat : Matrix m r ℝ)
    (b : r → ℝ) : r → ℝ :=
  -((schurComplementMat Khat Dhat)⁻¹ *ᵥ b)

private lemma dotProduct_mulVec_symm_kkt {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : Mᵀ = M) (u v : n → ℝ) :
    dotProduct (M *ᵥ u) v = dotProduct u (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := by
    have h := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply] using h
  rw [hij]
  ring

private lemma dotProduct_mulVec_transpose {n p : Type*} [Fintype n] [Fintype p]
    (u : n → ℝ) (D : Matrix n p ℝ) (w : p → ℝ) :
    dotProduct u (D *ᵥ w) = dotProduct w (Dᵀ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_transpose_mul_mulVec {n p : Type*} [Fintype n] [Fintype p]
    (D : Matrix n p ℝ) (M : Matrix n n ℝ) (w : p → ℝ) :
    dotProduct (D *ᵥ w) (M *ᵥ (D *ᵥ w)) = dotProduct w ((Dᵀ * M * D) *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma dotProduct_mulVec_pos_of_posDef {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {w : n → ℝ} (hw : w ≠ 0) :
    0 < dotProduct w (M *ᵥ w) := by
  classical
  let c : n →₀ ℝ := ∑ i : n, Finsupp.single i (w i)
  have hc : ∀ i : n, c i = w i := fun i ↦ by simp [c, Finsupp.single_apply]
  have hc_ne : c ≠ 0 := by
    intro hzero
    apply hw
    ext i
    have hval := DFunLike.congr_fun hzero i
    rwa [hc, Finsupp.coe_zero, Pi.zero_apply] at hval
  have h0 := hM.2 hc_ne
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h0
  simp only [hc, star_trivial] at h0
  have hinner : ∀ i : n,
      (c.sum fun j xj ↦ w i * M i j * xj) = ∑ j : n, w i * M i j * w j := by
    intro i
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [hc]
  simp only [hinner] at h0
  have heq : (∑ i : n, ∑ j : n, w i * M i j * w j) = dotProduct w (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- When `K̂` is positive definite and `D̂₀` has full column rank (`Function.Injective D̂₀.mulVec`),
the Schur complement `D̂₀ᵀ K̂⁻¹ D̂₀` is symmetric positive definite. -/
theorem schurComplementMat_posDef {Khat : Matrix m m ℝ} (hKhat : Khat.PosDef)
    {Dhat : Matrix m r ℝ} (hDhat : Function.Injective Dhat.mulVec) :
    (schurComplementMat Khat Dhat).PosDef := by
  have hKinv_pd : Khat⁻¹.PosDef := hKhat.inv
  have hKinv_symm : Khat⁻¹ᵀ = Khat⁻¹ := hKinv_pd.isHermitian.eq
  refine ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, schurComplementMat, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hij : Khat⁻¹ b a = Khat⁻¹ a b := by
      have h := congr_fun (congr_fun hKinv_symm a) b
      simpa [Matrix.transpose_apply] using h
    rw [hij]
    ring
  · let w : r → ℝ := fun i ↦ c i
    have hw : w ≠ 0 := by
      intro hzero
      apply hc
      ext i
      exact congr_fun hzero i
    have hDw : Dhat *ᵥ w ≠ 0 := by
      intro hzero
      apply hw
      apply hDhat
      rwa [Matrix.mulVec_zero]
    have hpos := dotProduct_mulVec_pos_of_posDef hKinv_pd hDw
    have hrew : dotProduct (Dhat *ᵥ w) (Khat⁻¹ *ᵥ (Dhat *ᵥ w)) =
        c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * schurComplementMat Khat Dhat i j * cj := by
      rw [dotProduct_transpose_mul_mulVec, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, w, dotProduct, Matrix.mulVec, schurComplementMat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith

/-- **Closed-form KKT solution (`computation.tex:65-72`)**:
`kktMatrix K̂ D̂₀ *ᵥ (F*, λ*) = (0, b)`. -/
theorem kktMatrix_mulVec_kktSol [DecidableEq r] {Khat : Matrix m m ℝ} (hKhat : IsUnit Khat)
    {Dhat : Matrix m r ℝ} (hS : IsUnit (schurComplementMat Khat Dhat)) (b : r → ℝ) :
    kktMatrix Khat Dhat *ᵥ Sum.elim (kktSolFlow Khat Dhat b) (kktSolMult Khat Dhat b) =
      Sum.elim (0 : m → ℝ) b := by
  have hK_det : IsUnit Khat.det := (Matrix.isUnit_iff_isUnit_det Khat).mp hKhat
  have hS_det : IsUnit (schurComplementMat Khat Dhat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  have htop : Khat *ᵥ kktSolFlow Khat Dhat b + Dhat *ᵥ kktSolMult Khat Dhat b = 0 := by
    dsimp only [kktSolFlow, kktSolMult]
    rw [Matrix.mulVec_mulVec (M := Khat), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Khat hK_det, Matrix.one_mul, Matrix.mulVec_neg,
      ← Matrix.mulVec_mulVec (M := Dhat), add_neg_cancel]
  have hbot : Dhatᵀ *ᵥ kktSolFlow Khat Dhat b = b := by
    dsimp only [kktSolFlow]
    rw [Matrix.mulVec_mulVec (M := Dhatᵀ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change (schurComplementMat Khat Dhat * (schurComplementMat Khat Dhat)⁻¹) *ᵥ b = b
    rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
  ext (i | j)
  · simp only [kktMatrix, Matrix.fromBlocks_mulVec, Sum.elim_inl]
    exact congr_fun htop i
  · simp only [kktMatrix, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
    exact congr_fun hbot j

/-- Uniqueness of the KKT saddle-point solution `(F*, λ*)` when `K̂` is positive definite and `D̂₀`
has full column rank. -/
theorem kktMatrix_uniqueness [DecidableEq r] {Khat : Matrix m m ℝ} (hKhat : Khat.PosDef)
    {Dhat : Matrix m r ℝ} (hDhat : Function.Injective Dhat.mulVec)
    (b : r → ℝ) (F : m → ℝ) (lam : r → ℝ)
    (hkkt : kktMatrix Khat Dhat *ᵥ Sum.elim F lam = Sum.elim (0 : m → ℝ) b) :
    F = kktSolFlow Khat Dhat b ∧ lam = kktSolMult Khat Dhat b := by
  have hK_det : IsUnit Khat.det := (Matrix.isUnit_iff_isUnit_det Khat).mp hKhat.isUnit
  have hS_pd := schurComplementMat_posDef hKhat hDhat
  have hS_det : IsUnit (schurComplementMat Khat Dhat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  have htop : Khat *ᵥ F + Dhat *ᵥ lam = 0 := by
    ext i
    have hi := congr_fun hkkt (Sum.inl i)
    simpa [kktMatrix, Matrix.fromBlocks_mulVec] using hi
  have hbot : Dhatᵀ *ᵥ F = b := by
    ext j
    have hj := congr_fun hkkt (Sum.inr j)
    simpa [kktMatrix, Matrix.fromBlocks_mulVec] using hj
  have hF_lam : F = -((Khat⁻¹ * Dhat) *ᵥ lam) := by
    have h1 : Khat *ᵥ F = -(Dhat *ᵥ lam) := eq_neg_of_add_eq_zero_left htop
    calc
      F = (Khat⁻¹ * Khat) *ᵥ F := by rw [Matrix.nonsing_inv_mul Khat hK_det, Matrix.one_mulVec]
      _ = Khat⁻¹ *ᵥ (Khat *ᵥ F) := by rw [← Matrix.mulVec_mulVec]
      _ = Khat⁻¹ *ᵥ (-(Dhat *ᵥ lam)) := by rw [h1]
      _ = -((Khat⁻¹ * Dhat) *ᵥ lam) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hlam : lam = kktSolMult Khat Dhat b := by
    have hSb : -(schurComplementMat Khat Dhat *ᵥ lam) = b := by
      calc
        -(schurComplementMat Khat Dhat *ᵥ lam) = Dhatᵀ *ᵥ (-((Khat⁻¹ * Dhat) *ᵥ lam)) := by
          simp only [schurComplementMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_neg]
        _ = Dhatᵀ *ᵥ F := by rw [← hF_lam]
        _ = b := hbot
    have hSb' : schurComplementMat Khat Dhat *ᵥ lam = -b := neg_eq_iff_eq_neg.mp hSb
    calc
      lam = ((schurComplementMat Khat Dhat)⁻¹ * schurComplementMat Khat Dhat) *ᵥ lam := by
        rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]
      _ = (schurComplementMat Khat Dhat)⁻¹ *ᵥ (schurComplementMat Khat Dhat *ᵥ lam) := by
        rw [← Matrix.mulVec_mulVec]
      _ = (schurComplementMat Khat Dhat)⁻¹ *ᵥ (-b) := by rw [hSb']
      _ = kktSolMult Khat Dhat b := by rw [Matrix.mulVec_neg, kktSolMult]
  refine ⟨?_, hlam⟩
  rw [hF_lam, hlam, kktSolMult, kktSolFlow, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

/-- Optimal objective value at `F*`: `F*ᵀ K̂ F* = bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`
(`computation.tex:70, 76`). -/
theorem lcqp_minimizer_val [DecidableEq r] {Khat : Matrix m m ℝ} (hKhat : Khat.PosDef)
    {Dhat : Matrix m r ℝ} (hS : IsUnit (schurComplementMat Khat Dhat)) (b : r → ℝ) :
    dotProduct (kktSolFlow Khat Dhat b) (Khat *ᵥ kktSolFlow Khat Dhat b) =
      dotProduct b ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b) := by
  have hK_det : IsUnit Khat.det := (Matrix.isUnit_iff_isUnit_det Khat).mp hKhat.isUnit
  let w : r → ℝ := (schurComplementMat Khat Dhat)⁻¹ *ᵥ b
  have hF_eq : kktSolFlow Khat Dhat b = (Khat⁻¹ * Dhat) *ᵥ w := by
    simp only [kktSolFlow, w, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hKF : Khat *ᵥ kktSolFlow Khat Dhat b = Dhat *ᵥ w := by
    rw [hF_eq, Matrix.mulVec_mulVec (M := Khat), ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Khat hK_det, Matrix.one_mul]
  have hDF : Dhatᵀ *ᵥ kktSolFlow Khat Dhat b = b := by
    ext j
    have hj := congr_fun (kktMatrix_mulVec_kktSol hKhat.isUnit hS b) (Sum.inr j)
    simpa [kktMatrix, Matrix.fromBlocks_mulVec] using hj
  rw [hKF, hF_eq, dotProduct_mulVec_transpose, ← hF_eq, hDF, dotProduct_comm]

/-- **Constrained quadratic optimality (`computation.tex:49-51`)**:
For every feasible `F` satisfying `D̂₀ᵀ *ᵥ F = b`,
`bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b ≤ Fᵀ K̂ F`. -/
theorem lcqp_quadForm_ge [DecidableEq r] {Khat : Matrix m m ℝ} (hKhat : Khat.PosDef)
    {Dhat : Matrix m r ℝ} (hS : IsUnit (schurComplementMat Khat Dhat)) (b : r → ℝ)
    {F : m → ℝ} (hfeas : Dhatᵀ *ᵥ F = b) :
    dotProduct b ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b) ≤ dotProduct F (Khat *ᵥ F) := by
  have hK_det : IsUnit Khat.det := (Matrix.isUnit_iff_isUnit_det Khat).mp hKhat.isUnit
  have hK_symm : Khatᵀ = Khat := hKhat.isHermitian.eq
  let Fstar : m → ℝ := kktSolFlow Khat Dhat b
  have hFstar_feas : Dhatᵀ *ᵥ Fstar = b := by
    ext j
    have hj := congr_fun (kktMatrix_mulVec_kktSol hKhat.isUnit hS b) (Sum.inr j)
    simpa [Fstar, kktMatrix, Matrix.fromBlocks_mulVec] using hj
  have hKFstar : Khat *ᵥ Fstar = Dhat *ᵥ ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b) := by
    dsimp only [Fstar, kktSolFlow]
    rw [Matrix.mulVec_mulVec (M := Khat), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Khat hK_det, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have horth : dotProduct (F - Fstar) (Khat *ᵥ Fstar) = 0 := by
    rw [hKFstar, dotProduct_mulVec_transpose, Matrix.mulVec_sub, hfeas, hFstar_feas, sub_self,
      dotProduct_zero]
  have hquad_id : dotProduct F (Khat *ᵥ F) =
      dotProduct Fstar (Khat *ᵥ Fstar) + dotProduct (F - Fstar) (Khat *ᵥ (F - Fstar)) := by
    have hsym :
        dotProduct Fstar (Khat *ᵥ (F - Fstar)) = dotProduct (F - Fstar) (Khat *ᵥ Fstar) := by
      rw [← dotProduct_mulVec_symm_kkt hK_symm, dotProduct_comm]
    have hdecomp : F = Fstar + (F - Fstar) := by abel
    conv_lhs => rw [hdecomp]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym, horth]
    ring
  have hnn : 0 ≤ dotProduct (F - Fstar) (Khat *ᵥ (F - Fstar)) := by
    by_cases hdiff : F - Fstar = 0
    · simp [hdiff]
    · exact le_of_lt (dotProduct_mulVec_pos_of_posDef hKhat hdiff)
  rw [← lcqp_minimizer_val hKhat hS b, hquad_id]
  linarith

end KKTSaddlePoint

section CoupledObjectiveReduction

variable {V_obs V_un E_obs E_un N_data : Type*}

/-- **Coupled GP representer objective (`computation.tex:44-47`, Equation (22))**:
Sum over observed and unobserved edges of `F_eᵀ K_e⁻¹ F_e + log det K_e`. -/
noncomputable def coupledRepresenterObj [Fintype E_obs] [Fintype E_un]
    [Fintype N_data] [DecidableEq N_data]
    (K_obs : E_obs → Matrix N_data N_data ℝ)
    (K_un : E_un → Matrix N_data N_data ℝ)
    (F_obs : Matrix E_obs N_data ℝ)
    (F_un : Matrix E_un N_data ℝ) : ℝ :=
  (∑ e : E_obs, dotProduct (F_obs e) ((K_obs e)⁻¹ *ᵥ (F_obs e))) +
  (∑ e : E_un, dotProduct (F_un e) ((K_un e)⁻¹ *ᵥ (F_un e))) +
  (∑ e : E_obs, Real.log (K_obs e).det) +
  (∑ e : E_un, Real.log (K_un e).det)

/-- **Reduced outer objective (`computation.tex:74-79`, corrected Equation (32))**:
`bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b + ∑_{e ∈ E_obs} F_eᵀ K_e⁻¹ F_e + ∑_{e ∈ E} log det K_e`. -/
noncomputable def reducedCoupledObj [Fintype V_un] [DecidableEq V_un]
    [Fintype E_obs] [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    (G : GraphPartition V_obs V_un E_obs E_un) [DecidableEq V_obs]
    (K_obs : E_obs → Matrix N_data N_data ℝ)
    (K_un : E_un → Matrix N_data N_data ℝ)
    (F_obs : Matrix E_obs N_data ℝ) : ℝ :=
  let Dhat := G.interiorIncidenceBlock ⊗ₖ (1 : Matrix N_data N_data ℝ)
  let Khat := blockDiagPrecision K_un
  let b := rowMajorVec (G.interiorFlowRhs F_obs)
  dotProduct b ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b) +
  (∑ e : E_obs, dotProduct (F_obs e) ((K_obs e)⁻¹ *ᵥ (F_obs e))) +
  (∑ e : E_obs, Real.log (K_obs e).det) +
  (∑ e : E_un, Real.log (K_un e).det)

/-- **Reduced objective lower bound (`computation.tex:44-79`)**:
For every interior flow `F_un` obeying flow conservation `(δ₀ᵀ F)_{V_un} = 0`, the coupled GP
representer objective is bounded below by `reducedCoupledObj`. -/
theorem reducedCoupledObj_le [Fintype V_un] [DecidableEq V_un]
    [Fintype E_obs] [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    (G : GraphPartition V_obs V_un E_obs E_un) [DecidableEq V_obs]
    (K_obs : E_obs → Matrix N_data N_data ℝ)
    {K_un : E_un → Matrix N_data N_data ℝ} (hK_un : ∀ e : E_un, (K_un e).PosDef)
    (hDhat : Function.Injective (G.interiorIncidenceBlock ⊗ₖ (1 : Matrix N_data N_data ℝ)).mulVec)
    (F_obs : Matrix E_obs N_data ℝ) (F_un : Matrix E_un N_data ℝ)
    (hcons : ∀ (v : V_un) (s : N_data),
      G.graphDiv (fun e ↦ Sum.elim F_obs F_un e s) (Sum.inr v) = 0) :
    reducedCoupledObj G K_obs K_un F_obs ≤
      coupledRepresenterObj K_obs K_un F_obs F_un := by
  have hKhat_pd := blockDiagPrecision_posDef hK_un
  have hS_pd := schurComplementMat_posDef hKhat_pd hDhat
  have hfeas_mat : G.interiorIncidenceBlockᵀ * F_un = G.interiorFlowRhs F_obs :=
    (G.interiorDivergenceFree_iff F_obs F_un).mp hcons
  have hfeas_vec :
      (G.interiorIncidenceBlock ⊗ₖ (1 : Matrix N_data N_data ℝ))ᵀ *ᵥ rowMajorVec F_un =
        rowMajorVec (G.interiorFlowRhs F_obs) := by
    rw [kronecker_one_transpose_mulVec_rowMajorVec, hfeas_mat]
  have hlcqp := lcqp_quadForm_ge hKhat_pd hS_pd.isUnit
    (rowMajorVec (G.interiorFlowRhs F_obs)) hfeas_vec
  rw [quadForm_blockDiagPrecision] at hlcqp
  simp only [reducedCoupledObj, coupledRepresenterObj]
  linarith

/-- **Attainment of the reduced objective (`computation.tex:70, 74-79`)**:
Reshaping the KKT solution `F*` via `rowMajorVec.symm` yields a divergence-free interior flow
`F_un*` attaining `reducedCoupledObj`. -/
theorem reducedCoupledObj_attained [Fintype V_un] [DecidableEq V_un]
    [Fintype E_obs] [Fintype E_un] [DecidableEq E_un]
    [Fintype N_data] [DecidableEq N_data]
    (G : GraphPartition V_obs V_un E_obs E_un) [DecidableEq V_obs]
    (K_obs : E_obs → Matrix N_data N_data ℝ)
    {K_un : E_un → Matrix N_data N_data ℝ} (hK_un : ∀ e : E_un, (K_un e).PosDef)
    (hDhat : Function.Injective (G.interiorIncidenceBlock ⊗ₖ (1 : Matrix N_data N_data ℝ)).mulVec)
    (F_obs : Matrix E_obs N_data ℝ) :
    let Dhat := G.interiorIncidenceBlock ⊗ₖ (1 : Matrix N_data N_data ℝ)
    let Khat := blockDiagPrecision K_un
    let b := rowMajorVec (G.interiorFlowRhs F_obs)
    let F_un_star := rowMajorVec.symm (kktSolFlow Khat Dhat b)
    (∀ (v : V_un) (s : N_data),
      G.graphDiv (fun e ↦ Sum.elim F_obs F_un_star e s) (Sum.inr v) = 0) ∧
    coupledRepresenterObj K_obs K_un F_obs F_un_star =
      reducedCoupledObj G K_obs K_un F_obs := by
  intro Dhat Khat b F_un_star
  have hKhat_pd := blockDiagPrecision_posDef hK_un
  have hS_pd := schurComplementMat_posDef hKhat_pd hDhat
  have hfeas_vec : Dhatᵀ *ᵥ rowMajorVec F_un_star = b := by
    have hvec : rowMajorVec F_un_star = kktSolFlow Khat Dhat b :=
      rowMajorVec.apply_symm_apply _
    rw [hvec]
    ext j
    have hj := congr_fun (kktMatrix_mulVec_kktSol hKhat_pd.isUnit hS_pd.isUnit b) (Sum.inr j)
    simpa [kktMatrix, Matrix.fromBlocks_mulVec] using hj
  have hfeas_mat : G.interiorIncidenceBlockᵀ * F_un_star = G.interiorFlowRhs F_obs := by
    apply rowMajorVec.injective
    rw [← kronecker_one_transpose_mulVec_rowMajorVec]
    exact hfeas_vec
  refine ⟨(G.interiorDivergenceFree_iff F_obs F_un_star).mpr hfeas_mat, ?_⟩
  have hquad :
      (∑ e : E_un, dotProduct (F_un_star e) ((K_un e)⁻¹ *ᵥ (F_un_star e))) =
        dotProduct b ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b) := by
    rw [← quadForm_blockDiagPrecision, rowMajorVec.apply_symm_apply]
    exact lcqp_minimizer_val hKhat_pd hS_pd.isUnit b
  simp only [coupledRepresenterObj, reducedCoupledObj, hquad]
  ring

end CoupledObjectiveReduction

section WorkedInstancesAndErrata

/-- **Three-edge series circuit (`experiments.tex:5-15`, Figure 1 left)**:
Vertices `v₀ (obs 0) —e₀(obs 0)→ v₁ (un 0) —e₁(un 0)→ v₂ (un 1) —e₂(un 1)→ v₃ (obs 1)`. -/
def threeEdgeSeriesGraph : GraphPartition (Fin 2) (Fin 2) (Fin 1) (Fin 2) where
  src
    | Sum.inl 0 => Sum.inl 0
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 1
  dst
    | Sum.inl 0 => Sum.inr 0
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inl 1

/-- Non-vacuity check on `threeEdgeSeriesGraph`: the interior incidence operator `D₀ ⊗ₖ I₁` is
injective, so `schurComplementMat_posDef`, `kktMatrix_uniqueness`, and `reducedCoupledObj_attained`
all apply to this 3-edge series circuit. -/
theorem threeEdgeSeriesGraph_fullRank :
    Function.Injective
      (threeEdgeSeriesGraph.interiorIncidenceBlock ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec := by
  intro x y hxy
  have h00 := congr_fun hxy (0, 0)
  have h10 := congr_fun hxy (1, 0)
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    GraphPartition.interiorIncidenceBlock_apply, DirectedGraph.incidenceMatrix_apply,
    threeEdgeSeriesGraph, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one] at h00 h10
  norm_num at h00 h10
  ext ⟨i, s⟩
  fin_cases i <;> fin_cases s <;> dsimp <;> linarith

/-- **Counterexample for Equation (32) (`computation.tex:74-79`)**:
On a 3-edge Y-junction with `V_obs = Fin 3`, `V_un = Fin 1`, `E_obs = Fin 1`, `E_un = Fin 2`,
unit covariance blocks `K_e = I₁`, and unit observed flux `F_obs = 1`, the true unobserved-edge
quadratic form `bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b = 1 / 2`, whereas summing `bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b` over
`e ∈ E_un` (card = 2) yields `2 * (1 / 2) = 1 ≠ 1 / 2`. -/
def yJunctionErrataGraph : GraphPartition (Fin 3) (Fin 1) (Fin 1) (Fin 2) where
  src
    | Sum.inl 0 => Sum.inl 0
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 0
  dst
    | Sum.inl 0 => Sum.inr 0
    | Sum.inr 0 => Sum.inl 1
    | Sum.inr 1 => Sum.inl 2

theorem errata_eq_optimization_final_counterexample :
    let K_un : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let F_obs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Dhat := yJunctionErrataGraph.interiorIncidenceBlock ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Khat := blockDiagPrecision K_un
    let b := rowMajorVec (yJunctionErrataGraph.interiorFlowRhs F_obs)
    let trueSchurQuad := dotProduct b ((schurComplementMat Khat Dhat)⁻¹ *ᵥ b)
    let summedOverEun := ∑ _e : Fin 2, trueSchurQuad
    trueSchurQuad = (1 / 2 : ℝ) ∧ summedOverEun = 1 ∧ summedOverEun ≠ trueSchurQuad := by
  intro K_un F_obs Dhat Khat b trueSchurQuad summedOverEun
  have hKhat : Khat = 1 := by
    ext ⟨e₁, s₁⟩ ⟨e₂, s₂⟩
    fin_cases e₁ <;> fin_cases s₁ <;> fin_cases e₂ <;> fin_cases s₂ <;>
      simp [Khat, K_un, blockDiagPrecision, blockDiagCov_apply]
  have hDhat : ∀ (e : Fin 2), Dhat (e, 0) (0, 0) = -1 := by
    intro e
    fin_cases e <;>
      simp [Dhat, Matrix.kroneckerMap_apply, GraphPartition.interiorIncidenceBlock_apply,
        DirectedGraph.incidenceMatrix_apply, yJunctionErrataGraph]
  have hS : schurComplementMat Khat Dhat =
      (2 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    ext ⟨v₁, s₁⟩ ⟨v₂, s₂⟩
    fin_cases v₁; fin_cases s₁; fin_cases v₂; fin_cases s₂
    simp only [schurComplementMat, hKhat, inv_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [hDhat 0, hDhat 1]
    norm_num
  have hSinv : (schurComplementMat Khat Dhat)⁻¹ =
      ((1 / 2 : ℝ)) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext ⟨v₁, s₁⟩ ⟨v₂, s₂⟩
    fin_cases v₁; fin_cases s₁; fin_cases v₂; fin_cases s₂
    simp only [hS, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, smul_eq_mul]
    norm_num
  have hb : b (0, 0) = -1 := by
    simp [b, GraphPartition.interiorFlowRhs_def, GraphPartition.obsUnobsIncidenceBlock_apply,
      DirectedGraph.incidenceMatrix_apply, yJunctionErrataGraph, F_obs]
  have htrue : trueSchurQuad = (1 / 2 : ℝ) := by
    simp only [trueSchurQuad, hSinv, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_one, hb, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
  have hsum : summedOverEun = 1 := by
    simp only [summedOverEun, htrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  exact ⟨htrue, hsum, by linarith⟩

end WorkedInstancesAndErrata

end Papers.arxiv_2506_02337
