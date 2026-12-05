module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Wanyu Zhang, "Enhanced PDHG for
   Linear Programming with Online Preconditioning", arXiv:2506.17650,
   https://arxiv.org/abs/2506.17650. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2506_17650.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Online Preconditioned PDHG for Linear Programming

Formalizes Section 3 (*PDHG for LP with online preconditioning*) of Haihao Lu and Wanyu Zhang,
*Enhanced PDHG for Linear Programming with Online Preconditioning* (`arXiv:2506.17650`):

1. **Nonnegative diagonal preconditioner cone**: `nonnegDiagCone` on
   `EuclideanSpace ℝ (Fin n × Fin n)` and its closed-form Frobenius orthogonal projection
   `proj_nonnegDiagCone_eq`.
2. **Online preconditioned PDHG derivation (Section 3.1)**: pre-projection primal iterate
   `preProjPrimal`, primal and dual Lagrangian feedback losses (`primalFeedbackLoss`,
   `dualFeedbackLoss`), exact Frobenius gradients (`hasGradientAt_dualFeedbackLoss` everywhere and
   `hasGradientAt_primalFeedbackLoss` on the non-degenerate orthant locus), and coordinate-wise
   diagonal OGD updates (`basicPrimalPrecondUpdate_diag_eq`, `basicDualPrecondUpdate_diag_eq`).
3. **Practical algorithmic enhancements and Algorithm 1 (Section 3.2)**: PDLP primal–dual step
   `pdlpPrimalDualStep`, PDLP online feedback gradients (`hasGradientAt_pdlpPrimalFeedbackLoss`,
   `hasGradientAt_pdlpDualFeedbackLoss`), normalized online losses (`pdlpNormalizedPrimalLoss`,
   `pdlpNormalizedDualLoss`, plus `pdlpDraftNormalizedDualLoss_grad_counterexample`), infrequent
   preconditioner updates `pdlpOnlinePrecondStep` / `pdlpOnlinePrecondIter` (`Algorithm 1`),
   invariant preservation in `nonnegDiagCone`, zero-learning-rate reduction to vanilla PDHG,
   restart period carry-over `pdlpRestartEpoch_mem_nonnegDiagCone`, and concrete non-degenerate LP
   trajectory witnesses (`fin2x1_onlinePrecondPdhg_witness`).

## Main declarations

- `Papers.«arxiv-2506.17650».nonnegDiagCone`,
  `Papers.«arxiv-2506.17650».proj_nonnegDiagCone_eq`,
  `Papers.«arxiv-2506.17650».primalFeedbackLoss`,
  `Papers.«arxiv-2506.17650».dualFeedbackLoss`,
  `Papers.«arxiv-2506.17650».hasGradientAt_primalFeedbackLoss`,
  `Papers.«arxiv-2506.17650».hasGradientAt_dualFeedbackLoss`,
  `Papers.«arxiv-2506.17650».basicPrimalPrecondUpdate_diag_eq`,
  `Papers.«arxiv-2506.17650».basicDualPrecondUpdate_diag_eq`,
  `Papers.«arxiv-2506.17650».basicDualPrecondUpdate_unprojected_counterexample`,
  `Papers.«arxiv-2506.17650».pdlpPrimalDualStep`,
  `Papers.«arxiv-2506.17650».hasGradientAt_pdlpPrimalFeedbackLoss`,
  `Papers.«arxiv-2506.17650».hasGradientAt_pdlpDualFeedbackLoss`,
  `Papers.«arxiv-2506.17650».pdlpNormalizedPrimalLoss`,
  `Papers.«arxiv-2506.17650».pdlpNormalizedDualLoss`,
  `Papers.«arxiv-2506.17650».pdlpDraftNormalizedDualLoss_grad_counterexample`,
  `Papers.«arxiv-2506.17650».pdlpOnlinePrecondStep`,
  `Papers.«arxiv-2506.17650».pdlpOnlinePrecondIter`,
  `Papers.«arxiv-2506.17650».pdlpOnlinePrecondIter_mem_nonnegDiagCone`,
  `Papers.«arxiv-2506.17650».pdlpOnlinePrecondStep_of_not_dvd`,
  `Papers.«arxiv-2506.17650».pdlpOnlinePrecondStep_of_alpha_zero`,
  `Papers.«arxiv-2506.17650».fin2x1_onlinePrecondPdhg_witness`.

## Source correspondence

Formalizes Section 3 (`\label{online-pdhg}`), Subsections 3.1 (`\label{sec:basic-algo}`) and 3.2
(`\label{sec:pdlp-op}`), and Algorithm 1 (`\label{alg:pdlp-op}`) of
`draft.tex` (`arXiv:2506.17650`).

## Formalization notes

1. **Primal iterate index in normalized dual online loss**
   (`draft.tex:263-266`): Section 3.2 of `draft.tex` defines the
   normalized dual online loss as
   $\bar{\ell}^d_k(\Sigma_k) = (L(x^{k+1}, \lambda^k) - L(x^{k+1}, \lambda^{k+1}(\Sigma_k))) /
   \|b - A x^k\|^2$ using $x^{k+1}$ in the numerator rather than $x^k$ as in the unnormalized dual
   feedback $\ell^d_k(\Sigma_k) = L(x^k, \lambda^k) - L(x^k, \lambda^{k+1}(\Sigma_k))$. Whenever
   $b - A x^{k+1} \neq b - A x^k$, the gradient of that expression has left factor $b - A x^{k+1}$
   rather than $b - A x^k$ (`pdlpDraftNormalizedDualLoss_grad_counterexample`), whereas normalizing
   $\ell^d_k(\Sigma_k) / \|b - A x^k\|^2$ matches Algorithm 1 line 8
   (`hasGradientAt_pdlpNormalizedDualLoss`).
2. **Nonnegative diagonal projection in dual coordinate-wise OGD**
   (`draft.tex:203-208`): Section 3.1 of `draft.tex` drops the
   projection $\mathrm{proj}_{\mathcal{D}}$ when writing the coordinate-wise update
   $\Sigma_{k+1} = \Sigma_k + \alpha \mathrm{Diag}((b - A x^k) \circ (b - A(2 x^{k+1} - x^k)))$,
   even though $(b - A x^k)_i (b - A(2 x^{k+1} - x^k))_i$ can be negative and move $\Sigma_{k+1}$
   outside the nonnegative diagonal cone $\mathcal{D}$
   (`basicDualPrecondUpdate_unprojected_counterexample`); projecting onto `nonnegDiagCone` clamps
   diagonal entries at $0$ (`basicDualPrecondUpdate_diag_eq`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_17650

/-! ### 1. Nonnegative diagonal preconditioner cone and orthogonal projection -/

section NonnegDiagCone

/-- Closed convex cone of nonnegative diagonal `n × n` matrices in
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
def nonnegDiagCone (n : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  toSubmodule :=
    { carrier := {Q | (∀ i j, i ≠ j → toMatrix Q i j = 0) ∧ ∀ i, 0 ≤ toMatrix Q i i}
      add_mem' := by
        rintro Q₁ Q₂ ⟨hoff₁, hdiag₁⟩ ⟨hoff₂, hdiag₂⟩
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · simp only [toMatrix_add, Matrix.add_apply]
          rw [hoff₁ i j hij, hoff₂ i j hij, add_zero]
        · simp only [toMatrix_add, Matrix.add_apply]
          exact add_nonneg (hdiag₁ i) (hdiag₂ i)
      zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ ↦ le_rfl⟩
      smul_mem' := by
        rintro ⟨c, hc⟩ Q ⟨hoff, hdiag⟩
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · change c * toMatrix Q i j = 0
          rw [hoff i j hij, mul_zero]
        · change 0 ≤ c * toMatrix Q i i
          exact mul_nonneg hc (hdiag i) }
  isClosed' := by
    let pi : Fin n → Fin n → EuclideanSpace ℝ (Fin n × Fin n) → ℝ := fun i j Q ↦ Q.ofLp (i, j)
    have hpi : ∀ i j, Continuous (pi i j) :=
      fun i j ↦ PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) (i, j)
    rw [show {Q : EuclideanSpace ℝ (Fin n × Fin n) |
          (∀ i j, i ≠ j → toMatrix Q i j = 0) ∧ ∀ i, 0 ≤ toMatrix Q i i} =
        (⋂ (i : Fin n) (j : Fin n), {Q | i ≠ j → toMatrix Q i j = 0}) ∩
        (⋂ i : Fin n, {Q | 0 ≤ toMatrix Q i i}) by
      ext Q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]]
    refine IsClosed.inter ?_ (isClosed_iInter fun i ↦ isClosed_le continuous_const (hpi i i))
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [show {Q : EuclideanSpace ℝ (Fin n × Fin n) | i ≠ j → toMatrix Q i j = 0} =
          {Q | pi i j Q = 0} by ext Q; simp [hij, pi]]
      exact isClosed_eq (hpi i j) continuous_const

/-- Membership characterization for `nonnegDiagCone n`. -/
@[simp, grind =]
theorem mem_nonnegDiagCone_iff {n : ℕ} {Q : EuclideanSpace ℝ (Fin n × Fin n)} :
    Q ∈ nonnegDiagCone n ↔ (∀ i j, i ≠ j → toMatrix Q i j = 0) ∧ ∀ i, 0 ≤ toMatrix Q i i :=
  Iff.rfl

/-- A diagonal matrix `ofMatrix (Matrix.diagonal d)` lies in `nonnegDiagCone n` iff `0 ≤ d i`
for all `i`. -/
theorem ofMatrix_diagonal_mem_nonnegDiagCone_iff {n : ℕ} (d : Fin n → ℝ) :
    ofMatrix (Matrix.diagonal d) ∈ nonnegDiagCone n ↔ ∀ i, 0 ≤ d i := by
  rw [mem_nonnegDiagCone_iff]
  refine ⟨fun ⟨_, hdiag⟩ i ↦ by simpa using hdiag i, fun hd ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · simp [hij]
  · simpa using hd i

/-- The identity matrix `ofMatrix 1` belongs to `nonnegDiagCone n`. -/
theorem ofMatrix_one_mem_nonnegDiagCone (n : ℕ) :
    ofMatrix (1 : Matrix (Fin n) (Fin n) ℝ) ∈ nonnegDiagCone n := by
  rw [mem_nonnegDiagCone_iff]
  exact ⟨fun i j hij ↦ by simp [hij], fun i ↦ by simp⟩

/-- Exact Frobenius orthogonal projection onto `nonnegDiagCone n`: zeros off-diagonal entries
and replaces each diagonal entry `z_ii` with `max z_ii 0`. -/
theorem proj_nonnegDiagCone_eq {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    (nonnegDiagCone n).proj Z =
      ofMatrix (Matrix.diagonal fun i ↦ max (toMatrix Z i i) 0) := by
  let PStar : EuclideanSpace ℝ (Fin n × Fin n) :=
    ofMatrix (Matrix.diagonal fun i ↦ max (toMatrix Z i i) 0)
  have hmem : PStar ∈ nonnegDiagCone n :=
    (ofMatrix_diagonal_mem_nonnegDiagCone_iff _).mpr fun _ ↦ le_max_right _ _
  have hinner_diag : ∀ Q : EuclideanSpace ℝ (Fin n × Fin n),
      (∀ i j, i ≠ j → toMatrix Q i j = 0) →
      ⟪Z - PStar, Q⟫_ℝ = ∑ i : Fin n, (toMatrix Z i i - max (toMatrix Z i i) 0) * toMatrix Q i i :=
    fun Q hQoff ↦ by
      rw [← ofMatrix_toMatrix (Z - PStar), ← ofMatrix_toMatrix Q, inner_ofMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hQoff i j hji.symm, mul_zero])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp [PStar]
  refine ((ProperCone.eq_proj_iff (K := nonnegDiagCone n)).mpr ⟨hmem, ?_, ?_⟩).symm
  · rw [hinner_diag PStar ((mem_nonnegDiagCone_iff).mp hmem).1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [PStar, toMatrix_ofMatrix, Matrix.diagonal_apply_eq]
    rcases le_total (toMatrix Z i i) 0 with h | h
    · rw [max_eq_right h]; exact mul_zero _
    · rw [max_eq_left h, sub_self, zero_mul]
  · rw [ProperCone.mem_polar_iff_neg_mem_innerDual]
    intro Q hQ
    obtain ⟨hQoff, hQdiag⟩ := mem_nonnegDiagCone_iff.mp hQ
    change 0 ≤ ⟪Q, -(Z - PStar)⟫_ℝ
    rw [inner_neg_right, real_inner_comm, hinner_diag Q hQoff, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hnonpos : toMatrix Z i i - max (toMatrix Z i i) 0 ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
    nlinarith [hQdiag i]

end NonnegDiagCone

/-! ### 2. Online preconditioned PDHG derivation and feedback gradients (Section 3.1) -/

section BasicOnlinePDHG

/-- Pre-projection primal iterate `x^{k+1/2}(T) = x - T *ᵥ (c - Aᵀ *ᵥ lam)`. -/
def preProjPrimal {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  x - WithLp.toLp 2 (T *ᵥ (c.ofLp - Aᵀ *ᵥ lam.ofLp))

/-- Coordinatewise formula for `preProjPrimal`. -/
@[simp, grind =]
lemma preProjPrimal_apply {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (preProjPrimal c A T x lam).ofLp i =
      x.ofLp i - ∑ j : Fin n, T i j * (c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j) := by
  simp [preProjPrimal, Matrix.mulVec, dotProduct]

/-- Primal coordinate of `precondPdhgStep` is `projNonneg (preProjPrimal c A T x lam)`. -/
theorem precondPdhgStep_fst_eq_projNonneg_preProjPrimal {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (T : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (precondPdhgStep c A b T Sigma x lam).1 = projNonneg (preProjPrimal c A T x lam) := by
  rw [precondPdhgStep_fst]; rfl

/-- Primal online feedback loss `ℓ^p_k(T) = L(x^{k+1}(T), λ^k) - L(x^k, λ^k)`. -/
def primalFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  lpLagrangian c A b (projNonneg (preProjPrimal c A (toMatrix T) x lam)) lam -
    lpLagrangian c A b x lam

/-- Dual online feedback loss `ℓ^d_k(Σ) = L(x^k, λ^k) - L(x^k, λ^{k+1}(Σ))` where
`λ^{k+1}(Σ) = λ^k + Σ *ᵥ (b - A *ᵥ (2 • xNext - x^k))`. -/
def dualFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x xNext : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  lpLagrangian c A b x lam -
    lpLagrangian c A b x
      (lam + WithLp.toLp 2 (toMatrix Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))))

/-- Simplified inner-product expression for `primalFeedbackLoss`. -/
theorem primalFeedbackLoss_eq {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n)) :
    primalFeedbackLoss c A b x lam T =
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp),
        projNonneg (preProjPrimal c A (toMatrix T) x lam) - x⟫_ℝ :=
  lpLagrangian_sub_left c A b x _ lam

/-- Simplified inner-product expression for `dualFeedbackLoss`. -/
theorem dualFeedbackLoss_eq {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) :
    dualFeedbackLoss c A b x xNext lam Sigma =
      -⟪WithLp.toLp 2 (toMatrix Sigma *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))),
        b - WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ := by
  rw [dualFeedbackLoss, lpLagrangian_sub_right, add_sub_cancel_left]

/-- Coordinatewise indicator `𝕀(y ≥ 0)` equal to `1` if `0 ≤ y_j` and `0` otherwise. -/
def activeOrthantIndicator {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun j ↦ if 0 ≤ y.ofLp j then 1 else 0

/-- Online primal feedback gradient
`∇ℓ^p_k(T) = -[(c - Aᵀ λ^k) ∘ 𝕀(x^{k+1/2}(T) ≥ 0)] (c - Aᵀ λ^k)ᵀ`. -/
def primalFeedbackGrad {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n)) : EuclideanSpace ℝ (Fin n × Fin n) :=
  let g : Fin n → ℝ := fun j ↦ c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j;
  let ind := activeOrthantIndicator (preProjPrimal c A (toMatrix T) x lam);
  -ofMatrix (Matrix.vecMulVec (fun j ↦ g j * ind j) g)

/-- Online dual feedback gradient
`∇ℓ^d_k(Σ) = -(b - A x^k) (b - A (2 x^{k+1} - x^k))ᵀ`. -/
def dualFeedbackGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m × Fin m) :=
  -ofMatrix (Matrix.vecMulVec (fun i ↦ b.ofLp i - (A *ᵥ x.ofLp) i)
    (fun i ↦ b.ofLp i - (A *ᵥ (2 • xNext.ofLp - x.ofLp)) i))

private lemma hasGradientAt_neg_inner_toMatrix_mulVec {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ) (P : EuclideanSpace ℝ (Fin m × Fin n)) :
    HasGradientAt
      (fun Q : EuclideanSpace ℝ (Fin m × Fin n) ↦
        -⟪WithLp.toLp 2 (toMatrix Q *ᵥ v), WithLp.toLp 2 u⟫_ℝ)
      (-ofMatrix (Matrix.vecMulVec u v)) P := by
  let L : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Q ↦ -⟪WithLp.toLp 2 (toMatrix Q *ᵥ v), WithLp.toLp 2 u⟫_ℝ
        map_add' := fun Q₁ Q₂ ↦ by
          have hadd : WithLp.toLp 2 (toMatrix (Q₁ + Q₂) *ᵥ v) =
              WithLp.toLp 2 (toMatrix Q₁ *ᵥ v) + WithLp.toLp 2 (toMatrix Q₂ *ᵥ v) := by
            ext i; simp [Matrix.add_mulVec]
          rw [hadd, inner_add_left]; ring
        map_smul' := fun r Q ↦ by
          have hsmul : WithLp.toLp 2 (toMatrix (r • Q) *ᵥ v) =
              r • WithLp.toLp 2 (toMatrix Q *ᵥ v) := by
            ext i; simp [Matrix.smul_mulVec]
          rw [hsmul, inner_smul_left]; simp }
  rw [hasGradientAt_iff_hasFDerivAt]
  refine L.hasFDerivAt.congr_fderiv ?_
  ext H
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    InnerProductSpace.toDual_apply_apply]
  rw [← ofMatrix_toMatrix H, inner_neg_left, inner_ofMatrix]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toMatrix_ofMatrix,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Exact Frobenius gradient of `dualFeedbackLoss` at every matrix `Sigma`. -/
theorem hasGradientAt_dualFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) :
    HasGradientAt (dualFeedbackLoss c A b x xNext lam)
      (dualFeedbackGrad A b x xNext) Sigma := by
  have hfun : dualFeedbackLoss c A b x xNext lam =
      fun Q ↦ -⟪WithLp.toLp 2 (toMatrix Q *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))),
        WithLp.toLp 2 (b.ofLp - A *ᵥ x.ofLp)⟫_ℝ := by
    ext Q; rw [dualFeedbackLoss_eq]; rfl
  rw [hfun]
  exact hasGradientAt_neg_inner_toMatrix_mulVec _ _ Sigma

private lemma differentiable_affine_row {n : ℕ} (a b : ℝ) (g : Fin n → ℝ) (j : Fin n) :
    Differentiable ℝ (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
      a + b * ∑ k : Fin n, toMatrix Q j k * g k) :=
  Differentiable.add (differentiable_const a)
    (Differentiable.mul (differentiable_const b)
      (Differentiable.fun_sum fun k _ ↦
        (PiLp.proj 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, k)).differentiable.mul_const (g k)))

private lemma hasFDerivAt_finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    {f : ι → E → F} {f' : ι → E →L[ℝ] F} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_scaled_primal_feedback {m n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n))
    (hnondeg : ∀ j : Fin n, (preProjPrimal c A (s • toMatrix T) x lam).ofLp j ≠ 0) :
    HasGradientAt
      (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp),
          projNonneg (preProjPrimal c A (s • toMatrix Q) x lam) - x⟫_ℝ)
      (-s • ofMatrix (Matrix.vecMulVec
        (fun j ↦ (c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j) *
          activeOrthantIndicator (preProjPrimal c A (s • toMatrix T) x lam) j)
        (fun j ↦ c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j))) T := by
  let g : Fin n → ℝ := fun j ↦ c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j
  let ind := activeOrthantIndicator (preProjPrimal c A (s • toMatrix T) x lam)
  let y : Fin n → EuclideanSpace ℝ (Fin n × Fin n) → ℝ :=
    fun j Q ↦ (preProjPrimal c A (s • toMatrix Q) x lam).ofLp j
  have hy_aff : ∀ j (Q : EuclideanSpace ℝ (Fin n × Fin n)),
      y j Q = x.ofLp j + (-s) * ∑ k : Fin n, toMatrix Q j k * g k := fun j Q ↦ by
    simp only [y, g, preProjPrimal_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hy_cont : ∀ j, Continuous (y j) := fun j ↦ by
    have hfun : y j = fun Q ↦ x.ofLp j + (-s) * ∑ k : Fin n, toMatrix Q j k * g k :=
      funext (hy_aff j)
    rw [hfun]; exact (differentiable_affine_row (x.ofLp j) (-s) g j).continuous
  have hdiff_rhs : ∀ j, Differentiable ℝ
      (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
        -s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k) := fun j ↦ by
    simpa using differentiable_affine_row 0 (-s * (g j * ind j)) g j
  have hcoord : ∀ j : Fin n,
      HasFDerivAt (fun Q ↦ g j * (max (y j Q) 0 - x.ofLp j))
        (fderiv ℝ (fun Q ↦ -s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k) T) T :=
    fun j ↦ by
      rcases lt_or_gt_of_ne (hnondeg j) with hneg | hpos
      · have hneg' : y j T < 0 := hneg
        have hind0 : ind j = 0 := by
          dsimp only [ind, activeOrthantIndicator]; split_ifs <;> linarith
        have hrhs0 : fderiv ℝ
            (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
              -s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k) T = 0 := by
          simp [hind0]
        have hev : (fun Q ↦ g j * (max (y j Q) 0 - x.ofLp j)) =ᶠ[nhds T]
            fun _ ↦ g j * (0 - x.ofLp j) := by
          filter_upwards [(hy_cont j).continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg')]
            with Q hQ
          rw [max_eq_right (le_of_lt hQ)]
        rw [hrhs0]
        exact (hasFDerivAt_const (g j * (0 - x.ofLp j)) T).congr_of_eventuallyEq hev
      · have hpos' : 0 < y j T := hpos
        have hind1 : ind j = 1 := by
          dsimp only [ind, activeOrthantIndicator]; split_ifs <;> linarith
        have hev : (fun Q ↦ g j * (max (y j Q) 0 - x.ofLp j)) =ᶠ[nhds T]
            fun Q ↦ -s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k := by
          filter_upwards [(hy_cont j).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos')]
            with Q hQ
          rw [max_eq_left (le_of_lt hQ), hy_aff, hind1]
          ring
        exact (hdiff_rhs j T).hasFDerivAt.congr_of_eventuallyEq hev
  have hsum : HasFDerivAt
      (fun Q ↦ ∑ j : Fin n, g j * (max (y j Q) 0 - x.ofLp j))
      (∑ j : Fin n,
        fderiv ℝ (fun Q ↦ -s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k) T) T :=
    hasFDerivAt_finset_sum Finset.univ fun j _ ↦ hcoord j
  have hlin : HasGradientAt
      (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
        -⟪WithLp.toLp 2 ((s • toMatrix Q) *ᵥ g), WithLp.toLp 2 (fun j ↦ g j * ind j)⟫_ℝ)
      (-s • ofMatrix (Matrix.vecMulVec (fun j ↦ g j * ind j) g)) T := by
    have h1 : HasFDerivAt
        (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
          -⟪WithLp.toLp 2 (toMatrix Q *ᵥ g), WithLp.toLp 2 (fun j ↦ g j * ind j)⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin n)))
          (-ofMatrix (Matrix.vecMulVec (fun j ↦ g j * ind j) g))) (s • T) :=
      hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_neg_inner_toMatrix_mulVec (fun j ↦ g j * ind j) g (s • T))
    have hcomp : (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
          -⟪WithLp.toLp 2 ((s • toMatrix Q) *ᵥ g), WithLp.toLp 2 (fun j ↦ g j * ind j)⟫_ℝ) =
        (fun Q ↦ -⟪WithLp.toLp 2 (toMatrix Q *ᵥ g), WithLp.toLp 2 (fun j ↦ g j * ind j)⟫_ℝ) ∘
          fun Q ↦ s • Q := by
      ext Q; simp [toMatrix_smul]
    rw [hasGradientAt_iff_hasFDerivAt, hcomp]
    refine (h1.comp T ((hasFDerivAt_id T).const_smul s)).congr_fderiv ?_
    ext H
    simp [smul_neg, neg_smul]
  rw [hasGradientAt_iff_hasFDerivAt] at hlin ⊢
  have hfun_eq : (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
      ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp),
        projNonneg (preProjPrimal c A (s • toMatrix Q) x lam) - x⟫_ℝ) =
      fun Q ↦ ∑ j : Fin n, g j * (max (y j Q) 0 - x.ofLp j) := by
    ext Q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
      projNonneg_apply, g, y, mul_comm]
  rw [hfun_eq]
  have hf23 : (fun Q : EuclideanSpace ℝ (Fin n × Fin n) ↦
      -⟪WithLp.toLp 2 ((s • toMatrix Q) *ᵥ g), WithLp.toLp 2 (fun j ↦ g j * ind j)⟫_ℝ) =
      fun Q ↦ ∑ j : Fin n, (-s * (g j * ind j) * ∑ k : Fin n, toMatrix Q j k * g k) := by
    ext Q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Finset.mul_sum]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hf23] at hlin
  exact hsum.congr_fderiv
    ((hasFDerivAt_finset_sum Finset.univ fun j _ ↦ (hdiff_rhs j T).hasFDerivAt).unique hlin)

/-- Exact Frobenius gradient of `primalFeedbackLoss` at every matrix `T` where all coordinates
of the pre-projection iterate `x^{k+1/2}(T) = x - T (c - Aᵀ λ)` are nonzero. -/
theorem hasGradientAt_primalFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n))
    (hnondeg : ∀ j : Fin n, (preProjPrimal c A (toMatrix T) x lam).ofLp j ≠ 0) :
    HasGradientAt (primalFeedbackLoss c A b x lam)
      (primalFeedbackGrad c A x lam T) T := by
  have hfun : primalFeedbackLoss c A b x lam =
      fun Q ↦ ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp),
        projNonneg (preProjPrimal c A ((1 : ℝ) • toMatrix Q) x lam) - x⟫_ℝ := by
    ext Q; simp [primalFeedbackLoss_eq]
  rw [hfun]
  have h1 := hasGradientAt_scaled_primal_feedback c A 1 x lam T (by simpa using hnondeg)
  simpa [primalFeedbackGrad] using h1

/-- Projected online gradient descent update of the primal preconditioner onto `nonnegDiagCone n`.
-/
def basicPrimalPrecondUpdate {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (alpha : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin n × Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  (nonnegDiagCone n).proj (T - alpha • primalFeedbackGrad c A x lam T)

/-- Projected online gradient descent update of the dual preconditioner onto `nonnegDiagCone m`. -/
def basicDualPrecondUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) : EuclideanSpace ℝ (Fin m × Fin m) :=
  (nonnegDiagCone m).proj (Sigma - alpha • dualFeedbackGrad A b x xNext)

/-- Coordinate-wise diagonal formula for `basicPrimalPrecondUpdate` (Section 3.1): when
`T = ofMatrix (Matrix.diagonal tau)` with `0 ≤ tau` and `0 ≤ alpha`, the primal update is
automatically nonnegative diagonal and equals
`Diag(tau + alpha * ((c - Aᵀ λ) ∘ 𝕀(x^{k+1/2} ≥ 0)) ∘ (c - Aᵀ λ))`. -/
theorem basicPrimalPrecondUpdate_diag_eq {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) {alpha : ℝ} (halpha : 0 ≤ alpha)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    {tau : Fin n → ℝ} (htau : ∀ j, 0 ≤ tau j) :
    basicPrimalPrecondUpdate c A alpha x lam (ofMatrix (Matrix.diagonal tau)) =
      ofMatrix (Matrix.diagonal fun j ↦
        tau j + alpha * ((c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j) *
          activeOrthantIndicator (preProjPrimal c A (Matrix.diagonal tau) x lam) j *
          (c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j))) := by
  rw [basicPrimalPrecondUpdate, proj_nonnegDiagCone_eq]
  congr 1; ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [toMatrix_sub, toMatrix_ofMatrix, toMatrix_smul, primalFeedbackGrad, toMatrix_neg,
      Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    rw [mul_neg, sub_neg_eq_add]
    have hterm : 0 ≤ alpha * ((c.ofLp i - (Aᵀ *ᵥ lam.ofLp) i) *
        activeOrthantIndicator (preProjPrimal c A (Matrix.diagonal tau) x lam) i *
        (c.ofLp i - (Aᵀ *ᵥ lam.ofLp) i)) := by
      have hind : 0 ≤ activeOrthantIndicator (preProjPrimal c A (Matrix.diagonal tau) x lam) i := by
        simp only [activeOrthantIndicator]; split_ifs <;> norm_num
      have hsq : (c.ofLp i - (Aᵀ *ᵥ lam.ofLp) i) *
          activeOrthantIndicator (preProjPrimal c A (Matrix.diagonal tau) x lam) i *
          (c.ofLp i - (Aᵀ *ᵥ lam.ofLp) i) =
          activeOrthantIndicator (preProjPrimal c A (Matrix.diagonal tau) x lam) i *
            (c.ofLp i - (Aᵀ *ᵥ lam.ofLp) i) ^ 2 := by ring
      rw [hsq]; exact mul_nonneg halpha (mul_nonneg hind (sq_nonneg _))
    exact max_eq_left (by linarith [htau i, hterm])
  · simp [hij]

/-- Coordinate-wise diagonal formula for `basicDualPrecondUpdate`: projecting onto
`nonnegDiagCone m` yields `Diag(max (sigma + alpha * (b - A x) ∘ (b - A (2 xNext - x)), 0))`. -/
theorem basicDualPrecondUpdate_diag_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (sigma : Fin m → ℝ) :
    basicDualPrecondUpdate A b alpha x xNext (ofMatrix (Matrix.diagonal sigma)) =
      ofMatrix (Matrix.diagonal fun i ↦
        max (sigma i + alpha * ((b.ofLp i - (A *ᵥ x.ofLp) i) *
          (b.ofLp i - (A *ᵥ (2 • xNext.ofLp - x.ofLp)) i))) 0) := by
  rw [basicDualPrecondUpdate, proj_nonnegDiagCone_eq]
  congr 1; ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [dualFeedbackGrad, Matrix.vecMulVec_apply, sub_neg_eq_add]
  · simp [hij]

/-- Counterexample showing that omitting the projection onto `nonnegDiagCone` in the Section 3.1
coordinate-wise dual OGD update (`draft.tex:203-208`) can push a
diagonal entry strictly below `0`, even starting from positive-definite identity preconditioners
`(T₀, Σ₀) = (I₂, I₁)` with `x¹` produced by `precondPdhgStep` and `α = 1 / 4 > 0`. -/
theorem basicDualPrecondUpdate_unprojected_counterexample :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (x0 : EuclideanSpace ℝ (Fin 2))
      (lam0 : EuclideanSpace ℝ (Fin 1)) (alpha : ℝ)
      (T0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) (Sigma0 : EuclideanSpace ℝ (Fin 1 × Fin 1)),
      0 < alpha ∧
      T0 ∈ nonnegDiagCone 2 ∧ (toMatrix T0).PosDef ∧
      Sigma0 ∈ nonnegDiagCone 1 ∧ (toMatrix Sigma0).PosDef ∧
      let x1 := (precondPdhgStep c A b (toMatrix T0) (toMatrix Sigma0) x0 lam0).1
      let unproj := Sigma0 - alpha • dualFeedbackGrad A b x0 x1
      toMatrix unproj 0 0 = -1 ∧
      unproj ∉ nonnegDiagCone 1 ∧
      basicDualPrecondUpdate A b alpha x0 x1 Sigma0 ∈ nonnegDiagCone 1 ∧
      toMatrix (basicDualPrecondUpdate A b alpha x0 x1 Sigma0) 0 0 = 0 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  let lam0 : EuclideanSpace ℝ (Fin 1) := 0
  let alpha : ℝ := 1 / 4
  let T0 : EuclideanSpace ℝ (Fin 2 × Fin 2) := ofMatrix 1
  let Sigma0 : EuclideanSpace ℝ (Fin 1 × Fin 1) := ofMatrix 1
  have hx1 : (precondPdhgStep c A b (toMatrix T0) (toMatrix Sigma0) x0 lam0).1 =
      WithLp.toLp 2 ![2, 0] := by
    ext j; fin_cases j <;>
    · simp only [precondPdhgStep_fst, projNonneg_apply, WithLp.ofLp_sub, Pi.sub_apply,
        toMatrix_ofMatrix, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_one, c, A, x0, lam0, T0]
      norm_num
  have hdiag : toMatrix (Sigma0 - alpha • dualFeedbackGrad A b x0
      (precondPdhgStep c A b (toMatrix T0) (toMatrix Sigma0) x0 lam0).1) 0 0 = -1 := by
    rw [hx1]
    simp only [dualFeedbackGrad, toMatrix_sub, toMatrix_smul, toMatrix_neg, toMatrix_ofMatrix,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      two_smul, Pi.add_apply, Pi.sub_apply, A, b, x0, alpha, Sigma0]
    norm_num
  have hnotmem : Sigma0 - alpha • dualFeedbackGrad A b x0
      (precondPdhgStep c A b (toMatrix T0) (toMatrix Sigma0) x0 lam0).1 ∉ nonnegDiagCone 1 := by
    intro hmem
    have h0 := (mem_nonnegDiagCone_iff.mp hmem).2 0
    linarith
  have hproj0 : toMatrix (basicDualPrecondUpdate A b alpha x0
      (precondPdhgStep c A b (toMatrix T0) (toMatrix Sigma0) x0 lam0).1 Sigma0) 0 0 = 0 := by
    rw [basicDualPrecondUpdate, proj_nonnegDiagCone_eq, toMatrix_ofMatrix,
      Matrix.diagonal_apply_eq, hdiag]
    norm_num
  refine ⟨c, A, b, x0, lam0, alpha, T0, Sigma0, by norm_num [alpha],
    ofMatrix_one_mem_nonnegDiagCone 2, by simpa [T0] using Matrix.PosDef.one,
    ofMatrix_one_mem_nonnegDiagCone 1, by simpa [Sigma0] using Matrix.PosDef.one,
    hdiag, hnotmem, ProperCone.proj_mem _ _, hproj0⟩

end BasicOnlinePDHG

/-! ### 3. PDLP integration, normalized online loss, and Algorithm 1 (Section 3.2) -/

section PDLPOnlinePreconditioning

/-- Pre-projection primal iterate in PDLP with adaptive stepsize `eta` and primal weight `omega`:
`x^{k+1/2}(T) = x - (eta / omega) • T *ᵥ (c - Aᵀ *ᵥ lam)`. -/
def pdlpPreProjPrimal {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (eta omega : ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  preProjPrimal c A ((eta / omega) • T) x lam

/-- One-step PDHG iteration in PDLP with adaptive stepsize `eta`, primal weight `omega`, and
preconditioners `(T, Sigma)` (Equation `\eqref{pdlp}`). -/
def pdlpPrimalDualStep {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let xNext := projNonneg (pdlpPreProjPrimal c A eta omega T x lam)
  (xNext,
    lam + WithLp.toLp 2 (((eta * omega) • Sigma) *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))))

/-- Equivalence between `pdlpPrimalDualStep` and `precondPdhgStep` with rescaled preconditioners
`((eta / omega) • T, (eta * omega) • Sigma)`. -/
theorem pdlpPrimalDualStep_eq_precondPdhgStep {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdlpPrimalDualStep c A b eta omega T Sigma x lam =
      precondPdhgStep c A b ((eta / omega) • T) ((eta * omega) • Sigma) x lam := by
  rw [precondPdhgStep_def]; rfl

/-- PDLP primal online feedback loss `L(x^{k+1}_{PDLP}(T), λ^k) - L(x^k, λ^k)`. -/
def pdlpPrimalFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  lpLagrangian c A b (projNonneg (pdlpPreProjPrimal c A eta omega (toMatrix T) x lam)) lam -
    lpLagrangian c A b x lam

/-- PDLP dual online feedback loss `L(x^k, λ^k) - L(x^k, λ^{k+1}_{PDLP}(Σ))`. -/
def pdlpDualFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  lpLagrangian c A b x lam -
    lpLagrangian c A b x
      (lam + WithLp.toLp 2
        (((eta * omega) • toMatrix Sigma) *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))))

/-- PDLP online primal feedback gradient (Equation `\eqref{pdlp-ongrad}`). -/
def pdlpPrimalFeedbackGrad {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (eta omega : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n)) : EuclideanSpace ℝ (Fin n × Fin n) :=
  let g : Fin n → ℝ := fun j ↦ c.ofLp j - (Aᵀ *ᵥ lam.ofLp) j;
  let ind := activeOrthantIndicator (pdlpPreProjPrimal c A eta omega (toMatrix T) x lam);
  -(eta / omega) • ofMatrix (Matrix.vecMulVec (fun j ↦ g j * ind j) g)

/-- PDLP online dual feedback gradient (Equation `\eqref{pdlp-ongrad}`). -/
def pdlpDualFeedbackGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (eta omega : ℝ) (x xNext : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin m) :=
  -(eta * omega) • ofMatrix (Matrix.vecMulVec (fun i ↦ b.ofLp i - (A *ᵥ x.ofLp) i)
    (fun i ↦ b.ofLp i - (A *ᵥ (2 • xNext.ofLp - x.ofLp)) i))

/-- Exact Frobenius gradient of `pdlpDualFeedbackLoss` at every matrix `Sigma`. -/
theorem hasGradientAt_pdlpDualFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) :
    HasGradientAt (pdlpDualFeedbackLoss c A b eta omega x xNext lam)
      (pdlpDualFeedbackGrad A b eta omega x xNext) Sigma := by
  have hfun : pdlpDualFeedbackLoss c A b eta omega x xNext lam =
      (dualFeedbackLoss c A b x xNext lam) ∘ fun Q ↦ (eta * omega) • Q := by
    ext Q; simp [pdlpDualFeedbackLoss, dualFeedbackLoss, toMatrix_smul]
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  have h1 : HasFDerivAt (dualFeedbackLoss c A b x xNext lam)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin m)))
        (dualFeedbackGrad A b x xNext)) ((eta * omega) • Sigma) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_dualFeedbackLoss c A b x xNext lam ((eta * omega) • Sigma))
  refine (h1.comp Sigma ((hasFDerivAt_id Sigma).const_smul (eta * omega))).congr_fderiv ?_
  ext H
  simp [pdlpDualFeedbackGrad, dualFeedbackGrad, smul_neg, neg_smul]

/-- Exact Frobenius gradient of `pdlpPrimalFeedbackLoss` on the non-degenerate orthant locus
`∀ j, (pdlpPreProjPrimal c A eta omega (toMatrix T) x lam).ofLp j ≠ 0`. -/
theorem hasGradientAt_pdlpPrimalFeedbackLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n))
    (hnondeg : ∀ j : Fin n, (pdlpPreProjPrimal c A eta omega (toMatrix T) x lam).ofLp j ≠ 0) :
    HasGradientAt (pdlpPrimalFeedbackLoss c A b eta omega x lam)
      (pdlpPrimalFeedbackGrad c A eta omega x lam T) T := by
  have hfun : pdlpPrimalFeedbackLoss c A b eta omega x lam =
      fun Q ↦ ⟪c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp),
        projNonneg (preProjPrimal c A ((eta / omega) • toMatrix Q) x lam) - x⟫_ℝ := by
    ext Q; exact lpLagrangian_sub_left c A b x _ lam
  rw [hfun]
  exact hasGradientAt_scaled_primal_feedback c A (eta / omega) x lam T hnondeg

/-- Normalized primal online loss `ℓ̄^p_k(T) = (L(x^{k+1}(T), λ^k) - L(x^k, λ^k)) / ‖c - Aᵀ λ^k‖²`.
-/
def pdlpNormalizedPrimalLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  pdlpPrimalFeedbackLoss c A b eta omega x lam T /
    ‖c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ ^ 2

/-- Normalized dual online loss `ℓ̄^d_k(Σ) = (L(x^k, λ^k) - L(x^k, λ^{k+1}(Σ))) / ‖b - A x^k‖²`
consistent with Equation `\eqref{def-loss}`, Equation `\eqref{pdlp-ongrad}`, and Algorithm 1 line 8.
-/
def pdlpNormalizedDualLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  pdlpDualFeedbackLoss c A b eta omega x xNext lam Sigma /
    ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2

/-- Literal formula from Section 3.2 of `draft.tex` evaluating the numerator of the normalized
dual online loss at `xNext` rather than `x`:
`(L(x^{k+1}, λ^k) - L(x^{k+1}, λ^{k+1}(Σ))) / ‖b - A x^k‖²`. -/
def pdlpDraftNormalizedDualLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  (lpLagrangian c A b xNext lam -
      lpLagrangian c A b xNext
        (lam + WithLp.toLp 2
          (((eta * omega) • toMatrix Sigma) *ᵥ (b.ofLp - A *ᵥ (2 • xNext.ofLp - x.ofLp))))) /
    ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2

/-- Exact gradient of `pdlpNormalizedPrimalLoss`, matching Algorithm 1 line 8. -/
theorem hasGradientAt_pdlpNormalizedPrimalLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin n × Fin n))
    (hnondeg : ∀ j : Fin n, (pdlpPreProjPrimal c A eta omega (toMatrix T) x lam).ofLp j ≠ 0) :
    HasGradientAt (pdlpNormalizedPrimalLoss c A b eta omega x lam)
      ((‖c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ ^ 2)⁻¹ •
        pdlpPrimalFeedbackGrad c A eta omega x lam T) T := by
  have hfun : pdlpNormalizedPrimalLoss c A b eta omega x lam =
      fun Q ↦ (‖c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ ^ 2)⁻¹ *
        pdlpPrimalFeedbackLoss c A b eta omega x lam Q := by
    ext Q; simp [pdlpNormalizedPrimalLoss, div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  have h1 : HasFDerivAt (pdlpPrimalFeedbackLoss c A b eta omega x lam)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin n)))
        (pdlpPrimalFeedbackGrad c A eta omega x lam T)) T :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_pdlpPrimalFeedbackLoss c A b eta omega x lam T hnondeg)
  refine (h1.const_mul _).congr_fderiv ?_
  ext H; simp

/-- Exact gradient of `pdlpNormalizedDualLoss`, matching Algorithm 1 line 8. -/
theorem hasGradientAt_pdlpNormalizedDualLoss {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eta omega : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (Sigma : EuclideanSpace ℝ (Fin m × Fin m)) :
    HasGradientAt (pdlpNormalizedDualLoss c A b eta omega x xNext lam)
      ((‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)⁻¹ •
        pdlpDualFeedbackGrad A b eta omega x xNext) Sigma := by
  have hfun : pdlpNormalizedDualLoss c A b eta omega x xNext lam =
      fun Q ↦ (‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)⁻¹ *
        pdlpDualFeedbackLoss c A b eta omega x xNext lam Q := by
    ext Q; simp [pdlpNormalizedDualLoss, div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  have h1 : HasFDerivAt (pdlpDualFeedbackLoss c A b eta omega x xNext lam)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin m)))
        (pdlpDualFeedbackGrad A b eta omega x xNext)) Sigma :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_pdlpDualFeedbackLoss c A b eta omega x xNext lam Sigma)
  refine (h1.const_mul _).congr_fderiv ?_
  ext H; simp

/-- Counterexample showing that `pdlpDraftNormalizedDualLoss` (using `xNext` in the Lagrangian
difference, `draft.tex:263-266`) has gradient
`-η ω (b - A xNext)(b - A(2 xNext - x))ᵀ / ‖b - A x‖²`, which differs from Algorithm 1 line 8
(`pdlpDualFeedbackGrad / ‖b - A x‖²`) even when `T = I₁`, `Σ = I₁`, `η = ω = 1`,
`‖b - A x‖ > 0`, and `xNext` is produced by `pdlpPrimalDualStep`. -/
theorem pdlpDraftNormalizedDualLoss_grad_counterexample :
    ∃ (c x : EuclideanSpace ℝ (Fin 1)) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (b lam : EuclideanSpace ℝ (Fin 1)) (T Sigma : EuclideanSpace ℝ (Fin 1 × Fin 1)),
      T ∈ nonnegDiagCone 1 ∧ (toMatrix T).PosDef ∧
      Sigma ∈ nonnegDiagCone 1 ∧ (toMatrix Sigma).PosDef ∧
      0 < ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ∧
      let xNext := (pdlpPrimalDualStep c A b 1 1 (toMatrix T) (toMatrix Sigma) x lam).1
      let gDraft := (‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)⁻¹ •
        (-ofMatrix (Matrix.vecMulVec (fun i ↦ b.ofLp i - (A *ᵥ xNext.ofLp) i)
          (fun i ↦ b.ofLp i - (A *ᵥ (2 • xNext.ofLp - x.ofLp)) i)))
      HasGradientAt (pdlpDraftNormalizedDualLoss c A b 1 1 x xNext lam) gDraft Sigma ∧
      gDraft ≠ (‖b -
        WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)⁻¹ • pdlpDualFeedbackGrad A b 1 1 x xNext := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  let T : EuclideanSpace ℝ (Fin 1 × Fin 1) := ofMatrix 1
  let Sigma : EuclideanSpace ℝ (Fin 1 × Fin 1) := ofMatrix 1
  have hnorm1 : ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [b, A, x]
  have hnorm_pos : 0 < ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ := by
    nlinarith [norm_nonneg (b - WithLp.toLp 2 (A *ᵥ x.ofLp)), hnorm1]
  have hxNext : (pdlpPrimalDualStep c A b 1 1 (toMatrix T) (toMatrix Sigma) x lam).1 =
      WithLp.toLp 2 ![2] := by
    ext j; fin_cases j
    simp only [pdlpPrimalDualStep, pdlpPreProjPrimal, preProjPrimal_apply, projNonneg_apply,
      one_div_one, one_smul, toMatrix_ofMatrix, Matrix.one_apply, Fin.sum_univ_one,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, c, A, x, lam, T]
    norm_num
  refine ⟨c, x, A, b, lam, T, Sigma,
    ofMatrix_one_mem_nonnegDiagCone 1, by simpa [T] using Matrix.PosDef.one,
    ofMatrix_one_mem_nonnegDiagCone 1, by simpa [Sigma] using Matrix.PosDef.one,
    hnorm_pos, ?_, ?_⟩
  · dsimp only
    rw [hnorm1, inv_one, one_smul]
    have hfun : pdlpDraftNormalizedDualLoss c A b 1 1 x
          (pdlpPrimalDualStep c A b 1 1 (toMatrix T) (toMatrix Sigma) x lam).1 lam =
        fun Q ↦ -⟪WithLp.toLp 2 (toMatrix Q *ᵥ (b.ofLp - A *ᵥ
            (2 • (pdlpPrimalDualStep c A b 1 1 (toMatrix T) (toMatrix Sigma) x lam).1.ofLp -
              x.ofLp))),
          WithLp.toLp 2 (b.ofLp - A *ᵥ
            (pdlpPrimalDualStep c A b 1 1 (toMatrix T) (toMatrix Sigma) x lam).1.ofLp)⟫_ℝ := by
      ext Q
      rw [pdlpDraftNormalizedDualLoss, hnorm1, div_one, lpLagrangian_sub_right,
        add_sub_cancel_left]
      simp
    rw [hfun]
    exact hasGradientAt_neg_inner_toMatrix_mulVec _ _ Sigma
  · dsimp only
    intro heq
    have h00 := congrArg (fun Q : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ toMatrix Q 0 0) heq
    rw [hnorm1, hxNext] at h00
    simp only [pdlpDualFeedbackGrad, toMatrix_neg, toMatrix_smul, toMatrix_ofMatrix,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.one_apply, two_smul, x, A, b] at h00
    norm_num at h00

/-- State `(x^k, λ^k, T_k, Σ_k)` of Algorithm 1 (`alg:pdlp-op`). -/
abbrev OnlinePrecondState (m n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin n × Fin n) × EuclideanSpace ℝ (Fin m × Fin m)

/-- One step of Algorithm 1 (`alg:pdlp-op`): performs `pdlpPrimalDualStep`, and when `phi ∣ k`
(i.e. `k % phi = 0`), updates `(T_k, Σ_k)` via projected OGD with optional squared-norm
normalization (`useNorm`) and learning rate `alpha`. -/
def pdlpOnlinePrecondStep {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ) (useNorm : Bool)
    (omega eta : ℝ) (k : ℕ) (st : OnlinePrecondState m n) : OnlinePrecondState m n :=
  let (x, lam, T, Sigma) := st
  let (xNext, lamNext) := pdlpPrimalDualStep c A b eta omega (toMatrix T) (toMatrix Sigma) x lam
  if k % phi ≠ 0 then
    (xNext, lamNext, T, Sigma)
  else
    let gp0 := pdlpPrimalFeedbackGrad c A eta omega x lam T
    let gd0 := pdlpDualFeedbackGrad A b eta omega x xNext
    let gp := if useNorm then (‖c - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ ^ 2)⁻¹ • gp0 else gp0
    let gd := if useNorm then (‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)⁻¹ • gd0 else gd0
    (xNext, lamNext,
      (nonnegDiagCone n).proj (T - alpha • gp),
      (nonnegDiagCone m).proj (Sigma - alpha • gd))

/-- Multi-step trajectory of Algorithm 1 (`alg:pdlp-op`) initialized with `T_0 = I_n` and
`Σ_0 = I_m` for `K` iterations using adaptive stepsize schedule `eta : ℕ → ℝ`. -/
def pdlpOnlinePrecondIter {m n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ) (useNorm : Bool)
    (omega : ℝ) (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (lam0 : EuclideanSpace ℝ (Fin m)) : ℕ → OnlinePrecondState m n
  | 0 => (x0, lam0, ofMatrix 1, ofMatrix 1)
  | k + 1 =>
    pdlpOnlinePrecondStep c A b alpha phi useNorm omega (eta k) k
      (pdlpOnlinePrecondIter c A b alpha phi useNorm omega eta x0 lam0 k)

/-- `pdlpOnlinePrecondStep` preserves membership of `(T, Sigma)` in `nonnegDiagCone`. -/
theorem pdlpOnlinePrecondStep_mem_nonnegDiagCone {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ)
    (useNorm : Bool) (omega eta : ℝ) (k : ℕ) {st : OnlinePrecondState m n}
    (hT : st.2.2.1 ∈ nonnegDiagCone n) (hS : st.2.2.2 ∈ nonnegDiagCone m) :
    let stNext := pdlpOnlinePrecondStep c A b alpha phi useNorm omega eta k st
    stNext.2.2.1 ∈ nonnegDiagCone n ∧ stNext.2.2.2 ∈ nonnegDiagCone m := by
  rcases st with ⟨x, lam, T, Sigma⟩
  dsimp only [pdlpOnlinePrecondStep]
  split_ifs
  · exact ⟨hT, hS⟩
  · dsimp only; exact ⟨ProperCone.proj_mem _ _, ProperCone.proj_mem _ _⟩
  · dsimp only; exact ⟨ProperCone.proj_mem _ _, ProperCone.proj_mem _ _⟩

/-- Every iterate `(x^k, λ^k, T_k, Σ_k)` of `pdlpOnlinePrecondIter` maintains
`T_k ∈ nonnegDiagCone n` and `Σ_k ∈ nonnegDiagCone m`. -/
theorem pdlpOnlinePrecondIter_mem_nonnegDiagCone {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ)
    (useNorm : Bool) (omega : ℝ) (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (lam0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let st := pdlpOnlinePrecondIter c A b alpha phi useNorm omega eta x0 lam0 k
    st.2.2.1 ∈ nonnegDiagCone n ∧ st.2.2.2 ∈ nonnegDiagCone m := by
  induction k with
  | zero =>
    exact ⟨ofMatrix_one_mem_nonnegDiagCone n, ofMatrix_one_mem_nonnegDiagCone m⟩
  | succ k ih =>
    exact pdlpOnlinePrecondStep_mem_nonnegDiagCone c A b alpha phi useNorm omega (eta k) k
      ih.1 ih.2

/-- Infrequent update invariance: whenever `k % phi ≠ 0`, `pdlpOnlinePrecondStep` leaves the
preconditioners `(T_k, Σ_k)` unchanged. -/
theorem pdlpOnlinePrecondStep_of_not_dvd {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ)
    (useNorm : Bool) (omega eta : ℝ) (k : ℕ) (hk : k % phi ≠ 0)
    (st : OnlinePrecondState m n) :
    let stNext := pdlpOnlinePrecondStep c A b alpha phi useNorm omega eta k st
    stNext.2.2.1 = st.2.2.1 ∧ stNext.2.2.2 = st.2.2.2 := by
  rcases st with ⟨x, lam, T, Sigma⟩
  dsimp only [pdlpOnlinePrecondStep]
  split_ifs
  exact ⟨rfl, rfl⟩

private lemma proj_nonnegDiagCone_of_mem {n : ℕ} {Q : EuclideanSpace ℝ (Fin n × Fin n)}
    (hQ : Q ∈ nonnegDiagCone n) : (nonnegDiagCone n).proj Q = Q := by
  rw [proj_nonnegDiagCone_eq]
  ext ⟨i, j⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq, ofMatrix_apply]
    exact max_eq_left (hQ.2 i)
  · simp only [Matrix.diagonal_apply_ne _ hij, ofMatrix_apply]
    exact (hQ.1 i j hij).symm

/-- Zero learning-rate reduction (Section 4.1, `draft.tex:300`): when `alpha = 0` and `(T, Sigma)`
already lie in `nonnegDiagCone`, `pdlpOnlinePrecondStep` leaves `(T, Sigma)` unchanged for every
`k`, reducing Algorithm 1 to standard PDLP without online preconditioner updates. -/
theorem pdlpOnlinePrecondStep_of_alpha_zero {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (phi : ℕ)
    (useNorm : Bool) (omega eta : ℝ) (k : ℕ) {st : OnlinePrecondState m n}
    (hT : st.2.2.1 ∈ nonnegDiagCone n) (hS : st.2.2.2 ∈ nonnegDiagCone m) :
    pdlpOnlinePrecondStep c A b 0 phi useNorm omega eta k st =
      ((pdlpPrimalDualStep c A b eta omega (toMatrix st.2.2.1) (toMatrix st.2.2.2)
          st.1 st.2.1).1,
       (pdlpPrimalDualStep c A b eta omega (toMatrix st.2.2.1) (toMatrix st.2.2.2)
          st.1 st.2.1).2,
       st.2.2.1, st.2.2.2) := by
  rcases st with ⟨x, lam, T, Sigma⟩
  dsimp only [pdlpOnlinePrecondStep]
  split_ifs
  · rfl
  · simp [zero_smul, sub_zero, proj_nonnegDiagCone_of_mem hT, proj_nonnegDiagCone_of_mem hS]
  · simp [zero_smul, sub_zero, proj_nonnegDiagCone_of_mem hT, proj_nonnegDiagCone_of_mem hS]

/-- Restart period preconditioner carry-over (Section 3.2): carrying the final preconditioners
`(T_{r, K}, Σ_{r, K})` of restart period `r` into a subsequent restart epoch preserves
`nonnegDiagCone` membership across all `K'` steps of the new period. -/
theorem pdlpRestartEpoch_mem_nonnegDiagCone {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ)
    (useNorm : Bool) (omega : ℝ) (eta : ℕ → ℝ) (st₀ : OnlinePrecondState m n)
    (hT₀ : st₀.2.2.1 ∈ nonnegDiagCone n) (hS₀ : st₀.2.2.2 ∈ nonnegDiagCone m) (k : ℕ) :
    let st := (fun p : ℕ × OnlinePrecondState m n ↦
      (p.1 + 1, pdlpOnlinePrecondStep c A b alpha phi useNorm omega (eta p.1) p.1 p.2))^[k]
        (0, st₀)
    st.2.2.2.1 ∈ nonnegDiagCone n ∧ st.2.2.2.2 ∈ nonnegDiagCone m := by
  induction k with
  | zero => exact ⟨hT₀, hS₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact pdlpOnlinePrecondStep_mem_nonnegDiagCone c A b alpha phi useNorm omega _ _ ih.1 ih.2

private lemma pdlpOnlinePrecondStep_zero_false {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) (phi : ℕ)
    (omega eta : ℝ) (st : OnlinePrecondState m n) :
    pdlpOnlinePrecondStep c A b alpha phi false omega eta 0 st =
      let (x, lam, T, Sigma) := st
      let (xNext, lamNext) := pdlpPrimalDualStep c A b eta omega (toMatrix T) (toMatrix Sigma) x lam
      (xNext, lamNext,
        (nonnegDiagCone n).proj (T - alpha • pdlpPrimalFeedbackGrad c A eta omega x lam T),
        (nonnegDiagCone m).proj (Sigma - alpha • pdlpDualFeedbackGrad A b eta omega x xNext)) := by
  rcases st with ⟨x, lam, T, Sigma⟩
  simp [pdlpOnlinePrecondStep]

/-- Non-degenerate concrete `Fin 1 × Fin 2` LP witness for online preconditioned PDHG and
Algorithm 1 (`phi = 2`): exhibits a partially active orthant projection (`x^{1/2} = (2, -1)`),
exact non-zero feedback gradients, projected diagonal preconditioner updates at `k = 0`, and
infrequent update invariance at `k = 1`. -/
theorem fin2x1_onlinePrecondPdhg_witness :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (x0 : EuclideanSpace ℝ (Fin 2))
      (lam0 : EuclideanSpace ℝ (Fin 1)),
      let T0 : EuclideanSpace ℝ (Fin 2 × Fin 2) := ofMatrix 1
      let st1 := pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 1
      let st2 := pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 2
      (∀ j, (preProjPrimal c A (toMatrix T0) x0 lam0).ofLp j ≠ 0) ∧
      HasGradientAt (primalFeedbackLoss c A b x0 lam0) (primalFeedbackGrad c A x0 lam0 T0) T0 ∧
      toMatrix st1.2.2.1 = Matrix.diagonal ![2, 1] ∧
      toMatrix st1.2.2.2 = Matrix.diagonal ![0] ∧
      st2.2.2.1 = st1.2.2.1 ∧
      st2.2.2.2 = st1.2.2.2 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  let lam0 : EuclideanSpace ℝ (Fin 1) := 0
  let T0 : EuclideanSpace ℝ (Fin 2 × Fin 2) := ofMatrix 1
  have hpre : preProjPrimal c A (toMatrix T0) x0 lam0 = WithLp.toLp 2 ![2, -1] := by
    ext j; fin_cases j <;>
    · simp [preProjPrimal_apply, T0, c, A, x0, lam0]
      norm_num
  have hnondeg : ∀ j, (preProjPrimal c A (toMatrix T0) x0 lam0).ofLp j ≠ 0 := by
    rw [hpre]; intro j; fin_cases j <;> norm_num
  have hgrad := hasGradientAt_primalFeedbackLoss c A b x0 lam0 T0 hnondeg
  have hst1_x :
      (pdlpPrimalDualStep c A b 1 1 (toMatrix T0) 1 x0 lam0).1 = WithLp.toLp 2 ![2, 0] := by
    ext j; fin_cases j <;>
    · simp only [pdlpPrimalDualStep, pdlpPreProjPrimal, one_div_one, one_smul, projNonneg_apply]
      rw [hpre]; norm_num
  have hstep0 : pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 1 =
      pdlpOnlinePrecondStep c A b (1 / 4) 2 false 1 1 0 (x0, lam0, ofMatrix 1, ofMatrix 1) := rfl
  have hT1 : toMatrix
      (pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 1).2.2.1 =
      Matrix.diagonal ![2, 1] := by
    rw [hstep0, pdlpOnlinePrecondStep_zero_false]
    dsimp only
    rw [proj_nonnegDiagCone_eq, toMatrix_ofMatrix]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · fin_cases i
      · simp [pdlpPrimalFeedbackGrad, pdlpPreProjPrimal, activeOrthantIndicator,
          Matrix.one_apply, c, A, lam0, x0]
        norm_num
      · simp [pdlpPrimalFeedbackGrad, pdlpPreProjPrimal, activeOrthantIndicator,
          Matrix.one_apply, c, A, lam0, x0]
    · simp [hij]
  have hS1 : toMatrix
      (pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 1).2.2.2 =
      Matrix.diagonal ![0] := by
    rw [hstep0, pdlpOnlinePrecondStep_zero_false]
    dsimp only
    rw [proj_nonnegDiagCone_eq, toMatrix_ofMatrix]
    ext i j; fin_cases i; fin_cases j
    have hx1' : (pdlpPrimalDualStep c A b 1 1 (toMatrix (ofMatrix 1))
        (toMatrix (ofMatrix 1)) x0 lam0).1 = WithLp.toLp 2 ![2, 0] := by
      simpa [T0] using hst1_x
    rw [hx1']
    simp [pdlpDualFeedbackGrad, Matrix.vecMulVec_apply, A, b, x0, two_smul]
    norm_num
  have hst2_eq := pdlpOnlinePrecondStep_of_not_dvd c A b (1 / 4) 2 false 1 1 1 (by decide)
    (pdlpOnlinePrecondIter c A b (1 / 4) 2 false 1 (fun _ ↦ 1) x0 lam0 1)
  exact ⟨c, A, b, x0, lam0, hnondeg, hgrad, hT1, hS1, hst2_eq.1, hst2_eq.2⟩

end PDLPOnlinePreconditioning

end Papers.arxiv_2506_17650

end
