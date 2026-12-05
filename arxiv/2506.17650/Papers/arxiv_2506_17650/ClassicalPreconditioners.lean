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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_17650.Preliminaries

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Classical Diagonal Preconditioners and Online Preconditioning (OSGM)

Formalizes the classical diagonal preconditioners and online preconditioning preliminaries from
Section 2 of Haihao Lu and Wanyu Zhang, *Enhanced PDHG for Linear Programming with Online
Preconditioning* (`arXiv:2506.17650v1`), using standard Lean axioms:

1. **Classical diagonal preconditioners** (`draft.tex:124-141`):
   - **Vanilla PDHG**: scalar preconditioners `vanillaPrecond` and step-size bound
     `vanillaPdhg_scaled_norm_lt_one`.
   - **Pock–Chambolle preconditioning**: diagonal entries `pockChambollePrimal` and
     `pockChambolleDual`, positive definiteness (`posDef_pockChambollePrimal`,
     `posDef_pockChambolleDual`), and the operator-norm bound
     `pockChambolle_scaled_norm_le_one`.
   - **Ruiz preconditioning**: literal cumulative update `ruizDraftIter` with its divergence
     counterexample (`ruizDraft_counterexample`) and repaired incremental Ruiz equilibration
     `ruizIter` with its scaling invariant and step-size bound (`ruizIter_invariant`).
2. **Online preconditioning and the Online Scaled Gradient Method (OSGM)**
   (`draft.tex:143-167`): preconditioned gradient step `osgmStep`,
   function-value feedback `osgmFuncFeedback`, normalized hypergradient feedback
   `osgmHypergradFeedback`, exact matrix hypergradients (`hasGradientAt_osgmFuncFeedback`,
   `hasGradientAt_osgmHypergradFeedback`), the scalar-identity cone `nonnegScalarCone`, the
   hypergradient-descent projection reduction (`osgm_scalarSubspace_hypergradient`), and the
   non-degenerate witness `osgm_hypergradient_witness`.

## Main declarations

- `Papers.«arxiv-2506.17650».vanillaPrecond`,
  `Papers.«arxiv-2506.17650».vanillaPdhg_scaled_norm_lt_one`,
  `Papers.«arxiv-2506.17650».pockChambollePrimal`,
  `Papers.«arxiv-2506.17650».pockChambolleDual`,
  `Papers.«arxiv-2506.17650».pockChambolle_scaled_norm_le_one`,
  `Papers.«arxiv-2506.17650».ruizDraftIter`,
  `Papers.«arxiv-2506.17650».ruizDraft_counterexample`,
  `Papers.«arxiv-2506.17650».ruizIter`,
  `Papers.«arxiv-2506.17650».ruizIter_invariant`,
  `Papers.«arxiv-2506.17650».osgmStep`,
  `Papers.«arxiv-2506.17650».osgmFuncFeedback`,
  `Papers.«arxiv-2506.17650».osgmHypergradFeedback`,
  `Papers.«arxiv-2506.17650».hasGradientAt_osgmFuncFeedback`,
  `Papers.«arxiv-2506.17650».hasGradientAt_osgmHypergradFeedback`,
  `Papers.«arxiv-2506.17650».nonnegScalarCone`,
  `Papers.«arxiv-2506.17650».osgm_scalarSubspace_hypergradient`,
  `Papers.«arxiv-2506.17650».osgm_hypergradient_witness`.

## Source correspondence

Formalizes the classical diagonal preconditioners (Vanilla PDHG, Pock–Chambolle, Ruiz;
`draft.tex:124-141`) and online preconditioning / OSGM
(`draft.tex:143-167`) in Section 2 of `arXiv:2506.17650v1`.

## Formalization notes

1. **Cumulative vs. incremental matrix rescaling in Ruiz preconditioning**
   (`draft.tex:134-140`): Section 2 of `draft.tex` updates
   $\tilde{A} \leftarrow \Sigma^{1/2} \tilde{A} T^{1/2}$ using the cumulative diagonal
   preconditioners $\Sigma, T$ rather than the incremental step multipliers. Consequently,
   $\tilde{A}_K \neq \Sigma_K^{1/2} A T_K^{1/2}$ for $K \ge 2$, and choosing $t, s > 0$ with
   $t s \|\tilde{A}_K\|_2^2 < 1$ does not ensure $\|(s \Sigma_K)^{1/2} A (t T_K)^{1/2}\|_2 < 1$ or
   PDHG convergence (`ruizDraft_counterexample`), whereas incremental scaling preserves
   $\tilde{A}_K = \Sigma_K^{1/2} A T_K^{1/2}$ (`ruizIter_invariant`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2506_17650

/-! ### 1. Classical diagonal preconditioners: Vanilla, Pock–Chambolle, and Ruiz -/

section ClassicalPreconditioners

/-- Vanilla PDHG scalar diagonal preconditioners `(tau • 1, sigma • 1)`. -/
def vanillaPrecond (m n : ℕ) (tau sigma : ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ :=
  (tau • (1 : Matrix (Fin n) (Fin n) ℝ), sigma • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional formula for `vanillaPrecond`. -/
lemma vanillaPrecond_def (m n : ℕ) (tau sigma : ℝ) :
    vanillaPrecond m n tau sigma =
      (tau • (1 : Matrix (Fin n) (Fin n) ℝ), sigma • (1 : Matrix (Fin m) (Fin m) ℝ)) := by rfl

/-- Positive definiteness of the primal Vanilla PDHG preconditioner
`(vanillaPrecond m n tau sigma).1` for `0 < tau`. -/
theorem posDef_vanillaPrecond_fst (m n : ℕ) {tau : ℝ} (sigma : ℝ) (htau : 0 < tau) :
    (vanillaPrecond m n tau sigma).1.PosDef := Matrix.PosDef.one.smul htau

/-- Positive definiteness of the dual Vanilla PDHG preconditioner
`(vanillaPrecond m n tau sigma).2` for `0 < sigma`. -/
theorem posDef_vanillaPrecond_snd (m n : ℕ) (tau : ℝ) {sigma : ℝ} (hsigma : 0 < sigma) :
    (vanillaPrecond m n tau sigma).2.PosDef := Matrix.PosDef.one.smul hsigma

private lemma smul_one_eq_diagonal {n : ℕ} (r : ℝ) :
    r • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ r) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Vanilla PDHG step-size condition: if `0 ≤ tau`, `0 ≤ sigma`, and `tau * sigma * ‖A‖ ^ 2 < 1`,
then `‖CFC.sqrt (sigma • 1) * A * CFC.sqrt (tau • 1)‖ < 1`. -/
theorem vanillaPdhg_scaled_norm_lt_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {tau sigma : ℝ} (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hstep : tau * sigma * ‖A‖ ^ 2 < 1) :
    ‖CFC.sqrt (sigma • (1 : Matrix (Fin m) (Fin m) ℝ)) * A *
      CFC.sqrt (tau • (1 : Matrix (Fin n) (Fin n) ℝ))‖ < 1 := by
  rw [smul_one_eq_diagonal sigma, smul_one_eq_diagonal tau,
    cfcSqrt_diagonal _ (fun _ ↦ hsigma), cfcSqrt_diagonal _ (fun _ ↦ htau),
    ← smul_one_eq_diagonal √sigma, ← smul_one_eq_diagonal √tau,
    show (√sigma • (1 : Matrix (Fin m) (Fin m) ℝ)) * A *
        (√tau • (1 : Matrix (Fin n) (Fin n) ℝ)) = (√sigma * √tau) • A by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        mul_comm √tau √sigma],
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  calc (√sigma * √tau * ‖A‖) ^ 2 = (√sigma) ^ 2 * (√tau) ^ 2 * ‖A‖ ^ 2 := by ring
    _ = tau * sigma * ‖A‖ ^ 2 := by rw [Real.sq_sqrt hsigma, Real.sq_sqrt htau]; ring
    _ < 1 ^ 2 := by simpa using hstep

/-- Primal diagonal entries `T_jj = (∑ i, |A i j| ^ (2 - beta))⁻¹` of the Pock–Chambolle
preconditioner. -/
def pockChambollePrimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ) (j : Fin n) : ℝ :=
  (∑ i : Fin m, |A i j| ^ (2 - beta))⁻¹

/-- Dual diagonal entries `Sigma_ii = (∑ j, |A i j| ^ beta)⁻¹` of the Pock–Chambolle
preconditioner. -/
def pockChambolleDual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin n, |A i j| ^ beta)⁻¹

/-- Definitional formula for `pockChambollePrimal`. -/
lemma pockChambollePrimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ) (j : Fin n) :
    pockChambollePrimal A beta j = (∑ i : Fin m, |A i j| ^ (2 - beta))⁻¹ := by rfl

/-- Definitional formula for `pockChambolleDual`. -/
lemma pockChambolleDual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ) (i : Fin m) :
    pockChambolleDual A beta i = (∑ j : Fin n, |A i j| ^ beta)⁻¹ := by rfl

/-- Nonnegativity of `pockChambollePrimal`. -/
theorem pockChambollePrimal_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (beta : ℝ) (j : Fin n) : 0 ≤ pockChambollePrimal A beta j :=
  inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Nonnegativity of `pockChambolleDual`. -/
theorem pockChambolleDual_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (beta : ℝ) (i : Fin m) : 0 ≤ pockChambolleDual A beta i :=
  inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Positivity of `pockChambollePrimal` when every column of `A` has a nonzero entry. -/
theorem pockChambollePrimal_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ)
    (hcol : ∀ j, ∃ i, A i j ≠ 0) (j : Fin n) : 0 < pockChambollePrimal A beta j := by
  obtain ⟨i₀, hi₀⟩ := hcol j
  exact inv_pos.mpr (Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos (abs_pos.mpr hi₀) _⟩)

/-- Positivity of `pockChambolleDual` when every row of `A` has a nonzero entry. -/
theorem pockChambolleDual_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (i : Fin m) : 0 < pockChambolleDual A beta i := by
  obtain ⟨j₀, hj₀⟩ := hrow i
  exact inv_pos.mpr (Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos (abs_pos.mpr hj₀) _⟩)

/-- Positive definiteness of `Matrix.diagonal (pockChambollePrimal A beta)` when all columns of
`A` are nonzero. -/
theorem posDef_pockChambollePrimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ)
    (hcol : ∀ j, ∃ i, A i j ≠ 0) : (Matrix.diagonal (pockChambollePrimal A beta)).PosDef :=
  Matrix.PosDef.diagonal (pockChambollePrimal_pos A beta hcol)

/-- Positive definiteness of `Matrix.diagonal (pockChambolleDual A beta)` when all rows of `A`
are nonzero. -/
theorem posDef_pockChambolleDual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) : (Matrix.diagonal (pockChambolleDual A beta)).PosDef :=
  Matrix.PosDef.diagonal (pockChambolleDual_pos A beta hrow)

/-- Pock–Chambolle operator-norm bound:
`‖CFC.sqrt (Matrix.diagonal (pockChambolleDual A beta)) * A *
  CFC.sqrt (Matrix.diagonal (pockChambollePrimal A beta))‖ ≤ 1`. -/
theorem pockChambolle_scaled_norm_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (beta : ℝ) :
    ‖CFC.sqrt (Matrix.diagonal (pockChambolleDual A beta)) * A *
      CFC.sqrt (Matrix.diagonal (pockChambollePrimal A beta))‖ ≤ 1 := by
  set d := pockChambolleDual A beta; set t := pockChambollePrimal A beta
  have hd0 : ∀ i, 0 ≤ d i := pockChambolleDual_nonneg A beta
  have ht0 : ∀ j, 0 ≤ t j := pockChambollePrimal_nonneg A beta
  rw [cfcSqrt_diagonal d hd0, cfcSqrt_diagonal t ht0]
  set M := Matrix.diagonal (fun i ↦ √(d i)) * A * Matrix.diagonal (fun j ↦ √(t j))
  rw [Matrix.l2_opNorm_def M]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ ‖x‖
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  let u : Fin m → Fin n → ℝ := fun i j ↦
    if A i j = 0 then 0 else √(d i) * (A i j / |A i j|) * |A i j| ^ (beta / 2)
  let v : Fin m → Fin n → ℝ := fun i j ↦
    if A i j = 0 then 0 else |A i j| ^ ((2 - beta) / 2) * √(t j) * x.ofLp j
  have huv_eq : ∀ i j, M i j * x.ofLp j = u i j * v i j := fun i j ↦ by
    rw [show M i j = √(d i) * A i j * √(t j) by simp [M, mul_assoc]]
    by_cases hij : A i j = 0
    · simp [u, v, hij]
    · have habs : 0 < |A i j| := abs_pos.mpr hij
      simp only [u, v, hij, ↓reduceIte]
      calc √(d i) * A i j * √(t j) * x.ofLp j
          = √(d i) * ((A i j / |A i j|) * |A i j|) * √(t j) * x.ofLp j := by
              rw [div_mul_cancel₀ _ habs.ne']
        _ = √(d i) * (A i j / |A i j|) * (|A i j| ^ (beta / 2) * |A i j| ^ ((2 - beta) / 2)) *
              √(t j) * x.ofLp j := by
            rw [← Real.rpow_add habs, show beta / 2 + (2 - beta) / 2 = 1 by ring, Real.rpow_one]
            ring
        _ = _ := by ring
  have hu_sq : ∀ i j, u i j ^ 2 ≤ d i * |A i j| ^ beta := fun i j ↦ by
    by_cases hij : A i j = 0
    · simp only [u, hij, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (hd0 i) (Real.rpow_nonneg (abs_nonneg _) _)
    · have habs : 0 < |A i j| := abs_pos.mpr hij; simp only [u, hij, ↓reduceIte]
      refine le_of_eq (calc (√(d i) * (A i j / |A i j|) * |A i j| ^ (beta / 2)) ^ 2
          = (√(d i)) ^ 2 * (A i j / |A i j|) ^ 2 * (|A i j| ^ (beta / 2)) ^ 2 := by ring
        _ = d i * |A i j| ^ beta := by
            rw [Real.sq_sqrt (hd0 i), div_pow, sq_abs, div_self (pow_ne_zero 2 hij),
              ← Real.rpow_natCast, ← Real.rpow_mul habs.le]; norm_num)
  have hv_sq : ∀ i j, v i j ^ 2 ≤ |A i j| ^ (2 - beta) * t j * x.ofLp j ^ 2 := fun i j ↦ by
    by_cases hij : A i j = 0
    · simp only [v, hij, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (ht0 j)) (sq_nonneg _)
    · have habs : 0 < |A i j| := abs_pos.mpr hij; simp only [v, hij, ↓reduceIte]
      refine le_of_eq (calc (|A i j| ^ ((2 - beta) / 2) * √(t j) * x.ofLp j) ^ 2
          = (|A i j| ^ ((2 - beta) / 2)) ^ 2 * (√(t j)) ^ 2 * x.ofLp j ^ 2 := by ring
        _ = |A i j| ^ (2 - beta) * t j * x.ofLp j ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul habs.le, Real.sq_sqrt (ht0 j)]; norm_num)
  have hrow_cs : ∀ i, (M *ᵥ x.ofLp) i ^ 2 ≤
      ∑ j : Fin n, |A i j| ^ (2 - beta) * t j * x.ofLp j ^ 2 := fun i ↦ by
    have hu_le : ∑ j : Fin n, u i j ^ 2 ≤ 1 :=
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hu_sq i j :
        ∑ j : Fin n, u i j ^ 2 ≤ d i * ∑ j : Fin n, |A i j| ^ beta).trans inv_mul_le_one
    rw [show (M *ᵥ x.ofLp) i = ∑ j : Fin n, u i j * v i j by
      simp only [Matrix.mulVec, dotProduct, huv_eq]]
    calc (∑ j : Fin n, u i j * v i j) ^ 2
        ≤ (∑ j : Fin n, u i j ^ 2) * (∑ j : Fin n, v i j ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) (v i)
      _ ≤ 1 * (∑ j : Fin n, v i j ^ 2) :=
          mul_le_mul_of_nonneg_right hu_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ∑ j : Fin n, |A i j| ^ (2 - beta) * t j * x.ofLp j ^ 2 :=
          (one_mul _).trans_le (Finset.sum_le_sum fun j _ ↦ hv_sq i j)
  have hcol_le : ∀ j : Fin n, t j * ∑ i : Fin m, |A i j| ^ (2 - beta) ≤ 1 := fun _ ↦ inv_mul_le_one
  calc ∑ i : Fin m, (M *ᵥ x.ofLp) i ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| ^ (2 - beta) * t j * x.ofLp j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow_cs i
    _ = ∑ j : Fin n, (t j * ∑ i : Fin m, |A i j| ^ (2 - beta)) * x.ofLp j ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ j : Fin n, 1 * x.ofLp j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol_le j) (sq_nonneg _)
    _ = ∑ j : Fin n, x.ofLp j ^ 2 := by simp

/-- Row `ℓ∞` norm `max_j |A i j|` (returning `0` when `n = 0`). -/
def rowInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup fun j ↦ ‖A i j‖₊ : NNReal) : ℝ)

/-- Column `ℓ∞` norm `max_i |A i j|` (returning `0` when `m = 0`). -/
def colInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  (((Finset.univ : Finset (Fin m)).sup fun i ↦ ‖A i j‖₊ : NNReal) : ℝ)

/-- Nonnegativity of `rowInfNorm`. -/
theorem rowInfNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowInfNorm A i := NNReal.coe_nonneg _

/-- Nonnegativity of `colInfNorm`. -/
theorem colInfNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colInfNorm A j := NNReal.coe_nonneg _

/-- Every entry `|A i j|` is bounded by `rowInfNorm A i`. -/
theorem abs_le_rowInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |A i j| ≤ rowInfNorm A i := by
  change ((‖A i j‖₊ : NNReal) : ℝ) ≤
    (((Finset.univ : Finset (Fin n)).sup fun k ↦ ‖A i k‖₊ : NNReal) : ℝ)
  exact_mod_cast Finset.le_sup (f := fun k : Fin n ↦ ‖A i k‖₊) (Finset.mem_univ j)

/-- Every entry `|A i j|` is bounded by `colInfNorm A j`. -/
theorem abs_le_colInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |A i j| ≤ colInfNorm A j := by
  change ((‖A i j‖₊ : NNReal) : ℝ) ≤
    (((Finset.univ : Finset (Fin m)).sup fun k ↦ ‖A k j‖₊ : NNReal) : ℝ)
  exact_mod_cast Finset.le_sup (f := fun k : Fin m ↦ ‖A k j‖₊) (Finset.mem_univ i)

/-- Strict positivity of `rowInfNorm A i` when row `i` is nonzero. -/
theorem rowInfNorm_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (i : Fin m) : 0 < rowInfNorm A i := by
  obtain ⟨j, hj⟩ := hrow i; exact lt_of_lt_of_le (abs_pos.mpr hj) (abs_le_rowInfNorm A i j)

/-- Strict positivity of `colInfNorm A j` when column `j` is nonzero. -/
theorem colInfNorm_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hcol : ∀ j, ∃ i, A i j ≠ 0) (j : Fin n) : 0 < colInfNorm A j := by
  obtain ⟨i, hi⟩ := hcol j; exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_colInfNorm A i j)

/-- One step of the literal cumulative Ruiz preconditioning update from Section 2 of
`draft.tex`, which rescales `A` by the cumulative `√sigma` and `√tau` at each step. -/
def ruizDraftStep {m n : ℕ}
    (state : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ)) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  let ANext := Matrix.diagonal (fun i ↦ √(state.2.2 i)) * state.1 *
    Matrix.diagonal (fun j ↦ √(state.2.1 j))
  (ANext, fun j ↦ state.2.1 j / colInfNorm ANext j, fun i ↦ state.2.2 i / rowInfNorm ANext i)

/-- `K` steps of the literal cumulative Ruiz preconditioning update `ruizDraftStep`. -/
def ruizDraftIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  ruizDraftStep^[K] (A, fun _ ↦ 1, fun _ ↦ 1)

/-- One step of the repaired incremental Ruiz equilibration algorithm, rescaling `A` by the
incremental inverse `ℓ∞` row and column square roots while accumulating `tau` and `sigma`. -/
def ruizStep {m n : ℕ}
    (state : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ)) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  let dr := fun i ↦ (rowInfNorm state.1 i)⁻¹; let dc := fun j ↦ (colInfNorm state.1 j)⁻¹
  (Matrix.diagonal (fun i ↦ √(dr i)) * state.1 * Matrix.diagonal (fun j ↦ √(dc j)),
    fun j ↦ state.2.1 j * dc j, fun i ↦ state.2.2 i * dr i)

/-- `K` steps of the repaired incremental Ruiz equilibration algorithm `ruizStep`. -/
def ruizIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  ruizStep^[K] (A, fun _ ↦ 1, fun _ ↦ 1)

private lemma ruizIter_invariant_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0) (K : ℕ) :
    let (AK, tauK, sigmaK) := ruizIter A K
    (∀ j, 0 < tauK j) ∧ (∀ i, 0 < sigmaK i) ∧
      AK = Matrix.diagonal (fun i ↦ √(sigmaK i)) * A * Matrix.diagonal (fun j ↦ √(tauK j)) := by
  induction K with
  | zero =>
    simp only [ruizIter, Function.iterate_zero, id_eq]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, by ext i j; simp⟩
  | succ k ih =>
    rcases hruiz : ruizIter A k with ⟨Ak, tauk, sigmak⟩
    rw [hruiz] at ih; rcases ih with ⟨htau_pos, hsigma_pos, hAK_eq⟩
    rw [ruizIter, Function.iterate_succ_apply', ← ruizIter, hruiz]; dsimp only [ruizStep]
    have hAk_entry : ∀ i j, Ak i j = √(sigmak i) * A i j * √(tauk j) := fun i j ↦ by
      rw [hAK_eq]; simp
    have hrow_k : ∀ i, ∃ j, Ak i j ≠ 0 := fun i ↦ by
      obtain ⟨j, hj⟩ := hrow i; refine ⟨j, ?_⟩; rw [hAk_entry]
      exact mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (hsigma_pos i)) hj)
        (Real.sqrt_ne_zero'.mpr (htau_pos j))
    have hcol_k : ∀ j, ∃ i, Ak i j ≠ 0 := fun j ↦ by
      obtain ⟨i, hi⟩ := hcol j; refine ⟨i, ?_⟩; rw [hAk_entry]
      exact mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (hsigma_pos i)) hi)
        (Real.sqrt_ne_zero'.mpr (htau_pos j))
    refine ⟨fun j ↦ mul_pos (htau_pos j) (inv_pos.mpr (colInfNorm_pos Ak hcol_k j)),
      fun i ↦ mul_pos (hsigma_pos i) (inv_pos.mpr (rowInfNorm_pos Ak hrow_k i)), ?_⟩
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
      Real.sqrt_mul (hsigma_pos i).le, Real.sqrt_mul (htau_pos j).le]; rw [hAk_entry]; ring

/-- Invariant of incremental Ruiz scaling `ruizIter`: when every row and column of `A` has at
least one nonzero entry, after `K` steps `(AK, tauK, sigmaK) = ruizIter A K`, `tauK` and `sigmaK`
are strictly positive, `AK = Matrix.diagonal (√sigmaK) * A * Matrix.diagonal (√tauK)`, and for any
`t, s > 0` with `t * s * ‖AK‖ ^ 2 < 1`, the scaled operator norm satisfies
`‖CFC.sqrt (s • Matrix.diagonal sigmaK) * A * CFC.sqrt (t • Matrix.diagonal tauK)‖ < 1`. -/
theorem ruizIter_invariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0) (K : ℕ) :
    let (AK, tauK, sigmaK) := ruizIter A K
    (∀ j, 0 < tauK j) ∧ (∀ i, 0 < sigmaK i) ∧
      AK = Matrix.diagonal (fun i ↦ √(sigmaK i)) * A * Matrix.diagonal (fun j ↦ √(tauK j)) ∧
      ∀ {t s : ℝ}, 0 < t → 0 < s → t * s * ‖AK‖ ^ 2 < 1 →
        ‖CFC.sqrt (s • Matrix.diagonal sigmaK) * A *
          CFC.sqrt (t • Matrix.diagonal tauK)‖ < 1 := by
  have haux := ruizIter_invariant_aux A hrow hcol K; dsimp only at haux ⊢
  rcases haux with ⟨htau_pos, hsigma_pos, hAK_eq⟩; set st := ruizIter A K
  refine ⟨htau_pos, hsigma_pos, hAK_eq, fun {t s} ht hs hstep ↦ ?_⟩
  rw [show s • Matrix.diagonal st.2.2 = Matrix.diagonal (fun i ↦ s * st.2.2 i) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    show t • Matrix.diagonal st.2.1 = Matrix.diagonal (fun j ↦ t * st.2.1 j) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    cfcSqrt_diagonal _ (fun i ↦ mul_nonneg hs.le (hsigma_pos i).le),
    cfcSqrt_diagonal _ (fun j ↦ mul_nonneg ht.le (htau_pos j).le),
    show Matrix.diagonal (fun i ↦ √(s * st.2.2 i)) * A *
        Matrix.diagonal (fun j ↦ √(t * st.2.1 j)) = (√s * √t) • st.1 by
      ext i j; have hAK_ij : st.1 i j = √(st.2.2 i) * A i j * √(st.2.1 j) := by rw [hAK_eq]; simp
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Real.sqrt_mul hs.le, Real.sqrt_mul ht.le, hAK_ij]; ring,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  calc (√s * √t * ‖st.1‖) ^ 2 = (√s) ^ 2 * (√t) ^ 2 * ‖st.1‖ ^ 2 := by ring
    _ = t * s * ‖st.1‖ ^ 2 := by rw [Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]; ring
    _ < 1 ^ 2 := by simpa using hstep

private def divSeqA : ℕ → ℝ
  | 0 => 0
  | k + 1 => 4 * divSeqB k
where
  divSeqB : ℕ → ℝ
    | 0 => 1
    | k + 1 => 31 * divSeqB k + 4 * divSeqA k

private lemma divSeqA_nonneg_and_le_B : ∀ k, 0 ≤ divSeqA k ∧ divSeqA k ≤ divSeqA.divSeqB k
  | 0 => ⟨le_rfl, zero_le_one⟩
  | k + 1 => by
    obtain ⟨ha, hab⟩ := divSeqA_nonneg_and_le_B k
    refine ⟨mul_nonneg (by norm_num) (ha.trans hab), ?_⟩
    simp only [divSeqA, divSeqA.divSeqB]; linarith

private lemma pow_31_le_divSeqB : ∀ k, (31 : ℝ) ^ k ≤ divSeqA.divSeqB k
  | 0 => by simp [divSeqA.divSeqB]
  | k + 1 => by
    have hk := pow_31_le_divSeqB k; have ha := (divSeqA_nonneg_and_le_B k).1
    simp only [divSeqA.divSeqB, pow_succ']; linarith

private lemma ruizDraftStep_fin12 {a b d : ℝ} (hd : 0 ≤ d) (hab : |a| = |b|) :
    ruizDraftStep ((!![a, b] : Matrix (Fin 1) (Fin 2) ℝ), fun _ ↦ d, fun _ ↦ d) =
      (!![d * a, d * b], fun _ ↦ d / (d * |a|), fun _ ↦ d / (d * |a|)) := by
  have hA : Matrix.diagonal (fun _ : Fin 1 ↦ √d) * (!![a, b] : Matrix (Fin 1) (Fin 2) ℝ) *
      Matrix.diagonal (fun _ : Fin 2 ↦ √d) = !![d * a, d * b] := by
    ext i j; fin_cases i; fin_cases j <;> simp [mul_right_comm √d _ √d, Real.mul_self_sqrt hd]
  have hcol : colInfNorm (!![d * a, d * b] : Matrix (Fin 1) (Fin 2) ℝ) = fun _ ↦ d * |a| := by
    ext j; rw [colInfNorm, show (Finset.univ : Finset (Fin 1)) = {0} by ext x; fin_cases x; simp,
      Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs]
    fin_cases j <;> simp [abs_mul, abs_of_nonneg hd, hab]
  have hrow : rowInfNorm (!![d * a, d * b] : Matrix (Fin 1) (Fin 2) ℝ) = fun _ ↦ d * |a| := by
    ext i; fin_cases i
    rw [rowInfNorm, show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext x; fin_cases x <;> simp,
      Finset.sup_insert, Finset.sup_singleton, NNReal.coe_max, coe_nnNorm, coe_nnNorm,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp [abs_mul, abs_of_nonneg hd, hab]
  simp only [ruizDraftStep, hA, hcol, hrow]

private lemma step_fin12_pair (u v w : ℝ) :
    precondPdhgStep (0 : EuclideanSpace ℝ (Fin 2)) (!![4, -4] : Matrix (Fin 1) (Fin 2) ℝ)
      (0 : EuclideanSpace ℝ (Fin 1)) 1 1
      (WithLp.toLp 2 ![u, v]) (WithLp.toLp 2 ![w]) =
    let u' := max (u + 4 * w) 0
    let v' := max (v - 4 * w) 0
    (WithLp.toLp 2 ![u', v'], WithLp.toLp 2 ![w - 8 * u' + 8 * v' + 4 * u - 4 * v]) := by
  have hfst : (precondPdhgStep (0 : EuclideanSpace ℝ (Fin 2))
      (!![4, -4] : Matrix (Fin 1) (Fin 2) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 1 1
      (WithLp.toLp 2 ![u, v]) (WithLp.toLp 2 ![w])).1 =
      WithLp.toLp 2 ![max (u + 4 * w) 0, max (v - 4 * w) 0] := by
    rw [precondPdhgStep_fst]
    ext j; fin_cases j
    · simp; ring_nf
    · simp; ring_nf
  refine Prod.ext hfst ?_; rw [precondPdhgStep_snd, hfst]
  ext i; fin_cases i; simp [two_smul]; ring

/-- Counterexample to the literal cumulative Ruiz update `ruizDraftIter` in Section 2 of
`draft.tex`: for `A = !![4, -4] : Matrix (Fin 1) (Fin 2) ℝ` and `K = 3`, `(A3, tau3, sigma3) =
ruizDraftIter A 3` satisfies `1 * 1 * ‖A3‖ ^ 2 < 1`, yet `tau3 = fun _ ↦ 1` and
`sigma3 = fun _ ↦ 1`, so `‖CFC.sqrt (1 • diagonal sigma3) * A * CFC.sqrt (1 • diagonal tau3)‖ ≥ 1`
and PDHG with preconditioners `(1 • diagonal tau3, 1 • diagonal sigma3)` diverges exponentially
from `(x0, lam0) = (!₂[0, 0], !₂[1])`. -/
theorem ruizDraft_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (K : ℕ) (t s : ℝ),
      0 < t ∧ 0 < s ∧
      let (AK, tauK, sigmaK) := ruizDraftIter A K
      t * s * ‖AK‖ ^ 2 < 1 ∧
      1 ≤ ‖CFC.sqrt (s • Matrix.diagonal sigmaK) * A *
        CFC.sqrt (t • Matrix.diagonal tauK)‖ ∧
      ∃ (c x0 : EuclideanSpace ℝ (Fin 2)) (b lam0 : EuclideanSpace ℝ (Fin 1)),
        IsSaddlePoint c A b 0 0 ∧
        ∀ k : ℕ,
          let zk := (fun z ↦ precondPdhgStep c A b
            (t • Matrix.diagonal tauK) (s • Matrix.diagonal sigmaK) z.1 z.2)^[k] (x0, lam0)
          (31 : ℝ) ^ k ≤ ‖zk.1‖ + ‖zk.2‖ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![4, -4]
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 4, -1 / 4]
  refine ⟨A, 3, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  have hiter3 : ruizDraftIter A 3 = (B, (fun _ ↦ 1), (fun _ ↦ 1)) := by
    rw [ruizDraftIter, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_one, show ruizDraftStep (A, (fun _ ↦ (1 : ℝ)), (fun _ ↦ (1 : ℝ))) =
          ((!![4, -4] : Matrix (Fin 1) (Fin 2) ℝ), (fun _ ↦ 1 / 4), (fun _ ↦ 1 / 4)) by
        rw [ruizDraftStep_fin12 zero_le_one (by norm_num)]; norm_num,
      show ruizDraftStep ((!![4, -4] : Matrix (Fin 1) (Fin 2) ℝ),
          (fun _ ↦ 1 / 4), (fun _ ↦ 1 / 4)) =
          ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ), (fun _ ↦ 1 / 4), (fun _ ↦ 1 / 4)) by
        rw [ruizDraftStep_fin12 (by norm_num) (by norm_num)]; norm_num,
      ruizDraftStep_fin12 (by norm_num) (by norm_num)]; norm_num [B]
  dsimp only; rw [hiter3]
  have hB_norm : ‖B‖ ≤ 1 / 2 := by
    rw [Matrix.l2_opNorm_def B]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ≤ (1 / 2) * ‖x‖
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg x)) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, B]
    norm_num; nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  have hnorm_lt : 1 * 1 * ‖B‖ ^ 2 < 1 := by linarith [pow_le_pow_left₀ (norm_nonneg _) hB_norm 2]
  have hdiag1 : (1 : ℝ) • Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hdiag2 : (1 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hscaled_ge : 1 ≤ ‖CFC.sqrt ((1 : ℝ) • Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))) * A *
      CFC.sqrt ((1 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)))‖ := by
    rw [hdiag1, hdiag2, CFC.sqrt_one, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
    linarith [show (4 : ℝ) ≤ ‖A‖ by
      simpa [A, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A 0 0]
  refine ⟨hnorm_lt, hscaled_ge, 0, 0, 0, WithLp.toLp 2 ![1], ?_, fun k ↦ ?_⟩
  · rw [isSaddlePoint_iff_kkt]; simp
  · rw [hdiag2, hdiag1]
    have hclosed : ∀ k : ℕ,
        (fun z ↦ precondPdhgStep (0 : EuclideanSpace ℝ (Fin 2)) A (0 : EuclideanSpace ℝ (Fin 1))
          1 1 z.1 z.2)^[k] ((0 : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![1]) =
        if Even k then (WithLp.toLp 2 ![0, divSeqA k], WithLp.toLp 2 ![divSeqA.divSeqB k])
        else (WithLp.toLp 2 ![divSeqA k, 0], WithLp.toLp 2 ![-divSeqA.divSeqB k]) := by
      intro k; induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, show Even (0 : ℕ) by decide, ↓reduceIte,
          divSeqA, divSeqA.divSeqB]
        exact Prod.ext (by ext j; fin_cases j <;> rfl) rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; obtain ⟨ha, hab⟩ := divSeqA_nonneg_and_le_B k
        by_cases hk : Even k
        · simp only [hk, ↓reduceIte, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk]
          rw [show precondPdhgStep (0 : EuclideanSpace ℝ (Fin 2)) A (0 : EuclideanSpace ℝ (Fin 1))
              1 1 (WithLp.toLp 2 ![0, divSeqA k]) (WithLp.toLp 2 ![divSeqA.divSeqB k]) = _ from
            step_fin12_pair _ _ _]
          simp only [zero_add]; rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          simp only [divSeqA, divSeqA.divSeqB]; congr 1; ext i; fin_cases i; simp; ring
        · simp only [hk, ↓reduceIte, Nat.even_add_one.mpr hk]
          rw [show precondPdhgStep (0 : EuclideanSpace ℝ (Fin 2)) A (0 : EuclideanSpace ℝ (Fin 1))
              1 1 (WithLp.toLp 2 ![divSeqA k, 0]) (WithLp.toLp 2 ![-divSeqA.divSeqB k]) = _ from
            step_fin12_pair _ _ _]
          simp only [zero_sub, mul_neg, neg_neg]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]
          simp only [divSeqA, divSeqA.divSeqB]; congr 1; ext i; fin_cases i; simp; ring
    rw [hclosed k]
    have hB_pos : 0 ≤ divSeqA.divSeqB k :=
      (divSeqA_nonneg_and_le_B k).1.trans (divSeqA_nonneg_and_le_B k).2
    split_ifs
    · have h0 := PiLp.norm_apply_le (WithLp.toLp 2 ![divSeqA.divSeqB k]) (0 : Fin 1)
      simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_nonneg hB_pos] at h0
      linarith [pow_31_le_divSeqB k, norm_nonneg (WithLp.toLp 2 ![0, divSeqA k])]
    · have h0 := PiLp.norm_apply_le (WithLp.toLp 2 ![-divSeqA.divSeqB k]) (0 : Fin 1)
      simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_neg, abs_of_nonneg hB_pos] at h0
      linarith [pow_31_le_divSeqB k, norm_nonneg (WithLp.toLp 2 ![divSeqA k, 0])]

end ClassicalPreconditioners

/-! ### 2. Online preconditioning and Online Scaled Gradient Method (OSGM) -/

section OnlinePreconditioning

/-- One preconditioned gradient step `osgmStep gradf x P = x - P *ᵥ gradf x` for matrix
preconditioner `P : EuclideanSpace ℝ (Fin n × Fin n)`. -/
def osgmStep {n : ℕ} (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) :
    EuclideanSpace ℝ (Fin n) := x - WithLp.toLp 2 (toMatrix P *ᵥ (gradf x).ofLp)

/-- Definitional formula for `osgmStep`. -/
lemma osgmStep_def {n : ℕ} (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) :
    osgmStep gradf x P = x - WithLp.toLp 2 (toMatrix P *ᵥ (gradf x).ofLp) := by rfl

/-- Coordinatewise formula for `osgmStep`. -/
@[simp, grind =]
lemma osgmStep_apply {n : ℕ} (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin n) :
    (osgmStep gradf x P).ofLp i = x.ofLp i - ∑ j : Fin n, toMatrix P i j * (gradf x).ofLp j := by
  rfl

/-- Function-value feedback `l_t(P) = f(x - P *ᵥ gradf x) - f(x)` used in online preconditioning
for OSGM. -/
def osgmFuncFeedback {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  f (osgmStep gradf x P) - f x

/-- Definitional formula for `osgmFuncFeedback`. -/
lemma osgmFuncFeedback_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) :
    osgmFuncFeedback f gradf x P = f (osgmStep gradf x P) - f x := by rfl

/-- Normalized hypergradient feedback `h_t(P) = (f(x - P *ᵥ gradf x) - f(x)) / ‖gradf x‖²`
used in online preconditioning for OSGM. -/
def osgmHypergradFeedback {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  osgmFuncFeedback f gradf x P / ‖gradf x‖ ^ 2

/-- Definitional formula for `osgmHypergradFeedback`. -/
lemma osgmHypergradFeedback_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n × Fin n)) :
    osgmHypergradFeedback f gradf x P = (f (osgmStep gradf x P) - f x) / ‖gradf x‖ ^ 2 := by rfl

/-- Exact matrix hypergradient of `osgmFuncFeedback f gradf x`: if `gradf x = gx` and
`HasGradientAt f gy (osgmStep gradf x P)`, then the gradient of `P ↦ osgmFuncFeedback f gradf x P`
at `P` is the rank-one outer product `- gy * gxᵀ`. -/
theorem hasGradientAt_osgmFuncFeedback {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x gx gy : EuclideanSpace ℝ (Fin n)} {P : EuclideanSpace ℝ (Fin n × Fin n)}
    (hgx : gradf x = gx) (hfy : HasGradientAt f gy (osgmStep gradf x P)) :
    HasGradientAt (osgmFuncFeedback f gradf x)
      (-ofMatrix (Matrix.vecMulVec gy.ofLp gx.ofLp)) P := by
  let L : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Q ↦ -WithLp.toLp 2 (toMatrix Q *ᵥ gx.ofLp)
        map_add' := fun Q₁ Q₂ ↦ by ext i; simp [Matrix.add_mulVec]; ring
        map_smul' := fun r Q ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hstep_eq : (fun Q ↦ osgmStep gradf x Q) = fun Q ↦ x + L Q := by
    ext Q i; simp [osgmStep, L, hgx, sub_eq_add_neg]
  have hcomp : HasFDerivAt (osgmFuncFeedback f gradf x)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gy).comp L) P := by
    change HasFDerivAt (fun Q ↦ f (osgmStep gradf x Q) - f x) _ P; simp_rw [hstep_eq]
    exact ((hasGradientAt_iff_hasFDerivAt.mp
      (by simpa [← congrFun hstep_eq P] using hfy : HasGradientAt f gy (x + L P))).comp P
      (by simpa using L.hasFDerivAt.const_add x)).sub_const (f x)
  rw [hasGradientAt_iff_hasFDerivAt]; refine hcomp.congr_fderiv ?_; ext Q
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, L,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_neg_left, inner_neg_right, ← ofMatrix_toMatrix Q, inner_ofMatrix, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, toMatrix_ofMatrix, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct]; simp_rw [Finset.sum_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Exact matrix hypergradient of the normalized hypergradient feedback
`osgmHypergradFeedback f gradf x P = (f(x - P *ᵥ gradf x) - f(x)) / ‖gradf x‖²`: if
`gradf x = gx` and `HasGradientAt f gy (osgmStep gradf x P)`, then the gradient at `P` is
`-(‖gx‖ ^ 2)⁻¹ • ofMatrix (Matrix.vecMulVec gy.ofLp gx.ofLp)`. -/
theorem hasGradientAt_osgmHypergradFeedback {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x gx gy : EuclideanSpace ℝ (Fin n)} {P : EuclideanSpace ℝ (Fin n × Fin n)}
    (hgx : gradf x = gx) (hfy : HasGradientAt f gy (osgmStep gradf x P)) :
    HasGradientAt (osgmHypergradFeedback f gradf x)
      (-((‖gx‖ ^ 2)⁻¹) • ofMatrix (Matrix.vecMulVec gy.ofLp gx.ofLp)) P := by
  have hfun : osgmHypergradFeedback f gradf x =
      fun Q ↦ (‖gx‖ ^ 2)⁻¹ * osgmFuncFeedback f gradf x Q := by
    ext Q; simp [osgmHypergradFeedback, hgx, div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  have h1 : HasFDerivAt (osgmFuncFeedback f gradf x)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin n)))
        (-ofMatrix (Matrix.vecMulVec gy.ofLp gx.ofLp))) P :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_osgmFuncFeedback hgx hfy)
  refine (h1.const_mul _).congr_fderiv ?_
  ext Q; simp [neg_smul]

/-- Closed convex cone `{ofMatrix (q • 1) | 0 ≤ q}` of nonnegative scalar multiples of the `n × n`
identity matrix in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def nonnegScalarCone (n : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  toSubmodule :=
    { carrier := {Q | ∃ q : ℝ, 0 ≤ q ∧ Q = ofMatrix (q • (1 : Matrix (Fin n) (Fin n) ℝ))}
      add_mem' := by
        rintro _ _ ⟨q₁, h1, rfl⟩ ⟨q₂, h2, rfl⟩
        exact ⟨q₁ + q₂, add_nonneg h1 h2, by rw [add_smul, ofMatrix_add]⟩
      zero_mem' := ⟨0, le_rfl, by ext ⟨i, j⟩; simp⟩
      smul_mem' := by
        rintro ⟨c, hc⟩ _ ⟨q, hq, rfl⟩
        exact ⟨c * q, mul_nonneg hc hq, by ext ⟨i, j⟩; simp [mul_assoc]⟩ }
  isClosed' := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [show {Q : EuclideanSpace ℝ (Fin 0 × Fin 0) |
          ∃ q : ℝ, 0 ≤ q ∧ Q = ofMatrix (q • (1 : Matrix (Fin 0) (Fin 0) ℝ))} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun Q ↦ ⟨0, le_rfl, by ext ⟨i, _⟩; exact Fin.elim0 i⟩]
      exact isClosed_univ
    · let i₀ : Fin n := ⟨0, hpos⟩
      let pi : Fin n → Fin n → EuclideanSpace ℝ (Fin n × Fin n) → ℝ := fun i j Q ↦ Q.ofLp (i, j)
      have hpi : ∀ i j, Continuous (pi i j) :=
        fun i j ↦ PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) (i, j)
      rw [show {Q : EuclideanSpace ℝ (Fin n × Fin n) |
            ∃ q : ℝ, 0 ≤ q ∧ Q = ofMatrix (q • (1 : Matrix (Fin n) (Fin n) ℝ))} =
          (⋂ (i : Fin n) (j : Fin n), {Q | i ≠ j → toMatrix Q i j = 0}) ∩
          (⋂ i : Fin n, {Q | toMatrix Q i i = toMatrix Q i₀ i₀}) ∩
          {Q | 0 ≤ toMatrix Q i₀ i₀} by
        ext Q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; refine ⟨?_, ?_⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨fun i j hij ↦ by simp [hij], fun i ↦ by simp⟩, by simpa using hq⟩
        · rintro ⟨⟨hoff, hdiag⟩, hq0⟩; refine ⟨toMatrix Q i₀ i₀, hq0, ?_⟩
          ext ⟨i, j⟩; rcases eq_or_ne i j with rfl | hij
          · rw [← toMatrix_apply Q i i, hdiag i]; simp
          · rw [← toMatrix_apply Q i j, hoff i j hij]; simp [hij]]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_le continuous_const (hpi i₀ i₀))
      · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · rw [show {Q : EuclideanSpace ℝ (Fin n × Fin n) | i ≠ j → toMatrix Q i j = 0} =
              {Q | pi i j Q = 0} by ext Q; simp [hij, pi]]
          exact isClosed_eq (hpi i j) continuous_const
      · exact isClosed_iInter fun i ↦ isClosed_eq (hpi i i) (hpi i₀ i₀)

/-- Exact scalar-subspace hypergradient projection for OSGM: for `1 ≤ n`, the Frobenius orthogonal
projection of `p • 1 + α • (gy * gxᵀ)` onto `nonnegScalarCone n` equals
`max (p + (α / n) * ⟪gy, gx⟫_ℝ) 0 • 1`. -/
theorem osgm_scalarSubspace_hypergradient {n : ℕ} (hn : 1 ≤ n) (p α : ℝ)
    (gx gy : EuclideanSpace ℝ (Fin n)) :
    (nonnegScalarCone n).proj
        (ofMatrix (p • (1 : Matrix (Fin n) (Fin n) ℝ) + α • Matrix.vecMulVec gy.ofLp gx.ofLp)) =
      ofMatrix (max (p + (α / n) * ⟪gy, gx⟫_ℝ) 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let Z : EuclideanSpace ℝ (Fin n × Fin n) :=
    ofMatrix (p • (1 : Matrix (Fin n) (Fin n) ℝ) + α • Matrix.vecMulVec gy.ofLp gx.ofLp)
  let qStar : ℝ := max (p + (α / n) * ⟪gy, gx⟫_ℝ) 0
  let PStar : EuclideanSpace ℝ (Fin n × Fin n) := ofMatrix (qStar • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner_ray : ∀ r : ℝ, ⟪Z - PStar, ofMatrix (r • (1 : Matrix (Fin n) (Fin n) ℝ))⟫_ℝ =
      r * n * ((p + (α / n) * ⟪gy, gx⟫_ℝ) - qStar) := fun r ↦ by
    rw [show Z - PStar = ofMatrix ((p - qStar) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        α • Matrix.vecMulVec gy.ofLp gx.ofLp) by ext ⟨i, j⟩; simp [Z, PStar]; ring,
      inner_ofMatrix]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [show (∑ i : Fin n, ∑ j : Fin n,
          ((p - qStar) * (1 : Matrix (Fin n) (Fin n) ℝ) i j + α * (gy.ofLp i * gx.ofLp j)) *
            (r * (1 : Matrix (Fin n) (Fin n) ℝ) i j)) =
        ∑ i : Fin n, (r * (p - qStar) + r * α * (gy.ofLp i * gx.ofLp i)) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ i : Fin n, gy.ofLp i * gx.ofLp i = ⟪gy, gx⟫_ℝ by simp [PiLp.inner_apply, mul_comm]]
    field_simp; ring
  refine ((ProperCone.eq_proj_iff (K := nonnegScalarCone n)).mpr ⟨⟨qStar, le_max_right _ _, rfl⟩,
    ?_, ?_⟩).symm
  · change ⟪Z - PStar, PStar⟫_ℝ = 0; rw [hinner_ray qStar]
    rcases le_total (p + (α / n) * ⟪gy, gx⟫_ℝ) 0 with h | h <;> simp [qStar, h]
  · rw [ProperCone.mem_polar_iff_neg_mem_innerDual]; intro Q hQ; rcases hQ with ⟨r, hr0, rfl⟩
    change 0 ≤ ⟪ofMatrix (r • (1 : Matrix (Fin n) (Fin n) ℝ)), -(Z - PStar)⟫_ℝ
    rw [inner_neg_right, real_inner_comm, hinner_ray r]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hr0 (Nat.cast_nonneg n)) (sub_nonpos.mpr (le_max_left _ _)))

/-- Unconditional non-degenerate witness for the OSGM hypergradient theorems
`hasGradientAt_osgmFuncFeedback`, `hasGradientAt_osgmHypergradFeedback`, and
`osgm_scalarSubspace_hypergradient`: for `f x = (1 / 2) * ‖x‖ ^ 2` on `Fin 2`, `gradf x = x`,
`x = !₂[1, 2]` (so `‖gradf x‖ ≠ 0`), and `P = ofMatrix ((1 / 4 : ℝ) • 1)`, the gradient of `f` at
`y = osgmStep gradf x P` equals `y`, both feedback hypergradient identities hold at `P`, and the
scalar-subspace projection identity holds on `nonnegScalarCone 2`. -/
theorem osgm_hypergradient_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ v
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let p : ℝ := 1 / 4
    let α : ℝ := 1 / 2
    let P : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      ofMatrix (p • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let y : EuclideanSpace ℝ (Fin 2) := osgmStep gradf x P
    ‖gradf x‖ ≠ 0 ∧
      HasGradientAt f y y ∧
      HasGradientAt (osgmFuncFeedback f gradf x)
        (-ofMatrix (Matrix.vecMulVec y.ofLp (gradf x).ofLp)) P ∧
      HasGradientAt (osgmHypergradFeedback f gradf x)
        (-((‖gradf x‖ ^ 2)⁻¹) • ofMatrix (Matrix.vecMulVec y.ofLp (gradf x).ofLp)) P ∧
      (nonnegScalarCone 2).proj
          (ofMatrix (p • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            α • Matrix.vecMulVec y.ofLp (gradf x).ofLp)) =
        ofMatrix (max (p + (α / 2) * ⟪y, gradf x⟫_ℝ) 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro f gradf x p α P y
  have hgx_ne : ‖gradf x‖ ≠ 0 := by
    intro h
    have hx0 : x = 0 := norm_eq_zero.mp h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx0
    norm_num [x] at h0
  have hfy : HasGradientAt f y y := by
    have hfeq : f = fun v ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ := by
      ext v; simp [f]
    rw [hasGradientAt_iff_hasFDerivAt, hfeq]
    have hinner := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp [real_inner_comm h y]
    ring
  refine ⟨hgx_ne, hfy,
    hasGradientAt_osgmFuncFeedback rfl hfy,
    hasGradientAt_osgmHypergradFeedback rfl hfy,
    by simpa using osgm_scalarSubspace_hypergradient (by decide : 1 ≤ 2) p α (gradf x) y⟩

end OnlinePreconditioning

end Papers.arxiv_2506_17650

end
