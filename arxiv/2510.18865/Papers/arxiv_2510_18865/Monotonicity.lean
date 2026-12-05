module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18865.Factorizations
public import Papers.arxiv_2510_18865.FlexibleSolvers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# IRLS Tangent Majorants and Repaired Monotonicity Theory for Flexible MM Schemes

Formalizes the Iteratively Reweighted Least Squares (IRLS) majorization-minimization (MM) theory
for smoothed $\ell_p$ data fitting and the repaired monotonicity analysis of Proposition 1 from
`arXiv:2510.18865v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.18865».irlsWeightSqrt_sq_eq_irlsPrecMatrix`,
  `Papers.«arxiv-2510.18865».isSymm_irlsPrecMatrix`,
  `Papers.«arxiv-2510.18865».posDef_irlsPrecMatrix`:
  symmetry, positive definiteness, and square-root factorization $W(\widetilde{x})^2 =
  R^{-1}(\widetilde{x})$ of IRLS weights (`\eqref{eq:weights_lp}`).
- `Papers.«arxiv-2510.18865».smoothedLpObjective_eq_nonlinearWeightedObjective_add`,
  `Papers.«arxiv-2510.18865».smoothedLpObjective_zero_smoothing_eq`,
  `Papers.«arxiv-2510.18865».hasGradientAt_smoothedLpObjective`,
  `Papers.«arxiv-2510.18865».gradient_smoothedLpObjective`:
  exact relation between $\Phi_{p,\tau}$ and $f(x) = \frac{1}{2}\|Ax - b\|_{R^{-1}(x)}^2$,
  unsmoothed $\tau = 0$ limit, and Fréchet gradient $\nabla \Phi_{p,\tau}(x) =
  A^\top R^{-1}(x)(Ax - b)$.
- `Papers.«arxiv-2510.18865».irlsTangentMajorant`,
  `Papers.«arxiv-2510.18865».smoothedLpObjective_le_irlsTangentMajorant`,
  `Papers.«arxiv-2510.18865».smoothedLpObjective_lt_irlsTangentMajorant_of_sq_ne`:
  value/gradient tangency and global (strict) majorization of $\Phi_{p,\tau}$ by its quadratic
  IRLS tangent majorant $Q_{p,\tau}(\cdot; \widetilde{x})$ for $0 < p \le 2$ (resp. $0 < p < 2$).
- `Papers.«arxiv-2510.18865».padZeroLast`,
  `Papers.«arxiv-2510.18865».residual_sub_eq_toEuclideanLin`,
  `Papers.«arxiv-2510.18865».precDriftMatrix`,
  `Papers.«arxiv-2510.18865».precDriftMatrix_eq_sum_init`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_last_sub_eq`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_last_sub_eq_polarized`:
  repaired residual-difference coordinate identity, truncated preconditioner-drift operator
  $\Delta = \sum_{i=1}^k E_i^{(k)} u_i u_i^\top$, and exact quadratic-difference / polarized
  identities for $g^{(k)}(x_{k-1}) - g^{(k)}(x_k)$.
- `Papers.«arxiv-2510.18865».weightedQuadFunctional_aggPrecMatrix_sub_nonneg`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_aggPrecMatrix_sub_pos_of_ne`,
  `Papers.«arxiv-2510.18865».smoothedLpObjective_lt_of_aggPrecMatrix_drop`,
  `Papers.«arxiv-2510.18865».smoothedLpObjective_lt_first_step`:
  subspace-nesting decrease $K = \bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k) > 0$, sharp repaired
  Proposition 1 guaranteeing $g^{(k)}(x_k) < g^{(k)}(x_{k-1})$ and $\Phi_{p,\tau}(\bar{x}_k) <
  \Phi_{p,\tau}(\bar{x}_{k-1})$, and automatic monotonicity on the first step after restart.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  Section 1 equations `\label{eq: LSp}`, `\label{eq:weights_lp}`; Section 3.2.2 Remark 7
  (`\label{eq:MM_f}`) and Proposition 1 (`\label{lemma1}`, lines 600–646).

## Formalization notes

Proposition 1 requires three repairs documented in `README.md#formalization-notes` (with explicit
counterexamples in `MonotonicityExamples.lean`): (1) the MM majorant controls the smoothed $\ell_p$
objective $\Phi_{p,\tau}$ rather than the self-weighted functional $f(x)$ in Eq. (3.23);
(2) the discrepancy between $g^{(k)}$ and $\bar{g}^{(k)}$ across $x_{k-1}, x_k$ is
$\frac{1}{2}(r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k)$ rather than
$(r_k - r_{k-1})^\top \Delta (r_k - r_{k-1})$; and (3) $\nu = U_{k+1}(y_k - [y_{k-1}; 0])$ uses
$U_{k+1}$ and $\Delta$ sums over $1 \le i \le k$ (since $E_{k+1}^{(k)} = 0$).
-/

public section

namespace Papers.arxiv_2510_18865

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma toEuclideanLin_mul_apply {I K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] (A : Matrix I K ℝ) (B : Matrix K L ℝ) (v : EuclideanSpace ℝ L) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]

/-! ### 1. IRLS weight matrices, smoothed $\ell_p$ objective, and quadratic tangent majorant -/

section IRLSMajorant
variable {m n : Type*}

/-- Positivity of `irlsWeightEntry p τ r` whenever $\tau \ne 0$. -/
theorem irlsWeightEntry_pos {τ : ℝ} (hτ : τ ≠ 0) (p r : ℝ) : 0 < irlsWeightEntry p τ r := by
  rw [irlsWeightEntry_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Square-root factorization $W(\widetilde{x})^2 = R^{-1}(\widetilde{x})$ (`\eqref{eq:weights_lp}`)
for any $p \in \mathbb{R}$ and $\tau \ne 0$. -/
theorem irlsWeightSqrt_sq_eq_irlsPrecMatrix [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (x : EuclideanSpace ℝ n) :
    irlsWeightSqrt A b p τ x * irlsWeightSqrt A b p τ x = irlsPrecMatrix A b p τ x := by
  rw [irlsWeightSqrt_def, irlsPrecMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have hpos : 0 < (A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2 := by positivity
  rw [irlsWeightEntry_def, ← Real.rpow_add hpos]
  congr 1; ring

/-- `irlsPrecMatrix` is symmetric. -/
theorem isSymm_irlsPrecMatrix [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    (irlsPrecMatrix A b p τ x).IsSymm := by
  rw [irlsPrecMatrix_def]; exact Matrix.isSymm_diagonal _

/-- For $\tau \ne 0$, `irlsPrecMatrix A b p τ x` is symmetric positive definite. -/
theorem posDef_irlsPrecMatrix [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (x : EuclideanSpace ℝ n) : (irlsPrecMatrix A b p τ x).PosDef := by
  rw [irlsPrecMatrix_def, Matrix.posDef_diagonal_iff]
  exact fun i ↦ irlsWeightEntry_pos hτ p _

/-- Diagonal expansion of `weightedQuadFunctional` for `Matrix.diagonal d`. -/
theorem weightedQuadFunctional_diagonal [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (d : m → ℝ) (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A (Matrix.diagonal d) r₀ x =
      (1 / 2 : ℝ) * ∑ i : m, d i * (A.toEuclideanLin x - r₀).ofLp i ^ 2 := by
  rw [weightedQuadFunctional_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, star_trivial]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Coordinate expansion of `nonlinearWeightedObjective`:
$f(x) = \frac{1}{2} \sum_i ((Ax - b)_i^2 + \tau^2)^{(p - 2) / 2} (Ax - b)_i^2$. -/
theorem nonlinearWeightedObjective_eq_sum [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (x : EuclideanSpace ℝ n) :
    nonlinearWeightedObjective A b p τ x =
      (1 / 2 : ℝ) * ∑ i : m,
        ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
          (A.toEuclideanLin x - b).ofLp i ^ 2 := by
  rw [nonlinearWeightedObjective_def, irlsPrecMatrix_def, weightedQuadFunctional_diagonal]
  simp only [irlsWeightEntry_def]

/-- Exact algebraic relation between the smoothed $\ell_p$ objective $\Phi_{p,\tau}(x)$ and the
self-weighted functional $f(x) = \frac{1}{2}\|Ax - b\|_{R^{-1}(x)}^2$ (`\eqref{eq:MM_f}`):
for $p \ne 0$ and $\tau \ne 0$,
$\Phi_{p,\tau}(x) = \frac{2}{p} f(x) + \frac{\tau^2}{p} \sum_i [R^{-1}(x)]_{i,i}$. -/
theorem smoothedLpObjective_eq_nonlinearWeightedObjective_add [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {p τ : ℝ} (hp : p ≠ 0) (hτ : τ ≠ 0) (x : EuclideanSpace ℝ n) :
    smoothedLpObjective A b p τ x =
      (2 / p) * nonlinearWeightedObjective A b p τ x +
        (τ ^ 2 / p) * ∑ i : m, irlsPrecMatrix A b p τ x i i := by
  rw [smoothedLpObjective_def, nonlinearWeightedObjective_eq_sum]
  simp only [irlsPrecMatrix_apply_self, irlsWeightEntry_def]
  have hterm (i : m) :
      ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2) =
        ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ ((p - 2) / 2) *
          (A.toEuclideanLin x - b).ofLp i ^ 2 +
        τ ^ 2 * ((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) ^ ((p - 2) / 2) := by
    set u : ℝ := (A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2
    have hu : 0 < u := by positivity
    have hpow : u ^ (p / 2) = u ^ ((p - 2) / 2) * u := by
      rw [show p / 2 = (p - 2) / 2 + 1 by ring, Real.rpow_add_one hu.ne']
    rw [hpow]; dsimp only [u]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hp]

/-- At $\tau = 0$ and $p > 0$, $\Phi_{p,0}(x) = \frac{1}{p}\sum_i |[Ax - b]_i|^p$ coincides with
$\frac{2}{p} f(x)$ whenever no residual component vanishes (or when $p > 2$, unconditionally). -/
theorem smoothedLpObjective_zero_smoothing_eq [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ n) (hr : ∀ i : m, (A.toEuclideanLin x - b).ofLp i ≠ 0) :
    smoothedLpObjective A b p 0 x = (1 / p) * ∑ i : m, |(A.toEuclideanLin x - b).ofLp i| ^ p ∧
      smoothedLpObjective A b p 0 x = (2 / p) * nonlinearWeightedObjective A b p 0 x := by
  refine ⟨?_, ?_⟩
  · rw [smoothedLpObjective_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, ← sq_abs,
      ← Real.rpow_natCast |(A.toEuclideanLin x - b).ofLp i| 2,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  · rw [smoothedLpObjective_def, nonlinearWeightedObjective_eq_sum]
    have hterm (i : m) : ((A.toEuclideanLin x - b).ofLp i ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2) =
        ((A.toEuclideanLin x - b).ofLp i ^ 2 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) *
          (A.toEuclideanLin x - b).ofLp i ^ 2 := by
      have hsq : (A.toEuclideanLin x - b).ofLp i ^ 2 ≠ 0 := pow_ne_zero 2 (hr i)
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      have hu : (A.toEuclideanLin x - b).ofLp i ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
        rw [h0, add_zero]; exact hsq
      rw [show p / 2 = (p - 2) / 2 + 1 by ring, Real.rpow_add_one hu, h0, add_zero]
    rw [show (2 / p) * ((1 / 2 : ℝ) * ∑ i : m,
          ((A.toEuclideanLin x - b).ofLp i ^ 2 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) *
            (A.toEuclideanLin x - b).ofLp i ^ 2) =
        (1 / p) * ∑ i : m,
          ((A.toEuclideanLin x - b).ofLp i ^ 2 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) *
            (A.toEuclideanLin x - b).ofLp i ^ 2 by
      field_simp [hp.ne']]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; exact hterm i

private lemma hasGradientAt_coord_residual [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m) (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y ↦ (A.toEuclideanLin y - b).ofLp i) (colVec Aᵀ i) x := by
  let L : EuclideanSpace ℝ n →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ (colVec Aᵀ i)
  have hEq : (fun y ↦ (A.toEuclideanLin y - b).ofLp i) = fun y ↦ L y - b.ofLp i := by
    ext y; simp only [L, InnerProductSpace.toDual_apply_apply, PiLp.sub_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, colVec_ofLp_apply,
      Matrix.transpose_apply, star_trivial, sub_left_inj]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hEq, hasGradientAt_iff_hasFDerivAt]
  simpa [L] using (L.hasFDerivAt (x := x)).sub_const (b.ofLp i)

private lemma hasGradientAt_smoothedLp_term [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {p τ : ℝ} (hτ : τ ≠ 0)
    (i : m) (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y ↦ ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2))
      ((p * irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) *
          (A.toEuclideanLin x - b).ofLp i) • colVec Aᵀ i) x := by
  set r : ℝ := (A.toEuclideanLin x - b).ofLp i
  have hu : 0 < r ^ 2 + τ ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + τ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (τ ^ 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2))
      ((p / 2) * (r ^ 2 + τ ^ 2) ^ (p / 2 - 1)) (r ^ 2 + τ ^ 2) := by
    simpa [hu.ne'] using
      Real.hasDerivAt_rpow_const (x := r ^ 2 + τ ^ 2) (p := p / 2) (Or.inl hu.ne')
  have hOuter : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + τ ^ 2) ^ (p / 2))
      (p * irlsWeightEntry p τ r * r) r := by
    have hc : HasDerivAt ((fun u : ℝ ↦ u ^ (p / 2)) ∘ fun t : ℝ ↦ t ^ 2 + τ ^ 2)
        ((p / 2 * (r ^ 2 + τ ^ 2) ^ (p / 2 - 1)) * (2 * r)) r := h2.comp r h1
    change HasDerivAt (fun t : ℝ ↦ (t ^ 2 + τ ^ 2) ^ (p / 2))
        ((p / 2 * (r ^ 2 + τ ^ 2) ^ (p / 2 - 1)) * (2 * r)) r at hc
    convert hc using 1
    rw [irlsWeightEntry_def, show (p - 2) / 2 = p / 2 - 1 by ring]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y ↦ ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2))
      ((p * irlsWeightEntry p τ r * r) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)) (colVec Aᵀ i)) x := by
    have hc := HasDerivAt.comp_hasFDerivAt x hOuter
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord_residual A b i x))
    simpa [Function.comp_def] using hc
  simpa only [map_smul] using hf

/-- Exact Fréchet gradient of `smoothedLpObjective`: for $p \ne 0$ and $\tau \ne 0$,
$\nabla \Phi_{p,\tau}(x) = A^\top R^{-1}(x) (A x - b)$. -/
theorem hasGradientAt_smoothedLpObjective [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {p τ : ℝ} (hp : p ≠ 0) (hτ : τ ≠ 0)
    (x : EuclideanSpace ℝ n) :
    HasGradientAt (smoothedLpObjective A b p τ)
      ((Aᵀ * irlsPrecMatrix A b p τ x).toEuclideanLin (A.toEuclideanLin x - b)) x := by
  have hsum : HasGradientAt
      (fun y ↦ ∑ i : m, ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2))
      (∑ i : m, (p * irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) *
        (A.toEuclideanLin x - b).ofLp i) • colVec Aᵀ i) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let Fi : m → EuclideanSpace ℝ n → ℝ := fun i y ↦
      ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2)
    let Fi' : m → EuclideanSpace ℝ n →L[ℝ] ℝ := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n))
        ((p * irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) *
          (A.toEuclideanLin x - b).ofLp i) • colVec Aᵀ i)
    have hfd := HasFDerivAt.sum (u := (Finset.univ : Finset m)) (A := Fi) (A' := Fi')
      fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_smoothedLp_term A b hτ i x)
    have hFunEq : (fun y ↦ ∑ i : m, ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2)) =
        ∑ i : m, Fi i := by
      ext y; simp [Fi]
    rw [hFunEq]
    simpa [Fi', map_sum] using hfd
  have hsmul : HasGradientAt (smoothedLpObjective A b p τ)
      ((1 / p) • ∑ i : m, (p * irlsWeightEntry p τ ((A.toEuclideanLin x - b).ofLp i) *
        (A.toEuclideanLin x - b).ofLp i) • colVec Aᵀ i) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hEq : smoothedLpObjective A b p τ =
        fun y ↦ (1 / p) • ∑ i : m, ((A.toEuclideanLin y - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2) := by
      ext y; simp
    rw [hEq, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hsum).const_smul (1 / p)
  convert hsmul using 1
  rw [Finset.smul_sum]
  apply WithLp.ofLp_injective 2; ext j
  simp only [toEuclideanLin, toLpLin_apply, irlsPrecMatrix_def, Matrix.mul_diagonal,
    mulVec, dotProduct, Matrix.transpose_apply]
  have hRhs : (∑ i : m, (1 / p) •
        (p * irlsWeightEntry p τ ((WithLp.toLp 2 (A *ᵥ x.ofLp) - b).ofLp i) *
          (WithLp.toLp 2 (A *ᵥ x.ofLp) - b).ofLp i) • colVec Aᵀ i).ofLp j =
      ∑ i : m, (1 / p) * (p * irlsWeightEntry p τ ((WithLp.toLp 2 (A *ᵥ x.ofLp) - b).ofLp i) *
        (WithLp.toLp 2 (A *ᵥ x.ofLp) - b).ofLp i) * A i j := by
    have hSumOfLp : ∀ (f : m → EuclideanSpace ℝ n),
        (∑ i : m, f i).ofLp j = ∑ i : m, (f i).ofLp j := fun f ↦ by
      induction (Finset.univ : Finset m) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hSumOfLp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply, Matrix.transpose_apply]
    ring
  rw [hRhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [irlsWeightEntry_def]; field_simp [hp]

/-- Gradient formula $\nabla \Phi_{p,\tau}(x) = A^\top R^{-1}(x)(Ax - b)$ for
$p \ne 0, \tau \ne 0$. -/
theorem gradient_smoothedLpObjective [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {p τ : ℝ} (hp : p ≠ 0) (hτ : τ ≠ 0)
    (x : EuclideanSpace ℝ n) :
    gradient (smoothedLpObjective A b p τ) x =
      (Aᵀ * irlsPrecMatrix A b p τ x).toEuclideanLin (A.toEuclideanLin x - b) :=
  (hasGradientAt_smoothedLpObjective A b hp hτ x).gradient

/-- Quadratic IRLS tangent majorant of $\Phi_{p,\tau}$ anchored at $\widetilde{x}$:
$Q_{p,\tau}(x; \widetilde{x}) = \Phi_{p,\tau}(\widetilde{x}) + g_{R^{-1}(\widetilde{x})}(x) -
g_{R^{-1}(\widetilde{x})}(\widetilde{x})$. Minimizing $Q_{p,\tau}(\cdot; \widetilde{x})$ is
equivalent to minimizing the weighted least-squares functional $g_{R^{-1}(\widetilde{x})}$
(`\eqref{eq: LSR}` with weights `\eqref{eq:weights_lp}`). -/
noncomputable def irlsTangentMajorant [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ)
    (xRef x : EuclideanSpace ℝ n) : ℝ :=
  smoothedLpObjective A b p τ xRef +
    (weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b x -
      weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b xRef)

theorem irlsTangentMajorant_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ) (xRef x : EuclideanSpace ℝ n) :
    irlsTangentMajorant A b p τ xRef x =
      smoothedLpObjective A b p τ xRef +
        (weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b x -
          weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b xRef) := by rfl

/-- Value tangency $Q_{p,\tau}(\widetilde{x}; \widetilde{x}) = \Phi_{p,\tau}(\widetilde{x})$. -/
@[simp, grind =] theorem irlsTangentMajorant_self [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ)
    (xRef : EuclideanSpace ℝ n) :
    irlsTangentMajorant A b p τ xRef xRef = smoothedLpObjective A b p τ xRef := by
  simp [irlsTangentMajorant_def]

/-- Gradient tangency at the anchor point: for $p \ne 0$ and $\tau \ne 0$,
$\nabla_x Q_{p,\tau}(\widetilde{x}; \widetilde{x}) = \nabla \Phi_{p,\tau}(\widetilde{x})$. -/
theorem hasGradientAt_irlsTangentMajorant_self [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {p τ : ℝ}
    (hp : p ≠ 0) (hτ : τ ≠ 0) (xRef : EuclideanSpace ℝ n) :
    HasGradientAt (irlsTangentMajorant A b p τ xRef)
      (gradient (smoothedLpObjective A b p τ) xRef) xRef := by
  rw [gradient_smoothedLpObjective A b hp hτ xRef, hasGradientAt_iff_hasFDerivAt]
  have hg := hasGradientAt_weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b xRef
  rw [symmPart_eq_self (isSymm_irlsPrecMatrix A b p τ xRef),
    hasGradientAt_iff_hasFDerivAt] at hg
  have hEq : irlsTangentMajorant A b p τ xRef =
      fun x ↦ weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b x +
        (smoothedLpObjective A b p τ xRef -
          weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b xRef) := by
    ext x; rw [irlsTangentMajorant_def]; ring
  rw [hEq]
  exact hg.add_const _

private lemma rpow_sub_le_mul_rpow_sub_one {u v q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    u ^ q - v ^ q ≤ q * v ^ (q - 1) * (u - v) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc u v) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hu.trans_le ht.1).ne'
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ q) (Set.Ioo u v) := fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne q (hu.trans ht.1).ne').differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ q) huv hcont hdiff
    have hc_pos : 0 < c := hu.trans hc.1
    have hderiv : deriv (fun t : ℝ ↦ t ^ q) c = q * c ^ (q - 1) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv]
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at hslope
    have hle : v ^ (q - 1) ≤ c ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hmul : q * v ^ (q - 1) * (v - u) ≤ q * c ^ (q - 1) * (v - u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hq0.le) (sub_nonneg.mpr huv.le)
    linarith
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc v u) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hv.trans_le ht.1).ne'
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ q) (Set.Ioo v u) := fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne q (hv.trans ht.1).ne').differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ q) hvu hcont hdiff
    have hc_pos : 0 < c := hv.trans hc.1
    have hderiv : deriv (fun t : ℝ ↦ t ^ q) c = q * c ^ (q - 1) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv]
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr hvu.ne')] at hslope
    have hle : c ^ (q - 1) ≤ v ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hv hc.1.le (by linarith)
    have hmul : q * c ^ (q - 1) * (u - v) ≤ q * v ^ (q - 1) * (u - v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hq0.le) (sub_nonneg.mpr hvu.le)
    linarith

private lemma rpow_sub_lt_mul_rpow_sub_one {u v q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq0 : 0 < q) (hq1 : q < 1) (huv_ne : u ≠ v) :
    u ^ q - v ^ q < q * v ^ (q - 1) * (u - v) := by
  rcases huv_ne.lt_or_gt with huv | hvu
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc u v) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hu.trans_le ht.1).ne'
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ q) (Set.Ioo u v) := fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne q (hu.trans ht.1).ne').differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ q) huv hcont hdiff
    have hc_pos : 0 < c := hu.trans hc.1
    have hderiv : deriv (fun t : ℝ ↦ t ^ q) c = q * c ^ (q - 1) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv]
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at hslope
    have hlt : v ^ (q - 1) < c ^ (q - 1) :=
      Real.rpow_lt_rpow_of_neg hc_pos hc.2 (by linarith)
    have hmul : q * v ^ (q - 1) * (v - u) < q * c ^ (q - 1) * (v - u) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hq0) (sub_pos.mpr huv)
    linarith
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc v u) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hv.trans_le ht.1).ne'
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ q) (Set.Ioo v u) := fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne q (hv.trans ht.1).ne').differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ q) hvu hcont hdiff
    have hc_pos : 0 < c := hv.trans hc.1
    have hderiv : deriv (fun t : ℝ ↦ t ^ q) c = q * c ^ (q - 1) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv]
    rw [hderiv, eq_div_iff (sub_ne_zero.mpr hvu.ne')] at hslope
    have hlt : c ^ (q - 1) < v ^ (q - 1) :=
      Real.rpow_lt_rpow_of_neg hv hc.1 (by linarith)
    have hmul : q * c ^ (q - 1) * (u - v) < q * v ^ (q - 1) * (u - v) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hq0) (sub_pos.mpr hvu)
    linarith

private lemma weightedQuadFunctional_irlsPrecMatrix_sub_eq [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p τ : ℝ)
    (xRef x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b x -
        weightedQuadFunctional A (irlsPrecMatrix A b p τ xRef) b xRef =
      (1 / 2 : ℝ) * ∑ i : m,
        ((A.toEuclideanLin xRef - b).ofLp i ^ 2 + τ ^ 2) ^ (p / 2 - 1) *
          (((A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2) -
            ((A.toEuclideanLin xRef - b).ofLp i ^ 2 + τ ^ 2)) := by
  rw [irlsPrecMatrix_def, weightedQuadFunctional_diagonal, weightedQuadFunctional_diagonal,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [irlsWeightEntry_def, show (p - 2) / 2 = p / 2 - 1 by ring]; ring

/-- Global IRLS majorization property: for $0 < p \le 2$ and $\tau \ne 0$,
$\Phi_{p,\tau}(x) \le Q_{p,\tau}(x; \widetilde{x})$ for all $x, \widetilde{x}$. -/
theorem smoothedLpObjective_le_irlsTangentMajorant [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {p τ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hτ : τ ≠ 0)
    (xRef x : EuclideanSpace ℝ n) :
    smoothedLpObjective A b p τ x ≤ irlsTangentMajorant A b p τ xRef x := by
  rw [irlsTangentMajorant_def, ← sub_le_iff_le_add', smoothedLpObjective_def,
    smoothedLpObjective_def, ← mul_sub, ← Finset.sum_sub_distrib,
    weightedQuadFunctional_irlsPrecMatrix_sub_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u : ℝ := (A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2
  set v : ℝ := (A.toEuclideanLin xRef - b).ofLp i ^ 2 + τ ^ 2
  have h := rpow_sub_le_mul_rpow_sub_one (u := u) (v := v) (q := p / 2)
    (by positivity) (by positivity) (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / p)
  convert hmul using 1; field_simp [hp0.ne']

/-- Strict IRLS majorization property: for $0 < p < 2$ and $\tau \ne 0$,
$\Phi_{p,\tau}(x) < Q_{p,\tau}(x; \widetilde{x})$ whenever some residual entry satisfies
$([Ax - b]_i)^2 \ne ([A\widetilde{x} - b]_i)^2$. -/
theorem smoothedLpObjective_lt_irlsTangentMajorant_of_sq_ne [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {p τ : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hτ : τ ≠ 0)
    {xRef x : EuclideanSpace ℝ n}
    (hne : ∃ i : m, (A.toEuclideanLin x - b).ofLp i ^ 2 ≠ (A.toEuclideanLin xRef - b).ofLp i ^ 2) :
    smoothedLpObjective A b p τ x < irlsTangentMajorant A b p τ xRef x := by
  rcases hne with ⟨i₀, hi₀⟩
  rw [irlsTangentMajorant_def, ← sub_lt_iff_lt_add', smoothedLpObjective_def,
    smoothedLpObjective_def, ← mul_sub, ← Finset.sum_sub_distrib,
    weightedQuadFunctional_irlsPrecMatrix_sub_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h := rpow_sub_le_mul_rpow_sub_one
      (u := (A.toEuclideanLin x - b).ofLp i ^ 2 + τ ^ 2)
      (v := (A.toEuclideanLin xRef - b).ofLp i ^ 2 + τ ^ 2)
      (q := p / 2) (by positivity) (by positivity) (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / p)
    convert hmul using 1; field_simp [hp0.ne']
  · have h := rpow_sub_lt_mul_rpow_sub_one
      (u := (A.toEuclideanLin x - b).ofLp i₀ ^ 2 + τ ^ 2)
      (v := (A.toEuclideanLin xRef - b).ofLp i₀ ^ 2 + τ ^ 2)
      (q := p / 2) (by positivity) (by positivity) (by linarith) (by linarith)
      (fun heq ↦ hi₀ (by linarith))
    have hmul := mul_lt_mul_of_pos_left h (by positivity : 0 < 1 / p)
    convert hmul using 1; field_simp [hp0.ne']

end IRLSMajorant

/-! ### 2. Repaired Proposition 1: preconditioner-drift identity and flexible MM monotonicity -/

section RepairedProposition1
variable {m n : Type*}

/-- Shift invariance of `weightedQuadFunctional` under initial guess $x_0$ with
$r_0 = b - A x_0$: $g_W(b; x_0 + x) = g_W(r_0; x)$. -/
theorem weightedQuadFunctional_add_init [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (W : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (x₀ x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W b (x₀ + x) =
      weightedQuadFunctional A W (b - A.toEuclideanLin x₀) x := by
  rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply, map_add]
  have hEq : A.toEuclideanLin x₀ + A.toEuclideanLin x - b =
      A.toEuclideanLin x - (b - A.toEuclideanLin x₀) := by abel
  rw [hEq]

/-- Zero-padded embedding $\mathbb{R}^k \to \mathbb{R}^{k+1}$ sending $y \mapsto [y; 0]$
(used in Proposition 1 for $\nu = U_{k+1}(y_k - [y_{k-1}; 0])$). -/
def padZeroLast {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc y.ofLp 0)

@[simp, grind =] theorem padZeroLast_ofLp_castSucc {k : ℕ} (y : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : (padZeroLast y).ofLp i.castSucc = y.ofLp i := by
  simp [padZeroLast]

@[simp, grind =] theorem padZeroLast_ofLp_last {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (padZeroLast y).ofLp (Fin.last k) = 0 := by
  simp [padZeroLast]

/-- Action of `U.toEuclideanLin` on `padZeroLast y` equals `U.firstCols.toEuclideanLin y`. -/
@[simp] theorem toEuclideanLin_padZeroLast {k : ℕ} (U : Matrix m (Fin (k + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    U.toEuclideanLin (padZeroLast y) = U.firstCols.toEuclideanLin y := by
  apply WithLp.ofLp_injective 2; ext r
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.firstCols_apply]

/-- Repaired residual-difference coordinate formula for Proposition 1 (`main_arXive.tex:611`,
repairing the $U_k \to U_{k+1}$ dimension typo): when $U_k = U_{k+1}\text{.firstCols}$,
$r_{k-1} = U_k y_{k-1}$, and $r_k = U_{k+1} y_k$, we have
$\nu = r_k - r_{k-1} = U_{k+1}(y_k - [y_{k-1}; 0]) \in \mathcal{R}(U_{k+1})$. -/
theorem residual_sub_eq_toEuclideanLin {k : ℕ} (U : Matrix m (Fin (k + 1)) ℝ)
    {Uprev : Matrix m (Fin k) ℝ} (hUprev : Uprev = U.firstCols)
    (yPrev : EuclideanSpace ℝ (Fin k)) (yCurr : EuclideanSpace ℝ (Fin (k + 1))) :
    U.toEuclideanLin yCurr - Uprev.toEuclideanLin yPrev =
        U.toEuclideanLin (yCurr - padZeroLast yPrev) ∧
      U.toEuclideanLin yCurr - Uprev.toEuclideanLin yPrev ∈ colRange U := by
  subst hUprev
  have hEq : U.toEuclideanLin yCurr - U.firstCols.toEuclideanLin yPrev =
      U.toEuclideanLin (yCurr - padZeroLast yPrev) := by
    rw [map_sub, toEuclideanLin_padZeroLast]
  exact ⟨hEq, mem_colRange_iff.mpr ⟨_, hEq.symm⟩⟩

/-- Preconditioner-drift operator
$\Delta^{(k)} = \sum_{i=1}^{k+1} (R_i^{-1} - R_{k+1}^{-1}) u_i u_i^\top$
on the residual space $\mathbb{R}^m$. -/
def precDriftMatrix [Fintype m] {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) : Matrix m m ℝ :=
  ∑ i : Fin (k + 1), precErrorMatrix Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i)

theorem precDriftMatrix_def [Fintype m] {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) :
    precDriftMatrix Rinv U =
      ∑ i : Fin (k + 1),
        precErrorMatrix Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) := by rfl

/-- Since $E_{k+1}^{(k)} = R_{k+1}^{-1} - R_{k+1}^{-1} = 0$, the $(k+1)$-st summand of
`precDriftMatrix` vanishes, reducing the sum to $1 \le i \le k$ (`Fin k`, repairing the
$k - 1 \to k$ upper-limit typo in `main_arXive.tex:641`). -/
theorem precDriftMatrix_eq_sum_init [Fintype m] {k : ℕ} (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) :
    precDriftMatrix Rinv U =
      ∑ i : Fin k, precErrorMatrix Rinv i.castSucc *
        Matrix.vecMulVec (fun r ↦ U r i.castSucc) (fun s ↦ U s i.castSucc) := by
  rw [precDriftMatrix_def, Fin.sum_univ_castSucc, precErrorMatrix_last, Matrix.zero_mul, add_zero]

/-- If $R_i^{-1} = R_{k+1}^{-1}$ for all $1 \le i \le k$ (in particular at $k = 1$ right after a
restart when $R_1^{-1} = R_2^{-1} = R^{-1}(x_0)$), `precDriftMatrix Rinv U` vanishes identically. -/
theorem precDriftMatrix_eq_zero_of_const [Fintype m] {k : ℕ}
    {Rinv : Fin (k + 1) → Matrix m m ℝ} (U : Matrix m (Fin (k + 1)) ℝ)
    (hConst : ∀ i : Fin k, Rinv i.castSucc = Rinv (Fin.last k)) :
    precDriftMatrix Rinv U = 0 := by
  rw [precDriftMatrix_eq_sum_init]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [precErrorMatrix_def, hConst i, sub_self, Matrix.zero_mul]

/-- On $\mathcal{R}(U_{k+1})$ with orthonormal $U_{k+1}$, $\bar{R}_{k+1} - R_{k+1}^{-1}$ acts
identically as `precDriftMatrix Rinv U`. -/
theorem aggPrecMatrix_sub_last_eq_precDriftMatrix_on_colRange [Fintype m] [DecidableEq m] {k : ℕ}
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange U) :
    (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin u =
      (precDriftMatrix Rinv U).toEuclideanLin u := by
  rw [aggPrecMatrix_sub_last_toEuclideanLin_of_mem_colRange Rinv hU hu,
    precDriftMatrix_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_mul_apply]
  have hvmv : (Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i)).toEuclideanLin u =
      ⟪colVec U i, u⟫_ℝ • colVec U i := by
    apply WithLp.ofLp_injective 2; ext r; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvmv, map_smul]

private lemma compressed_posSemidef_of_hessian_posSemidef [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (hPSD : (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols).PosSemidef) :
    (firstRows T * M + (firstRows T * M)ᵀ).PosSemidef := by
  classical
  rw [← hFGK.two_smul_compressed_symmPart_aggPrecMatrix]
  simpa using hPSD.smul (by norm_num : (0 : ℝ) ≤ 2)

private lemma compressed_posDef_of_hessian_posDef [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (hPD : (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols).PosDef) :
    (firstRows T * M + (firstRows T * M)ᵀ).PosDef := by
  classical
  rw [← hFGK.two_smul_compressed_symmPart_aggPrecMatrix]
  simpa using hPD.smul (by norm_num : (0 : ℝ) < 2)

/-- Subspace-nesting descent of $\bar{g}^{(k)}$ (`main_arXive.tex:638–639`): if $x_{k-1} \in
\mathcal{R}(V_k)$ (e.g. via $\mathcal{R}(V_{k-1}) \subseteq \mathcal{R}(V_k)$) and $s_k$ solves
the flexible APD/ADP/PAD system with symmetric preconditioners and positive semidefinite projected
Hessian, then $0 \le \bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k)$. -/
theorem weightedQuadFunctional_aggPrecMatrix_sub_nonneg [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]
    {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hPSD : (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols).PosSemidef)
    {sk : EuclideanSpace ℝ (Fin k)} (hSol : IsFlexibleProjectedSol r₀ Rinv U M T sk)
    {xPrev : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ colRange V.firstCols) :
    0 ≤ weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xPrev -
      weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ (V.firstCols.toEuclideanLin sk) := by
  rcases mem_colRange_iff.mp hxPrev with ⟨sPrev, rfl⟩
  rw [weightedQuadFunctional_aggPrecMatrix_eq_symmPart,
    weightedQuadFunctional_aggPrecMatrix_eq_symmPart, ← restrictedQuadFunctional_apply,
    ← restrictedQuadFunctional_apply, sub_nonneg]
  exact (hFGK.forall_restrictedQuadFunctional_le_iff hSymm
    (compressed_posSemidef_of_hessian_posSemidef hFGK hPSD) sk).mpr hSol sPrev

/-- Strict subspace-nesting descent $K = \bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k) > 0$
(`main_arXive.tex:638`) whenever the preconditioners are symmetric, the projected Hessian is
positive definite (`Matrix.PosDef`), and $x_k \ne x_{k-1}$. -/
theorem weightedQuadFunctional_aggPrecMatrix_sub_pos_of_ne [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]
    {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hPD : (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols).PosDef)
    {sk : EuclideanSpace ℝ (Fin k)} (hSol : IsFlexibleProjectedSol r₀ Rinv U M T sk)
    {xPrev : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ colRange V.firstCols)
    (hne : V.firstCols.toEuclideanLin sk ≠ xPrev) :
    0 < weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xPrev -
      weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ (V.firstCols.toEuclideanLin sk) := by
  rcases mem_colRange_iff.mp hxPrev with ⟨sPrev, rfl⟩
  have hsNe : sPrev ≠ sk := fun hEq ↦ hne (congrArg V.firstCols.toEuclideanLin hEq.symm)
  have hPD' := compressed_posDef_of_hessian_posDef hFGK hPD
  obtain ⟨sStar, hMinStar, hUniq⟩ := hFGK.existsUnique_minimizer_of_posDef hSymm hPD'
  have hskEq : sk = sStar := hUniq sk
    ((hFGK.forall_restrictedQuadFunctional_le_iff hSymm hPD'.posSemidef sk).mpr hSol)
  subst hskEq
  rw [weightedQuadFunctional_aggPrecMatrix_eq_symmPart,
    weightedQuadFunctional_aggPrecMatrix_eq_symmPart, ← restrictedQuadFunctional_apply,
    ← restrictedQuadFunctional_apply, sub_pos]
  exact lt_of_le_of_ne (hMinStar sPrev) fun hValEq ↦ hsNe <| hUniq sPrev fun t ↦ hValEq ▸ hMinStar t

/-- Exact $g^{(k)}$-difference identity across two iterates whose residuals lie in
$\mathcal{R}(U_{k+1})$ (repairing `main_arXive.tex:634–636`):
$g^{(k)}(x_{k-1}) - g^{(k)}(x_k) = (\bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k)) -
\frac{1}{2}(r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k)$. -/
theorem weightedQuadFunctional_last_sub_eq [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {xPrev xCurr : EuclideanSpace ℝ n}
    (hrPrev : r₀ - A.toEuclideanLin xPrev ∈ colRange U)
    (hrCurr : r₀ - A.toEuclideanLin xCurr ∈ colRange U) :
    let rPrev := r₀ - A.toEuclideanLin xPrev
    let rCurr := r₀ - A.toEuclideanLin xCurr
    weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xPrev -
        weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xCurr =
      (weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xPrev -
          weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xCurr) -
        (1 / 2 : ℝ) * (⟪rPrev, (precDriftMatrix Rinv U).toEuclideanLin rPrev⟫_ℝ -
          ⟪rCurr, (precDriftMatrix Rinv U).toEuclideanLin rCurr⟫_ℝ) := by
  intro rPrev rCurr
  have hGap (x : EuclideanSpace ℝ n) (hr : r₀ - A.toEuclideanLin x ∈ colRange U) :
      weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ x -
          weightedQuadFunctional A (Rinv (Fin.last k)) r₀ x =
        (1 / 2 : ℝ) *
          ⟪r₀ - A.toEuclideanLin x,
            (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin x)⟫_ℝ := by
    rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      show A.toEuclideanLin x - r₀ = -(r₀ - A.toEuclideanLin x) by abel,
      map_neg, inner_neg_left, inner_neg_right, neg_neg, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, ← mul_sub, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
      aggPrecMatrix_sub_last_eq_precDriftMatrix_on_colRange Rinv hU hr]
  have h1 := hGap xPrev hrPrev
  have h2 := hGap xCurr hrCurr
  dsimp only [rPrev, rCurr]
  linarith

/-- Polarized form of `weightedQuadFunctional_last_sub_eq`, exhibiting the exact bilinear pairing
$\frac{1}{2} \langle r_{k-1} - r_k, \Delta^{(S)} (r_{k-1} + r_k) \rangle$ between residual
difference and residual sum (contrasting with $\langle r_{k-1} - r_k, \Delta (r_{k-1} - r_k)
\rangle$ in `main_arXive.tex:635`). -/
theorem weightedQuadFunctional_last_sub_eq_polarized [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {xPrev xCurr : EuclideanSpace ℝ n}
    (hrPrev : r₀ - A.toEuclideanLin xPrev ∈ colRange U)
    (hrCurr : r₀ - A.toEuclideanLin xCurr ∈ colRange U) :
    let rPrev := r₀ - A.toEuclideanLin xPrev
    let rCurr := r₀ - A.toEuclideanLin xCurr
    weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xPrev -
        weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xCurr =
      (weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xPrev -
          weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xCurr) -
        (1 / 2 : ℝ) * ⟪rPrev - rCurr,
          (symmPart (precDriftMatrix Rinv U)).toEuclideanLin (rPrev + rCurr)⟫_ℝ := by
  intro rPrev rCurr
  rw [weightedQuadFunctional_last_sub_eq A r₀ Rinv hU hrPrev hrCurr]
  congr 2
  set S := symmPart (precDriftMatrix Rinv U)
  have hS : S.IsSymm := isSymm_symmPart _
  have hSymm (u : EuclideanSpace ℝ m) :
      ⟪u, (precDriftMatrix Rinv U).toEuclideanLin u⟫_ℝ = ⟪u, S.toEuclideanLin u⟫_ℝ := by
    exact (inner_symmPart_self (precDriftMatrix Rinv U) u).symm
  have hCross : ⟪rPrev, S.toEuclideanLin rCurr⟫_ℝ = ⟪rCurr, S.toEuclideanLin rPrev⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp only [toEuclideanLin, toLpLin_apply, star_trivial, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
  have hPol (u v : EuclideanSpace ℝ m)
      (hC : ⟪u, S.toEuclideanLin v⟫_ℝ = ⟪v, S.toEuclideanLin u⟫_ℝ) :
      ⟪u, S.toEuclideanLin u⟫_ℝ - ⟪v, S.toEuclideanLin v⟫_ℝ =
        ⟪u - v, S.toEuclideanLin (u + v)⟫_ℝ := by
    rw [map_add S.toEuclideanLin, inner_add_right, inner_sub_left, inner_sub_left, hC]; ring
  rw [hSymm rPrev, hSymm rCurr, hPol rPrev rCurr hCross]

/-- Repaired exact-functional descent criterion: if the inexact objective $\bar{g}^{(k)}$ decreases
more than the exact drift gap $\frac{1}{2} |r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k|$,
then the exact $k$-th functional strictly decreases: $g^{(k)}(x_k) < g^{(k)}(x_{k-1})$. -/
theorem weightedQuadFunctional_last_lt_of_aggPrecMatrix_drop [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {xPrev xCurr : EuclideanSpace ℝ n}
    (hrPrev : r₀ - A.toEuclideanLin xPrev ∈ colRange U)
    (hrCurr : r₀ - A.toEuclideanLin xCurr ∈ colRange U)
    (hDrop : (1 / 2 : ℝ) *
        |⟪r₀ - A.toEuclideanLin xPrev,
            (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xPrev)⟫_ℝ -
          ⟪r₀ - A.toEuclideanLin xCurr,
            (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xCurr)⟫_ℝ| <
        weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xPrev -
          weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ xCurr) :
    weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xCurr <
      weightedQuadFunctional A (Rinv (Fin.last k)) r₀ xPrev := by
  have hEq := weightedQuadFunctional_last_sub_eq A r₀ Rinv hU hrPrev hrCurr
  have hle : (1 / 2 : ℝ) *
      (⟪r₀ - A.toEuclideanLin xPrev,
          (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xPrev)⟫_ℝ -
        ⟪r₀ - A.toEuclideanLin xCurr,
          (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xCurr)⟫_ℝ) ≤
      (1 / 2 : ℝ) *
        |⟪r₀ - A.toEuclideanLin xPrev,
            (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xPrev)⟫_ℝ -
          ⟪r₀ - A.toEuclideanLin xCurr,
            (precDriftMatrix Rinv U).toEuclideanLin (r₀ - A.toEuclideanLin xCurr)⟫_ℝ| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  linarith

/-- IRLS majorization step: for $0 < p \le 2$, $\tau \ne 0$, and
$R_{k+1}^{-1} = R^{-1}(\bar{x}_{k-1})$ (with $\bar{x}_{k-1} = x_0 + x_{k-1}$,
$\bar{x}_k = x_0 + x_k$), any strict decrease $g^{(k)}(x_k) < g^{(k)}(x_{k-1})$ guarantees strict
monotonicity $\Phi_{p,\tau}(\bar{x}_k) < \Phi_{p,\tau}(\bar{x}_{k-1})$ of the smoothed $\ell_p$
objective. -/
theorem smoothedLpObjective_lt_of_weightedQuadFunctional_last_lt [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    {p τ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hτ : τ ≠ 0)
    {xPrev xCurr : EuclideanSpace ℝ n}
    (hg : weightedQuadFunctional A (irlsPrecMatrix A b p τ (x₀ + xPrev))
        (b - A.toEuclideanLin x₀) xCurr <
      weightedQuadFunctional A (irlsPrecMatrix A b p τ (x₀ + xPrev))
        (b - A.toEuclideanLin x₀) xPrev) :
    smoothedLpObjective A b p τ (x₀ + xCurr) < smoothedLpObjective A b p τ (x₀ + xPrev) := by
  have hMaj := smoothedLpObjective_le_irlsTangentMajorant A b hp0 hp2 hτ (x₀ + xPrev) (x₀ + xCurr)
  rw [irlsTangentMajorant_def] at hMaj
  have h1 := weightedQuadFunctional_add_init A (irlsPrecMatrix A b p τ (x₀ + xPrev)) b x₀ xCurr
  have h2 := weightedQuadFunctional_add_init A (irlsPrecMatrix A b p τ (x₀ + xPrev)) b x₀ xPrev
  rw [h1, h2] at hMaj
  linarith

/-- Sharp repaired Proposition 1 (`\label{lemma1}`): for $0 < p \le 2$, $\tau \ne 0$, initial guess
$x_0$ ($r_0 = b - A x_0$), and $R_{k+1}^{-1} = R^{-1}(x_0 + x_{k-1})$, if the decrease in the
inexact functional $\bar{g}^{(k)}$ strictly exceeds the exact quadratic preconditioner-drift gap
$\frac{1}{2} |r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k|$, then both the exact $k$-th
weighted functional $g^{(k)}$ and the smoothed $\ell_p$ objective $\Phi_{p,\tau}$ strictly decrease
from $x_0 + x_{k-1}$ to $x_0 + x_k$. -/
theorem smoothedLpObjective_lt_of_aggPrecMatrix_drop [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    {p τ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hτ : τ ≠ 0)
    (Rinv : Fin (k + 1) → Matrix m m ℝ)
    {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {xPrev xCurr : EuclideanSpace ℝ n}
    (hRlast : Rinv (Fin.last k) = irlsPrecMatrix A b p τ (x₀ + xPrev))
    (hrPrev : (b - A.toEuclideanLin x₀) - A.toEuclideanLin xPrev ∈ colRange U)
    (hrCurr : (b - A.toEuclideanLin x₀) - A.toEuclideanLin xCurr ∈ colRange U)
    (hDrop : (1 / 2 : ℝ) *
        |⟪(b - A.toEuclideanLin x₀) - A.toEuclideanLin xPrev,
            (precDriftMatrix Rinv U).toEuclideanLin
              ((b - A.toEuclideanLin x₀) - A.toEuclideanLin xPrev)⟫_ℝ -
          ⟪(b - A.toEuclideanLin x₀) - A.toEuclideanLin xCurr,
            (precDriftMatrix Rinv U).toEuclideanLin
              ((b - A.toEuclideanLin x₀) - A.toEuclideanLin xCurr)⟫_ℝ| <
        weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀) xPrev -
          weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀) xCurr) :
    weightedQuadFunctional A (Rinv (Fin.last k)) (b - A.toEuclideanLin x₀) xCurr <
        weightedQuadFunctional A (Rinv (Fin.last k)) (b - A.toEuclideanLin x₀) xPrev ∧
      smoothedLpObjective A b p τ (x₀ + xCurr) < smoothedLpObjective A b p τ (x₀ + xPrev) := by
  have hg := weightedQuadFunctional_last_lt_of_aggPrecMatrix_drop A (b - A.toEuclideanLin x₀)
    Rinv hU hrPrev hrCurr hDrop
  refine ⟨hg, smoothedLpObjective_lt_of_weightedQuadFunctional_last_lt A b x₀ hp0 hp2 hτ ?_⟩
  rwa [← hRlast]

/-- First-step descent after restart (`main_arXive.tex:645`): at iteration $k = 1$ (or whenever all
previous preconditioners $R_1^{-1}, \dots, R_k^{-1}$ agree with $R_{k+1}^{-1} = R^{-1}(x_0)$), the
preconditioner-drift operator $\Delta$ vanishes identically, and any strict drop
$\bar{g}^{(k)}(0) > \bar{g}^{(k)}(x_k)$ (automatically guaranteed by
`weightedQuadFunctional_aggPrecMatrix_sub_pos_of_ne` when $x_k \ne 0$ and the projected Hessian is
SPD) gives $\Phi_{p,\tau}(x_0 + x_k) < \Phi_{p,\tau}(x_0)$. -/
theorem smoothedLpObjective_lt_first_step [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    {p τ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hτ : τ ≠ 0)
    (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (hConst : ∀ i : Fin k, Rinv i.castSucc = Rinv (Fin.last k))
    (hRlast : Rinv (Fin.last k) = irlsPrecMatrix A b p τ x₀)
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hFGK : IsFlexibleGK2 A (b - A.toEuclideanLin x₀) Rinv U V M T)
    (hPD : (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols).PosDef)
    {sk : EuclideanSpace ℝ (Fin k)}
    (hSol : IsFlexibleProjectedSol (b - A.toEuclideanLin x₀) Rinv U M T sk)
    (hne : V.firstCols.toEuclideanLin sk ≠ 0) :
    smoothedLpObjective A b p τ (x₀ + V.firstCols.toEuclideanLin sk) <
      smoothedLpObjective A b p τ x₀ := by
  have hSymm : ∀ i : Fin (k + 1), (Rinv i).IsSymm := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · rw [hRlast]; exact isSymm_irlsPrecMatrix A b p τ x₀
    · rw [hConst i, hRlast]; exact isSymm_irlsPrecMatrix A b p τ x₀
  have hDropPos :
      0 < weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀) 0 -
        weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀)
          (V.firstCols.toEuclideanLin sk) :=
    weightedQuadFunctional_aggPrecMatrix_sub_pos_of_ne hFGK hSymm hPD hSol
      (Submodule.zero_mem _) hne
  have hDelta0 : precDriftMatrix Rinv U = 0 := precDriftMatrix_eq_zero_of_const U hConst
  have hDrop : (1 / 2 : ℝ) *
      |⟪(b - A.toEuclideanLin x₀) - A.toEuclideanLin 0,
          (precDriftMatrix Rinv U).toEuclideanLin
            ((b - A.toEuclideanLin x₀) - A.toEuclideanLin 0)⟫_ℝ -
        ⟪(b - A.toEuclideanLin x₀) - A.toEuclideanLin (V.firstCols.toEuclideanLin sk),
          (precDriftMatrix Rinv U).toEuclideanLin
            ((b - A.toEuclideanLin x₀) - A.toEuclideanLin (V.firstCols.toEuclideanLin sk))⟫_ℝ| <
      weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀) 0 -
        weightedQuadFunctional A (aggPrecMatrix Rinv U) (b - A.toEuclideanLin x₀)
          (V.firstCols.toEuclideanLin sk) := by
    simpa [hDelta0] using hDropPos
  obtain ⟨_, hU, _, _, _, _, _⟩ := (isFlexibleGK2_def _ _ _ _ _ _ _).mp hFGK
  have hr0 : (b - A.toEuclideanLin x₀) - A.toEuclideanLin 0 ∈ colRange U := by
    simpa using (hFGK.residual_eq_toEuclideanLin 0).2
  have hrk : (b - A.toEuclideanLin x₀) - A.toEuclideanLin (V.firstCols.toEuclideanLin sk) ∈
      colRange U :=
    (hFGK.residual_eq_toEuclideanLin sk).2
  have hmain := (smoothedLpObjective_lt_of_aggPrecMatrix_drop A b x₀ hp0 hp2 hτ Rinv hU
    (by simpa using hRlast) hr0 hrk hDrop).2
  simpa using hmain

end RepairedProposition1

end Papers.arxiv_2510_18865
