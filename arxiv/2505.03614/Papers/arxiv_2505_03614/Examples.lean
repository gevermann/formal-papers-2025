module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam,
"A self-adaptive subgradient extragradient method with conjugate gradient-type direction for
pseudomonotone variational inequalities", arXiv:2505.03614 (v1), https://arxiv.org/abs/2505.03614v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2505_03614.Convergence

import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Concrete Variational Inequality Examples and Matrix Game Application

This module formalizes Section 4 (`Numerical Example`, , lines 606–725) of Arzuka,
Chaipunya, and Kumam, *A self-adaptive subgradient extragradient method with conjugate
gradient-type direction for pseudomonotone variational inequalities* (`arXiv:2505.03614v1`),
proving the structural, projection, monotonicity, Lipschitz, saddle-point, and strong convergence
properties of all three benchmark problems under standard Lean axioms:

1. **Sun's nonlinear variational inequality on $\mathbb{R}_+^d$**: coordinatewise
   metric projection onto the nonnegative orthant `sunNonnegOrthant d`, the tridiagonal quadratic
   operator `sunB1 d`, the nonsymmetric tridiagonal matrix `sunMatrixD d` and affine operator
   `sunB2 d` with global $3$-strong monotonicity, continuity and coercivity of `sunPhi d` on
   `sunNonnegOrthant d`, unconditional solution existence via the Hartman–Stampacchia theorem
   (`nonempty_vipSet_sunPhi`, `exists_ne_zero_mem_vipSet_sunPhi`), and verification of the
   parameter schedules `algo3Alpha` and `algo3Gamma`.
2. **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ ball example**: closed
   ball `ballFiveSet` of radius $5$ with explicit metric projection `nearestPointProj_ballFiveSet`,
   the radial scaling operator `ballPhi` $\Phi(x) = (7 - \|x\|) x$ and its globally well-behaved
   radial clamping `clampedBallPhi` $\widetilde{\Phi}(x) = (7 - \min\{\|x\|, 5\}) x$, uniqueness of
   the VIP solution $0$, subset pseudomonotonicity, non-monotonicity, sharp $7$-Lipschitz (hence
   $11$-Lipschitz) bounds, separation witnesses showing failure of global pseudomonotonicity,
   global Lipschitz continuity, and sequential weak continuity on $\ell^2(\mathbb{N}, \mathbb{R})$,
   weak zero-closedness of `clampedBallPhi` on `ballFiveSet`, and unconditional strong convergence
   $x_j \to 0$ of `algoX`.
3. **Nemirovski's Policeman–Burglar matrix game**: payoff matrix
   `policemanBurglarMatrix`, Euclidean probability simplices `euclSimplex n` and product strategy
   space `simplexProdSet n` in `matrixGameSpace n`, bilinear payoff `matrixGamePayoff`,
   skew-symmetric variational operator `matrixGameOp` (globally monotone, Lipschitz, and never
   strongly monotone for $n \ge 1$), exact equivalence between VIP solutions and saddle points
   (`mem_vipSet_matrixGameOp_iff_isSaddlePointOn`), saddle-point existence
   (`nonempty_vipSet_matrixGameOp`), and strong convergence of `algoX` to the metric projection of
   the anchor $\rho$ onto the saddle-point set (`tendsto_algoX_policemanBurglar`).

## Main declarations

- `sunNonnegOrthant`, `sunNonnegOrthant_def`, `mem_sunNonnegOrthant_iff`,
  `nonempty_sunNonnegOrthant`, `isClosed_sunNonnegOrthant`, `convex_sunNonnegOrthant`,
  `nearestPointProj_sunNonnegOrthant`: nonnegative orthant $\mathbb{R}_+^d$ and coordinatewise
  metric projection $\max(u_i, 0)$.
- `sunB1`, `sunB1_def`, `sunB1_apply`, `sunMatrixD`, `sunMatrixD_def`, `sunMatrixD_apply`,
  `sunB2`, `sunB2_def`, `sunB2_apply`, `sunPhi`, `sunPhi_def`, `sunPhi_apply`: Sun's nonlinear
  operator $\Phi = B_1 + B_2$ on $\mathbb{R}^d$.
- `isStronglyMonotoneOperator_three_sunB2`, `continuous_sunPhi`, `inner_sunPhi_self_ge`,
  `nonempty_vipSet_sunPhi`, `exists_ne_zero_mem_vipSet_sunPhi`: $3$-strong monotonicity of $B_2$,
  continuity and coercivity of $\Phi$, and nontrivial VIP solutions on $\mathbb{R}_+^d$.
- `algo3Alpha`, `algo3Alpha_def`, `algo3Alpha_apply`, `algo3Alpha_mem_Ioo`,
  `tendsto_sum_algo3Alpha_atTop`, `tendsto_algo3Alpha_zero`, `algo3Gamma`, `algo3Gamma_def`,
  `algo3Gamma_apply`, `algo3Gamma_nonneg`, `summable_algo3Gamma`: verification of the Halpern and
  CG schedules $\alpha_n = (2n + 1)^{-0.01}$ and $\Gamma_n = (n + 1)^{-1.2}$ at $n = k + 1$.
- `ballFiveSet`, `ballFiveSet_def`, `mem_ballFiveSet_iff`, `nonempty_ballFiveSet`,
  `isClosed_ballFiveSet`, `convex_ballFiveSet`, `nearestPointProj_ballFiveSet`: closed ball of
  radius $5$ in `ell2Real` and closed-form metric projection.
- `ballPhi`, `ballPhi_def`, `ballPhi_apply`, `clampedBallPhi`, `clampedBallPhi_def`,
  `clampedBallPhi_apply`, `eqOn_ballFiveSet_clampedBallPhi`, `vipSet_ballFiveSet_ballPhi`,
  `vipSet_ballFiveSet_clampedBallPhi`: radial operator $\Phi(x) = (7 - \|x\|)x$, radially clamped
  extension $\widetilde{\Phi}(x) = (7 - \min\{\|x\|, 5\})x$, and unique VIP solution $\{0\}$.
- `isPseudoMonotoneOperator_clampedBallPhi`, `isPseudoMonotoneOperatorOn_ballFiveSet_ballPhi`,
  `not_isMonotoneOperatorOn_ballFiveSet_ballPhi`, `lipschitzWith_seven_clampedBallPhi`,
  `lipschitzWith_eleven_clampedBallPhi`, `lipschitzOnWith_seven_ballPhi`,
  `lipschitzOnWith_eleven_ballPhi`, `not_isPseudoMonotoneOperator_ballPhi`,
  `not_exists_lipschitzWith_ballPhi`, `not_isSeqWeakContinuousOn_ballFiveSet_clampedBallPhi`,
  `not_isSeqWeakContinuousOn_ballFiveSet_ballPhi`,
  `isWeaklyZeroClosedOn_ballFiveSet_clampedBallPhi`, `tendsto_algoX_clampedBallPhi`: monotonicity,
  Lipschitz, and weak-topology analysis on `ell2Real` together with strong convergence $x_j \to 0$.
- `policemanBurglarMatrix`, `policemanBurglarMatrix_def`, `policemanBurglarMatrix_apply`,
  `matrixGameSpace`, `euclSimplex`, `euclSimplex_def`, `mem_euclSimplex_iff`, `simplexProdSet`,
  `simplexProdSet_def`, `mem_simplexProdSet_iff`, `nonempty_simplexProdSet`,
  `isCompact_simplexProdSet`, `isClosed_simplexProdSet`, `convex_simplexProdSet`,
  `matrixGamePayoff`, `matrixGamePayoff_def`, `matrixGamePayoff_apply`, `matrixGameOp`,
  `matrixGameOp_def`, `matrixGameOp_apply`, `inner_matrixGameOp_sub_eq_zero`,
  `isMonotoneOperator_matrixGameOp`, `not_isStronglyMonotoneOperator_matrixGameOp`,
  `exists_pos_lipschitzWith_matrixGameOp`, `mem_vipSet_matrixGameOp_iff_isSaddlePointOn`,
  `nonempty_vipSet_matrixGameOp`, `tendsto_algoX_policemanBurglar`: matrix-game saddle-point
  variational formulation and strong convergence for the Policeman–Burglar game.

## Source correspondence

Anchored to `subgrad-extragrad-cg-draft1.tex` (`arXiv:2505.03614v1`):

- Section 4, Example 4.1 (, lines 610–657):
  `sunNonnegOrthant`, `sunNonnegOrthant_def`, `mem_sunNonnegOrthant_iff`,
  `nonempty_sunNonnegOrthant`, `isClosed_sunNonnegOrthant`, `convex_sunNonnegOrthant`,
  `nearestPointProj_sunNonnegOrthant`, `sunB1`, `sunB1_def`, `sunB1_apply`, `sunMatrixD`,
  `sunMatrixD_def`, `sunMatrixD_apply`, `sunB2`, `sunB2_def`, `sunB2_apply`, `sunPhi`,
  `sunPhi_def`, `sunPhi_apply`, `isStronglyMonotoneOperator_three_sunB2`, `continuous_sunPhi`,
  `inner_sunPhi_self_ge`, `nonempty_vipSet_sunPhi`, `exists_ne_zero_mem_vipSet_sunPhi`,
  `algo3Alpha`, `algo3Alpha_def`, `algo3Alpha_apply`, `algo3Alpha_mem_Ioo`,
  `tendsto_sum_algo3Alpha_atTop`, `tendsto_algo3Alpha_zero`, `algo3Gamma`, `algo3Gamma_def`,
  `algo3Gamma_apply`, `algo3Gamma_nonneg`, `summable_algo3Gamma`.
- Section 4, Example 4.2 (, lines 659–687):
  `ballFiveSet`, `ballFiveSet_def`, `mem_ballFiveSet_iff`, `nonempty_ballFiveSet`,
  `isClosed_ballFiveSet`, `convex_ballFiveSet`, `nearestPointProj_ballFiveSet`, `ballPhi`,
  `ballPhi_def`, `ballPhi_apply`, `clampedBallPhi`, `clampedBallPhi_def`, `clampedBallPhi_apply`,
  `eqOn_ballFiveSet_clampedBallPhi`, `vipSet_ballFiveSet_ballPhi`,
  `vipSet_ballFiveSet_clampedBallPhi`, `isPseudoMonotoneOperator_clampedBallPhi`,
  `isPseudoMonotoneOperatorOn_ballFiveSet_ballPhi`, `not_isMonotoneOperatorOn_ballFiveSet_ballPhi`,
  `lipschitzWith_seven_clampedBallPhi`, `lipschitzWith_eleven_clampedBallPhi`,
  `lipschitzOnWith_seven_ballPhi`, `lipschitzOnWith_eleven_ballPhi`,
  `not_isPseudoMonotoneOperator_ballPhi`, `not_exists_lipschitzWith_ballPhi`,
  `not_isSeqWeakContinuousOn_ballFiveSet_clampedBallPhi`,
  `not_isSeqWeakContinuousOn_ballFiveSet_ballPhi`,
  `isWeaklyZeroClosedOn_ballFiveSet_clampedBallPhi`, `tendsto_algoX_clampedBallPhi`.
- Section 4, Example 4.3 (, lines 691–724):
  `policemanBurglarMatrix`, `policemanBurglarMatrix_def`, `policemanBurglarMatrix_apply`,
  `matrixGameSpace`, `euclSimplex`, `euclSimplex_def`, `mem_euclSimplex_iff`, `simplexProdSet`,
  `simplexProdSet_def`, `mem_simplexProdSet_iff`, `nonempty_simplexProdSet`,
  `isCompact_simplexProdSet`, `isClosed_simplexProdSet`, `convex_simplexProdSet`,
  `matrixGamePayoff`, `matrixGamePayoff_def`, `matrixGamePayoff_apply`, `matrixGameOp`,
  `matrixGameOp_def`, `matrixGameOp_apply`, `inner_matrixGameOp_sub_eq_zero`,
  `isMonotoneOperator_matrixGameOp`, `not_isStronglyMonotoneOperator_matrixGameOp`,
  `exists_pos_lipschitzWith_matrixGameOp`, `mem_vipSet_matrixGameOp_iff_isSaddlePointOn`,
  `nonempty_vipSet_matrixGameOp`, `tendsto_algoX_policemanBurglar`.

## Formalization Notes

In Example 4.2 (, lines 660–664 of `arXiv:2505.03614v1`), the formula
$\Phi(x) = (7 - \|x\|) x$ (`ballPhi`) is pseudomonotone and $7$-Lipschitz (hence $11$-Lipschitz) on
the feasible ball $C = \overline B(0, 5)$ (`isPseudoMonotoneOperatorOn_ballFiveSet_ballPhi`,
`lipschitzOnWith_seven_ballPhi`, `lipschitzOnWith_eleven_ballPhi`), whereas on ambient
$\ell^2(\mathbb{N}, \mathbb{R})$ it does not satisfy global pseudomonotonicity
(`not_isPseudoMonotoneOperator_ballPhi`) or global Lipschitz continuity
(`not_exists_lipschitzWith_ballPhi`), and on `ballFiveSet` it is not sequentially weakly continuous
(`not_isSeqWeakContinuousOn_ballFiveSet_ballPhi`). Its radial clamping
$\widetilde{\Phi}(x) = (7 - \min\{\|x\|, 5\}) x$ (`clampedBallPhi`) agrees identically with
`ballPhi` on `ballFiveSet`, satisfies global pseudomonotonicity, global $7$-Lipschitz continuity,
and weak zero-closedness (`isWeaklyZeroClosedOn_ballFiveSet_clampedBallPhi`), and yields
unconditional strong convergence $x_j \to 0$ (`tendsto_algoX_clampedBallPhi`).
-/

@[expose] public section

namespace Papers.arxiv_2505_03614

open Filter Finset Set Topology
open scoped Matrix

/-! ### 1. Sun's nonlinear variational inequality on the nonnegative orthant -/

section SunExample

/-- The nonnegative orthant $\mathbb{R}_+^d = \{x \in \mathbb{R}^d \mid \forall i,\, 0 \le x_i\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def sunNonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, 0 ≤ x i}

/-- Explicit set-builder formula for `Papers.arxiv_2505_03614.sunNonnegOrthant`. -/
lemma sunNonnegOrthant_def (d : ℕ) :
    sunNonnegOrthant d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 ≤ x i} :=
  rfl

/-- Pointwise coordinate characterization of membership in
`Papers.arxiv_2505_03614.sunNonnegOrthant`. -/
@[simp, grind =]
lemma mem_sunNonnegOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sunNonnegOrthant d ↔ ∀ i : Fin d, 0 ≤ x i :=
  Iff.rfl

/-- The nonnegative orthant `sunNonnegOrthant d` is nonempty (containing $0$). -/
theorem nonempty_sunNonnegOrthant (d : ℕ) : (sunNonnegOrthant d).Nonempty :=
  ⟨0, fun _ ↦ by simp⟩

/-- The nonnegative orthant `sunNonnegOrthant d` is norm-closed. -/
theorem isClosed_sunNonnegOrthant (d : ℕ) : IsClosed (sunNonnegOrthant d) := by
  have heq : sunNonnegOrthant d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} := by
    ext x
    simp [mem_sunNonnegOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- The nonnegative orthant `sunNonnegOrthant d` is convex. -/
theorem convex_sunNonnegOrthant (d : ℕ) : Convex ℝ (sunNonnegOrthant d) := by
  intro x hx y hy a b ha hb _
  rw [mem_sunNonnegOrthant_iff] at hx hy ⊢
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Coordinatewise metric projection onto `sunNonnegOrthant d`:
$(P_{\mathbb{R}_+^d}(u))_i = \max(u_i, 0)$ for every $i \in \mathrm{Fin}\,d$. -/
theorem nearestPointProj_sunNonnegOrthant {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∀ i : Fin d, Metric.nearestPointProj (sunNonnegOrthant d) u i = max (u i) 0 := by
  let p : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ max (u i) 0
  have hp_eq : p = Metric.nearestPointProj (sunNonnegOrthant d) u := by
    rw [eq_nearestPointProj_iff_inner_le_zero (nonempty_sunNonnegOrthant d)
      (isClosed_sunNonnegOrthant d) (convex_sunNonnegOrthant d)]
    refine ⟨fun i ↦ le_max_right (u i) 0, fun y hy ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [PiLp.sub_apply, p]
    rcases le_or_gt 0 (u i) with hui | hui
    · rw [max_eq_left hui, sub_self, mul_zero]
    · rw [max_eq_right hui.le, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hy i) hui.le
  intro i
  rw [← hp_eq]

/-- Nonlinear tridiagonal polynomial component $B_1 \colon \mathbb{R}^d \to \mathbb{R}^d$ with
coordinates $b_i(x) = x_i^2 + x_i + x_{i-1} x_i + x_i x_{i+1}$ and Dirichlet boundary values
$x_0 = x_{d+1} = 0$. -/
def sunB1 (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    (x i) ^ 2 + x i +
      (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ * x i else 0) +
      (if h : i.1 + 1 < d then x i * x ⟨i.1 + 1, h⟩ else 0)

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.sunB1`. -/
lemma sunB1_def (d : ℕ) :
    sunB1 d = fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun i : Fin d ↦
        (x i) ^ 2 + x i +
          (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ * x i else 0) +
          (if h : i.1 + 1 < d then x i * x ⟨i.1 + 1, h⟩ else 0) :=
  rfl

/-- Coordinatewise evaluation formula for `Papers.arxiv_2505_03614.sunB1`. -/
@[simp, grind =]
lemma sunB1_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sunB1 d x i =
      (x i) ^ 2 + x i +
        (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ * x i else 0) +
        (if h : i.1 + 1 < d then x i * x ⟨i.1 + 1, h⟩ else 0) :=
  rfl

/-- Nonsymmetric tridiagonal $d \times d$ matrix $D$ with diagonal entries $4$, subdiagonal entries
$1$ ($i - j = 1$), superdiagonal entries $-2$ ($i - j = -1$), and $0$ elsewhere. -/
def sunMatrixD (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℤ) = (j : ℤ) then 4
    else if (i : ℤ) - (j : ℤ) = 1 then 1
    else if (i : ℤ) - (j : ℤ) = -1 then -2
    else 0

/-- Explicit matrix formula for `Papers.arxiv_2505_03614.sunMatrixD`. -/
lemma sunMatrixD_def (d : ℕ) :
    sunMatrixD d = Matrix.of fun i j : Fin d ↦
      if (i : ℤ) = (j : ℤ) then 4
      else if (i : ℤ) - (j : ℤ) = 1 then 1
      else if (i : ℤ) - (j : ℤ) = -1 then -2
      else 0 :=
  rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2505_03614.sunMatrixD`. -/
@[simp, grind =]
lemma sunMatrixD_apply (d : ℕ) (i j : Fin d) :
    sunMatrixD d i j =
      if (i : ℤ) = (j : ℤ) then 4
      else if (i : ℤ) - (j : ℤ) = 1 then 1
      else if (i : ℤ) - (j : ℤ) = -1 then -2
      else 0 :=
  rfl

/-- Affine tridiagonal component $B_2(x) = D x + (-1, \dots, -1)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def sunB2 (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (sunMatrixD d *ᵥ x.ofLp + fun _ ↦ -1)

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.sunB2`. -/
lemma sunB2_def (d : ℕ) :
    sunB2 d = fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (sunMatrixD d *ᵥ x.ofLp + fun _ ↦ -1) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.sunB2`. -/
@[simp, grind =]
lemma sunB2_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sunB2 d x = WithLp.toLp 2 (sunMatrixD d *ᵥ x.ofLp + fun _ ↦ -1) :=
  rfl

/-- Sun's composite nonlinear variational operator $\Phi(x) = B_1(x) + B_2(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def sunPhi (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sunB1 d x + sunB2 d x

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.sunPhi`. -/
lemma sunPhi_def (d : ℕ) :
    sunPhi d = fun x : EuclideanSpace ℝ (Fin d) ↦ sunB1 d x + sunB2 d x :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.sunPhi`. -/
@[simp, grind =]
lemma sunPhi_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sunPhi d x = sunB1 d x + sunB2 d x :=
  rfl

private lemma sunMatrixD_quadForm_eq {d : ℕ} (w : Fin d → ℝ) :
    (∑ i : Fin d, w i * (sunMatrixD d *ᵥ w) i) =
      4 * (∑ i : Fin d, (w i) ^ 2) -
        ∑ i : Fin d, if h : i.1 + 1 < d then w i * w ⟨i.1 + 1, h⟩ else 0 := by
  have hentry : ∀ i j : Fin d,
      w i * (sunMatrixD d i j * w j) =
        (if i = j then 4 * (w i) ^ 2 else 0) +
          (if (i : ℤ) - (j : ℤ) = 1 then w j * w i else 0) +
          (if (i : ℤ) - (j : ℤ) = -1 then -2 * (w i * w j) else 0) := fun i j ↦ by
    rw [sunMatrixD_apply]
    have hij_eq : ((i : ℤ) = (j : ℤ)) ↔ i = j :=
      ⟨fun h ↦ Fin.ext (Int.ofNat.inj h), fun h ↦ h ▸ rfl⟩
    rw [if_congr hij_eq rfl rfl]
    by_cases h0 : i = j
    · subst h0; simp; ring
    · have h0' : (i : ℤ) ≠ (j : ℤ) := fun h ↦ h0 (hij_eq.mp h)
      by_cases h1 : (i : ℤ) - (j : ℤ) = 1
      · simp [h0, h1]; ring
      · by_cases hm1 : (i : ℤ) - (j : ℤ) = -1
        · simp [h0, hm1]; ring
        · simp [h0, h1, hm1]
  have hsum_expand : (∑ i : Fin d, w i * (sunMatrixD d *ᵥ w) i) =
      (∑ i : Fin d, ∑ j : Fin d, if i = j then 4 * (w i) ^ 2 else 0) +
        (∑ i : Fin d, ∑ j : Fin d, if (i : ℤ) - (j : ℤ) = 1 then w j * w i else 0) +
        (∑ i : Fin d, ∑ j : Fin d, if (i : ℤ) - (j : ℤ) = -1 then -2 * (w i * w j) else 0) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hentry, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d, if i = j then 4 * (w i) ^ 2 else 0) =
      4 * ∑ i : Fin d, (w i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hsub : (∑ i : Fin d, ∑ j : Fin d, if (i : ℤ) - (j : ℤ) = 1 then w j * w i else 0) =
      ∑ j : Fin d, if h : j.1 + 1 < d then w j * w ⟨j.1 + 1, h⟩ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
      · simp
      · intro i _ hne
        split_ifs with hdiff
        · exfalso
          apply hne
          ext
          dsimp only
          omega
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hdiff
      · have hi := i.2
        omega
      · rfl
  have hsup : (∑ i : Fin d, ∑ j : Fin d, if (i : ℤ) - (j : ℤ) = -1 then -2 * (w i * w j) else 0) =
      -2 * ∑ i : Fin d, if h : i.1 + 1 < d then w i * w ⟨i.1 + 1, h⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hne
        split_ifs with hdiff
        · exfalso
          apply hne
          ext
          dsimp only
          omega
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hdiff
      · have hj := j.2
        omega
      · rfl
  rw [hsum_expand, hdiag, hsub, hsup]
  ring

/-- The affine tridiagonal operator `sunB2 d` is globally $3$-strongly monotone on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStronglyMonotoneOperator_three_sunB2 {d : ℕ} :
    IsStronglyMonotoneOperator 3 (sunB2 d) := by
  rw [isStronglyMonotoneOperator_iff]
  intro x y
  set z : EuclideanSpace ℝ (Fin d) := x - y
  let w : Fin d → ℝ := z.ofLp
  have hdiff : sunB2 d x - sunB2 d y = WithLp.toLp 2 (sunMatrixD d *ᵥ w) := by
    ext i
    have hmul : (sunMatrixD d *ᵥ x.ofLp) i - (sunMatrixD d *ᵥ y.ofLp) i =
        (sunMatrixD d *ᵥ w) i := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      rfl
    simp only [PiLp.sub_apply, sunB2_apply, Pi.add_apply]
    linarith
  have hinner : inner ℝ (sunB2 d x - sunB2 d y) (x - y) =
      ∑ i : Fin d, w i * (sunMatrixD d *ᵥ w) i := by
    change inner ℝ (sunB2 d x - sunB2 d y) z = _
    rw [hdiff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hnorm_sq : ‖x - y‖ ^ 2 = ∑ i : Fin d, (w i) ^ 2 := by
    change ‖z‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hoff_le : (∑ i : Fin d, if h : i.1 + 1 < d then w i * w ⟨i.1 + 1, h⟩ else 0) ≤
      ∑ i : Fin d, (w i) ^ 2 := by
    have hstep1 : (∑ i : Fin d, if h : i.1 + 1 < d then w i * w ⟨i.1 + 1, h⟩ else 0) ≤
        (1 / 2 : ℝ) * (∑ i : Fin d, if i.1 + 1 < d then (w i) ^ 2 else 0) +
          (1 / 2 : ℝ) * (∑ i : Fin d, if h : i.1 + 1 < d then (w ⟨i.1 + 1, h⟩) ^ 2 else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · nlinarith [sq_nonneg (w i - w ⟨i.1 + 1, hi⟩)]
      · norm_num
    have hleft : (∑ i : Fin d, if i.1 + 1 < d then (w i) ^ 2 else 0) ≤
        ∑ i : Fin d, (w i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg (w i)]
    have hright : (∑ i : Fin d, if h : i.1 + 1 < d then (w ⟨i.1 + 1, h⟩) ^ 2 else 0) ≤
        ∑ j : Fin d, (w j) ^ 2 := by
      have hdouble : (∑ i : Fin d, if h : i.1 + 1 < d then (w ⟨i.1 + 1, h⟩) ^ 2 else 0) =
          ∑ j : Fin d, ∑ i : Fin d, if j.1 = i.1 + 1 then (w j) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · symm
          rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
          · simp
          · intro j _ hne
            split_ifs with heq
            · exfalso
              exact hne (Fin.ext heq)
            · rfl
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with heq
          · have hj := j.2
            omega
          · rfl
      rw [hdouble]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj0 : 0 < j.1
      · rw [Finset.sum_eq_single ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩]
        · simp [Nat.sub_add_cancel hj0]
        · intro i _ hne
          split_ifs with heq
          · exfalso
            apply hne
            ext
            dsimp only
            omega
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · have hzero : (∑ i : Fin d, if j.1 = i.1 + 1 then (w j) ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with heq
          · omega
          · rfl
        rw [hzero]
        exact sq_nonneg (w j)
    linarith
  rw [hinner, sunMatrixD_quadForm_eq, hnorm_sq]
  linarith

/-- Sun's composite operator `sunPhi d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_sunPhi {d : ℕ} : Continuous (sunPhi d) := by
  have hB1 : Continuous (sunB1 d) := by
    rw [sunB1_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hprev : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ * x i else 0 := by
      split_ifs
      · exact (PiLp.continuous_apply 2 _ _).mul (PiLp.continuous_apply 2 _ i)
      · exact continuous_const
    have hnext : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        if h : i.1 + 1 < d then x i * x ⟨i.1 + 1, h⟩ else 0 := by
      split_ifs with h
      · exact (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ _)
      · exact continuous_const
    exact ((((PiLp.continuous_apply 2 _ i).pow 2).add (PiLp.continuous_apply 2 _ i)).add
      hprev).add hnext
  have hB2 : Continuous (sunB2 d) := by
    rw [sunB2_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 _ j)).add continuous_const
  rw [sunPhi_def]
  exact hB1.add hB2

/-- Coercivity lower bound on `sunNonnegOrthant d`: for every $x \in \mathbb{R}_+^d$,
$4 \|x\|^2 - \sqrt{d}\,\|x\| \le \langle \Phi(x), x \rangle$. -/
theorem inner_sunPhi_self_ge {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ sunNonnegOrthant d) :
    4 * ‖x‖ ^ 2 - Real.sqrt d * ‖x‖ ≤ inner ℝ (sunPhi d x) x := by
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hB1_ge : ‖x‖ ^ 2 ≤ inner ℝ (sunB1 d x) x := by
    rw [hnorm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : 0 ≤ x i := hx i
    have hp : 0 ≤
        (if 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ * x i else 0) := by
      split_ifs
      · exact mul_nonneg (hx _) hxi
      · exact le_rfl
    have hn : 0 ≤ (if h : i.1 + 1 < d then x i * x ⟨i.1 + 1, h⟩ else 0) := by
      split_ifs with h
      · exact mul_nonneg hxi (hx _)
      · exact le_rfl
    have hcoord : x i ≤ sunB1 d x i := by
      rw [sunB1_apply]
      linarith [sq_nonneg (x i)]
    calc (x i) ^ 2 = x i * x i := sq (x i)
      _ ≤ x i * sunB1 d x i := mul_le_mul_of_nonneg_left hcoord hxi
  have hB2_strong : 3 * ‖x‖ ^ 2 ≤ inner ℝ (sunB2 d x - sunB2 d 0) x := by
    simpa using isStronglyMonotoneOperator_iff.mp isStronglyMonotoneOperator_three_sunB2 x 0
  have hB2_zero_norm : ‖sunB2 d 0‖ = Real.sqrt d := by
    have hsq : ‖sunB2 d 0‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sunB2_apply]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hB2_zero_inner : -(Real.sqrt d * ‖x‖) ≤ inner ℝ (sunB2 d 0) x := by
    have habs : |inner ℝ (sunB2 d 0) x| ≤ Real.sqrt d * ‖x‖ := by
      rw [← hB2_zero_norm]
      exact abs_real_inner_le_norm (sunB2 d 0) x
    exact neg_le_of_abs_le habs
  rw [sunPhi_apply, inner_add_left]
  rw [inner_sub_left] at hB2_strong
  linarith

/-- Sun's variational inequality on `sunNonnegOrthant d` admits at least one solution for every
dimension $d \in \mathbb{N}$. -/
theorem nonempty_vipSet_sunPhi (d : ℕ) :
    (vipSet (sunNonnegOrthant d) (sunPhi d)).Nonempty := by
  let R : ℝ := Real.sqrt d + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let K : Set (EuclideanSpace ℝ (Fin d)) := sunNonnegOrthant d ∩ Metric.closedBall 0 R
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ K :=
    ⟨fun _ ↦ le_rfl, Metric.mem_closedBall_self hR_pos.le⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).inter_left (isClosed_sunNonnegOrthant d)
  have hK_conv : Convex ℝ K := (convex_sunNonnegOrthant d).inter (convex_closedBall 0 R)
  obtain ⟨xStar, hxStar_K, hxStar_vi⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex ⟨0, h0_mem⟩ hK_comp hK_conv
      continuous_sunPhi.continuousOn
  have htest0 : inner ℝ (sunPhi d xStar) xStar ≤ 0 := by
    have h0 := hxStar_vi 0 h0_mem
    rw [zero_sub, inner_neg_right] at h0
    linarith
  have hcoerc := inner_sunPhi_self_ge hxStar_K.1
  have hnorm_lt : ‖xStar‖ < R := by
    have hle : 4 * ‖xStar‖ ≤ Real.sqrt d := by
      rcases (norm_nonneg xStar).eq_or_lt with h0 | hpos
      · rw [← h0]; linarith [Real.sqrt_nonneg d]
      · have hmul : ‖xStar‖ * (4 * ‖xStar‖ - Real.sqrt d) ≤ 0 := by nlinarith
        linarith [nonpos_of_mul_nonpos_right hmul hpos]
    dsimp only [R]
    linarith [Real.sqrt_nonneg d, norm_nonneg xStar]
  refine ⟨xStar, mem_vipSet_iff.mpr ⟨hxStar_K.1, fun y hy ↦ ?_⟩⟩
  set δ : ℝ := R - ‖xStar‖
  have hδ_pos : 0 < δ := sub_pos.mpr hnorm_lt
  let t : ℝ := min (1 / 2) (δ / (2 * (‖y - xStar‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  let z : EuclideanSpace ℝ (Fin d) := (1 - t) • xStar + t • y
  have hz_sub : z - xStar = t • (y - xStar) := by
    dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hz_orth : z ∈ sunNonnegOrthant d :=
    (convex_sunNonnegOrthant d) hxStar_K.1 hy (by linarith) ht_pos.le (sub_add_cancel 1 t)
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right, eq_add_of_sub_eq' hz_sub]
    have ht_bound : t * ‖y - xStar‖ ≤ δ / 2 := by
      calc t * ‖y - xStar‖
          ≤ (δ / (2 * (‖y - xStar‖ + 1))) * (‖y - xStar‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ = δ / 2 := by
            have hden : ‖y - xStar‖ + 1 ≠ 0 := by positivity
            field_simp [hden]
    calc ‖xStar + t • (y - xStar)‖
        ≤ ‖xStar‖ + ‖t • (y - xStar)‖ := norm_add_le _ _
      _ = ‖xStar‖ + t * ‖y - xStar‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ ‖xStar‖ + δ / 2 := add_le_add_right ht_bound _
      _ ≤ R := by dsimp only [δ]; linarith
  have hvi_z := hxStar_vi z ⟨hz_orth, hz_ball⟩
  rw [hz_sub, real_inner_smul_right] at hvi_z
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi_z

/-- For every positive dimension $d > 0$, `vipSet (sunNonnegOrthant d) (sunPhi d)` contains a
nonzero solution. -/
theorem exists_ne_zero_mem_vipSet_sunPhi {d : ℕ} (hd : 0 < d) :
    ∃ xStar ∈ vipSet (sunNonnegOrthant d) (sunPhi d), xStar ≠ 0 := by
  obtain ⟨xStar, hxStar⟩ := nonempty_vipSet_sunPhi d
  refine ⟨xStar, hxStar, ?_⟩
  rintro rfl
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
  have he₀_mem : e₀ ∈ sunNonnegOrthant d := fun i ↦ by
    change 0 ≤ if i = i₀ then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have hvi := (mem_vipSet_iff.mp hxStar).2 e₀ he₀_mem
  rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.sum_eq_single i₀] at hvi
  · have hphi0 : sunPhi d 0 i₀ = -1 := by simp [sunPhi_apply, sunB1_apply, sunB2_apply, i₀]
    have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
    change 0 ≤ e₀ i₀ * sunPhi d 0 i₀ at hvi
    rw [he₀_i₀, hphi0] at hvi
    linarith
  · intro i _ hne
    change (if i = i₀ then (1 : ℝ) else 0) * sunPhi d 0 i = 0
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

/-- Halpern anchor schedule $\alpha_k = 1 / (2(k + 1) + 1)^{0.01}$ corresponding to $1$-indexed
$n = k + 1$. -/
noncomputable def algo3Alpha (k : ℕ) : ℝ :=
  1 / (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ)

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.algo3Alpha`. -/
lemma algo3Alpha_def :
    algo3Alpha = fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.algo3Alpha`. -/
@[simp, grind =]
lemma algo3Alpha_apply (k : ℕ) :
    algo3Alpha k = 1 / (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ) :=
  rfl

/-- Every term of `algo3Alpha` lies strictly between $0$ and $1$. -/
theorem algo3Alpha_mem_Ioo (k : ℕ) : algo3Alpha k ∈ Set.Ioo 0 1 := by
  rw [algo3Alpha_apply]
  have hb : 1 < 2 * ((k : ℝ) + 1) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrpow : 1 < (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ) :=
    Real.one_lt_rpow hb (by norm_num)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hrpow⟩

/-- The partial sums of `algo3Alpha` diverge to $+\infty$. -/
theorem tendsto_sum_algo3Alpha_atTop :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, algo3Alpha k) atTop atTop := by
  have hnsum : ¬ Summable algo3Alpha := by
    intro hsum
    have hle : ∀ k : ℕ, (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ ≤ algo3Alpha k := fun k ↦ by
      rw [algo3Alpha_apply]
      have hb1 : 1 ≤ 2 * ((k : ℝ) + 1) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb_pos : 0 < 2 * ((k : ℝ) + 1) + 1 := by positivity
      have hrpow_le : (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ) ≤ 3 * ((k : ℝ) + 1) := by
        calc (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ)
            ≤ (2 * ((k : ℝ) + 1) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
          _ = 2 * ((k : ℝ) + 1) + 1 := Real.rpow_one _
          _ ≤ 3 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrew : (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ = 1 / (3 * ((k : ℝ) + 1)) := by
        push_cast; field_simp
      rw [hrew]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hb_pos _) hrpow_le
    have hlow_sum : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
    have hharm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa using hlow_sum.mul_left (3 : ℝ)
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    fun k ↦ (algo3Alpha_mem_Ioo k).1.le).mp hnsum

/-- The Halpern parameter schedule `algo3Alpha` converges to $0$. -/
theorem tendsto_algo3Alpha_zero : Tendsto algo3Alpha atTop (𝓝 0) := by
  have hrpow : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1) + 1) ^ (0.01 : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    let M : ℝ := (max B 1) ^ (100 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop N] with k hk
    have hM_le : M ≤ 2 * ((k : ℝ) + 1) + 1 := by
      have hkR : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmax_nonneg : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
    have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hmax_nonneg _
    have hpow := Real.rpow_le_rpow hM_nonneg hM_le (by norm_num : (0 : ℝ) ≤ 0.01)
    dsimp only [M] at hpow
    rw [← Real.rpow_mul hmax_nonneg, show (100 : ℝ) * 0.01 = 1 by norm_num,
      Real.rpow_one] at hpow
    exact (le_max_left B 1).trans hpow
  exact (tendsto_const_nhds.div_atTop hrpow).congr fun k ↦ (algo3Alpha_apply k).symm

/-- Conjugate-gradient perturbation schedule $\Gamma_k = 1 / ((k + 1) + 1)^{1.2}$ corresponding to
$1$-indexed $n = k + 1$. -/
noncomputable def algo3Gamma (k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) + 1) ^ (1.2 : ℝ)

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.algo3Gamma`. -/
lemma algo3Gamma_def :
    algo3Gamma = fun k : ℕ ↦ 1 / (((k : ℝ) + 1) + 1) ^ (1.2 : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.algo3Gamma`. -/
@[simp, grind =]
lemma algo3Gamma_apply (k : ℕ) :
    algo3Gamma k = 1 / (((k : ℝ) + 1) + 1) ^ (1.2 : ℝ) :=
  rfl

/-- Every term of `algo3Gamma` is nonnegative. -/
theorem algo3Gamma_nonneg (k : ℕ) : 0 ≤ algo3Gamma k := by
  rw [algo3Gamma_apply]
  positivity

/-- The conjugate-gradient perturbation schedule `algo3Gamma` is summable over $\mathbb{N}$. -/
theorem summable_algo3Gamma : Summable algo3Gamma := by
  have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (1.2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 2).mpr hp).congr fun k ↦ by
    rw [algo3Gamma_apply, show ((k : ℝ) + 1) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring]

end SunExample

/-! ### 2. Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ ball example -/

section BallFiveExample

/-- The closed ball $\overline B(0, 5) = \{x \in \ell^2(\mathbb{N}, \mathbb{R}) \mid \|x\| \le 5\}$
in `ell2Real`. -/
noncomputable def ballFiveSet : Set ell2Real :=
  Metric.closedBall 0 5

/-- Explicit closed-ball definition of `Papers.arxiv_2505_03614.ballFiveSet`. -/
lemma ballFiveSet_def : ballFiveSet = Metric.closedBall (0 : ell2Real) 5 :=
  rfl

/-- Norm characterization of membership in `Papers.arxiv_2505_03614.ballFiveSet`. -/
@[simp, grind =]
lemma mem_ballFiveSet_iff {x : ell2Real} : x ∈ ballFiveSet ↔ ‖x‖ ≤ 5 := by
  simp [ballFiveSet_def]

/-- `ballFiveSet` is nonempty (containing $0$). -/
theorem nonempty_ballFiveSet : ballFiveSet.Nonempty :=
  ⟨0, by simp⟩

/-- `ballFiveSet` is norm-closed in `ell2Real`. -/
theorem isClosed_ballFiveSet : IsClosed ballFiveSet := by
  rw [ballFiveSet_def]
  exact Metric.isClosed_closedBall

/-- `ballFiveSet` is convex in `ell2Real`. -/
theorem convex_ballFiveSet : Convex ℝ ballFiveSet := by
  rw [ballFiveSet_def]
  exact convex_closedBall 0 5

/-- Closed-form metric projection onto `ballFiveSet`:
$P_{\overline B(0, 5)}(u) = u$ if $\|u\| \le 5$, and $(5 / \|u\|) u$ otherwise. -/
theorem nearestPointProj_ballFiveSet (u : ell2Real) :
    Metric.nearestPointProj ballFiveSet u = if ‖u‖ ≤ 5 then u else (5 / ‖u‖) • u := by
  split_ifs with hu
  · exact nearestPointProj_eq_self_of_mem (mem_ballFiveSet_iff.mpr hu)
  · push Not at hu
    have hu_pos : 0 < ‖u‖ := by linarith
    let p : ell2Real := (5 / ‖u‖) • u
    symm
    rw [eq_nearestPointProj_iff_inner_le_zero nonempty_ballFiveSet isClosed_ballFiveSet
      convex_ballFiveSet]
    have hp_mem : p ∈ ballFiveSet := by
      rw [mem_ballFiveSet_iff]
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ 5 hu_pos.ne']
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    rw [mem_ballFiveSet_iff] at hy
    have hsub : u - p = (1 - 5 / ‖u‖) • u := by
      dsimp only [p]
      rw [sub_smul, one_smul]
    have hc_pos : 0 < 1 - 5 / ‖u‖ := sub_pos.mpr ((div_lt_one hu_pos).mpr hu)
    have hin_u : inner ℝ u (y - p) ≤ 0 := by
      dsimp only [p]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 : (5 / ‖u‖) * ‖u‖ ^ 2 = 5 * ‖u‖ := by field_simp [hu_pos.ne']
      have hcs : inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
      have hmul : ‖u‖ * ‖y‖ ≤ 5 * ‖u‖ := by nlinarith
      linarith
    rw [hsub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le hin_u

/-- The radial scaling operator $\Phi(x) = (7 - \|x\|) x$ on `ell2Real`. -/
noncomputable def ballPhi (x : ell2Real) : ell2Real :=
  (7 - ‖x‖) • x

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.ballPhi`. -/
lemma ballPhi_def : ballPhi = fun x : ell2Real ↦ (7 - ‖x‖) • x :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.ballPhi`. -/
@[simp, grind =]
lemma ballPhi_apply (x : ell2Real) : ballPhi x = (7 - ‖x‖) • x :=
  rfl

/-- Radially clamped extension $\widetilde{\Phi}(x) = (7 - \min\{\|x\|, 5\}) x$ on `ell2Real`,
coinciding with `ballPhi` on `ballFiveSet` while preserving global pseudomonotonicity and global
Lipschitz continuity on `ell2Real`. -/
noncomputable def clampedBallPhi (x : ell2Real) : ell2Real :=
  (7 - min ‖x‖ 5) • x

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.clampedBallPhi`. -/
lemma clampedBallPhi_def : clampedBallPhi = fun x : ell2Real ↦ (7 - min ‖x‖ 5) • x :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.clampedBallPhi`. -/
@[simp, grind =]
lemma clampedBallPhi_apply (x : ell2Real) : clampedBallPhi x = (7 - min ‖x‖ 5) • x :=
  rfl

/-- `clampedBallPhi` and `ballPhi` agree pointwise on `ballFiveSet`. -/
theorem eqOn_ballFiveSet_clampedBallPhi : Set.EqOn clampedBallPhi ballPhi ballFiveSet := by
  intro x hx
  rw [mem_ballFiveSet_iff] at hx
  rw [clampedBallPhi_apply, ballPhi_apply, min_eq_left hx]

/-- The unique variational inequality solution of `ballPhi` on `ballFiveSet` is $0$. -/
theorem vipSet_ballFiveSet_ballPhi : vipSet ballFiveSet ballPhi = {0} := by
  ext z
  simp only [mem_vipSet_iff, mem_ballFiveSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz_norm, hz_vi⟩ ↦ ?_, ?_⟩
  · have h0 := hz_vi 0 (by norm_num)
    rw [ballPhi_apply, zero_sub, inner_neg_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z‖, norm_nonneg z])
  · rintro rfl
    exact ⟨by simp, fun _ _ ↦ by simp⟩

/-- The unique variational inequality solution of `clampedBallPhi` on `ballFiveSet` is $0$. -/
theorem vipSet_ballFiveSet_clampedBallPhi : vipSet ballFiveSet clampedBallPhi = {0} := by
  have heq : vipSet ballFiveSet clampedBallPhi = vipSet ballFiveSet ballPhi := by
    ext z
    simp only [mem_vipSet_iff]
    refine and_congr_right fun hz ↦ forall₂_congr fun x _ ↦ ?_
    rw [eqOn_ballFiveSet_clampedBallPhi hz]
  rw [heq, vipSet_ballFiveSet_ballPhi]

/-- The radially clamped operator `clampedBallPhi` is globally Karamardian pseudomonotone on
`ell2Real`. -/
theorem isPseudoMonotoneOperator_clampedBallPhi : IsPseudoMonotoneOperator clampedBallPhi := by
  rw [isPseudoMonotoneOperator_iff]
  intro x y hxy
  rw [clampedBallPhi_apply, real_inner_smul_left] at hxy
  rw [clampedBallPhi_apply, real_inner_smul_left]
  have hx_pos : 0 < 7 - min ‖x‖ 5 := by linarith [min_le_right ‖x‖ 5]
  have hy_pos : 0 < 7 - min ‖y‖ 5 := by linarith [min_le_right ‖y‖ 5]
  have hxy_in : 0 ≤ inner ℝ x (y - x) := (mul_nonneg_iff_of_pos_left hx_pos).mp hxy
  have hdiff : inner ℝ y (y - x) - inner ℝ x (y - x) = ‖y - x‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  exact mul_nonneg hy_pos.le (by nlinarith [sq_nonneg ‖y - x‖])

/-- `ballPhi` is Karamardian pseudomonotone on the feasible ball `ballFiveSet`. -/
theorem isPseudoMonotoneOperatorOn_ballFiveSet_ballPhi :
    GameTheory.IsPseudoMonotoneOperatorOn ballFiveSet ballPhi := by
  rw [GameTheory.isPseudoMonotoneOperatorOn_iff]
  intro x hx y hy hxy
  rw [← eqOn_ballFiveSet_clampedBallPhi hx] at hxy
  rw [← eqOn_ballFiveSet_clampedBallPhi hy]
  exact isPseudoMonotoneOperator_iff.mp isPseudoMonotoneOperator_clampedBallPhi x y hxy

/-- `ballPhi` is not monotone on `ballFiveSet` (separating subset pseudomonotonicity from subset
monotonicity). -/
theorem not_isMonotoneOperatorOn_ballFiveSet_ballPhi :
    ¬ GameTheory.IsMonotoneOperatorOn ballFiveSet ballPhi := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro hmono
  let e₀ : ell2Real := lp.single 2 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : ell2Real := (4 : ℝ) • e₀
  let y : ell2Real := (5 : ℝ) • e₀
  have hx_norm : ‖x‖ = 4 := by dsimp only [x]; rw [norm_smul, he₀]; norm_num
  have hy_norm : ‖y‖ = 5 := by dsimp only [y]; rw [norm_smul, he₀]; norm_num
  have h := hmono x (mem_ballFiveSet_iff.mpr (by linarith)) y
    (mem_ballFiveSet_iff.mpr (by linarith))
  have hBx : ballPhi x = (12 : ℝ) • e₀ := by
    dsimp only [x]; rw [ballPhi_apply, hx_norm, smul_smul]; norm_num
  have hBy : ballPhi y = (10 : ℝ) • e₀ := by
    dsimp only [y]; rw [ballPhi_apply, hy_norm, smul_smul]; norm_num
  have hsubB : (12 : ℝ) • e₀ - (10 : ℝ) • e₀ = (2 : ℝ) • e₀ := by rw [← sub_smul]; norm_num
  have hsubxy : x - y = (-1 : ℝ) • e₀ := by dsimp only [x, y]; rw [← sub_smul]; norm_num
  rw [hBx, hBy, hsubB, hsubxy, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he₀] at h
  norm_num at h

private lemma abs_clampedRadialScalar_sub_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(7 - min r 5) * r - (7 - min s 5) * s| ≤ 7 * |r - s| := by
  have hle_case : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |(7 - min b 5) * b - (7 - min a 5) * a| ≤ 7 * (b - a) := by
    intro a b ha hab
    rcases le_or_gt b 5 with hb5 | hb5
    · rw [min_eq_left hb5, min_eq_left (hab.trans hb5),
        show (7 - b) * b - (7 - a) * a = (7 - (a + b)) * (b - a) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hcoef : |7 - (a + b)| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hab)
    · rcases le_or_gt 5 a with ha5 | ha5
      · rw [min_eq_right hb5.le, min_eq_right ha5,
          show (7 - 5) * b - (7 - 5) * a = 2 * (b - a) by ring,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hb5.le, min_eq_left ha5.le]
        have hsplit : (7 - 5) * b - (7 - a) * a =
            2 * (b - 5) + (2 - a) * (5 - a) := by ring
        have h1 : |2 * (b - 5)| ≤ 7 * (b - 5) := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h2 : |(2 - a) * (5 - a)| ≤ 7 * (5 - a) := by
          rw [abs_mul, abs_of_pos (show 0 < 5 - a by linarith)]
          have h2a : |2 - a| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_right h2a (by linarith : 0 ≤ 5 - a)
        calc |(7 - 5) * b - (7 - a) * a|
            = |2 * (b - 5) + (2 - a) * (5 - a)| := by rw [hsplit]
          _ ≤ |2 * (b - 5)| + |(2 - a) * (5 - a)| := abs_add_le _ _
          _ ≤ 7 * (b - 5) + 7 * (5 - a) := add_le_add h1 h2
          _ = 7 * (b - a) := by ring
  rcases le_total r s with hrs | hsr
  · rw [abs_sub_comm, abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact hle_case hr hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact hle_case hs hsr

/-- Sharp global $7$-Lipschitz continuity of `clampedBallPhi` on `ell2Real`. -/
theorem lipschitzWith_seven_clampedBallPhi : LipschitzWith 7 clampedBallPhi := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, clampedBallPhi_apply, clampedBallPhi_apply]
  set r : ℝ := ‖x‖
  set s : ℝ := ‖y‖
  set t : ℝ := inner ℝ x y
  set ψr : ℝ := 7 - min r 5
  set ψs : ℝ := 7 - min s 5
  have hr : 0 ≤ r := norm_nonneg x
  have hs : 0 ≤ s := norm_nonneg y
  have hcs : t ≤ r * s := real_inner_le_norm x y
  have hψr_bounds : 2 ≤ ψr ∧ ψr ≤ 7 :=
    ⟨by dsimp only [ψr]; linarith [min_le_right r 5],
      by dsimp only [ψr]; linarith [le_min hr (by norm_num : (0 : ℝ) ≤ 5)]⟩
  have hψs_bounds : 2 ≤ ψs ∧ ψs ≤ 7 :=
    ⟨by dsimp only [ψs]; linarith [min_le_right s 5],
      by dsimp only [ψs]; linarith [le_min hs (by norm_num : (0 : ℝ) ≤ 5)]⟩
  have hrad_sq : (ψr * r - ψs * s) ^ 2 ≤ 49 * (r - s) ^ 2 := by
    have habs : |ψr * r - ψs * s| ≤ 7 * |r - s| := abs_clampedRadialScalar_sub_le hr hs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    linarith
  have hψ_prod : ψr * ψs ≤ 49 := by nlinarith [hψr_bounds.1, hψr_bounds.2, hψs_bounds.1,
    hψs_bounds.2]
  have hnorm_lhs : ‖ψr • x - ψs • y‖ ^ 2 =
      (ψr * r - ψs * s) ^ 2 + 2 * (ψr * ψs) * (r * s - t) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hψr_bounds.1]),
      Real.norm_of_nonneg (by linarith [hψs_bounds.1]), real_inner_smul_left,
      real_inner_smul_right]
    dsimp only [r, s, t]
    ring
  have hnorm_rhs : (7 * ‖x - y‖) ^ 2 = 49 * (r - s) ^ 2 + 98 * (r * s - t) := by
    rw [mul_pow, norm_sub_sq_real]
    dsimp only [r, s, t]
    ring
  have hsq_le : ‖ψr • x - ψs • y‖ ^ 2 ≤ (7 * ‖x - y‖) ^ 2 := by
    rw [hnorm_lhs, hnorm_rhs]
    nlinarith
  have hle : ‖ψr • x - ψs • y‖ ≤ 7 * ‖x - y‖ := by
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))] at habs
  simpa only [NNReal.coe_ofNat] using hle

/-- Global $11$-Lipschitz continuity of `clampedBallPhi` on `ell2Real`. -/
theorem lipschitzWith_eleven_clampedBallPhi : LipschitzWith 11 clampedBallPhi :=
  lipschitzWith_seven_clampedBallPhi.weaken (by norm_num)

/-- Sharp $7$-Lipschitz continuity of `ballPhi` on `ballFiveSet`. -/
theorem lipschitzOnWith_seven_ballPhi : LipschitzOnWith 7 ballPhi ballFiveSet := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [← eqOn_ballFiveSet_clampedBallPhi hx, ← eqOn_ballFiveSet_clampedBallPhi hy]
  exact lipschitzWith_seven_clampedBallPhi.dist_le_mul x y

/-- $11$-Lipschitz continuity of `ballPhi` on `ballFiveSet`. -/
theorem lipschitzOnWith_eleven_ballPhi : LipschitzOnWith 11 ballPhi ballFiveSet :=
  lipschitzOnWith_seven_ballPhi.weaken (by norm_num)

/-- `ballPhi` is not globally Karamardian pseudomonotone on `ell2Real` (failing outside
`ballFiveSet`, e.g. at $x = 0$ and $y = 8 e_0$). -/
theorem not_isPseudoMonotoneOperator_ballPhi : ¬ IsPseudoMonotoneOperator ballPhi := by
  rw [isPseudoMonotoneOperator_iff]
  intro hpseudo
  let e₀ : ell2Real := lp.single 2 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : ell2Real := (8 : ℝ) • e₀
  have hy_norm : ‖y‖ = 8 := by dsimp only [y]; rw [norm_smul, he₀]; norm_num
  have h0 : 0 ≤ inner ℝ (ballPhi 0) (y - 0) := by simp
  have hy := hpseudo 0 y h0
  rw [ballPhi_apply, hy_norm, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hy_norm] at hy
  norm_num at hy

/-- `ballPhi` is not globally $L$-Lipschitz on `ell2Real` for any $L \in \mathbb{R}_{\ge 0}$. -/
theorem not_exists_lipschitzWith_ballPhi : ¬ ∃ L : NNReal, LipschitzWith L ballPhi := by
  rintro ⟨L, hLip⟩
  let e₀ : ell2Real := lp.single 2 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := (L : ℝ) + 8
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let x : ell2Real := t • e₀
  have hx_norm : ‖x‖ = t := by
    dsimp only [x]
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hdist := hLip.dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, ballPhi_apply, ballPhi_apply, norm_zero, sub_zero,
    smul_zero, sub_zero, hx_norm] at hdist
  have hBx_norm : ‖(7 - t) • x‖ = (t - 7) * t := by
    rw [norm_smul, hx_norm, Real.norm_eq_abs,
      abs_of_neg (by dsimp only [t]; linarith [NNReal.coe_nonneg L]), neg_sub]
  rw [hBx_norm] at hdist
  dsimp only [t] at hdist
  nlinarith [NNReal.coe_nonneg L]

private lemma tendsto_single_toWeakSpace_ell2Real :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ ell2Real (lp.single 2 n (1 : ℝ))) atTop
      (𝓝 (toWeakSpace ℝ ell2Real 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let v : ell2Real := (InnerProductSpace.toDual ℝ ell2Real).symm f
  have hfn : ∀ n : ℕ, f (lp.single 2 n (1 : ℝ)) = v n := fun n ↦ by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ell2Real), lp.inner_single_right]
    simp [v]
  have hv_sum : Summable (fun i : ℕ ↦ (v i) ^ 2) :=
    (lp.summable_inner (𝕜 := ℝ) v v).congr fun _ ↦ by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hv_sq : Tendsto (fun n : ℕ ↦ ‖v n‖ ^ 2) atTop (𝓝 0) :=
    hv_sum.tendsto_atTop_zero.congr fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv_sq
  rw [Real.sqrt_zero] at hsqrt
  have hv_norm : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (𝓝 0) :=
    hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [map_zero]
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm).congr fun n ↦ (hfn n).symm

/-- `clampedBallPhi` is not sequentially weakly continuous on `ballFiveSet` in
$\ell^2(\mathbb{N}, \mathbb{R})$ ($u_k = e_0 + e_{k+1} \rightharpoonup e_0$ while
$\|u_k\| = \sqrt{2} \ne 1 = \|e_0\|$). -/
theorem not_isSeqWeakContinuousOn_ballFiveSet_clampedBallPhi :
    ¬ IsSeqWeakContinuousOn ballFiveSet clampedBallPhi := by
  rw [isSeqWeakContinuousOn_iff]
  intro hswc
  let e₀ : ell2Real := lp.single 2 0 (1 : ℝ)
  let u : ℕ → ell2Real := fun k ↦ e₀ + lp.single 2 (k + 1) (1 : ℝ)
  have hu_norm : ∀ k : ℕ, ‖u k‖ = Real.sqrt 2 := fun k ↦ by
    have hsq : ‖u k‖ ^ 2 = 2 := by
      have horth : inner ℝ e₀ (lp.single 2 (k + 1) (1 : ℝ)) = 0 := by
        rw [lp.inner_single_right]; simp [e₀]
      dsimp only [u]
      rw [norm_add_sq_real, show ‖e₀‖ = 1 by simp [e₀],
        show ‖(lp.single 2 (k + 1) (1 : ℝ) : ell2Real)‖ = 1 by simp, horth]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (u k)), hsq]
  have hsqrt2_le : Real.sqrt 2 ≤ 5 := by rw [Real.sqrt_le_iff]; norm_num
  have hu_mem : ∀ k : ℕ, u k ∈ ballFiveSet := fun k ↦ by
    rw [mem_ballFiveSet_iff, hu_norm k]; exact hsqrt2_le
  have he₀_mem : e₀ ∈ ballFiveSet := by simp [e₀]
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ ell2Real (u k)) atTop
      (𝓝 (toWeakSpace ℝ ell2Real e₀)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hf_shift := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (tendsto_single_toWeakSpace_ell2Real.comp (tendsto_add_atTop_nat 1))) f
    rw [map_zero] at hf_shift
    have hadd := (tendsto_const_nhds (x := f e₀)).add hf_shift
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ (map_add f e₀ _).symm
  have heval : Tendsto (fun k ↦ inner ℝ e₀ (clampedBallPhi (u k))) atTop
      (𝓝 (inner ℝ e₀ (clampedBallPhi e₀))) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (hswc u e₀ hu_mem he₀_mem hu_weak)) (innerSL ℝ e₀)
  have hBu : ∀ k : ℕ, inner ℝ e₀ (clampedBallPhi (u k)) = 7 - Real.sqrt 2 := fun k ↦ by
    rw [clampedBallPhi_apply, hu_norm k, min_eq_left hsqrt2_le, real_inner_smul_right]
    dsimp only [u]
    rw [inner_add_right, real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀],
      lp.inner_single_right]
    simp [e₀]
  have hBe₀ : inner ℝ e₀ (clampedBallPhi e₀) = 6 := by
    rw [clampedBallPhi_apply, show ‖e₀‖ = 1 by simp [e₀], min_eq_left (by norm_num),
      real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀]]
    norm_num
  have hconst : Tendsto (fun _ : ℕ ↦ 7 - Real.sqrt 2) atTop (𝓝 6) := by
    rw [← hBe₀]
    exact heval.congr fun k ↦ hBu k
  have hsq1 : Real.sqrt 2 = 1 := by linarith [tendsto_nhds_unique tendsto_const_nhds hconst]
  have h21 := congrArg (· ^ 2) hsq1
  rw [Real.sq_sqrt zero_le_two] at h21
  norm_num at h21

/-- `ballPhi` is not sequentially weakly continuous on `ballFiveSet` in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_isSeqWeakContinuousOn_ballFiveSet_ballPhi :
    ¬ IsSeqWeakContinuousOn ballFiveSet ballPhi := by
  intro hswc
  apply not_isSeqWeakContinuousOn_ballFiveSet_clampedBallPhi
  rw [isSeqWeakContinuousOn_iff] at hswc ⊢
  intro u τ hu hτ hu_weak
  rw [eqOn_ballFiveSet_clampedBallPhi hτ]
  exact (hswc u τ hu hτ hu_weak).congr fun n ↦
    congrArg (toWeakSpace ℝ ell2Real) (eqOn_ballFiveSet_clampedBallPhi (hu n)).symm

/-- Even though `clampedBallPhi` fails sequential weak continuity on `ballFiveSet`, it satisfies
weak zero-closedness `IsWeaklyZeroClosedOn ballFiveSet clampedBallPhi`. -/
theorem isWeaklyZeroClosedOn_ballFiveSet_clampedBallPhi :
    IsWeaklyZeroClosedOn ballFiveSet clampedBallPhi := by
  rw [isWeaklyZeroClosedOn_iff]
  intro u τ _ _ hu_weak hB_norm
  have hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_norm
    rw [clampedBallPhi_apply, norm_smul,
      Real.norm_of_nonneg (by linarith [min_le_right ‖u n‖ 5])]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [min_le_right ‖u n‖ 5])
  have heval : Tendsto (fun n ↦ inner ℝ τ (u n)) atTop (𝓝 (inner ℝ τ τ)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ τ)
  have hzero : Tendsto (fun n ↦ inner ℝ τ (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ norm_inner_le_norm _ _) (by simpa using hu_norm.const_mul ‖τ‖)
  have hτ : τ = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique heval hzero)
  simp [hτ]

/-- Strong convergence $x_j \to 0$ of `algoX` for `clampedBallPhi` on `ballFiveSet` for any
initial point $x_0$ and anchor $\rho$ in `ell2Real`. -/
theorem tendsto_algoX_clampedBallPhi {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ)
    (hlam₀ : 0 < lam₀) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0)) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ)
    (x₀ ρ : ell2Real) :
    Tendsto (algoX ballFiveSet clampedBallPhi μ ψ lam₀ α Γ x₀ ρ) atTop (𝓝 0) := by
  have hvip : vipSet ballFiveSet clampedBallPhi = {0} := vipSet_ballFiveSet_clampedBallPhi
  have hconv := tendsto_algoX_of_isWeaklyZeroClosedOn nonempty_ballFiveSet isClosed_ballFiveSet
    convex_ballFiveSet isPseudoMonotoneOperator_clampedBallPhi ⟨0, hvip ▸ rfl⟩
    (by positivity : (0 : NNReal) < 7) lipschitzWith_seven_clampedBallPhi
    isWeaklyZeroClosedOn_ballFiveSet_clampedBallPhi hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ
  have hproj_zero : Metric.nearestPointProj (vipSet ballFiveSet clampedBallPhi) ρ = 0 := by
    have hmem := nearestPointProj_mem_of_closed_convex ⟨0, hvip ▸ rfl⟩
      (isClosed_vipSet isClosed_ballFiveSet convex_ballFiveSet
        lipschitzWith_seven_clampedBallPhi.continuous.continuousOn
        (isPseudoMonotoneOperator_clampedBallPhi.isPseudoMonotoneOperatorOn _))
      (convex_vipSet convex_ballFiveSet
        lipschitzWith_seven_clampedBallPhi.continuous.continuousOn
        (isPseudoMonotoneOperator_clampedBallPhi.isPseudoMonotoneOperatorOn _)) ρ
    have hiff : ∀ u, u ∈ vipSet ballFiveSet clampedBallPhi ↔ u = 0 := fun u ↦ by
      rw [hvip, Set.mem_singleton_iff]
    exact (hiff _).mp hmem
  rwa [hproj_zero] at hconv

end BallFiveExample

/-! ### 3. Nemirovski's Policeman–Burglar matrix game -/

section PolicemanBurglarGame

/-- Payoff matrix $\Phi_{ij} = w^*_i (1 - \exp(-\alpha\,\mathrm{dist}(i, j)))$ of the
Policeman–Burglar game over $n$ houses. -/
noncomputable def policemanBurglarMatrix {n : ℕ} (wStar : Fin n → ℝ) (α : ℝ)
    (distFn : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ wStar i * (1 - Real.exp (-α * distFn i j))

/-- Explicit matrix formula for `Papers.arxiv_2505_03614.policemanBurglarMatrix`. -/
lemma policemanBurglarMatrix_def {n : ℕ} (wStar : Fin n → ℝ) (α : ℝ)
    (distFn : Fin n → Fin n → ℝ) :
    policemanBurglarMatrix wStar α distFn =
      Matrix.of fun i j ↦ wStar i * (1 - Real.exp (-α * distFn i j)) :=
  rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2505_03614.policemanBurglarMatrix`. -/
@[simp, grind =]
lemma policemanBurglarMatrix_apply {n : ℕ} (wStar : Fin n → ℝ) (α : ℝ)
    (distFn : Fin n → Fin n → ℝ) (i j : Fin n) :
    policemanBurglarMatrix wStar α distFn i j = wStar i * (1 - Real.exp (-α * distFn i j)) :=
  rfl

/-- Product Hilbert space $\mathbb{R}^n \times \mathbb{R}^n$ equipped with the $\ell^2$ product
inner-product norm, carrying primal-dual mixed strategy pairs $(u, v)$. -/
abbrev matrixGameSpace (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The probability simplex $\Delta_n$ inside `EuclideanSpace ℝ (Fin n)`. -/
def euclSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ProbabilityTheory.IsProbDist u.ofLp}

/-- Explicit set-builder formula for `Papers.arxiv_2505_03614.euclSimplex`. -/
lemma euclSimplex_def (n : ℕ) :
    euclSimplex n = {u : EuclideanSpace ℝ (Fin n) | ProbabilityTheory.IsProbDist u.ofLp} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2505_03614.euclSimplex`. -/
@[simp, grind =]
lemma mem_euclSimplex_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ euclSimplex n ↔ ProbabilityTheory.IsProbDist u.ofLp :=
  Iff.rfl

/-- Product of two probability simplices $\Delta_n \times \Delta_n$ inside `matrixGameSpace n`. -/
def simplexProdSet (n : ℕ) : Set (matrixGameSpace n) :=
  {z | ProbabilityTheory.IsProbDist z.ofLp.1.ofLp ∧ ProbabilityTheory.IsProbDist z.ofLp.2.ofLp}

/-- Explicit set-builder formula for `Papers.arxiv_2505_03614.simplexProdSet`. -/
lemma simplexProdSet_def (n : ℕ) :
    simplexProdSet n = {z : matrixGameSpace n |
      ProbabilityTheory.IsProbDist z.ofLp.1.ofLp ∧ ProbabilityTheory.IsProbDist z.ofLp.2.ofLp} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2505_03614.simplexProdSet`. -/
@[simp, grind =]
lemma mem_simplexProdSet_iff {n : ℕ} {z : matrixGameSpace n} :
    z ∈ simplexProdSet n ↔
      ProbabilityTheory.IsProbDist z.ofLp.1.ofLp ∧ ProbabilityTheory.IsProbDist z.ofLp.2.ofLp :=
  Iff.rfl

/-- For $n \ge 1$ (`[NeZero n]`), the product simplex `simplexProdSet n` is nonempty. -/
theorem nonempty_simplexProdSet (n : ℕ) [NeZero n] : (simplexProdSet n).Nonempty := by
  have hne_fin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  obtain ⟨p, hp⟩ := GameTheory.nonempty_isProbDist (A := Fin n)
  exact ⟨WithLp.toLp 2 (WithLp.toLp 2 p, WithLp.toLp 2 p), hp, hp⟩

/-- The product simplex `simplexProdSet n` is compact in `matrixGameSpace n`. -/
theorem isCompact_simplexProdSet (n : ℕ) : IsCompact (simplexProdSet n) := by
  let S : Set (Fin n → ℝ) := {p | ProbabilityTheory.IsProbDist p}
  let φ : (Fin n → ℝ) × (Fin n → ℝ) → matrixGameSpace n :=
    fun pq ↦ WithLp.toLp 2 (WithLp.toLp 2 pq.1, WithLp.toLp 2 pq.2)
  have hφ_cont : Continuous φ := by
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp ?_
    exact ((PiLp.continuous_toLp 2 _).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 _).comp continuous_snd)
  have himg : φ '' (S ×ˢ S) = simplexProdSet n := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, mem_simplexProdSet_iff, S, φ, Set.mem_ofPred_eq,
      Prod.exists]
    exact ⟨by rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩; exact ⟨hp, hq⟩,
      fun ⟨h1, h2⟩ ↦ ⟨z.ofLp.1.ofLp, z.ofLp.2.ofLp, ⟨h1, h2⟩, rfl⟩⟩
  rw [← himg]
  exact (GameTheory.isCompact_isProbDist.prod GameTheory.isCompact_isProbDist).image hφ_cont

/-- The product simplex `simplexProdSet n` is norm-closed in `matrixGameSpace n`. -/
theorem isClosed_simplexProdSet (n : ℕ) : IsClosed (simplexProdSet n) :=
  (isCompact_simplexProdSet n).isClosed

/-- The product simplex `simplexProdSet n` is convex in `matrixGameSpace n`. -/
theorem convex_simplexProdSet (n : ℕ) : Convex ℝ (simplexProdSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplexProdSet_iff] at hx hy ⊢
  exact ⟨GameTheory.convex_isProbDist hx.1 hy.1 ha hb hab,
    GameTheory.convex_isProbDist hx.2 hy.2 ha hb hab⟩

/-- Bilinear matrix-game payoff $\phi(u, v) = \langle v, M u \rangle = v^T M u$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixGamePayoff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ v (WithLp.toLp 2 (M *ᵥ u.ofLp))

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.matrixGamePayoff`. -/
lemma matrixGamePayoff_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixGamePayoff M =
      fun u v : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v (WithLp.toLp 2 (M *ᵥ u.ofLp)) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.matrixGamePayoff`. -/
@[grind =]
lemma matrixGamePayoff_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matrixGamePayoff M u v = inner ℝ v (WithLp.toLp 2 (M *ᵥ u.ofLp)) :=
  rfl

/-- Skew-symmetric primal-dual variational operator
$F_M(u, v) = (M^T v, -M u)$ associated with the saddle-point problem $\min_u \max_v v^T M u$. -/
def matrixGameOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : matrixGameSpace n) :
    matrixGameSpace n :=
  WithLp.toLp 2 (WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp.2.ofLp), -WithLp.toLp 2 (M *ᵥ z.ofLp.1.ofLp))

/-- Function-level definitional formula for `Papers.arxiv_2505_03614.matrixGameOp`. -/
lemma matrixGameOp_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixGameOp M = fun z : matrixGameSpace n ↦
      WithLp.toLp 2 (WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp.2.ofLp), -WithLp.toLp 2 (M *ᵥ z.ofLp.1.ofLp)) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.matrixGameOp`. -/
@[simp, grind =]
lemma matrixGameOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : matrixGameSpace n) :
    matrixGameOp M z =
      WithLp.toLp 2 (WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp.2.ofLp), -WithLp.toLp 2 (M *ᵥ z.ofLp.1.ofLp)) :=
  rfl

private lemma inner_transpose_mulVec_eq_payoff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)) u = matrixGamePayoff M u v := by
  rw [matrixGamePayoff_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change dotProduct u.ofLp (Mᵀ *ᵥ v.ofLp) = dotProduct (M *ᵥ u.ofLp) v.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma inner_matrixGameOp_eq_payoff_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (z w : matrixGameSpace n) :
    inner ℝ (matrixGameOp M z) w =
      matrixGamePayoff M w.ofLp.1 z.ofLp.2 - matrixGamePayoff M z.ofLp.1 w.ofLp.2 := by
  rw [WithLp.prod_inner_apply, matrixGameOp_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [inner_transpose_mulVec_eq_payoff, inner_neg_left, real_inner_comm (WithLp.toLp 2 _),
    ← matrixGamePayoff_apply, sub_eq_add_neg]

private def matrixGameOpLinearMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixGameSpace n →ₗ[ℝ] matrixGameSpace n where
  toFun := matrixGameOp M
  map_add' z₁ z₂ := by
    apply WithLp.ofLp_injective 2
    ext i
    · simp [matrixGameOp_apply, Matrix.mulVec_add]
    · simp only [matrixGameOp_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.neg_apply,
        WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
      ring
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [matrixGameOp_apply, Matrix.mulVec_smul]

/-- Skew-symmetry identity $\langle F_M(z_1) - F_M(z_2), z_1 - z_2 \rangle = 0$ for every matrix
$M$ and all $z_1, z_2 \in \mathrm{matrixGameSpace}\,n$. -/
theorem inner_matrixGameOp_sub_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (z₁ z₂ : matrixGameSpace n) :
    inner ℝ (matrixGameOp M z₁ - matrixGameOp M z₂) (z₁ - z₂) = 0 := by
  have hlin : matrixGameOp M z₁ - matrixGameOp M z₂ = matrixGameOp M (z₁ - z₂) :=
    ((matrixGameOpLinearMap M).map_sub z₁ z₂).symm
  rw [hlin, inner_matrixGameOp_eq_payoff_sub, sub_self]

/-- For every matrix $M$, the primal-dual operator `matrixGameOp M` is globally monotone on
`matrixGameSpace n`. -/
theorem isMonotoneOperator_matrixGameOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsMonotoneOperator (matrixGameOp M) :=
  isMonotoneOperator_iff.mpr fun z₁ z₂ ↦ (inner_matrixGameOp_sub_eq_zero M z₁ z₂).ge

/-- For $n \ge 1$ (`[NeZero n]`), `matrixGameOp M` is never $m$-strongly monotone for any positive
modulus $m > 0$. -/
theorem not_isStronglyMonotoneOperator_matrixGameOp {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) {m : ℝ} (hm : 0 < m) :
    ¬ IsStronglyMonotoneOperator m (matrixGameOp M) := by
  rw [isStronglyMonotoneOperator_iff]
  intro hstrong
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  let z : matrixGameSpace n := WithLp.toLp 2 (e₀, 0)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hcoord : z.ofLp.1 ⟨0, NeZero.pos n⟩ = 0 := by rw [h0]; rfl
    simp [z, e₀] at hcoord
  have hle := hstrong z 0
  rw [inner_matrixGameOp_sub_eq_zero M z 0, sub_zero] at hle
  have hpos : 0 < m * ‖z‖ ^ 2 := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hz_ne))
  linarith

/-- For every matrix $M$, `matrixGameOp M` is globally $L$-Lipschitz on `matrixGameSpace n` for
some strictly positive constant $L > 0$. -/
theorem exists_pos_lipschitzWith_matrixGameOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : NNReal, 0 < L ∧ LipschitzWith L (matrixGameOp M) := by
  let T : matrixGameSpace n →L[ℝ] matrixGameSpace n :=
    (matrixGameOpLinearMap M).toContinuousLinearMap
  refine ⟨max ‖T‖₊ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  exact T.lipschitzWith.weaken (le_max_left _ _)

/-- Exact equivalence between variational inequality solutions of `matrixGameOp M` on
`simplexProdSet n` and feasible saddle points of `matrixGamePayoff M` on
`euclSimplex n × euclSimplex n`. -/
theorem mem_vipSet_matrixGameOp_iff_isSaddlePointOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {z : matrixGameSpace n} :
    z ∈ vipSet (simplexProdSet n) (matrixGameOp M) ↔
      z ∈ simplexProdSet n ∧
        IsSaddlePointOn (euclSimplex n) (euclSimplex n) (matrixGamePayoff M)
          z.ofLp.1 z.ofLp.2 := by
  rw [mem_vipSet_iff]
  refine and_congr_right fun hz ↦ ?_
  constructor
  · intro hvi u hu v hv
    let w : matrixGameSpace n := WithLp.toLp 2 (u, v)
    have hw : w ∈ simplexProdSet n := ⟨hu, hv⟩
    have h := hvi w hw
    rw [inner_sub_right, inner_matrixGameOp_eq_payoff_sub,
      inner_matrixGameOp_eq_payoff_sub, sub_self, sub_zero] at h
    dsimp only [w, WithLp.ofLp_toLp] at h
    linarith
  · intro hsaddle w hw
    have h := hsaddle w.ofLp.1 hw.1 w.ofLp.2 hw.2
    rw [inner_sub_right, inner_matrixGameOp_eq_payoff_sub,
      inner_matrixGameOp_eq_payoff_sub, sub_self, sub_zero]
    linarith

/-- For $n \ge 1$ (`[NeZero n]`), the variational inequality solution set
`vipSet (simplexProdSet n) (matrixGameOp M)` is nonempty for every $n \times n$ matrix $M$. -/
theorem nonempty_vipSet_matrixGameOp {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    (vipSet (simplexProdSet n) (matrixGameOp M)).Nonempty := by
  obtain ⟨_, _, hLip⟩ := exists_pos_lipschitzWith_matrixGameOp M
  exact GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_simplexProdSet n) (isCompact_simplexProdSet n) (convex_simplexProdSet n)
    hLip.continuous.continuousOn

/-- **Strong convergence for the Policeman–Burglar matrix game**: for $n \ge 1$ (`[NeZero n]`) and
any wealth vector `wStar`, decay rate `α`, and distance function `distFn`, the metric projection
$z^* = P_{\mathrm{VIP}}(\rho)$ onto the variational solution set of
`policemanBurglarMatrix wStar α distFn` is a feasible mixed-strategy saddle point on
`euclSimplex n × euclSimplex n`, and the iterates `algoX` converge strongly to $z^*$. -/
theorem tendsto_algoX_policemanBurglar {n : ℕ} [NeZero n] (wStar : Fin n → ℝ) (α : ℝ)
    (distFn : Fin n → Fin n → ℝ) {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ)
    (hlam₀ : 0 < lam₀) {αSeq ΓSeq : ℕ → ℝ} (hα : ∀ j, αSeq j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, αSeq j) atTop atTop)
    (hα_lim : Tendsto αSeq atTop (𝓝 0)) (hΓ₀ : ∀ j, 0 ≤ ΓSeq j) (hΓ_sum : Summable ΓSeq)
    (x₀ ρ : matrixGameSpace n) :
    let M := policemanBurglarMatrix wStar α distFn
    let zStar := Metric.nearestPointProj (vipSet (simplexProdSet n) (matrixGameOp M)) ρ
    zStar ∈ simplexProdSet n ∧
      IsSaddlePointOn (euclSimplex n) (euclSimplex n) (matrixGamePayoff M)
        zStar.ofLp.1 zStar.ofLp.2 ∧
      Tendsto (algoX (simplexProdSet n) (matrixGameOp M) μ ψ lam₀ αSeq ΓSeq x₀ ρ)
        atTop (𝓝 zStar) := by
  intro M zStar
  obtain ⟨L, hL_pos, hLip⟩ := exists_pos_lipschitzWith_matrixGameOp M
  have hvip_ne := nonempty_vipSet_matrixGameOp M
  have hmono := isMonotoneOperator_matrixGameOp M
  have hpseudo_on :=
    (IsMonotoneOperator.isPseudoMonotoneOperator hmono).isPseudoMonotoneOperatorOn
      (simplexProdSet n)
  have hvip_closed := isClosed_vipSet (isClosed_simplexProdSet n) (convex_simplexProdSet n)
    hLip.continuous.continuousOn hpseudo_on
  have hvip_conv := convex_vipSet (convex_simplexProdSet n) hLip.continuous.continuousOn hpseudo_on
  have hzStar_vip : zStar ∈ vipSet (simplexProdSet n) (matrixGameOp M) :=
    nearestPointProj_mem_of_closed_convex hvip_ne hvip_closed hvip_conv ρ
  obtain ⟨hzStar_mem, hzStar_saddle⟩ :=
    (mem_vipSet_matrixGameOp_iff_isSaddlePointOn M).mp hzStar_vip
  exact ⟨hzStar_mem, hzStar_saddle,
    tendsto_algoX_of_isMonotoneOperator (nonempty_simplexProdSet n) (isClosed_simplexProdSet n)
      (convex_simplexProdSet n) hmono hvip_ne hL_pos hLip hμ hψ hlam₀ hα hα_div hα_lim hΓ₀
      hΓ_sum x₀ ρ⟩

end PolicemanBurglarGame

end Papers.arxiv_2505_03614
