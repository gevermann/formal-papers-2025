module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2507_16640.Algorithm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Polyhedral Bilevel Variational Inequalities and Traffic Network Equilibrium Models

This module formalizes the high-dimensional polyhedral bilevel variational inequality test family
and the path-based Wardrop traffic network equilibrium nonlinear complementarity problem from the
numerical experiments section:

1. **Polyhedral Gram-matrix and symmetric positive-definite bilevel VIPs**:
   - Lower-level Gram affine operator `gramAffineOp N q` ($F(x) = N^\top N x + q$), global
     monotonicity on `EuclideanSpace ℝ (Fin m)`, and Euclidean operator-norm Lipschitz continuity.
   - Upper-level symmetrized shifted matrix `symmShiftMatrix Q₀ mTilde`
     ($Q = \frac{1}{2}(Q_0 + Q_0^\top) + \tilde{m} I$), symmetry `Matrix.IsSymm`, positive
     definiteness `Matrix.PosDef`, $(c + \tilde{m})$-strong monotonicity and strict monotonicity
     under spectral lower shift $c$ with $0 < c + \tilde{m}$, entrywise sufficient condition
     $\tilde{m} > m M$, indefinite-part witness, Section 5.2 counterexamples for $m = \tilde{m} =
     100$, and Euclidean operator-norm Lipschitz continuity of $x \mapsto Q x + p$.
   - Polyhedral feasible set `polyhedralOrthant E f`
     ($C = \{x \in \mathbb{R}^m_+ \mid E x \le f\}$), closedness, convexity, and feasibility of
     the all-ones vector $(1, \dots, 1)^\top$ when $E_{j, i} \le 1$ and $f_j = m$.
   - Nonlinear complementarity infeasibility merit function `ncpInfeasibilityMerit`
     ($\phi(y) = \|\max\{0, -y\}\|^2 + \|\max\{0, -F(y)\}\|^2 + |\langle y, F(y) \rangle|$),
     nonnegativity, and exact zero-set equivalence with `Complementarity.IsNCPSolution` and
     `GameTheory.IsVariationalInequalitySol` on the nonnegative orthant.
2. **Traffic network equilibrium nonlinear complementarity model**:
   - Bureau of Public Roads (BPR) arc travel-time function `bprArcTime`
     ($c_a(\mathcal{F}_a) = t_0 (1 + 0.15 (\mathcal{F}_a / \mathrm{cap})^n)$), monotonicity on
     $[0, \infty)$ for $n \ge 0$, and convexity on $[0, \infty)$ for $n \ge 1$.
   - Path travel-cost operator `trafficPathCost` ($C(h) = \Delta^\top c(\Delta h)$) and saddle
     equilibrium operator `trafficEquilibriumOp` ($F(h, u) = (C(h) - \Omega^\top u,\; \Omega h -
     d)^\top$) on `EuclideanSpace ℝ (Fin P ⊕ Fin K)`, monotonicity on the nonnegative orthant for
     nonnegative arc-path incidence matrices and monotone arc costs (and BPR specialization).
   - Equivalence between `Complementarity.IsNCPSolution` of `trafficEquilibriumOp` and
     `GameTheory.IsVariationalInequalitySol` / `lowerLevelSolSet` on the nonnegative orthant
     (including concrete specialization to the Nguyen–Dupuis network dimensions
     $P = 25, K = 4, A = 19$), plus convexity of the total aggregated network travel cost
     `trafficTotalCost` when $n_a \ge 1$.

## Main declarations

- `gramAffineOp`, `isMonotoneOperatorOn_gramAffineOp`, `norm_gramAffineOp_sub_le`,
  `symmShiftMatrix`, `isSymm_symmShiftMatrix`, `posDef_symmShiftMatrix`,
  `isStronglyMonotoneOperatorOn_symmShiftMatrix`, `isStrictlyMonotoneOperatorOn_symmShiftMatrix`,
  `neg_mul_dotProduct_le_symmPart_of_abs_le`,
  `posDef_and_stronglyMonotone_symmShiftMatrix_of_abs_le`,
  `exists_indef_symmPart_posDef_symmShiftMatrix`, `not_posDef_symmShiftMatrix_example2_const`,
  `not_isMonotoneOperatorOn_symmShiftMatrix_example2_const`, `norm_symmShiftMatrix_affine_sub_le`.
- `polyhedralOrthant`, `isClosed_polyhedralOrthant`, `convex_polyhedralOrthant`,
  `ones_mem_polyhedralOrthant`, `ncpInfeasibilityMerit`, `ncpInfeasibilityMerit_nonneg`,
  `ncpInfeasibilityMerit_eq_zero_iff`,
  `ncpInfeasibilityMerit_eq_zero_iff_isVariationalInequalitySol`.
- `bprArcTime`, `monotoneOn_bprArcTime`, `convexOn_bprArcTime`, `trafficPathCost`,
  `trafficEquilibriumOp`, `isMonotoneOperatorOn_trafficEquilibriumOp`,
  `isMonotoneOperatorOn_trafficEquilibriumOp_bpr`,
  `isNCPSolution_trafficEquilibriumOp_iff_isVariationalInequalitySol`,
  `isNCPSolution_nguyenDupuis_iff_mem_lowerLevelSolSet`, `trafficTotalCost`,
  `convexOn_trafficTotalCost`, `convexOn_trafficTotalCost_bpr`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{sec:ne}`, `\label{eq:infeasib}`, `\label{fig: example2}`: `gramAffineOp`,
  `isMonotoneOperatorOn_gramAffineOp`, `norm_gramAffineOp_sub_le`, `symmShiftMatrix`,
  `isSymm_symmShiftMatrix`, `posDef_symmShiftMatrix`,
  `isStronglyMonotoneOperatorOn_symmShiftMatrix`, `isStrictlyMonotoneOperatorOn_symmShiftMatrix`,
  `neg_mul_dotProduct_le_symmPart_of_abs_le`,
  `posDef_and_stronglyMonotone_symmShiftMatrix_of_abs_le`,
  `exists_indef_symmPart_posDef_symmShiftMatrix`, `not_posDef_symmShiftMatrix_example2_const`,
  `not_isMonotoneOperatorOn_symmShiftMatrix_example2_const`,
  `norm_symmShiftMatrix_affine_sub_le`, `polyhedralOrthant`, `isClosed_polyhedralOrthant`,
  `convex_polyhedralOrthant`, `ones_mem_polyhedralOrthant`, `ncpInfeasibilityMerit`,
  `ncpInfeasibilityMerit_nonneg`, `ncpInfeasibilityMerit_eq_zero_iff`,
  `ncpInfeasibilityMerit_eq_zero_iff_isVariationalInequalitySol`.
- `\label{eq:ncp_traffic}`, `\label{fig:network}`, `\label{fig: example3}`: `bprArcTime`,
  `monotoneOn_bprArcTime`, `convexOn_bprArcTime`, `trafficPathCost`, `trafficEquilibriumOp`,
  `isMonotoneOperatorOn_trafficEquilibriumOp`, `isMonotoneOperatorOn_trafficEquilibriumOp_bpr`,
  `isNCPSolution_trafficEquilibriumOp_iff_isVariationalInequalitySol`,
  `isNCPSolution_nguyenDupuis_iff_mem_lowerLevelSolSet`, `trafficTotalCost`,
  `convexOn_trafficTotalCost`, `convexOn_trafficTotalCost_bpr`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

private theorem inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Polyhedral Gram-matrix and symmetric positive-definite bilevel VIPs -/

section Example2Polyhedral

/-- Lower-level Gram affine operator $F(x) = N^\top N x + q$ on `EuclideanSpace ℝ (Fin m)`. -/
def gramAffineOp {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (q x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Nᵀ *ᵥ (N *ᵥ x.ofLp)) + q

/-- Explicit formula for `gramAffineOp`. -/
theorem gramAffineOp_def {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (q x : EuclideanSpace ℝ (Fin m)) :
    gramAffineOp N q x = WithLp.toLp 2 (Nᵀ *ᵥ (N *ᵥ x.ofLp)) + q := by rfl

@[simp, grind =]
theorem gramAffineOp_apply {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (q x : EuclideanSpace ℝ (Fin m)) :
    gramAffineOp N q x = WithLp.toLp 2 (Nᵀ *ᵥ (N *ᵥ x.ofLp)) + q := by rfl

/-- For every matrix $N \in \mathbb{R}^{m \times m}$ and shift $q \in \mathbb{R}^m$, the Gram
affine operator `gramAffineOp N q` is monotone on `Set.univ`. -/
theorem isMonotoneOperatorOn_gramAffineOp {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin m)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (gramAffineOp N q) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x _ y _
  have hsub : gramAffineOp N q x - gramAffineOp N q y =
      WithLp.toLp 2 (Nᵀ *ᵥ (N *ᵥ (x - y).ofLp)) := by
    rw [gramAffineOp_apply, gramAffineOp_apply, add_sub_add_right_eq_sub, ← WithLp.toLp_sub,
      ← mulVec_sub, ← mulVec_sub, ← WithLp.ofLp_sub]
  rw [hsub, inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
    dotProduct_mulVec, vecMul_transpose, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Euclidean `ℓ₂` operator-norm Lipschitz bound
$\|\mathrm{gramAffineOp}(N, q, x) - \mathrm{gramAffineOp}(N, q, y)\| \le
\|N^\top N\| \|x - y\|$. -/
theorem norm_gramAffineOp_sub_le {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (q x y : EuclideanSpace ℝ (Fin m)) :
    ‖gramAffineOp N q x - gramAffineOp N q y‖ ≤ ‖Nᵀ * N‖ * ‖x - y‖ := by
  have hsub : gramAffineOp N q x - gramAffineOp N q y =
      WithLp.toLp 2 ((Nᵀ * N) *ᵥ (x - y).ofLp) := by
    rw [gramAffineOp_apply, gramAffineOp_apply, add_sub_add_right_eq_sub, ← WithLp.toLp_sub,
      ← mulVec_sub, ← mulVec_sub, ← WithLp.ofLp_sub, mulVec_mulVec]
  rw [hsub]
  exact (Nᵀ * N).l2_opNorm_mulVec (x - y)

/-- Symmetrized and shifted matrix $Q = \frac{1}{2}(Q_0 + Q_0^\top) + \tilde{m} I$ in
$\mathbb{R}^{m \times m}$. -/
noncomputable def symmShiftMatrix {m : ℕ} (Q₀ : Matrix (Fin m) (Fin m) ℝ) (mTilde : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (Q₀ + Q₀ᵀ) + mTilde • 1

/-- Explicit formula for `symmShiftMatrix`. -/
theorem symmShiftMatrix_def {m : ℕ} (Q₀ : Matrix (Fin m) (Fin m) ℝ) (mTilde : ℝ) :
    symmShiftMatrix Q₀ mTilde = (1 / 2 : ℝ) • (Q₀ + Q₀ᵀ) + mTilde • 1 := by rfl

/-- Symmetry `(symmShiftMatrix Q₀ mTilde).IsSymm` for every matrix $Q_0$ and scalar
$\tilde{m}$. -/
theorem isSymm_symmShiftMatrix {m : ℕ} (Q₀ : Matrix (Fin m) (Fin m) ℝ) (mTilde : ℝ) :
    (symmShiftMatrix Q₀ mTilde).IsSymm := by
  rw [Matrix.IsSymm, symmShiftMatrix_def, transpose_add, transpose_smul, transpose_add,
    transpose_transpose, transpose_smul, transpose_one, add_comm Q₀ᵀ Q₀]

/-- Positive definiteness of `symmShiftMatrix Q₀ mTilde` under the sharp Rayleigh lower-shift
condition $\frac{1}{2} v^\top (Q_0 + Q_0^\top) v \ge c (v^\top v)$ with $0 < c + \tilde{m}$. -/
theorem posDef_symmShiftMatrix {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ} {c mTilde : ℝ}
    (hc : ∀ v : Fin m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v))
    (hm : 0 < c + mTilde) :
    (symmShiftMatrix Q₀ mTilde).PosDef := by
  have hHerm : (symmShiftMatrix Q₀ mTilde).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_symmShiftMatrix Q₀ mTilde
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  change 0 < v ⬝ᵥ (symmShiftMatrix Q₀ mTilde *ᵥ v)
  rw [symmShiftMatrix_def, add_mulVec, smul_mulVec mTilde, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hv_pos : 0 < v ⬝ᵥ v := by
    by_contra! hle
    have hsum0 : ∑ i : Fin m, v i * v i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    have h0 : ∀ i : Fin m, v i * v i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum0 i
        (Finset.mem_univ i)
    exact hv (funext fun i ↦ mul_self_eq_zero.mp (h0 i))
  linarith [hc v, mul_pos hm hv_pos]

/-- Strong monotonicity with positive modulus $c + \tilde{m} > 0$ on `Set.univ` of the
upper-level affine operator $H(x) = Q x + p$ associated to `symmShiftMatrix Q₀ mTilde` under the
sharp Rayleigh lower-shift condition $\frac{1}{2} v^\top (Q_0 + Q_0^\top) v \ge c (v^\top v)$. -/
theorem isStronglyMonotoneOperatorOn_symmShiftMatrix {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    {c mTilde : ℝ}
    (hc : ∀ v : Fin m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v))
    (hm : 0 < c + mTilde) (p : EuclideanSpace ℝ (Fin m)) :
    0 < c + mTilde ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ (c + mTilde)
        (fun x : EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) := by
  refine ⟨hm, ?_⟩
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  set v : Fin m → ℝ := (x - y).ofLp
  have hsub : (WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) -
      (WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ y.ofLp) + p) =
      WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ v) := by
    rw [add_sub_add_right_eq_sub, ← WithLp.toLp_sub, ← mulVec_sub, ← WithLp.ofLp_sub]
  have hnorm : ‖x - y‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  rw [hsub, inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm, symmShiftMatrix_def,
    add_mulVec, smul_mulVec mTilde, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hnorm]
  linarith [hc v]

/-- Strict monotonicity on `Set.univ` of the upper-level affine operator $H(x) = Q x + p$
associated to `symmShiftMatrix Q₀ mTilde` under the sharp Rayleigh lower-shift condition
$0 < c + \tilde{m}$. -/
theorem isStrictlyMonotoneOperatorOn_symmShiftMatrix {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    {c mTilde : ℝ}
    (hc : ∀ v : Fin m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v))
    (hm : 0 < c + mTilde) (p : EuclideanSpace ℝ (Fin m)) :
    GameTheory.IsStrictlyMonotoneOperatorOn Set.univ
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) :=
  (isStronglyMonotoneOperatorOn_symmShiftMatrix hc hm p).2.isStrictlyMonotoneOperatorOn hm

/-- Entrywise spectral lower-shift bound: if every entry of $Q_0 \in \mathbb{R}^{m \times m}$ has
absolute value at most $M \ge 0$, then
$-(m M)(v^\top v) \le \frac{1}{2} v^\top (Q_0 + Q_0^\top) v$ for all $v \in \mathbb{R}^m$. -/
theorem neg_mul_dotProduct_le_symmPart_of_abs_le {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hQ₀ : ∀ i j, |Q₀ i j| ≤ M) (v : Fin m → ℝ) :
    -((m : ℝ) * M) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) := by
  have hsum_abs_sq : (∑ i : Fin m, |v i|) ^ 2 ≤ (m : ℝ) * (v ⬝ᵥ v) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
    simpa [dotProduct, sq_abs, pow_two] using hcs
  have hquad : |v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v)| ≤ M * (∑ i : Fin m, |v i|) ^ 2 := by
    have hexpand : v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) =
        ∑ i : Fin m, ∑ j : Fin m, v i * (((1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)) * v j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
    rw [hexpand]
    calc |∑ i : Fin m, ∑ j : Fin m, v i * (((1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)) * v j)|
        ≤ ∑ i : Fin m, |∑ j : Fin m, v i * (((1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)) * v j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (((1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)) * v j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, M * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hsym_le : |(1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)| ≤ M := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have htri : |Q₀ i j + Q₀ j i| ≤ M + M :=
              (abs_add_le _ _).trans (add_le_add (hQ₀ i j) (hQ₀ j i))
            linarith
          have hmul1 : |(1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)| * |v j| ≤ M * |v j| :=
            mul_le_mul_of_nonneg_right hsym_le (abs_nonneg _)
          calc |v i| * (|(1 / 2 : ℝ) * (Q₀ i j + Q₀ j i)| * |v j|)
              ≤ |v i| * (M * |v j|) := mul_le_mul_of_nonneg_left hmul1 (abs_nonneg _)
            _ = M * (|v i| * |v j|) := by ring
      _ = M * (∑ i : Fin m, |v i|) ^ 2 := by
          rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  have hneg := neg_le_of_abs_le hquad
  have hmul : M * (∑ i : Fin m, |v i|) ^ 2 ≤ M * ((m : ℝ) * (v ⬝ᵥ v)) :=
    mul_le_mul_of_nonneg_left hsum_abs_sq hM
  linarith

/-- Sufficient entrywise condition ensuring `symmShiftMatrix Q₀ mTilde` is positive definite and
gives a $(c + \tilde{m})$-strongly monotone operator: $|(Q_0)_{i,j}| \le M$ and $\tilde{m} > m M$
(for instance $M = 2, \tilde{m} > 2m$). -/
theorem posDef_and_stronglyMonotone_symmShiftMatrix_of_abs_le {m : ℕ}
    {Q₀ : Matrix (Fin m) (Fin m) ℝ} {M mTilde : ℝ} (hM : 0 ≤ M)
    (hQ₀ : ∀ i j, |Q₀ i j| ≤ M) (hm : (m : ℝ) * M < mTilde)
    (p : EuclideanSpace ℝ (Fin m)) :
    (symmShiftMatrix Q₀ mTilde).PosDef ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ (-((m : ℝ) * M) + mTilde)
        (fun x : EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) := by
  have hm' : 0 < -((m : ℝ) * M) + mTilde := by linarith
  have hc := neg_mul_dotProduct_le_symmPart_of_abs_le hM hQ₀
  exact ⟨posDef_symmShiftMatrix hc hm', (isStronglyMonotoneOperatorOn_symmShiftMatrix hc hm' p).2⟩

/-- Witness showing that valid symmetric positive-definite matrices in the shift family can have
an indefinite symmetric part $\frac{1}{2}(Q_0 + Q_0^\top)$: taking
$Q_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $\tilde{m} = 2$ yields an indefinite
symmetric part (value $-2 < 0$ on $(1, -1)$) while `symmShiftMatrix Q₀ 2` is positive definite
with strong-monotonicity modulus $1$. -/
theorem exists_indef_symmPart_posDef_symmShiftMatrix :
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    (∃ v : Fin 2 → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) < 0) ∧
      (symmShiftMatrix Q₀ 2).PosDef ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (symmShiftMatrix Q₀ 2 *ᵥ x.ofLp)) := by
  intro Q₀
  have hc : ∀ v : Fin 2 → ℝ, (-1 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) := by
    intro v
    have hdot : v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) = 2 * (v 0 * v 1) := by
      simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
      simp only [Q₀, Matrix.of_apply, cons_val_zero, cons_val_one]
      ring
    have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    rw [hdot, hvv]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hm : (0 : ℝ) < (-1 : ℝ) + 2 := by norm_num
  refine ⟨⟨![1, -1], ?_⟩, posDef_symmShiftMatrix hc hm, ?_⟩
  · simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
    simp only [Q₀, Matrix.of_apply, cons_val_zero, cons_val_one]
    norm_num
  · simpa only [show (-1 : ℝ) + 2 = 1 by norm_num, add_zero] using
      (isStronglyMonotoneOperatorOn_symmShiftMatrix hc hm 0).2

/-- Counterexample for the Section 5.2 construction with $m = 100$, $\tilde{m} = 100$, and entries
of $Q_0$ in $[-2, 2]$: for $Q_0 \equiv -2$, $Q = \frac{1}{2}(Q_0 + Q_0^\top) + 100 I$ fails to be
positive definite (`v ⬝ᵥ (Q *ᵥ v) = -10000 < 0` on $v = (1, \dots, 1)^\top$). -/
theorem not_posDef_symmShiftMatrix_example2_const :
    let Q₀ : Matrix (Fin 100) (Fin 100) ℝ := Matrix.of fun _ _ ↦ (-2 : ℝ)
    (∀ i j, Q₀ i j ∈ Set.Icc (-2 : ℝ) 2) ∧ ¬ (symmShiftMatrix Q₀ 100).PosDef := by
  intro Q₀
  refine ⟨fun _ _ ↦ ?_, fun hpd ↦ ?_⟩
  · dsimp only [Q₀, Matrix.of_apply]; constructor <;> norm_num
  · let v : Fin 100 → ℝ := fun _ ↦ 1
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    have hstar : star v = v := rfl
    have hquad : v ⬝ᵥ (symmShiftMatrix Q₀ 100 *ᵥ v) = -10000 := by
      rw [symmShiftMatrix_def, add_mulVec, smul_mulVec 100, one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 : v ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ v) = -20000 := by
        simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          smul_eq_mul]
        simp only [Q₀, Matrix.of_apply, v, mul_one, one_mul, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        norm_num
      have h2 : v ⬝ᵥ v = 100 := by simp [v, dotProduct]
      linarith
    rw [hstar, hquad] at hpos
    linarith

/-- Counterexample showing that the operator $H(x) = Q x + p$ in Section 5.2 with $m = 100$,
$\tilde{m} = 100$, and $Q_0 \equiv -2$ (entries in $[-2, 2]$) fails even monotonicity on
`Set.univ`. -/
theorem not_isMonotoneOperatorOn_symmShiftMatrix_example2_const (p : EuclideanSpace ℝ (Fin 100)) :
    let Q₀ : Matrix (Fin 100) (Fin 100) ℝ := Matrix.of fun _ _ ↦ (-2 : ℝ)
    (∀ i j, Q₀ i j ∈ Set.Icc (-2 : ℝ) 2) ∧
      ¬ GameTheory.IsMonotoneOperatorOn Set.univ
        (fun x : EuclideanSpace ℝ (Fin 100) ↦
          WithLp.toLp 2 (symmShiftMatrix Q₀ 100 *ᵥ x.ofLp) + p) := by
  intro Q₀
  refine ⟨fun _ _ ↦ ?_, fun hmono ↦ ?_⟩
  · dsimp only [Q₀, Matrix.of_apply]; constructor <;> norm_num
  · let x : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono x (mem_univ x) 0 (mem_univ 0)
    have hsub : (WithLp.toLp 2 (symmShiftMatrix Q₀ 100 *ᵥ x.ofLp) + p) -
        (WithLp.toLp 2 (symmShiftMatrix Q₀ 100 *ᵥ (0 : EuclideanSpace ℝ (Fin 100)).ofLp) + p) =
        WithLp.toLp 2 (symmShiftMatrix Q₀ 100 *ᵥ x.ofLp) := by
      simp
    rw [sub_zero, hsub, inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm] at hm
    have hquad : x.ofLp ⬝ᵥ (symmShiftMatrix Q₀ 100 *ᵥ x.ofLp) = -10000 := by
      rw [symmShiftMatrix_def, add_mulVec, smul_mulVec 100, one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 : x.ofLp ⬝ᵥ (((1 / 2 : ℝ) • (Q₀ + Q₀ᵀ)) *ᵥ x.ofLp) = -20000 := by
        simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          smul_eq_mul]
        simp only [Q₀, Matrix.of_apply, x, mul_one, one_mul, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        norm_num
      have h2 : x.ofLp ⬝ᵥ x.ofLp = 100 := by simp [x, dotProduct]
      linarith
    linarith

/-- Euclidean `ℓ₂` operator-norm Lipschitz bound for the upper-level affine operator
$x \mapsto \mathrm{symmShiftMatrix}(Q_0, \tilde{m}) x + p$. -/
theorem norm_symmShiftMatrix_affine_sub_le {m : ℕ} (Q₀ : Matrix (Fin m) (Fin m) ℝ) (mTilde : ℝ)
    (p x y : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) -
      (WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ y.ofLp) + p)‖ ≤
      ‖symmShiftMatrix Q₀ mTilde‖ * ‖x - y‖ := by
  have hsub : (WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ x.ofLp) + p) -
      (WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ y.ofLp) + p) =
      WithLp.toLp 2 (symmShiftMatrix Q₀ mTilde *ᵥ (x - y).ofLp) := by
    rw [add_sub_add_right_eq_sub, ← WithLp.toLp_sub, ← mulVec_sub, ← WithLp.ofLp_sub]
  rw [hsub]
  exact (symmShiftMatrix Q₀ mTilde).l2_opNorm_mulVec (x - y)

/-- Polyhedral feasible subset $C = \{x \in \mathbb{R}^m_+ \mid E x \le f\}$ of
`EuclideanSpace ℝ (Fin m)`. -/
def polyhedralOrthant {r m : ℕ} (E : Matrix (Fin r) (Fin m) ℝ) (f : Fin r → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ j, (E *ᵥ x.ofLp) j ≤ f j}

/-- Explicit set-builder formula for `polyhedralOrthant`. -/
theorem polyhedralOrthant_def {r m : ℕ} (E : Matrix (Fin r) (Fin m) ℝ) (f : Fin r → ℝ) :
    polyhedralOrthant E f =
      {x : EuclideanSpace ℝ (Fin m) | (∀ i, 0 ≤ x i) ∧ ∀ j, (E *ᵥ x.ofLp) j ≤ f j} := by rfl

@[simp, grind =]
theorem mem_polyhedralOrthant_iff {r m : ℕ} {E : Matrix (Fin r) (Fin m) ℝ} {f : Fin r → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ polyhedralOrthant E f ↔ (∀ i, 0 ≤ x i) ∧ ∀ j, (E *ᵥ x.ofLp) j ≤ f j := Iff.rfl

/-- Closedness of `polyhedralOrthant E f` in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_polyhedralOrthant {r m : ℕ} (E : Matrix (Fin r) (Fin m) ℝ) (f : Fin r → ℝ) :
    IsClosed (polyhedralOrthant E f) := by
  have heq : polyhedralOrthant E f =
      (⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x i}) ∩
        ⋂ j : Fin r, {x : EuclideanSpace ℝ (Fin m) | ∑ i : Fin m, E j i * x i ≤ f j} := by
    ext x
    simp only [mem_polyhedralOrthant_iff, mulVec, dotProduct, mem_inter_iff, mem_iInter,
      mem_ofPred_eq]
  have hcont : ∀ (s : Finset (Fin m)) (j : Fin r),
      Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, E j i * x i) := fun s j ↦ by
    induction s using Finset.induction_on with
    | empty => simp_rw [Finset.sum_empty]; exact continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (continuous_const.mul (PiLp.continuous_apply 2 _ i)).add ih
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_iInter fun j ↦ isClosed_le (hcont Finset.univ j) continuous_const)

/-- Convexity of `polyhedralOrthant E f` in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_polyhedralOrthant {r m : ℕ} (E : Matrix (Fin r) (Fin m) ℝ) (f : Fin r → ℝ) :
    Convex ℝ (polyhedralOrthant E f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_polyhedralOrthant_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun j ↦ ?_⟩
  have hlin : (E *ᵥ (a • x + b • y).ofLp) j =
      a * (E *ᵥ x.ofLp) j + b * (E *ᵥ y.ofLp) j := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul, mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  calc a * (E *ᵥ x.ofLp) j + b * (E *ᵥ y.ofLp) j
      ≤ a * f j + b * f j := add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
        (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    _ = (a + b) * f j := (add_mul a b (f j)).symm
    _ = f j := by rw [hab, one_mul]

/-- Feasibility of the all-ones vector $(1, \dots, 1)^\top \in \mathrm{polyhedralOrthant}(E, f)$
whenever $E_{j, i} \le 1$ and $f_j = m$. -/
theorem ones_mem_polyhedralOrthant {r m : ℕ} {E : Matrix (Fin r) (Fin m) ℝ} {f : Fin r → ℝ}
    (hE : ∀ j i, E j i ≤ 1) (hf : ∀ j, f j = (m : ℝ)) :
    WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) ∈ polyhedralOrthant E f := by
  rw [mem_polyhedralOrthant_iff]
  refine ⟨fun _ ↦ zero_le_one, fun j ↦ ?_⟩
  rw [WithLp.ofLp_toLp, mulVec, dotProduct, hf j]
  calc (∑ i : Fin m, E j i * 1)
      = ∑ i : Fin m, E j i := Finset.sum_congr rfl fun i _ ↦ mul_one (E j i)
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hE j i
    _ = (m : ℝ) := by simp

/-- Nonlinear complementarity infeasibility merit function
$\phi(y) = \|\max\{0, -y\}\|^2 + \|\max\{0, -F(y)\}\|^2 + |\langle y, F(y) \rangle|$. -/
noncomputable def ncpInfeasibilityMerit {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  ‖WithLp.toLp 2 (fun i ↦ max 0 (-y i))‖ ^ 2 +
    ‖WithLp.toLp 2 (fun i ↦ max 0 (-F y i))‖ ^ 2 + |⟪y, F y⟫_ℝ|

/-- Explicit formula for `ncpInfeasibilityMerit`. -/
theorem ncpInfeasibilityMerit_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    ncpInfeasibilityMerit F y =
      ‖WithLp.toLp 2 (fun i ↦ max 0 (-y i))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i ↦ max 0 (-F y i))‖ ^ 2 + |⟪y, F y⟫_ℝ| := by rfl

/-- Nonnegativity `0 ≤ ncpInfeasibilityMerit F y` for every $y \in \mathbb{R}^m$. -/
theorem ncpInfeasibilityMerit_nonneg {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ncpInfeasibilityMerit F y := by
  rw [ncpInfeasibilityMerit_def]; positivity

/-- Exact zero-merit characterization: `ncpInfeasibilityMerit F y = 0` holds if and only if `y`
solves the nonlinear complementarity problem `Complementarity.IsNCPSolution`. -/
theorem ncpInfeasibilityMerit_eq_zero_iff {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    ncpInfeasibilityMerit F y = 0 ↔
      Complementarity.IsNCPSolution (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) y.ofLp := by
  rw [ncpInfeasibilityMerit_def, Complementarity.isNCPSolution_iff_dotProduct_eq_zero]
  simp only [WithLp.toLp_ofLp]
  have hmax_sq_zero : ∀ u : EuclideanSpace ℝ (Fin m),
      ‖WithLp.toLp 2 (fun i ↦ max 0 (-u i))‖ ^ 2 = 0 ↔ ∀ i, 0 ≤ u.ofLp i := fun u ↦ by
    rw [sq_eq_zero_iff, norm_eq_zero, WithLp.toLp_eq_zero, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.zero_apply]
    constructor
    · intro h
      have hle : -u i ≤ max 0 (-u i) := le_max_right 0 (-u i)
      rw [h] at hle; exact neg_nonpos.mp hle
    · intro hi; exact max_eq_left (neg_nonpos.mpr hi)
  constructor
  · intro h0
    have h1 : ‖WithLp.toLp 2 (fun i ↦ max 0 (-y i))‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (fun i ↦ max 0 (-y i))‖,
        sq_nonneg ‖WithLp.toLp 2 (fun i ↦ max 0 (-F y i))‖, abs_nonneg ⟪y, F y⟫_ℝ]
    have h2 : ‖WithLp.toLp 2 (fun i ↦ max 0 (-F y i))‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (fun i ↦ max 0 (-F y i))‖, abs_nonneg ⟪y, F y⟫_ℝ]
    have h3 : |⟪y, F y⟫_ℝ| = 0 := by linarith
    rw [abs_eq_zero, inner_eq_dotProduct] at h3
    exact ⟨(hmax_sq_zero y).mp h1, (hmax_sq_zero (F y)).mp h2, h3⟩
  · rintro ⟨hy, hFy, hdot⟩
    rw [(hmax_sq_zero y).mpr hy, (hmax_sq_zero (F y)).mpr hFy, inner_eq_dotProduct, hdot,
      abs_zero, add_zero, add_zero]

/-- Variational-inequality characterization of zero infeasibility merit on the nonnegative orthant
$\{z \in \mathbb{R}^m \mid z \ge 0\}$. -/
theorem ncpInfeasibilityMerit_eq_zero_iff_isVariationalInequalitySol {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) :
    ncpInfeasibilityMerit F y = 0 ↔
      GameTheory.IsVariationalInequalitySol
        {z : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ z i} F y := by
  rw [ncpInfeasibilityMerit_eq_zero_iff,
    Complementarity.isNCPSolution_iff_isVariationalInequalitySol]

end Example2Polyhedral

/-! ### Traffic network equilibrium nonlinear complementarity model -/

section Example3Traffic

/-- Bureau of Public Roads (BPR) arc travel-time function
$c_a(\mathcal{F}_a) = t_0 \left(1 + \frac{15}{100} (\mathcal{F}_a / \mathrm{cap})^n\right)$. -/
noncomputable def bprArcTime (t₀ cap n flow : ℝ) : ℝ :=
  t₀ * (1 + (15 / 100) * (flow / cap) ^ n)

/-- Explicit formula for `bprArcTime`. -/
theorem bprArcTime_def (t₀ cap n flow : ℝ) :
    bprArcTime t₀ cap n flow = t₀ * (1 + (15 / 100) * (flow / cap) ^ n) := by rfl

@[simp, grind =]
theorem bprArcTime_apply (t₀ cap n flow : ℝ) :
    bprArcTime t₀ cap n flow = t₀ * (1 + (15 / 100) * (flow / cap) ^ n) := by rfl

/-- Monotonicity of `bprArcTime t₀ cap n` on $[0, \infty)$ for $t_0 \ge 0$, $\mathrm{cap} > 0$,
and $n \ge 0$. -/
theorem monotoneOn_bprArcTime {t₀ cap n : ℝ} (ht₀ : 0 ≤ t₀) (hcap : 0 < cap) (hn : 0 ≤ n) :
    MonotoneOn (bprArcTime t₀ cap n) (Set.Ici 0) := by
  intro x hx y _ hxy
  simp only [bprArcTime_apply]
  have hrpow := Real.rpow_le_rpow (div_nonneg hx hcap.le)
    (div_le_div_of_nonneg_right hxy hcap.le) hn
  exact mul_le_mul_of_nonneg_left (by linarith) ht₀

/-- Convexity of `bprArcTime t₀ cap n` on $[0, \infty)$ for $t_0 \ge 0$, $\mathrm{cap} > 0$, and
$n \ge 1$. -/
theorem convexOn_bprArcTime {t₀ cap n : ℝ} (ht₀ : 0 ≤ t₀) (hcap : 0 < cap) (hn : 1 ≤ n) :
    ConvexOn ℝ (Set.Ici 0) (bprArcTime t₀ cap n) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, bprArcTime_apply]
  have hdiv : (a * x + b * y) / cap = a * (x / cap) + b * (y / cap) := by ring
  have hrpow := (convexOn_rpow hn).2 (div_nonneg hx hcap.le) (div_nonneg hy hcap.le) ha hb hab
  simp only [smul_eq_mul] at hrpow
  rw [hdiv]
  have hmul := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ t₀ * (15 / 100) by positivity)
  linarith [show a * t₀ + b * t₀ = t₀ by rw [← add_mul, hab, one_mul]]

/-- Path travel-cost mapping $C(h) = \Delta^\top c(\Delta h)$ from arc-path incidence matrix
$\Delta \in \mathbb{R}^{A \times P}$ and arc travel-time functions $c$. -/
def trafficPathCost {A P : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ) (c : Fin A → ℝ → ℝ)
    (h : Fin P → ℝ) : Fin P → ℝ :=
  Δᵀ *ᵥ fun a ↦ c a ((Δ *ᵥ h) a)

/-- Explicit formula for `trafficPathCost`. -/
theorem trafficPathCost_def {A P : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ) (c : Fin A → ℝ → ℝ)
    (h : Fin P → ℝ) :
    trafficPathCost Δ c h = Δᵀ *ᵥ fun a ↦ c a ((Δ *ᵥ h) a) := by rfl

@[simp, grind =]
theorem trafficPathCost_apply {A P : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ) (c : Fin A → ℝ → ℝ)
    (h : Fin P → ℝ) :
    trafficPathCost Δ c h = Δᵀ *ᵥ fun a ↦ c a ((Δ *ᵥ h) a) := by rfl

/-- Path-based Wardrop user-equilibrium NCP operator
$F(h, u) = (C(h) - \Omega^\top u,\; \Omega h - d)^\top$ on
`EuclideanSpace ℝ (Fin P ⊕ Fin K)`. -/
def trafficEquilibriumOp {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ)
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) (c : Fin A → ℝ → ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) : EuclideanSpace ℝ (Fin P ⊕ Fin K) :=
  let h : Fin P → ℝ := fun p ↦ x (Sum.inl p)
  let u : Fin K → ℝ := fun k ↦ x (Sum.inr k)
  WithLp.toLp 2 (Sum.elim (trafficPathCost Δ c h - Ωincᵀ *ᵥ u) (Ωinc *ᵥ h - d))

/-- Explicit formula for `trafficEquilibriumOp`. -/
theorem trafficEquilibriumOp_def {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ)
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) (c : Fin A → ℝ → ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) :
    trafficEquilibriumOp Δ Ωinc c d x =
      WithLp.toLp 2 (Sum.elim
        (trafficPathCost Δ c (fun p ↦ x (Sum.inl p)) - Ωincᵀ *ᵥ fun k ↦ x (Sum.inr k))
        (Ωinc *ᵥ (fun p ↦ x (Sum.inl p)) - d)) := by rfl

@[simp, grind =]
theorem trafficEquilibriumOp_inl {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ)
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) (c : Fin A → ℝ → ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) (p : Fin P) :
    trafficEquilibriumOp Δ Ωinc c d x (Sum.inl p) =
      trafficPathCost Δ c (fun q ↦ x (Sum.inl q)) p - (Ωincᵀ *ᵥ fun k ↦ x (Sum.inr k)) p := by
  rfl

@[simp, grind =]
theorem trafficEquilibriumOp_inr {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ)
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) (c : Fin A → ℝ → ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) (k : Fin K) :
    trafficEquilibriumOp Δ Ωinc c d x (Sum.inr k) =
      (Ωinc *ᵥ fun q ↦ x (Sum.inl q)) k - d k := by rfl

/-- Monotonicity of `trafficEquilibriumOp Δ Ωinc c d` on the nonnegative orthant
$\{x \in \mathbb{R}^{P + K} \mid x \ge 0\}$ whenever $\Delta$ has nonnegative entries and each arc
cost function $c_a$ is monotone on $[0, \infty)$. -/
theorem isMonotoneOperatorOn_trafficEquilibriumOp {P K A : ℕ} {Δ : Matrix (Fin A) (Fin P) ℝ}
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) {c : Fin A → ℝ → ℝ} (d : Fin K → ℝ)
    (hΔ : ∀ a p, 0 ≤ Δ a p) (hc : ∀ a, MonotoneOn (c a) (Set.Ici 0)) :
    GameTheory.IsMonotoneOperatorOn {x : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ x i}
      (trafficEquilibriumOp Δ Ωinc c d) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x hx y hy
  set hxP : Fin P → ℝ := fun p ↦ x (Sum.inl p)
  set hyP : Fin P → ℝ := fun p ↦ y (Sum.inl p)
  set uxK : Fin K → ℝ := fun k ↦ x (Sum.inr k)
  set uyK : Fin K → ℝ := fun k ↦ y (Sum.inr k)
  rw [inner_eq_dotProduct, dotProduct, Fintype.sum_sum_type]
  have hsplitP : (∑ p : Fin P, (trafficEquilibriumOp Δ Ωinc c d x -
        trafficEquilibriumOp Δ Ωinc c d y).ofLp (Sum.inl p) * (x - y).ofLp (Sum.inl p)) =
      (trafficPathCost Δ c hxP - trafficPathCost Δ c hyP) ⬝ᵥ (hxP - hyP) -
        (Ωincᵀ *ᵥ (uxK - uyK)) ⬝ᵥ (hxP - hyP) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, PiLp.sub_apply,
      trafficEquilibriumOp_inl]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmul : (Ωincᵀ *ᵥ uxK) p - (Ωincᵀ *ᵥ uyK) p = (Ωincᵀ *ᵥ (uxK - uyK)) p := by
      rw [mulVec_sub, Pi.sub_apply]
    change ((trafficPathCost Δ c hxP p - (Ωincᵀ *ᵥ uxK) p) -
        (trafficPathCost Δ c hyP p - (Ωincᵀ *ᵥ uyK) p)) * (hxP p - hyP p) = _
    rw [← hmul]; ring
  have hsplitK : (∑ k : Fin K, (trafficEquilibriumOp Δ Ωinc c d x -
        trafficEquilibriumOp Δ Ωinc c d y).ofLp (Sum.inr k) * (x - y).ofLp (Sum.inr k)) =
      (Ωinc *ᵥ (hxP - hyP)) ⬝ᵥ (uxK - uyK) := by
    simp only [dotProduct, Pi.sub_apply, PiLp.sub_apply, trafficEquilibriumOp_inr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (Ωinc *ᵥ hxP) k - (Ωinc *ᵥ hyP) k = (Ωinc *ᵥ (hxP - hyP)) k := by
      rw [mulVec_sub, Pi.sub_apply]
    change (((Ωinc *ᵥ hxP) k - d k) - ((Ωinc *ᵥ hyP) k - d k)) * (uxK k - uyK k) = _
    rw [sub_sub_sub_cancel_right, hmul]
  have hsaddle : (Ωincᵀ *ᵥ (uxK - uyK)) ⬝ᵥ (hxP - hyP) =
      (Ωinc *ᵥ (hxP - hyP)) ⬝ᵥ (uxK - uyK) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  rw [hsplitP, hsplitK, hsaddle, sub_add_cancel]
  have hcost : (trafficPathCost Δ c hxP - trafficPathCost Δ c hyP) ⬝ᵥ (hxP - hyP) =
      ∑ a : Fin A, (c a ((Δ *ᵥ hxP) a) - c a ((Δ *ᵥ hyP) a)) *
        ((Δ *ᵥ hxP) a - (Δ *ᵥ hyP) a) := by
    rw [trafficPathCost_apply, trafficPathCost_apply, ← mulVec_sub, mulVec_transpose,
      ← dotProduct_mulVec, mulVec_sub]
    rfl
  rw [hcost]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hfx : 0 ≤ (Δ *ᵥ hxP) a := by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hΔ a p) (hx (Sum.inl p))
  have hfy : 0 ≤ (Δ *ᵥ hyP) a := by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hΔ a p) (hy (Sum.inl p))
  rcases le_total ((Δ *ᵥ hxP) a) ((Δ *ᵥ hyP) a) with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc a hfx hfy hle)) (sub_nonpos.mpr hle)
  · exact mul_nonneg (sub_nonneg.mpr (hc a hfy hfx hge)) (sub_nonneg.mpr hge)

/-- Specialization of `isMonotoneOperatorOn_trafficEquilibriumOp` to Bureau of Public Roads arc
travel-time functions `bprArcTime` when $t_0^a \ge 0$, $\mathrm{cap}_a > 0$, and $n_a \ge 0$. -/
theorem isMonotoneOperatorOn_trafficEquilibriumOp_bpr {P K A : ℕ} {Δ : Matrix (Fin A) (Fin P) ℝ}
    (Ωinc : Matrix (Fin K) (Fin P) ℝ) {t₀ cap n : Fin A → ℝ} (d : Fin K → ℝ)
    (hΔ : ∀ a p, 0 ≤ Δ a p) (ht₀ : ∀ a, 0 ≤ t₀ a) (hcap : ∀ a, 0 < cap a) (hn : ∀ a, 0 ≤ n a) :
    GameTheory.IsMonotoneOperatorOn {x : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ x i}
      (trafficEquilibriumOp Δ Ωinc (fun a ↦ bprArcTime (t₀ a) (cap a) (n a)) d) :=
  isMonotoneOperatorOn_trafficEquilibriumOp Ωinc d hΔ fun a ↦
    monotoneOn_bprArcTime (ht₀ a) (hcap a) (hn a)

/-- Exact equivalence between solutions of the traffic equilibrium nonlinear complementarity
problem $0 \le x \perp F(x) \ge 0$ and Stampacchia variational inequality solutions on the
nonnegative orthant $\{z \in \mathbb{R}^{P + K} \mid z \ge 0\}$. -/
theorem isNCPSolution_trafficEquilibriumOp_iff_isVariationalInequalitySol {P K A : ℕ}
    (Δ : Matrix (Fin A) (Fin P) ℝ) (Ωinc : Matrix (Fin K) (Fin P) ℝ)
    (c : Fin A → ℝ → ℝ) (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) :
    Complementarity.IsNCPSolution
        (fun v ↦ (trafficEquilibriumOp Δ Ωinc c d (WithLp.toLp 2 v)).ofLp) x.ofLp ↔
      GameTheory.IsVariationalInequalitySol
        {z : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ z i}
        (trafficEquilibriumOp Δ Ωinc c d) x := by
  simpa only [WithLp.toLp_ofLp] using Complementarity.isNCPSolution_iff_isVariationalInequalitySol
    (fun v ↦ (trafficEquilibriumOp Δ Ωinc c d (WithLp.toLp 2 v)).ofLp) x

/-- Concrete specialization of `isNCPSolution_trafficEquilibriumOp_iff_isVariationalInequalitySol`
to the Nguyen–Dupuis network dimensions ($P = 25$ paths, $K = 4$ OD pairs, $A = 19$ arcs) as
membership in `lowerLevelSolSet`. -/
theorem isNCPSolution_nguyenDupuis_iff_mem_lowerLevelSolSet
    (Δ : Matrix (Fin 19) (Fin 25) ℝ) (Ωinc : Matrix (Fin 4) (Fin 25) ℝ)
    (c : Fin 19 → ℝ → ℝ) (d : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 25 ⊕ Fin 4)) :
    Complementarity.IsNCPSolution
        (fun v ↦ (trafficEquilibriumOp Δ Ωinc c d (WithLp.toLp 2 v)).ofLp) x.ofLp ↔
      x ∈ lowerLevelSolSet {z : EuclideanSpace ℝ (Fin 25 ⊕ Fin 4) | ∀ i, 0 ≤ z i}
        (trafficEquilibriumOp Δ Ωinc c d) :=
  (isNCPSolution_trafficEquilibriumOp_iff_isVariationalInequalitySol Δ Ωinc c d x).trans
    mem_lowerLevelSolSet_iff.symm

/-- Total aggregated path travel-cost objective
$f(x) = \sum_{p=1}^P [C(h)]_p$ on `EuclideanSpace ℝ (Fin P ⊕ Fin K)`. -/
def trafficTotalCost {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ) (c : Fin A → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) : ℝ :=
  ∑ p : Fin P, trafficPathCost Δ c (fun q ↦ x (Sum.inl q)) p

/-- Explicit formula for `trafficTotalCost`. -/
theorem trafficTotalCost_def {P K A : ℕ} (Δ : Matrix (Fin A) (Fin P) ℝ) (c : Fin A → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin P ⊕ Fin K)) :
    trafficTotalCost Δ c x = ∑ p : Fin P, trafficPathCost Δ c (fun q ↦ x (Sum.inl q)) p := by rfl

/-- Convexity of the upper-level aggregated network travel cost `trafficTotalCost Δ c` on the
nonnegative orthant whenever $\Delta \ge 0$ and each arc cost function $c_a$ is convex on
$[0, \infty)$. -/
theorem convexOn_trafficTotalCost {P K A : ℕ} {Δ : Matrix (Fin A) (Fin P) ℝ} {c : Fin A → ℝ → ℝ}
    (hΔ : ∀ a p, 0 ≤ Δ a p) (hc : ∀ a, ConvexOn ℝ (Set.Ici 0) (c a)) :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ x i} (trafficTotalCost Δ c) := by
  have hK_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ x i} :=
    fun x hx y hy a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  refine ⟨hK_conv, fun x hx y hy u v hu hv huv ↦ ?_⟩
  set fx : Fin A → ℝ := Δ *ᵥ fun q ↦ x (Sum.inl q)
  set fy : Fin A → ℝ := Δ *ᵥ fun q ↦ y (Sum.inl q)
  set fxy : Fin A → ℝ := Δ *ᵥ fun q ↦ (u • x + v • y) (Sum.inl q)
  have hfx_nn : ∀ a, 0 ≤ fx a := fun a ↦ by
    dsimp only [fx]; rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hΔ a q) (hx (Sum.inl q))
  have hfy_nn : ∀ a, 0 ≤ fy a := fun a ↦ by
    dsimp only [fy]; rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hΔ a q) (hy (Sum.inl q))
  have hfxy_eq : ∀ a, fxy a = u * fx a + v * fy a := fun a ↦ by
    have hlin : (fun q : Fin P ↦ (u • x + v • y) (Sum.inl q)) =
        u • (fun q ↦ x (Sum.inl q)) + v • (fun q ↦ y (Sum.inl q)) := rfl
    dsimp only [fxy, fx, fy]
    rw [hlin, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hexpand : ∀ (z : EuclideanSpace ℝ (Fin P ⊕ Fin K)),
      trafficTotalCost Δ c z =
        ∑ p : Fin P, ∑ a : Fin A, Δ a p * c a ((Δ *ᵥ fun q ↦ z (Sum.inl q)) a) := fun z ↦ by
    rw [trafficTotalCost_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [trafficPathCost_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [transpose_apply]
  simp only [smul_eq_mul, hexpand]
  change (∑ p : Fin P, ∑ a : Fin A, Δ a p * c a (fxy a)) ≤
    u * (∑ p : Fin P, ∑ a : Fin A, Δ a p * c a (fx a)) +
      v * (∑ p : Fin P, ∑ a : Fin A, Δ a p * c a (fy a))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [hfxy_eq a]
  have hca := (hc a).2 (hfx_nn a) (hfy_nn a) hu hv huv
  simp only [smul_eq_mul] at hca
  calc Δ a p * c a (u * fx a + v * fy a)
      ≤ Δ a p * (u * c a (fx a) + v * c a (fy a)) := mul_le_mul_of_nonneg_left hca (hΔ a p)
    _ = u * (Δ a p * c a (fx a)) + v * (Δ a p * c a (fy a)) := by ring

/-- Convexity of the Bureau of Public Roads total aggregated network travel cost when
$\Delta \ge 0$, $t_0^a \ge 0$, $\mathrm{cap}_a > 0$, and $n_a \ge 1$ for every arc $a$. -/
theorem convexOn_trafficTotalCost_bpr {P K A : ℕ} {Δ : Matrix (Fin A) (Fin P) ℝ}
    {t₀ cap n : Fin A → ℝ} (hΔ : ∀ a p, 0 ≤ Δ a p) (ht₀ : ∀ a, 0 ≤ t₀ a)
    (hcap : ∀ a, 0 < cap a) (hn : ∀ a, 1 ≤ n a) :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin P ⊕ Fin K) | ∀ i, 0 ≤ x i}
      (trafficTotalCost Δ (fun a ↦ bprArcTime (t₀ a) (cap a) (n a))) :=
  convexOn_trafficTotalCost hΔ fun a ↦ convexOn_bprArcTime (ht₀ a) (hcap a) (hn a)

end Example3Traffic

end Papers.arxiv_2507_16640
