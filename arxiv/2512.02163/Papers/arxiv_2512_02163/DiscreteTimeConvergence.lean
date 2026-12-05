module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02163.ContinuousControl
public import Papers.arxiv_2512_02163.DistributedDecompositions
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Discrete-Time Distributed Implementations and Convergence Analysis

Formalization of Section V ("1-Hop Distributed Discrete-Time Implementations with Delayed
Information") and Appendix Lemma `le:roots-matrix` of Brandon Bao, Jorge Cortés, and Sonia
Martínez, *Distributed Time-Varying Coverage Control via Singular Perturbations*
(`arXiv:2512.02163`), under standard Lean axioms:

1. Discrete-time forward Euler position step `forwardEulerStep` (eq. `(17a)`) and boundary-layer
   control iterations: undelayed $2$-hop update `twoHopFreshSeq` (eqs. `(17b)`, `(19)`),
   all-neighbors-delayed $1$-hop update `allNeighborsDelayedSeq` (eq. `(20)`), and hybrid
   partially delayed $1$-hop updates `hybridDelayedSeq`, `twoMinusOneDelayedSeq`, and
   `twoNeighborsDelayedSeq` (eqs. `(21)`–`(23)`).
2. Extreme real eigenvalues `lambdaMax` and `lambdaMin` of symmetric matrices in
   $\mathbb{R}^{nd \times nd}$, Rayleigh quotient bounds, Euclidean operator norm bounds,
   equilibrium existence/uniqueness (`existsUnique_linear_eq_zero_of_posDef`), and positive
   definiteness of dominant hybrid matrix sums (`posDef_add_of_lambdaMin_gt`,
   `existsUnique_hybrid_eq_zero`).
3. Geometric convergence of the undelayed $2$-hop update `twoHopFreshSeq_tendsto`,
   `twoHopFreshSeq_exists_tendsto`, and `twoHopFreshSeq_leastSquaresGrad_tendsto` for
   $0 < \delta\eta < \frac{1}{2 \lambda_{\max}(A)}$ (Theorem `th:convergence`).
4. Asymptotic convergence of the all-neighbors-delayed update `allNeighborsDelayedSeq_tendsto`,
   `allNeighborsDelayedSeq_exists_tendsto`, and `allNeighborsDelayedSeq_leastSquaresGrad_tendsto`
   for $0 < \delta\eta < \frac{1}{4 \lambda_{\max}(A)}$ via eigenbasis projection and the scalar
   characteristic roots $\frac{1 \pm \sqrt{1 - 4\delta\eta\mu}}{2}$
   (Theorem `th: delayed discretized`).
5. Positive definiteness of $(I - \delta\eta \overline{A}^f)^2 - 2\delta\eta \overline{A}^d$ for
   sufficiently small $\delta\eta > 0$ (`roots_matrix_posDef`, Appendix Lemma `le:roots-matrix`).
6. Asymptotic convergence of the generic hybrid delayed update `hybridDelayedSeq_tendsto` (and
   `hybridDelayedSeq_zero_init_tendsto`, `hybridDelayedSeq_exists_tendsto`,
   `hybridDelayedSeq_shift_tendsto`, together with its instances
   `twoMinusOneDelayedSeq_tendsto`, `twoMinusOneDelayedSeq_zero_init_tendsto`,
   `twoNeighborsDelayedSeq_tendsto`, `twoNeighborsDelayedSeq_zero_init_tendsto`) for
   sufficiently small $\delta\eta > 0$ under diagonal spectral dominance
   $\lambda_{\min}(\overline{A}^f) > \max\{\lambda_{\max}(\overline{A}^d),
   |\lambda_{\min}(\overline{A}^d)|\}$ via a quadratic Lyapunov energy
   $V_\ell = \|e_\ell\|^2 + \frac{1}{2}\|e_\ell - e_{\ell-1}\|^2$ without requiring
   $\overline{A}^f$ and $\overline{A}^d$ to commute (Theorem `th: hybrid discretized`).
7. Concrete Delaunay-splitting convergence theorems `twoMinusOneDelayedSeq_delaunay_tendsto` and
   `twoNeighborsDelayedSeq_delaunay_tendsto` combining `DistributedDecompositions` with eqs.
   `(22)`–`(23)` (see `DiscreteTimeWitnesses` for concrete non-vacuity witnesses).

## Main declarations

* `Papers.arxiv_2512_02163.forwardEulerStep`: slow-timescale forward Euler step (eq. `(17a)`).
* `Papers.arxiv_2512_02163.twoHopFreshSeq`: undelayed $2$-hop iteration (eqs. `(17b)`, `(19)`).
* `Papers.arxiv_2512_02163.allNeighborsDelayedSeq`: all-neighbors-delayed iteration (eq. `(20)`).
* `Papers.arxiv_2512_02163.hybridDelayedSeq`, `Papers.arxiv_2512_02163.twoMinusOneDelayedSeq`,
  `Papers.arxiv_2512_02163.twoNeighborsDelayedSeq`: hybrid partially delayed iterations
  (eqs. `(21)`–`(23)`).
* `Papers.arxiv_2512_02163.lambdaMax`, `Papers.arxiv_2512_02163.lambdaMin`: extreme eigenvalues
  of symmetric joint matrices.
* `Papers.arxiv_2512_02163.existsUnique_linear_eq_zero_of_posDef`,
  `Papers.arxiv_2512_02163.posDef_add_of_lambdaMin_gt`,
  `Papers.arxiv_2512_02163.existsUnique_hybrid_eq_zero`: equilibrium existence/uniqueness and
  positive definiteness of dominant hybrid sums.
* `Papers.arxiv_2512_02163.twoHopFreshSeq_tendsto`,
  `Papers.arxiv_2512_02163.twoHopFreshSeq_exists_tendsto`,
  `Papers.arxiv_2512_02163.twoHopFreshSeq_leastSquaresGrad_tendsto`: convergence of
  `twoHopFreshSeq` (Theorem `th:convergence`).
* `Papers.arxiv_2512_02163.allNeighborsDelayedSeq_tendsto`,
  `Papers.arxiv_2512_02163.allNeighborsDelayedSeq_exists_tendsto`,
  `Papers.arxiv_2512_02163.allNeighborsDelayedSeq_leastSquaresGrad_tendsto`: convergence of
  `allNeighborsDelayedSeq` (Theorem `th: delayed discretized`).
* `Papers.arxiv_2512_02163.roots_matrix_posDef`: positive definiteness of
  $(I - \delta\eta \overline{A}^f)^2 - 2\delta\eta \overline{A}^d$ (Lemma `le:roots-matrix`).
* `Papers.arxiv_2512_02163.hybridDelayedSeq_tendsto`,
  `Papers.arxiv_2512_02163.hybridDelayedSeq_zero_init_tendsto`,
  `Papers.arxiv_2512_02163.hybridDelayedSeq_exists_tendsto`,
  `Papers.arxiv_2512_02163.hybridDelayedSeq_shift_tendsto`,
  `Papers.arxiv_2512_02163.twoMinusOneDelayedSeq_delaunay_tendsto`,
  `Papers.arxiv_2512_02163.twoNeighborsDelayedSeq_delaunay_tendsto`: convergence of hybrid
  partially delayed updates and Delaunay splitting instantiations
  (Theorem `th: hybrid discretized`).

## Source correspondence

* `arxiv.tex`:
  - Eq. `(17a)`: `forwardEulerStep`.
  - Eqs. `(17b)`, `(18)`, and `(19)`: `twoHopFreshSeq`, `twoHopFreshSeq_succ_eq_leastSquaresGrad`.
  - Theorem `th:convergence` (lines 828–833): `twoHopFreshSeq_norm_sub_le`,
    `twoHopFreshSeq_tendsto`, `twoHopFreshSeq_exists_tendsto`,
    `twoHopFreshSeq_leastSquaresGrad_tendsto`.
  - Eq. `(20)`: `allNeighborsDelayedSeq`.
  - Theorem `th: delayed discretized` (lines 867–902): `allNeighborsDelayedSeq_tendsto`,
    `allNeighborsDelayedSeq_zero_init_tendsto`, `allNeighborsDelayedSeq_exists_tendsto`,
    `allNeighborsDelayedSeq_leastSquaresGrad_tendsto`.
  - Eqs. `(21)`, `(22)`, and `(23)`: `hybridDelayedSeq`, `twoMinusOneDelayedSeq`,
    `twoNeighborsDelayedSeq`.
  - Theorem `th: hybrid discretized` (lines 1027–1216): `hybridDelayedSeq_tendsto`,
    `hybridDelayedSeq_zero_init_tendsto`, `hybridDelayedSeq_exists_tendsto`,
    `hybridDelayedSeq_shift_tendsto`, `twoMinusOneDelayedSeq_tendsto`,
    `twoMinusOneDelayedSeq_zero_init_tendsto`, `twoNeighborsDelayedSeq_tendsto`,
    `twoNeighborsDelayedSeq_zero_init_tendsto`, `twoMinusOneDelayedSeq_delaunay_tendsto`,
    `twoNeighborsDelayedSeq_delaunay_tendsto`.
  - Appendix Lemma `le:roots-matrix` (lines 1349–1375): `roots_matrix_posDef`.

## Formalization notes

None.
-/

public section

open Filter Matrix
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section DiscreteUpdates

variable {d n : ℕ}

/-- Forward Euler discretization step $p^{k+1} = p^k + \delta t \, u^k$ for the slow position
dynamics (eq. `(17a)`). -/
def forwardEulerStep (δt : ℝ) (p u : JointState d n) : JointState d n :=
  p + δt • u

@[simp]
theorem forwardEulerStep_apply (δt : ℝ) (p u : JointState d n) :
    forwardEulerStep δt p u = p + δt • u := by
  simp [forwardEulerStep]

/-- Undelayed $2$-hop gradient-descent sequence $u_{\ell+1} = u_\ell - \delta\eta (A u_\ell + b)$
for the boundary-layer dynamics (eqs. `(17b)` and `(19)`). -/
noncomputable def twoHopFreshSeq (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ : JointState d n) : ℕ → JointState d n
  | 0 => u₀
  | ℓ + 1 =>
      twoHopFreshSeq A b δη u₀ ℓ - δη • (A.toEuclideanLin (twoHopFreshSeq A b δη u₀ ℓ) + b)

@[simp]
theorem twoHopFreshSeq_zero (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ : JointState d n) :
    twoHopFreshSeq A b δη u₀ 0 = u₀ := by
  simp [twoHopFreshSeq]

@[simp]
theorem twoHopFreshSeq_succ (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ : JointState d n) (ℓ : ℕ) :
    twoHopFreshSeq A b δη u₀ (ℓ + 1) =
      twoHopFreshSeq A b δη u₀ ℓ - δη • (A.toEuclideanLin (twoHopFreshSeq A b δη u₀ ℓ) + b) := by
  simp [twoHopFreshSeq]

/-- When $A = M^\top M$ and $b = -M^\top r$, each step of `twoHopFreshSeq` coincides with the
exact gradient-descent step $u_{\ell+1} = u_\ell - \delta\eta \nabla F(u_\ell)$
(eqs. `(17b)` and `(18)`). -/
theorem twoHopFreshSeq_succ_eq_leastSquaresGrad (M : JointMatrix d n) (r : JointState d n)
    (δη : ℝ) (u₀ : JointState d n) (ℓ : ℕ) :
    twoHopFreshSeq (Mᵀ * M) (-Mᵀ.toEuclideanLin r) δη u₀ (ℓ + 1) =
      twoHopFreshSeq (Mᵀ * M) (-Mᵀ.toEuclideanLin r) δη u₀ ℓ -
        δη • leastSquaresGrad M r (twoHopFreshSeq (Mᵀ * M) (-Mᵀ.toEuclideanLin r) δη u₀ ℓ) := by
  rw [twoHopFreshSeq_succ, leastSquaresGrad_eq_transpose_mul_sub, map_sub,
    Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Fin n × Fin d) ℝ).toBasis),
    LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  module

/-- All-neighbors-delayed $1$-hop discrete-time update
$u_{\ell+1} = u_\ell - \delta\eta (A u_{\ell-1} + b)$ (eq. `(20)`). -/
noncomputable def allNeighborsDelayedSeq (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) : ℕ → JointState d n
  | 0 => u₀
  | 1 => u₁
  | ℓ + 2 =>
      allNeighborsDelayedSeq A b δη u₀ u₁ (ℓ + 1) -
        δη • (A.toEuclideanLin (allNeighborsDelayedSeq A b δη u₀ u₁ ℓ) + b)

@[simp]
theorem allNeighborsDelayedSeq_zero (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) :
    allNeighborsDelayedSeq A b δη u₀ u₁ 0 = u₀ := by
  simp [allNeighborsDelayedSeq]

@[simp]
theorem allNeighborsDelayedSeq_one (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) :
    allNeighborsDelayedSeq A b δη u₀ u₁ 1 = u₁ := by
  simp [allNeighborsDelayedSeq]

@[simp]
theorem allNeighborsDelayedSeq_add_two (A : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) (ℓ : ℕ) :
    allNeighborsDelayedSeq A b δη u₀ u₁ (ℓ + 2) =
      allNeighborsDelayedSeq A b δη u₀ u₁ (ℓ + 1) -
        δη • (A.toEuclideanLin (allNeighborsDelayedSeq A b δη u₀ u₁ ℓ) + b) := by
  simp [allNeighborsDelayedSeq]

/-- Generic partially delayed $1$-hop discrete-time update
$u_{\ell+1} = u_\ell - \delta\eta (\overline{A}^f u_\ell + \overline{A}^d u_{\ell-1} + b)$
(eq. `(21)`). -/
noncomputable def hybridDelayedSeq (Af Ad : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) : ℕ → JointState d n
  | 0 => u₀
  | 1 => u₁
  | ℓ + 2 =>
      hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 1) -
        δη • (Af.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 1)) +
          Ad.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ ℓ) + b)

@[simp]
theorem hybridDelayedSeq_zero (Af Ad : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) :
    hybridDelayedSeq Af Ad b δη u₀ u₁ 0 = u₀ := by
  simp [hybridDelayedSeq]

@[simp]
theorem hybridDelayedSeq_one (Af Ad : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) :
    hybridDelayedSeq Af Ad b δη u₀ u₁ 1 = u₁ := by
  simp [hybridDelayedSeq]

@[simp]
theorem hybridDelayedSeq_add_two (Af Ad : JointMatrix d n) (b : JointState d n) (δη : ℝ)
    (u₀ u₁ : JointState d n) (ℓ : ℕ) :
    hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 2) =
      hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 1) -
        δη • (Af.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 1)) +
          Ad.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ ℓ) + b) := by
  simp [hybridDelayedSeq]

/-- The $2 \setminus 1$-neighbors-delayed discrete-time update (eq. `(22)`). -/
noncomputable abbrev twoMinusOneDelayedSeq (Acf Acd : JointMatrix d n) (b : JointState d n)
    (δη : ℝ) (u₀ u₁ : JointState d n) : ℕ → JointState d n :=
  hybridDelayedSeq Acf Acd b δη u₀ u₁

/-- The $2$-neighbors-delayed discrete-time update (eq. `(23)`). -/
noncomputable abbrev twoNeighborsDelayedSeq (Aff Afd : JointMatrix d n) (b : JointState d n)
    (δη : ℝ) (u₀ u₁ : JointState d n) : ℕ → JointState d n :=
  hybridDelayedSeq Aff Afd b δη u₀ u₁

end DiscreteUpdates

section SpectralBounds

variable {d n : ℕ}

/-- Maximum real eigenvalue $\lambda_{\max}(A)$ of a symmetric matrix
$A \in \mathbb{R}^{nd \times nd}$. -/
noncomputable def lambdaMax [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Minimum real eigenvalue $\lambda_{\min}(A)$ of a symmetric matrix
$A \in \mathbb{R}^{nd \times nd}$. -/
noncomputable def lambdaMin [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Every eigenvalue of a symmetric matrix is at most `lambdaMax`. -/
theorem eigenvalues_le_lambdaMax [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian)
    (k : Fin n × Fin d) :
    hA.eigenvalues k ≤ lambdaMax hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ k)

/-- `lambdaMin` is at most every eigenvalue of a symmetric matrix. -/
theorem lambdaMin_le_eigenvalues [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian)
    (k : Fin n × Fin d) :
    lambdaMin hA ≤ hA.eigenvalues k :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ k)

/-- `lambdaMax` is at most `c` when every eigenvalue is at most `c`. -/
theorem lambdaMax_le [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ k : Fin n × Fin d, hA.eigenvalues k ≤ c) :
    lambdaMax hA ≤ c :=
  Finset.sup'_le _ _ fun k _ ↦ hc k

/-- `c` is at most `lambdaMin` when `c` is at most every eigenvalue. -/
theorem le_lambdaMin [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ k : Fin n × Fin d, c ≤ hA.eigenvalues k) :
    c ≤ lambdaMin hA :=
  Finset.le_inf' _ _ fun k _ ↦ hc k

/-- `lambdaMin` never exceeds `lambdaMax`. -/
theorem lambdaMin_le_lambdaMax [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian) :
    lambdaMin hA ≤ lambdaMax hA := by
  obtain ⟨k⟩ := (inferInstance : Nonempty (Fin n × Fin d))
  exact (lambdaMin_le_eigenvalues hA k).trans (eigenvalues_le_lambdaMax hA k)

/-- Every symmetric positive definite matrix has strictly positive `lambdaMin`. -/
theorem lambdaMin_pos_of_posDef [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef) :
    0 < lambdaMin hA.1 := by
  rw [lambdaMin, Finset.lt_inf'_iff]
  intro k _
  exact hA.eigenvalues_pos k

/-- Every symmetric positive definite matrix has strictly positive `lambdaMax`. -/
theorem lambdaMax_pos_of_posDef [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef) :
    0 < lambdaMax hA.1 :=
  lt_of_lt_of_le (lambdaMin_pos_of_posDef hA) (lambdaMin_le_lambdaMax hA.1)

private lemma norm_sq_eq_sum_repr {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, (b.repr x k) ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma repr_sum_smul_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ) (j : ι) :
    b.repr (∑ k, c k • b k) j = c j := by
  classical
  rw [map_sum]
  simp only [map_smul, b.repr_self, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma toEuclideanLin_eigenvectorBasis_apply {A : JointMatrix d n} (hA : A.IsHermitian)
    (x : JointState d n) :
    A.toEuclideanLin x =
      ∑ k, (hA.eigenvalues k * hA.eigenvectorBasis.repr x k) • hA.eigenvectorBasis k := by
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hA.toEuclideanLin_eigenvectorBasis k, RCLike.ofReal_real_eq_id, id_eq,
    smul_smul, mul_comm]

private lemma inner_toEuclideanLin_self_eq_sum {A : JointMatrix d n} (hA : A.IsHermitian)
    (x : JointState d n) :
    ⟪A.toEuclideanLin x, x⟫ =
      ∑ k, hA.eigenvalues k * (hA.eigenvectorBasis.repr x k) ^ 2 := by
  rw [real_inner_comm]
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr x]
  simpa [Real.norm_eq_abs, sq_abs] using
    hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun k ↦ hA.eigenvectorBasis.repr x k)

/-- Lower Rayleigh quotient bound $\lambda_{\min}(A) \|x\|^2 \le \langle A x, x \rangle$ for any
symmetric matrix $A$. -/
theorem le_inner_toEuclideanLin_self [NeZero d] [NeZero n] {A : JointMatrix d n}
    (hA : A.IsHermitian) (x : JointState d n) :
    lambdaMin hA * ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫ := by
  rw [inner_toEuclideanLin_self_eq_sum hA x, norm_sq_eq_sum_repr hA.eigenvectorBasis x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues hA k) (sq_nonneg _)

/-- Upper Rayleigh quotient bound $\langle A x, x \rangle \le \lambda_{\max}(A) \|x\|^2$ for any
symmetric matrix $A$. -/
theorem inner_toEuclideanLin_self_le [NeZero d] [NeZero n] {A : JointMatrix d n}
    (hA : A.IsHermitian) (x : JointState d n) :
    ⟪A.toEuclideanLin x, x⟫ ≤ lambdaMax hA * ‖x‖ ^ 2 := by
  rw [inner_toEuclideanLin_self_eq_sum hA x, norm_sq_eq_sum_repr hA.eigenvectorBasis x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hA k) (sq_nonneg _)

/-- Euclidean operator norm bound
$\|A x\| \le \max\{|\lambda_{\max}(A)|, |\lambda_{\min}(A)|\} \|x\|$ for any symmetric
matrix $A$. -/
theorem norm_toEuclideanLin_le [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.IsHermitian)
    (x : JointState d n) :
    ‖A.toEuclideanLin x‖ ≤ max |lambdaMax hA| |lambdaMin hA| * ‖x‖ := by
  set b := hA.eigenvectorBasis
  set M := max |lambdaMax hA| |lambdaMin hA|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_repr b (A.toEuclideanLin x), mul_pow, norm_sq_eq_sum_repr b x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hrepr : b.repr (A.toEuclideanLin x) k = hA.eigenvalues k * b.repr x k := by
      rw [toEuclideanLin_eigenvectorBasis_apply hA x, repr_sum_smul_apply]
    rw [hrepr, mul_pow]
    have habs : |hA.eigenvalues k| ≤ M := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -M ≤ -|lambdaMin hA| := neg_le_neg (le_max_right _ _)
        have h2 : -|lambdaMin hA| ≤ lambdaMin hA := neg_abs_le _
        linarith [lambdaMin_le_eigenvalues hA k]
      · have h1 : lambdaMax hA ≤ |lambdaMax hA| := le_abs_self _
        have h2 : |lambdaMax hA| ≤ M := le_max_left _ _
        linarith [eigenvalues_le_lambdaMax hA k]
    have heig_sq : (hA.eigenvalues k) ^ 2 ≤ M ^ 2 := by
      have : |hA.eigenvalues k| ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using this
    exact mul_le_mul_of_nonneg_right heig_sq (sq_nonneg _)
  have hnonneg : 0 ≤ M * ‖x‖ := mul_nonneg hM_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (A.toEuclideanLin x)]

end SpectralBounds

section EquilibriumUniqueness

variable {d n : ℕ}

private lemma mul_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun m ℝ).toBasis), LinearMap.comp_apply]

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (x : m → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪M.toEuclideanLin (WithLp.toLp 2 x), WithLp.toLp 2 x⟫ := by
  have hlin : M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  rw [hlin]
  simp [PiLp.inner_apply, dotProduct]

/-- Any symmetric positive definite matrix $A \succ 0$ determines a unique equilibrium $u_*$
solving $A u_* + b = 0$. -/
theorem existsUnique_linear_eq_zero_of_posDef {A : JointMatrix d n}
    (hA : A.PosDef) (b : JointState d n) :
    ∃! u_star : JointState d n, A.toEuclideanLin u_star + b = 0 := by
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨-A⁻¹.toEuclideanLin b, ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [map_neg, ← mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv A hA_unit,
      one_toEuclideanLin_apply, neg_add_cancel]
  · have hAu : A.toEuclideanLin u = -b := eq_neg_of_add_eq_zero_left hu
    calc u = (1 : JointMatrix d n).toEuclideanLin u := (one_toEuclideanLin_apply u).symm
      _ = (A⁻¹ * A).toEuclideanLin u := by rw [Matrix.nonsing_inv_mul A hA_unit]
      _ = A⁻¹.toEuclideanLin (A.toEuclideanLin u) := mul_toEuclideanLin_apply A⁻¹ A u
      _ = A⁻¹.toEuclideanLin (-b) := by rw [hAu]
      _ = -A⁻¹.toEuclideanLin b := map_neg _ b

/-- Under spectral dominance $\lambda_{\min}(\overline{A}^f) >
\max\{\lambda_{\max}(\overline{A}^d), |\lambda_{\min}(\overline{A}^d)|\}$, the hybrid matrix sum
$\overline{A}^f + \overline{A}^d$ is symmetric positive definite. -/
theorem posDef_add_of_lambdaMin_gt [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|) :
    (Af + Ad).PosDef := by
  have hAdH : Ad.IsHermitian := isHermitian_iff_isSymm.mpr hAd
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hAf.1.add hAdH, fun x hx ↦ ?_⟩
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
  set y : JointState d n := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun hy ↦ hx (congrArg WithLp.ofLp hy)
  have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_ne)
  set ν : ℝ := max (lambdaMax hAdH) |lambdaMin hAdH|
  have hinner_Af : lambdaMin hAf.1 * ‖y‖ ^ 2 ≤ ⟪Af.toEuclideanLin y, y⟫ :=
    le_inner_toEuclideanLin_self hAf.1 y
  have hinner_Ad : -ν * ‖y‖ ^ 2 ≤ ⟪Ad.toEuclideanLin y, y⟫ := by
    have h1 := le_inner_toEuclideanLin_self hAdH y
    have h2 : -ν ≤ lambdaMin hAdH := by
      have : |lambdaMin hAdH| ≤ ν := le_max_right _ _
      linarith [neg_abs_le (lambdaMin hAdH)]
    nlinarith [sq_nonneg ‖y‖]
  have hsum : ⟪(Af + Ad).toEuclideanLin y, y⟫ =
      ⟪Af.toEuclideanLin y, y⟫ + ⟪Ad.toEuclideanLin y, y⟫ := by
    rw [Matrix.toEuclideanLin.map_add, LinearMap.add_apply, inner_add_left]
  rw [hsum]
  have hpos : 0 < (lambdaMin hAf.1 - ν) * ‖y‖ ^ 2 := mul_pos (sub_pos.mpr hdom) hy_sq_pos
  linarith

/-- Under spectral dominance, the hybrid sum equation
$(\overline{A}^f + \overline{A}^d) u_* + b = 0$ has a unique solution $u_*$. -/
theorem existsUnique_hybrid_eq_zero [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|)
    (b : JointState d n) :
    ∃! u_star : JointState d n, (Af + Ad).toEuclideanLin u_star + b = 0 :=
  existsUnique_linear_eq_zero_of_posDef (posDef_add_of_lambdaMin_gt hAf hAd hdom) b

end EquilibriumUniqueness

section TwoHopFreshConvergence

variable {d n : ℕ}

/-- Explicit geometric contraction bound for the undelayed $2$-hop update `twoHopFreshSeq` when
$0 < \delta\eta < \frac{1}{2 \lambda_{\max}(A)}$ (Theorem `th:convergence`). -/
theorem twoHopFreshSeq_norm_sub_le [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef)
    {b u_star : JointState d n} (hu_star : A.toEuclideanLin u_star + b = 0)
    {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (2 * lambdaMax hA.1)))
    (u₀ : JointState d n) (ℓ : ℕ) :
    ‖twoHopFreshSeq A b δη u₀ ℓ - u_star‖ ≤
      (1 - δη * lambdaMin hA.1) ^ ℓ * ‖u₀ - u_star‖ := by
  have hlmax : 0 < lambdaMax hA.1 := lambdaMax_pos_of_posDef hA
  have hlmin : 0 < lambdaMin hA.1 := lambdaMin_pos_of_posDef hA
  have hδη_pos : 0 < δη := hstep.1
  have hδη_lt : δη * lambdaMax hA.1 < 1 / 2 := by
    have h1 := (lt_div_iff₀ (by positivity)).mp hstep.2
    linarith
  set ρ : ℝ := 1 - δη * lambdaMin hA.1
  have hρ_nonneg : 0 ≤ ρ := by
    have hle : δη * lambdaMin hA.1 ≤ δη * lambdaMax hA.1 :=
      mul_le_mul_of_nonneg_left (lambdaMin_le_lambdaMax hA.1) hδη_pos.le
    dsimp [ρ]
    linarith
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      set e := twoHopFreshSeq A b δη u₀ ℓ - u_star
      set eigB := hA.1.eigenvectorBasis
      have hb : b = -A.toEuclideanLin u_star := eq_neg_of_add_eq_zero_right hu_star
      have herr : twoHopFreshSeq A b δη u₀ (ℓ + 1) - u_star = e - δη • A.toEuclideanLin e := by
        simp only [twoHopFreshSeq_succ, hb, e]
        rw [map_sub]
        module
      have hstep_sq : ‖e - δη • A.toEuclideanLin e‖ ^ 2 ≤ (ρ * ‖e‖) ^ 2 := by
        rw [norm_sq_eq_sum_repr eigB (e - δη • A.toEuclideanLin e), mul_pow,
          norm_sq_eq_sum_repr eigB e, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hrepr : eigB.repr (e - δη • A.toEuclideanLin e) k =
            (1 - δη * hA.1.eigenvalues k) * eigB.repr e k := by
          rw [map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, toEuclideanLin_eigenvectorBasis_apply hA.1 e, repr_sum_smul_apply]
          ring
        rw [hrepr, mul_pow]
        have hk_lo : 0 ≤ 1 - δη * hA.1.eigenvalues k := by
          have : δη * hA.1.eigenvalues k ≤ δη * lambdaMax hA.1 :=
            mul_le_mul_of_nonneg_left (eigenvalues_le_lambdaMax hA.1 k) hδη_pos.le
          linarith
        have hk_hi : 1 - δη * hA.1.eigenvalues k ≤ ρ := by
          have : δη * lambdaMin hA.1 ≤ δη * hA.1.eigenvalues k :=
            mul_le_mul_of_nonneg_left (lambdaMin_le_eigenvalues hA.1 k) hδη_pos.le
          dsimp [ρ]
          linarith
        have hsq_le : (1 - δη * hA.1.eigenvalues k) ^ 2 ≤ ρ ^ 2 :=
          pow_le_pow_left₀ hk_lo hk_hi 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      have hstep_norm : ‖e - δη • A.toEuclideanLin e‖ ≤ ρ * ‖e‖ := by
        have : 0 ≤ ρ * ‖e‖ := mul_nonneg hρ_nonneg (norm_nonneg e)
        nlinarith [norm_nonneg (e - δη • A.toEuclideanLin e)]
      calc ‖twoHopFreshSeq A b δη u₀ (ℓ + 1) - u_star‖
        _ = ‖e - δη • A.toEuclideanLin e‖ := by rw [herr]
        _ ≤ ρ * ‖e‖ := hstep_norm
        _ ≤ ρ * (ρ ^ ℓ * ‖u₀ - u_star‖) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (ℓ + 1) * ‖u₀ - u_star‖ := by rw [pow_succ']; ring

/-- Asymptotic convergence of the undelayed $2$-hop update `twoHopFreshSeq` to the unique
equilibrium $u_*$ for $0 < \delta\eta < \frac{1}{2 \lambda_{\max}(A)}$
(Theorem `th:convergence`). -/
theorem twoHopFreshSeq_tendsto [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef)
    {b u_star : JointState d n} (hu_star : A.toEuclideanLin u_star + b = 0)
    {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (2 * lambdaMax hA.1)))
    (u₀ : JointState d n) :
    Tendsto (twoHopFreshSeq A b δη u₀) atTop (𝓝 u_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlmax : 0 < lambdaMax hA.1 := lambdaMax_pos_of_posDef hA
  have hlmin : 0 < lambdaMin hA.1 := lambdaMin_pos_of_posDef hA
  have hδη_pos : 0 < δη := hstep.1
  have hδη_lt : δη * lambdaMax hA.1 < 1 / 2 := by
    have h1 := (lt_div_iff₀ (by positivity)).mp hstep.2
    linarith
  set ρ : ℝ := 1 - δη * lambdaMin hA.1
  have hρ_nonneg : 0 ≤ ρ := by
    have : δη * lambdaMin hA.1 ≤ δη * lambdaMax hA.1 :=
      mul_le_mul_of_nonneg_left (lambdaMin_le_lambdaMax hA.1) hδη_pos.le
    dsimp [ρ]
    linarith
  have hρ_lt_one : ρ < 1 := by
    have : 0 < δη * lambdaMin hA.1 := mul_pos hδη_pos hlmin
    dsimp [ρ]
    linarith
  have hlim : Tendsto (fun ℓ : ℕ ↦ ρ ^ ℓ * ‖u₀ - u_star‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const
      ‖u₀ - u_star‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) (twoHopFreshSeq_norm_sub_le hA hu_star hstep u₀)

/-- Existential-equilibrium convergence of `twoHopFreshSeq` (eq. `(19)`): whenever $A \succ 0$
and $0 < \delta\eta < \frac{1}{2 \lambda_{\max}(A)}$, there is a unique $u_*$ satisfying
$A u_* + b = 0$ and `twoHopFreshSeq` converges to $u_*$ for every initial state $u_0$. -/
theorem twoHopFreshSeq_exists_tendsto [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef)
    (b : JointState d n) {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (2 * lambdaMax hA.1))) :
    ∃! u_star : JointState d n,
      A.toEuclideanLin u_star + b = 0 ∧
      ∀ u₀ : JointState d n, Tendsto (twoHopFreshSeq A b δη u₀) atTop (𝓝 u_star) := by
  obtain ⟨u_star, hu_eq, hu_uniq⟩ := existsUnique_linear_eq_zero_of_posDef hA b
  exact ⟨u_star, ⟨hu_eq, fun u₀ ↦ twoHopFreshSeq_tendsto hA hu_eq hstep u₀⟩,
    fun v hv ↦ hu_uniq v hv.1⟩

/-- Convergence of the undelayed $2$-hop update `twoHopFreshSeq` (eqs. `(17b)` and `(19)`) for
the least-squares normal equations $A = M^\top M$, $b = -M^\top r$ to $u_* = M^{-1} r$. -/
theorem twoHopFreshSeq_leastSquaresGrad_tendsto [NeZero d] [NeZero n] {M : JointMatrix d n}
    (hM : IsUnit M.det) (r : JointState d n) {δη : ℝ}
    (hstep : δη ∈ Set.Ioo 0 (1 / (2 * lambdaMax (posDef_transpose_mul_self_of_isUnit hM).1)))
    (u₀ : JointState d n) :
    Tendsto (twoHopFreshSeq (Mᵀ * M) (-Mᵀ.toEuclideanLin r) δη u₀) atTop
      (𝓝 (M⁻¹.toEuclideanLin r)) := by
  have hu_star :
      (Mᵀ * M).toEuclideanLin (M⁻¹.toEuclideanLin r) + (-Mᵀ.toEuclideanLin r) = 0 := by
    rw [← sub_eq_add_neg, ← leastSquaresGrad_def]
    exact (leastSquaresGrad_eq_zero_iff hM r (M⁻¹.toEuclideanLin r)).mpr rfl
  exact twoHopFreshSeq_tendsto (posDef_transpose_mul_self_of_isUnit hM) hu_star hstep u₀

end TwoHopFreshConvergence

section AllNeighborsDelayedConvergence

variable {d n : ℕ}

private lemma scalar_twoTerm_tendsto_zero {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 4)
    {w : ℕ → ℝ} (hw : ∀ ℓ : ℕ, w (ℓ + 2) = w (ℓ + 1) - β * w ℓ) :
    Tendsto w atTop (𝓝 0) := by
  have hdisc_pos : 0 < 1 - 4 * β := by linarith
  have hdisc_lt : 1 - 4 * β < 1 := by linarith
  set Δ : ℝ := Real.sqrt (1 - 4 * β)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_lt_one : Δ < 1 := by
    simpa [Δ] using Real.sqrt_lt_sqrt hdisc_pos.le hdisc_lt
  have hΔ_sq : Δ ^ 2 = 1 - 4 * β := Real.sq_sqrt hdisc_pos.le
  set r₁ : ℝ := (1 + Δ) / 2
  set r₂ : ℝ := (1 - Δ) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith
  have hr₁_eq : r₁ ^ 2 = r₁ - β := by
    dsimp [r₁]
    nlinarith [hΔ_sq]
  have hr₂_eq : r₂ ^ 2 = r₂ - β := by
    dsimp [r₂]
    nlinarith [hΔ_sq]
  set c₁ : ℝ := (w 1 - r₂ * w 0) / Δ
  set c₂ : ℝ := (r₁ * w 0 - w 1) / Δ
  have hclosed : ∀ ℓ : ℕ, w ℓ = c₁ * r₁ ^ ℓ + c₂ * r₂ ^ ℓ := by
    intro ℓ
    induction ℓ using Nat.twoStepInduction with
    | zero =>
        simp only [pow_zero, mul_one]
        dsimp [c₁, c₂, r₁, r₂]
        field_simp [hΔ_pos.ne']
        ring
    | one =>
        simp only [pow_one]
        dsimp [c₁, c₂, r₁, r₂]
        field_simp [hΔ_pos.ne']
        ring
    | more ℓ ih0 ih1 =>
        rw [hw ℓ, ih1, ih0]
        have hp₁ : r₁ ^ (ℓ + 2) = r₁ ^ (ℓ + 1) - β * r₁ ^ ℓ := by
          calc r₁ ^ (ℓ + 2) = r₁ ^ ℓ * r₁ ^ 2 := by ring
            _ = r₁ ^ ℓ * (r₁ - β) := by rw [hr₁_eq]
            _ = r₁ ^ (ℓ + 1) - β * r₁ ^ ℓ := by ring
        have hp₂ : r₂ ^ (ℓ + 2) = r₂ ^ (ℓ + 1) - β * r₂ ^ ℓ := by
          calc r₂ ^ (ℓ + 2) = r₂ ^ ℓ * r₂ ^ 2 := by ring
            _ = r₂ ^ ℓ * (r₂ - β) := by rw [hr₂_eq]
            _ = r₂ ^ (ℓ + 1) - β * r₂ ^ ℓ := by ring
        rw [hp₁, hp₂]
        ring
  have hlim₁ : Tendsto (fun ℓ : ℕ ↦ c₁ * r₁ ^ ℓ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_pos.le hr₁_lt).const_mul c₁
  have hlim₂ : Tendsto (fun ℓ : ℕ ↦ c₂ * r₂ ^ ℓ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₂_pos.le hr₂_lt).const_mul c₂
  have hsum : Tendsto (fun ℓ : ℕ ↦ c₁ * r₁ ^ ℓ + c₂ * r₂ ^ ℓ) atTop (𝓝 (0 + 0)) :=
    hlim₁.add hlim₂
  rw [add_zero] at hsum
  exact hsum.congr fun ℓ ↦ (hclosed ℓ).symm

private lemma tendsto_finset_sum_zero {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun ℓ : ℕ ↦ ∑ i ∈ s, f i ℓ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using ha'.add hs'

/-- Asymptotic convergence of the all-neighbors-delayed update `allNeighborsDelayedSeq` to $u_*$
for $0 < \delta\eta < \frac{1}{4 \lambda_{\max}(A)}$ (Theorem `th: delayed discretized`). -/
theorem allNeighborsDelayedSeq_tendsto [NeZero d] [NeZero n] {A : JointMatrix d n} (hA : A.PosDef)
    {b u_star : JointState d n} (hu_star : A.toEuclideanLin u_star + b = 0)
    {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (4 * lambdaMax hA.1)))
    (u₀ u₁ : JointState d n) :
    Tendsto (allNeighborsDelayedSeq A b δη u₀ u₁) atTop (𝓝 u_star) := by
  have hlmax : 0 < lambdaMax hA.1 := lambdaMax_pos_of_posDef hA
  have hδη_pos : 0 < δη := hstep.1
  have hδη_lt : δη * lambdaMax hA.1 < 1 / 4 := by
    have h1 := (lt_div_iff₀ (by positivity)).mp hstep.2
    linarith
  have hb : b = -A.toEuclideanLin u_star := eq_neg_of_add_eq_zero_right hu_star
  let e : ℕ → JointState d n := fun ℓ ↦ allNeighborsDelayedSeq A b δη u₀ u₁ ℓ - u_star
  have herr : ∀ ℓ : ℕ, e (ℓ + 2) = e (ℓ + 1) - δη • A.toEuclideanLin (e ℓ) := by
    intro ℓ
    simp only [e, allNeighborsDelayedSeq_add_two, hb, map_sub]
    module
  set eigB := hA.1.eigenvectorBasis
  have hcoord : ∀ k : Fin n × Fin d,
      Tendsto (fun ℓ : ℕ ↦ eigB.repr (e ℓ) k) atTop (𝓝 0) := by
    intro k
    have hk_pos : 0 < hA.1.eigenvalues k := hA.eigenvalues_pos k
    have hβ_pos : 0 < δη * hA.1.eigenvalues k := mul_pos hδη_pos hk_pos
    have hβ_lt : δη * hA.1.eigenvalues k < 1 / 4 := by
      have : δη * hA.1.eigenvalues k ≤ δη * lambdaMax hA.1 :=
        mul_le_mul_of_nonneg_left (eigenvalues_le_lambdaMax hA.1 k) hδη_pos.le
      linarith
    refine scalar_twoTerm_tendsto_zero hβ_pos hβ_lt fun ℓ ↦ ?_
    rw [herr ℓ, map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, toEuclideanLin_eigenvectorBasis_apply hA.1 (e ℓ), repr_sum_smul_apply]
    ring
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    have hsum : Tendsto (fun ℓ : ℕ ↦ ∑ k : Fin n × Fin d, eigB.repr (e ℓ) k • eigB k)
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun k _ ↦ by
        simpa using (hcoord k).smul_const (eigB k)
    exact hsum.congr fun ℓ ↦ eigB.sum_repr (e ℓ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [e] using he_tendsto.norm

/-- Special case of `allNeighborsDelayedSeq_tendsto` starting from the zero initial controls
$u_0 = u_1 = 0$ (eq. `(20)`). -/
theorem allNeighborsDelayedSeq_zero_init_tendsto [NeZero d] [NeZero n] {A : JointMatrix d n}
    (hA : A.PosDef) {b u_star : JointState d n} (hu_star : A.toEuclideanLin u_star + b = 0)
    {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (4 * lambdaMax hA.1))) :
    Tendsto (allNeighborsDelayedSeq A b δη 0 0) atTop (𝓝 u_star) :=
  allNeighborsDelayedSeq_tendsto hA hu_star hstep 0 0

/-- Existential-equilibrium convergence of `allNeighborsDelayedSeq` (eq. `(20)`): whenever
$A \succ 0$ and $0 < \delta\eta < \frac{1}{4 \lambda_{\max}(A)}$, there is a unique
$u_*$ satisfying $A u_* + b = 0$ and `allNeighborsDelayedSeq` converges to $u_*$ for all
initial states $u_0, u_1$. -/
theorem allNeighborsDelayedSeq_exists_tendsto [NeZero d] [NeZero n] {A : JointMatrix d n}
    (hA : A.PosDef) (b : JointState d n)
    {δη : ℝ} (hstep : δη ∈ Set.Ioo 0 (1 / (4 * lambdaMax hA.1))) :
    ∃! u_star : JointState d n,
      A.toEuclideanLin u_star + b = 0 ∧
      ∀ u₀ u₁ : JointState d n, Tendsto (allNeighborsDelayedSeq A b δη u₀ u₁) atTop (𝓝 u_star) := by
  obtain ⟨u_star, hu_eq, hu_uniq⟩ := existsUnique_linear_eq_zero_of_posDef hA b
  exact ⟨u_star, ⟨hu_eq, fun u₀ u₁ ↦ allNeighborsDelayedSeq_tendsto hA hu_eq hstep u₀ u₁⟩,
    fun v hv ↦ hu_uniq v hv.1⟩

/-- Convergence of the all-neighbors-delayed update `allNeighborsDelayedSeq` (eq. `(20)`)
started at $u_0 = u_1 = 0$ for the least-squares normal equations $A = M^\top M$,
$b = -M^\top r$ to $u_* = M^{-1} r$. -/
theorem allNeighborsDelayedSeq_leastSquaresGrad_tendsto [NeZero d] [NeZero n]
    {M : JointMatrix d n} (hM : IsUnit M.det) (r : JointState d n) {δη : ℝ}
    (hstep : δη ∈ Set.Ioo 0 (1 / (4 * lambdaMax (posDef_transpose_mul_self_of_isUnit hM).1))) :
    Tendsto (allNeighborsDelayedSeq (Mᵀ * M) (-Mᵀ.toEuclideanLin r) δη 0 0) atTop
      (𝓝 (M⁻¹.toEuclideanLin r)) := by
  have hu_star :
      (Mᵀ * M).toEuclideanLin (M⁻¹.toEuclideanLin r) + (-Mᵀ.toEuclideanLin r) = 0 := by
    rw [← sub_eq_add_neg, ← leastSquaresGrad_def]
    exact (leastSquaresGrad_eq_zero_iff hM r (M⁻¹.toEuclideanLin r)).mpr rfl
  exact allNeighborsDelayedSeq_zero_init_tendsto (posDef_transpose_mul_self_of_isUnit hM)
    hu_star hstep

end AllNeighborsDelayedConvergence

section HybridDelayedConvergence

variable {d n : ℕ}

private lemma hermitian_sub_smul_sq_sub_two_smul {Af Ad : JointMatrix d n}
    (hAf : Af.IsHermitian) (hAd : Ad.IsSymm) (δη : ℝ) :
    ((1 - δη • Af) ^ 2 - 2 • (δη • Ad)).IsHermitian := by
  have hB : (1 - δη • Af).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      star_trivial, hAf.eq]
  have hB2 : ((1 - δη • Af) ^ 2).IsHermitian := by
    rw [IsHermitian, sq, conjTranspose_mul, hB.eq]
  have hAdH : Ad.IsHermitian := isHermitian_iff_isSymm.mpr hAd
  rw [IsHermitian, conjTranspose_sub, hB2.eq, conjTranspose_nsmul, conjTranspose_smul,
    star_trivial, hAdH.eq]

private lemma toEuclideanLin_sub_smul_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (c : ℝ) (x : EuclideanSpace ℝ m) :
    (1 - c • A).toEuclideanLin x = x - c • A.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Appendix Lemma `le:roots-matrix`: for symmetric $\overline{A}^f \succ 0$ and symmetric
$\overline{A}^d$, the matrix $(I - \delta\eta \overline{A}^f)^2 - 2\delta\eta \overline{A}^d$
is symmetric positive definite for all sufficiently small $\delta\eta > 0$. -/
theorem roots_matrix_posDef [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm) :
    ∃ α_star : ℝ, 0 < α_star ∧
      ∀ δη ∈ Set.Ioo 0 α_star, ((1 - δη • Af) ^ 2 - 2 • (δη • Ad)).PosDef := by
  have hlmax_f : 0 < lambdaMax hAf.1 := lambdaMax_pos_of_posDef hAf
  have hAdH : Ad.IsHermitian := isHermitian_iff_isSymm.mpr hAd
  set C : ℝ := lambdaMax hAf.1 + max (lambdaMax hAdH) 0
  have hC_pos : 0 < C := by
    have : 0 ≤ max (lambdaMax hAdH) 0 := le_max_right _ _
    dsimp [C]
    linarith
  refine ⟨1 / (2 * C), by positivity, fun δη hδη ↦ ?_⟩
  have hδη_pos : 0 < δη := hδη.1
  have hδη_lt : 2 * δη * C < 1 := by
    have h1 := (lt_div_iff₀ (by positivity)).mp hδη.2
    linarith
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermitian_sub_smul_sq_sub_two_smul hAf.1 hAd δη, fun x hx ↦ ?_⟩
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
  set y : JointState d n := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun hy ↦ hx (congrArg WithLp.ofLp hy)
  have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_ne)
  have hB_sym : (1 - δη • Af).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      star_trivial, hAf.1.eq]
  have hquad_B2 : ⟪((1 - δη • Af) ^ 2).toEuclideanLin y, y⟫ =
      ‖(1 - δη • Af).toEuclideanLin y‖ ^ 2 := by
    have hsq_lin : ((1 - δη • Af) ^ 2).toEuclideanLin y =
        (1 - δη • Af).toEuclideanLin ((1 - δη • Af).toEuclideanLin y) := by
      rw [sq, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Fin n × Fin d) ℝ).toBasis),
        LinearMap.comp_apply]
    have hadj : (1 - δη • Af).toEuclideanLin.adjoint = (1 - δη • Af).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB_sym.eq]
    rw [hsq_lin, ← LinearMap.adjoint_inner_right, hadj, real_inner_self_eq_norm_sq]
  have hnorm_B2 : ‖y‖ ^ 2 - 2 * δη * ⟪Af.toEuclideanLin y, y⟫ ≤
      ‖(1 - δη • Af).toEuclideanLin y‖ ^ 2 := by
    rw [toEuclideanLin_sub_smul_apply, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hδη_pos.le, real_inner_smul_right, real_inner_comm]
    nlinarith [sq_nonneg (δη * ‖Af.toEuclideanLin y‖)]
  have hexpand : ⟪((1 - δη • Af) ^ 2 - 2 • (δη • Ad)).toEuclideanLin y, y⟫ =
      ⟪((1 - δη • Af) ^ 2).toEuclideanLin y, y⟫ - 2 * δη * ⟪Ad.toEuclideanLin y, y⟫ := by
    rw [two_smul, ← add_smul, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, inner_sub_left, real_inner_smul_left]
    ring
  have hAf_le : ⟪Af.toEuclideanLin y, y⟫ ≤ lambdaMax hAf.1 * ‖y‖ ^ 2 :=
    inner_toEuclideanLin_self_le hAf.1 y
  have hAd_le : ⟪Ad.toEuclideanLin y, y⟫ ≤ max (lambdaMax hAdH) 0 * ‖y‖ ^ 2 := by
    have h1 := inner_toEuclideanLin_self_le hAdH y
    have h2 : lambdaMax hAdH * ‖y‖ ^ 2 ≤ max (lambdaMax hAdH) 0 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  rw [hexpand, hquad_B2]
  have hbound : (1 - 2 * δη * C) * ‖y‖ ^ 2 ≤
      ‖(1 - δη • Af).toEuclideanLin y‖ ^ 2 - 2 * δη * ⟪Ad.toEuclideanLin y, y⟫ := by
    dsimp [C]
    nlinarith
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hδη_lt) hy_sq_pos) hbound

private lemma lyapunov_scalar_step {h δ ν Lf nx nΔ ig ng : ℝ}
    (hh : 0 < h)
    (hK : h * (4 * ν ^ 2 + 3 * (Lf + ν) ^ 2 + 1) < δ)
    (hν_small : 2 * h * (ν + 1) < 1)
    (hδ_small : 8 * h * (δ + 1) < 1)
    (hig : δ * nx ^ 2 - ν * nΔ * nx ≤ ig)
    (hng : ng ≤ 2 * (Lf + ν) ^ 2 * nx ^ 2 + 2 * ν ^ 2 * nΔ ^ 2) :
    -2 * h * ig - (1 / 2 : ℝ) * nΔ ^ 2 + (3 / 2 : ℝ) * h ^ 2 * ng ≤
      -(h * δ) * (nx ^ 2 + (1 / 2 : ℝ) * nΔ ^ 2) := by
  have hcross : 2 * h * ν * nΔ * nx ≤ (1 / 4 : ℝ) * nΔ ^ 2 + 4 * h ^ 2 * ν ^ 2 * nx ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * nΔ - 2 * h * ν * nx)]
  have h1 : -2 * h * ig ≤ -2 * h * δ * nx ^ 2 + 2 * h * ν * nΔ * nx := by
    nlinarith
  have h2 : (3 / 2 : ℝ) * h ^ 2 * ng ≤
      3 * h ^ 2 * (Lf + ν) ^ 2 * nx ^ 2 + 3 * h ^ 2 * ν ^ 2 * nΔ ^ 2 := by
    nlinarith [sq_nonneg h]
  have hx_coeff : h * δ ≤ 2 * h * δ - h ^ 2 * (4 * ν ^ 2 + 3 * (Lf + ν) ^ 2 + 1) := by
    nlinarith [sq_nonneg h]
  have hΔ_coeff : (1 / 2 : ℝ) * (h * δ) ≤ 1 / 4 - 3 * h ^ 2 * ν ^ 2 := by
    have hδ8 : h * δ < 1 / 8 := by nlinarith
    have hν2 : h * ν < 1 / 2 := by nlinarith
    nlinarith
  nlinarith [sq_nonneg nx, sq_nonneg nΔ]

/-- Asymptotic convergence of the generic hybrid partially delayed update `hybridDelayedSeq`
(eq. `(21)`) to $u_*$ for sufficiently small $\delta\eta > 0$ whenever
$\overline{A}^f = (\overline{A}^f)^\top \succ 0$, $\overline{A}^d = (\overline{A}^d)^\top$, and
$\lambda_{\min}(\overline{A}^f) > \max\{\lambda_{\max}(\overline{A}^d),
|\lambda_{\min}(\overline{A}^d)|\}$ (Theorem `th: hybrid discretized`). -/
theorem hybridDelayedSeq_tendsto [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm) {b u_star : JointState d n}
    (hu_star : (Af + Ad).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star, ∀ u₀ u₁ : JointState d n,
      Tendsto (hybridDelayedSeq Af Ad b δη u₀ u₁) atTop (𝓝 u_star) := by
  have hAdH : Ad.IsHermitian := isHermitian_iff_isSymm.mpr hAd
  set μ : ℝ := lambdaMin hAf.1
  set Lf : ℝ := max |lambdaMax hAf.1| |lambdaMin hAf.1|
  set ν : ℝ := max (lambdaMax hAdH) |lambdaMin hAdH|
  have hμ_pos : 0 < μ := lambdaMin_pos_of_posDef hAf
  have hν_nonneg : 0 ≤ ν := le_trans (abs_nonneg _) (le_max_right _ _)
  have hLf_nonneg : 0 ≤ Lf := le_trans (abs_nonneg _) (le_max_left _ _)
  have hδ_pos : 0 < μ - ν := sub_pos.mpr hdom
  set δ : ℝ := μ - ν
  set K : ℝ := 4 * ν ^ 2 + 3 * (Lf + ν) ^ 2 + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set α_star : ℝ := min (δ / K) (min (1 / (2 * (ν + 1))) (1 / (8 * (δ + 1))))
  have hα_pos : 0 < α_star := by
    dsimp [α_star]
    positivity
  refine ⟨α_star, hα_pos, fun δη hδη u₀ u₁ ↦ ?_⟩
  have hδη_pos : 0 < δη := hδη.1
  have hδη_lt1 : δη * K < δ := by
    have h1 : δη < δ / K := lt_of_lt_of_le hδη.2 (min_le_left _ _)
    exact (lt_div_iff₀ hK_pos).mp h1
  have hδη_lt2 : 2 * δη * (ν + 1) < 1 := by
    have h1 : δη < 1 / (2 * (ν + 1)) :=
      lt_of_lt_of_le hδη.2 ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have hδη_lt3 : 8 * δη * (δ + 1) < 1 := by
    have h1 : δη < 1 / (8 * (δ + 1)) :=
      lt_of_lt_of_le hδη.2 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have hb : b = -(Af + Ad).toEuclideanLin u_star := eq_neg_of_add_eq_zero_right hu_star
  let e : ℕ → JointState d n := fun ℓ ↦ hybridDelayedSeq Af Ad b δη u₀ u₁ ℓ - u_star
  have herr : ∀ ℓ : ℕ,
      e (ℓ + 2) = e (ℓ + 1) - δη • (Af.toEuclideanLin (e (ℓ + 1)) + Ad.toEuclideanLin (e ℓ)) := by
    intro ℓ
    have h1 : Af.toEuclideanLin (e (ℓ + 1)) + Ad.toEuclideanLin (e ℓ) =
        Af.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ (ℓ + 1)) +
          Ad.toEuclideanLin (hybridDelayedSeq Af Ad b δη u₀ u₁ ℓ) + b := by
      dsimp [e]
      rw [map_sub, map_sub, hb, map_add, LinearMap.add_apply]
      abel
    dsimp [e]
    rw [hybridDelayedSeq_add_two, ← h1]
    abel
  let V : ℕ → ℝ := fun ℓ ↦ ‖e (ℓ + 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖e (ℓ + 1) - e ℓ‖ ^ 2
  have hV_nonneg : ∀ ℓ : ℕ, 0 ≤ V ℓ := fun ℓ ↦ by dsimp [V]; positivity
  set r : ℝ := 1 - δη * δ
  have hr_pos : 0 < r := by
    have : δη * δ < 1 / 8 := by nlinarith only [hδη_pos, hδ_pos, hδη_lt3]
    dsimp [r]
    linarith
  have hr_lt_one : r < 1 := by
    have : 0 < δη * δ := mul_pos hδη_pos hδ_pos
    dsimp [r]
    linarith
  have hAd_norm_le : ∀ z : JointState d n, ‖Ad.toEuclideanLin z‖ ≤ ν * ‖z‖ := by
    intro z
    have h1 := norm_toEuclideanLin_le hAdH z
    have h2 : max |lambdaMax hAdH| |lambdaMin hAdH| ≤ ν := by
      refine max_le (abs_le.mpr ⟨?_, le_max_left _ _⟩) (le_max_right _ _)
      have hmin_ge : -ν ≤ lambdaMin hAdH := by
        have : |lambdaMin hAdH| ≤ ν := le_max_right _ _
        linarith [neg_abs_le (lambdaMin hAdH)]
      linarith [lambdaMin_le_lambdaMax hAdH]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
  have hV_decay : ∀ ℓ : ℕ, V (ℓ + 1) ≤ r * V ℓ := by
    intro ℓ
    set x := e (ℓ + 1)
    set Δ := e (ℓ + 1) - e ℓ
    set g := Af.toEuclideanLin x + Ad.toEuclideanLin (e ℓ)
    have hstep_x : e (ℓ + 2) = x - δη • g := herr ℓ
    have hstep_Δ : e (ℓ + 2) - x = -(δη • g) := by
      rw [hstep_x]
      module
    have hV_diff : V (ℓ + 1) - V ℓ =
        -2 * δη * ⟪g, x⟫ - (1 / 2 : ℝ) * ‖Δ‖ ^ 2 + (3 / 2 : ℝ) * δη ^ 2 * ‖g‖ ^ 2 := by
      dsimp [V]
      change ‖e (ℓ + 2)‖ ^ 2 + (1 / 2 : ℝ) * ‖e (ℓ + 2) - x‖ ^ 2 -
        (‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖Δ‖ ^ 2) = _
      rw [hstep_Δ, hstep_x, norm_sub_sq_real, norm_neg, norm_smul,
        Real.norm_of_nonneg hδη_pos.le, real_inner_smul_right, real_inner_comm]
      ring
    have hg_decomp : g = Af.toEuclideanLin x + Ad.toEuclideanLin x - Ad.toEuclideanLin Δ := by
      have heℓ : e ℓ = x - Δ := by dsimp [x, Δ]; abel
      dsimp [g]
      rw [heℓ, sub_eq_add_neg, map_add, map_neg]
      module
    have hinner_Af : μ * ‖x‖ ^ 2 ≤ ⟪Af.toEuclideanLin x, x⟫ :=
      le_inner_toEuclideanLin_self hAf.1 x
    have hinner_Ad_x : -ν * ‖x‖ ^ 2 ≤ ⟪Ad.toEuclideanLin x, x⟫ := by
      have h1 := le_inner_toEuclideanLin_self hAdH x
      have h2 : -ν ≤ lambdaMin hAdH := by
        have : |lambdaMin hAdH| ≤ ν := le_max_right _ _
        linarith [neg_abs_le (lambdaMin hAdH)]
      nlinarith [sq_nonneg ‖x‖]
    have hinner_Ad_Δ : ⟪Ad.toEuclideanLin Δ, x⟫ ≤ ν * ‖Δ‖ * ‖x‖ := by
      calc ⟪Ad.toEuclideanLin Δ, x⟫ ≤ |⟪Ad.toEuclideanLin Δ, x⟫| := le_abs_self _
        _ ≤ ‖Ad.toEuclideanLin Δ‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ (ν * ‖Δ‖) * ‖x‖ := mul_le_mul_of_nonneg_right (hAd_norm_le Δ) (norm_nonneg x)
        _ = ν * ‖Δ‖ * ‖x‖ := by ring
    have hinner_g : δ * ‖x‖ ^ 2 - ν * ‖Δ‖ * ‖x‖ ≤ ⟪g, x⟫ := by
      rw [hg_decomp, inner_sub_left, inner_add_left]
      dsimp [δ]
      linarith
    have hg_norm : ‖g‖ ≤ (Lf + ν) * ‖x‖ + ν * ‖Δ‖ := by
      rw [hg_decomp]
      calc ‖Af.toEuclideanLin x + Ad.toEuclideanLin x - Ad.toEuclideanLin Δ‖
        _ ≤ ‖Af.toEuclideanLin x + Ad.toEuclideanLin x‖ + ‖Ad.toEuclideanLin Δ‖ :=
              norm_sub_le _ _
        _ ≤ ‖Af.toEuclideanLin x‖ + ‖Ad.toEuclideanLin x‖ + ‖Ad.toEuclideanLin Δ‖ := by
              linarith [norm_add_le (Af.toEuclideanLin x) (Ad.toEuclideanLin x)]
        _ ≤ Lf * ‖x‖ + ν * ‖x‖ + ν * ‖Δ‖ := by
              linarith [norm_toEuclideanLin_le hAf.1 x, hAd_norm_le x, hAd_norm_le Δ]
        _ = (Lf + ν) * ‖x‖ + ν * ‖Δ‖ := by ring
    have hg_norm_sq : ‖g‖ ^ 2 ≤ 2 * (Lf + ν) ^ 2 * ‖x‖ ^ 2 + 2 * ν ^ 2 * ‖Δ‖ ^ 2 := by
      have hsq1 : ‖g‖ ^ 2 ≤ ((Lf + ν) * ‖x‖ + ν * ‖Δ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
      have hsq2 : ((Lf + ν) * ‖x‖ + ν * ‖Δ‖) ^ 2 ≤
          2 * (Lf + ν) ^ 2 * ‖x‖ ^ 2 + 2 * ν ^ 2 * ‖Δ‖ ^ 2 := by
        nlinarith [sq_nonneg ((Lf + ν) * ‖x‖ - ν * ‖Δ‖)]
      linarith
    have hV_step : V (ℓ + 1) - V ℓ ≤ -(δη * δ) * V ℓ := by
      have hVℓ : V ℓ = ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖Δ‖ ^ 2 := rfl
      rw [hV_diff, hVℓ]
      exact lyapunov_scalar_step hδη_pos hδη_lt1 hδη_lt2 hδη_lt3 hinner_g hg_norm_sq
    dsimp [r]
    linarith [hV_step]
  have hV_geom : ∀ ℓ : ℕ, V ℓ ≤ r ^ ℓ * V 0 := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
        calc V (ℓ + 1) ≤ r * V ℓ := hV_decay ℓ
          _ ≤ r * (r ^ ℓ * V 0) := mul_le_mul_of_nonneg_left ih hr_pos.le
          _ = r ^ (ℓ + 1) * V 0 := by rw [pow_succ']; ring
  have hV_tendsto : Tendsto V atTop (𝓝 0) := by
    have hlim : Tendsto (fun ℓ : ℕ ↦ r ^ ℓ * V 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).mul_const (V 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hV_nonneg hV_geom
  have he_succ_sq_tendsto : Tendsto (fun ℓ : ℕ ↦ ‖e (ℓ + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV_tendsto
      (fun _ ↦ sq_nonneg _) (fun ℓ ↦ ?_)
    dsimp [V]
    linarith [sq_nonneg ‖e (ℓ + 1) - e ℓ‖]
  have he_succ_norm : Tendsto (fun ℓ : ℕ ↦ ‖e (ℓ + 1)‖) atTop (𝓝 0) := by
    simpa using he_succ_sq_tendsto.sqrt
  have he_norm : Tendsto (fun ℓ : ℕ ↦ ‖e ℓ‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp he_succ_norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact he_norm

/-- Convergence of the $2 \setminus 1$-neighbors-delayed update `twoMinusOneDelayedSeq`
(eq. `(22)`). -/
theorem twoMinusOneDelayedSeq_tendsto [NeZero d] [NeZero n] {Acf Acd : JointMatrix d n}
    (hAcf : Acf.PosDef) (hAcd : Acd.IsSymm) {b u_star : JointState d n}
    (hu_star : (Acf + Acd).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAcf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAcd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAcd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star, ∀ u₀ u₁ : JointState d n,
      Tendsto (twoMinusOneDelayedSeq Acf Acd b δη u₀ u₁) atTop (𝓝 u_star) :=
  hybridDelayedSeq_tendsto hAcf hAcd hu_star hdom

/-- Convergence of the $2$-neighbors-delayed update `twoNeighborsDelayedSeq`
(eq. `(23)`). -/
theorem twoNeighborsDelayedSeq_tendsto [NeZero d] [NeZero n] {Aff Afd : JointMatrix d n}
    (hAff : Aff.PosDef) (hAfd : Afd.IsSymm) {b u_star : JointState d n}
    (hu_star : (Aff + Afd).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAff.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAfd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAfd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star, ∀ u₀ u₁ : JointState d n,
      Tendsto (twoNeighborsDelayedSeq Aff Afd b δη u₀ u₁) atTop (𝓝 u_star) :=
  hybridDelayedSeq_tendsto hAff hAfd hu_star hdom

/-- Special case of `hybridDelayedSeq_tendsto` starting from zero initial controls
$u_0 = u_1 = 0$ (eq. `(21)`). -/
theorem hybridDelayedSeq_zero_init_tendsto [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm) {b u_star : JointState d n}
    (hu_star : (Af + Ad).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star,
      Tendsto (hybridDelayedSeq Af Ad b δη 0 0) atTop (𝓝 u_star) := by
  obtain ⟨α_star, hα_pos, hconv⟩ := hybridDelayedSeq_tendsto hAf hAd hu_star hdom
  exact ⟨α_star, hα_pos, fun δη hδη ↦ hconv δη hδη 0 0⟩

/-- Existential-equilibrium convergence of `hybridDelayedSeq` (eq. `(21)`): under spectral
dominance, $(\overline{A}^f + \overline{A}^d) u + b = 0$ admits a unique equilibrium $u_*$ and
`hybridDelayedSeq` converges to $u_*$ for all sufficiently small $\delta\eta > 0$. -/
theorem hybridDelayedSeq_exists_tendsto [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm) (b : JointState d n)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|) :
    ∃! u_star : JointState d n,
      (Af + Ad).toEuclideanLin u_star + b = 0 ∧
      ∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star, ∀ u₀ u₁ : JointState d n,
        Tendsto (hybridDelayedSeq Af Ad b δη u₀ u₁) atTop (𝓝 u_star) := by
  obtain ⟨u_star, hu_eq, hu_uniq⟩ := existsUnique_hybrid_eq_zero hAf hAd hdom b
  obtain ⟨α_star, hα_pos, hconv⟩ := hybridDelayedSeq_tendsto hAf hAd hu_eq hdom
  exact ⟨u_star, ⟨hu_eq, α_star, hα_pos, hconv⟩, fun v hv ↦ hu_uniq v hv.1⟩

/-- Convergence of any sequence `v : ℕ → JointState d n` satisfying the eq. `(21)` recurrence
$v_{k+1} = v_k - \delta\eta (\overline{A}^f v_k + \overline{A}^d v_{k-1} + b)$ for all $k \ge 2$
(`arxiv.tex` line 992, indexed as `v (ℓ + 3) = v (ℓ + 2) - ...` for `ℓ ≥ 0`) to $u_*$ for all
sufficiently small $\delta\eta > 0$. -/
theorem hybridDelayedSeq_shift_tendsto [NeZero d] [NeZero n] {Af Ad : JointMatrix d n}
    (hAf : Af.PosDef) (hAd : Ad.IsSymm) {b u_star : JointState d n}
    (hu_star : (Af + Ad).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star,
      ∀ v : ℕ → JointState d n,
        (∀ ℓ : ℕ, v (ℓ + 3) =
          v (ℓ + 2) -
            δη • (Af.toEuclideanLin (v (ℓ + 2)) + Ad.toEuclideanLin (v (ℓ + 1)) + b)) →
        Tendsto v atTop (𝓝 u_star) := by
  obtain ⟨α_star, hα_pos, hconv⟩ := hybridDelayedSeq_tendsto hAf hAd hu_star hdom
  refine ⟨α_star, hα_pos, fun δη hδη v hv ↦ ?_⟩
  have hshift : ∀ ℓ : ℕ, v (ℓ + 1) = hybridDelayedSeq Af Ad b δη (v 1) (v 2) ℓ := by
    intro ℓ
    induction ℓ using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more ℓ ih0 ih1 =>
        rw [hybridDelayedSeq_add_two, ← ih0, ← ih1]
        exact hv ℓ
  have hlim : Tendsto (fun ℓ : ℕ ↦ v (ℓ + 1)) atTop (𝓝 u_star) :=
    (hconv δη hδη (v 1) (v 2)).congr fun ℓ ↦ (hshift ℓ).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- Special case of `twoMinusOneDelayedSeq_tendsto` starting from zero initial controls
$u_0 = u_1 = 0$ (eq. `(22)`). -/
theorem twoMinusOneDelayedSeq_zero_init_tendsto [NeZero d] [NeZero n] {Acf Acd : JointMatrix d n}
    (hAcf : Acf.PosDef) (hAcd : Acd.IsSymm) {b u_star : JointState d n}
    (hu_star : (Acf + Acd).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAcf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAcd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAcd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star,
      Tendsto (twoMinusOneDelayedSeq Acf Acd b δη 0 0) atTop (𝓝 u_star) :=
  hybridDelayedSeq_zero_init_tendsto hAcf hAcd hu_star hdom

/-- Special case of `twoNeighborsDelayedSeq_tendsto` starting from zero initial controls
$u_0 = u_1 = 0$ (eq. `(23)`). -/
theorem twoNeighborsDelayedSeq_zero_init_tendsto [NeZero d] [NeZero n] {Aff Afd : JointMatrix d n}
    (hAff : Aff.PosDef) (hAfd : Afd.IsSymm) {b u_star : JointState d n}
    (hu_star : (Aff + Afd).toEuclideanLin u_star + b = 0)
    (hdom : lambdaMin hAff.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr hAfd))
        |lambdaMin (isHermitian_iff_isSymm.mpr hAfd)|) :
    ∃ α_star : ℝ, 0 < α_star ∧ ∀ δη ∈ Set.Ioo 0 α_star,
      Tendsto (twoNeighborsDelayedSeq Aff Afd b δη 0 0) atTop (𝓝 u_star) :=
  hybridDelayedSeq_zero_init_tendsto hAff hAfd hu_star hdom

end HybridDelayedConvergence

section DelaunaySplittingConvergence

variable {d n : ℕ}

/-- Convergence of the $2 \setminus 1$-neighbors-delayed algorithm (eq. `(22)`) instantiated with
the Delaunay fresh/delayed gradient splitting `(freshMatrixAc, delayedMatrixAc)` from
`DistributedDecompositions`. -/
theorem twoMinusOneDelayedSeq_delaunay_tendsto [NeZero d] [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n} {Jp : JointMatrix d n}
    (hJp : IsDelaunaySparseJacobian Q p Jp) (hM : IsUnit (1 - Jp).det)
    (hAcf : (freshMatrixAc Q p Jp).PosDef)
    (hdom : lambdaMin hAcf.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAc Q p Jp)))
        |lambdaMin (isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAc Q p Jp))|)
    (r : JointState d n) :
    ∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
      Tendsto
        (twoMinusOneDelayedSeq (freshMatrixAc Q p Jp) (delayedMatrixAc Q p Jp)
          (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0)
        atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r)) := by
  have hu_star :
      (freshMatrixAc Q p Jp + delayedMatrixAc Q p Jp).toEuclideanLin
          ((1 - Jp)⁻¹.toEuclideanLin r) +
        (-(1 - Jp)ᵀ.toEuclideanLin r) = 0 := by
    rw [freshMatrixAc_add_delayedMatrixAc hJp, ← sub_eq_add_neg, ← leastSquaresGrad_def]
    exact (leastSquaresGrad_eq_zero_iff hM r ((1 - Jp)⁻¹.toEuclideanLin r)).mpr rfl
  exact twoMinusOneDelayedSeq_zero_init_tendsto hAcf (isSymm_delayedMatrixAc Q p Jp)
    hu_star hdom

/-- Convergence of the $2$-neighbors-delayed algorithm (eq. `(23)`) instantiated with the
Delaunay fresh/delayed gradient splitting `(freshMatrixAf, delayedMatrixAf)` from
`DistributedDecompositions`. -/
theorem twoNeighborsDelayedSeq_delaunay_tendsto [NeZero d] [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n} {Jp : JointMatrix d n}
    (hJp : IsDelaunaySparseJacobian Q p Jp) (hM : IsUnit (1 - Jp).det)
    (hAff : (freshMatrixAf Q p Jp).PosDef)
    (hdom : lambdaMin hAff.1 >
      max (lambdaMax (isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAf Q p Jp)))
        |lambdaMin (isHermitian_iff_isSymm.mpr (isSymm_delayedMatrixAf Q p Jp))|)
    (r : JointState d n) :
    ∃ α_star > (0 : ℝ), ∀ δη ∈ Set.Ioo 0 α_star,
      Tendsto
        (twoNeighborsDelayedSeq (freshMatrixAf Q p Jp) (delayedMatrixAf Q p Jp)
          (-(1 - Jp)ᵀ.toEuclideanLin r) δη 0 0)
        atTop (𝓝 ((1 - Jp)⁻¹.toEuclideanLin r)) := by
  have hu_star :
      (freshMatrixAf Q p Jp + delayedMatrixAf Q p Jp).toEuclideanLin
          ((1 - Jp)⁻¹.toEuclideanLin r) +
        (-(1 - Jp)ᵀ.toEuclideanLin r) = 0 := by
    rw [freshMatrixAf_add_delayedMatrixAf hJp, ← sub_eq_add_neg, ← leastSquaresGrad_def]
    exact (leastSquaresGrad_eq_zero_iff hM r ((1 - Jp)⁻¹.toEuclideanLin r)).mpr rfl
  exact twoNeighborsDelayedSeq_zero_init_tendsto hAff (isSymm_delayedMatrixAf Q p Jp)
    hu_star hdom

end DelaunaySplittingConvergence

end Papers.arxiv_2512_02163
