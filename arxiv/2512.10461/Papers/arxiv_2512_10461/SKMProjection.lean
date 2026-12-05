module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun
   Hou, "T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via
   Sampling Kaczmarz-Motzkin Method", arXiv:2512.10461 (v1), https://arxiv.org/abs/2512.10461v1,
   DOI: https://doi.org/10.1609/aaai.v40i17.38459. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sampling Kaczmarz–Motzkin Method and $L_2$ Projection Approximation

This module formalizes the problem formulation (Section 3.1), the Sampling Kaczmarz–Motzkin (SKM)
iterative method for linear inequality systems $A z \le b$ (Section 3.2), and Theorem 1
(Section 4.3 and Appendix A.1.1) of `arXiv:2512.10461v1`, establishing Fejér monotonicity of SKM
updates with respect to the feasible polyhedron $\mathcal{P} = \{z \in \mathbb{R}^n : A z \le b\}$
and the expected $L_2$ projection approximation bound
$$\mathbb{E}[d(z_k, z_0)] \le 2 \cdot d(z_0, \mathcal{P}).$$

## Main declarations

- `Papers.arxiv_2512_10461.rowVec`: row vector $a_i \in \mathbb{R}^n$ of
  $A \in \mathbb{R}^{p \times n}$.
- `Papers.arxiv_2512_10461.polyhedron`: linear inequality feasible region
  $\mathcal{P} = \{z \in \mathbb{R}^n : A z \le b\}$.
- `Papers.arxiv_2512_10461.equalitySet`: linear equality constraint set
  $\{z \in \mathbb{R}^n : C z = d\}$.
- `Papers.arxiv_2512_10461.feasibleRegion`: mixed linear constraint feasible region
  $\mathcal{F} = \{z \in \mathbb{R}^n : A z \le b,\; C z = d\}$.
- `Papers.arxiv_2512_10461.posPart`, `Papers.arxiv_2512_10461.constraintResidual`,
  `Papers.arxiv_2512_10461.constraintViolation`: positive part $(t)_+ = \max(t, 0)$, row residual
  $a_i^\top z - b_i$, and row violation $(a_i^\top z - b_i)_+$.
- `Papers.arxiv_2512_10461.argmaxResidual`, `Papers.arxiv_2512_10461.argmaxViolation`:
  most-violated constraint selection $i^* = \arg\max_{i \in S_k} (a_i^\top z_k - b_i)_+$ on a
  sampled constraint subset $S_k$.
- `Papers.arxiv_2512_10461.skmRowStep`, `Papers.arxiv_2512_10461.skmStep`,
  `Papers.arxiv_2512_10461.skmIter`: single-step and $k$-step SKM iteration operators.
- `Papers.arxiv_2512_10461.skmLyapunov`: auxiliary Lyapunov function
  $V(z) = \|z - P_{\mathcal{P}}(z_0)\|^2$.
- `Papers.arxiv_2512_10461.norm_skmRowStep_sub_sq_le`,
  `Papers.arxiv_2512_10461.skmLyapunov_skmStep_le`: single-step Fejér monotonicity descent
  $V(z_{k+1}) \le V(z_k) - \delta(2 - \delta) (a_{i^*}^\top z_k - b_{i^*})_+^2 / \|a_{i^*}\|^2$.
- `Papers.arxiv_2512_10461.skm_expected_dist_le_two_mul_infDist`,
  `Papers.arxiv_2512_10461.integral_dist_skmIter_le_two_mul_infDist`: Theorem 1
  ($\mathbb{E}[d(z_k, z_0)] \le 2 \cdot d(z_0, \mathcal{P})$) for both discrete probability
  distributions over sampling sequences and general probability spaces.

## Source correspondence

- `paper.tex`:
  - Section 3.1 (lines 224–237): `polyhedron`, `equalitySet`, `feasibleRegion`.
  - Section 3.2 (lines 238–246): `posPart`, `constraintResidual`, `constraintViolation`,
    `argmaxViolation`, `argmaxResidual`, `skmRowStep`, `skmStep`, `skmIter`.
  - Theorem 1 (`\label{thm:skm-l2}`, lines 303–313): `skm_expected_dist_le_two_mul_infDist`,
    `integral_dist_skmIter_le_two_mul_infDist`.
- `appendix/appendix.tex`:
  - Theorem 1 (`\label{thm:appendix-skm-l2}`, lines 108–148): `skmLyapunov`,
    `norm_skmRowStep_sub_sq`, `constraintResidual_le_inner_sub_of_mem_polyhedron`,
    `div_constraintViolation_sq_le_inner_sub_of_mem_polyhedron`, `norm_skmRowStep_sub_sq_le`,
    `skmLyapunov_skmStep_le`, `skmLyapunov_skmIter_le`, `expected_skmLyapunov_le`,
    `expected_norm_skmIter_sub_proj_le`, `skm_expected_dist_le_two_mul_infDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_10461

/-! ### Section 3.1: Mixed Linear Constraint Systems and Feasible Regions -/

section RowVecBasic

variable {p n : Type*}

/-- The $i$-th row vector $a_i \in \mathbb{R}^n$ of a constraint matrix
$A \in \mathbb{R}^{p \times n}$ in `EuclideanSpace ℝ n`. -/
def rowVec (A : Matrix p n ℝ) (i : p) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A i)

/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def (A : Matrix p n ℝ) (i : p) :
    rowVec A i = WithLp.toLp 2 (A i) := rfl

/-- Coordinate application of `rowVec`. -/
@[simp, grind =]
theorem rowVec_apply (A : Matrix p n ℝ) (i : p) (j : n) :
    (rowVec A i).ofLp j = A i j := rfl

/-- The row vector of the zero matrix is zero. -/
@[simp, grind =]
theorem rowVec_zero (i : p) : rowVec (0 : Matrix p n ℝ) i = 0 := rfl

end RowVecBasic

section ProblemFormulation

variable {p q n : Type*} [Fintype n]

/-- The Euclidean inner product $\langle a_i, z \rangle$ equals the $i$-th coordinate
$(A *_{\mathrm{v}} z)_i$. -/
@[simp, grind =]
theorem inner_rowVec_eq_mulVec (A : Matrix p n ℝ) (i : p) (z : EuclideanSpace ℝ n) :
    ⟪rowVec A i, z⟫ = (A *ᵥ z.ofLp) i := by
  simp only [rowVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (z.ofLp j) (A i j)

/-- Symmetric inner-product identity $\langle z, a_i \rangle = (A *_{\mathrm{v}} z)_i$. -/
@[simp, grind =]
theorem inner_eq_mulVec_rowVec (A : Matrix p n ℝ) (i : p) (z : EuclideanSpace ℝ n) :
    ⟪z, rowVec A i⟫ = (A *ᵥ z.ofLp) i := by
  rw [real_inner_comm, inner_rowVec_eq_mulVec]

/-- The Euclidean inner product $\langle a_i, z \rangle$ equals the $i$-th coordinate of
`A.toEuclideanLin z`. -/
theorem inner_rowVec_eq_toEuclideanLin [DecidableEq n] (A : Matrix p n ℝ) (i : p)
    (z : EuclideanSpace ℝ n) :
    ⟪rowVec A i, z⟫ = (A.toEuclideanLin z).ofLp i := by
  rw [inner_rowVec_eq_mulVec, Matrix.toLpLin_apply]

/-- For a matrix product $A N$, the $i$-th row vector is $N^\top a_i$. -/
theorem rowVec_mul {m : Type*} (A : Matrix p n ℝ) (N : Matrix n m ℝ) (i : p) :
    rowVec (A * N) i = WithLp.toLp 2 (Nᵀ *ᵥ (rowVec A i).ofLp) := by
  ext j
  simp [rowVec, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The linear inequality feasible region (polyhedron)
$\mathcal{P} = \{z \in \mathbb{R}^n : A z \le b\}$. -/
def polyhedron (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p) : Set (EuclideanSpace ℝ n) :=
  {z : EuclideanSpace ℝ n | ∀ i : p, ⟪rowVec A i, z⟫ ≤ b.ofLp i}

/-- Definitional expansion of `polyhedron`. -/
theorem polyhedron_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p) :
    polyhedron A b = {z : EuclideanSpace ℝ n | ∀ i : p, ⟪rowVec A i, z⟫ ≤ b.ofLp i} := rfl

/-- Membership characterization for `polyhedron`. -/
@[simp, grind =]
theorem mem_polyhedron_iff {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} {z : EuclideanSpace ℝ n} :
    z ∈ polyhedron A b ↔ ∀ i : p, ⟪rowVec A i, z⟫ ≤ b.ofLp i := Iff.rfl

/-- Coordinatewise matrix-vector inequality characterization of `polyhedron`. -/
theorem mem_polyhedron_iff_mulVec {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {z : EuclideanSpace ℝ n} :
    z ∈ polyhedron A b ↔ ∀ i : p, (A *ᵥ z.ofLp) i ≤ b.ofLp i := by
  simp only [mem_polyhedron_iff, inner_rowVec_eq_mulVec]

/-- The linear equality feasible set $\{z \in \mathbb{R}^n : C z = d\}$. -/
def equalitySet (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) : Set (EuclideanSpace ℝ n) :=
  {z : EuclideanSpace ℝ n | ∀ i : q, ⟪rowVec C i, z⟫ = d.ofLp i}

/-- Definitional expansion of `equalitySet`. -/
theorem equalitySet_def (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    equalitySet C d = {z : EuclideanSpace ℝ n | ∀ i : q, ⟪rowVec C i, z⟫ = d.ofLp i} := rfl

/-- Membership characterization for `equalitySet`. -/
@[simp, grind =]
theorem mem_equalitySet_iff {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {z : EuclideanSpace ℝ n} :
    z ∈ equalitySet C d ↔ ∀ i : q, ⟪rowVec C i, z⟫ = d.ofLp i := Iff.rfl

/-- Matrix-vector equality characterization `z ∈ equalitySet C d ↔ C *ᵥ z.ofLp = d.ofLp`. -/
theorem mem_equalitySet_iff_mulVec {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q}
    {z : EuclideanSpace ℝ n} :
    z ∈ equalitySet C d ↔ C *ᵥ z.ofLp = d.ofLp := by
  simp only [mem_equalitySet_iff, inner_rowVec_eq_mulVec, funext_iff]

/-- Euclidean linear map characterization `z ∈ equalitySet C d ↔ C.toEuclideanLin z = d`. -/
theorem mem_equalitySet_iff_toEuclideanLin [DecidableEq n] {C : Matrix q n ℝ}
    {d : EuclideanSpace ℝ q} {z : EuclideanSpace ℝ n} :
    z ∈ equalitySet C d ↔ C.toEuclideanLin z = d := by
  rw [mem_equalitySet_iff_mulVec, ← WithLp.ofLp_injective 2 |>.eq_iff, Matrix.toLpLin_apply]

/-- The mixed linear constraint feasible region
$\mathcal{F}(x) = \{z \in \mathbb{R}^n : A(x) z \le b(x),\; C(x) z = d(x)\}$. -/
def feasibleRegion (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) : Set (EuclideanSpace ℝ n) :=
  polyhedron A b ∩ equalitySet C d

/-- Definitional expansion of `feasibleRegion`. -/
theorem feasibleRegion_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    feasibleRegion A b C d = polyhedron A b ∩ equalitySet C d := rfl

/-- Membership characterization for `feasibleRegion`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {C : Matrix q n ℝ} {d : EuclideanSpace ℝ q} {z : EuclideanSpace ℝ n} :
    z ∈ feasibleRegion A b C d ↔
      (∀ i : p, ⟪rowVec A i, z⟫ ≤ b.ofLp i) ∧ (∀ i : q, ⟪rowVec C i, z⟫ = d.ofLp i) := Iff.rfl

/-- The inequality feasible polyhedron $\mathcal{P} = \{z : A z \le b\}$ is convex. -/
theorem convex_polyhedron (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p) :
    Convex ℝ (polyhedron A b) := by
  intro x hx y hy u v hu hv huv i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc u * ⟪rowVec A i, x⟫ + v * ⟪rowVec A i, y⟫
      ≤ u * b.ofLp i + v * b.ofLp i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)
    _ = (u + v) * b.ofLp i := by ring
    _ = b.ofLp i := by rw [huv, one_mul]

/-- The inequality feasible polyhedron $\mathcal{P} = \{z : A z \le b\}$ is closed. -/
theorem isClosed_polyhedron (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p) :
    IsClosed (polyhedron A b) := by
  have hset : polyhedron A b = ⋂ i : p, {z : EuclideanSpace ℝ n | ⟪rowVec A i, z⟫ ≤ b.ofLp i} := by
    ext z
    simp [polyhedron]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The equality constraint set $\{z : C z = d\}$ is convex. -/
theorem convex_equalitySet (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    Convex ℝ (equalitySet C d) := by
  intro x hx y hy u v _ _ huv i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx i, hy i, ← add_mul,
    huv, one_mul]

/-- The equality constraint set $\{z : C z = d\}$ is closed. -/
theorem isClosed_equalitySet (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    IsClosed (equalitySet C d) := by
  have hset : equalitySet C d =
      ⋂ i : q, {z : EuclideanSpace ℝ n | ⟪rowVec C i, z⟫ = d.ofLp i} := by
    ext z
    simp [equalitySet]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- The mixed feasible region $\mathcal{F} = \{z : A z \le b,\; C z = d\}$ is convex. -/
theorem convex_feasibleRegion (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    Convex ℝ (feasibleRegion A b C d) :=
  (convex_polyhedron A b).inter (convex_equalitySet C d)

/-- The mixed feasible region $\mathcal{F} = \{z : A z \le b,\; C z = d\}$ is closed. -/
theorem isClosed_feasibleRegion (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (C : Matrix q n ℝ) (d : EuclideanSpace ℝ q) :
    IsClosed (feasibleRegion A b C d) :=
  (isClosed_polyhedron A b).inter (isClosed_equalitySet C d)

/-- For any nonempty closed subset $S \subseteq \mathbb{R}^n$, the $L_2$ nearest-point projection
$P_S(z_0) = \mathrm{nearestPointProj}(S, z_0)$ belongs to $S$. -/
theorem nearestPointProj_mem_of_nonempty_isClosed {S : Set (EuclideanSpace ℝ n)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (z₀ : EuclideanSpace ℝ n) :
    Metric.nearestPointProj S z₀ ∈ S :=
  Metric.nearestPointProj_mem (Metric.metricProjSet_nonempty hS_ne hS_closed z₀)

/-- For any nonempty closed subset $S \subseteq \mathbb{R}^n$, the distance from $z_0$ to its
$L_2$ projection $P_S(z_0)$ equals $d(z_0, S) = \mathrm{infDist}(z_0, S)$. -/
theorem dist_nearestPointProj_eq_infDist_of_nonempty_isClosed {S : Set (EuclideanSpace ℝ n)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (z₀ : EuclideanSpace ℝ n) :
    dist z₀ (Metric.nearestPointProj S z₀) = Metric.infDist z₀ S :=
  Metric.dist_nearestPointProj (Metric.metricProjSet_nonempty hS_ne hS_closed z₀)

/-- For any nonempty closed subset $S \subseteq \mathbb{R}^n$, $\|z_0 - P_S(z_0)\| = d(z_0, S)$. -/
theorem norm_sub_nearestPointProj_eq_infDist_of_nonempty_isClosed {S : Set (EuclideanSpace ℝ n)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (z₀ : EuclideanSpace ℝ n) :
    ‖z₀ - Metric.nearestPointProj S z₀‖ = Metric.infDist z₀ S := by
  rw [← dist_eq_norm, dist_nearestPointProj_eq_infDist_of_nonempty_isClosed hS_ne hS_closed z₀]

/-- For any nonempty closed subset $S \subseteq \mathbb{R}^n$ and any $w \in S$,
$\|z_0 - P_S(z_0)\| \le \|z_0 - w\|$. -/
theorem norm_sub_nearestPointProj_le_of_mem {S : Set (EuclideanSpace ℝ n)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (z₀ : EuclideanSpace ℝ n)
    {w : EuclideanSpace ℝ n} (hw : w ∈ S) :
    ‖z₀ - Metric.nearestPointProj S z₀‖ ≤ ‖z₀ - w‖ := by
  have hmem := Metric.nearestPointProj_mem_metricProjSet
    (Metric.metricProjSet_nonempty hS_ne hS_closed z₀)
  simpa only [dist_eq_norm] using (Metric.mem_metricProjSet_iff.mp hmem).2 w hw

/-- Particularly, the $L_2$ projection $w_{\mathrm{proj}} = P_S(0)$ of the origin onto a nonempty
closed set $S$ satisfies $\|w_{\mathrm{proj}}\| \le \|w\|$ for every $w \in S$. -/
theorem norm_nearestPointProj_zero_le_of_mem {S : Set (EuclideanSpace ℝ n)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) {w : EuclideanSpace ℝ n} (hw : w ∈ S) :
    ‖Metric.nearestPointProj S 0‖ ≤ ‖w‖ := by
  simpa using norm_sub_nearestPointProj_le_of_mem hS_ne hS_closed 0 hw

end ProblemFormulation

/-! ### Section 3.2: Sampling Kaczmarz–Motzkin (SKM) Method -/

section SKMMethod

variable {p n : Type*} [Fintype n]

/-- The positive part $(t)_+ = \max(t, 0)$ of a real number $t$. -/
def posPart (t : ℝ) : ℝ :=
  max t 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def (t : ℝ) : posPart t = max t 0 := rfl

/-- The positive part $(t)_+$ is always nonnegative. -/
@[simp]
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t :=
  le_max_right t 0

/-- Every real number is bounded above by its positive part: $t \le (t)_+$. -/
theorem le_posPart (t : ℝ) : t ≤ posPart t :=
  le_max_left t 0

/-- At $t = 0$, $(0)_+ = 0$. -/
@[simp, grind =]
theorem posPart_zero : posPart 0 = 0 :=
  max_self 0

/-- When $t \ge 0$, $(t)_+ = t$. -/
theorem posPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t :=
  max_eq_left ht

/-- When $t \le 0$, $(t)_+ = 0$. -/
theorem posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 :=
  max_eq_right ht

/-- Vanishing characterization of the positive part: $(t)_+ = 0 \iff t \le 0$. -/
@[simp, grind =]
theorem posPart_eq_zero_iff {t : ℝ} : posPart t = 0 ↔ t ≤ 0 :=
  max_eq_right_iff

/-- Strict positivity characterization of the positive part: $0 < (t)_+ \iff 0 < t$. -/
@[simp, grind =]
theorem posPart_pos_iff {t : ℝ} : 0 < posPart t ↔ 0 < t := by
  rw [posPart, lt_max_iff]
  simp

/-- Monotonicity of `posPart`. -/
theorem posPart_mono : Monotone posPart :=
  fun _ _ h ↦ max_le_max_right 0 h

/-- Fundamental identity $(t)_+ \cdot t = (t)_+^2$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem posPart_mul_self (t : ℝ) : posPart t * t = posPart t ^ 2 := by
  rcases le_total t 0 with ht | ht
  · rw [posPart_of_nonpos ht, zero_mul, sq, zero_mul]
  · rw [posPart_of_nonneg ht, sq]

/-- Upper bound $|(t)_+| = (t)_+ \le |t|$ for all $t \in \mathbb{R}$. -/
theorem posPart_le_abs (t : ℝ) : posPart t ≤ |t| :=
  max_le (le_abs_self t) (abs_nonneg t)

/-- The $i$-th linear inequality residual
$r_i(z) = a_i^\top z - b_i = \langle a_i, z \rangle - b_i$. -/
noncomputable def constraintResidual (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z : EuclideanSpace ℝ n) (i : p) : ℝ :=
  ⟪rowVec A i, z⟫ - b.ofLp i

/-- Definitional expansion of `constraintResidual`. -/
theorem constraintResidual_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z : EuclideanSpace ℝ n) (i : p) :
    constraintResidual A b z i = ⟪rowVec A i, z⟫ - b.ofLp i := rfl

/-- The $i$-th linear inequality violation $(a_i^\top z - b_i)_+ = \max(a_i^\top z - b_i, 0)$. -/
noncomputable def constraintViolation (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z : EuclideanSpace ℝ n) (i : p) : ℝ :=
  posPart (constraintResidual A b z i)

/-- Definitional expansion of `constraintViolation`. -/
theorem constraintViolation_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z : EuclideanSpace ℝ n) (i : p) :
    constraintViolation A b z i = posPart (constraintResidual A b z i) := rfl

/-- Every constraint violation is nonnegative. -/
@[simp]
theorem constraintViolation_nonneg (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z : EuclideanSpace ℝ n) (i : p) :
    0 ≤ constraintViolation A b z i :=
  posPart_nonneg _

/-- Characterization of polyhedron membership via nonpositive residuals $a_i^\top z - b_i \le 0$. -/
theorem mem_polyhedron_iff_constraintResidual_nonpos {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {z : EuclideanSpace ℝ n} :
    z ∈ polyhedron A b ↔ ∀ i : p, constraintResidual A b z i ≤ 0 := by
  simp only [mem_polyhedron_iff, constraintResidual_def, sub_nonpos]

/-- Characterization of polyhedron membership via zero constraint violations
$(a_i^\top z - b_i)_+ = 0$. -/
theorem mem_polyhedron_iff_constraintViolation_eq_zero {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {z : EuclideanSpace ℝ n} :
    z ∈ polyhedron A b ↔ ∀ i : p, constraintViolation A b z i = 0 := by
  rw [mem_polyhedron_iff_constraintResidual_nonpos]
  simp only [constraintViolation_def, posPart_eq_zero_iff]

section ArgmaxSelection

/-- On a nonempty finite set $S$, the subset of elements achieving $\max_{i \in S} f(i)$ is
nonempty. -/
theorem filter_eq_sup'_nonempty {S : Finset p} (hS : S.Nonempty) (f : p → ℝ) :
    (S.filter fun i ↦ f i = S.sup' hS f).Nonempty := by
  obtain ⟨i, hiS, hmax⟩ := S.exists_mem_eq_sup' hS f
  exact ⟨i, mem_filter.mpr ⟨hiS, hmax.symm⟩⟩

variable [LinearOrder p]

/-- Canonical $\arg\max_{i \in S} (a_i^\top z - b_i)$ selecting the first index in the nonempty
sampled set $S \subseteq \{1, \ldots, p\}$ that attains the maximum residual. -/
noncomputable def argmaxResidual (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) : p :=
  (S.filter fun i ↦ constraintResidual A b z i =
    S.sup' hS (constraintResidual A b z)).min' (filter_eq_sup'_nonempty hS _)

/-- Definitional expansion of `argmaxResidual`. -/
theorem argmaxResidual_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    argmaxResidual A b S hS z =
      (S.filter fun i ↦ constraintResidual A b z i =
        S.sup' hS (constraintResidual A b z)).min' (filter_eq_sup'_nonempty hS _) := rfl

/-- The selected index `argmaxResidual A b S hS z` belongs to the sampled set $S$. -/
@[simp]
theorem argmaxResidual_mem (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    argmaxResidual A b S hS z ∈ S :=
  (mem_filter.mp (min'_mem _ (filter_eq_sup'_nonempty hS (constraintResidual A b z)))).1

/-- The residual at `argmaxResidual` equals $\max_{i \in S} (a_i^\top z - b_i)$. -/
theorem constraintResidual_argmaxResidual_eq_sup' (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    constraintResidual A b z (argmaxResidual A b S hS z) =
      S.sup' hS (constraintResidual A b z) :=
  (mem_filter.mp (min'_mem _ (filter_eq_sup'_nonempty hS (constraintResidual A b z)))).2

/-- Every index $j \in S$ has residual at most the residual at `argmaxResidual`. -/
theorem le_constraintResidual_argmaxResidual (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) {j : p} (hj : j ∈ S) :
    constraintResidual A b z j ≤ constraintResidual A b z (argmaxResidual A b S hS z) := by
  rw [constraintResidual_argmaxResidual_eq_sup']
  exact le_sup' (constraintResidual A b z) hj

/-- Every index $j \in S$ has violation at most the violation at `argmaxResidual`. -/
theorem le_constraintViolation_argmaxResidual (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) {j : p} (hj : j ∈ S) :
    constraintViolation A b z j ≤ constraintViolation A b z (argmaxResidual A b S hS z) :=
  posPart_mono (le_constraintResidual_argmaxResidual A b S hS z hj)

/-- If $i^* \in S$ strictly dominates the residual of every other $j \in S$, then
`argmaxResidual A b S hS z = i^*`. -/
theorem argmaxResidual_eq_of_strict_max {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {S : Finset p} (hS : S.Nonempty) {z : EuclideanSpace ℝ n} {iStar : p} (hi : iStar ∈ S)
    (hstrict : ∀ j ∈ S, j ≠ iStar → constraintResidual A b z j < constraintResidual A b z iStar) :
    argmaxResidual A b S hS z = iStar := by
  by_contra hne
  have hmem := argmaxResidual_mem A b S hS z
  have hle := le_constraintResidual_argmaxResidual A b S hS z hi
  exact (hstrict _ hmem hne).not_ge hle

/-- Canonical $\arg\max_{i \in S} (a_i^\top z - b_i)_+$ selecting the first index in the nonempty
sampled set $S \subseteq \{1, \ldots, p\}$ that attains the maximum positive violation. -/
noncomputable def argmaxViolation (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) : p :=
  (S.filter fun i ↦ constraintViolation A b z i =
    S.sup' hS (constraintViolation A b z)).min' (filter_eq_sup'_nonempty hS _)

/-- Definitional expansion of `argmaxViolation`. -/
theorem argmaxViolation_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    argmaxViolation A b S hS z =
      (S.filter fun i ↦ constraintViolation A b z i =
        S.sup' hS (constraintViolation A b z)).min' (filter_eq_sup'_nonempty hS _) := rfl

/-- The selected index `argmaxViolation A b S hS z` belongs to the sampled set $S$. -/
@[simp]
theorem argmaxViolation_mem (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    argmaxViolation A b S hS z ∈ S :=
  (mem_filter.mp (min'_mem _ (filter_eq_sup'_nonempty hS (constraintViolation A b z)))).1

/-- The violation at `argmaxViolation` equals $\max_{i \in S} (a_i^\top z - b_i)_+$. -/
theorem constraintViolation_argmaxViolation_eq_sup' (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    constraintViolation A b z (argmaxViolation A b S hS z) =
      S.sup' hS (constraintViolation A b z) :=
  (mem_filter.mp (min'_mem _ (filter_eq_sup'_nonempty hS (constraintViolation A b z)))).2

/-- Every index $j \in S$ has violation at most the violation at `argmaxViolation`. -/
theorem le_constraintViolation_argmaxViolation (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) {j : p} (hj : j ∈ S) :
    constraintViolation A b z j ≤ constraintViolation A b z (argmaxViolation A b S hS z) := by
  rw [constraintViolation_argmaxViolation_eq_sup']
  exact le_sup' (constraintViolation A b z) hj

/-- The maximum violation achieved at `argmaxResidual` coincides with the maximum violation
achieved at `argmaxViolation`. -/
theorem constraintViolation_argmaxResidual_eq_argmaxViolation
    (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    constraintViolation A b z (argmaxResidual A b S hS z) =
      constraintViolation A b z (argmaxViolation A b S hS z) :=
  le_antisymm
    (le_constraintViolation_argmaxViolation A b S hS z (argmaxResidual_mem A b S hS z))
    (le_constraintViolation_argmaxResidual A b S hS z (argmaxViolation_mem A b S hS z))

/-- Whenever at least one constraint in $S$ is strictly violated, `argmaxViolation` and
`argmaxResidual` select the exact same index $i^* \in S$. -/
theorem argmaxViolation_eq_argmaxResidual_of_pos (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (S : Finset p) (hS : S.Nonempty) (z : EuclideanSpace ℝ n)
    (hpos : 0 < constraintViolation A b z (argmaxResidual A b S hS z)) :
    argmaxViolation A b S hS z = argmaxResidual A b S hS z := by
  have hfilt : (S.filter fun i ↦ constraintViolation A b z i =
      S.sup' hS (constraintViolation A b z)) =
    (S.filter fun i ↦ constraintResidual A b z i =
      S.sup' hS (constraintResidual A b z)) := by
    ext i
    simp only [mem_filter, ← constraintViolation_argmaxViolation_eq_sup',
      ← constraintViolation_argmaxResidual_eq_argmaxViolation,
      ← constraintResidual_argmaxResidual_eq_sup']
    refine and_congr_right fun _ ↦ ⟨fun hvi ↦ ?_, fun hri ↦ by rw [constraintViolation_def, hri,
      ← constraintViolation_def]⟩
    have hpos_i : 0 < constraintViolation A b z i := hvi.symm ▸ hpos
    have hri_pos : 0 < constraintResidual A b z i := posPart_pos_iff.mp hpos_i
    have hr_pos : 0 < constraintResidual A b z (argmaxResidual A b S hS z) :=
      posPart_pos_iff.mp hpos
    simpa only [constraintViolation_def, posPart_of_nonneg hri_pos.le,
      posPart_of_nonneg hr_pos.le] using hvi
  simp only [argmaxViolation_def, argmaxResidual_def, hfilt]

end ArgmaxSelection

/-- Single-row Kaczmarz–Motzkin update along row $i$:
$$z \mapsto z - \delta \frac{(a_i^\top z - b_i)_+}{\|a_i\|^2} a_i.$$ -/
noncomputable def skmRowStep (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (i : p) (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  z - (δ * (constraintViolation A b z i / ‖rowVec A i‖ ^ 2)) • rowVec A i

/-- Definitional expansion of `skmRowStep`. -/
theorem skmRowStep_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (i : p) (z : EuclideanSpace ℝ n) :
    skmRowStep A b δ i z =
      z - (δ * (constraintViolation A b z i / ‖rowVec A i‖ ^ 2)) • rowVec A i := rfl

/-- When constraint $i$ is not violated ($(a_i^\top z - b_i)_+ = 0$), `skmRowStep` leaves $z$
unchanged. -/
theorem skmRowStep_of_constraintViolation_eq_zero {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (δ : ℝ) {i : p} {z : EuclideanSpace ℝ n} (h0 : constraintViolation A b z i = 0) :
    skmRowStep A b δ i z = z := by
  simp [skmRowStep, h0]

/-- Every feasible point $z \in \mathcal{P}$ is a fixed point of `skmRowStep` for every row $i$. -/
theorem skmRowStep_of_mem_polyhedron {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (δ : ℝ) (i : p) {z : EuclideanSpace ℝ n} (hz : z ∈ polyhedron A b) :
    skmRowStep A b δ i z = z :=
  skmRowStep_of_constraintViolation_eq_zero δ
    ((mem_polyhedron_iff_constraintViolation_eq_zero.mp hz) i)

/-- At step size $\delta = 0$, `skmRowStep` is the identity. -/
@[simp, grind =]
theorem skmRowStep_zero_step (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (i : p) (z : EuclideanSpace ℝ n) :
    skmRowStep A b 0 i z = z := by
  simp [skmRowStep]

variable [LinearOrder p]

/-- Single-step Sampling Kaczmarz–Motzkin (SKM) update (Equation 4 of `arXiv:2512.10461v1`):
$$z_{k+1} = z_k - \delta \frac{(a_{i^*}^\top z_k - b_{i^*})_+}{\|a_{i^*}\|^2} a_{i^*},$$
where $i^* = \arg\max_{i \in S_k} (a_i^\top z_k - b_i)_+$ on a sampled constraint set $S_k$. -/
noncomputable def skmStep (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (S : Finset p) (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  if hS : S.Nonempty then
    skmRowStep A b δ (argmaxResidual A b S hS z) z
  else
    z

/-- Definitional expansion of `skmStep`. -/
theorem skmStep_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (S : Finset p) (z : EuclideanSpace ℝ n) :
    skmStep A b δ S z =
      if hS : S.Nonempty then
        skmRowStep A b δ (argmaxResidual A b S hS z) z
      else
        z := rfl

/-- Evaluation of `skmStep` on a nonempty sampled set $S$. -/
@[simp, grind =]
theorem skmStep_of_nonempty (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) {S : Finset p} (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    skmStep A b δ S z = skmRowStep A b δ (argmaxResidual A b S hS z) z := by
  simp [skmStep_def, hS]

/-- Equivalence of the SKM single-step update under `argmaxResidual`
($\arg\max (a_i^\top z - b_i)$) and `argmaxViolation` ($\arg\max (a_i^\top z - b_i)_+$): when the
maximum violation is positive both selectors pick the same index, and when it is zero both updates
equal $z$. -/
theorem skmStep_eq_skmRowStep_argmaxViolation (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) {S : Finset p} (hS : S.Nonempty) (z : EuclideanSpace ℝ n) :
    skmStep A b δ S z = skmRowStep A b δ (argmaxViolation A b S hS z) z := by
  rw [skmStep_of_nonempty A b δ hS z]
  rcases eq_or_lt_of_le
      (constraintViolation_nonneg A b z (argmaxResidual A b S hS z)) with h0 | hpos
  · have h0' : constraintViolation A b z (argmaxViolation A b S hS z) = 0 := by
      rw [← constraintViolation_argmaxResidual_eq_argmaxViolation, ← h0]
    rw [skmRowStep_of_constraintViolation_eq_zero δ h0.symm,
      skmRowStep_of_constraintViolation_eq_zero δ h0']
  · rw [argmaxViolation_eq_argmaxResidual_of_pos A b S hS z hpos]

/-- Every feasible point $z \in \mathcal{P}$ is a fixed point of `skmStep`. -/
theorem skmStep_of_mem_polyhedron {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (δ : ℝ) (S : Finset p) {z : EuclideanSpace ℝ n} (hz : z ∈ polyhedron A b) :
    skmStep A b δ S z = z := by
  rw [skmStep_def]
  split_ifs with hS
  · exact skmRowStep_of_mem_polyhedron δ _ hz
  · rfl

/-- The $k$-step SKM iterate sequence $z_k$ starting from $z_0$ along a sampling path
$\omega : \mathbb{N} \to \mathrm{Finset}\ p$. -/
noncomputable def skmIter (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) : ℕ → EuclideanSpace ℝ n
  | 0 => z₀
  | k + 1 => skmStep A b δ (ω k) (skmIter A b δ z₀ ω k)

/-- Initial iterate `skmIter A b δ z₀ ω 0 = z₀`. -/
@[simp, grind =]
theorem skmIter_zero (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) :
    skmIter A b δ z₀ ω 0 = z₀ := rfl

/-- Single-step recurrence `skmIter A b δ z₀ ω (k + 1) = skmStep A b δ (ω k) (skmIter ... k)`. -/
@[simp, grind =]
theorem skmIter_succ (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    skmIter A b δ z₀ ω (k + 1) = skmStep A b δ (ω k) (skmIter A b δ z₀ ω k) := rfl

/-- Every feasible initial point $z_0 \in \mathcal{P}$ remains fixed under `skmIter` for all $k$. -/
theorem skmIter_of_mem_polyhedron {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (δ : ℝ) {z₀ : EuclideanSpace ℝ n} (hz₀ : z₀ ∈ polyhedron A b)
    (ω : ℕ → Finset p) (k : ℕ) :
    skmIter A b δ z₀ ω k = z₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [skmIter_succ, ih, skmStep_of_mem_polyhedron δ (ω k) hz₀]

end SKMMethod

/-! ### Section 4.3 & Appendix A.1.1: Theorem 1 (SKM $L_2$ Projection Approximation) -/

section SKML2Approximation

variable {p n : Type*} [Fintype n]

/-- Auxiliary Lyapunov function $V(z) = \|z - P_{\mathcal{P}}(z_0)\|^2$ measuring the squared
Euclidean distance from $z$ to the $L_2$ projection $P_{\mathcal{P}}(z_0)$ of $z_0$ onto the
feasible polyhedron $\mathcal{P} = \{z : A z \le b\}$. -/
noncomputable def skmLyapunov (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z₀ z : EuclideanSpace ℝ n) : ℝ :=
  ‖z - Metric.nearestPointProj (polyhedron A b) z₀‖ ^ 2

/-- Definitional expansion of `skmLyapunov`. -/
theorem skmLyapunov_def (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z₀ z : EuclideanSpace ℝ n) :
    skmLyapunov A b z₀ z = ‖z - Metric.nearestPointProj (polyhedron A b) z₀‖ ^ 2 := rfl

/-- The auxiliary function $V(z)$ is always nonnegative. -/
theorem skmLyapunov_nonneg (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (z₀ z : EuclideanSpace ℝ n) :
    0 ≤ skmLyapunov A b z₀ z :=
  sq_nonneg _

/-- At the initial point $z_0$, when $\mathcal{P}$ is nonempty,
$V(z_0) = \|z_0 - P_{\mathcal{P}}(z_0)\|^2 = d(z_0, \mathcal{P})^2$. -/
theorem skmLyapunov_self {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (hP : (polyhedron A b).Nonempty) (z₀ : EuclideanSpace ℝ n) :
    skmLyapunov A b z₀ z₀ = Metric.infDist z₀ (polyhedron A b) ^ 2 := by
  rw [skmLyapunov_def,
    norm_sub_nearestPointProj_eq_infDist_of_nonempty_isClosed hP (isClosed_polyhedron A b) z₀]

/-- Exact squared-norm expansion for a single-row Kaczmarz–Motzkin step (Appendix A.1.1,
Equation 11): for any anchor $z^* \in \mathbb{R}^n$ and row $i$ with $a_i \neq 0$,
$$\|z_{k+1} - z^*\|^2 = \|z_k - z^*\|^2 + \delta^2 \frac{(a_i^\top z_k - b_i)_+^2}{\|a_i\|^2}
  - 2 \delta \frac{(a_i^\top z_k - b_i)_+}{\|a_i\|^2} \langle a_i, z_k - z^* \rangle.$$ -/
theorem norm_skmRowStep_sub_sq (A : Matrix p n ℝ) (b : EuclideanSpace ℝ p)
    (δ : ℝ) (i : p) (z zStar : EuclideanSpace ℝ n) (ha : rowVec A i ≠ 0) :
    ‖skmRowStep A b δ i z - zStar‖ ^ 2 =
      ‖z - zStar‖ ^ 2 +
        δ ^ 2 * (constraintViolation A b z i ^ 2 / ‖rowVec A i‖ ^ 2) -
        2 * δ * (constraintViolation A b z i / ‖rowVec A i‖ ^ 2) *
          ⟪rowVec A i, z - zStar⟫ := by
  have hnorm_ne : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set c : ℝ := δ * (constraintViolation A b z i / ‖rowVec A i‖ ^ 2)
  have hsub : skmRowStep A b δ i z - zStar = (z - zStar) - c • rowVec A i := by
    rw [skmRowStep_def, sub_right_comm]
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm (z - zStar)]
  dsimp [c]
  field_simp [hnorm_ne]
  ring

/-- For any feasible point $z^* \in \mathcal{P} = \{z : A z \le b\}$, $a_i^\top z^* \le b_i$, so
$\langle a_i, z - z^* \rangle \ge a_i^\top z - b_i$ (Appendix A.1.1, line 127). -/
theorem constraintResidual_le_inner_sub_of_mem_polyhedron
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (i : p) (z : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b) :
    constraintResidual A b z i ≤ ⟪rowVec A i, z - zStar⟫ := by
  rw [constraintResidual_def, inner_sub_right]
  linarith [hzStar i]

/-- For any feasible point $z^* \in \mathcal{P}$, multiplying
$\langle a_i, z - z^* \rangle \ge a_i^\top z - b_i$ by
$(a_i^\top z - b_i)_+ / \|a_i\|^2 \ge 0$ yields (Appendix A.1.1, line 130):
$$\frac{(a_i^\top z - b_i)_+ ^ 2}{\|a_i\|^2} \le
  \frac{(a_i^\top z - b_i)_+}{\|a_i\|^2} \langle a_i, z - z^* \rangle.$$ -/
theorem div_constraintViolation_sq_le_inner_sub_of_mem_polyhedron
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (i : p) (z : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b) :
    constraintViolation A b z i ^ 2 / ‖rowVec A i‖ ^ 2 ≤
      (constraintViolation A b z i / ‖rowVec A i‖ ^ 2) * ⟪rowVec A i, z - zStar⟫ := by
  have h1 := constraintResidual_le_inner_sub_of_mem_polyhedron i z hzStar
  have h2 : constraintViolation A b z i ^ 2 ≤
      constraintViolation A b z i * ⟪rowVec A i, z - zStar⟫ := by
    rw [constraintViolation_def, ← posPart_mul_self]
    exact mul_le_mul_of_nonneg_left h1 (posPart_nonneg _)
  calc constraintViolation A b z i ^ 2 / ‖rowVec A i‖ ^ 2
      ≤ (constraintViolation A b z i * ⟪rowVec A i, z - zStar⟫) / ‖rowVec A i‖ ^ 2 :=
        div_le_div_of_nonneg_right h2 (sq_nonneg _)
    _ = (constraintViolation A b z i / ‖rowVec A i‖ ^ 2) * ⟪rowVec A i, z - zStar⟫ :=
        mul_div_right_comm _ _ _

/-- **Single-row Fejér monotonicity descent** (Appendix A.1.1, line 133 & Appendix A.2, Lemma 1):
for any feasible point $z^* \in \mathcal{P}$ and $\delta \ge 0$,
$$\|\mathrm{skmRowStep}(z) - z^*\|^2 \le
  \|z - z^*\|^2 - \delta(2 - \delta) \frac{(a_i^\top z - b_i)_+^2}{\|a_i\|^2}.$$ -/
theorem norm_skmRowStep_sub_sq_le {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {δ : ℝ} (hδ : 0 ≤ δ) (i : p) (z : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b) :
    ‖skmRowStep A b δ i z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - δ * (2 - δ) * (constraintViolation A b z i ^ 2 / ‖rowVec A i‖ ^ 2) := by
  by_cases ha : rowVec A i = 0
  · simp [skmRowStep_def, ha]
  · rw [norm_skmRowStep_sub_sq A b δ i z zStar ha]
    have hinner := div_constraintViolation_sq_le_inner_sub_of_mem_polyhedron i z hzStar
    have hmul : 2 * δ * (constraintViolation A b z i ^ 2 / ‖rowVec A i‖ ^ 2) ≤
        2 * δ * ((constraintViolation A b z i / ‖rowVec A i‖ ^ 2) *
          ⟪rowVec A i, z - zStar⟫) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    linarith

variable [LinearOrder p]

/-- **Single-step SKM Fejér monotonicity descent** (Appendix A.1.1, line 133 & Lemma 1):
for any feasible point $z^* \in \mathcal{P}$, nonempty sampled set $S_k$, and $\delta \ge 0$,
$$\|z_{k+1} - z^*\|^2 \le
  \|z_k - z^*\|^2 - \delta(2 - \delta) \frac{(a_{i^*}^\top z_k - b_{i^*})_+^2}{\|a_{i^*}\|^2}.$$ -/
theorem norm_skmStep_sub_sq_le {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {δ : ℝ} (hδ : 0 ≤ δ) {S : Finset p} (hS : S.Nonempty) (z : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b) :
    ‖skmStep A b δ S z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 -
        δ * (2 - δ) *
          (constraintViolation A b z (argmaxResidual A b S hS z) ^ 2 /
            ‖rowVec A (argmaxResidual A b S hS z)‖ ^ 2) := by
  rw [skmStep_of_nonempty A b δ hS z]
  exact norm_skmRowStep_sub_sq_le hδ (argmaxResidual A b S hS z) z hzStar

/-- For any feasible point $z^* \in \mathcal{P}$, sampled set $S$, and step size
$0 \le \delta \le 2$, $\|\mathrm{skmStep}(z) - z^*\| \le \|z - z^*\|$. -/
theorem norm_skmStep_sub_le_of_mem_polyhedron {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) (S : Finset p) (z : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b) :
    ‖skmStep A b δ S z - zStar‖ ≤ ‖z - zStar‖ := by
  rw [skmStep_def]
  split_ifs with hS
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hstep := norm_skmRowStep_sub_sq_le hδ₀ (argmaxResidual A b S hS z) z hzStar
    have hnonneg : 0 ≤ δ * (2 - δ) *
        (constraintViolation A b z (argmaxResidual A b S hS z) ^ 2 /
          ‖rowVec A (argmaxResidual A b S hS z)‖ ^ 2) :=
      mul_nonneg (mul_nonneg hδ₀ (sub_nonneg.mpr hδ₂)) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  · exact le_rfl

/-- By induction on $k$, for any feasible point $z^* \in \mathcal{P}$ and $0 \le \delta \le 2$,
the $k$-step SKM iterate satisfies $\|z_k - z^*\| \le \|z_0 - z^*\|$. -/
theorem norm_skmIter_sub_le_of_mem_polyhedron {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) (z₀ : EuclideanSpace ℝ n)
    {zStar : EuclideanSpace ℝ n} (hzStar : zStar ∈ polyhedron A b)
    (ω : ℕ → Finset p) (k : ℕ) :
    ‖skmIter A b δ z₀ ω k - zStar‖ ≤ ‖z₀ - zStar‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [skmIter_succ]
    exact (norm_skmStep_sub_le_of_mem_polyhedron hδ₀ hδ₂ (ω k) _ hzStar).trans ih

/-- **Single-step Lyapunov descent** (Appendix A.1.1, lines 133–135): when $\mathcal{P}$ is nonempty
and $0 \le \delta \le 2$, the auxiliary function $V(z) = \|z - P_{\mathcal{P}}(z_0)\|^2$ is
monotonically nonincreasing under `skmStep`: $V(z_{k+1}) \le V(z_k)$. -/
theorem skmLyapunov_skmStep_le {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (hP : (polyhedron A b).Nonempty) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (S : Finset p) (z₀ z : EuclideanSpace ℝ n) :
    skmLyapunov A b z₀ (skmStep A b δ S z) ≤ skmLyapunov A b z₀ z := by
  have hproj : Metric.nearestPointProj (polyhedron A b) z₀ ∈ polyhedron A b :=
    nearestPointProj_mem_of_nonempty_isClosed hP (isClosed_polyhedron A b) z₀
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_skmStep_sub_le_of_mem_polyhedron hδ₀ hδ₂ S z hproj) 2

/-- **Multi-step Lyapunov bound** (Appendix A.1.1, Equation 14): for $0 \le \delta \le 2$ and
nonempty $\mathcal{P}$, $V(z_k) \le V(z_0) = d(z_0, \mathcal{P})^2$ for every $k \in \mathbb{N}$
and every sampling sequence $\omega$. -/
theorem skmLyapunov_skmIter_le {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (hP : (polyhedron A b).Nonempty) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    skmLyapunov A b z₀ (skmIter A b δ z₀ ω k) ≤ Metric.infDist z₀ (polyhedron A b) ^ 2 := by
  rw [← skmLyapunov_self hP z₀]
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [skmIter_succ]
    exact (skmLyapunov_skmStep_le hP hδ₀ hδ₂ (ω k) z₀ _).trans ih

/-- Along every sampling sequence $\omega$, the distance from $z_k$ to the $L_2$ projection
$P_{\mathcal{P}}(z_0)$ is bounded by $d(z_0, \mathcal{P})$. -/
theorem norm_skmIter_sub_nearestPointProj_le {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (hP : (polyhedron A b).Nonempty) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    ‖skmIter A b δ z₀ ω k - Metric.nearestPointProj (polyhedron A b) z₀‖ ≤
      Metric.infDist z₀ (polyhedron A b) := by
  have hproj : Metric.nearestPointProj (polyhedron A b) z₀ ∈ polyhedron A b :=
    nearestPointProj_mem_of_nonempty_isClosed hP (isClosed_polyhedron A b) z₀
  calc ‖skmIter A b δ z₀ ω k - Metric.nearestPointProj (polyhedron A b) z₀‖
      ≤ ‖z₀ - Metric.nearestPointProj (polyhedron A b) z₀‖ :=
        norm_skmIter_sub_le_of_mem_polyhedron hδ₀ hδ₂ z₀ hproj ω k
    _ = Metric.infDist z₀ (polyhedron A b) :=
        norm_sub_nearestPointProj_eq_infDist_of_nonempty_isClosed hP (isClosed_polyhedron A b) z₀

/-- Pointwise triangle-inequality distance bound: along every sampling sequence $\omega$,
$d(z_k, z_0) \le 2 \cdot d(z_0, \mathcal{P})$. -/
theorem dist_skmIter_le_two_mul_infDist {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p}
    (hP : (polyhedron A b).Nonempty) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (z₀ : EuclideanSpace ℝ n) (ω : ℕ → Finset p) (k : ℕ) :
    dist (skmIter A b δ z₀ ω k) z₀ ≤ 2 * Metric.infDist z₀ (polyhedron A b) := by
  have h1 := norm_skmIter_sub_nearestPointProj_le hP hδ₀ hδ₂ z₀ ω k
  have h2 := dist_nearestPointProj_eq_infDist_of_nonempty_isClosed hP (isClosed_polyhedron A b) z₀
  rw [dist_comm] at h2
  calc dist (skmIter A b δ z₀ ω k) z₀
      ≤ dist (skmIter A b δ z₀ ω k) (Metric.nearestPointProj (polyhedron A b) z₀) +
          dist (Metric.nearestPointProj (polyhedron A b) z₀) z₀ :=
        dist_triangle _ _ _
    _ = ‖skmIter A b δ z₀ ω k - Metric.nearestPointProj (polyhedron A b) z₀‖ +
          dist (Metric.nearestPointProj (polyhedron A b) z₀) z₀ := by
        rw [dist_eq_norm]
    _ ≤ Metric.infDist z₀ (polyhedron A b) + Metric.infDist z₀ (polyhedron A b) := by
        linarith
    _ = 2 * Metric.infDist z₀ (polyhedron A b) := by ring

/-- **Expected Lyapunov bound** (Appendix A.1.1, Equation 14): for any finite probability
distribution $(P(\omega))_{\omega \in \Omega}$ over sampling sequences ($P(\omega) \ge 0$,
$\sum_{\omega \in \Omega} P(\omega) = 1$),
$$\mathbb{E}_\omega[V(z_k(\omega))] \le V(z_0) = d(z_0, \mathcal{P})^2.$$ -/
theorem expected_skmLyapunov_le {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (hP : (polyhedron A b).Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (z₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * skmLyapunov A b z₀ (skmIter A b δ z₀ (sample ω) k) ≤
      Metric.infDist z₀ (polyhedron A b) ^ 2 := by
  calc ∑ ω, P ω * skmLyapunov A b z₀ (skmIter A b δ z₀ (sample ω) k)
      ≤ ∑ ω, P ω * Metric.infDist z₀ (polyhedron A b) ^ 2 :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (skmLyapunov_skmIter_le hP hδ₀ hδ₂ z₀ (sample ω) k) (hP_nonneg ω)
    _ = (∑ ω, P ω) * Metric.infDist z₀ (polyhedron A b) ^ 2 := by rw [← Finset.sum_mul]
    _ = Metric.infDist z₀ (polyhedron A b) ^ 2 := by rw [hP_sum, one_mul]

/-- **Jensen / Cauchy–Schwarz expectation bound** (Appendix A.1.1, Equation 15): for any finite
probability distribution $(P(\omega))_{\omega \in \Omega}$ over sampling sequences,
$$\mathbb{E}_\omega[\|z_k(\omega) - P_{\mathcal{P}}(z_0)\|] \le
  \sqrt{\mathbb{E}_\omega[\|z_k(\omega) - P_{\mathcal{P}}(z_0)\|^2]} \le d(z_0, \mathcal{P}).$$ -/
theorem expected_norm_skmIter_sub_proj_le {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (hP : (polyhedron A b).Nonempty)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (z₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * ‖skmIter A b δ z₀ (sample ω) k - Metric.nearestPointProj (polyhedron A b) z₀‖ ≤
      Real.sqrt (∑ ω, P ω * skmLyapunov A b z₀ (skmIter A b δ z₀ (sample ω) k)) ∧
    Real.sqrt (∑ ω, P ω * skmLyapunov A b z₀ (skmIter A b δ z₀ (sample ω) k)) ≤
      Metric.infDist z₀ (polyhedron A b) := by
  refine ⟨?_, ?_⟩
  · have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun ω ↦ Real.sqrt (P ω))
      (fun ω ↦ Real.sqrt (P ω) *
        ‖skmIter A b δ z₀ (sample ω) k - Metric.nearestPointProj (polyhedron A b) z₀‖)
    have h1 : (∑ ω, Real.sqrt (P ω) * (Real.sqrt (P ω) *
        ‖skmIter A b δ z₀ (sample ω) k - Metric.nearestPointProj (polyhedron A b) z₀‖)) =
      ∑ ω, P ω *
        ‖skmIter A b δ z₀ (sample ω) k - Metric.nearestPointProj (polyhedron A b) z₀‖ := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hP_nonneg ω)]
    have h2 : (∑ ω, Real.sqrt (P ω) ^ 2) = 1 := by
      rw [← hP_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hP_nonneg ω)
    have h3 : (∑ ω, (Real.sqrt (P ω) *
        ‖skmIter A b δ z₀ (sample ω) k - Metric.nearestPointProj (polyhedron A b) z₀‖) ^ 2) =
      ∑ ω, P ω * skmLyapunov A b z₀ (skmIter A b δ z₀ (sample ω) k) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hP_nonneg ω), skmLyapunov_def]
    rw [h1, h2, h3, Real.sqrt_one, one_mul] at hcs
    exact hcs
  · rw [← Real.sqrt_sq Metric.infDist_nonneg]
    exact Real.sqrt_le_sqrt (expected_skmLyapunov_le P hP_nonneg hP_sum hP hδ₀ hδ₂ z₀ sample k)

/-- **Theorem 1: SKM $L_2$ Projection Approximation** (`\label{thm:skm-l2}`, Section 4.3,
Equation 5, and `\label{thm:appendix-skm-l2}`, Appendix A.1.1, lines 108–148):
For the linear inequality system $A z \le b$ with nonempty feasible region
$\mathcal{P} = \{z \in \mathbb{R}^n : A z \le b\}$ and step size $0 < \delta < 2$, the SKM method
starting from $z_0$ satisfies
$$\mathbb{E}_\omega[d(z_k(\omega), z_0)] \le 2 \cdot d(z_0, \mathcal{P})$$
for every iteration $k \in \mathbb{N}$ and every probability distribution $P$ over sampling
paths. -/
theorem skm_expected_dist_le_two_mul_infDist {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (hP : (polyhedron A b).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (z₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ) :
    ∑ ω, P ω * dist (skmIter A b δ z₀ (sample ω) k) z₀ ≤
      2 * Metric.infDist z₀ (polyhedron A b) := by
  calc ∑ ω, P ω * dist (skmIter A b δ z₀ (sample ω) k) z₀
      ≤ ∑ ω, P ω * (2 * Metric.infDist z₀ (polyhedron A b)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (dist_skmIter_le_two_mul_infDist hP hδ₀.le hδ₂.le z₀ (sample ω) k) (hP_nonneg ω)
    _ = (∑ ω, P ω) * (2 * Metric.infDist z₀ (polyhedron A b)) := by rw [← Finset.sum_mul]
    _ = 2 * Metric.infDist z₀ (polyhedron A b) := by rw [hP_sum, one_mul]

/-- **Theorem 1 (Measure-Theoretic Probability Space Formulation)** (`\label{thm:skm-l2}` and
`\label{thm:appendix-skm-l2}`): on any probability space $(\Omega, \mu)$ with a measurable sampling
process $\omega \mapsto z_k(\omega)$, the Bochner expected distance satisfies
$$\int \mathrm{dist}(z_k(\omega), z_0)\,d\mu(\omega) \le 2 \cdot d(z_0, \mathcal{P}).$$ -/
theorem integral_dist_skmIter_le_two_mul_infDist {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Matrix p n ℝ} {b : EuclideanSpace ℝ p} (hP : (polyhedron A b).Nonempty)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (z₀ : EuclideanSpace ℝ n) (sample : Ω → ℕ → Finset p) (k : ℕ)
    (hint : Integrable (fun ω ↦ dist (skmIter A b δ z₀ (sample ω) k) z₀) μ) :
    (∫ ω, dist (skmIter A b δ z₀ (sample ω) k) z₀ ∂μ) ≤
      2 * Metric.infDist z₀ (polyhedron A b) := by
  calc (∫ ω, dist (skmIter A b δ z₀ (sample ω) k) z₀ ∂μ)
      ≤ ∫ _, 2 * Metric.infDist z₀ (polyhedron A b) ∂μ :=
        integral_mono_ae hint (integrable_const _)
          (Filter.Eventually.of_forall fun ω ↦
            dist_skmIter_le_two_mul_infDist hP hδ₀.le hδ₂.le z₀ (sample ω) k)
    _ = 2 * Metric.infDist z₀ (polyhedron A b) := by simp

end SKML2Approximation

end Papers.arxiv_2512_10461
