module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh R. Agrawal, Haejoon Lee, Dimitra
   Panagou, "Reformulations of Quadratic Programs for Lipschitz Continuity", arXiv:2508.18530v1,
   https://arxiv.org/abs/2508.18530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18530.BallProjection
public import Papers.arxiv_2508_18530.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratically Constrained Quadratic Program Reformulation Conjecture

Formalization of Section III.C ("A Conjecture") of Devansh R. Agrawal, Haejoon Lee, and
Dimitra Panagou, *"Reformulations of Quadratic Programs for Lipschitz Continuity"*
(`arXiv:2508.18530v1`), under standard Lean axioms:

- **QCQP constraints and ball form**: `Papers.arxiv_2508_18530.qcqpConstraintFun`,
  `Papers.arxiv_2508_18530.qcqpFeasibleSet`, `Papers.arxiv_2508_18530.qcqpBallCenter`,
  `Papers.arxiv_2508_18530.qcqpBallRadiusSq`,
  `Papers.arxiv_2508_18530.qcqpConstraintFun_eq_norm_sub_sq_sub`, and
  `Papers.arxiv_2508_18530.mem_qcqpFeasibleSet_iff_norm_sub_sq_le`.
- **Unconditional proofs of Conjecture 1, Claims 1 and 2**:
  `Papers.arxiv_2508_18530.qcqpBallRadiusSq_ge_sq`,
  `Papers.arxiv_2508_18530.self_mem_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.isClosed_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.convex_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.qcqpMinimizer`,
  `Papers.arxiv_2508_18530.existsUnique_mem_qcqpMinimizerSet`,
  `Papers.arxiv_2508_18530.qpMinimizerSet_qcqpFeasibleSet_eq_singleton`,
  `Papers.arxiv_2508_18530.qcqpFeasibleSet_subset_paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.qcqpMinimizer_mem_paramPolyhedralSet`, and
  `Papers.arxiv_2508_18530.qcqp_unique_minimizer_and_mem_polyhedralSet`.
- **Conjecture 1, Claim 3 statement, unconditional `p = 1` case, and general disproof**:
  `Papers.arxiv_2508_18530.QcqpLipschitzConjectureFor`,
  `Papers.arxiv_2508_18530.QcqpLipschitzConjecture`,
  `Papers.arxiv_2508_18530.qcqpLipschitzConjectureFor_one`,
  `Papers.arxiv_2508_18530.qcqp_one_constraint_witness`,
  `Papers.arxiv_2508_18530.not_isLocallyLipschitzAtWithin_qcqpTangentExample`, and
  `Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture` (`n = 1`, `m = 2`, `p = 2`, `k = 1`).
- **Discontinuity counterexample for unsquared constraints**:
  `Papers.arxiv_2508_18530.unsquaredQcqpConstraintFun`,
  `Papers.arxiv_2508_18530.unsquaredQcqpFeasibleSet`, and
  `Papers.arxiv_2508_18530.not_continuousWithinAt_unsquaredQcqpExample` (`n = 1`, `m = 2`,
  `p = 2`, `k = 1 / 2`).

## Main declarations

- `Papers.arxiv_2508_18530.qcqpConstraintFun`, `Papers.arxiv_2508_18530.qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.qcqpBallCenter`, `Papers.arxiv_2508_18530.qcqpBallRadiusSq`,
  `Papers.arxiv_2508_18530.qcqpConstraintFun_eq_norm_sub_sq_sub`,
  `Papers.arxiv_2508_18530.mem_qcqpFeasibleSet_iff_norm_sub_sq_le`.
- `Papers.arxiv_2508_18530.qcqpBallRadiusSq_ge_sq`,
  `Papers.arxiv_2508_18530.self_mem_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.isClosed_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.convex_qcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.qcqpMinimizer`,
  `Papers.arxiv_2508_18530.existsUnique_mem_qcqpMinimizerSet`,
  `Papers.arxiv_2508_18530.qpMinimizerSet_qcqpFeasibleSet_eq_singleton`,
  `Papers.arxiv_2508_18530.qcqpFeasibleSet_subset_paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.qcqpMinimizer_mem_paramPolyhedralSet`,
  `Papers.arxiv_2508_18530.qcqp_unique_minimizer_and_mem_polyhedralSet`.
- `Papers.arxiv_2508_18530.QcqpLipschitzConjectureFor`,
  `Papers.arxiv_2508_18530.QcqpLipschitzConjecture`,
  `Papers.arxiv_2508_18530.qcqpLipschitzConjectureFor_one`,
  `Papers.arxiv_2508_18530.qcqp_one_constraint_witness`,
  `Papers.arxiv_2508_18530.not_isLocallyLipschitzAtWithin_qcqpTangentExample`,
  `Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture`.
- `Papers.arxiv_2508_18530.unsquaredQcqpConstraintFun`,
  `Papers.arxiv_2508_18530.unsquaredQcqpFeasibleSet`,
  `Papers.arxiv_2508_18530.not_continuousWithinAt_unsquaredQcqpExample`.

## Source correspondence

All references correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`, Section III.C):

- Equations `\label{eqn:h_i}` and `\label{eqn:qcqp}`: `qcqpConstraintFun`, `qcqpFeasibleSet`,
  `qcqpBallCenter`, `qcqpBallRadiusSq`, `qcqpConstraintFun_eq_norm_sub_sq_sub`,
  `mem_qcqpFeasibleSet_iff_norm_sub_sq_le`.
- Conjecture 1 `\label{conjecture:qcqp}` (Claims 1 and 2, proved unconditionally):
  `qcqpBallRadiusSq_ge_sq`, `self_mem_qcqpFeasibleSet`, `isClosed_qcqpFeasibleSet`,
  `convex_qcqpFeasibleSet`, `qcqpMinimizer`, `existsUnique_mem_qcqpMinimizerSet`,
  `qpMinimizerSet_qcqpFeasibleSet_eq_singleton`, `qcqpFeasibleSet_subset_paramPolyhedralSet`,
  `qcqpMinimizer_mem_paramPolyhedralSet`, `qcqp_unique_minimizer_and_mem_polyhedralSet`.
- Conjecture 1 `\label{conjecture:qcqp}` (Claim 3 statement, `p = 1` proof, and `p = 2` disproof):
  `QcqpLipschitzConjectureFor`, `QcqpLipschitzConjecture`, `qcqpLipschitzConjectureFor_one`,
  `qcqp_one_constraint_witness`, `not_isLocallyLipschitzAtWithin_qcqpTangentExample`,
  `not_qcqpLipschitzConjecture`.
- Unsquared-norm discontinuity remark (Section III.C, final paragraph):
  `unsquaredQcqpConstraintFun`, `unsquaredQcqpFeasibleSet`,
  `not_continuousWithinAt_unsquaredQcqpExample`.

## Formalization notes

Claim 3 of Conjecture 1 (`\label{conjecture:qcqp}` in `root.tex`,
`arXiv:2508.18530v1`) asserts that for general $p \ge 1$ and $k > 0$, the QCQP minimizer map
$\pi_{\mathrm{qcqp}}$ is Lipschitz on $\mathcal{X}$ under Assumptions 1 and 2. While Claims 1 and 2
hold unconditionally for all $p$ and Claim 3 holds unconditionally when $p = 1$
(`Papers.arxiv_2508_18530.qcqpLipschitzConjectureFor_one`), Claim 3 fails for $p = 2$: two
externally tangent balls (`n = 1`, `m = 2`, `p = 2`, `k = 1`,
`Papers.arxiv_2508_18530.not_isLocallyLipschitzAtWithin_qcqpTangentExample`) produce a minimizer
trajectory with $\sqrt{t}$ vertical cusp at $t = 0$, refuting
`Papers.arxiv_2508_18530.QcqpLipschitzConjecture`
(`Papers.arxiv_2508_18530.not_qcqpLipschitzConjecture`).
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal Topology

/-! ### QCQP constraint functions and completion-of-the-square ball form -/

section QcqpConstraints

/-- Quadratically constrained quadratic program constraint function
$h_i(x, u) = \|u - \pi_{\mathrm{f}}(x)\|^2 - 2k (b_i(x) - \langle a_i(x), u \rangle)$. -/
@[expose] noncomputable def qcqpConstraintFun {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - π_f x‖ ^ 2 - 2 * k * (b i x - inner ℝ (a i x) u)

/-- Definitional expansion of `qcqpConstraintFun`. -/
theorem qcqpConstraintFun_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    qcqpConstraintFun k a b π_f i x u =
      ‖u - π_f x‖ ^ 2 - 2 * k * (b i x - inner ℝ (a i x) u) :=
  rfl

/-- QCQP feasible set
$\Phi_{\mathrm{qcqp}}(x) = \{u \in \mathbb{R}^m \mid \forall i,\, h_i(x, u) \le 0\}$. -/
@[expose] def qcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin p, qcqpConstraintFun k a b π_f i x u ≤ 0}

/-- Definitional expansion of `qcqpFeasibleSet`. -/
theorem qcqpFeasibleSet_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    qcqpFeasibleSet k a b π_f x =
      {u | ∀ i : Fin p, qcqpConstraintFun k a b π_f i x u ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_qcqpFeasibleSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ qcqpFeasibleSet k a b π_f x ↔
      ∀ i : Fin p, qcqpConstraintFun k a b π_f i x u ≤ 0 :=
  Iff.rfl

/-- Ball center $c_i(x) = \pi_{\mathrm{f}}(x) - k a_i(x)$ for the completed-square QCQP ball. -/
@[expose] noncomputable def qcqpBallCenter {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  π_f x - k • a i x

/-- Definitional expansion of `qcqpBallCenter`. -/
theorem qcqpBallCenter_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpBallCenter k a π_f i x = π_f x - k • a i x :=
  rfl

/-- Squared ball radius $d_i(x) = k^2 + 2k (b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle)$
for the completed-square QCQP ball. -/
@[expose] noncomputable def qcqpBallRadiusSq {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  k ^ 2 + 2 * k * (b i x - inner ℝ (a i x) (π_f x))

/-- Definitional expansion of `qcqpBallRadiusSq`. -/
theorem qcqpBallRadiusSq_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpBallRadiusSq k a b π_f i x =
      k ^ 2 + 2 * k * (b i x - inner ℝ (a i x) (π_f x)) :=
  rfl

/-- Exact completion-of-the-square identity for $h_i(x, u)$ when $\|a_i(x)\| = 1$:
$h_i(x, u) = \|u - c_i(x)\|^2 - d_i(x)$. -/
theorem qcqpConstraintFun_eq_norm_sub_sq_sub {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {i : Fin p} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (ha : ‖a i x‖ = 1) :
    qcqpConstraintFun k a b π_f i x u =
      ‖u - qcqpBallCenter k a π_f i x‖ ^ 2 - qcqpBallRadiusSq k a b π_f i x := by
  rw [qcqpConstraintFun_def, qcqpBallCenter_def, qcqpBallRadiusSq_def]
  have hsplit : u - (π_f x - k • a i x) = (u - π_f x) + k • a i x := by abel
  rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, one_pow,
    mul_one, inner_smul_right, inner_sub_left, real_inner_comm (π_f x) (a i x),
    real_inner_comm u (a i x)]
  ring

/-- Completion-of-the-square ball characterization of membership in $\Phi_{\mathrm{qcqp}}(x)$
when every constraint normal has unit Euclidean norm ($\|a_i(x)\| = 1$). -/
theorem mem_qcqpFeasibleSet_iff_norm_sub_sq_le {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (ha : ∀ i : Fin p, ‖a i x‖ = 1) :
    u ∈ qcqpFeasibleSet k a b π_f x ↔
      ∀ i : Fin p, ‖u - qcqpBallCenter k a π_f i x‖ ^ 2 ≤ qcqpBallRadiusSq k a b π_f i x := by
  simp only [mem_qcqpFeasibleSet]
  refine forall_congr' fun i ↦ ?_
  rw [qcqpConstraintFun_eq_norm_sub_sq_sub (ha i), sub_nonpos]

end QcqpConstraints

/-! ### Unconditional proofs of Conjecture 1, Claims 1 and 2 -/

section ClaimsOneAndTwo

/-- When $0 < k$ and $\pi_{\mathrm{f}}(x) \in K(x)$, each squared ball radius satisfies
$k^2 \le d_i(x)$. -/
theorem qcqpBallRadiusSq_ge_sq {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 < k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) (i : Fin p) :
    k ^ 2 ≤ qcqpBallRadiusSq k a b π_f i x := by
  rw [qcqpBallRadiusSq_def]
  have hslack : 0 ≤ b i x - inner ℝ (a i x) (π_f x) :=
    sub_nonneg.mpr (mem_paramPolyhedralSet.mp hmem i)
  nlinarith

/-- If $\pi_{\mathrm{f}}(x) \in K(x)$ and $0 \le k$, then $\pi_{\mathrm{f}}(x)$ lies in the QCQP
feasible set $\Phi_{\mathrm{qcqp}}(x)$. Note: in the paper, $0 < k$ is standing. -/
theorem self_mem_qcqpFeasibleSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 ≤ k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    π_f x ∈ qcqpFeasibleSet k a b π_f x := by
  rw [mem_qcqpFeasibleSet]
  intro i
  rw [qcqpConstraintFun_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_sub]
  have hslack : 0 ≤ b i x - inner ℝ (a i x) (π_f x) :=
    sub_nonneg.mpr (mem_paramPolyhedralSet.mp hmem i)
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two hk) hslack)

private lemma norm_sub_convex_comb {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v c : E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    ‖α • u + β • v - c‖ ≤ α * ‖u - c‖ + β * ‖v - c‖ := by
  have hcomb : α • u + β • v - c = α • (u - c) + β • (v - c) := by
    nth_rw 1 [← one_smul ℝ c, ← hαβ]; module
  calc
    ‖α • u + β • v - c‖ = ‖α • (u - c) + β • (v - c)‖ := by rw [hcomb]
    _ ≤ ‖α • (u - c)‖ + ‖β • (v - c)‖ := norm_add_le _ _
    _ = α * ‖u - c‖ + β * ‖v - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]

private lemma affine_slack_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a u v : E) (b : ℝ) {α β : ℝ} (hαβ : α + β = 1) :
    b - inner ℝ a (α • u + β • v) = α * (b - inner ℝ a u) + β * (b - inner ℝ a v) := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nth_rw 1 [← one_mul b, ← hαβ]; ring

private lemma qcqpConstraintFun_continuous {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ qcqpConstraintFun k a b π_f i x u) := by
  simp only [qcqpConstraintFun_def]
  exact ((continuous_id.sub continuous_const).norm.pow 2).sub
    (continuous_const.mul (continuous_const.sub (continuous_const.inner continuous_id)))

private lemma qcqpConstraintFun_convexOn {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (fun u : EuclideanSpace ℝ (Fin m) ↦ qcqpConstraintFun k a b π_f i x u) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [qcqpConstraintFun_def, smul_eq_mul]
  have hnorm := norm_sub_convex_comb u v (π_f x) hα hβ hαβ
  have hnonneg : 0 ≤ α * β * (‖u - π_f x‖ - ‖v - π_f x‖) ^ 2 :=
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
  have hnorm_sq : ‖α • u + β • v - π_f x‖ ^ 2 ≤ (α * ‖u - π_f x‖ + β * ‖v - π_f x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hid : α * ‖u - π_f x‖ ^ 2 + β * ‖v - π_f x‖ ^ 2 -
      (α * ‖u - π_f x‖ + β * ‖v - π_f x‖) ^ 2 = α * β * (‖u - π_f x‖ - ‖v - π_f x‖) ^ 2 := by
    calc
      α * ‖u - π_f x‖ ^ 2 + β * ‖v - π_f x‖ ^ 2 - (α * ‖u - π_f x‖ + β * ‖v - π_f x‖) ^ 2
        = (α + β) * (α * ‖u - π_f x‖ ^ 2 + β * ‖v - π_f x‖ ^ 2) -
            (α * ‖u - π_f x‖ + β * ‖v - π_f x‖) ^ 2 := by rw [hαβ, one_mul]
      _ = α * β * (‖u - π_f x‖ - ‖v - π_f x‖) ^ 2 := by ring
  rw [affine_slack_comb (a i x) u v (b i x) hαβ]
  nlinarith

/-- Closedness of the QCQP feasible set $\Phi_{\mathrm{qcqp}}(x)$ for arbitrary parameters
$(k, a, b, \pi_{\mathrm{f}}, x)$. -/
theorem isClosed_qcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (qcqpFeasibleSet k a b π_f x) := by
  rw [show qcqpFeasibleSet k a b π_f x =
      ⋂ i : Fin p, {u | qcqpConstraintFun k a b π_f i x u ≤ 0} by ext u; simp]
  exact isClosed_iInter fun i ↦
    isClosed_le (qcqpConstraintFun_continuous k a b π_f i x) continuous_const

/-- Convexity of the QCQP feasible set $\Phi_{\mathrm{qcqp}}(x)$ for arbitrary parameters
$(k, a, b, \pi_{\mathrm{f}}, x)$. -/
theorem convex_qcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (qcqpFeasibleSet k a b π_f x) := by
  rw [show qcqpFeasibleSet k a b π_f x =
      ⋂ i : Fin p, {u | u ∈ univ ∧ qcqpConstraintFun k a b π_f i x u ≤ 0} by ext u; simp]
  exact convex_iInter fun i ↦ (qcqpConstraintFun_convexOn k a b π_f i x).convex_le 0

/-- Unique minimizer $\pi_{\mathrm{qcqp}}(x)$ of $\|u - \pi_{\mathrm{des}}(x)\|^2$ over the
QCQP feasible set $\Phi_{\mathrm{qcqp}}(x)$. -/
@[expose] noncomputable def qcqpMinimizer {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  qpMinimizer (qcqpFeasibleSet k a b π_f x) (π_des x)

/-- Definitional expansion of `qcqpMinimizer`. -/
theorem qcqpMinimizer_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    qcqpMinimizer k a b π_des π_f x =
      qpMinimizer (qcqpFeasibleSet k a b π_f x) (π_des x) :=
  rfl

/-- Claim 1 of Conjecture 1: whenever $0 \le k$ and $\pi_{\mathrm{f}}(x) \in K(x)$, there exists
a unique minimizer of $\|u - \pi_{\mathrm{des}}(x)\|^2$ over $\Phi_{\mathrm{qcqp}}(x)$. -/
theorem existsUnique_mem_qcqpMinimizerSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 ≤ k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    ∃! u, u ∈ qpMinimizerSet (qcqpFeasibleSet k a b π_f x) (π_des x) :=
  existsUnique_mem_qpMinimizerSet ⟨π_f x, self_mem_qcqpFeasibleSet hk hmem⟩
    (isClosed_qcqpFeasibleSet k a b π_f x) (convex_qcqpFeasibleSet k a b π_f x) (π_des x)

/-- Characterization of the QCQP minimizer set as `{qcqpMinimizer k a b π_des π_f x}` whenever
$0 \le k$ and $\pi_{\mathrm{f}}(x) \in K(x)$. -/
theorem qpMinimizerSet_qcqpFeasibleSet_eq_singleton {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 ≤ k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    qpMinimizerSet (qcqpFeasibleSet k a b π_f x) (π_des x) =
      {qcqpMinimizer k a b π_des π_f x} :=
  qpMinimizerSet_eq_singleton ⟨π_f x, self_mem_qcqpFeasibleSet hk hmem⟩
    (isClosed_qcqpFeasibleSet k a b π_f x) (convex_qcqpFeasibleSet k a b π_f x) (π_des x)

/-- Claim 2 of Conjecture 1 (feasible-set inclusion): for $0 < k$, every point in the QCQP
feasible set $\Phi_{\mathrm{qcqp}}(x)$ belongs to the polyhedral feasible set $K(x)$. -/
theorem qcqpFeasibleSet_subset_paramPolyhedralSet {n m p : ℕ} {k : ℝ}
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hk : 0 < k) :
    qcqpFeasibleSet k a b π_f x ⊆ paramPolyhedralSet a b x := by
  intro u hu
  rw [mem_qcqpFeasibleSet] at hu
  rw [mem_paramPolyhedralSet]
  intro i
  have hi := hu i
  rw [qcqpConstraintFun_def] at hi
  have hnonneg : 0 ≤ 2 * k * (b i x - inner ℝ (a i x) u) := by
    have hle : ‖u - π_f x‖ ^ 2 ≤ 2 * k * (b i x - inner ℝ (a i x) u) := sub_nonpos.mp hi
    exact (sq_nonneg ‖u - π_f x‖).trans hle
  have hslack : 0 ≤ b i x - inner ℝ (a i x) u :=
    nonneg_of_mul_nonneg_right hnonneg (by positivity)
  linarith

/-- Claim 2 of Conjecture 1 (solution feasibility): for $0 < k$ and $\pi_{\mathrm{f}}(x) \in K(x)$,
the QCQP minimizer $\pi_{\mathrm{qcqp}}(x)$ belongs to $K(x)$. -/
theorem qcqpMinimizer_mem_paramPolyhedralSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 < k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    qcqpMinimizer k a b π_des π_f x ∈ paramPolyhedralSet a b x :=
  qcqpFeasibleSet_subset_paramPolyhedralSet a b π_f x hk
    (qpMinimizer_mem ⟨π_f x, self_mem_qcqpFeasibleSet hk.le hmem⟩
      (isClosed_qcqpFeasibleSet k a b π_f x) (convex_qcqpFeasibleSet k a b π_f x) (π_des x))

/-- Combined unconditional proof of Claims 1 and 2 of Conjecture 1 together with the
completed-square ball-form feasible-set identity under the paper's standing hypotheses (`0 < k`,
`HoldsAssumptionAb`, and `IsBoundedLipschitzFeasible`): for every $x \in \mathcal{X}$,
$\Phi_{\mathrm{qcqp}}(x)$ equals the intersection of closed balls
$\{u \mid \forall i,\, \|u - c_i(x)\|^2 \le d_i(x)\}$, the QCQP admits a unique minimizer equal
to `qcqpMinimizer k a b π_des π_f x`, and this minimizer lies in $K(x)$. -/
theorem qcqp_unique_minimizer_and_mem_polyhedralSet {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hFeas : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    ∀ x ∈ 𝒳,
      qcqpFeasibleSet k a b π_f x =
          {u | ∀ i : Fin p,
            ‖u - qcqpBallCenter k a π_f i x‖ ^ 2 ≤ qcqpBallRadiusSq k a b π_f i x} ∧
        qpMinimizerSet (qcqpFeasibleSet k a b π_f x) (π_des x) =
          {qcqpMinimizer k a b π_des π_f x} ∧
        qcqpMinimizer k a b π_des π_f x ∈ paramPolyhedralSet a b x := by
  intro x hx
  have hmem : π_f x ∈ paramPolyhedralSet a b x := hFeas.mem_paramPolyhedralSet hx
  refine ⟨?_, qpMinimizerSet_qcqpFeasibleSet_eq_singleton π_des hk.le hmem,
    qcqpMinimizer_mem_paramPolyhedralSet π_des hk hmem⟩
  ext u
  exact mem_qcqpFeasibleSet_iff_norm_sub_sq_le (hAb.norm_eq_one hx)

end ClaimsOneAndTwo

/-! ### Conjecture 1 (Claim 3), unconditional `p = 1` case, and `p = 2` disproof -/

section ClaimThreeAndDisproof

/-- Instance-level predicate for Claim 3 of Conjecture 1: the QCQP minimizer mapping
$x \mapsto \pi_{\mathrm{qcqp}}(x)$ is Lipschitz continuous on $\mathcal{X}$. -/
def QcqpLipschitzConjectureFor {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsLipschitzMapOn 𝒳 (qcqpMinimizer k a b π_des π_f)

/-- Definitional expansion of `QcqpLipschitzConjectureFor`. -/
theorem qcqpLipschitzConjectureFor_def {n m p : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    QcqpLipschitzConjectureFor 𝒳 k a b π_des π_f ↔
      IsLipschitzMapOn 𝒳 (qcqpMinimizer k a b π_des π_f) :=
  Iff.rfl

/-- Claim 3 of Conjecture 1: under unit-norm Lipschitz constraint data (`HoldsAssumptionAb`),
bounded Lipschitz feasibility of $\pi_{\mathrm{f}}$ (`IsBoundedLipschitzFeasible`), and $k > 0$,
the QCQP minimizer mapping $\pi_{\mathrm{qcqp}}$ is Lipschitz continuous on $\mathcal{X}$.
(Proved for $p = 1$ in `qcqpLipschitzConjectureFor_one` and refuted for $p = 2$ in
`not_qcqpLipschitzConjecture`.) -/
def QcqpLipschitzConjecture : Prop :=
  ∀ (n m p : ℕ) (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    0 < k → HoldsAssumptionAb 𝒳 a b π_des → IsBoundedLipschitzFeasible 𝒳 a b π_f →
      QcqpLipschitzConjectureFor 𝒳 k a b π_des π_f

/-- Definitional expansion of `QcqpLipschitzConjecture`. -/
theorem qcqpLipschitzConjecture_def :
    QcqpLipschitzConjecture ↔
      ∀ (n m p : ℕ) (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ)
        (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
        (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
        (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        0 < k → HoldsAssumptionAb 𝒳 a b π_des → IsBoundedLipschitzFeasible 𝒳 a b π_f →
          QcqpLipschitzConjectureFor 𝒳 k a b π_des π_f :=
  Iff.rfl

private lemma real_sqrt_sub_le_of_le {k x y : ℝ} (hk : 0 < k) (hx : k ^ 2 ≤ x) (hy : k ^ 2 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ (2 * k)⁻¹ * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hk) hx
  have hy0 : 0 < y := lt_of_lt_of_le (sq_pos_of_pos hk) hy
  have hsx : k ≤ Real.sqrt x := by rw [← Real.sqrt_sq hk.le]; exact Real.sqrt_le_sqrt hx
  have hsy : k ≤ Real.sqrt y := by rw [← Real.sqrt_sq hk.le]; exact Real.sqrt_le_sqrt hy
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt y := by linarith
  have hmul_id : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    calc
      (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)
        = (Real.sqrt x) ^ 2 - (Real.sqrt y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
  rw [eq_div_of_mul_eq hsum_pos.ne' hmul_id, abs_div, abs_of_pos hsum_pos, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (abs_nonneg _)

private lemma qcqpBallCenter_lipschitzOnWith {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {a : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hFeas : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    ∃ L_c : ℝ≥0, LipschitzOnWith L_c (qcqpBallCenter k a π_f 0) 𝒳 := by
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hFeas.lipschitz with ⟨L_f, hLf⟩
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp (hAb.lipschitz_a 0) with ⟨L_a, hLa⟩
  refine ⟨L_f + Real.toNNReal k * L_a, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hf_xy : ‖π_f x - π_f y‖ ≤ L_f * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLf.dist_le_mul x hx y hy
  have ha_xy : ‖a 0 x - a 0 y‖ ≤ L_a * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLa.dist_le_mul x hx y hy
  have hsub : qcqpBallCenter k a π_f 0 x - qcqpBallCenter k a π_f 0 y =
      (π_f x - π_f y) - k • (a 0 x - a 0 y) := by
    simp only [qcqpBallCenter_def]; module
  rw [dist_eq_norm, dist_eq_norm, hsub, NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal k hk.le, add_mul]
  calc
    ‖(π_f x - π_f y) - k • (a 0 x - a 0 y)‖
      ≤ ‖π_f x - π_f y‖ + ‖k • (a 0 x - a 0 y)‖ := norm_sub_le _ _
    _ = ‖π_f x - π_f y‖ + k * ‖a 0 x - a 0 y‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
    _ ≤ L_f * ‖x - y‖ + k * (L_a * ‖x - y‖) := by gcongr
    _ = L_f * ‖x - y‖ + k * L_a * ‖x - y‖ := by ring

private lemma qcqpBallRadiusSq_lipschitzOnWith {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {a : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hFeas : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    ∃ L_d : ℝ≥0, LipschitzOnWith L_d (fun x ↦ qcqpBallRadiusSq k a b π_f 0 x) 𝒳 := by
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp (hAb.lipschitz_b 0) with ⟨L_b, hLb⟩
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp (hAb.lipschitz_a 0) with ⟨L_a, hLa⟩
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hFeas.lipschitz with ⟨L_f, hLf⟩
  rcases hFeas.exists_norm_bound with ⟨U_f, hUf_pos, hUf⟩
  let L_inner : ℝ := L_f + U_f * L_a
  have hL_inner_nonneg : 0 ≤ L_inner := by positivity
  let L_tot : ℝ := 2 * k * (L_b + L_inner)
  have hL_tot_nonneg : 0 ≤ L_tot := by positivity
  refine ⟨Real.toNNReal L_tot, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hb_xy : |b 0 x - b 0 y| ≤ L_b * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLb.dist_le_mul x hx y hy
  have ha_xy : ‖a 0 x - a 0 y‖ ≤ L_a * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLa.dist_le_mul x hx y hy
  have hf_xy : ‖π_f x - π_f y‖ ≤ L_f * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLf.dist_le_mul x hx y hy
  have hinner_xy : |inner ℝ (a 0 x) (π_f x) - inner ℝ (a 0 y) (π_f y)| ≤ L_inner * ‖x - y‖ := by
    have hid : inner ℝ (a 0 x) (π_f x) - inner ℝ (a 0 y) (π_f y) =
        inner ℝ (a 0 x) (π_f x - π_f y) + inner ℝ (a 0 x - a 0 y) (π_f y) := by
      rw [inner_sub_right, inner_sub_left]; ring
    have h1 : |inner ℝ (a 0 x) (π_f x - π_f y)| ≤ ‖π_f x - π_f y‖ := by
      have h : ‖inner ℝ (a 0 x) (π_f x - π_f y)‖ ≤ ‖a 0 x‖ * ‖π_f x - π_f y‖ :=
        norm_inner_le_norm _ _
      rwa [Real.norm_eq_abs, hAb.norm_eq_one hx 0, one_mul] at h
    have h2 : |inner ℝ (a 0 x - a 0 y) (π_f y)| ≤ U_f * ‖a 0 x - a 0 y‖ := by
      have h : ‖inner ℝ (a 0 x - a 0 y) (π_f y)‖ ≤ ‖a 0 x - a 0 y‖ * U_f :=
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
          (mul_le_mul_of_nonneg_left (hUf y hy) (norm_nonneg _))
      rwa [Real.norm_eq_abs, mul_comm _ U_f] at h
    rw [hid]
    calc
      |inner ℝ (a 0 x) (π_f x - π_f y) + inner ℝ (a 0 x - a 0 y) (π_f y)|
        ≤ |inner ℝ (a 0 x) (π_f x - π_f y)| + |inner ℝ (a 0 x - a 0 y) (π_f y)| := abs_add_le _ _
      _ ≤ ‖π_f x - π_f y‖ + U_f * ‖a 0 x - a 0 y‖ := add_le_add h1 h2
      _ ≤ L_f * ‖x - y‖ + U_f * (L_a * ‖x - y‖) := by gcongr
      _ = L_inner * ‖x - y‖ := by simp only [L_inner]; ring
  have hd_sub : qcqpBallRadiusSq k a b π_f 0 x - qcqpBallRadiusSq k a b π_f 0 y =
      2 * k * ((b 0 x - b 0 y) - (inner ℝ (a 0 x) (π_f x) - inner ℝ (a 0 y) (π_f y))) := by
    simp only [qcqpBallRadiusSq_def]; ring
  rw [Real.dist_eq, dist_eq_norm, hd_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * k),
    Real.coe_toNNReal L_tot hL_tot_nonneg]
  calc
    2 * k * |(b 0 x - b 0 y) - (inner ℝ (a 0 x) (π_f x) - inner ℝ (a 0 y) (π_f y))|
      ≤ 2 * k * (|b 0 x - b 0 y| + |inner ℝ (a 0 x) (π_f x) - inner ℝ (a 0 y) (π_f y)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ 2 * k * (L_b * ‖x - y‖ + L_inner * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hb_xy hinner_xy) (by positivity)
    _ = L_tot * ‖x - y‖ := by simp only [L_tot]; ring

/-- Unconditional proof of Claim 3 of Conjecture 1 in the single-constraint case ($p = 1$):
when $p = 1$, $\Phi_{\mathrm{qcqp}}(x)$ is a single Euclidean ball whose center and radius are
Lipschitz on $\mathcal{X}$ with radius bounded below by $k > 0$, so $\pi_{\mathrm{qcqp}}$ is
unconditionally Lipschitz on $\mathcal{X}$. -/
theorem qcqpLipschitzConjectureFor_one {n m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {k : ℝ}
    {a : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hFeas : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    QcqpLipschitzConjectureFor 𝒳 k a b π_des π_f := by
  rw [qcqpLipschitzConjectureFor_def, isLipschitzMapOn_iff_exists_lipschitzOnWith]
  let c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := qcqpBallCenter k a π_f 0
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (qcqpBallRadiusSq k a b π_f 0 x)
  let v_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ π_des x - c x
  rcases qcqpBallCenter_lipschitzOnWith hk hAb hFeas with ⟨L_c, hLc⟩
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hAb.lipschitz_des with ⟨L_des, hLdes⟩
  have hLv : LipschitzOnWith (L_des + L_c) v_d 𝒳 := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hd_xy : ‖π_des x - π_des y‖ ≤ L_des * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hLdes.dist_le_mul x hx y hy
    have hc_xy : ‖c x - c y‖ ≤ L_c * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hLc.dist_le_mul x hx y hy
    have hsub : v_d x - v_d y = (π_des x - π_des y) - (c x - c y) := by simp only [v_d]; abel
    rw [dist_eq_norm, dist_eq_norm, hsub, NNReal.coe_add, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hd_xy hc_xy)
  rcases qcqpBallRadiusSq_lipschitzOnWith hk hAb hFeas with ⟨L_d, hLd⟩
  let c_r : ℝ := (2 * k)⁻¹
  have hc_r_nonneg : 0 ≤ c_r := by positivity
  have hLr : LipschitzOnWith (Real.toNNReal c_r * L_d) r 𝒳 := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hd_xy :
        |qcqpBallRadiusSq k a b π_f 0 x - qcqpBallRadiusSq k a b π_f 0 y| ≤ L_d * ‖x - y‖ := by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLd.dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal c_r hc_r_nonneg, mul_assoc]
    exact (real_sqrt_sub_le_of_le hk (qcqpBallRadiusSq_ge_sq hk (hFeas.mem_paramPolyhedralSet hx) 0)
      (qcqpBallRadiusSq_ge_sq hk (hFeas.mem_paramPolyhedralSet hy) 0)).trans
      (mul_le_mul_of_nonneg_left hd_xy hc_r_nonneg)
  have hr_nonneg : ∀ x ∈ 𝒳, 0 ≤ r x := fun _ _ ↦ Real.sqrt_nonneg _
  have hproj := lipschitzOnWith_ballProj hr_nonneg hLv hLr
  have h_eq : ∀ x ∈ 𝒳, qcqpMinimizer k a b π_des π_f x = c x + ballProj (r x) (v_d x) := by
    intro x hx
    have hball : qcqpFeasibleSet k a b π_f x = Metric.closedBall (c x) (r x) := by
      ext u
      rw [mem_qcqpFeasibleSet_iff_norm_sub_sq_le (fun i ↦ hAb.norm_eq_one hx i),
        Metric.mem_closedBall, dist_eq_norm]
      have hd_nonneg : 0 ≤ qcqpBallRadiusSq k a b π_f 0 x :=
        (sq_nonneg k).trans (qcqpBallRadiusSq_ge_sq hk (hFeas.mem_paramPolyhedralSet hx) 0)
      refine ⟨fun hu ↦ ?_, fun hu i ↦ ?_⟩
      · have hu0 := hu 0
        rwa [← Real.sqrt_le_sqrt_iff hd_nonneg, Real.sqrt_sq (norm_nonneg _)] at hu0
      · rw [Fin.eq_zero i, ← Real.sqrt_le_sqrt_iff hd_nonneg, Real.sqrt_sq (norm_nonneg _)]
        exact hu
    have hmin_set : c x + ballProj (r x) (v_d x) ∈
        qpMinimizerSet (qcqpFeasibleSet k a b π_f x) (π_des x) := by
      rw [hball, mem_qpMinimizerSet]
      exact (isShiftedBallMinimizer_iff_eq (hr_nonneg x hx) (c x) (π_des x)
        (c x + ballProj (r x) (v_d x))).mpr rfl
    rw [qcqpMinimizer_def]
    exact (eq_qpMinimizer_of_mem_qpMinimizerSet
      (isClosed_qcqpFeasibleSet k a b π_f x) (convex_qcqpFeasibleSet k a b π_f x) hmin_set).symm
  refine ⟨L_c + (L_des + L_c + Real.toNNReal c_r * L_d),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [h_eq x hx, h_eq y hy, dist_eq_norm, dist_eq_norm, NNReal.coe_add, add_mul]
  have hc_xy : ‖c x - c y‖ ≤ L_c * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLc.dist_le_mul x hx y hy
  have hp_xy : ‖ballProj (r x) (v_d x) - ballProj (r y) (v_d y)‖ ≤
      (((L_des + L_c : ℝ≥0) + Real.toNNReal c_r * L_d : ℝ≥0) : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hproj.dist_le_mul x hx y hy
  have hsub : (c x + ballProj (r x) (v_d x)) - (c y + ballProj (r y) (v_d y)) =
      (c x - c y) + (ballProj (r x) (v_d x) - ballProj (r y) (v_d y)) := by abel
  rw [hsub]
  exact (norm_add_le _ _).trans (add_le_add hc_xy hp_xy)

/-- Concrete non-degenerate single-constraint (`n = 1`, `m = 2`, `p = 1`, `k = 1`) witness
satisfying `HoldsAssumptionAb` and `IsBoundedLipschitzFeasible`, instantiating both
`qcqp_unique_minimizer_and_mem_polyhedralSet` and `qcqpLipschitzConjectureFor_one`. -/
theorem qcqp_one_constraint_witness :
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ !₂[1, 0]
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 + 2
    let π_des : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[3, 1]
    let π_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    HoldsAssumptionAb 𝒳 a b π_des ∧
      IsBoundedLipschitzFeasible 𝒳 a b π_f ∧
      (∀ x ∈ 𝒳,
        qcqpFeasibleSet (1 : ℝ) a b π_f x =
            {u | ∀ i : Fin 1,
              ‖u - qcqpBallCenter (1 : ℝ) a π_f i x‖ ^ 2 ≤
                qcqpBallRadiusSq (1 : ℝ) a b π_f i x} ∧
          qpMinimizerSet (qcqpFeasibleSet (1 : ℝ) a b π_f x) (π_des x) =
            {qcqpMinimizer (1 : ℝ) a b π_des π_f x} ∧
          qcqpMinimizer (1 : ℝ) a b π_des π_f x ∈ paramPolyhedralSet a b x) ∧
      QcqpLipschitzConjectureFor 𝒳 (1 : ℝ) a b π_des π_f := by
  dsimp only
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 0]
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 + 2
  let π_des : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[3, 1]
  let π_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have ha_norm : ∀ x ∈ 𝒳, ∀ i : Fin 1, ‖a i x‖ = 1 := by
    intro x _ i
    have hsq : ‖a i x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [a]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · linarith [norm_nonneg (a i x)]
  have hAb : HoldsAssumptionAb 𝒳 a b π_des := by
    rw [holdsAssumptionAb_def]
    simp only [isLipschitzMapOn_def]
    refine ⟨ha_norm, fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [a]⟩,
      fun _ ↦ ⟨1, zero_le_one, fun x _ y _ ↦ ?_⟩,
      ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [π_des]⟩⟩
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    simpa [b, Real.norm_eq_abs] using hcoord
  have hFeas : IsBoundedLipschitzFeasible 𝒳 a b π_f := by
    rw [isBoundedLipschitzFeasible_def, isLipschitzMapOn_def]
    refine ⟨fun x hx i ↦ ?_, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [π_f]⟩,
      1, zero_lt_one, fun _ _ ↦ by simp [π_f]⟩
    have hxnorm : ‖x‖ ≤ 1 := by
      simpa [𝒳, Metric.mem_closedBall, dist_zero_right] using hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx0 : -1 ≤ x 0 := by linarith [neg_abs_le (x 0)]
    simp only [π_f, b, inner_zero_right]
    linarith
  exact ⟨hAb, hFeas, qcqp_unique_minimizer_and_mem_polyhedralSet zero_lt_one hAb hFeas,
    qcqpLipschitzConjectureFor_one zero_lt_one hAb hFeas⟩

/-- Parameter domain $[0, 1] \subseteq \mathbb{R}^1$ for the two-tangent-balls counterexample to
Claim 3 of Conjecture 1. -/
@[expose] def qcqpTangentDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

/-- Constraint normals $a_0(x) = (1, 0)$ and $a_1(x) = (-1, 0)$ for the two-tangent-balls
counterexample to Claim 3 of Conjecture 1. -/
@[expose] noncomputable def qcqpTangentA :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[1, 0]
  | 1, _ => !₂[-1, 0]

/-- Constraint right-hand sides $b_0(x) = 0$ and $b_1(x) = x_0$ for the two-tangent-balls
counterexample to Claim 3 of Conjecture 1. -/
@[expose] def qcqpTangentB : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0, _ => 0
  | 1, x => x 0

/-- Desired policy $\pi_{\mathrm{des}}(x) = (0, 1)$ for the two-tangent-balls counterexample to
Claim 3 of Conjecture 1. -/
@[expose] noncomputable def qcqpTangentDes :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ !₂[0, 1]

/-- Bounded Lipschitz feasible policy $\pi_{\mathrm{f}}(x) = (0, 0)$ for the two-tangent-balls
counterexample to Claim 3 of Conjecture 1. -/
@[expose] noncomputable def qcqpTangentFeas :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ 0

/-- The two-tangent-balls counterexample satisfies `HoldsAssumptionAb`. -/
theorem qcqpTangent_holdsAssumptionAb :
    HoldsAssumptionAb qcqpTangentDomain qcqpTangentA qcqpTangentB qcqpTangentDes := by
  rw [holdsAssumptionAb_def]
  simp only [isLipschitzMapOn_def]
  refine ⟨fun x _ i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [qcqpTangentDes]⟩⟩
  · have hsq : ‖qcqpTangentA i x‖ ^ 2 = 1 := by
      fin_cases i <;>
        · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [qcqpTangentA]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · linarith [norm_nonneg (qcqpTangentA i x)]
  · fin_cases i <;> exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [qcqpTangentA]⟩
  · fin_cases i
    · exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [qcqpTangentB]⟩
    · refine ⟨1, zero_le_one, fun x _ y _ ↦ ?_⟩
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      simpa [qcqpTangentB, Real.norm_eq_abs] using hcoord

/-- The two-tangent-balls counterexample satisfies `IsBoundedLipschitzFeasible`. -/
theorem qcqpTangent_isBoundedLipschitzFeasible :
    IsBoundedLipschitzFeasible qcqpTangentDomain qcqpTangentA qcqpTangentB qcqpTangentFeas := by
  rw [isBoundedLipschitzFeasible_def, isLipschitzMapOn_def]
  refine ⟨fun x hx i ↦ ?_, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [qcqpTangentFeas]⟩,
    1, zero_lt_one, fun _ _ ↦ by simp [qcqpTangentFeas]⟩
  fin_cases i
  · simp [qcqpTangentFeas, qcqpTangentB]
  · simp [qcqpTangentFeas, qcqpTangentB, hx.1]

private lemma qcqpTangent_constraint_zero (x : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 2)) :
    qcqpConstraintFun 1 qcqpTangentA qcqpTangentB qcqpTangentFeas 0 x u =
      u 0 ^ 2 + u 1 ^ 2 + 2 * u 0 := by
  rw [qcqpConstraintFun_def, qcqpTangentFeas, sub_zero, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, qcqpTangentB, qcqpTangentA, PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma qcqpTangent_constraint_one (x : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 2)) :
    qcqpConstraintFun 1 qcqpTangentA qcqpTangentB qcqpTangentFeas 1 x u =
      u 0 ^ 2 + u 1 ^ 2 - 2 * x 0 - 2 * u 0 := by
  rw [qcqpConstraintFun_def, qcqpTangentFeas, sub_zero, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, qcqpTangentB, qcqpTangentA, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private lemma qcqpTangent_minimizer_zero :
    qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas 0 = 0 := by
  have h0_dom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ qcqpTangentDomain := by
    simp [qcqpTangentDomain]
  have hmem : qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas 0 ∈
      qcqpFeasibleSet 1 qcqpTangentA qcqpTangentB qcqpTangentFeas 0 :=
    qpMinimizer_mem
      ⟨0, self_mem_qcqpFeasibleSet zero_le_one
        (qcqpTangent_isBoundedLipschitzFeasible.mem_paramPolyhedralSet h0_dom)⟩
      (isClosed_qcqpFeasibleSet _ _ _ _ _) (convex_qcqpFeasibleSet _ _ _ _ _) _
  rw [mem_qcqpFeasibleSet] at hmem
  have h0 := hmem 0
  have h1 := hmem 1
  rw [qcqpTangent_constraint_zero] at h0
  rw [qcqpTangent_constraint_one] at h1
  simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, sub_zero] at h1
  set u := qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas 0
  have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  ext i
  fin_cases i <;> simp [hu0, hu1]

private lemma qcqpTangent_minimizer_norm_ge {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    (1 / 2) * Real.sqrt t ≤
      ‖qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas (!₂[t]) -
        qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas 0‖ := by
  let x : EuclideanSpace ℝ (Fin 1) := !₂[t]
  have hx_dom : x ∈ qcqpTangentDomain :=
    ⟨by simpa [x] using ht0.le, by simpa [x] using (by linarith : t ≤ 1)⟩
  let r : ℝ := Real.sqrt (t - t ^ 2 / 4)
  have hrad_nonneg : 0 ≤ t - t ^ 2 / 4 := by nlinarith
  have hr_sq : r ^ 2 = t - t ^ 2 / 4 := Real.sq_sqrt hrad_nonneg
  let u_t : EuclideanSpace ℝ (Fin 2) := !₂[-t / 2, r]
  have hu_t_feas : u_t ∈ qcqpFeasibleSet 1 qcqpTangentA qcqpTangentB qcqpTangentFeas x := by
    rw [mem_qcqpFeasibleSet]
    intro i
    fin_cases i <;> dsimp
    · rw [qcqpTangent_constraint_zero]
      simp only [u_t, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hr_sq]
    · rw [qcqpTangent_constraint_one]
      simp only [u_t, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hr_sq]
  set u_star := qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas x
  have hmin_set : u_star ∈
      qpMinimizerSet (qcqpFeasibleSet 1 qcqpTangentA qcqpTangentB qcqpTangentFeas x)
        (qcqpTangentDes x) :=
    qpMinimizer_mem_qpMinimizerSet
      ⟨0, self_mem_qcqpFeasibleSet zero_le_one
        (qcqpTangent_isBoundedLipschitzFeasible.mem_paramPolyhedralSet hx_dom)⟩
      (isClosed_qcqpFeasibleSet _ _ _ _ _) (convex_qcqpFeasibleSet _ _ _ _ _) _
  have hopt : ‖u_star - qcqpTangentDes x‖ ^ 2 ≤ ‖u_t - qcqpTangentDes x‖ ^ 2 :=
    (mem_qpMinimizerSet.mp hmin_set).2 u_t hu_t_feas
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hopt
  simp only [qcqpTangentDes, u_t, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hopt
  have hu_star_1 : r - t / 2 ≤ u_star 1 := by
    nlinarith [sq_nonneg (u_star 0), sq_nonneg (u_star 1), hr_sq]
  have hsqrt_lower : (3 / 4) * Real.sqrt t ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
    nlinarith
  have hlin_upper : t / 2 ≤ (1 / 4) * Real.sqrt t := by
    have hsq_le : (t / 2) ^ 2 ≤ ((1 / 4) * Real.sqrt t) ^ 2 := by
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      nlinarith
    have h1 : 0 ≤ t / 2 := by linarith
    have h2 : 0 ≤ (1 / 4) * Real.sqrt t := by positivity
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg h1, abs_of_nonneg h2] at habs
  have hcoord : |u_star 1| ≤ ‖u_star‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u_star 1
  rw [qcqpTangent_minimizer_zero, sub_zero]
  linarith [le_abs_self (u_star 1)]

/-- Unconditional local Lipschitz failure in the two-tangent-balls example (`n = 1`, `m = 2`,
`p = 2`, `k = 1`): both `HoldsAssumptionAb` and `IsBoundedLipschitzFeasible` hold on
`qcqpTangentDomain = [0, 1]`, yet `qcqpMinimizer` fails `IsLocallyLipschitzAtWithin` at `0`
because its vertical component grows at least as `(1 / 2) * Real.sqrt t` near `t = 0`. -/
theorem not_isLocallyLipschitzAtWithin_qcqpTangentExample :
    HoldsAssumptionAb qcqpTangentDomain qcqpTangentA qcqpTangentB qcqpTangentDes ∧
      IsBoundedLipschitzFeasible qcqpTangentDomain qcqpTangentA qcqpTangentB qcqpTangentFeas ∧
      ¬ IsLocallyLipschitzAtWithin qcqpTangentDomain
        (qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas) 0 := by
  refine ⟨qcqpTangent_holdsAssumptionAb, qcqpTangent_isBoundedLipschitzFeasible, fun hloc ↦ ?_⟩
  rcases (isLocallyLipschitzAtWithin_def _ _ _).mp hloc with ⟨B, hB, hLipB⟩
  rcases (isLipschitzMapOn_def _ _).mp hLipB with ⟨L, hL, hLip⟩
  rcases Metric.mem_nhdsWithin_iff.mp hB with ⟨δ, hδ, hsub⟩
  let f := qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas
  let t : ℝ := min (1 / 4) (min (δ / 2) (1 / (4 * (L + 1) ^ 2)))
  have hL1 : 0 < L + 1 := by linarith
  have ht_pos : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := min_le_left _ _
  have ht_delta : t ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_L : t ≤ 1 / (4 * (L + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  let x : EuclideanSpace ℝ (Fin 1) := !₂[t]
  have hx_norm : ‖x‖ = t := by
    have hsq : ‖x‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [x]
    exact (sq_eq_sq₀ (norm_nonneg x) ht_pos.le).mp hsq
  have hx_B : x ∈ B := by
    refine hsub ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hx_norm]
      linarith
    · exact ⟨by simpa [x] using ht_pos.le, by simpa [x] using (by linarith : t ≤ 1)⟩
  have h0_B : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := by
    refine hsub ⟨Metric.mem_ball_self hδ, ?_⟩
    simp [qcqpTangentDomain]
  have hbound : (1 / 2) * Real.sqrt t ≤ L * t := by
    have h1 := qcqpTangent_minimizer_norm_ge ht_pos ht4
    have h2 := hLip x hx_B 0 h0_B
    rw [sub_zero, hx_norm] at h2
    exact h1.trans h2
  have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hLt : 4 * (L + 1) ^ 2 * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht_L (by positivity : 0 ≤ 4 * (L + 1) ^ 2)
    rwa [mul_one_div_cancel (by positivity : 4 * (L + 1) ^ 2 ≠ 0)] at h
  have hstrict : L * t < (L + 1) * t := by nlinarith
  have hsq_strict : ((1 / 2) * Real.sqrt t) ^ 2 < ((L + 1) * t) ^ 2 :=
    pow_lt_pow_left₀ (hbound.trans_lt hstrict) (by positivity) two_ne_zero
  nlinarith

/-- Unconditional disproof of Claim 3 of Conjecture 1 (`QcqpLipschitzConjecture`): even when
`0 < k`, `HoldsAssumptionAb`, and `IsBoundedLipschitzFeasible` hold, the multi-constraint
(`p ≥ 2`) QCQP minimizer mapping $\pi_{\mathrm{qcqp}}$ need not be Lipschitz (or even locally
Lipschitz) on $\mathcal{X}$. -/
theorem not_qcqpLipschitzConjecture : ¬ QcqpLipschitzConjecture := by
  intro hConj
  obtain ⟨hAb, hFeas, hNotLoc⟩ := not_isLocallyLipschitzAtWithin_qcqpTangentExample
  have hLip : IsLipschitzMapOn qcqpTangentDomain
      (qcqpMinimizer 1 qcqpTangentA qcqpTangentB qcqpTangentDes qcqpTangentFeas) :=
    hConj 1 2 2 qcqpTangentDomain 1 qcqpTangentA qcqpTangentB qcqpTangentDes
      qcqpTangentFeas zero_lt_one hAb hFeas
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ qcqpTangentDomain := by
    simp [qcqpTangentDomain]
  exact hNotLoc
    ((forall_isLocallyLipschitzAtWithin_iff_locallyLipschitzOn.mpr
      hLip.locallyLipschitzOn) 0 h0)

end ClaimThreeAndDisproof

/-! ### Discontinuity counterexample for unsquared-norm constraints -/

section UnsquaredCounterexample

/-- Unsquared QCQP constraint function
$\tilde{h}_i(x, u) = \|u - \pi_{\mathrm{f}}(x)\| - 2k (b_i(x) - \langle a_i(x), u \rangle)$. -/
@[expose] noncomputable def unsquaredQcqpConstraintFun {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - π_f x‖ - 2 * k * (b i x - inner ℝ (a i x) u)

/-- Definitional expansion of `unsquaredQcqpConstraintFun`. -/
theorem unsquaredQcqpConstraintFun_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    unsquaredQcqpConstraintFun k a b π_f i x u =
      ‖u - π_f x‖ - 2 * k * (b i x - inner ℝ (a i x) u) :=
  rfl

/-- Feasible set $\{u \in \mathbb{R}^m \mid \forall i,\, \tilde{h}_i(x, u) \le 0\}$ for the
unsquared-norm variant of the QCQP constraint. -/
@[expose] def unsquaredQcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin p, unsquaredQcqpConstraintFun k a b π_f i x u ≤ 0}

/-- Definitional expansion of `unsquaredQcqpFeasibleSet`. -/
theorem unsquaredQcqpFeasibleSet_def {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    unsquaredQcqpFeasibleSet k a b π_f x =
      {u | ∀ i : Fin p, unsquaredQcqpConstraintFun k a b π_f i x u ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_unsquaredQcqpFeasibleSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ unsquaredQcqpFeasibleSet k a b π_f x ↔
      ∀ i : Fin p, unsquaredQcqpConstraintFun k a b π_f i x u ≤ 0 :=
  Iff.rfl

private lemma unsquaredQcqpConstraintFun_continuous {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ unsquaredQcqpConstraintFun k a b π_f i x u) := by
  simp only [unsquaredQcqpConstraintFun_def]
  exact (continuous_id.sub continuous_const).norm.sub
    (continuous_const.mul (continuous_const.sub (continuous_const.inner continuous_id)))

private lemma unsquaredQcqpConstraintFun_convexOn {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (fun u : EuclideanSpace ℝ (Fin m) ↦
      unsquaredQcqpConstraintFun k a b π_f i x u) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [unsquaredQcqpConstraintFun_def, smul_eq_mul]
  have hnorm := norm_sub_convex_comb u v (π_f x) hα hβ hαβ
  have hlin := affine_slack_comb (a i x) u v (b i x) hαβ
  rw [hlin]
  linarith

/-- Closedness of `unsquaredQcqpFeasibleSet k a b π_f x`. -/
theorem isClosed_unsquaredQcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (unsquaredQcqpFeasibleSet k a b π_f x) := by
  rw [show unsquaredQcqpFeasibleSet k a b π_f x =
      ⋂ i : Fin p, {u | unsquaredQcqpConstraintFun k a b π_f i x u ≤ 0} by ext u; simp]
  exact isClosed_iInter fun i ↦
    isClosed_le (unsquaredQcqpConstraintFun_continuous k a b π_f i x) continuous_const

/-- Convexity of `unsquaredQcqpFeasibleSet k a b π_f x`. -/
theorem convex_unsquaredQcqpFeasibleSet {n m p : ℕ} (k : ℝ)
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (unsquaredQcqpFeasibleSet k a b π_f x) := by
  rw [show unsquaredQcqpFeasibleSet k a b π_f x =
      ⋂ i : Fin p, {u | u ∈ univ ∧ unsquaredQcqpConstraintFun k a b π_f i x u ≤ 0} by
    ext u; simp]
  exact convex_iInter fun i ↦
    (unsquaredQcqpConstraintFun_convexOn k a b π_f i x).convex_le 0

/-- If $0 \le k$ and $\pi_{\mathrm{f}}(x) \in K(x)$, then $\pi_{\mathrm{f}}(x)$ belongs to
`unsquaredQcqpFeasibleSet k a b π_f x`. -/
theorem self_mem_unsquaredQcqpFeasibleSet {n m p : ℕ} {k : ℝ}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 ≤ k)
    (hmem : π_f x ∈ paramPolyhedralSet a b x) :
    π_f x ∈ unsquaredQcqpFeasibleSet k a b π_f x := by
  rw [mem_unsquaredQcqpFeasibleSet]
  intro i
  rw [unsquaredQcqpConstraintFun_def, sub_self, norm_zero, zero_sub]
  have hslack : 0 ≤ b i x - inner ℝ (a i x) (π_f x) :=
    sub_nonneg.mpr (mem_paramPolyhedralSet.mp hmem i)
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two hk) hslack)

/-- Domain `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` for the unsquared-QCQP
discontinuity counterexample. -/
@[expose] noncomputable def unsquaredCexDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1

/-- Constraint normals for the unsquared-QCQP discontinuity counterexample. -/
@[expose] noncomputable def unsquaredCexA :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => !₂[1, 0]
  | 1, x => !₂[Real.cos (x 0), Real.sin (x 0)]

/-- Constraint right-hand sides (identically zero) for the unsquared-QCQP discontinuity
counterexample. -/
@[expose] def unsquaredCexB : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | _, _ => 0

/-- Desired policy `!₂[-1, 0]` for the unsquared-QCQP discontinuity counterexample. -/
@[expose] noncomputable def unsquaredCexDes :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ !₂[-1, 0]

/-- Bounded Lipschitz feasible policy `0` for the unsquared-QCQP discontinuity counterexample. -/
@[expose] noncomputable def unsquaredCexFeas :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ 0

private lemma inner_fin2_eq (v u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v u = v 0 * u 0 + v 1 * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma unsquaredCexA_norm_one (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    ‖unsquaredCexA i x‖ = 1 := by
  have hsq : ‖unsquaredCexA i x‖ ^ 2 = 1 := by
    fin_cases i <;> simp [unsquaredCexA, norm_sq_fin2_eq, Real.cos_sq_add_sin_sq]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (unsquaredCexA i x)]

private lemma unsquaredCex_holdsAssumptionAb :
    HoldsAssumptionAb unsquaredCexDomain unsquaredCexA unsquaredCexB unsquaredCexDes := by
  rw [holdsAssumptionAb_def]
  simp only [isLipschitzMapOn_def]
  refine ⟨fun x _ i ↦ unsquaredCexA_norm_one x i, fun i ↦ ?_,
    fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [unsquaredCexB]⟩,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [unsquaredCexDes]⟩⟩
  fin_cases i
  · exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [unsquaredCexA]⟩
  · refine ⟨2, by norm_num, fun x _ y _ ↦ ?_⟩
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hcos := (Real.abs_cos_sub_cos_le (x 0) (y 0)).trans hcoord
    have hsin := (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans hcoord
    have hsq : ‖unsquaredCexA 1 x - unsquaredCexA 1 y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_fin2_eq]
      simp only [unsquaredCexA, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h0 : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [← sq_abs (Real.cos (x 0) - Real.cos (y 0))]
        exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
      have h1 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [← sq_abs (Real.sin (x 0) - Real.sin (y 0))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      nlinarith [sq_nonneg ‖x - y‖]
    have hle := sq_le_sq.mp hsq
    rwa [abs_norm, abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg (x - y)))] at hle

private lemma unsquaredCex_isBoundedLipschitzFeasible :
    IsBoundedLipschitzFeasible unsquaredCexDomain unsquaredCexA unsquaredCexB unsquaredCexFeas := by
  rw [isBoundedLipschitzFeasible_def, isLipschitzMapOn_def]
  refine ⟨fun _ _ i ↦ by simp [unsquaredCexFeas, unsquaredCexB],
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [unsquaredCexFeas]⟩,
    1, zero_lt_one, fun _ _ ↦ by simp [unsquaredCexFeas]⟩

private lemma unsquaredCex_at_zero_mem_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ unsquaredQcqpFeasibleSet (1 / 2 : ℝ) unsquaredCexA unsquaredCexB unsquaredCexFeas 0 ↔
      u 0 ≤ 0 ∧ u 1 = 0 := by
  rw [mem_unsquaredQcqpFeasibleSet]
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_fin2_eq u
  constructor
  · intro hu
    have h0 := hu 0
    simp only [unsquaredQcqpConstraintFun_def, unsquaredCexFeas, unsquaredCexB, unsquaredCexA,
      sub_zero, zero_sub] at h0
    rw [show (2 : ℝ) * (1 / 2) * (-inner ℝ (!₂[1, 0]) u) = -u 0 by
      rw [inner_fin2_eq]; simp, sub_neg_eq_add] at h0
    have hle : ‖u‖ ≤ -u 0 := by linarith
    have habs : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hle 2
    rw [hnorm_sq] at hsq
    exact ⟨by linarith [le_abs_self (u 0)],
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))⟩
  · rintro ⟨hu0, hu1⟩ i
    have hnorm : ‖u‖ = -u 0 :=
      (sq_eq_sq₀ (norm_nonneg _) (neg_nonneg.mpr hu0)).mp (by rw [hnorm_sq, hu1]; ring)
    fin_cases i <;>
      · simp only [unsquaredQcqpConstraintFun_def, unsquaredCexFeas, unsquaredCexB, unsquaredCexA,
          sub_zero, zero_sub]
        rw [inner_fin2_eq]
        simp [hnorm, hu1]

private lemma unsquaredCex_at_nonzero_eq_singleton {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ unsquaredCexDomain) (hx0 : x ≠ 0) :
    unsquaredQcqpFeasibleSet (1 / 2 : ℝ) unsquaredCexA unsquaredCexB unsquaredCexFeas x = {0} := by
  ext u
  rw [mem_singleton_iff, mem_unsquaredQcqpFeasibleSet]
  constructor
  · intro hu
    have h0 := hu 0
    have h1 := hu 1
    simp only [unsquaredQcqpConstraintFun_def, unsquaredCexFeas, unsquaredCexB, unsquaredCexA,
      sub_zero, zero_sub] at h0 h1
    rw [show (2 : ℝ) * (1 / 2) * (-inner ℝ (!₂[1, 0]) u) = -u 0 by
      rw [inner_fin2_eq]; simp, sub_neg_eq_add] at h0
    rw [show (2 : ℝ) * (1 / 2) * (-inner ℝ (!₂[Real.cos (x 0), Real.sin (x 0)]) u) =
      -(Real.cos (x 0) * u 0 + Real.sin (x 0) * u 1) by
      rw [inner_fin2_eq]; simp, sub_neg_eq_add] at h1
    have hnorm_le_0 : ‖u‖ ≤ -u 0 := by linarith
    have hnorm_le_1 : ‖u‖ ≤ -(Real.cos (x 0) * u 0 + Real.sin (x 0) * u 1) := by linarith
    have hx_coord_abs : |x 0| ≤ 1 := by
      have hxnorm : ‖x‖ ≤ 1 := by
        simpa [unsquaredCexDomain, Metric.mem_closedBall, dist_zero_right] using hx
      have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      exact hcoord.trans hxnorm
    have hx_coord_ne : x 0 ≠ 0 := fun hzero ↦ hx0 (by ext i; rw [Fin.eq_zero i]; exact hzero)
    have hcos_lt_one : Real.cos (x 0) < 1 := by
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      rw [← Real.cos_abs (x 0), ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨(abs_pos.mpr hx_coord_ne).le, hx_coord_abs.trans hpi.le⟩ (abs_pos.mpr hx_coord_ne)
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hnorm_le_0 2
    rw [norm_sq_fin2_eq] at hsq
    have hu1_zero : u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    have hu0_nonpos : u 0 ≤ 0 := by
      have habs : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
      linarith [le_abs_self (u 0)]
    have hnorm_u0 : ‖u‖ = -u 0 :=
      (sq_eq_sq₀ (norm_nonneg _) (neg_nonneg.mpr hu0_nonpos)).mp
        (by rw [norm_sq_fin2_eq, hu1_zero]; ring)
    rw [hu1_zero, mul_zero, add_zero, hnorm_u0] at hnorm_le_1
    have hu0_zero : u 0 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  · rintro rfl
    exact fun i ↦ mem_unsquaredQcqpFeasibleSet.mp (self_mem_unsquaredQcqpFeasibleSet (by norm_num)
      (unsquaredCex_isBoundedLipschitzFeasible.mem_paramPolyhedralSet hx)) i

/-- Unconditional discontinuity counterexample for unsquared QCQP constraints (Section III.C,
final paragraph): on `unsquaredCexDomain = Metric.closedBall 0 1 ⊆ ℝ¹` with `k = 1 / 2`,
both `HoldsAssumptionAb` and `IsBoundedLipschitzFeasible` hold and the unsquared feasible set is
nonempty, closed, and convex at every `x ∈ unsquaredCexDomain`, yet the unique minimizer map
equals `!₂[-1, 0]` at `0` and `0` on `unsquaredCexDomain \ {0}`, failing continuity at `0`. -/
theorem not_continuousWithinAt_unsquaredQcqpExample :
    let S := unsquaredQcqpFeasibleSet (1 / 2 : ℝ) unsquaredCexA unsquaredCexB unsquaredCexFeas
    HoldsAssumptionAb unsquaredCexDomain unsquaredCexA unsquaredCexB unsquaredCexDes ∧
      IsBoundedLipschitzFeasible unsquaredCexDomain unsquaredCexA unsquaredCexB unsquaredCexFeas ∧
      (∀ x ∈ unsquaredCexDomain, (S x).Nonempty ∧ IsClosed (S x) ∧ Convex ℝ (S x)) ∧
      qpMinimizer (S 0) (unsquaredCexDes 0) = !₂[-1, 0] ∧
      (∀ x ∈ unsquaredCexDomain, x ≠ 0 → qpMinimizer (S x) (unsquaredCexDes x) = 0) ∧
      ¬ ContinuousWithinAt (fun x ↦ qpMinimizer (S x) (unsquaredCexDes x))
        unsquaredCexDomain 0 := by
  dsimp only
  let S := unsquaredQcqpFeasibleSet (1 / 2 : ℝ) unsquaredCexA unsquaredCexB unsquaredCexFeas
  have h0_dom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unsquaredCexDomain := by
    simp [unsquaredCexDomain, Metric.mem_closedBall]
  have h_ne_cl_cvx : ∀ x ∈ unsquaredCexDomain,
      (S x).Nonempty ∧ IsClosed (S x) ∧ Convex ℝ (S x) := fun x hx ↦
    ⟨⟨unsquaredCexFeas x, self_mem_unsquaredQcqpFeasibleSet (by norm_num)
      (unsquaredCex_isBoundedLipschitzFeasible.mem_paramPolyhedralSet hx)⟩,
      isClosed_unsquaredQcqpFeasibleSet _ _ _ _ _, convex_unsquaredQcqpFeasibleSet _ _ _ _ _⟩
  have h_at_zero : qpMinimizer (S 0) (unsquaredCexDes 0) = !₂[-1, 0] :=
    qpMinimizer_eq_self_of_mem (h_ne_cl_cvx 0 h0_dom).2.1 (h_ne_cl_cvx 0 h0_dom).2.2
      ((unsquaredCex_at_zero_mem_iff !₂[-1, 0]).mpr (by simp))
  have h_off_zero :
      ∀ x ∈ unsquaredCexDomain, x ≠ 0 → qpMinimizer (S x) (unsquaredCexDes x) = 0 := by
    intro x hx hx0
    have hmem : qpMinimizer (S x) (unsquaredCexDes x) ∈ S x :=
      qpMinimizer_mem (h_ne_cl_cvx x hx).1 (h_ne_cl_cvx x hx).2.1
        (h_ne_cl_cvx x hx).2.2 (unsquaredCexDes x)
    exact mem_singleton_iff.mp (unsquaredCex_at_nonzero_eq_singleton hx hx0 ▸ hmem)
  refine ⟨unsquaredCex_holdsAssumptionAb, unsquaredCex_isBoundedLipschitzFeasible, h_ne_cl_cvx,
    h_at_zero, h_off_zero, fun hcont ↦ ?_⟩
  let f := fun x ↦ qpMinimizer (S x) (unsquaredCexDes x)
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ !₂[1 / ((k : ℝ) + 1)]
  have hseq_dom : ∀ k : ℕ, seq k ∈ unsquaredCexDomain := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq : ‖seq k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simpa [seq] using pow_le_one₀ (div_nonneg zero_le_one hk_pos.le)
        (div_le_one_of_le₀ (by linarith) hk_pos.le)
    have hnorm : ‖seq k‖ ≤ 1 := by have h := sq_le_sq.mp hsq; rwa [abs_norm, abs_one] at h
    simpa [unsquaredCexDomain, Metric.mem_closedBall, dist_zero_right] using hnorm
  have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := fun k hk0 ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp hk0) 0
    simp only [seq, WithLp.ofLp_zero] at h0
    exact (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne' h0
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhdsWithin 0 unsquaredCexDomain) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_
      (Filter.Eventually.of_forall hseq_dom)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_seq : (fun k : ℕ ↦ ‖seq k - 0‖) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := funext fun k ↦
      (sq_eq_sq₀ (norm_nonneg _) (div_pos zero_lt_one (by positivity)).le).mp
        (by rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [seq])
    rw [hnorm_seq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tendsto : Filter.Tendsto (fun k ↦ f (seq k)) Filter.atTop (nhds (f 0)) :=
    hcont.tendsto.comp hseq_tendsto
  have hf_const : (fun k ↦ f (seq k)) = fun _ ↦ 0 :=
    funext fun k ↦ h_off_zero (seq k) (hseq_dom k) (hseq_ne k)
  rw [hf_const] at hf_tendsto
  have h0 := congr_fun (congr_arg WithLp.ofLp
    (h_at_zero.symm.trans (tendsto_const_nhds_iff.mp hf_tendsto).symm)) 0
  norm_num at h0

end UnsquaredCounterexample

end Papers.arxiv_2508_18530
