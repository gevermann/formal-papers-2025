module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.AlgorithmDefs

/-!
# Counterexamples: Non-Convergence of CGD and Linear Divergence of EF21 with Top-1 Compression

Formalization of Section 1 Examples 1.1 and 1.2 and their complete proofs in Appendix B
("Failure of CGD and EF21 in Non-smooth Convex Setting", `arXiv:2505.06053v1`, lines 71–76,
106–111, and 629–666):

1. **Concrete 2D $\ell_1$ objective and subgradient oracle**: `l1Fin2`
   ($f(x) = \|x\|_1 = |x_0| + |x_1|$ on `EuclideanSpace ℝ (Fin 2)`) and its sign subgradient oracle
   `l1Fin2Subgrad`, with convexity (`isConvexSubgradOracle_l1Fin2`), $\sqrt{2}$-bounded subgradients
   (`norm_l1Fin2Subgrad`, `hasBoundedSubgradOracle_l1Fin2`, `l1Fin2_sqrt_two_lipschitz`),
   $\ell_1$-Lipschitz continuity (`abs_sub_l1Fin2_le`, `abs_sub_l1Fin2_le_l1Fin2_sub`), failure of
   Euclidean $1$-Lipschitz continuity (`erratum_example1_l1Fin2_not_one_lipschitz_euclidean`), and
   global minimum $0$ at the origin (`isLeast_l1Fin2`, `ciInf_l1Fin2`).
2. **Example 1.1 (Non-convergence of CGD with Top-$1$)**: Starting from
   $x^0 = (\gamma / 2, -1)^\top$ (`cgdCounterexampleInit`), the iterates of vanilla Compressed
   Gradient Descent (`cgdIter`) with `topKCompressor 1` oscillate along
   $x^t = (\gamma (-1)^t / 2, -1)^\top$ (`cgdCounterexamplePoint`, `cgdIter_l1Fin2_topK_one`) and
   satisfy $f(x^t) - \min_x f(x) = 1 + \gamma / 2$ for all $t \ge 0$ and $\gamma \ge 0$
   (`distAverage_cgdIter_l1Fin2_sub_min`, `distAverage_cgdIter_l1Fin2_sub_ciInf`,
   `exists_cgd_topK_one_nonconvergence`).
3. **Example 1.2 (Linear divergence of EF21 with Top-$1$)**: Starting from
   $x^0 = (\gamma / 2, -1)^\top$ and $v_i^0 = (1, 1)^\top$ (`ef21CounterexampleInitEst`), the
   iterates of `EF21` (`ef21Iter`) with `topKCompressor 1` follow
   $x^t = (\gamma (-1)^t / 2, -1 - t \gamma)^\top$ and $v_i^t = ((-1)^t, 1)^\top$
   (`ef21CounterexamplePoint`, `ef21CounterexampleEst`, `ef21Iter_l1Fin2_topK_one`) and diverge
   linearly at rate $f(x^t) - \min_x f(x) = 1 + \gamma / 2 + t \gamma$ for all $t \ge 0$ and
   $\gamma \ge 0$ (`distAverage_ef21Iter_l1Fin2_sub_min`, `distAverage_ef21Iter_l1Fin2_sub_ciInf`,
   `exists_ef21_topK_one_divergence`).

All declarations live in `namespace Papers.arxiv_2505_06053`.

## Main declarations

- **2D $\ell_1$ objective and subgradient oracle**:
  `l1Fin2`, `l1Fin2_def`, `l1Fin2_apply`, `l1Fin2_zero`, `l1Fin2_nonneg`, `isMinOn_l1Fin2_zero`,
  `isLeast_l1Fin2`, `ciInf_l1Fin2`, `abs_sub_l1Fin2_le`, `abs_sub_l1Fin2_le_l1Fin2_sub`,
  `l1Fin2Subgrad`, `l1Fin2Subgrad_def`, `l1Fin2Subgrad_apply_zero`, `l1Fin2Subgrad_apply_one`,
  `isConvexSubgradOracle_l1Fin2`, `convexOn_univ_l1Fin2`, `norm_l1Fin2Subgrad`,
  `hasBoundedSubgradOracle_l1Fin2`, `l1Fin2_sqrt_two_lipschitz`,
  `erratum_example1_l1Fin2_not_one_lipschitz_euclidean`, `distAverage_l1Fin2`,
  `ciInf_distAverage_l1Fin2`.
- **Example 1.1 (`CGD` non-convergence)**:
  `cgdCounterexampleInit`, `cgdCounterexamplePoint`, `l1Fin2_cgdCounterexamplePoint`,
  `l1Fin2Subgrad_cgdCounterexamplePoint`, `topKCompressor_one_l1Fin2Subgrad_cgdCounterexamplePoint`,
  `cgdStep_cgdCounterexamplePoint`, `cgdIter_l1Fin2_topK_one`,
  `cgdIter_l1Fin2_topK_one_of_nonneg`, `distAverage_cgdIter_l1Fin2_sub_min`,
  `distAverage_cgdIter_l1Fin2_sub_ciInf`, `exists_cgd_topK_one_nonconvergence`.
- **Example 1.2 (`EF21` linear divergence)**:
  `ef21CounterexampleInitEst`, `ef21CounterexamplePoint`, `ef21CounterexampleEst`,
  `l1Fin2_ef21CounterexamplePoint`, `l1Fin2Subgrad_ef21CounterexamplePoint`,
  `topKCompressor_one_ef21_diff`, `ef21Step_ef21Counterexample`, `ef21Iter_l1Fin2_topK_one`,
  `ef21Iter_l1Fin2_topK_one_x_of_nonneg`, `distAverage_ef21Iter_l1Fin2_sub_min`,
  `distAverage_ef21Iter_l1Fin2_sub_ciInf`, `exists_ef21_topK_one_divergence`.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{example:div_CGD}` (Section 1, lines 71–76) and Appendix B Proof of Example 1.1
  (lines 630–643): `cgdCounterexampleInit`, `cgdCounterexamplePoint`,
  `l1Fin2Subgrad_cgdCounterexamplePoint`, `topKCompressor_one_l1Fin2Subgrad_cgdCounterexamplePoint`,
  `cgdIter_l1Fin2_topK_one`, `distAverage_cgdIter_l1Fin2_sub_min`,
  `distAverage_cgdIter_l1Fin2_sub_ciInf`, `exists_cgd_topK_one_nonconvergence`.
- `\label{example:div_ef21}` (Section 1, lines 106–111) and Appendix B Proof of Example 1.2
  (lines 647–665): `ef21CounterexampleInitEst`, `ef21CounterexamplePoint`, `ef21CounterexampleEst`,
  `l1Fin2Subgrad_ef21CounterexamplePoint`, `topKCompressor_one_ef21_diff`,
  `ef21Iter_l1Fin2_topK_one`, `distAverage_ef21Iter_l1Fin2_sub_min`,
  `distAverage_ef21Iter_l1Fin2_sub_ciInf`, `exists_ef21_topK_one_divergence`.

## Formalization Notes

See `README.md#formalization-notes` and `erratum_example1_l1Fin2_not_one_lipschitz_euclidean`
for the Example 1.1 ($1$- vs. $\sqrt{2}$-Lipschitz under Euclidean norm) discrepancy.
-/

@[expose] public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Concrete 2D $\ell_1$ objective and subgradient oracle on `EuclideanSpace ℝ (Fin 2)` -/

private lemma ext_fin_two {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp] private lemma toLp_cons_zero (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

@[simp] private lemma toLp_cons_one (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

/-- The two-dimensional $\ell_1$ norm objective $f(x) = \|x\|_1 = |x_0| + |x_1|$ on
`EuclideanSpace ℝ (Fin 2)` used in the non-convergence and divergence counterexamples for
`CGD` (Example 1.1) and `EF21` (Example 1.2). -/
def l1Fin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0| + |x 1|

/-- Definitional unfolding of `l1Fin2`. -/
theorem l1Fin2_def (x : EuclideanSpace ℝ (Fin 2)) : l1Fin2 x = |x 0| + |x 1| := rfl

@[simp, grind =] theorem l1Fin2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    l1Fin2 x = |x 0| + |x 1| := rfl

/-- `l1Fin2` vanishes at the origin. -/
theorem l1Fin2_zero : l1Fin2 0 = 0 := by simp

/-- The $\ell_1$ objective `l1Fin2` is everywhere nonnegative. -/
theorem l1Fin2_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ l1Fin2 x :=
  add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))

/-- The origin $0 \in \mathbb{R}^2$ is a global minimizer of `l1Fin2` on `Set.univ`. -/
theorem isMinOn_l1Fin2_zero : IsMinOn l1Fin2 Set.univ 0 :=
  fun x _ ↦ by simpa [l1Fin2_zero] using l1Fin2_nonneg x

/-- The value `l1Fin2 0 = 0` is the least element of `Set.range l1Fin2`. -/
theorem isLeast_l1Fin2 : IsLeast (Set.range l1Fin2) (l1Fin2 0) :=
  ⟨⟨0, rfl⟩, Set.forall_mem_range.mpr fun x ↦ by simpa [l1Fin2_zero] using l1Fin2_nonneg x⟩

/-- The global infimum $\inf_{x \in \mathbb{R}^2} \|x\|_1$ equals $0$. -/
theorem ciInf_l1Fin2 : (⨅ x : EuclideanSpace ℝ (Fin 2), l1Fin2 x) = 0 := by
  refine le_antisymm ?_ (le_ciInf l1Fin2_nonneg)
  exact (ciInf_le ⟨0, Set.forall_mem_range.mpr l1Fin2_nonneg⟩
    (0 : EuclideanSpace ℝ (Fin 2))).trans (by simp)

/-- Reverse triangle inequality ($\ell_1$-Lipschitz continuity with constant $1$) for `l1Fin2`:
$|\|x\|_1 - \|y\|_1| \le |x_0 - y_0| + |x_1 - y_1|$. -/
theorem abs_sub_l1Fin2_le (x y : EuclideanSpace ℝ (Fin 2)) :
    |l1Fin2 x - l1Fin2 y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hrew : l1Fin2 x - l1Fin2 y = (|x 0| - |y 0|) + (|x 1| - |y 1|) := by
    rw [l1Fin2_def, l1Fin2_def]; ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add (abs_abs_sub_abs_le_abs_sub (x 0) (y 0))
    (abs_abs_sub_abs_le_abs_sub (x 1) (y 1)))

/-- The objective `l1Fin2` is $1$-Lipschitz with respect to the $\ell_1$ distance
`l1Fin2 (x - y)`. -/
theorem abs_sub_l1Fin2_le_l1Fin2_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    |l1Fin2 x - l1Fin2 y| ≤ l1Fin2 (x - y) := by
  simpa [l1Fin2_def] using abs_sub_l1Fin2_le x y

/-- Canonical subgradient oracle for `l1Fin2` returning $\mathrm{sign}(x_j) \in \{-1, 1\}$
coordinatewise (with $\mathrm{sign}(0) = 1$). -/
noncomputable def l1Fin2Subgrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if 0 ≤ x 0 then 1 else -1), (if 0 ≤ x 1 then 1 else -1)]

/-- Definitional unfolding of `l1Fin2Subgrad`. -/
theorem l1Fin2Subgrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    l1Fin2Subgrad x =
      WithLp.toLp 2 ![(if 0 ≤ x 0 then 1 else -1), (if 0 ≤ x 1 then 1 else -1)] := rfl

@[simp, grind =] theorem l1Fin2Subgrad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    l1Fin2Subgrad x 0 = if 0 ≤ x 0 then 1 else -1 := rfl

@[simp, grind =] theorem l1Fin2Subgrad_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    l1Fin2Subgrad x 1 = if 0 ≤ x 1 then 1 else -1 := rfl

private lemma abs_add_sign_mul_sub_le (a b : ℝ) :
    |a| + (if 0 ≤ a then (1 : ℝ) else -1) * (b - a) ≤ |b| := by
  split_ifs with ha
  · have ha' : |a| = a := abs_of_nonneg ha
    linarith [le_abs_self b]
  · have ha' : |a| = -a := abs_of_neg (not_le.mp ha)
    linarith [neg_le_abs b]

/-- `l1Fin2Subgrad` is a valid global convex subgradient oracle for `l1Fin2`. -/
theorem isConvexSubgradOracle_l1Fin2 : IsConvexSubgradOracle l1Fin2 l1Fin2Subgrad := by
  rw [isConvexSubgradOracle_iff]
  intro x y
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [l1Fin2_apply, l1Fin2Subgrad_apply_zero, l1Fin2Subgrad_apply_one,
    PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  linarith [abs_add_sign_mul_sub_le (x 0) (y 0), abs_add_sign_mul_sub_le (x 1) (y 1)]

/-- The two-dimensional $\ell_1$ objective `l1Fin2` is convex on `Set.univ`. -/
theorem convexOn_univ_l1Fin2 : ConvexOn ℝ Set.univ l1Fin2 :=
  isConvexSubgradOracle_l1Fin2.convexOn_univ

/-- Every subgradient vector returned by `l1Fin2Subgrad` has Euclidean norm $\sqrt{2}$. -/
@[simp, grind =] theorem norm_l1Fin2Subgrad (x : EuclideanSpace ℝ (Fin 2)) :
    ‖l1Fin2Subgrad x‖ = Real.sqrt 2 := by
  have hsq : ‖l1Fin2Subgrad x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖l1Fin2Subgrad x 0‖ ^ 2 = 1 := by
      rw [l1Fin2Subgrad_apply_zero]; split_ifs <;> simp
    have h1 : ‖l1Fin2Subgrad x 1‖ ^ 2 = 1 := by
      rw [l1Fin2Subgrad_apply_one]; split_ifs <;> simp
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- `l1Fin2Subgrad` satisfies the bounded subgradient oracle assumption with $M = \sqrt{2}$. -/
theorem hasBoundedSubgradOracle_l1Fin2 :
    HasBoundedSubgradOracle (Real.sqrt 2) l1Fin2Subgrad := by
  rw [hasBoundedSubgradOracle_iff]
  intro x
  exact (norm_l1Fin2Subgrad x).le

/-- Under the standing Euclidean $\ell_2$-norm on $\mathbb{R}^2$, `l1Fin2` is
$\sqrt{2}$-Lipschitz continuous. -/
theorem l1Fin2_sqrt_two_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    |l1Fin2 x - l1Fin2 y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hsq : (|x 0 - y 0| + |x 1 - y 1|) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1)]
  have hle : |x 0 - y 0| + |x 1 - y 1| ≤ Real.sqrt 2 * ‖x - y‖ :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  exact (abs_sub_l1Fin2_le x y).trans hle

/-- **Section 1 Example 1.1 (`main.tex:72`) norm-convention erratum**: although `l1Fin2` is
$1$-Lipschitz with respect to the $\ell_1$-norm (`abs_sub_l1Fin2_le_l1Fin2_sub`), under the
standing Euclidean $\ell_2$-norm (`main.tex:166`) it fails $1$-Lipschitz continuity
($|f(1, 1) - f(0, 0)| = 2 > \sqrt{2} = \|(1, 1) - (0, 0)\|_2$) and instead satisfies sharp
Lipschitz constant $\sqrt{2}$ (`l1Fin2_sqrt_two_lipschitz`). -/
theorem erratum_example1_l1Fin2_not_one_lipschitz_euclidean :
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 2), |l1Fin2 x - l1Fin2 y| ≤ 1 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), |l1Fin2 x - l1Fin2 y| ≤ Real.sqrt 2 * ‖x - y‖) := by
  refine ⟨fun h ↦ ?_, l1Fin2_sqrt_two_lipschitz⟩
  have hx := h (WithLp.toLp 2 ![1, 1]) 0
  have hnorm : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) - 0‖ = Real.sqrt 2 := by
    rw [sub_zero, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hl1 : |l1Fin2 (WithLp.toLp 2 ![1, 1]) - l1Fin2 0| = 2 := by norm_num [l1Fin2]
  rw [hnorm, hl1, one_mul] at hx
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- In the identical-function regime $f_i = \text{`l1Fin2`}$ for $0 < n$, the distributed average
coincides with `l1Fin2`. -/
theorem distAverage_l1Fin2 {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    distAverage n (fun _ ↦ l1Fin2) x = l1Fin2 x :=
  distAverage_const hn l1Fin2 (fun _ ↦ rfl) x

/-- For any $n$, the distributed average of `l1Fin2` vanishes at $0$. -/
theorem distAverage_l1Fin2_zero (n : ℕ) :
    distAverage n (fun _ ↦ l1Fin2) 0 = 0 := by
  simp [distAverage_apply]

/-- For $0 < n$, the global infimum of `distAverage n (fun _ ↦ l1Fin2)` is $0$. -/
theorem ciInf_distAverage_l1Fin2 {n : ℕ} (hn : 0 < n) :
    (⨅ x : EuclideanSpace ℝ (Fin 2), distAverage n (fun _ ↦ l1Fin2) x) = 0 := by
  simp_rw [distAverage_l1Fin2 hn]
  exact ciInf_l1Fin2

/-- Initial model vector $x^0 = (\gamma / 2, -1)^\top \in \mathbb{R}^2$ shared by the `CGD` and
`EF21` counterexamples (Appendix B, lines 632 and 650). -/
noncomputable def cgdCounterexampleInit (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γ / 2, -1]

/-- Definitional unfolding of `cgdCounterexampleInit`. -/
theorem cgdCounterexampleInit_def (γ : ℝ) :
    cgdCounterexampleInit γ = WithLp.toLp 2 ![γ / 2, -1] := rfl

@[simp, grind =] theorem cgdCounterexampleInit_apply_zero (γ : ℝ) :
    cgdCounterexampleInit γ 0 = γ / 2 := rfl

@[simp, grind =] theorem cgdCounterexampleInit_apply_one (γ : ℝ) :
    cgdCounterexampleInit γ 1 = -1 := rfl

/-- Initial local gradient estimator $v_i^0 = (1, 1)^\top \in \mathbb{R}^2$ for the `EF21`
counterexample (Appendix B, line 650). -/
noncomputable def ef21CounterexampleInitEst : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `ef21CounterexampleInitEst`. -/
theorem ef21CounterexampleInitEst_def :
    ef21CounterexampleInitEst = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem ef21CounterexampleInitEst_apply_zero :
    ef21CounterexampleInitEst 0 = 1 := rfl

@[simp, grind =] theorem ef21CounterexampleInitEst_apply_one :
    ef21CounterexampleInitEst 1 = 1 := rfl

private lemma ite_nonneg_mul_neg_one_pow_div_two {γ : ℝ} (hγ : 0 < γ) (t : ℕ)
    [Decidable (0 ≤ γ * (-1 : ℝ) ^ t / 2)] :
    (if 0 ≤ γ * (-1 : ℝ) ^ t / 2 then (1 : ℝ) else -1) = (-1 : ℝ) ^ t := by
  split_ifs with h
  · rcases Nat.even_or_odd t with ht | ht
    · exact ht.neg_one_pow.symm
    · rw [ht.neg_one_pow, mul_neg_one] at h
      linarith
  · rcases Nat.even_or_odd t with ht | ht
    · rw [ht.neg_one_pow, mul_one] at h
      exact absurd (by positivity) h
    · exact ht.neg_one_pow.symm

/-! ### 2. Example 1.1: Non-convergence of CGD with Top-1 compressor -/

/-- Closed-form `CGD` iterate $x^t = (\gamma (-1)^t / 2, -1)^\top \in \mathbb{R}^2$ at step $t$
(Appendix B, line 636). -/
noncomputable def cgdCounterexamplePoint (γ : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γ * (-1 : ℝ) ^ t / 2, -1]

/-- Definitional unfolding of `cgdCounterexamplePoint`. -/
theorem cgdCounterexamplePoint_def (γ : ℝ) (t : ℕ) :
    cgdCounterexamplePoint γ t = WithLp.toLp 2 ![γ * (-1 : ℝ) ^ t / 2, -1] := rfl

@[simp, grind =] theorem cgdCounterexamplePoint_apply_zero (γ : ℝ) (t : ℕ) :
    cgdCounterexamplePoint γ t 0 = γ * (-1 : ℝ) ^ t / 2 := rfl

@[simp, grind =] theorem cgdCounterexamplePoint_apply_one (γ : ℝ) (t : ℕ) :
    cgdCounterexamplePoint γ t 1 = -1 := rfl

@[simp, grind =] theorem cgdCounterexamplePoint_zero (γ : ℝ) :
    cgdCounterexamplePoint γ 0 = cgdCounterexampleInit γ :=
  ext_fin_two (by simp) (by simp)

@[simp, grind =] theorem cgdCounterexamplePoint_zero_stepsize (t : ℕ) :
    cgdCounterexamplePoint 0 t = cgdCounterexampleInit 0 :=
  ext_fin_two (by simp) (by simp)

/-- For any $\gamma \ge 0$ and $t \in \mathbb{N}$, the $\ell_1$ objective value at
`cgdCounterexamplePoint γ t` is $1 + \gamma / 2$. -/
theorem l1Fin2_cgdCounterexamplePoint {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    l1Fin2 (cgdCounterexamplePoint γ t) = 1 + γ / 2 := by
  rw [l1Fin2_apply, cgdCounterexamplePoint_apply_zero, cgdCounterexamplePoint_apply_one,
    abs_div, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg hγ,
    abs_of_pos (zero_lt_two' ℝ), abs_neg, abs_one, add_comm]

/-- Subgradient of `l1Fin2` along the `CGD` counterexample trajectory for $\gamma > 0$:
$f'(x^t) = ((-1)^t, -1)^\top$ (Appendix B, line 636). -/
theorem l1Fin2Subgrad_cgdCounterexamplePoint {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    l1Fin2Subgrad (cgdCounterexamplePoint γ t) = WithLp.toLp 2 ![(-1 : ℝ) ^ t, -1] := by
  refine ext_fin_two ?_ (by simp)
  rw [l1Fin2Subgrad_apply_zero, cgdCounterexamplePoint_apply_zero, toLp_cons_zero]
  exact ite_nonneg_mul_neg_one_pow_div_two hγ t

/-- Applying `topKCompressor 1` to the subgradient at `cgdCounterexamplePoint γ t` for $\gamma > 0$
retains the first coordinate $(-1)^t$ and zeroes the second coordinate (Appendix B, line 640). -/
theorem topKCompressor_one_l1Fin2Subgrad_cgdCounterexamplePoint {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    topKCompressor 1 (l1Fin2Subgrad (cgdCounterexamplePoint γ t)) =
      WithLp.toLp 2 ![(-1 : ℝ) ^ t, 0] := by
  have hle :
      |l1Fin2Subgrad (cgdCounterexamplePoint γ t) 1| ≤
        |l1Fin2Subgrad (cgdCounterexamplePoint γ t) 0| := by
    rw [l1Fin2Subgrad_cgdCounterexamplePoint hγ t]
    simp
  have htop := topKCompressor_one_fin_two_of_abs_le hle
  refine ext_fin_two ?_ ?_
  · simpa [l1Fin2Subgrad_cgdCounterexamplePoint hγ t] using htop.1
  · simpa using htop.2

/-- One step of `CGD` with `topKCompressor 1` from `cgdCounterexamplePoint γ t` produces
`cgdCounterexamplePoint γ (t + 1)` whenever $0 < n$ and $0 < \gamma$ (Appendix B, line 640). -/
theorem cgdStep_cgdCounterexamplePoint {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    cgdStep n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad) (cgdCounterexamplePoint γ t) =
      cgdCounterexamplePoint γ (t + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cgdStep_def, topKCompressor_one_l1Fin2Subgrad_cgdCounterexamplePoint hγ t,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine ext_fin_two ?_ ?_
  · simp only [PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, smul_eq_mul,
      cgdCounterexamplePoint_apply_zero, Matrix.cons_val_zero, pow_succ]
    field_simp [hn0]
    ring
  · simp

/-- Exact closed-form trajectory of `CGD` with `topKCompressor 1` on `l1Fin2` for $0 < n$ and
$0 < \gamma$ (Appendix B, lines 635–642). -/
theorem cgdIter_l1Fin2_topK_one {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    cgdIter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad) (cgdCounterexampleInit γ) t =
      cgdCounterexamplePoint γ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cgdIter_succ, ih, cgdStep_cgdCounterexamplePoint hn hγ t]

/-- With zero stepsize $\gamma = 0$, a `CGD` step leaves any point unchanged. -/
@[simp, grind =] theorem cgdStep_zero_stepsize {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (C : E → E) (f' : Fin n → E → E) (x : E) :
    cgdStep n 0 C f' x = x := by
  simp [cgdStep_def]

/-- With zero stepsize $\gamma = 0$, the `CGD` iterate sequence remains at $x^0$ for all $t$. -/
@[simp, grind =] theorem cgdIter_zero_stepsize {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (C : E → E) (f' : Fin n → E → E) (x0 : E) (t : ℕ) :
    cgdIter n 0 C f' x0 t = x0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cgdIter_succ, ih, cgdStep_zero_stepsize]

/-- Exact closed-form trajectory of `CGD` with `topKCompressor 1` on `l1Fin2` for $0 < n$ and all
$\gamma \ge 0$. -/
theorem cgdIter_l1Fin2_topK_one_of_nonneg {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    cgdIter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad) (cgdCounterexampleInit γ) t =
      cgdCounterexamplePoint γ t := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · exact cgdIter_l1Fin2_topK_one hn hγ_pos t

/-- **Example 1.1** (`\label{example:div_CGD}`, suboptimality relative to $x^* = 0$):
For any $n \ge 1$, stepsize $\gamma \ge 0$, and iteration $t \ge 0$, the iterates of `CGD` with
`topKCompressor 1` initialized at $x^0 = (\gamma / 2, -1)^\top$ satisfy
$f(x^t) - f(0) = 1 + \gamma / 2$. -/
theorem distAverage_cgdIter_l1Fin2_sub_min {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    distAverage n (fun _ ↦ l1Fin2)
        (cgdIter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad) (cgdCounterexampleInit γ) t) -
      distAverage n (fun _ ↦ l1Fin2) 0 = 1 + γ / 2 := by
  rw [cgdIter_l1Fin2_topK_one_of_nonneg hn hγ t, distAverage_l1Fin2 hn,
    distAverage_l1Fin2_zero, sub_zero, l1Fin2_cgdCounterexamplePoint hγ t]

/-- **Example 1.1** (`\label{example:div_CGD}`, suboptimality relative to $\inf_x f(x)$):
For any $n \ge 1$, stepsize $\gamma \ge 0$, and iteration $t \ge 0$, the iterates of `CGD` with
`topKCompressor 1` initialized at $x^0 = (\gamma / 2, -1)^\top$ satisfy
$f(x^t) - \inf_x f(x) = 1 + \gamma / 2$. -/
theorem distAverage_cgdIter_l1Fin2_sub_ciInf {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    distAverage n (fun _ ↦ l1Fin2)
        (cgdIter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad) (cgdCounterexampleInit γ) t) -
      (⨅ x : EuclideanSpace ℝ (Fin 2), distAverage n (fun _ ↦ l1Fin2) x) = 1 + γ / 2 := by
  rw [ciInf_distAverage_l1Fin2 hn, ← distAverage_l1Fin2_zero n]
  exact distAverage_cgdIter_l1Fin2_sub_min hn hγ t

/-- Existential statement of **Example 1.1**: for any $n \ge 1$, the
identical-worker 2D $\ell_1$ problem instance with `topKCompressor 1` and any $\gamma \ge 0$
admits an initial point $x^0 \in \mathbb{R}^2$ from which `CGD` maintains constant suboptimality
$f(x^t) - \inf_x f(x) = 1 + \gamma / 2$ for all $t \ge 0$. -/
theorem exists_cgd_topK_one_nonconvergence {n : ℕ} (hn : 0 < n) :
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f' : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin n, f i = l1Fin2) ∧
      (∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle (Real.sqrt 2) (f' i)) ∧
      ∀ {γ : ℝ}, 0 ≤ γ →
        ∃ x0 : EuclideanSpace ℝ (Fin 2), ∀ t : ℕ,
          distAverage n f (cgdIter n γ (topKCompressor 1) f' x0 t) -
            (⨅ x : EuclideanSpace ℝ (Fin 2), distAverage n f x) = 1 + γ / 2 :=
  ⟨fun _ ↦ l1Fin2, fun _ ↦ l1Fin2Subgrad, fun _ ↦ rfl,
    fun _ ↦ isConvexSubgradOracle_l1Fin2, fun _ ↦ hasBoundedSubgradOracle_l1Fin2,
    fun hγ ↦ ⟨cgdCounterexampleInit _, distAverage_cgdIter_l1Fin2_sub_ciInf hn hγ⟩⟩

/-! ### 3. Example 1.2: Linear divergence of EF21 with Top-1 compressor -/

/-- Closed-form `EF21` primal iterate $x^t = (\gamma (-1)^t / 2, -1 - t \gamma)^\top \in
\mathbb{R}^2$ at step $t$ (Appendix B, line 655). -/
noncomputable def ef21CounterexamplePoint (γ : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γ * (-1 : ℝ) ^ t / 2, -1 - (t : ℝ) * γ]

/-- Definitional unfolding of `ef21CounterexamplePoint`. -/
theorem ef21CounterexamplePoint_def (γ : ℝ) (t : ℕ) :
    ef21CounterexamplePoint γ t =
      WithLp.toLp 2 ![γ * (-1 : ℝ) ^ t / 2, -1 - (t : ℝ) * γ] := rfl

@[simp, grind =] theorem ef21CounterexamplePoint_apply_zero (γ : ℝ) (t : ℕ) :
    ef21CounterexamplePoint γ t 0 = γ * (-1 : ℝ) ^ t / 2 := rfl

@[simp, grind =] theorem ef21CounterexamplePoint_apply_one (γ : ℝ) (t : ℕ) :
    ef21CounterexamplePoint γ t 1 = -1 - (t : ℝ) * γ := rfl

@[simp, grind =] theorem ef21CounterexamplePoint_zero (γ : ℝ) :
    ef21CounterexamplePoint γ 0 = cgdCounterexampleInit γ :=
  ext_fin_two (by simp) (by simp)

@[simp, grind =] theorem ef21CounterexamplePoint_zero_stepsize (t : ℕ) :
    ef21CounterexamplePoint 0 t = cgdCounterexampleInit 0 :=
  ext_fin_two (by simp) (by simp)

/-- Closed-form `EF21` local gradient estimator $v_i^t = ((-1)^t, 1)^\top \in \mathbb{R}^2$ at
step $t$ (Appendix B, line 655). -/
noncomputable def ef21CounterexampleEst (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 : ℝ) ^ t, 1]

/-- Definitional unfolding of `ef21CounterexampleEst`. -/
theorem ef21CounterexampleEst_def (t : ℕ) :
    ef21CounterexampleEst t = WithLp.toLp 2 ![(-1 : ℝ) ^ t, 1] := rfl

@[simp, grind =] theorem ef21CounterexampleEst_apply_zero (t : ℕ) :
    ef21CounterexampleEst t 0 = (-1 : ℝ) ^ t := rfl

@[simp, grind =] theorem ef21CounterexampleEst_apply_one (t : ℕ) :
    ef21CounterexampleEst t 1 = 1 := rfl

@[simp, grind =] theorem ef21CounterexampleEst_zero :
    ef21CounterexampleEst 0 = ef21CounterexampleInitEst :=
  ext_fin_two (by simp) (by simp)

/-- For any $\gamma \ge 0$ and $t \in \mathbb{N}$, the $\ell_1$ objective value at
`ef21CounterexamplePoint γ t` is $1 + \gamma / 2 + t \gamma$. -/
theorem l1Fin2_ef21CounterexamplePoint {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    l1Fin2 (ef21CounterexamplePoint γ t) = 1 + γ / 2 + (t : ℝ) * γ := by
  have hneg : -1 - (t : ℝ) * γ < 0 := by
    have htγ : 0 ≤ (t : ℝ) * γ := mul_nonneg (Nat.cast_nonneg t) hγ
    linarith
  rw [l1Fin2_apply, ef21CounterexamplePoint_apply_zero, ef21CounterexamplePoint_apply_one,
    abs_div, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg hγ,
    abs_of_pos (zero_lt_two' ℝ), abs_of_neg hneg]
  ring

/-- Subgradient of `l1Fin2` along the `EF21` counterexample trajectory for $\gamma > 0$:
$f'(x^t) = ((-1)^t, -1)^\top$ (Appendix B, line 655). -/
theorem l1Fin2Subgrad_ef21CounterexamplePoint {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    l1Fin2Subgrad (ef21CounterexamplePoint γ t) = WithLp.toLp 2 ![(-1 : ℝ) ^ t, -1] := by
  have hneg : ¬ (0 ≤ -1 - (t : ℝ) * γ) := by
    have htγ : 0 ≤ (t : ℝ) * γ := mul_nonneg (Nat.cast_nonneg t) hγ.le
    linarith
  refine ext_fin_two ?_ (by simp [hneg])
  rw [l1Fin2Subgrad_apply_zero, ef21CounterexamplePoint_apply_zero, toLp_cons_zero]
  exact ite_nonneg_mul_neg_one_pow_div_two hγ t

/-- Applying `topKCompressor 1` to the `EF21` subgradient difference
$f'(x^{t+1}) - v_i^t = (2 (-1)^{t+1}, -2)^\top$ retains the first coordinate $2 (-1)^{t+1}$ and
zeroes the second coordinate (Appendix B, line 662). -/
theorem topKCompressor_one_ef21_diff {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    topKCompressor 1 (l1Fin2Subgrad (ef21CounterexamplePoint γ (t + 1)) -
        ef21CounterexampleEst t) =
      WithLp.toLp 2 ![2 * (-1 : ℝ) ^ (t + 1), 0] := by
  set d := l1Fin2Subgrad (ef21CounterexamplePoint γ (t + 1)) - ef21CounterexampleEst t
  have hd0 : d 0 = 2 * (-1 : ℝ) ^ (t + 1) := by
    simp only [d, PiLp.sub_apply, l1Fin2Subgrad_ef21CounterexamplePoint hγ (t + 1),
      Matrix.cons_val_zero, ef21CounterexampleEst_apply_zero, pow_succ]
    ring
  have hd1 : d 1 = -2 := by
    simp only [d, PiLp.sub_apply, l1Fin2Subgrad_ef21CounterexamplePoint hγ (t + 1),
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ef21CounterexampleEst_apply_one]
    norm_num
  have hle : |d 1| ≤ |d 0| := by
    rw [hd0, hd1, abs_mul, abs_neg_one_pow]
    norm_num
  have htop := topKCompressor_one_fin_two_of_abs_le hle
  refine ext_fin_two ?_ ?_
  · simpa [hd0] using htop.1
  · simpa using htop.2

/-- One step of `EF21` with `topKCompressor 1` advances the counterexample state from step $t$ to
step $t + 1$ whenever $0 < n$ and $0 < \gamma$ (Appendix B, lines 659–664). -/
theorem ef21Step_ef21Counterexample {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    ef21Step n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
        ⟨ef21CounterexamplePoint γ t, fun _ ↦ ef21CounterexampleEst t⟩ =
      ⟨ef21CounterexamplePoint γ (t + 1), fun _ ↦ ef21CounterexampleEst (t + 1)⟩ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have havg :
      ef21AvgEst (⟨ef21CounterexamplePoint γ t, fun _ ↦ ef21CounterexampleEst t⟩ :
          EF21State n (EuclideanSpace ℝ (Fin 2))) =
        ef21CounterexampleEst t := by
    rw [ef21AvgEst_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    refine ext_fin_two ?_ ?_
    · simp [hn0]
    · simp [hn0]
  have hx :
      (ef21Step n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
          ⟨ef21CounterexamplePoint γ t, fun _ ↦ ef21CounterexampleEst t⟩).x =
        ef21CounterexamplePoint γ (t + 1) := by
    rw [ef21Step_x, havg]
    refine ext_fin_two ?_ ?_
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ef21CounterexamplePoint_apply_zero, ef21CounterexampleEst_apply_zero, pow_succ]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ef21CounterexamplePoint_apply_one, ef21CounterexampleEst_apply_one, Nat.cast_add,
        Nat.cast_one]
      ring
  refine EF21State.ext hx (funext fun i ↦ ?_)
  rw [ef21Step_v, hx]
  change ef21CounterexampleEst t +
      topKCompressor 1 (l1Fin2Subgrad (ef21CounterexamplePoint γ (t + 1)) -
        ef21CounterexampleEst t) =
    ef21CounterexampleEst (t + 1)
  rw [topKCompressor_one_ef21_diff hγ t]
  refine ext_fin_two ?_ ?_
  · simp only [PiLp.add_apply, ef21CounterexampleEst_apply_zero, Matrix.cons_val_zero, pow_succ]
    ring
  · simp

/-- Exact closed-form state trajectory of `EF21` with `topKCompressor 1` on `l1Fin2` for $0 < n$
and $0 < \gamma$ (Appendix B, lines 653–664). -/
theorem ef21Iter_l1Fin2_topK_one {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    ef21Iter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
        ⟨cgdCounterexampleInit γ, fun _ ↦ ef21CounterexampleInitEst⟩ t =
      ⟨ef21CounterexamplePoint γ t, fun _ ↦ ef21CounterexampleEst t⟩ := by
  induction t with
  | zero =>
    refine EF21State.ext (by simp) (funext fun _ ↦ by simp)
  | succ t ih =>
    rw [ef21Iter_succ, ih, ef21Step_ef21Counterexample hn hγ t]

/-- With zero stepsize $\gamma = 0$, an `EF21` step leaves the primal model parameter unchanged. -/
theorem ef21Step_zero_stepsize_x {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (C : E → E) (f' : Fin n → E → E) (s : EF21State n E) :
    (ef21Step n 0 C f' s).x = s.x := by
  simp

/-- With zero stepsize $\gamma = 0$, the `EF21` primal iterate sequence remains at $s_0.x$ for
all $t$. -/
@[simp, grind =] theorem ef21Iter_zero_stepsize_x {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (C : E → E) (f' : Fin n → E → E) (s0 : EF21State n E) (t : ℕ) :
    (ef21Iter n 0 C f' s0 t).x = s0.x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ef21Iter_succ, ef21Step_zero_stepsize_x, ih]

/-- Exact closed-form primal trajectory of `EF21` with `topKCompressor 1` on `l1Fin2` for $0 < n$
and all $\gamma \ge 0$. -/
theorem ef21Iter_l1Fin2_topK_one_x_of_nonneg {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    (ef21Iter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
        ⟨cgdCounterexampleInit γ, fun _ ↦ ef21CounterexampleInitEst⟩ t).x =
      ef21CounterexamplePoint γ t := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · rw [ef21Iter_l1Fin2_topK_one hn hγ_pos t]

/-- **Example 1.2** (`\label{example:div_ef21}`, suboptimality relative to $x^* = 0$):
For any $n \ge 1$, stepsize $\gamma \ge 0$, and iteration $t \ge 0$, the iterates of `EF21` with
`topKCompressor 1` initialized at $x^0 = (\gamma / 2, -1)^\top$ and $v_i^0 = (1, 1)^\top$ satisfy
$f(x^t) - f(0) = 1 + \gamma / 2 + t \gamma$. -/
theorem distAverage_ef21Iter_l1Fin2_sub_min {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    distAverage n (fun _ ↦ l1Fin2)
        (ef21Iter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
          ⟨cgdCounterexampleInit γ, fun _ ↦ ef21CounterexampleInitEst⟩ t).x -
      distAverage n (fun _ ↦ l1Fin2) 0 = 1 + γ / 2 + (t : ℝ) * γ := by
  rw [ef21Iter_l1Fin2_topK_one_x_of_nonneg hn hγ t, distAverage_l1Fin2 hn,
    distAverage_l1Fin2_zero, sub_zero, l1Fin2_ef21CounterexamplePoint hγ t]

/-- **Example 1.2** (`\label{example:div_ef21}`, suboptimality relative to $\inf_x f(x)$):
For any $n \ge 1$, stepsize $\gamma \ge 0$, and iteration $t \ge 0$, the iterates of `EF21` with
`topKCompressor 1` initialized at $x^0 = (\gamma / 2, -1)^\top$ and $v_i^0 = (1, 1)^\top$ satisfy
$f(x^t) - \inf_x f(x) = 1 + \gamma / 2 + t \gamma$. -/
theorem distAverage_ef21Iter_l1Fin2_sub_ciInf {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    distAverage n (fun _ ↦ l1Fin2)
        (ef21Iter n γ (topKCompressor 1) (fun _ ↦ l1Fin2Subgrad)
          ⟨cgdCounterexampleInit γ, fun _ ↦ ef21CounterexampleInitEst⟩ t).x -
      (⨅ x : EuclideanSpace ℝ (Fin 2), distAverage n (fun _ ↦ l1Fin2) x) =
        1 + γ / 2 + (t : ℝ) * γ := by
  rw [ciInf_distAverage_l1Fin2 hn, ← distAverage_l1Fin2_zero n]
  exact distAverage_ef21Iter_l1Fin2_sub_min hn hγ t

/-- Existential statement of **Example 1.2**: for any $n \ge 1$, the
identical-worker 2D $\ell_1$ problem instance with `topKCompressor 1` and any $\gamma \ge 0$
admits an initial state $(x^0, v^0)$ from which `EF21` satisfies
$f(x^t) - \inf_x f(x) = 1 + \gamma / 2 + t \gamma$ for all $t \ge 0$. -/
theorem exists_ef21_topK_one_divergence {n : ℕ} (hn : 0 < n) :
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f' : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin n, f i = l1Fin2) ∧
      (∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle (Real.sqrt 2) (f' i)) ∧
      ∀ {γ : ℝ}, 0 ≤ γ →
        ∃ s0 : EF21State n (EuclideanSpace ℝ (Fin 2)), ∀ t : ℕ,
          distAverage n f (ef21Iter n γ (topKCompressor 1) f' s0 t).x -
            (⨅ x : EuclideanSpace ℝ (Fin 2), distAverage n f x) = 1 + γ / 2 + (t : ℝ) * γ :=
  ⟨fun _ ↦ l1Fin2, fun _ ↦ l1Fin2Subgrad, fun _ ↦ rfl,
    fun _ ↦ isConvexSubgradOracle_l1Fin2, fun _ ↦ hasBoundedSubgradOracle_l1Fin2,
    fun hγ ↦ ⟨⟨cgdCounterexampleInit _, fun _ ↦ ef21CounterexampleInitEst⟩,
      distAverage_ef21Iter_l1Fin2_sub_ciInf hn hγ⟩⟩

end Papers.arxiv_2505_06053
