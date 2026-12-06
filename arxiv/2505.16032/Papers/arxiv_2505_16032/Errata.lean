module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16032.CriticalLambda
public import Papers.arxiv_2505_16032.OperatorBounds

/-!
# Formalization Notes Counterexamples for Linehan–Balan (`arXiv:2505.16032v1`)

This module formalizes genuine-carrier counterexamples under standard Lean axioms showing exact
mathematical discrepancies in `arXiv:2505.16032v1` (`main.tex`):

1. **Unrepaired Lemma 4.7 (`main.tex:487-490`)**: without a fixed-point
   existence or bounded-orbit hypothesis, a Frobenius-nonexpansive and asymptotically regular
   self-map `nonexpansiveNoFixedPtMap` on `Matrix n m ℝ` (including `Matrix (Fin 2) (Fin 2) ℝ`)
   can have an empty fixed-point set and no convergent iterate sequence.
2. **Algorithm 1 lines 1 and 15 (`main.tex:193, 207`)**: setting
   `λ_C^* = ‖Xᵀ X Xᵀ‖_∞` and `λ_R^* = ‖Cᵀ X Xᵀ‖_1` omits the factor of `2` proved in Theorem 3.2
   (`main.tex:145, 149`), so `W = 0` is never optimal when `X ≠ 0` (resp. `Cᵀ X ≠ 0`), and on
   `X = C = diag(6/5, 1)` bisection on `[0, 216/125]` misses the `n_c = 1` (resp. `n_r = 1`) locus
   `[2, 432/125)`.
3. **Algorithm 1 lines 8–12 and 22–26 (`main.tex:200-204, 214-218`)**:
   `literalAlg1BisectionStep` sets `λ_min = λ` when `target > count` and `λ_max = λ` when
   `target < count`, opposite to decreasing selection counts. Even with corrected `λ^*`, this
   discards the valid interval on `diag(5/4, 1)` (`c = 1` / `r = 1`) and `diag(2, 1)`
   (`c = 2` / `r = 2`), whereas repaired `curBisectionStep` preserves the valid interval.
4. **Eq. (6) (`main.tex:124-127, 184`)**: the 1-based column-major subscript
   `i + (j - 1) * n` copies the stride `n` from Eq. (5) (`main.tex:119-121`) instead of `c`,
   causing index mismatches (`1 + (2 - 1) * c ≠ 1 + (2 - 1) * n`) and out-of-bounds indices
   (`m * c < c + (m - 1) * n`) whenever `c < n` and `2 ≤ m` (e.g. `c = 1, m = 3, n = 2`).
5. **Lemma 3.1 & Theorem 3.2 boundary guards (`main.tex:130-158`)**: without `[Nonempty]`
   (`Fin 0`), the critical-threshold equivalences fail for `lam < 0`; and at `λ = λ^* = 0`
   (`X = 0` or `Cᵀ X = 0`), `W = 0` is not the unique minimizer.

## Main declarations

* `nonexpansiveNoFixedPtMap`, `isNonexpansiveOn_nonexpansiveNoFixedPtMap`,
  `isAsymptoticallyRegularOn_nonexpansiveNoFixedPtMap`,
  `fixedPoints_nonexpansiveNoFixedPtMap_eq_empty`,
  `not_exists_tendsto_fixedPoints_nonexpansiveNoFixedPtMap`,
  `not_exists_tendsto_nonexpansiveNoFixedPtMap`, `unrepaired_lemma47_counterexample_fin2`.
* `linftyOpNorm_colGradient_lt_criticalLambdaC`, `not_isMinOn_colObjective_zero_at_alg1_line1`,
  `alg1_line1_bisection_failure_fin2`.
* `l1OpNorm_rowGradient_lt_criticalLambdaR`, `not_isMinOn_rowObjective_zero_at_alg1_line15`,
  `alg1_line15_bisection_failure_fin2`.
* `literalAlg1BisectionStep`, `literalAlg1BisectionStep_def`,
  `alg1_inverted_bisection_too_many_col_fin2`,
  `alg1_inverted_bisection_too_few_col_fin2`, `alg1_inverted_bisection_too_many_row_fin2`,
  `alg1_inverted_bisection_too_few_row_fin2`.
* `rowReshaped_true_index_le`, `rowReshaped_literal_index_ne`,
  `rowReshaped_literal_index_out_of_bounds`, `rowReshaped_index_mismatch_concrete`.
* `literal_lemma31_empty_false`, `literal_isMinOn_colObjective_zero_iff_empty_false`,
  `literal_isMinOn_rowObjective_zero_iff_empty_false`,
  `colObjective_zero_nonunique_at_criticalLambdaC`,
  `rowObjective_zero_nonunique_at_criticalLambdaR`.
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Counterexample to Unrepaired Lemma 4.7 -/

section UnrepairedLemma47

private noncomputable def shiftHalfSqrt (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 + 1)) / 2

private theorem abs_sub_sqrt_sq_add_one_le (x y : ℝ) :
    |Real.sqrt (x ^ 2 + 1) - Real.sqrt (y ^ 2 + 1)| ≤ |x - y| := by
  let sx : ℝ := Real.sqrt (x ^ 2 + 1)
  let sy : ℝ := Real.sqrt (y ^ 2 + 1)
  have hsum_pos : 0 < sx + sy := add_pos
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hx_le : |x| ≤ sx := Real.sqrt_sq_eq_abs x ▸ Real.sqrt_le_sqrt (by linarith)
  have hy_le : |y| ≤ sy := Real.sqrt_sq_eq_abs y ▸ Real.sqrt_le_sqrt (by linarith)
  have hdiff : (sx - sy) * (sx + sy) = (x - y) * (x + y) := by
    have hsx_sq : sx ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsy_sq : sy ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
    linarith [show (sx - sy) * (sx + sy) = sx ^ 2 - sy ^ 2 by ring,
      show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
  have habs_le : |sx - sy| * (sx + sy) ≤ |x - y| * (sx + sy) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, abs_mul, abs_of_pos hsum_pos]
    exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (add_le_add hx_le hy_le))
      (abs_nonneg _)
  exact le_of_mul_le_mul_right habs_le hsum_pos

private theorem abs_shiftHalfSqrt_sub_le (x y : ℝ) :
    |shiftHalfSqrt x - shiftHalfSqrt y| ≤ |x - y| := by
  have hsub :
      shiftHalfSqrt x - shiftHalfSqrt y =
        ((x - y) + (Real.sqrt (x ^ 2 + 1) - Real.sqrt (y ^ 2 + 1))) / 2 := by
    dsimp only [shiftHalfSqrt]; ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(abs_add_le (x - y) (Real.sqrt (x ^ 2 + 1) - Real.sqrt (y ^ 2 + 1))).trans
    (add_le_add_right (abs_sub_sqrt_sq_add_one_le x y) |x - y|)]

private theorem continuous_shiftHalfSqrt : Continuous shiftHalfSqrt := by
  unfold shiftHalfSqrt; fun_prop

private theorem sqrt_sq_add_one_add_pos (x : ℝ) : 0 < Real.sqrt (x ^ 2 + 1) + x := by
  have hlt : |x| < Real.sqrt (x ^ 2 + 1) :=
    Real.sqrt_sq_eq_abs x ▸ Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  linarith [neg_le_abs x]

private theorem shiftHalfSqrt_sub_self (x : ℝ) :
    shiftHalfSqrt x - x = (2 * (Real.sqrt (x ^ 2 + 1) + x))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hsq : (Real.sqrt (x ^ 2 + 1)) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  dsimp only [shiftHalfSqrt]
  linarith [show ((x + Real.sqrt (x ^ 2 + 1)) / 2 - x) * (2 * (Real.sqrt (x ^ 2 + 1) + x)) =
    (Real.sqrt (x ^ 2 + 1)) ^ 2 - x ^ 2 by ring]

private theorem lt_shiftHalfSqrt (x : ℝ) : x < shiftHalfSqrt x := by
  have hpos : 0 < shiftHalfSqrt x - x :=
    shiftHalfSqrt_sub_self x ▸ inv_pos.mpr (mul_pos zero_lt_two (sqrt_sq_add_one_add_pos x))
  linarith

private theorem tendsto_iterate_shiftHalfSqrt_atTop (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ shiftHalfSqrt^[k] x) Filter.atTop Filter.atTop := by
  let a : ℕ → ℝ := fun k ↦ shiftHalfSqrt^[k] x
  have hmono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [a]; rw [Function.iterate_succ_apply']; exact (lt_shiftHalfSqrt _).le
  have hnot_bdd : ¬ BddAbove (Set.range a) := by
    intro hbdd
    let L : ℝ := ⨆ k : ℕ, a k
    have hlim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
    have hcont : Filter.Tendsto (fun k : ℕ ↦ a (k + 1)) Filter.atTop (nhds (shiftHalfSqrt L)) :=
      ((continuous_shiftHalfSqrt.tendsto L).comp hlim).congr fun k ↦ by
        dsimp only [Function.comp_def, a]; rw [Function.iterate_succ_apply']
    exact (lt_shiftHalfSqrt L).ne'
      (tendsto_nhds_unique hcont (hlim.comp (Filter.tendsto_add_atTop_nat 1)))
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨y, ⟨K, rfl⟩, hy⟩ := not_bddAbove_iff.mp hnot_bdd M
  exact ⟨K, fun k hk ↦ hy.le.trans (hmono hk)⟩

private theorem tendsto_iterate_shiftHalfSqrt_diff_zero (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ shiftHalfSqrt^[k + 1] x - shiftHalfSqrt^[k] x)
      Filter.atTop (nhds 0) := by
  have hatTop : Filter.Tendsto
      (fun k : ℕ ↦ 2 * (Real.sqrt ((shiftHalfSqrt^[k] x) ^ 2 + 1) + shiftHalfSqrt^[k] x))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two
      (Filter.tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _))
        (tendsto_iterate_shiftHalfSqrt_atTop x))
  refine (tendsto_inv_atTop_zero.comp hatTop).congr fun k ↦ ?_
  dsimp only [Function.comp_def]; rw [Function.iterate_succ_apply', shiftHalfSqrt_sub_self]

/-- Counterexample matrix self-map `W ↦ Matrix.of fun i j ↦ (W i j + √((W i j)^2 + 1)) / 2`,
which is globally Frobenius-nonexpansive and asymptotically regular yet fixed-point free whenever
the matrix index types are nonempty. -/
@[nolint defsWithUnderscore]
noncomputable def nonexpansiveNoFixedPtMap {n m : Type*} (W : Matrix n m ℝ) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ (W i j + Real.sqrt ((W i j) ^ 2 + 1)) / 2

/-- Definitional equality for `nonexpansiveNoFixedPtMap`. -/
theorem nonexpansiveNoFixedPtMap_def {n m : Type*} :
    (nonexpansiveNoFixedPtMap : Matrix n m ℝ → Matrix n m ℝ) =
      fun W ↦ Matrix.of fun i j ↦ (W i j + Real.sqrt ((W i j) ^ 2 + 1)) / 2 := by
  rfl

/-- Entrywise evaluation lemma for `nonexpansiveNoFixedPtMap`. -/
@[simp]
theorem nonexpansiveNoFixedPtMap_apply {n m : Type*} (W : Matrix n m ℝ) (i : n) (j : m) :
    nonexpansiveNoFixedPtMap W i j = (W i j + Real.sqrt ((W i j) ^ 2 + 1)) / 2 := by
  rfl

private theorem iterate_nonexpansiveNoFixedPtMap_apply {n m : Type*} (W : Matrix n m ℝ)
    (k : ℕ) (i : n) (j : m) :
    (nonexpansiveNoFixedPtMap^[k] W) i j = shiftHalfSqrt^[k] (W i j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nonexpansiveNoFixedPtMap_apply,
      ih]
    rfl

/-- `nonexpansiveNoFixedPtMap` is globally Frobenius-nonexpansive (`IsNonexpansiveOn Set.univ`). -/
theorem isNonexpansiveOn_nonexpansiveNoFixedPtMap {n m : Type*} [Fintype n] [Fintype m] :
    IsNonexpansiveOn Set.univ (nonexpansiveNoFixedPtMap (n := n) (m := m)) := by
  intro W _ Z _
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  change (shiftHalfSqrt (W i j) - shiftHalfSqrt (Z i j)) ^ 2 ≤ (W i j - Z i j) ^ 2
  rw [← sq_abs (shiftHalfSqrt (W i j) - shiftHalfSqrt (Z i j)), ← sq_abs (W i j - Z i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_shiftHalfSqrt_sub_le (W i j) (Z i j)) 2

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `nonexpansiveNoFixedPtMap` is globally asymptotically regular
(`IsAsymptoticallyRegularOn Set.univ`). -/
theorem isAsymptoticallyRegularOn_nonexpansiveNoFixedPtMap {n m : Type*}
    [Fintype n] [Fintype m] :
    IsAsymptoticallyRegularOn Set.univ (nonexpansiveNoFixedPtMap (n := n) (m := m)) := by
  intro W _
  have hsum :
      (fun k : ℕ ↦ ‖nonexpansiveNoFixedPtMap^[k + 1] W - nonexpansiveNoFixedPtMap^[k] W‖ ^ 2) =
        fun k : ℕ ↦ ∑ i : n, ∑ j : m,
          (shiftHalfSqrt^[k + 1] (W i j) - shiftHalfSqrt^[k] (W i j)) ^ 2 := by
    ext k
    rw [frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, iterate_nonexpansiveNoFixedPtMap_apply,
      iterate_nonexpansiveNoFixedPtMap_apply]
  have hsq : Filter.Tendsto
      (fun k : ℕ ↦ ‖nonexpansiveNoFixedPtMap^[k + 1] W - nonexpansiveNoFixedPtMap^[k] W‖ ^ 2)
      Filter.atTop (nhds 0) := by
    rw [hsum]
    refine tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
      tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ ?_
    simpa using (tendsto_iterate_shiftHalfSqrt_diff_zero (W i j)).pow 2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- On any nonempty matrix space `Matrix n m ℝ`, `nonexpansiveNoFixedPtMap` has no fixed points. -/
theorem fixedPoints_nonexpansiveNoFixedPtMap_eq_empty {n m : Type*} [Nonempty n] [Nonempty m] :
    Function.fixedPoints (nonexpansiveNoFixedPtMap (n := n) (m := m)) = ∅ := by
  ext W
  simp only [Function.mem_fixedPoints_iff, Set.mem_empty_iff_false, iff_false]
  intro hfix
  obtain ⟨i₀⟩ := ‹Nonempty n›; obtain ⟨j₀⟩ := ‹Nonempty m›
  exact (lt_shiftHalfSqrt (W i₀ j₀)).ne' (congrFun (congrFun hfix i₀) j₀)

/-- For any nonempty `n`, `m` and any `W₀ : Matrix n m ℝ`, no iterate sequence
`(nonexpansiveNoFixedPtMap)^[k] W₀` converges to a fixed point of `nonexpansiveNoFixedPtMap`. -/
theorem not_exists_tendsto_fixedPoints_nonexpansiveNoFixedPtMap {n m : Type*}
    [Nonempty n] [Nonempty m] (W₀ : Matrix n m ℝ) :
    ¬ ∃ W_star ∈ Function.fixedPoints (nonexpansiveNoFixedPtMap (n := n) (m := m)),
      Filter.Tendsto (fun k : ℕ ↦ (nonexpansiveNoFixedPtMap)^[k] W₀) Filter.atTop
        (nhds W_star) := by
  rintro ⟨W_star, hfix, -⟩
  rw [fixedPoints_nonexpansiveNoFixedPtMap_eq_empty] at hfix
  exact hfix

/-- Even without requiring the limit to be a fixed point, no iterate sequence of
`nonexpansiveNoFixedPtMap` converges in `Matrix n m ℝ` when `n` and `m` are nonempty. -/
theorem not_exists_tendsto_nonexpansiveNoFixedPtMap {n m : Type*} [Nonempty n] [Nonempty m]
    (W₀ : Matrix n m ℝ) :
    ¬ ∃ W_star : Matrix n m ℝ,
      Filter.Tendsto (fun k : ℕ ↦ (nonexpansiveNoFixedPtMap)^[k] W₀) Filter.atTop
        (nhds W_star) := by
  rintro ⟨W_star, hconv⟩
  obtain ⟨i₀⟩ := ‹Nonempty n›; obtain ⟨j₀⟩ := ‹Nonempty m›
  have hentry :
      Filter.Tendsto (fun k : ℕ ↦ shiftHalfSqrt^[k] (W₀ i₀ j₀)) Filter.atTop
        (nhds (W_star i₀ j₀)) :=
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv) i₀)) j₀).congr
      fun k ↦ iterate_nonexpansiveNoFixedPtMap_apply W₀ k i₀ j₀
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp
    (tendsto_iterate_shiftHalfSqrt_atTop (W₀ i₀ j₀))) (W_star i₀ j₀ + 1)
  linarith [ge_of_tendsto hentry (Filter.eventually_atTop.mpr ⟨K, hK⟩)]

/-- Concrete `2 × 2` counterexample showing that unrepaired Lemma 4.7 (`main.tex:487-490`) fails
without assuming `(Function.fixedPoints T).Nonempty` (or a bounded orbit). -/
theorem unrepaired_lemma47_counterexample_fin2 :
    IsNonexpansiveOn Set.univ (nonexpansiveNoFixedPtMap (n := Fin 2) (m := Fin 2)) ∧
      IsAsymptoticallyRegularOn Set.univ (nonexpansiveNoFixedPtMap (n := Fin 2) (m := Fin 2)) ∧
      Function.fixedPoints (nonexpansiveNoFixedPtMap (n := Fin 2) (m := Fin 2)) = ∅ ∧
      ¬ ∃ W_star ∈ Function.fixedPoints (nonexpansiveNoFixedPtMap (n := Fin 2) (m := Fin 2)),
        Filter.Tendsto
          (fun k : ℕ ↦ (nonexpansiveNoFixedPtMap (n := Fin 2) (m := Fin 2))^[k] 0)
          Filter.atTop (nhds W_star) :=
  ⟨isNonexpansiveOn_nonexpansiveNoFixedPtMap,
    isAsymptoticallyRegularOn_nonexpansiveNoFixedPtMap,
    fixedPoints_nonexpansiveNoFixedPtMap_eq_empty,
    not_exists_tendsto_fixedPoints_nonexpansiveNoFixedPtMap 0⟩

end UnrepairedLemma47

/-! ### Shared Exact Minimizer Analysis for `2 × 2` Positive Diagonal Matrices -/

section DiagonalFin2

private theorem diagonal_transpose (d : Fin 2 → ℝ) :
    (Matrix.diagonal d)ᵀ = Matrix.diagonal d := by
  ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

private theorem diagonal_cube_eq (d : Fin 2 → ℝ) :
    (Matrix.diagonal d)ᵀ * Matrix.diagonal d * (Matrix.diagonal d)ᵀ =
      Matrix.diagonal fun i ↦ d i ^ 3 := by
  rw [diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; ring

private theorem linftyOpNorm_diagonal_cube {d : Fin 2 → ℝ} (hd0 : 0 ≤ d 0) (hd1 : 0 ≤ d 1)
    (hd : d 1 ≤ d 0) :
    linftyOpNorm ((Matrix.diagonal d)ᵀ * Matrix.diagonal d * (Matrix.diagonal d)ᵀ) =
      d 0 ^ 3 := by
  rw [diagonal_cube_eq, linftyOpNorm_eq_sup'_row_l1]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |(Matrix.diagonal fun k ↦ d k ^ 3) i j| = d i ^ 3 :=
    fun i ↦ by
      have hdi : 0 ≤ d i := by fin_cases i <;> assumption
      have hterm : (fun j : Fin 2 ↦ |(Matrix.diagonal fun k ↦ d k ^ 3) i j|) =
          fun j : Fin 2 ↦ if i = j then d i ^ 3 else 0 := funext fun j ↦ by
        rw [Matrix.diagonal_apply]; split_ifs
        · simp [abs_of_nonneg (pow_nonneg hdi 3)]
        · simp
      rw [hterm, Finset.sum_ite_eq Finset.univ i]; simp
  simp only [hrow]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' (fun i : Fin 2 ↦ d i ^ 3) (Finset.mem_univ (0 : Fin 2)))
  fin_cases i
  · exact le_rfl
  · exact pow_le_pow_left₀ hd1 hd 3

private theorem criticalLambdaC_diagonal {d : Fin 2 → ℝ} (hd0 : 0 ≤ d 0) (hd1 : 0 ≤ d 1)
    (hd : d 1 ≤ d 0) :
    criticalLambdaC (Matrix.diagonal d) = 2 * d 0 ^ 3 := by
  rw [criticalLambdaC_def, colGradientMatrix_eq, linftyOpNorm_diagonal_cube hd0 hd1 hd]

private theorem l1OpNorm_diagonal_cube {d : Fin 2 → ℝ} (hd0 : 0 ≤ d 0) (hd1 : 0 ≤ d 1)
    (hd : d 1 ≤ d 0) :
    l1OpNorm ((Matrix.diagonal d)ᵀ * Matrix.diagonal d * (Matrix.diagonal d)ᵀ) = d 0 ^ 3 := by
  rw [l1OpNorm_def, diagonal_cube_eq, diagonal_transpose, ← diagonal_cube_eq]
  exact linftyOpNorm_diagonal_cube hd0 hd1 hd

private theorem criticalLambdaR_diagonal {d : Fin 2 → ℝ} (hd0 : 0 ≤ d 0) (hd1 : 0 ≤ d 1)
    (hd : d 1 ≤ d 0) :
    criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d) = 2 * d 0 ^ 3 := by
  rw [criticalLambdaR_def, rowGradientMatrix_eq, l1OpNorm_diagonal_cube hd0 hd1 hd]

private noncomputable def diagRowCost (d : Fin 2 → ℝ) (lamC : ℝ) (i : Fin 2)
    (v : Fin 2 → ℝ) : ℝ :=
  (∑ j : Fin 2, ((if i = j then d i else 0) - d i * v j * d j) ^ 2) + lamC * ‖v‖

private theorem colObjective_diagonal_eq_sum (d : Fin 2 → ℝ) (lamC : ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) :
    colObjective (Matrix.diagonal d) lamC W = ∑ i : Fin 2, diagRowCost d lamC i (W i) := by
  rw [colObjective_def, frobenius_norm_sq_eq_sum_sq, rowLinftyPenalty_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagRowCost, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]

private theorem norm_single_entry_fin2 {a : ℝ} (ha : 0 ≤ a) (i₀ : Fin 2) :
    ‖(fun j : Fin 2 ↦ if j = i₀ then a else 0)‖ = a := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun j ↦ by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, ha]) ?_
  have hle := norm_le_pi_norm (fun j : Fin 2 ↦ if j = i₀ then a else 0) i₀
  simpa [Real.norm_eq_abs, abs_of_nonneg ha] using hle

private noncomputable def optDiagRow (d : Fin 2 → ℝ) (lamC : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  fun j ↦ if j = i then
    (if lamC < 2 * d i ^ 3 then (2 * d i ^ 3 - lamC) / (2 * d i ^ 4) else 0)
  else 0

private noncomputable def optDiagMat (d : Fin 2 → ℝ) (lamC : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (optDiagRow d lamC)

private theorem optDiagRow_eq_zero_of_le {d : Fin 2 → ℝ} {lamC : ℝ} {i : Fin 2}
    (hle : 2 * d i ^ 3 ≤ lamC) : optDiagRow d lamC i = 0 := by
  ext j; simp [optDiagRow, not_lt.mpr hle]

private theorem diagRowCost_optDiagRow_eq_of_lt {d : Fin 2 → ℝ} {lamC : ℝ} {i : Fin 2}
    (hdi : 0 < d i) (hlt : lamC < 2 * d i ^ 3) :
    diagRowCost d lamC i (optDiagRow d lamC i) =
      (d i - d i ^ 2 * ((2 * d i ^ 3 - lamC) / (2 * d i ^ 4))) ^ 2 +
        lamC * ((2 * d i ^ 3 - lamC) / (2 * d i ^ 4)) := by
  let t : ℝ := (2 * d i ^ 3 - lamC) / (2 * d i ^ 4)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
  have hrow : optDiagRow d lamC i = fun j ↦ if j = i then t else 0 := by
    ext j; simp [optDiagRow, hlt, t]
  rw [diagRowCost, hrow, norm_single_entry_fin2 ht i]
  have hterm :
      (fun j : Fin 2 ↦
        ((if i = j then d i else 0) - d i * (if j = i then t else 0) * d j) ^ 2) =
        fun j : Fin 2 ↦ if j = i then (d i - d i ^ 2 * t) ^ 2 else 0 := by
    ext j; by_cases hij : j = i
    · subst hij; simp; ring
    · have hij' : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hij']
  rw [hterm, Finset.sum_ite_eq' Finset.univ i]
  simp [t]

private theorem diagRowCost_optDiagRow_lt_sq_of_lt {d : Fin 2 → ℝ} {lamC : ℝ} {i : Fin 2}
    (hdi : 0 < d i) (hlt : lamC < 2 * d i ^ 3) :
    diagRowCost d lamC i (optDiagRow d lamC i) < d i ^ 2 := by
  let t : ℝ := (2 * d i ^ 3 - lamC) / (2 * d i ^ 4)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
  have hden_ne : 2 * d i ^ 4 ≠ 0 := by positivity
  have ht_mul : 2 * d i ^ 4 * t = 2 * d i ^ 3 - lamC := mul_div_cancel₀ _ hden_ne
  rw [diagRowCost_optDiagRow_eq_of_lt hdi hlt]
  have hid : d i ^ 2 - ((d i - d i ^ 2 * t) ^ 2 + lamC * t) = d i ^ 4 * t ^ 2 := by
    linarith [show d i ^ 2 - ((d i - d i ^ 2 * t) ^ 2 + lamC * t) =
        t * (2 * d i ^ 3 - lamC) - d i ^ 4 * t ^ 2 by ring,
      show t * (2 * d i ^ 3 - lamC) = 2 * d i ^ 4 * t ^ 2 by rw [← ht_mul]; ring]
  have hgap : 0 < d i ^ 4 * t ^ 2 := by positivity
  linarith

private theorem diagRowCost_optDiagRow_le {d : Fin 2 → ℝ} {lamC : ℝ} (hlam : 0 ≤ lamC)
    {i : Fin 2} (hdi : 0 < d i) (v : Fin 2 → ℝ) :
    diagRowCost d lamC i (optDiagRow d lamC i) ≤ diagRowCost d lamC i v := by
  have hdiag : (d i - d i ^ 2 * |v i|) ^ 2 ≤
      ((if i = i then d i else 0) - d i * v i * d i) ^ 2 := by
    simp only [↓reduceIte]
    have h1 : 0 ≤ 2 * d i ^ 3 * (|v i| - v i) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self _))
    have h2 : d i ^ 4 * (v i ^ 2 - |v i| ^ 2) = 0 := by rw [sq_abs, sub_self, mul_zero]
    linarith [show (d i - d i * v i * d i) ^ 2 - (d i - d i ^ 2 * |v i|) ^ 2 =
      2 * d i ^ 3 * (|v i| - v i) + d i ^ 4 * (v i ^ 2 - |v i| ^ 2) by ring]
  have hsq : (d i - d i ^ 2 * |v i|) ^ 2 ≤
      ∑ j : Fin 2, ((if i = j then d i else 0) - d i * v j * d j) ^ 2 :=
    hdiag.trans (Finset.single_le_sum (f := fun j : Fin 2 ↦
      ((if i = j then d i else 0) - d i * v j * d j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  have hpen : lamC * |v i| ≤ lamC * ‖v‖ :=
    mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i) hlam
  by_cases hlt : lamC < 2 * d i ^ 3
  · rw [diagRowCost_optDiagRow_eq_of_lt hdi hlt, diagRowCost]
    let t : ℝ := (2 * d i ^ 3 - lamC) / (2 * d i ^ 4)
    have ht_mul : 2 * d i ^ 4 * t = 2 * d i ^ 3 - lamC := mul_div_cancel₀ _ (by positivity)
    have hdiff : ((d i - d i ^ 2 * |v i|) ^ 2 + lamC * |v i|) -
        ((d i - d i ^ 2 * t) ^ 2 + lamC * t) = d i ^ 4 * (|v i| - t) ^ 2 := by
      linarith [show ((d i - d i ^ 2 * |v i|) ^ 2 + lamC * |v i|) -
          ((d i - d i ^ 2 * t) ^ 2 + lamC * t) =
          d i ^ 4 * (|v i| ^ 2 - t ^ 2) - (2 * d i ^ 3 - lamC) * (|v i| - t) by ring,
        show (2 * d i ^ 3 - lamC) * (|v i| - t) = 2 * d i ^ 4 * t * (|v i| - t) by
          rw [← ht_mul]]
    have hsq_nonneg : 0 ≤ d i ^ 4 * (|v i| - t) ^ 2 := by positivity
    linarith
  · have hle : 2 * d i ^ 3 ≤ lamC := not_lt.mp hlt
    rw [optDiagRow_eq_zero_of_le hle, diagRowCost, diagRowCost]
    have h0 : (∑ j : Fin 2, ((if i = j then d i else 0) - d i * (0 : Fin 2 → ℝ) j * d j) ^ 2) +
        lamC * ‖(0 : Fin 2 → ℝ)‖ = d i ^ 2 := by
      simp
    rw [h0]
    have hdiff : (d i - d i ^ 2 * |v i|) ^ 2 + lamC * |v i| - d i ^ 2 =
        d i ^ 4 * |v i| ^ 2 + (lamC - 2 * d i ^ 3) * |v i| := by ring
    have hrem : 0 ≤ d i ^ 4 * |v i| ^ 2 + (lamC - 2 * d i ^ 3) * |v i| :=
      add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hle) (abs_nonneg _))
    linarith

private theorem diagRowCost_gt_sq_of_ne_zero_of_le {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) {lamC : ℝ} (hlam : 0 ≤ lamC) {i : Fin 2} (hle : 2 * d i ^ 3 ≤ lamC)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    d i ^ 2 < diagRowCost d lamC i v := by
  have hdi : 0 < d i := by fin_cases i <;> assumption
  by_cases hvi : v i = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hij : j ≠ i := fun h ↦ hj (h ▸ hvi)
    have hdj : 0 < d j := by fin_cases j <;> assumption
    let f : Fin 2 → ℝ := fun k ↦ ((if i = k then d i else 0) - d i * v k * d k) ^ 2
    have hsum : f i + f j ≤ ∑ k : Fin 2, f k := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
      exact add_le_add le_rfl (Finset.single_le_sum (f := f) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩))
    have hfi : f i = d i ^ 2 := by simp [f, hvi]
    have hfj : 0 < f j := by
      have hij' : i ≠ j := fun h ↦ hij h.symm
      simp only [f, hij', ↓reduceIte, zero_sub, neg_sq]
      exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hdi.ne' hj) hdj.ne')
    have hpen : 0 ≤ lamC * ‖v‖ := mul_nonneg hlam (norm_nonneg _)
    rw [diagRowCost]
    change (∑ k : Fin 2, f k) + lamC * ‖v‖ > d i ^ 2
    linarith
  · have hdiag : (d i - d i ^ 2 * v i) ^ 2 ≤
        ∑ j : Fin 2, ((if i = j then d i else 0) - d i * v j * d j) ^ 2 := by
      have hterm := Finset.single_le_sum (f := fun j : Fin 2 ↦
        ((if i = j then d i else 0) - d i * v j * d j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
      simp only [↓reduceIte] at hterm
      convert hterm using 1
      ring
    have hpen : lamC * |v i| ≤ lamC * ‖v‖ :=
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i) hlam
    have hcross : 2 * d i ^ 3 * v i ≤ 2 * d i ^ 3 * |v i| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hpos : 0 < d i ^ 4 * v i ^ 2 := mul_pos (pow_pos hdi 4) (sq_pos_of_ne_zero hvi)
    have hgap : 0 ≤ (lamC - 2 * d i ^ 3) * |v i| := mul_nonneg (sub_nonneg.mpr hle) (abs_nonneg _)
    rw [diagRowCost]
    linarith [show (d i - d i ^ 2 * v i) ^ 2 - d i ^ 2 =
        d i ^ 4 * v i ^ 2 - 2 * d i ^ 3 * v i by ring]

private theorem isMinOn_colObjective_diagonal_optDiagMat {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) {lamC : ℝ} (hlam : 0 ≤ lamC) :
    IsMinOn (colObjective (Matrix.diagonal d) lamC) Set.univ (optDiagMat d lamC) := by
  rw [isMinOn_iff]; intro W _
  rw [colObjective_diagonal_eq_sum, colObjective_diagonal_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdi : 0 < d i := by fin_cases i <;> assumption
  exact diagRowCost_optDiagRow_le hlam hdi (W i)

private theorem mem_nonzeroRowIndices_iff_of_isMinOn_diagonal {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) {lamC : ℝ} (hlam : 0 ≤ lamC) {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsMinOn (colObjective (Matrix.diagonal d) lamC) Set.univ W) (i₀ : Fin 2) :
    i₀ ∈ nonzeroRowIndices W ↔ lamC < 2 * d i₀ ^ 3 := by
  rw [mem_nonzeroRowIndices_iff]
  have hdi₀ : 0 < d i₀ := by fin_cases i₀ <;> assumption
  constructor
  · intro hne
    by_contra hnot
    have hle : 2 * d i₀ ^ 3 ≤ lamC := not_lt.mp hnot
    let W' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = i₀ then 0 else W i j
    have hlt : colObjective (Matrix.diagonal d) lamC W' <
        colObjective (Matrix.diagonal d) lamC W := by
      rw [colObjective_diagonal_eq_sum, colObjective_diagonal_eq_sum]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          have hW'i : W' i = 0 := by ext j; simp [W']
          rw [hW'i, show diagRowCost d lamC i 0 = d i ^ 2 by simp [diagRowCost]]
          exact (diagRowCost_gt_sq_of_ne_zero_of_le hd0 hd1 hlam hle hne).le
        · have hW'i : W' i = W i := by ext j; simp [W', hi]
          rw [hW'i]
      · have hW'i : W' i₀ = 0 := by ext j; simp [W']
        rw [hW'i, show diagRowCost d lamC i₀ 0 = d i₀ ^ 2 by simp [diagRowCost]]
        exact diagRowCost_gt_sq_of_ne_zero_of_le hd0 hd1 hlam hle hne
    have hmin := (isMinOn_iff.mp hW) W' (Set.mem_univ W')
    linarith
  · intro hlt hzero
    let W' : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = i₀ then optDiagRow d lamC i₀ j else W i j
    have hlt_obj : colObjective (Matrix.diagonal d) lamC W' <
        colObjective (Matrix.diagonal d) lamC W := by
      rw [colObjective_diagonal_eq_sum, colObjective_diagonal_eq_sum]
      have hdrop : diagRowCost d lamC i₀ (W' i₀) < diagRowCost d lamC i₀ (W i₀) := by
        have hW'i : W' i₀ = optDiagRow d lamC i₀ := by ext j; simp [W']
        rw [hW'i, hzero, show diagRowCost d lamC i₀ 0 = d i₀ ^ 2 by simp [diagRowCost]]
        exact diagRowCost_optDiagRow_lt_sq_of_lt hdi₀ hlt
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hdrop⟩
      by_cases hi : i = i₀
      · subst hi; exact hdrop.le
      · have hW'i : W' i = W i := by ext j; simp [W', hi]
        rw [hW'i]
    have hmin := (isMinOn_iff.mp hW) W' (Set.mem_univ W')
    linarith

private theorem nonzeroRowIndices_card_diagonal_eq_two {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) (hd : d 1 ≤ d 0) {lamC : ℝ} (hlam : 0 ≤ lamC) (hlt : lamC < 2 * d 1 ^ 3)
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsMinOn (colObjective (Matrix.diagonal d) lamC) Set.univ W) :
    (nonzeroRowIndices W).card = 2 := by
  have hlt0 : lamC < 2 * d 0 ^ 3 :=
    hlt.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd1.le hd 3) zero_le_two)
  have huniv : nonzeroRowIndices W = Finset.univ := by
    ext i
    rw [mem_nonzeroRowIndices_iff_of_isMinOn_diagonal hd0 hd1 hlam hW]
    fin_cases i <;> simp [hlt0, hlt]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

private theorem nonzeroRowIndices_card_diagonal_eq_one {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) {lamC : ℝ} (hlo : 2 * d 1 ^ 3 ≤ lamC) (hhi : lamC < 2 * d 0 ^ 3)
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsMinOn (colObjective (Matrix.diagonal d) lamC) Set.univ W) :
    (nonzeroRowIndices W).card = 1 := by
  have hlam : 0 ≤ lamC := (by positivity : (0 : ℝ) ≤ 2 * d 1 ^ 3).trans hlo
  have hset : nonzeroRowIndices W = {0} := by
    ext i
    rw [mem_nonzeroRowIndices_iff_of_isMinOn_diagonal hd0 hd1 hlam hW]
    fin_cases i <;> simp [hhi, not_lt.mpr hlo]
  rw [hset, Finset.card_singleton]

private theorem nonzeroRowIndices_card_diagonal_le_one {d : Fin 2 → ℝ} (hd0 : 0 < d 0)
    (hd1 : 0 < d 1) {lamC : ℝ} (hlo : 2 * d 1 ^ 3 ≤ lamC) {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsMinOn (colObjective (Matrix.diagonal d) lamC) Set.univ W) :
    (nonzeroRowIndices W).card ≤ 1 := by
  have hlam : 0 ≤ lamC := (by positivity : (0 : ℝ) ≤ 2 * d 1 ^ 3).trans hlo
  have hsub : nonzeroRowIndices W ⊆ {0} := by
    intro i hi
    rw [mem_nonzeroRowIndices_iff_of_isMinOn_diagonal hd0 hd1 hlam hW] at hi
    fin_cases i
    · simp
    · exact absurd hi (not_lt.mpr hlo)
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem isMinOn_rowObjective_diagonal_iff_transpose {d : Fin 2 → ℝ} (lamR : ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMinOn (rowObjective (Matrix.diagonal d) (Matrix.diagonal d) lamR) Set.univ W ↔
      IsMinOn (colObjective (Matrix.diagonal d) lamR) Set.univ Wᵀ := by
  have heq : ∀ V : Matrix (Fin 2) (Fin 2) ℝ,
      rowObjective (Matrix.diagonal d) (Matrix.diagonal d) lamR V =
        colObjective (Matrix.diagonal d) lamR Vᵀ := fun V ↦ by
    rw [rowObjective_eq_frobenius_transpose, diagonal_transpose, colObjective_def]
  constructor
  · intro h
    rw [isMinOn_iff] at h ⊢
    intro V _
    have hV := h Vᵀ (Set.mem_univ _)
    rwa [heq, heq, transpose_transpose] at hV
  · intro h
    rw [isMinOn_iff] at h ⊢
    intro V _
    have hV := h Vᵀ (Set.mem_univ _)
    rwa [heq, heq]

end DiagonalFin2

/-! ### 2. Algorithm 1 Line 1 (`main.tex:193`): Missing Factor of 2 -/

section Alg1Line1

/-- For any nonzero matrix `X`, the Algorithm 1 line 1 value `‖Xᵀ X Xᵀ‖_∞` is strictly smaller than
the true critical column threshold `criticalLambdaC X = 2 ‖Xᵀ X Xᵀ‖_∞`. -/
theorem linftyOpNorm_colGradient_lt_criticalLambdaC {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX : X ≠ 0) :
    linftyOpNorm (Xᵀ * X * Xᵀ) < criticalLambdaC X := by
  rw [← colGradientMatrix_eq, criticalLambdaC_def]
  have hpos : 0 < linftyOpNorm (colGradientMatrix X) := by
    rw [(linftyOpNorm_nonneg _).lt_iff_ne, ne_comm, ne_eq, linftyOpNorm_eq_zero_iff,
      colGradientMatrix_eq_zero_iff]
    exact hX
  linarith

/-- Whenever `m`, `n` are nonempty and `X ≠ 0`, `W = 0` is NOT a global minimizer of
`colObjective X (linftyOpNorm (Xᵀ * X * Xᵀ))`. -/
theorem not_isMinOn_colObjective_zero_at_alg1_line1 {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {X : Matrix m n ℝ} (hX : X ≠ 0) :
    ¬ IsMinOn (colObjective X (linftyOpNorm (Xᵀ * X * Xᵀ))) Set.univ 0 := by
  rw [isMinOn_colObjective_zero_iff]
  exact not_le.mpr (linftyOpNorm_colGradient_lt_criticalLambdaC hX)

/-- Concrete Algorithm 1 line 1 bisection failure for `X = Matrix.diagonal ![6 / 5, 1]` and target
`c = 1`: Algorithm 1 sets `λ_max = ‖Xᵀ X Xᵀ‖_∞ = 216 / 125 < 432 / 125 = criticalLambdaC X`,
forcing `(nonzeroRowIndices W).card = 2 ≠ 1` on all of `[0, 216 / 125]`, even though every
`λ_C ∈ [2, 432 / 125)` genuinely attains `(nonzeroRowIndices W).card = 1`. -/
theorem alg1_line1_bisection_failure_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6 / 5, 1]
    linftyOpNorm (Xᵀ * X * Xᵀ) = 216 / 125 ∧
      criticalLambdaC X = 432 / 125 ∧
      linftyOpNorm (Xᵀ * X * Xᵀ) < criticalLambdaC X ∧
      (∀ lamC ∈ Set.Icc (0 : ℝ) (linftyOpNorm (Xᵀ * X * Xᵀ)),
        ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W →
            (nonzeroRowIndices W).card = 2 ∧ (nonzeroRowIndices W).card ≠ 1) ∧
      ∃ lamC ∈ Set.Icc (0 : ℝ) (criticalLambdaC X),
        ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W ∧ (nonzeroRowIndices W).card = 1 := by
  let d : Fin 2 → ℝ := ![6 / 5, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hnorm : linftyOpNorm ((Matrix.diagonal d)ᵀ * Matrix.diagonal d * (Matrix.diagonal d)ᵀ) =
      216 / 125 := by
    rw [linftyOpNorm_diagonal_cube hd0.le hd1.le hd]; norm_num [d]
  have hcrit : criticalLambdaC (Matrix.diagonal d) = 432 / 125 := by
    rw [criticalLambdaC_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hXne : Matrix.diagonal d ≠ 0 := by
    intro h
    have h0 : (Matrix.diagonal d) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [d] at h0
  refine ⟨hnorm, hcrit, linftyOpNorm_colGradient_lt_criticalLambdaC hXne,
    fun lamC hlam W hW ↦ ?_, 2, ?_⟩
  · rw [hnorm, Set.mem_Icc] at hlam
    have hlt : lamC < 2 * d 1 ^ 3 := by norm_num [d]; linarith
    have hcard := nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd hlam.1 hlt hW
    exact ⟨hcard, by omega⟩
  · refine ⟨⟨by norm_num, by rw [hcrit]; norm_num⟩, optDiagMat d 2,
      isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 zero_le_two, ?_⟩
    exact nonzeroRowIndices_card_diagonal_eq_one hd0 hd1 (by norm_num [d]) (by norm_num [d])
      (isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 zero_le_two)

end Alg1Line1

/-! ### 3. Algorithm 1 Line 15 (`main.tex:207`): Missing Factor of 2 -/

section Alg1Line15

/-- Whenever `Cᵀ * X ≠ 0`, the Algorithm 1 line 15 value `‖Cᵀ X Xᵀ‖_1` is strictly smaller than
the true critical row threshold `criticalLambdaR X C = 2 ‖Cᵀ X Xᵀ‖_1`. -/
theorem l1OpNorm_rowGradient_lt_criticalLambdaR {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] {X : Matrix m n ℝ} {C : Matrix m c ℝ} (hCX : Cᵀ * X ≠ 0) :
    l1OpNorm (Cᵀ * X * Xᵀ) < criticalLambdaR X C := by
  rw [← rowGradientMatrix_eq, criticalLambdaR_def]
  have hpos : 0 < l1OpNorm (rowGradientMatrix X C) := by
    rw [(l1OpNorm_nonneg _).lt_iff_ne, ne_comm, ne_eq, l1OpNorm_eq_zero_iff,
      rowGradientMatrix_eq_zero_iff]
    exact hCX
  linarith

/-- Whenever `m`, `c` are nonempty and `Cᵀ * X ≠ 0`, `W = 0` is NOT a global minimizer of
`rowObjective X C (l1OpNorm (Cᵀ * X * Xᵀ))`. -/
theorem not_isMinOn_rowObjective_zero_at_alg1_line15 {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] [Nonempty m] [Nonempty c] {X : Matrix m n ℝ} {C : Matrix m c ℝ}
    (hCX : Cᵀ * X ≠ 0) :
    ¬ IsMinOn (rowObjective X C (l1OpNorm (Cᵀ * X * Xᵀ))) Set.univ 0 := by
  rw [isMinOn_rowObjective_zero_iff]
  exact not_le.mpr (l1OpNorm_rowGradient_lt_criticalLambdaR hCX)

/-- Concrete Algorithm 1 line 15 bisection failure for `X = C = Matrix.diagonal ![6 / 5, 1]` and
target `r = 1`: Algorithm 1 sets
`λ_max = ‖Cᵀ X Xᵀ‖_1 = 216 / 125 < 432 / 125 = criticalLambdaR X C`, forcing
`(nonzeroColIndices W).card = 2 ≠ 1` on all of `[0, 216 / 125]`, even though every
`λ_R ∈ [2, 432 / 125)` genuinely attains `(nonzeroColIndices W).card = 1`. -/
theorem alg1_line15_bisection_failure_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6 / 5, 1]
    l1OpNorm (Xᵀ * X * Xᵀ) = 216 / 125 ∧
      criticalLambdaR X X = 432 / 125 ∧
      l1OpNorm (Xᵀ * X * Xᵀ) < criticalLambdaR X X ∧
      (∀ lamR ∈ Set.Icc (0 : ℝ) (l1OpNorm (Xᵀ * X * Xᵀ)),
        ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (rowObjective X X lamR) Set.univ W →
            (nonzeroColIndices W).card = 2 ∧ (nonzeroColIndices W).card ≠ 1) ∧
      ∃ lamR ∈ Set.Icc (0 : ℝ) (criticalLambdaR X X),
        ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (rowObjective X X lamR) Set.univ W ∧ (nonzeroColIndices W).card = 1 := by
  let d : Fin 2 → ℝ := ![6 / 5, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hnorm : l1OpNorm ((Matrix.diagonal d)ᵀ * Matrix.diagonal d * (Matrix.diagonal d)ᵀ) =
      216 / 125 := by
    rw [l1OpNorm_diagonal_cube hd0.le hd1.le hd]; norm_num [d]
  have hcrit : criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d) = 432 / 125 := by
    rw [criticalLambdaR_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hCXne : (Matrix.diagonal d)ᵀ * Matrix.diagonal d ≠ 0 := by
    intro h
    have h0 : ((Matrix.diagonal d)ᵀ * Matrix.diagonal d) 0 0 = 0 := congrFun (congrFun h 0) 0
    rw [diagonal_transpose, Matrix.diagonal_mul_diagonal] at h0
    simp [d] at h0
  refine ⟨hnorm, hcrit, l1OpNorm_rowGradient_lt_criticalLambdaR hCXne,
    fun lamR hlam W hW ↦ ?_, 2, ?_⟩
  · rw [hnorm, Set.mem_Icc] at hlam
    have hWt := (isMinOn_rowObjective_diagonal_iff_transpose lamR W).mp hW
    have hlt : lamR < 2 * d 1 ^ 3 := by norm_num [d]; linarith
    have hcard := nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd hlam.1 hlt hWt
    rw [← nonzeroColIndices_eq_nonzeroRowIndices_transpose] at hcard
    exact ⟨hcard, by omega⟩
  · refine ⟨⟨by norm_num, by rw [hcrit]; norm_num⟩, (optDiagMat d 2)ᵀ,
      (isMinOn_rowObjective_diagonal_iff_transpose 2 (optDiagMat d 2)ᵀ).mpr ?_, ?_⟩
    · simpa using isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 zero_le_two
    · rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose, transpose_transpose]
      exact nonzeroRowIndices_card_diagonal_eq_one hd0 hd1 (by norm_num [d]) (by norm_num [d])
        (isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 zero_le_two)

end Alg1Line15

/-! ### 4. Algorithm 1 Lines 8–12 & 22–26: Inverted Bisection Branches -/

section Alg1InvertedBisection

/-- Literal bisection bracket update from Algorithm 1 lines 8–12 and 22–26 (`main.tex:200-204`,
`214-218`): `if target > count then lamMin := mid else if target < count then lamMax := mid`. -/
@[nolint defsWithUnderscore]
noncomputable def literalAlg1BisectionStep (target count : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2
  if count < target then (mid, p.2)
  else if target < count then (p.1, mid)
  else p

/-- Definitional unfolding of `literalAlg1BisectionStep`. -/
theorem literalAlg1BisectionStep_def (target count : ℕ) (p : ℝ × ℝ) :
    literalAlg1BisectionStep target count p =
      if count < target then ((p.1 + p.2) / 2, p.2)
      else if target < count then (p.1, (p.1 + p.2) / 2)
      else p := by rfl

/-- Counterexample to Algorithm 1 lines 10–11 (`c < n_c ↦ λ_max = λ_C`, `main.tex:202-204`): on
`X = Matrix.diagonal ![5 / 4, 1]` with `c = 1`, step 1 tests `λ_mid = 125 / 64 < 2` (`n_c = 2 > 1`),
`literalAlg1BisectionStep` updates to `(0, 125 / 64)` where `n_c = 2 ≠ 1` everywhere, discarding
the true `n_c = 1` interval `[2, 125 / 32)` retained by repaired `curBisectionStep`. -/
theorem alg1_inverted_bisection_too_many_col_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 4, 1]
    let mid : ℝ := (0 + criticalLambdaC X) / 2
    let pLit : ℝ × ℝ := literalAlg1BisectionStep 1 2 (0, criticalLambdaC X)
    let pRep : ℝ × ℝ := curBisectionStep 1 2 (0, criticalLambdaC X)
    criticalLambdaC X = 125 / 32 ∧
      mid = 125 / 64 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (colObjective X mid) Set.univ W → (nonzeroRowIndices W).card = 2) ∧
      pLit = (0, 125 / 64) ∧
      (∀ lamC ∈ Set.Icc pLit.1 pLit.2, ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (colObjective X lamC) Set.univ W →
          (nonzeroRowIndices W).card = 2 ∧ (nonzeroRowIndices W).card ≠ 1) ∧
      (Set.Ico (2 : ℝ) (125 / 32)).Nonempty ∧
      (∀ lamC ∈ Set.Ico (2 : ℝ) (125 / 32),
        (∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W ∧ (nonzeroRowIndices W).card = 1) ∧
        (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W → (nonzeroRowIndices W).card = 1)) ∧
      pRep = (125 / 64, 125 / 32) ∧
      Set.Ico (2 : ℝ) (125 / 32) ⊆ Set.Icc pRep.1 pRep.2 := by
  let d : Fin 2 → ℝ := ![5 / 4, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hcrit : criticalLambdaC (Matrix.diagonal d) = 125 / 32 := by
    rw [criticalLambdaC_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hmid : (0 + criticalLambdaC (Matrix.diagonal d)) / 2 = 125 / 64 := by
    rw [hcrit]; norm_num
  have hpLit : literalAlg1BisectionStep 1 2 (0, criticalLambdaC (Matrix.diagonal d)) =
      (0, 125 / 64) := by
    simp [literalAlg1BisectionStep, hcrit]; norm_num
  have hpRep : curBisectionStep 1 2 (0, criticalLambdaC (Matrix.diagonal d)) =
      (125 / 64, 125 / 32) := by
    simp [curBisectionStep_def, hcrit]; norm_num
  refine ⟨hcrit, hmid, fun W hW ↦ ?_, hpLit, fun lamC hlam W hW ↦ ?_, ⟨2, by norm_num⟩,
    fun lamC hlam ↦ ?_, hpRep, ?_⟩
  · exact nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd (by rw [hmid]; norm_num)
      (by rw [hmid]; norm_num [d]) hW
  · rw [hpLit, Set.mem_Icc] at hlam
    have hcard := nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd hlam.1
      (by norm_num [d]; linarith) hW
    exact ⟨hcard, by omega⟩
  · rw [Set.mem_Ico] at hlam
    have hlam0 : 0 ≤ lamC := by linarith
    have hlo : 2 * d 1 ^ 3 ≤ lamC := by norm_num [d]; linarith
    have hhi : lamC < 2 * d 0 ^ 3 := by norm_num [d]; linarith
    exact ⟨⟨optDiagMat d lamC, isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 hlam0,
      nonzeroRowIndices_card_diagonal_eq_one hd0 hd1 hlo hhi
        (isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 hlam0)⟩,
      fun W hW ↦ nonzeroRowIndices_card_diagonal_eq_one hd0 hd1 hlo hhi hW⟩
  · intro lamC hlam
    rw [Set.mem_Ico] at hlam
    rw [hpRep, Set.mem_Icc]
    exact ⟨by linarith, hlam.2.le⟩

/-- Counterexample to Algorithm 1 lines 8–9 (`c > n_c ↦ λ_min = λ_C`, `main.tex:200-202`): on
`X = Matrix.diagonal ![2, 1]` with `c = 2`, step 1 tests `λ_mid = 8 ∈ [2, 16)` (`n_c = 1 < 2`),
`literalAlg1BisectionStep` updates to `(8, 16)` where `n_c ≤ 1 ≠ 2` everywhere, discarding the
true `n_c = 2` interval `[0, 2)` retained by repaired `curBisectionStep`. -/
theorem alg1_inverted_bisection_too_few_col_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let mid : ℝ := (0 + criticalLambdaC X) / 2
    let pLit : ℝ × ℝ := literalAlg1BisectionStep 2 1 (0, criticalLambdaC X)
    let pRep : ℝ × ℝ := curBisectionStep 2 1 (0, criticalLambdaC X)
    criticalLambdaC X = 16 ∧
      mid = 8 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (colObjective X mid) Set.univ W → (nonzeroRowIndices W).card = 1) ∧
      pLit = (8, 16) ∧
      (∀ lamC ∈ Set.Icc pLit.1 pLit.2, ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (colObjective X lamC) Set.univ W →
          (nonzeroRowIndices W).card ≤ 1 ∧ (nonzeroRowIndices W).card ≠ 2) ∧
      (Set.Ico (0 : ℝ) 2).Nonempty ∧
      (∀ lamC ∈ Set.Ico (0 : ℝ) 2,
        (∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W ∧ (nonzeroRowIndices W).card = 2) ∧
        (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (colObjective X lamC) Set.univ W → (nonzeroRowIndices W).card = 2)) ∧
      pRep = (0, 8) ∧
      Set.Ico (0 : ℝ) 2 ⊆ Set.Icc pRep.1 pRep.2 := by
  let d : Fin 2 → ℝ := ![2, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hcrit : criticalLambdaC (Matrix.diagonal d) = 16 := by
    rw [criticalLambdaC_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hmid : (0 + criticalLambdaC (Matrix.diagonal d)) / 2 = 8 := by rw [hcrit]; norm_num
  have hpLit : literalAlg1BisectionStep 2 1 (0, criticalLambdaC (Matrix.diagonal d)) = (8, 16) := by
    simp [literalAlg1BisectionStep, hcrit]; norm_num
  have hpRep : curBisectionStep 2 1 (0, criticalLambdaC (Matrix.diagonal d)) = (0, 8) := by
    simp [curBisectionStep_def, hcrit]; norm_num
  refine ⟨hcrit, hmid, fun W hW ↦ ?_, hpLit, fun lamC hlam W hW ↦ ?_, ⟨0, by norm_num⟩,
    fun lamC hlam ↦ ?_, hpRep, ?_⟩
  · exact nonzeroRowIndices_card_diagonal_eq_one hd0 hd1 (by rw [hmid]; norm_num [d])
      (by rw [hmid]; norm_num [d]) hW
  · rw [hpLit, Set.mem_Icc] at hlam
    have hcard := nonzeroRowIndices_card_diagonal_le_one hd0 hd1 (by norm_num [d]; linarith) hW
    exact ⟨hcard, by omega⟩
  · rw [Set.mem_Ico] at hlam
    have hlt : lamC < 2 * d 1 ^ 3 := by norm_num [d]; linarith
    exact ⟨⟨optDiagMat d lamC, isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 hlam.1,
      nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd hlam.1 hlt
        (isMinOn_colObjective_diagonal_optDiagMat hd0 hd1 hlam.1)⟩,
      fun W hW ↦ nonzeroRowIndices_card_diagonal_eq_two hd0 hd1 hd hlam.1 hlt hW⟩
  · intro lamC hlam
    rw [Set.mem_Ico] at hlam
    rw [hpRep, Set.mem_Icc]
    exact ⟨hlam.1, by linarith⟩

/-- Counterexample to Algorithm 1 lines 24–25 (`r < n_r ↦ λ_max = λ_R`, `main.tex:216-218`): on
`X = C = Matrix.diagonal ![5 / 4, 1]` with `r = 1`, `literalAlg1BisectionStep` updates `(0, 125/32)`
to `(0, 125 / 64)` where `n_r = 2 ≠ 1` everywhere, discarding `[2, 125 / 32)` retained by
`curBisectionStep`. -/
theorem alg1_inverted_bisection_too_many_row_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 4, 1]
    let mid : ℝ := (0 + criticalLambdaR X X) / 2
    let pLit : ℝ × ℝ := literalAlg1BisectionStep 1 2 (0, criticalLambdaR X X)
    let pRep : ℝ × ℝ := curBisectionStep 1 2 (0, criticalLambdaR X X)
    criticalLambdaR X X = 125 / 32 ∧
      mid = 125 / 64 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (rowObjective X X mid) Set.univ W → (nonzeroColIndices W).card = 2) ∧
      pLit = (0, 125 / 64) ∧
      (∀ lamR ∈ Set.Icc pLit.1 pLit.2, ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (rowObjective X X lamR) Set.univ W →
          (nonzeroColIndices W).card = 2 ∧ (nonzeroColIndices W).card ≠ 1) ∧
      (Set.Ico (2 : ℝ) (125 / 32)).Nonempty ∧
      (∀ lamR ∈ Set.Ico (2 : ℝ) (125 / 32),
        ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (rowObjective X X lamR) Set.univ W ∧ (nonzeroColIndices W).card = 1) ∧
      pRep = (125 / 64, 125 / 32) ∧
      Set.Ico (2 : ℝ) (125 / 32) ⊆ Set.Icc pRep.1 pRep.2 := by
  let d : Fin 2 → ℝ := ![5 / 4, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hcrit : criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d) = 125 / 32 := by
    rw [criticalLambdaR_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hmid : (0 + criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) / 2 = 125 / 64 := by
    rw [hcrit]; norm_num
  have hpLit : literalAlg1BisectionStep 1 2
      (0, criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) = (0, 125 / 64) := by
    simp [literalAlg1BisectionStep, hcrit]; norm_num
  have hpRep : curBisectionStep 1 2
      (0, criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) = (125 / 64, 125 / 32) := by
    simp [curBisectionStep_def, hcrit]; norm_num
  have hbase := alg1_inverted_bisection_too_many_col_fin2
  dsimp only at hbase
  refine ⟨hcrit, hmid, fun W hW ↦ ?_, hpLit, fun lamR hlam W hW ↦ ?_, ⟨2, by norm_num⟩,
    fun lamR hlam ↦ ?_, hpRep, ?_⟩
  · rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose]
    rw [hmid] at hW
    exact hbase.2.2.1 Wᵀ ((isMinOn_rowObjective_diagonal_iff_transpose _ W).mp
      (by rwa [hbase.2.1]))
  · rw [hpLit, Set.mem_Icc] at hlam
    rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose]
    refine hbase.2.2.2.2.1 lamR ?_ Wᵀ ((isMinOn_rowObjective_diagonal_iff_transpose lamR W).mp hW)
    rw [hbase.2.2.2.1, Set.mem_Icc]; exact hlam
  · obtain ⟨W, hW, hcard⟩ := (hbase.2.2.2.2.2.2.1 lamR hlam).1
    refine ⟨Wᵀ, (isMinOn_rowObjective_diagonal_iff_transpose lamR Wᵀ).mpr (by simpa), ?_⟩
    rwa [nonzeroColIndices_eq_nonzeroRowIndices_transpose, transpose_transpose]
  · intro lamR hlam
    rw [Set.mem_Ico] at hlam
    rw [hpRep, Set.mem_Icc]
    exact ⟨by linarith, hlam.2.le⟩

/-- Counterexample to Algorithm 1 lines 22–23 (`r > n_r ↦ λ_min = λ_R`, `main.tex:214-216`): on
`X = C = Matrix.diagonal ![2, 1]` with `r = 2`, `literalAlg1BisectionStep` updates `(0, 16)` to
`(8, 16)` where `n_r ≤ 1 ≠ 2` everywhere, discarding `[0, 2)` retained by `curBisectionStep`. -/
theorem alg1_inverted_bisection_too_few_row_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let mid : ℝ := (0 + criticalLambdaR X X) / 2
    let pLit : ℝ × ℝ := literalAlg1BisectionStep 2 1 (0, criticalLambdaR X X)
    let pRep : ℝ × ℝ := curBisectionStep 2 1 (0, criticalLambdaR X X)
    criticalLambdaR X X = 16 ∧
      mid = 8 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (rowObjective X X mid) Set.univ W → (nonzeroColIndices W).card = 1) ∧
      pLit = (8, 16) ∧
      (∀ lamR ∈ Set.Icc pLit.1 pLit.2, ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (rowObjective X X lamR) Set.univ W →
          (nonzeroColIndices W).card ≤ 1 ∧ (nonzeroColIndices W).card ≠ 2) ∧
      (Set.Ico (0 : ℝ) 2).Nonempty ∧
      (∀ lamR ∈ Set.Ico (0 : ℝ) 2,
        ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (rowObjective X X lamR) Set.univ W ∧ (nonzeroColIndices W).card = 2) ∧
      pRep = (0, 8) ∧
      Set.Ico (0 : ℝ) 2 ⊆ Set.Icc pRep.1 pRep.2 := by
  let d : Fin 2 → ℝ := ![2, 1]
  have hd0 : (0 : ℝ) < d 0 := by norm_num [d]
  have hd1 : (0 : ℝ) < d 1 := by norm_num [d]
  have hd : d 1 ≤ d 0 := by norm_num [d]
  have hcrit : criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d) = 16 := by
    rw [criticalLambdaR_diagonal hd0.le hd1.le hd]; norm_num [d]
  have hmid : (0 + criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) / 2 = 8 := by
    rw [hcrit]; norm_num
  have hpLit : literalAlg1BisectionStep 2 1
      (0, criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) = (8, 16) := by
    simp [literalAlg1BisectionStep, hcrit]; norm_num
  have hpRep : curBisectionStep 2 1
      (0, criticalLambdaR (Matrix.diagonal d) (Matrix.diagonal d)) = (0, 8) := by
    simp [curBisectionStep_def, hcrit]; norm_num
  have hbase := alg1_inverted_bisection_too_few_col_fin2
  dsimp only at hbase
  refine ⟨hcrit, hmid, fun W hW ↦ ?_, hpLit, fun lamR hlam W hW ↦ ?_, ⟨0, by norm_num⟩,
    fun lamR hlam ↦ ?_, hpRep, ?_⟩
  · rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose]
    rw [hmid] at hW
    exact hbase.2.2.1 Wᵀ ((isMinOn_rowObjective_diagonal_iff_transpose _ W).mp
      (by rwa [hbase.2.1]))
  · rw [hpLit, Set.mem_Icc] at hlam
    rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose]
    refine hbase.2.2.2.2.1 lamR ?_ Wᵀ ((isMinOn_rowObjective_diagonal_iff_transpose lamR W).mp hW)
    rw [hbase.2.2.2.1, Set.mem_Icc]; exact hlam
  · obtain ⟨W, hW, hcard⟩ := (hbase.2.2.2.2.2.2.1 lamR hlam).1
    refine ⟨Wᵀ, (isMinOn_rowObjective_diagonal_iff_transpose lamR Wᵀ).mpr (by simpa), ?_⟩
    rwa [nonzeroColIndices_eq_nonzeroRowIndices_transpose, transpose_transpose]
  · intro lamR hlam
    rw [Set.mem_Ico] at hlam
    rw [hpRep, Set.mem_Icc]
    exact ⟨hlam.1, by linarith⟩

end Alg1InvertedBisection

/-! ### 5. Eq. (6) (`main.tex:124-127, 184`): Stride `n` vs. `c` Index Mismatch -/

section RowReshapedSubscript

private lemma nat_add_sub_one_mul {m c : ℕ} (hm : 1 ≤ m) : c + (m - 1) * c = m * c := by
  calc
    c + (m - 1) * c = 1 * c + (m - 1) * c := by rw [one_mul]
    _ = (1 + (m - 1)) * c := (add_mul 1 (m - 1) c).symm
    _ = m * c := by rw [add_comm 1 (m - 1), Nat.sub_add_cancel hm]

/-- True 1-based column-major offset `i + (j - 1) * c` for `W ∈ ℝ^{c × m}` remains within
`1 .. m * c` for all `1 ≤ i ≤ c` and `1 ≤ j ≤ m`. -/
theorem rowReshaped_true_index_le {m c i j : ℕ} (hi1 : 1 ≤ i) (hic : i ≤ c)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    1 ≤ i + (j - 1) * c ∧ i + (j - 1) * c ≤ m * c := by
  refine ⟨by omega, ?_⟩
  have hmul : (j - 1) * c ≤ (m - 1) * c := Nat.mul_le_mul_right c (Nat.sub_le_sub_right hjm 1)
  have hmc := nat_add_sub_one_mul (c := c) (hj1.trans hjm)
  omega

/-- Whenever `c < n`, at `(i, j) = (1, 2)` the literal Eq. (6) subscript `i + (j - 1) * n`
disagrees with the true column-major offset `i + (j - 1) * c`. -/
theorem rowReshaped_literal_index_ne {c n : ℕ} (hcn : c < n) :
    1 + (2 - 1) * c < 1 + (2 - 1) * n ∧ 1 + (2 - 1) * n ≠ 1 + (2 - 1) * c := by
  omega

/-- Whenever `c < n` and `2 ≤ m`, the literal Eq. (6) subscript `i + (j - 1) * n`
evaluated at `(i, j) = (c, m)` strictly exceeds the flattened dimension `m * c`. -/
theorem rowReshaped_literal_index_out_of_bounds {m n c : ℕ} (hcn : c < n) (hm : 2 ≤ m) :
    m * c < c + (m - 1) * n := by
  have hlt : (m - 1) * c < (m - 1) * n := Nat.mul_lt_mul_of_pos_left hcn (by omega)
  have hmc := nat_add_sub_one_mul (c := c) (by omega : 1 ≤ m)
  omega

/-- Concrete Eq. (6) witness with `c = 1`, `m = 3`, `n = 2`: `vec(W)` has dimension
`Fintype.card (Fin 3 × Fin 1) = 3`, whereas `i + (j - 1) * n` mismatches at `(1, 2)` (`3 ≠ 2`)
and exceeds `3` at `(1, 3)` (`5 > 3`). -/
theorem rowReshaped_index_mismatch_concrete :
    Fintype.card (Fin 3 × Fin 1) = 3 ∧
      1 + (2 - 1) * 1 = 2 ∧
      1 + (2 - 1) * 2 = 3 ∧
      1 + (2 - 1) * 2 ≠ 1 + (2 - 1) * 1 ∧
      Fintype.card (Fin 3 × Fin 1) < 1 + (3 - 1) * 2 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact (rowReshaped_literal_index_ne (c := 1) (n := 2) (by decide)).2
  · simp [Fintype.card_prod]

end RowReshapedSubscript

/-! ### 6. Lemma 3.1 & Theorem 3.2 Boundary Guards: Empty Index Types and Zero Thresholds -/

section Lemma31AndTheorem32Boundary

open scoped InnerProductSpace

/-- Without `[Nonempty m]` (`Fin 0`), Lemma 3.1 (`main.tex:130-133`) fails for negative `lam`:
`∀ x : Fin 0 → ℝ, v ⬝ᵥ x ≤ (-1 / 2) * ‖x‖` holds vacuously while `2 * ∑ k, |v k| = 0 > -1`. -/
theorem literal_lemma31_empty_false (v : Fin 0 → ℝ) :
    (∀ x : Fin 0 → ℝ, v ⬝ᵥ x ≤ ((-1 : ℝ) / 2) * ‖x‖) ∧
      ¬ (2 * (∑ k : Fin 0, |v k|) ≤ (-1 : ℝ)) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hdot : v ⬝ᵥ x = 0 := by simp [dotProduct]
    have hnorm : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    rw [hdot, hnorm, mul_zero]
  · simp

/-- Without `[Nonempty n]` (or `[Nonempty m]`), `IsMinOn (colObjective X lamC) Set.univ 0` holds
for `lamC = -1 < 0 = criticalLambdaC X`. -/
theorem literal_isMinOn_colObjective_zero_iff_empty_false :
    let X : Matrix (Fin 2) (Fin 0) ℝ := 0
    IsMinOn (colObjective X (-1)) Set.univ 0 ∧ ¬ (criticalLambdaC X ≤ (-1 : ℝ)) := by
  refine ⟨fun W _ ↦ ?_, ?_⟩
  · have hW : W = 0 := Subsingleton.elim W 0
    subst hW; exact le_rfl
  · simp [criticalLambdaC_zero]

/-- Without `[Nonempty c]` (or `[Nonempty m]`), `IsMinOn (rowObjective X C lamR) Set.univ 0` holds
for `lamR = -1 < 0 = criticalLambdaR X C`. -/
theorem literal_isMinOn_rowObjective_zero_iff_empty_false :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C : Matrix (Fin 2) (Fin 0) ℝ := 0
    IsMinOn (rowObjective X C (-1)) Set.univ 0 ∧ ¬ (criticalLambdaR X C ≤ (-1 : ℝ)) := by
  refine ⟨fun W _ ↦ ?_, ?_⟩
  · have hW : W = 0 := Subsingleton.elim W 0
    subst hW; exact le_rfl
  · have hC :
        criticalLambdaR (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 0) ℝ) = 0 := by
      simp [criticalLambdaR_def]
    rw [hC]; norm_num

/-- When `X = 0`, `criticalLambdaC X = 0` (`main.tex:158` requires `λ_C^* > 0`), and at
`lamC = criticalLambdaC 0 = 0`, `W = 1 ≠ 0` is also a global minimizer of `colObjective`. -/
theorem colObjective_zero_nonunique_at_criticalLambdaC :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 0
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    criticalLambdaC X = 0 ∧
      IsMinOn (colObjective X (criticalLambdaC X)) Set.univ W ∧
      W ≠ 0 := by
  refine ⟨criticalLambdaC_zero, fun V _ ↦ ?_, one_ne_zero⟩
  simp [colObjective_def]

/-- Even with `X ≠ 0` and `C ≠ 0`, if `Cᵀ * X = 0` then `criticalLambdaR X C = 0`, and at
`lamR = criticalLambdaR X C = 0`, a nonzero `W` can globally minimize `rowObjective`. -/
theorem rowObjective_zero_nonunique_at_criticalLambdaR :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    X ≠ 0 ∧ C ≠ 0 ∧ Cᵀ * X = 0 ∧
      criticalLambdaR X C = 0 ∧
      IsMinOn (rowObjective X C (criticalLambdaR X C)) Set.univ W ∧
      W ≠ 0 := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hX : X ≠ 0 := by
    intro h
    have h1 : X 1 0 = 0 := congrFun (congrFun h 1) 0
    simp [X] at h1
  have hC : C ≠ 0 := by
    intro h
    have h0 : C 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [C] at h0
  have hCX : Cᵀ * X = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, C, Matrix.mul_apply]
  have hcrit : criticalLambdaR X C = 0 :=
    criticalLambdaR_eq_zero_iff.mpr (rowGradientMatrix_eq_zero_iff.mpr hCX)
  have hCWX : C * W * X = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, C, W, Matrix.mul_apply]
  have hW : W ≠ 0 := by
    intro h
    have h0 : W 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [W] at h0
  refine ⟨hX, hC, hCX, hcrit, fun V _ ↦ ?_, hW⟩
  change rowObjective X C (criticalLambdaR X C) W ≤ rowObjective X C (criticalLambdaR X C) V
  rw [hcrit, rowObjective_def, rowObjective_def, zero_mul, zero_mul, add_zero, add_zero, hCWX,
    sub_zero]
  have hinner : ⟪X, C * V * X⟫_ℝ = 0 := by
    rw [frobenius_inner_rowGradientMatrix_eq_sum_dotProduct,
      rowGradientMatrix_eq_zero_iff.mpr hCX]
    simp
  rw [norm_sub_sq_real, hinner]
  linarith [sq_nonneg ‖C * V * X‖]

end Lemma31AndTheorem32Boundary

end Papers.arxiv_2505_16032
