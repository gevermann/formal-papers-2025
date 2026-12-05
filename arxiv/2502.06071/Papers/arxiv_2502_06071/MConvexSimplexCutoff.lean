module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.MConvexUniform
public import PaperLib.Probability.MixingCutoff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic Mixing Bound and Absence of Cutoff on the Discrete Simplex

This module formalizes the second part of Appendix A of Ryokichi Tanaka's congestion-dynamics paper
under standard Lean axioms, building on `Papers.arxiv_2502_06071.MConvexUniform`:

1. **Four-case coupling and $O(n^2)$ mixing time on $B^{(Q)}(n)$**: explicit four-case
   Markovian coupling `lazySimplexCoupling`, marginal preservation, diagonal absorption,
   half-$\ell^1$ discrepancy `simplexDiscrepancy`, nonpositive drift
   (`lazySimplexCoupling_drift_nonpos`), conditional variance lower bound $1 / (4 Q^2)$
   (`lazySimplexCoupling_condVar_ge`), and $O_\varepsilon(n^2)$ mixing-time bound
   (`mixingTime_lazySimplexMatrix_le_sq`).
2. **Reflected path walk for $Q = 2$ and absence of cutoff**: `simplexFinTwoEquiv`,
   `reflectedPathMatrix`, `simplexMatrix_two_reindex_eq`, discrete cosine eigenfunction
   `reflectedPathEigenvec`, exponential total-variation lower bound
   (`maxTvDist_lazySimplexMatrix_two_ge`), and absence of cutoff
   (`not_exists_hasCutoff_lazySimplexMatrix_two`).
3. **Quadratic mixing-time lower bound for all $Q \ge 2$**: coordinate symmetry of the uniform
   distribution, one-step second-moment drift bound on a single coordinate, quantitative
   total-variation lower bound (`maxTvDist_lazySimplexMatrix_ge_of_le`), and matching
   $\Omega(n^2)$ mixing-time lower bound (`mixingTime_lazySimplexMatrix_ge_sq`).

## Main declarations

* `Papers.arxiv_2502_06071.lazySimplexCoupling`,
  `Papers.arxiv_2502_06071.lazySimplexCoupling_drift_nonpos`,
  `Papers.arxiv_2502_06071.lazySimplexCoupling_condVar_ge`
* `Papers.arxiv_2502_06071.maxTvDist_lazySimplexMatrix_le`,
  `Papers.arxiv_2502_06071.mixingTime_lazySimplexMatrix_le_sq`
* `Papers.arxiv_2502_06071.reflectedPathMatrix`,
  `Papers.arxiv_2502_06071.simplexMatrix_two_reindex_eq`,
  `Papers.arxiv_2502_06071.not_exists_hasCutoff_lazySimplexMatrix_two`
* `Papers.arxiv_2502_06071.maxTvDist_lazySimplexMatrix_ge_of_le`,
  `Papers.arxiv_2502_06071.mixingTime_lazySimplexMatrix_ge_sq`

## Source correspondence

`20250207congestion.tex` (`\label{Sec:appendix}`, lines 2110–2240):
* `\label{Prop:uniform}` (lines 2110–2230): `lazySimplexCoupling`,
  `lazySimplexCoupling_drift_nonpos`, `lazySimplexCoupling_condVar_ge`,
  `mixingTime_lazySimplexMatrix_le_sq`.
* `\label{Eq:nocutoff}` (lines 2232–2238): `maxTvDist_lazySimplexMatrix_ge_of_le`,
  `mixingTime_lazySimplexMatrix_ge_sq`, `simplexMatrix_two_reindex_eq`,
  `not_exists_hasCutoff_lazySimplexMatrix_two`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2502_06071

/-! ### 1. Four-Case Coupling on $B^{(Q)}(n)$ and $O(n^2)$ Mixing Time -/

/-- Boolean test for coordinates $k \in \{x > y > 0\} \sqcup \{y > x > 0\}$. -/
def isPosDiffCoord {Q n : ℕ} (x y : SimplexMConvexType Q n) (k : Fin Q) : Bool :=
  decide (0 < x.1 k ∧ 0 < y.1 k ∧ x.1 k ≠ y.1 k)

/-- Boolean test for asynchronous index pairs `(i, j)` corresponding to Cases `(1a)` and `(2)`. -/
def isAsyncPair {Q n : ℕ} (x y : SimplexMConvexType Q n) (i j : Fin Q) : Bool :=
  decide (x.1 i = 0 ∨ y.1 i = 0) || (isPosDiffCoord x y i && isPosDiffCoord x y j)

/-- Deterministic step map of the four-case Markovian coupling on `SimplexMConvexType Q n`. -/
def lazySimplexCouplingStep {Q n : ℕ} (x y : SimplexMConvexType Q n) (b : Bool) (i j : Fin Q) :
    SimplexMConvexType Q n × SimplexMConvexType Q n :=
  if x = y then if b then (simplexMove x i j, simplexMove y i j) else (x, y)
  else if isAsyncPair x y i j then if b then (simplexMove x i j, y) else (x, simplexMove y i j)
  else if b then (simplexMove x i j, simplexMove y i j) else (x, y)

/-- Transition matrix of the four-case Markovian coupling on `SimplexMConvexType Q n`. -/
noncomputable def lazySimplexCoupling (Q n : ℕ) :
    Matrix (SimplexMConvexType Q n × SimplexMConvexType Q n)
      (SimplexMConvexType Q n × SimplexMConvexType Q n) ℝ :=
  Matrix.of fun p q ↦ ∑ b : Bool, ∑ i : Fin Q, ∑ j : Fin Q,
    if lazySimplexCouplingStep p.1 p.2 b i j = q then 1 / (2 * (Q : ℝ) ^ 2) else 0

/-- Unfolding formula for `lazySimplexCoupling`. -/
@[simp, grind =]
theorem lazySimplexCoupling_apply (Q n : ℕ)
    (p q : SimplexMConvexType Q n × SimplexMConvexType Q n) :
    lazySimplexCoupling Q n p q = ∑ b : Bool, ∑ i : Fin Q, ∑ j : Fin Q,
      if lazySimplexCouplingStep p.1 p.2 b i j = q then 1 / (2 * (Q : ℝ) ^ 2) else 0 := rfl

private lemma lazySimplexCoupling_nonneg (Q n : ℕ)
    (p q : SimplexMConvexType Q n × SimplexMConvexType Q n) : 0 ≤ lazySimplexCoupling Q n p q := by
  rw [lazySimplexCoupling_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

private lemma sum_lazySimplexCoupling_mul {Q n : ℕ}
    (p : SimplexMConvexType Q n × SimplexMConvexType Q n)
    (f : SimplexMConvexType Q n × SimplexMConvexType Q n → ℝ) :
    ∑ q, lazySimplexCoupling Q n p q * f q = (1 / (2 * (Q : ℝ) ^ 2)) *
      ∑ b : Bool, ∑ i : Fin Q, ∑ j : Fin Q, f (lazySimplexCouplingStep p.1 p.2 b i j) := by
  simp only [lazySimplexCoupling_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ q,
      (if lazySimplexCouplingStep p.1 p.2 b i j = q then 1 / (2 * (Q : ℝ) ^ 2) else 0) * f q =
        if q = lazySimplexCouplingStep p.1 p.2 b i j then
          (1 / (2 * (Q : ℝ) ^ 2)) * f q else 0 := fun q ↦ by
    by_cases hq : lazySimplexCouplingStep p.1 p.2 b i j = q
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  simp_rw [hterm]; simp

/-- For $Q > 0$, `lazySimplexCoupling Q n` is row-stochastic. -/
theorem isStochasticMatrix_lazySimplexCoupling {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsStochasticMatrix (lazySimplexCoupling Q n) := by
  have hQ2_ne : (Q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hQ.ne')
  refine ⟨lazySimplexCoupling_nonneg Q n, fun p ↦ ?_⟩
  have h := sum_lazySimplexCoupling_mul p (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat] at h; rw [h]; field_simp [hQ2_ne]

/-- First-marginal identity for `lazySimplexCoupling Q n`. -/
theorem lazySimplexCoupling_fst_marginal {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (x y z : SimplexMConvexType Q n) :
    ∑ w : SimplexMConvexType Q n, lazySimplexCoupling Q n (x, y) (z, w) =
      lazySimplexMatrix Q n x z := by
  have h := sum_lazySimplexCoupling_mul (x, y) (fun q ↦ if q.1 = z then (1 : ℝ) else 0)
  have hsum_lhs : ∑ q, lazySimplexCoupling Q n (x, y) q * (if q.1 = z then (1 : ℝ) else 0) =
      ∑ w : SimplexMConvexType Q n, lazySimplexCoupling Q n (x, y) (z, w) := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_eq_single z (fun _ _ hz' ↦ by simp [hz'])
      (fun hz ↦ absurd (Finset.mem_univ z) hz)).trans (by simp)
  have hf : ∀ b : Bool, ∀ i j : Fin Q,
      (lazySimplexCouplingStep x y b i j).1 = if b then simplexMove x i j else x := by
    intro b i j; unfold lazySimplexCouplingStep
    by_cases hxy : x = y <;> by_cases ha : isAsyncPair x y i j = true <;> cases b <;> simp [hxy, ha]
  rw [← hsum_lhs, h, lazySimplexMatrix_apply_eq_sum hQ n x z, Fintype.sum_bool]
  simp only [hf, ↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]

/-- Second-marginal identity for `lazySimplexCoupling Q n`. -/
theorem lazySimplexCoupling_snd_marginal {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (x y w : SimplexMConvexType Q n) :
    ∑ z : SimplexMConvexType Q n, lazySimplexCoupling Q n (x, y) (z, w) =
      lazySimplexMatrix Q n y w := by
  have h := sum_lazySimplexCoupling_mul (x, y) (fun q ↦ if q.2 = w then (1 : ℝ) else 0)
  have hsum_lhs : ∑ q, lazySimplexCoupling Q n (x, y) q * (if q.2 = w then (1 : ℝ) else 0) =
      ∑ z : SimplexMConvexType Q n, lazySimplexCoupling Q n (x, y) (z, w) := by
    rw [Fintype.sum_prod_type_right]
    exact (Finset.sum_eq_single w (fun _ _ hw' ↦ by simp [hw'])
      (fun hw ↦ absurd (Finset.mem_univ w) hw)).trans (by simp)
  have hpair : ∀ i j : Fin Q,
      (if (lazySimplexCouplingStep x y true i j).2 = w then (1 : ℝ) else 0) +
      (if (lazySimplexCouplingStep x y false i j).2 = w then 1 else 0) =
      (if simplexMove y i j = w then 1 else 0) + (if y = w then 1 else 0) := by
    intro i j; unfold lazySimplexCouplingStep
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases ha : isAsyncPair x y i j = true
      · simp only [hxy, ↓reduceIte, ha, Bool.false_eq_true]; ring
      · simp [hxy, ha]
  rw [← hsum_lhs, h, lazySimplexMatrix_apply_eq_sum hQ n y w, Fintype.sum_bool]
  congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hpair i j

/-- Diagonal absorption: once $x = y$, `lazySimplexCoupling Q n` assigns zero mass to $z \ne w$. -/
theorem lazySimplexCoupling_diag_absorbing (Q n : ℕ) (x z w : SimplexMConvexType Q n)
    (hzw : z ≠ w) : lazySimplexCoupling Q n (x, x) (z, w) = 0 := by
  rw [lazySimplexCoupling_apply]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.mpr fun h ↦ ?_
  unfold lazySimplexCouplingStep at h
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at h <;>
    exact absurd (h.1.symm.trans h.2) hzw

/-- Half-$\ell^1$ discrepancy $D(x, y) = \frac{1}{2} \sum_{i=1}^Q |x_i - y_i|$. -/
noncomputable def simplexDiscrepancy {Q n : ℕ} (x y : SimplexMConvexType Q n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin Q, |(x.1 i : ℝ) - (y.1 i : ℝ)|

/-- Unfolding formula for `simplexDiscrepancy`. -/
@[simp, grind =]
theorem simplexDiscrepancy_apply {Q n : ℕ} (x y : SimplexMConvexType Q n) :
    simplexDiscrepancy x y = (1 / 2 : ℝ) * ∑ i : Fin Q, |(x.1 i : ℝ) - (y.1 i : ℝ)| := rfl

/-- Nonnegativity of `simplexDiscrepancy`. -/
theorem simplexDiscrepancy_nonneg {Q n : ℕ} (x y : SimplexMConvexType Q n) :
    0 ≤ simplexDiscrepancy x y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Symmetry of `simplexDiscrepancy`. -/
theorem simplexDiscrepancy_comm {Q n : ℕ} (x y : SimplexMConvexType Q n) :
    simplexDiscrepancy x y = simplexDiscrepancy y x :=
  congrArg _ (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)

/-- `simplexDiscrepancy x y = 0` iff `x = y`. -/
theorem simplexDiscrepancy_eq_zero_iff {Q n : ℕ} {x y : SimplexMConvexType Q n} :
    simplexDiscrepancy x y = 0 ↔ x = y := by
  rw [simplexDiscrepancy_apply, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ Subtype.ext (funext fun i ↦ ?_), fun h ↦ by subst h; simp⟩
  exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))

/-- Upper bound `simplexDiscrepancy x y ≤ n` on `SimplexMConvexType Q n`. -/
theorem simplexDiscrepancy_le {Q n : ℕ} (x y : SimplexMConvexType Q n) :
    simplexDiscrepancy x y ≤ (n : ℝ) := by
  have hsum : ∑ i : Fin Q, |(x.1 i : ℝ) - (y.1 i : ℝ)| ≤
      ∑ i : Fin Q, ((x.1 i : ℝ) + (y.1 i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans_eq (by simp)
  have hx : ∑ i : Fin Q, (x.1 i : ℝ) = (n : ℝ) := by exact_mod_cast x.2
  have hy : ∑ i : Fin Q, (y.1 i : ℝ) = (n : ℝ) := by exact_mod_cast y.2
  rw [Finset.sum_add_distrib, hx, hy] at hsum; rw [simplexDiscrepancy_apply]; linarith

private lemma simplexDiscrepancy_move_left {Q n : ℕ} (x y : SimplexMConvexType Q n) {i j : Fin Q}
    (hxi : 0 < x.1 i) (hij : i ≠ j) :
    simplexDiscrepancy (simplexMove x i j) y - simplexDiscrepancy x y =
      if y.1 i < x.1 i ∧ x.1 j < y.1 j then -1
      else if x.1 i ≤ y.1 i ∧ y.1 j ≤ x.1 j then 1 else 0 := by
  have hdiff : ∑ k : Fin Q,
      (|((simplexMove x i j).1 k : ℝ) - (y.1 k : ℝ)| - |(x.1 k : ℝ) - (y.1 k : ℝ)|) =
      (|((x.1 i : ℝ) - 1) - (y.1 i : ℝ)| - |(x.1 i : ℝ) - (y.1 i : ℝ)|) +
      (|((x.1 j : ℝ) + 1) - (y.1 j : ℝ)| - |(x.1 j : ℝ) - (y.1 j : ℝ)|) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (|((simplexMove x i j).1 k : ℝ) - (y.1 k : ℝ)| - |(x.1 k : ℝ) - (y.1 k : ℝ)|) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [simplexMove_val_of_pos x hxi j k]
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    rw [hrest, add_zero]; congr 1
    · have hval : ((simplexMove x i j).1 i : ℝ) = (x.1 i : ℝ) - 1 := by
        rw [simplexMove_val_of_pos x hxi j i]
        simp [hij, Nat.cast_sub hxi]
      rw [hval]
    · have hval : ((simplexMove x i j).1 j : ℝ) = (x.1 j : ℝ) + 1 := by
        rw [simplexMove_val_of_pos x hxi j j]
        simp [hij.symm]
      rw [hval]
  have hcalc : simplexDiscrepancy (simplexMove x i j) y - simplexDiscrepancy x y = (1 / 2 : ℝ) *
      ∑ k : Fin Q, (|((simplexMove x i j).1 k : ℝ) - (y.1 k : ℝ)| - |(x.1 k : ℝ) - (y.1 k : ℝ)|) :=
    by simp only [simplexDiscrepancy_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hcalc, hdiff]
  by_cases h1 : y.1 i < x.1 i <;> by_cases h2 : x.1 j < y.1 j
  · have h1r : (y.1 i : ℝ) + 1 ≤ (x.1 i : ℝ) := by exact_mod_cast h1
    have h2r : (x.1 j : ℝ) + 1 ≤ (y.1 j : ℝ) := by exact_mod_cast h2
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · push Not at h2
    have h1r : (y.1 i : ℝ) + 1 ≤ (x.1 i : ℝ) := by exact_mod_cast h1
    have h2r : (y.1 j : ℝ) ≤ (x.1 j : ℝ) := by exact_mod_cast h2
    simp only [h1, not_lt_of_ge h2, and_false, not_le_of_gt h1, false_and, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · push Not at h1
    have h1r : (x.1 i : ℝ) ≤ (y.1 i : ℝ) := by exact_mod_cast h1
    have h2r : (x.1 j : ℝ) + 1 ≤ (y.1 j : ℝ) := by exact_mod_cast h2
    simp only [not_lt_of_ge h1, false_and, h1, not_le_of_gt h2, and_false, ↓reduceIte]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · push Not at h1 h2
    have h1r : (x.1 i : ℝ) ≤ (y.1 i : ℝ) := by exact_mod_cast h1
    have h2r : (y.1 j : ℝ) ≤ (x.1 j : ℝ) := by exact_mod_cast h2
    simp only [not_lt_of_ge h1, false_and, h1, h2, and_self, ↓reduceIte]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma simplexDiscrepancy_sync {Q n : ℕ} (x y : SimplexMConvexType Q n) {i : Fin Q}
    (hxi : 0 < x.1 i) (hyi : 0 < y.1 i) (j : Fin Q) :
    simplexDiscrepancy (simplexMove x i j) (simplexMove y i j) = simplexDiscrepancy x y := by
  simp only [simplexDiscrepancy_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hxZ := congrFun (simplexMove_toZ_of_pos x hxi j) k
  have hyZ := congrFun (simplexMove_toZ_of_pos y hyi j) k
  simp only [simplexMConvexToZ_apply, Pi.add_apply, Pi.sub_apply] at hxZ hyZ
  have hsub : (((simplexMove x i j).1 k : ℤ) - ((simplexMove y i j).1 k : ℤ)) =
      ((x.1 k : ℤ) - (y.1 k : ℤ)) := by omega
  have hreal : ((simplexMove x i j).1 k : ℝ) - ((simplexMove y i j).1 k : ℝ) =
      (x.1 k : ℝ) - (y.1 k : ℝ) := by exact_mod_cast hsub
  rw [hreal]

private noncomputable def stepDelta {Q n : ℕ} (x y : SimplexMConvexType Q n) (b : Bool)
    (i j : Fin Q) : ℝ :=
  simplexDiscrepancy (lazySimplexCouplingStep x y b i j).1
    (lazySimplexCouplingStep x y b i j).2 - simplexDiscrepancy x y

private lemma stepDelta_async_true {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y)
    {i j : Fin Q} (ha : isAsyncPair x y i j = true) :
    stepDelta x y true i j = simplexDiscrepancy (simplexMove x i j) y - simplexDiscrepancy x y := by
  simp [stepDelta, lazySimplexCouplingStep, hxy, ha]

private lemma stepDelta_async_false {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y)
    {i j : Fin Q} (ha : isAsyncPair x y i j = true) :
    stepDelta x y false i j = simplexDiscrepancy (simplexMove y i j) x - simplexDiscrepancy y x :=
  by
  unfold stepDelta lazySimplexCouplingStep; simp only [hxy, ↓reduceIte, ha, Bool.false_eq_true]
  rw [simplexDiscrepancy_comm x (simplexMove y i j), simplexDiscrepancy_comm x y]

private lemma stepDelta_sync_zero {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y)
    (b : Bool) {i j : Fin Q} (ha : isAsyncPair x y i j = false) : stepDelta x y b i j = 0 := by
  unfold stepDelta lazySimplexCouplingStep; cases b
  · simp [hxy, ha]
  · simp only [hxy, ↓reduceIte, ha, Bool.false_eq_true]
    have hnot : ¬ (x.1 i = 0 ∨ y.1 i = 0) := fun h0 ↦
      Bool.false_ne_true (ha.symm.trans (by simp [isAsyncPair, h0]))
    push Not at hnot
    rw [simplexDiscrepancy_sync x y (Nat.pos_of_ne_zero hnot.1) (Nat.pos_of_ne_zero hnot.2) j,
      sub_self]

private lemma stepDelta_case1a {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y)
    {i j : Fin Q} (hi : isPosDiffCoord x y i = true) (hj : isPosDiffCoord x y j = true) :
    stepDelta x y true i j + stepDelta x y false i j = 0 ∧
      ((y.1 i < x.1 i ∧ x.1 j < y.1 j) ∨ (x.1 i < y.1 i ∧ y.1 j < x.1 j) →
        (stepDelta x y true i j) ^ 2 + (stepDelta x y false i j) ^ 2 = 2) := by
  have ha : isAsyncPair x y i j = true := by simp [isAsyncPair, hi, hj]
  obtain ⟨hxi, hyi, hne_i⟩ : 0 < x.1 i ∧ 0 < y.1 i ∧ x.1 i ≠ y.1 i := by
    simpa [isPosDiffCoord] using hi
  obtain ⟨hxj, hyj, hne_j⟩ : 0 < x.1 j ∧ 0 < y.1 j ∧ x.1 j ≠ y.1 j := by
    simpa [isPosDiffCoord] using hj
  rw [stepDelta_async_true hxy ha, stepDelta_async_false hxy ha]; refine ⟨?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rw [simplexDiscrepancy_move_left x y hxi hij, simplexDiscrepancy_move_left y x hyi hij]
      rcases lt_or_gt_of_ne hne_i with hi_lt | hi_gt <;>
        rcases lt_or_gt_of_ne hne_j with hj_lt | hj_gt
      · simp [hi_lt, hj_lt, not_lt_of_gt hi_lt, not_lt_of_gt hj_lt, hi_lt.le, hj_lt.le,
          not_le_of_gt hi_lt]
      · simp [hi_lt, hj_gt, not_lt_of_gt hi_lt, not_lt_of_gt hj_gt, hi_lt.le, hj_gt.le]
      · simp [hi_gt, hj_lt, not_lt_of_gt hi_gt, not_lt_of_gt hj_lt, hi_gt.le, hj_lt.le]
      · simp [hi_gt, hj_gt, not_lt_of_gt hi_gt, not_lt_of_gt hj_gt, hi_gt.le, hj_gt.le,
          not_le_of_gt hi_gt]
  · intro hcross; have hij : i ≠ j := by rintro rfl; rcases hcross with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [simplexDiscrepancy_move_left x y hxi hij, simplexDiscrepancy_move_left y x hyi hij]
    rcases hcross with ⟨hi_gt, hj_lt⟩ | ⟨hi_lt, hj_gt⟩
    · simp only [hi_gt, hj_lt, and_self, ↓reduceIte, not_lt_of_gt hi_gt, false_and,
        hi_gt.le, hj_lt.le]; norm_num
    · simp only [not_lt_of_gt hi_lt, false_and, ↓reduceIte, hi_lt.le, hj_gt.le, and_self,
        hi_lt, hj_gt]; norm_num

private lemma pairDelta_bounds {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y)
    (i j : Fin Q) :
    let s := stepDelta x y true i j + stepDelta x y false i j
    let q := (stepDelta x y true i j) ^ 2 + (stepDelta x y false i j) ^ 2
    s ≤ 0 ∧ -s ≤ q ∧ (-s ≤ if (y.1 i < x.1 i ∧ x.1 j < y.1 j) ∨ (x.1 i < y.1 i ∧ y.1 j < x.1 j)
      then (1 : ℝ) else 0) := by
  dsimp only; by_cases hi0 : x.1 i = 0 ∨ y.1 i = 0
  · have ha : isAsyncPair x y i j = true := by simp [isAsyncPair, hi0]
    rw [stepDelta_async_true hxy ha, stepDelta_async_false hxy ha]
    by_cases hij : i = j
    · subst hij; simp only [simplexMove_self, sub_self, add_zero, sq, mul_zero, neg_zero, le_refl,
        true_and]; split_ifs <;> norm_num
    · rcases hi0 with hx0 | hy0
      · rw [simplexMove_of_eq_zero x hx0 j, sub_self, zero_add, zero_pow two_ne_zero, zero_add]
        by_cases hy0 : y.1 i = 0
        · rw [simplexMove_of_eq_zero y hy0 j]; simp only [sub_self, sq, mul_zero, neg_zero,
            le_refl, true_and]; split_ifs <;> norm_num
        · rw [simplexDiscrepancy_move_left y x (Nat.pos_of_ne_zero hy0) hij]
          have hlt : x.1 i < y.1 i := by omega
          simp only [hlt, true_and, not_le_of_gt hlt, false_and, ↓reduceIte, not_lt_of_gt hlt]
          by_cases h2 : y.1 j < x.1 j <;> simp [h2]
      · rw [simplexMove_of_eq_zero y hy0 j, sub_self, add_zero, zero_pow two_ne_zero, add_zero]
        by_cases hx0 : x.1 i = 0
        · rw [simplexMove_of_eq_zero x hx0 j]; simp only [sub_self, sq, mul_zero, neg_zero,
            le_refl, true_and]; split_ifs <;> norm_num
        · rw [simplexDiscrepancy_move_left x y (Nat.pos_of_ne_zero hx0) hij]
          have hlt : y.1 i < x.1 i := by omega
          simp only [hlt, true_and, not_le_of_gt hlt, false_and, ↓reduceIte, not_lt_of_gt hlt]
          by_cases h2 : x.1 j < y.1 j <;> simp [h2]
  · by_cases ha : isAsyncPair x y i j = true
    · have h1a : isPosDiffCoord x y i = true ∧ isPosDiffCoord x y j = true := by
        simpa [isAsyncPair, hi0] using ha
      have hs0 := (stepDelta_case1a hxy h1a.1 h1a.2).1
      have hq_nn : 0 ≤ (stepDelta x y true i j) ^ 2 + (stepDelta x y false i j) ^ 2 := by positivity
      rw [hs0]; refine ⟨le_rfl, by linarith, ?_⟩; split_ifs <;> norm_num
    · simp only [Bool.not_eq_true] at ha
      rw [stepDelta_sync_zero hxy true ha, stepDelta_sync_zero hxy false ha]
      refine ⟨by norm_num, by norm_num, ?_⟩; split_ifs <;> norm_num

private lemma exists_pair_sq_ge_one {Q n : ℕ} {x y : SimplexMConvexType Q n} (hxy : x ≠ y) :
    ∃ i₀ j₀ : Fin Q, 1 ≤ (stepDelta x y true i₀ j₀) ^ 2 + (stepDelta x y false i₀ j₀) ^ 2 := by
  have hsum : ∑ k : Fin Q, (x.1 k : ℤ) = ∑ k : Fin Q, (y.1 k : ℤ) := by
    exact_mod_cast x.2.trans y.2.symm
  have hex_gt : ∃ i₁ : Fin Q, y.1 i₁ < x.1 i₁ := by
    by_contra! hle; apply hxy; apply Subtype.ext; ext k; by_contra hne
    have hlt : (x.1 k : ℤ) < (y.1 k : ℤ) := by exact_mod_cast lt_of_le_of_ne (hle k) hne
    have := Finset.sum_lt_sum (fun r _ ↦ (by exact_mod_cast hle r : (x.1 r : ℤ) ≤ (y.1 r : ℤ)))
      ⟨k, Finset.mem_univ k, hlt⟩
    omega
  obtain ⟨i₁, hi₁⟩ := hex_gt
  obtain ⟨i₂, hi₂Z⟩ := exists_lt_of_sum_eq_of_lt hsum (by exact_mod_cast hi₁)
  have hi₂ : x.1 i₂ < y.1 i₂ := by exact_mod_cast hi₂Z
  have hij : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  by_cases hy1 : y.1 i₁ = 0
  · refine ⟨i₁, i₂, ?_⟩; have ha : isAsyncPair x y i₁ i₂ = true := by simp [isAsyncPair, hy1]
    have ht : stepDelta x y true i₁ i₂ = -1 := by
      rw [stepDelta_async_true hxy ha, simplexDiscrepancy_move_left x y (by omega) hij]
      simp [hi₁, hi₂]
    nlinarith [sq_nonneg (stepDelta x y false i₁ i₂)]
  · by_cases hx2 : x.1 i₂ = 0
    · refine ⟨i₂, i₁, ?_⟩; have ha : isAsyncPair x y i₂ i₁ = true := by simp [isAsyncPair, hx2]
      have hf : stepDelta x y false i₂ i₁ = -1 := by
        rw [stepDelta_async_false hxy ha, simplexDiscrepancy_move_left y x (by omega) hij.symm]
        simp [hi₂, hi₁]
      nlinarith [sq_nonneg (stepDelta x y true i₂ i₁)]
    · refine ⟨i₁, i₂, ?_⟩
      have hp1 : isPosDiffCoord x y i₁ = true := by simp [isPosDiffCoord]; omega
      have hp2 : isPosDiffCoord x y i₂ = true := by simp [isPosDiffCoord]; omega
      linarith [(stepDelta_case1a hxy hp1 hp2).2 (Or.inl ⟨hi₁, hi₂⟩)]

/-- Nonpositive expected drift of `simplexDiscrepancy` under `lazySimplexCoupling Q n`. -/
theorem lazySimplexCoupling_drift_nonpos (Q n : ℕ) (x y : SimplexMConvexType Q n) :
    ∑ q, lazySimplexCoupling Q n (x, y) q *
      (simplexDiscrepancy q.1 q.2 - simplexDiscrepancy x y) ≤ 0 := by
  by_cases hxy : x = y
  · subst hxy; refine le_of_eq (Finset.sum_eq_zero fun q _ ↦ ?_)
    by_cases hq : q.1 = q.2
    · rw [hq, simplexDiscrepancy_eq_zero_iff.mpr rfl, simplexDiscrepancy_eq_zero_iff.mpr rfl,
        sub_self, mul_zero]
    · rw [lazySimplexCoupling_diag_absorbing Q n x q.1 q.2 hq, zero_mul]
  · rw [sum_lazySimplexCoupling_mul]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [Fintype.sum_bool]
    change (∑ i : Fin Q, ∑ j : Fin Q, stepDelta x y true i j) +
      (∑ i : Fin Q, ∑ j : Fin Q, stepDelta x y false i j) ≤ 0
    rw [← Finset.sum_add_distrib]; refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos fun j _ ↦ (pairDelta_bounds hxy i j).1

/-- Conditional second-moment lower bound $1 / (2 Q^2)$ for $x \ne y$ and $Q > 0$. -/
theorem lazySimplexCoupling_secondMoment_ge {Q : ℕ} (hQ : 0 < Q) {n : ℕ}
    {x y : SimplexMConvexType Q n} (hxy : x ≠ y) : 1 / (2 * (Q : ℝ) ^ 2) ≤
      ∑ q, lazySimplexCoupling Q n (x, y) q *
        (simplexDiscrepancy q.1 q.2 - simplexDiscrepancy x y) ^ 2 := by
  rw [sum_lazySimplexCoupling_mul, Fintype.sum_bool]
  obtain ⟨i₀, j₀, h1⟩ := exists_pair_sq_ge_one hxy
  let g : Fin Q → Fin Q → ℝ :=
    fun i j ↦ (stepDelta x y true i j) ^ 2 + (stepDelta x y false i j) ^ 2
  have hsum : (∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y true i j) ^ 2) +
      (∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y false i j) ^ 2) =
      ∑ i : Fin Q, ∑ j : Fin Q, g i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm
  change 1 / (2 * (Q : ℝ) ^ 2) ≤ (1 / (2 * (Q : ℝ) ^ 2)) *
    ((∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y true i j) ^ 2) +
      (∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y false i j) ^ 2))
  rw [hsum]
  have hge1 : (1 : ℝ) ≤ ∑ i : Fin Q, ∑ j : Fin Q, g i j :=
    h1.trans ((Finset.single_le_sum (f := g i₀) (fun _ _ ↦ by dsimp [g]; positivity)
      (Finset.mem_univ j₀)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin Q, g i j)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; positivity) (Finset.mem_univ i₀)))
  have hpos : (0 : ℝ) < 1 / (2 * (Q : ℝ) ^ 2) := by positivity
  nlinarith

/-- Conditional variance lower bound $1 / (4 Q^2)$ for $x \ne y$ and $Q \ge 2$. -/
theorem lazySimplexCoupling_condVar_ge {Q : ℕ} (hQ : 2 ≤ Q) {n : ℕ}
    {x y : SimplexMConvexType Q n} (hxy : x ≠ y) :
    let μ := ∑ q, lazySimplexCoupling Q n (x, y) q *
      (simplexDiscrepancy q.1 q.2 - simplexDiscrepancy x y)
    1 / (4 * (Q : ℝ) ^ 2) ≤ ∑ q, lazySimplexCoupling Q n (x, y) q *
      ((simplexDiscrepancy q.1 q.2 - simplexDiscrepancy x y) - μ) ^ 2 := by
  dsimp only; have hQ0 : 0 < Q := by omega
  set f : SimplexMConvexType Q n × SimplexMConvexType Q n → ℝ :=
    fun q ↦ simplexDiscrepancy q.1 q.2 - simplexDiscrepancy x y
  set μ : ℝ := ∑ q, lazySimplexCoupling Q n (x, y) q * f q
  set M₂ : ℝ := ∑ q, lazySimplexCoupling Q n (x, y) q * (f q) ^ 2
  have hvar_eq : (∑ q, lazySimplexCoupling Q n (x, y) q * (f q - μ) ^ 2) = M₂ - μ ^ 2 := by
    have hrow := (isStochasticMatrix_lazySimplexCoupling hQ0 n).row_sum (x, y)
    have hexp : ∀ q, lazySimplexCoupling Q n (x, y) q * (f q - μ) ^ 2 =
        lazySimplexCoupling Q n (x, y) q * (f q) ^ 2 -
        2 * μ * (lazySimplexCoupling Q n (x, y) q * f q) +
        μ ^ 2 * lazySimplexCoupling Q n (x, y) q := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
    change M₂ - 2 * μ * μ + μ ^ 2 * 1 = M₂ - μ ^ 2; ring
  change 1 / (4 * (Q : ℝ) ^ 2) ≤ ∑ q, lazySimplexCoupling Q n (x, y) q * (f q - μ) ^ 2
  rw [hvar_eq]; have hμ_nonpos : μ ≤ 0 := lazySimplexCoupling_drift_nonpos Q n x y
  have hμ_sum : -μ = (1 / (2 * (Q : ℝ) ^ 2)) *
      ∑ i : Fin Q, ∑ j : Fin Q, -(stepDelta x y true i j + stepDelta x y false i j) := by
    dsimp only [μ, f]; rw [sum_lazySimplexCoupling_mul, Fintype.sum_bool]
    change -((1 / (2 * (Q : ℝ) ^ 2)) *
      ((∑ i : Fin Q, ∑ j : Fin Q, stepDelta x y true i j) +
        (∑ i : Fin Q, ∑ j : Fin Q, stepDelta x y false i j))) = _
    rw [← Finset.sum_add_distrib]
    have hsum_neg : ∑ i : Fin Q,
        ((∑ j : Fin Q, stepDelta x y true i j) + (∑ j : Fin Q, stepDelta x y false i j)) =
        ∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y true i j + stepDelta x y false i j) :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm
    rw [hsum_neg]; simp only [Finset.sum_neg_distrib, mul_neg]
  have hμ_le_M2 : -μ ≤ M₂ := by
    have hM2_sum : M₂ = (1 / (2 * (Q : ℝ) ^ 2)) * ∑ i : Fin Q, ∑ j : Fin Q,
        ((stepDelta x y true i j) ^ 2 + (stepDelta x y false i j) ^ 2) := by
      dsimp only [M₂, f]; rw [sum_lazySimplexCoupling_mul, Fintype.sum_bool]
      change (1 / (2 * (Q : ℝ) ^ 2)) * ((∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y true i j) ^ 2) +
        (∑ i : Fin Q, ∑ j : Fin Q, (stepDelta x y false i j) ^ 2)) = _
      rw [← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm
    rw [hμ_sum, hM2_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (pairDelta_bounds hxy i j).2.1)
      (by positivity)
  have hμ_le_quarter : -μ ≤ 1 / 4 := by
    set A : Finset (Fin Q) := Finset.univ.filter (fun k ↦ y.1 k < x.1 k)
    set B : Finset (Fin Q) := Finset.univ.filter (fun k ↦ x.1 k < y.1 k)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hab_le : A.card + B.card ≤ Q := (Finset.card_union_of_disjoint hdisj).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin Q))
    have hcross_sum : (∑ i : Fin Q, ∑ j : Fin Q,
        if (y.1 i < x.1 i ∧ x.1 j < y.1 j) ∨ (x.1 i < y.1 i ∧ y.1 j < x.1 j)
          then (1 : ℝ) else 0) ≤ 2 * (A.card : ℝ) * (B.card : ℝ) := by
      have hle_pt : ∀ i j : Fin Q,
          (if (y.1 i < x.1 i ∧ x.1 j < y.1 j) ∨ (x.1 i < y.1 i ∧ y.1 j < x.1 j)
            then (1 : ℝ) else 0) ≤
          (if i ∈ A ∧ j ∈ B then (1 : ℝ) else 0) + (if i ∈ B ∧ j ∈ A then (1 : ℝ) else 0) := by
        intro i j; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> norm_num at *; omega
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_pt i j).trans_eq ?_
      have hprod_card : ∀ S₁ S₂ : Finset (Fin Q),
          (∑ i : Fin Q, ∑ j : Fin Q, if i ∈ S₁ ∧ j ∈ S₂ then (1 : ℝ) else 0) =
            (S₁.card : ℝ) * (S₂.card : ℝ) := fun S₁ S₂ ↦ by
        have hi : ∀ i : Fin Q, (∑ j : Fin Q, if i ∈ S₁ ∧ j ∈ S₂ then (1 : ℝ) else 0) =
            if i ∈ S₁ then (S₂.card : ℝ) else 0 := fun i ↦ by
          by_cases hiS : i ∈ S₁ <;> simp [hiS]
        simp_rw [hi, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.sum_add_distrib, hprod_card A B, hprod_card B A]; ring
    have hsum_le : ∑ i : Fin Q, ∑ j : Fin Q,
        -(stepDelta x y true i j + stepDelta x y false i j) ≤ (Q : ℝ) ^ 2 / 2 := by
      have h1 := (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (pairDelta_bounds hxy i j).2.2).trans hcross_sum
      have hab_real : (A.card : ℝ) + (B.card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hab_le
      have hnonnegA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have hnonnegB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
    have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    rw [hμ_sum]
    calc (1 / (2 * (Q : ℝ) ^ 2)) * ∑ i : Fin Q, ∑ j : Fin Q,
          -(stepDelta x y true i j + stepDelta x y false i j)
        ≤ (1 / (2 * (Q : ℝ) ^ 2)) * ((Q : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / 4 := by field_simp [hQ2_pos.ne']; ring
  have hM2_ge : 1 / (2 * (Q : ℝ) ^ 2) ≤ M₂ := lazySimplexCoupling_secondMoment_ge hQ0 hxy
  have hsq : μ ^ 2 ≤ (1 / 4 : ℝ) * M₂ := by
    have hmul := mul_le_mul hμ_le_quarter hμ_le_M2 (by linarith) (by norm_num)
    linarith [show (-μ) * (-μ) = μ ^ 2 by ring]
  have hhalf : 1 / (4 * (Q : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / (2 * (Q : ℝ) ^ 2)) := by ring
  linarith

private lemma coupling_pow_fst_marginal {Q : ℕ} (hQ : 0 < Q) (n t : ℕ)
    (x y z : SimplexMConvexType Q n) :
    ∑ w : SimplexMConvexType Q n, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w) =
      ((lazySimplexMatrix Q n) ^ t) x z := by
  induction t generalizing z with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]; by_cases hxz : x = z <;> simp [hxz]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    have h1 : ∀ u : SimplexMConvexType Q n × SimplexMConvexType Q n,
        (∑ w : SimplexMConvexType Q n,
          ((lazySimplexCoupling Q n) ^ t) (x, y) u * lazySimplexCoupling Q n u (z, w)) =
        ((lazySimplexCoupling Q n) ^ t) (x, y) u * lazySimplexMatrix Q n u.1 z := fun u ↦ by
      rw [← Finset.mul_sum, lazySimplexCoupling_fst_marginal hQ n u.1 u.2 z]
    simp_rw [h1]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, ih u₁]

private lemma coupling_pow_snd_marginal {Q : ℕ} (hQ : 0 < Q) (n t : ℕ)
    (x y w : SimplexMConvexType Q n) :
    ∑ z : SimplexMConvexType Q n, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w) =
      ((lazySimplexMatrix Q n) ^ t) y w := by
  induction t generalizing w with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]; by_cases hyw : y = w <;> simp [hyw]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    have h1 : ∀ u : SimplexMConvexType Q n × SimplexMConvexType Q n,
        (∑ z : SimplexMConvexType Q n,
          ((lazySimplexCoupling Q n) ^ t) (x, y) u * lazySimplexCoupling Q n u (z, w)) =
        ((lazySimplexCoupling Q n) ^ t) (x, y) u * lazySimplexMatrix Q n u.2 w := fun u ↦ by
      rw [← Finset.mul_sum, lazySimplexCoupling_snd_marginal hQ n u.1 u.2 w]
    simp_rw [h1]; rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, ih u₂]

private lemma tvDistVec_pow_le_offDiag {Q : ℕ} (hQ : 0 < Q) (n t : ℕ)
    (x y : SimplexMConvexType Q n) :
    tvDistVec (((lazySimplexMatrix Q n) ^ t) x) (((lazySimplexMatrix Q n) ^ t) y) ≤
      ∑ q : SimplexMConvexType Q n × SimplexMConvexType Q n,
        ((lazySimplexCoupling Q n) ^ t) (x, y) q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) := by
  have hγ_nn : ∀ q, 0 ≤ ((lazySimplexCoupling Q n) ^ t) (x, y) q :=
    Matrix.pow_apply_nonneg (lazySimplexCoupling_nonneg Q n) t (x, y)
  rw [tvDistVec_apply]
  have hterm : ∀ z : SimplexMConvexType Q n,
      |((lazySimplexMatrix Q n) ^ t) x z - ((lazySimplexMatrix Q n) ^ t) y z| ≤
        (∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w)) +
        (∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (w, z)) := fun z ↦ by
    rw [← coupling_pow_fst_marginal hQ n t x y z, ← coupling_pow_snd_marginal hQ n t x y z,
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w)) (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ ((lazySimplexCoupling Q n) ^ t) (x, y) (w, z)) (Finset.mem_univ z)]
    have hsub : (((lazySimplexCoupling Q n) ^ t) (x, y) (z, z) +
          ∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w)) -
        (((lazySimplexCoupling Q n) ^ t) (x, y) (z, z) +
          ∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (w, z)) =
        (∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w)) -
        (∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (w, z)) := by ring
    rw [hsub]; exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (Finset.sum_nonneg fun w _ ↦ hγ_nn (z, w)),
        abs_of_nonneg (Finset.sum_nonneg fun w _ ↦ hγ_nn (w, z))])
  have hsum1 : ∑ z : SimplexMConvexType Q n,
      ∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (z, w) =
      ∑ q, ((lazySimplexCoupling Q n) ^ t) (x, y) q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ hw ↦ by simp [(Finset.mem_erase.mp hw).1.symm]
  have hsum2 : ∑ z : SimplexMConvexType Q n,
      ∑ w ∈ Finset.univ.erase z, ((lazySimplexCoupling Q n) ^ t) (x, y) (w, z) =
      ∑ q, ((lazySimplexCoupling Q n) ^ t) (x, y) q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ hw ↦ by simp [(Finset.mem_erase.mp hw).1]
  have hle := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦ hterm z
  rw [Finset.sum_add_distrib, hsum1, hsum2] at hle; linarith

private lemma mulVec_le_of_nonneg {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : α → ℝ} (huv : ∀ j, u j ≤ v j) (i : α) :
    (M *ᵥ u) i ≤ (M *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

private lemma offDiag_prob_le_quad {Q : ℕ} (hQ : 2 ≤ Q) (n : ℕ) {t : ℕ} (ht : 0 < t)
    (p : SimplexMConvexType Q n × SimplexMConvexType Q n) :
    ∑ q, ((lazySimplexCoupling Q n) ^ t) p q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) ≤
      4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (t : ℝ) := by
  have hQ0 : 0 < Q := by omega
  have hK_stoch := isStochasticMatrix_lazySimplexCoupling hQ0 n
  let indNe : SimplexMConvexType Q n × SimplexMConvexType Q n → ℝ :=
    fun q ↦ if q.1 ≠ q.2 then 1 else 0
  let V : SimplexMConvexType Q n × SimplexMConvexType Q n → ℝ :=
    fun q ↦ 2 * (n : ℝ) * simplexDiscrepancy q.1 q.2 - (simplexDiscrepancy q.1 q.2) ^ 2
  set c : ℝ := 1 / (4 * (Q : ℝ) ^ 2); have hc_pos : 0 < c := by positivity
  have hV_nonneg : ∀ q, 0 ≤ V q := fun q ↦ by
    have hd0 := simplexDiscrepancy_nonneg q.1 q.2; have hdn := simplexDiscrepancy_le q.1 q.2
    dsimp only [V]; nlinarith
  have hV_le : V p ≤ (n : ℝ) ^ 2 := by
    dsimp only [V]; nlinarith [sq_nonneg ((n : ℝ) - simplexDiscrepancy p.1 p.2)]
  have hind_step : ∀ q, (lazySimplexCoupling Q n *ᵥ indNe) q ≤ indNe q := fun ⟨x, y⟩ ↦ by
    by_cases hxy : x = y
    · subst hxy; simp only [Matrix.mulVec, dotProduct, indNe, ne_eq, not_true_eq_false, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun ⟨q1, q2⟩ _ ↦ ?_)
      by_cases hq : q1 = q2
      · simp [hq]
      · rw [lazySimplexCoupling_diag_absorbing Q n x q1 q2 hq, zero_mul]
    · simp only [Matrix.mulVec, dotProduct, indNe, ne_eq, hxy, not_false_eq_true, ↓reduceIte]
      refine (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (show (if ¬r.1 = r.2 then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
        (hK_stoch.nonneg _ _)).trans_eq ?_; simpa using hK_stoch.row_sum (x, y)
  have hind_anti : Antitone (fun s : ℕ ↦ (((lazySimplexCoupling Q n) ^ s) *ᵥ indNe) p) :=
    antitone_nat_of_succ_le fun s ↦ by
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact mulVec_le_of_nonneg (Matrix.pow_apply_nonneg hK_stoch.nonneg s) hind_step p
  have hlyap_step : ∀ q, (lazySimplexCoupling Q n *ᵥ V) q + c * indNe q ≤ V q := fun ⟨x, y⟩ ↦ by
    by_cases hxy : x = y
    · subst hxy
      have hKV0 : (lazySimplexCoupling Q n *ᵥ V) (x, x) = 0 := by
        simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun ⟨r1, r2⟩ _ ↦ ?_
        by_cases hr : r1 = r2
        · subst hr; simp [V]
        · rw [lazySimplexCoupling_diag_absorbing Q n x r1 r2 hr, zero_mul]
      rw [hKV0]; simp [V, indNe]
    · have hrow := hK_stoch.row_sum (x, y)
      set d := simplexDiscrepancy x y; have hdn : d ≤ (n : ℝ) := simplexDiscrepancy_le x y
      have hKV_sub : (lazySimplexCoupling Q n *ᵥ V) (x, y) - V (x, y) =
          2 * ((n : ℝ) - d) *
            (∑ r, lazySimplexCoupling Q n (x, y) r * (simplexDiscrepancy r.1 r.2 - d)) -
          ∑ r, lazySimplexCoupling Q n (x, y) r * (simplexDiscrepancy r.1 r.2 - d) ^ 2 := by
        have hV_self : V (x, y) = ∑ r, lazySimplexCoupling Q n (x, y) r * V (x, y) := by
          rw [← Finset.sum_mul, hrow, one_mul]
        simp only [Matrix.mulVec, dotProduct]
        rw [hV_self, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [V, d]; ring
      have hdrift := lazySimplexCoupling_drift_nonpos Q n x y
      have hM2 : c ≤
          ∑ r, lazySimplexCoupling Q n (x, y) r * (simplexDiscrepancy r.1 r.2 - d) ^ 2 := by
        have h2 := lazySimplexCoupling_secondMoment_ge hQ0 hxy
        have h2Q : 2 * (Q : ℝ) ^ 2 ≤ 4 * (Q : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := sq_nonneg _; linarith
        exact (div_le_div_of_nonneg_left zero_le_one (by positivity) h2Q).trans h2
      have hind1 : indNe (x, y) = 1 := by simp [indNe, hxy]
      rw [hind1, mul_one]; nlinarith
  have htel : ∀ m : ℕ, (((lazySimplexCoupling Q n) ^ m) *ᵥ V) p +
      c * ∑ s ∈ Finset.range m, (((lazySimplexCoupling Q n) ^ s) *ᵥ indNe) p ≤ V p := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := mulVec_le_of_nonneg (Matrix.pow_apply_nonneg hK_stoch.nonneg m) hlyap_step p
      have hlin : (((lazySimplexCoupling Q n) ^ m) *ᵥ
          fun q ↦ (lazySimplexCoupling Q n *ᵥ V) q + c * indNe q) p =
          (((lazySimplexCoupling Q n) ^ (m + 1)) *ᵥ V) p +
          c * (((lazySimplexCoupling Q n) ^ m) *ᵥ indNe) p := by
        change (((lazySimplexCoupling Q n) ^ m) *ᵥ
          ((lazySimplexCoupling Q n *ᵥ V) + c • indNe)) p = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, ← pow_succ]
      linarith
  have hKV_nn : 0 ≤ (((lazySimplexCoupling Q n) ^ t) *ᵥ V) p := Finset.sum_nonneg fun q _ ↦
    mul_nonneg (Matrix.pow_apply_nonneg hK_stoch.nonneg t p q) (hV_nonneg q)
  have hsum_ge : (t : ℝ) * (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p ≤
      ∑ s ∈ Finset.range t, (((lazySimplexCoupling Q n) ^ s) *ᵥ indNe) p := by
    calc (t : ℝ) * (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p
        = ∑ _s ∈ Finset.range t, (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range t, (((lazySimplexCoupling Q n) ^ s) *ᵥ indNe) p :=
          Finset.sum_le_sum fun s hs ↦ hind_anti (Nat.le_of_lt (Finset.mem_range.mp hs))
  have hmain : c * ((t : ℝ) * (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p) ≤ (n : ℝ) ^ 2 := by
    have := htel t; have := mul_le_mul_of_nonneg_left hsum_ge hc_pos.le; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ ht_pos]; dsimp only [c] at hmain
  change (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p * (t : ℝ) ≤ 4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2
  have hmul := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 4 * (Q : ℝ) ^ 2 by positivity)
  have hcancel : 4 * (Q : ℝ) ^ 2 *
      (1 / (4 * (Q : ℝ) ^ 2) * ((t : ℝ) * (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p)) =
      (((lazySimplexCoupling Q n) ^ t) *ᵥ indNe) p * (t : ℝ) := by field_simp [hQ2_pos.ne']
  linarith

/-- Quantitative total-variation decay bound for `lazySimplexMatrix Q n` at step $t > 0$. -/
theorem maxTvDist_lazySimplexMatrix_le {Q : ℕ} (hQ : 2 ≤ Q) (n : ℕ) {t : ℕ} (ht : 0 < t) :
    (lazySimplexMatrix Q n).maxTvDist (uniformSimplexDist Q n) t ≤
      4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (t : ℝ) := by
  have hQ0 : 0 < Q := by omega
  have : Nonempty (SimplexMConvexType Q n) := simplexMConvexType_nonempty_of_pos hQ0 n
  rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hπ_prob := isProbDist_uniformSimplexDist hQ0 n
  have hπ_stat := (isStationaryMeasure_lazySimplexMatrix hQ0 n).pow t
  have hconv : tvDistVec (((lazySimplexMatrix Q n) ^ t) x) (uniformSimplexDist Q n) ≤
      ∑ y : SimplexMConvexType Q n, uniformSimplexDist Q n y *
        tvDistVec (((lazySimplexMatrix Q n) ^ t) x) (((lazySimplexMatrix Q n) ^ t) y) := by
    conv_lhs => rw [tvDistVec_comm, ← (isStationaryMeasure_iff _ _).mp hπ_stat]
    exact (Matrix.tvDistVec_vecMul_le_sum ((lazySimplexMatrix Q n) ^ t) _ hπ_prob).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by rw [tvDistVec_comm])
  refine hconv.trans ?_
  calc ∑ y, uniformSimplexDist Q n y *
        tvDistVec (((lazySimplexMatrix Q n) ^ t) x) (((lazySimplexMatrix Q n) ^ t) y)
      ≤ ∑ y, uniformSimplexDist Q n y * (4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (t : ℝ)) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          ((tvDistVec_pow_le_offDiag hQ0 n t x y).trans (offDiag_prob_le_quad hQ n ht (x, y)))
          (hπ_prob.nonneg y)
    _ = 4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (t : ℝ) := by
        rw [← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]

/-- Quadratic mixing-time upper bound $T^{\mathrm{mix}}(\varepsilon) \le C_\varepsilon n^2$ for the
lazy exchange Markov chain on $B^{(Q)}(n)$ when $Q \ge 2$ and $\varepsilon \in (0, 1)$. -/
theorem mixingTime_lazySimplexMatrix_le_sq (Q : ℕ) (hQ : 2 ≤ Q) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ((lazySimplexMatrix Q n).mixingTime (uniformSimplexDist Q n) ε : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1sub_le : 1 - ε ≤ 1 := by linarith
  have hQ2_ge : (4 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  set C : ℝ := 4 * (Q : ℝ) ^ 2 / (ε * (1 - ε))
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  set t : ℕ := ⌊C * (n : ℝ) ^ 2⌋₊
  have hdiff_ge_one : 1 ≤ C * (n : ℝ) ^ 2 - (4 * (Q : ℝ) ^ 2 / ε) * (n : ℝ) ^ 2 := by
    have hid : C * (n : ℝ) ^ 2 - (4 * (Q : ℝ) ^ 2 / ε) * (n : ℝ) ^ 2 =
        (4 * (Q : ℝ) ^ 2 / (1 - ε)) * (n : ℝ) ^ 2 := by
      dsimp only [C]; field_simp [hε0.ne', h1sub_pos.ne']; ring
    rw [hid]
    have hge16 : (16 : ℝ) ≤ 4 * (Q : ℝ) ^ 2 / (1 - ε) := by rw [le_div_iff₀ h1sub_pos]; nlinarith
    nlinarith
  have ht_gt : (4 * (Q : ℝ) ^ 2 / ε) * (n : ℝ) ^ 2 < (t : ℝ) := by
    have := Nat.lt_floor_add_one (C * (n : ℝ) ^ 2); linarith
  have ht_pos_real : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (by positivity) ht_gt
  have htv_le : (lazySimplexMatrix Q n).maxTvDist (uniformSimplexDist Q n) t ≤ ε := by
    refine (maxTvDist_lazySimplexMatrix_le hQ n (Nat.cast_pos.mp ht_pos_real)).trans ?_
    rw [div_le_iff₀ ht_pos_real]
    have hmul := mul_lt_mul_of_pos_right ht_gt hε0
    have hcancel : (4 * (Q : ℝ) ^ 2 / ε) * (n : ℝ) ^ 2 * ε =
        4 * (Q : ℝ) ^ 2 * (n : ℝ) ^ 2 := by field_simp [hε0.ne']
    linarith
  exact (Nat.cast_le.mpr (Matrix.mixingTime_le_of_le htv_le)).trans (Nat.floor_le (by positivity))

/-! ### 2. Reflected Path Walk for $Q = 2$ and Absence of Cutoff -/

/-- Canonical equivalence between `SimplexMConvexType 2 n` and `Fin (n + 1)` via $x \mapsto x_0$. -/
def simplexFinTwoEquiv (n : ℕ) : SimplexMConvexType 2 n ≃ Fin (n + 1) where
  toFun x := ⟨x.1 0, Nat.lt_succ_of_le (by have h := x.2; rw [Fin.sum_univ_two] at h; omega)⟩
  invFun k := ⟨fun i ↦ if i = 0 then k.1 else n - k.1, by rw [Fin.sum_univ_two]; simp; omega⟩
  left_inv x := by
    apply Subtype.ext; ext i; have h := x.2; rw [Fin.sum_univ_two] at h; fin_cases i <;> simp; omega
  right_inv k := by ext; simp

@[simp, grind =]
private lemma simplexFinTwoEquiv_val (n : ℕ) (x : SimplexMConvexType 2 n) :
    (simplexFinTwoEquiv n x).1 = x.1 0 := rfl

/-- Transition matrix of the nearest-neighbor random walk on $\{0, \dots, n\}$ reflected at $0, n$.
-/
noncomputable def reflectedPathMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k l ↦ (if (if k.1 = 0 then 0 else k.1 - 1) = l.1 then (1 / 2 : ℝ) else 0) +
    (if (if k.1 = n then n else k.1 + 1) = l.1 then (1 / 2 : ℝ) else 0)

/-- Entrywise formula for `reflectedPathMatrix`. -/
@[simp, grind =]
theorem reflectedPathMatrix_apply (n : ℕ) (k l : Fin (n + 1)) : reflectedPathMatrix n k l =
    (if (if k.1 = 0 then 0 else k.1 - 1) = l.1 then (1 / 2 : ℝ) else 0) +
    (if (if k.1 = n then n else k.1 + 1) = l.1 then (1 / 2 : ℝ) else 0) := rfl

/-- Under `simplexFinTwoEquiv n`, `simplexMatrix 2 n` coincides with
`(reflectedPathMatrix n).lazyChain`. -/
theorem simplexMatrix_two_reindex_eq (n : ℕ) :
    (simplexMatrix 2 n).reindex (simplexFinTwoEquiv n) (simplexFinTwoEquiv n) =
      (reflectedPathMatrix n).lazyChain := by
  ext k l; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    simplexMatrix_apply_eq_sum_simplexMove (by decide : 0 < 2) n, Fin.sum_univ_two,
    Matrix.lazyChain_apply, reflectedPathMatrix_apply]
  set x := (simplexFinTwoEquiv n).symm k
  have hx0 : x.1 0 = k.1 := rfl; have hx1 : x.1 1 = n - k.1 := rfl
  have h_eq_iff : ∀ u : SimplexMConvexType 2 n,
      (u = (simplexFinTwoEquiv n).symm l) ↔ (simplexFinTwoEquiv n u).1 = l.1 := fun u ↦
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦
      (simplexFinTwoEquiv n).injective (Fin.ext (by simpa using h))⟩
  simp_rw [h_eq_iff, simplexMove_self]
  have hxx : (simplexFinTwoEquiv n x).1 = k.1 := rfl
  have h01 : (simplexFinTwoEquiv n (simplexMove x 0 1)).1 = if k.1 = 0 then 0 else k.1 - 1 := by
    rw [simplexFinTwoEquiv_val]; by_cases hk0 : k.1 = 0
    · rw [simplexMove_of_eq_zero x (by omega) 1, hx0]; simp [hk0]
    · have hz := congrFun (simplexMove_toZ_of_pos x (i := 0) (by omega) 1) 0
      simp only [simplexMConvexToZ_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
        ↓reduceIte, zero_ne_one, hx0] at hz; simp only [hk0, ↓reduceIte]; omega
  have h10 : (simplexFinTwoEquiv n (simplexMove x 1 0)).1 = if k.1 = n then n else k.1 + 1 := by
    rw [simplexFinTwoEquiv_val]; by_cases hkn : k.1 = n
    · rw [simplexMove_of_eq_zero x (by omega) 0, hx0]; simp [hkn]
    · have hz := congrFun (simplexMove_toZ_of_pos x (i := 1) (by omega) 0) 0
      simp only [simplexMConvexToZ_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
        ↓reduceIte, zero_ne_one, hx0] at hz; simp only [hkn, ↓reduceIte]; omega
  simp only [hxx, h01, h10, Fin.ext_iff]
  rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 by norm_num]
  split_ifs <;> ring

/-- Under `simplexFinTwoEquiv n`, `lazySimplexMatrix 2 n` coincides with
`(reflectedPathMatrix n).lazyChain.lazyChain`. -/
theorem lazySimplexMatrix_two_reindex_eq (n : ℕ) :
    (lazySimplexMatrix 2 n).reindex (simplexFinTwoEquiv n) (simplexFinTwoEquiv n) =
      (reflectedPathMatrix n).lazyChain.lazyChain := by
  ext k l; have h := congrFun (congrFun (simplexMatrix_two_reindex_eq n) k) l
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
  simp only [lazySimplexMatrix_def, Matrix.lazyChain_apply, Equiv.apply_eq_iff_eq, h]

/-- Discrete Neumann cosine eigenfunction $g_n(k) = \cos\left(\frac{\pi (2k + 1)}{2(n + 1)}\right)$.
-/
noncomputable def reflectedPathEigenvec (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k ↦ Real.cos (Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1)))

/-- Exact eigenvector equation for `reflectedPathMatrix n`. -/
theorem reflectedPathMatrix_mulVec_eigenvec (n : ℕ) :
    reflectedPathMatrix n *ᵥ reflectedPathEigenvec n =
      Real.cos (Real.pi / ((n : ℝ) + 1)) • reflectedPathEigenvec n := by
  ext k; simp only [Matrix.mulVec, dotProduct, reflectedPathMatrix_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  let leftIdx : Fin (n + 1) := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
  let rightIdx : Fin (n + 1) := ⟨if k.1 = n then n else k.1 + 1, by split_ifs <;> omega⟩
  have hsum_idx : ∀ idx : Fin (n + 1),
      (∑ l : Fin (n + 1), (if idx.1 = l.1 then (1 / 2 : ℝ) else 0) * reflectedPathEigenvec n l) =
      (1 / 2 : ℝ) * reflectedPathEigenvec n idx := fun idx ↦ by
    have hiff : ∀ l : Fin (n + 1), (idx.1 = l.1) ↔ l = idx :=
      fun l ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
    simp only [hiff, ite_mul, zero_mul]; simp
  rw [hsum_idx leftIdx, hsum_idx rightIdx]
  set θ : ℝ := Real.pi / ((n : ℝ) + 1)
  set A : ℝ := Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hL : reflectedPathEigenvec n leftIdx = Real.cos (A - θ) := by
    simp only [reflectedPathEigenvec, leftIdx]; by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
      have harg : A - θ = -(Real.pi * 1 / (2 * ((n : ℝ) + 1))) := by
        dsimp only [A, θ]; rw [hk0]; push_cast; field_simp [hn1_ne]; ring
      rw [harg, Real.cos_neg]
    · simp only [hk0, ↓reduceIte, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
      congr 1; dsimp only [A, θ]; field_simp [hn1_ne]; ring
  have hR : reflectedPathEigenvec n rightIdx = Real.cos (A + θ) := by
    simp only [reflectedPathEigenvec, rightIdx]; by_cases hkn : k.1 = n
    · simp only [hkn, ↓reduceIte]
      have harg1 : Real.pi * (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) = Real.pi - θ / 2 := by
        dsimp only [θ]; field_simp [hn1_ne]; ring
      have harg2 : A + θ = Real.pi + θ / 2 := by
        dsimp only [A, θ]; rw [hkn]; field_simp [hn1_ne]; ring
      rw [harg1, harg2, Real.cos_pi_sub, add_comm, Real.cos_add_pi]
    · simp only [hkn, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      congr 1; dsimp only [A, θ]; field_simp [hn1_ne]; ring
  rw [hL, hR, Real.cos_sub, Real.cos_add]
  change (1 / 2 : ℝ) * (Real.cos A * Real.cos θ + Real.sin A * Real.sin θ) +
    (1 / 2 : ℝ) * (Real.cos A * Real.cos θ - Real.sin A * Real.sin θ) = Real.cos θ * Real.cos A
  ring

private lemma sum_reflectedPathEigenvec_eq_zero (n : ℕ) :
    ∑ k : Fin (n + 1), reflectedPathEigenvec n k = 0 := by
  have hrev : ∀ k : Fin (n + 1),
      reflectedPathEigenvec n (Fin.rev k) = -reflectedPathEigenvec n k := fun k ↦ by
    simp only [reflectedPathEigenvec, Fin.val_rev]
    have hle : k.1 ≤ n := Nat.le_of_lt_succ k.2; have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have harg : Real.pi * (2 * ((n + 1 - (k.1 + 1) : ℕ) : ℝ) + 1) / (2 * ((n : ℝ) + 1)) =
        Real.pi - Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
      have hsub : (n + 1 - (k.1 + 1) : ℕ) = n - k.1 := by omega
      rw [hsub, Nat.cast_sub hle]; field_simp [hn1_ne]; ring
    rw [harg, Real.cos_pi_sub]
  have hsum := (Equiv.sum_comp Fin.revPerm (reflectedPathEigenvec n)).symm
  simp_rw [Fin.revPerm_apply, hrev, Finset.sum_neg_distrib] at hsum; linarith

private lemma lazyChain_mulVec_smul {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {v : S → ℝ} {r : ℝ} (hPv : P *ᵥ v = r • v) :
    P.lazyChain *ᵥ v = ((1 + r) / 2) • v := by
  rw [Matrix.lazyChain_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hPv]
  ext x; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

private lemma reindex_symm_mulVec_smul {S T : Type*} [Fintype S] [Fintype T]
    {M : Matrix S S ℝ} (e : S ≃ T) {v : T → ℝ} {r : ℝ} (h : M.reindex e e *ᵥ v = r • v) :
    M *ᵥ (v ∘ e) = r • (v ∘ e) := by
  ext x; have hx := congrFun h (e x)
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at hx ⊢
  rw [← hx, ← Equiv.sum_comp e (fun y ↦ M x (e.symm y) * v y)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma maxTvDist_ge_of_symm_eigenvec {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (π : S → ℝ) {g : S → ℝ} {lam : ℝ}
    (hPg : P *ᵥ g = lam • g) (hg_le : ∀ x, |g x| ≤ 1)
    (hπg : ∑ x : S, π x * g x = 0) {x₀ : S} (hx₀ : 0 ≤ g x₀) (hlam : 0 ≤ lam) (k : ℕ) :
    (1 / 2 : ℝ) * g x₀ * lam ^ k ≤ P.maxTvDist π k := by
  have : Nonempty S := ⟨x₀⟩
  have hpow_g : (P ^ k) *ᵥ g = (lam ^ k) • g := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hPg, smul_smul, pow_succ]
  have hdiff : ∑ y : S, (((P ^ k) x₀ y - π y) * g y) = lam ^ k * g x₀ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hπg, sub_zero]; exact congrFun hpow_g x₀
  have habs : lam ^ k * g x₀ ≤ ∑ y : S, |(P ^ k) x₀ y - π y| := by
    calc lam ^ k * g x₀
        = |∑ y : S, (((P ^ k) x₀ y - π y) * g y)| := by
          rw [hdiff, abs_of_nonneg (mul_nonneg (pow_nonneg hlam k) hx₀)]
      _ ≤ ∑ y : S, |((P ^ k) x₀ y - π y) * g y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : S, |(P ^ k) x₀ y - π y| := Finset.sum_le_sum fun y _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg_le y)
  have htv : (1 / 2 : ℝ) * g x₀ * lam ^ k ≤ tvDistVec ((P ^ k) x₀) π := by
    rw [tvDistVec_apply]; linarith
  rw [Matrix.maxTvDist_eq_sup']
  exact htv.trans (Finset.le_sup' (f := fun x : S ↦ tvDistVec ((P ^ k) x) π) (Finset.mem_univ x₀))

private lemma reflectedPathEigenvec_zero_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ reflectedPathEigenvec n ⟨0, Nat.succ_pos n⟩ := by
  simp only [reflectedPathEigenvec, Nat.cast_zero, mul_zero, zero_add]
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  have harg_le : Real.pi * 1 / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * 1 / (2 * ((n : ℝ) + 1)) by positivity) hle_pi harg_le
  rwa [Real.cos_pi_div_three] at hcos

private lemma cos_pi_div_succ_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  have hnn : 0 ≤ Real.pi / ((n : ℝ) + 1) := by positivity
  have hle : Real.pi / ((n : ℝ) + 1) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩

private lemma one_sub_cos_le_half_sq {x : ℝ} (hx : 0 ≤ x) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hc; linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : |Real.sin (x / 2)| ≤ x / 2 := by
    by_cases hy : x / 2 ≤ Real.pi
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hy)]
      exact Real.sin_le (by linarith)
    · linarith [Real.abs_sin_le_one (x / 2), Real.two_le_pi]
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

/-- Exponential total-variation lower bound for `lazySimplexMatrix 2 n` when $n \ge 1$. -/
theorem maxTvDist_lazySimplexMatrix_two_ge {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (1 / 4 : ℝ) * ((3 + Real.cos (Real.pi / ((n : ℝ) + 1))) / 4) ^ k ≤
      (lazySimplexMatrix 2 n).maxTvDist (uniformSimplexDist 2 n) k := by
  set r := Real.cos (Real.pi / ((n : ℝ) + 1)); have hr_nn : 0 ≤ r := cos_pi_div_succ_nonneg hn
  have heig2 := lazyChain_mulVec_smul
    (lazyChain_mulVec_smul (reflectedPathMatrix_mulVec_eigenvec n))
  rw [← lazySimplexMatrix_two_reindex_eq n,
    show (1 + (1 + r) / 2) / 2 = (3 + r) / 4 by ring] at heig2
  have heig := reindex_symm_mulVec_smul (simplexFinTwoEquiv n) heig2
  set g := reflectedPathEigenvec n ∘ simplexFinTwoEquiv n
  have hπg : ∑ x : SimplexMConvexType 2 n, uniformSimplexDist 2 n x * g x = 0 := by
    simp only [uniformSimplexDist_apply, ← Finset.mul_sum]; dsimp only [g, Function.comp_apply]
    rw [Equiv.sum_comp (simplexFinTwoEquiv n) (reflectedPathEigenvec n),
      sum_reflectedPathEigenvec_eq_zero n, mul_zero]
  let x₀ : SimplexMConvexType 2 n := (simplexFinTwoEquiv n).symm ⟨0, Nat.succ_pos n⟩
  have hx₀_ge : (1 / 2 : ℝ) ≤ g x₀ := by simpa [g, x₀] using reflectedPathEigenvec_zero_ge_half hn
  have hmain := maxTvDist_ge_of_symm_eigenvec (uniformSimplexDist 2 n) heig
    (fun _ ↦ Real.abs_cos_le_one _) hπg (by linarith) (by positivity) k
  have hpow_nn : 0 ≤ ((3 + r) / 4) ^ k := pow_nonneg (by positivity) k
  nlinarith

/-- Absence of Aldous–Diaconis cutoff for the lazy uniform-sampling Markov chain on $B^{(2)}(n+1)$:
no time scale $t_n$ yields `HasCutoff` for `lazySimplexMatrix 2 (n + 1)`. -/
theorem not_exists_hasCutoff_lazySimplexMatrix_two :
    ¬ ∃ t : ℕ → ℝ, ProbabilityTheory.HasCutoff
      (fun n k ↦ (lazySimplexMatrix 2 (n + 1)).maxTvDist (uniformSimplexDist 2 (n + 1)) k) t := by
  rintro ⟨t, hc⟩
  set d : ℕ → ℕ → ℝ :=
    fun n k ↦ (lazySimplexMatrix 2 (n + 1)).maxTvDist (uniformSimplexDist 2 (n + 1)) k
  set lam : ℕ → ℝ := fun n ↦ (3 + Real.cos (Real.pi / (((n + 1 : ℕ) : ℝ) + 1))) / 4
  have hd_anti : ∀ n, Antitone (d n) := fun n ↦ Matrix.maxTvDist_antitone
    (isStochasticMatrix_lazySimplexMatrix (by decide : 0 < 2) (n + 1))
    (isStationaryMeasure_lazySimplexMatrix (by decide : 0 < 2) (n + 1))
  have hbound : ∀ n k, (1 / 4 : ℝ) * (lam n) ^ k ≤ d n k :=
    fun n k ↦ maxTvDist_lazySimplexMatrix_two_ge (Nat.succ_pos n) k
  have hperes := hc.tendsto_profileMixingTime_mul_one_sub_atTop hd_anti
    (by norm_num : (0 : ℝ) < 1 / 4) hbound (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC_pos, hC_mix⟩ := mixingTime_lazySimplexMatrix_le_sq 2 (by decide) (1 / 2)
    (by norm_num) (by norm_num)
  have hub : ∀ n : ℕ,
      (profileMixingTime (d n) (1 / 2) : ℝ) * (1 - lam n) ≤ C * Real.pi ^ 2 / 8 := fun n ↦ by
    have hmix : (profileMixingTime (d n) (1 / 2) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 :=
      hC_mix (n + 1) (Nat.succ_pos n)
    have hgap_nn : 0 ≤ 1 - lam n := by
      dsimp only [lam]; linarith [Real.cos_le_one (Real.pi / (((n + 1 : ℕ) : ℝ) + 1))]
    have hgap_le : 1 - lam n ≤ Real.pi ^ 2 / (8 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hcos := one_sub_cos_le_half_sq
        (show 0 ≤ Real.pi / (((n + 1 : ℕ) : ℝ) + 1) by positivity)
      have h1 : 1 - lam n = (1 - Real.cos (Real.pi / (((n + 1 : ℕ) : ℝ) + 1))) / 4 := by
        dsimp only [lam]; ring
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
      have hpos2 : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
      calc 1 - lam n
          ≤ (Real.pi / (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 / 2 / 4 := by linarith
        _ = Real.pi ^ 2 / (8 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
            rw [div_pow]; field_simp [hpos2.ne']; ring
        _ ≤ Real.pi ^ 2 / (8 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hn_pos : (((n + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    calc (profileMixingTime (d n) (1 / 2) : ℝ) * (1 - lam n)
        ≤ (C * ((n + 1 : ℕ) : ℝ) ^ 2) * (Real.pi ^ 2 / (8 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hmix hgap_le hgap_nn (by positivity)
      _ = C * Real.pi ^ 2 / 8 := by field_simp [hn_pos]
  obtain ⟨n, hn⟩ := (hperes.eventually (eventually_gt_atTop (C * Real.pi ^ 2 / 8))).exists
  linarith [hub n]

/-! ### 3. Quadratic Mixing-Time Lower Bound for All $Q \ge 2$ -/

private lemma sum_uniformSimplexDist_coord {Q : ℕ} (hQ : 0 < Q) (n : ℕ) (v : Fin Q) :
    ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 v : ℝ) = (n : ℝ) / (Q : ℝ) := by
  let swapSimplex : Fin Q → SimplexMConvexType Q n ≃ SimplexMConvexType Q n := fun u ↦
    { toFun := fun x ↦ ⟨fun i ↦ x.1 (Equiv.swap u v i), by
        rw [Equiv.sum_comp (Equiv.swap u v) x.1]; exact x.2⟩
      invFun := fun x ↦ ⟨fun i ↦ x.1 (Equiv.swap u v i), by
        rw [Equiv.sum_comp (Equiv.swap u v) x.1]; exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp) }
  have hsymm : ∀ u : Fin Q,
      ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 u : ℝ) =
      ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 v : ℝ) := fun u ↦ by
    rw [← Equiv.sum_comp (swapSimplex u)
      (fun x ↦ uniformSimplexDist Q n x * (x.1 u : ℝ))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change uniformSimplexDist Q n (swapSimplex u x) * (x.1 (Equiv.swap u v u) : ℝ) = _
    simp [uniformSimplexDist_apply]
  have htot : (Q : ℝ) *
      (∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 v : ℝ)) = (n : ℝ) := by
    calc (Q : ℝ) * (∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 v : ℝ))
        = ∑ _u : Fin Q, ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 v : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ u : Fin Q, ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (x.1 u : ℝ) :=
          Finset.sum_congr rfl fun u _ ↦ (hsymm u).symm
      _ = ∑ x : SimplexMConvexType Q n, ∑ u : Fin Q, uniformSimplexDist Q n x * (x.1 u : ℝ) :=
          Finset.sum_comm
      _ = ∑ x : SimplexMConvexType Q n, uniformSimplexDist Q n x * (n : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← Finset.mul_sum]; congr 1; exact_mod_cast x.2
      _ = (n : ℝ) := by
          rw [← Finset.sum_mul, (isProbDist_uniformSimplexDist hQ n).sum_eq_one, one_mul]
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [eq_div_iff hQ_ne, mul_comm]; exact htot

private lemma sum_lazySimplexMatrix_mul {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (x : SimplexMConvexType Q n) (f : SimplexMConvexType Q n → ℝ) :
    ∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * f z =
      (1 / (2 * (Q : ℝ) ^ 2)) *
        ∑ i : Fin Q, ∑ j : Fin Q, (f (simplexMove x i j) + f x) := by
  simp_rw [lazySimplexMatrix_apply_eq_sum hQ n x, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hterm : ∀ y : SimplexMConvexType Q n,
      (∑ z : SimplexMConvexType Q n, (if y = z then (1 : ℝ) else 0) * f z) = f y := fun y ↦ by
    refine (Finset.sum_eq_single y (fun z _ hzy ↦ by simp [Ne.symm hzy])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)).trans (by simp)
  rw [hterm (simplexMove x i j), hterm x]

private lemma lazySimplexMatrix_coord_sq_drift {Q : ℕ} (hQ : 0 < Q) (n : ℕ) (v₀ : Fin Q)
    (x : SimplexMConvexType Q n) :
    ∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * (z.1 v₀ : ℝ) ^ 2 ≤
      (x.1 v₀ : ℝ) ^ 2 + 1 := by
  let f : SimplexMConvexType Q n → ℝ := fun z ↦ (z.1 v₀ : ℝ) ^ 2 - (x.1 v₀ : ℝ) ^ 2
  have hdiff : (∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * (z.1 v₀ : ℝ) ^ 2) -
      (x.1 v₀ : ℝ) ^ 2 = (1 / (2 * (Q : ℝ) ^ 2)) *
        ∑ i : Fin Q, ∑ j : Fin Q, f (simplexMove x i j) := by
    have hrow := (isStochasticMatrix_lazySimplexMatrix hQ n).row_sum x
    have h1 : (∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * (z.1 v₀ : ℝ) ^ 2) -
        (x.1 v₀ : ℝ) ^ 2 = ∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * f z := by
      have hself : (x.1 v₀ : ℝ) ^ 2 =
          ∑ z : SimplexMConvexType Q n, lazySimplexMatrix Q n x z * (x.1 v₀ : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, hrow, one_mul]
      conv_lhs => rw [hself]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f]; ring
    rw [h1, sum_lazySimplexMatrix_mul hQ n x f]
    simp only [f, sub_self, add_zero]
  have hsum_le : ∑ i : Fin Q, ∑ j : Fin Q, f (simplexMove x i j) ≤ 2 * (Q : ℝ) ^ 2 := by
    by_cases hx0 : x.1 v₀ = 0
    · have hpt : ∀ i j : Fin Q, f (simplexMove x i j) ≤ 1 := fun i j ↦ by
        dsimp only [f]; rw [hx0, Nat.cast_zero, zero_pow two_ne_zero, sub_zero]
        by_cases hxi : 0 < x.1 i
        · have hvi : v₀ ≠ i := fun h ↦ by subst h; omega
          rw [simplexMove_val_of_pos x hxi j v₀]
          simp only [hvi, ↓reduceIte, hx0, zero_add]
          split_ifs <;> norm_num
        · rw [simplexMove_of_eq_zero x (Nat.eq_zero_of_not_pos hxi) j, hx0]; norm_num
      have hle : ∑ i : Fin Q, ∑ j : Fin Q, f (simplexMove x i j) ≤
          ∑ _i : Fin Q, ∑ _j : Fin Q, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
      nlinarith [sq_nonneg (Q : ℝ)]
    · have hx_pos : 0 < x.1 v₀ := Nat.pos_of_ne_zero hx0
      set a : ℝ := (x.1 v₀ : ℝ)
      have ha_nn : 0 ≤ a := Nat.cast_nonneg _
      have hi_eq : ∑ j : Fin Q, f (simplexMove x v₀ j) =
          ((Finset.univ.erase v₀).card : ℝ) * (-2 * a + 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀), simplexMove_self]
        have hf0 : f x = 0 := sub_self _
        rw [hf0, zero_add]
        have hterm : ∀ j ∈ Finset.univ.erase v₀, f (simplexMove x v₀ j) = -2 * a + 1 :=
          fun j hj ↦ by
            have hvj : v₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
            dsimp only [f]
            rw [simplexMove_val_of_pos x hx_pos j v₀]
            simp only [↓reduceIte, hvj, add_zero, Nat.cast_sub hx_pos, Nat.cast_one]
            change (a - 1) ^ 2 - a ^ 2 = -2 * a + 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hi_ne : ∀ i ∈ Finset.univ.erase v₀,
          ∑ j : Fin Q, f (simplexMove x i j) ≤ 2 * a + 1 := fun i hi ↦ by
        have hvi : v₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hrest : ∑ j ∈ Finset.univ.erase v₀, f (simplexMove x i j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hvj : v₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
            dsimp only [f]
            by_cases hxi : 0 < x.1 i
            · rw [simplexMove_val_of_pos x hxi j v₀]; simp [hvi, hvj]
            · rw [simplexMove_of_eq_zero x (Nat.eq_zero_of_not_pos hxi) j, sub_self]
        rw [hrest, add_zero]
        dsimp only [f]
        by_cases hxi : 0 < x.1 i
        · rw [simplexMove_val_of_pos x hxi v₀ v₀]
          simp only [hvi, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          change (a + 1) ^ 2 - a ^ 2 ≤ 2 * a + 1; linarith [show (a + 1) ^ 2 - a ^ 2 = 2 * a + 1
            by ring]
        · rw [simplexMove_of_eq_zero x (Nat.eq_zero_of_not_pos hxi) v₀, sub_self]; linarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀), hi_eq]
      have hsum_er : ∑ i ∈ Finset.univ.erase v₀, ∑ j : Fin Q, f (simplexMove x i j) ≤
          ((Finset.univ.erase v₀).card : ℝ) * (2 * a + 1) := by
        calc ∑ i ∈ Finset.univ.erase v₀, ∑ j : Fin Q, f (simplexMove x i j)
            ≤ ∑ _i ∈ Finset.univ.erase v₀, (2 * a + 1) := Finset.sum_le_sum hi_ne
          _ = ((Finset.univ.erase v₀).card : ℝ) * (2 * a + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.univ.erase v₀).card : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin Q))
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      nlinarith
  have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hbound : (1 / (2 * (Q : ℝ) ^ 2)) * ∑ i : Fin Q, ∑ j : Fin Q, f (simplexMove x i j) ≤ 1 := by
    calc (1 / (2 * (Q : ℝ) ^ 2)) * ∑ i : Fin Q, ∑ j : Fin Q, f (simplexMove x i j)
        ≤ (1 / (2 * (Q : ℝ) ^ 2)) * (2 * (Q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := by field_simp [hQ2_pos.ne']
  linarith

private lemma tvDistVec_ge_sub_sum {S : Type*} [Fintype S] {p u : S → ℝ}
    (hp : ∑ y : S, p y = 1) (hu : ∑ y : S, u y = 1) (A : Finset S) :
    (∑ y ∈ A, u y) - (∑ y ∈ A, p y) ≤ tvDistVec p u := by
  classical
  have hzero : (∑ y ∈ A, (u y - p y)) + (∑ y ∈ Aᶜ, (u y - p y)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hu, hp, sub_self]
  have hcompl : ∑ y ∈ A, (u y - p y) = ∑ y ∈ Aᶜ, (p y - u y) := by
    have hneg : ∑ y ∈ Aᶜ, (p y - u y) = -(∑ y ∈ Aᶜ, (u y - p y)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hA : ∑ y ∈ A, (u y - p y) ≤ ∑ y ∈ A, |p y - u y| :=
    Finset.sum_le_sum fun y _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  have hAc : ∑ y ∈ Aᶜ, (p y - u y) ≤ ∑ y ∈ Aᶜ, |p y - u y| :=
    Finset.sum_le_sum fun y _ ↦ le_abs_self _
  have htot : ∑ y : S, |p y - u y| = (∑ y ∈ A, |p y - u y|) + ∑ y ∈ Aᶜ, |p y - u y| :=
    (Finset.sum_add_sum_compl A _).symm
  rw [tvDistVec_apply, ← Finset.sum_sub_distrib]
  linarith

/-- Quantitative total-variation lower bound for `lazySimplexMatrix Q n` for every fixed $Q \ge 2$
and $n \ge 1$. -/
theorem maxTvDist_lazySimplexMatrix_ge_of_le {Q n : ℕ} (hQ : 2 ≤ Q) (hn : 1 ≤ n) (t : ℕ) :
    1 / (2 * (Q : ℝ)) - 4 * (Q : ℝ) ^ 2 * (t : ℝ) / (n : ℝ) ^ 2 ≤
      (lazySimplexMatrix Q n).maxTvDist (uniformSimplexDist Q n) t := by
  have hQ0 : 0 < Q := by omega
  have : Nonempty (SimplexMConvexType Q n) := simplexMConvexType_nonempty_of_pos hQ0 n
  let v₀ : Fin Q := ⟨0, hQ0⟩
  let v₁ : Fin Q := ⟨1, hQ⟩
  let A : Finset (SimplexMConvexType Q n) :=
    Finset.univ.filter fun x ↦ (n : ℝ) / (2 * (Q : ℝ)) ≤ (x.1 v₀ : ℝ)
  have hπ_prob := isProbDist_uniformSimplexDist hQ0 n
  have hP_stoch := isStochasticMatrix_lazySimplexMatrix hQ0 n
  have hμA : 1 / (2 * (Q : ℝ)) ≤ ∑ x ∈ A, uniformSimplexDist Q n x := by
    have hmean := sum_uniformSimplexDist_coord hQ0 n v₀
    rw [← Finset.sum_add_sum_compl A] at hmean
    have hA_le : ∑ x ∈ A, uniformSimplexDist Q n x * (x.1 v₀ : ℝ) ≤
        (∑ x ∈ A, uniformSimplexDist Q n x) * (n : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_prob.nonneg x)
      exact_mod_cast
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)).trans x.2.le
    have hAc_le : ∑ x ∈ Aᶜ, uniformSimplexDist Q n x * (x.1 v₀ : ℝ) ≤
        (n : ℝ) / (2 * (Q : ℝ)) := by
      calc ∑ x ∈ Aᶜ, uniformSimplexDist Q n x * (x.1 v₀ : ℝ)
          ≤ ∑ x ∈ Aᶜ, uniformSimplexDist Q n x * ((n : ℝ) / (2 * (Q : ℝ))) := by
            refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hπ_prob.nonneg x)
            have hnot : ¬ ((n : ℝ) / (2 * (Q : ℝ)) ≤ (x.1 v₀ : ℝ)) := by
              simpa [A] using Finset.mem_compl.mp hx
            exact le_of_not_ge hnot
        _ = (∑ x ∈ Aᶜ, uniformSimplexDist Q n x) * ((n : ℝ) / (2 * (Q : ℝ))) :=
            (Finset.sum_mul ..).symm
        _ ≤ 1 * ((n : ℝ) / (2 * (Q : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Finset.sum_le_univ_sum_of_nonneg hπ_prob.nonneg).trans_eq hπ_prob.sum_eq_one
        _ = (n : ℝ) / (2 * (Q : ℝ)) := one_mul _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ0
    have hdiff_eq : (n : ℝ) / (Q : ℝ) - (n : ℝ) / (2 * (Q : ℝ)) =
        (1 / (2 * (Q : ℝ))) * (n : ℝ) := by field_simp [hQ_pos.ne']; ring
    nlinarith
  let x₀ : SimplexMConvexType Q n := ⟨Pi.single v₁ n, by simp⟩
  have hx₀_zero : x₀.1 v₀ = 0 := by
    have hne : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
    simp [x₀, hne]
  have hmom : ∀ s : ℕ,
      ∑ y : SimplexMConvexType Q n, ((lazySimplexMatrix Q n) ^ s) x₀ y * (y.1 v₀ : ℝ) ^ 2 ≤
        (s : ℝ) := by
    intro s; induction s with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.cast_zero]
      have h0 : ∑ y : SimplexMConvexType Q n, (if x₀ = y then (1 : ℝ) else 0) * (y.1 v₀ : ℝ) ^ 2 =
          (x₀.1 v₀ : ℝ) ^ 2 :=
        (Finset.sum_eq_single x₀ (fun y _ hy ↦ by simp [Ne.symm hy])
          (fun hx ↦ absurd (Finset.mem_univ x₀) hx)).trans (by simp)
      rw [h0, hx₀_zero]; norm_num
    | succ s ih =>
      have hpow_stoch := hP_stoch.pow s
      calc ∑ y : SimplexMConvexType Q n,
              ((lazySimplexMatrix Q n) ^ (s + 1)) x₀ y * (y.1 v₀ : ℝ) ^ 2
          = ∑ z : SimplexMConvexType Q n, ((lazySimplexMatrix Q n) ^ s) x₀ z *
              ∑ y : SimplexMConvexType Q n, lazySimplexMatrix Q n z y * (y.1 v₀ : ℝ) ^ 2 := by
            simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ ∑ z : SimplexMConvexType Q n, ((lazySimplexMatrix Q n) ^ s) x₀ z *
              ((z.1 v₀ : ℝ) ^ 2 + 1) :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (lazySimplexMatrix_coord_sq_drift hQ0 n v₀ z)
                (hpow_stoch.nonneg x₀ z)
        _ = (∑ z : SimplexMConvexType Q n,
              ((lazySimplexMatrix Q n) ^ s) x₀ z * (z.1 v₀ : ℝ) ^ 2) +
            ∑ z : SimplexMConvexType Q n, ((lazySimplexMatrix Q n) ^ s) x₀ z := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        _ ≤ (s : ℝ) + 1 := by rw [hpow_stoch.row_sum x₀]; linarith
        _ = ((s + 1 : ℕ) : ℝ) := by push_cast; ring
  have hPt_stoch := hP_stoch.pow t
  have hpA : ∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y ≤
      4 * (Q : ℝ) ^ 2 * (t : ℝ) / (n : ℝ) ^ 2 := by
    have hmarkov : ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 *
        (∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y) ≤ (t : ℝ) := by
      calc ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 * (∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y)
          = ∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y * ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y * (y.1 v₀ : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
              (hPt_stoch.nonneg x₀ y)
            exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hy).2 2
        _ ≤ ∑ y : SimplexMConvexType Q n, ((lazySimplexMatrix Q n) ^ t) x₀ y * (y.1 v₀ : ℝ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun y ↦
              mul_nonneg (hPt_stoch.nonneg x₀ y) (sq_nonneg _)
        _ ≤ (t : ℝ) := hmom t
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ0
    have hsq_pos : (0 : ℝ) < ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 := by positivity
    have hdiv : ∑ y ∈ A, ((lazySimplexMatrix Q n) ^ t) x₀ y ≤
        (t : ℝ) / ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 := (le_div_iff₀' hsq_pos).mpr hmarkov
    refine hdiv.trans_eq ?_
    field_simp [hn_pos.ne', hQ_pos.ne']; ring
  have htv : 1 / (2 * (Q : ℝ)) - 4 * (Q : ℝ) ^ 2 * (t : ℝ) / (n : ℝ) ^ 2 ≤
      tvDistVec (((lazySimplexMatrix Q n) ^ t) x₀) (uniformSimplexDist Q n) := by
    have hsub := tvDistVec_ge_sub_sum (hPt_stoch.row_sum x₀) hπ_prob.sum_eq_one A
    linarith
  rw [Matrix.maxTvDist_eq_sup']
  exact htv.trans (Finset.le_sup'
    (f := fun x : SimplexMConvexType Q n ↦
      tvDistVec (((lazySimplexMatrix Q n) ^ t) x) (uniformSimplexDist Q n))
    (Finset.mem_univ x₀))

/-- Matching quadratic mixing-time lower bound $T^{\mathrm{mix}}(\varepsilon) \ge c n^2$ for every
fixed $Q \ge 2$ and $\varepsilon \in (0, 1 / (2 Q))$. -/
theorem mixingTime_lazySimplexMatrix_ge_sq (Q : ℕ) (hQ : 2 ≤ Q) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < 1 / (2 * (Q : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ 2 ≤ ((lazySimplexMatrix Q n).mixingTime (uniformSimplexDist Q n) ε : ℝ) := by
  have hQ0 : 0 < Q := by omega
  have hsub_pos : 0 < 1 / (2 * (Q : ℝ)) - ε := sub_pos.mpr hε
  set c : ℝ := (1 / (2 * (Q : ℝ)) - ε) / (4 * (Q : ℝ) ^ 2)
  refine ⟨c, by positivity, fun n hn ↦ ?_⟩
  set m : ℕ := (lazySimplexMatrix Q n).mixingTime (uniformSimplexDist Q n) ε
  have hm_le : (lazySimplexMatrix Q n).maxTvDist (uniformSimplexDist Q n) m ≤ ε :=
    (isPrimitive_lazySimplexMatrix hQ0 n).maxTvDist_mixingTime_le
      (isStochasticMatrix_lazySimplexMatrix hQ0 n)
      (isStationaryMeasure_lazySimplexMatrix hQ0 n)
      (isProbDist_uniformSimplexDist hQ0 n) hε0
  have hge := maxTvDist_lazySimplexMatrix_ge_of_le hQ hn m
  have hbound : 1 / (2 * (Q : ℝ)) - ε ≤ 4 * (Q : ℝ) ^ 2 * (m : ℝ) / (n : ℝ) ^ 2 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hQ2_pos : (0 : ℝ) < 4 * (Q : ℝ) ^ 2 := by positivity
  have hmul : (1 / (2 * (Q : ℝ)) - ε) * (n : ℝ) ^ 2 ≤ 4 * (Q : ℝ) ^ 2 * (m : ℝ) :=
    (le_div_iff₀ hn2_pos).mp hbound
  have hrew : c * (n : ℝ) ^ 2 = (1 / (2 * (Q : ℝ)) - ε) * (n : ℝ) ^ 2 / (4 * (Q : ℝ) ^ 2) := by
    dsimp only [c]; ring
  rw [hrew, div_le_iff₀ hQ2_pos]; linarith

end Papers.arxiv_2502_06071
