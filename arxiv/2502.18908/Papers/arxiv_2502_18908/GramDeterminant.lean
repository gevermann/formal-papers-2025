module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Hicham Zoubeir,
   "Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors
   with respect to a special class of Hilbert space probability measures", arXiv:2502.18908
   (dated 2025-10-05), https://arxiv.org/abs/2502.18908.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Shift Criterion and Gram Determinant Ratio Formula

Formalizes the algebraic and Euclidean prerequisites for the almost sure linear independence theorem
of El Idrissi and Zoubeir (`arXiv:2502.18908`):

1. **Christensen–Hasannasab shift criterion** (Proposition 1.1): if a sequence `(e n)` in a vector
   space over a division ring has infinite-dimensional span and admits a linear shift map sending
   `e n` to `e (n + 1)`, then `(e n)` is linearly independent.
2. **Successive Gram determinant formula** (Appendix A): for any `k : ℕ` and vectors
   `v : Fin (k + 1) → H` in a real inner product space,
   $$\det \mathrm{Gram}(v_0, \dots, v_k)
     = \det \mathrm{Gram}(v_0, \dots, v_{k-1}) \cdot d(v_k, \mathrm{span}(v_0, \dots, v_{k-1}))^2,$$
   proved uniformly for all `k` (including `k = 0`) and without assuming linear independence.
3. **Positivity, vanishing, and continuity of Gram determinants** on finite tuples in `H`.

## Main declarations

- `Papers.arxiv_2502_18908.christensen_hasannasab_linearIndependent`: Christensen–Hasannasab
  shift criterion (Proposition 1.1).
- `Papers.arxiv_2502_18908.det_gram_eq_mul_infDist_sq`: successive Gram determinant ratio
  identity (Appendix A).
- `Papers.arxiv_2502_18908.det_gram_fin_one`: base case `det (gram ℝ v) = ‖v 0‖ ^ 2`.
- `Papers.arxiv_2502_18908.det_gram_nonneg`: nonnegativity of real Gram determinants.
- `Papers.arxiv_2502_18908.det_gram_pos_iff_linearIndependent`: positivity equivalence for real
  Gram determinants.
- `Papers.arxiv_2502_18908.det_gram_eq_zero_iff_not_linearIndependent`: vanishing equivalence.
- `Papers.arxiv_2502_18908.det_gram_eq_zero_iff_exists_infDist_zero`: recursive vanishing
  decomposition via `Metric.infDist`.
- `Papers.arxiv_2502_18908.infDist_span_eq_zero_iff_mem`: characterization of zero distance to a
  finite-family span.
- `Papers.arxiv_2502_18908.continuous_gram` and `Papers.arxiv_2502_18908.continuous_det_gram`:
  continuity of Gram maps on `n → H`.
-/

namespace Papers.arxiv_2502_18908

public section

section ShiftCriterion

open Submodule

/-- **Christensen–Hasannasab criterion** (Proposition 1.1 of `arXiv:2502.18908`): a sequence
`e : ℕ → E` whose span is infinite-dimensional over a division ring `K` and which admits a
`K`-linear shift operator `T : span K (Set.range e) →ₗ[K] E` satisfying `T (e n) = e (n + 1)`
for all `n` is linearly independent. -/
theorem christensen_hasannasab_linearIndependent {K E : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] {e : ℕ → E}
    (hT : ∃ T : Submodule.span K (Set.range e) →ₗ[K] E,
      ∀ n : ℕ, T ⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩ = e (n + 1))
    (hdim : ¬ FiniteDimensional K (Submodule.span K (Set.range e))) :
    LinearIndependent K e := by
  obtain ⟨T, hTe⟩ := hT
  by_contra hdep
  rw [linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc0, hne⟩ := hdep
  have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let N : ℕ := c.support.max' hsupp
  have hcN : c N ≠ 0 := Finsupp.mem_support_iff.mp (c.support.max'_mem hsupp)
  let spanE : Submodule K E := Submodule.span K (Set.range e)
  let W : Submodule K E := Submodule.span K (e '' {i : ℕ | i < N})
  have heN_mem : e N ∈ W := by
    have hsum : (c N) • e N + ∑ i ∈ c.support.erase N, c i • e i = 0 := by
      have hadd := Finset.add_sum_erase c.support (fun i ↦ c i • e i) (c.support.max'_mem hsupp)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc0
      exact hadd.trans hc0
    have heN_eq : e N = (- (c N)⁻¹) • ∑ i ∈ c.support.erase N, c i • e i := by
      have h1 : (c N) • e N = - ∑ i ∈ c.support.erase N, c i • e i :=
        eq_neg_of_add_eq_zero_left hsum
      calc e N = (c N)⁻¹ • ((c N) • e N) := by rw [inv_smul_smul₀ hcN]
        _ = (c N)⁻¹ • (- ∑ i ∈ c.support.erase N, c i • e i) := by rw [h1]
        _ = (- (c N)⁻¹) • ∑ i ∈ c.support.erase N, c i • e i := by rw [smul_neg, neg_smul]
    rw [heN_eq]
    refine W.smul_mem _ (W.sum_mem fun i hi ↦ W.smul_mem _ ?_)
    have hi_lt : i < N := lt_of_le_of_ne
      (Finset.le_max' c.support i (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi)
    exact Submodule.subset_span ⟨i, hi_lt, rfl⟩
  let W₀ : Submodule K spanE := Submodule.span K
    ((fun i : ℕ ↦ (⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ : spanE)) '' {i : ℕ | i < N})
  have hW₀_map : W₀.map spanE.subtype = W := by
    simp [W₀, W, Submodule.map_span, Set.image_image]
  have hW₀_le : W₀ ≤ W.comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    change T ⟨e i, _⟩ ∈ W
    rw [hTe i]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
    · exact Submodule.subset_span ⟨i + 1, hlt, rfl⟩
    · rw [← Nat.succ_eq_add_one, heq]; exact heN_mem
  have he_mem : ∀ n : ℕ, e n ∈ W := by
    intro n
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos N with hN0 | hpos
      · rw [← hN0]; exact heN_mem
      · exact Submodule.subset_span ⟨0, hpos, rfl⟩
    | succ n ihn =>
      have hn : (⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩ : spanE) ∈ W₀ := by
        rw [← hW₀_map, Submodule.mem_map] at ihn
        rcases ihn with ⟨y, hy, hy_eq⟩
        have hy' : y = ⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩ := Subtype.ext hy_eq
        exact hy' ▸ hy
      rw [← hTe n]
      exact hW₀_le hn
  have hle : spanE ≤ W := Submodule.span_le.mpr (Set.range_subset_iff.mpr he_mem)
  have hfinW : FiniteDimensional K W :=
    FiniteDimensional.span_of_finite K ((Set.finite_lt_nat N).image e)
  exact hdim (FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle))

end ShiftCriterion

section GramRatio

open Matrix
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Successive Gram determinant formula** (Appendix A of `arXiv:2502.18908`):
for any `k : ℕ` and any tuple `v : Fin (k + 1) → H` in a real inner product space,
`(gram ℝ v).det = (gram ℝ (Fin.init v)).det * infDist (v (Fin.last k)) (span ℝ ...) ^ 2`.
Holds unconditionally for all `k` (including `k = 0`) and without assuming linear independence. -/
theorem det_gram_eq_mul_infDist_sq {k : ℕ} (v : Fin (k + 1) → H) :
    (gram ℝ v).det =
      (gram ℝ (Fin.init v)).det *
        Metric.infDist (v (Fin.last k))
          (Submodule.span ℝ (Set.range (Fin.init v)) : Set H) ^ 2 := by
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range (Fin.init v))
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcomp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let p : H := W.starProjection (v (Fin.last k))
  let v' : H := v (Fin.last k) - p
  let w : Fin (k + 1) → H := Fin.snoc (Fin.init v) v'
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (W.starProjection_apply_mem (v (Fin.last k)))
  let colLast : Fin (k + 1) → ℝ := Fin.snoc (-c) 1
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦ if j = Fin.last k then colLast i else if i = j then 1 else 0
  have hM_tri : M.IsUpperTriangular := by
    intro i j hij
    have hj_lt : j < i := hij
    have hj_ne : j ≠ Fin.last k := fun hj ↦ not_lt.mpr (Fin.le_last i) (hj ▸ hj_lt)
    simp [M, hj_ne, hj_lt.ne']
  have hM_det : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hM_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = Fin.last k
    · subst hi; simp [M, colLast]
    · simp [M, hi]
  have hw_col : ∀ j : Fin (k + 1), w j = ∑ a : Fin (k + 1), M a j • v a := by
    refine Fin.lastCases ?_ ?_
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∀ a : Fin k, M (Fin.castSucc a) (Fin.last k) = -c a := fun a ↦ by
        simp [M, colLast]
      have hlast : M (Fin.last k) (Fin.last k) = 1 := by simp [M, colLast]
      simp_rw [hcast, hlast, neg_smul, Finset.sum_neg_distrib, one_smul]
      have hc' : ∑ x : Fin k, c x • v x.castSucc = p := by simpa [Fin.init] using hc
      simp [w, v', hc', neg_add_eq_sub]
    · intro j
      have hj_ne : Fin.castSucc j ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
      have hsum : ∑ a : Fin (k + 1), M a (Fin.castSucc j) • v a = v (Fin.castSucc j) := by
        rw [Finset.sum_eq_single (Fin.castSucc j)]
        · simp [M, hj_ne]
        · intro a _ ha
          simp [M, hj_ne, ha]
        · simp
      rw [hsum]
      exact Fin.snoc_castSucc _ _ _
  have hgram_eq : gram ℝ w = Mᵀ * gram ℝ v * M := by
    ext i j
    calc (gram ℝ w) i j = ⟪w i, w j⟫_ℝ := rfl
      _ = ⟪∑ a, M a i • v a, ∑ b, M b j • v b⟫_ℝ := by rw [hw_col i, hw_col j]
      _ = ∑ b, M b j * ∑ a, M a i * ⟪v a, v b⟫_ℝ := by
          simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      _ = (Mᵀ * gram ℝ v * M) i j := by
          simp [Matrix.mul_apply, gram_apply, Finset.sum_mul, mul_comm]
  have hdet_vw : (gram ℝ v).det = (gram ℝ w).det := by
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det, one_mul, mul_one]
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hortho : ∀ i : Fin k, ⟪Fin.init v i, v'⟫_ℝ = 0 := by
    intro i
    rw [inner_eq_zero_symm]
    exact W.starProjection_inner_eq_zero _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hk : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (Nat.add_zero k)
  have hcast_eq : ∀ i : Fin k, Fin.castAdd 1 i = Fin.castSucc i := fun _ ↦ rfl
  have hblock : (gram ℝ w).submatrix e e =
      Matrix.fromBlocks (gram ℝ (Fin.init v)) 0 0 (Matrix.of fun _ _ : Fin 1 ↦ ‖v'‖ ^ 2) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [e, w, finSumFinEquiv, hcast_eq, Fin.snoc_castSucc]
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simpa [e, w, finSumFinEquiv, hcast_eq, hk, Fin.snoc_castSucc, Fin.snoc_last] using hortho i
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simpa [e, w, finSumFinEquiv, hcast_eq, hk, Fin.snoc_castSucc, Fin.snoc_last,
        inner_eq_zero_symm] using hortho j
    · have hi0 : i = 0 := Fin.eq_zero i
      have hj0 : j = 0 := Fin.eq_zero j
      subst hi0 hj0
      simp [e, w, finSumFinEquiv, hk, Fin.snoc_last]
  have hnorm_v' : ‖v'‖ = Metric.infDist (v (Fin.last k)) (W : Set H) := by
    rw [← dist_eq_norm, W.dist_starProjection_eq_infDist]
  rw [hdet_vw, ← Matrix.det_submatrix_equiv_self e (gram ℝ w), hblock,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, Matrix.of_apply, hnorm_v']

/-- For a singleton tuple `v : Fin 1 → H`, the Gram determinant equals `‖v 0‖ ^ 2`. -/
theorem det_gram_fin_one (v : Fin 1 → H) : (gram ℝ v).det = ‖v 0‖ ^ 2 := by
  rw [Matrix.det_fin_one, gram_apply, real_inner_self_eq_norm_sq]

/-- Real Gram determinants are always nonnegative. -/
theorem det_gram_nonneg {n : Type*} [Fintype n] [DecidableEq n] (v : n → H) :
    0 ≤ (gram ℝ v).det :=
  (posSemidef_gram ℝ v).det_nonneg

/-- A real Gram determinant is strictly positive if and only if the vectors are linearly
independent. -/
theorem det_gram_pos_iff_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → H) : 0 < (gram ℝ v).det ↔ LinearIndependent ℝ v := by
  rw [lt_iff_le_and_ne, and_iff_right (det_gram_nonneg v), ne_comm,
    det_gram_ne_zero_iff_linearIndependent]

/-- A real Gram determinant vanishes if and only if the vectors are linearly dependent. -/
theorem det_gram_eq_zero_iff_not_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → H) : (gram ℝ v).det = 0 ↔ ¬ LinearIndependent ℝ v := by
  rw [← not_iff_not, not_not, ← ne_eq, det_gram_ne_zero_iff_linearIndependent]

/-- Zero distance from `x` to the finite-dimensional span of a finite family `u` is equivalent
to membership `x ∈ Submodule.span ℝ (Set.range u)`. -/
theorem infDist_span_eq_zero_iff_mem {n : Type*} [Finite n] (u : n → H) (x : H) :
    Metric.infDist x (Submodule.span ℝ (Set.range u) : Set H) = 0 ↔
      x ∈ Submodule.span ℝ (Set.range u) := by
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  have hclosed : IsClosed (Submodule.span ℝ (Set.range u) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  simpa using (hclosed.mem_iff_infDist_zero (Submodule.span ℝ (Set.range u)).nonempty).symm

/-- By Appendix A, `(gram ℝ v).det = 0` for `v : Fin (k + 1) → H` if and only if either
`(gram ℝ (Fin.init v)).det = 0` or
`infDist (v (Fin.last k)) (span ℝ (range (Fin.init v))) = 0`. -/
theorem det_gram_eq_zero_iff_exists_infDist_zero {k : ℕ} (v : Fin (k + 1) → H) :
    (gram ℝ v).det = 0 ↔
      (gram ℝ (Fin.init v)).det = 0 ∨
        Metric.infDist (v (Fin.last k))
          (Submodule.span ℝ (Set.range (Fin.init v)) : Set H) = 0 := by
  rw [det_gram_eq_mul_infDist_sq, mul_eq_zero, sq_eq_zero_iff]

/-- Continuity of the Gram matrix map `v ↦ gram ℝ v` on `n → H`. -/
theorem continuous_gram {n : Type*} : Continuous (gram ℝ : (n → H) → Matrix n n ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  simpa [gram_apply] using Continuous.inner (continuous_apply i) (continuous_apply j)

/-- Continuity of the Gram determinant `v ↦ (gram ℝ v).det` on `n → H` for finite `n`. -/
theorem continuous_det_gram {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun v : n → H ↦ (gram ℝ v).det :=
  (continuous_gram (H := H) (n := n)).matrix_det

end GramRatio

end

end Papers.arxiv_2502_18908
