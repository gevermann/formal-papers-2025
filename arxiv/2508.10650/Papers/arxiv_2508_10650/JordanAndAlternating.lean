module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_10650.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.InnerProductSpace.AlternatingProjection

/-!
# Nonnormal Jordan Blocks and Noncommuting Alternating Projections

Formalization of the nonnormal and noncommuting operator phenomena in Section 3 (`Jordan blocks at
λ = 1` and `Alternating noncommuting projections need not stabilize`) of Alpay and Kilictas (*The
$\Phi$-Process: Operator--Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
Quantitative Application to Sensory Depletion*, `arXiv:2508.10650`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2508_10650.jordanBlockCLM`: $k \times k$ upper Jordan block at $\mu$ as a
  bounded linear operator on `EuclideanSpace 𝕜 (Fin k)`.
- `Papers.arxiv_2508_10650.jordanBlockCLM_pow_apply`,
  `Papers.arxiv_2508_10650.jordanBlockCLM_one_pow_apply_single`,
  `Papers.arxiv_2508_10650.norm_jordanBlockCLM_one_pow_ge`,
  `Papers.arxiv_2508_10650.tendsto_norm_jordanBlockCLM_one_pow`,
  `Papers.arxiv_2508_10650.norm_jordanBlockCLM_one_pow_le`,
  `Papers.arxiv_2508_10650.not_hasOmegaLimit_jordanBlockCLM_one`,
  `Papers.arxiv_2508_10650.jordanBlockCLM_one_fin_one`: $O(n^{k-1})$ upper bound, $\Omega(n)$
  operator-norm divergence, and failure of strong stage-$\omega$ stabilization for $k \ge 2$ (with
  the $k = 1$ identity base case).
- `Papers.arxiv_2508_10650.counterexample_orthogonal_alternating_converges`: refutation of
  the literal Section 3 orthogonal-projection claim via von Neumann's alternating projection
  theorem on $\mathbb{R}^3$.
- `Papers.arxiv_2508_10650.isIdempotentElem_of_tendsto_pow`: general proof that any strong limit
  of powers $M^n$ of a bounded operator is idempotent.
- `Papers.arxiv_2508_10650.obliqueAlternatingDivergentWitness`,
  `Papers.arxiv_2508_10650.obliqueAlternatingNonSymmetricWitness`: repaired oblique-projection
  witnesses showing strong divergence and convergence to a non-orthogonal idempotent.

## Source correspondence

- `Jordan blocks at \lambda = 1` (Section 3): `jordanBlockCLM`, `jordanBlockCLM_def`,
  `jordanBlockCLM_pow_apply`, `jordanBlockCLM_one_pow_apply_single`,
  `norm_jordanBlockCLM_one_pow_ge`, `tendsto_norm_jordanBlockCLM_one_pow`,
  `norm_jordanBlockCLM_one_pow_le`, `not_hasOmegaLimit_jordanBlockCLM_one`,
  `jordanBlockCLM_one_fin_one`.
- `Alternating noncommuting projections need not stabilize` (Section 3):
  `counterexample_orthogonal_alternating_converges`, `isIdempotentElem_of_tendsto_pow`,
  `obliqueAlternatingDivergentWitness`, `obliqueAlternatingNonSymmetricWitness`.

## Formalization Notes

- In Section 3 (`Alternating noncommuting projections need not stabilize`, `arXiv:2508.10650v1`),
  the literal statement and $\mathbb{R}^m$ proof fail for orthogonal projections: by von Neumann's
  alternating projection theorem, $(Q P)^n x \to P_{\mathrm{Ran}(P)\cap\mathrm{Ran}(Q)} x$
  strongly for every pair of orthogonal projections, and the limit is always an orthogonal
  projection (`counterexample_orthogonal_alternating_converges`); moreover, any strong limit of
  powers $M^n$ of a bounded operator is idempotent (`isIdempotentElem_of_tendsto_pow`). For
  oblique idempotent projections ($P^2 = P$, $Q^2 = Q$), both strong divergence and convergence
  to a non-orthogonal idempotent occur (`obliqueAlternatingDivergentWitness`,
  `obliqueAlternatingNonSymmetricWitness`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section JordanAndAlternating

open Filter Matrix
open scoped InnerProductSpace Topology

section JordanBlocks

/-- Upper Jordan block `Matrix.upperJordanBlock k μ` realized as a bounded linear operator on
`EuclideanSpace 𝕜 (Fin k)`. -/
noncomputable def jordanBlockCLM (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (μ : 𝕜) :
    EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
  Matrix.toEuclideanCLM (n := Fin k) (𝕜 := 𝕜) (Matrix.upperJordanBlock k μ)

/-- Explicit unfolding of `jordanBlockCLM`. -/
theorem jordanBlockCLM_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (μ : 𝕜) :
    jordanBlockCLM 𝕜 k μ =
      Matrix.toEuclideanCLM (n := Fin k) (𝕜 := 𝕜) (Matrix.upperJordanBlock k μ) :=
  rfl

/-- Exact binomial coordinate formula for powers of `jordanBlockCLM`. -/
theorem jordanBlockCLM_pow_apply (𝕜 : Type*) [RCLike 𝕜] (k n : ℕ) (μ : 𝕜)
    (x : EuclideanSpace 𝕜 (Fin k)) (i : Fin k) :
    ((jordanBlockCLM 𝕜 k μ ^ n) x) i =
      ∑ j : Fin k, (if (i : ℕ) ≤ j then
        (n.choose ((j : ℕ) - i) : 𝕜) * μ ^ (n - ((j : ℕ) - i)) else 0) * x j := by
  rw [jordanBlockCLM_def, ← map_pow (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := 𝕜)) _ n,
    Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.upperJordanBlock_pow_apply]

/-- For $k \ge 2$ and $\mu = 1$, applying `(jordanBlockCLM 𝕜 k 1) ^ n` to the last basis vector
`e_{k-1}` yields coefficient `n` in coordinate `k - 2`. -/
theorem jordanBlockCLM_one_pow_apply_single (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (hk : 2 ≤ k)
    (n : ℕ) :
    ((jordanBlockCLM 𝕜 k 1 ^ n) (EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜)))
        ⟨k - 2, by omega⟩ =
      (n : 𝕜) := by
  rw [jordanBlockCLM_pow_apply, Finset.sum_eq_single ⟨k - 1, by omega⟩]
  · have hle : k - 2 ≤ k - 1 := by omega
    have hdiff : k - 1 - (k - 2) = 1 := by omega
    simp [hle, hdiff]
  · intro j _ hj
    simp [hj]
  · simp

/-- Operator norm lower bound `‖jordanBlockCLM 𝕜 k 1 ^ n‖ ≥ n` for $k \ge 2$. -/
theorem norm_jordanBlockCLM_one_pow_ge (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (n : ℝ) ≤ ‖jordanBlockCLM 𝕜 k 1 ^ n‖ := by
  let e : EuclideanSpace 𝕜 (Fin k) := EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜)
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hcoord : (n : ℝ) = ‖((jordanBlockCLM 𝕜 k 1 ^ n) e) ⟨k - 2, by omega⟩‖ := by
    rw [jordanBlockCLM_one_pow_apply_single 𝕜 hk n, RCLike.norm_natCast]
  calc (n : ℝ)
      = ‖((jordanBlockCLM 𝕜 k 1 ^ n) e) ⟨k - 2, by omega⟩‖ := hcoord
    _ ≤ ‖(jordanBlockCLM 𝕜 k 1 ^ n) e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖jordanBlockCLM 𝕜 k 1 ^ n‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
    _ = ‖jordanBlockCLM 𝕜 k 1 ^ n‖ := by rw [he_norm, mul_one]

/-- Operator norm divergence of Jordan blocks at $\lambda = 1$ for $k \ge 2$. -/
theorem tendsto_norm_jordanBlockCLM_one_pow (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ‖jordanBlockCLM 𝕜 k 1 ^ n‖) atTop atTop :=
  tendsto_atTop_mono (norm_jordanBlockCLM_one_pow_ge 𝕜 hk) tendsto_natCast_atTop_atTop

/-- Polynomial upper bound $O(n^{k-1})$ for the operator norm of `(jordanBlockCLM 𝕜 k 1) ^ n`. -/
theorem norm_jordanBlockCLM_one_pow_le (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    ‖jordanBlockCLM 𝕜 k 1 ^ n‖ ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hentry : ∀ i j : Fin k,
      ‖if (i : ℕ) ≤ j then ((n.choose ((j : ℕ) - i) : 𝕜) * (1 : 𝕜) ^ (n - ((j : ℕ) - i)))
        else 0‖ ≤ (n : ℝ) ^ (k - 1) := fun i j ↦ by
    split_ifs with hij
    · rw [one_pow, mul_one, RCLike.norm_natCast]
      have hch : (n.choose ((j : ℕ) - i) : ℝ) ≤ (n : ℝ) ^ ((j : ℕ) - i) := by
        exact_mod_cast Nat.choose_le_pow n ((j : ℕ) - i)
      refine hch.trans (pow_le_pow_right₀ (by exact_mod_cast hn) ?_)
      have hj : (j : ℕ) < k := j.isLt
      omega
    · rw [norm_zero]
      positivity
  have hcoord : ∀ i : Fin k, ‖((jordanBlockCLM 𝕜 k 1 ^ n) x) i‖ ≤
      (k : ℝ) * (n : ℝ) ^ (k - 1) * ‖x‖ := fun i ↦ by
    rw [jordanBlockCLM_pow_apply]
    calc ‖∑ j : Fin k, (if (i : ℕ) ≤ j then
          (n.choose ((j : ℕ) - i) : 𝕜) * (1 : 𝕜) ^ (n - ((j : ℕ) - i)) else 0) * x j‖
        ≤ ∑ j : Fin k, ‖(if (i : ℕ) ≤ j then
          (n.choose ((j : ℕ) - i) : 𝕜) * (1 : 𝕜) ^ (n - ((j : ℕ) - i)) else 0) * x j‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j : Fin k, (n : ℝ) ^ (k - 1) * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hentry i j) (PiLp.norm_apply_le x j) (norm_nonneg _) (by positivity)
      _ = (k : ℝ) * (n : ℝ) ^ (k - 1) * ‖x‖ := by simp [mul_assoc]
  let B : ℝ := (k : ℝ) * (n : ℝ) ^ (k - 1) * ‖x‖
  have hB : 0 ≤ B := by positivity
  have hpi : ‖(jordanBlockCLM 𝕜 k 1 ^ n) x‖ ≤
      ‖WithLp.toLp (2 : ENNReal) (Function.const (Fin k) B)‖ :=
    PiLp.norm_mono fun i ↦ by
      change ‖((jordanBlockCLM 𝕜 k 1 ^ n) x) i‖ ≤ ‖B‖
      rw [Real.norm_of_nonneg hB]
      exact hcoord i
  have hconst :
      ‖WithLp.toLp (2 : ENNReal) (Function.const (Fin k) B)‖ ≤ (k : ℝ) * B := by
    rw [PiLp.norm_toLp_const (by norm_num), Fintype.card_fin, Real.norm_of_nonneg hB]
    have hpow_le : (k : ℝ) ^ (1 / (2 : ENNReal)).toReal ≤ (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · norm_num
      · have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        have hexp : (1 / (2 : ENNReal)).toReal = (1 / 2 : ℝ) := by norm_num
        rw [hexp]
        calc (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1k (by norm_num)
          _ = k := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right hpow_le hB
  exact hpi.trans (hconst.trans_eq (by dsimp only [B]; ring))

/-- A $k \times k$ Jordan block at $\lambda = 1$ with $k \ge 2$ fails strong stabilization at stage
$\omega$ on `e_{k-1}`. -/
theorem not_hasOmegaLimit_jordanBlockCLM_one (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasOmegaLimit (fun x ↦ jordanBlockCLM 𝕜 k 1 x)
      (EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜)) := by
  rintro ⟨L, hL⟩
  have hnorm := hL.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 zero_lt_one
  let n : ℕ := max N (Nat.ceil (‖L‖ + 2))
  have hdist := hN n (le_max_left N _)
  have hpow : ∀ m : ℕ, (fun x ↦ jordanBlockCLM 𝕜 k 1 x)^[m]
      (EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜)) =
      (jordanBlockCLM 𝕜 k 1 ^ m) (EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
  rw [hpow n] at hdist
  have hge : (n : ℝ) ≤ ‖(jordanBlockCLM 𝕜 k 1 ^ n)
      (EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : 𝕜))‖ := by
    rw [← RCLike.norm_natCast (K := 𝕜) n,
      ← jordanBlockCLM_one_pow_apply_single 𝕜 hk n]
    exact PiLp.norm_apply_le _ _
  have hceil : ‖L‖ + 2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right N _))
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Base case $k = 1$: the $1 \times 1$ Jordan block at $\lambda = 1$ equals the identity operator
and stabilizes immediately at stage $0$. -/
theorem jordanBlockCLM_one_fin_one (𝕜 : Type*) [RCLike 𝕜] :
    jordanBlockCLM 𝕜 1 1 = 1 := by
  ext x i
  fin_cases i
  rw [jordanBlockCLM_def, Matrix.toEuclideanCLM_apply_apply]
  simp

end JordanBlocks

section AlternatingProjectionsAndErrata

private noncomputable def subA : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0]}

private noncomputable def subB : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {!₂[(3 / 5 : ℝ), 0, 4 / 5], !₂[0, 1, 0]}

private instance instSubAHop : subA.HasOrthogonalProjection :=
  have : FiniteDimensional ℝ ↥subA := inferInstance
  Submodule.HasOrthogonalProjection.ofCompleteSpace subA

private instance instSubBHop : subB.HasOrthogonalProjection :=
  have : FiniteDimensional ℝ ↥subB := inferInstance
  Submodule.HasOrthogonalProjection.ofCompleteSpace subB

private lemma subA_inf_subB : subA ⊓ subB = Submodule.span ℝ {!₂[(0 : ℝ), 1, 0]} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩))
  rintro x ⟨hxA, hxB⟩
  change x ∈ Submodule.span ℝ {!₂[(1 : ℝ), 0, 0], !₂[0, 1, 0]} at hxA
  change x ∈ Submodule.span ℝ {!₂[(3 / 5 : ℝ), 0, 4 / 5], !₂[0, 1, 0]} at hxB
  rw [Submodule.mem_span_pair] at hxA hxB
  rcases hxA with ⟨a, b, rfl⟩
  rcases hxB with ⟨c, d, hcd⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcd
  norm_num at h2
  have hc : c = 0 := by linarith
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hcd
  norm_num [hc] at h0
  have heq : a • !₂[(1 : ℝ), 0, 0] + b • !₂[0, 1, 0] = b • !₂[0, 1, 0] := by
    simp [h0]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private instance instSubAInfBHop : (subA ⊓ subB).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_inf subA subB

/-- Counterexample for orthogonal projections showing that noncommuting alternating projections
still converge strongly: on $\mathbb{R}^3$, let $P$ and $Q$ be the orthogonal projections onto
$A = \mathrm{span}\{e_0, e_1\}$ and $B = \mathrm{span}\{\tfrac{3}{5}e_0 + \tfrac{4}{5}e_2, e_1\}$.
Then $A \cap B = \mathrm{span}\{e_1\} \ne \{0\}$, $P$ and $Q$ do not commute, and $(QP)^2 \ne QP$,
yet $(QP)^n x \to P_{A \cap B} x$ strongly for every $x$, and the limit $P_{A \cap B}$ is an
orthogonal projection. -/
theorem counterexample_orthogonal_alternating_converges :
    ∃ (A B : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (_ : A.HasOrthogonalProjection) (_ : B.HasOrthogonalProjection)
      (_ : (A ⊓ B).HasOrthogonalProjection),
      A ⊓ B ≠ ⊥ ∧
      B.starProjection * A.starProjection ≠ A.starProjection * B.starProjection ∧
      ¬ IsIdempotentElem (B.starProjection * A.starProjection) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun n : ℕ ↦ ((B.starProjection * A.starProjection) ^ n) x)
          atTop (𝓝 ((A ⊓ B).starProjection x))) ∧
      IsIdempotentElem (A ⊓ B).starProjection ∧
      ((A ⊓ B).starProjection : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetric := by
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := subA.starProjection
  let Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := subB.starProjection
  have hPe0 : P !₂[(1 : ℝ), 0, 0] = !₂[(1 : ℝ), 0, 0] :=
    subA.starProjection_eq_self_iff.mpr (Submodule.subset_span (by simp))
  have hQe0 : Q !₂[(1 : ℝ), 0, 0] = (3 / 5 : ℝ) • !₂[(3 / 5 : ℝ), 0, 4 / 5] := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [subB, Submodule.mem_span_pair] at hu
    rcases hu with ⟨a, b, rfl⟩
    rw [inner_sub_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hPe2 : P !₂[(0 : ℝ), 0, 1] = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    intro u hu
    rw [subA, Submodule.mem_span_pair] at hu
    rcases hu with ⟨a, b, rfl⟩
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hP_q : P !₂[(3 / 5 : ℝ), 0, 4 / 5] = !₂[(3 / 5 : ℝ), 0, 0] := by
    have hsplit : !₂[(3 / 5 : ℝ), 0, 4 / 5] =
        (3 / 5 : ℝ) • !₂[(1 : ℝ), 0, 0] + (4 / 5 : ℝ) • !₂[(0 : ℝ), 0, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [hsplit, map_add, map_smul, map_smul, hPe0, hPe2, smul_zero, add_zero]
    ext i; fin_cases i <;> norm_num
  have hQPe0 : (Q * P) !₂[(1 : ℝ), 0, 0] = (3 / 5 : ℝ) • !₂[(3 / 5 : ℝ), 0, 4 / 5] := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPe0, hQe0]
  have hPQe0 : (P * Q) !₂[(1 : ℝ), 0, 0] = !₂[(9 / 25 : ℝ), 0, 0] := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hQe0, map_smul, hP_q]
    ext i; fin_cases i <;> norm_num
  have hne_comm : Q * P ≠ P * Q := by
    intro heq
    have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      T !₂[(1 : ℝ), 0, 0] 2) heq
    rw [hQPe0, hPQe0] at h2
    norm_num at h2
  have hnot_idem : ¬ IsIdempotentElem (Q * P) := by
    intro hidem
    have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      T !₂[(1 : ℝ), 0, 0] 0) hidem.eq
    have h35 : !₂[(3 / 5 : ℝ), 0, 0] = (3 / 5 : ℝ) • !₂[(1 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> norm_num
    have hQQ : Q (P !₂[(3 / 5 : ℝ), 0, 4 / 5]) =
        (9 / 25 : ℝ) • !₂[(3 / 5 : ℝ), 0, 4 / 5] := by
      rw [hP_q, h35, map_smul, hQe0, smul_smul]
      norm_num
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hQPe0,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul, map_smul, hQQ] at hval
    norm_num at hval
  have hne_bot : subA ⊓ subB ≠ ⊥ := by
    intro hbot
    have hmem : !₂[(0 : ℝ), 1, 0] ∈ subA ⊓ subB :=
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hmem
    norm_num at h1
  have htend : ∀ x : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun n : ℕ ↦ ((Q * P) ^ n) x) atTop (𝓝 ((subA ⊓ subB).starProjection x)) := by
    intro x
    have _ : (subB ⊓ subA).HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_inf subB subA
    have hsub_eq : subB ⊓ subA = subA ⊓ subB := inf_comm _ _
    have hproj_eq : (subB ⊓ subA).starProjection = (subA ⊓ subB).starProjection := by
      ext1 v
      refine (Submodule.eq_starProjection_of_mem_orthogonal (K := subA ⊓ subB) ?_ ?_).symm
      · rw [← hsub_eq]; exact (subB ⊓ subA).starProjection_apply_mem v
      · rw [← hsub_eq]; exact (subB ⊓ subA).sub_starProjection_mem_orthogonal v
    have ht := Submodule.tendsto_comp_starProjection_pow subB subA x
    rw [hproj_eq] at ht
    simpa only [ContinuousLinearMap.mul_def] using ht
  have hsym : ((subA ⊓ subB).starProjection : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetric :=
    Submodule.starProjection_isSymmetric (subA ⊓ subB)
  exact ⟨subA, subB, instSubAHop, instSubBHop, instSubAInfBHop, hne_bot, hne_comm, hnot_idem,
    fun x ↦ by simpa [P, Q] using htend x,
    (subA ⊓ subB).isIdempotentElem_starProjection, hsym⟩

/-- General algebraic law: if the powers `M ^ n` of a bounded linear operator converge strongly to
a continuous linear operator `L`, then `M * L = L` and `L` is necessarily idempotent (`L * L = L`).
-/
theorem isIdempotentElem_of_tendsto_pow {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [T2Space E] {M L : E →L[𝕜] E}
    (hL : ∀ x : E, Tendsto (fun n : ℕ ↦ (M ^ n) x) atTop (𝓝 (L x))) :
    M * L = L ∧ IsIdempotentElem L := by
  have hML : M * L = L := by
    ext x
    have h1 : Tendsto (fun n : ℕ ↦ M ((M ^ n) x)) atTop (𝓝 (M (L x))) :=
      (M.continuous.tendsto _).comp (hL x)
    have h2 : Tendsto (fun n : ℕ ↦ (M ^ (n + 1)) x) atTop (𝓝 (L x)) :=
      (hL x).comp (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ ↦ (M ^ (n + 1)) x) = fun n : ℕ ↦ M ((M ^ n) x) :=
      funext fun n ↦ by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [heq] at h2
    exact tendsto_nhds_unique h1 h2
  have hpow : ∀ (k : ℕ) (x : E), (M ^ k) (L x) = L x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      exact DFunLike.congr_fun hML x
  have hLL : IsIdempotentElem L := by
    ext x
    have h1 : Tendsto (fun n : ℕ ↦ (M ^ n) (L x)) atTop (𝓝 (L (L x))) := hL (L x)
    have h2 : Tendsto (fun n : ℕ ↦ (M ^ n) (L x)) atTop (𝓝 (L x)) :=
      tendsto_const_nhds.congr fun n ↦ (hpow n x).symm
    exact tendsto_nhds_unique h1 h2
  exact ⟨hML, hLL⟩

private noncomputable def obliqueDivPMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 2 => 2
    | 1, 1 => 1
    | _, _ => 0

private noncomputable def obliqueDivQMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0

private noncomputable def obliqueDivP :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) obliqueDivPMat

private noncomputable def obliqueDivQ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) obliqueDivQMat

private lemma obliqueDivP_apply (x : EuclideanSpace ℝ (Fin 3)) :
    obliqueDivP x = !₂[x 0 + 2 * x 2, x 1, 0] := by
  ext i
  rw [obliqueDivP, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [obliqueDivPMat]

private lemma obliqueDivQ_apply (x : EuclideanSpace ℝ (Fin 3)) :
    obliqueDivQ x = !₂[x 0, x 1, x 0] := by
  ext i
  rw [obliqueDivQ, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [obliqueDivQMat]

/-- Oblique-projection divergence witness: for oblique idempotent projections ($P^2 = P$,
$Q^2 = Q$) on $\mathbb{R}^3$ whose ranges intersect nontrivially ($\mathrm{span}\{e_1\} \subseteq
\mathrm{Ran}(P) \cap \mathrm{Ran}(Q)$), $(QP)^n$ can diverge exponentially
($\|(QP)^n (e_0 + e_2)\| = 3^n \|e_0 + e_2\| \to \infty$). -/
theorem obliqueAlternatingDivergentWitness :
    ∃ (P Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      IsIdempotentElem P ∧ IsIdempotentElem Q ∧
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap) ≠ ⊥ ∧
      P * Q ≠ Q * P ∧
      ¬ HasOmegaLimit (fun v ↦ (Q * P) v) x ∧
      Tendsto (fun n : ℕ ↦ ‖((Q * P) ^ n) x‖) atTop atTop := by
  have hP : IsIdempotentElem obliqueDivP := by
    ext v i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      obliqueDivP_apply, obliqueDivP_apply]
    fin_cases i <;> simp
  have hQ : IsIdempotentElem obliqueDivQ := by
    ext v i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      obliqueDivQ_apply, obliqueDivQ_apply]
    fin_cases i <;> simp
  have hinf : (LinearMap.range obliqueDivP.toLinearMap ⊓
      LinearMap.range obliqueDivQ.toLinearMap) ≠ ⊥ := by
    intro hbot
    have hmem : !₂[(0 : ℝ), 1, 0] ∈ LinearMap.range obliqueDivP.toLinearMap ⊓
        LinearMap.range obliqueDivQ.toLinearMap := by
      refine ⟨⟨!₂[0, 1, 0], ?_⟩, ⟨!₂[0, 1, 0], ?_⟩⟩
      · ext i; change obliqueDivP !₂[0, 1, 0] i = _; rw [obliqueDivP_apply]; fin_cases i <;> simp
      · ext i; change obliqueDivQ !₂[0, 1, 0] i = _; rw [obliqueDivQ_apply]; fin_cases i <;> simp
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hmem
    norm_num at h1
  have hne : obliqueDivP * obliqueDivQ ≠ obliqueDivQ * obliqueDivP := by
    intro heq
    have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      T !₂[(1 : ℝ), 0, 0] 2) heq
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      obliqueDivQ_apply, obliqueDivP_apply, obliqueDivP_apply, obliqueDivQ_apply] at h2
    norm_num at h2
  let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  have hQP_eig : (obliqueDivQ * obliqueDivP) x = (3 : ℝ) • x := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      obliqueDivP_apply, obliqueDivQ_apply]
    ext i; fin_cases i <;> norm_num [x]
  have hQP_pow : ∀ n : ℕ, ((obliqueDivQ * obliqueDivP) ^ n) x = ((3 : ℝ) ^ n) • x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ih, map_smul, hQP_eig, smul_smul, pow_succ, mul_comm]
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖((obliqueDivQ * obliqueDivP) ^ n) x‖) atTop atTop := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      norm_num [x] at h0)
    have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n * ‖x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hx_pos
    refine hpow.congr fun n ↦ ?_
    rw [hQP_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
  have hnot_lim : ¬ HasOmegaLimit (fun v ↦ (obliqueDivQ * obliqueDivP) v) x := by
    rintro ⟨L, hL⟩
    have hiter : ∀ n : ℕ, (fun v ↦ (obliqueDivQ * obliqueDivP) v)^[n] x =
        ((obliqueDivQ * obliqueDivP) ^ n) x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        rfl
    have hnorm_lim := hL.norm
    simp_rw [hiter] at hnorm_lim
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hnorm_tend
  exact ⟨obliqueDivP, obliqueDivQ, x, hP, hQ, hinf, hne, hnot_lim, hnorm_tend⟩

private noncomputable def obliqueIdemPMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 1 => 1
    | _, _ => 0

private noncomputable def obliqueIdemQMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0

private noncomputable def obliqueIdemP :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) obliqueIdemPMat

private noncomputable def obliqueIdemQ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) obliqueIdemQMat

private lemma obliqueIdemP_apply (x : EuclideanSpace ℝ (Fin 3)) :
    obliqueIdemP x = !₂[x 0 + x 2, x 1, 0] := by
  ext i
  rw [obliqueIdemP, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [obliqueIdemPMat]

private lemma obliqueIdemQ_apply (x : EuclideanSpace ℝ (Fin 3)) :
    obliqueIdemQ x = !₂[x 0, x 1 + x 2, 0] := by
  ext i
  rw [obliqueIdemQ, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [obliqueIdemQMat]

/-- Non-symmetric oblique-projection limit witness: for noncommuting oblique idempotent projections
($P^2 = P$, $Q^2 = Q$) on $\mathbb{R}^3$ whose ranges intersect nontrivially, $(QP)^n$ can converge
strongly to an idempotent operator $L$ that is non-symmetric (not an orthogonal projection). -/
theorem obliqueAlternatingNonSymmetricWitness :
    ∃ (P Q L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsIdempotentElem P ∧ IsIdempotentElem Q ∧
      (LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap) ≠ ⊥ ∧
      P * Q ≠ Q * P ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun n : ℕ ↦ ((Q * P) ^ n) x) atTop (𝓝 (L x))) ∧
      IsIdempotentElem L ∧
      ¬ (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetric := by
  have hP : IsIdempotentElem obliqueIdemP := by
    ext v i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      obliqueIdemP_apply, obliqueIdemP_apply]
    fin_cases i <;> simp
  have hQ : IsIdempotentElem obliqueIdemQ := by
    ext v i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      obliqueIdemQ_apply, obliqueIdemQ_apply]
    fin_cases i <;> simp
  have hinf : (LinearMap.range obliqueIdemP.toLinearMap ⊓
      LinearMap.range obliqueIdemQ.toLinearMap) ≠ ⊥ := by
    intro hbot
    have hmem : !₂[(0 : ℝ), 1, 0] ∈ LinearMap.range obliqueIdemP.toLinearMap ⊓
        LinearMap.range obliqueIdemQ.toLinearMap := by
      refine ⟨⟨!₂[0, 1, 0], ?_⟩, ⟨!₂[0, 1, 0], ?_⟩⟩
      · ext i; change obliqueIdemP !₂[0, 1, 0] i = _; rw [obliqueIdemP_apply]; fin_cases i <;> simp
      · ext i; change obliqueIdemQ !₂[0, 1, 0] i = _; rw [obliqueIdemQ_apply]; fin_cases i <;> simp
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hmem
    norm_num at h1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := obliqueIdemQ * obliqueIdemP
  have hL_apply : ∀ v : EuclideanSpace ℝ (Fin 3), L v = !₂[v 0 + v 2, v 1, 0] := fun v ↦ by
    ext i
    change obliqueIdemQ (obliqueIdemP v) i = _
    rw [obliqueIdemP_apply, obliqueIdemQ_apply]
    fin_cases i <;> simp
  have hL_idem : IsIdempotentElem L := by
    ext v i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hL_apply, hL_apply]
    fin_cases i <;> simp
  have hne : obliqueIdemP * obliqueIdemQ ≠ L := by
    intro heq
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      T !₂[(0 : ℝ), 0, 1] 0) heq
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, obliqueIdemQ_apply,
      obliqueIdemP_apply, hL_apply] at h0
    norm_num at h0
  have hnot_sym : ¬ (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetric := by
    intro hsym
    have h := hsym !₂[0, 0, 1] !₂[1, 0, 0]
    change ⟪L !₂[0, 0, 1], !₂[1, 0, 0]⟫_ℝ = ⟪!₂[0, 0, 1], L !₂[1, 0, 0]⟫_ℝ at h
    rw [hL_apply, hL_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Fin.sum_univ_three] at h
    norm_num at h
  exact ⟨obliqueIdemP, obliqueIdemQ, L, hP, hQ, hinf, hne, fun x ↦ by
    refine tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    cases n with
    | zero => omega
    | succ m =>
      clear hn
      induction m with
      | zero => simp [L]
      | succ m ih =>
        dsimp only at ih ⊢
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← ih]
        exact (DFunLike.congr_fun hL_idem.eq x).symm,
    hL_idem, hnot_sym⟩

end AlternatingProjectionsAndErrata

end JordanAndAlternating

end Papers.arxiv_2508_10650
