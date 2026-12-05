module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.Defs
public import PaperLib.Optimization.Conic.HyperplaneRounding

import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Semidefinite Relaxation, Hyperplane Rounding, Sign-Iteration, and Benchmark System

This module formalizes the combinatorial quadratic optimization methods and concrete linear-bandit
benchmark model of Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, and Sarah Dean,
*Explore-then-Commit for Nonstationary Linear Bandits with Latent Dynamics*
(`arXiv:2510.16208v1`):

1. **Rank-one semidefinite equivalence and relaxation bound**: Exact equivalence between binary
   quadratic maximization `max_{x ∈ {-1,+1}^ι} xᵀ W x` and rank-one unit-diagonal positive
   semidefinite maximization `max_{X ∈ sdpRankOneSet ι} tr(W X)`, off-diagonal entry bound
   `|X_{ij}| ≤ 1` on `sdpRelaxedSet ι`, boundedness above of the relaxed objective, and the
   relaxation inequality `ν ≤ ν_rlx`.
2. **Goemans–Williamson hyperplane rounding**: Feasibility of rounded vectors and outer products,
   characterization of `sdpRelaxedSet ι` via unit-column Gram factorizations `Vᵀ V` and symmetric
   square roots `CFC.sqrt X`, the two `sInf` characterizations of `goemansWilliamsonAlpha`, the
   general indefinite QUBO lower bound on `sdpRelaxedSet ι`, and its specialization to the
   commit-phase matrix `(1 / 2) • estSymmToeplitzS Ghat (T - H)`.
3. **Sign-Iteration and greedy coordinate ascent**: Hypercube-vertex invariance of synchronous
   `signIterStep` / `signIter`, linear majorization `xᵀ W x ≤ signIterStep(W, x)ᵀ W x`, monotone
   ascent under positive semidefinite `W`, and monotone ascent of single-coordinate greedy updates
   `signCoordStep` for arbitrary symmetric matrices `W` (including zero-diagonal indefinite
   symmetrized Toeplitz matrices).
4. **Concrete `3 × 3` Schur-stable benchmark**: Exact Schur stability, Stein Lyapunov witness,
   spectral radius `ρ(benchmarkA) = 3 / 10`, and concrete `StandardBorelSpace` product probability
   measure witnessing `IsSysIdTrajectory` at every horizon `H : ℕ`.

## Main declarations

* `Papers.arxiv_2510_16208.trace_mul_vecMulVec_eq_quadForm`,
  `Papers.arxiv_2510_16208.vecMulVec_mem_sdpRankOneSet`,
  `Papers.arxiv_2510_16208.exists_mem_vertexSet_of_mem_sdpRankOneSet`,
  `Papers.arxiv_2510_16208.sSup_trace_sdpRankOneSet_eq_sSup_quadForm_vertexSet`,
  `Papers.arxiv_2510_16208.sSup_quadForm_vertexSet_le_sSup_sdpRelaxedSet`
* `Papers.arxiv_2510_16208.hyperplaneRound_mem_vertexSet`,
  `Papers.arxiv_2510_16208.vecMulVec_hyperplaneRound_mem_sdpRankOneSet`,
  `Papers.arxiv_2510_16208.gram_mem_sdpRelaxedSet_of_unit_cols`,
  `Papers.arxiv_2510_16208.transpose_sqrt_mul_sqrt_eq_self_of_mem_sdpRelaxedSet`,
  `Papers.arxiv_2510_16208.goemansWilliamson_qubo_lower_bound`,
  `Papers.arxiv_2510_16208.goemansWilliamson_commit_qubo_lower_bound`
* `Papers.arxiv_2510_16208.signIterStep_mem_vertexSet`,
  `Papers.arxiv_2510_16208.signIter_mem_vertexSet`,
  `Papers.arxiv_2510_16208.quadForm_le_dotProduct_signIterStep`,
  `Papers.arxiv_2510_16208.quadForm_le_quadForm_signIterStep_of_posSemidef`,
  `Papers.arxiv_2510_16208.signCoordStep_mem_vertexSet`,
  `Papers.arxiv_2510_16208.quadForm_le_quadForm_signCoordStep`
* `Papers.arxiv_2510_16208.benchmarkA`, `Papers.arxiv_2510_16208.benchmarkB`,
  `Papers.arxiv_2510_16208.benchmarkC`, `Papers.arxiv_2510_16208.benchmarkSigmaW`,
  `Papers.arxiv_2510_16208.benchmarkSigmaZ`,
  `Papers.arxiv_2510_16208.benchmarkA_isSchurStable`,
  `Papers.arxiv_2510_16208.realSpectralRadius_benchmarkA_le`,
  `Papers.arxiv_2510_16208.exists_benchmark_sysIdTrajectory`

## Source correspondence

* `main.tex` (`arXiv:2510.16208v1`): `\label{subsec:SDP-GW}`
  (lines 454–479), `\label{eqn:simple-form-matrix}` (lines 457–463), `\label{subsec:sign-iter}`
  (lines 480–490), and `\label{subsec:exp-regret}` (lines 492–539).
* `supplement.tex` (`arXiv:2510.16208v1`): `\label{supp:subsec:GW}`
  (lines 946–1038) and `\label{supp:eqn:SDP-relax}` (lines 957–963).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Rank-One Semidefinite Equivalence and Relaxation Bound -/

/-- Trace identity `tr(W (x xᵀ)) = xᵀ W x` connecting the matrix inner product with `quadForm`. -/
theorem trace_mul_vecMulVec_eq_quadForm {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    (W * Matrix.vecMulVec x x).trace = quadForm W x := by
  rw [quadForm_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For every binary vector `x ∈ vertexSet ι` on a nonempty finite index type `ι`, the outer
product `x xᵀ` is feasible for the rank-one semidefinite program `sdpRankOneSet ι`. -/
theorem vecMulVec_mem_sdpRankOneSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    Matrix.vecMulVec x x ∈ sdpRankOneSet ι := by
  classical
  rw [mem_sdpRankOneSet_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star x
  · set M := Matrix.vecMulVec x x
    have hle : M.rank ≤ 1 := Matrix.rank_vecMulVec_le x x
    have hne : M.rank ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      rw [Matrix.rank, ne_eq, Submodule.finrank_eq_zero]
      intro hbot
      have hmem : M.mulVecLin (Pi.single i₀ 1) ∈ LinearMap.range M.mulVecLin :=
        ⟨Pi.single i₀ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have heval := congr_fun hmem i₀
      have hsq : x i₀ * x i₀ = 1 := by
        simpa [sq] using mem_vertexSet_sq_eq_one hx i₀
      simp [M, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, hsq] at heval
    omega
  · simpa [Matrix.vecMulVec_apply, sq] using mem_vertexSet_sq_eq_one hx i

/-- Every rank-one unit-diagonal positive semidefinite matrix `X ∈ sdpRankOneSet ι` factors as
`X = x xᵀ` for some binary vector `x ∈ vertexSet ι`. -/
theorem exists_mem_vertexSet_of_mem_sdpRankOneSet {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X ∈ sdpRankOneSet ι) :
    ∃ x ∈ vertexSet ι, X = Matrix.vecMulVec x x := by
  classical
  rcases mem_sdpRankOneSet_iff.mp hX with ⟨hpsd, hrank, hdiag⟩
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero : X.rank = 0 := by
      rw [Matrix.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      intro v _
      exact Subsingleton.elim v 0
    omega
  obtain ⟨i₀⟩ := hne
  let x : ι → ℝ := fun i ↦ X i i₀
  have hcol : ∀ j : ι, X.mulVecLin (Pi.single j 1) = fun i ↦ X i j := by
    intro j
    ext i
    simp [Matrix.mulVec]
  have hx_mem : x ∈ LinearMap.range X.mulVecLin := ⟨Pi.single i₀ 1, hcol i₀⟩
  have hx_i₀ : x i₀ = 1 := hdiag i₀
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_i₀
  have hspan_le : Submodule.span ℝ {x} ≤ LinearMap.range X.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
  have hspan_eq : Submodule.span ℝ {x} = LinearMap.range X.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      ((finrank_span_singleton hx_ne).trans hrank.symm)
  have hX_eq : X = Matrix.vecMulVec x x := by
    ext i j
    have hj_mem : (fun k ↦ X k j) ∈ Submodule.span ℝ {x} := by
      rw [hspan_eq]
      exact ⟨Pi.single j 1, hcol j⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj_mem
    have hc_i₀ : c = X i₀ j := by
      have heval := congr_fun hc i₀
      simpa [Pi.smul_apply, smul_eq_mul, hx_i₀] using heval
    have hsymm : X i₀ j = x j := by
      have h := congr_fun (congr_fun hpsd.isHermitian j) i₀
      simpa [x] using h
    have heval_i := congr_fun hc i
    simp only [Pi.smul_apply, smul_eq_mul, hc_i₀, hsymm] at heval_i
    simpa [Matrix.vecMulVec_apply, mul_comm] using heval_i.symm
  refine ⟨x, mem_vertexSet_iff.mpr fun i ↦ ?_, hX_eq⟩
  have hsq : x i ^ 2 = 1 := by
    have hii := congr_fun (congr_fun hX_eq i) i
    rw [hdiag i, Matrix.vecMulVec_apply, ← sq] at hii
    exact hii.symm
  exact (sq_eq_one_iff.mp hsq).symm

/-- Exact equality of objective-value sets between the rank-one SDP and binary quadratic
maximization over `vertexSet ι`. -/
theorem image_trace_sdpRankOneSet_eq_image_quadForm_vertexSet
    {ι : Type*} [Fintype ι] [Nonempty ι] (W : Matrix ι ι ℝ) :
    (fun X : Matrix ι ι ℝ ↦ (W * X).trace) '' sdpRankOneSet ι = quadForm W '' vertexSet ι := by
  ext v
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_mem_vertexSet_of_mem_sdpRankOneSet hX
    exact ⟨x, hx, (trace_mul_vecMulVec_eq_quadForm W x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Matrix.vecMulVec x x, vecMulVec_mem_sdpRankOneSet hx,
      trace_mul_vecMulVec_eq_quadForm W x⟩

/-- Optimal-value equivalence `sup_{X ∈ sdpRankOneSet ι} tr(W X) = sup_{x ∈ {-1,+1}^ι} xᵀ W x`. -/
theorem sSup_trace_sdpRankOneSet_eq_sSup_quadForm_vertexSet
    {ι : Type*} [Fintype ι] [Nonempty ι] (W : Matrix ι ι ℝ) :
    sSup ((fun X : Matrix ι ι ℝ ↦ (W * X).trace) '' sdpRankOneSet ι) =
      sSup (quadForm W '' vertexSet ι) := by
  rw [image_trace_sdpRankOneSet_eq_image_quadForm_vertexSet]

/-- Dropping the rank-one constraint embeds `sdpRankOneSet ι` into `sdpRelaxedSet ι`. -/
theorem sdpRankOneSet_subset_sdpRelaxedSet {ι : Type*} [Fintype ι] :
    sdpRankOneSet ι ⊆ sdpRelaxedSet ι := by
  intro X hX
  rcases mem_sdpRankOneSet_iff.mp hX with ⟨hpsd, -, hdiag⟩
  exact mem_sdpRelaxedSet_iff.mpr ⟨hpsd, hdiag⟩

/-- Every matrix `X ∈ sdpRelaxedSet ι` has entries bounded in magnitude by `1`. -/
theorem abs_entry_le_one_of_mem_sdpRelaxedSet {ι : Type*}
    {X : Matrix ι ι ℝ} (hX : X ∈ sdpRelaxedSet ι) (i j : ι) :
    |X i j| ≤ 1 := by
  rcases mem_sdpRelaxedSet_iff.mp hX with ⟨hpsd, hdiag⟩
  have hsymm : X j i = X i j := by
    have h := congr_fun (congr_fun hpsd.isHermitian i) j
    simpa using h
  have hquad : ∀ c : ℝ, 0 ≤ 1 + 2 * c * X i j + c ^ 2 := by
    intro c
    have hv := hpsd.2 (Finsupp.single i 1 + Finsupp.single j c)
    have hin : ∀ (a : ι) (xa : ℝ),
        (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
          (fun b xb ↦ star xa * X a b * xb) = xa * (X a i + X a j * c) := by
      intro a xa
      simp_rw [star_trivial, mul_assoc, ← Finsupp.mul_sum]
      rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
      simp
    have hsum :
        (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
          (fun a xa ↦ (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
            (fun b xb ↦ star xa * X a b * xb)) =
          (X i i + X i j * c) + c * (X j i + X j j * c) := by
      simp_rw [hin]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      simp
    rw [hsum, hdiag i, hdiag j, hsymm] at hv
    linarith
  exact abs_le.mpr ⟨by linarith [hquad 1], by linarith [hquad (-1)]⟩

/-- The semidefinite relaxation objective `{tr(W X) | X ∈ sdpRelaxedSet ι}` is bounded above by
`∑_{i, j} |W_{ij}|`. -/
theorem bddAbove_trace_sdpRelaxedSet {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) :
    BddAbove ((fun X : Matrix ι ι ℝ ↦ (W * X).trace) '' sdpRelaxedSet ι) := by
  refine ⟨∑ i : ι, ∑ j : ι, |W i j|, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.sum_le_sum fun j _ ↦ le_abs_self (W i j * X j i)).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg (W i j)) (abs_entry_le_one_of_mem_sdpRelaxedSet hX j i)

/-- Semidefinite relaxation bound `ν ≤ ν_rlx`: the optimal binary quadratic value is bounded above
by the relaxed semidefinite optimal value. -/
theorem sSup_quadForm_vertexSet_le_sSup_sdpRelaxedSet
    {ι : Type*} [Fintype ι] [Nonempty ι] (W : Matrix ι ι ℝ) :
    sSup (quadForm W '' vertexSet ι) ≤
      sSup ((fun X : Matrix ι ι ℝ ↦ (W * X).trace) '' sdpRelaxedSet ι) := by
  rw [← sSup_trace_sdpRankOneSet_eq_sSup_quadForm_vertexSet]
  have hones : (fun _ : ι ↦ (1 : ℝ)) ∈ vertexSet ι :=
    mem_vertexSet_iff.mpr fun _ ↦ Or.inr rfl
  have hne : ((fun X : Matrix ι ι ℝ ↦ (W * X).trace) '' sdpRankOneSet ι).Nonempty :=
    Nonempty.image _ ⟨_, vecMulVec_mem_sdpRankOneSet hones⟩
  exact csSup_le_csSup (bddAbove_trace_sdpRelaxedSet W) hne
    (Set.image_mono sdpRankOneSet_subset_sdpRelaxedSet)

/-! ### 2. Goemans–Williamson Rounding Feasibility and Expected QUBO Lower Bound -/

/-- Every Goemans–Williamson hyperplane-rounded vector lies in `vertexSet ι`. -/
theorem hyperplaneRound_mem_vertexSet {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    Optimization.hyperplaneRound V r ∈ vertexSet ι := by
  rw [mem_vertexSet_iff]
  intro i
  rw [Optimization.hyperplaneRound_apply]
  exact (Optimization.hyperplaneSign_mem_pair _).symm

/-- For every factor matrix `V` and hyperplane normal `r`, the rounded outer product is feasible
for the rank-one binary semidefinite program `sdpRankOneSet ι`. -/
theorem vecMulVec_hyperplaneRound_mem_sdpRankOneSet
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    Matrix.vecMulVec (Optimization.hyperplaneRound V r) (Optimization.hyperplaneRound V r) ∈
      sdpRankOneSet ι :=
  vecMulVec_mem_sdpRankOneSet (hyperplaneRound_mem_vertexSet V r)

/-- Any Gram matrix `Vᵀ V` whose columns have unit Euclidean norm belongs to `sdpRelaxedSet ι`. -/
theorem gram_mem_sdpRelaxedSet_of_unit_cols {ι κ : Type*} [Fintype κ]
    {V : Matrix κ ι ℝ} (hV : ∀ i : ι, (Vᵀ * V) i i = 1) :
    Vᵀ * V ∈ sdpRelaxedSet ι :=
  mem_sdpRelaxedSet_iff.mpr ⟨by simpa using Matrix.posSemidef_conjTranspose_mul_self V, hV⟩

/-- Every matrix `X ∈ sdpRelaxedSet ι` admits the symmetric square-root Gram factorization
`X = (CFC.sqrt X)ᵀ * CFC.sqrt X` with unit-norm columns `v_i = (CFC.sqrt X) *ᵥ e_i`. -/
theorem transpose_sqrt_mul_sqrt_eq_self_of_mem_sdpRelaxedSet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X ∈ sdpRelaxedSet ι) :
    (CFC.sqrt X)ᵀ * CFC.sqrt X = X ∧
      (∀ i : ι, ((CFC.sqrt X)ᵀ * CFC.sqrt X) i i = 1) ∧
      ∀ i : ι, dotProduct ((CFC.sqrt X).mulVec (Pi.single i 1))
        ((CFC.sqrt X).mulVec (Pi.single i 1)) = 1 := by
  rcases mem_sdpRelaxedSet_iff.mp hX with ⟨hpsd, hdiag⟩
  have hsymm : (CFC.sqrt X)ᵀ = CFC.sqrt X :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian
  have hmul : (CFC.sqrt X)ᵀ * CFC.sqrt X = X := by
    rw [hsymm]
    exact CFC.sqrt_mul_sqrt_self X hpsd.nonneg
  refine ⟨hmul, fun i ↦ by rw [hmul]; exact hdiag i, fun i ↦ ?_⟩
  have hcol : dotProduct ((CFC.sqrt X).mulVec (Pi.single i 1))
      ((CFC.sqrt X).mulVec (Pi.single i 1)) = ((CFC.sqrt X)ᵀ * CFC.sqrt X) i i := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [hcol, hmul, hdiag i]

/-- Every matrix `X ∈ sdpRelaxedSet ι` factors as `X = Vᵀ * V` for some square factor matrix `V`
with unit-norm columns. -/
theorem exists_gram_eq_of_mem_sdpRelaxedSet {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X ∈ sdpRelaxedSet ι) :
    ∃ V : Matrix ι ι ℝ, Vᵀ * V = X ∧ ∀ i : ι, (Vᵀ * V) i i = 1 := by
  classical
  obtain ⟨hmul, hunit, -⟩ := transpose_sqrt_mul_sqrt_eq_self_of_mem_sdpRelaxedSet hX
  exact ⟨CFC.sqrt X, hmul, hunit⟩

/-- Expected-value Goemans–Williamson lower bound on `sdpRelaxedSet ι`, together with both
equivalent `sInf` characterizations of `Optimization.goemansWilliamsonAlpha` over `(-1, 1)`. -/
theorem goemansWilliamson_qubo_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) {X : Matrix ι ι ℝ} {V : Matrix κ ι ℝ}
    (hX : X ∈ sdpRelaxedSet ι) (hfac : X = Vᵀ * V) :
    Optimization.goemansWilliamsonAlpha * (W * X).trace -
        (1 - Optimization.goemansWilliamsonAlpha) * ∑ i : ι, ∑ j : ι, |W i j| ≤
      Optimization.expectedHyperplaneQubo W V ∧
    Optimization.goemansWilliamsonAlpha =
      sInf ((fun x : ℝ ↦ (1 - Real.arccos x / Real.pi) / ((1 + x) / 2)) '' Ioo (-1) 1) ∧
    Optimization.goemansWilliamsonAlpha =
      sInf ((fun x : ℝ ↦ (Real.arccos x / Real.pi) / ((1 - x) / 2)) '' Ioo (-1) 1) := by
  have hV : ∀ i : ι, (Vᵀ * V) i i = 1 := fun i ↦ by
    rw [← hfac]
    exact (mem_sdpRelaxedSet_iff.mp hX).2 i
  refine ⟨?_, Optimization.goemansWilliamsonAlpha_eq_symm,
    Optimization.goemansWilliamsonAlpha_def⟩
  rw [hfac]
  exact Optimization.goemansWilliamson_expected_qubo_ge W hV

/-- Specialization of `goemansWilliamson_qubo_lower_bound` to the commit-phase QUBO matrix
`(1 / 2) • estSymmToeplitzS Ghat (T - H)` on `Fin (T - H) × Fin p`. -/
theorem goemansWilliamson_commit_qubo_lower_bound {p L : ℕ} {κ : Type*} [Fintype κ]
    (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    {X : Matrix (Fin (T - H) × Fin p) (Fin (T - H) × Fin p) ℝ}
    {V : Matrix κ (Fin (T - H) × Fin p) ℝ}
    (hX : X ∈ sdpRelaxedSet (Fin (T - H) × Fin p)) (hfac : X = Vᵀ * V) :
    let W := (1 / 2 : ℝ) • estSymmToeplitzS Ghat (T - H)
    Optimization.goemansWilliamsonAlpha * (W * X).trace -
        (1 - Optimization.goemansWilliamsonAlpha) *
          ∑ ia : Fin (T - H) × Fin p, ∑ jb : Fin (T - H) × Fin p, |W ia jb| ≤
      Optimization.expectedHyperplaneQubo W V :=
  (goemansWilliamson_qubo_lower_bound ((1 / 2 : ℝ) • estSymmToeplitzS Ghat (T - H)) hX hfac).1

/-! ### 3. Sign-Iteration Method and Greedy Coordinate Ascent -/

/-- One synchronous `signIterStep` preserves membership in `vertexSet ι`. -/
theorem signIterStep_mem_vertexSet {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    signIterStep W x ∈ vertexSet ι := by
  rw [mem_vertexSet_iff] at hx ⊢
  intro i
  rw [signIterStep_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact hx i

/-- Every iterate `signIter W x₀ k` belongs to `vertexSet ι` whenever `x₀ ∈ vertexSet ι`. -/
theorem signIter_mem_vertexSet {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ vertexSet ι) (k : ℕ) :
    signIter W x₀ k ∈ vertexSet ι := by
  induction k with
  | zero =>
    rw [signIter_zero]
    exact hx₀
  | succ k ih =>
    rw [signIter_succ]
    exact signIterStep_mem_vertexSet W ih

/-- Linear majorization step `xᵀ W x ≤ signIterStep(W, x)ᵀ (W x)` for `x ∈ vertexSet ι`. -/
theorem quadForm_le_dotProduct_signIterStep {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    quadForm W x ≤ dotProduct (signIterStep W x) (W.mulVec x) := by
  rw [quadForm_def]
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [signIterStep_apply]
  have hxi := (mem_vertexSet_iff.mp hx) i
  split_ifs with hpos hneg
  · rcases hxi with h | h <;> nlinarith
  · rcases hxi with h | h <;> nlinarith
  · have hz : W.mulVec x i = 0 := by linarith
    simp [hz]

/-- When `W` is positive semidefinite, synchronous `signIterStep` monotonically increases
`quadForm W` on `vertexSet ι`. -/
theorem quadForm_le_quadForm_signIterStep_of_posSemidef {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    quadForm W x ≤ quadForm W (signIterStep W x) := by
  set y := signIterStep W x
  have hlin : quadForm W x ≤ dotProduct y (W.mulVec x) :=
    quadForm_le_dotProduct_signIterStep W hx
  have hpsd_diff : 0 ≤ dotProduct (y - x) (W.mulVec (y - x)) := by
    simpa using hW.dotProduct_mulVec_nonneg (y - x)
  have hsymm_dot : dotProduct x (W.mulVec y) = dotProduct y (W.mulVec x) := by
    have hWT : Wᵀ = W := hW.isHermitian
    calc dotProduct x (W.mulVec y)
        = dotProduct (Wᵀ.mulVec x) y := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct y (W.mulVec x) := by rw [hWT, dotProduct_comm]
  have hexpand : dotProduct (y - x) (W.mulVec (y - x)) =
      quadForm W y - 2 * dotProduct y (W.mulVec x) + quadForm W x := by
    rw [quadForm_def, quadForm_def, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hsymm_dot]
    ring
  linarith

/-- Single-coordinate greedy update `signCoordStep W i x` preserves `vertexSet ι`. -/
theorem signCoordStep_mem_vertexSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (i : ι) {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    signCoordStep W i x ∈ vertexSet ι := by
  rw [mem_vertexSet_iff] at hx ⊢
  intro k
  rw [signCoordStep_apply]
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact hx k
  · rw [Function.update_of_ne hki]
    exact hx k

/-- For **every** symmetric matrix `W` (including indefinite zero-diagonal matrices such as
`symmToeplitzS` and `estSymmToeplitzS`), the greedy coordinate update `signCoordStep W i x`
monotonically increases `quadForm W` on `vertexSet ι`. -/
theorem quadForm_le_quadForm_signCoordStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (i : ι) {x : ι → ℝ} (hx : x ∈ vertexSet ι) :
    quadForm W x ≤ quadForm W (signCoordStep W i x) := by
  set y := signCoordStep W i x
  have hy_mem : y ∈ vertexSet ι := signCoordStep_mem_vertexSet W i hx
  have hy_ne : ∀ k ≠ i, y k = x k := fun k hki ↦ by
    simp [y, signCoordStep_apply, Function.update_of_ne hki]
  have hdiff : quadForm W y - quadForm W x =
      2 * (y i - x i) * ∑ j ≠ i, W i j * x j := by
    rw [quadForm_eq_sum, quadForm_eq_sum, ← Finset.sum_sub_distrib]
    have houter : ∀ a : ι,
        (∑ b : ι, y a * W a b * y b - ∑ b : ι, x a * W a b * x b) =
          if a = i then (y i - x i) * ∑ j ≠ i, W i j * x j
          else (y i - x i) * (W i a * x a) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag_eq : y a * W a a * y a - x a * W a a * x a = 0 := by
          have hy2 := mem_vertexSet_sq_eq_one hy_mem a
          have hx2 := mem_vertexSet_sq_eq_one hx a
          have hring : y a * W a a * y a - x a * W a a * x a =
              W a a * (y a ^ 2 - x a ^ 2) := by ring
          rw [hring, hy2, hx2]
          ring
        rw [hdiag_eq, zero_add]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [hy_ne b (Finset.ne_of_mem_erase hb)]
        ring
      · simp only [hai, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hoff_zero : ∑ b ∈ Finset.univ.erase i,
            (y a * W a b * y b - x a * W a b * x b) = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            rw [hy_ne a hai, hy_ne b (Finset.ne_of_mem_erase hb), sub_self]
        rw [hoff_zero, add_zero, hy_ne a hai, hW.apply a i]
        ring
    simp_rw [houter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∑ a ∈ Finset.univ.erase i,
        if a = i then (y i - x i) * ∑ j ∈ Finset.univ.erase i, W i j * x j
        else (y i - x i) * (W i a * x a)) =
        (y i - x i) * ∑ j ∈ Finset.univ.erase i, W i j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
    rw [herase]
    ring
  set s := ∑ j ≠ i, W i j * x j
  have hyi : y i = if 0 < s then 1 else if s < 0 then -1 else x i := by
    simp [y, s, signCoordStep_apply]
  have hxi := (mem_vertexSet_iff.mp hx) i
  have hnn : 0 ≤ 2 * (y i - x i) * s := by
    rw [hyi]
    split_ifs with hpos hneg
    · rcases hxi with h | h <;> nlinarith
    · rcases hxi with h | h <;> nlinarith
    · ring_nf
      exact le_rfl
  linarith

/-! ### 4. Concrete `3 × 3` Schur-Stable Benchmark System -/

/-- Benchmark state transition matrix `A = diag(0.3, 0.15, 0.12)` on `Fin 3`. -/
def benchmarkA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![3 / 10, 3 / 20, 3 / 25]

theorem benchmarkA_def :
    benchmarkA = Matrix.diagonal ![3 / 10, 3 / 20, 3 / 25] := by rfl

/-- Benchmark input matrix `B ∈ ℝ^{3 × 2}` with rows `(1, 0)`, `(0, 1)`, and `(0.5, 0.4)`. -/
def benchmarkB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1 / 2, 2 / 5]]

theorem benchmarkB_def :
    benchmarkB = Matrix.of ![![1, 0], ![0, 1], ![1 / 2, 2 / 5]] := by rfl

/-- Benchmark output matrix `C ∈ ℝ^{2 × 3}` with rows `(1, 0, 0)` and `(0, 1, 0.3)`. -/
def benchmarkC : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 3 / 10]]

theorem benchmarkC_def :
    benchmarkC = Matrix.of ![![1, 0, 0], ![0, 1, 3 / 10]] := by rfl

/-- Benchmark state-noise covariance matrix `Σ_w = (0.01)^2 I_3`. -/
def benchmarkSigmaW : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 / 100 : ℝ) ^ 2) • 1

theorem benchmarkSigmaW_def :
    benchmarkSigmaW = ((1 / 100 : ℝ) ^ 2) • 1 := by rfl

/-- Benchmark reward-noise standard deviation `σ_z = 0.01`. -/
def benchmarkSigmaZ : ℝ≥0 :=
  1 / 100

theorem benchmarkSigmaZ_def : benchmarkSigmaZ = 1 / 100 := by rfl

/-- Explicit Stein Lyapunov certificate: `I_3 - benchmarkAᵀ * I_3 * benchmarkA` is positive
definite (`diag(91/100, 391/400, 616/625) ≻ 0`). -/
theorem posDef_steinLinearMap_benchmarkA_one :
    (Matrix.steinLinearMap benchmarkA 1).PosDef := by
  have heq : Matrix.steinLinearMap benchmarkA 1 =
      Matrix.diagonal ![91 / 100, 391 / 400, 616 / 625] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.steinLinearMap_apply, benchmarkA, Matrix.diagonal_transpose] <;> norm_num
  rw [heq, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The benchmark transition matrix `benchmarkA = diag(3/10, 3/20, 3/25)` is Schur-stable. -/
theorem benchmarkA_isSchurStable : benchmarkA.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp_rw [benchmarkA_def, Matrix.diagonal_pow]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply]
    fin_cases i <;>
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Exact spectral radius `ρ(benchmarkA) = 3 / 10`. -/
theorem realSpectralRadius_benchmarkA_eq : realSpectralRadius benchmarkA = 3 / 10 := by
  rw [realSpectralRadius_def]
  let dℂ : Fin 3 → ℂ := fun i ↦ ((![(3 / 10 : ℝ), 3 / 20, 3 / 25] i : ℝ) : ℂ)
  have hmap : benchmarkA.map Complex.ofRealHom = Matrix.diagonal dℂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [benchmarkA, dℂ]
  have hspec : spectrum ℂ (benchmarkA.map Complex.ofRealHom) = Set.range dℂ := by
    rw [hmap, spectrum_diagonal]
  have hsr : spectralRadius ℂ (benchmarkA.map Complex.ofRealHom) =
      ((3 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero ℂ, hspec]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun z hz ↦ ?_
      rcases hz with ⟨i, rfl⟩ | rfl
      · fin_cases i
        · change (‖dℂ 0‖₊ : ℝ≥0∞) ≤ _
          have h0 : ‖dℂ 0‖₊ = (3 / 10 : ℝ≥0) := by ext; simp [dℂ]
          simp [h0]
        · change (‖dℂ 1‖₊ : ℝ≥0∞) ≤ _
          have h1 : ‖dℂ 1‖₊ = (3 / 20 : ℝ≥0) := by ext; simp [dℂ]
          rw [h1]
          exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by push_cast; norm_num))
        · change (‖dℂ 2‖₊ : ℝ≥0∞) ≤ _
          have h2 : ‖dℂ 2‖₊ = (3 / 25 : ℝ≥0) := by ext; simp [dℂ]
          rw [h2]
          exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by push_cast; norm_num))
      · simp
    · have hmem : dℂ 0 ∈ Set.range dℂ ∪ {0} := Or.inl ⟨0, rfl⟩
      have h0 : (‖dℂ 0‖₊ : ℝ≥0∞) = ((3 / 10 : ℝ≥0) : ℝ≥0∞) := by
        congr 1
        ext
        simp [dℂ]
      exact h0 ▸ le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hmem
  rw [hsr]
  norm_num

/-- Spectral-radius bound `ρ(benchmarkA) ≤ 3 / 10`. -/
theorem realSpectralRadius_benchmarkA_le : realSpectralRadius benchmarkA ≤ 3 / 10 :=
  le_of_eq realSpectralRadius_benchmarkA_eq

private abbrev benchmarkStepSpace : Type :=
  (Fin 2 → ℝ) × ((Fin 3 → ℝ) × ℝ)

private noncomputable def benchmarkStateGaussian : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (benchmarkSigmaZ ^ 2)

private noncomputable def benchmarkStepMeasure : Measure benchmarkStepSpace :=
  (rademacherVecMeasure 2).prod
    (benchmarkStateGaussian.prod (gaussianReal 0 (benchmarkSigmaZ ^ 2)))

private instance instIsProbabilityMeasureBenchmarkStateGaussian :
    IsProbabilityMeasure benchmarkStateGaussian := by
  unfold benchmarkStateGaussian
  infer_instance

private instance instIsProbabilityMeasureBenchmarkStepMeasure :
    IsProbabilityMeasure benchmarkStepMeasure := by
  unfold benchmarkStepMeasure
  infer_instance

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    HasSubgaussianMGF X v P := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  refine ⟨fun t ↦ ProbabilityTheory.integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  simp [ProbabilityTheory.mgf_id_gaussianReal]

private lemma hasSubgaussianCovProxy_id_benchmarkStateGaussian :
    HasSubgaussianCovProxy (fun x : Fin 3 → ℝ ↦ x) benchmarkSigmaW benchmarkStateGaussian := by
  rw [hasSubgaussianCovProxy_def]
  have hpsd : benchmarkSigmaW.PosSemidef := by
    rw [benchmarkSigmaW_def]
    exact Matrix.PosSemidef.one.smul (by positivity)
  refine ⟨hpsd, measurable_id.aemeasurable, fun v ↦ ?_⟩
  have hindep : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) benchmarkStateGaussian := by
    unfold benchmarkStateGaussian
    simpa using ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin 3 ↦ gaussianReal 0 (benchmarkSigmaZ ^ 2))
      (X := fun _ y ↦ y) (fun _ ↦ aemeasurable_id)
  have hcoord : ∀ i : Fin 3,
      HasSubgaussianMGF (fun x : Fin 3 → ℝ ↦ v i * x i)
        (⟨v i ^ 2, sq_nonneg (v i)⟩ * benchmarkSigmaZ ^ 2) benchmarkStateGaussian := by
    intro i
    have hlaw : HasLaw (Function.eval i) (gaussianReal 0 (benchmarkSigmaZ ^ 2))
        benchmarkStateGaussian :=
      ⟨(measurable_pi_apply i).aemeasurable, by
        unfold benchmarkStateGaussian
        rw [Measure.pi_map_eval]
        simp⟩
    exact (hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hlaw).const_mul (v i)
  have hindep_mul : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ v i * x i)
      benchmarkStateGaussian :=
    hindep.comp (fun i y ↦ v i * y) (fun i ↦ measurable_const.mul measurable_id)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_mul (s := Finset.univ)
    (fun i _ ↦ hcoord i)
  have hdot : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, v i * x i) =
      fun x : Fin 3 → ℝ ↦ dotProduct v x := by
    ext x
    rfl
  have hpar : (∑ i : Fin 3, ⟨v i ^ 2, sq_nonneg (v i)⟩ * benchmarkSigmaZ ^ 2) =
      Real.toNNReal (quadForm benchmarkSigmaW v) := by
    have hqf : quadForm benchmarkSigmaW v =
        ∑ i : Fin 3, v i ^ 2 * (benchmarkSigmaZ : ℝ) ^ 2 := by
      rw [quadForm_def, benchmarkSigmaW_def, benchmarkSigmaZ_def]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hnn : 0 ≤ quadForm benchmarkSigmaW v := by
      rw [hqf]
      exact Finset.sum_nonneg fun i _ ↦ by positivity
    ext
    rw [Real.coe_toNNReal _ hnn, hqf]
    push_cast
    rfl
  rwa [hdot, hpar] at hsum

private lemma indepFun_pullback {Ω Ξ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : Ω → Ξ} (hφ : Measurable φ) (hmap : μ.map φ = ν)
    {f : Ξ → α} {g : Ξ → β} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g ν) :
    IndepFun (fun ω ↦ f (φ ω)) (fun ω ↦ g (φ ω)) μ := by
  have hm1 : Measurable (fun ω ↦ f (φ ω)) := hf.comp hφ
  have hm2 : Measurable (fun ω ↦ g (φ ω)) := hg.comp hφ
  apply (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr
  have heq := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind
  have hp : μ.map (fun ω ↦ (f (φ ω), g (φ ω))) = ν.map (fun x ↦ (f x, g x)) := by
    rw [← hmap, Measure.map_map (hf.prodMk hg) hφ]
    rfl
  have h1 : μ.map (fun ω ↦ f (φ ω)) = ν.map f := by
    rw [← hmap, Measure.map_map hf hφ]
    rfl
  have h2 : μ.map (fun ω ↦ g (φ ω)) = ν.map g := by
    rw [← hmap, Measure.map_map hg hφ]
    rfl
  rw [hp, h1, h2, heq]

private lemma map_pi_fst_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype γ] (μ₀ : Measure α) (ν₀ : Measure β)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    ((Measure.pi fun _ : γ ↦ μ₀.prod ν₀).map (fun (ω : γ → α × β) (t : γ) ↦ (ω t).1) =
        Measure.pi fun _ : γ ↦ μ₀) ∧
      ((Measure.pi fun _ : γ ↦ μ₀.prod ν₀).map (fun (ω : γ → α × β) (t : γ) ↦ (ω t).2) =
        Measure.pi fun _ : γ ↦ ν₀) ∧
      IndepFun (fun (ω : γ → α × β) (t : γ) ↦ (ω t).1)
        (fun (ω : γ → α × β) (t : γ) ↦ (ω t).2)
        (Measure.pi fun _ : γ ↦ μ₀.prod ν₀) := by
  let P := Measure.pi fun _ : γ ↦ μ₀.prod ν₀
  have hmp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β γ
    (fun _ ↦ μ₀) (fun _ ↦ ν₀)
  have hm1 : Measurable (fun (ω : γ → α × β) (t : γ) ↦ (ω t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hm2 : Measurable (fun (ω : γ → α × β) (t : γ) ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hpair : P.map (fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2)) =
      (Measure.pi fun _ : γ ↦ μ₀).prod (Measure.pi fun _ : γ ↦ ν₀) := hmp.map_eq
  have hfst : P.map (fun ω t ↦ (ω t).1) = Measure.pi fun _ : γ ↦ μ₀ := by
    calc P.map (fun ω t ↦ (ω t).1)
        = (P.map (fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2))).map Prod.fst := by
            rw [Measure.map_map measurable_fst (hm1.prodMk hm2)]
            rfl
      _ = ((Measure.pi fun _ : γ ↦ μ₀).prod (Measure.pi fun _ : γ ↦ ν₀)).fst := by
            rw [hpair]; rfl
      _ = Measure.pi fun _ : γ ↦ μ₀ := Measure.fst_prod
  have hsnd : P.map (fun ω t ↦ (ω t).2) = Measure.pi fun _ : γ ↦ ν₀ := by
    calc P.map (fun ω t ↦ (ω t).2)
        = (P.map (fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2))).map Prod.snd := by
            rw [Measure.map_map measurable_snd (hm1.prodMk hm2)]
            rfl
      _ = ((Measure.pi fun _ : γ ↦ μ₀).prod (Measure.pi fun _ : γ ↦ ν₀)).snd := by
            rw [hpair]; rfl
      _ = Measure.pi fun _ : γ ↦ ν₀ := Measure.snd_prod
  refine ⟨hfst, hsnd, ?_⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr
  rw [hpair, hfst, hsnd]

/-- For every horizon `H : ℕ`, there exist a `StandardBorelSpace` probability space `(Ω, μ)` and
stochastic processes `u, w, z` satisfying all standing system-identification assumptions
`IsSysIdTrajectory benchmarkA benchmarkSigmaW benchmarkSigmaZ H u w z μ`. -/
theorem exists_benchmark_sysIdTrajectory (H : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω),
      ∃ (_ : StandardBorelSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (u : ℕ → Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 3 → ℝ) (z : ℕ → Ω → ℝ),
        IsSysIdTrajectory benchmarkA benchmarkSigmaW benchmarkSigmaZ H u w z μ := by
  let Ω : Type := Fin (H + 1) → benchmarkStepSpace
  let μ : Measure Ω := Measure.pi fun _ : Fin (H + 1) ↦ benchmarkStepMeasure
  let u : ℕ → Ω → Fin 2 → ℝ := fun t ω ↦
    if ht : t ≤ H then (ω ⟨t, Nat.lt_succ_of_le ht⟩).1 else 0
  let w : ℕ → Ω → Fin 3 → ℝ := fun t ω ↦
    if ht : t ≤ H then (ω ⟨t, Nat.lt_succ_of_le ht⟩).2.1 else 0
  let z : ℕ → Ω → ℝ := fun t ω ↦
    if ht : t ≤ H then (ω ⟨t, Nat.lt_succ_of_le ht⟩).2.2 else 0
  refine ⟨Ω, inferInstance, inferInstance, μ, inferInstance, u, w, z, ?_⟩
  rw [isSysIdTrajectory_def]
  have heval_map : ∀ idx : Fin (H + 1), μ.map (Function.eval idx) = benchmarkStepMeasure := by
    intro idx
    unfold μ
    rw [Measure.pi_map_eval]
    simp
  have hu_le : ∀ (t : ℕ) (ht : t ≤ H),
      u t = fun ω : Ω ↦ (ω ⟨t, Nat.lt_succ_of_le ht⟩).1 := fun t ht ↦ by
    ext ω i
    simp [u, ht]
  have hw_le : ∀ (t : ℕ) (ht : t ≤ H),
      w t = fun ω : Ω ↦ (ω ⟨t, Nat.lt_succ_of_le ht⟩).2.1 := fun t ht ↦ by
    ext ω i
    simp [w, ht]
  have hz_le : ∀ (t : ℕ) (ht : t ≤ H),
      z t = fun ω : Ω ↦ (ω ⟨t, Nat.lt_succ_of_le ht⟩).2.2 := fun t ht ↦ by
    ext ω
    simp [z, ht]
  have hu_fin : (fun idx : Fin (H + 1) ↦ u idx.1) = fun idx (ω : Ω) ↦ (ω idx).1 := by
    ext idx ω i
    simp [u, Nat.le_of_lt_succ idx.2]
  have hw_fin : (fun idx : Fin (H + 1) ↦ w idx.1) = fun idx (ω : Ω) ↦ (ω idx).2.1 := by
    ext idx ω i
    simp [w, Nat.le_of_lt_succ idx.2]
  have hz_fin : (fun idx : Fin (H + 1) ↦ z idx.1) = fun idx (ω : Ω) ↦ (ω idx).2.2 := by
    ext idx ω
    simp [z, Nat.le_of_lt_succ idx.2]
  have huw_fin : (fun idx : Fin (H + 1) ↦ fun ω : Ω ↦ (u idx.1 ω, w idx.1 ω)) =
      fun idx (ω : Ω) ↦ ((ω idx).1, (ω idx).2.1) := by
    ext idx ω i <;> simp [u, w, Nat.le_of_lt_succ idx.2]
  have hpi : iIndepFun (fun (idx : Fin (H + 1)) (ω : Ω) ↦ ω idx) μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ⟨benchmarkA_isSchurStable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    let idx : Fin (H + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    rw [hu_le t ht]
    have hm : Measurable (fun ω : Ω ↦ (ω idx).1) :=
      measurable_fst.comp (measurable_pi_apply idx)
    refine ⟨hm, hm.aemeasurable, ?_⟩
    rw [show (fun ω : Ω ↦ (ω idx).1) = Prod.fst ∘ Function.eval idx from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply idx), heval_map idx]
    unfold benchmarkStepMeasure
    exact Measure.fst_prod
  · intro t ht
    let idx : Fin (H + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    rw [hw_le t ht]
    have hm : Measurable (fun ω : Ω ↦ (ω idx).2.1) :=
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply idx)
    have hmap : μ.map (fun ω : Ω ↦ (ω idx).2.1) = benchmarkStateGaussian := by
      rw [show (fun ω : Ω ↦ (ω idx).2.1) = (Prod.fst ∘ Prod.snd) ∘ Function.eval idx from rfl,
        ← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply idx),
        heval_map idx, ← Measure.map_map measurable_fst measurable_snd]
      unfold benchmarkStepMeasure
      change ((rademacherVecMeasure 2).prod
        (benchmarkStateGaussian.prod (gaussianReal 0 (benchmarkSigmaZ ^ 2)))).snd.fst = _
      rw [Measure.snd_prod, Measure.fst_prod]
    refine ⟨hm, ?_⟩
    rw [hasSubgaussianCovProxy_def]
    rcases (hasSubgaussianCovProxy_def _ _ _).mp hasSubgaussianCovProxy_id_benchmarkStateGaussian
      with ⟨hpsd, -, hsubg⟩
    refine ⟨hpsd, hm.aemeasurable, fun v ↦ ?_⟩
    have hv := hsubg v
    rw [← hmap] at hv
    exact HasSubgaussianMGF.of_map (μ := μ) (Y := fun ω : Ω ↦ (ω idx).2.1)
      (X := fun x : Fin 3 → ℝ ↦ dotProduct v x) hm.aemeasurable hv
  · intro t ht
    let idx : Fin (H + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    rw [hz_le t ht]
    have hm : Measurable (fun ω : Ω ↦ (ω idx).2.2) :=
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply idx)
    have hmap : μ.map (fun ω : Ω ↦ (ω idx).2.2) = gaussianReal 0 (benchmarkSigmaZ ^ 2) := by
      rw [show (fun ω : Ω ↦ (ω idx).2.2) = (Prod.snd ∘ Prod.snd) ∘ Function.eval idx from rfl,
        ← Measure.map_map (measurable_snd.comp measurable_snd) (measurable_pi_apply idx),
        heval_map idx, ← Measure.map_map measurable_snd measurable_snd]
      unfold benchmarkStepMeasure
      change ((rademacherVecMeasure 2).prod
        (benchmarkStateGaussian.prod (gaussianReal 0 (benchmarkSigmaZ ^ 2)))).snd.snd = _
      rw [Measure.snd_prod, Measure.snd_prod]
    exact ⟨hm, hasSubgaussianMGF_of_hasLaw_gaussianReal_zero ⟨hm.aemeasurable, hmap⟩⟩
  · rw [hu_fin]
    exact hpi.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  · rw [hw_fin]
    exact hpi.comp (fun _ p ↦ p.2.1) (fun _ ↦ measurable_fst.comp measurable_snd)
  · rw [hz_fin]
    exact hpi.comp (fun _ p ↦ p.2.2) (fun _ ↦ measurable_snd.comp measurable_snd)
  · rw [huw_fin]
    exact hpi.comp (fun _ p ↦ (p.1, p.2.1))
      (fun _ ↦ measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · intro t ht
    let idx : Fin (H + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    rw [hu_le t ht, hw_le t ht]
    have hind_step : IndepFun (fun p : benchmarkStepSpace ↦ p.1)
        (fun p : benchmarkStepSpace ↦ p.2.1) benchmarkStepMeasure := by
      unfold benchmarkStepMeasure
      exact ProbabilityTheory.indepFun_prod measurable_id measurable_fst
    exact indepFun_pullback (measurable_pi_apply idx) (heval_map idx)
      measurable_fst (measurable_fst.comp measurable_snd) hind_step
  · have hu_path : (fun (ω : Ω) (idx : Fin (H + 1)) ↦ u idx.1 ω) =
        fun ω idx ↦ (ω idx).1 := by
      ext ω idx i
      simp [u, Nat.le_of_lt_succ idx.2]
    have hwz_path : (fun (ω : Ω) (idx : Fin (H + 1)) ↦ (w idx.1 ω, z idx.1 ω)) =
        fun ω idx ↦ (ω idx).2 := by
      ext ω idx i
      · simp [w, Nat.le_of_lt_succ idx.2]
      · simp [z, Nat.le_of_lt_succ idx.2]
    rw [hu_path, hwz_path]
    exact (map_pi_fst_snd (γ := Fin (H + 1)) (rademacherVecMeasure 2)
      (benchmarkStateGaussian.prod (gaussianReal 0 (benchmarkSigmaZ ^ 2)))).2.2
  · have hw_path : (fun (ω : Ω) (idx : Fin (H + 1)) ↦ w idx.1 ω) =
        fun ω idx ↦ ((ω idx).2).1 := by
      ext ω idx i
      simp [w, Nat.le_of_lt_succ idx.2]
    have hz_path : (fun (ω : Ω) (idx : Fin (H + 1)) ↦ z idx.1 ω) =
        fun ω idx ↦ ((ω idx).2).2 := by
      ext ω idx
      simp [z, Nat.le_of_lt_succ idx.2]
    rw [hw_path, hz_path]
    have hsnd_map := (map_pi_fst_snd (γ := Fin (H + 1)) (rademacherVecMeasure 2)
      (benchmarkStateGaussian.prod (gaussianReal 0 (benchmarkSigmaZ ^ 2)))).2.1
    have hind_wz := (map_pi_fst_snd (γ := Fin (H + 1))
      benchmarkStateGaussian (gaussianReal 0 (benchmarkSigmaZ ^ 2))).2.2
    exact indepFun_pullback
      (Measurable.of_eval fun idx ↦ measurable_snd.comp (measurable_pi_apply idx))
      hsnd_map
      (Measurable.of_eval fun idx ↦ measurable_fst.comp (measurable_pi_apply idx))
      (Measurable.of_eval fun idx ↦ measurable_snd.comp (measurable_pi_apply idx))
      hind_wz

end Papers.arxiv_2510_16208
