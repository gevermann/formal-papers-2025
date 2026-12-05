module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_01975.Setting

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2505_01975.WeakCompactness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Internal Dynamics from Tracer Trajectories

This module formalizes Section III.B ("Internal Dynamics from Tracer Trajectories", Problems 2–3,
Proposition 4, Problem $3'$, and Theorem 2) of Eldesoukey, Abdelgalil, and Georgiou, *Collective
steering: Tracer-informed dynamics* (`arXiv:2505.01975`). Given endpoint covariance marginals
$S_0, S_1 \in \mathrm{Sym}^+(n)$ at $t \in \{0, 1\}$ and a continuously differentiable
full-column-rank tracer trajectory $(Y_t)_{t \in [0, 1]}$ in $\mathbb{R}^{n \times m}$, we
formalize the kinetic-energy and attention-regularized collective steering problems, the null-space
control parameterization of admissible pairs, and direct-method existence of absolute minimizers.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».IsFullColumnRankCurve`,
  `Papers.«arxiv-2505.01975».IsInitialNullBasis`,
  `Papers.«arxiv-2505.01975».exists_isInitialNullBasis`:
  full-column-rank tracer trajectories $(Y_t)_{t \in [0, 1]}$ and full-row-rank initial null-space
  bases $N_0 \in \mathbb{R}^{(n - m) \times n}$ satisfying $N_0 Y_0 = 0$ and
  $\mathrm{rank}([Y_0, N_0^\top]) = n$.
* `Papers.«arxiv-2505.01975».IsAdmissibleProblem2`, `Papers.«arxiv-2505.01975».IsOptimalProblem2`,
  `Papers.«arxiv-2505.01975».problem3Cost`, `Papers.«arxiv-2505.01975».IsAdmissibleProblem3`,
  `Papers.«arxiv-2505.01975».IsOptimalProblem3`:
  candidate pure kinetic-energy formulation and attention-augmented formulation with cost
  $J_{\mathrm{KE}} + \varepsilon J_{\mathrm{A}}$.
* `Papers.«arxiv-2505.01975».tracerProjGain`, `Papers.«arxiv-2505.01975».nullSpaceCurve`,
  `Papers.«arxiv-2505.01975».problem3Gain`,
  `Papers.«arxiv-2505.01975».IsAdmissibleProblem3Prime`,
  `Papers.«arxiv-2505.01975».IsOptimalProblem3Prime`,
  `Papers.«arxiv-2505.01975».isAdmissibleProblem3_iff_isAdmissibleProblem3Prime`,
  `Papers.«arxiv-2505.01975».isOptimalProblem3_iff_isOptimalProblem3Prime`:
  the tracer projection gain $M_t = \dot{Y}_t (Y_t^\top Y_t)^{-1} Y_t^\top$, co-moving null-space
  basis curve $\dot{N}_t = -N_t M_t$, reduced control parameterization $K_t = M_t + R_t N_t$, and
  exact equivalence of admissible sets and absolute minimizers.
* `Papers.«arxiv-2505.01975».exists_isOptimalProblem3Prime`,
  `Papers.«arxiv-2505.01975».exists_isOptimalProblem3`:
  existence of an absolute minimizer via $L^2([0, 1])$ coercivity, weak sequential compactness,
  Arzelà–Ascoli uniform state-transition convergence, and weak lower semicontinuity.

## Source correspondence

* Section II (`\label{sec:setting}`, line 196 of `main.tex`) and Section III.B
  (`\eqref{eq:Mat-N0}`, lines 442–445): `IsFullColumnRankCurve`, `IsInitialNullBasis`,
  `exists_isInitialNullBasis`.
* Section III.B (`\label{sec:problem 2}`, lines 414–440):
  * Problem 2 (`\label{problem:singular}`): `IsAdmissibleProblem2`, `IsOptimalProblem2`.
  * Problem 3 (`\label{problem:dual}`, `\eqref{eq:cost-with-attention}`): `problem3Cost`,
    `IsAdmissibleProblem3`, `IsOptimalProblem3`.
* Section III.B, Proposition 4 and Problem $3'$ (`\label{prop:admissible-curves-problem-2}`,
  `\label{problem:dual-reformulation}`, `\eqref{eq:tracer-displacement}`,
  `\eqref{eq:solution-form-problem-2}`, lines 441–505): `tracerProjGain`, `nullSpaceCurve`,
  `problem3Gain`, `IsAdmissibleProblem3Prime`, `IsOptimalProblem3Prime`,
  `isAdmissibleProblem3_iff_isAdmissibleProblem3Prime`,
  `isOptimalProblem3_iff_isOptimalProblem3Prime`.
* Section III.B, Theorem 2 (`\label{thm:existence-of-solutions-problem-2}`, lines 511–513):
  `exists_isOptimalProblem3Prime`, `exists_isOptimalProblem3`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Full-Column-Rank Tracer Curves and Initial Null-Space Bases -/

section FullColumnRankAndNullBasis

/-- A rectangular matrix $A \in \mathbb{R}^{n \times m}$ has rank $m$ if and only if its
column-multiplication map `A.mulVec` is injective. -/
theorem rank_eq_iff_mulVec_injective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} :
    A.rank = m ↔ Function.Injective A.mulVec := by
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hdim
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = m ↔ _
  have hker0 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = m ↔
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
  rw [hker0, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  rfl

/-- If $A \in \mathbb{R}^{n \times m}$ has full column rank $m$, then $m \le n$. -/
theorem le_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} (h : A.rank = m) : m ≤ n :=
  h ▸ A.rank_le_height

/-- If $A \in \mathbb{R}^{n \times m}$ has full column rank $m$, then its Gram matrix $A^\top A$ is
symmetric positive definite. -/
theorem posDef_transpose_mul_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h : A.rank = m) : (Aᵀ * A).PosDef := by
  have hinj : Function.Injective A.mulVec := rank_eq_iff_mulVec_injective.mp h
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hdot : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hnn : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)
    rw [hdot]
    exact lt_of_le_of_ne hnn (Ne.symm (dotProduct_self_eq_zero.not.mpr hAx_ne))

/-- If $A \in \mathbb{R}^{n \times m}$ has full column rank $m$, then $A^\top A$ is invertible. -/
theorem isUnit_transpose_mul_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (h : A.rank = m) : IsUnit (Aᵀ * A) :=
  (posDef_transpose_mul_of_rank_eq h).isUnit

/-- A tracer trajectory $Y : \mathbb{R} \to \mathbb{R}^{n \times m}$ has full column rank on
`[0, 1]` when `(Y t).rank = m` for every `t ∈ [0, 1]`. -/
def IsFullColumnRankCurve {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, (Y t).rank = m

/-- Definitional unfolding of `IsFullColumnRankCurve`. -/
theorem isFullColumnRankCurve_def {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) :
    IsFullColumnRankCurve Y = (∀ t ∈ Icc (0 : ℝ) 1, (Y t).rank = m) := rfl

@[simp, grind =]
theorem isFullColumnRankCurve_iff {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} :
    IsFullColumnRankCurve Y ↔ ∀ t ∈ Icc (0 : ℝ) 1, (Y t).rank = m := Iff.rfl

/-- Characterization of `IsFullColumnRankCurve` via pointwise injectivity of `(Y t).mulVec` on
`[0, 1]`. -/
theorem isFullColumnRankCurve_iff_mulVec_injective {n m : ℕ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} :
    IsFullColumnRankCurve Y ↔ ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Y t).mulVec := by
  simp_rw [isFullColumnRankCurve_iff, rank_eq_iff_mulVec_injective]

/-- Every full-column-rank tracer curve on `[0, 1]` satisfies `m ≤ n`. -/
theorem IsFullColumnRankCurve.le {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY : IsFullColumnRankCurve Y) : m ≤ n :=
  le_of_rank_eq (hY 0 (left_mem_Icc.mpr zero_le_one))

/-- Predicate asserting that $N_0 \in \mathbb{R}^{(n - m) \times n}$ is a full-row-rank null-space
basis complement to $Y_0 \in \mathbb{R}^{n \times m}$: $N_0 Y_0 = 0$ and
$\mathrm{rank}([Y_0, N_0^\top]) = n$. -/
def IsInitialNullBasis {n m : ℕ} (Y₀ : Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) : Prop :=
  N₀ * Y₀ = 0 ∧ (Matrix.fromCols Y₀ N₀ᵀ).rank = n

/-- Definitional unfolding of `IsInitialNullBasis`. -/
theorem isInitialNullBasis_def {n m : ℕ} (Y₀ : Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) :
    IsInitialNullBasis Y₀ N₀ = (N₀ * Y₀ = 0 ∧ (Matrix.fromCols Y₀ N₀ᵀ).rank = n) := rfl

@[simp, grind =]
theorem isInitialNullBasis_iff {n m : ℕ} {Y₀ : Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} :
    IsInitialNullBasis Y₀ N₀ ↔ N₀ * Y₀ = 0 ∧ (Matrix.fromCols Y₀ N₀ᵀ).rank = n := Iff.rfl

/-- For every full-column-rank initial tracer matrix $Y_0 \in \mathbb{R}^{n \times m}$ with
$\mathrm{rank}(Y_0) = m$, there exists a matrix $N_0 \in \mathbb{R}^{(n - m) \times n}$ satisfying
`IsInitialNullBasis Y₀ N₀`. -/
theorem exists_isInitialNullBasis {n m : ℕ} {Y₀ : Matrix (Fin n) (Fin m) ℝ}
    (hY₀ : Y₀.rank = m) : ∃ N₀ : Matrix (Fin (n - m)) (Fin n) ℝ, IsInitialNullBasis Y₀ N₀ := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let e_m : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Y₀.toEuclideanLin
  have hU_map : U.map e.toLinearMap = LinearMap.range Y₀.mulVecLin := by
    ext x
    simp only [U, Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨e_m u, by simp [e, e_m, Matrix.toLin'_apply]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨Y₀.toEuclideanLin (e_m.symm v), ⟨e_m.symm v, rfl⟩, ?_⟩
      simp [e, e_m, Matrix.toLin'_apply]
  have hfinU : Module.finrank ℝ U = m := by
    have h1 : Module.finrank ℝ U = Module.finrank ℝ (U.map e.toLinearMap) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq
    rw [h1, hU_map]
    exact hY₀
  have hsum : Module.finrank ℝ U + Module.finrank ℝ ↥Uᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using U.finrank_add_finrank_orthogonal
  have hfinOrth : Module.finrank ℝ ↥Uᗮ = n - m := by omega
  let b : Module.Basis (Fin (n - m)) ℝ ↥Uᗮ := Module.finBasisOfFinrankEq ℝ ↥Uᗮ hfinOrth
  let N₀ : Matrix (Fin (n - m)) (Fin n) ℝ := Matrix.of fun i j ↦ (b i).1.ofLp j
  refine ⟨N₀, ?_, ?_⟩
  · ext i k
    let wk : EuclideanSpace ℝ (Fin n) := Y₀.toEuclideanLin (WithLp.toLp 2 (Pi.single k 1))
    have hwk_mem : wk ∈ U := LinearMap.mem_range_self _ _
    have horth : ⟪wk, (b i).1⟫_ℝ = 0 := (Submodule.mem_orthogonal U (b i).1).mp (b i).2 wk hwk_mem
    have hwk_coord : ∀ j : Fin n, wk.ofLp j = Y₀ j k := fun j ↦ by
      have h1 : wk.ofLp = Y₀ *ᵥ Pi.single k 1 := by simp [wk, Matrix.toLin'_apply]
      have h2 := congrFun h1 j
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h2
    change ∑ j : Fin n, (b i).1.ofLp j * Y₀ j k = 0
    have hinner : ⟪wk, (b i).1⟫_ℝ = ∑ j : Fin n, (b i).1.ofLp j * Y₀ j k := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hwk_coord j]
    linarith
  · suffices hsurj : Function.Surjective (Matrix.fromCols Y₀ N₀ᵀ).mulVec by
      simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    intro x
    let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    let u : EuclideanSpace ℝ (Fin n) := U.starProjection xe
    let v : EuclideanSpace ℝ (Fin n) := Uᗮ.starProjection xe
    have huv : u + v = xe := U.starProjection_add_starProjection_orthogonal xe
    obtain ⟨α, hα⟩ : ∃ α : EuclideanSpace ℝ (Fin m), Y₀.toEuclideanLin α = u :=
      U.range_starProjection.le ⟨xe, rfl⟩
    have hv_mem : v ∈ Uᗮ := Uᗮ.range_starProjection.le ⟨xe, rfl⟩
    let β : Fin (n - m) → ℝ := b.repr ⟨v, hv_mem⟩
    refine ⟨Sum.elim α.ofLp β, ?_⟩
    rw [Matrix.fromCols_mulVec_sumElim]
    have hu_eq : Y₀ *ᵥ α.ofLp = u.ofLp := by
      have h1 : (Y₀.toEuclideanLin α).ofLp = Y₀ *ᵥ α.ofLp := by simp [Matrix.toLin'_apply]
      rw [← h1, hα]
    have hv_eq : N₀ᵀ *ᵥ β = v.ofLp := by
      have hsum_b : (⟨v, hv_mem⟩ : ↥Uᗮ) = ∑ i : Fin (n - m), β i • b i := (b.sum_repr _).symm
      have hv_val : v = ∑ i : Fin (n - m), β i • (b i).1 := by
        simpa using congrArg Subtype.val hsum_b
      ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j) hv_val
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at hj
      rw [hj]
      simp [N₀, Matrix.mulVec, dotProduct, mul_comm]
    rw [hu_eq, hv_eq]
    exact congrArg WithLp.ofLp huv

/-- Any matrix $N_0$ satisfying `IsInitialNullBasis Y₀ N₀` has injective `N₀ᵀ.mulVec`. -/
theorem mulVec_injective_transpose_of_isInitialNullBasis {n m : ℕ}
    {Y₀ : Matrix (Fin n) (Fin m) ℝ} {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ}
    (hN₀ : IsInitialNullBasis Y₀ N₀) : Function.Injective N₀ᵀ.mulVec := by
  by_cases hmn : m ≤ n
  · let M := Matrix.fromCols Y₀ N₀ᵀ
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : Module.finrank ℝ (Fin m ⊕ Fin (n - m) → ℝ) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hrk : Module.finrank ℝ (LinearMap.range M.mulVecLin) = n := hN₀.2
    rw [hdom, hrk] at hdim
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    have hinjM : Function.Injective M.mulVec :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    intro v₁ v₂ hv
    have hM_eq : M *ᵥ Sum.elim (0 : Fin m → ℝ) v₁ = M *ᵥ Sum.elim (0 : Fin m → ℝ) v₂ := by
      simp [M, hv]
    have hsum := hinjM hM_eq
    funext i
    exact congrFun hsum (Sum.inr i)
  · intro v₁ v₂ _
    funext i
    exact False.elim (by have := i.isLt; omega)

/-- Any matrix $N_0$ satisfying `IsInitialNullBasis Y₀ N₀` satisfies `(N₀ * N₀ᵀ).PosDef`. -/
theorem posDef_mul_transpose_of_isInitialNullBasis {n m : ℕ}
    {Y₀ : Matrix (Fin n) (Fin m) ℝ} {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ}
    (hN₀ : IsInitialNullBasis Y₀ N₀) : (N₀ * N₀ᵀ).PosDef := by
  have hrk : N₀ᵀ.rank = n - m :=
    rank_eq_iff_mulVec_injective.mpr (mulVec_injective_transpose_of_isInitialNullBasis hN₀)
  simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_of_rank_eq hrk

/-- Rectangular null-space factorization: if $Y_t \in \mathbb{R}^{n \times m}$ has rank $m$,
$N_t \in \mathbb{R}^{(n - m) \times n}$ satisfies $N_t Y_t = 0$ and injective `N_tᵀ.mulVec`,
then $N_t N_t^\top$ is invertible, right-multiplication by $N_t$ is injective, and any rectangular
matrix $Z \in \mathbb{R}^{p \times n}$ satisfies $Z Y_t = 0$ if and only if
$Z = Z N_t^\top (N_t N_t^\top)^{-1} N_t$. -/
private lemma eq_mul_nullSpace_of_mul_eq_zero {n m p : ℕ}
    {Yt : Matrix (Fin n) (Fin m) ℝ} {Nt : Matrix (Fin (n - m)) (Fin n) ℝ}
    (hYt : Yt.rank = m) (hNY : Nt * Yt = 0) (hNt_inj : Function.Injective Ntᵀ.mulVec) :
    (Nt * Ntᵀ).PosDef ∧
      (∀ R₁ R₂ : Matrix (Fin p) (Fin (n - m)) ℝ, R₁ * Nt = R₂ * Nt → R₁ = R₂) ∧
      (∀ Z : Matrix (Fin p) (Fin n) ℝ,
        Z * Yt = 0 → Z = Z * Ntᵀ * (Nt * Ntᵀ)⁻¹ * Nt) := by
  have hNt_rk : Ntᵀ.rank = n - m := rank_eq_iff_mulVec_injective.mpr hNt_inj
  have hPD : (Nt * Ntᵀ).PosDef := by
    simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_of_rank_eq hNt_rk
  have hdet : IsUnit (Nt * Ntᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hcancel : ∀ R₁ R₂ : Matrix (Fin p) (Fin (n - m)) ℝ, R₁ * Nt = R₂ * Nt → R₁ = R₂ := by
    intro R₁ R₂ hEq
    have hmul := congrArg (fun X ↦ X * Ntᵀ * (Nt * Ntᵀ)⁻¹) hEq
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using hmul
  refine ⟨hPD, hcancel, fun Z hZY ↦ ?_⟩
  have hm_le : m ≤ n := le_of_rank_eq hYt
  have hYt_inj : Function.Injective Yt.mulVec := rank_eq_iff_mulVec_injective.mp hYt
  let M : Matrix (Fin n) (Fin m ⊕ Fin (n - m)) ℝ := Matrix.fromCols Yt Ntᵀ
  have hM_inj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    change M *ᵥ w = 0 at hw
    let u : Fin m → ℝ := w ∘ Sum.inl
    let v : Fin (n - m) → ℝ := w ∘ Sum.inr
    have hw_eq : w = Sum.elim u v := by ext (_ | _) <;> rfl
    rw [hw_eq, Matrix.fromCols_mulVec_sumElim] at hw
    have horth : (Ntᵀ *ᵥ v) ⬝ᵥ (Yt *ᵥ u) = 0 := by
      calc (Ntᵀ *ᵥ v) ⬝ᵥ (Yt *ᵥ u)
        _ = (v ᵥ* Nt) ⬝ᵥ (Yt *ᵥ u) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (Nt *ᵥ (Yt *ᵥ u)) := (Matrix.dotProduct_mulVec v Nt (Yt *ᵥ u)).symm
        _ = v ⬝ᵥ ((Nt * Yt) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hNY, Matrix.zero_mulVec, dotProduct_zero]
    have hv0 : Ntᵀ *ᵥ v = 0 := by
      have hdot := congrArg ((Ntᵀ *ᵥ v) ⬝ᵥ ·) hw
      rw [dotProduct_add, horth, zero_add, dotProduct_zero, dotProduct_self_eq_zero] at hdot
      exact hdot
    have hv_zero : v = 0 := hNt_inj (by simpa using hv0)
    have hu_zero : u = 0 := by
      rw [hv_zero, Matrix.mulVec_zero, add_zero] at hw
      exact hYt_inj (by simpa using hw)
    rw [hw_eq, hu_zero, hv_zero]
    ext (_ | _) <;> rfl
  have hM_surj : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : Module.finrank ℝ (Fin m ⊕ Fin (n - m) → ℝ) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hM_inj)
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) = n
    omega
  set D : Matrix (Fin p) (Fin n) ℝ := Z - Z * Ntᵀ * (Nt * Ntᵀ)⁻¹ * Nt
  have hDY : D * Yt = 0 := by
    simp [D, Matrix.sub_mul, Matrix.mul_assoc, hZY, hNY]
  have hDNt : D * Ntᵀ = 0 := by
    calc D * Ntᵀ
      _ = Z * Ntᵀ - Z * Ntᵀ * ((Nt * Ntᵀ)⁻¹ * (Nt * Ntᵀ)) := by
          simp [D, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]
  have hDM : D * M = 0 := by
    simp [M, Matrix.mul_fromCols, hDY, hDNt]
  suffices hD0 : D = 0 by exact sub_eq_zero.mp hD0
  ext i j
  obtain ⟨w, hw⟩ := hM_surj (Pi.single j 1)
  have h1 := congrArg (fun v : Fin p → ℝ ↦ v i) (congrArg (D *ᵥ ·) hw)
  rw [Matrix.mulVec_mulVec, hDM, Matrix.zero_mulVec] at h1
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply, Matrix.zero_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1.symm

end FullColumnRankAndNullBasis

/-! ### Problem 2 (Pure Kinetic Energy) and Problem 3 (Weighted Attention Augmentation) -/

section Problem2AndProblem3

/-- Admissibility of a pair `(K, Φ)` for the pure kinetic-energy tracer steering problem:
`K` is square-integrable on `[0, 1]`, `(K, Φ)` satisfies the state-transition dynamics, the
marginal covariance constraints hold at `t ∈ {0, 1}`, the tracer trajectory constraint
`Y t = Φ t * Y 0` holds on `[0, 1]`, and the kinetic-energy integrand is interval-integrable on
`[0, 1]`. -/
def IsAdmissibleProblem2 {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSquareIntegrableOn K ∧
    IsStateTransitionPair K Φ ∧
    (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
    IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1

/-- Definitional unfolding of `IsAdmissibleProblem2`. -/
theorem isAdmissibleProblem2_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleProblem2 S₀ S₁ Y K Φ =
      (IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
        IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1) := rfl

@[simp, grind =]
theorem isAdmissibleProblem2_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsAdmissibleProblem2 S₀ S₁ Y K Φ ↔
      IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
        IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1 :=
  Iff.rfl

/-- Absolute optimality of `(Kstar, Φstar)` for the pure kinetic-energy tracer steering problem. -/
def IsOptimalProblem2 {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsAdmissibleProblem2 S₀ S₁ Y Kstar Φstar ∧
    ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsAdmissibleProblem2 S₀ S₁ Y K Φ →
        kineticEnergyCost S₀ Kstar Φstar ≤ kineticEnergyCost S₀ K Φ

/-- Definitional unfolding of `IsOptimalProblem2`. -/
theorem isOptimalProblem2_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalProblem2 S₀ S₁ Y Kstar Φstar =
      (IsAdmissibleProblem2 S₀ S₁ Y Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem2 S₀ S₁ Y K Φ →
            kineticEnergyCost S₀ Kstar Φstar ≤ kineticEnergyCost S₀ K Φ) := rfl

@[simp, grind =]
theorem isOptimalProblem2_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOptimalProblem2 S₀ S₁ Y Kstar Φstar ↔
      IsAdmissibleProblem2 S₀ S₁ Y Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem2 S₀ S₁ Y K Φ →
            kineticEnergyCost S₀ Kstar Φstar ≤ kineticEnergyCost S₀ K Φ := Iff.rfl

/-- Attention-augmented control cost functional $J_{\mathrm{KE}} + \varepsilon J_{\mathrm{A}}$. -/
noncomputable def problem3Cost {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  kineticEnergyCost S₀ K Φ + ε * attentionCost K

/-- Definitional unfolding of `problem3Cost`. -/
theorem problem3Cost_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    problem3Cost S₀ ε K Φ = kineticEnergyCost S₀ K Φ + ε * attentionCost K := rfl

/-- Combined single-integral matrix-trace representation of `problem3Cost`:
$\frac{1}{2} \int_0^1 \mathrm{tr}(K_t (\Phi_t S_0 \Phi_t^\top + \varepsilon I) K_t^\top)\,dt$. -/
theorem problem3Cost_eq_integral_trace {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK : IsSquareIntegrableOn K)
    (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1)) :
    problem3Cost S₀ ε K Φ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (K t * (Φ t * S₀ * (Φ t)ᵀ + ε • 1) * (K t)ᵀ).trace := by
  have hi_ke : IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1 :=
    intervalIntegrable_kineticEnergy_integrand S₀ hK hΦ
  have hi_att : IntervalIntegrable (fun t ↦ (K t * (K t)ᵀ).trace) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      hK.integrableOn_trace_mul_transpose
  have hpt : (fun t ↦ (K t * (Φ t * S₀ * (Φ t)ᵀ + ε • 1) * (K t)ᵀ).trace) =
      fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace + ε * (K t * (K t)ᵀ).trace := by
    ext t
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.mul_assoc]
  rw [problem3Cost_def, kineticEnergyCost_def, attentionCost_def, hpt,
    intervalIntegral.integral_add hi_ke (hi_att.const_mul ε), intervalIntegral.integral_const_mul]
  ring

/-- Admissibility of a pair `(K, Φ)` for the attention-augmented tracer steering problem:
`K` is square-integrable on `[0, 1]`, `(K, Φ)` satisfies the state-transition dynamics, the
marginal covariance constraints hold at `t ∈ {0, 1}`, the tracer trajectory constraint
`Y t = Φ t * Y 0` holds on `[0, 1]`, and the combined cost integrand is interval-integrable on
`[0, 1]`. -/
def IsAdmissibleProblem3 {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (ε : ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSquareIntegrableOn K ∧
    IsStateTransitionPair K Φ ∧
    (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
    IntervalIntegrable
      (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace + ε * (K t * (K t)ᵀ).trace)
      volume 0 1

/-- Definitional unfolding of `IsAdmissibleProblem3`. -/
theorem isAdmissibleProblem3_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleProblem3 S₀ S₁ Y ε K Φ =
      (IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
        IntervalIntegrable
          (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace + ε * (K t * (K t)ᵀ).trace)
          volume 0 1) := rfl

@[simp, grind =]
theorem isAdmissibleProblem3_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {ε : ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsAdmissibleProblem3 S₀ S₁ Y ε K Φ ↔
      IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) ∧
        IntervalIntegrable
          (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace + ε * (K t * (K t)ᵀ).trace)
          volume 0 1 := Iff.rfl

/-- Absolute optimality of `(Kstar, Φstar)` for the attention-augmented tracer steering problem. -/
def IsOptimalProblem3 {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (ε : ℝ)
    (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsAdmissibleProblem3 S₀ S₁ Y ε Kstar Φstar ∧
    ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsAdmissibleProblem3 S₀ S₁ Y ε K Φ →
        problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ

/-- Definitional unfolding of `IsOptimalProblem3`. -/
theorem isOptimalProblem3_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar =
      (IsAdmissibleProblem3 S₀ S₁ Y ε Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem3 S₀ S₁ Y ε K Φ →
            problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ) := rfl

@[simp, grind =]
theorem isOptimalProblem3_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {ε : ℝ} {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar ↔
      IsAdmissibleProblem3 S₀ S₁ Y ε Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem3 S₀ S₁ Y ε K Φ →
            problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ := Iff.rfl

end Problem2AndProblem3

/-! ### Null-Space Control Parameterization and Reduced Reformulation -/

section NullSpaceParameterization

/-- Instantaneous tracer projection gain $M_t := \dot{Y}_t (Y_t^\top Y_t)^{-1} Y_t^\top$. -/
noncomputable def tracerProjGain {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  timeDeriv Y t * ((Y t)ᵀ * Y t)⁻¹ * (Y t)ᵀ

/-- Definitional unfolding of `tracerProjGain`. -/
theorem tracerProjGain_def {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    tracerProjGain Y t = timeDeriv Y t * ((Y t)ᵀ * Y t)⁻¹ * (Y t)ᵀ := rfl

@[simp, grind =]
theorem tracerProjGain_apply {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    tracerProjGain Y t = timeDeriv Y t * ((Y t)ᵀ * Y t)⁻¹ * (Y t)ᵀ := rfl

/-- Along any full-column-rank tracer curve, `tracerProjGain Y t * Y t = timeDeriv Y t` on
`[0, 1]`. -/
theorem tracerProjGain_mul_self {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_rk : IsFullColumnRankCurve Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tracerProjGain Y t * Y t = timeDeriv Y t := by
  have hdet : IsUnit ((Y t)ᵀ * Y t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_of_rank_eq (hY_rk t ht))
  calc timeDeriv Y t * ((Y t)ᵀ * Y t)⁻¹ * (Y t)ᵀ * Y t
    _ = timeDeriv Y t * (((Y t)ᵀ * Y t)⁻¹ * ((Y t)ᵀ * Y t)) := by simp [Matrix.mul_assoc]
    _ = timeDeriv Y t := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Continuity of `tracerProjGain Y` on `[0, 1]` for any `C¹` full-column-rank tracer curve `Y`. -/
theorem continuousOn_tracerProjGain {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y) :
    ContinuousOn (tracerProjGain Y) (Icc (0 : ℝ) 1) := by
  have hYt : ContinuousOn (fun t ↦ (Y t)ᵀ) (Icc (0 : ℝ) 1) :=
    (matrixTransposeCLM (p := Fin n) (q := Fin m)).continuous.comp_continuousOn hY_c1.continuousOn
  have hGram : ContinuousOn (fun t ↦ (Y t)ᵀ * Y t) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul hYt hY_c1.continuousOn
  have hInv : ContinuousOn (fun t ↦ ((Y t)ᵀ * Y t)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hGram fun t ht ↦ isUnit_transpose_mul_of_rank_eq (hY_rk t ht)
  exact continuousOn_matrix_mul (continuousOn_matrix_mul hY_c1.continuousOn_timeDeriv hInv) hYt

/-- Square-integrability of `tracerProjGain Y` on `[0, 1]` for any `C¹` full-column-rank tracer
curve `Y`. -/
theorem isSquareIntegrableOn_tracerProjGain {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y) :
    IsSquareIntegrableOn (tracerProjGain Y) :=
  isSquareIntegrableOn_of_continuousOn (continuousOn_tracerProjGain hY_c1 hY_rk)

/-- Co-moving null-space basis curve $N_t := N_0 \Psi_t^{-1}$ solving $\dot{N}_t = -N_t M_t$ from
initial value $N_0$, where $\Psi_t$ is the state-transition matrix of $M_t$. -/
noncomputable def nullSpaceCurve {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (t : ℝ) : Matrix (Fin (n - m)) (Fin n) ℝ :=
  N₀ * (stateTransition (tracerProjGain Y) t)⁻¹

/-- Definitional unfolding of `nullSpaceCurve`. -/
theorem nullSpaceCurve_def {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (t : ℝ) :
    nullSpaceCurve Y N₀ t = N₀ * (stateTransition (tracerProjGain Y) t)⁻¹ := rfl

@[simp, grind =]
theorem nullSpaceCurve_zero {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) :
    nullSpaceCurve Y N₀ 0 = N₀ := by
  simp [nullSpaceCurve]

/-- `nullSpaceCurve Y N₀` is continuously differentiable on `[0, 1]` whenever `Y` is `C¹` and has
full column rank on `[0, 1]`. -/
theorem isC1Curve_nullSpaceCurve {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) :
    IsC1Curve (nullSpaceCurve Y N₀) := by
  obtain ⟨hc1_st, _, _⟩ :=
    isC1Curve_and_isStateTransitionPair_of_continuousOn (continuousOn_tracerProjGain hY_c1 hY_rk)
  have hc1_inv : IsC1Curve (fun t ↦ (stateTransition (tracerProjGain Y) t)⁻¹) :=
    hc1_st.inv fun t ht ↦ isUnit_stateTransition (tracerProjGain Y) ht
  have hc1_const : IsC1Curve (fun _ : ℝ ↦ N₀) := contDiff_const.contDiffOn
  exact hc1_const.mul hc1_inv

/-- Continuity of `nullSpaceCurve Y N₀` on `[0, 1]`. -/
theorem continuousOn_nullSpaceCurve {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) :
    ContinuousOn (nullSpaceCurve Y N₀) (Icc (0 : ℝ) 1) := by
  have hinv : ContinuousOn (fun t ↦ (stateTransition (tracerProjGain Y) t)⁻¹) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_inv_stateTransition (tracerProjGain Y)).continuousOn
  exact continuousOn_matrix_mul continuousOn_const hinv

/-- Differential equation $\dot{N}_t = -N_t M_t$ satisfied by `nullSpaceCurve Y N₀` at every
`t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_nullSpaceCurve {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (nullSpaceCurve Y N₀)
      (-nullSpaceCurve Y N₀ t * tracerProjGain Y t) (Icc (0 : ℝ) 1) t := by
  set M := tracerProjGain Y
  set Ψ := stateTransition M
  obtain ⟨hc1_Ψ, hPair, _⟩ :=
    isC1Curve_and_isStateTransitionPair_of_continuousOn (continuousOn_tracerProjGain hY_c1 hY_rk)
  have hd_Ψ : HasDerivWithinAt Ψ (M t * Ψ t) (Icc (0 : ℝ) 1) t :=
    hPair.hasDerivWithinAt ht (hc1_Ψ.differentiableOn t ht)
  have hd_inv : HasDerivWithinAt (fun s ↦ (Ψ s)⁻¹)
      (-(Ψ t)⁻¹ * (M t * Ψ t) * (Ψ t)⁻¹) (Icc (0 : ℝ) 1) t :=
    hasDerivWithinAt_matrix_inv hd_Ψ (isUnit_stateTransition M ht)
  have hd_prod := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) N₀) hd_inv
  refine hd_prod.congr_deriv ?_
  have hdet : IsUnit (Ψ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition M ht)
  rw [Matrix.zero_mul, zero_add]
  calc N₀ * (-(Ψ t)⁻¹ * (M t * Ψ t) * (Ψ t)⁻¹)
    _ = -(N₀ * (Ψ t)⁻¹) * M t * (Ψ t * (Ψ t)⁻¹) := by simp [Matrix.mul_assoc]
    _ = -nullSpaceCurve Y N₀ t * M t := by
        rw [Matrix.mul_nonsing_inv (Ψ t) hdet, Matrix.mul_one, nullSpaceCurve_def]

/-- `timeDeriv` of `nullSpaceCurve Y N₀` on `[0, 1]`. -/
theorem timeDeriv_nullSpaceCurve {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    timeDeriv (nullSpaceCurve Y N₀) t = -nullSpaceCurve Y N₀ t * tracerProjGain Y t :=
  timeDeriv_eq_of_hasDerivWithinAt ht (hasDerivWithinAt_nullSpaceCurve hY_c1 hY_rk N₀ ht)

/-- Uniqueness of the initial-value problem $\dot{N}_t = -N_t M_t$, $N_0 = N_0$ on `[0, 1]`: any
absolutely continuous matrix curve `N` satisfying `N 0 = N₀` and
`HasDerivAt N (-N t * tracerProjGain Y t) t` almost everywhere on `[0, 1]` agrees with
`nullSpaceCurve Y N₀` everywhere on `[0, 1]`. -/
theorem eqOn_nullSpaceCurve_of_ivp {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {N : ℝ → Matrix (Fin (n - m)) (Fin n) ℝ}
    (hN_ac : AbsolutelyContinuousOnInterval N 0 1) (hN0 : N 0 = N₀)
    (hN_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt N (-N t * tracerProjGain Y t) t) :
    EqOn N (nullSpaceCurve Y N₀) (Icc (0 : ℝ) 1) := by
  set M := tracerProjGain Y
  set Ψ := stateTransition M
  have hM_int : IntegrableOn M (Icc (0 : ℝ) 1) :=
    (continuousOn_tracerProjGain hY_c1 hY_rk).integrableOn_Icc
  have hmul_c1 : ContDiff ℝ 1
      (fun p : Matrix (Fin (n - m)) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
    (isBoundedBilinearMap_matrix_mul (p := Fin (n - m)) (q := Fin n) (r := Fin n)).contDiff
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ N s * Ψ s) 0 1 :=
    (hN_ac.prodMk (absolutelyContinuousOnInterval_stateTransition (K := M))).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin (n - m)) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2)
      fun _ _ ↦ hmul_c1.contDiffAt
  have hprod_zero : ∀ᵐ s, s ∈ uIcc (0 : ℝ) 1 → HasDerivAt (fun τ ↦ N τ * Ψ τ) 0 s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hN_ae,
      (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_stateTransition hM_int)]
      with s hdN hdΨ hmem
    rw [uIcc_of_le zero_le_one] at hmem
    refine (hasDerivAt_matrix_mul (hdN hmem) (hdΨ hmem)).congr_deriv ?_
    simp [Matrix.mul_assoc]
  obtain ⟨C, hC⟩ := hprod_ac.const_of_ae_hasDerivAt_zero hprod_zero
  have hC0 : C = N₀ := by
    have h0 := hC 0 left_mem_uIcc
    simpa [Ψ, hN0] using h0.symm
  intro t ht
  have ht_eq : N t * Ψ t = N₀ := by
    rw [← hC0]
    exact hC t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  have hdet : IsUnit (Ψ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition M ht)
  calc N t
    _ = (N t * Ψ t) * (Ψ t)⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right (A := Ψ t) (N t) hdet).symm
    _ = nullSpaceCurve Y N₀ t := by rw [ht_eq, nullSpaceCurve_def]

/-- Co-moving orthogonality $N_t Y_t = 0$ for every $t \in [0, 1]$ whenever $N_0 Y_0 = 0$. -/
theorem nullSpaceCurve_mul_tracer_eq_zero {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hNY₀ : N₀ * Y 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nullSpaceCurve Y N₀ t * Y t = 0 := by
  let F : ℝ → Matrix (Fin (n - m)) (Fin m) ℝ := fun s ↦ nullSpaceCurve Y N₀ s * Y s
  have hF_c1 : IsC1Curve F := (isC1Curve_nullSpaceCurve hY_c1 hY_rk N₀).mul hY_c1
  have hF_zero : ∀ᵐ s, s ∈ uIcc (0 : ℝ) 1 → HasDerivAt F 0 s := by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne0, hne1] with s hs0 hs1 hmem
    rw [uIcc_of_le zero_le_one] at hmem
    have hoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1.lt_of_ne' hs0, hmem.2.lt_of_ne hs1⟩
    have hdN : HasDerivAt (nullSpaceCurve Y N₀)
        (-nullSpaceCurve Y N₀ s * tracerProjGain Y s) s :=
      (hasDerivWithinAt_nullSpaceCurve hY_c1 hY_rk N₀ hmem).hasDerivAt (Icc_mem_nhds hoo.1 hoo.2)
    have hdY : HasDerivAt Y (timeDeriv Y s) s := hY_c1.hasDerivAt_timeDeriv_of_mem_Ioo hoo
    refine (hasDerivAt_matrix_mul hdN hdY).congr_deriv ?_
    rw [Matrix.mul_assoc (-nullSpaceCurve Y N₀ s), tracerProjGain_mul_self hY_rk hmem]
    simp
  obtain ⟨C, hC⟩ := hF_c1.absolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero hF_zero
  have hC0 : C = 0 := by
    have h0 := hC 0 left_mem_uIcc
    simpa [F, hNY₀] using h0.symm
  rw [← hC0]
  exact hC t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)

/-- Pointwise injectivity of `(nullSpaceCurve Y N₀ t)ᵀ.mulVec` on `[0, 1]` whenever
`IsInitialNullBasis (Y 0) N₀` holds. -/
theorem mulVec_injective_transpose_nullSpaceCurve {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hN₀ : IsInitialNullBasis (Y 0) N₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (nullSpaceCurve Y N₀ t)ᵀ.mulVec := by
  set Ψt := stateTransition (tracerProjGain Y) t
  have hΨ_unit : IsUnit Ψt := isUnit_stateTransition (tracerProjGain Y) ht
  have hInvt_unit : IsUnit (Ψt⁻¹)ᵀ :=
    transpose_mem_glSet (inv_mem_glSet hΨ_unit)
  have hinj_inv : Function.Injective ((Ψt⁻¹)ᵀ *ᵥ ·) :=
    Matrix.mulVec_injective_iff_isUnit.mpr hInvt_unit
  have hinj_N₀ : Function.Injective N₀ᵀ.mulVec :=
    mulVec_injective_transpose_of_isInitialNullBasis hN₀
  intro v₁ v₂ hv
  have htr : (nullSpaceCurve Y N₀ t)ᵀ = (Ψt⁻¹)ᵀ * N₀ᵀ := by
    simp [nullSpaceCurve, Ψt, Matrix.transpose_mul]
  rw [htr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
  exact hinj_N₀ (hinj_inv hv)

/-- For any positive-definite matrix $B \in \mathrm{Sym}^+(n)$ and any $t \in [0, 1]$, the
compressed matrix $N_t B N_t^\top$ is positive definite whenever `IsInitialNullBasis (Y 0) N₀`
holds. -/
theorem posDef_nullSpaceCurve_conj {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hN₀ : IsInitialNullBasis (Y 0) N₀) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (nullSpaceCurve Y N₀ t * B * (nullSpaceCurve Y N₀ t)ᵀ).PosDef := by
  set Nt := nullSpaceCurve Y N₀ t
  have hinj : Function.Injective Ntᵀ.mulVec := mulVec_injective_transpose_nullSpaceCurve hN₀ ht
  have hB_symm : Bᵀ = B := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp [Matrix.transpose_mul, hB_symm, Matrix.mul_assoc]
  · have hne : Ntᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hdot : star x ⬝ᵥ (Nt * B * Ntᵀ) *ᵥ x = (Ntᵀ *ᵥ x) ⬝ᵥ (B *ᵥ (Ntᵀ *ᵥ x)) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot]
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hne

/-- Positive definiteness of $N_t N_t^\top$ along `[0, 1]`. -/
theorem posDef_nullSpaceCurve_mul_transpose {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hN₀ : IsInitialNullBasis (Y 0) N₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (nullSpaceCurve Y N₀ t * (nullSpaceCurve Y N₀ t)ᵀ).PosDef := by
  simpa using posDef_nullSpaceCurve_conj (Y := Y) hN₀ Matrix.PosDef.one ht

/-- Invertibility of $N_t N_t^\top$ along `[0, 1]`. -/
theorem isUnit_nullSpaceCurve_mul_transpose {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hN₀ : IsInitialNullBasis (Y 0) N₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (nullSpaceCurve Y N₀ t * (nullSpaceCurve Y N₀ t)ᵀ) :=
  (posDef_nullSpaceCurve_mul_transpose hN₀ ht).isUnit

/-- Parameterized gain $K_t = M_t + R_t N_t$ for the reduced tracer-steering control problem. -/
noncomputable def problem3Gain {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  tracerProjGain Y t + R t * nullSpaceCurve Y N₀ t

/-- Definitional unfolding of `problem3Gain`. -/
theorem problem3Gain_def {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ) (t : ℝ) :
    problem3Gain Y N₀ R t = tracerProjGain Y t + R t * nullSpaceCurve Y N₀ t := rfl

@[simp, grind =]
theorem problem3Gain_apply {n m : ℕ} (Y : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ) (t : ℝ) :
    problem3Gain Y N₀ R t = tracerProjGain Y t + R t * nullSpaceCurve Y N₀ t := rfl

/-- Admissibility of `(K, Φ)` for the reduced reformulation:
(1) covariance endpoint constraints at `t ∈ {0, 1}`,
(2) terminal tracer displacement `Y 1 = Φ 1 * Y 0`,
(3) existence of an almost-everywhere unique square-integrable reduced control `R` on `[0, 1]`
such that `K t = problem3Gain Y N₀ R t` almost everywhere on `[0, 1]`, and
(4) the Carathéodory state-transition condition `IsStateTransitionPair K Φ`. -/
def IsAdmissibleProblem3Prime {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
    Y 1 = Φ 1 * Y 0 ∧
    (∃ R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
      IsSquareIntegrableOn R ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R t) ∧
      ∀ R' : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
        IsSquareIntegrableOn R' →
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R' t) →
            R' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] R) ∧
    IsStateTransitionPair K Φ

/-- Definitional unfolding of `IsAdmissibleProblem3Prime`. -/
theorem isAdmissibleProblem3Prime_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ)
    (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ =
      ((S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        Y 1 = Φ 1 * Y 0 ∧
        (∃ R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
          IsSquareIntegrableOn R ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R t) ∧
          ∀ R' : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
            IsSquareIntegrableOn R' →
              (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R' t) →
                R' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] R) ∧
        IsStateTransitionPair K Φ) := rfl

@[simp, grind =]
theorem isAdmissibleProblem3Prime_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ ↔
      (S₀ = Φ 0 * S₀ * (Φ 0)ᵀ ∧ S₁ = Φ 1 * S₀ * (Φ 1)ᵀ) ∧
        Y 1 = Φ 1 * Y 0 ∧
        (∃ R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
          IsSquareIntegrableOn R ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R t) ∧
          ∀ R' : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
            IsSquareIntegrableOn R' →
              (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R' t) →
                R' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] R) ∧
        IsStateTransitionPair K Φ := Iff.rfl

/-- Absolute optimality of `(Kstar, Φstar)` for the reduced reformulation. -/
def IsOptimalProblem3Prime {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (ε : ℝ)
    (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsAdmissibleProblem3Prime S₀ S₁ Y N₀ Kstar Φstar ∧
    ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ →
        problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ

/-- Definitional unfolding of `IsOptimalProblem3Prime`. -/
theorem isOptimalProblem3Prime_def {n m : ℕ} (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin m) ℝ) (N₀ : Matrix (Fin (n - m)) (Fin n) ℝ) (ε : ℝ)
    (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar =
      (IsAdmissibleProblem3Prime S₀ S₁ Y N₀ Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ →
            problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ) := rfl

@[simp, grind =]
theorem isOptimalProblem3Prime_iff {n m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar ↔
      IsAdmissibleProblem3Prime S₀ S₁ Y N₀ Kstar Φstar ∧
        ∀ K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ →
            problem3Cost S₀ ε Kstar Φstar ≤ problem3Cost S₀ ε K Φ := Iff.rfl

/-- Continuity of the right-pseudoinverse factor $t \mapsto N_t^\top (N_t N_t^\top)^{-1}$ on
`[0, 1]`. -/
private lemma continuousOn_nullSpaceRightPinverse {n m : ℕ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} (hN₀ : IsInitialNullBasis (Y 0) N₀) :
    ContinuousOn
      (fun t ↦ (nullSpaceCurve Y N₀ t)ᵀ *
        (nullSpaceCurve Y N₀ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹)
      (Icc (0 : ℝ) 1) := by
  have hN : ContinuousOn (nullSpaceCurve Y N₀) (Icc (0 : ℝ) 1) :=
    continuousOn_nullSpaceCurve Y N₀
  have hNt : ContinuousOn (fun t ↦ (nullSpaceCurve Y N₀ t)ᵀ) (Icc (0 : ℝ) 1) :=
    (matrixTransposeCLM (p := Fin (n - m)) (q := Fin n)).continuous.comp_continuousOn hN
  have hInv : ContinuousOn
      (fun t ↦ (nullSpaceCurve Y N₀ t * (nullSpaceCurve Y N₀ t)ᵀ)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv (continuousOn_matrix_mul hN hNt)
      fun t ht ↦ isUnit_nullSpaceCurve_mul_transpose hN₀ ht
  exact continuousOn_matrix_mul hNt hInv

/-- **Characterization of admissible curves via the co-moving null-space parameterization**:
for any `C¹` full-column-rank tracer curve `Y` and initial null-space basis `N₀`, a pair `(K, Φ)`
is admissible for the attention-augmented tracer problem if and only if it satisfies the four
conditions of `IsAdmissibleProblem3Prime`. -/
theorem isAdmissibleProblem3_iff_isAdmissibleProblem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (hN₀ : IsInitialNullBasis (Y 0) N₀) :
    IsAdmissibleProblem3 S₀ S₁ Y ε K Φ ↔ IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ := by
  set M := tracerProjGain Y
  set N := nullSpaceCurve Y N₀
  have hM_sq : IsSquareIntegrableOn M := isSquareIntegrableOn_tracerProjGain hY_c1 hY_rk
  have hN_cont : ContinuousOn N (Icc (0 : ℝ) 1) := continuousOn_nullSpaceCurve Y N₀
  constructor
  · rintro ⟨hK_sq, hPair, hCov, hTr, _⟩
    have hY1 : Y 1 = Φ 1 * Y 0 := hTr 1 (right_mem_Icc.mpr zero_le_one)
    have hdyn_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), timeDeriv Y t = K t * Y t :=
      (tracer_deriv_of_isStateTransitionPair hY_c1 hPair hTr).2
    let Q : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ := fun t ↦ (N t)ᵀ * (N t * (N t)ᵀ)⁻¹
    let R : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ := fun t ↦ (K t - M t) * Q t
    have hR_sq : IsSquareIntegrableOn R :=
      (hK_sq.sub hM_sq).mul_continuousOn (continuousOn_nullSpaceRightPinverse hN₀)
    have hK_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hdyn_ae] with t ht hdt
      have hZY : (K t - M t) * Y t = 0 := by
        rw [Matrix.sub_mul, ← hdt, tracerProjGain_mul_self hY_rk ht, sub_self]
      have hfact := (eq_mul_nullSpace_of_mul_eq_zero (p := n) (hY_rk t ht)
        (nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht)
        (mulVec_injective_transpose_nullSpaceCurve hN₀ ht)).2.2 (K t - M t) hZY
      have hRN : R t * N t = K t - M t := by
        simpa only [R, Q, Matrix.mul_assoc] using hfact.symm
      rw [problem3Gain_apply, hRN, add_sub_cancel]
    have hR_uniq : ∀ R' : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ,
        IsSquareIntegrableOn R' →
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), K t = problem3Gain Y N₀ R' t) →
            R' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] R := by
      intro R' _ hK_R'
      filter_upwards [ae_restrict_mem measurableSet_Icc, hK_ae, hK_R'] with t ht h1 h2
      have hmul_eq : R' t * N t = R t * N t :=
        add_left_cancel (by simpa only [problem3Gain_apply] using h2.symm.trans h1)
      exact (eq_mul_nullSpace_of_mul_eq_zero (p := n) (hY_rk t ht)
        (nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht)
        (mulVec_injective_transpose_nullSpaceCurve hN₀ ht)).2.1 (R' t) (R t) hmul_eq
    exact ⟨hCov, hY1, ⟨R, hR_sq, hK_ae, hR_uniq⟩, hPair⟩
  · rintro ⟨hCov, _, ⟨R, hR_sq, hK_ae, _⟩, hPair⟩
    have hGain_sq : IsSquareIntegrableOn (problem3Gain Y N₀ R) :=
      hM_sq.add (hR_sq.mul_continuousOn hN_cont)
    have hK_sq : IsSquareIntegrableOn K :=
      hGain_sq.congr_ae (EventuallyEq.symm hK_ae)
    have hdyn_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), timeDeriv Y t = K t * Y t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hK_ae] with t ht hKt
      rw [hKt, problem3Gain_apply, Matrix.add_mul, tracerProjGain_mul_self hY_rk ht,
        Matrix.mul_assoc, nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht,
        Matrix.mul_zero, add_zero]
    have hTr : ∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0 :=
      tracer_eq_of_isStateTransitionPair hY_c1 hPair hdyn_ae
    have hi_ke :
        IntervalIntegrable (fun t ↦ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1 :=
      intervalIntegrable_kineticEnergy_integrand S₀ hK_sq hPair.continuousOn
    have hi_att : IntervalIntegrable (fun t ↦ (K t * (K t)ᵀ).trace) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        hK_sq.integrableOn_trace_mul_transpose
    exact ⟨hK_sq, hPair, hCov, hTr, hi_ke.add (hi_att.const_mul ε)⟩

/-- Exact equivalence of absolute minimizers between the original attention-augmented tracer
problem and its reduced null-space reformulation. -/
theorem isOptimalProblem3_iff_isOptimalProblem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hY_c1 : IsC1Curve Y) (hY_rk : IsFullColumnRankCurve Y)
    (hN₀ : IsInitialNullBasis (Y 0) N₀) :
    IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar ↔
      IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar := by
  have hadm_iff : ∀ K Φ,
      IsAdmissibleProblem3 S₀ S₁ Y ε K Φ ↔ IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ :=
    fun _ _ ↦ isAdmissibleProblem3_iff_isAdmissibleProblem3Prime hY_c1 hY_rk hN₀
  simp_rw [isOptimalProblem3_iff, isOptimalProblem3Prime_iff, hadm_iff]

end NullSpaceParameterization

/-! ### Existence of Optimal Solutions via $L^2([0, 1])$ Weak Compactness -/

section ExistenceOfSolutions

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) : ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma trace_quad_nonneg_of_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ (A * B * Aᵀ).trace := by
  have hrow : ∀ i : Fin n, (A * B * Aᵀ) i i =
      star (fun j ↦ A i j) ⬝ᵥ (B *ᵥ fun j ↦ A i j) := fun i ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [Matrix.diag_apply, hrow i]; simpa using hB.re_dotProduct_nonneg (fun j ↦ A i j)

private lemma coercivity_problem3Cost {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (ε / 2) * (∫ t in (0 : ℝ)..1, ‖K t‖ ^ 2) ≤ problem3Cost S₀ ε K Φ ∧
      0 ≤ problem3Cost S₀ ε K Φ := by
  have hke_nn : 0 ≤ kineticEnergyCost S₀ K Φ := by
    rw [kineticEnergyCost_def, ← integral_Icc_eq_intervalIntegral zero_le_one]
    refine mul_nonneg (by positivity) (integral_nonneg fun t ↦ ?_)
    have hpsd : (Φ t * S₀ * (Φ t)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.mul_mul_conjTranspose_same (Φ t)
    have hnn : 0 ≤ (K t * (Φ t * S₀ * (Φ t)ᵀ) * (K t)ᵀ).trace :=
      trace_quad_nonneg_of_posSemidef hpsd (K t)
    have hnn' : 0 ≤ (K t * Φ t * S₀ * (Φ t)ᵀ * (K t)ᵀ).trace := by
      simpa only [Matrix.mul_assoc] using hnn
    exact hnn'
  have hatt_eq : ε * attentionCost K = (ε / 2) * ∫ t in (0 : ℝ)..1, ‖K t‖ ^ 2 := by
    rw [attentionCost_def]
    simp_rw [← frobenius_norm_sq_eq_trace_mul_transpose]
    ring
  have hnorm_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖K t‖ ^ 2 := by
    rw [← integral_Icc_eq_intervalIntegral zero_le_one]
    exact integral_nonneg fun t ↦ sq_nonneg _
  rw [problem3Cost_def, hatt_eq]
  exact ⟨by linarith, by nlinarith⟩

/-- **Existence of an absolute minimizer for the reduced tracer-steering problem**: if at least
one admissible pair exists and $S_0 \in \mathrm{Sym}^+(n)$, $\varepsilon > 0$, then an absolute
minimizer $(K^\star, \Phi^\star)$ exists. -/
theorem exists_isOptimalProblem3Prime {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {N₀ : Matrix (Fin (n - m)) (Fin n) ℝ} {ε : ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hN₀ : IsInitialNullBasis (Y 0) N₀)
    (hε : 0 < ε) (hadm : ∃ K Φ, IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ) :
    ∃ Kstar Φstar, IsOptimalProblem3Prime S₀ S₁ Y N₀ ε Kstar Φstar := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  set A_set : Set ℝ :=
    {c | ∃ K Φ, IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ ∧ c = problem3Cost S₀ ε K Φ}
  have hA_ne : A_set.Nonempty := by
    rcases hadm with ⟨K₀, Φ₀, h0⟩
    exact ⟨problem3Cost S₀ ε K₀ Φ₀, K₀, Φ₀, h0, rfl⟩
  have hA_bdd : BddBelow A_set := ⟨0, fun c ⟨K, Φ, _, hc⟩ ↦
    hc ▸ (coercivity_problem3Cost hS₀.posSemidef hε.le Φ).2⟩
  set J_inf : ℝ := sInf A_set
  have hmin_ex : ∀ j : ℕ, ∃ K Φ, IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ ∧
      problem3Cost S₀ ε K Φ < J_inf + 1 / (j + 1 : ℝ) := fun j ↦ by
    obtain ⟨c, ⟨K, Φ, hKP, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hA_ne
        (lt_add_of_pos_right J_inf (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity))
    exact ⟨K, Φ, hKP, hlt⟩
  choose K_seq Φ_seq hseq using hmin_ex
  have hcost_ge : ∀ j, J_inf ≤ problem3Cost S₀ ε (K_seq j) (Φ_seq j) :=
    fun j ↦ csInf_le hA_bdd ⟨K_seq j, Φ_seq j, (hseq j).1, rfl⟩
  have hcost_tend : Tendsto (fun j ↦ problem3Cost S₀ ε (K_seq j) (Φ_seq j)) atTop (𝓝 J_inf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hcost_ge j))]
    linarith [(hseq j).2]
  have hK_sq : ∀ j, IsSquareIntegrableOn (K_seq j) := fun j ↦
    ((isAdmissibleProblem3_iff_isAdmissibleProblem3Prime (ε := ε) hY_c1 hY_rk hN₀).mpr
      (hseq j).1).1
  set M_K : ℝ := (2 / ε) * (J_inf + 1)
  have hK_bdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖K_seq j t‖ ^ 2 ≤ M_K := fun j ↦ by
    have hle1 : problem3Cost S₀ ε (K_seq j) (Φ_seq j) ≤ J_inf + 1 := by
      have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [(hseq j).2]
    have hcoer := (coercivity_problem3Cost (K := K_seq j) hS₀.posSemidef hε.le (Φ_seq j)).1
    have hprod : (ε / 2) * ∫ t in (0 : ℝ)..1, ‖K_seq j t‖ ^ 2 ≤ J_inf + 1 := hcoer.trans hle1
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 / ε by positivity)
    simpa [M_K, ← mul_assoc, div_mul_div_cancel₀ (two_ne_zero' ℝ), div_self hε.ne'] using hmul
  set M_gain := tracerProjGain Y
  set N := nullSpaceCurve Y N₀
  let Q : ℝ → Matrix (Fin n) (Fin (n - m)) ℝ := fun t ↦ (N t)ᵀ * (N t * (N t)ᵀ)⁻¹
  have hM_cont : ContinuousOn M_gain (Icc (0 : ℝ) 1) := continuousOn_tracerProjGain hY_c1 hY_rk
  have hN_cont : ContinuousOn N (Icc (0 : ℝ) 1) := continuousOn_nullSpaceCurve Y N₀
  have hQ_cont : ContinuousOn Q (Icc (0 : ℝ) 1) := continuousOn_nullSpaceRightPinverse hN₀
  obtain ⟨C_M, hC_M_nn, hC_M⟩ := exists_norm_bound_of_continuousOn_unitInterval hM_cont
  obtain ⟨C_Q, hC_Q_nn, hC_Q⟩ := exists_norm_bound_of_continuousOn_unitInterval hQ_cont
  let R_seq : ℕ → ℝ → Matrix (Fin n) (Fin (n - m)) ℝ := fun j t ↦ (K_seq j t - M_gain t) * Q t
  have hR_sq : ∀ j, IsSquareIntegrableOn (R_seq j) := fun j ↦
    ((hK_sq j).sub (isSquareIntegrableOn_of_continuousOn hM_cont)).mul_continuousOn hQ_cont
  have hK_eq_ae : ∀ j, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      K_seq j t = problem3Gain Y N₀ (R_seq j) t := fun j ↦ by
    rcases (hseq j).1.2.2.1 with ⟨R₀, _, hK_R₀, _⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hK_R₀] with t ht hKt
    have hdet : IsUnit (N t * (N t)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nullSpaceCurve_mul_transpose hN₀ ht)
    have hR_eq : R_seq j t = R₀ t := by
      dsimp only [R_seq, Q]
      calc (K_seq j t - M_gain t) * ((N t)ᵀ * (N t * (N t)ᵀ)⁻¹)
        _ = R₀ t * ((N t * (N t)ᵀ) * (N t * (N t)ᵀ)⁻¹) := by
            rw [hKt, problem3Gain_apply, add_sub_cancel_left]
            simp only [N, Matrix.mul_assoc]
        _ = R₀ t := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [hKt, problem3Gain_apply, problem3Gain_apply, hR_eq]
  set M_R : ℝ := 2 * C_Q ^ 2 * M_K + 2 * C_Q ^ 2 * C_M ^ 2
  have hR_bdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖R_seq j t‖ ^ 2 ≤ M_R := fun j ↦ by
    have hi_R := intervalIntegrable_sub_Icc (hR_sq j).integrableOn_norm_sq h1_mem
    have hi_K : IntervalIntegrable
        (fun t ↦ 2 * C_Q ^ 2 * ‖K_seq j t‖ ^ 2 + 2 * C_Q ^ 2 * C_M ^ 2) volume 0 1 :=
      ((intervalIntegrable_sub_Icc (hK_sq j).integrableOn_norm_sq h1_mem).const_mul
        (2 * C_Q ^ 2)).add intervalIntegrable_const
    have hmono : ∫ t in (0 : ℝ)..1, ‖R_seq j t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (2 * C_Q ^ 2 * ‖K_seq j t‖ ^ 2 + 2 * C_Q ^ 2 * C_M ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hi_R hi_K fun t ht ↦ ?_
      have h1 : ‖R_seq j t‖ ≤ (‖K_seq j t‖ + C_M) * C_Q := by
        refine (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul ?_ (hC_Q t ht)
          (norm_nonneg _) (add_nonneg (norm_nonneg _) hC_M_nn))
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hC_M t ht))
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
      nlinarith [sq_nonneg (‖K_seq j t‖ - C_M)]
    have hbound : ∫ t in (0 : ℝ)..1, (2 * C_Q ^ 2 * ‖K_seq j t‖ ^ 2 + 2 * C_Q ^ 2 * C_M ^ 2) ≤
        M_R := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_sub_Icc (hK_sq j).integrableOn_norm_sq h1_mem).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      have hK_le := mul_le_mul_of_nonneg_left (hK_bdd j) (show 0 ≤ 2 * C_Q ^ 2 by positivity)
      dsimp only [M_R]
      linarith [show (1 - (0 : ℝ)) • (2 * C_Q ^ 2 * C_M ^ 2) = 2 * C_Q ^ 2 * C_M ^ 2 by simp]
    exact hmono.trans hbound
  obtain ⟨φ₁, R_lim, hφ₁_mono, hR_lim_sq, hR_weak⟩ := exists_subseq_weak_l2_matrix hR_sq hR_bdd
  let K_raw : ℝ → Matrix (Fin n) (Fin n) ℝ := problem3Gain Y N₀ R_lim
  have hK_raw_sq : IsSquareIntegrableOn K_raw :=
    (isSquareIntegrableOn_of_continuousOn hM_cont).add (hR_lim_sq.mul_continuousOn hN_cont)
  have hK_weak : ∀ Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Ψ →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_seq (φ₁ r) t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_raw t).trace)) := fun Ψ hΨ ↦ by
    have haff := tendsto_weak_l2_affine_mul (isSquareIntegrableOn_of_continuousOn hM_cont)
      (continuousOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))) hN_cont
      (fun r ↦ hR_sq (φ₁ r)) hR_lim_sq hR_weak hΨ
    simp only [Matrix.one_mul] at haff
    refine haff.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [← integral_Icc_eq_intervalIntegral zero_le_one,
      ← integral_Icc_eq_intervalIntegral zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [hK_eq_ae (φ₁ r)] with t ht
    rw [ht, problem3Gain_apply]
  obtain ⟨φ₂, hφ₂_mono, hΦ_unif_st⟩ :=
    exists_subseq_tendstoUniformlyOn_stateTransition_of_weak_l2
      (fun r ↦ hK_sq (φ₁ r)) (fun r ↦ hK_bdd (φ₁ r)) hK_raw_sq hK_weak
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  let Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition K_raw
  let Kstar : ℝ → Matrix (Fin n) (Fin n) ℝ := alignedGain K_raw
  have hΦ_unif : TendstoUniformlyOn (fun k t ↦ Φ_seq (φ k) t) Φstar atTop (Icc (0 : ℝ) 1) :=
    hΦ_unif_st.congr (Eventually.of_forall fun k t ht ↦
      ((hseq (φ k)).1.2.2.2.eqOn_stateTransition ht).symm)
  have hΦ1_lim : Tendsto (fun k ↦ Φ_seq (φ k) 1) atTop (𝓝 (Φstar 1)) := hΦ_unif.tendsto_at h1_mem
  have hS1_eq : S₁ = Φstar 1 * S₀ * (Φstar 1)ᵀ := by
    have h1 : Tendsto (fun k ↦ Φ_seq (φ k) 1 * S₀ * (Φ_seq (φ k) 1)ᵀ) atTop
        (𝓝 (Φstar 1 * S₀ * (Φstar 1)ᵀ)) := by
      have htr := (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.tendsto (Φstar 1)
      have hm1 := (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n)
        (r := Fin n)).continuous.tendsto (Φstar 1, S₀)
      have hm2 := (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n)
        (r := Fin n)).continuous.tendsto (Φstar 1 * S₀, (Φstar 1)ᵀ)
      exact hm2.comp ((hm1.comp (hΦ1_lim.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
        (htr.comp hΦ1_lim))
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hseq (φ k)).1.1.2) h1
  have hY1_eq : Y 1 = Φstar 1 * Y 0 := by
    have h1 := ((isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n)
      (r := Fin m)).continuous.tendsto (Φstar 1, Y 0)).comp
        (hΦ1_lim.prodMk_nhds tendsto_const_nhds)
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hseq (φ k)).1.2.1) h1
  have hKstar_ae : Kstar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K_raw :=
    alignedGain_ae_eq hK_raw_sq.integrableOn
  have hadm_star : IsAdmissibleProblem3Prime S₀ S₁ Y N₀ Kstar Φstar := by
    refine ⟨⟨by simp [Φstar], hS1_eq⟩, hY1_eq, ⟨R_lim, hR_lim_sq, hKstar_ae, ?_⟩,
      isStateTransitionPair_alignedGain hK_raw_sq.integrableOn⟩
    intro R' _ hK_R'
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKstar_ae, hK_R'] with t ht h1 h2
    have hmul_eq : R' t * N t = R_lim t * N t :=
      add_left_cancel (by simpa only [K_raw, problem3Gain_apply] using h2.symm.trans h1)
    exact (eq_mul_nullSpace_of_mul_eq_zero (p := n) (hY_rk t ht)
      (nullSpaceCurve_mul_tracer_eq_zero hY_c1 hY_rk hN₀.1 ht)
      (mulVec_injective_transpose_nullSpaceCurve hN₀ ht)).2.1 (R' t) (R_lim t) hmul_eq
  let B_seq : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ Φ_seq (φ k) t * S₀ * (Φ_seq (φ k) t)ᵀ + ε • 1
  let B_lim : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Φstar t * S₀ * (Φstar t)ᵀ + ε • 1
  have hΦstar_cont : ContinuousOn Φstar (Icc (0 : ℝ) 1) := continuousOn_stateTransition
  obtain ⟨C_Φ, hC_Φ_nn, hC_Φ⟩ := exists_norm_bound_of_continuousOn_unitInterval hΦstar_cont
  have hB_unif : TendstoUniformlyOn B_seq B_lim atTop (Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    set C_den : ℝ := (2 * C_Φ + 2) * ‖S₀‖ + 1
    have hC_den_pos : 0 < C_den := by positivity
    set η : ℝ := min 1 (δ / C_den)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ hC_den_pos)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΦ_unif η hη_pos] with k hk t ht
    rw [dist_comm, dist_eq_norm]
    have hd_lt : ‖Φ_seq (φ k) t - Φstar t‖ < η := by
      have h := hk t ht; rwa [dist_comm, dist_eq_norm] at h
    have hd_le1 : ‖Φ_seq (φ k) t - Φstar t‖ ≤ 1 := hd_lt.le.trans (min_le_left _ _)
    have hΦk_bdd : ‖Φ_seq (φ k) t‖ ≤ C_Φ + 1 := by
      calc ‖Φ_seq (φ k) t‖
        _ = ‖Φstar t + (Φ_seq (φ k) t - Φstar t)‖ := by abel_nf
        _ ≤ ‖Φstar t‖ + ‖Φ_seq (φ k) t - Φstar t‖ := norm_add_le _ _
        _ ≤ C_Φ + 1 := add_le_add (hC_Φ t ht) hd_le1
    have hdiff_B : B_seq k t - B_lim t =
        (Φ_seq (φ k) t - Φstar t) * S₀ * (Φ_seq (φ k) t)ᵀ +
          Φstar t * S₀ * (Φ_seq (φ k) t - Φstar t)ᵀ := by
      dsimp [B_seq, B_lim]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]
      abel
    rw [hdiff_B]
    have hb1 := ((Matrix.frobenius_norm_transpose (Φ_seq (φ k) t)) ▸
      frobenius_norm_mul₃ (Φ_seq (φ k) t - Φstar t) S₀ (Φ_seq (φ k) t)ᵀ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hd_lt.le (norm_nonneg S₀)) hΦk_bdd
          (norm_nonneg _) (by positivity))
    have hb2 := ((Matrix.frobenius_norm_transpose (Φ_seq (φ k) t - Φstar t)) ▸
      frobenius_norm_mul₃ (Φstar t) S₀ (Φ_seq (φ k) t - Φstar t)ᵀ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (hC_Φ t ht) (norm_nonneg S₀)) hd_lt.le
          (norm_nonneg _) (by positivity))
    have hsum_le : ‖(Φ_seq (φ k) t - Φstar t) * S₀ * (Φ_seq (φ k) t)ᵀ +
        Φstar t * S₀ * (Φ_seq (φ k) t - Φstar t)ᵀ‖ ≤ ((2 * C_Φ + 1) * ‖S₀‖) * η :=
      ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)
    have hlt_den : ((2 * C_Φ + 1) * ‖S₀‖) * η < C_den * η :=
      mul_lt_mul_of_pos_right (by dsimp [C_den]; nlinarith [norm_nonneg S₀]) hη_pos
    have hη_le : C_den * η ≤ δ :=
      (mul_le_mul_of_nonneg_left (min_le_right 1 (δ / C_den)) hC_den_pos.le).trans_eq
        (mul_div_cancel₀ δ hC_den_pos.ne')
    exact (hsum_le.trans_lt hlt_den).trans_le hη_le
  have hB_seq_cont : ∀ k, ContinuousOn (B_seq k) (Icc (0 : ℝ) 1) := fun k ↦ by
    have hΦk := (hseq (φ k)).1.2.2.2.continuousOn
    exact (continuousOn_matrix_mul (continuousOn_matrix_mul hΦk continuousOn_const)
      ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hΦk)).add
      continuousOn_const
  have hB_lim_cont : ContinuousOn B_lim (Icc (0 : ℝ) 1) :=
    (continuousOn_matrix_mul (continuousOn_matrix_mul hΦstar_cont continuousOn_const)
      ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn
        hΦstar_cont)).add continuousOn_const
  have hB_lim_psd : ∀ t ∈ Icc (0 : ℝ) 1, (B_lim t).PosSemidef := fun t _ ↦ by
    have h1 : (Φstar t * S₀ * (Φstar t)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.posSemidef.mul_mul_conjTranspose_same (Φstar t)
    exact h1.add (Matrix.PosSemidef.one.smul hε.le)
  have hquad_tend : Tendsto
      (fun k ↦ ∫ t in (0 : ℝ)..1, (K_seq (φ k) t * B_seq k t * (K_seq (φ k) t)ᵀ).trace)
      atTop (𝓝 (2 * J_inf)) := by
    have hmul2 := (hcost_tend.comp hφ_mono.tendsto_atTop).const_mul 2
    refine hmul2.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [problem3Cost_eq_integral_trace S₀ ε (hK_sq (φ k)) (hseq (φ k)).1.2.2.2.continuousOn]
    ring
  have hlsc := integral_trace_quad_lim_le_of_weak_l2
    (fun k ↦ hK_sq (φ k)) (fun k ↦ hK_bdd (φ k)) hK_raw_sq hB_seq_cont hB_lim_cont hB_lim_psd
    hB_unif (fun Ψ hΨ ↦ (hK_weak Ψ hΨ).comp hφ₂_mono.tendsto_atTop) hquad_tend
  have hcost_star_eq : problem3Cost S₀ ε Kstar Φstar =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K_raw t * B_lim t * (K_raw t)ᵀ).trace := by
    rw [problem3Cost_eq_integral_trace S₀ ε hK_raw_sq.alignedGain hΦstar_cont]
    congr 1
    rw [← integral_Icc_eq_intervalIntegral zero_le_one,
      ← integral_Icc_eq_intervalIntegral zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [hKstar_ae] with t ht
    have ht' : alignedGain K_raw t = K_raw t := ht
    rw [ht']
  have hcost_le_inf : problem3Cost S₀ ε Kstar Φstar ≤ J_inf := by
    rw [hcost_star_eq]; linarith
  exact ⟨Kstar, Φstar, hadm_star, fun K Φ hKP ↦
    hcost_le_inf.trans (csInf_le hA_bdd ⟨K, Φ, hKP, rfl⟩)⟩

/-- **Existence of an absolute minimizer for the attention-augmented tracer-steering problem**. -/
theorem exists_isOptimalProblem3 {n m : ℕ}
    {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} {Y : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {ε : ℝ}
    (hS₀ : S₀ ∈ symPosDefSet n) (hY_c1 : IsC1Curve Y)
    (hY_rk : IsFullColumnRankCurve Y) (hε : 0 < ε)
    (hadm : ∃ K Φ, IsAdmissibleProblem3 S₀ S₁ Y ε K Φ) :
    ∃ Kstar Φstar, IsOptimalProblem3 S₀ S₁ Y ε Kstar Φstar := by
  obtain ⟨N₀, hN₀⟩ := exists_isInitialNullBasis (hY_rk 0 (left_mem_Icc.mpr zero_le_one))
  rcases hadm with ⟨K₀, Φ₀, h0⟩
  have hadm' : ∃ K Φ, IsAdmissibleProblem3Prime S₀ S₁ Y N₀ K Φ :=
    ⟨K₀, Φ₀, (isAdmissibleProblem3_iff_isAdmissibleProblem3Prime hY_c1 hY_rk hN₀).mp h0⟩
  obtain ⟨Kstar, Φstar, hOpt'⟩ := exists_isOptimalProblem3Prime hS₀ hY_c1 hY_rk hN₀ hε hadm'
  exact ⟨Kstar, Φstar,
    (isOptimalProblem3_iff_isOptimalProblem3Prime hY_c1 hY_rk hN₀).mpr hOpt'⟩

end ExistenceOfSolutions

end Papers.arxiv_2505_01975
