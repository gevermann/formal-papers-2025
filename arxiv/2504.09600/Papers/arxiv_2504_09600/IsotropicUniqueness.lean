module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.PrincipalStretches

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Papers.arxiv_2504_09600.DeadLoadUniqueness
import Papers.arxiv_2504_09600.DilatationMinimization
import Papers.arxiv_2504_09600.IsotropicConvexity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Global Uniqueness for Isotropic Mixed Elastostatic Problems

This module proves global uniqueness for classical equilibrium solutions of the mixed
displacement/dead-load traction problem (Problem A) in dimensions $N = 2, 3$ for $C^2$ isotropic,
strictly rank-one convex stored-energy functions whose symmetric principal-stretch representation
$\Phi$ admits an isolated point of convexity at $\lambda(F_0)$ and satisfies the pairwise
nondecreasing condition $\partial_i \Phi(\lambda(F_0)) + \partial_j \Phi(\lambda(F_0)) \ge 0$
($i \ne j$).

## Main declarations

- `Papers.«arxiv-2504.09600».uniqueness_of_isotropic_isolatedConvex`: global uniqueness $y(x) = F_0
x$ on
  $\Omega$ for the mixed displacement/dead-load problem in two and three dimensions under the
  origin partition condition, strict rank-one convexity, isolated stretch convexity at
  $\lambda(F_0)$, and pairwise nondecreasing principal stress partials.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 4 (`\label{s4}`), `\label{l7}` (`\eqref{mi}`–`\eqref{har}`, `\eqref{sbe}`, `\eqref{sp}`):
  `Papers.«arxiv-2504.09600».uniqueness_of_isotropic_isolatedConvex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace Laplacian Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

/-! ### Step 1: Shifted Energy, Isolated Stretch Zero, and Constancy of Stretches and Stress -/

private noncomputable def frobInnerCLM {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.frobInner M₀
      map_add' := fun A B ↦ Matrix.frobInner_add_right M₀ A B
      map_smul' := fun c A ↦ Matrix.frobInner_smul_right c M₀ A }

private noncomputable def isoShiftedEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  W A - W F₀ - Matrix.frobInner (piolaStress W F₀) (A - F₀)

private noncomputable def shiftedStretchFn {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (μ₀ μ : Fin N → ℝ) : ℝ :=
  stretchRep W μ - stretchRep W μ₀ -
    ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * (μ i - μ₀ i)

private lemma isoShiftedEnergy_self {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    isoShiftedEnergy W F₀ F₀ = 0 := by
  simp [isoShiftedEnergy]

private lemma isStoredEnergy_isoShiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsStoredEnergy (isoShiftedEnergy W F₀) := by
  rw [isStoredEnergy_iff]
  have hlin : ContDiffOn ℝ 2
      (fun A ↦ frobInnerCLM (piolaStress W F₀) (A - F₀)) (linPos N) :=
    (frobInnerCLM (piolaStress W F₀)).contDiff.comp_contDiffOn
      (contDiffOn_id.sub contDiffOn_const)
  exact ((isStoredEnergy_iff.mp hW).sub contDiffOn_const).sub hlin

private lemma piolaStress_isoShiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    piolaStress (isoShiftedEnergy W F₀) F = piolaStress W F - piolaStress W F₀ := by
  let L := frobInnerCLM (piolaStress W F₀)
  have hW_fd := hasFDerivAt_of_isStoredEnergy hW hF
  have hL_fd := (L.hasFDerivAt (x := F)).sub_const (L F₀)
  have hsh_eq : isoShiftedEnergy W F₀ = fun A ↦ (W A - W F₀) - (L A - L F₀) := by
    ext A; simp [isoShiftedEnergy, L, frobInnerCLM]
  have hsh_fd := hsh_eq ▸ (hW_fd.sub_const (W F₀)).fun_sub hL_fd
  have hfd : fderiv ℝ (isoShiftedEnergy W F₀) F = fderiv ℝ W F - L := hsh_fd.fderiv
  have hfrob_eq : ∀ H : Matrix (Fin N) (Fin N) ℝ,
      Matrix.frobInner (piolaStress (isoShiftedEnergy W F₀) F -
        (piolaStress W F - piolaStress W F₀)) H = 0 := fun H ↦ by
    rw [Matrix.frobInner_sub_left, Matrix.frobInner_sub_left,
      frobInner_piolaStress_eq_fderiv, frobInner_piolaStress_eq_fderiv, hfd, sub_apply]
    change (fderiv ℝ W F H - Matrix.frobInner (piolaStress W F₀) H) -
      (fderiv ℝ W F H - Matrix.frobInner (piolaStress W F₀) H) = 0
    ring
  exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp (hfrob_eq _))

private lemma isStrictRankOneConvexEnergy_isoShiftedEnergy {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} (hW : IsStoredEnergy W)
    (hsroc : IsStrictRankOneConvexEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictRankOneConvexEnergy (isoShiftedEnergy W F₀) := by
  rw [isStrictRankOneConvexEnergy_iff]
  intro A hA F hF hne hr1
  have hps := piolaStress_isoShiftedEnergy hW F₀ hF
  have hw_ineq := isStrictRankOneConvexEnergy_iff.mp hsroc A hA F hF hne hr1
  have hsub : (A - F₀) - (F - F₀) = A - F := by abel
  dsimp only [isoShiftedEnergy]
  rw [hps, Matrix.frobInner_sub_left]
  have hfrob : Matrix.frobInner (piolaStress W F₀) (A - F₀) -
      Matrix.frobInner (piolaStress W F₀) (F - F₀) =
        Matrix.frobInner (piolaStress W F₀) (A - F) := by
    rw [← Matrix.frobInner_sub_right, hsub]
  linarith

private lemma solvesProblemA_isoShiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {R : MixedBoundaryRegion N} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hy : SolvesProblemA W R F₀ y) :
    SolvesProblemA (isoShiftedEnergy W F₀) R F₀ y := by
  obtain ⟨heq, hbcD, hbcS⟩ := solvesProblemA_iff.mp hy
  obtain ⟨hy2, hy1, hlin, hdiv⟩ := isClassicalEquilibrium_iff.mp heq
  rw [solvesProblemA_iff]
  refine ⟨isClassicalEquilibrium_iff.mpr ⟨hy2, hy1, hlin, fun x hx ↦ ?_⟩, hbcD, fun x hx ↦ ?_⟩
  · ext i
    rw [matrixDiv_apply, PiLp.zero_apply]
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) (hdiv x hx)
    rw [matrixDiv_apply, PiLp.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev :
        (fun w ↦ piolaStress (isoShiftedEnergy W F₀) (deformationGradOn R.region y w) i j) =ᶠ[𝓝 x]
          fun w ↦ piolaStress W (deformationGradOn R.region y w) i j - piolaStress W F₀ i j := by
      filter_upwards [isOpen_interior.mem_nhds hx] with w hw
      rw [piolaStress_isoShiftedEnergy hW F₀ (hlin w (interior_subset hw)), Matrix.sub_apply]
    rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_sub_const]
  · have hx_reg : x ∈ R.region := hR.tractionPart_subset_region hx
    rw [piolaStress_isoShiftedEnergy hW F₀ (hlin x hx_reg), piolaStress_isoShiftedEnergy hW F₀ hF₀,
      map_sub, LinearMap.sub_apply, hbcS x hx, sub_self, sub_self, map_zero, LinearMap.zero_apply]

private lemma frobInner_piolaStress_self_eq_sum {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hF₀ : F₀ ∈ linPos N) :
    Matrix.frobInner (piolaStress W F₀) F₀ =
      ∑ k : Fin N,
        stretchPartial (stretchRep W) (principalStretches F₀) k * principalStretches F₀ k := by
  let μ₀ := principalStretches F₀
  let σ := stretchPartial (stretchRep W) μ₀
  obtain ⟨Q₀, hQ₀, R₀, hR₀, hF₀_svd, hS₀_svd⟩ := exists_orthPos_svd_and_piolaStress hW hiso hF₀
  rw [Matrix.frobInner_def, hS₀_svd]
  conv_lhs => arg 1; arg 2; rw [hF₀_svd]
  calc ((Q₀ * Matrix.diagonal σ * R₀) * (Q₀ * Matrix.diagonal μ₀ * R₀)ᵀ).trace
      = ((Q₀ * Matrix.diagonal σ * (R₀ * R₀ᵀ) * Matrix.diagonal μ₀) * Q₀ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = (Q₀ᵀ * (Q₀ * Matrix.diagonal σ * Matrix.diagonal μ₀)).trace := by
          rw [mul_transpose_of_mem_orthPos hR₀, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = ((Q₀ᵀ * Q₀) * Matrix.diagonal σ * Matrix.diagonal μ₀).trace := by
          simp only [Matrix.mul_assoc]
    _ = ∑ k : Fin N, σ k * μ₀ k := by
          rw [(mem_orthPos_iff.mp hQ₀).1, Matrix.one_mul]
          simp [Matrix.trace, Matrix.diagonal_mul_diagonal]

private lemma shiftedStretchFn_nonneg_and_le_isoShiftedEnergy {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hstretch : IsStretchConvexAt (stretchRep W) (principalStretches F₀))
    (hpair : IsPairwiseNondecreasingAt (stretchRep W) (principalStretches F₀)) :
    (∀ μ ∈ posOrthant N, 0 ≤ shiftedStretchFn W (principalStretches F₀) μ) ∧
      ∀ F ∈ linPos N,
        shiftedStretchFn W (principalStretches F₀) (principalStretches F) ≤
          isoShiftedEnergy W F₀ F := by
  let μ₀ := principalStretches F₀
  have hnonneg : ∀ μ ∈ posOrthant N, 0 ≤ shiftedStretchFn W μ₀ μ := by
    intro μ hμ
    have hsub := (isStretchConvexAt_iff.mp hstretch).2 μ hμ
    rw [fderiv_eq_sum_stretchPartial] at hsub
    have hsum : ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * (μ - μ₀) i =
        ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * (μ i - μ₀ i) := rfl
    dsimp only [shiftedStretchFn]
    linarith
  refine ⟨hnonneg, fun F hF ↦ ?_⟩
  have hord : ∀ i j : Fin N, μ₀ i ≥ μ₀ j →
      stretchPartial (stretchRep W) μ₀ i ≥ stretchPartial (stretchRep W) μ₀ j :=
    fun _ _ hge ↦ stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch hge
  have hvN := frobInner_piolaStress_le_sum_mul_principalStretches hW hiso hF₀ hord hpair hF
  have hfrob_self := frobInner_piolaStress_self_eq_sum hW hiso hF₀
  dsimp only [shiftedStretchFn, isoShiftedEnergy]
  rw [eq_stretchRep_principalStretches hiso hF, eq_stretchRep_principalStretches hiso hF₀,
    Matrix.frobInner_sub_right, hfrob_self]
  have hlin : ∑ i : Fin N,
      stretchPartial (stretchRep W) μ₀ i * (principalStretches F i - μ₀ i) =
      (∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * principalStretches F i) -
        ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * μ₀ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma eq_of_mem_ball_of_shiftedStretchFn_eq_zero {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {μ₀ μ : Fin N → ℝ} {V : Set (Fin N → ℝ)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball μ₀ r ⊆ V) (hV_sub : V ⊆ posOrthant N)
    (hV_strict : StrictConvexOn ℝ V (stretchRep W))
    (hnonneg : ∀ ν ∈ posOrthant N, 0 ≤ shiftedStretchFn W μ₀ ν)
    (hμ_ball : μ ∈ Metric.ball μ₀ r) (hμ_zero : shiftedStretchFn W μ₀ μ = 0) :
    μ = μ₀ := by
  by_contra hne
  let mid : Fin N → ℝ := (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • μ₀
  have hμ₀_ball : μ₀ ∈ Metric.ball μ₀ r := mem_ball_self hr
  have hmid_ball : mid ∈ Metric.ball μ₀ r :=
    convex_ball μ₀ r hμ_ball hμ₀_ball (by norm_num) (by norm_num) (by norm_num)
  have hmid_pos : mid ∈ posOrthant N := hV_sub (hball hmid_ball)
  have hstrict := hV_strict.2 (hball hμ_ball) (hball hμ₀_ball) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_ge : 0 ≤ shiftedStretchFn W μ₀ mid := hnonneg mid hmid_pos
  have hsum_mid : ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * (mid i - μ₀ i) =
      (1 / 2 : ℝ) * ∑ i : Fin N, stretchPartial (stretchRep W) μ₀ i * (μ i - μ₀ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only [shiftedStretchFn] at hμ_zero hmid_ge
  rw [hsum_mid] at hmid_ge
  simp only [smul_eq_mul] at hstrict
  linarith

private lemma principalStretches_and_piolaStress_const_of_solvesProblemA {N : ℕ}
    {R : MixedBoundaryRegion N} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hF₀ : F₀ ∈ linPos N) (hpart : R.IsOriginPartitioned)
    (hsroc : IsStrictRankOneConvexEnergy W)
    (hiso_conv : IsIsolatedConvexAt (stretchRep W) (principalStretches F₀))
    (hpair : IsPairwiseNondecreasingAt (stretchRep W) (principalStretches F₀))
    (hy : SolvesProblemA W R F₀ y) :
    (∀ x ∈ R.region,
      principalStretches (deformationGradOn R.region y x) = principalStretches F₀) ∧
    (∀ x ∈ R.region,
      piolaStress W (deformationGradOn R.region y x) = piolaStress W F₀) ∧
    ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = F₀ := by
  let μ₀ := principalStretches F₀
  obtain ⟨hstretch, V, hV_nhds, hV_sub, hV_strict⟩ := isIsolatedConvexAt_iff.mp hiso_conv
  obtain ⟨hΦh_nonneg, hΦh_le_Wh⟩ :=
    shiftedStretchFn_nonneg_and_le_isoShiftedEnergy hW hiso hF₀ hstretch hpair
  let Wh := isoShiftedEnergy W F₀
  have hWh_stored : IsStoredEnergy Wh := isStoredEnergy_isoShiftedEnergy hW F₀
  have hWh_sroc : IsStrictRankOneConvexEnergy Wh :=
    isStrictRankOneConvexEnergy_isoShiftedEnergy hW hsroc F₀
  have hWh_sol : SolvesProblemA Wh R F₀ y := solvesProblemA_isoShiftedEnergy hR hW hF₀ hy
  have hWh0 : Wh F₀ = 0 := isoShiftedEnergy_self W F₀
  have hWh_min : ∀ F ∈ linPos N, Wh F ≥ Wh F₀ := fun F hF ↦ by
    rw [hWh0]
    exact (hΦh_nonneg _ (principalStretches_mem_posOrthant hF)).trans (hΦh_le_Wh F hF)
  have henergy := energy_eq_of_solvesProblemA hR hWh_stored hF₀ hpart
    hWh_sroc.isRankOneConvexEnergy hWh_min hWh_sol
  have hdir_grad := deformationGradOn_eq_on_dirichlet_of_solvesProblemA hR hWh_stored hF₀ hpart
    hWh_sroc hWh_min hWh_sol
  obtain ⟨heq, _, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨_, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  have hΦh_zero : ∀ x ∈ R.region,
      shiftedStretchFn W μ₀ (principalStretches (deformationGradOn R.region y x)) = 0 := by
    intro x hx
    have h1 := hΦh_nonneg _ (principalStretches_mem_posOrthant (hlin x hx))
    have h2 := hΦh_le_Wh _ (hlin x hx)
    have h3 : Wh (deformationGradOn R.region y x) = 0 := (henergy x hx).trans hWh0
    linarith
  have hS_const : ∀ x ∈ R.region,
      piolaStress W (deformationGradOn R.region y x) = piolaStress W F₀ := by
    intro x hx
    have hmin_x : ∀ A ∈ linPos N, Wh A ≥ Wh (deformationGradOn R.region y x) := fun A hA ↦ by
      rw [henergy x hx]; exact hWh_min A hA
    have hps0 : piolaStress Wh (deformationGradOn R.region y x) = 0 :=
      piolaStress_eq_zero_of_isMinOn_linPos (hlin x hx) hmin_x
    rw [piolaStress_isoShiftedEnergy hW F₀ (hlin x hx)] at hps0
    exact sub_eq_zero.mp hps0
  obtain ⟨r, hr_pos, hball_V⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let g : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) :=
    fun x ↦ principalStretches (deformationGradOn R.region y x)
  have hg_cont : ContinuousOn g R.region :=
    (continuous_principalStretches N).comp_continuousOn
      (continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1)
  let s : Set (Fin N → ℝ) := g '' R.region
  have hs_preconn : IsPreconnected s := hR.isConnected_region.isPreconnected.image g hg_cont
  let u : Set (Fin N → ℝ) := Metric.ball μ₀ (r / 2)
  let v : Set (Fin N → ℝ) := (Metric.closedBall μ₀ (r / 2))ᶜ
  have huv : Disjoint u v :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (ball_subset_closedBall h1)
  have hsuv : s ⊆ u ∪ v := by
    rintro μ ⟨x, hx, rfl⟩
    by_cases hcb : g x ∈ Metric.closedBall μ₀ (r / 2)
    · left
      have h_in_r : g x ∈ Metric.ball μ₀ r :=
        mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hcb) (half_lt_self hr_pos))
      have heq_μ₀ := eq_of_mem_ball_of_shiftedStretchFn_eq_zero hr_pos hball_V hV_sub hV_strict
        hΦh_nonneg h_in_r (hΦh_zero x hx)
      rw [heq_μ₀]
      exact mem_ball_self (half_pos hr_pos)
    · exact Or.inr hcb
  obtain ⟨x₀, hx₀D⟩ := hR.dirichletPart_nonempty
  have hgx₀ : g x₀ = μ₀ := by dsimp only [g, μ₀]; rw [hdir_grad x₀ hx₀D]
  have hsu : (s ∩ u).Nonempty :=
    ⟨μ₀, ⟨x₀, hR.dirichletPart_subset_region hx₀D, hgx₀⟩, mem_ball_self (half_pos hr_pos)⟩
  have hs_sub_u : s ⊆ u :=
    hs_preconn.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      huv hsuv hsu
  refine ⟨fun x hx ↦ ?_, hS_const, hdir_grad⟩
  have hx_u : g x ∈ u := hs_sub_u ⟨x, hx, rfl⟩
  have hx_r : g x ∈ Metric.ball μ₀ r := ball_subset_ball (half_le_self hr_pos.le) hx_u
  exact eq_of_mem_ball_of_shiftedStretchFn_eq_zero hr_pos hball_V hV_sub hV_strict
    hΦh_nonneg hx_r (hΦh_zero x hx)

/-! ### Step 2: Second-Derivative Calculus, Divergence Identities, and the Four Stress Cases -/

private noncomputable def clmEntryCLM {N : ℕ} (k j : Fin N) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ (L (EuclideanSpace.single j (1 : ℝ))).ofLp k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def clm2EntryCLM {N : ℕ} (k j m : Fin N) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (B : EuclideanSpace ℝ (Fin N) →L[ℝ]
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        (B (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).ofLp m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasFDerivAt_clm2Entry {N : ℕ}
    {D2 : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {z : EuclideanSpace ℝ (Fin N)} (hD2 : DifferentiableAt ℝ D2 z) (k j m : Fin N) :
    HasFDerivAt (fun w ↦ clm2EntryCLM k j m (D2 w))
      ((clm2EntryCLM k j m).comp (fderiv ℝ D2 z)) z := by
  let pm : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj m
  have h1 := hD2.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ)) z)
  have h2 := h1.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) z)
  have h3 : HasFDerivAt
      (fun w ↦ pm (D2 w (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
      (pm.comp _) z := pm.hasFDerivAt.comp z h2
  refine h3.congr_fderiv ?_
  ext v
  simp [pm]; rfl

private noncomputable def clmToMatrixCLM (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private lemma clmToMatrixCLM_apply {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (r s : Fin N) :
    clmToMatrixCLM N L r s = (L (EuclideanSpace.single s (1 : ℝ))).ofLp r := by
  have hv := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp r)
    (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap)
      (EuclideanSpace.single s (1 : ℝ)))
  have hlhs : ((clmToMatrixCLM N L).toEuclideanLin (EuclideanSpace.single s (1 : ℝ))).ofLp r =
      clmToMatrixCLM N L r s := by
    change ((clmToMatrixCLM N L) *ᵥ Pi.single s (1 : ℝ)) r = _
    simp
  exact hlhs.symm.trans hv

private lemma deformationMatrix_eq_comp_fderiv {N : ℕ}
    (ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    Matrix.deformationMatrix ŷ = clmToMatrixCLM N ∘ fderiv ℝ ŷ := by
  ext w r s
  rw [Matrix.deformationMatrix_def]
  rfl

private lemma deformationMatrix_apply_eq_clmEntry {N : ℕ}
    (ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) (k j : Fin N) :
    Matrix.deformationMatrix ŷ w k j = clmEntryCLM k j (fderiv ℝ ŷ w) := by
  have hv := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp k)
    (Matrix.deformationMatrix_mulVec ŷ w (EuclideanSpace.single j (1 : ℝ)))
  have hlhs :
      ((Matrix.deformationMatrix ŷ w).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp k =
        Matrix.deformationMatrix ŷ w k j := by
    change (Matrix.deformationMatrix ŷ w *ᵥ Pi.single j (1 : ℝ)) k =
      Matrix.deformationMatrix ŷ w k j
    simp
  exact hlhs.symm.trans hv

private lemma hasFDerivAt_deformationMatrix_entry {N : ℕ}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : EuclideanSpace ℝ (Fin N)} (hŷ : ContDiffAt ℝ 2 ŷ z) (k j : Fin N) :
    HasFDerivAt (fun w ↦ Matrix.deformationMatrix ŷ w k j)
      ((clmEntryCLM k j).comp (fderiv ℝ (fderiv ℝ ŷ) z)) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ ŷ) z :=
    (hŷ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : (fun w ↦ Matrix.deformationMatrix ŷ w k j) = clmEntryCLM k j ∘ fderiv ℝ ŷ := by
    ext w; exact deformationMatrix_apply_eq_clmEntry ŷ w k j
  rw [hfun]
  exact (clmEntryCLM k j).hasFDerivAt.comp z hfd.hasFDerivAt

private lemma fderiv_deformationMatrix_entry_apply {N : ℕ}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : EuclideanSpace ℝ (Fin N)} (hŷ : ContDiffAt ℝ 2 ŷ z)
    (k j : Fin N) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun w ↦ Matrix.deformationMatrix ŷ w k j) z v =
      (fderiv ℝ (fderiv ℝ ŷ) z v (EuclideanSpace.single j (1 : ℝ))).ofLp k := by
  rw [(hasFDerivAt_deformationMatrix_entry hŷ k j).fderiv]
  rfl

private lemma fderiv_deformationMatrix_comm {N : ℕ}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : EuclideanSpace ℝ (Fin N)} (hŷ : ContDiffAt ℝ 2 ŷ z) (k j m : Fin N) :
    fderiv ℝ (fun w ↦ Matrix.deformationMatrix ŷ w k j) z (EuclideanSpace.single m (1 : ℝ)) =
      fderiv ℝ (fun w ↦ Matrix.deformationMatrix ŷ w k m) z (EuclideanSpace.single j (1 : ℝ)) := by
  rw [fderiv_deformationMatrix_entry_apply hŷ, fderiv_deformationMatrix_entry_apply hŷ]
  exact congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp k)
    ((hŷ.isSymmSndFDerivAt (by simp))
      (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))

private lemma laplacian_eq_matrixDiv_deformationMatrix {N : ℕ}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : EuclideanSpace ℝ (Fin N)} (hŷ : ContDiffAt ℝ 2 ŷ z) :
    Δ ŷ z = matrixDiv (Matrix.deformationMatrix ŷ) z := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ŷ
    (EuclideanSpace.basisFun (Fin N) ℝ)) z
  rw [hlap]
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, matrixDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    fderiv_deformationMatrix_entry_apply hŷ]
  rfl

private lemma matrixDiv_congr_nhds {N : ℕ}
    {M₁ M₂ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {z : EuclideanSpace ℝ (Fin N)} (h : M₁ =ᶠ[𝓝 z] M₂) :
    matrixDiv M₁ z = matrixDiv M₂ z := by
  ext i
  simp only [matrixDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : (fun w ↦ M₁ w i j) =ᶠ[𝓝 z] fun w ↦ M₂ w i j :=
    h.mono fun w hw ↦ congrFun (congrFun hw i) j
  rw [hij.fderiv_eq]

private lemma sum_deformationMatrix_mul_snd_eq_zero_of_norm_sq_const {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {C₀ : ℝ}
    (hU : IsOpen U) (hnorm_sq : ∀ w ∈ U, ‖Matrix.deformationMatrix ŷ w‖ ^ 2 = C₀)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ U) (hw_c2 : ContDiffAt ℝ 2 ŷ w) (k : Fin N) :
    ∑ m : Fin N, ∑ j : Fin N,
      Matrix.deformationMatrix ŷ w m j *
        (fderiv ℝ (fderiv ℝ ŷ) w (EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))).ofLp m = 0 := by
  have hfd_sum : HasFDerivAt
      (fun ζ ↦ ∑ m : Fin N, ∑ j : Fin N,
        Matrix.deformationMatrix ŷ ζ m j * Matrix.deformationMatrix ŷ ζ m j)
      (∑ m : Fin N, ∑ j : Fin N,
        (Matrix.deformationMatrix ŷ w m j • ((clmEntryCLM m j).comp (fderiv ℝ (fderiv ℝ ŷ) w)) +
          Matrix.deformationMatrix ŷ w m j • ((clmEntryCLM m j).comp (fderiv ℝ (fderiv ℝ ŷ) w))))
      w :=
    HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_deformationMatrix_entry hw_c2 m j).fun_mul
        (hasFDerivAt_deformationMatrix_entry hw_c2 m j)
  have hev : (fun ζ ↦ ∑ m : Fin N, ∑ j : Fin N,
      Matrix.deformationMatrix ŷ ζ m j * Matrix.deformationMatrix ŷ ζ m j) =ᶠ[𝓝 w]
      fun _ ↦ C₀ := by
    filter_upwards [hU.mem_nhds hw] with ζ hζ
    rw [← Matrix.frobInner_eq_sum, Matrix.frobInner_self_eq_norm_sq, hnorm_sq ζ hζ]
  have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single k (1 : ℝ)))
    (hfd_sum.unique ((hasFDerivAt_const C₀ w).congr_of_eventuallyEq hev))
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    zero_apply] at h0
  have h2 : (∑ m : Fin N, ∑ j : Fin N,
      (Matrix.deformationMatrix ŷ w m j *
          ((clmEntryCLM m j).comp (fderiv ℝ (fderiv ℝ ŷ) w) (EuclideanSpace.single k (1 : ℝ))) +
        Matrix.deformationMatrix ŷ w m j *
          ((clmEntryCLM m j).comp (fderiv ℝ (fderiv ℝ ŷ) w) (EuclideanSpace.single k (1 : ℝ))))) =
      2 * ∑ m : Fin N, ∑ j : Fin N,
        Matrix.deformationMatrix ŷ w m j *
          (fderiv ℝ (fderiv ℝ ŷ) w (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).ofLp m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Matrix.deformationMatrix ŷ w m j *
        (fderiv ℝ (fderiv ℝ ŷ) w (EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))).ofLp m +
      Matrix.deformationMatrix ŷ w m j *
        (fderiv ℝ (fderiv ℝ ŷ) w (EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))).ofLp m = _
    ring
  linarith

private lemma matrixDiv_transpose_mul_diagonal_eq_zero_and_smul {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {σ : Fin N → ℝ} {c : ℝ}
    (hW : IsStoredEnergy W) (hU : IsOpen U) (hŷ_c2 : ContDiffOn ℝ 2 ŷ U)
    (hG_lin : ∀ w ∈ U, Matrix.deformationMatrix ŷ w ∈ linPos N)
    (hG_W : ∀ w ∈ U, W (Matrix.deformationMatrix ŷ w) = c)
    (hG_S : ∀ w ∈ U, piolaStress W (Matrix.deformationMatrix ŷ w) = Matrix.diagonal σ)
    (hG_sym : ∀ w ∈ U,
      (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ =
        Matrix.diagonal σ * Matrix.deformationMatrix ŷ w)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ U) :
    matrixDiv (fun w ↦ (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ) z = 0 ∧
      ∀ i : Fin N, σ i * matrixDiv (Matrix.deformationMatrix ŷ) z i = 0 := by
  let G := Matrix.deformationMatrix ŷ
  have hŷ_at : ContDiffAt ℝ 2 ŷ z := hŷ_c2.contDiffAt (hU.mem_nhds hz)
  have hfd_y : DifferentiableAt ℝ (fderiv ℝ ŷ) z :=
    (hŷ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hG_fd : HasFDerivAt G ((clmToMatrixCLM N).comp (fderiv ℝ (fderiv ℝ ŷ) z)) z := by
    dsimp only [G]
    rw [deformationMatrix_eq_comp_fderiv ŷ]
    exact (clmToMatrixCLM N).hasFDerivAt.comp z hfd_y.hasFDerivAt
  have hWG_fd1 : HasFDerivAt (fun w ↦ W (G w))
      ((fderiv ℝ W (G z)).comp ((clmToMatrixCLM N).comp (fderiv ℝ (fderiv ℝ ŷ) z))) z :=
    (hasFDerivAt_of_isStoredEnergy hW (hG_lin z hz)).comp z hG_fd
  have hWG_ev : (fun w ↦ W (G w)) =ᶠ[𝓝 z] fun _ ↦ c :=
    eventually_of_mem (hU.mem_nhds hz) hG_W
  have hWG_fd2 : HasFDerivAt (fun w ↦ W (G w)) (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) z :=
    (hasFDerivAt_const c z).congr_of_eventuallyEq hWG_ev
  have hWG_zero := hWG_fd1.unique hWG_fd2
  have hdiv_zero : matrixDiv (fun w ↦ (G w)ᵀ * Matrix.diagonal σ) z = 0 := by
    ext i
    rw [matrixDiv_apply, PiLp.zero_apply]
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i (1 : ℝ))) hWG_zero
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    rw [← frobInner_piolaStress_eq_fderiv, hG_S z hz, Matrix.frobInner_eq_sum] at h0
    have hdiag_sum : (∑ r : Fin N, ∑ j : Fin N,
        Matrix.diagonal σ r j *
          (clmToMatrixCLM N (fderiv ℝ (fderiv ℝ ŷ) z (EuclideanSpace.single i (1 : ℝ)))) r j) =
        ∑ j : Fin N, σ j * fderiv ℝ (fun w ↦ G w j j) z (EuclideanSpace.single i (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · rw [Matrix.diagonal_apply_eq, clmToMatrixCLM_apply,
          ← fderiv_deformationMatrix_entry_apply hŷ_at]
      · intro j _ hjr; rw [Matrix.diagonal_apply_ne _ hjr.symm, zero_mul]
      · simp
    rw [hdiag_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun w ↦ ((G w)ᵀ * Matrix.diagonal σ) i j) = fun w ↦ G w j i * σ j := by
      ext w; simp [Matrix.mul_diagonal]
    rw [hfun, ((hasFDerivAt_deformationMatrix_entry hŷ_at j i).mul_const (σ j)).fderiv,
      smul_apply, ← (hasFDerivAt_deformationMatrix_entry hŷ_at j i).fderiv, smul_eq_mul,
      fderiv_deformationMatrix_comm hŷ_at j i j]
  refine ⟨hdiv_zero, fun i ↦ ?_⟩
  have hsym_ev : (fun w ↦ (G w)ᵀ * Matrix.diagonal σ) =ᶠ[𝓝 z]
      fun w ↦ Matrix.diagonal σ * G w :=
    eventually_of_mem (hU.mem_nhds hz) hG_sym
  have hdiv_sym : matrixDiv (fun w ↦ Matrix.diagonal σ * G w) z = 0 :=
    (matrixDiv_congr_nhds hsym_ev).symm.trans hdiv_zero
  have hi := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) hdiv_sym
  rw [matrixDiv_apply, PiLp.zero_apply] at hi
  rw [matrixDiv_apply, Finset.mul_sum, ← hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun w ↦ (Matrix.diagonal σ * G w) i j) = fun w ↦ σ i * G w i j := by
    ext w; simp [Matrix.diagonal_mul]
  rw [hfun]
  change σ i * fderiv ℝ (fun w ↦ G w i j) z (EuclideanSpace.single j 1) =
    fderiv ℝ ((σ i) • fun w ↦ G w i j) z (EuclideanSpace.single j 1)
  rw [fderiv_const_smul_field]; simp

private lemma matrixDiv_eq_zero_of_matrixDiv_rightCauchyGreen_eq_zero {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {C₀ : ℝ}
    {z : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U) (hŷ_c2 : ContDiffOn ℝ 2 ŷ U) (hz : z ∈ U)
    (hGz_lin : Matrix.deformationMatrix ŷ z ∈ linPos N)
    (hnorm_sq : ∀ w ∈ U, ‖Matrix.deformationMatrix ŷ w‖ ^ 2 = C₀)
    (hdivC :
      matrixDiv (fun w ↦ (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.deformationMatrix ŷ w) z = 0) :
    matrixDiv (Matrix.deformationMatrix ŷ) z = 0 := by
  let G := Matrix.deformationMatrix ŷ
  have hŷ_at : ContDiffAt ℝ 2 ŷ z := hŷ_c2.contDiffAt (hU.mem_nhds hz)
  have hnorm_deriv : ∀ i : Fin N,
      ∑ m : Fin N, ∑ j : Fin N,
        G z m j * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro i
    have h0 := sum_deformationMatrix_mul_snd_eq_zero_of_norm_sq_const hU hnorm_sq hz hŷ_at i
    refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    rw [fderiv_deformationMatrix_entry_apply hŷ_at]
  have hmulVec_zero : (G z)ᵀ *ᵥ (matrixDiv G z).ofLp = 0 := by
    ext i
    rw [Pi.zero_apply]
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) hdivC
    rw [matrixDiv_apply, PiLp.zero_apply] at hi
    have hterm : ∀ j : Fin N,
        fderiv ℝ (fun w ↦ ((G w)ᵀ * G w) i j) z (EuclideanSpace.single j (1 : ℝ)) =
          ∑ m : Fin N,
            (G z m j * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single i (1 : ℝ)) +
              G z m i * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single j (1 : ℝ))) := by
      intro j
      have hfun : (fun w ↦ ((G w)ᵀ * G w) i j) = fun w ↦ ∑ m : Fin N, G w m i * G w m j := by
        ext w; simp [Matrix.mul_apply]
      have hfd_ij : HasFDerivAt (fun w ↦ ∑ m : Fin N, G w m i * G w m j)
          (∑ m : Fin N,
            (G z m i • ((clmEntryCLM m j).comp (fderiv ℝ (fderiv ℝ ŷ) z)) +
              G z m j • ((clmEntryCLM m i).comp (fderiv ℝ (fderiv ℝ ŷ) z)))) z :=
        HasFDerivAt.fun_sum fun m _ ↦
          (hasFDerivAt_deformationMatrix_entry hŷ_at m i).fun_mul
            (hasFDerivAt_deformationMatrix_entry hŷ_at m j)
      rw [hfun, hfd_ij.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← (hasFDerivAt_deformationMatrix_entry hŷ_at m j).fderiv,
        ← (hasFDerivAt_deformationMatrix_entry hŷ_at m i).fderiv,
        fderiv_deformationMatrix_comm hŷ_at m i j]
      ring
    have hsum_eq : (∑ j : Fin N,
        fderiv ℝ (fun w ↦ ((G w)ᵀ * G w) i j) z (EuclideanSpace.single j (1 : ℝ))) =
        (∑ m : Fin N, ∑ j : Fin N,
          G z m j * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single i (1 : ℝ))) +
        ∑ m : Fin N, G z m i *
          ∑ j : Fin N, fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single j (1 : ℝ)) := by
      calc (∑ j : Fin N, fderiv ℝ (fun w ↦ ((G w)ᵀ * G w) i j) z (EuclideanSpace.single j (1 : ℝ)))
          = ∑ j : Fin N, ∑ m : Fin N,
              (G z m j * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single i (1 : ℝ)) +
                G z m i * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single j (1 : ℝ))) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = ∑ m : Fin N, ∑ j : Fin N,
              (G z m j * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single i (1 : ℝ)) +
                G z m i * fderiv ℝ (fun w ↦ G w m j) z (EuclideanSpace.single j (1 : ℝ))) :=
            Finset.sum_comm
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq, hnorm_deriv i, zero_add] at hi
    simpa [Matrix.mulVec, dotProduct, matrixDiv_apply] using hi
  have hdet_ne : ((G z)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (mem_linPos_iff.mp hGz_lin).ne'
  have hinj : Function.Injective ((G z)ᵀ).mulVec :=
    Matrix.posDef_rightCauchyGreen_iff_mulVec_injective.mp
      (Matrix.posDef_rightCauchyGreen_iff_det_ne_zero.mpr hdet_ne)
  exact WithLp.ofLp_injective 2 (hinj (hmulVec_zero.trans (Matrix.mulVec_zero _).symm))

private lemma orthPos_svd_symm_of_unique_zero {N : ℕ} {σ : Fin N → ℝ} {k : Fin N}
    (hσ_nn : ∀ i, 0 ≤ σ i) (hσk : σ k = 0) (hσ_ne : ∀ j, j ≠ k → σ j ≠ 0)
    {Q R : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N)
    (hQSR : Q * Matrix.diagonal σ * R = Matrix.diagonal σ) :
    Q = Rᵀ := by
  let S₀ := Matrix.diagonal σ
  have hsq : Rᵀ * Matrix.diagonal (fun i ↦ σ i ^ 2) * R = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    have h1 : (Q * S₀ * R)ᵀ * (Q * S₀ * R) = S₀ᵀ * S₀ := by rw [hQSR]
    have hdiag_sq : S₀ * S₀ = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [S₀, sq, *]
    have h2 : (Q * S₀ * R)ᵀ * (Q * S₀ * R) = Rᵀ * (S₀ * S₀) * R := by
      calc (Q * S₀ * R)ᵀ * (Q * S₀ * R)
          = Rᵀ * S₀ * (Qᵀ * Q) * S₀ * R := by
              simp only [S₀, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Rᵀ * (S₀ * S₀) * R := by
              rw [(mem_orthPos_iff.mp hQ).1, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [h2, Matrix.diagonal_transpose, hdiag_sq] at h1
    exact h1
  have hcomm_sq : Matrix.diagonal (fun i ↦ σ i ^ 2) * R =
      R * Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    calc Matrix.diagonal (fun i ↦ σ i ^ 2) * R
        = (R * Rᵀ) * Matrix.diagonal (fun i ↦ σ i ^ 2) * R := by
            rw [mul_transpose_of_mem_orthPos hR, Matrix.one_mul]
      _ = R * (Rᵀ * Matrix.diagonal (fun i ↦ σ i ^ 2) * R) := by simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal (fun i ↦ σ i ^ 2) := by rw [hsq]
  have hcomm : S₀ * R = R * S₀ := by
    ext i j
    have hij_sq := congrFun (congrFun hcomm_sq i) j
    simp only [S₀, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij_sq ⊢
    rcases eq_or_ne (σ i) (σ j) with heq | hne
    · rw [heq]; ring
    · have hsum_pos : 0 < σ i + σ j := by
        have hi := hσ_nn i
        have hj := hσ_nn j
        rcases hi.eq_or_lt with hi0 | hi_pos
        · have hj_ne : σ j ≠ 0 := by rw [← hi0] at hne; exact hne.symm
          linarith [lt_of_le_of_ne hj hj_ne.symm]
        · linarith
      have hfac : (σ i + σ j) * ((σ i - σ j) * R i j) = 0 := by linarith
      have hsub_ne : σ i - σ j ≠ 0 := sub_ne_zero.mpr hne
      have hRij : R i j = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hsum_pos.ne')).resolve_left hsub_ne
      simp [hRij]
  let M := Q * R
  have hM : M ∈ orthPos N := mul_mem_orthPos hQ hR
  have hMS₀ : M * S₀ = S₀ := by
    calc (Q * R) * S₀ = Q * (R * S₀) := Matrix.mul_assoc Q R S₀
      _ = Q * (S₀ * R) := by rw [← hcomm]
      _ = Q * S₀ * R := (Matrix.mul_assoc Q S₀ R).symm
      _ = S₀ := hQSR
  have hM_col : ∀ i j : Fin N, j ≠ k → M i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
    intro i j hjk
    have hentry := congrFun (congrFun hMS₀ i) j
    simp only [S₀, Matrix.mul_diagonal] at hentry
    have hσj_ne : σ j ≠ 0 := hσ_ne j hjk
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq] at hentry
      rw [Matrix.one_apply_eq]
      exact mul_right_cancel₀ hσj_ne (by linarith)
    · rw [Matrix.diagonal_apply_ne _ hij] at hentry
      rw [Matrix.one_apply_ne hij]
      exact (mul_eq_zero.mp hentry).resolve_right hσj_ne
  have hM_row_k : ∀ i : Fin N, i ≠ k → M i k = 0 := by
    intro i hik
    have hMMt := congrFun (congrFun (mul_transpose_of_mem_orthPos hM) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hMMt
    have hsplit : (∑ j : Fin N, M i j * Mᵀ j i) =
        M i k * M i k + ∑ j ∈ Finset.univ.erase k, M i j * M i j := by
      simp_rw [Matrix.transpose_apply]
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ M i j * M i j) (Finset.mem_univ k)).symm
    have herase : (∑ j ∈ Finset.univ.erase k, M i j * M i j) = 1 := by
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      rw [Finset.sum_eq_single i]
      · rw [hM_col i i hik, Matrix.one_apply_eq, mul_one]
      · intro j hj hji
        rw [hM_col i j (Finset.ne_of_mem_erase hj), Matrix.one_apply_ne hji.symm, zero_mul]
      · intro hi_not; exact False.elim (hi_not hi_mem)
    rw [hsplit, herase] at hMMt
    exact mul_self_eq_zero.mp (by linarith)
  have hM_diag : M = Matrix.diagonal (Function.update (1 : Fin N → ℝ) k (M k k)) := by
    ext i j
    rcases eq_or_ne j k with rfl | hjk
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [hM_row_k i hij, Matrix.diagonal_apply_ne _ hij]
    · rw [hM_col i j hjk]
      rcases eq_or_ne i j with rfl | hij
      · simp [hjk]
      · simp [hij]
  have hMkk : M k k = 1 := by
    have hdet : M.det = 1 := (mem_orthPos_iff.mp hM).2
    rw [hM_diag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hdet
    simpa using hdet
  have hM_one : M = 1 := by
    rw [hM_diag, hMkk]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  calc Q = Q * (R * Rᵀ) := by rw [mul_transpose_of_mem_orthPos hR, Matrix.mul_one]
    _ = M * Rᵀ := (Matrix.mul_assoc Q R Rᵀ).symm
    _ = Rᵀ := by rw [hM_one, Matrix.one_mul]

private lemma matrixDiv_eq_zero_of_unique_zero_stress {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {μ₀ σ : Fin N → ℝ} {k : Fin N}
    (hU : IsOpen U) (hŷ_c2 : ContDiffOn ℝ 2 ŷ U)
    (hσ_pair : ∀ i j : Fin N, i ≠ j → 0 ≤ σ i + σ j)
    (hσk : σ k = 0) (hσ_ne : ∀ j, j ≠ k → σ j ≠ 0)
    (hsvd : ∀ w ∈ U, ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      Matrix.deformationMatrix ŷ w = Q * Matrix.diagonal μ₀ * R ∧
        Q * Matrix.diagonal σ * R = Matrix.diagonal σ)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ U) :
    matrixDiv (Matrix.deformationMatrix ŷ) z = 0 := by
  let G := Matrix.deformationMatrix ŷ
  have hσ_nn : ∀ j : Fin N, 0 ≤ σ j := by
    intro j
    rcases eq_or_ne j k with rfl | hjk
    · exact hσk.ge
    · have h := hσ_pair k j hjk.symm
      linarith
  have hsym_tr : ∀ w ∈ U, (G w)ᵀ = G w ∧ (G w).trace = ∑ m : Fin N, μ₀ m := by
    intro w hw
    obtain ⟨Q, hQ, R, hR, hGw, hQSR⟩ := hsvd w hw
    have hQR : Q = Rᵀ := orthPos_svd_symm_of_unique_zero hσ_nn hσk hσ_ne hQ hR hQSR
    rw [hQR] at hGw
    dsimp only [G]
    refine ⟨?_, ?_⟩
    · rw [hGw]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    · rw [hGw, Matrix.trace_mul_comm, ← Matrix.mul_assoc R Rᵀ, mul_transpose_of_mem_orthPos hR,
        Matrix.one_mul]
      simp [Matrix.trace]
  have hŷ_at : ContDiffAt ℝ 2 ŷ z := hŷ_c2.contDiffAt (hU.mem_nhds hz)
  ext i
  rw [matrixDiv_apply, PiLp.zero_apply]
  have htr_fd : HasFDerivAt (fun w ↦ ∑ j : Fin N, G w j j)
      (∑ j : Fin N, (clmEntryCLM j j).comp (fderiv ℝ (fderiv ℝ ŷ) z)) z :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_deformationMatrix_entry hŷ_at j j
  have htr_ev : (fun w ↦ ∑ j : Fin N, G w j j) =ᶠ[𝓝 z] fun _ ↦ ∑ m : Fin N, μ₀ m := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hsym_tr w hw).2
  have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ)))
    (htr_fd.unique ((hasFDerivAt_const (∑ m : Fin N, μ₀ m) z).congr_of_eventuallyEq htr_ev))
  simp only [FunLike.coe_sum, Finset.sum_apply, zero_apply] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev_sym : (fun w ↦ G w i j) =ᶠ[𝓝 z] fun w ↦ G w j i := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (congrFun (congrFun (hsym_tr w hw).1 i) j).symm
  rw [hev_sym.fderiv_eq, fderiv_deformationMatrix_comm hŷ_at j i j,
    ← (hasFDerivAt_deformationMatrix_entry hŷ_at j j).fderiv]

private lemma fin3_two_zeros_of_antitone_of_pairwise {σ : Fin 3 → ℝ}
    (hanti : Antitone σ) (hpair : ∀ i j : Fin 3, i ≠ j → 0 ≤ σ i + σ j)
    (hcard : (Finset.univ.filter (fun i : Fin 3 ↦ σ i = 0)).card = 2) :
    0 < σ 0 ∧ σ 1 = 0 ∧ σ 2 = 0 := by
  let Z := Finset.univ.filter (fun i : Fin 3 ↦ σ i = 0)
  have hZ_card : Z.card = 2 := hcard
  have h1lt : 1 < Z.card := by omega
  obtain ⟨a, haZ, _, _, -⟩ := Finset.one_lt_card.mp h1lt
  have ha0 : σ a = 0 := (Finset.mem_filter.mp haZ).2
  have hσ_nn : ∀ m : Fin 3, 0 ≤ σ m := by
    intro m
    rcases eq_or_ne m a with rfl | hma
    · exact ha0.ge
    · have h := hpair a m hma.symm
      linarith
  have hσ0_ne : σ 0 ≠ 0 := by
    intro h0
    have hall : ∀ m : Fin 3, σ m = 0 := fun m ↦
      le_antisymm ((hanti (Fin.zero_le m)).trans h0.le) (hσ_nn m)
    have hZ_univ : Z = Finset.univ := by
      ext m; simp [Z, hall m]
    have hZ3 : Z.card = 3 := by rw [hZ_univ]; simp
    omega
  have hσ0_pos : 0 < σ 0 := lt_of_le_of_ne (hσ_nn 0) hσ0_ne.symm
  have hσ1_zero : σ 1 = 0 := by
    by_contra h1_ne
    have hZ_sub : Z ⊆ {2} := by
      intro m hm
      have hm0 : σ m = 0 := (Finset.mem_filter.mp hm).2
      fin_cases m
      · exact False.elim (hσ0_ne hm0)
      · exact False.elim (h1_ne hm0)
      · simp
    have hle1 : Z.card ≤ ({(2 : Fin 3)} : Finset (Fin 3)).card := Finset.card_le_card hZ_sub
    simp at hle1
    omega
  have hσ2_zero : σ 2 = 0 :=
    le_antisymm ((hanti (by decide : (1 : Fin 3) ≤ 2)).trans hσ1_zero.le) (hσ_nn 2)
  exact ⟨hσ0_pos, hσ1_zero, hσ2_zero⟩

private lemma rightCauchyGreen_eq_of_fin3_two_zeros {μ₀ σ : Fin 3 → ℝ}
    {G_w Q R : Matrix (Fin 3) (Fin 3) ℝ}
    (hμ₀0 : 0 < μ₀ 0) (hμ12 : μ₀ 1 = μ₀ 2)
    (hσ0 : 0 < σ 0) (hσ1 : σ 1 = 0) (hσ2 : σ 2 = 0)
    (hQ : Q ∈ orthPos 3) (hR : R ∈ orthPos 3)
    (hGw : G_w = Q * Matrix.diagonal μ₀ * R)
    (hGtS : G_wᵀ * Matrix.diagonal σ = Rᵀ * (Matrix.diagonal μ₀ * Matrix.diagonal σ) * R) :
    G_wᵀ * G_w = (μ₀ 1 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      ((μ₀ 0 ^ 2 - μ₀ 1 ^ 2) * (μ₀ 0 * σ 0)⁻¹) • (G_wᵀ * Matrix.diagonal σ) := by
  let E₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
  have hLS₀ : Matrix.diagonal μ₀ * Matrix.diagonal σ = (μ₀ 0 * σ 0) • E₀ := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [E₀, hσ1, hσ2]
  have hL2 : Matrix.diagonal μ₀ * Matrix.diagonal μ₀ =
      (μ₀ 1 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (μ₀ 0 ^ 2 - μ₀ 1 ^ 2) • E₀ := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [E₀, hμ12, sq]
  have hGtG : G_wᵀ * G_w = Rᵀ * (Matrix.diagonal μ₀ * Matrix.diagonal μ₀) * R := by
    rw [hGw]
    calc (Q * Matrix.diagonal μ₀ * R)ᵀ * (Q * Matrix.diagonal μ₀ * R)
        = Rᵀ * Matrix.diagonal μ₀ * (Qᵀ * Q) * Matrix.diagonal μ₀ * R := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Rᵀ * (Matrix.diagonal μ₀ * Matrix.diagonal μ₀) * R := by
            rw [(mem_orthPos_iff.mp hQ).1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hGtS_E : G_wᵀ * Matrix.diagonal σ = (μ₀ 0 * σ 0) • (Rᵀ * E₀ * R) := by
    rw [hGtS, hLS₀, Matrix.mul_smul, Matrix.smul_mul]
  have hne : μ₀ 0 * σ 0 ≠ 0 := (mul_pos hμ₀0 hσ0).ne'
  rw [hGtG, hL2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, (mem_orthPos_iff.mp hR).1, Matrix.mul_smul, Matrix.smul_mul,
    hGtS_E, smul_smul, inv_mul_cancel_right₀ hne]

private lemma matrixDiv_eq_zero_of_four_stress_cases {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {μ₀ σ : Fin N → ℝ}
    (hN : N = 2 ∨ N = 3) (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hsroc : IsStrictRankOneConvexEnergy W) (hμ₀ : μ₀ ∈ posOrthant N)
    (hσ_def : σ = stretchPartial (stretchRep W) μ₀)
    (hσ_anti : Antitone σ) (hpair : IsPairwiseNondecreasingAt (stretchRep W) μ₀)
    (hU_open : IsOpen U) (hŷ_c2 : ContDiffOn ℝ 2 ŷ U)
    (hG_lin : ∀ w ∈ U, Matrix.deformationMatrix ŷ w ∈ linPos N)
    (hG_norm_sq : ∀ w ∈ U, ‖Matrix.deformationMatrix ŷ w‖ ^ 2 = ∑ k : Fin N, μ₀ k ^ 2)
    (hG_W : ∀ w ∈ U, W (Matrix.deformationMatrix ŷ w) = stretchRep W μ₀)
    (hG_S : ∀ w ∈ U, piolaStress W (Matrix.deformationMatrix ŷ w) = Matrix.diagonal σ)
    (hG_svd : ∀ w ∈ U, ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      Matrix.deformationMatrix ŷ w = Q * Matrix.diagonal μ₀ * R ∧
        Q * Matrix.diagonal σ * R = Matrix.diagonal σ) :
    ∀ z ∈ U, matrixDiv (Matrix.deformationMatrix ŷ) z = 0 := by
  have hG_GtS_svd : ∀ w ∈ U, ∀ Q R : Matrix (Fin N) (Fin N) ℝ,
      Q ∈ orthPos N → Matrix.deformationMatrix ŷ w = Q * Matrix.diagonal μ₀ * R →
      Q * Matrix.diagonal σ * R = Matrix.diagonal σ →
      (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ =
        Rᵀ * (Matrix.diagonal μ₀ * Matrix.diagonal σ) * R := by
    intro w _ Q R hQ hGw hQSR
    conv_lhs => rw [hGw, ← hQSR]
    calc (Q * Matrix.diagonal μ₀ * R)ᵀ * (Q * Matrix.diagonal σ * R)
        = Rᵀ * Matrix.diagonal μ₀ * (Qᵀ * Q) * Matrix.diagonal σ * R := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Rᵀ * (Matrix.diagonal μ₀ * Matrix.diagonal σ) * R := by
            rw [(mem_orthPos_iff.mp hQ).1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hG_sym : ∀ w ∈ U,
      (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ =
        Matrix.diagonal σ * Matrix.deformationMatrix ŷ w := by
    intro w hw
    obtain ⟨Q, hQ, R, _, hGw, hQSR⟩ := hG_svd w hw
    have hGtS := hG_GtS_svd w hw Q R hQ hGw hQSR
    have hsym : ((Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ)ᵀ =
        (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ := by
      rw [hGtS]
      simp [Matrix.transpose_mul, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
    calc (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ
        = ((Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ)ᵀ := hsym.symm
      _ = Matrix.diagonal σ * Matrix.deformationMatrix ŷ w := by simp [Matrix.transpose_mul]
  have hpair_σ : ∀ i j : Fin N, i ≠ j → 0 ≤ σ i + σ j := by
    rw [hσ_def]; exact isPairwiseNondecreasingAt_iff.mp hpair
  let Z : Finset (Fin N) := Finset.univ.filter fun i ↦ σ i = 0
  have hZ_le : Z.card ≤ N := by simpa using Finset.card_le_univ Z
  by_cases hZ0 : Z.card = 0
  · intro z hz
    have hne0 : ∀ i : Fin N, σ i ≠ 0 := by
      intro i hi0
      have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      rw [Finset.card_eq_zero.mp hZ0] at hiZ
      exact Finset.notMem_empty i hiZ
    have hsmul := (matrixDiv_transpose_mul_diagonal_eq_zero_and_smul hW hU_open hŷ_c2 hG_lin
      hG_W hG_S hG_sym hz).2
    ext i
    exact (mul_eq_zero.mp (hsmul i)).resolve_left (hne0 i)
  · by_cases hZ1 : Z.card = 1
    · obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hZ1
      have hkZ : k ∈ Z := by rw [hk_eq]; exact Finset.mem_singleton_self k
      have hσk : σ k = 0 := (Finset.mem_filter.mp hkZ).2
      have hσ_ne : ∀ j : Fin N, j ≠ k → σ j ≠ 0 := by
        intro j hjk hj0
        have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
        rw [hk_eq, Finset.mem_singleton] at hjZ
        exact hjk hjZ
      intro z hz
      exact matrixDiv_eq_zero_of_unique_zero_stress hU_open hŷ_c2 hpair_σ hσk hσ_ne hG_svd hz
    · by_cases hZN : Z.card = N
      · have hZ_univ : Z = Finset.univ := Finset.eq_univ_of_card Z (by simpa using hZN)
        have hσ_all_zero : ∀ i : Fin N, σ i = 0 := fun i ↦ by
          have hiZ : i ∈ Z := by rw [hZ_univ]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hiZ).2
        have hμ₀_all_eq : ∀ i j : Fin N, μ₀ i = μ₀ j := by
          intro i j
          by_contra hne
          have hbe := strict_baker_ericksen_of_isStrictRankOneConvexEnergy hW hiso hsroc hμ₀ hne
          rw [← hσ_def, hσ_all_zero i, hσ_all_zero j] at hbe
          linarith
        have hN_pos : 0 < N := by omega
        let c := μ₀ ⟨0, hN_pos⟩
        have hdiag_c : Matrix.diagonal μ₀ = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
          ext r s
          rcases eq_or_ne r s with rfl | hrs
          · simp [c, hμ₀_all_eq r ⟨0, hN_pos⟩]
          · simp [hrs]
        have hGtG_const : ∀ w ∈ U,
            (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.deformationMatrix ŷ w =
              (c ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
          intro w hw
          obtain ⟨Q, hQ, R, hR, hGw, -⟩ := hG_svd w hw
          have hQR_orth : Q * R ∈ orthPos N := mul_mem_orthPos hQ hR
          have hGw_c : Matrix.deformationMatrix ŷ w = c • (Q * R) := by
            rw [hGw, hdiag_c]; simp
          rw [hGw_c, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
            (mem_orthPos_iff.mp hQR_orth).1]
        intro z hz
        have hdivC :
            matrixDiv (fun w ↦ (Matrix.deformationMatrix ŷ w)ᵀ *
              Matrix.deformationMatrix ŷ w) z = 0 := by
          rw [matrixDiv_congr_nhds (eventually_of_mem (hU_open.mem_nhds hz) hGtG_const)]
          exact matrixDiv_const _ z
        exact matrixDiv_eq_zero_of_matrixDiv_rightCauchyGreen_eq_zero hU_open hŷ_c2 hz
          (hG_lin z hz) hG_norm_sq hdivC
      · have hN3 : N = 3 := by omega
        subst hN3
        have hZ2 : Z.card = 2 := by omega
        obtain ⟨hσ0_pos, hσ1_zero, hσ2_zero⟩ :=
          fin3_two_zeros_of_antitone_of_pairwise hσ_anti hpair_σ hZ2
        have hμ12 : μ₀ 1 = μ₀ 2 := by
          by_contra hne
          have hbe := strict_baker_ericksen_of_isStrictRankOneConvexEnergy hW hiso hsroc hμ₀ hne
          rw [← hσ_def, hσ1_zero, hσ2_zero] at hbe
          linarith
        let c₁ : ℝ := (μ₀ 0 ^ 2 - μ₀ 1 ^ 2) * (μ₀ 0 * σ 0)⁻¹
        have hGtG_lin : ∀ w ∈ U,
            (Matrix.deformationMatrix ŷ w)ᵀ * Matrix.deformationMatrix ŷ w =
              (μ₀ 1 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
                c₁ • ((Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ) := by
          intro w hw
          obtain ⟨Q, hQ, R, hR, hGw, hQSR⟩ := hG_svd w hw
          exact rightCauchyGreen_eq_of_fin3_two_zeros (mem_posOrthant_iff.mp hμ₀ 0) hμ12
            hσ0_pos hσ1_zero hσ2_zero hQ hR hGw (hG_GtS_svd w hw Q R hQ hGw hQSR)
        intro z hz
        have hdiv_GtS := (matrixDiv_transpose_mul_diagonal_eq_zero_and_smul hW hU_open hŷ_c2
          hG_lin hG_W hG_S hG_sym hz).1
        have hGtS_diff :
            DifferentiableAt ℝ
              (fun w ↦ c₁ • ((Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ)) z := by
          have hz_c2 : ContDiffAt ℝ 2 ŷ z := hŷ_c2.contDiffAt (hU_open.mem_nhds hz)
          refine differentiableAt_pi.mpr fun r ↦ differentiableAt_pi.mpr fun s ↦ ?_
          have hfun : (fun w ↦ (c₁ • ((Matrix.deformationMatrix ŷ w)ᵀ * Matrix.diagonal σ)) r s) =
              fun w ↦ c₁ * (Matrix.deformationMatrix ŷ w s r * σ s) := by
            ext w; simp [Matrix.mul_diagonal]
          rw [hfun]
          exact (((hasFDerivAt_deformationMatrix_entry hz_c2 s r).differentiableAt.mul_const
            (σ s)).const_mul c₁)
        have hdivC :
            matrixDiv (fun w ↦ (Matrix.deformationMatrix ŷ w)ᵀ *
              Matrix.deformationMatrix ŷ w) z = 0 := by
          rw [matrixDiv_congr_nhds (eventually_of_mem (hU_open.mem_nhds hz) hGtG_lin),
            matrixDiv_add (differentiableAt_const _) hGtS_diff, matrixDiv_const, zero_add,
            matrixDiv_smul, hdiv_GtS, smul_zero]
        exact matrixDiv_eq_zero_of_matrixDiv_rightCauchyGreen_eq_zero hU_open hŷ_c2 hz
          (hG_lin z hz) hG_norm_sq hdivC

/-! ### Step 3: Harmonicity and Constant Frobenius Norm Imply Constant Gradient -/

private lemma sum_third_fderiv_eq_zero_of_harmonicOnNhd {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hU_open : IsOpen U) (hharm : InnerProductSpace.HarmonicOnNhd ŷ U)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ U) (j m : Fin N) :
    ∑ k : Fin N,
      (fderiv ℝ (fderiv ℝ (fderiv ℝ ŷ)) z (EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).ofLp m = 0 := by
  let D1 := fderiv ℝ ŷ
  let D2 := fderiv ℝ D1
  have hŷ_c3 : ContDiffAt ℝ 3 ŷ z := (hharm z hz).analyticAt.contDiffAt
  have hD1_c2 : ContDiffAt ℝ 2 D1 z := hŷ_c3.fderiv_right (m := 2) le_rfl
  have hD2_diff : DifferentiableAt ℝ D2 z :=
    (hD1_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm23 : ∀ k : Fin N,
      (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))).ofLp m =
      (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ))).ofLp m := by
    intro k
    have hfd1 := hasFDerivAt_clm2Entry hD2_diff k j m
    have hfd2 := hasFDerivAt_clm2Entry hD2_diff j k m
    have hev : (fun w ↦ clm2EntryCLM k j m (D2 w)) =ᶠ[𝓝 z]
        fun w ↦ clm2EntryCLM j k m (D2 w) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp m)
        ((hharm w hw).1.isSymmSndFDerivAt (by simp)
          (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single k (1 : ℝ)))
      (hfd1.unique (hfd2.congr_of_eventuallyEq hev))
  have hcomm12 : ∀ k : Fin N,
      (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ))).ofLp m =
      (fderiv ℝ D2 z (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ))).ofLp m := fun k ↦
    congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦
      (L (EuclideanSpace.single k (1 : ℝ))).ofLp m)
      ((hD1_c2.isSymmSndFDerivAt (by simp))
        (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
  have hlap_fd : HasFDerivAt
      (fun w ↦ ∑ k : Fin N, clm2EntryCLM k k m (D2 w))
      (∑ k : Fin N, (clm2EntryCLM k k m).comp (fderiv ℝ D2 z)) z :=
    HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_clm2Entry hD2_diff k k m
  have hlap_ev : (fun w ↦ ∑ k : Fin N, clm2EntryCLM k k m (D2 w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(hharm z hz).2] with w hw
    have hlap_w := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp m)
      (congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ŷ
        (EuclideanSpace.basisFun (Fin N) ℝ)) w)
    rw [hw, Pi.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum,
      Finset.sum_apply] at hlap_w
    exact (Finset.sum_congr rfl fun k _ ↦ by
      rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]; rfl).trans hlap_w.symm
  have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ)))
    (hlap_fd.unique ((hasFDerivAt_const 0 z).congr_of_eventuallyEq hlap_ev))
  simp only [FunLike.coe_sum, Finset.sum_apply, zero_apply] at h0
  exact (Finset.sum_congr rfl fun k _ ↦ (hcomm23 k).trans (hcomm12 k)).trans h0

private lemma exists_deformationMatrix_const_of_harmonicOnNhd_of_norm_sq_const {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {C₀ : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hharm : InnerProductSpace.HarmonicOnNhd ŷ U)
    (hnorm_sq : ∀ w ∈ U, ‖Matrix.deformationMatrix ŷ w‖ ^ 2 = C₀) :
    ∃ G₀ : Matrix (Fin N) (Fin N) ℝ, ∀ z ∈ U, Matrix.deformationMatrix ŷ z = G₀ := by
  let D1 := fderiv ℝ ŷ
  let D2 := fderiv ℝ D1
  have hŷ_c2 : ∀ w ∈ U, ContDiffAt ℝ 2 ŷ w := fun w hw ↦ (hharm w hw).1
  have hŷ_c3 : ∀ w ∈ U, ContDiffAt ℝ 3 ŷ w :=
    fun w hw ↦ (hharm w hw).analyticAt.contDiffAt
  have hD2_zero : ∀ z ∈ U, ∀ k j m : Fin N,
      (D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).ofLp m = 0 := by
    intro z hz
    have hD1_c2 : ContDiffAt ℝ 2 D1 z := (hŷ_c3 z hz).fderiv_right (m := 2) le_rfl
    have hD2_diff : DifferentiableAt ℝ D2 z :=
      (hD1_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsecond_k : ∀ k : Fin N,
        (∑ m : Fin N, ∑ j : Fin N,
          ((D2 z (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).ofLp m) ^ 2) +
        (∑ m : Fin N, ∑ j : Fin N,
          Matrix.deformationMatrix ŷ z m j *
            (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ))).ofLp m) = 0 := by
      intro k
      have hfd_2 : HasFDerivAt
          (fun w ↦ ∑ m : Fin N, ∑ j : Fin N,
            Matrix.deformationMatrix ŷ w m j * clm2EntryCLM k j m (D2 w))
          (∑ m : Fin N, ∑ j : Fin N,
            (Matrix.deformationMatrix ŷ z m j • ((clm2EntryCLM k j m).comp (fderiv ℝ D2 z)) +
              (clm2EntryCLM k j m (D2 z)) • ((clmEntryCLM m j).comp (D2 z)))) z :=
        HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun j _ ↦
          (hasFDerivAt_deformationMatrix_entry (hŷ_c2 z hz) m j).fun_mul
            (hasFDerivAt_clm2Entry hD2_diff k j m)
      have hev : (fun w ↦ ∑ m : Fin N, ∑ j : Fin N,
          Matrix.deformationMatrix ŷ w m j * clm2EntryCLM k j m (D2 w)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
        eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦
          sum_deformationMatrix_mul_snd_eq_zero_of_norm_sq_const hU_open hnorm_sq hw
            (hŷ_c2 w hw) k
      have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single k (1 : ℝ)))
        (hfd_2.unique ((hasFDerivAt_const 0 z).congr_of_eventuallyEq hev))
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
        zero_apply] at h0
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans h0
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((D2 z (EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))).ofLp m) ^ 2 +
        Matrix.deformationMatrix ŷ z m j *
          (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).ofLp m =
        Matrix.deformationMatrix ŷ z m j *
          (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).ofLp m +
        (D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).ofLp m *
          (D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).ofLp m
      ring
    have hsum_sq_zero :
        ∑ k : Fin N, ∑ m : Fin N, ∑ j : Fin N,
          ((D2 z (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).ofLp m) ^ 2 = 0 := by
      have hsum_all := Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦ hsecond_k k
      rw [Finset.sum_add_distrib] at hsum_all
      have hrem_zero : (∑ k : Fin N, ∑ m : Fin N, ∑ j : Fin N,
          Matrix.deformationMatrix ŷ z m j *
            (fderiv ℝ D2 z (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ))).ofLp m) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.mul_sum, sum_third_fderiv_eq_zero_of_harmonicOnNhd hU_open hharm hz j m,
          mul_zero]
      linarith
    intro k j m
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦
      Finset.sum_nonneg fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)).mp
      hsum_sq_zero k (Finset.mem_univ k)
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)).mp hk0 m (Finset.mem_univ m)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)).mp
      hm0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj0
  have hG_diff : DifferentiableOn ℝ (Matrix.deformationMatrix ŷ) U := by
    rw [deformationMatrix_eq_comp_fderiv ŷ]
    intro z hz
    have hfd_y : DifferentiableAt ℝ D1 z :=
      ((hŷ_c2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((clmToMatrixCLM N).differentiableAt.comp z hfd_y).differentiableWithinAt
  have hG_fderiv_zero : U.EqOn (fderiv ℝ (Matrix.deformationMatrix ŷ)) 0 := by
    intro z hz
    ext v m j
    rw [Pi.zero_apply, zero_apply, Matrix.zero_apply]
    have hv_sum : v = ∑ k : Fin N, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext r
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp
    have hfd_G : HasFDerivAt (Matrix.deformationMatrix ŷ)
        ((clmToMatrixCLM N).comp (D2 z)) z := by
      rw [deformationMatrix_eq_comp_fderiv ŷ]
      have hfd_y : DifferentiableAt ℝ D1 z :=
        ((hŷ_c2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (clmToMatrixCLM N).hasFDerivAt.comp z hfd_y.hasFDerivAt
    rw [hfd_G.fderiv, hv_sum, map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      clmToMatrixCLM_apply, hD2_zero z hz k j m, mul_zero]
  exact hU_open.exists_is_const_of_fderiv_eq_zero hU_conn.isPreconnected hG_diff hG_fderiv_zero

/-! ### Main Global Uniqueness Theorem -/

/-- Global uniqueness for the mixed displacement/dead-load problem in two and three dimensions for
isotropic stored-energy functions: under the origin partition condition, strict rank-one convexity
of a $C^2$ isotropic stored energy $W$, an isolated point of convexity of the symmetric stretch
representation $\Phi = \text{`stretchRep W`}$ at $\lambda(F_0)$, and the pairwise nondecreasing
condition $\partial_i \Phi(\lambda(F_0)) + \partial_j \Phi(\lambda(F_0)) \ge 0$ ($i \ne j$), the
homogeneous deformation $x \mapsto F_0 x$ is the unique classical equilibrium solution on
$\Omega$. -/
theorem uniqueness_of_isotropic_isolatedConvex {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hN : N = 2 ∨ N = 3) (hR : R.IsAdmissibleMixedRegion)
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hpart : R.IsOriginPartitioned) (hsroc : IsStrictRankOneConvexEnergy W)
    (hiso_conv : IsIsolatedConvexAt (stretchRep W) (principalStretches F₀))
    (hpair : IsPairwiseNondecreasingAt (stretchRep W) (principalStretches F₀))
    (hy : SolvesProblemA W R F₀ y) :
    ∀ x ∈ R.region, y x = F₀.toEuclideanLin x := by
  let μ₀ := principalStretches F₀
  let σ := stretchPartial (stretchRep W) μ₀
  have hμ₀ : μ₀ ∈ posOrthant N := principalStretches_mem_posOrthant hF₀
  obtain ⟨hstretch, -⟩ := isIsolatedConvexAt_iff.mp hiso_conv
  have hσ_anti : Antitone σ := fun i j hij ↦
    stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch (antitone_principalStretches F₀ hij)
  obtain ⟨hstretches_const, hS_const, hdir_grad⟩ :=
    principalStretches_and_piolaStress_const_of_solvesProblemA hR hW hiso hF₀ hpart hsroc
      hiso_conv hpair hy
  obtain ⟨heq, hbcD, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨hy2, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  obtain ⟨Q₀, hQ₀, R₀, hR₀, _, hS₀_svd⟩ := exists_orthPos_svd_and_piolaStress hW hiso hF₀
  let L_Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) Q₀ᵀ
  let L_R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) R₀ᵀ
  let L_R_inv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) R₀
  have hLR_left_inv : ∀ w : EuclideanSpace ℝ (Fin N), L_R (L_R_inv w) = w := by
    intro w; ext i
    change (R₀ᵀ *ᵥ (R₀ *ᵥ w.ofLp)) i = w.ofLp i
    rw [Matrix.mulVec_mulVec, (mem_orthPos_iff.mp hR₀).1, Matrix.one_mulVec]
  have hLR_right_inv : ∀ z : EuclideanSpace ℝ (Fin N), L_R_inv (L_R z) = z := by
    intro z; ext i
    change (R₀ *ᵥ (R₀ᵀ *ᵥ z.ofLp)) i = z.ofLp i
    rw [Matrix.mulVec_mulVec, mul_transpose_of_mem_orthPos hR₀, Matrix.one_mulVec]
  let U : Set (EuclideanSpace ℝ (Fin N)) := L_R ⁻¹' interior R.region
  have hU_open : IsOpen U := isOpen_interior.preimage L_R.continuous
  have hU_eq_img : U = L_R_inv '' interior R.region := by
    ext z
    simp only [U, mem_preimage, mem_image]
    exact ⟨fun hz ↦ ⟨L_R z, hz, hLR_right_inv z⟩,
      by rintro ⟨w, hw, rfl⟩; rwa [hLR_left_inv]⟩
  have hU_conn : IsConnected U := by
    rw [hU_eq_img]
    exact hR.isConnected_interior.image L_R_inv L_R_inv.continuous.continuousOn
  let ŷ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := L_Q ∘ y ∘ L_R
  have hŷ_c2 : ContDiffOn ℝ 2 ŷ U :=
    L_Q.contDiff.comp_contDiffOn (hy2.comp L_R.contDiff.contDiffOn fun _ hz ↦ hz)
  have hG_formula : ∀ w ∈ U,
      Matrix.deformationMatrix ŷ w =
        Q₀ᵀ * deformationGradOn R.region y (L_R w) * R₀ᵀ := by
    intro w hw
    have hy_diff : DifferentiableAt ℝ y (L_R w) :=
      (hy2.contDiffAt (isOpen_interior.mem_nhds hw)).differentiableAt two_ne_zero
    have h1 : Matrix.deformationMatrix (L_Q ∘ (y ∘ L_R)) w =
        Matrix.deformationMatrix L_Q (y (L_R w)) * Matrix.deformationMatrix (y ∘ L_R) w :=
      Matrix.deformationMatrix_comp L_Q.differentiableAt
        (hy_diff.comp w L_R.differentiableAt)
    have h2 : Matrix.deformationMatrix (y ∘ L_R) w =
        Matrix.deformationMatrix y (L_R w) * Matrix.deformationMatrix L_R w :=
      Matrix.deformationMatrix_comp hy_diff L_R.differentiableAt
    rw [show ŷ = L_Q ∘ (y ∘ L_R) from rfl, h1, h2,
      Matrix.deformationMatrix_eq_of_hasFDerivAt L_Q.hasFDerivAt,
      Matrix.deformationMatrix_eq_of_hasFDerivAt L_R.hasFDerivAt,
      ← deformationGradOn_eq_deformationMatrix_of_mem_interior hw, Matrix.mul_assoc]
  have hG_lin : ∀ w ∈ U, Matrix.deformationMatrix ŷ w ∈ linPos N := fun w hw ↦ by
    rw [hG_formula w hw]
    exact mul_mem_linPos_of_orthPos (hlin (L_R w) (interior_subset hw))
      (transpose_mem_orthPos hQ₀) (transpose_mem_orthPos hR₀)
  have hG_stretches : ∀ w ∈ U, principalStretches (Matrix.deformationMatrix ŷ w) = μ₀ :=
    fun w hw ↦ by
      rw [hG_formula w hw,
        principalStretches_mul_orthPos _ (transpose_mem_orthPos hQ₀) (transpose_mem_orthPos hR₀),
        hstretches_const (L_R w) (interior_subset hw)]
  have hG_norm_sq : ∀ w ∈ U, ‖Matrix.deformationMatrix ŷ w‖ ^ 2 = ∑ k : Fin N, μ₀ k ^ 2 :=
    fun w hw ↦ by rw [← sum_sq_principalStretches_eq_norm_sq, hG_stretches w hw]
  have hG_W : ∀ w ∈ U, W (Matrix.deformationMatrix ŷ w) = stretchRep W μ₀ := fun w hw ↦ by
    rw [eq_stretchRep_principalStretches hiso (hG_lin w hw), hG_stretches w hw]
  have hG_S : ∀ w ∈ U, piolaStress W (Matrix.deformationMatrix ŷ w) = Matrix.diagonal σ :=
    fun w hw ↦ by
      rw [hG_formula w hw,
        piolaStress_mul_orthPos_of_isIsotropicEnergy hW hiso (hlin (L_R w) (interior_subset hw))
          (transpose_mem_orthPos hQ₀) (transpose_mem_orthPos hR₀),
        hS_const (L_R w) (interior_subset hw), hS₀_svd]
      calc Q₀ᵀ * (Q₀ * Matrix.diagonal σ * R₀) * R₀ᵀ
          = (Q₀ᵀ * Q₀) * Matrix.diagonal σ * (R₀ * R₀ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ := by
              rw [(mem_orthPos_iff.mp hQ₀).1, mul_transpose_of_mem_orthPos hR₀,
                Matrix.one_mul, Matrix.mul_one]
  have hG_svd : ∀ w ∈ U, ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      Matrix.deformationMatrix ŷ w = Q * Matrix.diagonal μ₀ * R ∧
        Q * Matrix.diagonal σ * R = Matrix.diagonal σ := by
    intro w hw
    obtain ⟨Q, hQ, R, hR, h1, h2⟩ := exists_orthPos_svd_and_piolaStress hW hiso (hG_lin w hw)
    rw [hG_stretches w hw] at h1 h2
    rw [hG_S w hw] at h2
    exact ⟨Q, hQ, R, hR, h1, h2.symm⟩
  have hdivG_zero := matrixDiv_eq_zero_of_four_stress_cases hN hW hiso hsroc hμ₀ rfl hσ_anti
    hpair hU_open hŷ_c2 hG_lin hG_norm_sq hG_W hG_S hG_svd
  have hharm : InnerProductSpace.HarmonicOnNhd ŷ U := by
    intro z hz
    refine ⟨hŷ_c2.contDiffAt (hU_open.mem_nhds hz), ?_⟩
    filter_upwards [hU_open.mem_nhds hz] with w hw
    rw [Pi.zero_apply, laplacian_eq_matrixDiv_deformationMatrix
      (hŷ_c2.contDiffAt (hU_open.mem_nhds hw)), hdivG_zero w hw]
  obtain ⟨G₀, hG_const⟩ := exists_deformationMatrix_const_of_harmonicOnNhd_of_norm_sq_const
    hU_open hU_conn hharm hG_norm_sq
  let M₀ : Matrix (Fin N) (Fin N) ℝ := Q₀ * G₀ * R₀
  have hgrad_int : ∀ x ∈ interior R.region, deformationGradOn R.region y x = M₀ := by
    intro x hx
    have hzU : L_R_inv x ∈ U := by
      change L_R (L_R_inv x) ∈ interior R.region
      rwa [hLR_left_inv]
    have hGz := (hG_const (L_R_inv x) hzU).symm.trans (hG_formula (L_R_inv x) hzU)
    rw [hLR_left_inv] at hGz
    calc deformationGradOn R.region y x
        = (Q₀ * Q₀ᵀ) * deformationGradOn R.region y x * (R₀ᵀ * R₀) := by
            rw [mul_transpose_of_mem_orthPos hQ₀, (mem_orthPos_iff.mp hR₀).1,
              Matrix.one_mul, Matrix.mul_one]
      _ = Q₀ * (Q₀ᵀ * deformationGradOn R.region y x * R₀ᵀ) * R₀ := by
            simp only [Matrix.mul_assoc]
      _ = M₀ := by rw [← hGz]
  have hF_cont : ContinuousOn (deformationGradOn R.region y) R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  have hgrad_reg : EqOn (deformationGradOn R.region y) (fun _ ↦ M₀) R.region :=
    EqOn.of_subset_closure hgrad_int hF_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  obtain ⟨x₀, hx₀D⟩ := hR.dirichletPart_nonempty
  have hM₀_eq : M₀ = F₀ :=
    (hgrad_reg (hR.dirichletPart_subset_region hx₀D)).symm.trans (hdir_grad x₀ hx₀D)
  have hconst_F₀ : ∀ x ∈ interior R.region, deformationGradOn R.region y x = F₀ :=
    fun x hx ↦ (hgrad_int x hx).trans hM₀_eq
  exact eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet hR hy1 hconst_F₀
    ⟨x₀, hx₀D, hbcD x₀ hx₀D⟩

end Papers.arxiv_2504_09600
