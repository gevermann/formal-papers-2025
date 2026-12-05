module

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

public import Papers.arxiv_2504_09600.GreenIdentity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.Conformal.Liouville

/-!
# Uniqueness for the Mixed Displacement/Dead-Load Problem

This module establishes global uniqueness theorems for classical elastostatic equilibria of the
homogeneous pure-displacement problem and the mixed displacement/dead-load traction problem on
admissible regions in $\mathbb{R}^N$.

## Main declarations

- `Papers.«arxiv-2504.09600».homogeneous_isClassicalEquilibrium`,
  `Papers.«arxiv-2504.09600».homogeneous_solvesProblemA`: every homogeneous linear deformation $x
  \mapsto F_0 x$
  with $F_0 \in \mathrm{Lin}_+$ is a classical equilibrium and solves the mixed
  displacement/dead-load problem.
- `Papers.«arxiv-2504.09600».knops_stuart_uniqueness`: Knops--Stuart global uniqueness for the
pure-displacement
  problem ($\mathcal{L} = \emptyset$) on star-shaped regions under rank-one convexity and strict
  quasiconvexity at $F_0$.
- `Papers.«arxiv-2504.09600».energy_eq_of_solvesProblemA`,
  `Papers.«arxiv-2504.09600».deformationGradOn_eq_on_dirichlet_of_solvesProblemA`: energy constancy
  $W(\nabla y) = W(F_0)$ on $\Omega$ and Dirichlet gradient agreement $\nabla y = F_0$ on
  $\mathcal{D}$ under the origin partition condition when $F_0$ globally minimizes $W$ on
  $\mathrm{Lin}_+$.
- `Papers.«arxiv-2504.09600».uniqueness_of_min_on_orthPos`: uniqueness $y(x) = x$ at the natural
state
  $F_0 = I$ under the origin partition condition, rank-one convexity, and strict energy
  minimization on $\mathrm{Orth}_+$.
- `Papers.«arxiv-2504.09600».uniqueness_of_isStrictConvexAt`: uniqueness $y(x) = F_0 x$ for the
mixed
  displacement/dead-load problem under the origin partition condition, rank-one convexity, and
  strict convexity of $W$ at $F_0$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 3 (`\label{s3}`):
  - Homogeneous solution: `Papers.«arxiv-2504.09600».homogeneous_isClassicalEquilibrium`,
    `Papers.«arxiv-2504.09600».homogeneous_solvesProblemA`.
  - `\label{t3}`: `Papers.«arxiv-2504.09600».knops_stuart_uniqueness`.
  - `\label{l3}`, `\label{e}`, `\label{ff0}`:
  `Papers.«arxiv-2504.09600».energy_eq_of_solvesProblemA`,
    `Papers.«arxiv-2504.09600».deformationGradOn_eq_on_dirichlet_of_solvesProblemA`.
  - `\label{l4}`, `\label{rmin}`: `Papers.«arxiv-2504.09600».uniqueness_of_min_on_orthPos`.
  - `\label{l5}`, `\label{hw}`: `Papers.«arxiv-2504.09600».uniqueness_of_isStrictConvexAt`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff ENNReal RealInnerProductSpace Topology

/-! ### Homogeneous Deformations Solve the Mixed Dead-Load Problem -/

/-- For any $F_0 \in \mathrm{Lin}_+$ on a set $\Omega \subseteq \mathbb{R}^N$ of unique
differentiability, the homogeneous linear deformation $x \mapsto F_0 x$ is a classical elastostatic
equilibrium of $W$. -/
theorem homogeneous_isClassicalEquilibrium {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hF₀ : F₀ ∈ linPos N) :
    IsClassicalEquilibrium W Ω (fun x ↦ F₀.toEuclideanLin x) := by
  let L := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀
  rw [isClassicalEquilibrium_iff]
  refine ⟨L.contDiff.contDiffOn, L.contDiff.contDiffOn, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [deformationGradOn_linear F₀ (hΩ x hx)]
    exact hF₀
  · ext i
    rw [matrixDiv_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev : (fun w ↦ piolaStress W (deformationGradOn Ω (fun z ↦ F₀.toEuclideanLin z) w) i j)
        =ᶠ[𝓝 x] fun _ ↦ piolaStress W F₀ i j := by
      filter_upwards [isOpen_interior.mem_nhds hx] with w hw
      rw [deformationGradOn_linear F₀ (hΩ w (interior_subset hw))]
    have hfd : HasFDerivAt
        (fun w ↦ piolaStress W (deformationGradOn Ω (fun z ↦ F₀.toEuclideanLin z) w) i j)
        (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (piolaStress W F₀ i j) x).congr_of_eventuallyEq hev
    rw [hfd.fderiv]
    simp

/-- For any $F_0 \in \mathrm{Lin}_+$ on an admissible mixed boundary region $R$, the homogeneous
linear deformation $x \mapsto F_0 x$ solves the mixed displacement/dead-load traction problem. -/
theorem homogeneous_solvesProblemA {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {R : MixedBoundaryRegion N} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsAdmissibleMixedRegion) (hF₀ : F₀ ∈ linPos N) :
    SolvesProblemA W R F₀ (fun x ↦ F₀.toEuclideanLin x) := by
  rw [solvesProblemA_iff]
  refine ⟨homogeneous_isClassicalEquilibrium hR.uniqueDiffOn_region hF₀,
    fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  rw [deformationGradOn_linear F₀ (hR.uniqueDiffOn_region x (hR.tractionPart_subset_region hx))]

/-! ### Private Constitutive Shift, Rank-One Boundary Pairing, and Null-Lagrangian Helpers -/

private noncomputable def frobInnerCLM {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.frobInner M₀
      map_add' := fun A B ↦ Matrix.frobInner_add_right M₀ A B
      map_smul' := fun c A ↦ Matrix.frobInner_smul_right c M₀ A }

private noncomputable def shiftedEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  W A - W F₀ - Matrix.frobInner (piolaStress W F₀) (A - F₀)

private lemma shiftedEnergy_self {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    shiftedEnergy W F₀ F₀ = 0 := by
  simp [shiftedEnergy]

private lemma isStoredEnergy_shiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsStoredEnergy (shiftedEnergy W F₀) := by
  rw [isStoredEnergy_iff]
  have hlin : ContDiffOn ℝ 2
      (fun A ↦ frobInnerCLM (piolaStress W F₀) (A - F₀)) (linPos N) :=
    (frobInnerCLM (piolaStress W F₀)).contDiff.comp_contDiffOn
      (contDiffOn_id.sub contDiffOn_const)
  exact ((isStoredEnergy_iff.mp hW).sub contDiffOn_const).sub hlin

private lemma piolaStress_shiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ)
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    piolaStress (shiftedEnergy W F₀) F = piolaStress W F - piolaStress W F₀ := by
  let L := frobInnerCLM (piolaStress W F₀)
  have hW_fd := hasFDerivAt_of_isStoredEnergy hW hF
  have hL_fd := (L.hasFDerivAt (x := F)).sub_const (L F₀)
  have hsh_eq : shiftedEnergy W F₀ = fun A ↦ (W A - W F₀) - (L A - L F₀) := by
    ext A; simp [shiftedEnergy, L, frobInnerCLM]
  have hsh_fd := hsh_eq ▸ (hW_fd.sub_const (W F₀)).fun_sub hL_fd
  have hfd : fderiv ℝ (shiftedEnergy W F₀) F = fderiv ℝ W F - L := hsh_fd.fderiv
  have hfrob_eq : ∀ H : Matrix (Fin N) (Fin N) ℝ,
      Matrix.frobInner (piolaStress (shiftedEnergy W F₀) F -
        (piolaStress W F - piolaStress W F₀)) H = 0 := fun H ↦ by
    rw [Matrix.frobInner_sub_left, Matrix.frobInner_sub_left,
      frobInner_piolaStress_eq_fderiv, frobInner_piolaStress_eq_fderiv,
      hfd, sub_apply]
    change (fderiv ℝ W F H - Matrix.frobInner (piolaStress W F₀) H) -
      (fderiv ℝ W F H - Matrix.frobInner (piolaStress W F₀) H) = 0
    ring
  exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp (hfrob_eq _))

private lemma isRankOneConvexEnergy_shiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hroc : IsRankOneConvexEnergy W) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsRankOneConvexEnergy (shiftedEnergy W F₀) := by
  rw [isRankOneConvexEnergy_iff]
  intro A hA F hF hr1
  have hps : piolaStress (shiftedEnergy W F₀) F = piolaStress W F - piolaStress W F₀ :=
    piolaStress_shiftedEnergy hW F₀ hF
  have hw_ineq := isRankOneConvexEnergy_iff.mp hroc A hA F hF hr1
  have hsub : (A - F₀) - (F - F₀) = A - F := by abel
  dsimp only [shiftedEnergy]
  rw [hps, Matrix.frobInner_sub_left]
  have hfrob : Matrix.frobInner (piolaStress W F₀) (A - F₀) -
      Matrix.frobInner (piolaStress W F₀) (F - F₀) =
        Matrix.frobInner (piolaStress W F₀) (A - F) := by
    rw [← Matrix.frobInner_sub_right, hsub]
  linarith

private lemma isClassicalEquilibrium_shiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hW : IsStoredEnergy W) (hy : IsClassicalEquilibrium W Ω y)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsClassicalEquilibrium (shiftedEnergy W F₀) Ω y := by
  obtain ⟨hy2, hy1, hlin, hdiv⟩ := isClassicalEquilibrium_iff.mp hy
  rw [isClassicalEquilibrium_iff]
  refine ⟨hy2, hy1, hlin, fun x hx ↦ ?_⟩
  ext i
  rw [matrixDiv_apply, PiLp.zero_apply]
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) (hdiv x hx)
  rw [matrixDiv_apply, PiLp.zero_apply] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun w ↦ piolaStress (shiftedEnergy W F₀) (deformationGradOn Ω y w) i j) =ᶠ[𝓝 x]
      fun w ↦ piolaStress W (deformationGradOn Ω y w) i j - piolaStress W F₀ i j := by
    filter_upwards [isOpen_interior.mem_nhds hx] with w hw
    rw [piolaStress_shiftedEnergy hW F₀ (hlin w (interior_subset hw)), Matrix.sub_apply]
  rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_sub_const]

private lemma solvesProblemA_shiftedEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {R : MixedBoundaryRegion N} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hy : SolvesProblemA W R F₀ y) :
    SolvesProblemA (shiftedEnergy W F₀) R F₀ y := by
  obtain ⟨heq, hbcD, hbcS⟩ := solvesProblemA_iff.mp hy
  have hlin := (isClassicalEquilibrium_iff.mp heq).2.2.1
  rw [solvesProblemA_iff]
  refine ⟨isClassicalEquilibrium_shiftedEnergy hW heq F₀, hbcD, fun x hx ↦ ?_⟩
  have hx_reg : x ∈ R.region := hR.tractionPart_subset_region hx
  rw [piolaStress_shiftedEnergy hW F₀ (hlin x hx_reg), piolaStress_shiftedEnergy hW F₀ hF₀,
    map_sub, LinearMap.sub_apply, hbcS x hx, sub_self, sub_self, map_zero, LinearMap.zero_apply]

private lemma inner_toEuclideanLin_vecMulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin N → ℝ) (n w : EuclideanSpace ℝ (Fin N)) :
    ⟪M.toEuclideanLin n, (Matrix.vecMulVec a n.ofLp).toEuclideanLin w⟫_ℝ =
      ⟪w, n⟫_ℝ * Matrix.frobInner M (Matrix.vecMulVec a n.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.frobInner_eq_sum]
  change (∑ i : Fin N, (Matrix.vecMulVec a n.ofLp *ᵥ w.ofLp) i * (M *ᵥ n.ofLp) i) =
    (∑ j : Fin N, n j * w j) * ∑ i : Fin N, ∑ k : Fin N, M i k * Matrix.vecMulVec a n.ofLp i k
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  calc (∑ i : Fin N, (∑ j : Fin N, a i * n j * w j) * ∑ k : Fin N, M i k * n k)
      = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (n j * w j) * (M i k * (a i * n k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ j : Fin N, ∑ i : Fin N, ∑ k : Fin N, (n j * w j) * (M i k * (a i * n k)) :=
          Finset.sum_comm
    _ = (∑ j : Fin N, n j * w j) * ∑ i : Fin N, ∑ k : Fin N, M i k * (a i * n k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

private lemma ae_mem_interior_region {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) :
    ∀ᵐ x ∂volume.restrict R.region, x ∈ interior R.region := by
  rw [ae_iff]
  change (volume.restrict R.region) (interior R.region)ᶜ = 0
  rw [Measure.restrict_apply isOpen_interior.isClosed_compl.measurableSet]
  have hsub : (interior R.region)ᶜ ∩ R.region ⊆ frontier R.region := fun x hx ↦
    ⟨subset_closure hx.2, hx.1⟩
  exact measure_mono_null hsub hR.volume_frontier_eq_zero

private lemma setIntegral_frobInner_deformationGradOn_eq_zero {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion)
    (M₀ : Matrix (Fin N) (Fin N) ℝ)
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : IsZeroBoundaryC1 R.region v) :
    ∫ x in R.region, Matrix.frobInner M₀ (deformationGradOn R.region v x) = 0 := by
  obtain ⟨hv_c1, hv_fr⟩ := isZeroBoundaryC1_iff.mp hv
  let L := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M₀ᵀ
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ L (v x)
  have hV_cont : ContinuousOn V R.region := L.continuous.comp_continuousOn hv_c1.continuousOn
  have hV_c1 : ContDiffOn ℝ 1 V (interior R.region) :=
    L.contDiff.comp_contDiffOn (hv_c1.mono interior_subset)
  have hdiv_int : ∀ x ∈ interior R.region,
      fderivDivergence V x = Matrix.frobInner M₀ (deformationGradOn R.region v x) := by
    intro x hx
    have hv_diff : DifferentiableAt ℝ v x :=
      ((hv_c1.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
    rw [fderivDivergence_apply, deformationGradOn_eq_deformationMatrix_of_mem_interior hx,
      Matrix.frobInner_eq_sum]
    have hterm : ∀ j : Fin N,
        fderiv ℝ (fun z ↦ V z j) x (EuclideanSpace.single j 1) =
          ∑ k : Fin N, M₀ k j * (Matrix.deformationMatrix v x) k j := by
      intro j
      have hfun : (fun z ↦ V z j) = fun z ↦ ∑ k : Fin N, M₀ k j * v z k := by
        ext z
        change (M₀ᵀ *ᵥ (v z).ofLp) j = ∑ k : Fin N, M₀ k j * v z k
        simp [Matrix.mulVec, dotProduct]
      rw [hfun]
      have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin N, M₀ k j * v z k)
          (∑ k : Fin N,
            M₀ k j • ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).comp
              (fderiv ℝ v x))) x := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
        exact (pk.hasFDerivAt.comp x hv_diff.hasFDerivAt).const_smul (M₀ k j)
      rw [hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv_kj := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u k)
        (Matrix.deformationMatrix_mulVec v x (EuclideanSpace.single j 1))
      have hlhs : ((Matrix.deformationMatrix v x).toEuclideanLin (EuclideanSpace.single j 1)) k =
          (Matrix.deformationMatrix v x) k j := by
        change (Matrix.deformationMatrix v x *ᵥ Pi.single j (1 : ℝ)) k =
          (Matrix.deformationMatrix v x) k j
        simp
      change M₀ k j * ((fderiv ℝ v x) (EuclideanSpace.single j 1)) k =
        M₀ k j * (Matrix.deformationMatrix v x) k j
      rw [← hlhs.symm.trans hv_kj]
    have hsum_eq : (∑ j : Fin N, fderiv ℝ (fun z ↦ V z j) x (EuclideanSpace.single j 1)) =
        ∑ j : Fin N, ∑ k : Fin N, M₀ k j * (Matrix.deformationMatrix v x) k j :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum_eq, Finset.sum_comm]
  have hf_cont : ContinuousOn
      (fun x ↦ Matrix.frobInner M₀ (deformationGradOn R.region v x)) R.region :=
    (frobInnerCLM M₀).continuous.comp_continuousOn
      (continuousOn_deformationGradOn hR.uniqueDiffOn_region hv_c1)
  obtain ⟨C, hC⟩ := hR.isCompact_region.exists_bound_of_continuousOn hf_cont
  have hV_bdd : ∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C :=
    ⟨C, fun x hx ↦ by rw [hdiv_int x hx]; exact hC x (interior_subset hx)⟩
  obtain ⟨_, _, hgg⟩ := hR.divergence_theorem hV_cont hV_c1 hV_bdd
  have hlhs : ∫ x in R.region, fderivDivergence V x =
      ∫ x in R.region, Matrix.frobInner M₀ (deformationGradOn R.region v x) :=
    integral_congr_ae ((ae_mem_interior_region hR).mono hdiv_int)
  have hrhs : ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    dsimp only [V]
    rw [hv_fr x hx, map_zero, inner_zero_left]
  exact hlhs.symm.trans (hgg.trans hrhs)

private lemma dirichlet_shifted_integrand_nonpos {N : ℕ}
    {R : MixedBoundaryRegion N} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x x₀ : EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hF₀ : F₀ ∈ linPos N) (hroc : IsRankOneConvexEnergy W)
    (hy1 : ContDiffOn ℝ 1 y R.region)
    (hlin : ∀ z ∈ R.region, deformationGradOn R.region y z ∈ linPos N)
    (hbcD : ∀ w ∈ R.dirichletPart, y w = F₀.toEuclideanLin w)
    (hxD : x ∈ R.dirichletPart \ closure R.tractionPart)
    (hreg : R.IsRegularBoundaryPt x)
    (hxn : 0 ≤ ⟪x - x₀, R.outwardNormal x⟫_ℝ) :
    ⟪x - x₀, R.outwardNormal x⟫_ℝ * shiftedEnergy W F₀ (deformationGradOn R.region y x) +
      ⟪(piolaStress (shiftedEnergy W F₀) (deformationGradOn R.region y x)).toEuclideanLin
          (R.outwardNormal x),
        (y x - F₀.toEuclideanLin x₀) -
          (deformationGradOn R.region y x).toEuclideanLin (x - x₀)⟫_ℝ ≤ 0 := by
  let Wh := shiftedEnergy W F₀
  have hWh_roc : IsRankOneConvexEnergy Wh := isRankOneConvexEnergy_shiftedEnergy hW hroc F₀
  have hx_reg : x ∈ R.region := hR.dirichletPart_subset_region hxD.1
  let Fx := deformationGradOn R.region y x
  let nx := R.outwardNormal x
  let a : Fin N → ℝ := (Fx - F₀) *ᵥ nx.ofLp
  have hr1 : Fx - F₀ = Matrix.vecMulVec a nx.ofLp :=
    exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet hR hy1 hbcD hxD hreg
  have hdiff_yt : (y x - F₀.toEuclideanLin x₀) - Fx.toEuclideanLin (x - x₀) =
      -(Matrix.vecMulVec a nx.ofLp).toEuclideanLin (x - x₀) := by
    have hsub_lin : F₀.toEuclideanLin (x - x₀) - Fx.toEuclideanLin (x - x₀) =
        -(Fx - F₀).toEuclideanLin (x - x₀) := by
      rw [map_sub Matrix.toEuclideanLin Fx F₀, LinearMap.sub_apply]
      abel
    rw [hbcD x hxD.1, ← map_sub, hsub_lin, hr1]
  rw [hdiff_yt, inner_neg_right, inner_toEuclideanLin_vecMulVec, ← hr1]
  have hfrob_neg : -Matrix.frobInner (piolaStress Wh Fx) (Fx - F₀) =
      Matrix.frobInner (piolaStress Wh Fx) (F₀ - Fx) := by
    rw [← Matrix.frobInner_neg_right, neg_sub]
  have hr1_rev : ∃ b c : Fin N → ℝ, F₀ - Fx = Matrix.vecMulVec b c :=
    ⟨-a, nx.ofLp, by rw [Matrix.neg_vecMulVec, ← hr1, neg_sub]⟩
  have hroc_pt : Wh F₀ - Wh Fx ≥ Matrix.frobInner (piolaStress Wh Fx) (F₀ - Fx) :=
    isRankOneConvexEnergy_iff.mp hWh_roc F₀ hF₀ Fx (hlin x hx_reg) hr1_rev
  have hWh0 : Wh F₀ = 0 := shiftedEnergy_self W F₀
  nlinarith

/-! ### Knops--Stuart Uniqueness for the Pure-Displacement Problem -/

/-- Knops--Stuart global uniqueness for the homogeneous pure-displacement problem: if the traction
boundary $\mathcal{L}$ is empty, $\Omega$ is star-shaped, and the $C^2$ stored-energy function $W$
is rank-one convex and strictly quasiconvex at $F_0$, then $x \mapsto F_0 x$ is the unique
solution on $\Omega$. -/
theorem knops_stuart_uniqueness {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hS : R.tractionPart = ∅) (hstar : ∃ x₀ ∈ R.region, StarConvex ℝ x₀ R.region)
    (hroc : IsRankOneConvexEnergy W) (hsqc : IsStrictQuasiconvexAt W R.region F₀)
    (hy : SolvesProblemA W R F₀ y) :
    ∀ x ∈ R.region, y x = F₀.toEuclideanLin x := by
  obtain ⟨hF₀, hsqc_ineq⟩ := isStrictQuasiconvexAt_iff.mp hsqc
  obtain ⟨heq, hbcD, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨hy2, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  obtain ⟨x₀, _, hstar₀⟩ := hstar
  have hD_eq : R.dirichletPart = frontier R.region := by
    have hunion := hR.dirichletPart_union_tractionPart
    rwa [hS, union_empty] at hunion
  let v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ y x - F₀.toEuclideanLin x
  have hv_c1 : ContDiffOn ℝ 1 v R.region :=
    hy1.sub (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).contDiff.contDiffOn
  have hv_zb : IsZeroBoundaryC1 R.region v := by
    rw [isZeroBoundaryC1_iff]
    refine ⟨hv_c1, fun x hx ↦ ?_⟩
    rw [← hD_eq] at hx
    exact sub_eq_zero.mpr (hbcD x hx)
  have hv_grad : ∀ x ∈ R.region,
      deformationGradOn R.region v x = deformationGradOn R.region y x - F₀ := by
    intro x hx
    have hdiff_y : DifferentiableWithinAt ℝ y R.region x :=
      (hy1.contDiffWithinAt hx).differentiableWithinAt one_ne_zero
    have hdiff_lin : DifferentiableWithinAt ℝ (fun w ↦ F₀.toEuclideanLin w) R.region x :=
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).differentiableWithinAt
    rw [deformationGradOn_sub (hR.uniqueDiffOn_region x hx) hdiff_y hdiff_lin,
      deformationGradOn_linear F₀ (hR.uniqueDiffOn_region x hx)]
  have hv_add : ∀ x ∈ R.region,
      F₀ + deformationGradOn R.region v x = deformationGradOn R.region y x := fun x hx ↦ by
    rw [hv_grad x hx, add_sub_cancel]
  let Wh := shiftedEnergy W F₀
  let yt : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ y x - F₀.toEuclideanLin x₀
  have hWh : IsStoredEnergy Wh := isStoredEnergy_shiftedEnergy hW F₀
  have hyt_grad : ∀ x ∈ R.region,
      deformationGradOn R.region yt x = deformationGradOn R.region y x := by
    intro x hx
    have hdiff_y : DifferentiableWithinAt ℝ y R.region x :=
      (hy1.contDiffWithinAt hx).differentiableWithinAt one_ne_zero
    have hconst_grad : deformationGradOn R.region (fun _ ↦ F₀.toEuclideanLin x₀) x = 0 := by
      rw [deformationGradOn_def, fderivWithin_const_apply]
      simp
    rw [deformationGradOn_sub (hR.uniqueDiffOn_region x hx) hdiff_y
      (differentiableWithinAt_const _), hconst_grad, sub_zero]
  have hyt_eq : IsClassicalEquilibrium Wh R.region yt := by
    have heq_Wh := isClassicalEquilibrium_shiftedEnergy hW heq F₀
    obtain ⟨_, _, _, hdiv_Wh⟩ := isClassicalEquilibrium_iff.mp heq_Wh
    rw [isClassicalEquilibrium_iff]
    refine ⟨hy2.sub contDiffOn_const, hy1.sub contDiffOn_const, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hyt_grad x hx]; exact hlin x hx
    · ext i
      rw [matrixDiv_apply, PiLp.zero_apply]
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) (hdiv_Wh x hx)
      rw [matrixDiv_apply, PiLp.zero_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (fun w ↦ piolaStress Wh (deformationGradOn R.region yt w) i j) =ᶠ[𝓝 x]
          fun w ↦ piolaStress Wh (deformationGradOn R.region y w) i j := by
        filter_upwards [isOpen_interior.mem_nhds hx] with w hw
        rw [hyt_grad w (interior_subset hw)]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
        (Filter.EventuallyEq.fderiv_eq hev)
  have hgi := greens_identity_sub_origin hR hWh hyt_eq x₀
  have hbdy_nonpos : (fun x ↦
      ⟪x - x₀, R.outwardNormal x⟫_ℝ * Wh (deformationGradOn R.region yt x) +
        ⟪(piolaStress Wh (deformationGradOn R.region yt x)).toEuclideanLin (R.outwardNormal x),
          yt x - (deformationGradOn R.region yt x).toEuclideanLin (x - x₀)⟫_ℝ)
      ≤ᵐ[R.surfaceMeasure.restrict (frontier R.region)] 0 := by
    refine (ae_restrict_of_ae hR.ae_regularBoundaryPt).mono fun x ⟨hcases, hreg⟩ ↦ ?_
    dsimp only [Pi.zero_apply]
    have hxD : x ∈ R.dirichletPart \ closure R.tractionPart :=
      hcases.resolve_right fun hL ↦ by rw [hS] at hL; exact notMem_empty x hL.1
    rw [hyt_grad x (hR.dirichletPart_subset_region hxD.1)]
    exact dirichlet_shifted_integrand_nonpos hR hW hF₀ hroc hy1 hlin hbcD hxD hreg
      (hreg.inner_sub_outwardNormal_nonneg_of_starConvex hstar₀)
  have hrhs_nonpos : ∫ x in frontier R.region,
      (⟪x - x₀, R.outwardNormal x⟫_ℝ * Wh (deformationGradOn R.region yt x) +
        ⟪(piolaStress Wh (deformationGradOn R.region yt x)).toEuclideanLin (R.outwardNormal x),
          yt x - (deformationGradOn R.region yt x).toEuclideanLin (x - x₀)⟫_ℝ)
      ∂R.surfaceMeasure ≤ 0 :=
    integral_nonpos_of_ae hbdy_nonpos
  have hlhs_eq : ∫ x in R.region, Wh (deformationGradOn R.region yt x) =
      ∫ x in R.region, Wh (deformationGradOn R.region y x) := by
    refine setIntegral_congr_fun hR.isClosed_region.measurableSet fun x hx ↦ ?_
    rw [hyt_grad x hx]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hR.one_le_dim
  have hint_Wh_nonpos : ∫ x in R.region, Wh (deformationGradOn R.region y x) ≤ 0 := by
    rw [hlhs_eq] at hgi
    nlinarith
  have hF_cont : ContinuousOn (deformationGradOn R.region y) R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  have hW_int : IntegrableOn (fun x ↦ W (deformationGradOn R.region y x)) R.region volume :=
    ((isStoredEnergy_iff.mp hW).continuousOn.comp hF_cont hlin).integrableOn_compact
      hR.isCompact_region
  have hconst_int : IntegrableOn (fun _ ↦ W F₀) R.region volume :=
    continuousOn_const.integrableOn_compact hR.isCompact_region
  have hfrob_cont : ContinuousOn
      (fun x ↦ Matrix.frobInner (piolaStress W F₀) (deformationGradOn R.region y x - F₀))
      R.region :=
    (frobInnerCLM (piolaStress W F₀)).continuous.comp_continuousOn
      (hF_cont.sub continuousOn_const)
  have hfrob_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (piolaStress W F₀) (deformationGradOn R.region y x - F₀))
      R.region volume :=
    hfrob_cont.integrableOn_compact hR.isCompact_region
  have hfrob_zero :
      ∫ x in R.region,
        Matrix.frobInner (piolaStress W F₀) (deformationGradOn R.region y x - F₀) = 0 := by
    have hcongr : ∫ x in R.region,
        Matrix.frobInner (piolaStress W F₀) (deformationGradOn R.region y x - F₀) =
      ∫ x in R.region, Matrix.frobInner (piolaStress W F₀) (deformationGradOn R.region v x) :=
      setIntegral_congr_fun hR.isClosed_region.measurableSet fun x hx ↦ by rw [hv_grad x hx]
    rw [hcongr, setIntegral_frobInner_deformationGradOn_eq_zero hR (piolaStress W F₀) hv_zb]
  have hexpand : ∫ x in R.region, Wh (deformationGradOn R.region y x) =
      (∫ x in R.region, W (deformationGradOn R.region y x)) - volume.real R.region * W F₀ := by
    have hW_sub_int : Integrable (fun x ↦ W (deformationGradOn R.region y x) - W F₀)
        (volume.restrict R.region) := hW_int.sub hconst_int
    dsimp only [Wh, shiftedEnergy]
    rw [integral_sub hW_sub_int hfrob_int, integral_sub hW_int hconst_int,
      setIntegral_const, smul_eq_mul, hfrob_zero, sub_zero]
  have henergy_le : ∫ x in R.region, W (F₀ + deformationGradOn R.region v x) ≤
      volume.real R.region * W F₀ := by
    have hcongr : ∫ x in R.region, W (F₀ + deformationGradOn R.region v x) =
        ∫ x in R.region, W (deformationGradOn R.region y x) :=
      setIntegral_congr_fun hR.isClosed_region.measurableSet fun x hx ↦ by rw [hv_add x hx]
    rw [hcongr]
    linarith
  by_contra! hne
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hne
  have hv_ne : ∃ x ∈ R.region, v x ≠ 0 := ⟨x₁, hx₁_mem, sub_ne_zero.mpr hx₁_ne⟩
  have hv_lin : ∀ x ∈ R.region, F₀ + deformationGradOn R.region v x ∈ linPos N := fun x hx ↦ by
    rw [hv_add x hx]; exact hlin x hx
  have hgt := hsqc_ineq v hv_zb hv_lin hv_ne
  linarith

/-! ### Energy Constancy and Dirichlet Gradient Agreement at Energy Minimizers -/

/-- Under the origin partition condition, rank-one convexity of a $C^2$ stored-energy function $W$,
and global minimization $W(F) \ge W(F_0)$ on $\mathrm{Lin}_+$, every solution $y$ of the mixed
displacement/dead-load problem satisfies $W(\nabla y(x)) = W(F_0)$ throughout $\Omega$. -/
theorem energy_eq_of_solvesProblemA {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hpart : R.IsOriginPartitioned) (hroc : IsRankOneConvexEnergy W)
    (hmin : ∀ F ∈ linPos N, W F ≥ W F₀) (hy : SolvesProblemA W R F₀ y) :
    ∀ x ∈ R.region, W (deformationGradOn R.region y x) = W F₀ := by
  have hS0 : piolaStress W F₀ = 0 := piolaStress_eq_zero_of_isMinOn_linPos hF₀ hmin
  obtain ⟨hpartD, hpartS⟩ := MixedBoundaryRegion.isOriginPartitioned_iff.mp hpart
  obtain ⟨heq, hbcD, hbcS⟩ := solvesProblemA_iff.mp hy
  obtain ⟨_, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  let Wh := shiftedEnergy W F₀
  have hWh_eq : ∀ A, Wh A = W A - W F₀ := fun A ↦ by
    dsimp only [Wh, shiftedEnergy]
    rw [hS0, Matrix.frobInner_zero_left, sub_zero]
  have hWh_stored : IsStoredEnergy Wh := isStoredEnergy_shiftedEnergy hW F₀
  have hy_Wh : IsClassicalEquilibrium Wh R.region y :=
    isClassicalEquilibrium_shiftedEnergy hW heq F₀
  have hgi := greens_identity hR hWh_stored hy_Wh
  have hbdy_nonpos : (fun x ↦
      ⟪x, R.outwardNormal x⟫_ℝ * Wh (deformationGradOn R.region y x) +
        ⟪(piolaStress Wh (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x),
          y x - (deformationGradOn R.region y x).toEuclideanLin x⟫_ℝ)
      ≤ᵐ[R.surfaceMeasure.restrict (frontier R.region)] 0 := by
    refine (ae_restrict_of_ae hR.ae_regularBoundaryPt).mono fun x ⟨hcases, hreg⟩ ↦ ?_
    dsimp only [Pi.zero_apply]
    rcases hcases with hxD | hxL
    · simpa using dirichlet_shifted_integrand_nonpos (x₀ := 0) hR hW hF₀ hroc hy1 hlin hbcD hxD
        hreg (by simpa using hpartD x hxD.1)
    · have hx_reg : x ∈ R.region := hR.tractionPart_subset_region hxL.1
      have hps : piolaStress Wh (deformationGradOn R.region y x) =
          piolaStress W (deformationGradOn R.region y x) := by
        rw [piolaStress_shiftedEnergy hW F₀ (hlin x hx_reg), hS0, sub_zero]
      have htrac0 : (piolaStress Wh (deformationGradOn R.region y x)).toEuclideanLin
          (R.outwardNormal x) = 0 := by
        rw [hps, hbcS x hxL.1, hS0, map_zero, LinearMap.zero_apply]
      rw [htrac0, inner_zero_left, add_zero, hWh_eq]
      have hxn_nonpos : ⟪x, R.outwardNormal x⟫_ℝ ≤ 0 := hpartS x hxL.1
      have hW_nonneg : 0 ≤ W (deformationGradOn R.region y x) - W F₀ :=
        sub_nonneg.mpr (hmin _ (hlin x hx_reg))
      exact mul_nonpos_of_nonpos_of_nonneg hxn_nonpos hW_nonneg
  have hrhs_nonpos := integral_nonpos_of_ae hbdy_nonpos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hR.one_le_dim
  have hint_le : ∫ x in R.region, Wh (deformationGradOn R.region y x) ≤ 0 := by nlinarith
  have hWh_nonneg : ∀ x ∈ R.region, 0 ≤ Wh (deformationGradOn R.region y x) := fun x hx ↦ by
    rw [hWh_eq]; exact sub_nonneg.mpr (hmin _ (hlin x hx))
  have hint_ge : 0 ≤ ∫ x in R.region, Wh (deformationGradOn R.region y x) :=
    setIntegral_nonneg hR.isClosed_region.measurableSet hWh_nonneg
  have hint_zero : ∫ x in R.region, Wh (deformationGradOn R.region y x) = 0 :=
    le_antisymm hint_le hint_ge
  have hF_cont : ContinuousOn (deformationGradOn R.region y) R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  have hWh_cont : ContinuousOn (fun x ↦ Wh (deformationGradOn R.region y x)) R.region :=
    ((isStoredEnergy_iff.mp hWh_stored).continuousOn.comp hF_cont hlin)
  have hWh_int : Integrable (fun x ↦ Wh (deformationGradOn R.region y x))
      (volume.restrict R.region) :=
    hWh_cont.integrableOn_compact hR.isCompact_region
  have hae_nonneg : 0 ≤ᵐ[volume.restrict R.region]
      fun x ↦ Wh (deformationGradOn R.region y x) :=
    (ae_restrict_mem hR.isClosed_region.measurableSet).mono hWh_nonneg
  have hae_zero : (fun x ↦ Wh (deformationGradOn R.region y x)) =ᵐ[volume.restrict R.region] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hWh_int).mp hint_zero
  have hint_eq_zero : ∀ x ∈ interior R.region, Wh (deformationGradOn R.region y x) = 0 := by
    intro x hx
    by_contra hne
    let U := {z ∈ interior R.region | Wh (deformationGradOn R.region y z) ≠ 0}
    have hU_open : IsOpen U :=
      (hWh_cont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_ne
    have hU_ne : U.Nonempty := ⟨x, hx, hne⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hae' : (volume.restrict R.region) {z | Wh (deformationGradOn R.region y z) ≠ 0} = 0 :=
      ae_iff.mp hae_zero
    have hU_res_zero : (volume.restrict R.region) U = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) hae'
    have hU_sub_reg : U ⊆ R.region := fun _ hz ↦ interior_subset hz.1
    rw [Measure.restrict_apply hU_open.measurableSet,
      inter_eq_self_of_subset_left hU_sub_reg] at hU_res_zero
    exact hU_res_zero.not_gt hU_pos
  have hreg_zero : EqOn (fun x ↦ Wh (deformationGradOn R.region y x)) (fun _ ↦ 0) R.region :=
    EqOn.of_subset_closure hint_eq_zero hWh_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  intro x hx
  have h0 : Wh (deformationGradOn R.region y x) = 0 := hreg_zero hx
  rw [hWh_eq] at h0
  exact sub_eq_zero.mp h0

/-- Under the origin partition condition, strict rank-one convexity of a $C^2$ stored-energy
function $W$, and global minimization $W(F) \ge W(F_0)$ on $\mathrm{Lin}_+$, every solution $y$ of
the mixed displacement/dead-load problem satisfies $\nabla y(x) = F_0$ at every point of the
Dirichlet boundary $\mathcal{D}$. -/
theorem deformationGradOn_eq_on_dirichlet_of_solvesProblemA {N : ℕ}
    {R : MixedBoundaryRegion N} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W) (hF₀ : F₀ ∈ linPos N)
    (hpart : R.IsOriginPartitioned) (hsroc : IsStrictRankOneConvexEnergy W)
    (hmin : ∀ F ∈ linPos N, W F ≥ W F₀) (hy : SolvesProblemA W R F₀ y) :
    ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = F₀ := by
  have henergy :=
    energy_eq_of_solvesProblemA hR hW hF₀ hpart hsroc.isRankOneConvexEnergy hmin hy
  obtain ⟨heq, hbcD, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨_, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  let Sreg := {w ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt w}
  have heq_reg : EqOn (deformationGradOn R.region y) (fun _ ↦ F₀) Sreg := by
    intro w ⟨hwD, hreg⟩
    have hw_mem : w ∈ R.region := hR.dirichletPart_subset_region hwD.1
    let Fw := deformationGradOn R.region y w
    have hFw_lin : Fw ∈ linPos N := hlin w hw_mem
    have hFw_min : ∀ A ∈ linPos N, W A ≥ W Fw := fun A hA ↦ by
      rw [henergy w hw_mem]; exact hmin A hA
    have hps0 : piolaStress W Fw = 0 := piolaStress_eq_zero_of_isMinOn_linPos hFw_lin hFw_min
    by_contra hne
    have hr1 : Fw - F₀ = Matrix.vecMulVec ((Fw - F₀) *ᵥ (R.outwardNormal w).ofLp)
        (R.outwardNormal w).ofLp :=
      exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet hR hy1 hbcD hwD hreg
    have hr1_rev : ∃ b c : Fin N → ℝ, F₀ - Fw = Matrix.vecMulVec b c :=
      ⟨-((Fw - F₀) *ᵥ (R.outwardNormal w).ofLp), (R.outwardNormal w).ofLp,
        by rw [Matrix.neg_vecMulVec, ← hr1, neg_sub]⟩
    have hstrict := isStrictRankOneConvexEnergy_iff.mp hsroc F₀ hF₀ Fw hFw_lin
      (Ne.symm hne) hr1_rev
    rw [henergy w hw_mem, sub_self, hps0, Matrix.frobInner_zero_left] at hstrict
    exact lt_irrefl 0 hstrict
  let T := closure Sreg ∩ R.region
  have hS_sub_T : Sreg ⊆ T := fun w hw ↦
    ⟨subset_closure hw, hR.dirichletPart_subset_region hw.1.1⟩
  have hF_cont : ContinuousOn (deformationGradOn R.region y) T :=
    (continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1).mono inter_subset_right
  have heq_T : EqOn (deformationGradOn R.region y) (fun _ ↦ F₀) T :=
    EqOn.of_subset_closure heq_reg hF_cont continuousOn_const hS_sub_T inter_subset_left
  intro x hx
  exact heq_T ⟨hR.dirichletPart_subset_closure_regular hx, hR.dirichletPart_subset_region hx⟩

/-! ### Uniqueness at the Natural State ($\mathrm{Orth}_+$ Energy Well) -/

private lemma eq_one_of_mem_orthPos_of_sub_eq_vecMulVec {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ orthPos N)
    {b c : Fin N → ℝ} (hsub : Q - 1 = Matrix.vecMulVec b c) :
    Q = 1 := by
  let B := Matrix.vecMulVec b c
  have hQB : Q = 1 + B := eq_add_of_sub_eq' hsub
  have hdetQ : Q.det = 1 := (mem_orthPos_iff.mp hQ).2
  have hdet_exp : (1 + B).det = 1 + ∑ i : Fin N, b i * c i := by
    rw [Matrix.det_add_vecMulVec, Matrix.det_one, Matrix.adjugate_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have htrace0 : (∑ i : Fin N, b i * c i) = 0 := by
    rw [← hQB, hdetQ] at hdet_exp
    linarith
  have hfrob_one_B : Matrix.frobInner 1 B = 0 := by
    rw [Matrix.frobInner_eq_sum]
    have hdiag : (∑ i : Fin N, ∑ j : Fin N,
        (1 : Matrix (Fin N) (Fin N) ℝ) i j * B i j) = ∑ i : Fin N, b i * c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [B, Matrix.vecMulVec_apply]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag, htrace0]
  have hfrob_Q : Matrix.frobInner Q Q = Matrix.frobInner (1 : Matrix (Fin N) (Fin N) ℝ) 1 := by
    rw [Matrix.frobInner_def, Matrix.frobInner_def, mul_transpose_of_mem_orthPos hQ,
      Matrix.transpose_one, Matrix.mul_one]
  have hfrob_expand := Matrix.frobInner_add_self (1 : Matrix (Fin N) (Fin N) ℝ) B
  rw [← hQB, hfrob_Q, hfrob_one_B, mul_zero, add_zero] at hfrob_expand
  have hB0 : B = 0 := Matrix.frobInner_self_eq_zero_iff.mp (by linarith)
  rw [hQB, hB0, add_zero]

/-- Uniqueness at the natural state $F_0 = I$ for the mixed displacement/dead-load problem: under
the origin partition condition, rank-one convexity of a $C^2$ stored-energy function $W$,
rotational constancy $W(Q) = W(I)$ on $\mathrm{Orth}_+$, and strict minimization
$W(F) > W(I)$ on $\mathrm{Lin}_+ \setminus \mathrm{Orth}_+$, the identity map $y(x) = x$ is the
unique solution on $\Omega$. -/
theorem uniqueness_of_min_on_orthPos {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hpart : R.IsOriginPartitioned) (hroc : IsRankOneConvexEnergy W)
    (hrot : ∀ Q ∈ orthPos N, W Q = W 1)
    (hmin : ∀ F ∈ linPos N \ orthPos N, W F > W 1)
    (hy : SolvesProblemA W R 1 y) :
    ∀ x ∈ R.region, y x = x := by
  have hmin_all : ∀ F ∈ linPos N, W F ≥ W 1 := fun F hF ↦ by
    by_cases hFo : F ∈ orthPos N
    · exact (hrot F hFo).ge
    · exact (hmin F ⟨hF, hFo⟩).le
  have henergy :=
    energy_eq_of_solvesProblemA hR hW (one_mem_linPos N) hpart hroc hmin_all hy
  obtain ⟨heq, hbcD, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨hy2, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  have horth : ∀ x ∈ R.region, deformationGradOn R.region y x ∈ orthPos N := by
    intro x hx
    by_contra hnot
    have hgt := hmin _ ⟨hlin x hx, hnot⟩
    rw [henergy x hx] at hgt
    exact lt_irrefl _ hgt
  have hiso : ∀ x ∈ interior R.region, ∀ u v : EuclideanSpace ℝ (Fin N),
      (1 : ℝ) ^ 2 * ⟪fderiv ℝ y x u, fderiv ℝ y x v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro x hx u v
    let Q := deformationGradOn R.region y x
    have hQ : Q ∈ orthPos N := horth x (interior_subset hx)
    have hfu : fderiv ℝ y x u = Q.toEuclideanLin u := by
      rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
        deformationGradOn_toEuclideanLin_apply]
    have hfv : fderiv ℝ y x v = Q.toEuclideanLin v := by
      rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
        deformationGradOn_toEuclideanLin_apply]
    rw [one_pow, one_mul, hfu, hfv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ i : Fin N, (Q *ᵥ v.ofLp) i * (Q *ᵥ u.ofLp) i) = ∑ k : Fin N, v k * u k
    have hQtQ : Qᵀ * Q = 1 := (mem_orthPos_iff.mp hQ).1
    have hmul_eq : Qᵀ *ᵥ (Q *ᵥ u.ofLp) = u.ofLp := by
      rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
    calc (∑ i : Fin N, (Q *ᵥ v.ofLp) i * (Q *ᵥ u.ofLp) i)
        = ∑ i : Fin N, (∑ k : Fin N, Q i k * v k) * (Q *ᵥ u.ofLp) i := by
            simp only [Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin N, v k * ∑ i : Fin N, Qᵀ k i * (Q *ᵥ u.ofLp) i := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.transpose_apply]
            ring
      _ = ∑ k : Fin N, v k * (Qᵀ *ᵥ (Q *ᵥ u.ofLp)) k := rfl
      _ = ∑ k : Fin N, v k * u k := by rw [hmul_eq]
  obtain ⟨A, a, hAa⟩ := TauCeti.exists_eq_smul_linearIsometry_add_of_inner_fderiv rfl
    hy2 isOpen_interior hR.isConnected_interior zero_lt_one hiso
  let Q₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  have hgrad_int : ∀ x ∈ interior R.region, deformationGradOn R.region y x = Q₀ := by
    intro x hx
    rw [deformationGradOn_eq_deformationMatrix_of_mem_interior hx]
    have hev : y =ᶠ[𝓝 x] fun z ↦ Q₀.toEuclideanLin z + a := by
      filter_upwards [isOpen_interior.mem_nhds hx] with z hz
      rw [hAa z hz, inv_one, one_smul]
      simp [Q₀]
    have hfd : HasFDerivAt y (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) Q₀) x :=
      (((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) Q₀).hasFDerivAt).add_const
        a).congr_of_eventuallyEq hev
    exact Matrix.deformationMatrix_eq_of_hasFDerivAt hfd
  have hF_cont : ContinuousOn (deformationGradOn R.region y) R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  have hgrad_reg : EqOn (deformationGradOn R.region y) (fun _ ↦ Q₀) R.region :=
    EqOn.of_subset_closure hgrad_int hF_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  obtain ⟨x_int, hx_int⟩ := hR.interior_nonempty
  have hQ₀_orth : Q₀ ∈ orthPos N := hgrad_int x_int hx_int ▸ horth x_int (interior_subset hx_int)
  obtain ⟨x₀, hx₀D, hreg₀⟩ := hR.exists_regular_dirichletPt
  have hr1 : deformationGradOn R.region y x₀ - 1 =
      Matrix.vecMulVec
        ((deformationGradOn R.region y x₀ - 1) *ᵥ (R.outwardNormal x₀).ofLp)
        (R.outwardNormal x₀).ofLp :=
    exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet hR hy1 hbcD hx₀D hreg₀
  rw [hgrad_reg (hR.dirichletPart_subset_region hx₀D.1)] at hr1
  have hQ₀_one : Q₀ = 1 := eq_one_of_mem_orthPos_of_sub_eq_vecMulVec hQ₀_orth hr1
  have hconst_one : ∀ x ∈ interior R.region, deformationGradOn R.region y x = 1 := fun x hx ↦ by
    rw [hgrad_int x hx, hQ₀_one]
  have hlin_sol := eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet hR hy1 hconst_one
    ⟨x₀, hx₀D.1, hbcD x₀ hx₀D.1⟩
  intro x hx
  rw [hlin_sol x hx]
  ext i; simp

/-! ### Uniqueness at Points of Strict Convexity -/

/-- Global uniqueness for the mixed displacement/dead-load problem at a point of strict convexity:
under the origin partition condition, rank-one convexity of a $C^2$ stored-energy function $W$,
and strict convexity of $W$ at $F_0$, the homogeneous deformation $x \mapsto F_0 x$ is the unique
solution on $\Omega$. -/
theorem uniqueness_of_isStrictConvexAt {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hpart : R.IsOriginPartitioned) (hroc : IsRankOneConvexEnergy W)
    (hsc : IsStrictConvexAt W F₀) (hy : SolvesProblemA W R F₀ y) :
    ∀ x ∈ R.region, y x = F₀.toEuclideanLin x := by
  obtain ⟨hF₀, hsc_ineq⟩ := isStrictConvexAt_iff.mp hsc
  let Wh := shiftedEnergy W F₀
  have hWh_stored : IsStoredEnergy Wh := isStoredEnergy_shiftedEnergy hW F₀
  have hWh_roc : IsRankOneConvexEnergy Wh := isRankOneConvexEnergy_shiftedEnergy hW hroc F₀
  have hWh_sol : SolvesProblemA Wh R F₀ y := solvesProblemA_shiftedEnergy hR hW hF₀ hy
  have hWh0 : Wh F₀ = 0 := shiftedEnergy_self W F₀
  have hWh_min : ∀ F ∈ linPos N, Wh F ≥ Wh F₀ := by
    intro F hF
    rw [hWh0]
    rcases eq_or_ne F F₀ with rfl | hne
    · rw [hWh0]
    · have hgt := hsc_ineq F hF hne
      dsimp only [Wh, shiftedEnergy]
      linarith
  have henergy :=
    energy_eq_of_solvesProblemA hR hWh_stored hF₀ hpart hWh_roc hWh_min hWh_sol
  obtain ⟨heq, hbcD, _⟩ := solvesProblemA_iff.mp hy
  obtain ⟨_, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  have hconst : ∀ x ∈ interior R.region, deformationGradOn R.region y x = F₀ := by
    intro x hx
    have hx_reg : x ∈ R.region := interior_subset hx
    by_contra hne
    have hgt := hsc_ineq _ (hlin x hx_reg) hne
    have heq0 : Wh (deformationGradOn R.region y x) = 0 := by
      rw [henergy x hx_reg, hWh0]
    dsimp only [Wh, shiftedEnergy] at heq0
    linarith
  obtain ⟨x₀, hx₀D⟩ := hR.dirichletPart_nonempty
  exact eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet hR hy1 hconst
    ⟨x₀, hx₀D, hbcD x₀ hx₀D⟩

end Papers.arxiv_2504_09600
