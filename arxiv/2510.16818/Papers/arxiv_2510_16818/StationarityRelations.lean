module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16818.Optimality
public import Papers.arxiv_2510_16818.SmoothingStationarity
public import Papers.arxiv_2510_16818.ValueSubdiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Stationarity Relationships, Algorithm 5.1 Convergence, and Joint Non-Vacuity

Section 3.2 (`\label{optmp}`, Figure 2), Algorithm 5.1
convergence, and joint intended-domain non-vacuity for "A Surrogate Value
Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and Ma, `arXiv:2510.16818v1`),
formalized under standard Lean axioms.

## Main declarations

- Section 3.2 stationarity relationships:
  - `BilevelProgram.IsSStationarySVF.isSStationaryKP` (Theorem 3.5)
  - `BilevelProgram.IsMStationarySVF.isVPStationary` (Theorem 3.6(i))
  - `BilevelProgram.IsVPStationary.isSStationarySVF` (Theorem 3.6(ii), repaired with
    `P.IsLowerFeasible xBar uBar`)
  - `BilevelProgram.IsVPStationary.isSStationarySVF_of_hasLowerLICQ` (Figure 2 arrow under
    lower-level LICQ)
  - `thm3_6_ii_infeasible_uBar_counterexample` (smooth convex counterexample when
    `uBar ∉ Y(xBar)`)
  - `BilevelProgram.IsSStationarySVF.isSStationaryCP` (Theorem 3.7)
  - `BilevelProgram.IsMStationarySVF.isVPStationary_of_jointQuasiconvex_abadie`
  - `BilevelProgram.IsSStationarySVF.isSStationaryCP_of_jointQuasiconvex_abadie`
- Algorithm 5.1 convergence:
  - `BilevelProgram.isCStationarySVF_of_sbalAlgorithmSeq`
- Joint intended-domain non-vacuity:
  - `exists_bilevelProgram_joint_nonvacuity`

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 3.2 (`\label{optmp}`, Figure 2,
  L1328–1566).
- Section 5.1 (`\label{algo3-1}`, L2119–2148).

## Formalization Notes

In `arXiv:2510.16818v1`, Theorem 3.6(ii) (`\label{optvp}`, L1405–1413) omits the lower-level
feasibility requirement `\bar u \in Y(\bar x)` (`g(\bar x, \bar u) \le 0`). Because
`M(\bar x, \bar u)` in Proposition 2.1(i) (L716–721) imposes only `0 = \nabla_2 f + s \nabla_2 g`,
`s \ge 0`, and `\langle g(\bar x, \bar u), s \rangle = 0`, an infeasible unconstrained critical
point `\bar u \notin Y(\bar x)` with `s = 0` can satisfy `M(\bar x, \bar u) = \{0\}` while
`(\bar x, \bar y, \bar u, \bar s) \notin \mathcal{F}_S`. This is witnessed on a smooth strictly
convex bilevel program in `thm3_6_ii_infeasible_uBar_counterexample`, and repaired in
`BilevelProgram.IsVPStationary.isSStationarySVF` by adding `P.IsLowerFeasible xBar uBar`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

private lemma convexOn_snd_slice {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {φ : E × F → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x : E) :
    ConvexOn ℝ Set.univ (fun u ↦ φ (x, u)) :=
  ⟨convex_univ, fun u1 _ u2 _ a b ha hb hab ↦ by
    have hc : a • (x, u1) + b • (x, u2) = (x, a • u1 + b • u2) := by
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul]
    simpa only [hc] using hφ.2 (mem_univ (x, u1)) (mem_univ (x, u2)) ha hb hab⟩

namespace BilevelProgram
variable {d l m : ℕ}

/-! ### `toLowerKKTMPEC` Projections and Index Bridges -/

private lemma toLowerKKTMPEC_eqCon (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    (P.toLowerKKTMPEC xBar).eqCon = fun j q ↦ P.kktMapY xBar q.1 q.2 j := rfl
private lemma toLowerKKTMPEC_compG (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    (P.toLowerKKTMPEC xBar).compG = fun k q ↦ -P.lowerCon k (xBar, q.1) := rfl
private lemma toLowerKKTMPEC_compH (P : BilevelProgram d l m) (xBar : EuclideanSpace ℝ (Fin d)) :
    (P.toLowerKKTMPEC xBar).compH = fun k q ↦ q.2 k := rfl

/-- Complementarity index set `α` of `toLowerKKTMPEC xBar` equals `indexIg P xBar u s`. -/
@[simp, grind =] theorem toLowerKKTMPEC_indexAlpha (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toLowerKKTMPEC xBar).indexAlpha (u, s) = P.indexIg xBar u s := by
  ext k; rw [MPECProgram.mem_indexAlpha_iff, P.mem_indexIg_iff, P.toLowerKKTMPEC_compG,
    P.toLowerKKTMPEC_compH]; simp

/-- Biactive complementarity index set `β` of `toLowerKKTMPEC xBar` equals `indexI0 P xBar u s`. -/
@[simp, grind =] theorem toLowerKKTMPEC_indexBeta (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toLowerKKTMPEC xBar).indexBeta (u, s) = P.indexI0 xBar u s := by
  ext k; rw [MPECProgram.mem_indexBeta_iff, P.mem_indexI0_iff, P.toLowerKKTMPEC_compG,
    P.toLowerKKTMPEC_compH]; simp

/-- Inactive complementarity index set `γ` of `toLowerKKTMPEC xBar` equals `indexIs P xBar u s`. -/
@[simp, grind =] theorem toLowerKKTMPEC_indexGamma (P : BilevelProgram d l m)
    (xBar : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toLowerKKTMPEC xBar).indexGamma (u, s) = P.indexIs xBar u s := by
  ext k; rw [MPECProgram.mem_indexGamma_iff, P.mem_indexIs_iff, P.toLowerKKTMPEC_compG,
    P.toLowerKKTMPEC_compH]; simp

/-! ### Theorem 3.5: `(SVF)` S-Stationarity Implies `(KP)` S-Stationarity at `ȳ = ū` -/

/-- **Theorem 3.5**: If `(x̄, ȳ, ȳ, s̄)` is an S-stationary point of `(SVF)`,
then `(x̄, ȳ, s̄)` is an S-stationary point of `(KP)`. -/
theorem IsSStationarySVF.isSStationaryKP {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)}
    (h : P.IsSStationarySVF xBar yBar yBar sBar) :
    P.IsSStationaryKP xBar yBar sBar := by
  obtain ⟨lam0, lam, μPhi, μg, hw, hs⟩ := (P.isSStationarySVF_def xBar yBar yBar sBar).1 h
  obtain ⟨hfeas, _, hlam_nn, _, hx_eq, hy_eq, hu_eq, hIs, hIg⟩ :=
    (P.isWStationarySVFWith_def xBar yBar yBar sBar lam0 lam μPhi μg).1 hw
  obtain ⟨_, hkkt, hcomp, _⟩ := (P.isSVFFeasible_def xBar yBar yBar sBar).1 hfeas
  have hkp : P.IsKPFeasible xBar yBar sBar :=
    (P.isKPFeasible_def xBar yBar sBar).2 ⟨hkkt, hcomp⟩
  let μ : Fin m → ℝ := fun i ↦ if i ∈ P.activeSet xBar yBar then μg i + lam i else 0
  have hsum_x : ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradX i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradX i xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp [μ]; split_ifs; exact add_smul ..
  have hsum_y : ∑ i ∈ P.activeSet xBar yBar, μ i • P.lowerConGradY i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradY i xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp [μ]; split_ifs; exact add_smul ..
  rw [P.isSStationaryKP_def]
  refine ⟨hkp, μPhi, μ, ?_, ?_, fun i hi ↦ ?_, hIg, fun i hi ↦ ?_⟩
  · rw [hsum_x]
    rw [sub_self, smul_zero, add_zero] at hx_eq
    rw [← hx_eq]; abel
  · rw [hsum_y]
    have hsum := congrArg₂ (· + ·) hy_eq hu_eq
    rw [add_zero] at hsum
    rw [← hsum]; abel
  · have hlt := ((P.mem_indexIs_iff xBar yBar sBar i).1 hi).1
    have hnot : i ∉ P.activeSet xBar yBar := by
      rw [P.mem_activeSet_iff]; exact hlt.ne
    dsimp [μ]; split_ifs; rfl
  · have hact : i ∈ P.activeSet xBar yBar :=
      (P.mem_activeSet_iff xBar yBar i).2 ((P.mem_indexI0_iff xBar yBar sBar i).1 hi).1
    refine ⟨?_, (hs i hi).2⟩
    dsimp [μ]; split_ifs
    exact add_nonneg (hs i hi).1 (hlam_nn i)

/-! ### Theorem 3.6(i): `(SVF)` M-Stationarity Implies `(VP)` Stationarity -/

private lemma fderiv_lowerKKT_slices
    {φ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → ℝ}
    {uBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ (uBar, sBar)) :
    (∀ du, fderiv ℝ φ (uBar, sBar) (du, 0) = fderiv ℝ (fun u ↦ φ (u, sBar)) uBar du) ∧
      (∀ ds, fderiv ℝ φ (uBar, sBar) (0, ds) = fderiv ℝ (fun s ↦ φ (uBar, s)) sBar ds) := by
  refine ⟨fun du ↦ ?_, fun ds ↦ ?_⟩
  · have hcomp : HasFDerivAt (fun u ↦ φ (u, sBar))
        ((fderiv ℝ φ (uBar, sBar)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) uBar :=
      (hφ.hasFDerivAt.comp uBar ((hasFDerivAt_id uBar).prodMk
        (hasFDerivAt_const sBar uBar))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl
  · have hcomp : HasFDerivAt (fun s ↦ φ (uBar, s))
        ((fderiv ℝ φ (uBar, sBar)).comp (ContinuousLinearMap.prod 0
          (ContinuousLinearMap.id ℝ _))) sBar :=
      (hφ.hasFDerivAt.comp sBar ((hasFDerivAt_const uBar sBar).prodMk
        (hasFDerivAt_id sBar))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl

private lemma isAbnormalMMultiplier_toLowerKKTMPEC {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {xBar : EuclideanSpace ℝ (Fin d)}
    {uBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}
    (hcomp : ∀ i, 0 ≤ sBar i ∧ P.lowerCon i (xBar, uBar) ≤ 0 ∧
      sBar i * P.lowerCon i (xBar, uBar) = 0)
    {μPhi : EuclideanSpace ℝ (Fin l)} {μgTilde : Fin m → ℝ}
    (hIs : ∀ k ∈ P.indexIs xBar uBar sBar, μgTilde k = 0)
    (hIg : ∀ k ∈ P.indexIg xBar uBar sBar, ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ = 0)
    (hI0 : ∀ k ∈ P.indexI0 xBar uBar sBar,
      IsMMultiplierPair (μgTilde k) ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ)
    (hu_eq : ∑ i ∈ P.activeSet xBar uBar, μgTilde i • P.lowerConGradY i xBar uBar +
      P.kktJacUAdjoint xBar uBar sBar μPhi = 0) :
    (P.toLowerKKTMPEC xBar).IsAbnormalMMultiplier (uBar, sBar) Fin.elim0
      (fun j ↦ μPhi j) μgTilde (fun k ↦ ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ) := by
  obtain ⟨_, hg_sm, _, _⟩ := (P.isLowerSmooth_def).1 hsm
  have hkkt_us : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) ↦
      P.kktMapY xBar q.1 q.2) :=
    hsm.contDiff_kktMapY.comp (contDiff_const.prodMk contDiff_id)
  have heq_diff : ∀ j, DifferentiableAt ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) :=
    fun j ↦ by
      rw [P.toLowerKKTMPEC_eqCon]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).contDiff.comp hkkt_us).differentiable
        one_ne_zero (uBar, sBar)
  have hG_diff : ∀ k, DifferentiableAt ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) :=
    fun k ↦ by
      rw [P.toLowerKKTMPEC_compG]
      exact (((hg_sm k).comp (contDiff_const.prodMk contDiff_fst)).neg).differentiable
        one_ne_zero (uBar, sBar)
  have hH_diff : ∀ k, DifferentiableAt ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar) :=
    fun k ↦ by
      rw [P.toLowerKKTMPEC_compH]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).contDiff.comp
        contDiff_snd).differentiable one_ne_zero (uBar, sBar)
  have hμ_off : ∀ k, k ∉ P.activeSet xBar uBar → μgTilde k = 0 := fun k hk ↦ by
    have huniv := P.indexIg_union_indexI0_union_indexIs hcomp
    rw [P.indexIg_union_indexI0 fun i ↦ (hcomp i).1] at huniv
    exact hIs k ((Finset.mem_union.1 (huniv.symm ▸ Finset.mem_univ k)).resolve_left hk)
  rw [MPECProgram.isAbnormalMMultiplier_def, P.toLowerKKTMPEC_indexGamma,
    P.toLowerKKTMPEC_indexAlpha, P.toLowerKKTMPEC_indexBeta]
  refine ⟨fun i _ ↦ i.elim0, fun i _ ↦ i.elim0, hIs, hIg, hI0, ContinuousLinearMap.ext fun q ↦ ?_⟩
  rcases q with ⟨du, ds⟩
  have hsplit : ((du, ds) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) =
      (du, 0) + (0, ds) := by ext <;> simp
  rw [Finset.eq_empty_of_isEmpty ((P.toLowerKKTMPEC xBar).indexIg (uBar, sBar)),
    Finset.sum_empty, zero_add, hsplit, map_add, zero_apply]
  have hdu : (∑ j, μPhi j • fderiv ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) -
      ∑ k, (μgTilde k • fderiv ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) +
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ •
          fderiv ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar))) (du, 0) = 0 := by
    simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul]
    have heq_u : ∑ j, μPhi j * fderiv ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) (du, 0) =
        ⟪P.kktJacUAdjoint xBar uBar sBar μPhi, du⟫_ℝ := by
      have hkkt_u : DifferentiableAt ℝ (fun u ↦ P.kktMapY xBar u sBar) uBar :=
        (hkkt_us.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero uBar
      have hj : ∀ j, fderiv ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) (du, 0) =
          (fderiv ℝ (fun u ↦ P.kktMapY xBar u sBar) uBar du) j := fun j ↦ by
        rw [(fderiv_lowerKKT_slices (heq_diff j)).1 du, P.toLowerKKTMPEC_eqCon]
        have hc : HasFDerivAt (fun u ↦ P.kktMapY xBar u sBar j)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).comp
              (fderiv ℝ (fun u ↦ P.kktMapY xBar u sBar) uBar)) uBar :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp uBar
            hkkt_u.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        change fderiv ℝ (fun u ↦ P.kktMapY xBar u sBar j) uBar du = _
        rw [hc.fderiv]; rfl
      simp_rw [hj, P.inner_kktJacUAdjoint_left]
      simp [PiLp.inner_apply, mul_comm]
    have hGH_u : ∑ k, (μgTilde k * fderiv ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) (du, 0) +
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ *
          fderiv ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar) (du, 0)) =
        -⟪∑ k ∈ P.activeSet xBar uBar, μgTilde k • P.lowerConGradY k xBar uBar, du⟫_ℝ := by
      have hterm : ∀ k,
          μgTilde k * fderiv ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) (du, 0) +
            ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ *
              fderiv ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar) (du, 0) =
            -(μgTilde k * ⟪P.lowerConGradY k xBar uBar, du⟫_ℝ) := fun k ↦ by
        rw [(fderiv_lowerKKT_slices (hG_diff k)).1 du, (fderiv_lowerKKT_slices (hH_diff k)).1 du,
          P.toLowerKKTMPEC_compG, P.toLowerKKTMPEC_compH]
        dsimp only; rw [fderiv_fun_neg]; simp [P.lowerConGradY_def]
      simp_rw [hterm, Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (P.activeSet xBar uBar))
        fun k _ hk ↦ by rw [hμ_off k hk, zero_mul]]
      simp [sum_inner, real_inner_smul_left]
    rw [heq_u, hGH_u, sub_neg_eq_add, ← inner_add_left, add_comm, hu_eq, inner_zero_left]
  have hds : (∑ j, μPhi j • fderiv ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) -
      ∑ k, (μgTilde k • fderiv ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) +
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ •
          fderiv ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar))) (0, ds) = 0 := by
    simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul]
    have heq_s : ∀ j, fderiv ℝ ((P.toLowerKKTMPEC xBar).eqCon j) (uBar, sBar) (0, ds) =
        ∑ k, ds k * P.lowerConGradY k xBar uBar j := fun j ↦ by
      rw [(fderiv_lowerKKT_slices (heq_diff j)).2 ds, P.toLowerKKTMPEC_eqCon]
      have hsum_fd : HasFDerivAt
          (fun s : EuclideanSpace ℝ (Fin m) ↦
            ∑ k, (P.lowerConGradY k xBar uBar j •
              EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k) s)
          (∑ k, P.lowerConGradY k xBar uBar j •
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k) sBar :=
        HasFDerivAt.fun_sum fun k _ ↦
          (P.lowerConGradY k xBar uBar j •
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).hasFDerivAt
      have hfd : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin m) ↦ P.kktMapY xBar uBar s j)
          (∑ k, P.lowerConGradY k xBar uBar j •
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k) sBar :=
        (((hasFDerivAt_const (P.lowerGradY xBar uBar j) sBar).add hsum_fd).congr_fderiv
          (zero_add _)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp; simp [P.kktMapY_def, mul_comm])
      change fderiv ℝ (fun s : EuclideanSpace ℝ (Fin m) ↦ P.kktMapY xBar uBar s j) sBar ds = _
      rw [hfd.fderiv]; simp [mul_comm]
    have hGH_s : ∀ k, μgTilde k * fderiv ℝ ((P.toLowerKKTMPEC xBar).compG k) (uBar, sBar) (0, ds) +
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ *
          fderiv ℝ ((P.toLowerKKTMPEC xBar).compH k) (uBar, sBar) (0, ds) =
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ * ds k := fun k ↦ by
      rw [(fderiv_lowerKKT_slices (hG_diff k)).2 ds, (fderiv_lowerKKT_slices (hH_diff k)).2 ds,
        P.toLowerKKTMPEC_compG, P.toLowerKKTMPEC_compH]
      change μgTilde k *
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin m) ↦ -P.lowerCon k (xBar, uBar)) sBar ds +
        ⟪P.lowerConGradY k xBar uBar, μPhi⟫_ℝ *
          fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k) sBar ds = _
      rw [fderiv_const_apply, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).hasFDerivAt.fderiv]
      simp
    simp_rw [heq_s, hGH_s, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [PiLp.inner_apply, mul_comm _ (ds k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hdu, hds, add_zero]

/-- **Theorem 3.6(i)**: Under `IsLowerSmooth`, `HasPseudoconvexLagrangian`, the
subgradient inclusion `(3.7)` (`MemValueClarkeSubdiff`), and `MPEC-NNAMCQ` for `\mathcal{F}(x̄)` at
`(ū, s̄)`, every M-stationary point `(x̄, ȳ, ū, s̄)` of `(SVF)` yields a stationary point `(x̄, ȳ)`
of `(VP)`. -/
theorem IsMStationarySVF.isVPStationary {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian)
    (hm : P.IsMStationarySVF xBar yBar uBar sBar)
    (hsubv : P.MemValueClarkeSubdiff xBar uBar sBar)
    (hcq : (P.toLowerKKTMPEC xBar).HasMPECNNAMCQ (uBar, sBar)) :
    P.IsVPStationary xBar yBar := by
  obtain ⟨lam0, lam, μPhi, μg, hw, hm_i0⟩ := (P.isMStationarySVF_def xBar yBar uBar sBar).1 hm
  obtain ⟨hfeas, hlam0_nn, hlam_nn, _, hx_eq, hy_eq, hu_eq, hIs, hIg⟩ :=
    (P.isWStationarySVFWith_def xBar yBar uBar sBar lam0 lam μPhi μg).1 hw
  obtain ⟨_, hy_sol, _⟩ := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas
  have hvp_feas : P.IsVPFeasible xBar yBar :=
    (P.isVPFeasible_iff_mem_lowerSolSet xBar yBar).2 hy_sol
  obtain ⟨_, hkkt_u, hcomp_u, _⟩ := (P.isSVFFeasible_def xBar yBar uBar sBar).1 hfeas
  have hkkt_act : P.lowerGradY xBar uBar +
      ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradY i xBar uBar = 0 := by
    rwa [← P.kktMapY_eq_sum_activeSet fun i ↦ (hcomp_u i).2.2]
  have hneg_fy : -(lam0 • P.lowerGradY xBar uBar) =
      ∑ i ∈ P.activeSet xBar uBar, (lam0 * sBar i) • P.lowerConGradY i xBar uBar := by
    have hsc := congrArg (lam0 • ·) hkkt_act
    rw [smul_add, Finset.smul_sum, smul_zero] at hsc
    simp_rw [smul_smul] at hsc
    exact neg_eq_of_add_eq_zero_right hsc
  let μgTilde : Fin m → ℝ := fun i ↦ μg i + lam0 * sBar i
  have hu_tilde : ∑ i ∈ P.activeSet xBar uBar, μgTilde i • P.lowerConGradY i xBar uBar +
      P.kktJacUAdjoint xBar uBar sBar μPhi = 0 := by
    have hsum : ∑ i ∈ P.activeSet xBar uBar, μgTilde i • P.lowerConGradY i xBar uBar =
        -(lam0 • P.lowerGradY xBar uBar) +
          ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradY i xBar uBar := by
      rw [hneg_fy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μgTilde]; rw [add_smul, add_comm]
    rw [hsum, ← hu_eq]
  have habn := isAbnormalMMultiplier_toLowerKKTMPEC hsm hcomp_u
    (fun k hk ↦ by
      dsimp [μgTilde]
      rw [hIs k hk, ((P.mem_indexIs_iff xBar uBar sBar k).1 hk).2, mul_zero, add_zero])
    hIg
    (fun k hk ↦ by
      rw [isMMultiplierPair_def]; dsimp [μgTilde]
      rw [((P.mem_indexI0_iff xBar uBar sBar k).1 hk).2, mul_zero, add_zero]
      exact hm_i0 k hk)
    hu_tilde
  have hzero := ((P.toLowerKKTMPEC xBar).hasMPECNNAMCQ_def (uBar, sBar)).1 hcq |>.2 _ _ _ _ habn
  have hμPhi0 : μPhi = 0 := by ext j; exact congr_fun hzero.2.1 j
  have hμg_eq : ∀ i, μg i = -(lam0 * sBar i) := fun i ↦ by
    have hi := congr_fun hzero.2.2.1 i; dsimp [μgTilde] at hi; linarith
  let lamVP : Fin m → ℝ := fun i ↦ if i ∈ P.activeSet xBar yBar then lam i else 0
  have hsum_lamX : ∑ i ∈ P.activeSet xBar yBar, lamVP i • P.lowerConGradX i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar :=
    Finset.sum_congr rfl fun i hi ↦ by dsimp [lamVP]; split_ifs; rfl
  have hsum_lamY : ∑ i ∈ P.activeSet xBar yBar, lamVP i • P.lowerConGradY i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar :=
    Finset.sum_congr rfl fun i hi ↦ by dsimp [lamVP]; split_ifs; rfl
  rw [P.isVPStationary_def]
  refine ⟨hvp_feas, lam0, lamVP, hlam0_nn,
    fun i ↦ by dsimp [lamVP]; split_ifs; exacts [hlam_nn i, le_rfl],
    fun i ↦ by
      dsimp [lamVP]; split_ifs with hi
      · rw [(P.mem_activeSet_iff xBar yBar i).1 hi, mul_zero]
      · exact zero_mul _,
    ⟨P.lowerGradX xBar uBar + ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar,
      (P.memValueClarkeSubdiff_def xBar uBar sBar).1 hsubv, ?_⟩,
    by rw [hsum_lamY]; exact hy_eq⟩
  have hkktX0 : P.kktJacXAdjoint xBar uBar sBar μPhi = 0 := by
    rw [hμPhi0, P.kktJacXAdjoint_def, map_zero]
  have hμg_sum : ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradX i xBar uBar =
      -(lam0 • ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hμg_eq i, neg_smul, smul_smul]
  rw [hkktX0, add_zero, hμg_sum] at hx_eq
  rw [hsum_lamX, ← hx_eq, smul_sub, smul_sub, smul_add]; abel

/-! ### Theorem 3.6(ii), Figure 2 LICQ Variant, and Infeasible-`ū` Counterexample -/

private lemma mem_lowerSolSet_of_kkt_quasiconvex {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hu_feas : P.IsLowerFeasible xBar uBar)
    (hsBar : sBar ∈ P.lowerMultiplierSet xBar uBar) :
    uBar ∈ P.lowerSolSet xBar := by
  have hkkt := (P.isLowerKKTPair_iff xBar uBar sBar).1
    ((P.isLowerKKTPair_def xBar uBar sBar).2 ⟨hu_feas, hsBar⟩)
  rw [P.mem_lowerSolSet_iff]
  refine ⟨hu_feas, fun y hy ↦ ?_⟩
  have hf_y_cvx : ConvexOn ℝ Set.univ (fun u ↦ P.lowerObj (xBar, u)) :=
    convexOn_snd_slice hf_cvx xBar
  have hf_u_diff : DifferentiableAt ℝ (fun u ↦ P.lowerObj (xBar, u)) uBar :=
    DifferentiableAt.snd_slice ((hf_sm.differentiable one_ne_zero) (xBar, uBar))
  have hg_mem : P.lowerGradY xBar uBar ∈
      VariationalAnalysis.clarkeGradSubdiff (fun u ↦ P.lowerObj (xBar, u)) uBar := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, P.lowerGradY_def]
    have heq : innerSL ℝ (grad₂ P.lowerObj xBar uBar) =
        fderiv ℝ (fun u ↦ P.lowerObj (xBar, u)) uBar := by
      ext du; exact inner_grad₂_eq_fderiv P.lowerObj xBar uBar du
    rw [heq]
    exact VariationalAnalysis.clarkeJacobian_subset_clarkeSubdiff _ uBar
      (VariationalAnalysis.fderiv_mem_clarkeJacobian hf_u_diff)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf_y_cvx
    hf_u_diff.continuousAt] at hg_mem
  have hf_sub : P.lowerObj (xBar, uBar) + ⟪P.lowerGradY xBar uBar, y - uBar⟫_ℝ ≤
      P.lowerObj (xBar, y) := hg_mem y
  have hcon_nonpos : ∀ i, sBar i * ⟪P.lowerConGradY i xBar uBar, y - uBar⟫_ℝ ≤ 0 := fun i ↦ by
    by_cases hi : P.lowerCon i (xBar, uBar) = 0
    · refine mul_nonpos_of_nonneg_of_nonpos (hkkt.2.2.1 i) ?_
      by_contra hpos; push Not at hpos
      have hg_u_diff : DifferentiableAt ℝ (fun u ↦ P.lowerCon i (xBar, u)) uBar :=
        DifferentiableAt.snd_slice (((hg_sm i).differentiable one_ne_zero) (xBar, uBar))
      have hcurve : HasDerivAt (fun t : ℝ ↦ uBar + t • (y - uBar)) (y - uBar) 0 :=
        (((hasDerivAt_const (0 : ℝ) uBar).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (y - uBar))).congr_deriv
          (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hpt : uBar + (0 : ℝ) • (y - uBar) = uBar := by simp
      have hdir : HasDerivAt (fun t : ℝ ↦ P.lowerCon i (xBar, uBar + t • (y - uBar)))
          ⟪P.lowerConGradY i xBar uBar, y - uBar⟫_ℝ 0 := by
        have hc := (hpt.symm ▸ hg_u_diff.hasFDerivAt).comp_hasDerivAt 0 hcurve
        exact (hc.congr_deriv (by
          rw [← inner_grad₂_eq_fderiv, ← P.lowerConGradY_def, hpt])).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hlim : Tendsto (fun t : ℝ ↦ (P.lowerCon i (xBar, uBar + t • (y - uBar)) -
          P.lowerCon i (xBar, uBar)) / t) (𝓝[>] 0)
          (𝓝 ⟪P.lowerConGradY i xBar uBar, y - uBar⟫_ℝ) :=
        ((hasDerivAt_iff_tendsto_slope.1 hdir).mono_left
          (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ by
            rw [slope_def_field, zero_smul, add_zero, sub_zero]
      obtain ⟨t, ht_gt, ht_ivl⟩ := (((hlim.eventually (Ioi_mem_nhds hpos)).and
        (Ioo_mem_nhdsGT zero_lt_one))).exists
      have hgt0 : 0 < P.lowerCon i (xBar, uBar + t • (y - uBar)) := by
        change 0 < (P.lowerCon i (xBar, uBar + t • (y - uBar)) - P.lowerCon i (xBar, uBar)) / t
          at ht_gt
        rw [hi, sub_zero, lt_div_iff₀ ht_ivl.1, zero_mul] at ht_gt; exact ht_gt
      have hcomb : (xBar, uBar + t • (y - uBar)) =
          (1 - t) • (xBar, uBar) + t • (xBar, y) := by
        ext <;> simp [sub_smul, smul_sub]; abel
      have hqc := (hg_qcvx i 0) ⟨trivial, by rw [hi]⟩ ⟨trivial, hy i⟩
        (sub_nonneg.2 ht_ivl.2.le) ht_ivl.1.le (sub_add_cancel 1 t)
      have hqc' : P.lowerCon i (xBar, uBar + t • (y - uBar)) ≤ 0 := by
        simpa only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, ← hcomb] using hqc
      linarith
    · have hs0 : sBar i = 0 := (mul_eq_zero.1 (hkkt.2.2.2 i)).resolve_right hi
      rw [hs0, zero_mul]
  have hsum_le : ⟪∑ i, sBar i • P.lowerConGradY i xBar uBar, y - uBar⟫_ℝ ≤ 0 := by
    rw [sum_inner]; simp_rw [real_inner_smul_left]
    exact Finset.sum_nonpos fun i _ ↦ hcon_nonpos i
  have hkkt_inner : ⟪P.lowerGradY xBar uBar, y - uBar⟫_ℝ +
      ⟪∑ i, sBar i • P.lowerConGradY i xBar uBar, y - uBar⟫_ℝ = 0 := by
    rw [← inner_add_left, ← P.kktMapY_def, hkkt.2.1, inner_zero_left]
  linarith

/-- **Theorem 3.6(ii) (`\label{optvp}`, repaired with `P.IsLowerFeasible xBar uBar`)**: Suppose
`(x̄, ȳ)` is a stationary point of `(VP)`, `f` and `g_i` are `C^1`, `f` is jointly convex, each
`g_i` is jointly quasiconvex, `ū ∈ Y(x̄)`, and `M(x̄, ū) = {s̄}`. Then `(x̄, ȳ, ū, s̄)` is an
S-stationary point of `(SVF)`. -/
theorem IsVPStationary.isSStationarySVF {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hvp : P.IsVPStationary xBar yBar)
    (hu_feas : P.IsLowerFeasible xBar uBar)
    (huniq : P.lowerMultiplierSet xBar uBar = {sBar}) :
    P.IsSStationarySVF xBar yBar uBar sBar := by
  have hs_mem : sBar ∈ P.lowerMultiplierSet xBar uBar := by
    rw [huniq]; exact mem_singleton sBar
  have hu_sol : uBar ∈ P.lowerSolSet xBar :=
    mem_lowerSolSet_of_kkt_quasiconvex hf_sm hg_sm hf_cvx hg_qcvx hu_feas hs_mem
  obtain ⟨_, _, _, hclarke_sing, _⟩ :=
    P.clarkeSubdiffVec_lowerValue_eq_singleton_of_unique_multiplier
      hf_sm hg_sm hf_cvx hg_qcvx hu_sol huniq
  obtain ⟨hvp_feas, lam0, lam, hlam0_nn, hlam_nn, _, ⟨v, hv_mem, hv_x⟩, hy_eq⟩ :=
    (P.isVPStationary_def xBar yBar).1 hvp
  have hv_eq : v = P.lowerGradX xBar uBar +
      ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar := by
    rwa [hclarke_sing, mem_singleton_iff] at hv_mem
  have hy_sol : yBar ∈ P.lowerSolSet xBar :=
    (P.isVPFeasible_iff_mem_lowerSolSet xBar yBar).1 hvp_feas
  have hval_eq : P.lowerObj (xBar, yBar) = P.lowerObj (xBar, uBar) := by
    rw [← (P.lowerValue_eq_of_mem_lowerSolSet hy_sol).2.1,
      ← (P.lowerValue_eq_of_mem_lowerSolSet hu_sol).2.1]
  obtain ⟨_, hkkt_u, hs_nn, hs_comp⟩ :=
    (P.isLowerKKTPair_iff xBar uBar sBar).1 ⟨hu_feas, hs_mem⟩
  have hsvf_feas : P.IsSVFFeasible xBar yBar uBar sBar :=
    (P.isSVFFeasible_def xBar yBar uBar sBar).2
      ⟨by linarith, hkkt_u, fun i ↦ ⟨hs_nn i, hu_feas i, hs_comp i⟩, hy_sol.1⟩
  let μg : Fin m → ℝ := fun i ↦ -(lam0 * sBar i)
  rw [P.isSStationarySVF_def]
  refine ⟨lam0, lam, 0, μg, ?_, fun i hi ↦ ?_⟩
  · rw [P.isWStationarySVFWith_def]
    refine ⟨hsvf_feas, hlam0_nn, hlam_nn, by rw [hval_eq, sub_self, mul_zero], ?_, hy_eq, ?_,
      fun i hi ↦ ?_, fun _ _ ↦ inner_zero_right _⟩
    · rw [P.kktJacXAdjoint_def, map_zero, add_zero]
      have hμ_sum : ∑ i ∈ P.activeSet xBar uBar, μg i • P.lowerConGradX i xBar uBar =
          -(lam0 • ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradX i xBar uBar) := by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μg]; rw [neg_smul, smul_smul]
      rw [hμ_sum, smul_sub]; rw [hv_eq, smul_sub, smul_add] at hv_x; rw [← hv_x]; abel
    · rw [P.kktJacUAdjoint_def, map_zero, add_zero]
      have hkkt_act : P.lowerGradY xBar uBar +
          ∑ i ∈ P.activeSet xBar uBar, sBar i • P.lowerConGradY i xBar uBar = 0 := by
        rwa [← P.kktMapY_eq_sum_activeSet hs_comp]
      have hsc := congrArg (fun v ↦ -(lam0 • v)) hkkt_act
      dsimp only at hsc
      rw [smul_zero, neg_zero, smul_add, neg_add, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at hsc
      rw [← hsc]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μg]; rw [neg_smul, smul_smul]
    · dsimp [μg]; rw [((P.mem_indexIs_iff xBar uBar sBar i).1 hi).2, mul_zero, neg_zero]
  · dsimp [μg]
    rw [((P.mem_indexI0_iff xBar uBar sBar i).1 hi).2, mul_zero, neg_zero, inner_zero_right]
    exact ⟨le_rfl, le_rfl⟩

/-- **Figure 2 stationarity arrow (`VP stationary --[jointly convex + LICQ]--> SVF S-stationary`,
L1556)**: Under `C^1` smoothness, joint convexity of `f`, joint quasiconvexity of `g_i`, and
`P.HasLowerLICQ xBar uBar` at `uBar ∈ S(xBar)`, there exists a unique multiplier `sBar` with
`M(xBar, uBar) = {sBar}` and `(xBar, yBar, uBar, sBar)` is an S-stationary point of `(SVF)`. -/
theorem IsVPStationary.isSStationarySVF_of_hasLowerLICQ {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar uBar : EuclideanSpace ℝ (Fin l)}
    (hvp : P.IsVPStationary xBar yBar) (hu_sol : uBar ∈ P.lowerSolSet xBar)
    (hlicq : P.HasLowerLICQ xBar uBar) :
    ∃! sBar : EuclideanSpace ℝ (Fin m),
      P.lowerMultiplierSet xBar uBar = {sBar} ∧ P.IsSStationarySVF xBar yBar uBar sBar := by
  have hfeas_nlp : (P.toLowerNLP xBar).IsFeasible uBar :=
    (P.toLowerNLP_isFeasible_iff xBar uBar).2 hu_sol.1
  have hmin_nlp : IsLocalMinOn (P.toLowerNLP xBar).obj (P.toLowerNLP xBar).feasibleSet uBar := by
    rw [P.toLowerNLP_feasibleSet]
    exact (IsMinOn.isLocalMinOn fun y hy ↦ by
      change (P.toLowerNLP xBar).obj uBar ≤ (P.toLowerNLP xBar).obj y
      rw [P.toLowerNLP_obj, P.toLowerNLP_obj]
      exact ((P.mem_lowerSolSet_iff xBar uBar).1 hu_sol).2 y
        ((P.mem_lowerFeasibleSet_iff xBar y).1 hy))
  have hf_diff : DifferentiableAt ℝ (P.toLowerNLP xBar).obj uBar := by
    have h1 : DifferentiableAt ℝ (fun u ↦ P.lowerObj (xBar, u)) uBar :=
      DifferentiableAt.snd_slice ((hf_sm.differentiable one_ne_zero) (xBar, uBar))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (P.toLowerNLP_obj xBar y).symm)
  have hIneq_cd : ∀ i, ContDiffAt ℝ 1 ((P.toLowerNLP xBar).ineqCon i) uBar := fun i ↦ by
    have h1 : ContDiff ℝ 1 (fun u ↦ -P.lowerCon i (xBar, u)) :=
      ((hg_sm i).comp (contDiff_const.prodMk contDiff_id)).neg
    exact h1.contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (P.toLowerNLP_ineqCon xBar i y).symm)
  obtain ⟨⟨μ0, lam0⟩, hkkt0, huniq0⟩ :=
    (P.toLowerNLP xBar).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hfeas_nlp hmin_nlp hf_diff (fun i ↦ i.elim0) hIneq_cd
      ((P.hasLowerLICQ_def xBar uBar).1 hlicq)
  let sBar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 lam0
  have hmul_eq : P.lowerMultiplierSet xBar uBar = {sBar} := by
    ext s; rw [mem_singleton_iff]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hk_s : (P.toLowerNLP xBar).IsKKTPoint uBar μ0 (fun i ↦ s i) :=
        (P.toLowerNLP_isKKTPoint_iff xBar uBar μ0 s).2
          ((P.isLowerKKTPair_def xBar uBar s).2 ⟨hu_sol.1, hs⟩)
      have heq_p := huniq0 (μ0, fun i ↦ s i) hk_s
      ext i; exact congr_fun (Prod.mk.inj heq_p).2 i
    · rw [hs]
      have hk_sBar : (P.toLowerNLP xBar).IsKKTPoint uBar μ0 (fun i ↦ sBar i) := hkkt0
      exact ((P.isLowerKKTPair_def xBar uBar sBar).1
        ((P.toLowerNLP_isKKTPoint_iff xBar uBar μ0 sBar).1 hk_sBar)).2
  refine ⟨sBar, ⟨hmul_eq, hvp.isSStationarySVF hf_sm hg_sm hf_cvx hg_qcvx hu_sol.1 hmul_eq⟩,
    fun s' ⟨hmul', _⟩ ↦ ?_⟩
  have hmem : s' ∈ ({sBar} : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [← hmul_eq, hmul']; exact mem_singleton s'
  exact mem_singleton_iff.1 hmem

/-- **Counterexample to unguarded Theorem 3.6(ii) (`\label{optvp}`, L1405–1413)**:
There exists a smooth strictly convex bilevel program `P : BilevelProgram 1 1 1` with jointly
convex `f(x, y) = (y - 1)^2` and linear (hence quasiconvex) `g(x, y) = y ≤ 0` such that
`(x̄, ȳ) = (0, 0)` is both the unique global optimal solution and a stationary point of `(VP)`,
and `ū = 1` satisfies `M(x̄, ū) = {0}`, yet `ū ∉ Y(x̄)` so `(x̄, ȳ, ū, 0)` is neither
`(SVF)`-feasible nor S-stationary for `(SVF)`. -/
theorem thm3_6_ii_infeasible_uBar_counterexample :
    ∃ (P : BilevelProgram 1 1 1) (xBar : EuclideanSpace ℝ (Fin 1))
      (yBar uBar : EuclideanSpace ℝ (Fin 1)) (sBar : EuclideanSpace ℝ (Fin 1)),
      P.IsSmooth ∧ ConvexOn ℝ Set.univ P.lowerObj ∧
        (∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i)) ∧
        P.IsVPGlobalSol xBar yBar ∧ P.IsVPStationary xBar yBar ∧
        P.lowerMultiplierSet xBar uBar = {sBar} ∧
        ¬ P.IsLowerFeasible xBar uBar ∧ ¬ P.IsSVFFeasible xBar yBar uBar sBar ∧
        ¬ P.IsSStationarySVF xBar yBar uBar sBar := by
  let P : BilevelProgram 1 1 1 :=
    { upperObj := fun p ↦ (p.1 0) ^ 2 + (p.2 0) ^ 2
      lowerObj := fun p ↦ (p.2 0 - 1) ^ 2
      lowerCon := fun _ p ↦ p.2 0 }
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  let yBar : EuclideanSpace ℝ (Fin 1) := 0
  let uBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let sBar : EuclideanSpace ℝ (Fin 1) := 0
  have hproj1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.1 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst
  have hproj2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd
  have hgrad_f : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      grad₂ P.lowerObj p.1 p.2 = (2 * (p.2 0 - 1)) • EuclideanSpace.single 0 (1 : ℝ) := fun p ↦ by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [inner_grad₂_eq_fderiv]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 1) ^ 2)
        ((2 * (p.2 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) p.2 := by
      have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := p.2)).sub_const
        (1 : ℝ)
      simpa [pow_one, smul_smul, mul_comm] using hp0.pow 2
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 1) ^ 2) p.2 dy = _
    rw [hd.fderiv]; simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hgrad_g : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      grad₂ (P.lowerCon 0) p.1 p.2 = EuclideanSpace.single 0 (1 : ℝ) := fun p ↦ by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [inner_grad₂_eq_fderiv]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) p.2 dy = _
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.fderiv]
    simp [EuclideanSpace.inner_single_left]
  have hsm : P.IsSmooth := by
    rw [P.isSmooth_def, P.isLowerSmooth_def]
    refine ⟨(hproj1.pow 2).add (hproj2.pow 2), (hproj2.sub contDiff_const).pow 2,
      fun _ ↦ hproj2, ?_, fun i ↦ ?_⟩
    · simp_rw [hgrad_f]
      exact (contDiff_const.mul (hproj2.sub contDiff_const)).smul contDiff_const
    · rw [Fin.eq_zero i]; simp_rw [hgrad_g]; exact contDiff_const
  have hf_cvx : ConvexOn ℝ Set.univ P.lowerObj := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    change (a * p.2 0 + b * q.2 0 - 1) ^ 2 ≤ a * (p.2 0 - 1) ^ 2 + b * (q.2 0 - 1) ^ 2
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hdiff : a * (p.2 0 - 1) ^ 2 + (1 - a) * (q.2 0 - 1) ^ 2 -
        (a * p.2 0 + (1 - a) * q.2 0 - 1) ^ 2 = a * (1 - a) * (p.2 0 - q.2 0) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (p.2 0 - q.2 0)]
  have hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i) := fun _ ↦
    (LinearMap.convexOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).toLinearMap.comp
        (LinearMap.snd ℝ _ _)) convex_univ).quasiconvexOn
  have hy_sol : ∀ x : EuclideanSpace ℝ (Fin 1), yBar ∈ P.lowerSolSet x := fun x ↦ by
    rw [P.mem_lowerSolSet_iff, P.isLowerFeasible_def]
    refine ⟨fun _ ↦ by simp [P, yBar], fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := hy 0
    change (0 - 1 : ℝ) ^ 2 ≤ (y 0 - 1) ^ 2; nlinarith
  have hV_const : P.lowerValue = fun _ ↦ 1 := by
    ext x; rw [(P.lowerValue_eq_of_mem_lowerSolSet (hy_sol x)).2.1]; dsimp [P, yBar]; norm_num
  have hvp_glob : P.IsVPGlobalSol xBar yBar := by
    rw [P.isVPGlobalSol_def, P.mem_vpFeasibleSet_iff, P.isVPFeasible_iff_mem_lowerSolSet]
    refine ⟨hy_sol xBar, fun p _ ↦ ?_⟩
    dsimp [P, xBar, yBar]; nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.2 0)]
  have hvp_stat : P.IsVPStationary xBar yBar := by
    rw [P.isVPStationary_def]
    refine ⟨(P.isVPFeasible_iff_mem_lowerSolSet xBar yBar).2 (hy_sol xBar), 0, 0, le_rfl,
      fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ⟨0, ?_, ?_⟩, ?_⟩
    · rw [hV_const, clarkeSubdiffVec_eq_singleton_of_contDiffAt contDiffAt_const,
        show gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) xBar = 0 by
          rw [gradient, fderiv_const_apply, map_zero]]
      exact mem_singleton 0
    · refine ext_inner_right ℝ fun dx ↦ ?_
      simp only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, add_zero, P.upperGradX_def,
        inner_grad₁_eq_fderiv, inner_zero_left]
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 + (yBar 0) ^ 2)
          ((2 * xBar 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) xBar := by
        simpa [pow_one, smul_smul, mul_comm] using
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := xBar)).pow 2).add_const
            ((yBar 0) ^ 2)
      change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 + (yBar 0) ^ 2) xBar dx = 0
      rw [hd.fderiv]; simp [xBar]
    · refine ext_inner_right ℝ fun dy ↦ ?_
      simp only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, add_zero, P.upperGradY_def,
        inner_grad₂_eq_fderiv, inner_zero_left]
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (xBar 0) ^ 2 + (y 0) ^ 2)
          ((2 * yBar 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) yBar := by
        simpa [pow_one, smul_smul, mul_comm] using
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := yBar)).pow 2).const_add
            ((xBar 0) ^ 2)
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (xBar 0) ^ 2 + (y 0) ^ 2) yBar dy = 0
      rw [hd.fderiv]; simp [yBar]
  have hsingle0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  have hmul : P.lowerMultiplierSet xBar uBar = {sBar} := by
    ext s; rw [P.mem_lowerMultiplierSet_iff, mem_singleton_iff, P.kktMapY_def, P.lowerGradY_def,
      hgrad_f (xBar, uBar), Fin.sum_univ_one, P.lowerConGradY_def, hgrad_g (xBar, uBar)]
    have hu0 : uBar 0 = 1 := rfl
    rw [hu0, sub_self, mul_zero, zero_smul, zero_add]
    refine ⟨fun ⟨hs0, _, _⟩ ↦ ?_, fun hs ↦ ?_⟩
    · ext i; rw [Fin.eq_zero i]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hs0
      simpa only [PiLp.smul_apply, smul_eq_mul, hsingle0, mul_one, sBar] using h0
    · rw [hs]; simp [sBar]
  have hnot_feas : ¬ P.IsLowerFeasible xBar uBar := by
    rw [P.isLowerFeasible_def]; intro h
    have h0 := h 0; dsimp [P, uBar] at h0; norm_num at h0
  have hnot_svf : ¬ P.IsSVFFeasible xBar yBar uBar sBar := fun h ↦
    hnot_feas ((P.isLowerFeasible_def xBar uBar).2 fun i ↦
      (((P.isSVFFeasible_def xBar yBar uBar sBar).1 h).2.2.1 i).2.1)
  have hnot_sstat : ¬ P.IsSStationarySVF xBar yBar uBar sBar := fun h ↦ by
    obtain ⟨_, _, _, _, hw, _⟩ := (P.isSStationarySVF_def xBar yBar uBar sBar).1 h
    exact hnot_svf ((P.isWStationarySVFWith_def ..).1 hw).1
  exact ⟨P, xBar, yBar, uBar, sBar, hsm, hf_cvx, hg_qcvx, hvp_glob, hvp_stat, hmul,
    hnot_feas, hnot_svf, hnot_sstat⟩

/-! ### Theorem 3.7 and Convex Subdifferential Corollaries -/

/-- **Theorem 3.7**: Under `IsLowerSmooth`, `HasPseudoconvexLagrangian`, and the
subgradient inclusion `(3.7)` at `ū = ȳ`, every S-stationary point `(x̄, ȳ, ȳ, s̄)` of `(SVF)`
yields an S-stationary point `(x̄, ȳ, s̄)` of `(CP)`. -/
theorem IsSStationarySVF.isSStationaryCP {P : BilevelProgram d l m}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian)
    (hs : P.IsSStationarySVF xBar yBar yBar sBar)
    (hsubv : P.MemValueClarkeSubdiff xBar yBar sBar) :
    P.IsSStationaryCP xBar yBar sBar := by
  obtain ⟨lam0, lam, μPhi, μg, hw, hI0⟩ := (P.isSStationarySVF_def xBar yBar yBar sBar).1 hs
  obtain ⟨hfeas, hlam0_nn, hlam_nn, _, hx_eq, hy_eq, hu_eq, _, hIg⟩ :=
    (P.isWStationarySVFWith_def xBar yBar yBar sBar lam0 lam μPhi μg).1 hw
  obtain ⟨_, hy_sol, _⟩ := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas
  obtain ⟨_, hkkt_y, hcomp_y, _⟩ := (P.isSVFFeasible_def xBar yBar yBar sBar).1 hfeas
  have hcp_feas : P.IsCPFeasible xBar yBar sBar :=
    (P.isCPFeasible_def xBar yBar sBar).2
      ⟨(P.isVPFeasible_iff_mem_lowerSolSet xBar yBar).2 hy_sol,
        (P.isKPFeasible_def xBar yBar sBar).2 ⟨hkkt_y, hcomp_y⟩⟩
  let νg : Fin m → ℝ := fun i ↦ if i ∈ P.activeSet xBar yBar then μg i + lam0 * sBar i + lam i
    else 0
  have hsum_νx : ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradX i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradX i xBar yBar +
        lam0 • ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradX i xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradX i xBar yBar := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp [νg]; split_ifs; simp [add_smul, smul_smul]
  have hsum_νy : ∑ i ∈ P.activeSet xBar yBar, νg i • P.lowerConGradY i xBar yBar =
      ∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradY i xBar yBar +
        lam0 • ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradY i xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp [νg]; split_ifs; simp [add_smul, smul_smul]
  rw [P.isSStationaryCP_def]
  refine ⟨hcp_feas, lam0, νg, μPhi, hlam0_nn,
    ⟨P.lowerGradX xBar yBar + ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradX i xBar yBar,
      (P.memValueClarkeSubdiff_def xBar yBar sBar).1 hsubv, ?_⟩,
    ?_, fun i hi ↦ ?_, hIg, fun i hi ↦ ?_⟩
  · rw [sub_self, smul_zero, add_zero] at hx_eq
    rw [hsum_νx, ← hx_eq, smul_sub, smul_add]; abel
  · have hkkt_act : P.lowerGradY xBar yBar +
        ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradY i xBar yBar = 0 := by
      rwa [← P.kktMapY_eq_sum_activeSet fun i ↦ (hcomp_y i).2.2]
    have hsc := congrArg (lam0 • ·) hkkt_act
    rw [smul_add, smul_zero] at hsc
    have hsum := congrArg₂ (· + ·) hy_eq hu_eq
    rw [add_zero] at hsum
    rw [hsum_νy]
    calc P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
          (∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradY i xBar yBar +
            lam0 • ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradY i xBar yBar +
            ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar) +
          P.kktJacUAdjoint xBar yBar sBar μPhi
        = (P.upperGradY xBar yBar + lam0 • P.lowerGradY xBar yBar +
            ∑ i ∈ P.activeSet xBar yBar, lam i • P.lowerConGradY i xBar yBar +
            (-(lam0 • P.lowerGradY xBar yBar) +
              ∑ i ∈ P.activeSet xBar yBar, μg i • P.lowerConGradY i xBar yBar +
              P.kktJacUAdjoint xBar yBar sBar μPhi)) +
          (lam0 • P.lowerGradY xBar yBar +
            lam0 • ∑ i ∈ P.activeSet xBar yBar, sBar i • P.lowerConGradY i xBar yBar) := by abel
      _ = 0 := by rw [hsum, hsc, add_zero]
  · have hlt := ((P.mem_indexIs_iff xBar yBar sBar i).1 hi).1
    have hnot : i ∉ P.activeSet xBar yBar := by rw [P.mem_activeSet_iff]; exact hlt.ne
    dsimp [νg]; split_ifs; rfl
  · obtain ⟨hg0, hs0⟩ := (P.mem_indexI0_iff xBar yBar sBar i).1 hi
    have hact : i ∈ P.activeSet xBar yBar := (P.mem_activeSet_iff xBar yBar i).2 hg0
    refine ⟨?_, (hI0 i hi).2⟩
    dsimp [νg]; split_ifs
    rw [hs0, mul_zero, add_zero]; exact add_nonneg (hI0 i hi).1 (hlam_nn i)

private lemma memValueClarkeSubdiff_of_jointQuasiconvex_abadie {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_cvx : Convex ℝ U)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ U)
    (hne : ∀ x ∈ U, (P.lowerFeasibleSet x).Nonempty)
    {uBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}
    (hu_sol : uBar ∈ P.lowerSolSet xBar) (hsBar : sBar ∈ P.lowerMultiplierSet xBar uBar)
    (habadie : P.HasJointLowerAbadieCQ xBar uBar) :
    P.MemValueClarkeSubdiff xBar uBar sBar := by
  obtain ⟨hf_sm, hg_sm, _, _⟩ := (P.isLowerSmooth_def).1 hsm
  obtain ⟨_, _, hclarke_eq⟩ := P.convexOn_and_clarkeSubdiffVec_eq_of_jointQuasiconvex_abadie
    hf_sm hg_sm hf_cvx hg_qcvx hU_open hU_cvx hxBar hne hu_sol habadie
  have hkkt := (P.isLowerKKTPair_iff xBar uBar sBar).1
    ((P.isLowerKKTPair_def xBar uBar sBar).2 ⟨hu_sol.1, hsBar⟩)
  rw [P.memValueClarkeSubdiff_def, hclarke_eq, P.convexHull_valueSubgradSet,
    P.mem_valueSubgradSet_iff]
  exact ⟨sBar, hsBar, (congrArg (P.lowerGradX xBar uBar + ·)
    (P.sum_activeSet_smul_eq_sum hkkt.2.2.2 _))⟩

/-- **Corollary to Theorem 3.6(i) under Proposition 2.1(iii) (L1528–1530)**: Under joint convexity
of `f`, joint quasiconvexity of `g_i`, `HasJointLowerAbadieCQ xBar uBar`, and nonemptiness of
`Y(x)` on an open convex neighborhood `U ∋ xBar`, condition `(3.7)` holds automatically and
`(SVF)` M-stationarity implies `(VP)` stationarity. -/
theorem IsMStationarySVF.isVPStationary_of_jointQuasiconvex_abadie {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) (hpseudo : P.HasPseudoconvexLagrangian)
    (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_cvx : Convex ℝ U)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ U)
    (hne : ∀ x ∈ U, (P.lowerFeasibleSet x).Nonempty)
    {yBar uBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}
    (hm : P.IsMStationarySVF xBar yBar uBar sBar)
    (habadie : P.HasJointLowerAbadieCQ xBar uBar)
    (hcq : (P.toLowerKKTMPEC xBar).HasMPECNNAMCQ (uBar, sBar)) :
    P.IsVPStationary xBar yBar := by
  obtain ⟨_, _, _, _, hw, _⟩ := (P.isMStationarySVF_def xBar yBar uBar sBar).1 hm
  have hfeas := ((P.isWStationarySVFWith_def ..).1 hw).1
  obtain ⟨hu_sol, _, _⟩ := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas
  have hsBar := ((P.isLowerKKTPair_def xBar uBar sBar).1
    ((P.isSVFFeasible_iff_isLowerKKTPair xBar yBar uBar sBar).1 hfeas).2.1).2
  exact hm.isVPStationary hsm hpseudo
    (memValueClarkeSubdiff_of_jointQuasiconvex_abadie hsm hf_cvx hg_qcvx hU_open hU_cvx hxBar hne
      hu_sol hsBar habadie) hcq

/-- **Corollary to Theorem 3.7 under Proposition 2.1(iii) (L1528–1530)**: Under joint convexity of
`f`, joint quasiconvexity of `g_i`, `HasJointLowerAbadieCQ xBar yBar`, and nonemptiness of `Y(x)`
on an open convex neighborhood `U ∋ xBar`, condition `(3.7)` holds automatically and `(SVF)`
S-stationarity at `ū = ȳ` implies `(CP)` S-stationarity. -/
theorem IsSStationarySVF.isSStationaryCP_of_jointQuasiconvex_abadie {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) (hpseudo : P.HasPseudoconvexLagrangian)
    (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_cvx : Convex ℝ U)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ U)
    (hne : ∀ x ∈ U, (P.lowerFeasibleSet x).Nonempty)
    {yBar : EuclideanSpace ℝ (Fin l)} {sBar : EuclideanSpace ℝ (Fin m)}
    (hs : P.IsSStationarySVF xBar yBar yBar sBar)
    (habadie : P.HasJointLowerAbadieCQ xBar yBar) :
    P.IsSStationaryCP xBar yBar sBar := by
  obtain ⟨_, _, _, _, hw, _⟩ := (P.isSStationarySVF_def xBar yBar yBar sBar).1 hs
  have hfeas := ((P.isWStationarySVFWith_def ..).1 hw).1
  obtain ⟨hy_sol, _, _⟩ := P.mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hfeas
  have hsBar := ((P.isLowerKKTPair_def xBar yBar sBar).1
    ((P.isSVFFeasible_iff_isLowerKKTPair xBar yBar yBar sBar).1 hfeas).2.1).2
  exact hs.isSStationaryCP hsm hpseudo
    (memValueClarkeSubdiff_of_jointQuasiconvex_abadie hsm hf_cvx hg_qcvx hU_open hU_cvx hxBar hne
      hy_sol hsBar habadie)

/-! ### Algorithm 5.1 Convergence to `(SVF)` C-Stationary Points -/

/-- **Algorithm 5.1 stationarity convergence (`\label{algo3-1}` + Theorem 4.2)**: If `r₀ > 0`,
`ρ₀ > 0`, `ρ̄ > 0`, `δ ∈ (0, 1)` (note `δ > 0` ensures `r_k = δ^k r₀ > 0` at every iteration),
and `(x_{k+1}, y_{k+1}, u_{k+1}, s_{k+1})` are stationary points of `(SVF_{r_k, ρ_k})` with
uniformly bounded multipliers converging to `qBar`, then `qBar` is a C-stationary point of `(SVF)`.
-/
theorem isCStationarySVF_of_sbalAlgorithmSeq {P : BilevelProgram d l m} (hsm : P.IsSmooth)
    {r0 rho0 rhoBar delta : ℝ} (hr0 : 0 < r0) (hrho0 : 0 < rho0) (hrhoBar : 0 < rhoBar)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    {q : ℕ → SVFPoint d l m} {qBar : SVFPoint d l m}
    {lam0 : ℕ → ℝ} {lam : ℕ → Fin m → ℝ} {μ : ℕ → EuclideanSpace ℝ (Fin l)}
    {β : ℕ → Fin m → ℝ} {M : ℝ}
    (hq : Tendsto q atTop (𝓝 qBar))
    (hstat : ∀ k, P.IsSVFSmoothStationary (sbalRSeq r0 delta k)
      (sbalRhoSeq rho0 rhoBar delta k) (q k).1 (q k).2.1 (q k).2.2.1 (q k).2.2.2
      (lam0 k) (lam k) (μ k) (β k))
    (hbdd : ∀ k, |lam0 k| ≤ M ∧ (∀ i, |lam k i| ≤ M) ∧ ‖μ k‖ ≤ M ∧ ∀ i, |β k i| ≤ M) :
    P.IsCStationarySVF qBar.1 qBar.2.1 qBar.2.2.1 qBar.2.2.2 := by
  obtain ⟨hF_sm, hlow_sm⟩ := P.isSmooth_def.1 hsm
  exact P.isCStationarySVF_of_tendsto_isSVFSmoothStationary hF_sm hlow_sm
    (Eventually.of_forall (sbalRSeq_pos hr0 hdelta0))
    (Eventually.of_forall (sbalRhoSeq_pos hrho0 hrhoBar delta))
    (tendsto_sbalRSeq_zero r0 hdelta0.le hdelta1)
    (tendsto_sbalRhoSeq rho0 hrhoBar hdelta0.le hdelta1)
    hrhoBar hq (Eventually.of_forall hstat)
    ⟨M, Eventually.of_forall fun k ↦ (hbdd k).1⟩
    ⟨M, Eventually.of_forall fun k ↦ (hbdd k).2.1⟩
    ⟨M, Eventually.of_forall fun k ↦ (hbdd k).2.2.1⟩
    ⟨M, Eventually.of_forall fun k ↦ (hbdd k).2.2.2⟩

end BilevelProgram

/-! ### Joint Intended-Domain Non-Vacuity Theorem Across Sections 2, 3, 4, and 5 -/

/-- **Joint Intended-Domain Non-Vacuity**: There exists a concrete smooth constrained bilevel
optimization problem `P : BilevelProgram 1 1 1` with non-constant upper and lower objectives,
an active lower-level inequality constraint `g_0(x, y) = x - y ≤ 0` with strictly positive dual
multiplier `s̄ = 1 > 0`, a primal-reference-multiplier tuple `(x̄, ȳ, ū, s̄) = (1/2, 1/2, 1/2, 1)`,
and an explicit SBAL smoothing sequence `(q_k, r_k, ρ_k)` under Algorithm 5.1 (`r₀ = 1, ρ₀ = 1,
ρ̄ = 1/100, δ = 1/10`) that **simultaneously** satisfies every standing and main-theorem hypothesis
across Sections 2, 3, 4, and 5:
1. `P.IsSmooth`, `ConvexOn ℝ Set.univ P.lowerObj`, `∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i)`,
   and `P.HasPseudoconvexLagrangian` (Assumption 3.1);
2. `P.IsInnerSemicontinuousAt x̄ ȳ`, `P.HasLowerLICQ x̄ ȳ`, `P.HasLowerMFCQ x̄ ȳ`,
   `P.HasJointLowerAbadieCQ x̄ ȳ`, `P.lowerMultiplierSet x̄ ū = {s̄}`, and
   `P.MemValueClarkeSubdiff x̄ ū s̄` (Proposition 2.1(i) & (iii) and `(3.7)`);
3. `P.IsBPGlobalSol x̄ ȳ`, `P.IsVPLocalSol x̄ ȳ`, `P.IsSVFGlobalSol x̄ ȳ ū s̄`,
   `P.IsSVFLocalSol x̄ ȳ ū s̄`, `P.IsVPPartiallyCalmAt x̄ ȳ`, `P.IsSVFPartiallyCalmAt x̄ ȳ ū s̄`,
   `P.HasSVFBaseNNAMCQ x̄ ȳ ū s̄`, and `(P.toLowerKKTMPEC x̄).HasMPECNNAMCQ (ū, s̄)`
   (Theorems 3.1, 3.3, 3.4, 3.6);
4. `P.IsSStationarySVF x̄ ȳ ū s̄`, `P.IsSStationaryKP x̄ ȳ s̄`, `P.IsVPStationary x̄ ȳ`, and
   `P.IsSStationaryCP x̄ ȳ s̄` (Theorems 3.5, 3.6, 3.7);
5. `P.HasNonemptySBALLowerSolSet` (Assumption 4.1) and an explicit sequence of `(SVF_{r_k, ρ_k})`
   global optimal solutions (`svfSmoothSolSet`, Theorem 4.1) and KKT stationary points with bounded
   multipliers converging to `(x̄, ȳ, ū, s̄)` (Theorem 4.2 & Algorithm 5.1). -/
theorem exists_bilevelProgram_joint_nonvacuity :
    ∃ (P : BilevelProgram 1 1 1) (xBar yBar uBar sBar : EuclideanSpace ℝ (Fin 1))
      (qSeq : ℕ → SVFPoint 1 1 1) (lam0Seq : ℕ → ℝ) (lamSeq : ℕ → Fin 1 → ℝ)
      (μSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (βSeq : ℕ → Fin 1 → ℝ),
      P.IsSmooth ∧ ConvexOn ℝ Set.univ P.lowerObj ∧
        (∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i)) ∧ P.HasPseudoconvexLagrangian ∧
        0 ∈ P.activeSet xBar yBar ∧ 0 < sBar 0 ∧ yBar = uBar ∧
        P.IsInnerSemicontinuousAt xBar yBar ∧ P.HasLowerLICQ xBar yBar ∧
        P.HasLowerMFCQ xBar yBar ∧ P.HasJointLowerAbadieCQ xBar yBar ∧
        P.lowerMultiplierSet xBar uBar = {sBar} ∧ P.MemValueClarkeSubdiff xBar uBar sBar ∧
        P.IsBPGlobalSol xBar yBar ∧ P.IsVPLocalSol xBar yBar ∧
        P.IsSVFGlobalSol xBar yBar uBar sBar ∧ P.IsSVFLocalSol xBar yBar uBar sBar ∧
        P.IsVPPartiallyCalmAt xBar yBar ∧ P.IsSVFPartiallyCalmAt xBar yBar uBar sBar ∧
        P.HasSVFBaseNNAMCQ xBar yBar uBar sBar ∧
        (P.toLowerKKTMPEC xBar).HasMPECNNAMCQ (uBar, sBar) ∧
        P.IsSStationarySVF xBar yBar uBar sBar ∧ P.IsSStationaryKP xBar yBar sBar ∧
        P.IsVPStationary xBar yBar ∧ P.IsSStationaryCP xBar yBar sBar ∧
        P.HasNonemptySBALLowerSolSet ∧
        Tendsto qSeq atTop (𝓝 (xBar, yBar, uBar, sBar)) ∧
        (∀ k, qSeq k ∈ P.svfSmoothSolSet (sbalRSeq 1 (1 / 10) k)
          (sbalRhoSeq 1 (1 / 100) (1 / 10) k)) ∧
        (∀ k, P.IsSVFSmoothStationary (sbalRSeq 1 (1 / 10) k)
          (sbalRhoSeq 1 (1 / 100) (1 / 10) k) (qSeq k).1 (qSeq k).2.1
          (qSeq k).2.2.1 (qSeq k).2.2.2 (lam0Seq k) (lamSeq k) (μSeq k) (βSeq k)) ∧
        (∀ k, |lam0Seq k| ≤ 1 ∧ (∀ i, |lamSeq k i| ≤ 1) ∧ ‖μSeq k‖ ≤ 1 ∧
          ∀ i, |βSeq k i| ≤ 1) := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let P : BilevelProgram 1 1 1 :=
    { upperObj := fun p ↦ (1 / 2 : ℝ) * ((p.1 0 - 1) ^ 2 + (p.2 0) ^ 2)
      lowerObj := fun p ↦ (1 / 2 : ℝ) * (p.2 0 - p.1 0 + 1) ^ 2
      lowerCon := fun _ p ↦ p.1 0 - p.2 0 }
  let xBar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e1
  let sBar : EuclideanSpace ℝ (Fin 1) := e1
  have hxBar0 : xBar 0 = 1 / 2 := by simp [xBar, e1]
  have hsBar0 : sBar 0 = 1 := by simp [sBar, e1]
  have hproj1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.1 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst
  have hproj2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd
  have hFx : ∀ x y : EuclideanSpace ℝ (Fin 1), P.upperGradX x y = (x 0 - 1) • e1 := fun x y ↦ by
    refine ext_inner_right ℝ fun dx ↦ ?_
    rw [P.upperGradX_def, inner_grad₁_eq_fderiv]
    have hd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ((x' 0 - 1) ^ 2 + (y 0) ^ 2))
        ((x 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
      have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
        (x := x)).sub_const (1 : ℝ)).pow 2
      refine ((hp.add_const ((y 0) ^ 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [pow_one]; ring
    change fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ((x' 0 - 1) ^ 2 + (y 0) ^ 2)) x dx = _
    rw [hd.fderiv]; simp [e1, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hFy : ∀ x y : EuclideanSpace ℝ (Fin 1), P.upperGradY x y = (y 0) • e1 := fun x y ↦ by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [P.upperGradY_def, inner_grad₂_eq_fderiv]
    have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (y' 0) ^ 2))
        ((y 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) y := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := y)).pow 2
      refine ((hp.const_add ((x 0 - 1) ^ 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [pow_one]; ring
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (y' 0) ^ 2)) y dy = _
    rw [hd.fderiv]; simp [e1, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hfy : ∀ x y : EuclideanSpace ℝ (Fin 1),
      grad₂ P.lowerObj x y = (y 0 - x 0 + 1) • e1 := fun x y ↦ by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [inner_grad₂_eq_fderiv]
    have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (y' 0 - x 0 + 1) ^ 2)
        ((y 0 - x 0 + 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) y := by
      have hp := ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
        (x := y)).sub_const (x 0)).add_const (1 : ℝ)).pow 2
      refine (hp.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [pow_one]; ring
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (y' 0 - x 0 + 1) ^ 2) y dy = _
    rw [hd.fderiv]; simp [e1, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hgx : ∀ x y : EuclideanSpace ℝ (Fin 1), P.lowerConGradX 0 x y = e1 := fun x y ↦ by
    refine ext_inner_right ℝ fun dx ↦ ?_
    rw [P.lowerConGradX_def, inner_grad₁_eq_fderiv]
    have hd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0 - y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)).sub_const (y 0)
    change fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0 - y 0) x dx = _
    rw [hd.fderiv]; simp [e1, EuclideanSpace.inner_single_left]
  have hgy : ∀ x y : EuclideanSpace ℝ (Fin 1), grad₂ (P.lowerCon 0) x y = -e1 := fun x y ↦ by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [inner_grad₂_eq_fderiv]
    have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x 0 - y' 0)
        (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)) y :=
      (((hasFDerivAt_const (x 0) y).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := y))).congr_fderiv
        (zero_sub _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x 0 - y' 0) y dy = _
    rw [hd.fderiv]; simp [e1, inner_neg_left, EuclideanSpace.inner_single_left]
  have hsm : P.IsSmooth := by
    rw [P.isSmooth_def, P.isLowerSmooth_def]
    refine ⟨contDiff_const.mul (((hproj1.sub contDiff_const).pow 2).add (hproj2.pow 2)),
      contDiff_const.mul (((hproj2.sub hproj1).add contDiff_const).pow 2),
      fun _ ↦ hproj1.sub hproj2, ?_, fun i ↦ ?_⟩
    · simp_rw [hfy]; exact ((hproj2.sub hproj1).add contDiff_const).smul contDiff_const
    · rw [Fin.eq_zero i]; simp_rw [hgy]; exact contDiff_const
  have hf_cvx : ConvexOn ℝ Set.univ P.lowerObj := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    change (1 / 2 : ℝ) * ((a * p.2 0 + b * q.2 0) - (a * p.1 0 + b * q.1 0) + 1) ^ 2 ≤
      a * ((1 / 2 : ℝ) * (p.2 0 - p.1 0 + 1) ^ 2) +
        b * ((1 / 2 : ℝ) * (q.2 0 - q.1 0 + 1) ^ 2)
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hdiff : a * ((1 / 2 : ℝ) * (p.2 0 - p.1 0 + 1) ^ 2) +
        (1 - a) * ((1 / 2 : ℝ) * (q.2 0 - q.1 0 + 1) ^ 2) -
        (1 / 2 : ℝ) * ((a * p.2 0 + (1 - a) * q.2 0) - (a * p.1 0 + (1 - a) * q.1 0) + 1) ^ 2 =
        (1 / 2 : ℝ) * a * (1 - a) * ((p.2 0 - p.1 0) - (q.2 0 - q.1 0)) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg ((p.2 0 - p.1 0) - (q.2 0 - q.1 0))]
  have hg_cvx : ConvexOn ℝ Set.univ (P.lowerCon 0) :=
    ⟨convex_univ, fun p _ q _ a b _ _ _ ↦ by
      change (a * p.1 0 + b * q.1 0) - (a * p.2 0 + b * q.2 0) ≤
        a * (p.1 0 - p.2 0) + b * (q.1 0 - q.2 0)
      linarith⟩
  have hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i) := fun i ↦ by
    rw [Fin.eq_zero i]; exact hg_cvx.quasiconvexOn
  have hpseudo : P.HasPseudoconvexLagrangian :=
    P.hasPseudoconvexLagrangian_of_convex
      (fun x ↦ convexOn_snd_slice hf_cvx x)
      (fun x i ↦ by rw [Fin.eq_zero i]; exact convexOn_snd_slice hg_cvx x)
      (fun x u ↦ DifferentiableAt.snd_slice ((hsm.2.1.differentiable one_ne_zero) (x, u)))
      (fun x i u ↦ DifferentiableAt.snd_slice (((hsm.2.2.1 i).differentiable one_ne_zero) (x, u)))
  have hsol_diag : ∀ x : EuclideanSpace ℝ (Fin 1), P.lowerSolSet x = {x} := fun x ↦ by
    ext y; rw [P.mem_lowerSolSet_iff, mem_singleton_iff, P.isLowerFeasible_def]
    refine ⟨fun ⟨hxy, hmin⟩ ↦ ?_, fun hyx ↦ ?_⟩
    · have hge : x 0 ≤ y 0 := by have h0 := hxy 0; dsimp [P] at h0; linarith
      have hle := hmin x (fun _ ↦ by dsimp [P]; linarith)
      dsimp [P] at hle
      have hxy0 : y 0 = x 0 := by nlinarith [sq_nonneg (y 0 - x 0)]
      ext i; rw [Fin.eq_zero i]; exact hxy0
    · rw [hyx]; refine ⟨fun _ ↦ by dsimp [P]; linarith, fun y' hy' ↦ ?_⟩
      have hge : x 0 ≤ y' 0 := by have h0 := hy' 0; dsimp [P] at h0; linarith
      dsimp [P]; nlinarith [sq_nonneg (y' 0 - x 0)]
  have hact : 0 ∈ P.activeSet xBar xBar := by rw [P.mem_activeSet_iff]; dsimp [P]; ring
  have hisc : P.IsInnerSemicontinuousAt xBar xBar := by
    rw [P.isInnerSemicontinuousAt_def, hsol_diag xBar]
    exact ⟨mem_singleton xBar, fun xSeq hx ↦ ⟨xSeq, fun k ↦ by rw [hsol_diag]; rfl, hx⟩⟩
  have hlicq : P.HasLowerLICQ xBar xBar := by
    rw [P.hasLowerLICQ_def, Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ0 lam0 _ hsum
    refine ⟨Subsingleton.elim _ _, ?_⟩
    ext i; rw [Fin.eq_zero i]
    rw [Fintype.sum_empty, zero_add, Fin.sum_univ_one] at hsum
    have hev := DFunLike.congr_fun hsum e1
    simp only [smul_apply, smul_eq_mul, zero_apply] at hev
    have hfd : fderiv ℝ ((P.toLowerNLP xBar).ineqCon 0) xBar e1 = 1 := by
      have heq_fn : (P.toLowerNLP xBar).ineqCon 0 = fun y ↦ -(xBar 0 - y 0) := by
        ext y; exact P.toLowerNLP_ineqCon xBar 0 y
      rw [heq_fn]
      have hd := ((hasFDerivAt_const (xBar 0) xBar).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := xBar))).neg
      have hd' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(xBar 0 - y 0))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) xBar := by
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
        ext v; simp
      rw [hd'.fderiv]; simp [e1]
    rw [hfd, mul_one] at hev; exact hev
  have he1_0 : e1 0 = 1 := by simp [e1]
  have hmul : P.lowerMultiplierSet xBar xBar = {sBar} := by
    ext s; rw [P.mem_lowerMultiplierSet_iff, mem_singleton_iff, P.kktMapY_def, P.lowerGradY_def,
      hfy xBar xBar, Fin.sum_univ_one, P.lowerConGradY_def, hgy xBar xBar]
    simp only [sub_self, zero_add, one_smul, smul_neg]
    refine ⟨fun ⟨hs1, _, _⟩ ↦ ?_, fun hs ↦ ?_⟩
    · ext i; rw [Fin.eq_zero i]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hs1
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        he1_0, mul_one] at h0
      rw [hsBar0]; linarith
    · rw [hs]; simp [hsBar0, P]
  obtain ⟨hmfcq, habadie, _, _, hsubv⟩ :=
    P.clarkeSubdiffVec_lowerValue_eq_singleton_of_unique_multiplier
      hsm.2.1 hsm.2.2.1 hf_cvx hg_qcvx (by rw [hsol_diag]; exact mem_singleton xBar) hmul
  have hbp_glob : P.IsBPGlobalSol xBar xBar := by
    rw [P.isBPGlobalSol_def, P.mem_bpFeasibleSet_iff, hsol_diag xBar]
    refine ⟨mem_singleton xBar, fun p hp ↦ ?_⟩
    rw [P.mem_bpFeasibleSet_iff, hsol_diag p.1, mem_singleton_iff] at hp
    dsimp [P]; rw [hp, hxBar0]; nlinarith [sq_nonneg (p.1 0 - 1 / 2)]
  have hbp_loc : P.IsBPLocalSol xBar xBar :=
    (P.isBPLocalSol_def xBar xBar).2 ⟨hbp_glob.1, IsMinOn.isLocalMinOn hbp_glob.2⟩
  have hvp_loc : P.IsVPLocalSol xBar xBar := by
    rw [P.isVPLocalSol_def, P.vpFeasibleSet_eq_bpFeasibleSet]
    exact ⟨hbp_loc.1, hbp_loc.2⟩
  have hkkt_pair : P.IsLowerKKTPair xBar xBar sBar :=
    (P.isLowerKKTPair_def xBar xBar sBar).2
      ⟨(P.isLowerFeasible_def xBar xBar).2 fun _ ↦ by dsimp [P]; linarith,
        by rw [hmul]; exact mem_singleton sBar⟩
  have hsvf_glob : P.IsSVFGlobalSol xBar xBar xBar sBar :=
    P.isSVFGlobalSol_of_isBPGlobalSol hsm.2 hpseudo hbp_glob hkkt_pair
  have hsvf_loc : P.IsSVFLocalSol xBar xBar xBar sBar :=
    P.isSVFLocalSol_of_isBPLocalSol hsm.2 hpseudo hbp_loc hkkt_pair
  have hvp_calm : P.IsVPPartiallyCalmAt xBar xBar := by
    rw [P.isVPPartiallyCalmAt_def]
    refine ⟨1, zero_lt_one, ?_⟩
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | 0 < p.1 0} :=
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp continuous_fst)
    filter_upwards [hopen.mem_nhds (by dsimp; rw [hxBar0]; norm_num)] with p hp ξ hfeas _
    have hxy : p.1 0 ≤ p.2 0 := by have h0 := hfeas 0; dsimp [P] at h0; linarith
    have hp_pos : 0 < p.1 0 := hp
    dsimp [P]; rw [hxBar0]
    nlinarith [sq_nonneg (p.1 0 - 1 / 2), abs_nonneg ξ]
  have hsvf_calm : P.IsSVFPartiallyCalmAt xBar xBar xBar sBar :=
    P.isSVFPartiallyCalmAt_of_isVPPartiallyCalmAt hsm.2 hpseudo hvp_loc hsvf_loc hvp_calm
  have hkkt_formula : ∀ x u s : EuclideanSpace ℝ (Fin 1),
      P.kktMapY x u s 0 = u 0 - x 0 + 1 - s 0 := fun x u s ↦ by
    rw [P.kktMapY_def, P.lowerGradY_def, hfy x u, Fin.sum_univ_one, P.lowerConGradY_def, hgy x u]
    simp [e1]; ring
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hL0_0 : L0 0 = 0 := map_zero L0
  have hL0_e1 : L0 e1 = 1 := he1_0
  have hbase_cq : P.HasSVFBaseNNAMCQ xBar xBar xBar sBar := by
    rw [P.hasSVFBaseNNAMCQ_def, MPECProgram.hasMPECNNAMCQ_def, P.toSVFBaseMPEC_isFeasible_iff]
    refine ⟨hsvf_loc.1.isSVFBaseFeasible, fun lg lh lG lH habn ↦ ?_⟩
    obtain ⟨_, _, _, halp, _, heq⟩ :=
      ((P.toSVFBaseMPEC 0).isAbnormalMMultiplier_def _ lg lh lG lH).1 habn
    rw [P.toSVFBaseMPEC_indexIg] at heq
    rw [P.toSVFBaseMPEC_indexAlpha] at halp
    have hlH0 : lH 0 = 0 := halp 0 (by
      rw [P.mem_indexIg_iff, hsBar0]; exact ⟨by dsimp [P]; ring, zero_lt_one⟩)
    have hlH : lH = 0 := by ext i; rw [Fin.eq_zero i]; exact hlH0
    let πx : SVFPoint 1 1 1 →L[ℝ] ℝ :=
      L0.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    let πy : SVFPoint 1 1 1 →L[ℝ] ℝ :=
      L0.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    let πu : SVFPoint 1 1 1 →L[ℝ] ℝ :=
      L0.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).comp
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
                (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
                  EuclideanSpace ℝ (Fin 1)))))
    let πs : SVFPoint 1 1 1 →L[ℝ] ℝ :=
      L0.comp ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).comp
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
                (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
                  EuclideanSpace ℝ (Fin 1)))))
    have hfd_eq : HasFDerivAt ((P.toSVFBaseMPEC 0).eqCon 0) (πu - πx - πs)
        (xBar, xBar, xBar, sBar) :=
      (((πu - πx - πs).hasFDerivAt (x := (xBar, xBar, xBar, sBar))).add_const
        (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          change (P.toSVFBaseMPEC 0).eqCon 0 q = (πu q - πx q - πs q) + 1
          rw [show (P.toSVFBaseMPEC 0).eqCon 0 q = _ from hkkt_formula q.1 q.2.2.1 q.2.2.2]
          dsimp [πu, πx, πs, L0]; ring)
    have hfd_ineq : HasFDerivAt ((P.toSVFBaseMPEC 0).ineqCon 0) (πx - πy)
        (xBar, xBar, xBar, sBar) :=
      ((πx - πy).hasFDerivAt (x := (xBar, xBar, xBar, sBar))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hfd_G : HasFDerivAt ((P.toSVFBaseMPEC 0).compG 0) (-(πx - πu))
        (xBar, xBar, xBar, sBar) :=
      ((-(πx - πu)).hasFDerivAt (x := (xBar, xBar, xBar, sBar))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hfd_H : HasFDerivAt ((P.toSVFBaseMPEC 0).compH 0) πs (xBar, xBar, xBar, sBar) :=
      (πs.hasFDerivAt (x := (xBar, xBar, xBar, sBar))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hact_univ : P.activeSet xBar xBar = {0} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hact, fun i _ ↦ Fin.eq_zero i⟩
    rw [hact_univ, Finset.sum_singleton, Fin.sum_univ_one, Fin.sum_univ_one] at heq
    simp only [hfd_ineq.fderiv, hfd_eq.fderiv, hfd_G.fderiv, hfd_H.fderiv, hlH0, zero_smul,
      add_zero] at heq
    have hs_ev := DFunLike.congr_fun heq (0, 0, 0, e1)
    have hu_ev := DFunLike.congr_fun heq (0, 0, e1, 0)
    have hy_ev := DFunLike.congr_fun heq (0, e1, 0, 0)
    simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, zero_apply, πx, πy, πu, πs,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      hL0_0, hL0_e1] at hs_ev hu_ev hy_ev
    have hlh0 : lh 0 = 0 := by linarith
    have hlG0 : lG 0 = 0 := by linarith
    have hlg0 : lg 0 = 0 := by linarith
    exact ⟨by ext i; rw [Fin.eq_zero i]; exact hlg0,
      by ext i; rw [Fin.eq_zero i]; exact hlh0,
      by ext i; rw [Fin.eq_zero i]; exact hlG0, hlH⟩
  have hlower_cq : (P.toLowerKKTMPEC xBar).HasMPECNNAMCQ (xBar, sBar) := by
    rw [MPECProgram.hasMPECNNAMCQ_def, P.toLowerKKTMPEC_isFeasible_iff, P.mem_lowerKKTSystemSet_iff,
      P.isKPFeasible_iff_isLowerKKTPair]
    refine ⟨hkkt_pair, fun lg lh lG lH habn ↦ ?_⟩
    obtain ⟨_, _, _, halp, _, heq⟩ :=
      ((P.toLowerKKTMPEC xBar).isAbnormalMMultiplier_def _ lg lh lG lH).1 habn
    rw [P.toLowerKKTMPEC_indexAlpha] at halp
    have hlH0 : lH 0 = 0 := halp 0 (by
      rw [P.mem_indexIg_iff, hsBar0]; exact ⟨by dsimp [P]; ring, zero_lt_one⟩)
    let π1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      L0.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    let π2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      L0.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    have hfd_eq : HasFDerivAt ((P.toLowerKKTMPEC xBar).eqCon 0) (π1 - π2) (xBar, sBar) :=
      (((π1 - π2).hasFDerivAt (x := (xBar, sBar))).add_const
        (1 - xBar 0)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          change P.kktMapY xBar q.1 q.2 0 = (π1 q - π2 q) + (1 - xBar 0)
          rw [hkkt_formula xBar q.1 q.2]; dsimp [π1, π2, L0]; ring)
    have hfd_G : HasFDerivAt ((P.toLowerKKTMPEC xBar).compG 0) π1 (xBar, sBar) :=
      ((π1.hasFDerivAt (x := (xBar, sBar))).sub_const (xBar 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by
          change -(xBar 0 - q.1 0) = π1 q - xBar 0; dsimp [π1, L0]; ring)
    have hfd_H : HasFDerivAt ((P.toLowerKKTMPEC xBar).compH 0) π2 (xBar, sBar) :=
      (π2.hasFDerivAt (x := (xBar, sBar))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [Finset.eq_empty_of_isEmpty ((P.toLowerKKTMPEC xBar).indexIg (xBar, sBar)),
      Finset.sum_empty, zero_add, Fin.sum_univ_one, Fin.sum_univ_one] at heq
    simp only [hfd_eq.fderiv, hfd_G.fderiv, hfd_H.fderiv, hlH0, zero_smul, add_zero] at heq
    have hs_ev := DFunLike.congr_fun heq (0, e1)
    have hu_ev := DFunLike.congr_fun heq (e1, 0)
    simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply, π1, π2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      hL0_0, hL0_e1] at hs_ev hu_ev
    have hlh0 : lh 0 = 0 := by linarith
    have hlG0 : lG 0 = 0 := by linarith
    exact ⟨Subsingleton.elim _ _, by ext i; rw [Fin.eq_zero i]; exact hlh0,
      by ext i; rw [Fin.eq_zero i]; exact hlG0,
      by ext i; rw [Fin.eq_zero i]; exact hlH0⟩
  have hm_stat : P.IsMStationarySVF xBar xBar xBar sBar :=
    P.isMStationarySVF_of_isSVFLocalSol hsm hsvf_loc hsvf_calm hbase_cq
  have hvp_stat : P.IsVPStationary xBar xBar :=
    hm_stat.isVPStationary hsm.2 hpseudo hsubv hlower_cq
  have hs_stat : P.IsSStationarySVF xBar xBar xBar sBar :=
    hvp_stat.isSStationarySVF hsm.2.1 hsm.2.2.1 hf_cvx hg_qcvx hkkt_pair.1 hmul
  have hkp_stat : P.IsSStationaryKP xBar xBar sBar := hs_stat.isSStationaryKP
  have hcp_stat : P.IsSStationaryCP xBar xBar sBar :=
    hs_stat.isSStationaryCP hsm.2 hpseudo hsubv
  let δr : ℕ → ℝ := fun k ↦ (Real.sqrt (1 + 4 * sbalRSeq 1 (1 / 10) k) - 1) / 2
  let qSeq : ℕ → SVFPoint 1 1 1 := fun k ↦
    (xBar, xBar, (1 / 2 + δr k) • e1, (1 + δr k) • e1)
  have hδr_lim : Tendsto δr atTop (𝓝 0) := by
    have hr_lim := tendsto_sbalRSeq_zero 1 (delta := 1 / 10) (by norm_num) (by norm_num)
    have hcont : Continuous fun r : ℝ ↦ (Real.sqrt (1 + 4 * r) - 1) / 2 := by fun_prop
    have h0 : (Real.sqrt (1 + 4 * (0 : ℝ)) - 1) / 2 = 0 := by norm_num
    rw [← h0]; exact ((hcont.tendsto 0).comp hr_lim).congr fun _ ↦ rfl
  have hq_lim : Tendsto qSeq atTop (𝓝 (xBar, xBar, xBar, sBar)) := by
    have hu_lim : Tendsto (fun k ↦ (1 / 2 + δr k) • e1) atTop (𝓝 xBar) := by
      have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hδr_lim).smul_const e1
      rwa [add_zero] at h1
    have hs_lim : Tendsto (fun k ↦ (1 + δr k) • e1) atTop (𝓝 sBar) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hδr_lim).smul_const e1
      rwa [add_zero, one_smul] at h1
    exact tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (hu_lim.prodMk_nhds hs_lim))
  have hq_stat : ∀ k, P.IsSVFSmoothStationary (sbalRSeq 1 (1 / 10) k)
      (sbalRhoSeq 1 (1 / 100) (1 / 10) k) (qSeq k).1 (qSeq k).2.1
      (qSeq k).2.2.1 (qSeq k).2.2.2 0 (fun _ ↦ 1 / 2) 0 0 := fun k ↦ by
    set rk := sbalRSeq 1 (1 / 10) k
    set rhok := sbalRhoSeq 1 (1 / 100) (1 / 10) k
    have hrk_pos : 0 < rk := sbalRSeq_pos zero_lt_one (by norm_num) k
    have hrhok_pos : 0 < rhok := sbalRhoSeq_pos zero_lt_one (by norm_num) (1 / 10) k
    have hδ_pos : 0 < δr k := by
      dsimp [δr]
      have hgt : 1 < Real.sqrt (1 + 4 * rk) := calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 4 * rk) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      linarith
    have hδ_sq : (δr k) ^ 2 + δr k = rk := by
      dsimp [δr]
      have hsq : Real.sqrt (1 + 4 * rk) ^ 2 = 1 + 4 * rk := Real.sq_sqrt (by positivity)
      nlinarith
    let uk : EuclideanSpace ℝ (Fin 1) := (1 / 2 + δr k) • e1
    let sk : EuclideanSpace ℝ (Fin 1) := (1 + δr k) • e1
    have huk0 : uk 0 = 1 / 2 + δr k := by simp [uk, e1]
    have hsk0 : sk 0 = 1 + δr k := by simp [sk, e1]
    have hcon_u : P.lowerCon 0 (xBar, uk) = -δr k := by
      dsimp [P]; rw [hxBar0, huk0]; ring
    have hrad_eq : Real.sqrt ((rhok * sk 0 + P.lowerCon 0 (xBar, uk)) ^ 2 + 4 * rk * rhok) =
        rhok * (1 + δr k) + δr k := by
      have hpos_rhs : 0 ≤ rhok * (1 + δr k) + δr k := by positivity
      rw [← Real.sqrt_sq hpos_rhs]; congr 1
      rw [hsk0, hcon_u]
      generalize δr k = d at hδ_sq ⊢
      linear_combination -4 * rhok * hδ_sq
    have hz_eq : P.sbalSlack 0 xBar uk (sk 0) rk rhok = δr k := by
      rw [P.sbalSlack_def, hrad_eq, hsk0, hcon_u]; ring
    have hkap_eq : P.sbalKappa 0 xBar uk (sk 0) rk rhok = rhok * (1 + δr k) := by
      rw [P.sbalKappa_def, hrad_eq, hsk0, hcon_u]; ring
    have hsbal_feas : P.IsSVFSmoothFeasible rk rhok xBar xBar uk sk := by
      rw [P.isSVFSmoothFeasible_def, P.mem_sbalLowerSolSet_iff]
      refine ⟨?_, ⟨?_, ?_⟩, fun _ ↦ by dsimp [P]; linarith⟩
      · dsimp [P]; rw [hxBar0, huk0]; nlinarith [sq_nonneg (δr k)]
      · rw [P.sbalPhi_def, P.lowerGradY_def, hfy xBar uk, Fin.sum_univ_one]
        simp only [hkap_eq, mul_div_cancel_left₀ _ hrhok_pos.ne', P.lowerConGradY_def,
          hgy xBar uk, huk0, hxBar0]
        ext i; rw [Fin.eq_zero i]; simp [e1]; ring
      · ext i; rw [Fin.eq_zero i, P.sbalPsi_apply, hz_eq, hcon_u, add_neg_cancel, PiLp.zero_apply]
    dsimp only [qSeq]
    rw [P.isSVFSmoothStationary_def]
    refine ⟨hsbal_feas, le_rfl, fun _ ↦ by norm_num, zero_mul _,
      fun _ ↦ by dsimp [P]; ring, ?_, ?_, ?_, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [map_zero, zero_smul, add_zero, hFx xBar xBar, hgx xBar xBar, hxBar0]
      ext i; rw [Fin.eq_zero i]; simp [e1]; norm_num
    · rw [Fin.sum_univ_one]
      simp only [zero_smul, add_zero, P.lowerConGradY_def, hgy xBar xBar, hFy xBar xBar, hxBar0]
      ext i; rw [Fin.eq_zero i]; simp [e1]
    · simp [map_zero]
    · simp
  have hnonempty : P.HasNonemptySBALLowerSolSet := by
    rw [P.hasNonemptySBALLowerSolSet_def]
    intro x r hr rho hrho
    let d : ℝ := (Real.sqrt (1 + 4 * r) - 1) / 2
    have hd_pos : 0 < d := by
      dsimp [d]
      have hgt : 1 < Real.sqrt (1 + 4 * r) := calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 4 * r) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      linarith
    have hd_sq : d ^ 2 + d = r := by
      dsimp [d]
      have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt (by positivity)
      nlinarith
    let u : EuclideanSpace ℝ (Fin 1) := (x 0 + d) • e1
    let s : EuclideanSpace ℝ (Fin 1) := (1 + d) • e1
    have hu0 : u 0 = x 0 + d := by simp [u, e1]
    have hs0 : s 0 = 1 + d := by simp [s, e1]
    have hcon : P.lowerCon 0 (x, u) = -d := by dsimp [P]; rw [hu0]; ring
    have hrad : Real.sqrt ((rho * s 0 + P.lowerCon 0 (x, u)) ^ 2 + 4 * r * rho) =
        rho * (1 + d) + d := by
      have hpos_rhs : 0 ≤ rho * (1 + d) + d := by positivity
      rw [← Real.sqrt_sq hpos_rhs]; congr 1
      rw [hs0, hcon]
      linear_combination -4 * rho * hd_sq
    have hz : P.sbalSlack 0 x u (s 0) r rho = d := by
      rw [P.sbalSlack_def, hrad, hs0, hcon]; ring
    have hkap : P.sbalKappa 0 x u (s 0) r rho = rho * (1 + d) := by
      rw [P.sbalKappa_def, hrad, hs0, hcon]; ring
    refine ⟨(u, s), ?_⟩
    rw [P.mem_sbalLowerSolSet_iff]
    refine ⟨?_, ?_⟩
    · rw [P.sbalPhi_def, P.lowerGradY_def, hfy x u, Fin.sum_univ_one]
      simp only [hkap, mul_div_cancel_left₀ _ hrho.ne', P.lowerConGradY_def, hgy x u, hu0]
      ext i; rw [Fin.eq_zero i]; simp [e1]; ring
    · ext i; rw [Fin.eq_zero i, P.sbalPsi_apply, hz, hcon, add_neg_cancel, PiLp.zero_apply]
  have hq_sol : ∀ k, qSeq k ∈ P.svfSmoothSolSet (sbalRSeq 1 (1 / 10) k)
      (sbalRhoSeq 1 (1 / 100) (1 / 10) k) := fun k ↦ by
    refine ⟨(hq_stat k).1, fun q' hq' ↦ ?_⟩
    have hxy : q'.1 0 ≤ q'.2.1 0 := by have h0 := hq'.2.2 0; dsimp [P] at h0; linarith
    dsimp [qSeq, P]
    rw [hxBar0]
    have hdiff : (1 / 2 : ℝ) * ((q'.1 0 - 1) ^ 2 + (q'.2.1 0) ^ 2) -
        (1 / 2 : ℝ) * ((1 / 2 - 1) ^ 2 + (1 / 2) ^ 2) =
        (1 / 4 : ℝ) * (q'.1 0 + q'.2.1 0 - 1) ^ 2 +
          (1 / 4 : ℝ) * (q'.2.1 0 - q'.1 0) * (q'.2.1 0 - q'.1 0 + 2) := by ring
    nlinarith [sq_nonneg (q'.1 0 + q'.2.1 0 - 1)]
  refine ⟨P, xBar, xBar, xBar, sBar, qSeq, fun _ ↦ 0, fun _ _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ 0,
    hsm, hf_cvx, hg_qcvx, hpseudo, hact, by rw [hsBar0]; exact zero_lt_one, rfl,
    hisc, hlicq, hmfcq, habadie, hmul, hsubv, hbp_glob, hvp_loc, hsvf_glob, hsvf_loc,
    hvp_calm, hsvf_calm, hbase_cq, hlower_cq, hs_stat, hkp_stat, hvp_stat, hcp_stat,
    hnonempty, hq_lim, hq_sol, hq_stat,
    fun _ ↦ ⟨by norm_num, fun _ ↦ by norm_num, by simp, fun _ ↦ by norm_num⟩⟩

end Papers.arxiv_2510_16818
