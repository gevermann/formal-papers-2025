module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hamiltonian Liouville Advection and Trajectorial Averaging

This module formalizes the Hamiltonian Liouville advection operator `T`, its skew-symmetry on
domains, its closed distributional nullspace `L^2(Ω_b) ∩ ker T`, the orthogonal Hilbert
projection `P` (trajectorial averaging operator), and the Hilbert-expansion derivation and weak
variational equivalence of the averaged kinetic equation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20210.PhasePoint`, `liouvilleAdvection`: Hamiltonian Liouville advection
  operator `T g(k, x) = ∇_k H · ∇_x g - ∇_x H · ∇_k g`.
* `Papers.arxiv_2505_20210.liouvilleAdvection_integral_skew`, `liouvilleAdvection_box1d_skew`:
  skew-symmetry of `T` for compactly supported perturbations and on 1D+1D boxes with constant
  boundary Hamiltonian `H ≡ H_b`.
* `Papers.arxiv_2505_20210.AdvectionTestFun`, `advectionKerL2`, `trajAvgProj`: smooth
  compactly supported test functions, closed distributional nullspace `L^2(Ω_b) ∩ ker T`, and
  orthogonal Hilbert projection `P`.
* `Papers.arxiv_2505_20210.hilbert_expansion_averaged_eq`, `averaged_eq_iff_weak_form`:
  derivation of `∂_t N_0 = P(Γ N_0)` from the `O(ε^0)` Hilbert expansion balance and equivalence
  with its weak variational formulation.

## Source correspondence

* `arXiv:2505.20210v1`, Section 3.1 (lines 158–235): Liouville-reaction equation, advection
  operator `T`, Hilbert expansion, orthogonal projection `P` onto `L^2(Ω_b) ∩ ker T`, averaged
  equation `∂_t N_0 = P(Γ N_0)`, and weak averaged formulation.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient ENNReal

namespace Papers.arxiv_2505_20210

/-- Phase-space point `(k, x)` in `(ℝ^d)_k × (ℝ^d)_x`. -/
abbrev PhasePoint (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Hamiltonian Liouville advection operator `T g(k, x) = ∇_k H · ∇_x g - ∇_x H · ∇_k g` on
`(ℝ^d)_k × (ℝ^d)_x`. -/
noncomputable def liouvilleAdvection {d : ℕ} (H g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  inner ℝ (gradient (fun k ↦ H (k, z.2)) z.1) (gradient (fun x ↦ g (z.1, x)) z.2) -
    inner ℝ (gradient (fun x ↦ H (z.1, x)) z.2) (gradient (fun k ↦ g (k, z.2)) z.1)

theorem liouvilleAdvection_def {d : ℕ} (H g : PhasePoint d → ℝ) (z : PhasePoint d) :
    liouvilleAdvection H g z =
      inner ℝ (gradient (fun k ↦ H (k, z.2)) z.1) (gradient (fun x ↦ g (z.1, x)) z.2) -
        inner ℝ (gradient (fun x ↦ H (z.1, x)) z.2) (gradient (fun k ↦ g (k, z.2)) z.1) := by rfl

@[simp]
theorem liouvilleAdvection_self {d : ℕ} (H : PhasePoint d → ℝ) (z : PhasePoint d) :
    liouvilleAdvection H H z = 0 := by
  unfold liouvilleAdvection
  rw [real_inner_comm]
  ring

@[simp]
theorem liouvilleAdvection_const {d : ℕ} (H : PhasePoint d → ℝ) (c : ℝ) (z : PhasePoint d) :
    liouvilleAdvection H (fun _ ↦ c) z = 0 := by
  have hk : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z.1 = 0 := by simp [gradient]
  have hx : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z.2 = 0 := by simp [gradient]
  simp [liouvilleAdvection, hk, hx]

theorem liouvilleAdvection_skew {d : ℕ} (H g : PhasePoint d → ℝ) (z : PhasePoint d) :
    liouvilleAdvection H g z = -liouvilleAdvection g H z := by
  unfold liouvilleAdvection
  rw [real_inner_comm (gradient (fun k ↦ H (k, z.2)) z.1),
    real_inner_comm (gradient (fun x ↦ H (z.1, x)) z.2)]
  ring

private theorem fderiv_fst_slice {d : ℕ} {G : PhasePoint d → ℝ} {z : PhasePoint d}
    (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ (fun k ↦ G (k, z.2)) z.1 =
      (fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) :=
  (hG.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).fderiv

private theorem fderiv_snd_slice {d : ℕ} {G : PhasePoint d → ℝ} {z : PhasePoint d}
    (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ (fun x ↦ G (z.1, x)) z.2 =
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) :=
  (hG.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv

/-- Coordinate expansion of `liouvilleAdvection` along the standard orthonormal basis of `ℝ^d`. -/
theorem liouvilleAdvection_eq_sum {d : ℕ} {H g : PhasePoint d → ℝ} {z : PhasePoint d}
    (hH : DifferentiableAt ℝ H z) (hg : DifferentiableAt ℝ g z) :
    liouvilleAdvection H g z =
      ∑ i : Fin d,
        (fderiv ℝ H z (EuclideanSpace.single i 1, 0) *
            fderiv ℝ g z (0, EuclideanSpace.single i 1) -
          fderiv ℝ H z (0, EuclideanSpace.single i 1) *
            fderiv ℝ g z (EuclideanSpace.single i 1, 0)) := by
  have hinner_eq : ∀ u v : EuclideanSpace ℝ (Fin d),
      inner ℝ u v = ∑ i : Fin d, inner ℝ u (EuclideanSpace.single i 1) *
        inner ℝ v (EuclideanSpace.single i 1) := by
    intro u v
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.inner_single_right, mul_comm]
  rw [liouvilleAdvection, hinner_eq, hinner_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [inner_gradient_left, fderiv_fst_slice hH, fderiv_snd_slice hH,
    fderiv_fst_slice hg, fderiv_snd_slice hg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]

/-- Continuity of `liouvilleAdvection H g` when `H` and `g` are `C¹`. -/
theorem continuous_liouvilleAdvection {d : ℕ} {H g : PhasePoint d → ℝ}
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) :
    Continuous (liouvilleAdvection H g) := by
  have h01 : (0 + 1 : WithTop ℕ∞) ≤ 1 := by norm_num
  have hHf := (hH.fderiv_right h01).continuous
  have hgf := (hg.fderiv_right h01).continuous
  have heq : liouvilleAdvection H g = fun z ↦ ∑ i : Fin d,
      (fderiv ℝ H z (EuclideanSpace.single i 1, 0) *
          fderiv ℝ g z (0, EuclideanSpace.single i 1) -
        fderiv ℝ H z (0, EuclideanSpace.single i 1) *
          fderiv ℝ g z (EuclideanSpace.single i 1, 0)) :=
    funext fun z ↦ liouvilleAdvection_eq_sum (hH.differentiable one_ne_zero z)
      (hg.differentiable one_ne_zero z)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((hHf.clm_apply continuous_const).mul (hgf.clm_apply continuous_const)).sub
    ((hHf.clm_apply continuous_const).mul (hgf.clm_apply continuous_const))

/-- Support containment for `liouvilleAdvection H g`: it vanishes outside `tsupport g`. -/
theorem tsupport_liouvilleAdvection_subset {d : ℕ} (H g : PhasePoint d → ℝ) :
    tsupport (liouvilleAdvection H g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport g)
  by_contra hnot
  have hev : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hevk : (fun k ↦ g (k, z.2)) =ᶠ[𝓝 z.1] 0 :=
    hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hevx : (fun x ↦ g (z.1, x)) =ᶠ[𝓝 z.2] 0 :=
    hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hk : gradient (fun k ↦ g (k, z.2)) z.1 = 0 := by
    simp [gradient, hevk.fderiv_eq]
  have hx : gradient (fun x ↦ g (z.1, x)) z.2 = 0 := by
    simp [gradient, hevx.fderiv_eq]
  exact hz (by simp [liouvilleAdvection, hk, hx])

theorem hasCompactSupport_liouvilleAdvection {d : ℕ} (H : PhasePoint d → ℝ)
    {g : PhasePoint d → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (liouvilleAdvection H g) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_liouvilleAdvection_subset H g)

private theorem integral_fderiv_apply_eq_zero_of_hasCompactSupport {d : ℕ}
    {F : PhasePoint d → ℝ} (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    (v : PhasePoint d) :
    ∫ z : PhasePoint d, fderiv ℝ F z v = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨C, hlip⟩ := hF.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  have h1 := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure (PhasePoint d)))
    (LipschitzWith.const (1 : ℝ)) hlip hsupp (-v)
  have hline_const : ∀ x : PhasePoint d, lineDeriv ℝ (fun _ ↦ (1 : ℝ)) x (-v) = 0 := fun x ↦
    ((hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt (-v)).lineDeriv
  simp only [hline_const, zero_mul, integral_zero, neg_neg, mul_one] at h1
  have heq : (fun z : PhasePoint d ↦ fderiv ℝ F z v) = fun z : PhasePoint d ↦ lineDeriv ℝ F z v :=
    funext fun z ↦ ((hF.differentiable one_ne_zero z).lineDeriv_eq_fderiv).symm
  rw [heq, ← h1]

/-- Skew-symmetry of `liouvilleAdvection H` on a domain `Ω_b ⊆ ℝ^d × ℝ^d` whenever `H` is `C²`,
`u` and `v` are `C¹`, and `tsupport (u * v)` is a compact subset of `Ω_b`. -/
theorem liouvilleAdvection_integral_skew {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H u v : PhasePoint d → ℝ} (hH : ContDiff ℝ 2 H) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport (fun z ↦ u z * v z))
    (hsub : tsupport (fun z ↦ u z * v z) ⊆ Ω_b) :
    (∫ z in Ω_b, liouvilleAdvection H u z * v z) =
      -(∫ z in Ω_b, u z * liouvilleAdvection H v z) := by
  have h11 : (1 + 1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hmin2 : minSmoothness ℝ 2 ≤ 2 := by simp
  have hH_cd1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hH_diff : Differentiable ℝ H := hH.differentiable two_ne_zero
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hv_diff : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hHf_cd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right h11
  have hcompl : ∀ (a b : PhasePoint d → ℝ), Continuous b →
      (∀ w, a w * b w = u w * v w) → ∀ z, z ∉ Ω_b → liouvilleAdvection H a z * b z = 0 := by
    intro a b hb hab z hz
    have hnot : z ∉ tsupport (fun w ↦ u w * v w) := fun hmem ↦ hz (hsub hmem)
    by_cases hbz : b z = 0
    · simp [hbz]
    · have hev_uv : (fun w ↦ u w * v w) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hev_b_ne : ∀ᶠ w in 𝓝 z, b w ≠ 0 := hb.continuousAt.eventually_ne hbz
      have hev_a : a =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev_uv, hev_b_ne] with w hw hwb
        rw [← hab w] at hw
        exact (mul_eq_zero.mp hw).resolve_right hwb
      have hza : z ∉ tsupport a := notMem_tsupport_iff_eventuallyEq.mpr hev_a
      rw [image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ hza (tsupport_liouvilleAdvection_subset H a hmem)), zero_mul]
  have hA_compl : ∀ z, z ∉ Ω_b → liouvilleAdvection H u z * v z = 0 :=
    hcompl u v hv.continuous (fun _ ↦ rfl)
  have hB_compl : ∀ z, z ∉ Ω_b → u z * liouvilleAdvection H v z = 0 := by
    intro z hz
    rw [mul_comm]
    exact hcompl v u hu.continuous (fun w ↦ mul_comm (v w) (u w)) z hz
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hA_compl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hB_compl]
  have hsupp_gen : ∀ (a b : PhasePoint d → ℝ), Continuous b → (∀ w, a w * b w = u w * v w) →
      HasCompactSupport (fun z ↦ liouvilleAdvection H a z * b z) := by
    intro a b hb hab
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun z hz ↦ ?_
    by_contra hnot
    apply hz
    by_cases hbz : b z = 0
    · simp [hbz]
    · have hev_uv : (fun w ↦ u w * v w) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hev_b_ne : ∀ᶠ w in 𝓝 z, b w ≠ 0 := hb.continuousAt.eventually_ne hbz
      have hev_a : a =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev_uv, hev_b_ne] with w hw hwb
        rw [← hab w] at hw
        exact (mul_eq_zero.mp hw).resolve_right hwb
      have hza : z ∉ tsupport a := notMem_tsupport_iff_eventuallyEq.mpr hev_a
      change liouvilleAdvection H a z * b z = 0
      rw [image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ hza (tsupport_liouvilleAdvection_subset H a hmem)), zero_mul]
  have hA_supp := hsupp_gen u v hv.continuous (fun _ ↦ rfl)
  have hB_supp : HasCompactSupport (fun z ↦ u z * liouvilleAdvection H v z) := by
    simpa [mul_comm] using hsupp_gen v u hu.continuous (fun w ↦ mul_comm (v w) (u w))
  have hA_int : Integrable (fun z ↦ liouvilleAdvection H u z * v z) volume :=
    ((continuous_liouvilleAdvection hH_cd1 hu).mul hv.continuous).integrable_of_hasCompactSupport
      hA_supp
  have hB_int : Integrable (fun z ↦ u z * liouvilleAdvection H v z) volume :=
    (hu.continuous.mul (continuous_liouvilleAdvection hH_cd1 hv)).integrable_of_hasCompactSupport
      hB_supp
  have hsum_zero : (∫ z, liouvilleAdvection H u z * v z) +
      (∫ z, u z * liouvilleAdvection H v z) = 0 := by
    rw [← integral_add hA_int hB_int]
    let ek : Fin d → PhasePoint d := fun i ↦ (EuclideanSpace.single i 1, 0)
    let ex : Fin d → PhasePoint d := fun i ↦ (0, EuclideanSpace.single i 1)
    let Pk : Fin d → PhasePoint d → ℝ := fun i z ↦ (u z * v z) * fderiv ℝ H z (ek i)
    let Px : Fin d → PhasePoint d → ℝ := fun i z ↦ (u z * v z) * fderiv ℝ H z (ex i)
    have hpt : ∀ z, liouvilleAdvection H u z * v z + u z * liouvilleAdvection H v z =
        ∑ i : Fin d, (fderiv ℝ (Pk i) z (ex i) - fderiv ℝ (Px i) z (ek i)) := by
      intro z
      rw [liouvilleAdvection_eq_sum (hH_diff z) (hu_diff z),
        liouvilleAdvection_eq_sum (hH_diff z) (hv_diff z),
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsymm : fderiv ℝ (fderiv ℝ H) z (ex i) (ek i) =
          fderiv ℝ (fderiv ℝ H) z (ek i) (ex i) :=
        (hH.contDiffAt.isSymmSndFDerivAt hmin2).eq (ex i) (ek i)
      have hf2 : DifferentiableAt ℝ (fderiv ℝ H) z := hHf_cd.differentiable one_ne_zero z
      have hHk : HasFDerivAt (fun w ↦ fderiv ℝ H w (ek i))
          ((fderiv ℝ (fderiv ℝ H) z).flip (ek i)) z := by
        simpa using hf2.hasFDerivAt.clm_apply (hasFDerivAt_const (ek i) z)
      have hHx : HasFDerivAt (fun w ↦ fderiv ℝ H w (ex i))
          ((fderiv ℝ (fderiv ℝ H) z).flip (ex i)) z := by
        simpa using hf2.hasFDerivAt.clm_apply (hasFDerivAt_const (ex i) z)
      have huv : HasFDerivAt (fun w ↦ u w * v w)
          (u z • fderiv ℝ v z + v z • fderiv ℝ u z) z :=
        (hu_diff z).hasFDerivAt.mul (hv_diff z).hasFDerivAt
      have hPk_fd : fderiv ℝ (Pk i) z =
          (u z * v z) • (fderiv ℝ (fderiv ℝ H) z).flip (ek i) +
            fderiv ℝ H z (ek i) • (u z • fderiv ℝ v z + v z • fderiv ℝ u z) :=
        (huv.mul hHk).fderiv
      have hPx_fd : fderiv ℝ (Px i) z =
          (u z * v z) • (fderiv ℝ (fderiv ℝ H) z).flip (ex i) +
            fderiv ℝ H z (ex i) • (u z • fderiv ℝ v z + v z • fderiv ℝ u z) :=
        (huv.mul hHx).fderiv
      rw [hPk_fd, hPx_fd]
      simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, ek, ex, hsymm]
      ring
    simp_rw [hpt]
    have h01 : (0 + 1 : WithTop ℕ∞) ≤ 1 := by norm_num
    have hint_k : ∀ i : Fin d, Integrable (fun z ↦ fderiv ℝ (Pk i) z (ex i)) volume := fun i ↦
      ((((hu.mul hv).mul (hHf_cd.clm_apply contDiff_const)).fderiv_right h01).continuous.clm_apply
        continuous_const).integrable_of_hasCompactSupport
          ((hsupp.mul_right).fderiv_apply ℝ (ex i))
    have hint_x : ∀ i : Fin d, Integrable (fun z ↦ fderiv ℝ (Px i) z (ek i)) volume := fun i ↦
      ((((hu.mul hv).mul (hHf_cd.clm_apply contDiff_const)).fderiv_right h01).continuous.clm_apply
        continuous_const).integrable_of_hasCompactSupport
          ((hsupp.mul_right).fderiv_apply ℝ (ek i))
    have hsum_eq : (∫ a : PhasePoint d, ∑ i : Fin d,
        (fderiv ℝ (Pk i) a (ex i) - fderiv ℝ (Px i) a (ek i))) =
        ∑ i : Fin d, ∫ a : PhasePoint d, (fderiv ℝ (Pk i) a (ex i) - fderiv ℝ (Px i) a (ek i)) :=
      integral_finsetSum Finset.univ (fun i _ ↦ (hint_k i).sub (hint_x i))
    rw [hsum_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_sub (hint_k i) (hint_x i),
      integral_fderiv_apply_eq_zero_of_hasCompactSupport
        ((hu.mul hv).mul (hHf_cd.clm_apply contDiff_const)) hsupp.mul_right (ex i),
      integral_fderiv_apply_eq_zero_of_hasCompactSupport
        ((hu.mul hv).mul (hHf_cd.clm_apply contDiff_const)) hsupp.mul_right (ek i),
      sub_self]
  linarith

private theorem hasDerivAt_fst2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {k x : ℝ} (hG : DifferentiableAt ℝ G (k, x)) :
    HasDerivAt (fun k' ↦ G (k', x)) (fderiv ℝ G (k, x) (1, 0)) k :=
  hG.hasFDerivAt.comp_hasDerivAt k (HasDerivAt.prodMk (hasDerivAt_id k) (hasDerivAt_const k x))

private theorem hasDerivAt_snd2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {k x : ℝ} (hG : DifferentiableAt ℝ G (k, x)) :
    HasDerivAt (fun x' ↦ G (k, x')) (fderiv ℝ G (k, x) (0, 1)) x :=
  hG.hasFDerivAt.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_const x k) (hasDerivAt_id x))

private theorem hasDerivAt_clm_fst2 {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {T : ℝ × ℝ → E' →L[ℝ] F'} {k x : ℝ} (hT : DifferentiableAt ℝ T (k, x)) (v : E') :
    HasDerivAt (fun k' ↦ T (k', x) v) (fderiv ℝ T (k, x) (1, 0) v) k := by
  simpa using (hasDerivAt_fst2 hT).clm_apply (hasDerivAt_const k v)

private theorem hasDerivAt_clm_snd2 {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {T : ℝ × ℝ → E' →L[ℝ] F'} {k x : ℝ} (hT : DifferentiableAt ℝ T (k, x)) (v : E') :
    HasDerivAt (fun x' ↦ T (k, x') v) (fderiv ℝ T (k, x) (0, 1) v) x := by
  simpa using (hasDerivAt_snd2 hT).clm_apply (hasDerivAt_const x v)

/-- Skew-symmetry of 1D+1D Hamiltonian advection on `[k₁, k₂] × [x₁, x₂]` when `H` is `C²` and
constant on the boundary `∂([k₁, k₂] × [x₁, x₂])` (`H ≡ H_b` on `∂Ω_b`), requiring no boundary
condition on the `C¹` functions `u` and `v`. -/
theorem liouvilleAdvection_box1d_skew {H u v : ℝ × ℝ → ℝ}
    {k₁ k₂ x₁ x₂ H_b : ℝ} (hH : ContDiff ℝ 2 H) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hH_x : ∀ k ∈ Set.uIcc k₁ k₂, H (k, x₁) = H_b ∧ H (k, x₂) = H_b)
    (hH_k : ∀ x ∈ Set.uIcc x₁ x₂, H (k₁, x) = H_b ∧ H (k₂, x) = H_b) :
    (∫ x in x₁..x₂, ∫ k in k₁..k₂,
        u (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ v (k, x')) x -
          deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ v (k', x)) k)) =
      -(∫ x in x₁..x₂, ∫ k in k₁..k₂,
          v (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ u (k, x')) x -
            deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ u (k', x)) k)) := by
  rcases eq_or_ne k₁ k₂ with rfl | hk_ne
  · simp
  rcases eq_or_ne x₁ x₂ with rfl | hx_ne
  · simp
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  have h11 : (1 + 1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have h01 : (0 + 1 : WithTop ℕ∞) ≤ 1 := by norm_num
  have hmin2 : minSmoothness ℝ 2 ≤ 2 := by simp
  have hH_diff : Differentiable ℝ H := hH.differentiable two_ne_zero
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hv_diff : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hHf_cd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right h11
  have hHk_cd : ContDiff ℝ 1 (fun p ↦ fderiv ℝ H p e1) := hHf_cd.clm_apply contDiff_const
  have hHx_cd : ContDiff ℝ 1 (fun p ↦ fderiv ℝ H p e2) := hHf_cd.clm_apply contDiff_const
  let P : ℝ × ℝ → ℝ := fun p ↦ u p * v p * fderiv ℝ H p e1
  let Q : ℝ × ℝ → ℝ := fun p ↦ u p * v p * fderiv ℝ H p e2
  have hP_cd : ContDiff ℝ 1 P := (hu.mul hv).mul hHk_cd
  have hQ_cd : ContDiff ℝ 1 Q := (hu.mul hv).mul hHx_cd
  have hP_diff : Differentiable ℝ P := hP_cd.differentiable one_ne_zero
  have hQ_diff : Differentiable ℝ Q := hQ_cd.differentiable one_ne_zero
  have hHk_bdry : ∀ k ∈ Set.uIcc k₁ k₂,
      fderiv ℝ H (k, x₁) e1 = 0 ∧ fderiv ℝ H (k, x₂) e1 = 0 := by
    intro k hk
    have hud : UniqueDiffWithinAt ℝ (Set.uIcc k₁ k₂) k :=
      uniqueDiffOn_Icc (min_lt_max.mpr hk_ne) k hk
    have hd1 : HasDerivWithinAt (fun k' ↦ H (k', x₁)) (fderiv ℝ H (k, x₁) e1)
        (Set.uIcc k₁ k₂) k := (hasDerivAt_fst2 (hH_diff (k, x₁))).hasDerivWithinAt
    have hc1 := (hasDerivWithinAt_const k (Set.uIcc k₁ k₂) H_b).congr
      (fun k' hk' ↦ (hH_x k' hk').1) (hH_x k hk).1
    have hd2 : HasDerivWithinAt (fun k' ↦ H (k', x₂)) (fderiv ℝ H (k, x₂) e1)
        (Set.uIcc k₁ k₂) k := (hasDerivAt_fst2 (hH_diff (k, x₂))).hasDerivWithinAt
    have hc2 := (hasDerivWithinAt_const k (Set.uIcc k₁ k₂) H_b).congr
      (fun k' hk' ↦ (hH_x k' hk').2) (hH_x k hk).2
    exact ⟨hud.eq_deriv _ hd1 hc1, hud.eq_deriv _ hd2 hc2⟩
  have hHx_bdry : ∀ x ∈ Set.uIcc x₁ x₂,
      fderiv ℝ H (k₁, x) e2 = 0 ∧ fderiv ℝ H (k₂, x) e2 = 0 := by
    intro x hx
    have hud : UniqueDiffWithinAt ℝ (Set.uIcc x₁ x₂) x :=
      uniqueDiffOn_Icc (min_lt_max.mpr hx_ne) x hx
    have hd1 : HasDerivWithinAt (fun x' ↦ H (k₁, x')) (fderiv ℝ H (k₁, x) e2)
        (Set.uIcc x₁ x₂) x := (hasDerivAt_snd2 (hH_diff (k₁, x))).hasDerivWithinAt
    have hc1 := (hasDerivWithinAt_const x (Set.uIcc x₁ x₂) H_b).congr
      (fun x' hx' ↦ (hH_k x' hx').1) (hH_k x hx).1
    have hd2 : HasDerivWithinAt (fun x' ↦ H (k₂, x')) (fderiv ℝ H (k₂, x) e2)
        (Set.uIcc x₁ x₂) x := (hasDerivAt_snd2 (hH_diff (k₂, x))).hasDerivWithinAt
    have hc2 := (hasDerivWithinAt_const x (Set.uIcc x₁ x₂) H_b).congr
      (fun x' hx' ↦ (hH_k x' hx').2) (hH_k x hx).2
    exact ⟨hud.eq_deriv _ hd1 hc1, hud.eq_deriv _ hd2 hc2⟩
  have hpt : ∀ k x,
      u (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ v (k, x')) x -
          deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ v (k', x)) k) +
        v (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ u (k, x')) x -
          deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ u (k', x)) k) =
        deriv (fun x' ↦ P (k, x')) x - deriv (fun k' ↦ Q (k', x)) k := by
    intro k x
    have hsymm : fderiv ℝ (fderiv ℝ H) (k, x) e2 e1 = fderiv ℝ (fderiv ℝ H) (k, x) e1 e2 :=
      (hH.contDiffAt.isSymmSndFDerivAt hmin2).eq e2 e1
    have hf2 : DifferentiableAt ℝ (fderiv ℝ H) (k, x) := hHf_cd.differentiable one_ne_zero (k, x)
    have hdHk_x := hasDerivAt_clm_snd2 hf2 e1
    have hdHx_k := hasDerivAt_clm_fst2 hf2 e2
    have hdu_x := hasDerivAt_snd2 (hu_diff (k, x))
    have hdv_x := hasDerivAt_snd2 (hv_diff (k, x))
    have hdu_k := hasDerivAt_fst2 (hu_diff (k, x))
    have hdv_k := hasDerivAt_fst2 (hv_diff (k, x))
    have hdP : deriv (fun x' ↦ P (k, x')) x =
        ((fderiv ℝ u (k, x) e2 * v (k, x) + u (k, x) * fderiv ℝ v (k, x) e2) *
          fderiv ℝ H (k, x) e1 + u (k, x) * v (k, x) * fderiv ℝ (fderiv ℝ H) (k, x) e2 e1) :=
      ((hdu_x.mul hdv_x).mul hdHk_x).deriv
    have hdQ : deriv (fun k' ↦ Q (k', x)) k =
        ((fderiv ℝ u (k, x) e1 * v (k, x) + u (k, x) * fderiv ℝ v (k, x) e1) *
          fderiv ℝ H (k, x) e2 + u (k, x) * v (k, x) * fderiv ℝ (fderiv ℝ H) (k, x) e1 e2) :=
      ((hdu_k.mul hdv_k).mul hdHx_k).deriv
    rw [(hasDerivAt_fst2 (hH_diff (k, x))).deriv,
      (hasDerivAt_snd2 (hH_diff (k, x))).deriv,
      hdu_k.deriv, hdu_x.deriv, hdv_k.deriv, hdv_x.deriv, hdP, hdQ, hsymm]
    change u (k, x) * (fderiv ℝ H (k, x) e1 * fderiv ℝ v (k, x) e2 -
        fderiv ℝ H (k, x) e2 * fderiv ℝ v (k, x) e1) +
      v (k, x) * (fderiv ℝ H (k, x) e1 * fderiv ℝ u (k, x) e2 -
        fderiv ℝ H (k, x) e2 * fderiv ℝ u (k, x) e1) = _
    ring
  have hPx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ P (p.1, x')) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ P (p.1, x')) p.2) = fun p ↦ fderiv ℝ P p e2 :=
      funext fun ⟨k, x⟩ ↦ (hasDerivAt_snd2 (hP_diff (k, x))).deriv
    rw [heq]
    exact ((hP_cd.fderiv_right h01).continuous).clm_apply continuous_const
  have hQk_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun k' ↦ Q (k', p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun k' ↦ Q (k', p.2)) p.1) = fun p ↦ fderiv ℝ Q p e1 :=
      funext fun ⟨k, x⟩ ↦ (hasDerivAt_fst2 (hQ_diff (k, x))).deriv
    rw [heq]
    exact ((hQ_cd.fderiv_right h01).continuous).clm_apply continuous_const
  have hTerm_cont : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → Continuous (fun p : ℝ × ℝ ↦
      deriv (fun k' ↦ H (k', p.2)) p.1 * deriv (fun x' ↦ g (p.1, x')) p.2 -
        deriv (fun x' ↦ H (p.1, x')) p.2 * deriv (fun k' ↦ g (k', p.2)) p.1) := by
    intro g hg
    have hg_diff := hg.differentiable one_ne_zero
    have heq : (fun p : ℝ × ℝ ↦
        deriv (fun k' ↦ H (k', p.2)) p.1 * deriv (fun x' ↦ g (p.1, x')) p.2 -
          deriv (fun x' ↦ H (p.1, x')) p.2 * deriv (fun k' ↦ g (k', p.2)) p.1) =
        fun p ↦ fderiv ℝ H p e1 * fderiv ℝ g p e2 - fderiv ℝ H p e2 * fderiv ℝ g p e1 := by
      ext ⟨k, x⟩
      rw [(hasDerivAt_fst2 (hH_diff (k, x))).deriv,
        (hasDerivAt_snd2 (hH_diff (k, x))).deriv,
        (hasDerivAt_fst2 (hg_diff (k, x))).deriv,
        (hasDerivAt_snd2 (hg_diff (k, x))).deriv]
    rw [heq]
    have cg1 := ((hg.fderiv_right h01).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e2)
    have cg2 := ((hg.fderiv_right h01).continuous).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ e1)
    exact (hHk_cd.continuous.mul cg1).sub (hHx_cd.continuous.mul cg2)
  have hA_cont := hu.continuous.mul (hTerm_cont v hv)
  have hB_cont := hv.continuous.mul (hTerm_cont u hu)
  have hint_Q : ∀ x ∈ Set.uIcc x₁ x₂, ∫ k in k₁..k₂, deriv (fun k' ↦ Q (k', x)) k = 0 := by
    intro x hx
    have hhd : ∀ k ∈ Set.uIcc k₁ k₂,
        HasDerivAt (fun k' ↦ Q (k', x)) (deriv (fun k' ↦ Q (k', x)) k) k :=
      fun k _ ↦ (hasDerivAt_fst2 (hQ_diff (k, x))).differentiableAt.hasDerivAt
    have hint : IntervalIntegrable (fun k ↦ deriv (fun k' ↦ Q (k', x)) k) volume k₁ k₂ :=
      (hQk_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable k₁ k₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    obtain ⟨h1, h2⟩ := hHx_bdry x hx
    dsimp [Q]
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  have hint_P : ∀ k ∈ Set.uIcc k₁ k₂, ∫ x in x₁..x₂, deriv (fun x' ↦ P (k, x')) x = 0 := by
    intro k hk
    have hhd : ∀ x ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun x' ↦ P (k, x')) (deriv (fun x' ↦ P (k, x')) x) x :=
      fun x _ ↦ (hasDerivAt_snd2 (hP_diff (k, x))).differentiableAt.hasDerivAt
    have hint : IntervalIntegrable (fun x ↦ deriv (fun x' ↦ P (k, x')) x) volume x₁ x₂ :=
      (hPx_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x₁ x₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint]
    obtain ⟨h1, h2⟩ := hHk_bdry k hk
    dsimp [P]
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  have hsum_zero :
      (∫ x in x₁..x₂, ∫ k in k₁..k₂,
          u (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ v (k, x')) x -
            deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ v (k', x)) k)) +
        (∫ x in x₁..x₂, ∫ k in k₁..k₂,
          v (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ u (k, x')) x -
            deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ u (k', x)) k)) = 0 := by
    let F_A : ℝ → ℝ → ℝ := fun x k ↦
      u (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ v (k, x')) x -
        deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ v (k', x)) k)
    let F_B : ℝ → ℝ → ℝ := fun x k ↦
      v (k, x) * (deriv (fun k' ↦ H (k', x)) k * deriv (fun x' ↦ u (k, x')) x -
        deriv (fun x' ↦ H (k, x')) x * deriv (fun k' ↦ u (k', x)) k)
    have hFA_cont : Continuous (Function.uncurry F_A) :=
      hA_cont.comp (continuous_snd.prodMk continuous_fst)
    have hFB_cont : Continuous (Function.uncurry F_B) :=
      hB_cont.comp (continuous_snd.prodMk continuous_fst)
    have hIA := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) hFA_cont k₁ k₂
    have hIB := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) hFB_cont k₁ k₂
    rw [← intervalIntegral.integral_add (hIA.intervalIntegrable x₁ x₂)
      (hIB.intervalIntegrable x₁ x₂)]
    have hcongr_x : ∀ x ∈ Set.uIcc x₁ x₂,
        (∫ k in k₁..k₂, F_A x k) + (∫ k in k₁..k₂, F_B x k) =
          ∫ k in k₁..k₂, deriv (fun x' ↦ P (k, x')) x := by
      intro x hx
      have hiA : IntervalIntegrable (F_A x) volume k₁ k₂ :=
        (hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable k₁ k₂
      have hiB : IntervalIntegrable (F_B x) volume k₁ k₂ :=
        (hB_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable k₁ k₂
      rw [← intervalIntegral.integral_add hiA hiB]
      have h1 : (fun k ↦ F_A x k + F_B x k) =
          fun k ↦ deriv (fun x' ↦ P (k, x')) x - deriv (fun k' ↦ Q (k', x)) k :=
        funext fun k ↦ hpt k x
      rw [h1]
      have hintP : IntervalIntegrable (fun k ↦ deriv (fun x' ↦ P (k, x')) x) volume k₁ k₂ :=
        (hPx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable k₁ k₂
      have hintQ : IntervalIntegrable (fun k ↦ deriv (fun k' ↦ Q (k', x)) k) volume k₁ k₂ :=
        (hQk_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable k₁ k₂
      rw [intervalIntegral.integral_sub hintP hintQ, hint_Q x hx, sub_zero]
    rw [intervalIntegral.integral_congr hcongr_x]
    have hswap : (∫ x in x₁..x₂, ∫ k in k₁..k₂, deriv (fun x' ↦ P (k, x')) x) =
        ∫ k in k₁..k₂, ∫ x in x₁..x₂, deriv (fun x' ↦ P (k, x')) x := by
      apply intervalIntegral_intervalIntegral_swap
      exact (hPx_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)
        |>.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [hswap, intervalIntegral.integral_congr hint_P, intervalIntegral.integral_zero]
  linarith

/-- Smooth (`C²`) compactly supported test functions on `ℝ^d × ℝ^d` supported inside `Ω_b`. -/
structure AdvectionTestFun {d : ℕ} (Ω_b : Set (PhasePoint d)) where
  /-- Underlying test function `(k, x) ↦ ψ(k, x)`. -/
  toFun : PhasePoint d → ℝ
  /-- Twice continuous differentiability of `ψ`. -/
  contDiff : ContDiff ℝ 2 toFun
  /-- Compact topological support of `ψ`. -/
  hasCompactSupport : HasCompactSupport toFun
  /-- Topological support contained inside `Ω_b`. -/
  tsupport_subset : tsupport toFun ⊆ Ω_b

instance {d : ℕ} {Ω_b : Set (PhasePoint d)} : CoeFun (AdvectionTestFun Ω_b)
    (fun _ ↦ PhasePoint d → ℝ) := ⟨AdvectionTestFun.toFun⟩

/-- For any `C¹` Hamiltonian `H` and test function `ψ`, `liouvilleAdvection H ψ` belongs to
`L²(Ω_b)`. -/
theorem memLp_liouvilleAdvection_testFun {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H) (ψ : AdvectionTestFun Ω_b) :
    MemLp (liouvilleAdvection H ψ) 2 (volume.restrict Ω_b) := by
  have hcont : Continuous (liouvilleAdvection H ψ) :=
    continuous_liouvilleAdvection hH (ψ.contDiff.of_le (by norm_num))
  have hsupp : HasCompactSupport (liouvilleAdvection H ψ) :=
    hasCompactSupport_liouvilleAdvection H ψ.hasCompactSupport
  exact (hcont.memLp_of_hasCompactSupport (μ := volume) (p := 2) hsupp).restrict Ω_b

/-- `L²(Ω_b)` vector representing `liouvilleAdvection H ψ` for a smooth compactly supported test
function `ψ`. -/
noncomputable def liouvilleAdvectionTestLp {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H) (ψ : AdvectionTestFun Ω_b) :
    Lp ℝ 2 (volume.restrict Ω_b) :=
  (memLp_liouvilleAdvection_testFun hH ψ).toLp (liouvilleAdvection H ψ)

/-- Closed distributional kernel `L²(Ω_b) ∩ ker T` of the Hamiltonian advection operator `T` in
`L²(Ω_b)`, consisting of all `u ∈ L²(Ω_b)` orthogonal to `T ψ` for every smooth compactly
supported test function `ψ` in `Ω_b`. -/
noncomputable def advectionKerL2 {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict Ω_b)) :=
  ⨅ ψ : AdvectionTestFun Ω_b, LinearMap.ker (innerSL ℝ (liouvilleAdvectionTestLp hH ψ)).toLinearMap

theorem mem_advectionKerL2_iff {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} {hH : ContDiff ℝ 1 H} {u : Lp ℝ 2 (volume.restrict Ω_b)} :
    u ∈ advectionKerL2 Ω_b H hH ↔
      ∀ ψ : AdvectionTestFun Ω_b, inner ℝ u (liouvilleAdvectionTestLp hH ψ) = 0 := by
  simp [advectionKerL2, Submodule.mem_iInf, LinearMap.mem_ker, real_inner_comm]

/-- Topological closedness of `advectionKerL2 Ω_b H hH` in `L²(Ω_b)`. -/
theorem isClosed_advectionKerL2 {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    IsClosed (advectionKerL2 Ω_b H hH : Set (Lp ℝ 2 (volume.restrict Ω_b))) := by
  have heq : (advectionKerL2 Ω_b H hH : Set (Lp ℝ 2 (volume.restrict Ω_b))) =
      ⋂ ψ : AdvectionTestFun Ω_b,
        (LinearMap.ker (innerSL ℝ (liouvilleAdvectionTestLp hH ψ)).toLinearMap :
          Set (Lp ℝ 2 (volume.restrict Ω_b))) := by
    ext u
    simp [advectionKerL2]
  rw [heq]
  exact isClosed_iInter fun ψ ↦ (innerSL ℝ (liouvilleAdvectionTestLp hH ψ)).isClosed_ker

instance completeSpace_advectionKerL2 {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    CompleteSpace (advectionKerL2 Ω_b H hH) :=
  (isClosed_advectionKerL2 Ω_b H hH).completeSpace_coe

instance hasOrthogonalProjection_advectionKerL2 {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    (advectionKerL2 Ω_b H hH).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (advectionKerL2 Ω_b H hH)

/-- Genuine Hilbert orthogonal projection `P : L²(Ω_b) →L[ℝ] L²(Ω_b)` onto the closed advection
nullspace `L²(Ω_b) ∩ ker T` (the trajectorial averaging operator). -/
noncomputable def trajAvgProj {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    Lp ℝ 2 (volume.restrict Ω_b) →L[ℝ] Lp ℝ 2 (volume.restrict Ω_b) :=
  (advectionKerL2 Ω_b H hH).starProjection

theorem trajAvgProj_def {d : ℕ} (Ω_b : Set (PhasePoint d))
    (H : PhasePoint d → ℝ) (hH : ContDiff ℝ 1 H) :
    trajAvgProj Ω_b H hH = (advectionKerL2 Ω_b H hH).starProjection := by rfl

/-- The trajectorial average `P u` lies in `L²(Ω_b) ∩ ker T`. -/
theorem trajAvgProj_mem {d : ℕ} {Ω_b : Set (PhasePoint d)} {H : PhasePoint d → ℝ}
    (hH : ContDiff ℝ 1 H) (u : Lp ℝ 2 (volume.restrict Ω_b)) :
    trajAvgProj Ω_b H hH u ∈ advectionKerL2 Ω_b H hH :=
  Submodule.starProjection_apply_mem (advectionKerL2 Ω_b H hH) u

/-- Orthogonality identity `(P u, η)_{Ω_b} = (u, η)_{Ω_b}` for every `η ∈ L²(Ω_b) ∩ ker T`. -/
theorem inner_trajAvgProj_eq_of_mem {d : ℕ} {Ω_b : Set (PhasePoint d)} {H : PhasePoint d → ℝ}
    (hH : ContDiff ℝ 1 H) (u : Lp ℝ 2 (volume.restrict Ω_b))
    {η : Lp ℝ 2 (volume.restrict Ω_b)} (hη : η ∈ advectionKerL2 Ω_b H hH) :
    inner ℝ (trajAvgProj Ω_b H hH u) η = inner ℝ u η := by
  have hsub : inner ℝ (u - (advectionKerL2 Ω_b H hH).starProjection u) η = 0 :=
    Submodule.starProjection_inner_eq_zero u η hη
  rw [inner_sub_left, sub_eq_zero] at hsub
  exact hsub.symm

/-- Self-adjointness `(P u, v)_{Ω_b} = (u, P v)_{Ω_b}` of the trajectorial averaging operator. -/
theorem inner_trajAvgProj_selfAdjoint {d : ℕ} {Ω_b : Set (PhasePoint d)} {H : PhasePoint d → ℝ}
    (hH : ContDiff ℝ 1 H) (u v : Lp ℝ 2 (volume.restrict Ω_b)) :
    inner ℝ (trajAvgProj Ω_b H hH u) v = inner ℝ u (trajAvgProj Ω_b H hH v) :=
  Submodule.inner_starProjection_left_eq_right (advectionKerL2 Ω_b H hH) u v

/-- Elements of `L²(Ω_b) ∩ ker T` are fixed by `trajAvgProj`: `P N₀ = N₀`. -/
theorem trajAvgProj_eq_self_of_mem {d : ℕ} {Ω_b : Set (PhasePoint d)} {H : PhasePoint d → ℝ}
    (hH : ContDiff ℝ 1 H) {N₀ : Lp ℝ 2 (volume.restrict Ω_b)}
    (hN₀ : N₀ ∈ advectionKerL2 Ω_b H hH) :
    trajAvgProj Ω_b H hH N₀ = N₀ :=
  (Submodule.starProjection_eq_self_iff (K := advectionKerL2 Ω_b H hH)).mpr hN₀

/-- Strong `C¹` elements `u ∈ L²(Ω_b)` satisfying `liouvilleAdvection H u = 0` on `Ω_b` belong to
the distributional nullspace `advectionKerL2` when `H` is `C²`. -/
theorem mem_advectionKerL2_of_liouvilleAdvection_eq_zero {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H u : PhasePoint d → ℝ} (hH : ContDiff ℝ 2 H) (hu : ContDiff ℝ 1 u)
    (hu_lp : MemLp u 2 (volume.restrict Ω_b))
    (hzero : ∀ z ∈ Ω_b, liouvilleAdvection H u z = 0) :
    hu_lp.toLp u ∈ advectionKerL2 Ω_b H (hH.of_le (by norm_num)) := by
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  rw [mem_advectionKerL2_iff]
  intro ψ
  rw [L2.inner_def]
  have hae : ∀ᵐ z ∂volume.restrict Ω_b,
      inner ℝ (hu_lp.toLp u z) (liouvilleAdvectionTestLp hH1 ψ z) =
        u z * liouvilleAdvection H ψ z := by
    filter_upwards [hu_lp.coeFn_toLp, (memLp_liouvilleAdvection_testFun hH1 ψ).coeFn_toLp]
      with z hzu hzψ
    change inner ℝ (hu_lp.toLp u z) ((memLp_liouvilleAdvection_testFun hH1 ψ).toLp _ z) = _
    rw [hzu, hzψ, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  have hsupp_uv : HasCompactSupport (fun z ↦ u z * ψ z) := ψ.hasCompactSupport.mul_left
  have hsub_uv : tsupport (fun z ↦ u z * ψ z) ⊆ Ω_b :=
    (tsupport_mul_subset_right (f := u) (g := ψ)).trans ψ.tsupport_subset
  have hskew := liouvilleAdvection_integral_skew hH hu (ψ.contDiff.of_le (by norm_num))
    hsupp_uv hsub_uv
  have hlhs : ∫ z in Ω_b, liouvilleAdvection H u z * ψ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [hzero z hz, zero_mul]
  linarith

/-- In particular, any `C²` Hamiltonian `H` in `L²(Ω_b)` lies in `advectionKerL2 Ω_b H`. -/
theorem hamiltonian_mem_advectionKerL2 {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 2 H) (hH_lp : MemLp H 2 (volume.restrict Ω_b)) :
    hH_lp.toLp H ∈ advectionKerL2 Ω_b H (hH.of_le (by norm_num)) :=
  mem_advectionKerL2_of_liouvilleAdvection_eq_zero hH (hH.of_le (by norm_num)) hH_lp
    fun z _ ↦ liouvilleAdvection_self H z

/-- Any vector orthogonal to `advectionKerL2 Ω_b H hH` is annihilated by `trajAvgProj`. -/
theorem trajAvgProj_eq_zero_of_inner_eq_zero {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H) {w : Lp ℝ 2 (volume.restrict Ω_b)}
    (hw : ∀ η ∈ advectionKerL2 Ω_b H hH, inner ℝ w η = 0) :
    trajAvgProj Ω_b H hH w = 0 := by
  rw [trajAvgProj, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro η hη
  rw [real_inner_comm]
  exact hw η hη

/-- Annihilation `P(T N₁) = 0` for any smooth compactly supported corrector `N₁` in `Ω_b`:
by definition of the distributional kernel, `T N₁ ⊥ advectionKerL2`. -/
theorem trajAvgProj_liouvilleAdvection_eq_zero {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H) (N₁ : AdvectionTestFun Ω_b) :
    trajAvgProj Ω_b H hH (liouvilleAdvectionTestLp hH N₁) = 0 := by
  refine trajAvgProj_eq_zero_of_inner_eq_zero hH fun η hη ↦ ?_
  rw [real_inner_comm]
  exact mem_advectionKerL2_iff.mp hη N₁

/-- Time-differentiation preserves membership in `advectionKerL2` and commutes with `trajAvgProj`:
if `N₀ s ∈ advectionKerL2` for all `s` and `HasDerivAt N₀ dN₀_t t`, then
`dN₀_t ∈ advectionKerL2` and `P(dN₀_t) = dN₀_t`. -/
theorem hasDerivAt_mem_advectionKerL2 {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H)
    {N₀ : ℝ → Lp ℝ 2 (volume.restrict Ω_b)} {dN₀_t : Lp ℝ 2 (volume.restrict Ω_b)} {t : ℝ}
    (hN₀ : ∀ s, N₀ s ∈ advectionKerL2 Ω_b H hH) (hd : HasDerivAt N₀ dN₀_t t) :
    dN₀_t ∈ advectionKerL2 Ω_b H hH := by
  rw [mem_advectionKerL2_iff]
  intro ψ
  let L := innerSL ℝ (liouvilleAdvectionTestLp hH ψ)
  have hL_deriv : HasDerivAt (fun s ↦ L (N₀ s)) (L dN₀_t) t := L.hasFDerivAt.comp_hasDerivAt t hd
  have hL_zero : (fun s ↦ L (N₀ s)) = fun _ ↦ (0 : ℝ) := by
    ext s
    change inner ℝ (liouvilleAdvectionTestLp hH ψ) (N₀ s) = 0
    rw [real_inner_comm]
    exact mem_advectionKerL2_iff.mp (hN₀ s) ψ
  have h0_deriv : HasDerivAt (fun s ↦ L (N₀ s)) 0 t := by
    rw [hL_zero]
    exact hasDerivAt_const t 0
  have heq : L dN₀_t = 0 := hL_deriv.unique h0_deriv
  simpa [L, real_inner_comm] using heq

/-- Hilbert-expansion derivation of the trajectorial-averaged equation `∂_t N₀ = P(Γ N₀)` from the
leading-order constraint `N₀(s) ∈ L²(Ω_b) ∩ ker T` and the `O(ε⁰)` balance
`∂_t N₀ + T N₁ = Γ N₀` where `T N₁ ⊥ (L²(Ω_b) ∩ ker T)` (for instance, `N₁ ∈ C_c²(Ω_b)` via
`trajAvgProj_liouvilleAdvection_eq_zero`). -/
theorem hilbert_expansion_averaged_eq {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H)
    {N₀ : ℝ → Lp ℝ 2 (volume.restrict Ω_b)}
    {dN₀_t TN₁ ΓN₀ : Lp ℝ 2 (volume.restrict Ω_b)} {t : ℝ}
    (hN₀ : ∀ s, N₀ s ∈ advectionKerL2 Ω_b H hH)
    (hd : HasDerivAt N₀ dN₀_t t)
    (hortho : ∀ η ∈ advectionKerL2 Ω_b H hH, inner ℝ TN₁ η = 0)
    (hep0 : dN₀_t + TN₁ = ΓN₀) :
    dN₀_t = trajAvgProj Ω_b H hH ΓN₀ := by
  have hd_mem : dN₀_t ∈ advectionKerL2 Ω_b H hH := hasDerivAt_mem_advectionKerL2 hH hN₀ hd
  have hP_TN₁ : trajAvgProj Ω_b H hH TN₁ = 0 := trajAvgProj_eq_zero_of_inner_eq_zero hH hortho
  have hP_eq := congrArg (trajAvgProj Ω_b H hH) hep0
  rw [map_add, trajAvgProj_eq_self_of_mem hH hd_mem, hP_TN₁, add_zero] at hP_eq
  exact hP_eq

/-- Equivalence between the strong Hilbert-projected averaged equation `dN₀ = P(Γ N₀)` (for
`dN₀ ∈ L²(Ω_b) ∩ ker T`) and its weak variational formulation
`∀ η ∈ L²(Ω_b) ∩ ker T, (dN₀, η)_{Ω_b} = (Γ N₀, η)_{Ω_b}`. -/
theorem averaged_eq_iff_weak_form {d : ℕ} {Ω_b : Set (PhasePoint d)}
    {H : PhasePoint d → ℝ} (hH : ContDiff ℝ 1 H)
    {dN₀ ΓN₀ : Lp ℝ 2 (volume.restrict Ω_b)}
    (hdN₀ : dN₀ ∈ advectionKerL2 Ω_b H hH) :
    dN₀ = trajAvgProj Ω_b H hH ΓN₀ ↔
      ∀ η ∈ advectionKerL2 Ω_b H hH, inner ℝ dN₀ η = inner ℝ ΓN₀ η := by
  constructor
  · intro heq η hη
    rw [heq, inner_trajAvgProj_selfAdjoint, trajAvgProj_eq_self_of_mem hH hη]
  · intro hweak
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hdN₀ fun η hη ↦ ?_
    rw [inner_sub_left, hweak η hη, sub_self]

end Papers.arxiv_2505_20210
