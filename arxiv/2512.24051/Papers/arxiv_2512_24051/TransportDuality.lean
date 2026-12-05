module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.PeriodicParabolic
public import Papers.arxiv_2512_24051.LinearizedDrift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous-Vanishing and Lipschitz $L^1$ Parabolic Transport Duality

Backward and forward periodic conservative transport-adjoint duality inequalities — both at the
classical `C¹` level (via vanishing viscosity $\eta = ((n + 1)^{-1})^2 \to 0$) and at the
space-time Lipschitz semiconcave Hamilton–Jacobi level — for
Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex
Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`, Proofs of
Theorems 2.6 and 3.5).

## Main declarations

- **Classical transport-adjoint duality**:
  - `Papers.«arxiv-2512.24051».backwardTransportDuality_le`: backward conservative transport
    duality via vanishing-viscosity periodic parabolic terminal-value problems.
  - `Papers.«arxiv-2512.24051».forwardTransportDuality_le`: forward conservative transport
    duality via time reversal $s \mapsto t_0 + t_1 - s$.
- **Lipschitz semiconcave Hamilton–Jacobi $L^1$ duality**:
  - `Papers.«arxiv-2512.24051».lipschitz_backwardTransportDuality_l1_le`: $L^1$ stability for
    forward Hamilton–Jacobi residuals $\partial_t u_i + H(\nabla u_i)$ against backward transport.
  - `Papers.«arxiv-2512.24051».lipschitz_forwardTransportDuality_l1_le`: $L^1$ stability for
    backward Hamilton–Jacobi residuals $-\partial_t u_i + H(\nabla u_i)$ against forward transport.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Section 2 (Proof of Theorem 2.6): backward transport equation and duality identity.
  - Section 3 (Proof of Theorem 3.5): forward conservative adjoint equation and duality identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section ClassicalTransportDuality

variable {d : ℕ}

private lemma memHolder_slab_of_periodicContDiff {t₀ t₁ : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin d) × ℝ → Y) (hf : ContDiff ℝ 1 f)
    (hf_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ f (x, t))) :
    MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
      f ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ))) := by
  let h := holderSpaceOfPeriodicContDiffSlab (t₀ := t₀) (t₁ := t₁)
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) f hf hf_per
  have heq : (h.toBoundedContinuousFunction :
        slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → Y) =
      fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        f ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) := by
    funext p
    rw [HolderSpace.toBoundedContinuousFunction_apply]
    exact holderSpaceOfPeriodicContDiffSlab_apply (t₀ := t₀) (t₁ := t₁)
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) f hf hf_per p
  exact heq ▸ h.memHolder

private lemma isZPeriodic_of_isLatticePeriodic_loc {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Dynamics.IsLatticePeriodic f) : IsZPeriodic f :=
  fun x k ↦ by simpa [Dynamics.intShift_def, Dynamics.intLatticeVec_def] using hf x k

private lemma integral_fundamentalCube_eq_unitCube_loc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ x in Dynamics.fundamentalCube d, f x) = ∫ x in unitCube d, f x := by
  rw [Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def, volume_restrict_unitCubeIco_eq]

private lemma integrableOn_fundamentalCube_of_cont {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IntegrableOn f (Dynamics.fundamentalCube d) volume := by
  rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
    volume_restrict_unitCubeIco_eq]
  exact hf.continuousOn.integrableOn_compact (isCompact_unitCube d)

private lemma setIntegral_const_fundamentalCube (c : ℝ) :
    (∫ _x in Dynamics.fundamentalCube d, c) = c := by
  rw [setIntegral_const, Measure.real, Dynamics.volume_fundamentalCube, ENNReal.toReal_one,
    one_smul]

private lemma lipschitz_of_contDiff_periodic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_per : Dynamics.IsLatticePeriodic f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn
    (hf_cd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨Real.toNNReal (max M 0), lipschitzWith_of_nnNorm_fderiv_le
    (hf_cd.differentiable one_ne_zero) fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hsh : fderiv ℝ f (Dynamics.intShift k x) = fderiv ℝ f x := by
    rw [Dynamics.intShift_def, ← fderiv_comp_add_right (Dynamics.intLatticeVec k)]
    have heq : (fun y ↦ f (y + Dynamics.intLatticeVec k)) = f := funext fun y ↦ hf_per y k
    simp only [heq]
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← hsh, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hM (Dynamics.intShift k x) fun i ↦ Ico_subset_Icc_self (hk i)).trans (le_max_left _ _)

private lemma integrableOn_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    have heq : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [heq]
    exact hf.1.add (ih hf.2)

private lemma spatial_ibp_laplacian {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (ρ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (t : Icc t₀ t₁)
    (hρ_fderiv_per : Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_per : Dynamics.IsLatticePeriodic φ) :
    ∫ x in Dynamics.fundamentalCube d, φ x * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x =
      -∫ x in Dynamics.fundamentalCube d,
        ⟪gradient φ x, gradient (fun y ↦ ρ (slabMk y t)) x⟫ := by
  obtain ⟨Kφ, hKφ⟩ := lipschitz_of_contDiff_periodic hφ_cd hφ_per
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hlap (x : EuclideanSpace ℝ (Fin d)) :
      Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x =
        ∑ i : Fin d, spatialSecondFDerivL ρ (slabMk x t) (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ρ.iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, e]
  have hterm (i : Fin d) :
      ∫ x in Dynamics.fundamentalCube d,
          φ x * spatialSecondFDerivL ρ (slabMk x t) (e i) (e i) =
        -∫ x in Dynamics.fundamentalCube d,
          EuclideanSpace.partialDeriv i φ x *
            EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x := by
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ spatialFDerivL ρ (slabMk x t) (e i)
    have hψ_cd : ContDiff ℝ 1 ψ := by
      have heq : ψ = fun y ↦ fderiv ℝ (fun w ↦ ρ (slabMk w t)) y (e i) :=
        funext fun y ↦ by simp [ψ, ρ.fderiv_eq]
      rw [heq]
      exact ((ρ.contDiff_spatialSlice t).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const
    have hψ_per : Dynamics.IsLatticePeriodic ψ := fun x k ↦
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (e i)) (hρ_fderiv_per x k)
    obtain ⟨Kψ, hKψ⟩ := lipschitz_of_contDiff_periodic hψ_cd hψ_per
    have hpd_ψ (x : EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace.partialDeriv i ψ x =
          spatialSecondFDerivL ρ (slabMk x t) (e i) (e i) := by
      have hd := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x
        (ρ.hasSpatialSecondFDerivAt t x)
      change HasFDerivAt ψ _ x at hd
      rw [EuclideanSpace.partialDeriv_apply, hd.fderiv]; rfl
    have hψ_eq (x : EuclideanSpace ℝ (Fin d)) :
        ψ x = EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x := by
      simp [ψ, EuclideanSpace.partialDeriv_apply, ρ.fderiv_eq]; rfl
    have hibp := Dynamics.integral_mul_partialDeriv_fundamentalCube_eq_neg hφ_per hψ_per
      hKφ hKψ i
    simp_rw [hpd_ψ, hψ_eq] at hibp
    exact hibp
  have hint1 (i : Fin d) :
      IntegrableOn (fun x ↦ φ x * spatialSecondFDerivL ρ (slabMk x t) (e i) (e i))
        (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <| hφ_cd.continuous.mul <|
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp <|
        ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.comp
          (spatialSecondFDerivL ρ).continuous)).comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
  have hint2 (i : Fin d) :
      IntegrableOn (fun x ↦ EuclideanSpace.partialDeriv i φ x *
          EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x)
        (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul <|
        ((((ρ.contDiff_spatialSlice t).of_le (by norm_num)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const)
  simp_rw [hlap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hint1 i]
  simp_rw [hterm, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint2 i]
  congr 1
  refine setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.partialDeriv_eq_inner_gradient,
    EuclideanSpace.partialDeriv_eq_inner_gradient,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma spatial_ibp_drift {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (ρ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (t : Icc t₀ t₁)
    (hρ_per : Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_per : Dynamics.IsLatticePeriodic φ)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hB_cd : ContDiff ℝ 1 B)
    (hB_per : Dynamics.IsLatticePeriodic B) :
    ∫ x in Dynamics.fundamentalCube d,
        φ x * (⟪B x, gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
          TauCeti.PDE.pointwiseDiv B x * ρ (slabMk x t)) =
      -∫ x in Dynamics.fundamentalCube d,
        ⟪B x, gradient φ x⟫ * ρ (slabMk x t) := by
  have hρ_cd1 : ContDiff ℝ 1 (fun y ↦ ρ (slabMk y t)) :=
    (ρ.contDiff_spatialSlice t).of_le (by norm_num)
  obtain ⟨Kρ, hKρ⟩ := lipschitz_of_contDiff_periodic hρ_cd1 hρ_per
  have hterm (i : Fin d) :
      ∫ x in Dynamics.fundamentalCube d,
          (φ x * B x i) * EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x =
        -∫ x in Dynamics.fundamentalCube d,
          (EuclideanSpace.partialDeriv i φ x * B x i +
            φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t) := by
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x * B x i
    have hu_cd : ContDiff ℝ 1 u :=
      hφ_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB_cd)
    have hu_per : Dynamics.IsLatticePeriodic u := fun x k ↦ by
      dsimp only [u]; rw [hφ_per x k, hB_per x k]
    obtain ⟨Ku, hKu⟩ := lipschitz_of_contDiff_periodic hu_cd hu_per
    have hibp := Dynamics.integral_mul_partialDeriv_fundamentalCube_eq_neg hu_per hρ_per hKu hKρ i
    have hpd (x : EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace.partialDeriv i u x =
          EuclideanSpace.partialDeriv i φ x * B x i +
            φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x :=
      EuclideanSpace.partialDeriv_mul i (hφ_cd.differentiable one_ne_zero x)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB_cd).differentiable one_ne_zero x)
    simp_rw [hpd] at hibp
    exact hibp
  have hint_lhs (i : Fin d) :
      IntegrableOn (fun x ↦ (φ x * B x i) *
          EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x)
        (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      (hφ_cd.continuous.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hB_cd.continuous)).mul
        ((hρ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsum_lhs : (fun x ↦ φ x * (⟪B x, gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
        TauCeti.PDE.pointwiseDiv B x * ρ (slabMk x t))) =
      fun x ↦ (∑ i : Fin d, (φ x * B x i) *
          EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x) +
        ∑ i : Fin d, (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) *
          ρ (slabMk x t) := funext fun x ↦ by
    rw [PiLp.inner_apply, TauCeti.PDE.pointwiseDiv_eq_sum (hB_cd.differentiable one_ne_zero x)]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_add, Finset.mul_sum, ← mul_assoc (φ x), Finset.mul_sum, Finset.sum_mul]
    have hl_eq : (∑ i : Fin d, φ x * ((∇ (fun y ↦ ρ (slabMk y t)) x).ofLp i * (B x).ofLp i)) =
        ∑ i : Fin d, φ x * (B x).ofLp i *
          EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.partialDeriv_eq_inner_gradient, EuclideanSpace.inner_single_right]
      simp only [conj_trivial]
      ring
    have hr_eq : (∑ i : Fin d,
          φ x * (fderiv ℝ (fun w ↦ (B w).ofLp i) x) (EuclideanSpace.single i 1) *
            ρ (slabMk x t)) =
        ∑ i : Fin d, φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x *
          ρ (slabMk x t) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.partialDeriv_apply]
    rw [← hl_eq, ← hr_eq]
  have hint_div (i : Fin d) :
      IntegrableOn (fun x ↦ (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) *
          ρ (slabMk x t)) (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      (hφ_cd.continuous.mul ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        hB_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
        ((valueL ρ).continuous.comp
          (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
  have hint_g (i : Fin d) :
      IntegrableOn (fun x ↦ (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t))
        (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      (((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hB_cd.continuous)).mul
        ((valueL ρ).continuous.comp
          (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
  have hint_lhs_sum : IntegrableOn (fun x ↦ ∑ i : Fin d, (φ x * B x i) *
      EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x)
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_finset_sum_loc _ fun i _ ↦ hint_lhs i
  have hint_div_sum : IntegrableOn (fun x ↦ ∑ i : Fin d,
      (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t))
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_finset_sum_loc _ fun i _ ↦ hint_div i
  have hsum_all : (∫ x in Dynamics.fundamentalCube d,
      φ x * (⟪B x, gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
        TauCeti.PDE.pointwiseDiv B x * ρ (slabMk x t))) =
      (∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
          (φ x * B x i) * EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x) +
        ∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
          (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t) := by
    rw [hsum_lhs, integral_add hint_lhs_sum hint_div_sum,
      integral_finsetSum _ fun i _ ↦ hint_lhs i,
      integral_finsetSum _ fun i _ ↦ hint_div i]
  rw [hsum_all]
  have hstep1 : (∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
        (φ x * B x i) * EuclideanSpace.partialDeriv i (fun y ↦ ρ (slabMk y t)) x) =
      -(∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
          (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t)) -
        ∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
          (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t) := by
    simp_rw [hterm]
    have hsplit (i : Fin d) :
        -(∫ x in Dynamics.fundamentalCube d,
            (EuclideanSpace.partialDeriv i φ x * B x i +
              φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t)) =
          -(∫ x in Dynamics.fundamentalCube d,
              (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t)) -
            ∫ x in Dynamics.fundamentalCube d,
              (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t) := by
      have heq_f : (fun x ↦ (EuclideanSpace.partialDeriv i φ x * B x i +
            φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t)) =
          fun x ↦ (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t) +
            (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t) :=
        funext fun x ↦ add_mul _ _ _
      rw [heq_f, integral_add (hint_g i) (hint_div i)]
      ring
    simp_rw [hsplit, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hstep1, show -(∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
      (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t)) -
    (∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
      (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t)) +
    (∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
      (φ x * EuclideanSpace.partialDeriv i (fun y ↦ B y i) x) * ρ (slabMk x t)) =
    -(∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
      (EuclideanSpace.partialDeriv i φ x * B x i) * ρ (slabMk x t)) by ring,
    ← integral_finsetSum _ fun i _ ↦ hint_g i]
  congr 1
  refine setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.partialDeriv_eq_inner_gradient, EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma spatial_slice_duality_eq {t₀ t₁ : ℝ} {ht : t₀ < t₁} {η : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hz_cd : ContDiff ℝ 1 z)
    (hz_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ z (x, t)))
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} (hb_cd : ContDiff ℝ 2 b)
    (hb_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    (hdiv_cd1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, p.2)) p.1))
    (ρ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (hρ_pde : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
      timeDerivL ρ (slabMk x t) + η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x +
        inner ℝ (b (x, (t : ℝ))) (gradient (fun y ↦ ρ (slabMk y t)) x) +
        TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, (t : ℝ))) x * ρ (slabMk x t) = 0)
    (hρ_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) ∧
      Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL ρ (slabMk x t)) ∧
      Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)) ∧
      Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL ρ (slabMk x t)))
    {s : ℝ} (hs : s ∈ Icc t₀ t₁) :
    (∫ x in Dynamics.fundamentalCube d,
        (deriv (fun r ↦ z (x, r)) s * ρ (slabMk x ⟨s, hs⟩) +
          z (x, s) * timeDerivL ρ (slabMk x ⟨s, hs⟩))) =
      (∫ x in Dynamics.fundamentalCube d,
          (deriv (fun r ↦ z (x, r)) s +
            ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) * ρ (slabMk x ⟨s, hs⟩)) +
        η * ∫ x in Dynamics.fundamentalCube d,
          ⟪gradient (fun y ↦ z (y, s)) x, gradient (fun y ↦ ρ (slabMk y ⟨s, hs⟩)) x⟫ := by
  let t : Icc t₀ t₁ := ⟨s, hs⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hz_tderiv_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun r ↦ z (p.1, r)) p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun r ↦ z (p.1, r)) p.2) =
        fun p ↦ fderiv ℝ z p (0, 1) := funext fun p ↦
      ((hz_cd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    rw [heq]
    exact (hz_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hz_slice_cd : ContDiff ℝ 1 (fun y ↦ z (y, s)) :=
    hz_cd.comp (contDiff_id.prodMk contDiff_const)
  have hb_slice_cd : ContDiff ℝ 1 (fun y ↦ b (y, s)) :=
    (hb_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hlap := spatial_ibp_laplacian ρ t (hρ_per t).2.2.1 hz_slice_cd (hz_per s)
  have hdrift := spatial_ibp_drift ρ t (hρ_per t).1 hz_slice_cd (hz_per s) hb_slice_cd (hb_per s)
  have hpde_int : (∫ x in Dynamics.fundamentalCube d, z (x, s) * timeDerivL ρ (slabMk x t)) =
      -(η * ∫ x in Dynamics.fundamentalCube d,
          z (x, s) * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x) -
        ∫ x in Dynamics.fundamentalCube d,
          z (x, s) * (⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
            TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t)) := by
    have hrew : (fun x ↦ z (x, s) * timeDerivL ρ (slabMk x t)) = fun x ↦
        -(η * (z (x, s) * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x)) -
          z (x, s) * (⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
            TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t)) :=
      funext fun x ↦ by
        have hpx : timeDerivL ρ (slabMk x t) +
            η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x +
            ⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
            TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t) = 0 := hρ_pde x t
        have hmul := congrArg (z (x, s) * ·) hpx
        linarith
    have hi_lap : IntegrableOn (fun x ↦ z (x, s) *
        Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x) (Dynamics.fundamentalCube d) volume :=
      integrableOn_fundamentalCube_of_cont <| hz_slice_cd.continuous.mul <| by
        have hlap_eq : Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) = fun x ↦
            ∑ i : Fin d, spatialSecondFDerivL ρ (slabMk x t) (e i) (e i) := funext fun x ↦ by
          rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
            (EuclideanSpace.basisFun (Fin d) ℝ)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp [ρ.iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, e]
        rw [hlap_eq]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp <|
            ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.comp
              (spatialSecondFDerivL ρ).continuous)).comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
    have hi_dr : IntegrableOn (fun x ↦ z (x, s) *
        (⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
          TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t)))
        (Dynamics.fundamentalCube d) volume :=
      integrableOn_fundamentalCube_of_cont <| hz_slice_cd.continuous.mul <|
        ((hb_slice_cd.continuous.inner
          (((ρ.contDiff_spatialSlice t).of_le (by norm_num)).continuous_gradient
            one_ne_zero)).add
          ((hdiv_cd1.continuous.comp (continuous_id.prodMk continuous_const)).mul
            ((valueL ρ).continuous.comp
              (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))))
    have hsplit_sub : (∫ x in Dynamics.fundamentalCube d,
          (-(η * (z (x, s) * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x)) -
            z (x, s) * (⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
              TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t)))) =
        (∫ x in Dynamics.fundamentalCube d,
            -(η * (z (x, s) * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x))) -
          ∫ x in Dynamics.fundamentalCube d,
            z (x, s) * (⟪b (x, s), gradient (fun y ↦ ρ (slabMk y t)) x⟫ +
              TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, s)) x * ρ (slabMk x t)) :=
      integral_sub (hi_lap.const_mul η).neg hi_dr
    rw [hrew, hsplit_sub, integral_neg, integral_const_mul]
  have hi_dt : IntegrableOn (fun x ↦ deriv (fun r ↦ z (x, r)) s * ρ (slabMk x t))
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      (hz_tderiv_cont.comp (continuous_id.prodMk continuous_const)).mul
        ((valueL ρ).continuous.comp (continuous_slabMk.comp
          (continuous_id.prodMk continuous_const)))
  have hi_ztd : IntegrableOn (fun x ↦ z (x, s) * timeDerivL ρ (slabMk x t))
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      hz_slice_cd.continuous.mul ((timeDerivL ρ).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
  have hi_bgrad : IntegrableOn (fun x ↦ ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫ *
      ρ (slabMk x t)) (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_cont <|
      ((hb_slice_cd.continuous.inner (hz_slice_cd.continuous_gradient one_ne_zero)).mul
        ((valueL ρ).continuous.comp (continuous_slabMk.comp
          (continuous_id.prodMk continuous_const))))
  rw [integral_add hi_dt hi_ztd, hpde_int, hlap, hdrift]
  have hcomb : (∫ x in Dynamics.fundamentalCube d, deriv (fun r ↦ z (x, r)) s * ρ (slabMk x t)) +
      (∫ x in Dynamics.fundamentalCube d,
        ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫ * ρ (slabMk x t)) =
      ∫ x in Dynamics.fundamentalCube d,
        (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) *
          ρ (slabMk x t) := by
    rw [← integral_add hi_dt hi_bgrad]
    exact setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by ring
  linarith

private lemma viscous_backwardTransportDuality_step {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {z : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hz_cd : ContDiff ℝ 1 z)
    (hz_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ z (x, t)))
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} (hb_cd : ContDiff ℝ 2 b)
    (hb_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    (hb_hol : ∀ i : Fin d, MemHolder (1 / 2 : ℝ≥0)
      (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i))
    (hdiv_cd1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, p.2)) p.1))
    (hdiv_hol : MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ x, ∀ t ∈ Icc t₀ t₁, TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) x ≤ C_div)
    {ρT : EuclideanSpace ℝ (Fin d) → ℝ} (hρT_cd : ContDiff ℝ 3 ρT)
    (hρT_per : Dynamics.IsLatticePeriodic ρT) (hρT_bd : ∀ x, |ρT x| ≤ 1)
    {Mz : ℝ} (hMz_nonneg : 0 ≤ Mz)
    (hMz_bd : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ), s ∈ Icc t₀ t₁ →
      ‖gradient (fun y ↦ z (y, s)) x‖ ≤ Mz)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∫ x in Dynamics.fundamentalCube d, z (x, t₁) * ρT x ≤
      Real.exp (C_div * (t₁ - t₀)) *
        ((∫ x in Dynamics.fundamentalCube d, |z (x, t₀)|) +
          ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
            abs (deriv (fun s ↦ z (x, s)) t +
              ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫)) +
        (δ / 2) * Mz * ((t₁ - t₀) + ((1 / 2 : ℝ) * 1 ^ 2 +
          (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * 1 ^ 2)) := by
  let η : ℝ := δ ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hδ_pos
  let ρT_ck : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ :=
    ckHolderSpaceOfPeriodicContDiff (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) ρT hρT_cd hρT_per
  have hρT_ck_per : Dynamics.IsLatticePeriodic (ρT_ck : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun x k ↦ by simpa [ρT_ck] using hρT_per x k
  have hρT_ck_bd : ∀ x, |ρT_ck x| ≤ 1 := fun x ↦ by simpa [ρT_ck] using hρT_bd x
  have hb_slice_cd : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun x ↦ b (x, t)) := fun t _ ↦
    (hb_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨ρ, ⟨hρ_pde, hρ_term, hρ_per, hρ_linf, hρ_l2⟩, -⟩ :=
    existsUnique_periodicBackwardAdjoint ht hη_pos b (fun t _ ↦ hb_per t) hb_slice_cd hb_hol
      hdiv_hol hCdiv hdiv_le ρT_ck hρT_ck_per (M := 1) hρT_ck_bd
  have hz_tderiv_eq (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
      deriv (fun r ↦ z (x, r)) s = fderiv ℝ z (x, s) (0, 1) :=
    ((hz_cd.differentiable one_ne_zero (x, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))).deriv
  have hz_grad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      gradient (fun y ↦ z (y, p.2)) p.1) :=
    (contDiff_spatialGradient (n := 0) hz_cd).continuous
  have hz_tderiv_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun r ↦ z (p.1, r)) p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun r ↦ z (p.1, r)) p.2) =
      fun p ↦ fderiv ℝ z p (0, 1) from funext fun p ↦ hz_tderiv_eq p.1 p.2]
    exact (hz_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ z (x, s) * ρ (slabMk x (Set.projIcc t₀ t₁ ht.le s))
  let w' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    deriv (fun r ↦ z (x, r)) s * ρ (slabMk x (Set.projIcc t₀ t₁ ht.le s)) +
      z (x, s) * timeDerivL ρ (slabMk x (Set.projIcc t₀ t₁ ht.le s))
  let E : ℝ → ℝ := fun s ↦ ∫ x in unitCube d, w s x
  let E' : ℝ → ℝ := fun s ↦ ∫ x in unitCube d, w' s x
  have hslab : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      slabMk q.2 (Set.projIcc t₀ t₁ ht.le q.1)) :=
    continuous_slabMk.comp (continuous_snd.prodMk ((continuous_projIcc (h := ht.le)).comp
      continuous_fst))
  have hz_joint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ z (q.2, q.1)) :=
    hz_cd.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hzt_joint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun r ↦ z (q.2, r)) q.1) :=
    hz_tderiv_cont.comp (continuous_snd.prodMk continuous_fst)
  have hw_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2) :=
    hz_joint.mul ((valueL ρ).continuous.comp hslab)
  have hw'_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w' q.1 q.2) :=
    (hzt_joint.mul ((valueL ρ).continuous.comp hslab)).add
      (hz_joint.mul ((timeDerivL ρ).continuous.comp hslab))
  obtain ⟨Mz0, hMz0⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).prod
    (isCompact_unitCube d)).exists_bound_of_continuousOn hz_joint.continuousOn
  obtain ⟨Mzt, hMzt⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).prod
    (isCompact_unitCube d)).exists_bound_of_continuousOn hzt_joint.continuousOn
  let C_bd : ℝ := max Mzt 0 * ‖valueL ρ‖ + max Mz0 0 * ‖timeDerivL ρ‖
  have hw_bd : ∀ s ∈ Icc t₀ t₁, ∀ᵐ x ∂volume.restrict (unitCube d),
      ‖w s x‖ ≤ max Mz0 0 * ‖valueL ρ‖ := fun s hs ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
    rw [norm_mul]
    exact mul_le_mul ((hMz0 (s, x) ⟨hs, hx⟩).trans (le_max_left _ _))
      ((valueL ρ).norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)
  have hw'_bd : ∀ s ∈ Icc t₀ t₁, ∀ᵐ x ∂volume.restrict (unitCube d), ‖w' s x‖ ≤ C_bd :=
    fun s hs ↦ by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul ((hMzt (s, x) ⟨hs, hx⟩).trans (le_max_left _ _))
          ((valueL ρ).norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)
      · rw [norm_mul]
        exact mul_le_mul ((hMz0 (s, x) ⟨hs, hx⟩).trans (le_max_left _ _))
          ((timeDerivL ρ).norm_apply_le _) (norm_nonneg _) (le_max_right _ _)
  have hE_cont : ContinuousOn E (Icc t₀ t₁) :=
    continuousOn_of_dominated (μ := volume.restrict (unitCube d))
      (fun s _ ↦ (hw_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hw_bd (integrable_const (max Mz0 0 * ‖valueL ρ‖))
      (Eventually.of_forall fun x ↦
        (hw_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hE'_cont : ContinuousOn E' (Icc t₀ t₁) :=
    continuousOn_of_dominated (μ := volume.restrict (unitCube d))
      (fun s _ ↦ (hw'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hw'_bd (integrable_const C_bd)
      (Eventually.of_forall fun x ↦
        (hw'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hE_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt E (E' s) s := fun s hs ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (unitCube d))
      (F := w) (F' := w') (Ioo_mem_nhds hs.1 hs.2)
      (Eventually.of_forall fun r ↦
        (hw_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((integrable_const (max Mz0 0 * ‖valueL ρ‖)).mono'
        (hw_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (hw_bd s (Ioo_subset_Icc_self hs)))
      (hw'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_restrict_mem (measurableSet_unitCube d) |>.mono fun x hx τ hτ ↦ by
        have h1 : ‖deriv (fun r ↦ z (x, r)) τ *
            ρ (slabMk x (Set.projIcc t₀ t₁ ht.le τ))‖ ≤ max Mzt 0 * ‖valueL ρ‖ := by
          rw [norm_mul]
          exact mul_le_mul ((hMzt (τ, x) ⟨Ioo_subset_Icc_self hτ, hx⟩).trans (le_max_left _ _))
            ((valueL ρ).norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)
        have h2 : ‖z (x, τ) * timeDerivL ρ (slabMk x (Set.projIcc t₀ t₁ ht.le τ))‖ ≤
            max Mz0 0 * ‖timeDerivL ρ‖ := by
          rw [norm_mul]
          exact mul_le_mul ((hMz0 (τ, x) ⟨Ioo_subset_Icc_self hτ, hx⟩).trans (le_max_left _ _))
            ((timeDerivL ρ).norm_apply_le _) (norm_nonneg _) (le_max_right _ _)
        exact (norm_add_le _ _).trans (add_le_add h1 h2))
      (integrable_const C_bd)
      (Eventually.of_forall fun x τ hτ ↦ by
        have hdz : HasDerivAt (fun r ↦ z (x, r)) (deriv (fun r ↦ z (x, r)) τ) τ := by
          rw [hz_tderiv_eq]
          exact (hz_cd.differentiable one_ne_zero (x, τ)).hasFDerivAt.comp_hasDerivAt τ
            ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
        have hdρ : HasDerivAt (fun r ↦ ρ (slabMk x (Set.projIcc t₀ t₁ ht.le r)))
            (timeDerivL ρ (slabMk x (Set.projIcc t₀ t₁ ht.le τ))) τ := by
          simpa [timeExtension_def, Set.projIcc_of_mem ht.le (Ioo_subset_Icc_self hτ)] using
            (ρ.hasTimeDerivWithinAt x ⟨τ, Ioo_subset_Icc_self hτ⟩).hasDerivAt
              (Icc_mem_nhds hτ.1 hτ.2)
        exact hdz.mul hdρ)).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hE_cont hE_deriv
    (hE'_cont.intervalIntegrable_of_Icc ht.le)
  have hE1 : E t₁ = ∫ x in Dynamics.fundamentalCube d, z (x, t₁) * ρT x := by
    change (∫ x in unitCube d, w t₁ x) = _
    rw [← integral_fundamentalCube_eq_unitCube_loc]
    refine setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
    simp [w, hρ_term x, ρT_ck]
  have hE0_bd : E t₀ ≤ Real.exp (C_div * (t₁ - t₀)) *
      ∫ x in Dynamics.fundamentalCube d, |z (x, t₀)| := by
    have hE0_eq : E t₀ = ∫ x in Dynamics.fundamentalCube d,
        z (x, t₀) * ρ (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) := by
      change (∫ x in unitCube d, w t₀ x) = _
      rw [← integral_fundamentalCube_eq_unitCube_loc]
      exact setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
        simp [w]
    rw [hE0_eq, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
    · exact integrableOn_fundamentalCube_of_cont <|
        (hz_cd.continuous.comp (continuous_id.prodMk continuous_const)).mul
          ((valueL ρ).continuous.comp (continuous_slabMk.comp
            (continuous_id.prodMk continuous_const)))
    · exact (integrableOn_fundamentalCube_of_cont
        (hz_cd.continuous.comp (continuous_id.prodMk continuous_const)).abs).const_mul _
    · have hρ0 := hρ_linf x ⟨t₀, left_mem_Icc.mpr ht.le⟩
      rw [mul_one] at hρ0
      calc
        z (x, t₀) * ρ (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩)
          ≤ |z (x, t₀) * ρ (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩)| := le_abs_self _
        _ = |z (x, t₀)| * |ρ (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩)| := abs_mul _ _
        _ ≤ |z (x, t₀)| * Real.exp (C_div * (t₁ - t₀)) :=
            mul_le_mul_of_nonneg_left hρ0 (abs_nonneg _)
        _ = Real.exp (C_div * (t₁ - t₀)) * |z (x, t₀)| := mul_comm _ _
  let F₁ (s : ℝ) : ℝ := ∫ x in Dynamics.fundamentalCube d,
    abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫)
  let Gρ (s : ℝ) : ℝ := ∫ x in Dynamics.fundamentalCube d,
    ‖spatialFDerivL ρ (slabMk x (Set.projIcc t₀ t₁ ht.le s))‖ ^ 2
  let F₂ (s : ℝ) : ℝ := (δ / 2) * Mz * (1 + η * Gρ s)
  have hF₁_cont : ContinuousOn F₁ (Icc t₀ t₁) := by
    rw [show F₁ = fun s ↦ ∫ x in unitCube d,
      abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) from
      funext fun s ↦ integral_fundamentalCube_eq_unitCube_loc _]
    have hjoint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        abs (deriv (fun r ↦ z (q.2, r)) q.1 +
          ⟪b (q.2, q.1), gradient (fun y ↦ z (y, q.1)) q.2⟫)) :=
      (hzt_joint.add ((hb_cd.continuous.comp (continuous_snd.prodMk continuous_fst)).inner
        (hz_grad_cont.comp (continuous_snd.prodMk continuous_fst)))).abs
    obtain ⟨MF₁, hMF₁⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).prod
      (isCompact_unitCube d)).exists_bound_of_continuousOn hjoint.continuousOn
    exact continuousOn_of_dominated (μ := volume.restrict (unitCube d))
      (fun s _ ↦ (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s hs ↦ by
        filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
        exact (hMF₁ (s, x) ⟨hs, hx⟩).trans (le_max_left _ _))
      (integrable_const (max MF₁ 0))
      (Eventually.of_forall fun x ↦
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hGρ_cont : ContinuousOn Gρ (Icc t₀ t₁) := by
    rw [show Gρ = fun s ↦ ∫ x in unitCube d,
      ‖spatialFDerivL ρ (slabMk x (Set.projIcc t₀ t₁ ht.le s))‖ ^ 2 from
      funext fun s ↦ integral_fundamentalCube_eq_unitCube_loc _]
    have hjoint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖spatialFDerivL ρ (slabMk q.2 (Set.projIcc t₀ t₁ ht.le q.1))‖ ^ 2) :=
      (((spatialFDerivL ρ).continuous.comp hslab).norm).pow 2
    exact continuousOn_of_dominated (μ := volume.restrict (unitCube d))
      (fun s _ ↦ (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s _ ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((spatialFDerivL ρ).norm_coe_le_norm _) 2)
      (integrable_const (‖spatialFDerivL ρ‖ ^ 2))
      (Eventually.of_forall fun x ↦
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hF₁_int : IntervalIntegrable F₁ volume t₀ t₁ := hF₁_cont.intervalIntegrable_of_Icc ht.le
  have hGρ_int : IntervalIntegrable Gρ volume t₀ t₁ := hGρ_cont.intervalIntegrable_of_Icc ht.le
  have hF₂_int : IntervalIntegrable F₂ volume t₀ t₁ :=
    (intervalIntegrable_const.add (hGρ_int.const_mul η)).const_mul ((δ / 2) * Mz)
  have hslice_le : ∀ s ∈ Icc t₀ t₁,
      E' s ≤ Real.exp (C_div * (t₁ - t₀)) * F₁ s + F₂ s := fun s hs ↦ by
    let t : Icc t₀ t₁ := ⟨s, hs⟩
    have hproj : Set.projIcc t₀ t₁ ht.le s = t := by
      ext; simp [Set.projIcc_of_mem ht.le hs, t]
    have hE'_eq : E' s = ∫ x in Dynamics.fundamentalCube d,
        (deriv (fun r ↦ z (x, r)) s * ρ (slabMk x t) + z (x, s) * timeDerivL ρ (slabMk x t)) := by
      change (∫ x in unitCube d, w' s x) = _
      rw [← integral_fundamentalCube_eq_unitCube_loc]
      exact setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
        simp [w', hproj]
    rw [hE'_eq, spatial_slice_duality_eq hz_cd hz_per hb_cd hb_per hdiv_cd1 ρ hρ_pde hρ_per hs]
    refine add_le_add ?_ ?_
    · rw [show Real.exp (C_div * (t₁ - t₀)) * F₁ s =
        ∫ x in Dynamics.fundamentalCube d, Real.exp (C_div * (t₁ - t₀)) *
          abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) from
        (integral_const_mul _ _).symm]
      have hres_cont : Continuous (fun x ↦
          deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) :=
        (hz_tderiv_cont.comp (continuous_id.prodMk continuous_const)).add
          ((hb_cd.continuous.comp (continuous_id.prodMk continuous_const)).inner
            (hz_grad_cont.comp (continuous_id.prodMk continuous_const)))
      refine setIntegral_mono_on
        (integrableOn_fundamentalCube_of_cont <| hres_cont.mul <|
          (valueL ρ).continuous.comp (continuous_slabMk.comp
            (continuous_id.prodMk continuous_const)))
        ((integrableOn_fundamentalCube_of_cont hres_cont.abs).const_mul _)
        Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
      have hρ_le : |ρ (slabMk x t)| ≤ Real.exp (C_div * (t₁ - t₀)) := by
        have h1 := hρ_linf x t
        rw [mul_one] at h1
        exact h1.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 t₁) hCdiv))
      calc
        (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) *
            ρ (slabMk x t)
          ≤ abs ((deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) *
              ρ (slabMk x t)) := le_abs_self _
        _ = abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) *
            |ρ (slabMk x t)| := abs_mul _ _
        _ ≤ abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) *
            Real.exp (C_div * (t₁ - t₀)) := mul_le_mul_of_nonneg_left hρ_le (abs_nonneg _)
        _ = Real.exp (C_div * (t₁ - t₀)) *
            abs (deriv (fun r ↦ z (x, r)) s + ⟪b (x, s), gradient (fun y ↦ z (y, s)) x⟫) :=
            mul_comm _ _
    · rw [← integral_const_mul]
      have hgrad_sq_int : IntegrableOn
          (fun x ↦ ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2) (Dynamics.fundamentalCube d) volume :=
        integrableOn_fundamentalCube_of_cont <|
          (((spatialFDerivL ρ).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).norm).pow 2
      have hrhs_int : IntegrableOn
          (fun x ↦ (δ / 2) * Mz * (1 + η * ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2))
          (Dynamics.fundamentalCube d) volume :=
        ((integrableOn_fundamentalCube_of_cont continuous_const).add
          (hgrad_sq_int.const_mul η)).const_mul ((δ / 2) * Mz)
      have hlhs_int : IntegrableOn
          (fun x ↦ η * ⟪gradient (fun y ↦ z (y, s)) x, gradient (fun y ↦ ρ (slabMk y t)) x⟫)
          (Dynamics.fundamentalCube d) volume :=
        (integrableOn_fundamentalCube_of_cont <|
          (hz_grad_cont.comp (continuous_id.prodMk continuous_const)).inner
            (((ρ.contDiff_spatialSlice t).of_le (by norm_num)).continuous_gradient
              one_ne_zero)).const_mul η
      refine (setIntegral_mono_on hlhs_int hrhs_int Dynamics.measurableSet_fundamentalCube
        fun x _ ↦ ?_).trans_eq ?_
      · have hin := real_inner_le_norm (gradient (fun y ↦ z (y, s)) x)
          (gradient (fun y ↦ ρ (slabMk y t)) x)
        have hnorm_ρ : ‖gradient (fun y ↦ ρ (slabMk y t)) x‖ = ‖spatialFDerivL ρ (slabMk x t)‖ := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv, ρ.fderiv_eq]
        rw [hnorm_ρ] at hin
        have hprod_le : ⟪gradient (fun y ↦ z (y, s)) x, gradient (fun y ↦ ρ (slabMk y t)) x⟫ ≤
            Mz * ‖spatialFDerivL ρ (slabMk x t)‖ :=
          hin.trans (mul_le_mul_of_nonneg_right (hMz_bd x s hs) (norm_nonneg _))
        have h1 := mul_le_mul_of_nonneg_left hprod_le hη_pos.le
        have hsq : 0 ≤ (1 - δ * ‖spatialFDerivL ρ (slabMk x t)‖) ^ 2 := sq_nonneg _
        have hquad : 2 * (δ * ‖spatialFDerivL ρ (slabMk x t)‖) ≤
            1 + δ ^ 2 * ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2 := by linarith
        have hyoung0 : δ ^ 2 * ‖spatialFDerivL ρ (slabMk x t)‖ ≤
            (δ / 2) * (1 + δ ^ 2 * ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg hδ_pos.le zero_le_two)
          linarith
        have hyoung : η * (Mz * ‖spatialFDerivL ρ (slabMk x t)‖) ≤
            (δ / 2) * Mz * (1 + η * ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2) := by
          dsimp only [η]
          have hmul2 := mul_le_mul_of_nonneg_right hyoung0 hMz_nonneg
          linarith
        exact h1.trans hyoung
      · rw [integral_const_mul,
          integral_add (integrableOn_fundamentalCube_of_cont continuous_const)
            (hgrad_sq_int.const_mul η),
          setIntegral_const_fundamentalCube 1, integral_const_mul]
        dsimp only [F₂, Gρ]
        rw [hproj]
  have hint_le := intervalIntegral.integral_mono_on ht.le
    (hE'_cont.intervalIntegrable_of_Icc ht.le)
    ((hF₁_int.const_mul (Real.exp (C_div * (t₁ - t₀)))).add hF₂_int) hslice_le
  rw [intervalIntegral.integral_add (hF₁_int.const_mul _) hF₂_int,
    intervalIntegral.integral_const_mul] at hint_le
  have hF₂_eval : (∫ s in t₀..t₁, F₂ s) =
      (δ / 2) * Mz * ((t₁ - t₀) + η * ∫ s in t₀..t₁, Gρ s) := by
    dsimp only [F₂]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hGρ_int.const_mul η),
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul]
  have hF₂_bd : (∫ s in t₀..t₁, F₂ s) ≤
      (δ / 2) * Mz * ((t₁ - t₀) + ((1 / 2 : ℝ) * 1 ^ 2 +
        (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * 1 ^ 2)) := by
    rw [hF₂_eval]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hρ_l2 (t₁ - t₀))
      (mul_nonneg (div_nonneg hδ_pos.le zero_le_two) hMz_nonneg)
  rw [← hE1]
  linarith [hftc, hE0_bd, hint_le, hF₂_bd]

/-- **Backward conservative transport duality inequality.** For `t₀ < t₁`, `C¹` spatially
periodic `z`, `C²` spatially periodic drift `b` with `div_x b ≤ C_div` (`C_div ≥ 0`), and `C³`
periodic terminal weight `ρT` (`|ρT| ≤ 1`),
`∫_Q z(x, t₁) ρT(x) dx ≤ exp(C_div (t₁ - t₀))` times
`(∫_Q |z(x, t₀)| dx + ∫_{t₀}^{t₁} ∫_Q |∂_t z + ⟨b, ∇_x z⟩| dx dt)`. -/
theorem backwardTransportDuality_le {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {z : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hz_cd : ContDiff ℝ 1 z)
    (hz_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ z (x, t)))
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} (hb_cd : ContDiff ℝ 2 b)
    (hb_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ x, ∀ t ∈ Icc t₀ t₁, TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) x ≤ C_div)
    {ρT : EuclideanSpace ℝ (Fin d) → ℝ} (hρT_cd : ContDiff ℝ 3 ρT)
    (hρT_per : Dynamics.IsLatticePeriodic ρT) (hρT_bd : ∀ x, |ρT x| ≤ 1) :
    ∫ x in Dynamics.fundamentalCube d, z (x, t₁) * ρT x ≤
      Real.exp (C_div * (t₁ - t₀)) *
        ((∫ x in Dynamics.fundamentalCube d, |z (x, t₀)|) +
          ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
            abs (deriv (fun s ↦ z (x, s)) t +
              ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫)) := by
  have hb_hol : ∀ i : Fin d, MemHolder (1 / 2 : ℝ≥0)
      (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i) :=
    fun i ↦ memHolder_slab_of_periodicContDiff (fun p ↦ b p i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hb_cd.of_le (by norm_num)))
      fun t x k ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hb_per t x k)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hdiv_fn_eq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, p.2)) p.1) =
      fun p ↦ ∑ i : Fin d, fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ b q i) p (e i, 0) :=
    funext fun p ↦ by
      have hb_slice : DifferentiableAt ℝ (fun y ↦ b (y, p.2)) p.1 :=
        ((hb_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).differentiable
          one_ne_zero p.1
      rw [TauCeti.PDE.pointwiseDiv_eq_sum hb_slice]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (hb_cd.of_le (by norm_num))).differentiable one_ne_zero p).hasFDerivAt.comp p.1
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
      have hf := hcomp.fderiv
      change fderiv ℝ (fun w ↦ b (w, p.2) i) p.1 =
        (fderiv ℝ (fun q ↦ b q i) p).comp (ContinuousLinearMap.inl ℝ _ ℝ) at hf
      rw [hf]; rfl
  have hdiv_cd1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, p.2)) p.1) := by
    rw [hdiv_fn_eq]
    exact ContDiff.sum fun i _ ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_cd).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const)
  have hdiv_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) x) := fun t x m ↦ by
    have hb_diff1 : DifferentiableAt ℝ (fun y ↦ b (y, t)) (Dynamics.intShift m x) :=
      ((hb_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero _
    have hb_diff2 : DifferentiableAt ℝ (fun y ↦ b (y, t)) x :=
      ((hb_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero _
    change TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) (Dynamics.intShift m x) =
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) x
    rw [TauCeti.PDE.pointwiseDiv_eq_sum hb_diff1, TauCeti.PDE.pointwiseDiv_eq_sum hb_diff2,
      Dynamics.intShift_def, Dynamics.intLatticeVec_def]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (e i)) ((isZPeriodic_of_isLatticePeriodic_loc fun y k ↦
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hb_per t y k)).fderiv x m)
  have hdiv_hol : MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
      TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) :=
    memHolder_slab_of_periodicContDiff _ hdiv_cd1 hdiv_per
  have hz_grad_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      gradient (fun y ↦ z (y, p.2)) p.1) :=
    (contDiff_spatialGradient (n := 0) hz_cd).continuous
  obtain ⟨Mz_raw, hMz_raw⟩ := ((isCompact_unitCube d).prod (isCompact_Icc (a := t₀)
    (b := t₁))).exists_bound_of_continuousOn hz_grad_cont.continuousOn
  let Mz : ℝ := max Mz_raw 0
  have hMz_bd : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ), s ∈ Icc t₀ t₁ →
      ‖gradient (fun y ↦ z (y, s)) x‖ ≤ Mz := fun x s hs ↦ by
    obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
    have hsh : gradient (fun y ↦ z (y, s)) (Dynamics.intShift k x) =
        gradient (fun y ↦ z (y, s)) x := by
      rw [Dynamics.intShift_def]
      have heq : (fun y ↦ z (y + Dynamics.intLatticeVec k, s)) = fun y ↦ z (y, s) :=
        funext fun y ↦ hz_per s y k
      have hfd : fderiv ℝ (fun y ↦ z (y, s)) (x + Dynamics.intLatticeVec k) =
          fderiv ℝ (fun y ↦ z (y, s)) x := by
        rw [← fderiv_comp_add_right (Dynamics.intLatticeVec k)]
        simp only [heq]
      simp only [gradient, hfd]
    rw [← hsh]
    exact (hMz_raw (Dynamics.intShift k x, s) ⟨fun i ↦ Ico_subset_Icc_self (hk i), hs⟩).trans
      (le_max_left _ _)
  let K_L2 : ℝ := (1 / 2 : ℝ) * 1 ^ 2 +
    (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * 1 ^ 2
  let err (n : ℕ) : ℝ := (((n : ℝ) + 1)⁻¹ / 2) * Mz * ((t₁ - t₀) + K_L2)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [err] using ((hinv.div_const 2).mul_const Mz).mul_const ((t₁ - t₀) + K_L2)
  let RHS : ℝ := Real.exp (C_div * (t₁ - t₀)) *
    ((∫ x in Dynamics.fundamentalCube d, |z (x, t₀)|) +
      ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs (deriv (fun s ↦ z (x, s)) t +
          ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫))
  have hstep : ∀ n : ℕ, ∫ x in Dynamics.fundamentalCube d, z (x, t₁) * ρT x ≤ RHS + err n :=
    fun n ↦ viscous_backwardTransportDuality_step ht hz_cd hz_per hb_cd hb_per hb_hol hdiv_cd1
      hdiv_hol hCdiv hdiv_le hρT_cd hρT_per hρT_bd (le_max_right _ _) hMz_bd
      (δ := ((n : ℝ) + 1)⁻¹) (by positivity)
  have htend_rhs : Tendsto (fun n : ℕ ↦ RHS + err n) atTop (𝓝 RHS) := by
    simpa using (tendsto_const_nhds (x := RHS)).add herr_tend
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hstep)

/-- **Forward conservative transport duality inequality** (via time reversal `s ↦ t₀ + t₁ - s`). -/
theorem forwardTransportDuality_le {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {z : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hz_cd : ContDiff ℝ 1 z)
    (hz_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ z (x, t)))
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} (hb_cd : ContDiff ℝ 2 b)
    (hb_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ x, ∀ t ∈ Icc t₀ t₁, TauCeti.PDE.pointwiseDiv (fun y ↦ b (y, t)) x ≤ C_div)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀_cd : ContDiff ℝ 3 ρ₀)
    (hρ₀_per : Dynamics.IsLatticePeriodic ρ₀) (hρ₀_bd : ∀ x, |ρ₀ x| ≤ 1) :
    ∫ x in Dynamics.fundamentalCube d, z (x, t₀) * ρ₀ x ≤
      Real.exp (C_div * (t₁ - t₀)) *
        ((∫ x in Dynamics.fundamentalCube d, |z (x, t₁)|) +
          ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
            abs (deriv (fun s ↦ z (x, s)) t -
              ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫)) := by
  let rev : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ (p.1, t₀ + t₁ - p.2)
  have hrev_cd : ContDiff ℝ ∞ rev :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  let zRev : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := z ∘ rev
  let bRev : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) := b ∘ rev
  have hbd := backwardTransportDuality_le ht
    (hz_cd.comp (hrev_cd.of_le (by simp)))
    (fun t ↦ hz_per (t₀ + t₁ - t))
    (hb_cd.comp (hrev_cd.of_le (by simp)))
    (fun t ↦ hb_per (t₀ + t₁ - t))
    hCdiv
    (fun x t htmem ↦ hdiv_le x (t₀ + t₁ - t) ⟨by linarith [htmem.2], by linarith [htmem.1]⟩)
    hρ₀_cd hρ₀_per hρ₀_bd
  have hleft : (∫ x in Dynamics.fundamentalCube d, zRev (x, t₁) * ρ₀ x) =
      ∫ x in Dynamics.fundamentalCube d, z (x, t₀) * ρ₀ x :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by simp [zRev, rev]
  have hright0 : (∫ x in Dynamics.fundamentalCube d, |zRev (x, t₀)|) =
      ∫ x in Dynamics.fundamentalCube d, |z (x, t₁)| :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by simp [zRev, rev]
  have hright1 : (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs (deriv (fun s ↦ zRev (x, s)) t +
          ⟪bRev (x, t), gradient (fun y ↦ zRev (y, t)) x⟫)) =
      ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs (deriv (fun s ↦ z (x, s)) t -
          ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := t₀) (b := t₁) (f := fun t ↦
      ∫ x in Dynamics.fundamentalCube d,
        abs (deriv (fun s ↦ z (x, s)) t -
          ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫)) (t₀ + t₁)
    rw [show t₀ + t₁ - t₁ = t₀ by ring, show t₀ + t₁ - t₀ = t₁ by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦
      setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
    have hdt : deriv (fun s ↦ zRev (x, s)) t = -deriv (fun r ↦ z (x, r)) (t₀ + t₁ - t) := by
      have h1 := ((hz_cd.differentiable one_ne_zero (x, t₀ + t₁ - t)).hasFDerivAt.comp_hasDerivAt
        (t₀ + t₁ - t) ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _))).deriv
      have h2 := ((hz_cd.differentiable one_ne_zero (x, t₀ + t₁ - t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk ((hasDerivAt_id t).const_sub (t₀ + t₁)))).deriv
      have h1' : deriv (fun r ↦ z (x, r)) (t₀ + t₁ - t) = fderiv ℝ z (x, t₀ + t₁ - t) (0, 1) := h1
      have h2' : deriv (fun s ↦ zRev (x, s)) t = fderiv ℝ z (x, t₀ + t₁ - t) (0, -1) := h2
      have hneg_pair : ((0 : EuclideanSpace ℝ (Fin d)), (-1 : ℝ)) = -(0, (1 : ℝ)) := by
        ext <;> simp
      rw [h2', h1', hneg_pair, map_neg]
    rw [hdt]
    have hgrad : gradient (fun y ↦ zRev (y, t)) x =
        gradient (fun y ↦ z (y, t₀ + t₁ - t)) x := rfl
    rw [hgrad]
    simp only [bRev, rev, Function.comp_apply,
      show -deriv (fun r ↦ z (x, r)) (t₀ + t₁ - t) +
        ⟪b (x, t₀ + t₁ - t), gradient (fun y ↦ z (y, t₀ + t₁ - t)) x⟫ =
        -(deriv (fun r ↦ z (x, r)) (t₀ + t₁ - t) -
          ⟪b (x, t₀ + t₁ - t), gradient (fun y ↦ z (y, t₀ + t₁ - t)) x⟫) by ring,
      abs_neg]
  rw [hleft, hright0, hright1] at hbd
  exact hbd

end ClassicalTransportDuality

/-! ### Lipschitz Semiconcave Hamilton–Jacobi $L^1$ Transport Duality -/

section LipschitzTransportDuality

variable {d : ℕ}

private lemma tendsto_mollifyHamiltonian_of_tendsto {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous H) {R : ℝ} {q : ℕ → EuclideanSpace ℝ (Fin d)}
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq : Tendsto q atTop (𝓝 q₀))
    (hmem : ∀ k, q k ∈ closedBall 0 R) :
    Tendsto (fun k ↦ mollifyHamiltonian H k (q k)) atTop (𝓝 (H q₀)) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_mollifyHamiltonian hH R)
  have hcont := (hH.tendsto q₀).comp hq
  rw [Metric.tendsto_atTop] at hcont ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := hcont (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  calc
    dist (mollifyHamiltonian H k (q k)) (H q₀)
      ≤ dist (mollifyHamiltonian H k (q k)) (H (q k)) + dist (H (q k)) (H q₀) :=
        dist_triangle _ _ _
    _ = dist (H (q k)) (mollifyHamiltonian H k (q k)) + dist (H (q k)) (H q₀) := by
        rw [dist_comm]
    _ < ε / 2 + ε / 2 :=
        add_lt_add (hN₁ k (le_of_max_le_left hk) (q k) (hmem k))
          (hN₂ k (le_of_max_le_right hk))
    _ = ε := add_halves ε

private lemma tendsto_l1_mollifiedResidualDiff {t₀ t₁ : ℝ} (ht_lt : t₀ < t₁)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous H)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu₁_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₁ t x - u₁ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (hu₂_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₂ t x - u₂ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    Tendsto (fun k ↦ ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs ((deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (x, s)) t +
            mollifyHamiltonian H k
              (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, t)) x)) -
          (deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (x, s)) t +
            mollifyHamiltonian H k
              (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, t)) x))))
      atTop (𝓝 (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs ((deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
          (deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x))))) := by
  have ht : t₀ ≤ t₁ := ht_lt.le
  let Q : Set (EuclideanSpace ℝ (Fin d)) := Dynamics.fundamentalCube d
  let I : Set ℝ := Ioo t₀ t₁
  let μQ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  let μI : Measure ℝ := volume.restrict I
  have hfinQ : IsFiniteMeasure μQ :=
    ⟨by rw [Measure.restrict_apply_univ, Dynamics.volume_fundamentalCube]; exact ENNReal.one_lt_top⟩
  have hfinI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_eq : μQ.prod μI = (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict
      (Q ×ˢ I) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let Rk (k : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    abs ((deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2 +
        mollifyHamiltonian H k
          (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, p.2)) p.1)) -
      (deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2 +
        mollifyHamiltonian H k
          (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, p.2)) p.1)))
  let Rlim (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    abs ((deriv (fun s ↦ u₁ s p.1) p.2 + H (gradient (u₁ p.2) p.1)) -
      (deriv (fun s ↦ u₂ s p.1) p.2 + H (gradient (u₂ p.2) p.1)))
  have hcd₁ (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u₁ t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu₁_lip) k
  have hcd₂ (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u₂ t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu₂_lip) k
  have hRk_cont (k : ℕ) : Continuous (Rk k) := by
    have hdt₁ : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2) =
          fun p ↦ fderiv ℝ (spaceTimeMollify u₁ t₀ t₁ k) p (0, 1) := funext fun p ↦
        (((hcd₁ k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [heq]; exact ((hcd₁ k).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdt₂ : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2) =
          fun p ↦ fderiv ℝ (spaceTimeMollify u₂ t₀ t₁ k) p (0, 1) := funext fun p ↦
        (((hcd₂ k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [heq]; exact ((hcd₂ k).continuous_fderiv (by simp)).clm_apply continuous_const
    have hg₁ : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, p.2)) p.1) :=
      (contDiff_spatialGradient (n := 0) ((hcd₁ k).of_le (by simp))).continuous
    have hg₂ : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, p.2)) p.1) :=
      (contDiff_spatialGradient (n := 0) ((hcd₂ k).of_le (by simp))).continuous
    have hHk : Continuous (mollifyHamiltonian H k) := (contDiff_mollifyHamiltonian hH k).continuous
    exact ((hdt₁.add (hHk.comp hg₁)).sub (hdt₂.add (hHk.comp hg₂))).abs
  have hae : ∀ᵐ p ∂(μQ.prod μI), Tendsto (fun k ↦ Rk k p) atTop (𝓝 (Rlim p)) := by
    rw [hprod_eq]
    filter_upwards [ae_tendsto_timeDeriv_spaceTimeMollify ht hKx hKt hu₁_lip,
      ae_tendsto_timeDeriv_spaceTimeMollify ht hKx hKt hu₂_lip,
      ae_tendsto_gradient_spaceTimeMollify ht hKx hKt hu₁_lip,
      ae_tendsto_gradient_spaceTimeMollify ht hKx hKt hu₂_lip] with p ht₁ ht₂ hg₁ hg₂
    have hH₁ := tendsto_mollifyHamiltonian_of_tendsto hH hg₁ fun k ↦
      mem_closedBall_zero_iff.mpr (norm_gradient_spaceTimeMollify_le ht hKx hKt hu₁_lip k p.1 p.2)
    have hH₂ := tendsto_mollifyHamiltonian_of_tendsto hH hg₂ fun k ↦
      mem_closedBall_zero_iff.mpr (norm_gradient_spaceTimeMollify_le ht hKx hKt hu₂_lip k p.1 p.2)
    exact ((ht₁.add hH₁).sub (ht₂.add hH₂)).abs
  obtain ⟨MH, hMH⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Kx + 1)).exists_bound_of_continuousOn
      hH.continuousOn
  let M₀ : ℝ := max MH 0
  have hM₀_ball : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Kx + 1), |H q| ≤ M₀ :=
    fun q hq ↦ (Real.norm_eq_abs _ ▸ hMH q hq).trans (le_max_left _ _)
  have hRk_bd (k : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ‖Rk k p‖ ≤ 2 * (Kt + M₀) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h1 := abs_deriv_spaceTimeMollify_le ht hKx hKt hu₁_lip k p.1 p.2
    have h2 := abs_deriv_spaceTimeMollify_le ht hKx hKt hu₂_lip k p.1 p.2
    have h3 := abs_mollifyHamiltonian_le hM₀_ball k
      (mem_closedBall_zero_iff.mpr
        (norm_gradient_spaceTimeMollify_le ht hKx hKt hu₁_lip k p.1 p.2))
    have h4 := abs_mollifyHamiltonian_le hM₀_ball k
      (mem_closedBall_zero_iff.mpr
        (norm_gradient_spaceTimeMollify_le ht hKx hKt hu₂_lip k p.1 p.2))
    have htri : abs ((deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2 +
          mollifyHamiltonian H k (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, p.2)) p.1)) -
        (deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2 +
          mollifyHamiltonian H k (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, p.2)) p.1))) ≤
        |deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2| +
          |mollifyHamiltonian H k (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, p.2)) p.1)| +
          (|deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2| +
            |mollifyHamiltonian H k
              (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, p.2)) p.1)|) :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    change abs ((deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (p.1, s)) p.2 +
        mollifyHamiltonian H k (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, p.2)) p.1)) -
      (deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (p.1, s)) p.2 +
        mollifyHamiltonian H k (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, p.2)) p.1))) ≤
      2 * (Kt + M₀)
    linarith
  have hRk_meas (k : ℕ) : AEStronglyMeasurable (Rk k) (μQ.prod μI) :=
    (hRk_cont k).aestronglyMeasurable
  have hRlim_meas : AEStronglyMeasurable Rlim (μQ.prod μI) :=
    aestronglyMeasurable_of_tendsto_ae atTop hRk_meas hae
  have hRlim_bd : ∀ᵐ p ∂(μQ.prod μI), ‖Rlim p‖ ≤ 2 * (Kt + M₀) := by
    filter_upwards [hae] with p hp
    exact le_of_tendsto hp.norm (Eventually.of_forall fun k ↦ hRk_bd k p)
  have hRk_int (k : ℕ) : Integrable (Rk k) (μQ.prod μI) :=
    (integrable_const (2 * (Kt + M₀))).mono' (hRk_meas k)
      (Eventually.of_forall fun p ↦ hRk_bd k p)
  have hRlim_int : Integrable Rlim (μQ.prod μI) :=
    (integrable_const (2 * (Kt + M₀))).mono' hRlim_meas hRlim_bd
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (Kt + M₀))
    hRk_meas (integrable_const _) (fun k ↦ Eventually.of_forall fun p ↦ hRk_bd k p) hae
  have hlim_fub : (∫ p, Rlim p ∂(μQ.prod μI)) =
      ∫ t in t₀..t₁, ∫ x in Q, Rlim (x, t) := by
    rw [integral_prod_symm _ hRlim_int, intervalIntegral.integral_of_le ht_lt.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hlim_fub] at htend
  refine htend.congr fun k ↦ ?_
  rw [integral_prod_symm _ (hRk_int k), intervalIntegral.integral_of_le ht_lt.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- **Backward Lipschitz $L^1$ transport duality inequality.** Given `t₀ ≤ t₁`, a convex `C²`
Hamiltonian `H`, and space-time Lipschitz trajectories `u₁, u₂` on `[t₀, t₁]` that satisfy
`IsPeriodicSemiConcaveDiff Csc` in space at every time slice, the terminal $L^1(\mathbb{T}^d)$
difference is controlled by the initial $L^1(\mathbb{T}^d)$ difference plus the $L^1((t_0, t_1)
\times \mathbb{T}^d)$ difference of their forward Hamilton–Jacobi residuals
$\partial_t u_i + H(\nabla u_i)$, amplified by $\exp(\mathrm{transportDivConst}(H, Csc, Kx)
(t_1 - t_0))$. -/
theorem lipschitz_backwardTransportDuality_l1_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_conv : ConvexOn ℝ Set.univ H)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu₁_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₁ t x - u₁ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (hu₂_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₂ t x - u₂ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    {Csc : ℝ}
    (hu₁_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₁ t))
    (hu₂_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₂ t)) :
    ∫ x in Dynamics.fundamentalCube d, |u₁ t₁ x - u₂ t₁ x| ≤
      Real.exp (transportDivConst H Csc Kx * (t₁ - t₀)) *
        ((∫ x in Dynamics.fundamentalCube d, |u₁ t₀ x - u₂ t₀ x|) +
          ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
            abs ((deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
              (deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x)))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp
  let C_div := transportDivConst H Csc Kx
  have hCdiv : 0 ≤ C_div := transportDivConst_nonneg hH_cd Csc hKx
  have hu₁_cont := continuousOn_of_spaceTimeLip hKx hKt hu₁_lip
  have hu₂_cont := continuousOn_of_spaceTimeLip hKx hKt hu₂_lip
  have hu_slice_cont (t : ℝ) (ht_mem : t ∈ Icc t₀ t₁) :
      Continuous (fun x ↦ |u₁ t x - u₂ t x|) :=
    ((hu₁_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht_mem, mem_univ x⟩).sub
      (hu₂_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht_mem, mem_univ x⟩)).abs
  let Ik (k : ℕ) : ℝ := ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
    abs ((deriv (fun s ↦ spaceTimeMollify u₁ t₀ t₁ k (x, s)) t +
        mollifyHamiltonian H k
          (gradient (fun y ↦ spaceTimeMollify u₁ t₀ t₁ k (y, t)) x)) -
      (deriv (fun s ↦ spaceTimeMollify u₂ t₀ t₁ k (x, s)) t +
        mollifyHamiltonian H k
          (gradient (fun y ↦ spaceTimeMollify u₂ t₀ t₁ k (y, t)) x)))
  let Ilim : ℝ := ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
    abs ((deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
      (deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x)))
  let L : ℝ := ∫ x in Dynamics.fundamentalCube d, |u₁ t₁ x - u₂ t₁ x|
  let I0 : ℝ := ∫ x in Dynamics.fundamentalCube d, |u₁ t₀ x - u₂ t₀ x|
  have hstep : ∀ k : ℕ,
      L - (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1) ≤
        Real.exp (C_div * (t₁ - t₀)) * (I0 + 2 * (Kx + Kt) / ((k : ℝ) + 1) + Ik k) := by
    intro k
    let U₁ := spaceTimeMollify u₁ t₀ t₁ k
    let U₂ := spaceTimeMollify u₂ t₀ t₁ k
    let Hk := mollifyHamiltonian H k
    let zk : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ U₁ p - U₂ p
    let bk := linearizedDrift Hk U₁ U₂
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := by positivity
    let ρTk : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ smoothSign δ (zk (x, t₁))
    have hU₁_cd : ContDiff ℝ ∞ U₁ := contDiff_spaceTimeMollify ht hu₁_cont k
    have hU₂_cd : ContDiff ℝ ∞ U₂ := contDiff_spaceTimeMollify ht hu₂_cont k
    have hHk_cd : ContDiff ℝ ∞ Hk := contDiff_mollifyHamiltonian hH_cd.continuous k
    have hzk_cd : ContDiff ℝ ∞ zk := hU₁_cd.sub hU₂_cd
    have hU₁_per : ∀ t, Dynamics.IsLatticePeriodic (fun x ↦ U₁ (x, t)) :=
      isLatticePeriodic_spaceTimeMollify ht (fun s hs ↦ (hu₁_sc s hs).1) k
    have hU₂_per : ∀ t, Dynamics.IsLatticePeriodic (fun x ↦ U₂ (x, t)) :=
      isLatticePeriodic_spaceTimeMollify ht (fun s hs ↦ (hu₂_sc s hs).1) k
    have hzk_per : ∀ t, Dynamics.IsLatticePeriodic (fun x ↦ zk (x, t)) := fun t x m ↦
      congrArg₂ (· - ·) (hU₁_per t x m) (hU₂_per t x m)
    have hbk_cd : ContDiff ℝ 2 bk :=
      contDiff_linearizedDrift (hHk_cd.of_le (by simp)) (hU₁_cd.of_le (by simp))
        (hU₂_cd.of_le (by simp))
    have hbk_per : ∀ t, Dynamics.IsLatticePeriodic (fun x ↦ bk (x, t)) :=
      isLatticePeriodic_linearizedDrift Hk hU₁_per hU₂_per
    have hρTk_cd : ContDiff ℝ 3 ρTk :=
      ((contDiff_smoothSign hδ_pos.ne').comp
        (hzk_cd.comp (contDiff_id.prodMk contDiff_const))).of_le (by simp)
    have hρTk_per : Dynamics.IsLatticePeriodic ρTk := fun x m ↦
      congrArg (smoothSign δ) (hzk_per t₁ x m)
    have hbd := backwardTransportDuality_le ht_lt (hzk_cd.of_le (by simp)) hzk_per hbk_cd hbk_per
      hCdiv (fun x t _ ↦ pointwiseDiv_linearizedDrift_mollify_le hH_cd hH_conv ht hKx hKt
        hu₁_lip hu₂_lip hu₁_sc hu₂_sc k x t) hρTk_cd hρTk_per
      (fun x ↦ abs_smoothSign_le_one δ _)
    have hlhs : L - (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1) ≤
        ∫ x in Dynamics.fundamentalCube d, zk (x, t₁) * ρTk x := by
      have ht₁_mem : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr ht
      have hpt (x : EuclideanSpace ℝ (Fin d)) :
          |u₁ t₁ x - u₂ t₁ x| - (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1) ≤ zk (x, t₁) * ρTk x := by
        have hsgn := abs_sub_le_mul_smoothSign δ (zk (x, t₁))
        rw [abs_of_pos hδ_pos] at hsgn
        have he₁ := abs_spaceTimeMollify_sub_le ht hKx hKt hu₁_lip k x ht₁_mem
        have he₂ := abs_spaceTimeMollify_sub_le ht hKx hKt hu₂_lip k x ht₁_mem
        have htri : |u₁ t₁ x - u₂ t₁ x| - |zk (x, t₁)| ≤
            |U₁ (x, t₁) - u₁ t₁ x| + |U₂ (x, t₁) - u₂ t₁ x| := by
          dsimp only [zk]
          have hsub : (u₁ t₁ x - u₂ t₁ x) - (U₁ (x, t₁) - U₂ (x, t₁)) =
              -(U₁ (x, t₁) - u₁ t₁ x) + (U₂ (x, t₁) - u₂ t₁ x) := by ring
          exact (abs_sub_abs_le_abs_sub _ _).trans
            (hsub ▸ (abs_add_le _ _).trans_eq (by rw [abs_neg]))
        have hδ_eq : δ = 1 / ((k : ℝ) + 1) := (one_div ((k : ℝ) + 1)).symm
        have hcomb : |U₁ (x, t₁) - u₁ t₁ x| + |U₂ (x, t₁) - u₂ t₁ x| + δ ≤
            (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1) := by
          have h12 : |U₁ (x, t₁) - u₁ t₁ x| + |U₂ (x, t₁) - u₂ t₁ x| ≤
              (Kx + Kt) / ((k : ℝ) + 1) + (Kx + Kt) / ((k : ℝ) + 1) := add_le_add he₁ he₂
          have hring : (Kx + Kt) / ((k : ℝ) + 1) + (Kx + Kt) / ((k : ℝ) + 1) +
              1 / ((k : ℝ) + 1) = (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1) := by ring
          linarith
        linarith
      have hint_sub : IntegrableOn
          (fun x ↦ |u₁ t₁ x - u₂ t₁ x| - (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1))
          (Dynamics.fundamentalCube d) volume :=
        (integrableOn_fundamentalCube_of_cont (hu_slice_cont t₁ ht₁_mem)).sub
          (integrableOn_fundamentalCube_of_cont continuous_const)
      have hint_rhs : IntegrableOn (fun x ↦ zk (x, t₁) * ρTk x)
          (Dynamics.fundamentalCube d) volume :=
        integrableOn_fundamentalCube_of_cont <|
          ((hzk_cd.continuous.comp (continuous_id.prodMk continuous_const))).mul hρTk_cd.continuous
      refine (setIntegral_mono_on hint_sub hint_rhs Dynamics.measurableSet_fundamentalCube
        fun x _ ↦ hpt x).trans_eq' ?_
      rw [integral_sub (integrableOn_fundamentalCube_of_cont (hu_slice_cont t₁ ht₁_mem))
        (integrableOn_fundamentalCube_of_cont continuous_const),
        setIntegral_const_fundamentalCube]
    have hI0_le : (∫ x in Dynamics.fundamentalCube d, |zk (x, t₀)|) ≤
        I0 + 2 * (Kx + Kt) / ((k : ℝ) + 1) := by
      have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht
      have hpt (x : EuclideanSpace ℝ (Fin d)) :
          |zk (x, t₀)| ≤ |u₁ t₀ x - u₂ t₀ x| + 2 * (Kx + Kt) / ((k : ℝ) + 1) := by
        have he₁ : |U₁ (x, t₀) - u₁ t₀ x| ≤ (Kx + Kt) / ((k : ℝ) + 1) :=
          abs_spaceTimeMollify_sub_le ht hKx hKt hu₁_lip k x ht₀_mem
        have he₂ : |U₂ (x, t₀) - u₂ t₀ x| ≤ (Kx + Kt) / ((k : ℝ) + 1) :=
          abs_spaceTimeMollify_sub_le ht hKx hKt hu₂_lip k x ht₀_mem
        have htri : |zk (x, t₀)| ≤ |u₁ t₀ x - u₂ t₀ x| +
            (|U₁ (x, t₀) - u₁ t₀ x| + |U₂ (x, t₀) - u₂ t₀ x|) := by
          dsimp only [zk]
          have hrew : U₁ (x, t₀) - U₂ (x, t₀) =
              (u₁ t₀ x - u₂ t₀ x) + ((U₁ (x, t₀) - u₁ t₀ x) - (U₂ (x, t₀) - u₂ t₀ x)) := by ring
          exact hrew ▸ (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
        have h12 : |U₁ (x, t₀) - u₁ t₀ x| + |U₂ (x, t₀) - u₂ t₀ x| ≤
            2 * (Kx + Kt) / ((k : ℝ) + 1) := by
          have hring : (Kx + Kt) / ((k : ℝ) + 1) + (Kx + Kt) / ((k : ℝ) + 1) =
              2 * (Kx + Kt) / ((k : ℝ) + 1) := by ring
          linarith
        linarith
      refine (setIntegral_mono_on
        (integrableOn_fundamentalCube_of_cont
          ((hzk_cd.continuous.comp (continuous_id.prodMk continuous_const)).abs))
        ((integrableOn_fundamentalCube_of_cont (hu_slice_cont t₀ ht₀_mem)).add
          (integrableOn_fundamentalCube_of_cont continuous_const))
        Dynamics.measurableSet_fundamentalCube fun x _ ↦ hpt x).trans_eq ?_
      change (∫ x in Dynamics.fundamentalCube d,
          (|u₁ t₀ x - u₂ t₀ x| + 2 * (Kx + Kt) / ((k : ℝ) + 1))) =
        I0 + 2 * (Kx + Kt) / ((k : ℝ) + 1)
      rw [integral_add (integrableOn_fundamentalCube_of_cont (hu_slice_cont t₀ ht₀_mem))
        (integrableOn_fundamentalCube_of_cont continuous_const),
        setIntegral_const_fundamentalCube]
    have hIk_eq : (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          abs (deriv (fun s ↦ zk (x, s)) t +
            ⟪bk (x, t), gradient (fun y ↦ zk (y, t)) x⟫)) = Ik k := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
      have hd₁ : DifferentiableAt ℝ (fun s ↦ U₁ (x, s)) t :=
        ((hU₁_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
      have hd₂ : DifferentiableAt ℝ (fun s ↦ U₂ (x, s)) t :=
        ((hU₂_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
      have hgx₁ : DifferentiableAt ℝ (fun y ↦ U₁ (y, t)) x :=
        ((hU₁_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)
      have hgx₂ : DifferentiableAt ℝ (fun y ↦ U₂ (y, t)) x :=
        ((hU₂_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)
      have hdt : deriv (fun s ↦ zk (x, s)) t =
          deriv (fun s ↦ U₁ (x, s)) t - deriv (fun s ↦ U₂ (x, s)) t :=
        deriv_sub hd₁ hd₂
      have hgrad : gradient (fun y ↦ zk (y, t)) x =
          gradient (fun y ↦ U₁ (y, t)) x - gradient (fun y ↦ U₂ (y, t)) x :=
        TauCeti.gradient_sub hgx₁ hgx₂
      have hlin := inner_linearizedDrift_grad_sub (hHk_cd.of_le (by simp)) U₁ U₂ (x, t)
      rw [hdt, hgrad, hlin]
      exact congrArg abs (by ring)
    rw [hIk_eq] at hbd
    exact hlhs.trans (hbd.trans (mul_le_mul_of_nonneg_left (add_le_add_left hI0_le _)
      (Real.exp_nonneg _)))
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have herr_lhs : Tendsto (fun k : ℕ ↦ L - (2 * (Kx + Kt) + 1) / ((k : ℝ) + 1)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2 * (Kx + Kt) + 1) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (2 * (Kx + Kt) + 1)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := L)).sub h1
  have herr_rhs : Tendsto (fun k : ℕ ↦
      Real.exp (C_div * (t₁ - t₀)) * (I0 + 2 * (Kx + Kt) / ((k : ℝ) + 1) + Ik k))
      atTop (𝓝 (Real.exp (C_div * (t₁ - t₀)) * (I0 + Ilim))) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * (Kx + Kt) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (2 * (Kx + Kt))
    have hIk := tendsto_l1_mollifiedResidualDiff ht_lt hH_cd.continuous hKx hKt hu₁_lip hu₂_lip
    have hsum : Tendsto (fun k : ℕ ↦ (I0 + 2 * (Kx + Kt) / ((k : ℝ) + 1)) + Ik k)
        atTop (𝓝 ((I0 + 0) + Ilim)) := by
      simpa only [div_eq_mul_inv] using ((tendsto_const_nhds (x := I0)).add h1).add hIk
    simpa [add_assoc] using hsum.const_mul (Real.exp (C_div * (t₁ - t₀)))
  exact le_of_tendsto_of_tendsto herr_lhs herr_rhs (Eventually.of_forall hstep)

private lemma deriv_comp_const_sub_real (f : ℝ → ℝ) (c t : ℝ) :
    deriv (fun s ↦ f (c - s)) t = -deriv f (c - t) := by
  by_cases hdf : DifferentiableAt ℝ f (c - t)
  · have hcomp := (hdf.hasDerivAt.comp t ((hasDerivAt_id t).const_sub c)).deriv
    simpa [Function.comp_def, mul_neg_one] using hcomp
  · have hd_comp : ¬ DifferentiableAt ℝ (fun s ↦ f (c - s)) t := fun h ↦ hdf <| by
      have h_lin : HasDerivAt (fun r : ℝ ↦ c - r) (-1) (c - t) :=
        (hasDerivAt_id (c - t)).const_sub c
      have h' : DifferentiableAt ℝ (fun s ↦ f (c - s)) (c - (c - t)) := by
        simpa only [sub_sub_cancel] using h
      have h2 := h'.comp (c - t) h_lin.differentiableAt
      have heq : ((fun s ↦ f (c - s)) ∘ fun r ↦ c - r) = f := funext fun r ↦ by simp
      rwa [heq] at h2
    rw [deriv_zero_of_not_differentiableAt hd_comp, deriv_zero_of_not_differentiableAt hdf,
      neg_zero]

/-- **Forward Lipschitz $L^1$ transport duality inequality.** Given `t₀ ≤ t₁`, a convex `C²`
Hamiltonian `H`, and space-time Lipschitz trajectories `u₁, u₂` on `[t₀, t₁]` that satisfy
`IsPeriodicSemiConcaveDiff Csc` in space at every time slice, the initial $L^1(\mathbb{T}^d)$
difference is controlled by the terminal $L^1(\mathbb{T}^d)$ difference plus the $L^1((t_0, t_1)
\times \mathbb{T}^d)$ difference of their backward Hamilton–Jacobi residuals
$-\partial_t u_i + H(\nabla u_i)$, amplified by $\exp(\mathrm{transportDivConst}(H, Csc, Kx)
(t_1 - t_0))$. -/
theorem lipschitz_forwardTransportDuality_l1_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_conv : ConvexOn ℝ Set.univ H)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu₁_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₁ t x - u₁ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (hu₂_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₂ t x - u₂ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    {Csc : ℝ}
    (hu₁_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₁ t))
    (hu₂_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₂ t)) :
    ∫ x in Dynamics.fundamentalCube d, |u₁ t₀ x - u₂ t₀ x| ≤
      Real.exp (transportDivConst H Csc Kx * (t₁ - t₀)) *
        ((∫ x in Dynamics.fundamentalCube d, |u₁ t₁ x - u₂ t₁ x|) +
          ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
            abs ((-deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
              (-deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x)))) := by
  let v₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ u₁ (t₀ + t₁ - s) x
  let v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ u₂ (t₀ + t₁ - s) x
  have hrev_mem : ∀ s ∈ Icc t₀ t₁, t₀ + t₁ - s ∈ Icc t₀ t₁ :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hbd := lipschitz_backwardTransportDuality_l1_le ht hH_cd hH_conv hKx hKt
    (u₁ := v₁) (u₂ := v₂)
    (fun t ht_m s hs_m x y ↦ by
      have h1 := hu₁_lip (t₀ + t₁ - t) (hrev_mem t ht_m) (t₀ + t₁ - s) (hrev_mem s hs_m) x y
      rwa [show (t₀ + t₁ - t) - (t₀ + t₁ - s) = -(t - s) by ring, abs_neg] at h1)
    (fun t ht_m s hs_m x y ↦ by
      have h1 := hu₂_lip (t₀ + t₁ - t) (hrev_mem t ht_m) (t₀ + t₁ - s) (hrev_mem s hs_m) x y
      rwa [show (t₀ + t₁ - t) - (t₀ + t₁ - s) = -(t - s) by ring, abs_neg] at h1)
    (fun t ht_m ↦ hu₁_sc (t₀ + t₁ - t) (hrev_mem t ht_m))
    (fun t ht_m ↦ hu₂_sc (t₀ + t₁ - t) (hrev_mem t ht_m))
  have hlhs : (∫ x in Dynamics.fundamentalCube d, |v₁ t₁ x - v₂ t₁ x|) =
      ∫ x in Dynamics.fundamentalCube d, |u₁ t₀ x - u₂ t₀ x| :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
      dsimp only [v₁, v₂]; rw [show t₀ + t₁ - t₁ = t₀ by ring]
  have hrhs0 : (∫ x in Dynamics.fundamentalCube d, |v₁ t₀ x - v₂ t₀ x|) =
      ∫ x in Dynamics.fundamentalCube d, |u₁ t₁ x - u₂ t₁ x| :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
      dsimp only [v₁, v₂]; rw [show t₀ + t₁ - t₀ = t₁ by ring]
  have hrhs1 : (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs ((deriv (fun s ↦ v₁ s x) t + H (gradient (v₁ t) x)) -
          (deriv (fun s ↦ v₂ s x) t + H (gradient (v₂ t) x)))) =
      ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        abs ((-deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
          (-deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x))) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := t₀) (b := t₁) (f := fun t ↦
      ∫ x in Dynamics.fundamentalCube d,
        abs ((-deriv (fun s ↦ u₁ s x) t + H (gradient (u₁ t) x)) -
          (-deriv (fun s ↦ u₂ s x) t + H (gradient (u₂ t) x)))) (t₀ + t₁)
    rw [show t₀ + t₁ - t₁ = t₀ by ring, show t₀ + t₁ - t₀ = t₁ by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦
      setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
    dsimp only [v₁, v₂]
    rw [deriv_comp_const_sub_real (fun s ↦ u₁ s x) (t₀ + t₁) t,
      deriv_comp_const_sub_real (fun s ↦ u₂ s x) (t₀ + t₁) t]
  rw [hlhs, hrhs0, hrhs1] at hbd
  exact hbd

end LipschitzTransportDuality

end Papers.arxiv_2512_24051
