module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiAnnulus
public import Papers.arxiv_2504_17285.Defs

import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2504_17285.BogovskiiOptimal
import Papers.arxiv_2504_17285.PoincareSobolev
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smooth Spherical-Shell Bogovskii Specialization and Radial Cut-Off Fields

This module complements `BogovskiiOptimal` (general bounded connected Lipschitz Lemma 2.1) with
smooth spherical-shell specializations and the radial cut-off and Bogovskii test field construction
(`\eqref{ine2.1}`–`\eqref{ine2.2}`) of Dong–Zhang (`arXiv:2504.17285v1`):

1. **Smooth spherical-shell specialization**: `exists_bogovskii_sphericalShell` for smooth
   compactly supported data $C_{c,0}^\infty(B_R \setminus \overline{B}_{\rho R})$.
2. **Smooth radial shell cut-off $\eta$**: for $R > 0$ and $\frac{3R}{2} \le s < t \le 2R$,
   explicit $C_c^\infty(B_t)$ radial cut-off $\eta$ with derivative bounds.
3. **Bogovskii test field $w$ for $u \cdot \nabla(\eta^2)$**: construction of $w \in C_c^\infty(
   B_t \setminus \overline{B}_{2t/3}; \mathbb{R}^3)$ solving $\mathrm{div} w = u \cdot
   \nabla(\eta^2)$ with scale-invariant $W^{1,q}$ bound.

## Main declarations

* `Papers.«arxiv-2504.17285».exists_bogovskii_sphericalShell`: smooth spherical-shell Bogovskii
  right inverse used for radial test fields.
* `Papers.«arxiv-2504.17285».exists_shell_cutoff`,
  `Papers.«arxiv-2504.17285».exists_bogovskii_cutoff_field`: radial shell cut-off and smooth
  Bogovskii test field $w$.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), `\label{Lem2.1}` (lines 356–367)
  and `\eqref{ine2.1}`–`\eqref{ine2.2}` (lines 390–406).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Smooth Spherical-Shell Bogovskii Specialization -/

section SmoothSphericalShell

private def smoothBogovskiiConstSet (E : Set Euc3) (q : ℝ) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ f : Euc3 → ℝ,
    IsSmoothCompactSupportedOn E f → ∫ x in E, f x = 0 →
    ∃ w : Euc3 → Euc3,
      IsSmoothCompactSupportedOn E (fun x ↦ w x 0) ∧
      IsSmoothCompactSupportedOn E (fun x ↦ w x 1) ∧
      IsSmoothCompactSupportedOn E (fun x ↦ w x 2) ∧
      (∀ x, divVec w x = f x) ∧
      lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict E) ≤
        C * lpNorm f (ENNReal.ofReal q) (volume.restrict E)}

private lemma smoothBogovskiiConstSet_subset_smul {R : ℝ} (hR : 0 < R) (E : Set Euc3) {q : ℝ}
    (hq : 1 < q) :
    smoothBogovskiiConstSet E q ⊆ smoothBogovskiiConstSet (R • E) q := by
  rintro C ⟨hC_nn, hC⟩
  refine ⟨hC_nn, fun f hf hmean ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  let g : Euc3 → ℝ := fun x ↦ R * f (Φ x)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.mul (hf.2.1.comp (contDiff_id.const_smul R))
  have hg_cs : HasCompactSupport g :=
    (hf.1.comp_homeomorph (Homeomorph.smulOfNeZero R hR.ne')).mul_left
  have hg_supp : tsupport g ⊆ E := by
    have hts : tsupport g ⊆ Φ ⁻¹' tsupport f := by
      refine closure_minimal (fun x hx ↦ ?_)
        ((isClosed_tsupport f).preimage (continuous_const_smul R))
      rw [Function.mem_support] at hx
      exact subset_tsupport f fun h0 ↦ hx (by simp [g, h0])
    exact hts.trans ((Set.preimage_mono hf.2.2).trans hpre.subset)
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  have hg_mean : ∫ x in E, g x = 0 := by
    have hint_eq : (∫ x in E, g x) = R * ∫ x in E, f (Φ x) := integral_const_mul R _
    rw [hint_eq, ← he.integral_map, hmap_rest, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul, hmean]
    ring
  obtain ⟨v, hv0, hv1, hv2, hv_div, hv_bd⟩ := hC g ⟨hg_cs, hg_cd, hg_supp⟩ hg_mean
  let w : Euc3 → Euc3 := fun y ↦ v (R⁻¹ • y)
  have hw_coord : ∀ j : Fin 3, IsSmoothCompactSupportedOn (R • E) (fun y ↦ w y j) := by
    intro j
    have hvj : IsSmoothCompactSupportedOn E (fun x ↦ v x j) := by
      fin_cases j <;> assumption
    refine ⟨hvj.1.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')),
      hvj.2.1.comp (contDiff_id.const_smul R⁻¹), ?_⟩
    have hts : tsupport (fun y : Euc3 ↦ v (R⁻¹ • y) j) ⊆
        (fun y : Euc3 ↦ R⁻¹ • y) ⁻¹' tsupport (fun x ↦ v x j) :=
      closure_minimal (fun _ hy ↦ subset_tsupport _ hy)
        ((isClosed_tsupport _).preimage (continuous_const_smul R⁻¹))
    refine hts.trans fun y hy ↦ ⟨R⁻¹ • y, hvj.2.2 hy, smul_inv_smul₀ hR.ne' y⟩
  have hw_cd : ContDiff ℝ ∞ v := by
    rw [show v = fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ v x j by ext x j; rfl]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦
        (by fin_cases j <;> [exact hv0.2.1; exact hv1.2.1; exact hv2.2.1]))
  have hw_fderiv : ∀ y : Euc3, fderiv ℝ w y = R⁻¹ • fderiv ℝ v (R⁻¹ • y) := by
    intro y
    have hs_fd : HasFDerivAt (fun z : Euc3 ↦ R⁻¹ • z)
        (R⁻¹ • ContinuousLinearMap.id ℝ Euc3) y := (hasFDerivAt_id y).const_smul R⁻¹
    have hc := ((hw_cd.differentiable (by simp) _).hasFDerivAt.comp y hs_fd).fderiv
    change fderiv ℝ (v ∘ fun z : Euc3 ↦ R⁻¹ • z) y = _
    rw [hc]
    ext z
    simp
  have hw_div : ∀ y : Euc3, divVec w y = f y := by
    intro y
    have hw_diff : DifferentiableAt ℝ w y :=
      (hw_cd.comp (contDiff_id.const_smul R⁻¹)).differentiable (by simp) y
    have hv_diff : DifferentiableAt ℝ v (R⁻¹ • y) := hw_cd.differentiable (by simp) _
    have hv_r := hv_div (R⁻¹ • y)
    rw [divVec_eq_sum_single hv_diff] at hv_r
    rw [divVec_eq_sum_single hw_diff]
    have hcoord (j : Fin 3) :
        fderiv ℝ (fun z ↦ w z j) y (EuclideanSpace.single j 1) =
          R⁻¹ * fderiv ℝ (fun z ↦ v z j) (R⁻¹ • y) (EuclideanSpace.single j 1) := by
      let projJ : Euc3 →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j
      have hcw : fderiv ℝ (fun z ↦ w z j) y = projJ.comp (fderiv ℝ w y) :=
        (projJ.hasFDerivAt.comp y hw_diff.hasFDerivAt).fderiv
      have hcv : fderiv ℝ (fun z ↦ v z j) (R⁻¹ • y) = projJ.comp (fderiv ℝ v (R⁻¹ • y)) :=
        (projJ.hasFDerivAt.comp (R⁻¹ • y) hv_diff.hasFDerivAt).fderiv
      rw [hcw, hw_fderiv y, hcv]
      simp [projJ, smul_eq_mul]
    simp_rw [hcoord, ← Finset.mul_sum, hv_r]
    dsimp only [g, Φ]
    rw [smul_inv_smul₀ hR.ne' y, inv_mul_cancel_left₀ hR.ne']
  refine ⟨w, hw_coord 0, hw_coord 1, hw_coord 2, hw_div, ?_⟩
  set p_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hv_fderiv_eq : fderiv ℝ v = fun x : Euc3 ↦ R • fderiv ℝ w (R • x) := by
    ext x
    rw [hw_fderiv (R • x), inv_smul_smul₀ hR.ne', smul_inv_smul₀ hR.ne']
  have hlhs_scale : lpNorm (fderiv ℝ v) p_enn (volume.restrict E) =
      R * R ^ (-(3 : ℝ) / q) * lpNorm (fderiv ℝ w) p_enn (volume.restrict (R • E)) := by
    rw [hv_fderiv_eq,
      show (fun x : Euc3 ↦ R • fderiv ℝ w (R • x)) = R • (fun x : Euc3 ↦ fderiv ℝ w (R • x)) by
        rfl,
      lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hR.le,
      lpNorm_comp_smul_eq hR hq0 E (fderiv ℝ w), mul_assoc]
  have hrhs_scale : lpNorm g p_enn (volume.restrict E) =
      R * R ^ (-(3 : ℝ) / q) * lpNorm f p_enn (volume.restrict (R • E)) := by
    rw [show g = R • (fun x : Euc3 ↦ f (R • x)) by rfl,
      lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hR.le,
      lpNorm_comp_smul_eq hR hq0 E f, mul_assoc]
  rw [hlhs_scale, hrhs_scale] at hv_bd
  have hfac_pos : 0 < R * R ^ (-(3 : ℝ) / q) := mul_pos hR (Real.rpow_pos_of_pos hR _)
  nlinarith

private lemma norm_fderiv_le_nine_mul_classicalGrad {w : Euc3 → Euc3} {u : Euc3 → Vec3C}
    (hw_cd : ContDiff ℝ ∞ w) (hu_re : ∀ x j, (u x j).re = w x j) (x : Euc3) :
    ‖fderiv ℝ w x‖ ≤ 9 * ‖TauCeti.PDE.classicalGradVec3C u x‖ := by
  have hw_diff : DifferentiableAt ℝ w x := hw_cd.differentiable (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hz_sum : z = ∑ k : Fin 3, z k • EuclideanSpace.single k (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  have hvec_le (v : Euc3) : ‖v‖ ≤ ∑ j : Fin 3, |v j| := by
    calc ‖v‖ = ‖∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ)‖ := by
          congr 1; ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
      _ ≤ ∑ j : Fin 3, ‖v j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have hzk (k : Fin 3) : |z k| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z k
  have hentry (j k : Fin 3) :
      |fderiv ℝ w x (EuclideanSpace.single k 1) j| ≤ ‖TauCeti.PDE.classicalGradVec3C u x‖ := by
    let projJ : Euc3 →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j
    have hcomp : fderiv ℝ (fun y ↦ (w y).ofLp j) x = projJ.comp (fderiv ℝ w x) :=
      (projJ.hasFDerivAt.comp x hw_diff.hasFDerivAt).fderiv
    have hpd_eq : fderiv ℝ w x (EuclideanSpace.single k 1) j =
        partialDerivReal k (fun y ↦ (u y j).re) x := by
      simp_rw [hu_re]
      rw [partialDerivReal_apply, hcomp]
      simp [projJ, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rw [hpd_eq]
    have hle_c : |partialDerivReal k (fun y ↦ (u y j).re) x| ≤
        ‖TauCeti.PDE.classicalGradVec3C u x (j, k)‖ := by
      have hre := Complex.abs_re_le_norm (TauCeti.PDE.classicalGradVec3C u x (j, k))
      have hre_eq : (TauCeti.PDE.classicalGradVec3C u x (j, k)).re =
          partialDerivReal k (fun y ↦ (u y j).re) x := by
        rw [TauCeti.PDE.classicalGradVec3C_apply]; simp
      rwa [hre_eq] at hre
    exact hle_c.trans (PiLp.norm_apply_le (p := 2) (TauCeti.PDE.classicalGradVec3C u x) (j, k))
  calc ‖fderiv ℝ w x z‖
      ≤ ∑ j : Fin 3, |fderiv ℝ w x z j| := hvec_le _
    _ = ∑ j : Fin 3, |∑ k : Fin 3, z k * fderiv ℝ w x (EuclideanSpace.single k 1) j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [hz_sum, map_sum]
        simp [map_smul, smul_eq_mul]
    _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, |z k| * |fderiv ℝ w x (EuclideanSpace.single k 1) j| :=
        Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖z‖ * ‖TauCeti.PDE.classicalGradVec3C u x‖ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul (hzk k) (hentry j k) (abs_nonneg _) (norm_nonneg _)
    _ = 9 * ‖TauCeti.PDE.classicalGradVec3C u x‖ * ‖z‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Bogovskii divergence right inverse on open spherical shells (Lemma 2.1):**
for any $0 < \rho < 1$ and $1 < q < \infty$, there exists a constant $C > 0$ depending only on
$\rho$ and $q$ (invariant under simultaneous rescaling of radii by $R > 0$) such that every
smooth compactly supported zero-mean function $f \in C_{c,0}^\infty(B_R \setminus
\overline{B}_{\rho R})$ admits a smooth compactly supported vector field
$w \in C_c^\infty(B_R \setminus \overline{B}_{\rho R}; \mathbb{R}^3)$ with
$\mathrm{div} w = f$ and
$\|\nabla w\|_{L^q(B_R \setminus \overline{B}_{\rho R})} \le C
\|f\|_{L^q(B_R \setminus \overline{B}_{\rho R})}$. -/
theorem exists_bogovskii_sphericalShell {ρ q : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {_R : ℝ} (_hR : 0 < _R) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsSmoothCompactSupportedOn (Metric.ball 0 _R \ Metric.closedBall 0 (ρ * _R)) f →
      (∫ x in Metric.ball 0 _R \ Metric.closedBall 0 (ρ * _R), f x = 0) →
      ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ Metric.ball 0 _R \ Metric.closedBall 0 (ρ * _R) ∧
        (∀ x, divVec w x = f x) ∧
        lpNorm (fderiv ℝ w) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball 0 _R \ Metric.closedBall 0 (ρ * _R))) ≤
          C * lpNorm f (ENNReal.ofReal q)
            (volume.restrict (Metric.ball 0 _R \ Metric.closedBall 0 (ρ * _R))) := by
  let A₁ : Set Euc3 := TauCeti.PDE.sphericalShell 3 ρ 1
  have hA₁_eq : A₁ = Metric.ball 0 1 \ Metric.closedBall 0 ρ := by
    ext x
    simp [A₁, TauCeti.PDE.mem_sphericalShell, and_comm]
  have hA₁_open : IsOpen A₁ := TauCeti.PDE.isOpen_sphericalShell 3 ρ 1
  obtain ⟨C₁, _, B, hC₁_pos, _, _, hsmooth, hsmoothTest, _⟩ :=
    TauCeti.PDE.bogovskii_annular_divergence_lift_proof hρ0 hρ1 hq
  have hmem₁ : 9 * C₁ + 1 ∈ smoothBogovskiiConstSet A₁ q := by
    refine ⟨by positivity, fun f hf hmean ↦ ?_⟩
    let hC : Euc3 → ℂ := fun x ↦ (f x : ℂ)
    have hhC_re : IsSmoothCompactSupportedOn A₁ (fun x ↦ (hC x).re) := by simpa [hC] using hf
    have hhC_im : IsSmoothCompactSupportedOn A₁ (fun x ↦ (hC x).im) := by
      have him0 : (fun x ↦ (hC x).im) = 0 := by ext x; simp [hC]
      rw [him0]
      exact ⟨HasCompactSupport.zero, contDiff_const, by rw [tsupport_zero]; exact empty_subset _⟩
    have hhC_int : Integrable f (volume.restrict A₁) :=
      (hf.2.1.continuous.integrable_of_hasCompactSupport hf.1).integrableOn
    have hhC_mean : TauCeti.PDE.IsZeroMeanOn A₁ hC := by
      refine ⟨Complex.ofRealCLM.integrable_comp hhC_int, ?_⟩
      change ∫ x in A₁, Complex.ofRealCLM (f x) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hhC_int, hmean, map_zero]
    have hhC_lp : MemLp hC (ENNReal.ofReal q) (volume.restrict A₁) :=
      ((Complex.ofRealCLM.contDiff.comp hf.2.1).continuous.memLp_of_hasCompactSupport
        (hf.1.comp_left Complex.ofReal_zero)).restrict A₁
    have htest := hsmoothTest hC hhC_re hhC_im hhC_mean
    obtain ⟨_, DBh, _, hdiv_ae, _, _, hbd_c, h2nd_all⟩ := hsmooth hC hhC_mean hhC_lp
    let w : Euc3 → Euc3 := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (B hC x j).re
    have hw_coord : ∀ j : Fin 3, IsSmoothCompactSupportedOn A₁ (fun x ↦ w x j) :=
      fun j ↦ (htest j).1
    have hw_cd : ContDiff ℝ ∞ w :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun j ↦ (hw_coord j).2.1)
    have hw_tsupp : tsupport w ⊆ A₁ := by
      have hK_cl : IsClosed (⋃ j : Fin 3, tsupport (fun x ↦ w x j)) :=
        isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
      have hsub : tsupport w ⊆ ⋃ j : Fin 3, tsupport (fun x ↦ w x j) := by
        refine closure_minimal (fun x hx ↦ ?_) hK_cl
        rw [Function.mem_support] at hx
        have hj : ∃ j : Fin 3, w x j ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
        rcases hj with ⟨j, hxj⟩
        exact mem_iUnion.mpr ⟨j, subset_tsupport _ hxj⟩
      exact hsub.trans (iUnion_subset fun j ↦ (hw_coord j).2.2)
    have hDBh_ae : DBh =ᵐ[volume.restrict A₁] TauCeti.PDE.classicalGradVec3C (B hC) := by
      let Dh : Euc3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k f x : ℂ)
      have hDh_wk (Ω : Set Euc3) : HasWeakGradScalarOn Ω hC Dh :=
        hasWeakGradScalarOn_iff.mpr fun k ↦
          ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k) hf.2.1).congr_ae
              EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ by simp [Dh])),
            hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k)⟩
      have hDh_out : ∀ x ∉ A₁, hC x = 0 ∧ Dh x = 0 := by
        intro x hx
        refine ⟨by simp [hC, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf.2.2 hm)], ?_⟩
        ext k
        have hk0 : partialDerivReal k f x = 0 := by
          rw [partialDerivReal_apply, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hf.2.2 hm)]
          simp
        simp only [Dh, hk0, Complex.ofReal_zero, WithLp.ofLp_zero, Pi.zero_apply]
      have hDh_cd : ContDiff ℝ ∞ Dh :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp
          (contDiff_pi.mpr fun k ↦ Complex.ofRealCLM.contDiff.comp (hf.partialDerivReal k).2.1)
      have hDh_cs : HasCompactSupport Dh := by
        refine HasCompactSupport.of_support_subset_isCompact hf.1.isCompact fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        by_contra hnot
        apply hx; ext k
        have hk0 : partialDerivReal k f x = 0 := by
          rw [partialDerivReal_apply, fderiv_of_notMem_tsupport ℝ hnot]
          simp
        simp only [Dh, hk0, Complex.ofReal_zero, WithLp.ofLp_zero, Pi.zero_apply]
      have hDh_lp : MemLp Dh (ENNReal.ofReal q) (volume.restrict A₁) :=
        (hDh_cd.continuous.memLp_of_hasCompactSupport hDh_cs).restrict A₁
      obtain ⟨_, h2nd, _⟩ := h2nd_all Dh (hDh_wk A₁) hDh_out (hDh_wk univ) hDh_lp
      exact h2nd.1.ae_eq hA₁_open
        (TauCeti.PDE.hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn htest).1
    have hdiv_all : ∀ x, divVec w x = f x := by
      have hdiv_ae_real : (fun x ↦ divVec w x) =ᵐ[volume.restrict A₁] f := by
        filter_upwards [hdiv_ae, hDBh_ae] with x hx hDB
        rw [hDB] at hx
        have hre := congrArg Complex.re hx
        rw [Complex.ofReal_re, TauCeti.PDE.divOfGrad_def, Fin.sum_univ_three,
          Complex.add_re, Complex.add_re] at hre
        rw [divVec_eq_sum_single (hw_cd.differentiable (by simp) x), Fin.sum_univ_three]
        have hcoord_pd (j : Fin 3) :
            fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single j 1) =
              (TauCeti.PDE.classicalGradVec3C (B hC) x (j, j)).re := by
          rw [TauCeti.PDE.classicalGradVec3C_apply, partialDerivReal_apply]
          simp [w]
        rw [hcoord_pd 0, hcoord_pd 1, hcoord_pd 2]
        exact hre
      have hdiv_cont : Continuous (fun x ↦ divVec w x) := by
        have hc (j : Fin 3) :
            Continuous (fun x ↦ fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single j 1)) :=
          (((hw_coord j).2.1.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous).clm_apply
            continuous_const
        have heq : (fun x ↦ divVec w x) = fun x ↦
            (fderiv ℝ (fun y ↦ w y 0) x (EuclideanSpace.single 0 1) +
              fderiv ℝ (fun y ↦ w y 1) x (EuclideanSpace.single 1 1)) +
              fderiv ℝ (fun y ↦ w y 2) x (EuclideanSpace.single 2 1) := funext fun x ↦ by
          rw [divVec_eq_sum_single (hw_cd.differentiable (by simp) x), Fin.sum_univ_three]
        rw [heq]
        exact ((hc 0).add (hc 1)).add (hc 2)
      have h_eq_on : EqOn (fun x ↦ divVec w x) f A₁ :=
        Measure.eqOn_open_of_ae_eq hdiv_ae_real hA₁_open hdiv_cont.continuousOn
          hf.2.1.continuous.continuousOn
      intro x
      by_cases hx : x ∈ A₁
      · exact h_eq_on hx
      · have hwx : x ∉ tsupport w := fun hm ↦ hx (hw_tsupp hm)
        have hfx : x ∉ tsupport f := fun hm ↦ hx (hf.2.2 hm)
        have hwd : DifferentiableAt ℝ w x := hw_cd.differentiable (by simp) x
        have hdiv0 : divVec w x = 0 := by
          rw [divVec_eq_sum_single hwd]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hwj : x ∉ tsupport (fun y ↦ w y j) := fun hm ↦ hx ((hw_coord j).2.2 hm)
          rw [fderiv_of_notMem_tsupport ℝ hwj]; simp
        rw [hdiv0, image_eq_zero_of_notMem_tsupport hfx]
    have hgrad_bd : lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict A₁) ≤
        (9 * C₁ + 1) * lpNorm f (ENNReal.ofReal q) (volume.restrict A₁) := by
      have hpt : ∀ x, ‖fderiv ℝ w x‖ ≤ 9 * ‖TauCeti.PDE.classicalGradVec3C (B hC) x‖ :=
        norm_fderiv_le_nine_mul_classicalGrad hw_cd (fun _ _ ↦ rfl)
      have hmem_cg := (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp (U := A₁) htest
        (ENNReal.ofReal q)).2.1
      have hlp1 : lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict A₁) ≤
          9 * lpNorm (TauCeti.PDE.classicalGradVec3C (B hC)) (ENNReal.ofReal q)
            (volume.restrict A₁) := by
        have hw_meas : AEStronglyMeasurable (fderiv ℝ w) (volume.restrict A₁) :=
          ((hw_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous.aestronglyMeasurable).restrict
        have h1 : eLpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict A₁) ≤
            eLpNorm (fun x ↦ (9 : ℝ) * ‖TauCeti.PDE.classicalGradVec3C (B hC) x‖)
              (ENNReal.ofReal q) (volume.restrict A₁) :=
          eLpNorm_mono_real hw_meas hpt
        have h2 : eLpNorm (fun x ↦ (9 : ℝ) * ‖TauCeti.PDE.classicalGradVec3C (B hC) x‖)
            (ENNReal.ofReal q) (volume.restrict A₁) =
            ENNReal.ofReal 9 * eLpNorm (TauCeti.PDE.classicalGradVec3C (B hC))
              (ENNReal.ofReal q) (volume.restrict A₁) := by
          rw [show (fun x ↦ (9 : ℝ) * ‖TauCeti.PDE.classicalGradVec3C (B hC) x‖) =
                (9 : ℝ) • (fun x ↦ ‖TauCeti.PDE.classicalGradVec3C (B hC) x‖) by rfl,
              eLpNorm_const_smul, Real.eNorm_of_nonneg (by norm_num),
              eLpNorm_norm (TauCeti.PDE.classicalGradVec3C (B hC)) hmem_cg.aestronglyMeasurable]
        have htr_m := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_cg.eLpNorm_lt_top.ne) (h1.trans_eq h2)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr_m
      have hlp2 : lpNorm (TauCeti.PDE.classicalGradVec3C (B hC)) (ENNReal.ofReal q)
          (volume.restrict A₁) = lpNorm DBh (ENNReal.ofReal q) (volume.restrict A₁) := by
        rw [lpNorm, lpNorm, eLpNorm_congr_ae hDBh_ae.symm]
      have hlp3 : lpNorm hC (ENNReal.ofReal q) (volume.restrict A₁) =
          lpNorm f (ENNReal.ofReal q) (volume.restrict A₁) := by
        rw [lpNorm, lpNorm]
        exact congrArg ENNReal.toReal
          (eLpNorm_congr_norm_ae hhC_lp.aestronglyMeasurable
            hf.2.1.continuous.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall fun x ↦ by simp [hC, Complex.norm_real]))
      have hlp_f_nn : 0 ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict A₁) := lpNorm_nonneg
      nlinarith [lpNorm_nonneg (f := B hC) (p := ENNReal.ofReal q) (μ := volume.restrict A₁)]
    exact ⟨w, hw_coord 0, hw_coord 1, hw_coord 2, hdiv_all, hgrad_bd⟩
  refine ⟨9 * C₁ + 1, by positivity, fun {R} hR f hf hmean ↦ ?_⟩
  have hsmul : R • A₁ = Metric.ball 0 R \ Metric.closedBall 0 (ρ * R) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', hA₁_eq]
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_lt_iff₀ hR, mul_one, and_comm]
    rw [inv_mul_le_iff₀ hR, mul_comm R ρ]
  have hmemR := smoothBogovskiiConstSet_subset_smul hR A₁ hq hmem₁
  obtain ⟨w, hw0, hw1, hw2, hw_div, hw_bd⟩ := hmemR.2 f (hsmul ▸ hf) (hsmul ▸ hmean)
  have hw_cd : ContDiff ℝ ∞ w := by
    rw [show w = fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ w x j by ext x j; rfl]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦
        (by fin_cases j <;> [exact hw0.2.1; exact hw1.2.1; exact hw2.2.1]))
  have hsub_union : tsupport w ⊆ ⋃ j : Fin 3, tsupport (fun x ↦ w x j) := by
    refine closure_minimal (fun x hx ↦ ?_)
      (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
    rw [Function.mem_support] at hx
    have hj : ∃ j : Fin 3, w x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
    rcases hj with ⟨j, hxj⟩
    exact mem_iUnion.mpr ⟨j, subset_tsupport _ hxj⟩
  have hw_tsupp : tsupport w ⊆ Metric.ball 0 R \ Metric.closedBall 0 (ρ * R) :=
    hsub_union.trans (iUnion_subset fun j ↦
      by fin_cases j <;> [exact hsmul ▸ hw0.2.2; exact hsmul ▸ hw1.2.2; exact hsmul ▸ hw2.2.2])
  have hw_cs : HasCompactSupport w := by
    have hK : IsCompact (⋃ j : Fin 3, tsupport (fun x ↦ w x j)) :=
      isCompact_iUnion fun j ↦
        (by fin_cases j <;> [exact hw0.1.isCompact; exact hw1.1.isCompact; exact hw2.1.isCompact])
    exact HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport w).trans hsub_union)
  exact ⟨w, hw_cd, hw_cs, hw_tsupp, hw_div, hsmul ▸ hw_bd⟩

end SmoothSphericalShell

/-! ## Section 2: Smooth Radial Cut-Off and Bogovskii Test Field -/

section CutoffAndBogovskiiField

private def radialTransBump : ContDiffBump (-1 : ℝ) :=
  ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

private def radialTrans : ℝ → ℝ := fun τ ↦
  if τ ≤ 0 then 1 else radialTransBump τ

private lemma radialTrans_eq_one_of_le {τ : ℝ} (hτ : τ ≤ 1 / 4) : radialTrans τ = 1 := by
  dsimp only [radialTrans]
  split_ifs with h0
  · rfl
  · push Not at h0
    exact radialTransBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (by linarith)]
      dsimp only [radialTransBump]; linarith)

private lemma radialTrans_eq_zero_of_ge {τ : ℝ} (hτ : 3 / 4 ≤ τ) : radialTrans τ = 0 := by
  dsimp only [radialTrans]
  split_ifs with h0
  · linarith
  · exact radialTransBump.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      dsimp only [radialTransBump]; linarith)

private lemma radialTrans_nonneg (τ : ℝ) : 0 ≤ radialTrans τ := by
  dsimp only [radialTrans]; split_ifs
  · exact zero_le_one
  · exact radialTransBump.nonneg

private lemma radialTrans_le_one (τ : ℝ) : radialTrans τ ≤ 1 := by
  dsimp only [radialTrans]; split_ifs
  · exact le_rfl
  · exact radialTransBump.le_one

private lemma contDiff_radialTrans : ContDiff ℝ ∞ radialTrans := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  by_cases hlt : τ < 1 / 4
  · have hev : radialTrans =ᶠ[𝓝 τ] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x (hx : x < 1 / 4) ↦
        radialTrans_eq_one_of_le hx.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hev : radialTrans =ᶠ[𝓝 τ] radialTransBump :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show (0 : ℝ) < τ by linarith))
        fun x (hx : (0 : ℝ) < x) ↦ by
          dsimp only [radialTrans]
          rw [ite_eq_right_iff]
          intro hle; linarith
    exact radialTransBump.contDiff.contDiffAt.congr_of_eventuallyEq hev

private lemma exists_radialTrans_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      (∀ τ : ℝ, |deriv radialTrans τ| ≤ M₁) ∧
      (∀ τ : ℝ, |deriv (deriv radialTrans) τ| ≤ M₂) := by
  have hcd1 : ContDiff ℝ ∞ (deriv radialTrans) :=
    (contDiff_infty_iff_deriv.mp contDiff_radialTrans).2
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv radialTrans)) :=
    (contDiff_infty_iff_deriv.mp hcd1).2
  have hcs1 : HasCompactSupport (deriv radialTrans) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))) fun τ hτ ↦ ?_
    rw [Function.mem_support] at hτ
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hev : radialTrans =ᶠ[𝓝 τ] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds (hlt.trans (by norm_num)))
          fun x (hx : x < 1 / 4) ↦ radialTrans_eq_one_of_le hx.le
      exact hτ (by rw [hev.deriv_eq, deriv_const])
    · by_contra hgt; push Not at hgt
      have hev : radialTrans =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ((show (3 / 4 : ℝ) < 1 by norm_num).trans hgt))
          fun x (hx : 3 / 4 < x) ↦ radialTrans_eq_zero_of_ge hx.le
      exact hτ (by rw [hev.deriv_eq, deriv_const])
  have hcs2 : HasCompactSupport (deriv (deriv radialTrans)) := hcs1.deriv
  obtain ⟨x₁, hx₁⟩ := (hcd1.continuous.norm).exists_forall_ge_of_hasCompactSupport hcs1.norm
  obtain ⟨x₂, hx₂⟩ := (hcd2.continuous.norm).exists_forall_ge_of_hasCompactSupport hcs2.norm
  rw [Real.norm_eq_abs] at hx₁ hx₂
  refine ⟨|deriv radialTrans x₁| + 1, |deriv (deriv radialTrans) x₂| + 1,
    by positivity, by positivity,
    fun τ ↦ (hx₁ τ).trans (by linarith), fun τ ↦ (hx₂ τ).trans (by linarith)⟩

private lemma contDiffAt_norm_euc3 {z : Euc3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Euc3 ↦ ‖y‖) z := by
  have hinner : ContDiff ℝ ∞ (fun y : Euc3 ↦ ⟪y, y⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
  have hsqrt := hinner.contDiffAt.sqrt (inner_self_ne_zero.mpr hz)
  convert hsqrt using 1
  ext y
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]

private lemma hasFDerivAt_norm_euc3 {z : Euc3} (hz : z ≠ 0) :
    HasFDerivAt (fun y : Euc3 ↦ ‖y‖) ((‖z‖⁻¹ : ℝ) • innerSL ℝ z) z := by
  have hinner : HasFDerivAt (fun y : Euc3 ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ z) z := by
    convert ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)) using 1
    · ext v; rfl
    · ext v
      change ((2 : ℝ) • innerSL ℝ z) v = fderivInnerCLM ℝ (z, z) (v, v)
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, fderivInnerCLM_apply,
        real_inner_comm, two_mul]
  have hsqrt := hinner.sqrt (inner_self_ne_zero.mpr hz)
  convert hsqrt using 1
  · ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  · ext v
    simp only [smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    field_simp [norm_ne_zero_iff.mpr hz]

private lemma radialShell_fderiv_bound {M₁ s δ : ℝ} (hM₁ : 0 < M₁) (hδ : 0 < δ) (hδ_le_s : δ ≤ s)
    (hbd1 : ∀ τ : ℝ, |deriv radialTrans τ| ≤ M₁) (x : Euc3) :
    ‖fderiv ℝ (fun y : Euc3 ↦ radialTrans ((‖y‖ - s) / δ)) x‖ ≤ M₁ / δ := by
  let η : Euc3 → ℝ := fun y ↦ radialTrans ((‖y‖ - s) / δ)
  have hs_pos : 0 < s := lt_of_lt_of_le hδ hδ_le_s
  by_cases hlt : ‖x‖ < s
  · have hx_ball : x ∈ Metric.ball (0 : Euc3) s := by simpa [Metric.mem_ball] using hlt
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact radialTrans_eq_one_of_le ((div_le_iff₀ hδ).mpr (by linarith))
    have hfd0 : fderiv ℝ η x = 0 := by simp [hev.fderiv_eq]
    change ‖fderiv ℝ η x‖ ≤ M₁ / δ
    rw [hfd0, norm_zero]
    positivity
  · push Not at hlt
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnorm_fd := hasFDerivAt_norm_euc3 hx0
    have harg_fd : HasFDerivAt (fun y : Euc3 ↦ (‖y‖ - s) / δ)
        ((δ⁻¹ * ‖x‖⁻¹) • (innerSL ℝ x)) x := by
      convert ((hnorm_fd.sub (hasFDerivAt_const s x)).mul_const δ⁻¹) using 1
      · ext v; exact div_eq_mul_inv _ _
      · ext v; simp only [sub_zero, smul_apply, smul_eq_mul]; ring
    have hg_deriv : HasDerivAt radialTrans (deriv radialTrans ((‖x‖ - s) / δ))
        ((‖x‖ - s) / δ) :=
      (contDiff_radialTrans.differentiable (by simp) _).hasDerivAt
    have hη_fd : fderiv ℝ η x =
        deriv radialTrans ((‖x‖ - s) / δ) • ((δ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) := by
      change fderiv ℝ (radialTrans ∘ fun y : Euc3 ↦ (‖y‖ - s) / δ) x = _
      exact (hg_deriv.comp_hasFDerivAt x harg_fd).fderiv
    change ‖fderiv ℝ η x‖ ≤ M₁ / δ
    rw [hη_fd]
    have hnorm_in : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v
    have hop : ‖deriv radialTrans ((‖x‖ - s) / δ) •
        ((δ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x)‖ ≤
        |deriv radialTrans ((‖x‖ - s) / δ)| * (δ⁻¹ * ‖x‖⁻¹ * ‖innerSL ℝ x‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [abs_of_pos (inv_pos.mpr hδ), abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))]
      have hv_le := (innerSL ℝ x).le_opNorm v
      rw [Real.norm_eq_abs] at hv_le
      calc |deriv radialTrans ((‖x‖ - s) / δ)| * (δ⁻¹ * ‖x‖⁻¹ * |(innerSL ℝ x) v|)
          ≤ |deriv radialTrans ((‖x‖ - s) / δ)| * (δ⁻¹ * ‖x‖⁻¹ * (‖innerSL ℝ x‖ * ‖v‖)) := by
            gcongr
        _ = |deriv radialTrans ((‖x‖ - s) / δ)| * (δ⁻¹ * ‖x‖⁻¹ * ‖innerSL ℝ x‖) * ‖v‖ := by
            ring
    have hratio : δ⁻¹ * ‖x‖⁻¹ * ‖innerSL ℝ x‖ ≤ δ⁻¹ := by
      calc δ⁻¹ * ‖x‖⁻¹ * ‖innerSL ℝ x‖
          ≤ δ⁻¹ * ‖x‖⁻¹ * ‖x‖ := by gcongr
        _ = δ⁻¹ * (‖x‖⁻¹ * ‖x‖) := by ring
        _ = δ⁻¹ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
    calc ‖deriv radialTrans ((‖x‖ - s) / δ) • ((δ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x)‖
        ≤ |deriv radialTrans ((‖x‖ - s) / δ)| * (δ⁻¹ * ‖x‖⁻¹ * ‖innerSL ℝ x‖) := hop
      _ ≤ M₁ * δ⁻¹ := mul_le_mul (hbd1 _) hratio (by positivity) hM₁.le
      _ = M₁ / δ := (div_eq_mul_inv M₁ δ).symm

private lemma radialShell_fderiv2_bound {M₁ M₂ s δ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hδ : 0 < δ) (hδ_le_s : δ ≤ s)
    (hbd1 : ∀ τ : ℝ, |deriv radialTrans τ| ≤ M₁)
    (hbd2 : ∀ τ : ℝ, |deriv (deriv radialTrans) τ| ≤ M₂) (x : Euc3) :
    ‖fderiv ℝ (fderiv ℝ (fun y : Euc3 ↦ radialTrans ((‖y‖ - s) / δ))) x‖ ≤
      (M₂ + 2 * M₁) / δ ^ 2 := by
  let η : Euc3 → ℝ := fun y ↦ radialTrans ((‖y‖ - s) / δ)
  have hs_pos : 0 < s := lt_of_lt_of_le hδ hδ_le_s
  change ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ (M₂ + 2 * M₁) / δ ^ 2
  by_cases hlt : ‖x‖ < s
  · have hx_ball : x ∈ Metric.ball (0 : Euc3) s := by simpa [Metric.mem_ball] using hlt
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact radialTrans_eq_one_of_le ((div_le_iff₀ hδ).mpr (by linarith))
    have hev_fd : fderiv ℝ η =ᶠ[𝓝 x] fun _ ↦ (0 : Euc3 →L[ℝ] ℝ) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      simp [hy.fderiv_eq]
    rw [hev_fd.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · push Not at hlt
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hopen_out : IsOpen {y : Euc3 | s / 2 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hx_out : x ∈ {y : Euc3 | s / 2 < ‖y‖} := by
      change s / 2 < ‖x‖; linarith
    have hev_fd : fderiv ℝ η =ᶠ[𝓝 x] fun y : Euc3 ↦
        (deriv radialTrans ((‖y‖ - s) / δ) * δ⁻¹ * ‖y‖⁻¹) • innerSL ℝ y := by
      filter_upwards [hopen_out.mem_nhds hx_out] with y hy
      have hy_gt : s / 2 < ‖y‖ := hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hnorm_fd := hasFDerivAt_norm_euc3 hy0
      have harg_fd : HasFDerivAt (fun z : Euc3 ↦ (‖z‖ - s) / δ)
          ((δ⁻¹ * ‖y‖⁻¹) • innerSL ℝ y) y := by
        convert ((hnorm_fd.sub (hasFDerivAt_const s y)).mul_const δ⁻¹) using 1
        · ext v; exact div_eq_mul_inv _ _
        · ext v; simp only [sub_zero, smul_apply, smul_eq_mul]; ring
      have hg_deriv : HasDerivAt radialTrans (deriv radialTrans ((‖y‖ - s) / δ))
          ((‖y‖ - s) / δ) :=
        (contDiff_radialTrans.differentiable (by simp) _).hasDerivAt
      change fderiv ℝ (radialTrans ∘ fun z : Euc3 ↦ (‖z‖ - s) / δ) y = _
      rw [(hg_deriv.comp_hasFDerivAt y harg_fd).fderiv]
      ext v; simp [mul_assoc]
    rw [hev_fd.fderiv_eq]
    have hnorm_fd := hasFDerivAt_norm_euc3 hx0
    have harg_fd : HasFDerivAt (fun y : Euc3 ↦ (‖y‖ - s) / δ)
        ((δ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      convert ((hnorm_fd.sub (hasFDerivAt_const s x)).mul_const δ⁻¹) using 1
      · ext v; exact div_eq_mul_inv _ _
      · ext v; simp only [sub_zero, smul_apply, smul_eq_mul]; ring
    have hg1_deriv : HasDerivAt (deriv radialTrans)
        (deriv (deriv radialTrans) ((‖x‖ - s) / δ)) ((‖x‖ - s) / δ) := by
      have hcd1 : ContDiff ℝ ∞ (deriv radialTrans) :=
        (contDiff_infty_iff_deriv.mp contDiff_radialTrans).2
      exact (hcd1.differentiable (by simp) _).hasDerivAt
    have hinv_fd : HasFDerivAt (fun y : Euc3 ↦ ‖y‖⁻¹)
        (-(‖x‖ ^ 2)⁻¹ • ((‖x‖⁻¹ : ℝ) • innerSL ℝ x)) x :=
      (hasDerivAt_inv (norm_ne_zero_iff.mpr hx0)).comp_hasFDerivAt x hnorm_fd
    have hsc_fd : HasFDerivAt
        (fun y : Euc3 ↦ deriv radialTrans ((‖y‖ - s) / δ) * δ⁻¹ * ‖y‖⁻¹)
        ((deriv radialTrans ((‖x‖ - s) / δ) * δ⁻¹) •
            (-(‖x‖ ^ 2)⁻¹ • ((‖x‖⁻¹ : ℝ) • innerSL ℝ x)) +
          ‖x‖⁻¹ •
            (δ⁻¹ • (deriv (deriv radialTrans) ((‖x‖ - s) / δ) •
              ((δ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x)))) x := by
      convert (((hg1_deriv.comp_hasFDerivAt x harg_fd).mul_const δ⁻¹).mul hinv_fd) using 1
      · ext y; simp
      · ext v; simp
    have hin_fd : HasFDerivAt (fun y : Euc3 ↦ innerSL ℝ y) (innerSL ℝ) x :=
      (innerSL ℝ).hasFDerivAt
    rw [fderiv_fun_smul hsc_fd.differentiableAt hin_fd.differentiableAt]
    have hnorm_in : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v
    have hnorm_in_op : ‖fderiv ℝ (fun y : Euc3 ↦ innerSL ℝ y) x‖ ≤ 1 := by
      rw [hin_fd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w
    have hsc_val : |deriv radialTrans ((‖x‖ - s) / δ) * δ⁻¹ * ‖x‖⁻¹| ≤ M₁ * δ⁻¹ * ‖x‖⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ),
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd1 _) (by positivity))
        (by positivity)
    have hsc_df :
        ‖fderiv ℝ (fun y : Euc3 ↦ deriv radialTrans ((‖y‖ - s) / δ) * δ⁻¹ * ‖y‖⁻¹) x‖ ≤
        M₂ * δ⁻¹ ^ 2 * ‖x‖⁻¹ + M₁ * δ⁻¹ * ‖x‖⁻¹ ^ 2 := by
      rw [hsc_fd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hinv_v : |(innerSL ℝ x) v| ≤ ‖x‖ * ‖v‖ := by
        simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v
      calc |deriv radialTrans ((‖x‖ - s) / δ) * δ⁻¹ * (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * (innerSL ℝ x) v)) +
            ‖x‖⁻¹ * (δ⁻¹ * (deriv (deriv radialTrans) ((‖x‖ - s) / δ) *
              (δ⁻¹ * ‖x‖⁻¹ * (innerSL ℝ x) v)))|
          ≤ |deriv radialTrans ((‖x‖ - s) / δ)| * δ⁻¹ *
              ((‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * |(innerSL ℝ x) v|)) +
            ‖x‖⁻¹ * (δ⁻¹ * (|deriv (deriv radialTrans) ((‖x‖ - s) / δ)| *
              (δ⁻¹ * ‖x‖⁻¹ * |(innerSL ℝ x) v|))) := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · simp only [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ),
                  abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
                  abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hx0))), le_rfl]
              · simp only [abs_mul, abs_of_pos (inv_pos.mpr hδ),
                  abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)), le_rfl]
        _ ≤ M₁ * δ⁻¹ * ((‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * (‖x‖ * ‖v‖))) +
              ‖x‖⁻¹ * (δ⁻¹ * (M₂ * (δ⁻¹ * ‖x‖⁻¹ * (‖x‖ * ‖v‖)))) := by
              gcongr <;> [exact hbd1 _; exact hbd2 _]
        _ = (M₂ * δ⁻¹ ^ 2 * ‖x‖⁻¹ + M₁ * δ⁻¹ * ‖x‖⁻¹ ^ 2) * ‖v‖ := by
              have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
              field_simp [hx_ne, hδ.ne']; ring
    have hsmulR_le (L : Euc3 →L[ℝ] ℝ) (w : Euc3 →L[ℝ] ℝ) : ‖L.smulRight w‖ ≤ ‖L‖ * ‖w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc |L v| * ‖w‖ ≤ (‖L‖ * ‖v‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg w)
        _ = (‖L‖ * ‖w‖) * ‖v‖ := by ring
    have hinv_x : ‖x‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hδ_le_s.trans hlt)
    set c0 : ℝ := deriv radialTrans ((‖x‖ - s) / δ) * δ⁻¹ * ‖x‖⁻¹
    set Df1 : Euc3 →L[ℝ] (Euc3 →L[ℝ] ℝ) := fderiv ℝ (fun y : Euc3 ↦ innerSL ℝ y) x
    set Df2 : Euc3 →L[ℝ] ℝ :=
      fderiv ℝ (fun y : Euc3 ↦ deriv radialTrans ((‖y‖ - s) / δ) * δ⁻¹ * ‖y‖⁻¹) x
    have hterm1 : |c0| * ‖Df1‖ ≤ (M₁ * δ⁻¹ * ‖x‖⁻¹) * 1 :=
      mul_le_mul hsc_val hnorm_in_op (norm_nonneg _) (by positivity)
    have hterm2 : ‖Df2‖ * ‖innerSL ℝ x‖ ≤
        (M₂ * δ⁻¹ ^ 2 * ‖x‖⁻¹ + M₁ * δ⁻¹ * ‖x‖⁻¹ ^ 2) * ‖x‖ :=
      mul_le_mul hsc_df hnorm_in (norm_nonneg _) (by positivity)
    have h_step1 : ‖c0 • Df1 + Df2.smulRight (innerSL ℝ x)‖ ≤
        |c0| * ‖Df1‖ + ‖Df2‖ * ‖innerSL ℝ x‖ := by
      have hna := norm_add_le (c0 • Df1) (Df2.smulRight (innerSL ℝ x))
      rw [norm_smul, Real.norm_eq_abs] at hna
      linarith [hsmulR_le Df2 (innerSL ℝ x)]
    have h_step2 : (M₁ * δ⁻¹ * ‖x‖⁻¹) * 1 +
        (M₂ * δ⁻¹ ^ 2 * ‖x‖⁻¹ + M₁ * δ⁻¹ * ‖x‖⁻¹ ^ 2) * ‖x‖ ≤ (M₂ + 2 * M₁) / δ ^ 2 := by
      calc (M₁ * δ⁻¹ * ‖x‖⁻¹) * 1 +
            (M₂ * δ⁻¹ ^ 2 * ‖x‖⁻¹ + M₁ * δ⁻¹ * ‖x‖⁻¹ ^ 2) * ‖x‖
          = M₂ * δ⁻¹ ^ 2 + 2 * M₁ * δ⁻¹ * ‖x‖⁻¹ := by
            have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
            field_simp [hx_ne, hδ.ne']; ring
        _ ≤ M₂ * δ⁻¹ ^ 2 + 2 * M₁ * δ⁻¹ * δ⁻¹ := by gcongr
        _ = (M₂ + 2 * M₁) / δ ^ 2 := by rw [div_eq_mul_inv]; ring
    exact (h_step1.trans (add_le_add hterm1 hterm2)).trans h_step2

/-- **Smooth radial shell cut-off $\eta \in C_c^\infty(B_t)$ (Section 2, lines 390–395):**
given $R > 0$ and $\frac{3R}{2} \le s < t \le 2R$, there exists $\eta \in C_c^\infty(B_t)$ with
$0 \le \eta \le 1$, $\eta = 1$ on $\overline{B}_s$, $\mathrm{supp}(\eta) \subset B_t$,
and $\|\nabla \eta(x)\| \le C / (t - s)$, $\|\nabla^2 \eta(x)\| \le C / (t - s)^2$,
$\|\nabla(\eta^2)(x)\| \le 2C / (t - s)$ uniformly on $\mathbb{R}^3$. -/
theorem exists_shell_cutoff :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} (_hR : 0 < R) (_hs : 3 * R / 2 ≤ s) (_hst : s < t) (_ht : t ≤ 2 * R),
      ∃ η : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) s, η x = 1) ∧
        tsupport η ⊆ Metric.ball 0 t ∧
        (∀ x, ‖gradient η x‖ ≤ C / (t - s)) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ C / (t - s) ^ 2) ∧
        (∀ x, ‖gradient (fun y ↦ (η y) ^ 2) x‖ ≤ (2 * C) / (t - s)) := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hbd1, hbd2⟩ := exists_radialTrans_deriv_bounds
  refine ⟨2 * M₁ + M₂ + 1, by positivity, fun {R s t} _hR _hs hst _ht ↦ ?_⟩
  let δ : ℝ := t - s
  have hδ : 0 < δ := sub_pos.mpr hst
  have hs_pos : 0 < s := by linarith
  have hδ_le_s : δ ≤ s := by dsimp only [δ]; linarith
  let η : Euc3 → ℝ := fun x ↦ radialTrans ((‖x‖ - s) / δ)
  have hη_one : ∀ x ∈ Metric.closedBall (0 : Euc3) s, η x = 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact radialTrans_eq_one_of_le ((div_le_iff₀ hδ).mpr (by linarith))
  have hη_zero_far : ∀ x : Euc3, s + (3 / 4 : ℝ) * δ ≤ ‖x‖ → η x = 0 := fun x hx ↦
    radialTrans_eq_zero_of_ge ((le_div_iff₀ hδ).mpr (by linarith))
  have hη_tsupp : tsupport η ⊆ Metric.ball 0 t := by
    have hsub : tsupport η ⊆ Metric.closedBall 0 (s + (3 / 4 : ℝ) * δ) :=
      closure_minimal (fun x hx ↦ by
        rw [Function.mem_support] at hx
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        exact hx (hη_zero_far x hgt.le)) isClosed_closedBall
    refine hsub.trans fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [δ] at hx; linarith
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport η).trans (hη_tsupp.trans ball_subset_closedBall))
  have hη_cd : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hlt : ‖x‖ < s
    · have hx_ball : x ∈ Metric.ball (0 : Euc3) s := by simpa [Metric.mem_ball] using hlt
      have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun y hy ↦
          hη_one y (ball_subset_closedBall hy)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hlt
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have harg_cd : ContDiffAt ℝ ∞ (fun y : Euc3 ↦ (‖y‖ - s) / δ) x := by
        simpa only [div_eq_mul_inv] using
          ((contDiffAt_norm_euc3 hx0).sub contDiffAt_const).mul contDiffAt_const
      exact (contDiff_radialTrans.contDiffAt).comp x harg_cd
  have hgrad1 : ∀ x : Euc3, ‖gradient η x‖ ≤ (2 * M₁ + M₂ + 1) / δ := fun x ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact (radialShell_fderiv_bound hM₁ hδ hδ_le_s hbd1 x).trans
      (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hgrad2 : ∀ x : Euc3, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ (2 * M₁ + M₂ + 1) / δ ^ 2 := fun x ↦
    (radialShell_fderiv2_bound hM₁ hM₂ hδ hδ_le_s hbd1 hbd2 x).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ))
  have hgrad_sq : ∀ x : Euc3, ‖gradient (fun y ↦ (η y) ^ 2) x‖ ≤ (2 * (2 * M₁ + M₂ + 1)) / δ := by
    intro x
    have hη_diff : DifferentiableAt ℝ η x := hη_cd.differentiable (by simp) x
    have hsq_fd : HasFDerivAt (fun y : Euc3 ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
      convert (hη_diff.hasFDerivAt.pow 2) using 1
      ext v; simp [pow_one]
    rw [gradient, LinearIsometryEquiv.norm_map, hsq_fd.fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two (radialTrans_nonneg _))]
    have h1 : 2 * η x ≤ 2 := by linarith [radialTrans_le_one ((‖x‖ - s) / δ)]
    have h2 : ‖fderiv ℝ η x‖ ≤ (2 * M₁ + M₂ + 1) / δ := by
      simpa [gradient, LinearIsometryEquiv.norm_map] using hgrad1 x
    calc 2 * η x * ‖fderiv ℝ η x‖
        ≤ 2 * ((2 * M₁ + M₂ + 1) / δ) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_two
      _ = 2 * (2 * M₁ + M₂ + 1) / δ := by ring
  exact ⟨η, hη_cd, hη_cs, fun x ↦ ⟨radialTrans_nonneg _, radialTrans_le_one _⟩,
    hη_one, hη_tsupp, hgrad1, hgrad2, hgrad_sq⟩

/-- **Bogovskii test vector field $w$ for $u \cdot \nabla(\eta^2)$
(`\eqref{ine2.1}`–`\eqref{ine2.2}`):**
for $R > 0$, $\frac{3R}{2} \le s < t \le 2R$, any smooth solenoidal vector field $u : \mathbb{R}^3
\to \mathbb{R}^3$, and any cut-off $\eta \in C_c^\infty(B_t)$ equal to $1$ on $\overline{B}_s$
with $\|\nabla(\eta^2)\| \le C_\eta / (t - s)$, there exists $w \in C_c^\infty(B_t \setminus
\overline{B}_{2t/3}; \mathbb{R}^3)$ solving $\mathrm{div} w = u \cdot \nabla(\eta^2)$
everywhere on $\mathbb{R}^3$ and satisfying
$$\|\nabla w\|_{L^q(B_t \setminus B_{2t/3})} \le \frac{C_q}{t - s} \|u\|_{L^q(B_t \setminus B_s)}$$
for every $1 < q < \infty$, with $C_q$ depending only on $C_\eta$ and $q$. -/
theorem exists_bogovskii_cutoff_field {R s t C_η : ℝ}
    (_hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t) (_ht : t ≤ 2 * R) (hC_η : 0 < C_η)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiff ℝ ∞ u) (hu_div : ∀ x, divVec u x = 0)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_one : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) s, η x = 1)
    (hη_supp : tsupport η ⊆ Metric.ball 0 t)
    (hη_grad : ∀ x, ‖gradient (fun y ↦ (η y) ^ 2) x‖ ≤ C_η / (t - s)) :
    ∀ {q : ℝ} (_hq : 1 < q), ∃ C_q : ℝ, 0 < C_q ∧
      ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ Metric.ball 0 t \ Metric.closedBall 0 (2 * t / 3) ∧
        (∀ x, divVec w x = ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) ∧
        lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
          (C_q / (t - s)) * lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
  intro q hq
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < s := by linarith
  have h2t3_lt_s : 2 * t / 3 < s := by linarith
  let A : Set Euc3 := Metric.ball 0 t \ Metric.closedBall 0 ((2 / 3 : ℝ) * t)
  have hA_eq : A = Metric.ball 0 t \ Metric.closedBall 0 (2 * t / 3) := by
    dsimp only [A]; congr 2; ring
  let f : Euc3 → ℝ := fun x ↦ ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
  have hη2_cd : ContDiff ℝ ∞ (fun y : Euc3 ↦ (η y) ^ 2) := hη_cd.pow 2
  have hgrad_η2_cd : ContDiff ℝ ∞ (gradient (fun y ↦ (η y) ^ 2)) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.contDiff.comp
      (hη2_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))
  have hf_cd : ContDiff ℝ ∞ f := hu_cd.inner ℝ hgrad_η2_cd
  have hf_supp : tsupport f ⊆ A := by
    have hsub : tsupport f ⊆ tsupport η \ Metric.ball 0 s := by
      refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport η).sdiff Metric.isOpen_ball)
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have hev : (fun y : Euc3 ↦ (η y) ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards
            [Filter.eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy] with y hy
          simp [hy]
        have hg0 : gradient (fun y : Euc3 ↦ (η y) ^ 2) x = 0 := by
          rw [gradient, hev.fderiv_eq, Pi.zero_def, fderiv_const_apply, map_zero]
        dsimp only [f] at hx
        rw [hg0, inner_zero_right] at hx; exact hx rfl
      · intro hball
        have hev : (fun y : Euc3 ↦ (η y) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
          rw [hη_one y (ball_subset_closedBall hy)]; norm_num
        have hg0 : gradient (fun y : Euc3 ↦ (η y) ^ 2) x = 0 := by
          rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
        dsimp only [f] at hx
        rw [hg0, inner_zero_right] at hx; exact hx rfl
    rw [hA_eq]
    refine hsub.trans fun x ⟨hx1, hx2⟩ ↦ ⟨hη_supp hx1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx2
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    linarith
  have hf_cs : HasCompactSupport f := by
    have hη_cs : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
        ((subset_tsupport η).trans (hη_supp.trans ball_subset_closedBall))
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport f).trans (hf_supp.trans (sdiff_subset.trans ball_subset_closedBall)))
  have hf_mean : ∫ x in A, f x = 0 := by
    have h_univ : (∫ x in A, f x) = ∫ x : Euc3, f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf_supp hm)
    rw [h_univ]
    have h_div_prod : ∀ x : Euc3, divVec (fun y : Euc3 ↦ (η y) ^ 2 • u y) x = f x := by
      intro x
      have hu_diff : DifferentiableAt ℝ u x := hu_cd.differentiable (by simp) x
      have hη2_diff : DifferentiableAt ℝ (fun y : Euc3 ↦ (η y) ^ 2) x :=
        hη2_cd.differentiable (by simp) x
      rw [divVec_smul_fun hη2_diff hu_diff, hu_div x, mul_zero, add_zero, real_inner_comm]
    have h_vec_cd : ContDiff ℝ ∞ (fun y : Euc3 ↦ (η y) ^ 2 • u y) := hη2_cd.smul hu_cd
    have h_vec_cs : HasCompactSupport (fun y : Euc3 ↦ (η y) ^ 2 • u y) := by
      have hη_cs : HasCompactSupport η :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
          ((subset_tsupport η).trans (hη_supp.trans ball_subset_closedBall))
      have hη2_cs : HasCompactSupport (fun y : Euc3 ↦ (η y) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun x hx ↦ by
          rw [Function.mem_support] at hx
          refine subset_tsupport η ?_
          rw [Function.mem_support]
          intro h0; exact hx (by simp [h0])
      exact hη2_cs.smul_right
    have hcdj (j : Fin 3) : ContDiff ℝ ∞ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) := by
      exact (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp h_vec_cd
    have hcsj (j : Fin 3) : HasCompactSupport (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) :=
      HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z j) h_vec_cs rfl
    have hint_coord (j : Fin 3) :
        Integrable (fun x : Euc3 ↦
          fderiv ℝ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) x (EuclideanSpace.single j 1)) volume := by
      have hcont : Continuous (fun x : Euc3 ↦
          fderiv ℝ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) x (EuclideanSpace.single j 1)) :=
        ((hcdj j).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous.clm_apply continuous_const
      have hcs_der : HasCompactSupport (fun x : Euc3 ↦
          fderiv ℝ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) x (EuclideanSpace.single j 1)) :=
        HasCompactSupport.of_support_subset_isCompact (hcsj j).isCompact fun x hx ↦ by
          rw [Function.mem_support] at hx
          by_contra hnot
          have h0 : fderiv ℝ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) x = 0 :=
            fderiv_of_notMem_tsupport ℝ hnot
          rw [h0, zero_apply] at hx
          exact hx rfl
      exact hcont.integrable_of_hasCompactSupport hcs_der
    have hzero_coord (j : Fin 3) :
        (∫ x : Euc3,
          fderiv ℝ (fun y : Euc3 ↦ ((η y) ^ 2 • u y) j) x (EuclideanSpace.single j 1)) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        ((hcdj j).of_le (by simp)) (hcsj j) _
    have hint01 :
        Integrable (fun x : Euc3 ↦
          fderiv ℝ (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 1) x (EuclideanSpace.single 1 1)) volume :=
      (hint_coord 0).add (hint_coord 1)
    have h_sum_eq : ∀ x : Euc3, f x =
        (fderiv ℝ (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 0) x (EuclideanSpace.single 0 1) +
         fderiv ℝ (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 1) x (EuclideanSpace.single 1 1)) +
         fderiv ℝ (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 2) x (EuclideanSpace.single 2 1) := by
      intro x
      rw [← h_div_prod x, divVec_eq_sum_single (h_vec_cd.differentiable (by simp) x),
        Fin.sum_univ_three, add_assoc]
    simp_rw [h_sum_eq]
    rw [integral_add hint01 (hint_coord 2), hzero_coord 2, add_zero,
      integral_add (hint_coord 0) (hint_coord 1), hzero_coord 0, hzero_coord 1, add_zero]
  obtain ⟨C_bog, hC_bog, hbog⟩ :=
    exists_bogovskii_sphericalShell (ρ := 2 / 3) (q := q) (by norm_num) (by norm_num) hq
  obtain ⟨w, hw_cd, hw_cs, hw_tsupp, hw_div, hw_bd⟩ :=
    hbog ht_pos f ⟨hf_cs, hf_cd, hf_supp⟩ hf_mean
  refine ⟨C_bog * C_η + 1, by positivity, w, hw_cd, hw_cs, hA_eq ▸ hw_tsupp, hw_div, ?_⟩
  have hrest_A : volume.restrict (annulusSet (2 * t / 3) t) = volume.restrict A := by
    have hA_sh : A = TauCeti.PDE.sphericalShell 3 (2 * t / 3) t := by
      rw [hA_eq]
      ext x
      simp [TauCeti.PDE.mem_sphericalShell, and_comm]
    rw [hA_sh]
    exact volume_restrict_ball_diff_eq_sphericalShell (by omega : 0 < 3) (2 * t / 3) t
  rw [hrest_A]
  have hf_le : lpNorm f (ENNReal.ofReal q) (volume.restrict A) ≤
      (C_η / (t - s)) * lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
    let g_dom : Euc3 → Euc3 :=
      (annulusSet s t).indicator (fun y ↦ (C_η / (t - s)) • u y)
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hc_nn : 0 ≤ C_η / (t - s) := div_nonneg hC_η.le (sub_nonneg.mpr hst.le)
    have hpt : ∀ x : Euc3, ‖f x‖ ≤ ‖g_dom x‖ := by
      intro x
      by_cases hx : x ∈ annulusSet s t
      · dsimp only [g_dom]
        rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg hc_nn, Real.norm_eq_abs]
        calc |⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ|
            ≤ ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u x‖ * (C_η / (t - s)) :=
              mul_le_mul_of_nonneg_left (hη_grad x) (norm_nonneg _)
          _ = (C_η / (t - s)) * ‖u x‖ := mul_comm _ _
      · dsimp only [g_dom]
        rw [Set.indicator_of_notMem hx, norm_zero]
        have hf0 : f x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hm
          have hmem := hf_supp hm
          rw [hA_eq] at hmem
          apply hx
          refine ⟨hmem.1, ?_⟩
          intro hball
          have hev_f : f =ᶠ[𝓝 x] 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
            have hev_y : (fun z : Euc3 ↦ (η z) ^ 2) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
              rw [hη_one z (ball_subset_closedBall hz)]; norm_num
            have hg_y : gradient (fun z : Euc3 ↦ (η z) ^ 2) y = 0 := by
              rw [gradient, hev_y.fderiv_eq, fderiv_const_apply, map_zero]
            dsimp only [f]; rw [hg_y, inner_zero_right]; rfl
          exact notMem_tsupport_iff_eventuallyEq.mpr hev_f hm
        simp [hf0]
    have hmem_u : MemLp u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
      have hfin : IsFiniteMeasure (volume.restrict (annulusSet s t)) :=
        isFiniteMeasure_restrict.mpr
          ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc3) t).exists_bound_of_continuousOn
        hu_cd.continuous.continuousOn
      refine MemLp.of_bound hu_cd.continuous.aestronglyMeasurable.restrict M ?_
      filter_upwards [ae_restrict_mem (measurableSet_annulusSet s t)] with x hx
      exact hM x (ball_subset_closedBall hx.1)
    have h1 : eLpNorm f (ENNReal.ofReal q) (volume.restrict A) ≤
        eLpNorm g_dom (ENNReal.ofReal q) (volume.restrict A) :=
      eLpNorm_mono hf_cd.continuous.aestronglyMeasurable.restrict hpt
    have h2 : eLpNorm g_dom (ENNReal.ofReal q) (volume.restrict A) ≤
        eLpNorm g_dom (ENNReal.ofReal q) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have h3 : eLpNorm g_dom (ENNReal.ofReal q) volume =
        ENNReal.ofReal (C_η / (t - s)) *
          eLpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
      dsimp only [g_dom]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_annulusSet s t).nullMeasurableSet,
        show (fun y : Euc3 ↦ (C_η / (t - s)) • u y) = (C_η / (t - s)) • u by rfl,
        eLpNorm_const_smul, Real.eNorm_of_nonneg hc_nn]
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_u.eLpNorm_lt_top.ne)
      ((h1.trans h2).trans_eq h3)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at htr
  have hlp_u_nn : 0 ≤ lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) :=
    lpNorm_nonneg
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  calc lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict A)
      ≤ C_bog * lpNorm f (ENNReal.ofReal q) (volume.restrict A) := hw_bd
    _ ≤ C_bog * ((C_η / (t - s)) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t))) :=
        mul_le_mul_of_nonneg_left hf_le hC_bog.le
    _ = (C_bog * (C_η / (t - s))) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by ring
    _ ≤ ((C_bog * C_η + 1) / (t - s)) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
        have hle_c : C_bog * (C_η / (t - s)) ≤ (C_bog * C_η + 1) / (t - s) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
        exact mul_le_mul_of_nonneg_right hle_c hlp_u_nn

end CutoffAndBogovskiiField

end Papers.arxiv_2504_17285

end
end
