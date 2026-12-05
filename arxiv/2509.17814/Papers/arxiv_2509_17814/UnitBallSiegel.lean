module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Tombinski, "Characterisation of
   geodesic-preserving functions", arXiv:2509.17814, https://arxiv.org/abs/2509.17814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17814.UnitBallBoundary

import Mathlib.Analysis.Complex.Liouville

/-!
# Siegel-Domain Classification for Boundary Basepoints in the Unit Ball

Classification of nonconstant holomorphic maps of the Euclidean unit ball $\mathbb{B}^n$
preserving families of Kobayashi geodesic lines accumulating at boundary points
$a, \zeta, \xi \in \partial\mathbb{B}^n$, via the Cayley transform onto the Siegel domain
$\mathcal{S}_n$ and unitary conjugation (`main__3_.tex:84-94, 323-388`), together with constant-map
counterexamples for Theorems 3 and 19.

## Main declarations

* `Papers.arxiv_2509_17814.mem_gp_ball_e1_nonconst_iff` and
  `Papers.arxiv_2509_17814.mem_gp_lpBall_e1_nonconst_iff`: classification of nonconstant
  geodesic-preserving maps in $GP(\mathfrak{G}^{\mathbb{B}^n}_{e_1})$ via the Siegel domain
  $\mathcal{S}_n$ (Theorem 18).
* `Papers.arxiv_2509_17814.exists_unitary_map_e1`: unitary transitivity on the unit sphere
  $\partial\mathbb{B}^n$.
* `Papers.arxiv_2509_17814.mem_gp_ball_boundary_iff`,
  `Papers.arxiv_2509_17814.mem_gp_ball_boundary_nonconst_iff`, and
  `Papers.arxiv_2509_17814.mem_gp_ball_boundary_exists_unitary_nonconst_iff`: classification of
  nonconstant geodesic-preserving maps in $GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta,
  \mathfrak{G}^{\mathbb{B}^n}_\xi)$ for $\zeta, \xi \in \partial\mathbb{B}^n$ (Theorems 19
  and 3).
* `Papers.arxiv_2509_17814.counterexample_thm3_thm19_constant` and
  `Papers.arxiv_2509_17814.not_exists_siegel_affine_pos_eqOn_zero`: constant-map counterexample
  for Theorems 3 and 19.

## Source correspondence

* Section 3 (`\label{ball}`, `main__3_.tex:323-382`): `mem_gp_ball_e1_nonconst_iff`,
  `mem_gp_lpBall_e1_nonconst_iff` (Theorem 18).
* Introduction & Section 3 (`main__3_.tex:84-94, 386-388`): `exists_unitary_map_e1`,
  `mem_gp_ball_boundary_iff`, `mem_gp_ball_boundary_nonconst_iff`,
  `mem_gp_ball_boundary_exists_unitary_nonconst_iff` (Theorem 19 and Theorem 3).

## Formalization Notes

* Theorems 3 and 19 (`main__3_.tex:84-94, 386-388`): omit the nonconstancy hypothesis needed for
  $m > 0$ (`counterexample_thm3_thm19_constant`, `not_exists_siegel_affine_pos_eqOn_zero`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2509_17814

private theorem ballCayley_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℂ × E) :
    ballCayley p = (I * (1 + p.1) / (1 - p.1), (I / (1 - p.1)) • p.2) :=
  rfl

private theorem ballCayleyInv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : ℂ × E) :
    ballCayleyInv q = (2 * q.1 / (I + q.1) - 1, (2 / (I + q.1)) • q.2) :=
  rfl

/-! ### 1. Siegel-domain classification at $e_1$ (Theorem 18) -/

private lemma is_const_of_differentiableOn_im_zero {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (him : ∀ z ∈ U, (g z).im = 0) : ∀ z₁ ∈ U, ∀ z₂ ∈ U, g z₁ = g z₂ := by
  have hfderiv : ∀ z ∈ U, fderivWithin ℂ g U z = 0 := by
    intro z hz
    rw [fderivWithin_of_isOpen hU_open hz]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hd : DifferentiableAt ℂ g z := hg.differentiableAt (hU_open.mem_nhds hz)
    have him_dir : ∀ w : ℂ, (fderiv ℂ g z w).im = 0 := by
      intro w
      have hhas : HasDerivAt (g ∘ fun t : ℝ ↦ z + (t : ℂ) * w) (fderiv ℂ g z w) 0 := by
        have h1 : HasFDerivAt g (fderiv ℂ g z) (z + ((0 : ℝ) : ℂ) * w) := by
          simpa using hd.hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * w) ((1 : ℂ) * w) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const w).const_add z
        simpa using (h1.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) h2
      have hev : ∀ᶠ t : ℝ in 𝓝 0, (g (z + (t : ℂ) * w)).im = 0 := by
        have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ) * w) := by fun_prop
        have hnhds : U ∈ 𝓝 (z + ((0 : ℝ) : ℂ) * w) := by simpa using hU_open.mem_nhds hz
        filter_upwards [hcont.continuousAt.preimage_mem_nhds hnhds] with t ht
        exact him _ ht
      have hlim := (Complex.continuous_im.tendsto _).comp hhas.tendsto_slope_zero
      have hlim0 : Tendsto (Complex.im ∘ fun t : ℝ ↦
          t⁻¹ • ((g ∘ fun s : ℝ ↦ z + (s : ℂ) * w) (0 + t) -
            (g ∘ fun s : ℝ ↦ z + (s : ℂ) * w) 0)) (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hev] with t ht
        simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.real_smul, Complex.im_ofReal_mul, Complex.sub_im, ht, him z hz, sub_self,
          mul_zero]
      exact tendsto_nhds_unique hlim hlim0
    have hre : (fderiv ℂ g z v).re = 0 := by
      have h := him_dir (I * v)
      rw [← smul_eq_mul, map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im] at h
      linarith
    exact Complex.ext hre (him_dir v)
  intro z₁ hz₁ z₂ hz₂
  exact hU_conv.is_const_of_fderivWithin_eq_zero hg hfderiv hz₁ hz₂

private lemma mul_I_ball_mem_siegelDomainBall {E : Type*} [NormedAddCommGroup E]
    (z₀' : E) {z' : E} (hz' : z' ∈ ball z₀' 1) :
    (I * (((‖z₀'‖ + 1) ^ 2 + 1 : ℝ) : ℂ), z') ∈ siegelDomainBall E := by
  rw [mem_ball_iff_norm] at hz'
  have hnz : ‖z'‖ < ‖z₀'‖ + 1 := (norm_le_insert' z' z₀').trans_lt (by linarith)
  have hsq : ‖z'‖ ^ 2 < (‖z₀'‖ + 1) ^ 2 := pow_lt_pow_left₀ hnz (norm_nonneg _) (by norm_num)
  rw [mem_siegelDomainBall_iff]
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, one_mul, zero_add]
  linarith

private lemma differentiableAt_of_siegel_slice {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : E → V} {Φ : ℂ × E → V} (hΦ : DifferentiableOn ℂ Φ (siegelDomainBall E))
    (z₀' : E) (heq : ∀ R : ℝ, ∀ z' : E, (I * (R : ℂ), z') ∈ siegelDomainBall E →
      g z' = Φ (I * (R : ℂ), z')) :
    DifferentiableAt ℂ g z₀' := by
  let R : ℝ := (‖z₀'‖ + 1) ^ 2 + 1
  have hsub : ∀ z' ∈ ball z₀' 1, (I * (R : ℂ), z') ∈ siegelDomainBall E :=
    fun _ hz' ↦ mul_I_ball_mem_siegelDomainBall z₀' hz'
  have hev : g =ᶠ[𝓝 z₀'] fun z' : E ↦ Φ (I * (R : ℂ), z') := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z' hz'
    exact heq R z' (hsub z' hz')
  have hd : DifferentiableAt ℂ (fun z' : E ↦ Φ (I * (R : ℂ), z')) z₀' :=
    (hΦ.differentiableAt ((isOpen_siegelDomainBall E).mem_nhds
      (hsub z₀' (mem_ball_self zero_lt_one)))).comp z₀'
      ((differentiableAt_const (I * (R : ℂ))).prodMk differentiableAt_id)
  exact hd.congr_of_eventuallyEq hev

private lemma siegel_gp_nonconst_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℂ × E → ℂ × E}
    (hF_nc : ∃ q₁ ∈ siegelDomainBall E, ∃ q₂ ∈ siegelDomainBall E, F q₁ ≠ F q₂) :
    IsGeodesicPreserving (siegelDomainBall E) (siegelDomainBall E)
      (siegelVerticalGeodesics E) (siegelVerticalGeodesics E) F ↔
    ∃ (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      0 < m ∧ Differentiable ℂ b ∧ Differentiable ℂ Ftilde ∧
        (∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im) ∧
        EqOn F (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) (siegelDomainBall E) := by
  constructor
  · intro hF
    let f : ℂ × E → ℂ × E := ballCayleyInv ∘ F ∘ ballCayley
    have hF_conj_eq : EqOn F (ballCayley ∘ f ∘ ballCayleyInv) (siegelDomainBall E) :=
      fun q hq ↦ by
        simp only [f, Function.comp_apply, rightInvOn_ballCayley hq,
          rightInvOn_ballCayley (hF.2.1 hq)]
    have hF_conj : IsGeodesicPreserving (siegelDomainBall E) (siegelDomainBall E)
        (siegelVerticalGeodesics E) (siegelVerticalGeodesics E)
        (ballCayley ∘ f ∘ ballCayleyInv) :=
      ⟨hF.1.congr hF_conj_eq.symm, fun q hq ↦ by rw [← hF_conj_eq hq]; exact hF.2.1 hq,
        fun γ hγ ↦ by
          obtain ⟨γ', hγ', hsub⟩ := hF.2.2 γ hγ
          refine ⟨γ', hγ', ?_⟩
          rintro _ ⟨q, hq, rfl⟩
          have h := hsub ⟨q, hq, rfl⟩
          rwa [hF_conj_eq (siegelVerticalGeodesics_subset E hγ hq)] at h⟩
    have hf : IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
        (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) f :=
      (isGeodesicPreserving_conj_iff
        differentiableOn_ballCayleyInv mapsTo_ballCayleyInv
        differentiableOn_ballCayley mapsTo_ballCayley
        leftInvOn_ballCayley
        differentiableOn_ballCayleyInv
        differentiableOn_ballCayley mapsTo_ballCayley
        rightInvOn_ballCayley leftInvOn_ballCayley
        (fun _ hγ ↦ siegelVerticalGeodesics_subset E hγ)
        (fun _ hγ ↦ siegelVerticalGeodesics_subset E hγ)
        (mapsTo_ballCayleyInv.comp (hF.2.1.comp mapsTo_ballCayley))).mpr hF_conj
    have hF_slice : ∀ z' : E, ∃ w' : E, ∀ w₁ : ℂ, (w₁, z') ∈ siegelDomainBall E →
        (F (w₁, z')).2 = w' := by
      intro z'
      obtain ⟨α', hα'⟩ := gp_ball_e1_preserves_complexGeodesics hf (I • z')
      refine ⟨I • (-α'), fun w₁ hw₁ ↦ ?_⟩
      have hp_mem : ballCayleyInv (w₁, z') ∈
          prodEuclideanBall E ∩ {p : ℂ × E | p.2 = (p.1 - 1) • (I • z')} := by
        obtain ⟨p, hp, hp_eq⟩ :=
          (ballCayley_image_complexSlice (-I • z')).symm.subset ⟨hw₁, by simp [smul_smul]⟩
        rw [← hp_eq, leftInvOn_ballCayley hp.1]
        rw [neg_smul, neg_neg] at hp
        exact hp
      have hfp := hα' ⟨_, hp_mem, rfl⟩
      have hFq_eq : F (w₁, z') = ballCayley (f (ballCayleyInv (w₁, z'))) := by
        simp only [f, Function.comp_apply, rightInvOn_ballCayley hw₁,
          rightInvOn_ballCayley (hF.2.1 hw₁)]
      rw [hFq_eq]
      exact ((ballCayley_image_complexSlice (-α')).subset ⟨_, by simpa using hfp, rfl⟩).2
    let baseW : E → ℂ := fun z' ↦ I * ((‖z'‖ ^ 2 + 1 : ℝ) : ℂ)
    have hbaseW_mem : ∀ z' : E, (baseW z', z') ∈ siegelDomainBall E := fun z' ↦ by
      rw [mem_siegelDomainBall_iff]
      simp only [baseW, Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, one_mul, zero_add]
      linarith
    let Ftilde : E → E := fun z' ↦ (F (baseW z', z')).2
    have hF_snd : ∀ q ∈ siegelDomainBall E, (F q).2 = Ftilde q.2 := by
      intro q hq
      obtain ⟨w', hw'⟩ := hF_slice q.2
      rw [hw' q.1 hq, ← hw' (baseW q.2) (hbaseW_mem q.2)]
    have hFtilde_diff : Differentiable ℂ Ftilde := fun z₀' ↦
      differentiableAt_of_siegel_slice
        (differentiable_snd.comp_differentiableOn hF.1) z₀'
        (fun _ z' hmem ↦ (hF_snd _ hmem).symm)
    have hslice_aff : ∀ z' : E, ∃ (mz : ℝ) (bz : ℂ), ∀ w₁ : ℂ, ‖z'‖ ^ 2 < w₁.im →
        (F (w₁, z')).1 = (mz : ℂ) * w₁ + bz := by
      intro z'
      let U : Set ℂ := {w₁ : ℂ | ‖z'‖ ^ 2 < w₁.im}
      have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
      have hU_conv : Convex ℝ U :=
        (convex_Ioi (‖z'‖ ^ 2)).linear_preimage Complex.imCLM.toLinearMap
      let g : ℂ → ℂ := fun w₁ ↦ (F (w₁, z')).1
      have hg_diff : DifferentiableOn ℂ g U :=
        (hF.1.comp (differentiable_id.prodMk (differentiable_const z')).differentiableOn
          (fun _ hw₁ ↦ hw₁)).fst
      have hderiv_im : ∀ w₁ ∈ U, (deriv g w₁).im = 0 := by
        intro w₁ hw₁
        obtain ⟨_, ⟨x', α', rfl⟩, hsub⟩ :=
          hF.2.2 (siegelVerticalGeodesic w₁.re (-I • z')) ⟨w₁.re, -I • z', rfl⟩
        have hre_const : ∀ t : ℝ, ‖z'‖ ^ 2 < t →
            (g ((w₁.re : ℂ) + I * (t : ℂ))).re = x' := by
          intro t ht
          have hmem : ((w₁.re : ℂ) + I * (t : ℂ), z') ∈
              siegelVerticalGeodesic w₁.re (-I • z') :=
            ⟨t, by simpa [norm_smul] using ht, by simp [smul_smul]⟩
          obtain ⟨s, _, hs_eq⟩ := hsub ⟨_, hmem, rfl⟩
          simpa [g] using congrArg (fun p : ℂ × E ↦ p.1.re) hs_eq
        have hhas : HasDerivAt (g ∘ fun t : ℝ ↦ (w₁.re : ℂ) + I * (t : ℂ))
            (deriv g w₁ * I) w₁.im := by
          have hw₁_eq : (w₁.re : ℂ) + I * (w₁.im : ℂ) = w₁ := by apply Complex.ext <;> simp
          have h1 : HasDerivAt g (deriv g w₁) ((w₁.re : ℂ) + I * (w₁.im : ℂ)) := by
            rw [hw₁_eq]; exact (hg_diff.differentiableAt (hU_open.mem_nhds hw₁)).hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ ↦ (w₁.re : ℂ) + I * (t : ℂ)) I w₁.im := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := w₁.im)).const_mul I).const_add
              (w₁.re : ℂ)
          have h1' : HasDerivAt (g ∘ fun t : ℝ ↦ (w₁.re : ℂ) + I * (t : ℂ))
              (I * deriv g w₁) w₁.im :=
            h1.scomp w₁.im h2
          rwa [mul_comm] at h1'
        have hlim := (Complex.continuous_re.tendsto _).comp hhas.tendsto_slope_zero
        have hlim0 : Tendsto (Complex.re ∘ fun t : ℝ ↦
            t⁻¹ • ((g ∘ fun s : ℝ ↦ (w₁.re : ℂ) + I * (s : ℂ)) (w₁.im + t) -
              (g ∘ fun s : ℝ ↦ (w₁.re : ℂ) + I * (s : ℂ)) w₁.im)) (𝓝[≠] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          have hshift : ∀ᶠ t : ℝ in 𝓝 0, w₁.im + t ∈ Ioi (‖z'‖ ^ 2) :=
            (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
              (by simpa using isOpen_Ioi.mem_nhds hw₁)
          filter_upwards [nhdsWithin_le_nhds hshift] with t ht
          simp only [Function.comp_apply, Complex.real_smul, Complex.re_ofReal_mul,
            Complex.sub_re, hre_const (w₁.im + t) ht, hre_const w₁.im hw₁, sub_self, mul_zero]
        have hzero_re : (deriv g w₁ * I).re = 0 := tendsto_nhds_unique hlim hlim0
        simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
          neg_eq_zero] at hzero_re
        exact hzero_re
      have hderiv_const := is_const_of_differentiableOn_im_zero hU_open hU_conv
        (hg_diff.deriv hU_open) hderiv_im
      have hb_in : baseW z' ∈ U := by
        dsimp [U, baseW]
        rw [Complex.mul_im]
        simp only [Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
          one_mul, zero_add, lt_add_iff_pos_right, zero_lt_one]
      let mz : ℝ := (deriv g (baseW z')).re
      have hderiv_eq : ∀ w₁ ∈ U, deriv g w₁ = (mz : ℂ) := fun w₁ hw₁ ↦ by
        rw [hderiv_const w₁ hw₁ (baseW z') hb_in]
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hderiv_im _ hb_in))).symm
      let diffFn : ℂ → ℂ := fun w₁ ↦ g w₁ - (mz : ℂ) * w₁
      have hdiff_zero : ∀ w₁ ∈ U, fderivWithin ℂ diffFn U w₁ = 0 := by
        intro w₁ hw₁
        rw [fderivWithin_of_isOpen hU_open hw₁]
        have hdsub : HasDerivAt diffFn 0 w₁ := by
          have := ((hg_diff.differentiableAt (hU_open.mem_nhds hw₁)).hasDerivAt).sub
            (by simpa using (hasDerivAt_id w₁).const_mul (mz : ℂ))
          rwa [hderiv_eq w₁ hw₁, sub_self] at this
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simpa [smul_eq_mul] using congrArg (· v) hdsub.hasFDerivAt.fderiv
      have hconst : ∀ x ∈ U, ∀ y ∈ U, diffFn x = diffFn y := fun x hx y hy ↦
        hU_conv.is_const_of_fderivWithin_eq_zero
          (hg_diff.sub ((differentiable_const (mz : ℂ)).mul differentiable_id).differentiableOn)
          hdiff_zero hx hy
      refine ⟨mz, g (baseW z') - (mz : ℂ) * baseW z', fun w₁ hw₁ ↦ ?_⟩
      have h1 := hconst w₁ hw₁ (baseW z') hb_in
      dsimp [diffFn, g] at h1
      linear_combination h1
    let mFn : E → ℝ := fun z' ↦ (Classical.choose (hslice_aff z'))
    let b : E → ℂ := fun z' ↦ (Classical.choose (Classical.choose_spec (hslice_aff z')))
    have hF_fst : ∀ q ∈ siegelDomainBall E, (F q).1 = (mFn q.2 : ℂ) * q.1 + b q.2 :=
      fun q hq ↦ Classical.choose_spec (Classical.choose_spec (hslice_aff q.2)) q.1 hq
    have hm_const : ∀ z' : E, mFn z' = mFn 0 := by
      let ψ : E → ℂ := fun z' ↦ (mFn z' : ℂ)
      have hψ_diff : Differentiable ℂ ψ := by
        intro z₀'
        let R : ℝ := (‖z₀'‖ + 1) ^ 2 + 1
        have hsub : ∀ z' ∈ ball z₀' 1, (I * (R : ℂ), z') ∈ siegelDomainBall E :=
          fun _ hz' ↦ mul_I_ball_mem_siegelDomainBall z₀' hz'
        have hsub1 : ∀ z' ∈ ball z₀' 1, (I * ((R + 1 : ℝ) : ℂ), z') ∈ siegelDomainBall E := by
          intro z' hz'
          have h0 := hsub z' hz'
          rw [mem_siegelDomainBall_iff] at h0 ⊢
          simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
            Complex.ofReal_im, one_mul, zero_add] at h0 ⊢
          linarith
        have hev : ψ =ᶠ[𝓝 z₀'] fun z' : E ↦
            -I * ((F (I * ((R + 1 : ℝ) : ℂ), z')).1 - (F (I * (R : ℂ), z')).1) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z' hz'
          rw [hF_fst _ (hsub1 z' hz'), hF_fst _ (hsub z' hz')]
          dsimp [ψ]
          push_cast
          have hII : -I * I = 1 := by
            rw [neg_mul, Complex.I_mul_I, neg_neg]
          calc (mFn z' : ℂ) = (-I * I) * (mFn z' : ℂ) := by rw [hII, one_mul]
            _ = -I * ((mFn z' : ℂ) * (I * ((R : ℂ) + 1)) + b z' -
                  ((mFn z' : ℂ) * (I * (R : ℂ)) + b z')) := by ring
        have hd1 : DifferentiableAt ℂ (fun z' : E ↦ (F (I * ((R + 1 : ℝ) : ℂ), z')).1) z₀' :=
          (differentiable_fst.differentiableAt.comp _
            (hF.1.differentiableAt ((isOpen_siegelDomainBall E).mem_nhds
              (hsub1 z₀' (mem_ball_self zero_lt_one))))).comp z₀'
            ((differentiableAt_const _).prodMk differentiableAt_id)
        have hd2 : DifferentiableAt ℂ (fun z' : E ↦ (F (I * (R : ℂ), z')).1) z₀' :=
          (differentiable_fst.differentiableAt.comp _
            (hF.1.differentiableAt ((isOpen_siegelDomainBall E).mem_nhds
              (hsub z₀' (mem_ball_self zero_lt_one))))).comp z₀'
            ((differentiableAt_const _).prodMk differentiableAt_id)
        exact ((hd1.sub hd2).const_mul (-I)).congr_of_eventuallyEq hev
      intro z'
      have h1 := is_const_of_differentiableOn_im_zero isOpen_univ convex_univ
        (hψ_diff.comp (differentiable_id.smul_const z')).differentiableOn
        (fun w _ ↦ by simp [ψ]) 1 (mem_univ 1) 0 (mem_univ 0)
      simpa [ψ] using congrArg Complex.re h1
    let m : ℝ := mFn 0
    have hb_diff : Differentiable ℂ b := fun z₀' ↦
      differentiableAt_of_siegel_slice
        (hF.1.fst.sub
          ((differentiable_const (m : ℂ)).mul differentiable_fst).differentiableOn) z₀'
        (fun R z' hmem ↦ by
          have h1 := hF_fst (I * (R : ℂ), z') hmem
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [h1, hm_const z']; dsimp [m]; ring)
    have hm_nonneg : 0 ≤ m := by
      by_contra hneg
      push Not at hneg
      obtain ⟨N, hN⟩ := exists_nat_gt (((b 0).im - ‖Ftilde 0‖ ^ 2) / (-m))
      let t : ℝ := (N : ℝ) + 1
      have ht_mem : (I * (t : ℂ), (0 : E)) ∈ siegelDomainBall E := by
        rw [mem_siegelDomainBall_iff]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, one_mul, zero_add]
        positivity
      have h1 := hF.2.1 ht_mem
      rw [mem_siegelDomainBall_iff] at h1
      simp only [hF_snd _ ht_mem, hF_fst _ ht_mem, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.I_re, Complex.I_im, one_mul,
        zero_add] at h1
      rw [div_lt_iff₀ (by linarith : 0 < -m)] at hN
      dsimp [m, t] at h1 hN
      nlinarith [sq_nonneg ‖Ftilde 0‖]
    have hm_pos : 0 < m := by
      refine lt_of_le_of_ne hm_nonneg (Ne.symm ?_)
      intro hm0
      have hF_indep : ∀ q ∈ siegelDomainBall E, F q = (b q.2, Ftilde q.2) := fun q hq ↦ by
        ext
        · rw [hF_fst q hq, hm_const q.2]; simp [m, hm0]
        · exact hF_snd q hq
      have hb_pos : ∀ z' : E, ‖Ftilde z'‖ ^ 2 < (b z').im := fun z' ↦ by
        have h1 := hF.2.1 (hbaseW_mem z')
        rw [mem_siegelDomainBall_iff, hF_indep _ (hbaseW_mem z')] at h1
        exact h1
      let expB : E → ℂ := fun z' ↦ Complex.exp (I * b z')
      have hexpB_const : ∀ z' : E, expB z' = expB 0 := fun z' ↦
        (((differentiable_const I).mul hb_diff).cexp).apply_eq_apply_of_bounded
          (isBounded_iff_forall_norm_le.mpr ⟨1, by
            rintro _ ⟨x, rfl⟩
            simp only [Pi.mul_apply, Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul,
              Complex.I_im, one_mul, zero_sub, Real.exp_le_one_iff]
            have := hb_pos x; nlinarith [sq_nonneg ‖Ftilde x‖]⟩) z' 0
      have hb_const : ∀ z' : E, b z' = b 0 := by
        intro z'
        have hline_diff : Differentiable ℂ (fun w : ℂ ↦ b (w • z')) :=
          hb_diff.comp (differentiable_id.smul_const z')
        have hline_fderiv : ∀ w : ℂ, fderiv ℂ (fun c : ℂ ↦ b (c • z')) w = 0 := by
          intro w
          have hd1 : HasDerivAt (fun c : ℂ ↦ expB (c • z')) 0 w := by
            have : (fun c : ℂ ↦ expB (c • z')) = fun _ ↦ expB 0 := funext fun c ↦ hexpB_const _
            rw [this]; exact hasDerivAt_const w (expB 0)
          have hd2 : HasDerivAt (fun c : ℂ ↦ expB (c • z'))
              (expB (w • z') * (I * deriv (fun c : ℂ ↦ b (c • z')) w)) w := by
            simpa [expB] using ((hline_diff w).hasDerivAt.const_mul I).cexp
          have hmul0 := hd2.unique hd1
          have hderiv0 : deriv (fun c : ℂ ↦ b (c • z')) w = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left
              (Complex.exp_ne_zero _))).resolve_left I_ne_zero
          have hf0 : fderiv ℂ (fun c : ℂ ↦ b (c • z')) w =
              ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun c : ℂ ↦ b (c • z')) w) :=
            (hline_diff w).hasDerivAt.hasFDerivAt.fderiv
          rw [hf0, hderiv0]
          ext; simp
        simpa using convex_univ.is_const_of_fderivWithin_eq_zero hline_diff.differentiableOn
          (fun w _ ↦ by rw [fderivWithin_univ]; exact hline_fderiv w) (mem_univ 1) (mem_univ 0)
      have hFtilde_const : ∀ z' : E, Ftilde z' = Ftilde 0 := fun z' ↦
        hFtilde_diff.apply_eq_apply_of_bounded
          (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max 0 (b 0).im), by
            rintro _ ⟨x, rfl⟩
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt
              (le_max_of_le_right (by simpa [hb_const x] using (hb_pos x).le))⟩) z' 0
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hF_nc
      exact hne (by
        rw [hF_indep q₁ hq₁, hF_indep q₂ hq₂, hb_const q₁.2, hb_const q₂.2,
          hFtilde_const q₁.2, hFtilde_const q₂.2])
    have hdom_ineq : ∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im := by
      intro z'
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (m / ε)
      let δ : ℝ := 1 / ((N : ℝ) + 1)
      have hmem : (I * ((‖z'‖ ^ 2 + δ : ℝ) : ℂ), z') ∈ siegelDomainBall E := by
        rw [mem_siegelDomainBall_iff]
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, one_mul, zero_add]
        have : 0 < δ := by positivity
        linarith
      have h1 := hF.2.1 hmem
      rw [mem_siegelDomainBall_iff] at h1
      simp only [hF_snd _ hmem, hF_fst _ hmem, hm_const z', Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.I_re, Complex.I_im, one_mul,
        zero_add] at h1
      have hmδ : m * δ < ε := by
        dsimp [δ]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hN; nlinarith
      dsimp [m] at h1 hmδ
      linarith
    refine ⟨m, b, Ftilde, hm_pos, hb_diff, hFtilde_diff, hdom_ineq, fun q hq ↦ ?_⟩
    ext
    · rw [hF_fst q hq, hm_const q.2]
    · exact hF_snd q hq
  · rintro ⟨m, b, Ftilde, hm_pos, hb_diff, hFtilde_diff, hdom_ineq, heq⟩
    let G : ℂ × E → ℂ × E := fun q ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)
    have hG_diff : Differentiable ℂ G :=
      (((differentiable_const (m : ℂ)).mul differentiable_fst).add
        (hb_diff.comp differentiable_snd)).prodMk (hFtilde_diff.comp differentiable_snd)
    have hG_maps : MapsTo G (siegelDomainBall E) (siegelDomainBall E) := fun q hq ↦ by
      rw [mem_siegelDomainBall_iff] at hq ⊢
      simp only [G, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul] at hq ⊢
      have := hdom_ineq q.2
      nlinarith
    refine ⟨hG_diff.differentiableOn.congr heq, fun q hq ↦ ?_, ?_⟩
    · rw [heq hq]; exact hG_maps hq
    · rintro _ ⟨x, α, rfl⟩
      refine ⟨siegelVerticalGeodesic (m * x + (b (I • α)).re) (-I • Ftilde (I • α)),
        ⟨_, _, rfl⟩, ?_⟩
      rintro _ ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      have hq_mem : ((x : ℂ) + I * (t : ℂ), I • α) ∈ siegelDomainBall E :=
        siegelVerticalGeodesics_subset E ⟨x, α, rfl⟩ ⟨t, ht, rfl⟩
      rw [heq hq_mem]
      refine ⟨m * t + (b (I • α)).im, ?_, ?_⟩
      · have hα_norm : ‖I • α‖ ^ 2 = ‖α‖ ^ 2 := by simp [norm_smul]
        have hnorm_ft : ‖-I • Ftilde (I • α)‖ ^ 2 = ‖Ftilde (I • α)‖ ^ 2 := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        have := hdom_ineq (I • α)
        rw [hα_norm] at this
        nlinarith
      · ext
        · apply Complex.ext <;> simp
        · simp [smul_smul]

/-- Theorem 18 (`\label{ball}`, `main__3_.tex:323-382`) on `prodEuclideanBall E`: a nonconstant
holomorphic map `f : ℂ × E → ℂ × E` on `prodEuclideanBall E` belongs to
`GP(𝔊^{𝔹^n}_{e_1})` if and only if it agrees on `prodEuclideanBall E` with
`ballCayleyInv ∘ (fun q ↦ (m * q.1 + b q.2, Ftilde q.2)) ∘ ballCayley` for some `m > 0` and
entire maps `b : E → ℂ`, `Ftilde : E → E` satisfying
`‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im`. -/
theorem mem_gp_ball_e1_nonconst_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : ℂ × E → ℂ × E}
    (hf_nc : ∃ p₁ ∈ prodEuclideanBall E, ∃ p₂ ∈ prodEuclideanBall E, f p₁ ≠ f p₂) :
    IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
      (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) f ↔
    ∃ (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      0 < m ∧ Differentiable ℂ b ∧ Differentiable ℂ Ftilde ∧
        (∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im) ∧
        EqOn f (ballCayleyInv ∘ (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
          ballCayley) (prodEuclideanBall E) := by
  let F : ℂ × E → ℂ × E := ballCayley ∘ f ∘ ballCayleyInv
  have mk_F_nc : MapsTo f (prodEuclideanBall E) (prodEuclideanBall E) →
      ∃ q₁ ∈ siegelDomainBall E, ∃ q₂ ∈ siegelDomainBall E, F q₁ ≠ F q₂ := by
    intro hfm
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hf_nc
    refine ⟨ballCayley p₁, mapsTo_ballCayley hp₁, ballCayley p₂, mapsTo_ballCayley hp₂,
      fun heq ↦ hne ?_⟩
    simp only [F, Function.comp_apply, leftInvOn_ballCayley hp₁, leftInvOn_ballCayley hp₂] at heq
    have hinv := congrArg ballCayleyInv heq
    rwa [leftInvOn_ballCayley (hfm hp₁), leftInvOn_ballCayley (hfm hp₂)] at hinv
  have hconj_iff : ∀ hfm : MapsTo f (prodEuclideanBall E) (prodEuclideanBall E),
      IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
        (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) f ↔
      IsGeodesicPreserving (siegelDomainBall E) (siegelDomainBall E)
        (siegelVerticalGeodesics E) (siegelVerticalGeodesics E) F := fun hfm ↦
    isGeodesicPreserving_conj_iff
      differentiableOn_ballCayleyInv mapsTo_ballCayleyInv
      differentiableOn_ballCayley mapsTo_ballCayley
      leftInvOn_ballCayley
      differentiableOn_ballCayleyInv
      differentiableOn_ballCayley mapsTo_ballCayley
      rightInvOn_ballCayley leftInvOn_ballCayley
      (fun _ hγ ↦ siegelVerticalGeodesics_subset E hγ)
      (fun _ hγ ↦ siegelVerticalGeodesics_subset E hγ)
      hfm
  constructor
  · intro hf
    obtain ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hFeq⟩ :=
      (siegel_gp_nonconst_iff (mk_F_nc hf.2.1)).mp ((hconj_iff hf.2.1).mp hf)
    refine ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, fun p hp ↦ ?_⟩
    have h1 := hFeq (mapsTo_ballCayley hp)
    simp only [F, Function.comp_apply, leftInvOn_ballCayley hp] at h1
    have h2 := congrArg ballCayleyInv h1
    rwa [leftInvOn_ballCayley (hf.2.1 hp)] at h2
  · rintro ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hfeq⟩
    have hfm : MapsTo f (prodEuclideanBall E) (prodEuclideanBall E) := fun p hp ↦ by
      rw [hfeq hp]
      refine mapsTo_ballCayleyInv ?_
      have hq := mapsTo_ballCayley hp
      rw [mem_siegelDomainBall_iff] at hq ⊢
      simp only [Function.comp_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul] at hq ⊢
      have := hineq (ballCayley p).2
      nlinarith
    have hF_eq : EqOn F (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2))
        (siegelDomainBall E) := fun q hq ↦ by
      simp only [F, Function.comp_apply, hfeq (mapsTo_ballCayleyInv hq), rightInvOn_ballCayley hq]
      refine rightInvOn_ballCayley ?_
      rw [mem_siegelDomainBall_iff] at hq ⊢
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul] at hq ⊢
      have := hineq q.2
      nlinarith
    exact (hconj_iff hfm).mpr ((siegel_gp_nonconst_iff (mk_F_nc hfm)).mpr
      ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hF_eq⟩)

/-- Theorem 18 (`\label{ball}`, `main__3_.tex:323-382`) on the Hilbert unit ball
`ball (0 : WithLp 2 (ℂ × E)) 1`. -/
theorem mem_gp_lpBall_e1_nonconst_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E)}
    (hf_nc : ∃ x₁ ∈ ball (0 : WithLp 2 (ℂ × E)) 1,
      ∃ x₂ ∈ ball (0 : WithLp 2 (ℂ × E)) 1, f x₁ ≠ f x₂) :
    IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
      (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E))
      (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E)) f ↔
    ∃ (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      0 < m ∧ Differentiable ℂ b ∧ Differentiable ℂ Ftilde ∧
        (∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im) ∧
        EqOn f (WithLp.toLp 2 ∘ ballCayleyInv ∘
          (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
          ballCayley ∘ WithLp.ofLp) (ball (0 : WithLp 2 (ℂ × E)) 1) := by
  let g : ℂ × E → ℂ × E := WithLp.ofLp ∘ f ∘ WithLp.toLp 2
  have hg_nc : ∃ p₁ ∈ prodEuclideanBall E, ∃ p₂ ∈ prodEuclideanBall E, g p₁ ≠ g p₂ := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hf_nc
    refine ⟨WithLp.ofLp x₁, (withLp_mem_ball_iff x₁).mp hx₁,
      WithLp.ofLp x₂, (withLp_mem_ball_iff x₂).mp hx₂, fun h ↦ hne ?_⟩
    simpa [g] using congrArg (WithLp.toLp 2) h
  have hL : Differentiable ℂ (WithLp.toLp 2 : ℂ × E → WithLp 2 (ℂ × E)) :=
    differentiable_withLp_toLp E
  have hR : Differentiable ℂ (WithLp.ofLp : WithLp 2 (ℂ × E) → ℂ × E) :=
    differentiable_withLp_ofLp E
  have hL_maps : MapsTo (WithLp.toLp 2) (prodEuclideanBall E) (ball (0 : WithLp 2 (ℂ × E)) 1) :=
    fun p hp ↦ (withLp_mem_ball_iff (WithLp.toLp 2 p)).mpr hp
  have hR_maps : MapsTo WithLp.ofLp (ball (0 : WithLp 2 (ℂ × E)) 1) (prodEuclideanBall E) :=
    fun x hx ↦ (withLp_mem_ball_iff x).mp hx
  have hsub : ∀ γ ∈ ballGeodesicsThroughE1 E, γ ⊆ prodEuclideanBall E :=
    fun _ hγ ↦ ballGeodesicsThroughE1_subset_ball E hγ
  have hconj : ∀ hfm : MapsTo f (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1),
      IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E))
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E)) f ↔
      IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
        (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) g := fun hfm ↦
    isGeodesicPreserving_conj_iff hL.differentiableOn hL_maps hR.differentiableOn hR_maps
      (fun _ _ ↦ rfl) hL.differentiableOn hR.differentiableOn hR_maps
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsub hsub hfm
  constructor
  · intro hf
    obtain ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hgeq⟩ :=
      (mem_gp_ball_e1_nonconst_iff hg_nc).mp ((hconj hf.2.1).mp hf)
    refine ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, fun x hx ↦ ?_⟩
    simpa [g] using congrArg (WithLp.toLp 2) (hgeq ((withLp_mem_ball_iff x).mp hx))
  · rintro ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hfeq⟩
    have hgeq : EqOn g (ballCayleyInv ∘ (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
        ballCayley) (prodEuclideanBall E) := fun p hp ↦ by
      simpa [g] using congrArg WithLp.ofLp (hfeq (hL_maps hp))
    have hg := (mem_gp_ball_e1_nonconst_iff hg_nc).mpr
      ⟨m, b, Ftilde, hm_pos, hb, hFt, hineq, hgeq⟩
    have hfm : MapsTo f (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1) :=
      fun x hx ↦ hL_maps (by simpa [g] using hg.2.1 (hR_maps hx))
    exact (hconj hfm).mpr hg

/-! ### 2. Unitary transitivity and arbitrary boundary basepoints (Theorems 19 and 3) -/

/-- Unitary transitivity on the unit sphere (`main__3_.tex:91, 386-388`): for every unit vector
`ζ ∈ sphere (0 : WithLp 2 (ℂ × E)) 1`, there exists a unitary linear isometry
`Φ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E)` mapping `WithLp.toLp 2 (1, 0) ↦ ζ`. -/
theorem exists_unitary_map_e1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ζ : WithLp 2 (ℂ × E)} (hζ : ζ ∈ sphere (0 : WithLp 2 (ℂ × E)) 1) :
    ∃ Φ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E), Φ (WithLp.toLp 2 (1, 0)) = ζ := by
  let H := WithLp 2 (ℂ × E)
  let e : H := WithLp.toLp 2 (1, 0)
  have he : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e]
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let c : ℂ := if ⟪e, ζ⟫_ℂ = 0 then 1 else ⟪e, ζ⟫_ℂ / ((‖⟪e, ζ⟫_ℂ‖ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    split_ifs with h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr h0),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  let e' : H := c • e
  have he' : ‖e'‖ = 1 := by rw [norm_smul, hc_norm, one_mul, he]
  have hinner_real : ⟪e', ζ⟫_ℂ = ((‖⟪e, ζ⟫_ℂ‖ : ℝ) : ℂ) := by
    simp only [e', inner_smul_left, c]
    split_ifs with h0
    · simp [h0]
    · have hnorm_ne : ((‖⟪e, ζ⟫_ℂ‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ hnorm_ne]
  let rot : H ≃ₗᵢ[ℂ] H :=
    { toFun := fun z ↦ c • z, invFun := fun z ↦ c⁻¹ • z
      left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hc_ne]
      right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hc_ne]
      map_add' := fun z₁ z₂ ↦ smul_add c z₁ z₂
      map_smul' := fun a z ↦ by simp [smul_smul, mul_comm]
      norm_map' := fun z ↦ by simp [norm_smul, hc_norm] }
  by_cases he'ζ : e' = ζ
  · exact ⟨rot, by simpa [rot, e'] using he'ζ⟩
  · let u : H := e' - ζ
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr he'ζ
    let nu2 : ℝ := ‖u‖ ^ 2
    have hnu2_pos : 0 < nu2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let nu2c : ℂ := ((nu2 : ℝ) : ℂ)
    have hnu2c_ne : nu2c ≠ 0 := Complex.ofReal_ne_zero.mpr hnu2_pos.ne'
    have hu_inner : ⟪u, u⟫_ℂ = nu2c := by
      rw [inner_self_eq_norm_sq_to_K]; simp [nu2c, nu2]
    let refl : H → H := fun z ↦ z - ((2 : ℂ) * ⟪u, z⟫_ℂ / nu2c) • u
    have hrefl_inner : ∀ z : H, ⟪u, refl z⟫_ℂ = -⟪u, z⟫_ℂ := fun z ↦ by
      simp only [refl, inner_sub_right, inner_smul_right, hu_inner, div_mul_cancel₀ _ hnu2c_ne]
      ring
    have hrefl_invol : ∀ z : H, refl (refl z) = z := fun z ↦ by
      simp only [refl, hrefl_inner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hrefl_norm : ∀ z : H, ‖refl z‖ = ‖z‖ := by
      intro z
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      let α : ℂ := (2 : ℂ) * ⟪u, z⟫_ℂ / nu2c
      have hterm1 : (⟪z, α • u⟫_ℂ).re = 2 * Complex.normSq ⟪u, z⟫_ℂ / nu2 := by
        have h1 : ⟪z, α • u⟫_ℂ = ((2 : ℂ) * (starRingEnd ℂ ⟪u, z⟫_ℂ * ⟪u, z⟫_ℂ)) / nu2c := by
          rw [inner_smul_right, ← inner_conj_symm z u]
          dsimp [α]; rw [div_mul_eq_mul_div]; ring
        rw [h1, ← Complex.normSq_eq_conj_mul_self]
        dsimp [nu2c]; norm_cast
      have hterm2 : ‖α • u‖ ^ 2 = 4 * Complex.normSq ⟪u, z⟫_ℂ / nu2 := by
        rw [norm_smul, mul_pow]
        dsimp [α]
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hnu2_pos, div_pow, mul_pow, ← Complex.normSq_eq_norm_sq]
        change (2 ^ 2 * Complex.normSq ⟪u, z⟫_ℂ / nu2 ^ 2) * nu2 = _
        field_simp [hnu2_pos.ne']; ring
      have hnsq : ‖z - α • u‖ ^ 2 = ‖z‖ ^ 2 - 2 * (⟪z, α • u⟫_ℂ).re + ‖α • u‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) z (α • u)
      rw [hterm1, hterm2] at hnsq
      change ‖z - α • u‖ ^ 2 = ‖z‖ ^ 2
      linarith [show 2 * (2 * Complex.normSq ⟪u, z⟫_ℂ / nu2) =
        4 * Complex.normSq ⟪u, z⟫_ℂ / nu2 by ring]
    have hrefl_e' : refl e' = ζ := by
      have hconj_e'ζ : ⟪ζ, e'⟫_ℂ = ((‖⟪e, ζ⟫_ℂ‖ : ℝ) : ℂ) := by
        rw [← inner_conj_symm, hinner_real, Complex.conj_ofReal]
      have hnu2_val : nu2 = 2 - 2 * ‖⟪e, ζ⟫_ℂ‖ := by
        have hsub_sq : ‖e' - ζ‖ ^ 2 = ‖e'‖ ^ 2 - 2 * (⟪e', ζ⟫_ℂ).re + ‖ζ‖ ^ 2 :=
          norm_sub_sq (𝕜 := ℂ) e' ζ
        have hre : (⟪e', ζ⟫_ℂ).re = ‖⟪e, ζ⟫_ℂ‖ := by rw [hinner_real, Complex.ofReal_re]
        have hnu2_def : ‖e' - ζ‖ ^ 2 = nu2 := rfl
        rw [hnu2_def, he', hζ_norm, hre] at hsub_sq
        linarith
      have h2u : (2 : ℂ) * ⟪u, e'⟫_ℂ = nu2c := by
        have hin : ⟪u, e'⟫_ℂ = 1 - ((‖⟪e, ζ⟫_ℂ‖ : ℝ) : ℂ) := by
          simp only [u, inner_sub_left, inner_self_eq_norm_sq_to_K, he', hconj_e'ζ]; norm_num
        rw [hin]
        dsimp [nu2c]
        rw [hnu2_val]
        push_cast
        ring
      simp only [refl, h2u, div_self hnu2c_ne, one_smul]
      dsimp [u]; abel
    let householder : H ≃ₗᵢ[ℂ] H :=
      { toFun := refl, invFun := refl, left_inv := hrefl_invol, right_inv := hrefl_invol,
        map_add' := fun z₁ z₂ ↦ by simp only [refl, inner_add_right]; module
        map_smul' := fun a z ↦ by
          simp only [refl, inner_smul_right, RingHom.id_apply]
          have : (2 : ℂ) * (a * ⟪u, z⟫_ℂ) / nu2c = a * ((2 : ℂ) * ⟪u, z⟫_ℂ / nu2c) := by ring
          rw [this, mul_smul, ← smul_sub]
        norm_map' := hrefl_norm }
    refine ⟨rot.trans householder, ?_⟩
    change householder (rot e) = ζ
    exact hrefl_e'

/-- Unitary conjugation reduction for boundary basepoints in the Hilbert unit ball:
$f \in GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta, \mathfrak{G}^{\mathbb{B}^n}_\xi)$ if and only
if $f$ agrees on $\mathbb{B}^n$ with $\Phi_\xi \circ g \circ \Phi_\zeta^{-1}$ for some
$g \in GP(\mathfrak{G}^{\mathbb{B}^n}_{e_1})$. -/
theorem mem_gp_ball_boundary_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Φ_ζ Φ_ξ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E))
    {f : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E)}
    (hfm : MapsTo f (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)) :
    IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
      (imageFamily (Φ_ζ ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E))
      (imageFamily (Φ_ξ ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E)) f ↔
    ∃ g : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E),
      IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E))
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E)) g ∧
        EqOn f (Φ_ξ ∘ g ∘ Φ_ζ.symm) (ball (0 : WithLp 2 (ℂ × E)) 1) := by
  let Fe1 : Set (Set (WithLp 2 (ℂ × E))) :=
    imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E)
  have hF_eq : ∀ U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E),
      imageFamily (U ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E) = imageFamily U Fe1 := by
    intro U; ext γ; simp only [Fe1, mem_imageFamily_iff]
    exact ⟨fun ⟨γ', hγ', h⟩ ↦ ⟨_, ⟨γ', hγ', rfl⟩, (Set.image_image U (WithLp.toLp 2) γ').trans h⟩,
      fun ⟨_, ⟨γ', hγ', rfl⟩, h⟩ ↦ ⟨γ', hγ', (Set.image_image U (WithLp.toLp 2) γ').symm.trans h⟩⟩
  have hFe1_sub : ∀ γ ∈ Fe1, γ ⊆ ball (0 : WithLp 2 (ℂ × E)) 1 := by
    rintro _ ⟨γ', hγ', rfl⟩ _ ⟨p, hp, rfl⟩
    exact (withLp_mem_ball_iff _).mpr (ballGeodesicsThroughE1_subset_ball E hγ' hp)
  have hΦ_maps : ∀ U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E),
      MapsTo U (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1) := fun U z hz ↦ by
    rw [mem_ball_zero_iff, U.norm_map]; exact mem_ball_zero_iff.mp hz
  have hΦ_diff : ∀ U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E),
      DifferentiableOn ℂ U (ball (0 : WithLp 2 (ℂ × E)) 1) := fun U ↦
    U.toContinuousLinearEquiv.differentiable.differentiableOn
  rw [hF_eq Φ_ζ, hF_eq Φ_ξ, isGeodesicPreserving_conj_iff
    (hΦ_diff Φ_ζ) (hΦ_maps Φ_ζ) (hΦ_diff Φ_ζ.symm) (hΦ_maps Φ_ζ.symm)
    (fun z _ ↦ Φ_ζ.apply_symm_apply z)
    (hΦ_diff Φ_ξ) (hΦ_diff Φ_ξ.symm) (hΦ_maps Φ_ξ.symm)
    (fun z _ ↦ Φ_ξ.symm_apply_apply z) (fun z _ ↦ Φ_ξ.apply_symm_apply z)
    hFe1_sub hFe1_sub hfm]
  refine ⟨fun hg ↦ ⟨Φ_ξ.symm ∘ f ∘ Φ_ζ, hg, fun z _ ↦ by
    simp only [Function.comp_apply, Φ_ζ.apply_symm_apply, Φ_ξ.apply_symm_apply]⟩, ?_⟩
  rintro ⟨g, hg, heq⟩
  have hconj_eq : EqOn (Φ_ξ.symm ∘ f ∘ Φ_ζ) g (ball (0 : WithLp 2 (ℂ × E)) 1) := fun z hz ↦ by
    simp only [Function.comp_apply, heq (hΦ_maps Φ_ζ hz), Φ_ζ.symm_apply_apply,
      Φ_ξ.symm_apply_apply]
  refine ⟨hg.1.congr hconj_eq, fun z hz ↦ by rw [hconj_eq hz]; exact hg.2.1 hz, fun γ hγ ↦ ?_⟩
  obtain ⟨γ', hγ', hsub⟩ := hg.2.2 γ hγ
  refine ⟨γ', hγ', ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hsub ⟨z, hz, rfl⟩
  rwa [← hconj_eq (hFe1_sub γ hγ hz)] at h

/-- **Theorem 19** (`main__3_.tex:386-388`): given boundary points $\zeta, \xi$ and unitary
automorphisms $\Phi_\zeta, \Phi_\xi$ sending $e_1 = (1, 0)$ to $\zeta$ and $\xi$ respectively, a
nonconstant map $f$ belongs to $GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta,
\mathfrak{G}^{\mathbb{B}^n}_\xi)$ if and only if it agrees on $\mathbb{B}^n$ with
$\Phi_\xi \circ C_{e_1}^{-1} \circ F \circ C_{e_1} \circ \Phi_\zeta^{-1}$ where
$F(z_1, z') = (m z_1 + b(z'), \tilde{F}(z'))$ with $m > 0$, $b, \tilde{F}$ entire, and
$\|\tilde{F}(z')\|^2 \le m\|z'\|^2 + \mathrm{Im}(b(z'))$. -/
theorem mem_gp_ball_boundary_nonconst_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ζ ξ : WithLp 2 (ℂ × E)}
    (Φ_ζ Φ_ξ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E))
    (hΦ_ζ : Φ_ζ (WithLp.toLp 2 (1, 0)) = ζ) (hΦ_ξ : Φ_ξ (WithLp.toLp 2 (1, 0)) = ξ)
    {f : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E)}
    (hfnc : ∃ x₁ ∈ ball (0 : WithLp 2 (ℂ × E)) 1,
      ∃ x₂ ∈ ball (0 : WithLp 2 (ℂ × E)) 1, f x₁ ≠ f x₂) :
    IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
      (ballGeodesicsThroughBoundary ζ) (ballGeodesicsThroughBoundary ξ) f ↔
    ∃ (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      0 < m ∧ Differentiable ℂ b ∧ Differentiable ℂ Ftilde ∧
        (∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im) ∧
        EqOn f (Φ_ξ ∘ WithLp.toLp 2 ∘ ballCayleyInv ∘
          (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
          ballCayley ∘ WithLp.ofLp ∘ Φ_ζ.symm) (ball (0 : WithLp 2 (ℂ × E)) 1) := by
  rw [ballGeodesicsThroughBoundary_eq_imageFamily Φ_ζ hΦ_ζ,
    ballGeodesicsThroughBoundary_eq_imageFamily Φ_ξ hΦ_ξ]
  have hΦ_maps : ∀ U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E),
      MapsTo U (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1) := fun U z hz ↦ by
    rw [mem_ball_zero_iff, U.norm_map]; exact mem_ball_zero_iff.mp hz
  have hg_nc_of_eq : ∀ {g : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E)},
      EqOn f (Φ_ξ ∘ g ∘ Φ_ζ.symm) (ball (0 : WithLp 2 (ℂ × E)) 1) →
      ∃ y₁ ∈ ball (0 : WithLp 2 (ℂ × E)) 1,
        ∃ y₂ ∈ ball (0 : WithLp 2 (ℂ × E)) 1, g y₁ ≠ g y₂ := by
    intro g heq
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hfnc
    refine ⟨Φ_ζ.symm x₁, hΦ_maps Φ_ζ.symm hx₁, Φ_ζ.symm x₂, hΦ_maps Φ_ζ.symm hx₂, fun h ↦ hne ?_⟩
    rw [heq hx₁, heq hx₂]
    simp only [Function.comp_apply, h]
  constructor
  · intro hf
    obtain ⟨g, hg, heq⟩ := (mem_gp_ball_boundary_iff Φ_ζ Φ_ξ hf.2.1).mp hf
    obtain ⟨m, b, Ftilde, hm, hb, hFt, hineq, hgeq⟩ :=
      (mem_gp_lpBall_e1_nonconst_iff (hg_nc_of_eq heq)).mp hg
    refine ⟨m, b, Ftilde, hm, hb, hFt, hineq, fun z hz ↦ ?_⟩
    rw [heq hz]
    simp only [Function.comp_apply, hgeq (hΦ_maps Φ_ζ.symm hz)]
  · rintro ⟨m, b, Ftilde, hm, hb, hFt, hineq, heq⟩
    let g : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E) :=
      WithLp.toLp 2 ∘ ballCayleyInv ∘
        (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
        ballCayley ∘ WithLp.ofLp
    have hg : IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E))
        (imageFamily (WithLp.toLp 2) (ballGeodesicsThroughE1 E)) g :=
      (mem_gp_lpBall_e1_nonconst_iff (hg_nc_of_eq heq)).mpr
        ⟨m, b, Ftilde, hm, hb, hFt, hineq, fun _ _ ↦ rfl⟩
    have hfm : MapsTo f (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1) :=
      fun z hz ↦ by rw [heq hz]; exact hΦ_maps Φ_ξ (hg.2.1 (hΦ_maps Φ_ζ.symm hz))
    exact (mem_gp_ball_boundary_iff Φ_ζ Φ_ξ hfm).mpr ⟨g, hg, heq⟩

/-- **Theorem 3** (`main__3_.tex:84-94`): for any boundary points
$\zeta, \xi \in \partial\mathbb{B}^n$, a nonconstant map $f$ belongs to
$GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta, \mathfrak{G}^{\mathbb{B}^n}_\xi)$ if and only if there
exist unitary automorphisms $\Phi_\zeta, \Phi_\xi$ sending $e_1 = (1, 0) \mapsto \zeta, \xi$,
a scalar $m > 0$, and entire maps $b, \tilde{F}$ with
$\|\tilde{F}(z')\|^2 \le m\|z'\|^2 + \mathrm{Im}(b(z'))$ representing $f$ on $\mathbb{B}^n$. -/
theorem mem_gp_ball_boundary_exists_unitary_nonconst_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ζ ξ : WithLp 2 (ℂ × E)}
    (hζ : ζ ∈ sphere (0 : WithLp 2 (ℂ × E)) 1) (hξ : ξ ∈ sphere (0 : WithLp 2 (ℂ × E)) 1)
    {f : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E)}
    (hfnc : ∃ x₁ ∈ ball (0 : WithLp 2 (ℂ × E)) 1,
      ∃ x₂ ∈ ball (0 : WithLp 2 (ℂ × E)) 1, f x₁ ≠ f x₂) :
    IsGeodesicPreserving (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1)
      (ballGeodesicsThroughBoundary ζ) (ballGeodesicsThroughBoundary ξ) f ↔
    ∃ (Φ_ζ Φ_ξ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E))
      (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      Φ_ζ (WithLp.toLp 2 (1, 0)) = ζ ∧ Φ_ξ (WithLp.toLp 2 (1, 0)) = ξ ∧
      0 < m ∧ Differentiable ℂ b ∧ Differentiable ℂ Ftilde ∧
        (∀ z' : E, ‖Ftilde z'‖ ^ 2 ≤ m * ‖z'‖ ^ 2 + (b z').im) ∧
        EqOn f (Φ_ξ ∘ WithLp.toLp 2 ∘ ballCayleyInv ∘
          (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘
          ballCayley ∘ WithLp.ofLp ∘ Φ_ζ.symm) (ball (0 : WithLp 2 (ℂ × E)) 1) := by
  obtain ⟨Φ_ζ₀, hΦ_ζ₀⟩ := exists_unitary_map_e1 E hζ
  obtain ⟨Φ_ξ₀, hΦ_ξ₀⟩ := exists_unitary_map_e1 E hξ
  constructor
  · intro hf
    obtain ⟨m, b, Ftilde, hm, hb, hFt, hineq, heq⟩ :=
      (mem_gp_ball_boundary_nonconst_iff Φ_ζ₀ Φ_ξ₀ hΦ_ζ₀ hΦ_ξ₀ hfnc).mp hf
    exact ⟨Φ_ζ₀, Φ_ξ₀, m, b, Ftilde, hΦ_ζ₀, hΦ_ξ₀, hm, hb, hFt, hineq, heq⟩
  · rintro ⟨Φ_ζ, Φ_ξ, m, b, Ftilde, hΦ_ζ, hΦ_ξ, hm, hb, hFt, hineq, heq⟩
    exact (mem_gp_ball_boundary_nonconst_iff Φ_ζ Φ_ξ hΦ_ζ hΦ_ξ hfnc).mpr
      ⟨m, b, Ftilde, hm, hb, hFt, hineq, heq⟩

/-! ### 3. Source erratum counterexample for constant maps in Theorems 3 and 19 -/

/-- Counterexample to the unqualified $m > 0$ classification in Theorems 3 and 19
(`main__3_.tex:84-94, 386-388`): the constant map `fun _ ↦ (0 : ℂ × E)` belongs to
`GP(𝔊^{𝔹^n}_{e_1})` because `(0, 0) = ballCayleyInv (I, 0)` lies on the vertical Siegel
geodesic through `(I, 0)`. -/
theorem counterexample_thm3_thm19_constant (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
      (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) (fun _ ↦ (0 : ℂ × E)) := by
  have h0_ball : (0 : ℂ × E) ∈ prodEuclideanBall E := by simp
  have h0_geo : (0 : ℂ × E) ∈ ballCayleyInv '' siegelVerticalGeodesic 0 (0 : E) := by
    refine ⟨(I, 0), ⟨1, by simp, by simp⟩, ?_⟩
    simp only [ballCayleyInv_apply, smul_zero]
    apply Prod.ext
    · dsimp only [Prod.fst_zero]
      have h2I : I + I = 2 * I := by ring
      rw [h2I, div_self (mul_ne_zero (by norm_num) I_ne_zero), sub_self]
    · rfl
  exact isGeodesicPreserving_const h0_ball
    ⟨siegelVerticalGeodesic 0 (0 : E), ⟨0, 0, rfl⟩, rfl⟩ h0_geo

/-- The constant map `fun _ ↦ (0 : ℂ × E)` cannot be represented on `prodEuclideanBall E` as
`ballCayleyInv ∘ (fun q ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘ ballCayley` with `m > 0`. -/
theorem not_exists_siegel_affine_pos_eqOn_zero (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ¬ ∃ (m : ℝ) (b : E → ℂ) (Ftilde : E → E),
      0 < m ∧
        EqOn (fun _ ↦ (0 : ℂ × E))
          (ballCayleyInv ∘ (fun q : ℂ × E ↦ ((m : ℂ) * q.1 + b q.2, Ftilde q.2)) ∘ ballCayley)
          (prodEuclideanBall E) := by
  rintro ⟨m, b, Ftilde, hm_pos, heq⟩
  have hinv_fst : ∀ w : ℂ, 2 * w / (I + w) - 1 = 0 → w = I := by
    intro w hw
    have hden : I + w ≠ 0 := fun h0 ↦
      neg_ne_zero.mpr one_ne_zero (by rwa [h0, div_zero, zero_sub] at hw)
    field_simp [hden] at hw
    linear_combination hw
  have hp1 : (0 : ℂ × E) ∈ prodEuclideanBall E := by simp
  have hp2 : ((1 / 2 : ℂ), (0 : E)) ∈ prodEuclideanBall E := by
    simp only [mem_prodEuclideanBall_iff, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]; norm_num
  have hq1_fst : (ballCayley (0 : ℂ × E)).1 = I := by simp [ballCayley_apply]
  have hq1_snd : (ballCayley (0 : ℂ × E)).2 = 0 := by simp [ballCayley_apply]
  have hq2_fst : (ballCayley ((1 / 2 : ℂ), (0 : E))).1 = 3 * I := by
    simp only [ballCayley_apply]
    have h1 : (1 : ℂ) - 1 / 2 ≠ 0 := by norm_num
    field_simp [h1]
    ring
  have hq2_snd : (ballCayley ((1 / 2 : ℂ), (0 : E))).2 = 0 := by simp [ballCayley_apply]
  have heq1 := congrArg (fun p : ℂ × E ↦ p.1) (heq hp1)
  have heq2 := congrArg (fun p : ℂ × E ↦ p.1) (heq hp2)
  simp only [Function.comp_apply, ballCayleyInv_apply, Prod.fst_zero, hq1_fst, hq1_snd,
    hq2_fst, hq2_snd] at heq1 heq2
  have hw1 : (m : ℂ) * I + b 0 = I := hinv_fst _ heq1.symm
  have hw2 : (m : ℂ) * (3 * I) + b 0 = I := hinv_fst _ heq2.symm
  have hdiff : (m : ℂ) * (2 * I) = 0 := by linear_combination hw2 - hw1
  have him := congrArg Complex.im hdiff
  simp at him
  linarith

end Papers.arxiv_2509_17814
