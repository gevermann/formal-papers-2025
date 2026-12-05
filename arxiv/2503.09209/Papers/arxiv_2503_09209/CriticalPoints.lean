module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.LoopBlowUp

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Critical Points of the Blown-Up Action Functional and Regularized Delay Equation

Variational analysis of the regularized blown-up action functional $\mathcal{F}$ and its
equivalence with the regularized second-order delay equation for Urs Frauenfelder, *Periodic orbits
in time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `pullbackTwoForm_complexSquaring_complexVolumeForm`,
  `pullbackTwoForm_complexSquaring_magneticTwoForm`: pullbacks under $\varsigma(z) = z^2$.
* `hasDerivAt_kineticPart`, `hasDerivAt_magneticPart`, `hasDerivAt_coulombPart`,
  `hasDerivAt_reparamLift_variation`, `hasDerivAt_electricPart`, `hasDerivAt_blownUpAction`:
  first variations of $\mathcal{K}, \mathcal{A}, \mathcal{C}, t_z, \mathcal{E}, \mathcal{F}$.
* `regularizedFirstIntegral`, `regularizedFirstIntegral_eq_one`,
  `two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero`: conserved first integral equal to $1$.
* `isCriticalPointBlownUpAction_iff_satisfiesDelayEq`,
  `isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq`: equivalence between critical points
  of $\mathcal{F}$ and `SatisfiesDelayEq` on $\mathfrak{L^*Z}_0$ and $\mathfrak{L^*_-Z}_0$.

## Source correspondence

* Section 4 (`\label{critic}`–`\label{delay}`): two-form pullbacks, action variations, conserved
  first integral, and untwisted critical-point equivalence.
* Section 7: twisted critical-point equivalence.

## Formalization Notes

* With $+\mathcal{A}$ in `blownUpAction` (matching `starkZeemanAction`), integration by parts gives
  $d\mathcal{A}(z)\zeta = -4\langle |z|^2 B(z^2) i z', \zeta\rangle$ rather than $+4\langle \dots
  \rangle$ in `\label{da}`, yielding the $-\frac{|z|^2 B(z^2)}{\|z\|^2} i z'$ Lorentz term.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2503_09209

/-! ### 1. Pullback of Planar Two-Forms under Complex Squaring -/

private lemma fderiv_complexSquaring (z : ℂ) : fderiv ℝ complexSquaring z =
    (ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).restrictScalars ℝ := by
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := (hasDerivAt_pow 2 z).congr_deriv (by ring)
  rw [funext complexSquaring_def]; exact (hsq.hasFDerivAt.restrictScalars ℝ).fderiv

/-- Pullback of $dq_1 \wedge dq_2$ under $\varsigma(z) = z^2$:
$\varsigma^*(dq_1 \wedge dq_2)_z = 4|z|^2\,dz_1 \wedge dz_2$. -/
@[simp, grind =]
theorem pullbackTwoForm_complexSquaring_complexVolumeForm (z : ℂ) :
    pullbackTwoForm complexSquaring complexVolumeForm z = (4 * ‖z‖ ^ 2) • complexVolumeForm z := by
  ext v; change ((complexVolumeForm (complexSquaring z)).compContinuousLinearMap
    (fderiv ℝ complexSquaring z)) v = ((4 * ‖z‖ ^ 2) • complexVolumeForm z) v
  rw [fderiv_complexSquaring, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [ContinuousAlternatingMap.smul_apply, complexVolumeForm_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, ← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im, re_ofNat, im_ofNat]; ring

/-- Pullback of $\sigma = B\,dq_1 \wedge dq_2$ under $\varsigma(z) = z^2$:
$\varsigma^*\sigma(z) = 4|z|^2 B(z^2)\,dz_1 \wedge dz_2$. -/
@[simp, grind =]
theorem pullbackTwoForm_complexSquaring_magneticTwoForm (B : ℂ → ℝ) (z : ℂ) :
    pullbackTwoForm complexSquaring (magneticTwoForm B) z =
      (4 * ‖z‖ ^ 2 * B (z ^ 2)) • complexVolumeForm z := by
  ext v; change ((magneticTwoForm B (complexSquaring z)).compContinuousLinearMap
    (fderiv ℝ complexSquaring z)) v = ((4 * ‖z‖ ^ 2 * B (z ^ 2)) • complexVolumeForm z) v
  have hsmul : ((B (z ^ 2) • complexVolumeForm (z ^ 2)).compContinuousLinearMap
      (fderiv ℝ complexSquaring z)) v = B (z ^ 2) * (((complexVolumeForm
        (complexSquaring z)).compContinuousLinearMap (fderiv ℝ complexSquaring z)) v) := by
    rw [complexSquaring_apply]; rfl
  rw [complexSquaring_apply, magneticTwoForm_def, hsmul]
  change B (z ^ 2) * (pullbackTwoForm complexSquaring complexVolumeForm z v) = _
  rw [pullbackTwoForm_complexSquaring_complexVolumeForm]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

/-- Pointwise evaluation of $\varsigma^*\sigma(z)$ in Euclidean inner-product form. -/
theorem pullbackTwoForm_complexSquaring_magneticTwoForm_eq_re_mul_conj (B : ℂ → ℝ) (z u v : ℂ) :
    pullbackTwoForm complexSquaring (magneticTwoForm B) z ![u, v] =
      4 * ((((‖z‖ ^ 2 * B (z ^ 2) : ℝ) : ℂ) * I * u) * conj v).re := by
  rw [pullbackTwoForm_complexSquaring_magneticTwoForm]
  simp only [ContinuousAlternatingMap.smul_apply, complexVolumeForm_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, conj_re, conj_im]; ring

/-! ### 2. Smoothness and Calculus Helpers for Potentials and Integrals -/

private lemma hasDerivAt_affine_ray (a b : ℂ) : HasDerivAt (fun s : ℝ ↦ a + (s : ℂ) * b) b 0 := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * b) ((1 : ℂ) * b) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := 0)).congr_deriv (by simp)).mul_const b
  exact ((hasDerivAt_const (0 : ℝ) a).add h0).congr_deriv (by simp)

private lemma hasDerivAt_norm_sq_curve {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun u ↦ ‖f u‖ ^ 2) (2 * (f' * conj (f τ)).re) τ := by
  rw [show (fun u ↦ ‖f u‖ ^ 2) = fun u ↦ (f u).re * (f u).re + (f u).im * (f u).im from
    funext fun u ↦ by rw [← normSq_eq_norm_sq, normSq_apply]]
  have hre : HasDerivAt (fun u ↦ (f u).re) f'.re τ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have him : HasDerivAt (fun u ↦ (f u).im) f'.im τ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hf
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]; ring
private lemma deriv_perturbed_curve {z ζ : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ)
    (s : ℝ) : deriv (fun τ ↦ z τ + (s : ℂ) * ζ τ) = fun τ ↦ deriv z τ + (s : ℂ) * deriv ζ τ :=
  funext fun τ ↦ ((hz.differentiable (by simp) τ).hasDerivAt.add
    ((hζ.differentiable (by simp) τ).hasDerivAt.const_mul (s : ℂ))).deriv
private lemma l2Inner_real_mul_left (r : ℝ) (ξ η : ℝ → ℂ) :
    l2Inner (fun t ↦ (r : ℂ) * ξ t) η = r * l2Inner ξ η := by
  simp only [l2Inner_def, mul_assoc, re_ofReal_mul, intervalIntegral.integral_const_mul]
private lemma l2Inner_sub_left {ξ₁ ξ₂ η : ℝ → ℂ} (h₁ : ContinuousOn ξ₁ (Icc 0 1))
    (h₂ : ContinuousOn ξ₂ (Icc 0 1)) (hη : ContinuousOn η (Icc 0 1)) :
    l2Inner (ξ₁ - ξ₂) η = l2Inner ξ₁ η - l2Inner ξ₂ η := by
  rw [sub_eq_add_neg, l2Inner_add_left h₁ h₂.neg hη, l2Inner_neg_left, sub_eq_add_neg]
private lemma continuous_oneForm_apply {X : Type*} [TopologicalSpace X]
    {f : X → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {v : X → ℂ} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x ↦ f x ![v x] := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ)).symm
  rw [show (fun x ↦ f x ![v x]) = fun x ↦ (L (f x)) (v x) from funext fun x ↦ by
    rw [show (![v x] : Fin 1 → ℂ) = fun _ ↦ v x from funext fun i ↦ by fin_cases i; rfl]; rfl]
  exact (L.continuous.comp hf).clm_apply hv
private lemma contDiffOn_oneForm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {v : X → ℂ} (hf : ContDiffOn ℝ ∞ f S)
    (hv : ContDiffOn ℝ ∞ v S) : ContDiffOn ℝ ∞ (fun x ↦ f x ![v x]) S := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ)).symm
  rw [show (fun x ↦ f x ![v x]) = fun x ↦ (L (f x)) (v x) from funext fun x ↦ by
    rw [show (![v x] : Fin 1 → ℂ) = fun _ ↦ v x from funext fun i ↦ by fin_cases i; rfl]; rfl]
  exact (L.contDiff.comp_contDiffOn hf).clm_apply hv
private lemma hasDerivAt_oneForm_comp {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {γ v : ℝ → ℂ} {γ' v' : ℂ}
    {x : ℝ} (hA : DifferentiableAt ℝ A (γ x)) (hγ : HasDerivAt γ γ' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ A (γ y) ![v y]) ((fderiv ℝ A (γ x) γ') ![v x] + A (γ x) ![v']) x := by
  have hVec : ∀ i : Fin 1, HasFDerivAt (fun y ↦ (![v y] : Fin 1 → ℂ) i)
      (ContinuousLinearMap.toSpanSingleton ℝ v') x := fun i ↦ by fin_cases i; exact hv.hasFDerivAt
  have hEval := ((hA.hasFDerivAt.comp x hγ.hasFDerivAt).continuousAlternatingMap_apply
    hVec).hasDerivAt
  change HasDerivAt (fun y ↦ A (γ y) fun i ↦ (![v y] : Fin 1 → ℂ) i) _ x at hEval
  rw [show (fun y ↦ A (γ y) fun i ↦ (![v y] : Fin 1 → ℂ) i) = fun y ↦ A (γ y) ![v y] from
    funext fun y ↦ congrArg (A (γ y)) (funext fun i ↦ by fin_cases i; rfl)] at hEval
  refine hEval.congr_deriv ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
    ContinuousAlternatingMap.toContinuousLinearMap_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Fin.sum_univ_one, Function.comp_apply]
  rw [show update (fun i : Fin 1 ↦ (![v x] : Fin 1 → ℂ) i) 0 v' = ![v'] from
      funext fun i ↦ by fin_cases i; rfl,
    show (fun i : Fin 1 ↦ (![v x] : Fin 1 → ℂ) i) = ![v x] from funext fun i ↦ by fin_cases i; rfl]
private lemma hasDerivAt_integral_of_contDiffOn_pt {U : Set ℝ} (hU : IsOpen U) (h0U : (0 : ℝ) ∈ U)
    {F : ℝ → ℝ → ℝ} (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Icc (0 : ℝ) 1))
    {F' : ℝ → ℝ} (hF' : ∀ τ, HasDerivAt (fun s ↦ F s τ) (F' τ) 0) (hF'_cont : Continuous F') :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..1, F s τ) (∫ τ in (0 : ℝ)..1, F' τ) 0 := by
  have hF_uIcc : ContDiffOn ℝ 1 F.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  have hdI := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU.mem_nhds h0U) hF_uIcc).hasDerivAt
  have hpt : ∀ τ, fderiv ℝ (fun s ↦ F s τ) 0 1 = F' τ := fun τ ↦ (hF' τ).deriv
  let toSpanR : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  have hspan (L : ℝ →L[ℝ] ℝ) : L = toSpanR (L 1) := ContinuousLinearMap.ext fun x ↦ by
    have hx := L.map_smul x (1 : ℝ); simp only [smul_eq_mul, mul_one] at hx
    simp only [toSpanR, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hx]; ring
  have hint_clm : IntervalIntegrable (fun τ : ℝ ↦ fderiv ℝ (fun s ↦ F s τ) 0) volume 0 1 := by
    rw [funext fun τ ↦ hspan (fderiv ℝ (fun s ↦ F s τ) 0)]; simp_rw [hpt]
    exact (toSpanR.continuous.comp hF'_cont).intervalIntegrable 0 1
  refine hdI.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hint_clm 1,
    intervalIntegral.integral_congr (fun τ _ ↦ hpt τ)]
private lemma contDiffOn_B_of_extDeriv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q) : ContDiffOn ℝ ∞ B Q₀ := by
  have hrot := (extDeriv_eq_magneticTwoForm_iff_oneFormRot hQ₀ hA).mp hdA
  have hcomp (w u : ℂ) : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ (fun z ↦ A z ![w]) q u) Q₀ :=
    ((contDiffOn_oneForm_apply hA contDiffOn_const).fderiv_of_isOpen hQ₀ (by simp)).clm_apply
      contDiffOn_const
  have hrot_sm : ContDiffOn ℝ ∞ (oneFormRot A) Q₀ := by
    rw [funext (oneFormRot_def A)]; exact (hcomp I 1).sub (hcomp 1 I)
  exact hrot_sm.congr fun q hq ↦ (hrot q hq).symm
private lemma exists_pos_ball_sq_mem {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ∃ δ > (0 : ℝ), ∀ s ∈ ball (0 : ℝ) δ, ∀ τ ∈ Icc (0 : ℝ) 1, (z τ + (s : ℂ) * ζ τ) ^ 2 ∈ Q₀ := by
  let S : Set (ℝ × ℝ) := {p | (z p.2 + (p.1 : ℂ) * ζ p.2) ^ 2 ∈ Q₀}
  have hS_open : IsOpen S := hQ₀.preimage (((hz.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (hζ.comp continuous_snd))).pow 2)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ S := by
    rintro ⟨s, τ⟩ ⟨hs, _⟩; simp only [mem_singleton_iff] at hs; subst hs; simpa [S] using hm τ
  obtain ⟨V, W, hV_open, _, h0V, hIccW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hS_open hsub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (mem_singleton 0))
  exact ⟨δ, hδ_pos, fun s hs τ hτ ↦ by
    have hp : (s, τ) ∈ S := hVW ⟨hball hs, hIccW hτ⟩; exact hp⟩
private lemma hasDerivAt_E_comp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {γ : ℝ → ℂ} {γ' : ℂ}
    {θ : ℝ → ℝ} {θ' x : ℝ} (hγ : HasDerivAt γ γ' x) (hθ : HasDerivAt θ θ' x) (hmem : γ x ∈ Q₀) :
    HasDerivAt (fun y ↦ E (γ y) (θ y : UnitAddCircle))
      ((conjComplexGrad (electricPotentialAt E (θ x : UnitAddCircle)) (γ x) * γ').re +
        θ' * timeDerivElectric E (θ x) (γ x)) x := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) :=
    (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun q : ℂ ↦ (q, θ x)) (ContinuousLinearMap.inl ℝ ℂ ℝ) (γ x) :=
    (hasFDerivAt_id (γ x)).prodMk (hasFDerivAt_const (θ x) (γ x))
  have hcomp1 := hd_pair.hasFDerivAt.comp (γ x) hinl
  change HasFDerivAt (electricPotentialAt E (θ x : UnitAddCircle)) _ (γ x) at hcomp1
  have hf1 : fderiv ℝ (electricPotentialAt E (θ x : UnitAddCircle)) (γ x) γ' =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) (γ', 0) :=
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L γ') hcomp1.fderiv
  have hinr : HasDerivAt (fun u : ℝ ↦ (γ x, u)) (0, 1) (θ x) :=
    ((hasFDerivAt_const (γ x) (θ x)).prodMk (hasFDerivAt_id (θ x))).hasDerivAt
  have hf2 : timeDerivElectric E (θ x) (γ x) =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ x, θ x) (0, 1) := by
    rw [timeDerivElectric_def]; exact (hd_pair.hasFDerivAt.comp_hasDerivAt (θ x) hinr).deriv
  have hcomp := hd_pair.hasFDerivAt.comp_hasDerivAt x
    (hγ.hasFDerivAt.prodMk hθ.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun y ↦ E (γ y) (θ y : UnitAddCircle)) _ x at hcomp
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [show (γ', θ') = (γ', (0 : ℝ)) + θ' • ((0 : ℂ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, ← hf1, ← hf2, re_conjComplexGrad_mul]
private lemma contDiff_primitive_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun τ ↦ ∫ σ in (0 : ℝ)..τ, f σ) := by
  have hd : deriv (fun τ ↦ ∫ σ in (0 : ℝ)..τ, f σ) = f :=
    funext fun τ ↦ (hf.continuous.integral_hasStrictDerivAt 0 τ).hasDerivAt.deriv
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun τ ↦ (hf.continuous.integral_hasStrictDerivAt 0 τ).hasDerivAt.differentiableAt,
      by rw [hd]; exact hf⟩
private lemma contDiff_upper_integral_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun τ ↦ ∫ σ in τ..1, f σ) := by
  have hd : deriv (fun τ ↦ ∫ σ in (1 : ℝ)..τ, f σ) = f :=
    funext fun τ ↦ (hf.continuous.integral_hasStrictDerivAt 1 τ).hasDerivAt.deriv
  have h1 : ContDiff ℝ ∞ (fun τ ↦ -(∫ σ in (1 : ℝ)..τ, f σ)) :=
    (contDiff_infty_iff_deriv.mpr
      ⟨fun τ ↦ (hf.continuous.integral_hasStrictDerivAt 1 τ).hasDerivAt.differentiableAt,
        by rw [hd]; exact hf⟩).neg
  rwa [show (fun τ ↦ ∫ σ in τ..1, f σ) = fun τ ↦ -(∫ σ in (1 : ℝ)..τ, f σ) from
    funext fun τ ↦ intervalIntegral.integral_symm 1 τ]
private lemma hasDerivAt_upper_integral_one {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    HasDerivAt (fun u ↦ ∫ σ in u..1, f σ) (-f τ) τ := by
  have h := (hf.integral_hasStrictDerivAt 1 τ).hasDerivAt.neg
  change HasDerivAt (fun u ↦ -(∫ σ in (1 : ℝ)..u, f σ)) (-f τ) τ at h
  rwa [show (fun u ↦ -(∫ σ in (1 : ℝ)..u, f σ)) = fun u ↦ ∫ σ in u..1, f σ from
    funext fun u ↦ (intervalIntegral.integral_symm 1 u).symm] at h
private lemma integral_mul_integral_Icc_swap {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    (∫ τ in (0 : ℝ)..1, g τ * (∫ σ in (0 : ℝ)..τ, h σ)) =
      ∫ σ in (0 : ℝ)..1, (∫ τ in σ..1, g τ) * h σ := by
  let U : ℝ → ℝ := fun τ ↦ ∫ σ in (0 : ℝ)..τ, h σ
  let V : ℝ → ℝ := fun τ ↦ ∫ u in (1 : ℝ)..τ, g u
  have hU : ∀ τ, HasDerivAt U (h τ) τ := fun τ ↦ (hh.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hV : ∀ τ, HasDerivAt V (g τ) τ := fun τ ↦ (hg.integral_hasStrictDerivAt 1 τ).hasDerivAt
  have hU_c : Continuous U := (intervalIntegral.differentiable_integral_of_continuous hh).continuous
  have hV_c : Continuous V := (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have hi1 : IntervalIntegrable (fun τ ↦ h τ * V τ) volume 0 1 :=
    (hh.mul hV_c).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun τ ↦ U τ * g τ) volume 0 1 :=
    (hU_c.mul hg).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ (hU τ).mul (hV τ)) (hi1.add hi2)
  have hbd01 : (U * V) 1 - (U * V) 0 = 0 := by simp [U, V]
  rw [hbd01, intervalIntegral.integral_add hi1 hi2] at hftc
  have hsym : (∫ τ in (0 : ℝ)..1, h τ * V τ) = -∫ σ in (0 : ℝ)..1, (∫ τ in σ..1, g τ) * h σ := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hv : V σ = -∫ τ in σ..1, g τ := intervalIntegral.integral_symm σ 1
    dsimp only [V] at hv ⊢; rw [hv]; ring
  have hcomm : (∫ τ in (0 : ℝ)..1, U τ * g τ) = ∫ τ in (0 : ℝ)..1, g τ * U τ :=
    intervalIntegral.integral_congr fun τ _ ↦ mul_comm _ _
  linarith
private lemma contDiff_norm_sq_curve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun τ ↦ ‖z τ‖ ^ 2) := (contDiff_norm_sq ℝ).comp hz
private lemma contDiff_fderiv_E_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (v : ℂ × ℝ) :
    ContDiff ℝ ∞ (fun τ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) v) :=
  ((((isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE).fderiv_of_isOpen
    (hQ₀.prod isOpen_univ) (by simp)).comp_contDiff
    ((hz.pow 2).prodMk (contDiff_reparamLift hz)) fun τ ↦ ⟨hm τ, trivial⟩).clm_apply contDiff_const
private lemma contDiff_timeDerivElectric_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (fun τ ↦ timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2)) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  rw [show (fun τ ↦ timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2)) =
      fun τ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) (0, 1) from
    funext fun τ ↦ by
      have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) :=
        (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hm τ, trivial⟩)).differentiableAt
          (by simp)
      have hinr : HasDerivAt (fun u : ℝ ↦ ((z τ) ^ 2, u)) (0, 1) (reparamLift z τ) :=
        ((hasFDerivAt_const ((z τ) ^ 2) (reparamLift z τ)).prodMk
          (hasFDerivAt_id (reparamLift z τ))).hasDerivAt
      rw [timeDerivElectric_def]
      exact (hd_pair.hasFDerivAt.comp_hasDerivAt (reparamLift z τ) hinr).deriv]
  exact contDiff_fderiv_E_along hQ₀ hE hz hm (0, 1)
private lemma contDiff_complexGrad_electric_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (fun τ ↦
      complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2)) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hpart (v : ℂ) : ContDiff ℝ ∞ (fun τ ↦
      fderiv ℝ (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) v) := by
    rw [show (fun τ ↦ fderiv ℝ (electricPotentialAt E (reparamLift z τ : UnitAddCircle))
          ((z τ) ^ 2) v) =
        fun τ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) (v, 0) from
      funext fun τ ↦ by
        have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)
            ((z τ) ^ 2, reparamLift z τ) :=
          (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hm τ, trivial⟩)).differentiableAt
            (by simp)
        have hinl : HasFDerivAt (fun q : ℂ ↦ (q, reparamLift z τ))
            (ContinuousLinearMap.inl ℝ ℂ ℝ) ((z τ) ^ 2) :=
          (hasFDerivAt_id ((z τ) ^ 2)).prodMk (hasFDerivAt_const (reparamLift z τ) ((z τ) ^ 2))
        have hcomp1 := hd_pair.hasFDerivAt.comp ((z τ) ^ 2) hinl
        change HasFDerivAt (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) _ ((z τ) ^ 2)
          at hcomp1
        exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hcomp1.fderiv]
    exact contDiff_fderiv_E_along hQ₀ hE hz hm (v, 0)
  rw [funext fun _ ↦ complexGrad_def _ _]
  exact (Complex.ofRealCLM.contDiff.comp (hpart 1)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hpart I)))
private lemma contDiff_E_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (fun τ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) :=
  ((isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE).comp_contDiff
    ((hz.pow 2).prodMk (contDiff_reparamLift hz)) fun τ ↦ ⟨hm τ, trivial⟩
private lemma contDiff_epsilonField {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (epsilonField1 E z) ∧ ContDiff ℝ ∞ (epsilonField2 E z) ∧
      ContDiff ℝ ∞ (epsilonField3 E z) ∧ ContDiff ℝ ∞ (epsilonField E z) := by
  have hns := contDiff_norm_sq_curve hz
  have hup := contDiff_upper_integral_one ((contDiff_timeDerivElectric_along hQ₀ hE hz hm).mul hns)
  have he1 : ContDiff ℝ ∞ (epsilonField1 E z) := by
    rw [funext (epsilonField1_def E z)]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hup)).mul hz
  have he2 : ContDiff ℝ ∞ (epsilonField2 E z) := by
    rw [funext (epsilonField2_def E z)]
    exact ((Complex.ofRealCLM.contDiff.comp hns).mul
      (contDiff_complexGrad_electric_along hQ₀ hE hz hm)).mul (Complex.conjCLE.contDiff.comp hz)
  have he3 : ContDiff ℝ ∞ (epsilonField3 E z) := by
    rw [funext (epsilonField3_def E z)]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_E_along hQ₀ hE hz hm)).mul hz
  exact ⟨he1, he2, he3, by rw [funext (epsilonField_def E z)]; exact (he1.add he2).add he3⟩
private lemma contDiff_delayEqRHS {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (delayEqRHS B E z) := by
  obtain ⟨_, _, _, he_sm⟩ := contDiff_epsilonField hQ₀ hE hz hm
  have hB_comp := (contDiffOn_B_of_extDeriv hQ₀ hA hdA).comp_contDiff (hz.pow 2) hm
  rw [funext (delayEqRHS_def B E z)]
  exact ((he_sm.neg.div_const _).sub
    (((Complex.ofRealCLM.contDiff.comp
      (((contDiff_norm_sq_curve hz).mul hB_comp).div_const _)).mul contDiff_const).mul
      (contDiff_infty_iff_deriv.mp hz).2)).add (contDiff_const.mul hz)

/-! ### 3. First Variations of $\mathcal{K}$, $\mathcal{A}$, $\mathcal{C}$, $t_z$, $\mathcal{E}$,
and $\mathcal{F}$ -/

/-- Directional derivative of $\mathcal{K}(z) = 2\|z\|_{L^2}^2 \|z'\|_{L^2}^2$ before integration
by parts. -/
theorem hasDerivAt_kineticPart_deriv {z ζ : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ) :
    HasDerivAt (fun s : ℝ ↦ kineticPart (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (4 * normSqIntegral (deriv z) * l2Inner z ζ +
        4 * normSqIntegral z * l2Inner (deriv z) (deriv ζ)) 0 := by
  have hdz := (contDiff_infty_iff_deriv.mp hz).2; have hdζ := (contDiff_infty_iff_deriv.mp hζ).2
  have h2 : HasDerivAt (fun s : ℝ ↦ normSqIntegral (deriv (fun τ ↦ z τ + (s : ℂ) * ζ τ)))
      (2 * l2Inner (deriv z) (deriv ζ)) 0 := by
    rw [funext fun s ↦ congrArg normSqIntegral (deriv_perturbed_curve hz hζ s)]
    exact hasDerivAt_normSqIntegral_add_mul hdz.continuous hdζ.continuous
  have h0z : (fun τ ↦ z τ + ((0 : ℝ) : ℂ) * ζ τ) = z := by ext τ; simp
  have hprod := ((hasDerivAt_normSqIntegral_add_mul hz.continuous hζ.continuous).const_mul 2).mul h2
  change HasDerivAt (fun s : ℝ ↦ kineticPart (fun τ ↦ z τ + (s : ℂ) * ζ τ)) _ 0 at hprod
  rw [h0z] at hprod; exact hprod.congr_deriv (by ring)

/-- **First variation of the kinetic part** $\mathcal{K}(z)$ for `1`-periodic or `1`-antiperiodic
pairs $(z, \zeta)$. -/
theorem hasDerivAt_kineticPart {z ζ : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ)
    (hbd : (Periodic z 1 ∧ Periodic ζ 1) ∨ (Antiperiodic z 1 ∧ Antiperiodic ζ 1)) :
    HasDerivAt (fun s : ℝ ↦ kineticPart (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (4 * normSqIntegral (deriv z) * l2Inner z ζ -
        4 * normSqIntegral z * l2Inner (deriv (deriv z)) ζ) 0 := by
  have hdz := (contDiff_infty_iff_deriv.mp hz).2
  have hibp : l2Inner (deriv z) (deriv ζ) = -l2Inner (deriv (deriv z)) ζ := by
    rcases hbd with ⟨hpz, hpζ⟩ | ⟨haz, haζ⟩
    · linarith [l2Inner_deriv_left_of_periodic (hdz.of_le (by simp)) (hζ.of_le (by simp))
        (periodic_deriv_of_periodic hpz) hpζ]
    · linarith [l2Inner_deriv_left_of_antiperiodic (hdz.of_le (by simp)) (hζ.of_le (by simp))
        (antiperiodic_deriv_of_antiperiodic haz) haζ]
  exact (hasDerivAt_kineticPart_deriv hz hζ).congr_deriv (by rw [hibp]; ring)

/-- **First variation of the magnetic part** $\mathcal{A}(z)$ for `1`-periodic or `1`-antiperiodic
pairs $(z, \zeta)$: $d\mathcal{A}(z)\zeta = -4\langle |z|^2 B(z^2)\,i\,z', \zeta\rangle$. -/
theorem hasDerivAt_magneticPart {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {z ζ : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hbd : (Periodic z 1 ∧ Periodic ζ 1) ∨ (Antiperiodic z 1 ∧ Antiperiodic ζ 1)) :
    HasDerivAt (fun s : ℝ ↦ magneticPart A (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-4 * l2Inner (fun τ ↦ ((‖z τ‖ ^ 2 * B ((z τ) ^ 2) : ℝ) : ℂ) * I * deriv z τ) ζ) 0 := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_pos_ball_sq_mem hQ₀ hz.continuous hζ.continuous hm
  let U : Set ℝ := ball 0 δ
  have hdz := (contDiff_infty_iff_deriv.mp hz).2; have hdζ := (contDiff_infty_iff_deriv.mp hζ).2
  let F : ℝ → ℝ → ℝ := fun s τ ↦
    A ((z τ + (s : ℂ) * ζ τ) ^ 2) ![2 * (z τ + (s : ℂ) * ζ τ) * (deriv z τ + (s : ℂ) * deriv ζ τ)]
  have hF_sm : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ z p.2 + (p.1 : ℂ) * ζ p.2) :=
      (hz.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hζ.comp contDiff_snd))
    have hvel : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        2 * (z p.2 + (p.1 : ℂ) * ζ p.2) * (deriv z p.2 + (p.1 : ℂ) * deriv ζ p.2)) :=
      (contDiff_const.mul hlin).mul ((hdz.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hdζ.comp contDiff_snd)))
    exact (contDiffOn_oneForm_apply
      (hA.comp (hlin.pow 2).contDiffOn
        fun p (hp : p ∈ U ×ˢ Icc (0 : ℝ) 1) ↦ hball p.1 hp.1 p.2 hp.2)
      hvel.contDiffOn).of_le (by simp)
  let qL : ℝ → ℂ := fun τ ↦ (z τ) ^ 2
  let ξL : ℝ → ℂ := fun τ ↦ 2 * z τ * ζ τ
  have hdF_pt : ∀ τ : ℝ, HasDerivAt (fun s ↦ F s τ)
      ((fderiv ℝ A (qL τ) (ξL τ)) ![2 * z τ * deriv z τ] +
        A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) 0 := fun τ ↦ by
    have hAq : DifferentiableAt ℝ A ((z τ + ((0 : ℝ) : ℂ) * ζ τ) ^ 2) := by
      simpa using (hA.contDiffAt (hQ₀.mem_nhds (hm τ))).differentiableAt (by simp)
    have hsq_s : HasDerivAt (fun s : ℝ ↦ (z τ + (s : ℂ) * ζ τ) ^ 2) (ξL τ) 0 :=
      ((hasDerivAt_affine_ray (z τ) (ζ τ)).pow 2).congr_deriv (by dsimp [ξL]; simp)
    have hv_s : HasDerivAt
        (fun s : ℝ ↦ 2 * (z τ + (s : ℂ) * ζ τ) * (deriv z τ + (s : ℂ) * deriv ζ τ))
        (2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ) 0 :=
      (((hasDerivAt_affine_ray (z τ) (ζ τ)).const_mul 2).mul
        (hasDerivAt_affine_ray (deriv z τ) (deriv ζ τ))).congr_deriv (by simp; ring)
    exact (hasDerivAt_oneForm_comp hAq hsq_s hv_s).congr_deriv (by simp [qL])
  let g : ℝ → ℝ := fun τ ↦ A (qL τ) ![ξL τ]
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g
      ((fderiv ℝ A (qL τ) (2 * z τ * deriv z τ)) ![ξL τ] +
        A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) τ := fun τ ↦ by
    have hqL_d : HasDerivAt qL (2 * z τ * deriv z τ) τ :=
      (((hz.differentiable (by simp) τ).hasDerivAt).pow 2).congr_deriv (by ring)
    have hξL_d : HasDerivAt ξL (2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ) τ :=
      ((((hz.differentiable (by simp) τ).hasDerivAt).const_mul 2).mul
        ((hζ.differentiable (by simp) τ).hasDerivAt)).congr_deriv (by ring)
    exact hasDerivAt_oneForm_comp
      ((hA.contDiffAt (hQ₀.mem_nhds (hm τ))).differentiableAt (by simp)) hqL_d hξL_d
  have hfA_cd : ContDiffOn ℝ 1 (fderiv ℝ A) Q₀ := hA.fderiv_of_isOpen hQ₀ (by simp)
  have hfA_cont : Continuous fun τ : ℝ ↦ fderiv ℝ A (qL τ) :=
    hfA_cd.continuousOn.comp_continuous (hz.continuous.pow 2) hm
  have hA_cont : Continuous fun τ : ℝ ↦ A (qL τ) :=
    hA.continuousOn.comp_continuous (hz.continuous.pow 2) hm
  have hξL_cont : Continuous ξL := (continuous_const.mul hz.continuous).mul hζ.continuous
  have hdqL_cont : Continuous (fun τ ↦ 2 * z τ * deriv z τ) :=
    (continuous_const.mul hz.continuous).mul hdz.continuous
  have hdξL_cont : Continuous (fun τ ↦ 2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ) :=
    ((continuous_const.mul hdz.continuous).mul hζ.continuous).add
      ((continuous_const.mul hz.continuous).mul hdζ.continuous)
  have hcont_F' : Continuous fun τ ↦ ((fderiv ℝ A (qL τ) (ξL τ)) ![2 * z τ * deriv z τ] +
      A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) :=
    (continuous_oneForm_apply (hfA_cont.clm_apply hξL_cont) hdqL_cont).add
      (continuous_oneForm_apply hA_cont hdξL_cont)
  have hcont_g' : Continuous fun τ ↦ ((fderiv ℝ A (qL τ) (2 * z τ * deriv z τ)) ![ξL τ] +
      A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) :=
    (continuous_oneForm_apply (hfA_cont.clm_apply hdqL_cont) hξL_cont).add
      (continuous_oneForm_apply hA_cont hdξL_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hg_deriv τ) (hcont_g'.intervalIntegrable 0 1)
  have hg_bd : g 1 - g 0 = 0 := by
    rcases hbd with ⟨hpz, hpζ⟩ | ⟨haz, haζ⟩
    · simp [g, qL, ξL, show z 1 = z 0 by simpa using hpz 0, show ζ 1 = ζ 0 by simpa using hpζ 0]
    · dsimp [g, qL, ξL]
      rw [show z 1 = -z 0 by simpa using haz 0, show ζ 1 = -ζ 0 by simpa using haζ 0,
        neg_sq, show 2 * -z 0 * -ζ 0 = 2 * z 0 * ζ 0 by ring, sub_self]
  rw [hg_bd] at hftc
  have hB_cont := (contDiffOn_B_of_extDeriv hQ₀ hA hdA).continuousOn.comp_continuous
    (hz.continuous.pow 2) hm
  have hcont_mag : Continuous fun τ : ℝ ↦
      4 * ((((‖z τ‖ ^ 2 * B ((z τ) ^ 2) : ℝ) : ℂ) * I * deriv z τ) * conj (ζ τ)).re :=
    continuous_const.mul (Complex.continuous_re.comp
      ((((Complex.continuous_ofReal.comp ((hz.continuous.norm.pow 2).mul hB_cont)).mul
        continuous_const).mul hdz.continuous).mul (Complex.continuous_conj.comp hζ.continuous)))
  have hdA_pt : ∀ τ : ℝ,
      ((fderiv ℝ A (qL τ) (ξL τ)) ![2 * z τ * deriv z τ] +
        A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) =
      ((fderiv ℝ A (qL τ) (2 * z τ * deriv z τ)) ![ξL τ] +
        A (qL τ) ![2 * deriv z τ * ζ τ + 2 * z τ * deriv ζ τ]) -
      4 * ((((‖z τ‖ ^ 2 * B ((z τ) ^ 2) : ℝ) : ℂ) * I * deriv z τ) * conj (ζ τ)).re := by
    intro τ
    have hAq : DifferentiableAt ℝ A (qL τ) :=
      (hA.contDiffAt (hQ₀.mem_nhds (hm τ))).differentiableAt (by simp)
    have hex := congrArg (fun η : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![2 * z τ * deriv z τ, ξL τ])
      (hdA (qL τ) (hm τ))
    have hpull : magneticTwoForm B (qL τ) ![2 * z τ * deriv z τ, ξL τ] =
        pullbackTwoForm complexSquaring (magneticTwoForm B) (z τ) ![deriv z τ, ζ τ] := by
      change magneticTwoForm B (qL τ) ![2 * z τ * deriv z τ, ξL τ] =
        ((magneticTwoForm B (complexSquaring (z τ))).compContinuousLinearMap
          (fderiv ℝ complexSquaring (z τ))) ![deriv z τ, ζ τ]
      rw [fderiv_complexSquaring, complexSquaring_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; ext i; fin_cases i <;>
        simp [ξL, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] <;> ring
    rw [hpull, pullbackTwoForm_complexSquaring_magneticTwoForm_eq_re_mul_conj,
      extDeriv_apply hAq, Fin.sum_univ_two] at hex
    have hf1 (w u : ℂ) : fderiv ℝ (fun x ↦ A x ![w]) (qL τ) u = (fderiv ℝ A (qL τ) u) ![w] := by
      have h := (hAq.hasFDerivAt.continuousAlternatingMap_apply
        fun _ : Fin 1 ↦ hasFDerivAt_const (![w] 0) (qL τ)).fderiv
      rw [show (fun x : ℂ ↦ A x fun _ ↦ (![w] : Fin 1 → ℂ) 0) = fun x ↦ A x ![w] from
        funext fun x ↦ congrArg (A x) (funext fun i ↦ by fin_cases i; rfl)] at h
      have happ := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) h
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
        ContinuousAlternatingMap.toContinuousLinearMap_apply, Fin.sum_univ_one, zero_apply,
        show (fun _ : Fin 1 ↦ (![w] : Fin 1 → ℂ) 0) = ![w] from
          funext fun i ↦ by fin_cases i; rfl] at happ
      rwa [(A (qL τ)).map_coord_zero 0 (by simp), add_zero] at happ
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show Fin.removeNth (0 : Fin 2) ![2 * z τ * deriv z τ, ξL τ] = ![ξL τ] from
        funext fun i ↦ by fin_cases i; rfl,
      show Fin.removeNth (1 : Fin 2) ![2 * z τ * deriv z τ, ξL τ] = ![2 * z τ * deriv z τ] from
        funext fun i ↦ by fin_cases i; rfl, hf1] at hex
    linarith
  have hmag_eq : (fun s : ℝ ↦ magneticPart A (fun τ ↦ z τ + (s : ℂ) * ζ τ)) =
      fun s : ℝ ↦ ∫ τ in (0 : ℝ)..1, F s τ :=
    funext fun s ↦ by rw [magneticPart_def, deriv_perturbed_curve hz hζ s]
  rw [hmag_eq]
  refine (hasDerivAt_integral_of_contDiffOn_pt isOpen_ball (mem_ball_self hδ_pos) hF_sm hdF_pt
    hcont_F').congr_deriv ?_
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hdA_pt τ),
    intervalIntegral.integral_sub (hcont_g'.intervalIntegrable 0 1)
      (hcont_mag.intervalIntegrable 0 1),
    hftc, zero_sub, intervalIntegral.integral_const_mul, ← l2Inner_def]; ring

/-- **First variation of the Coulomb part** $\mathcal{C}(z) = \|z\|_{L^2}^{-2}$. -/
theorem hasDerivAt_coulombPart {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ)
    (hpos : 0 < normSqIntegral z) :
    HasDerivAt (fun s : ℝ ↦ coulombPart (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-(2 * l2Inner z ζ / normSqIntegral z ^ 2)) 0 := by
  have h0z : (fun τ ↦ z τ + ((0 : ℝ) : ℂ) * ζ τ) = z := by ext τ; simp
  have hd := (hasDerivAt_normSqIntegral_add_mul hz hζ).inv (by rw [h0z]; exact hpos.ne')
  change HasDerivAt (fun s : ℝ ↦ coulombPart (fun τ ↦ z τ + (s : ℂ) * ζ τ)) _ 0 at hd
  rw [h0z] at hd; exact hd.congr_deriv (neg_div _ _)
private lemma partial_normSq_add_mul {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ)
    (s τ : ℝ) :
    (∫ σ in (0 : ℝ)..τ, ‖z σ + (s : ℂ) * ζ σ‖ ^ 2) =
      (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) + 2 * s * (∫ σ in (0 : ℝ)..τ, (z σ * conj (ζ σ)).re) +
        s ^ 2 * (∫ σ in (0 : ℝ)..τ, ‖ζ σ‖ ^ 2) := by
  have hpt : (fun σ ↦ ‖z σ + (s : ℂ) * ζ σ‖ ^ 2) =
      fun σ ↦ (‖z σ‖ ^ 2 + 2 * s * (z σ * conj (ζ σ)).re) + s ^ 2 * ‖ζ σ‖ ^ 2 := by
    ext σ; simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, conj_re, conj_im]; ring
  have hi1 : IntervalIntegrable (fun σ ↦ ‖z σ‖ ^ 2) volume 0 τ :=
    (hz.norm.pow 2).intervalIntegrable 0 τ
  have hi2 : IntervalIntegrable (fun σ ↦ 2 * s * (z σ * conj (ζ σ)).re) volume 0 τ :=
    (continuous_const.mul (Complex.continuous_re.comp
      (hz.mul (Complex.continuous_conj.comp hζ)))).intervalIntegrable 0 τ
  have hi3 : IntervalIntegrable (fun σ ↦ s ^ 2 * ‖ζ σ‖ ^ 2) volume 0 τ :=
    (continuous_const.mul (hζ.norm.pow 2)).intervalIntegrable 0 τ
  rw [hpt, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **First variation of the Sundman time-reparametrization lift** $t_z(\tau)$. -/
theorem hasDerivAt_reparamLift_variation {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ)
    (hpos : 0 < normSqIntegral z) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ reparamLift (fun u ↦ z u + (s : ℂ) * ζ u) τ)
      ((2 * ∫ σ in (0 : ℝ)..τ, (z σ * conj (ζ σ)).re) / normSqIntegral z -
        (2 * l2Inner z ζ * ∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) / normSqIntegral z ^ 2) 0 := by
  let I₀ := ∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2; let I₁ := ∫ σ in (0 : ℝ)..τ, (z σ * conj (ζ σ)).re
  let I₂ := ∫ σ in (0 : ℝ)..τ, ‖ζ σ‖ ^ 2
  have hN : HasDerivAt (fun s : ℝ ↦ ∫ σ in (0 : ℝ)..τ, ‖z σ + (s : ℂ) * ζ σ‖ ^ 2) (2 * I₁) 0 := by
    rw [funext fun s ↦ partial_normSq_add_mul hz hζ s τ]
    exact (((hasDerivAt_const 0 I₀).add (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const I₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const I₂)).congr_deriv (by ring)
  have h0z : (fun u ↦ z u + ((0 : ℝ) : ℂ) * ζ u) = z := by ext u; simp
  have hdiv := hN.div (hasDerivAt_normSqIntegral_add_mul hz hζ) (by rw [h0z]; exact hpos.ne')
  change HasDerivAt (fun s : ℝ ↦ (∫ σ in (0 : ℝ)..τ, ‖z σ + (s : ℂ) * ζ σ‖ ^ 2) /
    normSqIntegral (fun u ↦ z u + (s : ℂ) * ζ u)) _ 0 at hdiv
  rw [funext fun s ↦ (reparamLift_def _ _).symm, h0z] at hdiv
  simp only [ofReal_zero, zero_mul, add_zero] at hdiv; refine hdiv.congr_deriv ?_
  have hne : normSqIntegral z ≠ 0 := hpos.ne'; dsimp only [I₁]; field_simp [hne]

/-- **First variation of the electric part** $\mathcal{E}(z)$. -/
theorem hasDerivAt_electricPart {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z ζ : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    HasDerivAt (fun s : ℝ ↦ electricPart E (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-(2 * (electricPart E z + electricAuxPart E z) * l2Inner z ζ / normSqIntegral z) +
        2 * l2Inner (epsilonField E z) ζ / normSqIntegral z) 0 := by
  obtain ⟨δ₁, hδ₁_pos, hball_sq⟩ := exists_pos_ball_sq_mem hQ₀ hz.continuous hζ.continuous hm
  let D : ℝ → ℝ := fun s ↦ normSqIntegral (fun u ↦ z u + (s : ℂ) * ζ u)
  have hD_sm : ContDiff ℝ ∞ D := by
    rw [show D = fun s ↦ normSqIntegral z + 2 * s * l2Inner z ζ + s ^ 2 * normSqIntegral ζ from
      funext (normSqIntegral_add_mul hz.continuous hζ.continuous)]; fun_prop
  have h0z : (fun u ↦ z u + ((0 : ℝ) : ℂ) * ζ u) = z := by ext u; simp
  have hD0 : 0 < D 0 := by dsimp [D]; simpa using hpos
  obtain ⟨δ₂, hδ₂_pos, hball_D⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hD_sm.continuous) 0 hD0
  let δ := min δ₁ δ₂; have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos; let U : Set ℝ := ball 0 δ
  have hU_sq : ∀ s ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, (z τ + (s : ℂ) * ζ τ) ^ 2 ∈ Q₀ := fun s hs τ hτ ↦
    hball_sq s (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _))) τ hτ
  have hU_D : ∀ s ∈ U, 0 < D s := fun s hs ↦
    hball_D (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _)))
  let F : ℝ → ℝ → ℝ := fun s τ ↦ E ((z τ + (s : ℂ) * ζ τ) ^ 2)
    (reparamLift (fun u ↦ z u + (s : ℂ) * ζ u) τ : UnitAddCircle) * ‖z τ + (s : ℂ) * ζ τ‖ ^ 2
  have hrep_sm : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ reparamLift (fun u ↦ z u + (p.1 : ℂ) * ζ u) p.2) (U ×ˢ univ) := by
    rw [show (fun p : ℝ × ℝ ↦ reparamLift (fun u ↦ z u + (p.1 : ℂ) * ζ u) p.2) =
      fun p : ℝ × ℝ ↦ ((∫ σ in (0 : ℝ)..p.2, ‖z σ‖ ^ 2) +
        2 * p.1 * (∫ σ in (0 : ℝ)..p.2, (z σ * conj (ζ σ)).re) +
        p.1 ^ 2 * (∫ σ in (0 : ℝ)..p.2, ‖ζ σ‖ ^ 2)) / D p.1 from funext fun ⟨s, τ⟩ ↦ by
        rw [reparamLift_def, partial_normSq_add_mul hz.continuous hζ.continuous s τ]]
    have hp0 := (contDiff_primitive_zero (contDiff_norm_sq_curve hz)).comp contDiff_snd (E := ℝ × ℝ)
    have hp1 := (contDiff_primitive_zero (Complex.reCLM.contDiff.comp
      (hz.mul (Complex.conjCLE.contDiff.comp hζ)))).comp contDiff_snd (E := ℝ × ℝ)
    have hp2 := (contDiff_primitive_zero (contDiff_norm_sq_curve hζ)).comp contDiff_snd (E := ℝ × ℝ)
    exact ((hp0.add ((contDiff_const.mul contDiff_fst).mul hp1)).add
      ((contDiff_fst.pow 2).mul hp2)).contDiffOn.div (hD_sm.comp contDiff_fst).contDiffOn
      fun p hp ↦ (hU_D p.1 hp.1).ne'
  have hF_sm : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
    have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ z p.2 + (p.1 : ℂ) * ζ p.2) :=
      (hz.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hζ.comp contDiff_snd))
    exact ((hElift.comp ((hlin.pow 2).contDiffOn.prodMk
      (hrep_sm.mono (prod_mono_right (subset_univ _))))
      fun p hp ↦ ⟨hU_sq p.1 hp.1 p.2 hp.2, trivial⟩).mul
      ((contDiff_norm_sq ℝ).comp hlin).contDiffOn).of_le (by simp)
  let dtz : ℝ → ℝ := fun τ ↦
    (2 * ∫ σ in (0 : ℝ)..τ, (z σ * conj (ζ σ)).re) / normSqIntegral z -
      (2 * l2Inner z ζ * ∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) / normSqIntegral z ^ 2
  have hdF_pt : ∀ τ : ℝ, HasDerivAt (fun s ↦ F s τ)
      (dtz τ * (timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2) +
        2 * (epsilonField2 E z τ * conj (ζ τ)).re +
        2 * (epsilonField3 E z τ * conj (ζ τ)).re) 0 := fun τ ↦ by
    have hsq_s : HasDerivAt (fun s : ℝ ↦ (z τ + (s : ℂ) * ζ τ) ^ 2) (2 * z τ * ζ τ) 0 :=
      ((hasDerivAt_affine_ray (z τ) (ζ τ)).pow 2).congr_deriv (by simp)
    have hrep_s : HasDerivAt (fun s : ℝ ↦ reparamLift (fun u ↦ z u + (s : ℂ) * ζ u) τ)
        (dtz τ) 0 := hasDerivAt_reparamLift_variation hz.continuous hζ.continuous hpos τ
    have hE_s := hasDerivAt_E_comp hQ₀ hE hsq_s hrep_s (by simpa using hm τ)
    have hns_s : HasDerivAt (fun s : ℝ ↦ ‖z τ + (s : ℂ) * ζ τ‖ ^ 2)
        (2 * (z τ * conj (ζ τ)).re) 0 :=
      (hasDerivAt_norm_sq_curve (hasDerivAt_affine_ray (z τ) (ζ τ))).congr_deriv (by
        simp only [ofReal_zero, zero_mul, add_zero, mul_re, conj_re, conj_im]; ring)
    have hprod := hE_s.mul hns_s; change HasDerivAt (fun s ↦ F s τ) _ 0 at hprod
    refine hprod.congr_deriv ?_
    rw [show (z τ + ((0 : ℝ) : ℂ) * ζ τ) ^ 2 = (z τ) ^ 2 by simp,
      show ‖z τ + ((0 : ℝ) : ℂ) * ζ τ‖ ^ 2 = ‖z τ‖ ^ 2 by simp,
      h0z, conjComplexGrad_def, epsilonField2_def, epsilonField3_def]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, re_ofNat, im_ofNat]; ring
  obtain ⟨he1_sm, he2_sm, he3_sm, _⟩ := contDiff_epsilonField hQ₀ hE hz hm
  have htd_cont : Continuous (fun τ ↦ timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2)) :=
    (contDiff_timeDerivElectric_along hQ₀ hE hz hm).continuous
  have hre_zζ : Continuous (fun σ ↦ (z σ * conj (ζ σ)).re) := Complex.continuous_re.comp
    (hz.continuous.mul (Complex.continuous_conj.comp hζ.continuous))
  have hdtz_cont : Continuous dtz :=
    ((continuous_const.mul
      (intervalIntegral.differentiable_integral_of_continuous hre_zζ).continuous).div_const _).sub
    ((continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
      (hz.continuous.norm.pow 2)).continuous).div_const _)
  let g_td : ℝ → ℝ := fun τ ↦ timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2
  have hg_td_cont : Continuous g_td := htd_cont.mul (contDiff_norm_sq_curve hz).continuous
  have hcont_t1 : Continuous (fun τ ↦ dtz τ * g_td τ) := hdtz_cont.mul hg_td_cont
  have hcont_t2 : Continuous (fun τ ↦ 2 * (epsilonField2 E z τ * conj (ζ τ)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      (he2_sm.continuous.mul (Complex.continuous_conj.comp hζ.continuous)))
  have hcont_t3 : Continuous (fun τ ↦ 2 * (epsilonField3 E z τ * conj (ζ τ)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      (he3_sm.continuous.mul (Complex.continuous_conj.comp hζ.continuous)))
  have hdI := hasDerivAt_integral_of_contDiffOn_pt isOpen_ball (mem_ball_self hδ_pos) hF_sm hdF_pt
    ((hcont_t1.add hcont_t2).add hcont_t3)
  have hinv' : HasDerivAt (fun s : ℝ ↦ (normSqIntegral (fun τ ↦ z τ + (s : ℂ) * ζ τ))⁻¹)
      (-(2 * l2Inner z ζ / normSqIntegral z ^ 2)) 0 := by
    simpa [coulombPart_def] using hasDerivAt_coulombPart hz.continuous hζ.continuous hpos
  have hprod_tot := hinv'.mul hdI
  change HasDerivAt (fun s : ℝ ↦ electricPart E (fun τ ↦ z τ + (s : ℂ) * ζ τ)) _ 0 at hprod_tot
  refine hprod_tot.congr_deriv ?_
  have hF0 : (∫ τ in (0 : ℝ)..1, F 0 τ) = normSqIntegral z * electricPart E z := by
    rw [show (fun τ ↦ F 0 τ) =
      fun τ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2 from
        funext fun τ ↦ by dsimp [F]; simp,
      electricPart_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have ha1 := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
    ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (hcont_t3.intervalIntegrable 0 1)
  have ha2 := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
    (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1)
  dsimp only [Pi.add_apply, g_td] at ha1 ha2; rw [h0z, hF0, ha1, ha2]
  have ht1_eval : (∫ τ in (0 : ℝ)..1,
      dtz τ * (timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2)) =
      2 * (∫ σ in (0 : ℝ)..1, (epsilonField1 E z σ * conj (ζ σ)).re) -
        2 * l2Inner z ζ * electricAuxPart E z := by
    let f_a : ℝ → ℝ := fun τ ↦ g_td τ * ∫ σ in (0 : ℝ)..τ, (z σ * conj (ζ σ)).re
    let f_b : ℝ → ℝ := fun τ ↦ (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) *
      timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2
    have hc_a : Continuous f_a := hg_td_cont.mul
      (intervalIntegral.differentiable_integral_of_continuous hre_zζ).continuous
    have hc_b : Continuous f_b := ((intervalIntegral.differentiable_integral_of_continuous
      (hz.continuous.norm.pow 2)).continuous.mul htd_cont).mul (hz.continuous.norm.pow 2)
    have hia : IntervalIntegrable (fun τ ↦ (2 / normSqIntegral z) * f_a τ) volume 0 1 :=
      (continuous_const.mul hc_a).intervalIntegrable 0 1
    have hib : IntervalIntegrable (fun τ ↦ (2 * l2Inner z ζ / normSqIntegral z ^ 2) * f_b τ)
        volume 0 1 := (continuous_const.mul hc_b).intervalIntegrable 0 1
    have hsub := intervalIntegral.integral_sub hia hib
    change (∫ τ in (0 : ℝ)..1, dtz τ * g_td τ) = _
    rw [show (fun τ ↦ dtz τ * g_td τ) = fun τ ↦ (2 / normSqIntegral z) * f_a τ -
      (2 * l2Inner z ζ / normSqIntegral z ^ 2) * f_b τ from
        funext fun τ ↦ by dsimp [dtz, g_td, f_a, f_b]; ring,
      hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_integral_Icc_swap hg_td_cont hre_zζ]
    have heps1_int : (2 / normSqIntegral z) *
        (∫ σ in (0 : ℝ)..1, (∫ τ in σ..1, g_td τ) * (z σ * conj (ζ σ)).re) =
        2 * ∫ σ in (0 : ℝ)..1, (epsilonField1 E z σ * conj (ζ σ)).re := by
      rw [div_eq_mul_inv, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [epsilonField1_def]; dsimp only [g_td]; rw [mul_assoc, re_ofReal_mul]; ring
    rw [heps1_int, electricAuxPart_def]; ring
  have heps_sum : (∫ σ in (0 : ℝ)..1, (epsilonField1 E z σ * conj (ζ σ)).re) +
      (∫ τ in (0 : ℝ)..1, (epsilonField2 E z τ * conj (ζ τ)).re) +
      (∫ τ in (0 : ℝ)..1, (epsilonField3 E z τ * conj (ζ τ)).re) =
      l2Inner (epsilonField E z) ζ := by
    have h12 := l2Inner_add_left he1_sm.continuous.continuousOn he2_sm.continuous.continuousOn
      hζ.continuous.continuousOn
    have h12_c : ContinuousOn (epsilonField1 E z + epsilonField2 E z) (Icc 0 1) :=
      he1_sm.continuous.continuousOn.add he2_sm.continuous.continuousOn
    have h123 := l2Inner_add_left h12_c he3_sm.continuous.continuousOn hζ.continuous.continuousOn
    rw [show epsilonField E z = epsilonField1 E z + epsilonField2 E z + epsilonField3 E z from
      funext (epsilonField_def E z), h123, h12, l2Inner_def, l2Inner_def, l2Inner_def]
  rw [ht1_eval, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← heps_sum]; have hne : normSqIntegral z ≠ 0 := hpos.ne'; field_simp [hne]; ring

/-- **First variation of the total regularized blown-up action functional** $\mathcal{F}(z)$. -/
theorem hasDerivAt_blownUpAction {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z ζ : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hbd : (Periodic z 1 ∧ Periodic ζ 1) ∨ (Antiperiodic z 1 ∧ Antiperiodic ζ 1)) :
    HasDerivAt (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-4 * normSqIntegral z * l2Inner (fun τ ↦ deriv (deriv z) τ - delayEqRHS B E z τ) ζ) 0 := by
  let m_vec : ℝ → ℂ := fun τ ↦ ((‖z τ‖ ^ 2 * B ((z τ) ^ 2) : ℝ) : ℂ) * I * deriv z τ
  have hdM : HasDerivAt (fun s : ℝ ↦ magneticPart A (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-4 * l2Inner m_vec ζ) 0 := hasDerivAt_magneticPart hQ₀ hA hdA hz hζ hm hbd
  have htot := (((hasDerivAt_kineticPart hz hζ hbd).add hdM).add
    (hasDerivAt_coulombPart hz.continuous hζ.continuous hpos)).sub
    (hasDerivAt_electricPart hQ₀ hE hz hζ hpos hm)
  change HasDerivAt (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * ζ τ)) _ 0 at htot
  refine htot.congr_deriv ?_
  have hdz := (contDiff_infty_iff_deriv.mp hz).2; have hddz := (contDiff_infty_iff_deriv.mp hdz).2
  obtain ⟨_, _, _, he_sm⟩ := contDiff_epsilonField hQ₀ hE hz hm
  have hB_cont : Continuous (fun τ ↦ B ((z τ) ^ 2)) :=
    (contDiffOn_B_of_extDeriv hQ₀ hA hdA).continuousOn.comp_continuous (hz.continuous.pow 2) hm
  let c₀ : ℝ := normSqIntegral (deriv z) / normSqIntegral z +
    (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
    1 / (2 * normSqIntegral z ^ 3)
  have hm_cont : Continuous m_vec :=
    ((Complex.continuous_ofReal.comp ((hz.continuous.norm.pow 2).mul hB_cont)).mul
      continuous_const).mul hdz.continuous
  have hR_split : delayEqRHS B E z =
      ((fun τ ↦ (-((2 * normSqIntegral z ^ 2)⁻¹ : ℝ) : ℂ) * epsilonField E z τ) -
        fun τ ↦ (((normSqIntegral z)⁻¹ : ℝ) : ℂ) * m_vec τ) + fun τ ↦ (c₀ : ℂ) * z τ := by
    ext τ; rw [delayEqRHS_def]; dsimp only [c₀, m_vec, Pi.add_apply, Pi.sub_apply]; push_cast; ring
  have hc1 : Continuous (fun τ ↦ (-((2 * normSqIntegral z ^ 2)⁻¹ : ℝ) : ℂ) * epsilonField E z τ) :=
    continuous_const.mul he_sm.continuous
  have hc2 : Continuous (fun τ ↦ (((normSqIntegral z)⁻¹ : ℝ) : ℂ) * m_vec τ) :=
    continuous_const.mul hm_cont
  have hc3 : Continuous (fun τ ↦ (c₀ : ℂ) * z τ) := continuous_const.mul hz.continuous
  have hrhs : l2Inner (fun τ ↦ deriv (deriv z) τ - delayEqRHS B E z τ) ζ =
      l2Inner (deriv (deriv z)) ζ -
        ((-(2 * normSqIntegral z ^ 2)⁻¹ * l2Inner (epsilonField E z) ζ -
          (normSqIntegral z)⁻¹ * l2Inner m_vec ζ) + c₀ * l2Inner z ζ) := by
    change l2Inner (deriv (deriv z) - delayEqRHS B E z) ζ = _
    rw [hR_split, l2Inner_sub_left hddz.continuous.continuousOn
      ((hc1.sub hc2).add hc3).continuousOn hζ.continuous.continuousOn,
      l2Inner_add_left (hc1.sub hc2).continuousOn hc3.continuousOn hζ.continuous.continuousOn,
      l2Inner_sub_left hc1.continuousOn hc2.continuousOn hζ.continuous.continuousOn,
      show (fun τ ↦ (-((2 * normSqIntegral z ^ 2)⁻¹ : ℝ) : ℂ) * epsilonField E z τ) =
        fun τ ↦ (((-(2 * normSqIntegral z ^ 2)⁻¹ : ℝ)) : ℂ) * epsilonField E z τ from
          funext fun _ ↦ by push_cast; rfl,
      l2Inner_real_mul_left, l2Inner_real_mul_left, l2Inner_real_mul_left]
  rw [hrhs]; have hne : normSqIntegral z ≠ 0 := hpos.ne'; dsimp only [c₀]; field_simp [hne]; ring

/-- First variation of `blownUpAction` on the untwisted blown-up loop space $\mathfrak{L^*Z}_0$. -/
theorem hasDerivAt_blownUpAction_freeLoop {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : BlownUpFreeLoop Q₀) (ζ : FreeLoop (univ : Set ℂ)) :
    HasDerivAt
      (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z.periodicLift τ + (s : ℂ) * ζ.periodicLift τ))
      (-4 * normSqIntegral z.periodicLift *
        l2Inner (fun τ ↦ deriv (deriv z.periodicLift) τ - delayEqRHS B E z.periodicLift τ)
          ζ.periodicLift) 0 :=
  hasDerivAt_blownUpAction hQ₀ hA hdA hE z.contDiff_periodicLift ζ.contDiff_periodicLift
    z.normSqIntegral_periodicLift_pos z.periodicLift_sq_mem
    (Or.inl ⟨z.periodic_periodicLift, ζ.periodic_periodicLift⟩)

/-- First variation of `blownUpAction` on the twisted blown-up loop space $\mathfrak{L^*_-Z}_0$. -/
theorem hasDerivAt_blownUpAction_twistedLoop {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : BlownUpTwistedLoop Q₀) (ζ : TwistedLoop (univ : Set ℂ)) :
    HasDerivAt (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (-4 * normSqIntegral z * l2Inner (fun τ ↦ deriv (deriv z) τ - delayEqRHS B E z τ) ζ) 0 :=
  hasDerivAt_blownUpAction hQ₀ hA hdA hE z.contDiff_toFun ζ.contDiff_toFun
    z.normSqIntegral_pos z.apply_sq_mem (Or.inr ⟨z.antiperiodic, ζ.antiperiodic⟩)

/-! ### 4. Conserved Regularized First Integral and Nonvanishing Collision Velocity -/

/-- The regularized energy-like first integral of the blown-up delay equation. -/
noncomputable def regularizedFirstIntegral (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℝ :=
  2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 - 2 * normSqIntegral z ^ 2 *
    (normSqIntegral (deriv z) / normSqIntegral z +
      (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
      1 / (2 * normSqIntegral z ^ 3)) * ‖z τ‖ ^ 2 +
  (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) + (normSqIntegral z)⁻¹ *
    ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) * ‖z τ‖ ^ 2

/-- Defining formula for `regularizedFirstIntegral`. -/
theorem regularizedFirstIntegral_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    regularizedFirstIntegral E z τ = 2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 -
      2 * normSqIntegral z ^ 2 * (normSqIntegral (deriv z) / normSqIntegral z +
        (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
        1 / (2 * normSqIntegral z ^ 3)) * ‖z τ‖ ^ 2 +
      (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) + (normSqIntegral z)⁻¹ *
        ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) * ‖z τ‖ ^ 2 :=
  rfl

/-- Involution symmetry of `regularizedFirstIntegral` under $z \mapsto -z$. -/
@[simp]
theorem regularizedFirstIntegral_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    regularizedFirstIntegral E (-z) τ = regularizedFirstIntegral E z τ := by
  have hd : deriv (-z) = -deriv z := funext fun _ ↦ deriv.neg
  rw [regularizedFirstIntegral_def, regularizedFirstIntegral_def, normSqIntegral_neg, hd,
    normSqIntegral_neg, electricPart_neg, electricAuxPart_neg]
  simp

/-- At any collision time $\tau_0$ ($z(\tau_0) = 0$), `regularizedFirstIntegral E z τ₀` equals
$2\|z\|_{L^2}^4 |z'(\tau_0)|^2$. -/
theorem regularizedFirstIntegral_of_eq_zero (E : ℂ → UnitAddCircle → ℝ) {z : ℝ → ℂ} {τ₀ : ℝ}
    (hz0 : z τ₀ = 0) :
    regularizedFirstIntegral E z τ₀ = 2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2 := by
  rw [regularizedFirstIntegral_def, hz0]; simp

private lemma hasDerivAt_regularizedFirstIntegral_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {τ : ℝ}
    (hode : deriv (deriv z) τ = delayEqRHS B E z τ) :
    HasDerivAt (regularizedFirstIntegral E z) 0 τ := by
  have hdz_sm := (contDiff_infty_iff_deriv.mp hz).2
  have hzτ := (hz.differentiable (by simp) τ).hasDerivAt
  have hns_z := hasDerivAt_norm_sq_curve hzτ
  have hns_dz := hasDerivAt_norm_sq_curve (hdz_sm.differentiable (by simp) τ).hasDerivAt
  have hsqτ : HasDerivAt (fun u ↦ (z u) ^ 2) (2 * z τ * deriv z τ) τ :=
    (hzτ.pow 2).congr_deriv (by ring)
  have hEτ := hasDerivAt_E_comp hQ₀ hE hsqτ (hasDerivAt_reparamLift hz.continuous τ) (hm τ)
  let g_td : ℝ → ℝ := fun σ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2
  have hg_td_cont : Continuous g_td :=
    (contDiff_timeDerivElectric_along hQ₀ hE hz hm).continuous.mul
      (contDiff_norm_sq_curve hz).continuous
  have hupτ := (hasDerivAt_upper_integral_one hg_td_cont τ).const_mul (normSqIntegral z)⁻¹
  let c₀ : ℝ := normSqIntegral (deriv z) / normSqIntegral z +
    (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
    1 / (2 * normSqIntegral z ^ 3)
  have htot := ((hns_dz.const_mul (2 * normSqIntegral z ^ 2)).sub
    (hns_z.const_mul (2 * normSqIntegral z ^ 2 * c₀))).add ((hEτ.add hupτ).mul hns_z)
  change HasDerivAt (regularizedFirstIntegral E z) _ τ at htot; refine htot.congr_deriv ?_
  dsimp only [Pi.add_apply, g_td, c₀]
  rw [hode, delayEqRHS_def, epsilonField_def, epsilonField1_def, epsilonField2_def,
    epsilonField3_def, conjComplexGrad_def]
  have hne : normSqIntegral z ≠ 0 := hpos.ne'
  rw [show ∀ w : ℂ, -w / (2 * (normSqIntegral z : ℂ) ^ 2) =
    -(((2 * normSqIntegral z ^ 2)⁻¹ : ℝ) : ℂ) * w from fun w ↦ by push_cast; ring]
  simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im, mul_re, mul_im,
    ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im, re_ofNat, im_ofNat]
  field_simp [hne]; ring
private lemma integral_regularizedFirstIntegral_eq_one {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    (∫ τ in (0 : ℝ)..1, regularizedFirstIntegral E z τ) = 1 := by
  have hdz_sm := (contDiff_infty_iff_deriv.mp hz).2
  have hE_cont := (contDiff_E_along hQ₀ hE hz hm).continuous
  have htd_sm := contDiff_timeDerivElectric_along hQ₀ hE hz hm
  have hns_cont := (contDiff_norm_sq_curve hz).continuous
  let g_td : ℝ → ℝ := fun σ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2
  have hg_td_cont : Continuous g_td := htd_sm.continuous.mul hns_cont
  have hup_cont : Continuous (fun τ ↦ ∫ σ in τ..1, g_td σ) :=
    (contDiff_upper_integral_one (htd_sm.mul (contDiff_norm_sq_curve hz))).continuous
  let c₀ : ℝ := normSqIntegral (deriv z) / normSqIntegral z +
    (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
    1 / (2 * normSqIntegral z ^ 3)
  have hi1 : IntervalIntegrable (fun τ ↦ 2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2) volume 0 1 :=
    (continuous_const.mul (contDiff_norm_sq_curve hdz_sm).continuous).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun τ ↦ 2 * normSqIntegral z ^ 2 * c₀ * ‖z τ‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hns_cont).intervalIntegrable 0 1
  have hi3a : IntervalIntegrable
      (fun τ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2) volume 0 1 :=
    (hE_cont.mul hns_cont).intervalIntegrable 0 1
  have hi3b : IntervalIntegrable
      (fun τ ↦ (normSqIntegral z)⁻¹ * ((∫ σ in τ..1, g_td σ) * ‖z τ‖ ^ 2)) volume 0 1 :=
    (continuous_const.mul (hup_cont.mul hns_cont)).intervalIntegrable 0 1
  have hpt : ∀ τ, regularizedFirstIntegral E z τ =
      (2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 - 2 * normSqIntegral z ^ 2 * c₀ * ‖z τ‖ ^ 2) +
        (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2 +
          (normSqIntegral z)⁻¹ * ((∫ σ in τ..1, g_td σ) * ‖z τ‖ ^ 2)) := fun τ ↦ by
    rw [regularizedFirstIntegral_def]; dsimp only [c₀, g_td]; ring
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hpt τ),
    intervalIntegral.integral_add (hi1.sub hi2) (hi3a.add hi3b),
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_add hi3a hi3b,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← normSqIntegral_def, ← normSqIntegral_def,
    ← integral_mul_integral_Icc_swap hg_td_cont hns_cont]
  have he_part : (∫ τ in (0 : ℝ)..1,
      E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2) =
      normSqIntegral z * electricPart E z := by
    rw [electricPart_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have he1_part : (∫ τ in (0 : ℝ)..1, g_td τ * (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2)) =
      normSqIntegral z ^ 2 * electricAuxPart E z := by
    rw [show (fun τ ↦ g_td τ * (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2)) =
      fun τ ↦ (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) *
        timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2 from
        funext fun τ ↦ by dsimp [g_td]; ring,
      electricAuxPart_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]
  rw [he_part, he1_part]; have hne : normSqIntegral z ≠ 0 := hpos.ne'
  dsimp only [c₀]; field_simp [hne]; ring

/-- If the regularized delay equation holds on `[0, 1]`, then `regularizedFirstIntegral E z`
equals `1` at every point of `[0, 1]`. -/
theorem regularizedFirstIntegral_eq_one_on_Icc {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hode : ∀ τ ∈ Icc (0 : ℝ) 1, deriv (deriv z) τ = delayEqRHS B E z τ) :
    ∀ τ ∈ Icc (0 : ℝ) 1, regularizedFirstIntegral E z τ = 1 := by
  let H := regularizedFirstIntegral E z
  have hH_cont : Continuous H := by
    have hdz_sm := (contDiff_infty_iff_deriv.mp hz).2
    have hup_c := (contDiff_upper_integral_one
      ((contDiff_timeDerivElectric_along hQ₀ hE hz hm).mul (contDiff_norm_sq_curve hz))).continuous
    change Continuous (regularizedFirstIntegral E z); rw [funext (regularizedFirstIntegral_def E z)]
    exact (((continuous_const.mul (hdz_sm.continuous.norm.pow 2)).sub
      (continuous_const.mul (hz.continuous.norm.pow 2))).add
      (((contDiff_E_along hQ₀ hE hz hm).continuous.add (continuous_const.mul hup_c)).mul
        (hz.continuous.norm.pow 2)))
  have hconst : ∀ τ ∈ Icc (0 : ℝ) 1, H τ = H 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hτ_pos hH_cont.continuousOn
        fun x hx ↦ hasDerivAt_regularizedFirstIntegral_zero hQ₀ hE hz hpos hm
          (hode x ⟨hx.1.le, hx.2.le.trans hτ.2⟩)
      rw [eq_comm, div_eq_zero_iff] at hc
      exact hc.elim sub_eq_zero.mp fun hne ↦ absurd hne (sub_ne_zero.mpr hτ_pos.ne')
  have hint1 : (∫ τ in (0 : ℝ)..1, H τ) = H 0 := by
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one]; exact hconst),
      intervalIntegral.integral_const]; simp
  exact fun τ hτ ↦ (hconst τ hτ).trans
    (hint1.symm.trans (integral_regularizedFirstIntegral_eq_one hQ₀ hE hz hpos hm))

/-- **Conservation of the regularized first integral**: along every smooth curve $z$ with
$\|z\|_{L^2} > 0$ solving `SatisfiesDelayEq B E z`, `regularizedFirstIntegral E z τ = 1`. -/
theorem regularizedFirstIntegral_eq_one {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdelay : SatisfiesDelayEq B E z) (τ : ℝ) :
    regularizedFirstIntegral E z τ = 1 := by
  rw [satisfiesDelayEq_def] at hdelay
  have hH0 := regularizedFirstIntegral_eq_one_on_Icc hQ₀ hE hz hpos hm (fun u _ ↦ hdelay u) 0
    ⟨le_rfl, zero_le_one⟩
  have hd := fun x ↦ hasDerivAt_regularizedFirstIntegral_zero hQ₀ hE hz hpos hm (hdelay x)
  exact (is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) τ 0).trans hH0

/-- **Collision velocity normalization**: at any collision time $\tau_0$ ($z(\tau_0) = 0$) of a
smooth solution of `SatisfiesDelayEq B E z` with $\|z\|_{L^2} > 0$,
$2\|z\|_{L^2}^4 |z'(\tau_0)|^2 = 1$. -/
theorem two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdelay : SatisfiesDelayEq B E z) {τ₀ : ℝ} (hz0 : z τ₀ = 0) :
    2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2 = 1 := by
  have h1 := regularizedFirstIntegral_eq_one hQ₀ hE hz hpos hm hdelay τ₀
  rwa [regularizedFirstIntegral_of_eq_zero E hz0] at h1

/-- At any collision time $\tau_0$ ($z(\tau_0) = 0$) of a smooth solution of
`SatisfiesDelayEq B E z` with $\|z\|_{L^2} > 0$, $z'(\tau_0) \neq 0$. -/
theorem deriv_ne_zero_of_satisfiesDelayEq_of_eq_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdelay : SatisfiesDelayEq B E z) {τ₀ : ℝ} (hz0 : z τ₀ = 0) :
    deriv z τ₀ ≠ 0 := fun hdz0 ↦ by
  have h1 := two_mul_normSqIntegral_sq_mul_norm_deriv_sq_of_eq_zero hQ₀ hE hz hpos hm hdelay hz0
  simp [hdz0] at h1

/-! ### 5. Global Periodicity of Delay RHS and Critical-Point Equivalence -/

private lemma contDiff_tsum_int_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Ioo 0 1) (sgn : ℤ → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∑' k : ℤ, sgn k * f (t - k)) := by
  refine contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_
  let k₀ : ℤ := ⌊t₀⌋; let S : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
  have hev : (fun t : ℝ ↦ ∑' k : ℤ, sgn k * f (t - k)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ ∑ k ∈ S, sgn k * f (t - k) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨show (k₀ : ℝ) - 1 < t₀ by linarith [Int.floor_le t₀],
      show t₀ < (k₀ : ℝ) + 2 by linarith [Int.lt_floor_add_one t₀]⟩] with t ht
    refine tsum_eq_sum fun k hk ↦ ?_
    have hf0 : f (t - k) = 0 := by
      by_contra hne
      obtain ⟨h0, h1⟩ := hsupp (subset_tsupport f (Function.mem_support.mpr hne))
      apply hk; simp only [S, Finset.mem_insert, Finset.mem_singleton]
      have h1' : k < k₀ + 2 := by exact_mod_cast (by linarith [ht.2] : (k : ℝ) < (k₀ : ℝ) + 2)
      have h2' : k₀ - 2 < k := by exact_mod_cast (by linarith [ht.1] : (k₀ : ℝ) - 2 < (k : ℝ))
      omega
    simp [hf0]
  exact (ContDiff.sum fun k _ ↦
    contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq
    hev
private lemma exists_signed_periodic_bump {g : ℝ → ℂ} (hg : Continuous g) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hne : g t₀ ≠ 0) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ∃ ζf : ℝ → ℂ, ContDiff ℝ ∞ ζf ∧ (∀ t, ζf (t + 1) = (c : ℂ) * ζf t) ∧ 0 < l2Inner g ζf := by
  have hpos₀ : 0 < (g t₀ * conj (g t₀)).re := by rw [mul_conj, ofReal_re, normSq_pos]; exact hne
  let V : Set ℝ := Ioo 0 1 ∩ {t : ℝ | 0 < (g t * conj (g t₀)).re}
  have hV_open : IsOpen V := isOpen_Ioo.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (hg.mul continuous_const)))
  obtain ⟨f, htsuppV, _, hf_sm, hf_range, hf_t₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV_open.mem_nhds ⟨ht₀, hpos₀⟩)
  have htsupp : tsupport f ⊆ Ioo 0 1 := htsuppV.trans inter_subset_left
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (g t * conj ((f t : ℂ) * g t₀)).re := by
    have hident : ∀ t : ℝ, (g t * conj ((f t : ℂ) * g t₀)).re = f t * (g t * conj (g t₀)).re :=
      fun t ↦ by rw [show g t * conj ((f t : ℂ) * g t₀) = (f t : ℂ) * (g t * conj (g t₀)) by
        rw [map_mul, conj_ofReal]; ring, re_ofReal_mul]
    simp_rw [hident]
    refine intervalIntegral.integral_pos zero_lt_one
      ((hf_sm.continuous.mul
        (Complex.continuous_re.comp (hg.mul continuous_const))).continuousOn) (fun t _ ↦ ?_)
      ⟨t₀, Ioo_subset_Icc_self ht₀, by rw [hf_t₀, one_mul]; exact hpos₀⟩
    by_cases hsupp_t : f t = 0
    · simp [hsupp_t]
    · exact mul_nonneg (hf_range ⟨t, rfl⟩).1
        (htsuppV (subset_tsupport f (Function.mem_support.mpr hsupp_t))).2.le
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  let sgn : ℤ → ℝ := fun k ↦ c ^ k
  let φ : ℝ → ℝ := fun t ↦ ∑' k : ℤ, sgn k * f (t - k)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_tsum_int_shift hf_sm htsupp sgn
  have hφ_shift : ∀ t, φ (t + 1) = c * φ t := fun t ↦ by
    dsimp [φ]; rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)), ← tsum_mul_left]; congr 1; ext k
    have hsgn : sgn (k + 1) = c * sgn k := by dsimp [sgn]; rw [zpow_add₀ hc0, zpow_one]; ring
    have harg : t + 1 - ↑(k + 1) = t - (k : ℝ) := by push_cast; ring
    change sgn (k + 1) * f (t + 1 - ↑(k + 1)) = c * (sgn k * f (t - k)); rw [hsgn, harg, mul_assoc]
  have hφ_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = f t := fun t ht ↦ by
    dsimp [φ]; rw [tsum_eq_single 0]
    · simp [sgn]
    · intro k hk
      have hf0 : f (t - k) = 0 := by
        by_contra hfnz
        obtain ⟨h0, h1⟩ := htsupp (subset_tsupport f (Function.mem_support.mpr hfnz))
        have hk1 : k < 1 := by exact_mod_cast (by linarith [ht.2] : (k : ℝ) < 1)
        have hk2 : -1 < k := by exact_mod_cast (by linarith [ht.1] : (-1 : ℝ) < k)
        exact hk (by omega)
      simp [hf0]
  refine ⟨fun t ↦ (φ t : ℂ) * g t₀, (Complex.ofRealCLM.contDiff.comp hφ_sm).mul contDiff_const,
    fun t ↦ by dsimp; rw [hφ_shift t, ofReal_mul, mul_assoc], ?_⟩
  have heq : l2Inner g (fun t ↦ (φ t : ℂ) * g t₀) =
      ∫ t in (0 : ℝ)..1, (g t * conj ((f t : ℂ) * g t₀)).re :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by dsimp; rw [hφ_Ioo t ht]
  linarith
private lemma eq_zero_on_Icc_of_forall_freeLoop_l2Inner_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    (horth : ∀ ζ : FreeLoop (univ : Set ℂ), l2Inner g ζ.periodicLift = 0) :
    ∀ τ ∈ Icc (0 : ℝ) 1, g τ = 0 := by
  suffices hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 by
    have hcl : EqOn g 0 (closure (Ioo (0 : ℝ) 1)) := EqOn.closure hIoo hg continuous_const
    rwa [closure_Ioo zero_ne_one] at hcl
  intro t₀ ht₀; by_contra hne
  obtain ⟨ζf, hsm, hper, hpos⟩ := exists_signed_periodic_bump hg ht₀ hne 1 (Or.inl rfl)
  have h0 : l2Inner g ζf = 0 :=
    horth (FreeLoop.ofPeriodic ζf hsm (fun t ↦ by simpa using hper t) (fun _ ↦ mem_univ _))
  linarith
private lemma eq_zero_on_Icc_of_forall_twistedLoop_l2Inner_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    (horth : ∀ ζ : TwistedLoop (univ : Set ℂ), l2Inner g ζ = 0) : ∀ τ ∈ Icc (0 : ℝ) 1, g τ = 0 := by
  suffices hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 by
    have hcl : EqOn g 0 (closure (Ioo (0 : ℝ) 1)) := EqOn.closure hIoo hg continuous_const
    rwa [closure_Ioo zero_ne_one] at hcl
  intro t₀ ht₀; by_contra hne
  obtain ⟨ζf, hsm, hanti, hpos⟩ := exists_signed_periodic_bump hg ht₀ hne (-1) (Or.inr rfl)
  have h0 : l2Inner g ζf = 0 := horth ⟨ζf, hsm, fun t ↦ by simpa using hanti t, fun _ ↦ mem_univ _⟩
  linarith
private lemma deriv_add_one_of_shift {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {sgn : ℂ}
    (hshift : ∀ τ, f (τ + 1) = sgn * f τ) (τ : ℝ) : deriv f (τ + 1) = sgn * deriv f τ := by
  have hd := deriv_comp_add_const f 1 τ
  rw [← hd, funext hshift, deriv_const_mul _ (hf.differentiable (by simp) τ)]
private lemma norm_and_sq_of_shift {z : ℝ → ℂ} {sgn : ℂ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hz_shift : ∀ τ, z (τ + 1) = sgn * z τ) :
    (∀ s, ‖z (s + 1)‖ = ‖z s‖) ∧ ∀ s, (z (s + 1)) ^ 2 = (z s) ^ 2 :=
  ⟨fun s ↦ by rw [hz_shift s, norm_mul]; rcases hsgn with rfl | rfl <;> simp,
   fun s ↦ by rw [hz_shift s, mul_pow]; rcases hsgn with rfl | rfl <;> simp⟩
private lemma epsilonField1_add_one_shift {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {sgn : ℂ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hz_shift : ∀ τ, z (τ + 1) = sgn * z τ) (τ : ℝ) :
    epsilonField1 E z (τ + 1) = sgn * epsilonField1 E z τ - sgn * (((normSqIntegral z)⁻¹ *
      ∫ σ in (0 : ℝ)..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 : ℝ) : ℂ) *
        z τ := by
  obtain ⟨hnorm_per, hsq_per⟩ := norm_and_sq_of_shift hsgn hz_shift
  let φ : ℝ → ℝ := fun σ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2
  have hφ_cont : Continuous φ := (contDiff_timeDerivElectric_along hQ₀ hE hz hm).continuous.mul
    (hz.continuous.norm.pow 2)
  have hφ_per : Periodic φ 1 := fun σ ↦ by
    dsimp [φ]
    have htd_per : timeDerivElectric E (reparamLift z σ + 1) ((z σ) ^ 2) =
        timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) :=
      periodic_timeDerivElectric E ((z σ) ^ 2) (reparamLift z σ)
    rw [reparamLift_add_one hz.continuous hnorm_per hpos.ne', hsq_per σ, hnorm_per σ, htd_per]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ_cont.intervalIntegrable τ (τ + 1)) (hφ_cont.intervalIntegrable (τ + 1) 1)
  have hper_int : ∫ σ in τ..(τ + 1), φ σ = ∫ σ in (0 : ℝ)..1, φ σ := by
    simpa [zero_add] using hφ_per.intervalIntegral_add_eq τ 0
  rw [epsilonField1_def, epsilonField1_def, hz_shift τ]
  change ((((normSqIntegral z)⁻¹ * ∫ σ in (τ + 1)..1, φ σ : ℝ) : ℂ) * (sgn * z τ)) = _
  rw [show (∫ σ in (τ + 1)..1, φ σ) = (∫ σ in τ..1, φ σ) - ∫ σ in (0 : ℝ)..1, φ σ by linarith]
  push_cast; ring
private lemma delayEqRHS_add_one_shift {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) (B : ℂ → ℝ)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ}
    (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {sgn : ℂ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hz_shift : ∀ τ, z (τ + 1) = sgn * z τ) (τ : ℝ) :
    delayEqRHS B E z (τ + 1) - sgn * delayEqRHS B E z τ = sgn * (((∫ σ in (0 : ℝ)..1,
      timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 : ℝ) : ℂ) /
      (2 * (normSqIntegral z : ℂ) ^ 3)) * z τ := by
  obtain ⟨hnorm_per, hsq_per⟩ := norm_and_sq_of_shift hsgn hz_shift
  have hdz_shift := deriv_add_one_of_shift hz hz_shift τ
  have hrep_per : (reparamLift z (τ + 1) : UnitAddCircle) = (reparamLift z τ : UnitAddCircle) := by
    rw [reparamLift_add_one hz.continuous hnorm_per hpos.ne', AddCircle.coe_add_period]
  have hsgn_conj : conj sgn = sgn := by rcases hsgn with rfl | rfl <;> simp
  have he2_shift : epsilonField2 E z (τ + 1) = sgn * epsilonField2 E z τ := by
    rw [epsilonField2_def, epsilonField2_def, hnorm_per τ, hrep_per, hsq_per τ, hz_shift τ,
      map_mul, hsgn_conj]; ring
  have he3_shift : epsilonField3 E z (τ + 1) = sgn * epsilonField3 E z τ := by
    rw [epsilonField3_def, epsilonField3_def, hrep_per, hsq_per τ, hz_shift τ]; ring
  rw [delayEqRHS_def, delayEqRHS_def, epsilonField_def, epsilonField_def,
    epsilonField1_add_one_shift hQ₀ hE hz hpos hm hsgn hz_shift τ, he2_shift, he3_shift,
    hnorm_per τ, hsq_per τ, hdz_shift, hz_shift τ]
  have hne_c : (normSqIntegral z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  push_cast; field_simp [hne_c]; ring
private lemma eq_zero_of_mul_div_two_cube {I₀ M : ℝ} {sgn w : ℂ} (hsgn : sgn ≠ 0) (hM : 0 < M)
    (hw : w ≠ 0) (h : sgn * ((I₀ : ℂ) / (2 * (M : ℂ) ^ 3)) * w = 0) : I₀ = 0 :=
  ofReal_eq_zero.mp ((div_eq_zero_iff.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw)).resolve_left hsgn)).resolve_right
    (mul_ne_zero two_ne_zero (pow_ne_zero 3 (ofReal_ne_zero.mpr hM.ne'))))

/-- **Vanishing of the mean electric time-derivative along periodic or antiperiodic solutions**:
if $z$ is smooth with $\|z\|_{L^2} > 0$, is either `1`-periodic or `1`-antiperiodic, and satisfies
`SatisfiesDelayEq B E z`, then
$\int_0^1 \dot{E}_{t_z(\sigma)}(z(\sigma)^2)|z(\sigma)|^2\,d\sigma = 0$. -/
theorem integral_timeDerivElectric_eq_zero_of_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hper : Periodic z 1 ∨ Antiperiodic z 1)
    (hdelay : SatisfiesDelayEq B E z) :
    (∫ σ in (0 : ℝ)..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) = 0 := by
  have hex_nz : ∃ τ₀ ∈ Icc (0 : ℝ) 1, z τ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : normSqIntegral z = 0 := by
      rw [normSqIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (by rw [uIcc_of_le zero_le_one]; intro s hs; simp [hall s hs]),
        intervalIntegral.integral_const]; simp
    linarith
  obtain ⟨τ₀, _, hz_nz⟩ := hex_nz
  obtain ⟨sgn, hsgn, hz_shift⟩ : ∃ sgn : ℂ, (sgn = 1 ∨ sgn = -1) ∧ ∀ τ, z (τ + 1) = sgn * z τ :=
    hper.elim (fun hp ↦ ⟨1, Or.inl rfl, fun τ ↦ by simp [hp τ]⟩)
      (fun ha ↦ ⟨-1, Or.inr rfl, fun τ ↦ by simp [ha τ]⟩)
  have hddz_shift := deriv_add_one_of_shift (contDiff_infty_iff_deriv.mp hz).2
    (deriv_add_one_of_shift hz hz_shift) τ₀
  rw [satisfiesDelayEq_def] at hdelay
  have hsh := delayEqRHS_add_one_shift hQ₀ B hE hz hpos hm hsgn hz_shift τ₀
  rw [← hdelay (τ₀ + 1), ← hdelay τ₀, hddz_shift, sub_self] at hsh
  exact eq_zero_of_mul_div_two_cube (by rcases hsgn with rfl | rfl <;> norm_num) hpos hz_nz hsh.symm

/-- On a `1`-periodic smooth solution of `SatisfiesDelayEq B E z` with $\|z\|_{L^2} > 0$,
$\varepsilon_1(z)$ is `1`-periodic on $\mathbb{R}$. -/
theorem periodic_epsilonField1_of_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hper : Periodic z 1) (hdelay : SatisfiesDelayEq B E z) :
    Periodic (epsilonField1 E z) 1 := fun τ ↦ by
  have hsh := epsilonField1_add_one_shift hQ₀ hE hz hpos hm (Or.inl rfl)
    (fun s ↦ by simp [hper s]) τ
  rw [integral_timeDerivElectric_eq_zero_of_satisfiesDelayEq hQ₀ hE hz hpos hm (Or.inl hper) hdelay]
    at hsh; simpa using hsh

/-- On a `1`-antiperiodic smooth solution of `SatisfiesDelayEq B E z` with $\|z\|_{L^2} > 0$,
$\varepsilon_1(z)$ is `1`-antiperiodic on $\mathbb{R}$. -/
theorem antiperiodic_epsilonField1_of_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hanti : Antiperiodic z 1) (hdelay : SatisfiesDelayEq B E z) :
    Antiperiodic (epsilonField1 E z) 1 := fun τ ↦ by
  have hsh := epsilonField1_add_one_shift hQ₀ hE hz hpos hm (Or.inr rfl)
    (fun s ↦ by simp [hanti s]) τ
  rw [integral_timeDerivElectric_eq_zero_of_satisfiesDelayEq hQ₀ hE hz hpos hm (Or.inr hanti)
    hdelay] at hsh; simpa using hsh
private lemma deriv_eq_on_Icc_endpoint {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn g f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : deriv g x = deriv f x := by
  have hw1 := (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr heq (heq hx)
  have hw2 := (hg.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) x hx
  rw [← hw2.derivWithin hu, hw1.derivWithin hu]
private lemma satisfiesDelayEq_of_eq_on_Icc {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hper : Periodic z 1 ∨ Antiperiodic z 1)
    (hIcc : ∀ τ ∈ Icc (0 : ℝ) 1, deriv (deriv z) τ = delayEqRHS B E z τ) :
    SatisfiesDelayEq B E z := by
  obtain ⟨sgn, hsgn, hz_shift⟩ : ∃ sgn : ℂ, (sgn = 1 ∨ sgn = -1) ∧ ∀ τ, z (τ + 1) = sgn * z τ :=
    hper.elim (fun hp ↦ ⟨1, Or.inl rfl, fun τ ↦ by simp [hp τ]⟩)
      (fun ha ↦ ⟨-1, Or.inr rfl, fun τ ↦ by simp [ha τ]⟩)
  have hsgn_nz : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hdz_sm := (contDiff_infty_iff_deriv.mp hz).2
  have hddz_sm := (contDiff_infty_iff_deriv.mp hdz_sm).2
  have hddz_shift := deriv_add_one_of_shift hdz_sm (deriv_add_one_of_shift hz hz_shift)
  let I₀ : ℝ := ∫ σ in (0 : ℝ)..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2
  let R : ℝ → ℂ := delayEqRHS B E z
  have hR_shift : ∀ τ, R (τ + 1) - sgn * R τ =
      sgn * ((I₀ : ℂ) / (2 * (normSqIntegral z : ℂ) ^ 3)) * z τ :=
    delayEqRHS_add_one_shift hQ₀ B hE hz hpos hm hsgn hz_shift
  have hI0_zero : I₀ = 0 := by
    by_cases hz0 : z 0 = 0
    · have hR_sm : ContDiff ℝ ∞ R := contDiff_delayEqRHS hQ₀ hA hdA hE hz hm
      have heq_Icc : EqOn R (deriv (deriv z)) (Icc (0 : ℝ) 1) := fun τ hτ ↦ (hIcc τ hτ).symm
      have hdR0 := deriv_eq_on_Icc_endpoint hddz_sm hR_sm heq_Icc ⟨le_rfl, zero_le_one⟩
      have hdR1 := deriv_eq_on_Icc_endpoint hddz_sm hR_sm heq_Icc ⟨zero_le_one, le_rfl⟩
      have h3z_shift : deriv (deriv (deriv z)) 1 = sgn * deriv (deriv (deriv z)) 0 := by
        simpa using deriv_add_one_of_shift hddz_sm hddz_shift 0
      have hd_lhs : HasDerivAt (fun τ ↦ R (τ + 1) - sgn * R τ) (deriv R 1 - sgn * deriv R 0) 0 := by
        have h1 : HasDerivAt (fun τ ↦ R (τ + 1)) (deriv R 1) 0 := by
          simpa using ((hR_sm.differentiable (by simp) (0 + 1)).hasDerivAt).comp_add_const 0 1
        exact h1.sub (((hR_sm.differentiable (by simp) 0).hasDerivAt).const_mul sgn)
      have hd_rhs := ((hz.differentiable (by simp) 0).hasDerivAt).const_mul
        (sgn * ((I₀ : ℂ) / (2 * (normSqIntegral z : ℂ) ^ 3)))
      rw [← funext hR_shift] at hd_rhs; have hdiff_eq := hd_lhs.unique hd_rhs
      rw [hdR1, hdR0, h3z_shift, sub_self] at hdiff_eq
      have hfi := regularizedFirstIntegral_eq_one_on_Icc hQ₀ hE hz hpos hm hIcc 0
        ⟨le_rfl, zero_le_one⟩
      rw [regularizedFirstIntegral_of_eq_zero E hz0] at hfi
      exact eq_zero_of_mul_div_two_cube hsgn_nz hpos (fun h0 ↦ by simp [h0] at hfi) hdiff_eq.symm
    · have hsh0 := hR_shift 0; rw [zero_add] at hsh0; dsimp only [R] at hsh0
      rw [← hIcc 1 ⟨zero_le_one, le_rfl⟩, ← hIcc 0 ⟨le_rfl, zero_le_one⟩,
        show deriv (deriv z) 1 = sgn * deriv (deriv z) 0 by simpa using hddz_shift 0,
        sub_self] at hsh0
      exact eq_zero_of_mul_div_two_cube hsgn_nz hpos hz0 hsh0.symm
  rw [satisfiesDelayEq_def]
  let g : ℝ → ℂ := fun τ ↦ deriv (deriv z) τ - delayEqRHS B E z τ
  have hg_Icc : ∀ τ ∈ Icc (0 : ℝ) 1, g τ = 0 := fun τ hτ ↦ sub_eq_zero.mpr (hIcc τ hτ)
  have hg_shift : ∀ τ, g (τ + 1) = sgn * g τ := fun τ ↦ by
    have hs := hR_shift τ; rw [hI0_zero] at hs
    have hR : delayEqRHS B E z (τ + 1) = sgn * delayEqRHS B E z τ := by
      dsimp only [R] at hs; simpa [sub_eq_zero] using hs
    dsimp [g]; rw [hddz_shift τ, hR]; ring
  intro τ; suffices hg0 : g τ = 0 from sub_eq_zero.mp hg0
  rcases hsgn with rfl | rfl
  · have hg_per : Periodic g 1 := fun s ↦ by simpa using hg_shift s
    rw [← show g (τ - ⌊τ⌋) = g τ by simpa using hg_per.sub_zsmul_eq (x := τ) ⌊τ⌋]
    exact hg_Icc _ ⟨sub_nonneg.mpr (Int.floor_le τ), by linarith [Int.lt_floor_add_one τ]⟩
  · have hg_anti : Antiperiodic g 1 := fun s ↦ by simpa using hg_shift s
    have hg_per2 : Periodic g 2 := by simpa using hg_anti.periodic_two_mul
    have hg_Icc2 : ∀ s ∈ Icc (0 : ℝ) 2, g s = 0 := fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · exact hg_Icc s ⟨hs.1, hs1⟩
      · have hgs : g s = -g (s - 1) := by have := hg_anti (s - 1); rwa [sub_add_cancel] at this
        rw [hgs, hg_Icc (s - 1) ⟨by linarith, by linarith [hs.2]⟩, neg_zero]
    exact (hg_per2.sub_int_mul_eq ⌊τ / 2⌋) ▸ hg_Icc2 _
      ⟨by linarith [Int.floor_le (τ / 2)], by linarith [Int.lt_floor_add_one (τ / 2)]⟩

/-- **Variational characterization of untwisted blown-up critical points**:
$z \in \mathfrak{L^*Z}_0$ is a critical point of $\mathcal{F}$ iff $z$ solves
`SatisfiesDelayEq B E z`. -/
theorem isCriticalPointBlownUpAction_iff_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (z : BlownUpFreeLoop Q₀) :
    IsCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z.periodicLift := by
  rw [isCriticalPointBlownUpAction_def]; constructor
  · intro hcrit
    have horth := fun ζ : FreeLoop (univ : Set ℂ) ↦
      (mul_eq_zero.mp ((hasDerivAt_blownUpAction_freeLoop hQ₀ hA hdA hE z ζ).unique
        (hcrit ζ))).resolve_left (mul_ne_zero (by norm_num) z.normSqIntegral_periodicLift_ne_zero)
    have hddz := (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp z.contDiff_periodicLift).2).2
    have hIcc := eq_zero_on_Icc_of_forall_freeLoop_l2Inner_eq_zero (hddz.continuous.sub
      (contDiff_delayEqRHS hQ₀ hA hdA hE z.contDiff_periodicLift z.periodicLift_sq_mem).continuous)
      horth
    exact satisfiesDelayEq_of_eq_on_Icc hQ₀ hA hdA hE z.contDiff_periodicLift
      z.normSqIntegral_periodicLift_pos z.periodicLift_sq_mem (Or.inl z.periodic_periodicLift)
      fun τ hτ ↦ sub_eq_zero.mp (hIcc τ hτ)
  · intro hdelay ζ; rw [satisfiesDelayEq_def] at hdelay
    have hd := hasDerivAt_blownUpAction_freeLoop hQ₀ hA hdA hE z ζ
    rwa [show (fun τ ↦ deriv (deriv z.periodicLift) τ - delayEqRHS B E z.periodicLift τ) = 0 from
      funext fun τ ↦ sub_eq_zero.mpr (hdelay τ), l2Inner_zero_left, mul_zero] at hd

/-- **Variational characterization of twisted blown-up critical points**:
$z \in \mathfrak{L^*_-Z}_0$ is a critical point of $\mathcal{F}$ iff $z$ solves
`SatisfiesDelayEq B E z`. -/
theorem isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (z : BlownUpTwistedLoop Q₀) :
    IsTwistedCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z := by
  rw [isTwistedCriticalPointBlownUpAction_def]; constructor
  · intro hcrit
    have horth := fun ζ : TwistedLoop (univ : Set ℂ) ↦
      (mul_eq_zero.mp ((hasDerivAt_blownUpAction_twistedLoop hQ₀ hA hdA hE z ζ).unique
        (hcrit ζ))).resolve_left (mul_ne_zero (by norm_num) z.normSqIntegral_ne_zero)
    have hddz := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp z.contDiff_toFun).2).2
    have hIcc := eq_zero_on_Icc_of_forall_twistedLoop_l2Inner_eq_zero (hddz.continuous.sub
      (contDiff_delayEqRHS hQ₀ hA hdA hE z.contDiff_toFun z.apply_sq_mem).continuous) horth
    exact satisfiesDelayEq_of_eq_on_Icc hQ₀ hA hdA hE z.contDiff_toFun z.normSqIntegral_pos
      z.apply_sq_mem (Or.inr z.antiperiodic) fun τ hτ ↦ sub_eq_zero.mp (hIcc τ hτ)
  · intro hdelay ζ; rw [satisfiesDelayEq_def] at hdelay
    have hd := hasDerivAt_blownUpAction_twistedLoop hQ₀ hA hdA hE z ζ
    rwa [show (fun τ ↦ deriv (deriv z) τ - delayEqRHS B E z τ) = 0 from
      funext fun τ ↦ sub_eq_zero.mpr (hdelay τ), l2Inner_zero_left, mul_zero] at hd

/-! ### 6. Non-Vacuity Benchmark: Twisted Kepler Square-Root Lift -/

private lemma hasDerivAt_keplerTwistedSqrtCurve (τ : ℝ) :
    HasDerivAt keplerTwistedSqrtCurve ((Real.pi * I) * keplerTwistedSqrtCurve τ) τ := by
  change HasDerivAt (fun s : ℝ ↦ (√keplerOrbitRadius : ℂ) * Complex.exp (Real.pi * I * s))
    ((Real.pi * I) * ((√keplerOrbitRadius : ℂ) * Complex.exp (Real.pi * I * τ))) τ
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * I * (s : ℂ)) (Real.pi * I) τ :=
    ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Real.pi * I)).congr_deriv (by simp)
  exact (hlin.cexp.const_mul (√keplerOrbitRadius : ℂ)).congr_deriv (by ring)

/-- Non-vacuity benchmark: `keplerBlownUpTwistedLoop` is a critical point of `blownUpAction` in
`BlownUpTwistedLoop univ`, solves `SatisfiesDelayEq`, and has `regularizedFirstIntegral = 1`. -/
theorem isTwistedCriticalPoint_and_satisfiesDelayEq_kepler :
    SatisfiesDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0) keplerBlownUpTwistedLoop ∧
      IsTwistedCriticalPointBlownUpAction (fun _ ↦ 0) (fun _ _ ↦ 0) keplerBlownUpTwistedLoop ∧
      ∀ τ : ℝ, regularizedFirstIntegral (fun _ _ ↦ 0) keplerBlownUpTwistedLoop τ = 1 := by
  have hcoe : (keplerBlownUpTwistedLoop : ℝ → ℂ) = keplerTwistedSqrtCurve := rfl
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv (fun _ : ℂ ↦ (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) q = magneticTwoForm (fun _ ↦ 0) q := by
    intro q _; ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
  have hdz : deriv keplerTwistedSqrtCurve = fun τ ↦ (Real.pi * I) * keplerTwistedSqrtCurve τ :=
    funext fun τ ↦ (hasDerivAt_keplerTwistedSqrtCurve τ).deriv
  have hddz : ∀ τ : ℝ, deriv (deriv keplerTwistedSqrtCurve) τ =
      -((Real.pi : ℂ) ^ 2) * keplerTwistedSqrtCurve τ := fun τ ↦ by
    rw [hdz, ((hasDerivAt_keplerTwistedSqrtCurve τ).const_mul (Real.pi * I)).deriv]
    calc (Real.pi * I) * ((Real.pi * I) * keplerTwistedSqrtCurve τ)
        = (Real.pi : ℂ) ^ 2 * (I * I) * keplerTwistedSqrtCurve τ := by ring
      _ = -((Real.pi : ℂ) ^ 2) * keplerTwistedSqrtCurve τ := by rw [I_mul_I]; ring
  have hnorm_z : normSqIntegral keplerTwistedSqrtCurve = keplerOrbitRadius := by
    rw [normSqIntegral_def]; simp [Real.sq_sqrt keplerOrbitRadius_pos.le]
  have hnorm_dz : normSqIntegral (deriv keplerTwistedSqrtCurve) =
      Real.pi ^ 2 * keplerOrbitRadius := by
    rw [normSqIntegral_def, hdz, show (fun s : ℝ ↦ ‖(Real.pi * I) * keplerTwistedSqrtCurve s‖ ^ 2) =
      fun _ ↦ Real.pi ^ 2 * keplerOrbitRadius from funext fun s ↦ by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one,
          norm_keplerTwistedSqrtCurve, mul_pow, Real.sq_sqrt keplerOrbitRadius_pos.le],
      intervalIntegral.integral_const]; simp
  have hcube : keplerOrbitRadius ^ 3 = ((2 * Real.pi) ^ 2)⁻¹ := by
    change (((2 * Real.pi) ^ 2)⁻¹ ^ ((3 : ℝ)⁻¹)) ^ 3 = ((2 * Real.pi) ^ 2)⁻¹
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hdelay : SatisfiesDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0) keplerBlownUpTwistedLoop := by
    rw [satisfiesDelayEq_def, hcoe]; intro τ
    have htd0 : ∀ s q, timeDerivElectric (fun _ _ ↦ (0 : ℝ)) s q = 0 := fun s q ↦ by
      rw [timeDerivElectric_def]; simp
    have hcg0 : ∀ t q, complexGrad (electricPotentialAt (fun _ _ ↦ (0 : ℝ)) t) q = 0 :=
      fun t q ↦ by
        rw [complexGrad_def, funext (electricPotentialAt_apply (fun _ _ ↦ (0 : ℝ)) t)]; simp
    rw [hddz τ, delayEqRHS_def,
      show epsilonField (fun _ _ ↦ 0) keplerTwistedSqrtCurve τ = 0 by
        rw [epsilonField_def, epsilonField1_def, epsilonField2_def, epsilonField3_def]
        simp [htd0, hcg0],
      show electricPart (fun _ _ ↦ 0) keplerTwistedSqrtCurve = 0 by rw [electricPart_def]; simp,
      show electricAuxPart (fun _ _ ↦ 0) keplerTwistedSqrtCurve = 0 by
        rw [electricAuxPart_def]; simp [htd0],
      hnorm_z, hnorm_dz, hcube]
    have hr : Real.pi ^ 2 * keplerOrbitRadius / keplerOrbitRadius -
        1 / (2 * ((2 * Real.pi) ^ 2)⁻¹) = -(Real.pi ^ 2) := by
      field_simp [keplerOrbitRadius_pos.ne', Real.pi_pos.ne']; ring
    rw [show (0 : ℝ) + 0 = 0 by ring, zero_div, add_zero, hr]; push_cast; ring
  exact ⟨hdelay, (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq
    isOpen_univ contDiffOn_const hdA hE keplerBlownUpTwistedLoop).mpr hdelay,
    regularizedFirstIntegral_eq_one isOpen_univ hE keplerBlownUpTwistedLoop.contDiff_toFun
      keplerBlownUpTwistedLoop.normSqIntegral_pos keplerBlownUpTwistedLoop.apply_sq_mem hdelay⟩

end Papers.arxiv_2503_09209
