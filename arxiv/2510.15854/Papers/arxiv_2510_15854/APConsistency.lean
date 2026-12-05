module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_15854.ReformulatedVP
public import Papers.arxiv_2510_15854.SplittingAndRPE
public import Papers.arxiv_2510_15854.APDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Consistency of Semi-Discrete Lie Splitting and Strang Inconsistency

First-order asymptotic consistency of the continuous-phase-space Lie fractional-step time
discretization for the quasi-neutral reformulated Vlasov–Poisson (RVP) system, together with the
inconsistency defect and concrete witness for Strang splitting.

## Main declarations

- `Papers.arxiv_2510_15854.taylor_shift_integral_remainder`: exact second-order integral Taylor
  expansion $g(x - h) = g(x) - h g'(x) + h^2 \int_0^1 (1 - \theta) g''(x - \theta h)\,d\theta$.
- `Papers.arxiv_2510_15854.IsLieSemiDiscreteStep`,
  `Papers.arxiv_2510_15854.lieRemainderX`, `Papers.arxiv_2510_15854.lieRemainderV`,
  `Papers.arxiv_2510_15854.lieDensityRem`, `Papers.arxiv_2510_15854.lieMomentumGradRem`:
  semi-discrete Lie splitting step predicate and integral Taylor remainders.
- `Papers.arxiv_2510_15854.lieSemiDiscrete_density_star_eq`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_density_next_eq`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_density_step_eq`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_momentumGrad_star_eq`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_momentumGrad_next_eq`: exact one-step density and
  momentum-gradient identities with cancellation via the quasi-neutral RPE.
- `Papers.arxiv_2510_15854.lieSemiDiscrete_momentumGrad_norm_step`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_density_diff_norm_step`,
  `Papers.arxiv_2510_15854.lieSemiDiscrete_consistency_error`: one-step $L^2(\Omega_x)$
  estimates and global $O(\Delta t)$ consistency bounds for $\|\rho^N - 1\|$ and
  $\|\partial_x(\rho u)^N\|$ at finite time $T = N \Delta t$.
- `Papers.arxiv_2510_15854.strangSemiDiscrete_momentumGrad_step_defect`,
  `Papers.arxiv_2510_15854.nonUniformTempProfile`,
  `Papers.arxiv_2510_15854.strangSemiDiscrete_inconsistency_witness`: first-order defect of the
  final Strang half-step and concrete smooth well-prepared witness showing
  $\partial_x(\rho u)^{n+1}(0) = \Omega(\Delta t) > 0$.
- `Papers.arxiv_2510_15854.lieSemiDiscrete_consistency_witness`: equilibrium witness
  instantiating `lieSemiDiscrete_consistency_error` (see also the spatially inhomogeneous
  multi-step witness `lieSemiDiscrete_consistency_inhomogeneous_witness` in `WeakAPAndErrata`).

## Source correspondence

- `section4.tex` (`arXiv:2510.15854v1`, Sec. 4.3, lines 58–154):
  - Eq. `\eqref{SLsemischeme}` (lines 64–67): `IsLieSemiDiscreteStep`.
  - Theorem 4.1 (`\label{theorem:consistency}`, lines 62–140):
    `taylor_shift_integral_remainder`, `lieSemiDiscrete_density_star_eq`,
    `lieSemiDiscrete_density_next_eq`, `lieSemiDiscrete_density_step_eq`,
    `lieSemiDiscrete_momentumGrad_star_eq`, `lieSemiDiscrete_momentumGrad_next_eq`,
    `lieSemiDiscrete_momentumGrad_norm_step`, `lieSemiDiscrete_density_diff_norm_step`,
    `lieSemiDiscrete_consistency_error`, `lieSemiDiscrete_consistency_witness`.
  - Remark 4.1 (lines 146–154): `strangSemiDiscrete_momentumGrad_step_defect`,
    `nonUniformTempProfile`, `strangSemiDiscrete_inconsistency_witness`.

## Formalization Notes

None in theorem statements. In the informal proof of Theorem 4.1 (`section4.tex:120, 134–139`),
the constants $C_1, C_2$ are written without their finite-time factors $T$ and $T + T^2 / 2$
(which are independent of $\Delta t$ and $N$ for fixed $T = N \Delta t$). Both bounds of
Theorem 4.1 hold verbatim with $C_1 = T \bar{c}_{\max}$ and
$C_2 = (T + T^2 / 2) c_{\max}$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2510_15854

/-! ### Calculus and regularity helpers -/

section SmoothHelpers

private lemma contDiff_deriv_one {g : ℝ → ℝ} {m : ℕ} (hg : ContDiff ℝ (m + 1 : ℕ) g) :
    ContDiff ℝ (m : ℕ) (deriv g) := by
  have hm : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  rw [hm] at hg
  exact hg.deriv'

private lemma contDiff_slice_x {f : ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m (fun p : ℝ × ℝ ↦ f p.1 p.2)) (v : ℝ) :
    ContDiff ℝ m (fun y ↦ f y v) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_v {f : ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x : ℝ) :
    ContDiff ℝ m (fun w ↦ f x w) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_exactHfFlow {f : ℝ → ℝ → ℝ} {m : ℕ} (dt : ℝ)
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ exactHfFlow dt f p.1 p.2) := by
  simpa only [exactHfFlow_apply, Function.comp_def] using
    hf.comp ((contDiff_fst.sub (contDiff_snd.mul contDiff_const)).prodMk contDiff_snd)

private lemma contDiff_exactHEFrozenFlow {f : ℝ → ℝ → ℝ} {dphi : ℝ → ℝ} {m : ℕ} (dt : ℝ)
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hdphi : ContDiff ℝ (m : ℕ) dphi) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ exactHEFrozenFlow dphi dt f p.1 p.2) := by
  simpa only [exactHEFrozenFlow_apply, Function.comp_def] using
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub ((hdphi.comp contDiff_fst).mul contDiff_const)))

private lemma contDiff_uncurry_dx {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f y p.2) p.1) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0)) :=
    (hf.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f y p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p) p :=
      (hf.differentiable hne p).hasFDerivAt
    have hx : HasDerivAt (fun y ↦ f y p.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0)) p.1 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact hx.deriv
  rw [heq]
  exact h1

private lemma contDiff_uncurry_dv {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun w ↦ f p.1 w) p.2) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1)) :=
    (hf.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ f p.1 w) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p) p :=
      (hf.differentiable hne p).hasFDerivAt
    have hv : HasDerivAt (fun w ↦ f p.1 w)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1)) p.2 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact hv.deriv
  rw [heq]
  exact h1

private lemma contDiff_uncurry_dxx {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ f y p.2)) p.1) :=
  contDiff_uncurry_dx (f := fun x v ↦ deriv (fun y ↦ f y v) x) (contDiff_uncurry_dx hf)

private lemma contDiff_uncurry_dvv {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (deriv (fun w ↦ f p.1 w)) p.2) :=
  contDiff_uncurry_dv (f := fun x v ↦ deriv (fun w ↦ f x w) v) (contDiff_uncurry_dv hf)

private lemma hasDerivAt_integral_param {g : ℝ → ℝ → ℝ} (vMin vMax : ℝ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ ∫ v in vMin..vMax, g z v)
      (∫ v in vMin..vMax, deriv (fun y ↦ g y v) z₀) z₀ := by
  let s : Set ℝ := Icc (z₀ - 1) (z₀ + 1)
  have hs_nhds : s ∈ nhds z₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hcompact : IsCompact (s ×ˢ uIcc vMin vMax) := isCompact_Icc.prod isCompact_uIcc
  have hDg_cont : Continuous
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) p (1, 0)) :=
    ((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hDg_cont.continuousOn
  have hderiv : ∀ x v, HasDerivAt (fun y ↦ g y v)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)) x := fun x v ↦ by
    have hd := (hg.differentiable one_ne_zero (x, v)).hasFDerivAt
    simpa [Function.comp_def] using
      hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hmeas : ∀ᶠ x in nhds z₀,
      AEStronglyMeasurable (fun v ↦ g x v) (volume.restrict (uIoc vMin vMax)) :=
    Filter.Eventually.of_forall fun x ↦
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hint0 : IntervalIntegrable (fun v ↦ g z₀ v) volume vMin vMax :=
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable vMin vMax
  have hmeas' : AEStronglyMeasurable
      (fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (z₀, v) (1, 0))
      (volume.restrict (uIoc vMin vMax)) :=
    (hDg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ v ∂volume, v ∈ uIoc vMin vMax → ∀ x ∈ s,
      ‖fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)‖ ≤ M :=
    Filter.Eventually.of_forall fun v hv x hx ↦
      hM (x, v) ⟨hx, uIoc_subset_uIcc hv⟩
  have hdiff_ae : ∀ᵐ v ∂volume, v ∈ uIoc vMin vMax → ∀ x ∈ s,
      HasDerivAt (fun y ↦ g y v)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)) x :=
    Filter.Eventually.of_forall fun v _ x _ ↦ hderiv x v
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hmeas hint0 hmeas' hbound continuousOn_const.intervalIntegrable hdiff_ae).2
  refine hI.congr_deriv (intervalIntegral.integral_congr fun v _ ↦ ?_)
  exact (hderiv z₀ v).deriv.symm

private lemma contDiff_vpMomentSlice {f : ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) (k : ℕ) :
    ContDiff ℝ (m : ℕ) (fun x ↦ ∫ v in vMin..vMax, v ^ k * f x v) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ k * f q.1 q.2
  have hg : ContDiff ℝ (m : ℕ∞) g := (contDiff_snd.pow k).mul hf
  simpa [g] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma deriv_vpMomentumSlice_eq {f : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x : ℝ) :
    deriv (vpMomentumSlice f vMin vMax) x =
      ∫ v in vMin..vMax, v * deriv (fun y ↦ f y v) x := by
  let g : ℝ → ℝ → ℝ := fun y v ↦ v * f y v
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) := contDiff_snd.mul hf
  have h := (hasDerivAt_integral_param vMin vMax hg x).deriv
  have hfn : (fun z ↦ ∫ v in vMin..vMax, g z v) = vpMomentumSlice f vMin vMax := by
    ext z; simp [g, vpMomentumSlice_apply]
  rw [hfn] at h
  refine h.trans (intervalIntegral.integral_congr fun v _ ↦ ?_)
  dsimp only [g]
  rw [deriv_const_mul]
  exact (contDiff_slice_x hf v).differentiable one_ne_zero x

private lemma deriv_vpMomentumTensorSlice_eq {f : ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x : ℝ) :
    deriv (vpMomentumTensorSlice f vMin vMax) x =
      ∫ v in vMin..vMax, v ^ 2 * deriv (fun y ↦ f y v) x := by
  let g : ℝ → ℝ → ℝ := fun y v ↦ v ^ 2 * f y v
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) := (contDiff_snd.pow 2).mul hf
  have h := (hasDerivAt_integral_param vMin vMax hg x).deriv
  have hfn : (fun z ↦ ∫ v in vMin..vMax, g z v) = vpMomentumTensorSlice f vMin vMax := by
    ext z; simp [g, vpMomentumTensorSlice_apply]
  rw [hfn] at h
  refine h.trans (intervalIntegral.integral_congr fun v _ ↦ ?_)
  dsimp only [g]
  rw [deriv_const_mul]
  exact (contDiff_slice_x hf v).differentiable one_ne_zero x

private lemma spatialL2Norm_add_le_of_continuous {xL xR : ℝ} (hx : xL ≤ xR) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    spatialL2Norm xL xR (fun x ↦ g x + h x) ≤
      spatialL2Norm xL xR g + spatialL2Norm xL xR h :=
  spatialL2Norm_add_le hx
    ((hg.abs.pow 2).intervalIntegrable xL xR)
    ((hh.abs.pow 2).intervalIntegrable xL xR)
    ((hg.abs.mul hh.abs).intervalIntegrable xL xR)
    (((hg.add hh).abs.pow 2).intervalIntegrable xL xR)

private lemma spatialL2Norm_sub_le_of_continuous {xL xR : ℝ} (hx : xL ≤ xR) {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    spatialL2Norm xL xR (fun x ↦ f x - h x) ≤
      spatialL2Norm xL xR (fun x ↦ f x - g x) + spatialL2Norm xL xR (fun x ↦ g x - h x) :=
  spatialL2Norm_sub_le hx
    (((hf.sub hg).abs.pow 2).intervalIntegrable xL xR)
    (((hg.sub hh).abs.pow 2).intervalIntegrable xL xR)
    (((hf.sub hg).abs.mul (hg.sub hh).abs).intervalIntegrable xL xR)
    (((hf.sub hh).abs.pow 2).intervalIntegrable xL xR)

end SmoothHelpers

/-! ### Exact second-order integral Taylor expansion for 1D shifts -/

/-- Exact second-order Taylor expansion with integral remainder for a backward 1D shift:
for any $C^2$ function $g : \mathbb{R} \to \mathbb{R}$ and any $x, h \in \mathbb{R}$,
$$g(x - h) = g(x) - h g'(x) + h^2 \int_0^1 (1 - \theta) g''(x - \theta h) \, \mathrm{d}\theta.$$ -/
theorem taylor_shift_integral_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g) (x h : ℝ) :
    g (x - h) = g x - h * deriv g x +
      h ^ 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * deriv (deriv g) (x - θ * h) := by
  have hg1 : ContDiff ℝ (1 : ℕ) (deriv g) := contDiff_deriv_one (m := 1) hg
  have hg2_cont : Continuous (deriv (deriv g)) := (contDiff_deriv_one (m := 0) hg1).continuous
  let F : ℝ → ℝ := fun θ ↦ g (x - θ * h) - (1 - θ) * (h * deriv g (x - θ * h))
  have hF_deriv : ∀ θ : ℝ,
      HasDerivAt F (h ^ 2 * ((1 - θ) * deriv (deriv g) (x - θ * h))) θ := by
    intro θ
    have hu : HasDerivAt (fun t : ℝ ↦ x - t * h) (-h) θ := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * h) (1 * h) θ := (hasDerivAt_id θ).mul_const h
      simpa using hmul.const_sub x
    have hd1 : HasDerivAt (fun t ↦ g (x - t * h)) (deriv g (x - θ * h) * (-h)) θ :=
      ((hg.differentiable (by norm_num) (x - θ * h)).hasDerivAt).comp θ hu
    have hd2 : HasDerivAt (fun t ↦ deriv g (x - t * h))
        (deriv (deriv g) (x - θ * h) * (-h)) θ := by
      simpa [Function.comp_def] using
        ((hg1.differentiable one_ne_zero (x - θ * h)).hasDerivAt).comp θ hu
    have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (1 : ℝ)
    have hprod := h1m.mul (hd2.const_mul h)
    convert hd1.sub hprod using 1
    ring
  have hcont : Continuous (fun θ : ℝ ↦ h ^ 2 * ((1 - θ) * deriv (deriv g) (x - θ * h))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hg2_cont.comp (continuous_const.sub (continuous_id.mul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun θ _ ↦ hF_deriv θ) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [F, one_mul, zero_mul, sub_zero, sub_self] at hftc
  linarith

/-! ### Lie semi-discrete step and integral Taylor remainder definitions -/

/-- One semi-discrete Lie fractional step in the quasi-neutral limit:
$f^*(x, v) = f^n(x - v \Delta t, v)$, $f^{n+1}(x, v) = f^*(x, v - \partial_x \phi(x) \Delta t)$,
and $\partial_x(\rho^* \partial_x \phi) = \partial_{xx} S^n$. -/
def IsLieSemiDiscreteStep (vMin vMax dt : ℝ) (fN fStar fNext : ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ) : Prop :=
  (∀ x v, fStar x v = exactHfFlow dt fN x v) ∧
  (∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v) ∧
  IsQuasiNeutralLimRPE (vpDensitySlice fStar vMin vMax)
    (vpMomentumTensorSlice fN vMin vMax) phi

theorem isLieSemiDiscreteStep_def (vMin vMax dt : ℝ) (fN fStar fNext : ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ) :
    IsLieSemiDiscreteStep vMin vMax dt fN fStar fNext phi =
      ((∀ x v, fStar x v = exactHfFlow dt fN x v) ∧
      (∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v) ∧
      IsQuasiNeutralLimRPE (vpDensitySlice fStar vMin vMax)
        (vpMomentumTensorSlice fN vMin vMax) phi) := by
  rfl

@[simp, grind =]
theorem isLieSemiDiscreteStep_iff (vMin vMax dt : ℝ) (fN fStar fNext : ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ) :
    IsLieSemiDiscreteStep vMin vMax dt fN fStar fNext phi ↔
      (∀ x v, fStar x v = exactHfFlow dt fN x v) ∧
      (∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v) ∧
      IsQuasiNeutralLimRPE (vpDensitySlice fStar vMin vMax)
        (vpMomentumTensorSlice fN vMin vMax) phi := by
  rfl

/-- Normalized second-order integral Taylor remainder in the spatial transport substep:
$\int_0^1 (1 - \theta) \, \partial_{xx} f^n(x - \theta v \Delta t, v) \, \mathrm{d}\theta$. -/
def lieRemainderX (dt : ℝ) (fN : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (1 - θ) * deriv (deriv (fun y ↦ fN y v)) (x - θ * (v * dt))

theorem lieRemainderX_def (dt : ℝ) (fN : ℝ → ℝ → ℝ) :
    lieRemainderX dt fN = fun x v ↦
      ∫ θ in (0 : ℝ)..1, (1 - θ) * deriv (deriv (fun y ↦ fN y v)) (x - θ * (v * dt)) := by
  rfl

@[simp, grind =]
theorem lieRemainderX_apply (dt : ℝ) (fN : ℝ → ℝ → ℝ) (x v : ℝ) :
    lieRemainderX dt fN x v =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * deriv (deriv (fun y ↦ fN y v)) (x - θ * (v * dt)) := by
  rfl

/-- Normalized second-order integral Taylor remainder in the electric-field velocity substep:
$\int_0^1 (1 - \theta) \, \partial_{vv} f^*(x, v - \theta \partial_x\phi(x) \Delta t) \,
\mathrm{d}\theta$. -/
def lieRemainderV (dt : ℝ) (dphiX : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (1 - θ) * deriv (deriv (fun w ↦ fStar x w)) (v - θ * (dphiX x * dt))

theorem lieRemainderV_def (dt : ℝ) (dphiX : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ) :
    lieRemainderV dt dphiX fStar = fun x v ↦
      ∫ θ in (0 : ℝ)..1,
        (1 - θ) * deriv (deriv (fun w ↦ fStar x w)) (v - θ * (dphiX x * dt)) := by
  rfl

@[simp, grind =]
theorem lieRemainderV_apply (dt : ℝ) (dphiX : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ) (x v : ℝ) :
    lieRemainderV dt dphiX fStar x v =
      ∫ θ in (0 : ℝ)..1,
        (1 - θ) * deriv (deriv (fun w ↦ fStar x w)) (v - θ * (dphiX x * dt)) := by
  rfl

/-- Combined $O(\Delta t^2)$ density remainder in one semi-discrete Lie splitting step:
$\int_{v_{\min}}^{v_{\max}} v^2 R_x(x, v)\,\mathrm{d}v +
(\partial_x\phi(x))^2 \int_{v_{\min}}^{v_{\max}} R_v(x, v)\,\mathrm{d}v$. -/
def lieDensityRem (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ) (fN fStar : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v) +
  (dphiX x) ^ 2 * ∫ v in vMin..vMax, lieRemainderV dt dphiX fStar x v

theorem lieDensityRem_def (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ) (fN fStar : ℝ → ℝ → ℝ) :
    lieDensityRem dt vMin vMax dphiX fN fStar = fun x ↦
      (∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v) +
      (dphiX x) ^ 2 * ∫ v in vMin..vMax, lieRemainderV dt dphiX fStar x v := by
  rfl

@[simp, grind =]
theorem lieDensityRem_apply (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ) (fN fStar : ℝ → ℝ → ℝ) (x : ℝ) :
    lieDensityRem dt vMin vMax dphiX fN fStar x =
      (∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v) +
      (dphiX x) ^ 2 * ∫ v in vMin..vMax, lieRemainderV dt dphiX fStar x v := by
  rfl

/-- Combined $O(\Delta t^2)$ momentum-gradient remainder in one semi-discrete Lie splitting step:
$\partial_x \int_{v_{\min}}^{v_{\max}} v^3 R_x(x, v)\,\mathrm{d}v +
\partial_x[(\partial_x\phi(x))^2 \int_{v_{\min}}^{v_{\max}} v R_v(x, v)\,\mathrm{d}v]$. -/
def lieMomentumGradRem (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ) (fN fStar : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) x +
  deriv (fun y ↦ (dphiX y) ^ 2 * ∫ v in vMin..vMax, v * lieRemainderV dt dphiX fStar y v) x

theorem lieMomentumGradRem_def (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ) (fN fStar : ℝ → ℝ → ℝ) :
    lieMomentumGradRem dt vMin vMax dphiX fN fStar = fun x ↦
      deriv (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) x +
      deriv (fun y ↦ (dphiX y) ^ 2 *
        ∫ v in vMin..vMax, v * lieRemainderV dt dphiX fStar y v) x := by
  rfl

@[simp, grind =]
theorem lieMomentumGradRem_apply (dt vMin vMax : ℝ) (dphiX : ℝ → ℝ)
    (fN fStar : ℝ → ℝ → ℝ) (x : ℝ) :
    lieMomentumGradRem dt vMin vMax dphiX fN fStar x =
      deriv (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) x +
      deriv (fun y ↦ (dphiX y) ^ 2 *
        ∫ v in vMin..vMax, v * lieRemainderV dt dphiX fStar y v) x := by
  rfl

section RemainderRegularity

private lemma contDiff_lieRemainderX {fN : ℝ → ℝ → ℝ} {m : ℕ} (dt : ℝ)
    (hfN : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ lieRemainderX dt fN p.1 p.2) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun y ↦ fN y p.2)) p.1
  have hH : ContDiff ℝ (m : ℕ∞) H := contDiff_uncurry_dxx hfN
  let G : (ℝ × ℝ) × ℝ → ℝ :=
    fun q ↦ (1 - q.2) * H (q.1.1 - q.2 * (q.1.2 * dt), q.1.2)
  have hG : ContDiff ℝ (m : ℕ∞) G :=
    (contDiff_const.sub contDiff_snd).mul
      (hH.comp ((contDiff_fst.fst.sub
        (contDiff_snd.mul (contDiff_fst.snd.mul contDiff_const))).prodMk contDiff_fst.snd))
  simpa [G, H, lieRemainderX_apply] using hG.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)

private lemma contDiff_lieRemainderV {fStar : ℝ → ℝ → ℝ} {dphiX : ℝ → ℝ} {m : ℕ} (dt : ℝ)
    (hfStar : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2))
    (hdphi : ContDiff ℝ (m : ℕ) dphiX) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ lieRemainderV dt dphiX fStar p.1 p.2) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun w ↦ fStar p.1 w)) p.2
  have hH : ContDiff ℝ (m : ℕ∞) H := contDiff_uncurry_dvv hfStar
  let G : (ℝ × ℝ) × ℝ → ℝ :=
    fun q ↦ (1 - q.2) * H (q.1.1, q.1.2 - q.2 * (dphiX q.1.1 * dt))
  have hG : ContDiff ℝ (m : ℕ∞) G :=
    (contDiff_const.sub contDiff_snd).mul
      (hH.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.sub
        (contDiff_snd.mul ((hdphi.comp contDiff_fst.fst).mul contDiff_const)))))
  simpa [G, H, lieRemainderV_apply] using hG.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)

private lemma continuous_lieDensityRem {dt vMin vMax : ℝ} {dphiX : ℝ → ℝ}
    {fN fStar : ℝ → ℝ → ℝ}
    (hfN : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hfStar : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2))
    (hdphi : Continuous dphiX) :
    Continuous (lieDensityRem dt vMin vMax dphiX fN fStar) := by
  have hRx : ContDiff ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦ p.2 ^ 2 * lieRemainderX dt fN p.1 p.2) :=
    (contDiff_snd.pow 2).mul (contDiff_lieRemainderX (m := 0) dt hfN)
  have hRv : ContDiff ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦ lieRemainderV dt dphiX fStar p.1 p.2) :=
    contDiff_lieRemainderV (m := 0) dt hfStar (contDiff_zero.mpr hdphi)
  have h1 : Continuous (fun x ↦ ∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v) :=
    (hRx.parametric_intervalIntegral (a := vMin) (b := vMax)).continuous
  have h2 : Continuous (fun x ↦ ∫ v in vMin..vMax, lieRemainderV dt dphiX fStar x v) :=
    (hRv.parametric_intervalIntegral (a := vMin) (b := vMax)).continuous
  have heq : lieDensityRem dt vMin vMax dphiX fN fStar =
      fun x ↦ (∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v) +
        (dphiX x) ^ 2 * ∫ v in vMin..vMax, lieRemainderV dt dphiX fStar x v :=
    lieDensityRem_def dt vMin vMax dphiX fN fStar
  rw [heq]
  exact h1.add ((hdphi.pow 2).mul h2)

private lemma contDiff_lieMomentumRemX {dt vMin vMax : ℝ} {fN : ℝ → ℝ → ℝ}
    (hfN : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2)) :
    ContDiff ℝ (1 : ℕ) (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) := by
  have hRx : ContDiff ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ p.2 ^ 3 * lieRemainderX dt fN p.1 p.2) :=
    (contDiff_snd.pow 3).mul (contDiff_lieRemainderX (m := 1) dt hfN)
  exact hRx.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma contDiff_lieMomentumRemV {dt vMin vMax : ℝ} {dphiX : ℝ → ℝ}
    {fStar : ℝ → ℝ → ℝ}
    (hfStar : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2))
    (hdphi : ContDiff ℝ (1 : ℕ) dphiX) :
    ContDiff ℝ (1 : ℕ)
      (fun y ↦ (dphiX y) ^ 2 * ∫ v in vMin..vMax, v * lieRemainderV dt dphiX fStar y v) := by
  have hRv : ContDiff ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ p.2 * lieRemainderV dt dphiX fStar p.1 p.2) :=
    contDiff_snd.mul (contDiff_lieRemainderV (m := 1) dt hfStar hdphi)
  exact (hdphi.pow 2).mul (hRv.parametric_intervalIntegral (a := vMin) (b := vMax))

private lemma continuous_lieMomentumGradRem {dt vMin vMax : ℝ} {dphiX : ℝ → ℝ}
    {fN fStar : ℝ → ℝ → ℝ}
    (hfN : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hfStar : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2))
    (hdphi : ContDiff ℝ (1 : ℕ) dphiX) :
    Continuous (lieMomentumGradRem dt vMin vMax dphiX fN fStar) := by
  have h1 : Continuous (deriv (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v)) :=
    (contDiff_deriv_one (m := 0) (contDiff_lieMomentumRemX hfN)).continuous
  have h2 : Continuous (deriv (fun y ↦ (dphiX y) ^ 2 *
      ∫ v in vMin..vMax, v * lieRemainderV dt dphiX fStar y v)) :=
    (contDiff_deriv_one (m := 0) (contDiff_lieMomentumRemV hfStar hdphi)).continuous
  rw [lieMomentumGradRem_def]
  exact h1.add h2

end RemainderRegularity

/-! ### Exact one-step density and momentum-gradient identities -/

/-- Exact density expansion for the spatial advection substep $f^*(x, v) = f^n(x - v \Delta t, v)$:
$\rho^*(x) = \rho^n(x) - \Delta t \, \partial_x(\rho u)^n(x) +
\Delta t^2 \int_{v_{\min}}^{v_{\max}} v^2 R_x(x, v) \, \mathrm{d}v$. -/
theorem lieSemiDiscrete_density_star_eq {vMin vMax dt : ℝ} {fN fStar : ℝ → ℝ → ℝ}
    (hfN : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hstar : ∀ x v, fStar x v = exactHfFlow dt fN x v) (x : ℝ) :
    vpDensitySlice fStar vMin vMax x =
      vpDensitySlice fN vMin vMax x - dt * deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * ∫ v in vMin..vMax, v ^ 2 * lieRemainderX dt fN x v := by
  have hpt : ∀ v : ℝ, fStar x v =
      (fN x v - dt * (v * deriv (fun y ↦ fN y v) x)) +
        dt ^ 2 * (v ^ 2 * lieRemainderX dt fN x v) := by
    intro v
    rw [hstar x v, exactHfFlow_apply]
    have ht := taylor_shift_integral_remainder (contDiff_slice_x hfN v) x (v * dt)
    rw [← lieRemainderX_apply] at ht
    rw [ht]
    ring
  have hi1 : IntervalIntegrable (fun v ↦ fN x v) volume vMin vMax :=
    (contDiff_slice_v hfN x).continuous.intervalIntegrable vMin vMax
  have hi2 : IntervalIntegrable (fun v ↦ dt * (v * deriv (fun y ↦ fN y v) x)) volume vMin vMax :=
    (continuous_const.mul (continuous_id.mul
      ((contDiff_uncurry_dx (m := 1) hfN).continuous.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable vMin vMax
  have hi3 : IntervalIntegrable (fun v ↦ dt ^ 2 * (v ^ 2 * lieRemainderX dt fN x v))
      volume vMin vMax :=
    (continuous_const.mul ((continuous_id.pow 2).mul
      ((contDiff_lieRemainderX (m := 0) dt hfN).continuous.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable vMin vMax
  rw [vpDensitySlice_apply, show (fun v ↦ fStar x v) = fun v ↦
      (fN x v - dt * (v * deriv (fun y ↦ fN y v) x)) +
        dt ^ 2 * (v ^ 2 * lieRemainderX dt fN x v) from funext hpt]
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← vpDensitySlice_apply, ← deriv_vpMomentumSlice_eq (hfN.of_le (by norm_num)) x]

/-- Exact density expansion for the frozen electric-field velocity substep
$f^{n+1}(x, v) = f^*(x, v - \partial_x\phi(x) \Delta t)$ under vanishing velocity boundary values:
$\rho^{n+1}(x) = \rho^*(x) +
\Delta t^2 (\partial_x\phi(x))^2 \int_{v_{\min}}^{v_{\max}} R_v(x, v) \, \mathrm{d}v$. -/
theorem lieSemiDiscrete_density_next_eq {vMin vMax dt : ℝ} {fStar fNext : ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ}
    (hfStar : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2))
    (hnext : ∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v)
    {x : ℝ} (hbc : fStar x vMin = 0 ∧ fStar x vMax = 0) :
    vpDensitySlice fNext vMin vMax x =
      vpDensitySlice fStar vMin vMax x +
        dt ^ 2 * ((deriv phi x) ^ 2 *
          ∫ v in vMin..vMax, lieRemainderV dt (deriv phi) fStar x v) := by
  have hg : ContDiff ℝ (2 : ℕ) (fun w ↦ fStar x w) := contDiff_slice_v hfStar x
  have hpt : ∀ v : ℝ, fNext x v =
      (fStar x v - (deriv phi x * dt) * deriv (fun w ↦ fStar x w) v) +
        (dt ^ 2 * (deriv phi x) ^ 2) * lieRemainderV dt (deriv phi) fStar x v := by
    intro v
    rw [hnext x v, exactHEFrozenFlow_apply]
    have ht := taylor_shift_integral_remainder hg v (deriv phi x * dt)
    rw [← lieRemainderV_apply] at ht
    rw [ht]
    ring
  have hdv_cont : Continuous (fun v ↦ deriv (fun w ↦ fStar x w) v) :=
    (contDiff_deriv_one (m := 1) hg).continuous
  have hRv_cont : Continuous (fun v ↦ lieRemainderV dt (deriv phi) fStar x v) := by
    have hdvv_cont : Continuous (deriv (deriv (fun w ↦ fStar x w))) :=
      (contDiff_deriv_one (m := 0) (contDiff_deriv_one (m := 1) hg)).continuous
    let G : ℝ × ℝ → ℝ :=
      fun q ↦ (1 - q.2) * deriv (deriv (fun w ↦ fStar x w)) (q.1 - q.2 * (deriv phi x * dt))
    have hG : ContDiff ℝ (0 : ℕ∞) G := contDiff_zero.mpr
      ((continuous_const.sub continuous_snd).mul
        (hdvv_cont.comp (continuous_fst.sub (continuous_snd.mul continuous_const))))
    simpa [G, lieRemainderV_apply] using
      (hG.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)).continuous
  have hi1 : IntervalIntegrable (fun v ↦ fStar x v) volume vMin vMax :=
    hg.continuous.intervalIntegrable vMin vMax
  have hi2 : IntervalIntegrable
      (fun v ↦ (deriv phi x * dt) * deriv (fun w ↦ fStar x w) v) volume vMin vMax :=
    (continuous_const.mul hdv_cont).intervalIntegrable vMin vMax
  have hi3 : IntervalIntegrable
      (fun v ↦ (dt ^ 2 * (deriv phi x) ^ 2) * lieRemainderV dt (deriv phi) fStar x v)
      volume vMin vMax :=
    (continuous_const.mul hRv_cont).intervalIntegrable vMin vMax
  have hdv_zero : ∫ v in vMin..vMax, deriv (fun w ↦ fStar x w) v = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ ↦ (hg.differentiable (by norm_num) v).hasDerivAt)
      (hdv_cont.intervalIntegrable vMin vMax), hbc.1, hbc.2, sub_self]
  rw [vpDensitySlice_apply, show (fun v ↦ fNext x v) = fun v ↦
      (fStar x v - (deriv phi x * dt) * deriv (fun w ↦ fStar x w) v) +
        (dt ^ 2 * (deriv phi x) ^ 2) * lieRemainderV dt (deriv phi) fStar x v from funext hpt]
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hdv_zero, mul_zero, sub_zero, ← vpDensitySlice_apply]
  ring

/-- Combined one-step density identity for the semi-discrete Lie splitting scheme:
$\rho^{n+1}(x) - \rho^n(x) = -\Delta t \, \partial_x(\rho u)^n(x) +
\Delta t^2 \, \mathrm{lieDensityRem}(x)$. -/
theorem lieSemiDiscrete_density_step_eq {vMin vMax dt : ℝ} {fN fStar fNext : ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ}
    (hfN : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hstar : ∀ x v, fStar x v = exactHfFlow dt fN x v)
    (hnext : ∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v)
    {x : ℝ} (hbc : fStar x vMin = 0 ∧ fStar x vMax = 0) :
    vpDensitySlice fNext vMin vMax x - vpDensitySlice fN vMin vMax x =
      -dt * deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieDensityRem dt vMin vMax (deriv phi) fN fStar x := by
  have hfStar : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ fStar p.1 p.2) = fun p ↦ exactHfFlow dt fN p.1 p.2 := by
      ext p; exact hstar p.1 p.2
    rw [heq]
    exact contDiff_exactHfFlow dt hfN
  have h1 := lieSemiDiscrete_density_star_eq (vMin := vMin) (vMax := vMax) hfN hstar x
  have h2 := lieSemiDiscrete_density_next_eq (vMin := vMin) (vMax := vMax) hfStar hnext hbc
  rw [lieDensityRem_apply]
  linarith

/-- Exact momentum-gradient expansion for the spatial advection substep
$f^*(x, v) = f^n(x - v \Delta t, v)$:
$\partial_x(\rho u)^*(x) = \partial_x(\rho u)^n(x) - \Delta t \, \partial_{xx} S^n(x) +
\Delta t^2 \partial_x \int_{v_{\min}}^{v_{\max}} v^3 R_x(x, v) \, \mathrm{d}v$. -/
theorem lieSemiDiscrete_momentumGrad_star_eq {vMin vMax dt : ℝ} {fN fStar : ℝ → ℝ → ℝ}
    (hfN : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hstar : ∀ x v, fStar x v = exactHfFlow dt fN x v) (x : ℝ) :
    deriv (vpMomentumSlice fStar vMin vMax) x =
      deriv (vpMomentumSlice fN vMin vMax) x -
        dt * deriv (deriv (vpMomentumTensorSlice fN vMin vMax)) x +
        dt ^ 2 * deriv (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) x := by
  have hfN2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2) := hfN.of_le (by norm_num)
  have hfN1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fN p.1 p.2) := hfN.of_le (by norm_num)
  have hmom_eq : vpMomentumSlice fStar vMin vMax = fun y ↦
      (vpMomentumSlice fN vMin vMax y - dt * deriv (vpMomentumTensorSlice fN vMin vMax) y) +
        dt ^ 2 * ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v := by
    ext y
    have hpt : ∀ v : ℝ, v * fStar y v =
        (v * fN y v - dt * (v ^ 2 * deriv (fun z ↦ fN z v) y)) +
          dt ^ 2 * (v ^ 3 * lieRemainderX dt fN y v) := by
      intro v
      rw [hstar y v, exactHfFlow_apply]
      have ht := taylor_shift_integral_remainder (contDiff_slice_x hfN2 v) y (v * dt)
      rw [← lieRemainderX_apply] at ht
      rw [ht]
      ring
    have hi1 : IntervalIntegrable (fun v ↦ v * fN y v) volume vMin vMax :=
      (continuous_id.mul (contDiff_slice_v hfN2 y).continuous).intervalIntegrable vMin vMax
    have hi2 : IntervalIntegrable
        (fun v ↦ dt * (v ^ 2 * deriv (fun z ↦ fN z v) y)) volume vMin vMax :=
      (continuous_const.mul ((continuous_id.pow 2).mul
        ((contDiff_uncurry_dx (m := 1) hfN2).continuous.comp
          (continuous_const.prodMk continuous_id)))).intervalIntegrable vMin vMax
    have hi3 : IntervalIntegrable
        (fun v ↦ dt ^ 2 * (v ^ 3 * lieRemainderX dt fN y v)) volume vMin vMax :=
      (continuous_const.mul ((continuous_id.pow 3).mul
        ((contDiff_lieRemainderX (m := 0) dt hfN2).continuous.comp
          (continuous_const.prodMk continuous_id)))).intervalIntegrable vMin vMax
    rw [vpMomentumSlice_apply, show (fun v ↦ v * fStar y v) = fun v ↦
        (v * fN y v - dt * (v ^ 2 * deriv (fun z ↦ fN z v) y)) +
          dt ^ 2 * (v ^ 3 * lieRemainderX dt fN y v) from funext hpt]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← vpMomentumSlice_apply, ← deriv_vpMomentumTensorSlice_eq hfN1 y]
  have hd_mom : DifferentiableAt ℝ (vpMomentumSlice fN vMin vMax) x := by
    have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hfN 1
    simpa only [vpMomentumSlice_def, pow_one] using hcd.differentiable (by norm_num) x
  have hd_dS : DifferentiableAt ℝ (deriv (vpMomentumTensorSlice fN vMin vMax)) x := by
    have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hfN 2
    have hcd' : ContDiff ℝ (2 : ℕ) (deriv (vpMomentumTensorSlice fN vMin vMax)) := by
      simpa only [vpMomentumTensorSlice_def] using contDiff_deriv_one (m := 2) hcd
    exact hcd'.differentiable (by norm_num) x
  have hd_rem : DifferentiableAt ℝ
      (fun y ↦ ∫ v in vMin..vMax, v ^ 3 * lieRemainderX dt fN y v) x :=
    (contDiff_lieMomentumRemX hfN).differentiable one_ne_zero x
  rw [hmom_eq]
  exact ((hd_mom.hasDerivAt.sub (hd_dS.hasDerivAt.const_mul dt)).add
    (hd_rem.hasDerivAt.const_mul (dt ^ 2))).deriv

/-- Exact one-step momentum-gradient identity for the semi-discrete Lie splitting scheme:
cancellation of $-\Delta t \, \partial_{xx} S^n$ against $+\Delta t \, \partial_x(\rho^* \partial_x
\phi)$ via the quasi-neutral reformulated Poisson equation leaves a pure $O(\Delta t^2)$ remainder:
$\partial_x(\rho u)^{n+1}(x) = \partial_x(\rho u)^n(x) +
\Delta t^2 \, \mathrm{lieMomentumGradRem}(x)$. -/
theorem lieSemiDiscrete_momentumGrad_next_eq {vMin vMax dt : ℝ} {fN fStar fNext : ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ}
    (hfN : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hphi : ContDiff ℝ (2 : ℕ) phi)
    (hbc : ∀ y, fStar y vMin = 0 ∧ fStar y vMax = 0)
    (hstep : IsLieSemiDiscreteStep vMin vMax dt fN fStar fNext phi) (x : ℝ) :
    deriv (vpMomentumSlice fNext vMin vMax) x =
      deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar x := by
  have hfStar : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ fStar p.1 p.2) = fun p ↦ exactHfFlow dt fN p.1 p.2 := by
      ext p; exact hstep.1 p.1 p.2
    rw [heq]
    exact contDiff_exactHfFlow dt hfN
  have hfStar2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2) := hfStar.of_le (by norm_num)
  have hdphi_cd : ContDiff ℝ (1 : ℕ) (deriv phi) := contDiff_deriv_one (m := 1) hphi
  have hmom_next : vpMomentumSlice fNext vMin vMax = fun y ↦
      (vpMomentumSlice fStar vMin vMax y +
        dt * (vpDensitySlice fStar vMin vMax y * deriv phi y)) +
        dt ^ 2 * ((deriv phi y) ^ 2 *
          ∫ v in vMin..vMax, v * lieRemainderV dt (deriv phi) fStar y v) := by
    ext y
    have hgy : ContDiff ℝ (2 : ℕ) (fun w ↦ fStar y w) := contDiff_slice_v hfStar2 y
    have hpt : ∀ v : ℝ, v * fNext y v =
        (v * fStar y v - (deriv phi y * dt) * (v * deriv (fun w ↦ fStar y w) v)) +
          (dt ^ 2 * (deriv phi y) ^ 2) * (v * lieRemainderV dt (deriv phi) fStar y v) := by
      intro v
      rw [hstep.2.1 y v, exactHEFrozenFlow_apply]
      have ht := taylor_shift_integral_remainder hgy v (deriv phi y * dt)
      rw [← lieRemainderV_apply] at ht
      rw [ht]
      ring
    have hdv_cont : Continuous (fun v ↦ deriv (fun w ↦ fStar y w) v) :=
      (contDiff_deriv_one (m := 1) hgy).continuous
    have hi1 : IntervalIntegrable (fun v ↦ v * fStar y v) volume vMin vMax :=
      (continuous_id.mul hgy.continuous).intervalIntegrable vMin vMax
    have hi2 : IntervalIntegrable
        (fun v ↦ (deriv phi y * dt) * (v * deriv (fun w ↦ fStar y w) v)) volume vMin vMax :=
      (continuous_const.mul (continuous_id.mul hdv_cont)).intervalIntegrable vMin vMax
    have hi3 : IntervalIntegrable
        (fun v ↦ (dt ^ 2 * (deriv phi y) ^ 2) * (v * lieRemainderV dt (deriv phi) fStar y v))
        volume vMin vMax :=
      (continuous_const.mul (continuous_id.mul
        ((contDiff_lieRemainderV (m := 0) dt hfStar2 (hdphi_cd.of_le (by norm_num))).continuous.comp
          (continuous_const.prodMk continuous_id)))).intervalIntegrable vMin vMax
    have hibp : ∫ v in vMin..vMax, v * deriv (fun w ↦ fStar y w) v =
        -vpDensitySlice fStar vMin vMax y := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := vMin) (b := vMax)
        (u := fun v ↦ v) (u' := fun _ ↦ 1) (v := fun v ↦ fStar y v)
        (v' := fun v ↦ deriv (fun w ↦ fStar y w) v)
        (fun v _ ↦ hasDerivAt_id v)
        (fun v _ ↦ (hgy.differentiable (by norm_num) v).hasDerivAt)
        continuousOn_const.intervalIntegrable (hdv_cont.intervalIntegrable vMin vMax)
      simp only [one_mul, (hbc y).1, (hbc y).2, mul_zero, sub_self, zero_sub] at h
      rw [h, vpDensitySlice_apply]
    rw [vpMomentumSlice_apply, show (fun v ↦ v * fNext y v) = fun v ↦
        (v * fStar y v - (deriv phi y * dt) * (v * deriv (fun w ↦ fStar y w) v)) +
          (dt ^ 2 * (deriv phi y) ^ 2) * (v * lieRemainderV dt (deriv phi) fStar y v) from
        funext hpt]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp, ← vpMomentumSlice_apply]
    ring
  have hd_momStar : DifferentiableAt ℝ (vpMomentumSlice fStar vMin vMax) x := by
    have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hfStar 1
    simpa only [vpMomentumSlice_def, pow_one] using hcd.differentiable (by norm_num) x
  have hd_flux : DifferentiableAt ℝ (fun y ↦ vpDensitySlice fStar vMin vMax y * deriv phi y) x :=
    (hstep.2.2 x).2.1
  have hd_remV : DifferentiableAt ℝ
      (fun y ↦ (deriv phi y) ^ 2 *
        ∫ v in vMin..vMax, v * lieRemainderV dt (deriv phi) fStar y v) x :=
    (contDiff_lieMomentumRemV hfStar hdphi_cd).differentiable one_ne_zero x
  have hderiv_next : deriv (vpMomentumSlice fNext vMin vMax) x =
      deriv (vpMomentumSlice fStar vMin vMax) x +
        dt * deriv (fun y ↦ vpDensitySlice fStar vMin vMax y * deriv phi y) x +
        dt ^ 2 * deriv (fun y ↦ (deriv phi y) ^ 2 *
          ∫ v in vMin..vMax, v * lieRemainderV dt (deriv phi) fStar y v) x := by
    rw [hmom_next]
    exact ((hd_momStar.hasDerivAt.add (hd_flux.hasDerivAt.const_mul dt)).add
      (hd_remV.hasDerivAt.const_mul (dt ^ 2))).deriv
  have hstar_eq := lieSemiDiscrete_momentumGrad_star_eq (vMin := vMin) (vMax := vMax) hfN hstep.1 x
  have hrpe := (hstep.2.2 x).2.2.2
  rw [hderiv_next, hstar_eq, hrpe, lieMomentumGradRem_apply]
  ring

/-! ### One-step $L^2(\Omega_x)$ norm inequalities and consistency error bound -/

/-- One-step spatial $L^2$ norm growth of the momentum gradient under semi-discrete Lie splitting:
$\|\partial_x(\rho u)^{n+1}\| \le \|\partial_x(\rho u)^n\| + c_n \Delta t^2$,
where $c_n = \|\mathrm{lieMomentumGradRem}\|$. -/
theorem lieSemiDiscrete_momentumGrad_norm_step {vMin vMax xL xR dt : ℝ}
    {fN fStar fNext : ℝ → ℝ → ℝ} {phi : ℝ → ℝ}
    (hx : xL ≤ xR)
    (hfN : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hphi : ContDiff ℝ (2 : ℕ) phi)
    (hbc : ∀ y, fStar y vMin = 0 ∧ fStar y vMax = 0)
    (hstep : IsLieSemiDiscreteStep vMin vMax dt fN fStar fNext phi) :
    spatialL2Norm xL xR (deriv (vpMomentumSlice fNext vMin vMax)) ≤
      spatialL2Norm xL xR (deriv (vpMomentumSlice fN vMin vMax)) +
        spatialL2Norm xL xR (lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar) * dt ^ 2 := by
  have hfStar : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ fStar p.1 p.2) = fun p ↦ exactHfFlow dt fN p.1 p.2 := by
      ext p; exact hstep.1 p.1 p.2
    rw [heq]
    exact contDiff_exactHfFlow dt hfN
  have heq : deriv (vpMomentumSlice fNext vMin vMax) = fun x ↦
      deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar x :=
    funext fun x ↦ lieSemiDiscrete_momentumGrad_next_eq hfN hphi hbc hstep x
  have hcont1 : Continuous (deriv (vpMomentumSlice fN vMin vMax)) := by
    have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hfN 1
    have hcd' : ContDiff ℝ (2 : ℕ) (deriv (vpMomentumSlice fN vMin vMax)) := by
      simpa only [vpMomentumSlice_def, pow_one] using contDiff_deriv_one (m := 2) hcd
    exact hcd'.continuous
  have hcont2 : Continuous (fun x ↦
      dt ^ 2 * lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar x) :=
    continuous_const.mul
      (continuous_lieMomentumGradRem hfN hfStar (contDiff_deriv_one (m := 1) hphi))
  rw [heq]
  calc
    spatialL2Norm xL xR (fun x ↦ deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar x)
        ≤ spatialL2Norm xL xR (deriv (vpMomentumSlice fN vMin vMax)) +
            spatialL2Norm xL xR (fun x ↦
              dt ^ 2 * lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar x) :=
          spatialL2Norm_add_le_of_continuous hx hcont1 hcont2
    _ = spatialL2Norm xL xR (deriv (vpMomentumSlice fN vMin vMax)) +
          spatialL2Norm xL xR (lieMomentumGradRem dt vMin vMax (deriv phi) fN fStar) * dt ^ 2 := by
          rw [spatialL2Norm_const_mul, abs_of_nonneg (sq_nonneg dt), mul_comm (dt ^ 2)]

/-- One-step spatial $L^2$ norm bound on the density increment under semi-discrete Lie splitting:
$\|\rho^{n+1} - \rho^n\| \le \Delta t \|\partial_x(\rho u)^n\| + \bar{c}_n \Delta t^2$,
where $\bar{c}_n = \|\mathrm{lieDensityRem}\|$. -/
theorem lieSemiDiscrete_density_diff_norm_step {vMin vMax xL xR dt : ℝ}
    {fN fStar fNext : ℝ → ℝ → ℝ} {phi : ℝ → ℝ}
    (hx : xL ≤ xR) (hdt : 0 ≤ dt)
    (hfN : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fN p.1 p.2))
    (hphi : ContDiff ℝ (1 : ℕ) phi)
    (hstar : ∀ x v, fStar x v = exactHfFlow dt fN x v)
    (hnext : ∀ x v, fNext x v = exactHEFrozenFlow (deriv phi) dt fStar x v)
    (hbc : ∀ x, fStar x vMin = 0 ∧ fStar x vMax = 0) :
    spatialL2Norm xL xR (fun x ↦ vpDensitySlice fNext vMin vMax x - vpDensitySlice fN vMin vMax x) ≤
      dt * spatialL2Norm xL xR (deriv (vpMomentumSlice fN vMin vMax)) +
        spatialL2Norm xL xR (lieDensityRem dt vMin vMax (deriv phi) fN fStar) * dt ^ 2 := by
  have hfStar : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ fStar p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ fStar p.1 p.2) = fun p ↦ exactHfFlow dt fN p.1 p.2 := by
      ext p; exact hstar p.1 p.2
    rw [heq]
    exact contDiff_exactHfFlow dt hfN
  have heq : (fun x ↦ vpDensitySlice fNext vMin vMax x - vpDensitySlice fN vMin vMax x) =
      fun x ↦ (-dt) * deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieDensityRem dt vMin vMax (deriv phi) fN fStar x :=
    funext fun x ↦ lieSemiDiscrete_density_step_eq hfN hstar hnext (hbc x)
  have hcont1 : Continuous (fun x ↦ (-dt) * deriv (vpMomentumSlice fN vMin vMax) x) := by
    have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hfN 1
    have hcd' : ContDiff ℝ (1 : ℕ) (deriv (vpMomentumSlice fN vMin vMax)) := by
      simpa only [vpMomentumSlice_def, pow_one] using contDiff_deriv_one (m := 1) hcd
    exact continuous_const.mul hcd'.continuous
  have hcont2 : Continuous (fun x ↦ dt ^ 2 * lieDensityRem dt vMin vMax (deriv phi) fN fStar x) :=
    continuous_const.mul (continuous_lieDensityRem hfN hfStar
      (contDiff_deriv_one (m := 0) hphi).continuous)
  rw [heq]
  calc
    spatialL2Norm xL xR (fun x ↦ (-dt) * deriv (vpMomentumSlice fN vMin vMax) x +
        dt ^ 2 * lieDensityRem dt vMin vMax (deriv phi) fN fStar x)
        ≤ spatialL2Norm xL xR (fun x ↦ (-dt) * deriv (vpMomentumSlice fN vMin vMax) x) +
            spatialL2Norm xL xR (fun x ↦
              dt ^ 2 * lieDensityRem dt vMin vMax (deriv phi) fN fStar x) :=
          spatialL2Norm_add_le_of_continuous hx hcont1 hcont2
    _ = dt * spatialL2Norm xL xR (deriv (vpMomentumSlice fN vMin vMax)) +
          spatialL2Norm xL xR (lieDensityRem dt vMin vMax (deriv phi) fN fStar) * dt ^ 2 := by
          rw [spatialL2Norm_const_mul, spatialL2Norm_const_mul, abs_neg, abs_of_nonneg hdt,
            abs_of_nonneg (sq_nonneg dt), mul_comm (dt ^ 2)]

/-- First-order consistency error bound for the semi-discrete Lie splitting scheme in the
quasi-neutral limit: starting from well-prepared initial data ($\rho^0 = 1$,
$\partial_x(\rho u)^0 = 0$) and evolving for $N$ steps of size $\Delta t \ge 0$ to finite time
$T = N \Delta t$, with uniform $L^2(\Omega_x)$ remainder bounds `cMax` and `cBarMax`, we obtain
$$\|\rho^N - 1\|_{L^2(\Omega_x)} \le (C_1 + C_2) \, \Delta t, \qquad
  \|\partial_x(\rho u)^N\|_{L^2(\Omega_x)} \le C_2 \, \Delta t,$$
with explicit $\Delta t$- and $N$-independent constants $C_1 = T \bar{c}_{\max}$ and
$C_2 = (T + T^2 / 2) c_{\max}$. -/
theorem lieSemiDiscrete_consistency_error {vMin vMax xL xR dt T cMax cBarMax : ℝ} {N : ℕ}
    {f fStar : ℕ → ℝ → ℝ → ℝ} {phi : ℕ → ℝ → ℝ}
    (hx : xL ≤ xR) (hdt : 0 ≤ dt) (hT : (N : ℝ) * dt = T)
    (hf : ∀ n < N, ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ f n p.1 p.2))
    (hphi : ∀ n < N, ContDiff ℝ (2 : ℕ) (phi n))
    (hbc : ∀ n < N, ∀ x, fStar n x vMin = 0 ∧ fStar n x vMax = 0)
    (hstep : ∀ n < N, IsLieSemiDiscreteStep vMin vMax dt (f n) (fStar n) (f (n + 1)) (phi n))
    (hinit : IsQuasiNeutralWellPrepared vMin vMax (f 0))
    (hMomRem : ∀ n < N,
      spatialL2Norm xL xR (lieMomentumGradRem dt vMin vMax (deriv (phi n)) (f n) (fStar n)) ≤ cMax)
    (hDenRem : ∀ n < N,
      spatialL2Norm xL xR (lieDensityRem dt vMin vMax (deriv (phi n)) (f n) (fStar n)) ≤
        cBarMax) :
    spatialL2Norm xL xR (fun x ↦ vpDensitySlice (f N) vMin vMax x - 1) ≤
      (T * cBarMax + (T + T ^ 2 / 2) * cMax) * dt ∧
    spatialL2Norm xL xR (deriv (vpMomentumSlice (f N) vMin vMax)) ≤
      (T + T ^ 2 / 2) * cMax * dt := by
  obtain ⟨hinit_rho, hinit_mom⟩ := (isQuasiNeutralWellPrepared_iff vMin vMax (f 0)).mp hinit
  have hmom_le : ∀ k ≤ N,
      spatialL2Norm xL xR (deriv (vpMomentumSlice (f k) vMin vMax)) ≤
        (k : ℝ) * cMax * dt ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hzero : deriv (vpMomentumSlice (f 0) vMin vMax) = fun _ ↦ 0 := funext hinit_mom
      rw [hzero, spatialL2Norm_zero]
      simp
    | succ k ih =>
      intro hk
      have hkN : k < N := Nat.lt_of_succ_le hk
      have h1 := lieSemiDiscrete_momentumGrad_norm_step hx (hf k hkN) (hphi k hkN) (hbc k hkN)
        (hstep k hkN)
      have h2 := ih (Nat.le_of_lt hkN)
      have h3 : spatialL2Norm xL xR
          (lieMomentumGradRem dt vMin vMax (deriv (phi k)) (f k) (fStar k)) * dt ^ 2 ≤
          cMax * dt ^ 2 :=
        mul_le_mul_of_nonneg_right (hMomRem k hkN) (sq_nonneg dt)
      push_cast
      linarith
  have hrho_cont : ∀ k ≤ N, Continuous (vpDensitySlice (f k) vMin vMax) := by
    intro k hk
    cases k with
    | zero =>
      have h1 : vpDensitySlice (f 0) vMin vMax = fun _ ↦ 1 := funext hinit_rho
      rw [h1]
      exact continuous_const
    | succ m =>
      have hmN : m < N := Nat.lt_of_succ_le hk
      have hfStar_m : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ fStar m p.1 p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ fStar m p.1 p.2) = fun p ↦ exactHfFlow dt (f m) p.1 p.2 := by
          ext p; exact (hstep m hmN).1 p.1 p.2
        rw [heq]
        exact contDiff_exactHfFlow dt ((hf m hmN).of_le (by norm_num))
      have hf_next_m : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ f (m + 1) p.1 p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ f (m + 1) p.1 p.2) =
            fun p ↦ exactHEFrozenFlow (deriv (phi m)) dt (fStar m) p.1 p.2 := by
          ext p; exact (hstep m hmN).2.1 p.1 p.2
        rw [heq]
        exact contDiff_exactHEFrozenFlow dt hfStar_m (contDiff_deriv_one (m := 1) (hphi m hmN))
      have hcd := contDiff_vpMomentSlice (vMin := vMin) (vMax := vMax) hf_next_m 0
      simpa only [vpDensitySlice_def, pow_zero, one_mul] using hcd.continuous
  have hden_le : ∀ k ≤ N,
      spatialL2Norm xL xR (fun x ↦ vpDensitySlice (f k) vMin vMax x - 1) ≤
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * cMax * dt ^ 3 + (k : ℝ) * cBarMax * dt ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hzero : (fun x ↦ vpDensitySlice (f 0) vMin vMax x - 1) = fun _ ↦ 0 := by
        ext x; rw [hinit_rho x, sub_self]
      rw [hzero, spatialL2Norm_zero]
      simp
    | succ k ih =>
      intro hk
      have hkN : k < N := Nat.lt_of_succ_le hk
      have htri := spatialL2Norm_sub_le_of_continuous hx (h := fun _ ↦ (1 : ℝ))
        (hrho_cont (k + 1) hk) (hrho_cont k (Nat.le_of_lt hkN)) continuous_const
      have hstep_d := lieSemiDiscrete_density_diff_norm_step hx hdt
        ((hf k hkN).of_le (by norm_num)) ((hphi k hkN).of_le (by norm_num))
        (hstep k hkN).1 (hstep k hkN).2.1 (hbc k hkN)
      have hmom_k := mul_le_mul_of_nonneg_left (hmom_le k (Nat.le_of_lt hkN)) hdt
      have hrem_k := mul_le_mul_of_nonneg_right (hDenRem k hkN) (sq_nonneg dt)
      have hih := ih (Nat.le_of_lt hkN)
      have halg : dt * ((k : ℝ) * cMax * dt ^ 2) + cBarMax * dt ^ 2 +
          (((k : ℝ) * ((k : ℝ) - 1) / 2) * cMax * dt ^ 3 + (k : ℝ) * cBarMax * dt ^ 2) =
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * cMax * dt ^ 3 +
            ((k + 1 : ℕ) : ℝ) * cBarMax * dt ^ 2 := by
        push_cast
        ring
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hT0 : T = 0 := by simpa using hT.symm
    have h0_den : (fun x ↦ vpDensitySlice (f 0) vMin vMax x - 1) = fun _ ↦ 0 := by
      ext x; rw [hinit_rho x, sub_self]
    have h0_mom : deriv (vpMomentumSlice (f 0) vMin vMax) = fun _ ↦ 0 := funext hinit_mom
    rw [hT0, h0_den, h0_mom, spatialL2Norm_zero]
    simp
  · have hcMax : 0 ≤ cMax := (spatialL2Norm_nonneg _ _ _).trans (hMomRem 0 hNpos)
    have hTnn : 0 ≤ T := hT ▸ mul_nonneg (Nat.cast_nonneg N) hdt
    have hmomN := hmom_le N le_rfl
    have hdenN := hden_le N le_rfl
    have htri_le : ((N : ℝ) * ((N : ℝ) - 1) / 2) ≤ (N : ℝ) ^ 2 / 2 := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hdt3_nn : 0 ≤ cMax * dt ^ 3 := mul_nonneg hcMax (pow_nonneg hdt 3)
    have hden_step1 : ((N : ℝ) * ((N : ℝ) - 1) / 2) * cMax * dt ^ 3 ≤
        ((N : ℝ) ^ 2 / 2) * cMax * dt ^ 3 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right htri_le hdt3_nn
    have hNdt_mom : (N : ℝ) * cMax * dt ^ 2 = T * cMax * dt := by
      rw [← hT]; ring
    have hNdt_den1 : ((N : ℝ) ^ 2 / 2) * cMax * dt ^ 3 = (T ^ 2 / 2) * cMax * dt := by
      rw [← hT]; ring
    have hNdt_den2 : (N : ℝ) * cBarMax * dt ^ 2 = T * cBarMax * dt := by
      rw [← hT]; ring
    have hT_cMax_nn : 0 ≤ T * cMax * dt := mul_nonneg (mul_nonneg hTnn hcMax) hdt
    have hT2_cMax_nn : 0 ≤ (T ^ 2 / 2) * cMax * dt :=
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg T) (by norm_num)) hcMax) hdt
    refine ⟨?_, ?_⟩
    · calc
        spatialL2Norm xL xR (fun x ↦ vpDensitySlice (f N) vMin vMax x - 1)
            ≤ ((N : ℝ) ^ 2 / 2) * cMax * dt ^ 3 + (N : ℝ) * cBarMax * dt ^ 2 := by linarith
        _ = (T ^ 2 / 2) * cMax * dt + T * cBarMax * dt := by rw [hNdt_den1, hNdt_den2]
        _ ≤ (T + T ^ 2 / 2) * cMax * dt + T * cBarMax * dt := by linarith
        _ = (T * cBarMax + (T + T ^ 2 / 2) * cMax) * dt := by ring
    · calc
        spatialL2Norm xL xR (deriv (vpMomentumSlice (f N) vMin vMax))
            ≤ T * cMax * dt := by linarith
        _ ≤ (T + T ^ 2 / 2) * cMax * dt := by linarith

/-! ### Strang splitting first-order defect and inconsistency witness -/

/-- Exact first-order momentum-gradient defect introduced by the final spatial half-step
$f^{n+1}(x, v) = f^{**}(x - v \frac{\Delta t}{2}, v)$ of Strang splitting:
$\partial_x(\rho u)^{n+1}(x) = \partial_x(\rho u)^{**}(x) -
\frac{\Delta t}{2} \partial_{xx} S^{**}(x) +
\left(\frac{\Delta t}{2}\right)^2
\partial_x \int_{v_{\min}}^{v_{\max}} v^3 R_x(x, v) \, \mathrm{d}v$.
Because no electric-field substep follows this half-step, the $-\frac{\Delta t}{2} \partial_{xx}
S^{**}$ term cannot be cancelled by any choice of $\phi$. -/
theorem strangSemiDiscrete_momentumGrad_step_defect {vMin vMax dt : ℝ}
    {fStar2 fNext : ℝ → ℝ → ℝ}
    (hfStar2 : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ fStar2 p.1 p.2))
    (hnext : ∀ x v, fNext x v = exactHfFlow (dt / 2) fStar2 x v) (x : ℝ) :
    deriv (vpMomentumSlice fNext vMin vMax) x =
      deriv (vpMomentumSlice fStar2 vMin vMax) x -
        (dt / 2) * deriv (deriv (vpMomentumTensorSlice fStar2 vMin vMax)) x +
        (dt / 2) ^ 2 * deriv (fun y ↦ ∫ v in vMin..vMax,
          v ^ 3 * lieRemainderX (dt / 2) fStar2 y v) x :=
  lieSemiDiscrete_momentumGrad_star_eq (dt := dt / 2) hfStar2 hnext x

/-- Smooth well-prepared non-uniform-temperature velocity profile on $[-1, 1]$:
$$f(x, v) = \frac{35}{32} (1 - v^2)^3 + \frac{1}{8} \cos(x) (1 - v^2)^3 (9 v^2 - 1),$$
having constant unit density $\rho(x) = 1$, zero momentum $(\rho u)(x) = 0$, vanishing boundary
values at $v = \pm 1$, and non-constant second moment
$S(x) = \frac{1}{9} + \frac{64}{3465} \cos(x)$. -/
def nonUniformTempProfile (x v : ℝ) : ℝ :=
  (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
    (1 / 8 : ℝ) * Real.cos x * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1)

theorem nonUniformTempProfile_def :
    nonUniformTempProfile = fun x v ↦
      (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
        (1 / 8 : ℝ) * Real.cos x * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1) := by
  rfl

@[simp, grind =]
theorem nonUniformTempProfile_apply (x v : ℝ) :
    nonUniformTempProfile x v =
      (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
        (1 / 8 : ℝ) * Real.cos x * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1) := by
  rfl

section StrangWitnessHelpers

private lemma integral_odd_neg_one_one {g : ℝ → ℝ} (hodd : ∀ v, g (-v) = -g v) :
    ∫ v in (-1 : ℝ)..1, g v = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma integral_one_sub_sq_cube :
    ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ 3 = 32 / 35 := by
  have hprim : ∀ v ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ w - w ^ 3 + (3 / 5 : ℝ) * w ^ 5 - (1 / 7 : ℝ) * w ^ 7)
        ((1 - v ^ 2) ^ 3) v := fun v _ ↦ by
    have hd := (((hasDerivAt_id' v).sub (hasDerivAt_pow 3 v)).add
      ((hasDerivAt_pow 5 v).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 v).const_mul (1 / 7 : ℝ))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

private lemma integral_sq_mul_one_sub_sq_cube :
    ∫ v in (-1 : ℝ)..1, v ^ 2 * (1 - v ^ 2) ^ 3 = 32 / 315 := by
  have hprim : ∀ v ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ (1 / 3 : ℝ) * w ^ 3 - (3 / 5 : ℝ) * w ^ 5 +
        (3 / 7 : ℝ) * w ^ 7 - (1 / 9 : ℝ) * w ^ 9)
        (v ^ 2 * (1 - v ^ 2) ^ 3) v := fun v _ ↦ by
    have hd := ((((hasDerivAt_pow 3 v).const_mul (1 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 v).const_mul (3 / 5 : ℝ))).add
      ((hasDerivAt_pow 7 v).const_mul (3 / 7 : ℝ))).sub
      ((hasDerivAt_pow 9 v).const_mul (1 / 9 : ℝ))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

private lemma integral_pow4_mul_one_sub_sq_cube :
    ∫ v in (-1 : ℝ)..1, v ^ 4 * (1 - v ^ 2) ^ 3 = 32 / 1155 := by
  have hprim : ∀ v ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ (1 / 5 : ℝ) * w ^ 5 - (3 / 7 : ℝ) * w ^ 7 +
        (1 / 3 : ℝ) * w ^ 9 - (1 / 11 : ℝ) * w ^ 11)
        (v ^ 4 * (1 - v ^ 2) ^ 3) v := fun v _ ↦ by
    have hd := ((((hasDerivAt_pow 5 v).const_mul (1 / 5 : ℝ)).sub
      ((hasDerivAt_pow 7 v).const_mul (3 / 7 : ℝ))).add
      ((hasDerivAt_pow 9 v).const_mul (1 / 3 : ℝ))).sub
      ((hasDerivAt_pow 11 v).const_mul (1 / 11 : ℝ))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

private lemma abs_sin_sub_le_cube_div_two (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 2 := by
  have hftc : ∫ s in (0 : ℝ)..u, (Real.cos s - 1) = Real.sin u - u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (fun s _ ↦ (Real.hasDerivAt_sin s).sub (hasDerivAt_id s))
      ((Real.continuous_cos.sub continuous_const).intervalIntegrable 0 u)
    simp only [Pi.sub_apply, id_eq, Real.sin_zero, sub_zero] at h
    exact h
  have hnorm : ∀ s ∈ uIoc (0 : ℝ) u, ‖Real.cos s - 1‖ ≤ |u| ^ 2 / 2 := by
    intro s hs
    have hcos_id : Real.cos s - 1 = -(2 * Real.sin (s / 2) ^ 2) := by
      have h2 := Real.cos_two_mul' (s / 2)
      have hs2 : 2 * (s / 2) = s := by ring
      rw [hs2] at h2
      have hsc := Real.sin_sq_add_cos_sq (s / 2)
      linarith
    have hsin_le : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
    have hs_le : |s| ≤ |u| := by
      rw [mem_uIoc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]; linarith
    have habs_eq : ‖Real.cos s - 1‖ = 2 * |Real.sin (s / 2)| ^ 2 := by
      rw [hcos_id, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow]
    rw [habs_eq]
    have hsq1 : |Real.sin (s / 2)| ^ 2 ≤ |s / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have hsq2 : |s| ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_le 2
    have hdiv : |s / 2| ^ 2 = |s| ^ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  rw [← hftc, ← Real.norm_eq_abs]
  calc
    ‖∫ s in (0 : ℝ)..u, (Real.cos s - 1)‖
        ≤ (|u| ^ 2 / 2) * |u - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = |u| ^ 3 / 2 := by rw [sub_zero]; ring

end StrangWitnessHelpers

/-- Concrete smooth inconsistency witness for Strang splitting: `nonUniformTempProfile` is
well-prepared ($\rho = 1$, $\partial_x(\rho u) = 0$) with vanishing boundary values at $v = \pm 1$,
yet has $\partial_{xx} S(0) = -\frac{64}{3465} \ne 0$, so after the final Strang spatial half-step
`exactHfFlow (dt / 2) nonUniformTempProfile`, the leading first-order defect is
$\frac{32}{3465} \Delta t > 0$ and the exact post-step momentum gradient satisfies
$\frac{1}{250} \Delta t \le \partial_x(\rho u)^{n+1}(0)$ (hence $\partial_x(\rho u)^{n+1}(0) > 0$)
for every $0 < \Delta t \le \frac{1}{5}$. -/
theorem strangSemiDiscrete_inconsistency_witness :
    IsQuasiNeutralWellPrepared (-1) 1 nonUniformTempProfile ∧
    deriv (deriv (vpMomentumTensorSlice nonUniformTempProfile (-1) 1)) 0 = -(64 / 3465 : ℝ) ∧
    ∀ dt : ℝ, 0 < dt → dt ≤ 1 / 5 →
      (1 / 250 : ℝ) * dt ≤
        deriv (vpMomentumSlice (exactHfFlow (dt / 2) nonUniformTempProfile) (-1) 1) 0 ∧
      0 < deriv (vpMomentumSlice (exactHfFlow (dt / 2) nonUniformTempProfile) (-1) 1) 0 := by
  have hrho : ∀ x, vpDensitySlice nonUniformTempProfile (-1) 1 x = 1 := by
    intro x
    rw [vpDensitySlice_apply]
    have hfun : (fun v ↦ nonUniformTempProfile x v) = fun v ↦
        (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
          ((1 / 8 : ℝ) * Real.cos x) * (9 * (v ^ 2 * (1 - v ^ 2) ^ 3) - (1 - v ^ 2) ^ 3) := by
      ext v; rw [nonUniformTempProfile_apply]; ring
    rw [hfun,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_one_sub_sq_cube, integral_sq_mul_one_sub_sq_cube]
    ring
  have hmom0 : ∀ x, vpMomentumSlice nonUniformTempProfile (-1) 1 x = 0 := fun x ↦ by
    rw [vpMomentumSlice_apply]
    refine integral_odd_neg_one_one fun v ↦ ?_
    simp only [nonUniformTempProfile_apply, neg_sq]
    ring
  have hwp : IsQuasiNeutralWellPrepared (-1) 1 nonUniformTempProfile := by
    rw [isQuasiNeutralWellPrepared_iff]
    refine ⟨hrho, fun x ↦ ?_⟩
    rw [show vpMomentumSlice nonUniformTempProfile (-1) 1 = fun _ ↦ 0 from funext hmom0]
    exact deriv_const x (0 : ℝ)
  have hS : vpMomentumTensorSlice nonUniformTempProfile (-1) 1 =
      fun x ↦ (1 / 9 : ℝ) + (64 / 3465 : ℝ) * Real.cos x := by
    ext x
    rw [vpMomentumTensorSlice_apply]
    have hfun : (fun v ↦ v ^ 2 * nonUniformTempProfile x v) = fun v ↦
        (35 / 32 : ℝ) * (v ^ 2 * (1 - v ^ 2) ^ 3) +
          ((1 / 8 : ℝ) * Real.cos x) *
            (9 * (v ^ 4 * (1 - v ^ 2) ^ 3) - v ^ 2 * (1 - v ^ 2) ^ 3) := by
      ext v; rw [nonUniformTempProfile_apply]; ring
    rw [hfun,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_sq_mul_one_sub_sq_cube, integral_pow4_mul_one_sub_sq_cube]
    ring
  have hd2S0 : deriv (deriv (vpMomentumTensorSlice nonUniformTempProfile (-1) 1)) 0 =
      -(64 / 3465 : ℝ) := by
    have hd1 : deriv (vpMomentumTensorSlice nonUniformTempProfile (-1) 1) =
        fun x ↦ -((64 / 3465 : ℝ) * Real.sin x) := by
      ext x
      rw [hS]
      have hd := (hasDerivAt_const x (1 / 9 : ℝ)).add
        ((Real.hasDerivAt_cos x).const_mul (64 / 3465 : ℝ))
      exact hd.deriv.trans (by ring)
    rw [hd1]
    have hd2 : HasDerivAt (fun x ↦ -((64 / 3465 : ℝ) * Real.sin x))
        (-((64 / 3465 : ℝ) * Real.cos 0)) 0 :=
      ((Real.hasDerivAt_sin (0 : ℝ)).const_mul (64 / 3465 : ℝ)).neg
    rw [hd2.deriv, Real.cos_zero, mul_one]
  refine ⟨hwp, hd2S0, fun dt hdt_pos hdt_le ↦ ?_⟩
  let a : ℝ := dt / 2
  have ha_pos : 0 < a := half_pos hdt_pos
  let K : ℝ := (1 / 8 : ℝ) * ∫ v in (-1 : ℝ)..1,
    v * Real.sin (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1)
  have hmom_step : vpMomentumSlice (exactHfFlow a nonUniformTempProfile) (-1) 1 =
      fun y ↦ Real.sin y * K := by
    ext y
    rw [vpMomentumSlice_apply]
    have hfun : (fun v ↦ v * exactHfFlow a nonUniformTempProfile y v) = fun v ↦
        (v * ((35 / 32 : ℝ) * (1 - v ^ 2) ^ 3) +
          (Real.cos y * (1 / 8 : ℝ)) *
            (v * Real.cos (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1))) +
          (Real.sin y * (1 / 8 : ℝ)) *
            (v * Real.sin (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1)) := by
      ext v
      rw [exactHfFlow_apply, nonUniformTempProfile_apply, Real.cos_sub]
      ring
    have hodd1 : ∫ v in (-1 : ℝ)..1, v * ((35 / 32 : ℝ) * (1 - v ^ 2) ^ 3) = 0 :=
      integral_odd_neg_one_one fun v ↦ by simp only [neg_sq]; ring
    have hodd2 : ∫ v in (-1 : ℝ)..1,
        v * Real.cos (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1) = 0 :=
      integral_odd_neg_one_one fun v ↦ by
        simp only [neg_mul, Real.cos_neg, neg_sq]
    rw [hfun, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hodd1, hodd2, mul_zero, add_zero, zero_add]
    dsimp only [K]
    ring
  have hderiv0 : deriv (vpMomentumSlice (exactHfFlow a nonUniformTempProfile) (-1) 1) 0 = K := by
    rw [hmom_step]
    have hd := (Real.hasDerivAt_sin (0 : ℝ)).mul_const K
    rw [hd.deriv, Real.cos_zero, one_mul]
  have hlead : (1 / 8 : ℝ) * ∫ v in (-1 : ℝ)..1,
      v * (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1) = (32 / 3465 : ℝ) * dt := by
    have hfun : (fun v ↦ v * (v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1)) = fun v ↦
        a * (9 * (v ^ 4 * (1 - v ^ 2) ^ 3) - v ^ 2 * (1 - v ^ 2) ^ 3) := by
      ext v; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_pow4_mul_one_sub_sq_cube, integral_sq_mul_one_sub_sq_cube]
    dsimp only [a]
    ring
  have hdiff : K - (32 / 3465 : ℝ) * dt = (1 / 8 : ℝ) * ∫ v in (-1 : ℝ)..1,
      v * (Real.sin (v * a) - v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1) := by
    rw [← hlead]
    dsimp only [K]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun v _ ↦ by ring
  have hrem_bnd : |K - (32 / 3465 : ℝ) * dt| ≤ dt ^ 3 / 8 := by
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), ← Real.norm_eq_abs]
    have hpt : ∀ v ∈ uIoc (-1 : ℝ) 1,
        ‖v * (Real.sin (v * a) - v * a) * (1 - v ^ 2) ^ 3 * (9 * v ^ 2 - 1)‖ ≤ 4 * a ^ 3 := by
      intro v hv
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hv_abs : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
      have hv2_le : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
      have h1v2 : |(1 - v ^ 2) ^ 3| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (by linarith) 3)]
        nlinarith [sq_nonneg (1 - v ^ 2)]
      have h9v2 : |9 * v ^ 2 - 1| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsin : |Real.sin (v * a) - v * a| ≤ a ^ 3 / 2 := by
        calc
          |Real.sin (v * a) - v * a| ≤ |v * a| ^ 3 / 2 := abs_sin_sub_le_cube_div_two (v * a)
          _ = (|v| * a) ^ 3 / 2 := by rw [abs_mul, abs_of_pos ha_pos]
          _ ≤ (1 * a) ^ 3 / 2 := by
                have h1 : |v| * a ≤ 1 * a := mul_le_mul_of_nonneg_right hv_abs ha_pos.le
                have h2 : (|v| * a) ^ 3 ≤ (1 * a) ^ 3 :=
                  pow_le_pow_left₀ (mul_nonneg (abs_nonneg v) ha_pos.le) h1 3
                linarith
          _ = a ^ 3 / 2 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h12 : |v| * |Real.sin (v * a) - v * a| ≤ 1 * (a ^ 3 / 2) :=
        mul_le_mul hv_abs hsin (abs_nonneg _) zero_le_one
      have h123 : |v| * |Real.sin (v * a) - v * a| * |(1 - v ^ 2) ^ 3| ≤
          (1 * (a ^ 3 / 2)) * 1 :=
        mul_le_mul h12 h1v2 (abs_nonneg _) (by positivity)
      have h1234 : |v| * |Real.sin (v * a) - v * a| * |(1 - v ^ 2) ^ 3| * |9 * v ^ 2 - 1| ≤
          ((1 * (a ^ 3 / 2)) * 1) * 8 :=
        mul_le_mul h123 h9v2 (abs_nonneg _) (by positivity)
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
    rw [hlen] at hint
    have halg : (1 / 8 : ℝ) * (4 * a ^ 3 * 2) = dt ^ 3 / 8 := by dsimp only [a]; ring
    linarith
  have hK_lb : (1 / 250 : ℝ) * dt ≤ K := by
    have h1 := (abs_le.mp hrem_bnd).1
    have hdt3 : dt ^ 3 / 8 ≤ (1 / 200 : ℝ) * dt := by
      have hsq : dt ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  rw [hderiv0]
  exact ⟨hK_lb, lt_of_lt_of_le (by positivity) hK_lb⟩

/-! ### Intended-domain non-vacuity witness for semi-discrete Lie consistency -/

/-- Joint intended-domain non-vacuity witness: the constant equilibrium sequence
`f n x v = smoothQuasiNeutralProfile x v 0` with `φ = 0` on $[0, 2\pi] \times [-1, 1]$
simultaneously satisfies well-preparedness, every semi-discrete Lie step predicate for $N = 4$,
$\Delta t = 1/4$, $T = 1$, and the consistency error bounds of
`lieSemiDiscrete_consistency_error`. -/
theorem lieSemiDiscrete_consistency_witness :
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x v ↦ smoothQuasiNeutralProfile x v 0
    let phi : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    IsQuasiNeutralWellPrepared (-1) 1 (f 0) ∧
    (∀ n < 4, IsLieSemiDiscreteStep (-1) 1 (1 / 4) (f n) (f n) (f (n + 1)) (phi n)) ∧
    spatialL2Norm 0 (2 * Real.pi) (fun x ↦ vpDensitySlice (f 4) (-1) 1 x - 1) ≤
      (1 * 0 + (1 + 1 ^ 2 / 2) * 0) * (1 / 4) ∧
    spatialL2Norm 0 (2 * Real.pi) (deriv (vpMomentumSlice (f 4) (-1) 1)) ≤
      (1 + 1 ^ 2 / 2) * 0 * (1 / 4) := by
  let f : ℕ → ℝ → ℝ → ℝ := fun _ x v ↦ smoothQuasiNeutralProfile x v 0
  let phi : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hf_cd : ∀ n < 4, ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ f n p.1 p.2) := fun _ _ ↦ by
    simp only [f, smoothQuasiNeutralProfile_apply]
    exact contDiff_const.mul ((contDiff_const.sub (contDiff_snd.pow 2)).pow 3)
  have hphi_cd : ∀ n < 4, ContDiff ℝ (2 : ℕ) (phi n) := fun _ _ ↦ contDiff_const
  have hbc : ∀ n < 4, ∀ x, f n x (-1) = 0 ∧ f n x 1 = 0 := fun _ _ _ ↦ by
    norm_num [f, smoothQuasiNeutralProfile_apply]
  have hstep : ∀ n < 4, IsLieSemiDiscreteStep (-1) 1 (1 / 4) (f n) (f n) (f (n + 1)) (phi n) := by
    intro n _
    refine ⟨fun x v ↦ ?_, fun x v ↦ ?_, fun x ↦ ?_⟩
    · simp [f, exactHfFlow_apply, smoothQuasiNeutralProfile_apply]
    · simp [f, phi, exactHEFrozenFlow_apply, smoothQuasiNeutralProfile_apply]
    · have hS_const : vpMomentumTensorSlice (f n) (-1) 1 =
          fun _ ↦ ∫ v in (-1 : ℝ)..1, v ^ 2 * smoothQuasiNeutralProfile 0 v 0 := by
        ext y
        simp [f, vpMomentumTensorSlice_apply, smoothQuasiNeutralProfile_apply]
      rw [hS_const]
      simp only [phi, deriv_const', deriv_const, mul_zero]
      exact ⟨differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ),
        differentiableAt_const (0 : ℝ), trivial⟩
  have hinit : IsQuasiNeutralWellPrepared (-1) 1 (f 0) := by
    rw [isQuasiNeutralWellPrepared_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hqn := (isVP1D_smoothQuasiNeutralProfile 0).2.1.2 x 0 ⟨le_rfl, zero_le_one⟩
      simpa [f, vpDensitySlice_apply, vpDensity_apply] using hqn
    · have hJ_const : vpMomentumSlice (f 0) (-1) 1 =
          fun _ ↦ ∫ v in (-1 : ℝ)..1, v * smoothQuasiNeutralProfile 0 v 0 := by
        ext y
        simp [f, vpMomentumSlice_apply, smoothQuasiNeutralProfile_apply]
      rw [hJ_const]
      exact deriv_const x _
  have hRx_zero : ∀ n x v, lieRemainderX (1 / 4) (f n) x v = 0 := fun n x v ↦ by
    simp only [lieRemainderX_apply, f, smoothQuasiNeutralProfile_apply, deriv_const', deriv_const,
      mul_zero, intervalIntegral.integral_zero]
  have hMomRem : ∀ n < 4,
      spatialL2Norm 0 (2 * Real.pi)
        (lieMomentumGradRem (1 / 4) (-1) 1 (deriv (phi n)) (f n) (f n)) ≤ 0 := fun n _ ↦ by
    have h0 : lieMomentumGradRem (1 / 4) (-1) 1 (deriv (phi n)) (f n) (f n) = fun _ ↦ 0 := by
      ext x
      simp only [lieMomentumGradRem_apply, hRx_zero, phi, deriv_const', deriv_const, mul_zero,
        zero_pow two_ne_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
    rw [h0, spatialL2Norm_zero]
  have hDenRem : ∀ n < 4,
      spatialL2Norm 0 (2 * Real.pi)
        (lieDensityRem (1 / 4) (-1) 1 (deriv (phi n)) (f n) (f n)) ≤ 0 := fun n _ ↦ by
    have h0 : lieDensityRem (1 / 4) (-1) 1 (deriv (phi n)) (f n) (f n) = fun _ ↦ 0 := by
      ext x
      simp only [lieDensityRem_apply, hRx_zero, phi, deriv_const', mul_zero,
        zero_pow two_ne_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
    rw [h0, spatialL2Norm_zero]
  have hcons := lieSemiDiscrete_consistency_error (vMin := -1) (vMax := 1)
    (xL := 0) (xR := 2 * Real.pi) (dt := 1 / 4) (T := 1) (cMax := 0) (cBarMax := 0) (N := 4)
    (f := f) (fStar := f) (phi := phi)
    (by positivity) (by norm_num) (by norm_num)
    hf_cd hphi_cd hbc hstep hinit hMomRem hDenRem
  exact ⟨hinit, hstep, hcons.1, hcons.2⟩

end Papers.arxiv_2510_15854

end
