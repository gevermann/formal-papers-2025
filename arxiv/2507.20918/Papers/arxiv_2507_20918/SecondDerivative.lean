module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20918.BifurcationOperators

import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Second-Order Fréchet Derivatives of the Cosine Nemytskii Map and Linear Flame Operator

Computes the exact second-order Fréchet derivatives at the trivial flat-front equilibrium for the
cosine Nemytskii map `cosH3Odd : H3Odd → L2Even` and the shifted linear-velocity traveling-wave
operator `linShiftedOp : ℝ × (H3Odd × ℝ) → L2Even`, together with their explicit Fourier mode
evaluations at the fundamental sine mode `sinMode 1`, supporting the small-amplitude Stokes /
Lyapunov–Schmidt expansion in Section 4 (`\label{computationSection}`) of Sultan Aitzhan,
Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Cosine Nemytskii second Fréchet derivative**:
  - `fderiv_fderiv_cosH3Odd_zero`, `fderiv_fderiv_cosH3Odd_zero_sinMode_one`.
- **Shifted linear flame operator second Fréchet derivative**:
  - `fderiv_fderiv_linShiftedOp_zero`, `fderiv_fderiv_linShiftedOp_zero_sinMode_one`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 4 (`\label{computationSection}`, `\eqref{StandingLinModel}`, `\eqref{PertExp}`,
    lines 504–531): quadratic Taylor derivative of $\beta \cos(\theta)$ at $(\theta, \beta) =
    (0, 1)$ and spatial Hessian of `linShiftedOp` along $(\sin\sigma, 0)$.
-/

public section

noncomputable section

open Complex Filter Set TauCeti Topology
open scoped ContDiff Real

namespace Papers.arxiv_2507_20918

local instance instFactHalfLtThreeSecondDeriv : Fact ((1 / 2 : ℝ) < 3) := ⟨by norm_num⟩

private def mulCircle3 :
    CircleSobolev 3 ℂ →L[ℂ] CircleSobolev 3 ℂ →L[ℂ] CircleSobolev 3 ℂ :=
  CircleSobolev.convolution (s := 3) (E := ℂ) (E' := ℂ) (F := ℂ)
    instFactHalfLtThreeSecondDeriv.out (.mul ℂ ℂ)

private lemma hasFDerivAt_nemytskii_cos_at (u : CircleSobolev 3 ℂ) :
    HasFDerivAt (CircleSobolev.nemytskii (s := 3) Complex.cos)
      (mulCircle3 (CircleSobolev.nemytskii (s := 3) (deriv Complex.cos) u)) u :=
  CircleSobolev.hasFDerivAt_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _)

private lemma fderiv_nemytskii_cos :
    fderiv ℂ (CircleSobolev.nemytskii (s := 3) Complex.cos) =
      fun u ↦ mulCircle3 (CircleSobolev.nemytskii (s := 3) (deriv Complex.cos) u) :=
  funext fun u ↦ (hasFDerivAt_nemytskii_cos_at u).fderiv

/-- Exact second Fréchet derivative of `cosH3Odd` at `0 : H3Odd` coerced into `CircleSobolev 0 ℂ`:
`(D² cosH3Odd(0)(v, w) : CircleSobolev 0 ℂ) = -inclusion (v * w)`. -/
theorem fderiv_fderiv_cosH3Odd_zero (v w : H3Odd) :
    ((fderiv ℝ (fderiv ℝ cosH3Odd) 0 v w : L2Even) : CircleSobolev 0 ℂ) =
      -CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) (v.1 * w.1) := by
  let Φ : CircleSobolev 3 ℂ → CircleSobolev 3 ℂ := CircleSobolev.nemytskii Complex.cos
  let ι0 : CircleSobolev 3 ℂ →L[ℝ] CircleSobolev 0 ℂ :=
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)).restrictScalars ℝ
  let cι : L2Even →L[ℝ] CircleSobolev 0 ℂ := L2Even.subtypeL
  have hcomp_eq : cι ∘ cosH3Odd = ι0 ∘ (Φ ∘ H3Odd.subtypeL) := by
    funext θ
    exact coe_cosH3Odd θ
  have hΦ_an : AnalyticAt ℂ Φ 0 := CircleSobolev.analyticAt_nemytskii Complex.differentiable_cos 0
  have hΦ_c2C : ContDiffAt ℂ 2 Φ 0 := hΦ_an.contDiffAt
  have hΦ_c2R : ContDiffAt ℝ 2 Φ (H3Odd.subtypeL (0 : H3Odd)) :=
    by simpa using (hΦ_c2C.restrict_scalars ℝ).of_le (by simp)
  have hcos_c2 : ContDiffAt ℝ 2 cosH3Odd 0 := contDiff_cosH3Odd.contDiffAt.of_le (by simp)
  have hcι : fderiv ℝ cι (cosH3Odd 0) = cι := cι.fderiv
  have hcι2 : fderiv ℝ (fderiv ℝ (cι : L2Even → CircleSobolev 0 ℂ)) (cosH3Odd 0) = 0 := by
    rw [show fderiv ℝ (cι : L2Even → CircleSobolev 0 ℂ) = fun _ ↦ cι from funext fun _ ↦ cι.fderiv,
      fderiv_const_apply]
  have hι02 : fderiv ℝ (fderiv ℝ (ι0 : CircleSobolev 3 ℂ → CircleSobolev 0 ℂ))
      ((Φ ∘ H3Odd.subtypeL) 0) = 0 := by
    rw [show fderiv ℝ (ι0 : CircleSobolev 3 ℂ → CircleSobolev 0 ℂ) = fun _ ↦ ι0 from
        funext fun _ ↦ ι0.fderiv, fderiv_const_apply]
  have hH32 : fderiv ℝ (fderiv ℝ (H3Odd.subtypeL : H3Odd → CircleSobolev 3 ℂ)) 0 = 0 := by
    rw [show fderiv ℝ (H3Odd.subtypeL : H3Odd → CircleSobolev 3 ℂ) = fun _ ↦ H3Odd.subtypeL from
        funext fun _ ↦ H3Odd.subtypeL.fderiv, fderiv_const_apply]
  have hL := TauCeti.fderiv_fderiv_comp_apply cι.contDiff.contDiffAt hcos_c2 v w
  have hR1 := TauCeti.fderiv_fderiv_comp_apply ι0.contDiff.contDiffAt
    (hΦ_c2R.comp (0 : H3Odd) (H3Odd.subtypeL.contDiff.contDiffAt (x := (0 : H3Odd)))) v w
  have hR2 := TauCeti.fderiv_fderiv_comp_apply hΦ_c2R
    (H3Odd.subtypeL.contDiff.contDiffAt (x := (0 : H3Odd))) v w
  rw [hcι2, hcι, zero_apply, zero_apply, zero_add] at hL
  rw [hι02, ι0.fderiv, zero_apply, zero_apply, zero_add, hR2, hH32, H3Odd.subtypeL.fderiv] at hR1
  have h00 : fderiv ℝ Φ (H3Odd.subtypeL 0)
      (((0 : H3Odd →L[ℝ] H3Odd →L[ℝ] CircleSobolev 3 ℂ) v) w) = 0 := by
    simp
  rw [h00, add_zero] at hR1
  have hboth : ((fderiv ℝ (fderiv ℝ cosH3Odd) 0 v w : L2Even) : CircleSobolev 0 ℂ) =
      ι0 (fderiv ℝ (fderiv ℝ Φ) 0 v.1 w.1) := by
    change cι (fderiv ℝ (fderiv ℝ cosH3Odd) 0 v w) = _
    rw [← hL, hcomp_eq, hR1]
    rfl
  have hΦ_d2C : HasFDerivAt (fderiv ℂ Φ) (-mulCircle3) 0 := by
    have hdcos_eq : deriv Complex.cos = -Complex.sin := funext fun z ↦ Complex.deriv_cos
    have hdcos : DifferentiableOn ℂ (deriv Complex.cos) Set.univ := by
      rw [hdcos_eq]
      exact Complex.differentiable_sin.neg.differentiableOn
    have hnem := CircleSobolev.hasFDerivAt_nemytskii_zero (s := (3 : ℝ)) isOpen_univ hdcos
      (Set.mem_univ 0)
    have hdd : deriv (deriv Complex.cos) 0 = -1 := by
      rw [hdcos_eq, show deriv (-Complex.sin) 0 = -deriv Complex.sin 0 from
        (Complex.differentiableAt_sin.hasDerivAt.neg).deriv, Complex.deriv_sin, Complex.cos_zero]
    rw [hdd, neg_smul, one_smul] at hnem
    rw [fderiv_nemytskii_cos]
    refine ((mulCircle3.hasFDerivAt.comp 0 hnem).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    apply ContinuousLinearMap.ext
    intro u
    simp
  rw [hboth, hΦ_c2C.fderiv_fderiv_restrictScalars_apply, hΦ_d2C.fderiv]
  change (CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)) (-(mulCircle3 v.1 w.1)) = _
  rw [map_neg, CircleSobolev.mul_def]
  rfl

/-- At `v = w = sinMode 1`, `D² cosH3Odd(0)(sinMode 1, sinMode 1) = -1/2 + (1/2) cos(2σ)` in
`L2Even`. -/
theorem fderiv_fderiv_cosH3Odd_zero_sinMode_one :
    fderiv ℝ (fderiv ℝ cosH3Odd) 0 (sinMode 1) (sinMode 1) =
      constL2Even (-1 / 2) + (1 / 2 : ℝ) • cosMode 2 := by
  apply Subtype.ext
  rw [fderiv_fderiv_cosH3Odd_zero]
  apply CircleSobolev.ext
  ext n
  have hsin : (sinMode 1).1 =
      CircleSobolev.single (1 : ℤ) (-Complex.I / 2) +
        CircleSobolev.single (-(1 : ℤ)) (Complex.I / 2) :=
    coe_sinMode_of_pos le_rfl
  have hmul : (sinMode 1).1 * (sinMode 1).1 =
      CircleSobolev.single (2 : ℤ) (-1 / 4 : ℂ) +
        CircleSobolev.single (0 : ℤ) (1 / 2 : ℂ) +
        CircleSobolev.single (-(2 : ℤ)) (-1 / 4 : ℂ) := by
    rw [hsin, add_mul, mul_add, mul_add, CircleSobolev.single_mul_single,
      CircleSobolev.single_mul_single, CircleSobolev.single_mul_single,
      CircleSobolev.single_mul_single]
    have h1 : (-Complex.I / 2) * (-Complex.I / 2) = (-1 / 4 : ℂ) := by
      calc (-Complex.I / 2) * (-Complex.I / 2) = Complex.I ^ 2 / 4 := by ring
        _ = (-1 / 4 : ℂ) := by rw [Complex.I_sq]
    have h2 : (-Complex.I / 2) * (Complex.I / 2) = (1 / 4 : ℂ) := by
      calc (-Complex.I / 2) * (Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
        _ = (1 / 4 : ℂ) := by rw [Complex.I_sq]; ring
    have h3 : (Complex.I / 2) * (-Complex.I / 2) = (1 / 4 : ℂ) := by
      calc (Complex.I / 2) * (-Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
        _ = (1 / 4 : ℂ) := by rw [Complex.I_sq]; ring
    have h4 : (Complex.I / 2) * (Complex.I / 2) = (-1 / 4 : ℂ) := by
      calc (Complex.I / 2) * (Complex.I / 2) = Complex.I ^ 2 / 4 := by ring
        _ = (-1 / 4 : ℂ) := by rw [Complex.I_sq]
    rw [h1, h2, h3, h4]
    apply CircleSobolev.ext
    ext m
    simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single, Pi.single_apply]
    have ha : (1 : ℤ) + 1 = 2 := rfl
    have hb : (1 : ℤ) + (-1 : ℤ) = 0 := rfl
    have hc : (-1 : ℤ) + 1 = 0 := rfl
    have hd : (-1 : ℤ) + (-1 : ℤ) = -2 := rfl
    rw [ha, hb, hc, hd]
    split_ifs <;> ring
  simp only [Submodule.coe_add, Submodule.coe_smul, CircleSobolev.coeff_neg,
    CircleSobolev.coeff_inclusion, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, coeff_constL2Even, coeff_cosMode_of_pos
    (show 1 ≤ 2 by norm_num), Complex.real_smul, hmul, CircleSobolev.coeff_single,
    Pi.single_apply]
  push_cast
  split_ifs <;> norm_num

private lemma fderiv_fderiv_smul_linear_zero {s : H3Odd → ℝ} (hs : ContDiffAt ℝ 2 s 0)
    (hs' : HasFDerivAt s (0 : H3Odd →L[ℝ] ℝ) 0) (L : H3Odd →L[ℝ] L2Even) (v w : H3Odd) :
    fderiv ℝ (fderiv ℝ (fun y ↦ s y • L y)) 0 v w = 0 := by
  have hev : fderiv ℝ (fun y ↦ s y • L y) =ᶠ[𝓝 0]
      fun y ↦ s y • L + ContinuousLinearMap.smulRightL ℝ H3Odd L2Even (fderiv ℝ s y) (L y) := by
    filter_upwards [(hs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y hy
    have hdy := (hy.differentiableAt one_ne_zero).hasFDerivAt.fun_smul L.hasFDerivAt
    rw [hdy.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    simp [ContinuousLinearMap.smulRight_apply]
  have ht1 : HasFDerivAt (fun y ↦ s y • L) (0 : H3Odd →L[ℝ] (H3Odd →L[ℝ] L2Even)) 0 := by
    simpa using hs'.smul_const L
  have hB : HasFDerivAt
      (fun y ↦ ContinuousLinearMap.smulRightL ℝ H3Odd L2Even (fderiv ℝ s y) (L y))
      (0 : H3Odd →L[ℝ] (H3Odd →L[ℝ] L2Even)) 0 := by
    have hp := (hs.hasFDerivAt_fderiv le_rfl).prodMk (L.hasFDerivAt (x := (0 : H3Odd)))
    have hbil := ((ContinuousLinearMap.smulRightL ℝ H3Odd L2Even).isBoundedBilinearMap.hasFDerivAt
      (fderiv ℝ s 0, L 0)).comp 0 hp
    refine (hbil.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    apply ContinuousLinearMap.ext
    intro u
    simp [hs'.fderiv]
  have hsum := (ht1.fun_add hB).congr_of_eventuallyEq hev
  rw [hsum.fderiv]
  simp

/-- Spatial second Fréchet derivative of `linShiftedOp` at `(α, (0, 0))` along `(0, (v, 0))`:
`D² linShiftedOp(α, (0, 0))((0, (v, 0)), (0, (v, 0))) = -D² cosH3Odd(0)(v, v)`. -/
theorem fderiv_fderiv_linShiftedOp_zero (α : ℝ) (v : H3Odd) :
    fderiv ℝ (fderiv ℝ linShiftedOp) (α, (0, 0)) (0, (v, 0)) (0, (v, 0)) =
      -fderiv ℝ (fderiv ℝ cosH3Odd) 0 v v := by
  have heq : linShiftedOp =ᶠ[𝓝 (α, ((0 : H3Odd), (0 : ℝ)))] linSmoothMap :=
    Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds ⟨trivial, zero_zero_mem_flameOpenDomain⟩)
      eqOn_linShiftedOp_linSmoothMap
  have heq_fd : fderiv ℝ linShiftedOp =ᶠ[𝓝 (α, ((0 : H3Odd), (0 : ℝ)))] fderiv ℝ linSmoothMap :=
    heq.fderiv
  rw [heq_fd.fderiv_eq]
  have hsmooth_c2 : ContDiffAt ℝ 2 linSmoothMap (α, (0 : H3Odd × ℝ)) :=
    contDiff_linSmoothMap.contDiffAt.of_le (by norm_num)
  have hslice1 := TauCeti.fderiv_fderiv_slice_right_apply hsmooth_c2 (v, (0 : ℝ)) (v, (0 : ℝ))
  have hlhs : fderiv ℝ (fderiv ℝ linSmoothMap) (α, (0, 0)) (0, (v, 0)) (0, (v, 0)) =
      fderiv ℝ (fderiv ℝ linSmoothMap) (α, (0 : H3Odd × ℝ)) (0, (v, 0)) (0, (v, 0)) := rfl
  rw [hlhs, ← hslice1]
  let g : H3Odd × ℝ → L2Even := fun u ↦ linSmoothMap (α, u)
  let h : H3Odd → L2Even := fun y ↦ linSmoothMap (α, (y, 0))
  have hg_c2 : ContDiffAt ℝ 2 g (ContinuousLinearMap.inl ℝ H3Odd ℝ (0 : H3Odd)) :=
    hsmooth_c2.comp ((0 : H3Odd), (0 : ℝ)) (contDiffAt_const.prodMk contDiffAt_id)
  have hslice2 : fderiv ℝ (fderiv ℝ g) (0, 0) (v, 0) (v, 0) = fderiv ℝ (fderiv ℝ h) 0 v v := by
    have hinl2 :
        fderiv ℝ (fderiv ℝ (ContinuousLinearMap.inl ℝ H3Odd ℝ : H3Odd → H3Odd × ℝ)) 0 = 0 := by
      rw [show fderiv ℝ (ContinuousLinearMap.inl ℝ H3Odd ℝ : H3Odd → H3Odd × ℝ) =
          fun _ ↦ ContinuousLinearMap.inl ℝ H3Odd ℝ from
            funext fun _ ↦ (ContinuousLinearMap.inl ℝ H3Odd ℝ).fderiv,
        fderiv_const_apply]
    have hc := TauCeti.fderiv_fderiv_comp_apply (f := g) (φ := ContinuousLinearMap.inl ℝ H3Odd ℝ)
      hg_c2 ((ContinuousLinearMap.inl ℝ H3Odd ℝ).contDiff.contDiffAt (x := (0 : H3Odd))) v v
    rw [hinl2, (ContinuousLinearMap.inl ℝ H3Odd ℝ).fderiv] at hc
    have h0g : fderiv ℝ g (ContinuousLinearMap.inl ℝ H3Odd ℝ 0)
        (((0 : H3Odd →L[ℝ] H3Odd →L[ℝ] H3Odd × ℝ) v) v) = 0 := by simp
    rw [h0g, add_zero] at hc
    exact hc.symm
  have hg_eq : fderiv ℝ (fderiv ℝ fun y ↦ linSmoothMap (α, y)) (0 : H3Odd × ℝ) (v, 0) (v, 0) =
      fderiv ℝ (fderiv ℝ g) (0, 0) (v, 0) (v, 0) := rfl
  rw [hg_eq, hslice2]
  have hh_eq : h = fun y : H3Odd ↦
      (constL2Even 1 - cosH3Odd y) + ((α - 1) * meanCos y) • derivH3OddToL2 y +
        (4 * meanCos y ^ 3) • deriv3H3Odd y := by
    ext1 y
    simp only [h, linSmoothMap_def, add_zero, one_smul]
    abel
  have hm_c2 : ContDiffAt ℝ 2 meanCos 0 := contDiff_meanCos.contDiffAt.of_le (by simp)
  have hm1_c2 : ContDiffAt ℝ 2 (fun y : H3Odd ↦ (α - 1) * meanCos y) 0 :=
    contDiffAt_const.mul hm_c2
  have hm3_c2 : ContDiffAt ℝ 2 (fun y : H3Odd ↦ 4 * meanCos y ^ 3) 0 :=
    contDiffAt_const.mul (hm_c2.pow 3)
  have hm1_d0 : HasFDerivAt (fun y : H3Odd ↦ (α - 1) * meanCos y) (0 : H3Odd →L[ℝ] ℝ) 0 := by
    simpa using hasFDerivAt_meanCos_zero.const_mul (α - 1)
  have hm3_d0 : HasFDerivAt (fun y : H3Odd ↦ 4 * meanCos y ^ 3) (0 : H3Odd →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_meanCos_zero.pow 3).const_mul (4 : ℝ)
  have hcos_c2 : ContDiffAt ℝ 2 cosH3Odd 0 := contDiff_cosH3Odd.contDiffAt.of_le (by simp)
  have ht0_c2 : ContDiffAt ℝ 2 (fun y : H3Odd ↦ constL2Even 1 - cosH3Odd y) 0 :=
    contDiffAt_const.sub hcos_c2
  have ht1_c2 : ContDiffAt ℝ 2 (fun y : H3Odd ↦ ((α - 1) * meanCos y) • derivH3OddToL2 y) 0 :=
    hm1_c2.smul (derivH3OddToL2.contDiff.contDiffAt (x := (0 : H3Odd)))
  have ht3_c2 : ContDiffAt ℝ 2 (fun y : H3Odd ↦ (4 * meanCos y ^ 3) • deriv3H3Odd y) 0 :=
    hm3_c2.smul (deriv3H3Odd.contDiff.contDiffAt (x := (0 : H3Odd)))
  have hsum1 : fderiv ℝ (fderiv ℝ h) 0 v v =
      fderiv ℝ (fderiv ℝ (fun y : H3Odd ↦ constL2Even 1 - cosH3Odd y)) 0 v v +
        fderiv ℝ (fderiv ℝ (fun y : H3Odd ↦ ((α - 1) * meanCos y) • derivH3OddToL2 y)) 0 v v +
        fderiv ℝ (fderiv ℝ (fun y : H3Odd ↦ (4 * meanCos y ^ 3) • deriv3H3Odd y)) 0 v v := by
    have hev1 : fderiv ℝ (fun y : H3Odd ↦
        (constL2Even 1 - cosH3Odd y) + ((α - 1) * meanCos y) • derivH3OddToL2 y +
          (4 * meanCos y ^ 3) • deriv3H3Odd y) =ᶠ[𝓝 0]
        fun y : H3Odd ↦
          fderiv ℝ (fun y : H3Odd ↦ constL2Even 1 - cosH3Odd y) y +
            fderiv ℝ (fun y : H3Odd ↦ ((α - 1) * meanCos y) • derivH3OddToL2 y) y +
            fderiv ℝ (fun y : H3Odd ↦ (4 * meanCos y ^ 3) • deriv3H3Odd y) y := by
      filter_upwards [(ht0_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
        (ht1_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
        (ht3_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y h0 h1 h3
      have d0 := h0.differentiableAt one_ne_zero
      have d1 := h1.differentiableAt one_ne_zero
      have d3 := h3.differentiableAt one_ne_zero
      have hd12 := d0.hasFDerivAt.fun_add d1.hasFDerivAt
      rw [(hd12.fun_add d3.hasFDerivAt).fderiv]
    rw [hh_eq]
    have hd_all := ((ht0_c2.hasFDerivAt_fderiv le_rfl).fun_add
      (ht1_c2.hasFDerivAt_fderiv le_rfl)).fun_add (ht3_c2.hasFDerivAt_fderiv le_rfl)
    rw [(hd_all.congr_of_eventuallyEq hev1).fderiv]
    simp
  have ht0_val : fderiv ℝ (fderiv ℝ (fun y : H3Odd ↦ constL2Even 1 - cosH3Odd y)) 0 v v =
      -fderiv ℝ (fderiv ℝ cosH3Odd) 0 v v := by
    have hev0 : fderiv ℝ (fun y : H3Odd ↦ constL2Even 1 - cosH3Odd y) =ᶠ[𝓝 0]
        fun y ↦ -fderiv ℝ cosH3Odd y := by
      filter_upwards [(hcos_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y hy
      have hc := (hy.differentiableAt one_ne_zero).hasFDerivAt
      simpa using ((hasFDerivAt_const (constL2Even 1) y).fun_sub hc).fderiv
    rw [hev0.fderiv_eq]
    have hneg := (hcos_c2.hasFDerivAt_fderiv le_rfl).fun_neg
    rw [hneg.fderiv]
    simp
  rw [hsum1, ht0_val,
    fderiv_fderiv_smul_linear_zero hm1_c2 hm1_d0 derivH3OddToL2 v v,
    fderiv_fderiv_smul_linear_zero hm3_c2 hm3_d0 deriv3H3Odd v v,
    add_zero, add_zero]

/-- At the fundamental bifurcation point `α = 5` (`k₀ = 1`) and kernel mode `v = sinMode 1`,
`D² linShiftedOp(5, (0, 0))((0, (sinMode 1, 0)), (0, (sinMode 1, 0))) = 1/2 - (1/2) cos(2σ)`. -/
theorem fderiv_fderiv_linShiftedOp_zero_sinMode_one :
    fderiv ℝ (fderiv ℝ linShiftedOp) (5, (0, 0)) (0, (sinMode 1, 0)) (0, (sinMode 1, 0)) =
      constL2Even (1 / 2) - (1 / 2 : ℝ) • cosMode 2 := by
  rw [fderiv_fderiv_linShiftedOp_zero, fderiv_fderiv_cosH3Odd_zero_sinMode_one]
  apply Subtype.ext
  apply CircleSobolev.ext
  ext n
  simp only [Submodule.coe_neg, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    CircleSobolev.coeff_neg, CircleSobolev.coeff_add, CircleSobolev.coeff_sub,
    CircleSobolev.coeff_real_smul, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    coeff_constL2Even, coeff_cosMode_of_pos (show 1 ≤ 2 by norm_num), Complex.real_smul]
  norm_num
  split_ifs <;> norm_num

end Papers.arxiv_2507_20918

end
