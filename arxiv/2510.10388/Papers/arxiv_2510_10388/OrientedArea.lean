module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.HorizontalUnitrack
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oriented Area and Theorem C

Formalization of the oriented-area invariant (Theorem C) in Section 1 and Section 4 of Ivan
Molodyk, *On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`).

## Main declarations

* `orientedArea`: the oriented area `∫_a^b y(t) x'(t) dt` bounded between `γ` and the `x`-axis.
* `orientedArea_unitrackMap_sub`, `orientedArea_unitrackMap_of_turning_angle`,
  `exists_turningAngle_unitrackMap`, `orientedArea_unitrackIter_of_turning_angle`:
  exact area change formula under `φ` and turning-angle propagation along `φ^n`.
* `exists_turningAngle`: smooth turning angle `θ` with `θ(a) = 0` for any `γ ∈ Y`.
* `exists_turningNumber_orientedArea_unitrackIter`: general `-n * k * π` turning-number formula
  for `orientedArea (φ^n γ₀)`.
* `orientedArea_unitrackMap_eq_of_x_deriv_pos`, `orientedArea_unitrackIter_eq_of_x_deriv_pos`:
  all-iterate area invariance for horizontal unitracks with `x'(t) > 0` (graph case).
* `bumpGraphUnitrack`, `orientedArea_unitrackIter_bumpGraphUnitrack`: explicit non-trivial
  `x'(t) > 0` witness illustrating Theorem C.
* `loopUnitrack`, `orientedArea_unitrackMap_loopUnitrack`,
  `not_forall_orientedArea_unitrackMap_eq`: explicit unit-turning loop witness showing Theorem C
  requires zero turning number.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Oriented area and Theorem C -/

/-- The oriented area `∫_a^b y(t) x'(t) dt` bounded between `γ` and the horizontal axis. -/
noncomputable def orientedArea (γ : PlanarCurve) : ℝ :=
  ∫ t in γ.a..γ.b, γ.y t * derivWithin γ.x γ.domain t

theorem orientedArea_def (γ : PlanarCurve) :
    orientedArea γ = ∫ t in γ.a..γ.b, γ.y t * derivWithin γ.x γ.domain t :=
  rfl

/-- Exact formula for the change in oriented area under the modified bicycle map `φ`. -/
theorem orientedArea_unitrackMap_sub (γ : HorizontalUnitrack) :
    orientedArea (unitrackMap γ).toCurve.1 - orientedArea γ.toCurve.1 =
      ∫ t in γ.a..γ.b,
        planeY (γ.unitTangent t) * derivWithin (fun u ↦ planeX (γ.unitTangent u)) γ.domain t := by
  let Tx : ℝ → ℝ := fun t ↦ planeX (γ.unitTangent t)
  let Ty : ℝ → ℝ := fun t ↦ planeY (γ.unitTangent t)
  have hTx_cd : ContDiffOn ℝ ∞ Tx γ.domain :=
    contDiff_planeX.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent
  have hTy_cd : ContDiffOn ℝ ∞ Ty γ.domain :=
    contDiff_planeY.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent
  have hTx_diff : DifferentiableOn ℝ Tx γ.domain := hTx_cd.differentiableOn (by simp)
  have hTx'_cont : ContinuousOn (derivWithin Tx γ.domain) γ.domain :=
    (hTx_cd.derivWithin γ.toCurve.uniqueDiffOn_domain
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn
  have hx'_cont : ContinuousOn (derivWithin γ.toCurve.x γ.domain) γ.domain :=
    (continuous_planeX.comp_continuousOn γ.toCurve.continuousOn_vel).congr fun t ht ↦
      γ.toCurve.derivWithin_x ht
  have hderiv_phi_x : ∀ t ∈ γ.domain,
      derivWithin (unitrackMap γ).toCurve.x γ.domain t =
        derivWithin γ.toCurve.x γ.domain t + derivWithin Tx γ.domain t := fun t ht ↦ by
    have hfun : EqOn (unitrackMap γ).toCurve.x (fun u ↦ γ.toCurve.x u + Tx u - 1) γ.domain :=
      fun u _ ↦ unitrackMap_x γ u
    have hd1 : HasDerivWithinAt γ.toCurve.x (derivWithin γ.toCurve.x γ.domain t) γ.domain t :=
      (γ.toCurve.differentiableOn_x t ht).hasDerivWithinAt
    have hd2 : HasDerivWithinAt Tx (derivWithin Tx γ.domain t) γ.domain t :=
      (hTx_diff t ht).hasDerivWithinAt
    have hd : HasDerivWithinAt (fun u ↦ γ.toCurve.x u + Tx u - 1)
        (derivWithin γ.toCurve.x γ.domain t + derivWithin Tx γ.domain t) γ.domain t := by
      convert (hd1.add hd2).sub (hasDerivWithinAt_const t γ.domain (1 : ℝ)) using 1
      ring
    exact (hd.congr hfun (hfun ht)).derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)
  have hcross_eq : ∀ t ∈ γ.domain,
      γ.toCurve.y t * derivWithin Tx γ.domain t + Ty t * derivWithin γ.toCurve.x γ.domain t =
        γ.toCurve.y t * derivWithin Tx γ.domain t + derivWithin γ.toCurve.y γ.domain t * Tx t :=
    fun t ht ↦ by
      have h1 : Ty t * derivWithin γ.toCurve.x γ.domain t =
          derivWithin γ.toCurve.y γ.domain t * Tx t := by
        change planeY (γ.toCurve.unitTangent t) * derivWithin γ.toCurve.x γ.toCurve.domain t =
          derivWithin γ.toCurve.y γ.toCurve.domain t * planeX (γ.toCurve.unitTangent t)
        rw [ImmersedPlanarCurve.unitTangent_def, planeY_smul, planeX_smul,
          ← γ.toCurve.derivWithin_y ht, ← γ.toCurve.derivWithin_x ht]
        ring
      linarith
  have hibp_int : IntervalIntegrable
      (fun t ↦ γ.toCurve.y t * derivWithin Tx γ.domain t +
        derivWithin γ.toCurve.y γ.domain t * Tx t) volume γ.a γ.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le γ.hab.le]
    have hy'_cont : ContinuousOn (derivWithin γ.toCurve.y γ.domain) γ.domain :=
      (continuous_planeY.comp_continuousOn γ.toCurve.continuousOn_vel).congr fun t ht ↦
        γ.toCurve.derivWithin_y ht
    exact (γ.toCurve.continuousOn_y.mul hTx'_cont).add (hy'_cont.mul hTx_cd.continuousOn)
  have hibp : ∫ t in γ.a..γ.b,
      (γ.toCurve.y t * derivWithin Tx γ.domain t +
        derivWithin γ.toCurve.y γ.domain t * Tx t) = 0 := by
    have hprod_deriv : ∀ t ∈ Ioo γ.a γ.b,
        HasDerivWithinAt (fun u ↦ γ.toCurve.y u * Tx u)
          (γ.toCurve.y t * derivWithin Tx γ.domain t + derivWithin γ.toCurve.y γ.domain t * Tx t)
          (Ioi t) t := fun t ht ↦ by
      have hdom : γ.domain ∈ 𝓝[>] t :=
        mem_nhdsWithin.mpr ⟨Iio γ.b, isOpen_Iio, ht.2, fun u hu ↦ ⟨ht.1.le.trans hu.2.le, hu.1.le⟩⟩
      have hmul := (((γ.toCurve.differentiableOn_y t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom).mul
        (((hTx_diff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom)
      convert hmul using 1; exact add_comm _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le γ.hab.le
      (γ.toCurve.continuousOn_y.mul hTx_cd.continuousOn) hprod_deriv hibp_int]
    have hya : γ.toCurve.y γ.a = 0 := γ.y_a
    have hyb : γ.toCurve.y γ.b = 0 := γ.y_b
    change γ.toCurve.y γ.b * Tx γ.b - γ.toCurve.y γ.a * Tx γ.a = 0
    simp [hya, hyb]
  have hi1 : IntervalIntegrable (fun t ↦ γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t)
      volume γ.a γ.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le γ.hab.le]; exact γ.toCurve.continuousOn_y.mul hx'_cont
  have hi2 : IntervalIntegrable (fun t ↦ Ty t * derivWithin Tx γ.domain t) volume γ.a γ.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le γ.hab.le]; exact hTy_cd.continuousOn.mul hTx'_cont
  have hphi_eq : ∀ t ∈ γ.domain,
      (unitrackMap γ).toCurve.y t * derivWithin (unitrackMap γ).toCurve.x γ.domain t =
        γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t +
        (γ.toCurve.y t * derivWithin Tx γ.domain t + derivWithin γ.toCurve.y γ.domain t * Tx t) +
        Ty t * derivWithin Tx γ.domain t := fun t ht ↦ by
    have hy_eq : (unitrackMap γ).toCurve.y t = γ.toCurve.y t + Ty t := by
      change (unitrackMap γ).y t = _; rw [unitrackMap_y, bicycleMap_y]; rfl
    rw [hy_eq, hderiv_phi_x t ht]
    have hcr := hcross_eq t ht
    linarith [show (γ.toCurve.y t + Ty t) * (derivWithin γ.toCurve.x γ.domain t +
        derivWithin Tx γ.domain t) =
      γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t +
        (γ.toCurve.y t * derivWithin Tx γ.domain t + Ty t * derivWithin γ.toCurve.x γ.domain t) +
        Ty t * derivWithin Tx γ.domain t by ring]
  rw [orientedArea_def, orientedArea_def]
  change (∫ t in γ.a..γ.b,
      (unitrackMap γ).toCurve.y t * derivWithin (unitrackMap γ).toCurve.x γ.domain t) -
      (∫ t in γ.a..γ.b, γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t) = _
  have hcongr : ∫ t in γ.a..γ.b,
      (unitrackMap γ).toCurve.y t * derivWithin (unitrackMap γ).toCurve.x γ.domain t =
      ∫ t in γ.a..γ.b, (γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t +
        (γ.toCurve.y t * derivWithin Tx γ.domain t + derivWithin γ.toCurve.y γ.domain t * Tx t) +
        Ty t * derivWithin Tx γ.domain t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le γ.hab.le] at ht; exact hphi_eq t ht
  rw [hcongr, intervalIntegral.integral_add (hi1.add hibp_int) hi2,
    intervalIntegral.integral_add hi1 hibp_int, hibp, add_zero]
  change (∫ t in γ.a..γ.b, γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t) +
      (∫ t in γ.a..γ.b, Ty t * derivWithin Tx γ.domain t) -
      (∫ t in γ.a..γ.b, γ.toCurve.y t * derivWithin γ.toCurve.x γ.domain t) = _
  ring

/-- **Theorem C (turning-number formula)**: If `γ ∈ Y` admits a `C^1` turning angle `θ` with
`γ.unitTangent t = (cos (θ t), sin (θ t))`, then
`orientedArea (φ γ) - orientedArea γ = -(θ b - θ a) / 2`. -/
theorem orientedArea_unitrackMap_of_turning_angle (γ : HorizontalUnitrack) (θ : ℝ → ℝ)
    (hθ_cd : ContDiffOn ℝ 1 θ γ.domain)
    (hθ_eq : ∀ t ∈ γ.domain, γ.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t))) :
    orientedArea (unitrackMap γ).toCurve.1 - orientedArea γ.toCurve.1 =
      -(θ γ.b - θ γ.a) / 2 := by
  rw [orientedArea_unitrackMap_sub]
  have hθ_diff : DifferentiableOn ℝ θ γ.domain := hθ_cd.differentiableOn one_ne_zero
  have hθ'_cont : ContinuousOn (derivWithin θ γ.domain) γ.domain :=
    hθ_cd.continuousOn_derivWithin γ.toCurve.uniqueDiffOn_domain le_rfl
  let F : ℝ → ℝ := fun t ↦ -(θ t - Real.sin (θ t) * Real.cos (θ t)) / 2
  have hF_cont : ContinuousOn F γ.domain :=
    ((hθ_cd.continuousOn.sub ((Real.continuous_sin.comp_continuousOn hθ_cd.continuousOn).mul
      (Real.continuous_cos.comp_continuousOn hθ_cd.continuousOn))).neg).div_const 2
  have hTx'_eq : ∀ t ∈ γ.domain,
      derivWithin (fun u ↦ planeX (γ.unitTangent u)) γ.domain t =
        -Real.sin (θ t) * derivWithin θ γ.domain t := by
    intro t ht
    have hcongr : EqOn (fun u ↦ planeX (γ.unitTangent u)) (fun u ↦ Real.cos (θ u)) γ.domain :=
      fun u hu ↦ by
        change planeX (γ.unitTangent u) = Real.cos (θ u)
        rw [hθ_eq u hu, planeX_planePt]
    have hd : HasDerivWithinAt (fun u ↦ Real.cos (θ u))
        (-Real.sin (θ t) * derivWithin θ γ.domain t) γ.domain t :=
      (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_diff t ht).hasDerivWithinAt
    exact (hd.congr hcongr (hcongr ht)).derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)
  have hint : IntervalIntegrable
      (fun t ↦ planeY (γ.unitTangent t) *
        derivWithin (fun u ↦ planeX (γ.unitTangent u)) γ.domain t)
      volume γ.a γ.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le γ.hab.le]
    have hTy_cont : ContinuousOn (fun t ↦ planeY (γ.unitTangent t)) γ.domain :=
      continuous_planeY.comp_continuousOn γ.toCurve.continuousOn_unitTangent
    have hTx'_cont : ContinuousOn
        (derivWithin (fun u ↦ planeX (γ.unitTangent u)) γ.domain) γ.domain :=
      (((Real.continuous_sin.comp_continuousOn hθ_cd.continuousOn).neg).mul hθ'_cont).congr
        fun t ht ↦ by
          dsimp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
          exact hTx'_eq t ht
    exact hTy_cont.mul hTx'_cont
  have hF_deriv : ∀ t ∈ Ioo γ.a γ.b,
      HasDerivWithinAt F
        (planeY (γ.unitTangent t) * derivWithin (fun u ↦ planeX (γ.unitTangent u)) γ.domain t)
        (Ioi t) t := by
    intro t ht
    have htd : t ∈ γ.domain := Ioo_subset_Icc_self ht
    have hdom : γ.domain ∈ 𝓝[>] t :=
      mem_nhdsWithin.mpr ⟨Iio γ.b, isOpen_Iio, ht.2, fun u hu ↦ ⟨ht.1.le.trans hu.2.le, hu.1.le⟩⟩
    have hθ_hd : HasDerivWithinAt θ (derivWithin θ γ.domain t) (Ioi t) t :=
      ((hθ_diff t htd).hasDerivWithinAt).mono_of_mem_nhdsWithin hdom
    have hsin : HasDerivWithinAt (fun u ↦ Real.sin (θ u))
        (Real.cos (θ t) * derivWithin θ γ.domain t) (Ioi t) t :=
      (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθ_hd
    have hcos : HasDerivWithinAt (fun u ↦ Real.cos (θ u))
        (-Real.sin (θ t) * derivWithin θ γ.domain t) (Ioi t) t :=
      (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθ_hd
    have hcomb := ((hθ_hd.sub (hsin.mul hcos)).neg).div_const 2
    convert hcomb using 1
    rw [hθ_eq t htd, planeY_planePt, hTx'_eq t htd]
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    calc
      Real.sin (θ t) * (-Real.sin (θ t) * derivWithin θ γ.domain t)
          = -(1 - (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2)) / 2 *
              derivWithin θ γ.domain t := by rw [← hsc]; ring
      _ = -(derivWithin θ γ.domain t -
            (Real.cos (θ t) * derivWithin θ γ.domain t * Real.cos (θ t) +
              Real.sin (θ t) * (-Real.sin (θ t) * derivWithin θ γ.domain t))) / 2 := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le γ.hab.le hF_cont
    (fun t ht ↦ hF_deriv t ht) hint
  rw [hftc]
  have hsin_a : Real.sin (θ γ.a) = 0 := by
    have ha := hθ_eq γ.a γ.toCurve.a_mem_domain
    rw [γ.unitTangent_a] at ha
    simpa using (congrArg planeY ha).symm
  have hsin_b : Real.sin (θ γ.b) = 0 := by
    have hb := hθ_eq γ.b γ.toCurve.b_mem_domain
    rw [γ.unitTangent_b] at hb
    simpa using (congrArg planeY hb).symm
  change F γ.b - F γ.a = -(θ γ.b - θ γ.a) / 2
  simp only [F, hsin_a, hsin_b, zero_mul, sub_zero]
  ring

private theorem turningAngle_arctan_of_x_deriv_pos (γ : HorizontalUnitrack)
    (hxpos : ∀ t ∈ γ.domain, 0 < derivWithin γ.toCurve.x γ.domain t) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ γ.domain ∧
      (∀ t ∈ γ.domain, γ.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t))) ∧
      θ γ.a = 0 ∧ θ γ.b = 0 := by
  let Tx : ℝ → ℝ := fun t ↦ planeX (γ.unitTangent t)
  let Ty : ℝ → ℝ := fun t ↦ planeY (γ.unitTangent t)
  let θ : ℝ → ℝ := fun t ↦ Real.arctan (Ty t / Tx t)
  have hTx_pos : ∀ t ∈ γ.domain, 0 < Tx t := fun t ht ↦ by
    change 0 < planeX (γ.toCurve.unitTangent t)
    rw [ImmersedPlanarCurve.unitTangent_def, planeX_smul, ← γ.toCurve.derivWithin_x ht]
    exact mul_pos (inv_pos.mpr (γ.toCurve.norm_vel_pos ht)) (hxpos t ht)
  have hθ_cd : ContDiffOn ℝ 1 θ γ.domain :=
    ((Real.contDiff_arctan (n := ∞)).comp_contDiffOn
      ((contDiff_planeY.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent).div
        (contDiff_planeX.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent)
        fun t ht ↦ (hTx_pos t ht).ne')).of_le (by simp)
  have hθ_eq : ∀ t ∈ γ.domain, γ.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t)) := by
    intro t ht
    have hnorm : Tx t ^ 2 + Ty t ^ 2 = 1 := by
      have h1 : ‖γ.toCurve.unitTangent t‖ ^ 2 = 1 := by
        rw [γ.toCurve.norm_unitTangent ht, one_pow]
      rwa [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
    have hTx_ne : Tx t ≠ 0 := (hTx_pos t ht).ne'
    have hden : 1 + (Ty t / Tx t) ^ 2 = (Tx t)⁻¹ ^ 2 := by field_simp; linarith
    have hsqrt : √(1 + (Ty t / Tx t) ^ 2) = (Tx t)⁻¹ := by
      rw [hden, Real.sqrt_sq (inv_pos.mpr (hTx_pos t ht)).le]
    have hcos : Real.cos (θ t) = Tx t := by
      change Real.cos (Real.arctan (Ty t / Tx t)) = Tx t
      rw [Real.cos_arctan, hsqrt, one_div, inv_inv]
    have hsin : Real.sin (θ t) = Ty t := by
      change Real.sin (Real.arctan (Ty t / Tx t)) = Ty t
      rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ hTx_ne]
    exact planePt_ext hcos.symm hsin.symm
  exact ⟨θ, hθ_cd, hθ_eq, by simp [θ, Tx, Ty, γ.unitTangent_a],
    by simp [θ, Tx, Ty, γ.unitTangent_b]⟩

/-- **Theorem C (graph / zero-turning case)**: If `x'(t) > 0` on `[γ.a, γ.b]`, then the oriented
area is preserved by `φ`. -/
theorem orientedArea_unitrackMap_eq_of_x_deriv_pos (γ : HorizontalUnitrack)
    (hxpos : ∀ t ∈ γ.domain, 0 < derivWithin γ.toCurve.x γ.domain t) :
    orientedArea (unitrackMap γ).toCurve.1 = orientedArea γ.toCurve.1 := by
  obtain ⟨θ, hθ_cd, hθ_eq, hθa, hθb⟩ := turningAngle_arctan_of_x_deriv_pos γ hxpos
  have hdiff := orientedArea_unitrackMap_of_turning_angle γ θ hθ_cd hθ_eq
  rw [hθa, hθb, sub_zero, neg_zero, zero_div] at hdiff
  linarith

/-- **Turning-angle propagation**: if `γ ∈ Y` has a `C^1` turning angle `θ`, then `φ(γ)` admits
a `C^1` turning angle `θ'` with the same endpoint values `θ' γ.a = θ γ.a` and `θ' γ.b = θ γ.b`. -/
theorem exists_turningAngle_unitrackMap (γ : HorizontalUnitrack) (θ : ℝ → ℝ)
    (hθ_cd : ContDiffOn ℝ 1 θ γ.domain)
    (hθ_eq : ∀ t ∈ γ.domain, γ.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t))) :
    ∃ θ' : ℝ → ℝ, ContDiffOn ℝ 1 θ' γ.domain ∧
      (∀ t ∈ γ.domain,
        (unitrackMap γ).unitTangent t = planePt (Real.cos (θ' t)) (Real.sin (θ' t))) ∧
      θ' γ.a = θ γ.a ∧ θ' γ.b = θ γ.b := by
  let φγ := (unitrackMap γ).toCurve
  let ux : ℝ → ℝ := fun t ↦ planeX (φγ.unitTangent t)
  let uy : ℝ → ℝ := fun t ↦ planeY (φγ.unitTangent t)
  let Wx : ℝ → ℝ := fun t ↦ Real.cos (θ t) * ux t + Real.sin (θ t) * uy t
  let Wy : ℝ → ℝ := fun t ↦ -Real.sin (θ t) * ux t + Real.cos (θ t) * uy t
  let θ' : ℝ → ℝ := fun t ↦ θ t + Real.arctan (Wy t / Wx t)
  have hWx_pos : ∀ t ∈ γ.domain, 0 < Wx t := by
    intro t ht
    have hwx_eq : Wx t = ⟪γ.toCurve.unitTangent t, φγ.unitTangent t⟫ := by
      rw [inner_eq_planeX_mul_add_planeY_mul]
      change Real.cos (θ t) * ux t + Real.sin (θ t) * uy t =
        planeX (γ.unitTangent t) * ux t + planeY (γ.unitTangent t) * uy t
      rw [hθ_eq t ht, planeX_planePt, planeY_planePt]
    have hvel_phi : φγ.vel t =
        γ.toCurve.vel t + derivWithin γ.toCurve.unitTangent γ.toCurve.domain t := by
      change (unitrackMapCurve γ.toCurve).vel t = _
      rw [vel_unitrackMapCurve γ.toCurve ht, bicycleMap_vel γ.toCurve ht]
    have hvel_c : γ.toCurve.vel t = ‖γ.toCurve.vel t‖ • γ.toCurve.unitTangent t := by
      rw [ImmersedPlanarCurve.unitTangent_def, smul_smul,
        mul_inv_cancel₀ (γ.toCurve.norm_vel_pos ht).ne', one_smul]
    have hinner_vel : ⟪γ.toCurve.unitTangent t, φγ.vel t⟫ = ‖γ.toCurve.vel t‖ := by
      conv_lhs => rw [hvel_phi, inner_add_right, hvel_c, inner_smul_right]
      rw [real_inner_self_eq_norm_sq, γ.toCurve.norm_unitTangent ht, one_pow, mul_one,
        γ.toCurve.inner_unitTangent_derivWithin_unitTangent_eq_zero ht, add_zero]
    rw [hwx_eq]
    nth_rw 2 [ImmersedPlanarCurve.unitTangent_def]
    rw [inner_smul_right, hinner_vel]
    exact mul_pos (inv_pos.mpr (φγ.norm_vel_pos ht)) (γ.toCurve.norm_vel_pos ht)
  have hcos_cd : ContDiffOn ℝ 1 (fun t ↦ Real.cos (θ t)) γ.domain :=
    (Real.contDiff_cos (n := 1)).comp_contDiffOn hθ_cd
  have hsin_cd : ContDiffOn ℝ 1 (fun t ↦ Real.sin (θ t)) γ.domain :=
    (Real.contDiff_sin (n := 1)).comp_contDiffOn hθ_cd
  have hux_cd : ContDiffOn ℝ 1 ux γ.domain :=
    (contDiff_planeX.comp_contDiffOn φγ.contDiffOn_unitTangent).of_le (by simp)
  have huy_cd : ContDiffOn ℝ 1 uy γ.domain :=
    (contDiff_planeY.comp_contDiffOn φγ.contDiffOn_unitTangent).of_le (by simp)
  have hθ'_cd : ContDiffOn ℝ 1 θ' γ.domain :=
    hθ_cd.add ((Real.contDiff_arctan (n := 1)).comp_contDiffOn
      (((hsin_cd.neg.mul hux_cd).add (hcos_cd.mul huy_cd)).div
        ((hcos_cd.mul hux_cd).add (hsin_cd.mul huy_cd)) fun t ht ↦ (hWx_pos t ht).ne'))
  have hθ'_eq : ∀ t ∈ γ.domain,
      (unitrackMap γ).unitTangent t = planePt (Real.cos (θ' t)) (Real.sin (θ' t)) := fun t ht ↦ by
    have hu_sq : ux t ^ 2 + uy t ^ 2 = 1 := by
      have h1 : ‖φγ.unitTangent t‖ ^ 2 = 1 := by rw [φγ.norm_unitTangent ht, one_pow]
      rwa [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    have hW_sq : Wx t ^ 2 + Wy t ^ 2 = 1 := by
      calc Wx t ^ 2 + Wy t ^ 2
          = (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) * (ux t ^ 2 + uy t ^ 2) := by ring
        _ = 1 := by rw [hsc, hu_sq, mul_one]
    have hWx_ne : Wx t ≠ 0 := (hWx_pos t ht).ne'
    have hden : 1 + (Wy t / Wx t) ^ 2 = (Wx t)⁻¹ ^ 2 := by field_simp; linarith
    have hsqrt : √(1 + (Wy t / Wx t) ^ 2) = (Wx t)⁻¹ := by
      rw [hden, Real.sqrt_sq (inv_pos.mpr (hWx_pos t ht)).le]
    have hca : Real.cos (Real.arctan (Wy t / Wx t)) = Wx t := by
      rw [Real.cos_arctan, hsqrt, one_div, inv_inv]
    have hsa : Real.sin (Real.arctan (Wy t / Wx t)) = Wy t := by
      rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ hWx_ne]
    have hcos' : Real.cos (θ' t) = ux t := by
      dsimp [θ']; rw [Real.cos_add, hca, hsa]
      calc Real.cos (θ t) * Wx t - Real.sin (θ t) * Wy t
          = (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) * ux t := by dsimp [Wx, Wy]; ring
        _ = ux t := by rw [hsc, one_mul]
    have hsin' : Real.sin (θ' t) = uy t := by
      dsimp [θ']; rw [Real.sin_add, hca, hsa]
      calc Real.sin (θ t) * Wx t + Real.cos (θ t) * Wy t
          = (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) * uy t := by dsimp [Wx, Wy]; ring
        _ = uy t := by rw [hsc, one_mul]
    rw [hcos', hsin']; exact (planePt_eta (φγ.unitTangent t)).symm
  have hWy_end : ∀ t ∈ γ.domain, γ.unitTangent t = planePt 1 0 →
      (unitrackMap γ).unitTangent t = planePt 1 0 → Wy t = 0 := fun t ht h1 h2 ↦ by
    have hth := hθ_eq t ht; rw [h1] at hth
    have hc : Real.cos (θ t) = 1 := by simpa using congrArg planeX hth.symm
    have hs : Real.sin (θ t) = 0 := by simpa using congrArg planeY hth.symm
    have hux : ux t = 1 := by change planeX ((unitrackMap γ).unitTangent t) = 1; rw [h2]; rfl
    have huy : uy t = 0 := by change planeY ((unitrackMap γ).unitTangent t) = 0; rw [h2]; rfl
    simp [Wy, hs, hc, hux, huy]
  have hWya := hWy_end γ.a γ.toCurve.a_mem_domain γ.unitTangent_a (unitrackMap γ).unitTangent_a
  have hWyb := hWy_end γ.b γ.toCurve.b_mem_domain γ.unitTangent_b (unitrackMap γ).unitTangent_b
  refine ⟨θ', hθ'_cd, hθ'_eq, ?_, ?_⟩ <;> simp [θ', hWya, hWyb]

private theorem exists_turningAngle_and_orientedArea_unitrackIter (γ₀ : HorizontalUnitrack)
    (θ : ℝ → ℝ) (hθ_cd : ContDiffOn ℝ 1 θ γ₀.domain)
    (hθ_eq : ∀ t ∈ γ₀.domain, γ₀.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t))) :
    ∀ n : ℕ, ∃ θn : ℝ → ℝ, ContDiffOn ℝ 1 θn γ₀.domain ∧
      (∀ t ∈ γ₀.domain,
        (unitrackIter γ₀ n).unitTangent t = planePt (Real.cos (θn t)) (Real.sin (θn t))) ∧
      θn γ₀.a = θ γ₀.a ∧ θn γ₀.b = θ γ₀.b ∧
      orientedArea (unitrackIter γ₀ n).toCurve.1 =
        orientedArea γ₀.toCurve.1 - (n : ℝ) * (θ γ₀.b - θ γ₀.a) / 2
  | 0 => ⟨θ, hθ_cd, hθ_eq, rfl, rfl, by simp⟩
  | n + 1 => by
    obtain ⟨θn, hcd, heq, ha, hb, harea⟩ :=
      exists_turningAngle_and_orientedArea_unitrackIter γ₀ θ hθ_cd hθ_eq n
    have hcd_n : ContDiffOn ℝ 1 θn (unitrackIter γ₀ n).domain := by
      simpa only [unitrackIter_domain] using hcd
    have heq_n : ∀ t ∈ (unitrackIter γ₀ n).domain,
        (unitrackIter γ₀ n).unitTangent t = planePt (Real.cos (θn t)) (Real.sin (θn t)) := by
      simpa only [unitrackIter_domain] using heq
    obtain ⟨θ', hcd', heq', ha', hb'⟩ :=
      exists_turningAngle_unitrackMap (unitrackIter γ₀ n) θn hcd_n heq_n
    have hstep := orientedArea_unitrackMap_of_turning_angle (unitrackIter γ₀ n) θn hcd_n heq_n
    have ha_n : (unitrackIter γ₀ n).a = γ₀.a := unitrackIter_a γ₀ n
    have hb_n : (unitrackIter γ₀ n).b = γ₀.b := unitrackIter_b γ₀ n
    simp only [ha_n, hb_n, ha, hb] at hstep ha' hb'
    refine ⟨θ', by simpa only [unitrackIter_domain] using hcd',
      by simpa only [unitrackIter_domain, unitrackIter_succ] using heq', ha', hb', ?_⟩
    rw [unitrackIter_succ]; push_cast; linarith

/-- **Theorem C (all-iterate turning-number formula)**: if `γ₀ ∈ Y` admits a `C^1` turning angle
`θ`, then for every `n ∈ ℕ`,
`orientedArea (φ^n γ₀) = orientedArea γ₀ - n * (θ b - θ a) / 2`. -/
theorem orientedArea_unitrackIter_of_turning_angle (γ₀ : HorizontalUnitrack) (θ : ℝ → ℝ)
    (hθ_cd : ContDiffOn ℝ 1 θ γ₀.domain)
    (hθ_eq : ∀ t ∈ γ₀.domain, γ₀.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t)))
    (n : ℕ) :
    orientedArea (unitrackIter γ₀ n).toCurve.1 =
      orientedArea γ₀.toCurve.1 - (n : ℝ) * (θ γ₀.b - θ γ₀.a) / 2 := by
  obtain ⟨_, _, _, _, _, harea⟩ :=
    exists_turningAngle_and_orientedArea_unitrackIter γ₀ θ hθ_cd hθ_eq n
  exact harea

/-- **Theorem C (all-iterate graph / zero-turning invariance)**: if `x'(t) > 0` on
`[γ₀.a, γ₀.b]`, then `orientedArea (φ^n γ₀) = orientedArea γ₀` for all `n ∈ ℕ`. -/
theorem orientedArea_unitrackIter_eq_of_x_deriv_pos (γ₀ : HorizontalUnitrack)
    (hxpos : ∀ t ∈ γ₀.domain, 0 < derivWithin γ₀.toCurve.x γ₀.domain t) (n : ℕ) :
    orientedArea (unitrackIter γ₀ n).toCurve.1 = orientedArea γ₀.toCurve.1 := by
  obtain ⟨θ, hθ_cd, hθ_eq, hθa, hθb⟩ := turningAngle_arctan_of_x_deriv_pos γ₀ hxpos
  have harea := orientedArea_unitrackIter_of_turning_angle γ₀ θ hθ_cd hθ_eq n
  rw [hθa, hθb, sub_zero, mul_zero, zero_div, sub_zero] at harea
  exact harea

/-! ### Existence of turning angle and general turning-number formula -/

private theorem hasDerivWithinAt_integral_of_continuousOn {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ x in a..u, f x) (f t) (Icc a b) t := by
  have hint : IntervalIntegrable f volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact hf.mono fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
  have hae : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · have hab' : t < b := hta ▸ hab
    have hcont : ContinuousWithinAt f (Ioi t) t := by
      change Tendsto f (𝓝[Ioi t] t) (𝓝 (f t))
      rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds hab'))]
      exact (hf t ht).mono fun u hu ↦ ⟨hta ▸ hu.2.le, hu.1⟩
    have hmeas : StronglyMeasurableAtFilter f (𝓝[>] t) := ⟨Icc a b, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hab')] with u h1 h2
      exact ⟨hta ▸ h1.le, h2⟩, hae⟩
    have hd : HasDerivWithinAt (fun u ↦ ∫ x in a..u, f x) (f t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
    exact hd.mono fun u hu ↦ hta ▸ hu.1
  · rcases eq_or_lt_of_le ht.2 with htb | htb
    · have hab' : a < t := htb ▸ hab
      have hcont : ContinuousWithinAt f (Iic t) t := by
        change Tendsto f (𝓝[Iic t] t) (𝓝 (f t))
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ici_mem_nhds hab'))]
        exact (hf t ht).mono fun u hu ↦ ⟨hu.1, htb ▸ hu.2⟩
      have hmeas : StronglyMeasurableAtFilter f (𝓝[≤] t) := ⟨Icc a b, by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hab')] with u h1 h2
        exact ⟨h2, htb ▸ h1⟩, hae⟩
      have hd : HasDerivWithinAt (fun u ↦ ∫ x in a..u, f x) (f t) (Iic t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
      exact hd.mono fun u hu ↦ htb ▸ hu.2
    · have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
      exact (intervalIntegral.integral_hasDerivAt_right hint ⟨Icc a b, hnhds, hae⟩
        ((hf t ht).continuousAt hnhds)).hasDerivWithinAt

/-- Every horizontal unitrack `γ ∈ Y` admits a `C^∞` turning angle `θ` on `[γ.a, γ.b]` with
`θ(a) = 0` and `γ.unitTangent t = (cos (θ t), sin (θ t))`. -/
theorem exists_turningAngle (γ : HorizontalUnitrack) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ γ.domain ∧ θ γ.a = 0 ∧
      ∀ t ∈ γ.domain, γ.unitTangent t = planePt (Real.cos (θ t)) (Real.sin (θ t)) := by
  let Tx : ℝ → ℝ := fun t ↦ planeX (γ.unitTangent t)
  let Ty : ℝ → ℝ := fun t ↦ planeY (γ.unitTangent t)
  let dθ : ℝ → ℝ := fun u ↦ Tx u * derivWithin Ty γ.domain u - Ty u * derivWithin Tx γ.domain u
  let θ : ℝ → ℝ := fun t ↦ ∫ u in γ.a..t, dθ u
  have hTx_cd : ContDiffOn ℝ ∞ Tx γ.domain :=
    contDiff_planeX.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent
  have hTy_cd : ContDiffOn ℝ ∞ Ty γ.domain :=
    contDiff_planeY.comp_contDiffOn γ.toCurve.contDiffOn_unitTangent
  have hTx'_cd : ContDiffOn ℝ ∞ (derivWithin Tx γ.domain) γ.domain :=
    hTx_cd.derivWithin γ.toCurve.uniqueDiffOn_domain (by simp)
  have hTy'_cd : ContDiffOn ℝ ∞ (derivWithin Ty γ.domain) γ.domain :=
    hTy_cd.derivWithin γ.toCurve.uniqueDiffOn_domain (by simp)
  have hdθ_cd : ContDiffOn ℝ ∞ dθ γ.domain := (hTx_cd.mul hTy'_cd).sub (hTy_cd.mul hTx'_cd)
  have hθ_hd : ∀ t ∈ γ.domain, HasDerivWithinAt θ (dθ t) γ.domain t := fun t ht ↦
    hasDerivWithinAt_integral_of_continuousOn γ.hab hdθ_cd.continuousOn ht
  have hθ_cd : ContDiffOn ℝ ∞ θ γ.domain :=
    (contDiffOn_infty_iff_derivWithin γ.toCurve.uniqueDiffOn_domain).2
      ⟨fun t ht ↦ (hθ_hd t ht).differentiableWithinAt,
        hdθ_cd.congr fun t ht ↦ (hθ_hd t ht).derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)⟩
  have hθa : θ γ.a = 0 := intervalIntegral.integral_same
  have h_sq : ∀ t ∈ γ.domain, Tx t ^ 2 + Ty t ^ 2 = 1 := fun t ht ↦ by
    have h1 : ‖γ.toCurve.unitTangent t‖ ^ 2 = 1 := by rw [γ.toCurve.norm_unitTangent ht, one_pow]
    rwa [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
  have hTx_diff : DifferentiableOn ℝ Tx γ.domain := hTx_cd.differentiableOn (by simp)
  have hTy_diff : DifferentiableOn ℝ Ty γ.domain := hTy_cd.differentiableOn (by simp)
  have h_ortho : ∀ t ∈ γ.domain,
      Tx t * derivWithin Tx γ.domain t + Ty t * derivWithin Ty γ.domain t = 0 := fun t ht ↦ by
    have hdsum := ((hTx_diff t ht).hasDerivWithinAt.mul (hTx_diff t ht).hasDerivWithinAt).add
      ((hTy_diff t ht).hasDerivWithinAt.mul (hTy_diff t ht).hasDerivWithinAt)
    have heq : EqOn (fun u ↦ Tx u * Tx u + Ty u * Ty u) (fun _ ↦ (1 : ℝ)) γ.domain :=
      fun u hu ↦ by linarith [h_sq u hu]
    have hd0 : HasDerivWithinAt (fun u ↦ Tx u * Tx u + Ty u * Ty u) 0 γ.domain t :=
      (hasDerivWithinAt_const t γ.domain (1 : ℝ)).congr heq (heq ht)
    have hd1 : derivWithin (fun u ↦ Tx u * Tx u + Ty u * Ty u) γ.domain t =
        (derivWithin Tx γ.domain t * Tx t + Tx t * derivWithin Tx γ.domain t) +
          (derivWithin Ty γ.domain t * Ty t + Ty t * derivWithin Ty γ.domain t) :=
      hdsum.derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)
    have hd2 := hd0.derivWithin (γ.toCurve.uniqueDiffOn_domain t ht)
    linarith
  have hdx_eq : ∀ t ∈ γ.domain, derivWithin Tx γ.domain t + Ty t * dθ t = 0 := fun t ht ↦ by
    have hsq := h_sq t ht; have hort := h_ortho t ht; dsimp [dθ]
    calc _ = (1 - (Tx t ^ 2 + Ty t ^ 2)) * derivWithin Tx γ.domain t +
              Tx t * (Tx t * derivWithin Tx γ.domain t + Ty t * derivWithin Ty γ.domain t) := by
                ring
      _ = 0 := by rw [hsq, hort]; ring
  have hdy_eq : ∀ t ∈ γ.domain, derivWithin Ty γ.domain t - Tx t * dθ t = 0 := fun t ht ↦ by
    have hsq := h_sq t ht; have hort := h_ortho t ht; dsimp [dθ]
    calc _ = (1 - (Tx t ^ 2 + Ty t ^ 2)) * derivWithin Ty γ.domain t +
              Ty t * (Tx t * derivWithin Tx γ.domain t + Ty t * derivWithin Ty γ.domain t) := by
                ring
      _ = 0 := by rw [hsq, hort]; ring
  let p : ℝ → ℝ := fun t ↦ Tx t * Real.cos (θ t) + Ty t * Real.sin (θ t)
  let q : ℝ → ℝ := fun t ↦ Ty t * Real.cos (θ t) - Tx t * Real.sin (θ t)
  have hp_hd : ∀ t ∈ γ.domain, HasDerivWithinAt p 0 γ.domain t := fun t ht ↦ by
    have hp' : HasDerivWithinAt p
        ((derivWithin Tx γ.domain t * Real.cos (θ t) + Tx t * (-Real.sin (θ t) * dθ t)) +
          (derivWithin Ty γ.domain t * Real.sin (θ t) + Ty t * (Real.cos (θ t) * dθ t)))
        γ.domain t :=
      ((hTx_diff t ht).hasDerivWithinAt.mul
        ((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht))).add
        ((hTy_diff t ht).hasDerivWithinAt.mul
          ((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht)))
    have h0 :
        (derivWithin Tx γ.domain t * Real.cos (θ t) + Tx t * (-Real.sin (θ t) * dθ t)) +
          (derivWithin Ty γ.domain t * Real.sin (θ t) + Ty t * (Real.cos (θ t) * dθ t)) = 0 := by
      calc _ = (derivWithin Tx γ.domain t + Ty t * dθ t) * Real.cos (θ t) +
            (derivWithin Ty γ.domain t - Tx t * dθ t) * Real.sin (θ t) := by ring
        _ = 0 := by rw [hdx_eq t ht, hdy_eq t ht]; ring
    exact h0 ▸ hp'
  have hq_hd : ∀ t ∈ γ.domain, HasDerivWithinAt q 0 γ.domain t := fun t ht ↦ by
    have hq' : HasDerivWithinAt q
        ((derivWithin Ty γ.domain t * Real.cos (θ t) + Ty t * (-Real.sin (θ t) * dθ t)) -
          (derivWithin Tx γ.domain t * Real.sin (θ t) + Tx t * (Real.cos (θ t) * dθ t)))
        γ.domain t :=
      ((hTy_diff t ht).hasDerivWithinAt.mul
        ((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht))).sub
        ((hTx_diff t ht).hasDerivWithinAt.mul
          ((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ_hd t ht)))
    have h0 :
        (derivWithin Ty γ.domain t * Real.cos (θ t) + Ty t * (-Real.sin (θ t) * dθ t)) -
          (derivWithin Tx γ.domain t * Real.sin (θ t) + Tx t * (Real.cos (θ t) * dθ t)) = 0 := by
      calc _ = (derivWithin Ty γ.domain t - Tx t * dθ t) * Real.cos (θ t) -
            (derivWithin Tx γ.domain t + Ty t * dθ t) * Real.sin (θ t) := by ring
        _ = 0 := by rw [hdx_eq t ht, hdy_eq t ht]; ring
    exact h0 ▸ hq'
  have hconst_zero : ∀ {g : ℝ → ℝ}, (∀ t ∈ γ.domain, HasDerivWithinAt g 0 γ.domain t) →
      ∀ t ∈ γ.domain, g t = g γ.a := fun {g} hg t ht ↦ by
    refine (convex_Icc γ.a γ.b).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hg u hu).differentiableWithinAt) (fun v hv ↦ ContinuousLinearMap.ext_ring ?_)
      ht γ.toCurve.a_mem_domain
    change (fderivWithin ℝ g γ.domain v) 1 = (0 : ℝ →L[ℝ] ℝ) 1
    rw [(hg v hv).hasFDerivWithinAt.fderivWithin (γ.toCurve.uniqueDiffOn_domain v hv)]; simp
  have hpa : p γ.a = 1 := by simp [p, Tx, Ty, hθa, γ.unitTangent_a]
  have hqa : q γ.a = 0 := by simp [q, Tx, Ty, hθa, γ.unitTangent_a]
  refine ⟨θ, hθ_cd, hθa, fun t ht ↦ ?_⟩
  have hp : p t = 1 := (hconst_zero hp_hd t ht).trans hpa
  have hq : q t = 0 := (hconst_zero hq_hd t ht).trans hqa
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  refine planePt_ext ?_ ?_
  · calc Tx t = Tx t * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by rw [hsc, mul_one]
      _ = Real.cos (θ t) * p t - Real.sin (θ t) * q t := by dsimp [p, q]; ring
      _ = Real.cos (θ t) := by rw [hp, hq]; ring
  · calc Ty t = Ty t * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by rw [hsc, mul_one]
      _ = Real.sin (θ t) * p t + Real.cos (θ t) * q t := by dsimp [p, q]; ring
      _ = Real.sin (θ t) := by rw [hp, hq]; ring

/-- **Theorem C (general turning-number formula)**: for any `γ₀ ∈ Y`, there exists an integer
turning number `k : ℤ` such that `orientedArea (φ^n γ₀) = orientedArea γ₀ - n * k * π` for
all `n ∈ ℕ`. In particular, oriented area is invariant whenever `k = 0`. -/
theorem exists_turningNumber_orientedArea_unitrackIter (γ₀ : HorizontalUnitrack) :
    ∃ k : ℤ, ∀ n : ℕ,
      orientedArea (unitrackIter γ₀ n).toCurve.1 =
        orientedArea γ₀.toCurve.1 - (n : ℝ) * (k : ℝ) * Real.pi := by
  obtain ⟨θ, hθ_cd, hθa, hθ_eq⟩ := exists_turningAngle γ₀
  have hcos_b : Real.cos (θ γ₀.b) = 1 := by
    have hb := hθ_eq γ₀.b γ₀.toCurve.b_mem_domain
    rw [γ₀.unitTangent_b] at hb; simpa using congrArg planeX hb.symm
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ γ₀.b)).1 hcos_b
  refine ⟨k, fun n ↦ ?_⟩
  have harea := orientedArea_unitrackIter_of_turning_angle γ₀ θ (hθ_cd.of_le (by simp)) hθ_eq n
  rw [harea, hθa, ← hk]; ring

/-! ### Non-vacuity graph witness (`x' > 0`) -/

/-- Smooth bump vertical profile `expNegInvGlue (t * (1 - t))` supported on `[0, 1]`. -/
noncomputable def bumpGraphY (t : ℝ) : ℝ := expNegInvGlue (t * (1 - t))

private theorem contDiff_bumpGraphY : ContDiff ℝ ∞ bumpGraphY :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

private theorem bumpGraphY_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpGraphY t = 0 := by
  rw [bumpGraphY, expNegInvGlue.zero_of_nonpos]; nlinarith

private theorem bumpGraphY_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpGraphY t = 0 := by
  rw [bumpGraphY, expNegInvGlue.zero_of_nonpos]; nlinarith

private theorem deriv_bumpGraphY_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv bumpGraphY t = 0 := by
  have hdiff : DifferentiableAt ℝ bumpGraphY t := contDiff_bumpGraphY.differentiable (by simp) t
  have heq : EqOn bumpGraphY (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) :=
    fun _ hu ↦ bumpGraphY_eq_zero_of_nonpos hu
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 t ht),
    derivWithin_congr heq (heq ht)]
  simp

private theorem deriv_bumpGraphY_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv bumpGraphY t = 0 := by
  have hdiff : DifferentiableAt ℝ bumpGraphY t := contDiff_bumpGraphY.differentiable (by simp) t
  have heq : EqOn bumpGraphY (fun _ : ℝ ↦ (0 : ℝ)) (Ici 1) :=
    fun _ hu ↦ bumpGraphY_eq_zero_of_one_le hu
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 t ht),
    derivWithin_congr heq (heq ht)]
  simp

/-- Explicit non-trivial graph horizontal unitrack `t ↦ (t, expNegInvGlue (t * (1 - t)))` on
`[0, 1]`, witnessing `x'(t) > 0` for Theorem C. -/
noncomputable def bumpGraphUnitrack : HorizontalUnitrack :=
  let c : PlanarCurve := ⟨0, 1, fun t ↦ planePt t (bumpGraphY t)⟩
  have hcomb : c.toFun = fun u : ℝ ↦ u • planePt 1 0 + bumpGraphY u • planePt 0 1 := by
    funext u; apply planePt_ext <;> simp [c]
  have hc_cd : ContDiff ℝ ∞ c.toFun := by
    rw [hcomb]
    exact (contDiff_id.smul contDiff_const).add (contDiff_bumpGraphY.smul contDiff_const)
  have hc_hd : ∀ t : ℝ, HasDerivAt c.toFun (planePt 1 (deriv bumpGraphY t)) t := fun t ↦ by
    have hy : HasDerivAt bumpGraphY (deriv bumpGraphY t) t :=
      (contDiff_bumpGraphY.differentiable (by simp) t).hasDerivAt
    have hpt : planePt 1 (deriv bumpGraphY t) =
        (1 : ℝ) • planePt 1 0 + deriv bumpGraphY t • planePt 0 1 := by
      apply planePt_ext <;> simp
    rw [hcomb, hpt]
    exact ((hasDerivAt_id t).smul_const (planePt 1 0)).add (hy.smul_const (planePt 0 1))
  let γ : ImmersedPlanarCurve :=
    ⟨c, ⟨zero_lt_one, hc_cd.contDiffOn, fun t ht ↦ by
      change derivWithin c.toFun (Icc 0 1) t ≠ 0
      rw [(hc_hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      intro h0
      have : planeX (planePt 1 (deriv bumpGraphY t)) = 0 := by rw [h0, planeX_zero]
      simp at this⟩⟩
  ⟨γ, (isHorizontalUnitrack_iff_unitTangent γ).2 <| by
    let velFun : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ planePt 1 (deriv bumpGraphY u)
    have hvel_eq : EqOn γ.vel velFun γ.domain := fun t ht ↦
      (hc_hd t).hasDerivWithinAt.derivWithin (γ.uniqueDiffOn_domain t ht)
    have hvcomb : velFun =
      fun u : ℝ ↦ (1 : ℝ) • planePt 1 0 + deriv bumpGraphY u • planePt 0 1 := by
      funext u; apply planePt_ext <;> simp [velFun]
    have hvel_cd : ContDiff ℝ ∞ velFun := by
      rw [hvcomb]
      exact contDiff_const.add
        ((contDiff_infty_iff_deriv.1 contDiff_bumpGraphY).2.smul contDiff_const)
    have hcvel_cd : ContDiff ℝ ∞ (fun _ : ℝ ↦ planePt 1 0) := contDiff_const
    have hleft : EqOn velFun (fun _ : ℝ ↦ planePt 1 0) (Iic 0) := fun t ht ↦ by
      simp [velFun, deriv_bumpGraphY_eq_zero_of_nonpos ht]
    have hright : EqOn velFun (fun _ : ℝ ↦ planePt 1 0) (Ici 1) := fun t ht ↦ by
      simp [velFun, deriv_bumpGraphY_eq_zero_of_one_le ht]
    have hvel_0 : ∀ k : ℕ, iteratedDerivWithin k γ.vel γ.domain γ.a =
        iteratedDerivWithin k (fun _ : ℝ ↦ planePt 1 0) γ.domain γ.a := fun k ↦ by
      rw [iteratedDerivWithin_congr hvel_eq γ.a_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hvel_cd.contDiffAt.of_le (by simp)) γ.a_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hcvel_cd.contDiffAt.of_le (by simp)) γ.a_mem_domain, show γ.a = (0 : ℝ) from rfl,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (0 : ℝ))
          (hvel_cd.contDiffAt.of_le (by simp)) self_mem_Iic,
        iteratedDerivWithin_congr hleft self_mem_Iic,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (0 : ℝ))
          (hcvel_cd.contDiffAt.of_le (by simp)) self_mem_Iic]
    have hvel_1 : ∀ k : ℕ, iteratedDerivWithin k γ.vel γ.domain γ.b =
        iteratedDerivWithin k (fun _ : ℝ ↦ planePt 1 0) γ.domain γ.b := fun k ↦ by
      rw [iteratedDerivWithin_congr hvel_eq γ.b_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hvel_cd.contDiffAt.of_le (by simp)) γ.b_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (hcvel_cd.contDiffAt.of_le (by simp)) γ.b_mem_domain, show γ.b = (1 : ℝ) from rfl,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 : ℝ))
          (hvel_cd.contDiffAt.of_le (by simp)) self_mem_Ici,
        iteratedDerivWithin_congr hright self_mem_Ici,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 : ℝ))
          (hcvel_cd.contDiffAt.of_le (by simp)) self_mem_Ici]
    have hunit_0 := iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain
      γ.contDiffOn_vel hcvel_cd.contDiffOn γ.immersed
      (fun _ _ h ↦ by have h1 := congrArg planeX h; simp at h1) γ.a_mem_domain hvel_0
    have hunit_1 := iteratedDerivWithin_unitTangent_eq_of_vel_eq γ.uniqueDiffOn_domain
      γ.contDiffOn_vel hcvel_cd.contDiffOn γ.immersed
      (fun _ _ h ↦ by have h1 := congrArg planeX h; simp at h1) γ.b_mem_domain hvel_1
    have hconst_unit : ∀ t ∈ γ.domain, ‖(planePt 1 0 : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
        planePt 1 0 = planePt 1 0 := fun _ _ ↦ by
      have hn : ‖planePt 1 0‖ = 1 := by
        have hsq : ‖planePt 1 0‖ ^ 2 = 1 := by rw [norm_sq_eq_planeX_sq_add_planeY_sq]; simp
        nlinarith [norm_nonneg (planePt 1 0)]
      rw [hn, inv_one, one_smul]
    refine ⟨?_, ?_, ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
    · change planePt 0 (bumpGraphY 0) = planePt 0 0; rw [bumpGraphY_eq_zero_of_nonpos le_rfl]
    · change planePt 1 (bumpGraphY 1) = planePt 1 0; rw [bumpGraphY_eq_zero_of_one_le le_rfl]
    · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 0 γ.a_mem_domain] using hunit_0 0
    · simpa [ImmersedPlanarCurve.unitTangent_def, hconst_unit 1 γ.b_mem_domain] using hunit_1 0
    · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.a = 0
      rw [hunit_0 k, iteratedDerivWithin_congr hconst_unit γ.a_mem_domain,
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]
    · change iteratedDerivWithin k (fun t ↦ ‖γ.vel t‖⁻¹ • γ.vel t) γ.domain γ.b = 0
      rw [hunit_1 k, iteratedDerivWithin_congr hconst_unit γ.b_mem_domain,
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hk]⟩

/-- The graph witness `bumpGraphUnitrack` is non-trivial. -/
theorem not_isTrivial_bumpGraphUnitrack : ¬ bumpGraphUnitrack.IsTrivial := by
  intro htriv
  have hmem : (1 / 2 : ℝ) ∈ bumpGraphUnitrack.domain := by
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  have h0 := htriv (1 / 2) hmem
  change bumpGraphY (1 / 2) = 0 at h0
  have hpos : 0 < bumpGraphY (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  linarith

/-- The `x`-coordinate of `bumpGraphUnitrack` satisfies `x'(t) > 0` on `[0, 1]`. -/
theorem bumpGraphUnitrack_x_deriv_pos :
    ∀ t ∈ bumpGraphUnitrack.domain,
      0 < derivWithin bumpGraphUnitrack.toCurve.x bumpGraphUnitrack.domain t := by
  intro t ht
  have hx : bumpGraphUnitrack.toCurve.x = id := by funext u; rfl
  rw [show bumpGraphUnitrack.domain = bumpGraphUnitrack.toCurve.domain from rfl, hx,
    ((hasDerivAt_id t).hasDerivWithinAt).derivWithin
      (bumpGraphUnitrack.toCurve.uniqueDiffOn_domain t ht)]
  exact zero_lt_one

/-- For the non-trivial graph witness `bumpGraphUnitrack`, oriented area is invariant along the
entire orbit `φ^n(bumpGraphUnitrack)`. -/
theorem orientedArea_unitrackIter_bumpGraphUnitrack (n : ℕ) :
    orientedArea (unitrackIter bumpGraphUnitrack n).toCurve.1 =
      orientedArea bumpGraphUnitrack.toCurve.1 :=
  orientedArea_unitrackIter_eq_of_x_deriv_pos bumpGraphUnitrack
    bumpGraphUnitrack_x_deriv_pos n

/-! ### Loop witness showing Theorem C requires zero turning number -/

/-- Smooth transition step transitioning from `0` on `(-∞, 1/4]` to `1` on `[3/4, ∞)`. -/
noncomputable def loopStep (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1 / 4) / (expNegInvGlue (t - 1 / 4) + expNegInvGlue (3 / 4 - t))

/-- Turning angle `2π * loopStep t` completing one full turn on `[0, 1]`. -/
noncomputable def loopAngle (t : ℝ) : ℝ := 2 * Real.pi * loopStep t

/-- Smooth bump profile `expNegInvGlue ((t - 1/16) * (3/16 - t))` supported on `[1/16, 3/16]`. -/
noncomputable def loopBump (t : ℝ) : ℝ := expNegInvGlue ((t - 1 / 16) * (3 / 16 - t))

/-- Smooth speed profile `≥ 1` adjusted on `[1/16, 3/16] ∪ [13/16, 15/16]` for closure. -/
noncomputable def loopSpeed (t : ℝ) : ℝ :=
  let B := ∫ u in (0 : ℝ)..1, loopBump u
  let I := ∫ u in (0 : ℝ)..1, Real.cos (loopAngle u)
  1 + ((1 - I) / (2 * B)) * (loopBump t + loopBump (1 - t))

/-- Coordinate map `ℝ → ℝ²` of the unit-turning horizontal unitrack `loopUnitrack`. -/
noncomputable def loopFun (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt (∫ u in (0 : ℝ)..t, loopSpeed u * Real.cos (loopAngle u))
    (∫ u in (0 : ℝ)..t, loopSpeed u * Real.sin (loopAngle u))

private theorem loopStep_den_pos (t : ℝ) :
    0 < expNegInvGlue (t - 1 / 4) + expNegInvGlue (3 / 4 - t) := by
  rcases lt_or_ge (1 / 4 : ℝ) t with ht | ht
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

private theorem contDiff_loopStep : ContDiff ℝ ∞ loopStep := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ expNegInvGlue (t - 1 / 4)) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ expNegInvGlue (3 / 4 - t)) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  exact h1.div (h1.add h2) fun t ↦ (loopStep_den_pos t).ne'

private theorem loopStep_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : loopStep t = 0 := by
  rw [loopStep, expNegInvGlue.zero_of_nonpos (by linarith : t - 1 / 4 ≤ 0), zero_div]

private theorem loopStep_eq_one_of_le {t : ℝ} (ht : 3 / 4 ≤ t) : loopStep t = 1 := by
  have h0 : expNegInvGlue (3 / 4 - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hp : (0 : ℝ) < expNegInvGlue (t - 1 / 4) := expNegInvGlue.pos_of_pos (by linarith)
  rw [loopStep, h0, add_zero, div_self hp.ne']

private theorem loopStep_one_sub (t : ℝ) : loopStep (1 - t) = 1 - loopStep t := by
  have hden := (loopStep_den_pos t).ne'
  have h1 : (1 - t) - 1 / 4 = 3 / 4 - t := by ring
  have h2 : 3 / 4 - (1 - t) = t - 1 / 4 := by ring
  rw [loopStep, loopStep, h1, h2, eq_sub_iff_add_eq, add_comm (expNegInvGlue (3 / 4 - t)),
    ← add_div, add_comm (expNegInvGlue (3 / 4 - t)), div_self hden]

private theorem loopStep_half : loopStep (1 / 2) = 1 / 2 := by
  have hp : (0 : ℝ) < expNegInvGlue (1 / 4) := expNegInvGlue.pos_of_pos (by norm_num)
  have h1 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  have h2 : 3 / 4 - (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [loopStep, h1, h2]; field_simp; ring

private theorem contDiff_loopAngle : ContDiff ℝ ∞ loopAngle :=
  contDiff_const.mul contDiff_loopStep

private theorem loopAngle_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : loopAngle t = 0 := by
  rw [loopAngle, loopStep_eq_zero_of_le ht, mul_zero]

private theorem loopAngle_eq_two_pi_of_le {t : ℝ} (ht : 3 / 4 ≤ t) :
    loopAngle t = 2 * Real.pi := by rw [loopAngle, loopStep_eq_one_of_le ht, mul_one]

private theorem integral_sin_loopAngle : ∫ u in (0 : ℝ)..1, Real.sin (loopAngle u) = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.sin (loopAngle u))
    (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_self, sub_zero] at hsub
  have hcongr : ∫ u in (0 : ℝ)..1, Real.sin (loopAngle (1 - u)) =
      ∫ u in (0 : ℝ)..1, -Real.sin (loopAngle u) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      have h : loopAngle (1 - u) = 2 * Real.pi - loopAngle u := by
        rw [loopAngle, loopStep_one_sub, loopAngle]; ring
      rw [h, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
  rw [hsub, intervalIntegral.integral_neg] at hcongr; linarith

private theorem integral_cos_loopAngle_lt_one :
    ∫ u in (0 : ℝ)..1, Real.cos (loopAngle u) < 1 := by
  have hf_cont : ContinuousOn (fun u ↦ 1 - Real.cos (loopAngle u)) (Icc 0 1) :=
    (continuous_const.sub (Real.continuous_cos.comp contDiff_loopAngle.continuous)).continuousOn
  have hf_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - Real.cos (loopAngle u) :=
    fun u _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..1, (1 - Real.cos (loopAngle u)) :=
    intervalIntegral.integral_nonneg zero_le_one hf_nn
  have hint_ne : ∫ u in (0 : ℝ)..1, (1 - Real.cos (loopAngle u)) ≠ 0 := fun h0 ↦ by
    have hf_half := eq_zero_of_integral_eq_zero_of_nonneg zero_lt_one hf_cont hf_nn h0
      (1 / 2) (by norm_num)
    have ha : loopAngle (1 / 2) = Real.pi := by rw [loopAngle, loopStep_half]; ring
    rw [ha, Real.cos_pi] at hf_half; linarith
  have hint_pos : 0 < ∫ u in (0 : ℝ)..1, (1 - Real.cos (loopAngle u)) :=
    lt_of_le_of_ne hint_nn (Ne.symm hint_ne)
  have hint_sub : ∫ u in (0 : ℝ)..1, (1 - Real.cos (loopAngle u)) =
      1 - ∫ u in (0 : ℝ)..1, Real.cos (loopAngle u) := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun u ↦ Real.cos (loopAngle u)) intervalIntegrable_const
      ((Real.continuous_cos.comp contDiff_loopAngle.continuous).intervalIntegrable 0 1)]
    simp
  linarith

private theorem contDiff_loopBump : ContDiff ℝ ∞ loopBump :=
  (expNegInvGlue.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

private theorem loopBump_eq_zero_of_ge {t : ℝ} (ht : 3 / 16 ≤ t) : loopBump t = 0 := by
  rw [loopBump, expNegInvGlue.zero_of_nonpos]; nlinarith

private theorem integral_loopBump_pos : 0 < ∫ u in (0 : ℝ)..1, loopBump u := by
  have hnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ loopBump u := fun u _ ↦ expNegInvGlue.nonneg _
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one hnn) (Ne.symm fun h0 ↦ ?_)
  have hb := eq_zero_of_integral_eq_zero_of_nonneg zero_lt_one
    contDiff_loopBump.continuous.continuousOn hnn h0 (1 / 8) (by norm_num)
  have hp : (0 : ℝ) < loopBump (1 / 8) := expNegInvGlue.pos_of_pos (by norm_num)
  linarith

private theorem loopBump_mul_trig (t : ℝ) :
    loopBump t * Real.cos (loopAngle t) = loopBump t ∧
    loopBump t * Real.sin (loopAngle t) = 0 := by
  rcases lt_or_ge (3 / 16 : ℝ) t with ht | ht
  · simp [loopBump_eq_zero_of_ge ht.le]
  · rw [loopAngle_eq_zero_of_le (t := t) (by linarith), Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero]
    exact ⟨rfl, rfl⟩

private theorem loopBump_one_sub_mul_trig (t : ℝ) :
    loopBump (1 - t) * Real.cos (loopAngle t) = loopBump (1 - t) ∧
    loopBump (1 - t) * Real.sin (loopAngle t) = 0 := by
  rcases lt_or_ge (1 - t) (3 / 16 : ℝ) with ht | ht
  · rw [loopAngle_eq_two_pi_of_le (t := t) (by linarith), Real.cos_two_pi, Real.sin_two_pi,
      mul_one, mul_zero]
    exact ⟨rfl, rfl⟩
  · simp [loopBump_eq_zero_of_ge ht]

private theorem contDiff_loopSpeed : ContDiff ℝ ∞ loopSpeed :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_loopBump.add (contDiff_loopBump.comp (contDiff_const.sub contDiff_id))))

private theorem one_le_loopSpeed (t : ℝ) : 1 ≤ loopSpeed t := by
  have hc : 0 ≤ (1 - ∫ u in (0 : ℝ)..1, Real.cos (loopAngle u)) /
      (2 * ∫ u in (0 : ℝ)..1, loopBump u) :=
    div_nonneg (sub_pos.mpr integral_cos_loopAngle_lt_one).le
      (by positivity [integral_loopBump_pos])
  exact le_add_of_nonneg_right
    (mul_nonneg hc (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)))

private theorem hasDerivAt_integral_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
    hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt

private theorem contDiff_integral_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ ∫ u in (0 : ℝ)..x, f u) :=
  contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_integral_contDiff hf t).differentiableAt,
      by convert hf using 1; funext t; exact (hasDerivAt_integral_contDiff hf t).deriv⟩

private theorem hasDerivAt_loopFun (t : ℝ) :
    HasDerivAt loopFun
      (planePt (loopSpeed t * Real.cos (loopAngle t))
        (loopSpeed t * Real.sin (loopAngle t))) t := by
  have hvx : ContDiff ℝ ∞ (fun u ↦ loopSpeed u * Real.cos (loopAngle u)) :=
    contDiff_loopSpeed.mul (Real.contDiff_cos.comp contDiff_loopAngle)
  have hvy : ContDiff ℝ ∞ (fun u ↦ loopSpeed u * Real.sin (loopAngle u)) :=
    contDiff_loopSpeed.mul (Real.contDiff_sin.comp contDiff_loopAngle)
  have hcomb : loopFun = fun x : ℝ ↦
      (∫ u in (0 : ℝ)..x, loopSpeed u * Real.cos (loopAngle u)) • planePt 1 0 +
      (∫ u in (0 : ℝ)..x, loopSpeed u * Real.sin (loopAngle u)) • planePt 0 1 := by
    funext x; apply planePt_ext <;> simp [loopFun]
  have hpt : planePt (loopSpeed t * Real.cos (loopAngle t))
      (loopSpeed t * Real.sin (loopAngle t)) =
      (loopSpeed t * Real.cos (loopAngle t)) • planePt 1 0 +
      (loopSpeed t * Real.sin (loopAngle t)) • planePt 0 1 := by apply planePt_ext <;> simp
  rw [hcomb, hpt]
  exact ((hasDerivAt_integral_contDiff hvx t).smul_const (planePt 1 0)).add
    ((hasDerivAt_integral_contDiff hvy t).smul_const (planePt 0 1))

private theorem norm_deriv_loopFun (t : ℝ) :
    ‖planePt (loopSpeed t * Real.cos (loopAngle t))
      (loopSpeed t * Real.sin (loopAngle t))‖ = loopSpeed t := by
  have hs_pos : 0 < loopSpeed t := zero_lt_one.trans_le (one_le_loopSpeed t)
  have hsq : ‖planePt (loopSpeed t * Real.cos (loopAngle t))
      (loopSpeed t * Real.sin (loopAngle t))‖ ^ 2 = loopSpeed t ^ 2 := by
    rw [norm_sq_eq_planeX_sq_add_planeY_sq, planeX_planePt, planeY_planePt]
    have hsc := Real.sin_sq_add_cos_sq (loopAngle t)
    nlinarith
  nlinarith [norm_nonneg (planePt (loopSpeed t * Real.cos (loopAngle t))
    (loopSpeed t * Real.sin (loopAngle t)))]

private theorem loopFun_one : loopFun 1 = planePt 1 0 := by
  let B := ∫ u in (0 : ℝ)..1, loopBump u
  let I := ∫ u in (0 : ℝ)..1, Real.cos (loopAngle u)
  let k := (1 - I) / (2 * B)
  have hfx1 : ∫ u in (0 : ℝ)..1, loopSpeed u * Real.cos (loopAngle u) = 1 := by
    have hcongr : ∫ u in (0 : ℝ)..1, loopSpeed u * Real.cos (loopAngle u) =
        ∫ u in (0 : ℝ)..1, (Real.cos (loopAngle u) + k * (loopBump u + loopBump (1 - u))) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp [loopSpeed, k, B, I]
        rw [add_mul, one_mul, mul_assoc k, add_mul, (loopBump_mul_trig u).1,
          (loopBump_one_sub_mul_trig u).1]
    have h1 : IntervalIntegrable (fun u ↦ Real.cos (loopAngle u)) volume 0 1 :=
      (Real.continuous_cos.comp contDiff_loopAngle.continuous).intervalIntegrable 0 1
    have h2 : IntervalIntegrable loopBump volume 0 1 :=
      contDiff_loopBump.continuous.intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun u ↦ loopBump (1 - u)) volume 0 1 :=
      (contDiff_loopBump.comp (contDiff_const.sub contDiff_id)).continuous.intervalIntegrable 0 1
    have hsub : ∫ u in (0 : ℝ)..1, loopBump (1 - u) = B := by
      simp [B, intervalIntegral.integral_comp_sub_left loopBump 1]
    rw [hcongr, intervalIntegral.integral_add h1 ((h2.add h3).const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add h2 h3, hsub]
    change I + k * (B + B) = 1
    have hB : B ≠ 0 := integral_loopBump_pos.ne'; dsimp [k]; field_simp; ring
  have hfy1 : ∫ u in (0 : ℝ)..1, loopSpeed u * Real.sin (loopAngle u) = 0 := by
    have hcongr : ∫ u in (0 : ℝ)..1, loopSpeed u * Real.sin (loopAngle u) =
        ∫ u in (0 : ℝ)..1, Real.sin (loopAngle u) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp [loopSpeed, k, B, I]
        rw [add_mul, one_mul, mul_assoc k, add_mul, (loopBump_mul_trig u).2,
          (loopBump_one_sub_mul_trig u).2, add_zero, mul_zero, add_zero]
    rw [hcongr, integral_sin_loopAngle]
  rw [loopFun, hfx1, hfy1]

/-- Explicit `C^∞` horizontal unitrack on `[0, 1]` completing one full counter-clockwise turn
(`θ(1) - θ(0) = 2π`), showing Theorem C requires zero turning number. -/
noncomputable def loopUnitrack : HorizontalUnitrack :=
  have himm : (⟨0, 1, loopFun⟩ : PlanarCurve).IsImmersed := by
    have hvx : ContDiff ℝ ∞ (fun u ↦ loopSpeed u * Real.cos (loopAngle u)) :=
      contDiff_loopSpeed.mul (Real.contDiff_cos.comp contDiff_loopAngle)
    have hvy : ContDiff ℝ ∞ (fun u ↦ loopSpeed u * Real.sin (loopAngle u)) :=
      contDiff_loopSpeed.mul (Real.contDiff_sin.comp contDiff_loopAngle)
    have hcd : ContDiff ℝ ∞ loopFun := by
      have hcomb : loopFun = fun x : ℝ ↦
          (∫ u in (0 : ℝ)..x, loopSpeed u * Real.cos (loopAngle u)) • planePt 1 0 +
          (∫ u in (0 : ℝ)..x, loopSpeed u * Real.sin (loopAngle u)) • planePt 0 1 := by
        funext x; apply planePt_ext <;> simp [loopFun]
      rw [hcomb]
      exact ((contDiff_integral_contDiff hvx).smul contDiff_const).add
        ((contDiff_integral_contDiff hvy).smul contDiff_const)
    refine ⟨zero_lt_one, hcd.contDiffOn, fun t ht ↦ ?_⟩
    change derivWithin loopFun (Icc 0 1) t ≠ 0
    rw [(hasDerivAt_loopFun t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    intro h0
    have hn := norm_deriv_loopFun t
    rw [h0, norm_zero] at hn
    linarith [one_le_loopSpeed t]
  let γ : ImmersedPlanarCurve := ⟨⟨0, 1, loopFun⟩, himm⟩
  have hunit_track : γ.IsHorizontalUnitrack := by
    rw [isHorizontalUnitrack_iff_unitTangent]
    let uFun : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ planePt (Real.cos (loopAngle t)) (Real.sin (loopAngle t))
    have hvel : ∀ t ∈ γ.domain,
        γ.vel t = planePt (loopSpeed t * Real.cos (loopAngle t))
          (loopSpeed t * Real.sin (loopAngle t)) := fun t ht ↦
      (hasDerivAt_loopFun t).hasDerivWithinAt.derivWithin (γ.uniqueDiffOn_domain t ht)
    have hunit : EqOn γ.unitTangent uFun γ.domain := fun t ht ↦ by
      rw [ImmersedPlanarCurve.unitTangent_def, hvel t ht, norm_deriv_loopFun t]
      have hs_ne : loopSpeed t ≠ 0 := (zero_lt_one.trans_le (one_le_loopSpeed t)).ne'
      apply planePt_ext <;> simp [uFun, inv_mul_cancel_left₀ hs_ne]
    have huFun_cd : ContDiff ℝ ∞ uFun := by
      have hcomb : uFun = fun t ↦
          Real.cos (loopAngle t) • planePt 1 0 + Real.sin (loopAngle t) • planePt 0 1 := by
        funext t; apply planePt_ext <;> simp [uFun]
      rw [hcomb]
      exact ((Real.contDiff_cos.comp contDiff_loopAngle).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_loopAngle).smul contDiff_const)
    refine ⟨?_, loopFun_one, ?_, ?_, fun m hm ↦ ⟨?_, ?_⟩⟩
    · change loopFun 0 = planePt 0 0; simp [loopFun]
    · rw [hunit γ.a_mem_domain]; change uFun 0 = planePt 1 0
      simp [uFun, loopAngle_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    · rw [hunit γ.b_mem_domain]; change uFun 1 = planePt 1 0
      simp [uFun, loopAngle_eq_two_pi_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1),
        Real.cos_two_pi, Real.sin_two_pi]
    · have ha0 : γ.a = 0 := rfl
      have hleft : EqOn uFun (fun _ : ℝ ↦ planePt 1 0) (Iic (1 / 4 : ℝ)) := fun t ht ↦ by
        simp [uFun, loopAngle_eq_zero_of_le ht]
      rw [iteratedDerivWithin_congr hunit γ.a_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (huFun_cd.contDiffAt.of_le (by simp)) γ.a_mem_domain,
        ha0, ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (1 / 4 : ℝ))
          (huFun_cd.contDiffAt.of_le (by simp)) (by norm_num : (0 : ℝ) ∈ Iic (1 / 4)),
        iteratedDerivWithin_congr hleft (by norm_num : (0 : ℝ) ∈ Iic (1 / 4)),
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hm]
    · have hb1 : γ.b = 1 := rfl
      have hright : EqOn uFun (fun _ : ℝ ↦ planePt 1 0) (Ici (3 / 4 : ℝ)) := fun t ht ↦ by
        simp [uFun, loopAngle_eq_two_pi_of_le ht, Real.cos_two_pi, Real.sin_two_pi]
      rw [iteratedDerivWithin_congr hunit γ.b_mem_domain,
        iteratedDerivWithin_eq_iteratedDeriv γ.uniqueDiffOn_domain
          (huFun_cd.contDiffAt.of_le (by simp)) γ.b_mem_domain,
        hb1, ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (3 / 4 : ℝ))
          (huFun_cd.contDiffAt.of_le (by simp)) (by norm_num : (1 : ℝ) ∈ Ici (3 / 4)),
        iteratedDerivWithin_congr hright (by norm_num : (1 : ℝ) ∈ Ici (3 / 4)),
        iteratedDerivWithin_const]
      simp [Nat.ne_of_gt hm]
  ⟨γ, hunit_track⟩

private theorem loopUnitrack_unitTangent :
    ∀ t ∈ loopUnitrack.domain,
      loopUnitrack.unitTangent t = planePt (Real.cos (loopAngle t)) (Real.sin (loopAngle t)) := by
  intro t ht
  have hdom : t ∈ Icc (0 : ℝ) 1 := ht
  have hvel : loopUnitrack.vel t =
      planePt (loopSpeed t * Real.cos (loopAngle t)) (loopSpeed t * Real.sin (loopAngle t)) :=
    (hasDerivAt_loopFun t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t hdom)
  change ‖loopUnitrack.vel t‖⁻¹ • loopUnitrack.vel t = _
  rw [hvel, norm_deriv_loopFun t]
  have hs_ne : loopSpeed t ≠ 0 := (zero_lt_one.trans_le (one_le_loopSpeed t)).ne'
  apply planePt_ext <;> simp [inv_mul_cancel_left₀ hs_ne]

/-- For the unit-turning loop `loopUnitrack`, `φ` decreases oriented area by `π`. -/
theorem orientedArea_unitrackMap_loopUnitrack :
    orientedArea (unitrackMap loopUnitrack).toCurve.1 =
      orientedArea loopUnitrack.toCurve.1 - Real.pi := by
  have hdiff := orientedArea_unitrackMap_of_turning_angle loopUnitrack loopAngle
    (contDiff_loopAngle.of_le (by simp)).contDiffOn loopUnitrack_unitTangent
  have ha : loopUnitrack.a = 0 := rfl
  have hb : loopUnitrack.b = 1 := rfl
  rw [ha, hb, loopAngle_eq_zero_of_le (t := 0) (by norm_num),
    loopAngle_eq_two_pi_of_le (t := 1) (by norm_num)] at hdiff
  linarith

/-- Theorem C does not hold unconditionally without zero turning number: `loopUnitrack` changes
oriented area by `-π ≠ 0`. -/
theorem not_forall_orientedArea_unitrackMap_eq :
    ¬ ∀ γ : HorizontalUnitrack,
      orientedArea (unitrackMap γ).toCurve.1 = orientedArea γ.toCurve.1 := by
  intro h
  have hloop := h loopUnitrack
  rw [orientedArea_unitrackMap_loopUnitrack] at hloop
  exact Real.pi_ne_zero (by linarith)

end Papers.arxiv_2510_10388
