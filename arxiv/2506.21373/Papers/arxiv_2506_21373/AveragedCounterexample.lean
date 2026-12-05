module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.WeakKAM
public import Papers.arxiv_2506_21373.Mollification

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Long-Time Averaged Action Convergence of Proximal Aiming

This module constructs a concrete counterexample on `UnitAddTorus (Fin 2)` refuting the literal
`\lim_{r \to +\infty}` claim in Corollary 5.2 (`\label{weak:corollary:averaged}`,
`th49_aiming_weak_KAM_en_ba.tex`, lines 450–451), under standard
Lean axioms: a `C¹` torus potential `φ`, a globally Lipschitz `90°`-rotation-equivariant
four-saddle heteroclinic vector field `f`, and `L(x, v) = (1 / 2) ‖v - f(x)‖² - ∇φ(x) v` form a
continuous superlinear Lagrangian with viscosity solution `(φ, 0)` for which proximal aiming
averaged actions oscillate between at least `35 κ²` and at most `10 κ²` along diverging horizons.

## Main declarations & source correspondence
From `th49_aiming_weak_KAM_en_ba.tex`
(`\label{weak:corollary:averaged}`, lines 450–451):
- `Papers.arxiv_2506_21373.exists_feedback_avg_action_not_tendsto`
- `Papers.arxiv_2506_21373.exists_feedback_avg_action_real_not_tendsto`
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Helper constructors and `90°` rotation on `EuclideanSpace ℝ (Fin 2)` -/

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
private lemma vec2_eq_add_smul (a b : ℝ) :
    vec2 a b = a • EuclideanSpace.single (0 : Fin 2) 1 + b • EuclideanSpace.single (1 : Fin 2) 1 :=
  by ext i; fin_cases i <;> simp [vec2]
private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]; simp
private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
private lemma norm_fin2_le_add_abs (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [norm_sq_fin2]; nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]
private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t := by
  rw [show (fun s ↦ vec2 (f s) (g s)) = fun s ↦ f s • EuclideanSpace.single (0 : Fin 2) 1 +
      g s • EuclideanSpace.single (1 : Fin 2) 1 from funext fun s ↦ vec2_eq_add_smul _ _,
    vec2_eq_add_smul]
  exact (hf.smul_const _).add (hg.smul_const _)
private noncomputable def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
private lemma rot90CLM_apply_zero (z) : rot90CLM z 0 = z 1 := by simp [rot90CLM]
private lemma rot90CLM_apply_one (z) : rot90CLM z 1 = -z 0 := by simp [rot90CLM]
private lemma rot90CLM_vec2 (a b : ℝ) : rot90CLM (vec2 a b) = vec2 b (-a) := by
  ext i; fin_cases i <;> simp [rot90CLM, vec2]
private lemma minDisp_zero_toUnitAddTorus_of_abs_lt {z : EuclideanSpace ℝ (Fin 2)}
    (h0 : |z 0| < 1 / 2) (h1 : |z 1| < 1 / 2) : minDisp 0 (Dynamics.toUnitAddTorus z) = z := by
  ext i; rw [minDisp_apply, Pi.zero_apply, sub_zero]
  have hi : z i ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    have : |z i| < 1 / 2 := by fin_cases i <;> first | exact h0 | exact h1
    exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
  exact congr_arg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hi)

/-! ### Section 1: `C¹` torus potential `φ` with linear plateau on `[-3/8, 3/8]` -/

private noncomputable def gDerivCirc (θ : UnitAddCircle) : ℝ :=
  min 1 (1 - 64 * (dist θ 0 - 3 / 8))
private lemma continuous_gDerivCirc : Continuous gDerivCirc := by unfold gDerivCirc; fun_prop
private lemma abs_gDerivCirc_le (θ : UnitAddCircle) : |gDerivCirc θ| ≤ 7 := by
  have hmem := (AddCircle.equivIco (1 : ℝ) (-1 / 2) θ).2
  have habs : |(AddCircle.equivIco (1 : ℝ) (-1 / 2) θ : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have h1 : dist θ 0 ≤ 1 / 2 := by
    rw [dist_zero_right, ← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2) (y := θ),
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using habs)]
    exact habs
  exact abs_le.mpr ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num)⟩
private lemma dist_coe_unitAddCircle_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    dist (s : UnitAddCircle) 0 = |s| := by
  rw [dist_zero_right]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hs)
private lemma integral_gDerivCirc_zero_one :
    ∫ s in (0 : ℝ)..(1 : ℝ), gDerivCirc (s : UnitAddCircle) = 0 := by
  have hcont : Continuous (fun s : ℝ ↦ gDerivCirc (s : UnitAddCircle)) :=
    continuous_gDerivCirc.comp QuotientAddGroup.continuous_mk
  have hhalf : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), gDerivCirc (s : UnitAddCircle) = 0 := by
    rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := (3 / 8 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm]
    have hL : ∫ s in (0 : ℝ)..(3 / 8 : ℝ), gDerivCirc (s : UnitAddCircle) = 3 / 8 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 8)] at hs
        have hd : dist (s : UnitAddCircle) 0 = s := by
          rw [dist_coe_unitAddCircle_zero_of_abs_le (by rw [abs_of_nonneg hs.1]; linarith [hs.2]),
            abs_of_nonneg hs.1]
        exact min_eq_left (by linarith [hs.2]), intervalIntegral.integral_const]; norm_num
    have hR : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), gDerivCirc (s : UnitAddCircle) = -(3 / 8) := by
      rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦ 25 - 64 * s) fun s hs ↦ by
          rw [Set.uIcc_of_le (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)] at hs
          have hd : dist (s : UnitAddCircle) 0 = s := by
            rw [dist_coe_unitAddCircle_zero_of_abs_le
              (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2),
              abs_of_nonneg (by linarith [hs.1])]
          unfold gDerivCirc; rw [hd, min_eq_right (by linarith [hs.1])]; ring,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ 25 * s - 32 * s ^ 2)
          (f' := fun s : ℝ ↦ 25 - 64 * s) (fun s _ ↦ by
            convert ((hasDerivAt_id' s).const_mul (25 : ℝ)).sub
              ((hasDerivAt_pow 2 s).const_mul (32 : ℝ)) using 1; ring)
          ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      norm_num
    linarith
  rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := (1 / 2 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm, hhalf, zero_add]
  have hc : ∫ s in (1 / 2 : ℝ)..(1 : ℝ), gDerivCirc (((1 - s : ℝ) : UnitAddCircle)) =
      ∫ s in (1 / 2 : ℝ)..(1 : ℝ), gDerivCirc (s : UnitAddCircle) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      have h1 : (((1 - s : ℝ) : UnitAddCircle)) = -(s : UnitAddCircle) := by
        rw [show (1 - s : ℝ) = -s + 1 by ring]; simp
      unfold gDerivCirc; rw [h1, dist_zero_right, dist_zero_right, norm_neg]
  rw [← hc, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ gDerivCirc (s : UnitAddCircle)) 1]
  norm_num [hhalf]
private noncomputable def gPotential (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, gDerivCirc (s : UnitAddCircle)
private lemma hasDerivAt_gPotential (t : ℝ) :
    HasDerivAt gPotential (gDerivCirc (t : UnitAddCircle)) t :=
  have hc : Continuous (fun s : ℝ ↦ gDerivCirc (s : UnitAddCircle)) :=
    continuous_gDerivCirc.comp QuotientAddGroup.continuous_mk
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
private lemma gPotential_add_int (t : ℝ) (k : ℤ) : gPotential (t + k) = gPotential t := by
  have h1 : Function.Periodic gPotential 1 := fun x ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ gPotential (u + 1) - gPotential u) 0 s := fun s ↦ by
      have ha : HasDerivAt (fun u ↦ gPotential (u + 1)) (gDerivCirc ((s + 1 : ℝ) : UnitAddCircle))
          s := by simpa [Function.comp_def] using
            (hasDerivAt_gPotential (s + 1)).comp s ((hasDerivAt_id' s).add_const (1 : ℝ))
      have hsub := ha.sub (hasDerivAt_gPotential s)
      rwa [show ((s + 1 : ℝ) : UnitAddCircle) = (s : UnitAddCircle) by simp, sub_self] at hsub
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv)
      x 0
    have : gPotential (0 + 1) - gPotential 0 = 0 := by
      simp [gPotential, integral_gDerivCirc_zero_one]
    linarith
  simpa [zsmul_eq_mul, mul_one] using h1.int_mul k t
private lemma gPotential_eq_self_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 8) : gPotential t = t := by
  unfold gPotential
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
      have hs_abs : |s| ≤ 3 / 8 := by
        rcases le_total 0 t with ht0 | ht0
        · rw [Set.uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1]
          exact hs.2.trans ((le_abs_self t).trans ht)
        · rw [Set.uIcc_of_ge ht0] at hs; rw [abs_of_nonpos hs.2]
          linarith [(abs_le.mp ht).1, hs.1]
      exact min_eq_left (by
        rw [dist_coe_unitAddCircle_zero_of_abs_le (hs_abs.trans (by norm_num))]; linarith),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
private noncomputable def counterexamplePhi (x : UnitAddTorus (Fin 2)) : ℝ :=
  gPotential (Dynamics.torusToFundamental x 0)
private lemma counterexamplePhi_toUnitAddTorus (z : EuclideanSpace ℝ (Fin 2)) :
    counterexamplePhi (Dynamics.toUnitAddTorus z) = gPotential (z 0) := by
  unfold counterexamplePhi
  obtain ⟨k, hk⟩ := Dynamics.toUnitAddTorus_eq_iff.mp
    (Dynamics.toUnitAddTorus_torusToFundamental (Dynamics.toUnitAddTorus z))
  have h0 : z 0 = Dynamics.torusToFundamental (Dynamics.toUnitAddTorus z) 0 + (k 0 : ℝ) := by
    simpa [Dynamics.intShift_def, Dynamics.intLatticeVec_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk
  rw [h0, gPotential_add_int]
private lemma isC1Torus_counterexamplePhi : IsC1Torus counterexamplePhi := by
  have hg1 : ContDiff ℝ 1 gPotential := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_gPotential t).differentiableAt, by
      rw [show deriv gPotential = fun t : ℝ ↦ gDerivCirc (t : UnitAddCircle) from
        funext fun t ↦ (hasDerivAt_gPotential t).deriv]
      exact continuous_gDerivCirc.comp QuotientAddGroup.continuous_mk⟩
  rw [isC1Torus_iff, show counterexamplePhi ∘ Dynamics.toUnitAddTorus =
    fun z : EuclideanSpace ℝ (Fin 2) ↦ gPotential (z 0) from
      funext counterexamplePhi_toUnitAddTorus]
  exact hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
private lemma torusGrad_counterexamplePhi (x : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : torusGrad counterexamplePhi x v = gDerivCirc (x 0) * v 0 := by
  set z := Dynamics.torusToFundamental x
  have hz : Dynamics.toUnitAddTorus z = x := Dynamics.toUnitAddTorus_torusToFundamental x
  rw [← hz, torusGrad_toUnitAddTorus, show counterexamplePhi ∘ Dynamics.toUnitAddTorus =
    gPotential ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) from
      funext counterexamplePhi_toUnitAddTorus, ((hasDerivAt_gPotential (z 0)).hasFDerivAt.comp z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).fderiv]
  have hz0 : ((z 0 : ℝ) : UnitAddCircle) = x 0 := by simpa using congr_fun hz 0
  simp [hz0, mul_comm]
private lemma isTorusLipschitz_counterexamplePhi : IsTorusLipschitz 7 counterexamplePhi := by
  have hlip : LipschitzWith 7 gPotential :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_gPotential x).differentiableAt) fun x ↦ by
      rw [(hasDerivAt_gPotential x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat,
        Real.norm_eq_abs]; exact abs_gDerivCirc_le _
  rw [isTorusLipschitz_iff_lift (by norm_num : (0 : ℝ) ≤ 7)]
  intro x' y'; rw [counterexamplePhi_toUnitAddTorus, counterexamplePhi_toUnitAddTorus]
  linarith [show |gPotential (x' 0) - gPotential (y' 0)| ≤ 7 * |x' 0 - y' 0| by
      simpa [Real.dist_eq] using hlip.dist_le_mul (x' 0) (y' 0),
    show |x' 0 - y' 0| ≤ ‖x' - y'‖ by simpa using abs_coord_le_norm (x' - y') 0]
private lemma abs_counterexamplePhi_le (x : UnitAddTorus (Fin 2)) : |counterexamplePhi x| ≤ 7 := by
  have h0 : counterexamplePhi 0 = 0 := by
    rw [show (0 : UnitAddTorus (Fin 2)) = Dynamics.toUnitAddTorus 0 by simp,
      counterexamplePhi_toUnitAddTorus]; simp [gPotential]
  have hlip := isTorusLipschitz_counterexamplePhi.2 x 0; rw [h0, sub_zero] at hlip
  have : torusDist x 0 ≤ Real.sqrt 2 / 2 := by simpa using torusDist_le_half_sqrt x 0
  have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  nlinarith
private lemma moreauMinimizer_counterexamplePhi {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    {x : UnitAddTorus (Fin 2)} (hx : |minDisp 0 x 0| ≤ 5 / 16) :
    moreauMinimizer counterexamplePhi κ x = -EuclideanSpace.single (0 : Fin 2) κ := by
  set b := moreauMinimizer counterexamplePhi κ x
  set b₀ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single (0 : Fin 2) κ
  have hb_min := isMoreauMinimizer_moreauMinimizer_of_isTorusLipschitz
    isTorusLipschitz_counterexamplePhi hκ.1 x
  have hb_norm : ‖b‖ ≤ 14 * κ := by
    simpa [show (2 : ℝ) * 7 * κ = 14 * κ by ring] using
      norm_le_two_mul_mul_of_isMoreauMinimizer isTorusLipschitz_counterexamplePhi hκ.1 hb_min
  set x₀ := minDisp 0 x
  have hx₀ : Dynamics.toUnitAddTorus x₀ = x := by
    simpa [torusShift_def] using torusShift_minDisp (0 : UnitAddTorus (Fin 2)) x
  have hval : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 14 * κ →
      counterexamplePhi (torusShift x v) = x₀ 0 + v 0 := fun v hv ↦ by
    rw [← hx₀, ← toUnitAddTorus_add_eq_torusShift, counterexamplePhi_toUnitAddTorus]
    have hv0 : |v 0| ≤ 14 * κ := (abs_coord_le_norm v 0).trans hv
    simpa using gPotential_eq_self_of_abs_le (show |(x₀ + v) 0| ≤ 3 / 8 by
      change |x₀ 0 + v 0| ≤ 3 / 8; linarith [abs_add_le (x₀ 0) (v 0), hκ.2])
  have hb₀0 : b₀ 0 = -κ := by simp [b₀]
  have hb₀1 : b₀ 1 = 0 := by simp [b₀]
  have hb₀_norm : ‖b₀‖ ≤ 14 * κ := by
    have hsq : ‖b₀‖ ^ 2 = κ ^ 2 := by rw [norm_sq_fin2, hb₀0, hb₀1]; ring
    have := Real.sqrt_sq (norm_nonneg b₀); rw [hsq, Real.sqrt_sq hκ.1.le] at this; linarith [hκ.1]
  have hineq := hb_min b₀
  rw [hval b hb_norm, hval b₀ hb₀_norm, norm_sq_fin2 b, norm_sq_fin2 b₀, hb₀0, hb₀1] at hineq
  have hdiff : ((b 0 + κ) ^ 2 + b 1 ^ 2) / (2 * κ) ≤ 0 := by
    have : x₀ 0 + b 0 + (b 0 ^ 2 + b 1 ^ 2) / (2 * κ) -
        (x₀ 0 + -κ + ((-κ) ^ 2 + 0 ^ 2) / (2 * κ)) =
        ((b 0 + κ) ^ 2 + b 1 ^ 2) / (2 * κ) := by field_simp [hκ.1.ne']; ring
    linarith
  have hsq_le := (div_le_iff₀ (by linarith [hκ.1] : 0 < 2 * κ)).mp hdiff
  ext i; fin_cases i
  · simpa [b₀] using (by nlinarith [sq_nonneg (b 0 + κ), sq_nonneg (b 1)] : b 0 = -κ)
  · simpa [b₀] using (by nlinarith [sq_nonneg (b 0 + κ), sq_nonneg (b 1)] : b 1 = 0)

/-! ### Section 2: Rotation-equivariant four-saddle vector field `f` and Lagrangian `L` -/

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)
private noncomputable def clampHalf (t : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) t)
private lemma clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)
private lemma clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01; rw [min_eq_left ht]; norm_num
private lemma clamp01_of_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right h1, max_eq_right h0]
private lemma clamp01_one_sub (t : ℝ) : clamp01 (1 - t) = 1 - clamp01 t := by
  simp only [clamp01, min_def, max_def]; split_ifs <;> linarith
private lemma clampHalf_of_Icc {t : ℝ} (h0 : -1 / 2 ≤ t) (h1 : t ≤ 1 / 2) : clampHalf t = t := by
  unfold clampHalf; rw [min_eq_right h1, max_eq_right h0]
private lemma clampHalf_neg (t : ℝ) : clampHalf (-t) = -clampHalf t := by
  simp only [clampHalf, min_def, max_def]; split_ifs <;> linarith
private noncomputable def lamFun (t : ℝ) : ℝ := -10 + 11 * clamp01 (8 * t + 1 / 2)
private noncomputable def f1Base (x y : ℝ) : ℝ :=
  lamFun y * min 0 (x + 1 / 16) + lamFun (-y) * max 0 (x - 1 / 16) +
    (1 - clamp01 (8 * x + 1 / 2)) * (lamFun y / 16) +
    clamp01 (8 * x + 1 / 2) * (-lamFun (-y) / 16)
private lemma f1Base_neg (x y : ℝ) : f1Base (-x) (-y) = -f1Base x y := by
  unfold f1Base
  rw [show min (0 : ℝ) (-x + 1 / 16) = -max 0 (x - 1 / 16) by
        simp only [min_def, max_def]; split_ifs <;> linarith,
      show max (0 : ℝ) (-x - 1 / 16) = -min 0 (x + 1 / 16) by
        simp only [min_def, max_def]; split_ifs <;> linarith,
      show clamp01 (8 * -x + 1 / 2) = 1 - clamp01 (8 * x + 1 / 2) by
        rw [show 8 * -x + 1 / 2 = 1 - (8 * x + 1 / 2) by ring, clamp01_one_sub], neg_neg]; ring
private noncomputable def cutoffEuc (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clamp01 (16 * (5 / 16 - max |z 0| |z 1|))
private lemma cutoffEuc_rot90 (z : EuclideanSpace ℝ (Fin 2)) :
    cutoffEuc (rot90CLM z) = cutoffEuc z := by
  unfold cutoffEuc; rw [rot90CLM_apply_zero, rot90CLM_apply_one, abs_neg, max_comm]
private noncomputable def fEuc (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (cutoffEuc z * f1Base (clampHalf (z 0)) (clampHalf (z 1)))
    (cutoffEuc z * f1Base (clampHalf (z 1)) (-clampHalf (z 0)))
private lemma fEuc_rot90 (z : EuclideanSpace ℝ (Fin 2)) :
    fEuc (rot90CLM z) = rot90CLM (fEuc z) := by
  unfold fEuc
  rw [cutoffEuc_rot90, rot90CLM_apply_zero, rot90CLM_apply_one, clampHalf_neg, f1Base_neg,
    rot90CLM_vec2, mul_neg]
private noncomputable def counterexampleField (x : UnitAddTorus (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := fEuc (minDisp 0 x)
private def IsBddLip (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ z, |g z| ≤ M) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ z w, |g z - g w| ≤ L * ‖z - w‖
private lemma isBddLip_const (c : ℝ) : IsBddLip (fun _ ↦ c) :=
  ⟨⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩
private lemma IsBddLip.add {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IsBddLip g) (hh : IsBddLip h) : IsBddLip (fun z ↦ g z + h z) := by
  obtain ⟨⟨Mg, _, hgM⟩, ⟨Lg, _, hgL⟩⟩ := hg; obtain ⟨⟨Mh, _, hhM⟩, ⟨Lh, _, hhL⟩⟩ := hh
  exact ⟨⟨Mg + Mh, by positivity, fun z ↦ (abs_add_le _ _).trans (add_le_add (hgM z) (hhM z))⟩,
    ⟨Lg + Lh, by positivity, fun z w ↦ by
      rw [show g z + h z - (g w + h w) = (g z - g w) + (h z - h w) by ring]
      linarith [abs_add_le (g z - g w) (h z - h w), hgL z w, hhL z w]⟩⟩
private lemma IsBddLip.const_mul {g : EuclideanSpace ℝ (Fin 2) → ℝ} (c : ℝ) (hg : IsBddLip g) :
    IsBddLip (fun z ↦ c * g z) := by
  obtain ⟨⟨M, _, hgM⟩, ⟨L, _, hgL⟩⟩ := hg
  exact ⟨⟨|c| * M, by positivity, fun z ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgM z) (abs_nonneg c)⟩,
    ⟨|c| * L, by positivity, fun z w ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgL z w) (abs_nonneg c)⟩⟩
private lemma IsBddLip.mul {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IsBddLip g) (hh : IsBddLip h) : IsBddLip (fun z ↦ g z * h z) := by
  obtain ⟨⟨Mg, hMg, hgM⟩, ⟨Lg, _, hgL⟩⟩ := hg; obtain ⟨⟨Mh, _, hhM⟩, ⟨Lh, _, hhL⟩⟩ := hh
  refine ⟨⟨Mg * Mh, by positivity, fun z ↦ by
      rw [abs_mul]; exact mul_le_mul (hgM z) (hhM z) (abs_nonneg _) hMg⟩,
    ⟨Mg * Lh + Lg * Mh, by positivity, fun z w ↦ by
      rw [show g z * h z - g w * h w = g z * (h z - h w) + (g z - g w) * h w by ring]
      have h1 := abs_add_le (g z * (h z - h w)) ((g z - g w) * h w); rw [abs_mul, abs_mul] at h1
      linarith [mul_le_mul (hgM z) (hhL z w) (abs_nonneg _) hMg,
        mul_le_mul (hgL z w) (hhM w) (abs_nonneg _) (by positivity)]⟩⟩
private lemma IsBddLip.sup_lip {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IsBddLip g) (hh : IsBddLip h) : IsBddLip (fun z ↦ max (g z) (h z)) := by
  obtain ⟨⟨Mg, hMg, hgM⟩, ⟨Lg, _, hgL⟩⟩ := hg; obtain ⟨⟨Mh, _, hhM⟩, ⟨Lh, _, hhL⟩⟩ := hh
  refine ⟨⟨max Mg Mh, le_max_of_le_left hMg, fun z ↦ by
      dsimp only; rcases max_choice (g z) (h z) with hm | hm <;> rw [hm]
      · exact (hgM z).trans (le_max_left _ _)
      · exact (hhM z).trans (le_max_right _ _)⟩,
    ⟨Lg + Lh, by positivity, fun z w ↦ by
      have := abs_max_sub_max_le_max (g z) (h z) (g w) (h w)
      have : max |g z - g w| |h z - h w| ≤ |g z - g w| + |h z - h w| :=
        max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith [hgL z w, hhL z w]⟩⟩
private lemma isBddLip_clamp_of_lip (a b L : ℝ) (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ∀ z w, |g z - g w| ≤ L * ‖z - w‖) :
    IsBddLip (fun z ↦ max a (min b (g z))) :=
  ⟨⟨max |a| |b|, le_max_of_le_left (abs_nonneg a), fun z ↦ abs_le.mpr
      ⟨by linarith [le_max_left a (min b (g z)), neg_abs_le a, le_max_left |a| |b|],
        max_le ((le_abs_self a).trans (le_max_left _ _))
          ((min_le_left b (g z)).trans ((le_abs_self b).trans (le_max_right _ _)))⟩⟩,
    ⟨L, hL, fun z w ↦ by
      have : |max a (min b (g z)) - max a (min b (g w))| ≤ |min b (g z) - min b (g w)| := by
        simpa using abs_max_sub_max_le_max a (min b (g z)) a (min b (g w))
      have : |min b (g z) - min b (g w)| ≤ |g z - g w| := by
        simpa using abs_min_sub_min_le_max b (g z) b (g w)
      linarith [hg z w]⟩⟩
private lemma exists_bdd_lip_fEuc :
    ∃ M_f > 0, ∃ L_f > 0, (∀ z, ‖fEuc z‖ ≤ M_f) ∧ ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖ := by
  have bneg : ∀ {u}, IsBddLip u → IsBddLip (fun z ↦ -u z) :=
    fun hu ↦ by simpa using hu.const_mul (-1)
  have bsub : ∀ {u v}, IsBddLip u → IsBddLip v → IsBddLip (fun z ↦ u z - v z) :=
    fun hu hv ↦ by simpa only [sub_eq_add_neg] using hu.add (bneg hv)
  have bdiv : ∀ {u} (c : ℝ), IsBddLip u → IsBddLip (fun z ↦ u z / c) :=
    fun c hu ↦ by simpa only [div_eq_mul_inv, mul_comm] using hu.const_mul c⁻¹
  have binf : ∀ {u v}, IsBddLip u → IsBddLip v → IsBddLip (fun z ↦ min (u z) (v z)) :=
    fun {u v} hu hv ↦ by
      rw [show (fun z ↦ min (u z) (v z)) = fun z ↦ -max (-u z) (-v z) from funext fun z ↦ by
        simp only [min_def, max_def]; split_ifs <;> linarith]
      exact bneg ((bneg hu).sup_lip (bneg hv))
  have bf1 : ∀ {g h}, IsBddLip g → IsBddLip h → IsBddLip (fun z ↦ f1Base (g z) (h z)) :=
    fun hg hh ↦ by
      have c01 : ∀ {u}, IsBddLip u → IsBddLip (fun z ↦ clamp01 (u z)) :=
        fun hu ↦ (isBddLip_const 0).sup_lip (binf (isBddLip_const 1) hu)
      have hl := (isBddLip_const (-10)).add
        ((c01 ((hh.const_mul 8).add (isBddLip_const (1 / 2)))).const_mul 11)
      have hln := (isBddLip_const (-10)).add
        ((c01 (((bneg hh).const_mul 8).add (isBddLip_const (1 / 2)))).const_mul 11)
      have hu := c01 ((hg.const_mul 8).add (isBddLip_const (1 / 2)))
      exact (((hl.mul (binf (isBddLip_const 0) (hg.add (isBddLip_const (1 / 16))))).add
        (hln.mul ((isBddLip_const 0).sup_lip (bsub hg (isBddLip_const (1 / 16)))))).add
        ((bsub (isBddLip_const 1) hu).mul (bdiv 16 hl))).add (hu.mul (bdiv 16 (bneg hln)))
  have hcoord : ∀ i : Fin 2, IsBddLip (fun z : EuclideanSpace ℝ (Fin 2) ↦ clampHalf (z i)) :=
    fun i ↦ isBddLip_clamp_of_lip (-1 / 2) (1 / 2) 1 (by norm_num) fun z w ↦ by
      simpa [one_mul] using abs_coord_le_norm (z - w) i
  have hcut : IsBddLip cutoffEuc := isBddLip_clamp_of_lip 0 1 16 (by norm_num) fun z w ↦ by
    have hab : |16 * (5 / 16 - max (|z 0|) (|z 1|)) - 16 * (5 / 16 - max (|w 0|) (|w 1|))| =
        16 * |max (|z 0|) (|z 1|) - max (|w 0|) (|w 1|)| := by
      rw [show 16 * (5 / 16 - max (|z 0|) (|z 1|)) - 16 * (5 / 16 - max (|w 0|) (|w 1|)) =
          -(16 * (max (|z 0|) (|z 1|) - max (|w 0|) (|w 1|))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have h0 : |(|z 0|) - (|w 0|)| ≤ ‖z - w‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using abs_coord_le_norm (z - w) 0)
    have h1 : |(|z 1|) - (|w 1|)| ≤ ‖z - w‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using abs_coord_le_norm (z - w) 1)
    linarith [(abs_max_sub_max_le_max (|z 0|) (|z 1|) (|w 0|) (|w 1|)).trans (max_le h0 h1)]
  obtain ⟨⟨M0, hM0, h0M⟩, ⟨L0, hL0, h0L⟩⟩ := hcut.mul (bf1 (hcoord 0) (hcoord 1))
  obtain ⟨⟨M1, hM1, h1M⟩, ⟨L1, hL1, h1L⟩⟩ := hcut.mul (bf1 (hcoord 1) (bneg (hcoord 0)))
  refine ⟨M0 + M1 + 1, by positivity, L0 + L1 + 1, by positivity, fun z ↦ ?_, fun z w ↦ ?_⟩
  · have : |fEuc z 0| ≤ M0 := h0M z; have : |fEuc z 1| ≤ M1 := h1M z
    linarith [norm_fin2_le_add_abs (fEuc z)]
  · have : |(fEuc z - fEuc w) 0| ≤ L0 * ‖z - w‖ := h0L z w
    have : |(fEuc z - fEuc w) 1| ≤ L1 * ‖z - w‖ := h1L z w
    nlinarith [norm_fin2_le_add_abs (fEuc z - fEuc w), norm_nonneg (z - w)]
private lemma continuous_counterexampleField : Continuous counterexampleField := by
  obtain ⟨M_f, hMf, L_f, hLf, hbdd, hlip⟩ := exists_bdd_lip_fEuc
  set L_t := max L_f (16 * M_f); have hLt : 0 < L_t := lt_of_lt_of_le hLf (le_max_left _ _)
  have htlip : ∀ x y : UnitAddTorus (Fin 2),
      ‖counterexampleField x - counterexampleField y‖ ≤ L_t * torusDist x y := fun x y ↦ by
    by_cases hd : 1 / 8 ≤ torusDist x y
    · calc ‖counterexampleField x - counterexampleField y‖
          ≤ M_f + M_f := (norm_sub_le _ _).trans (add_le_add (hbdd _) (hbdd _))
        _ = (16 * M_f) * (1 / 8) := by ring
        _ ≤ L_t * torusDist x y := mul_le_mul (le_max_right _ _) hd (by norm_num) (by positivity)
    · push Not at hd
      have hnear : ∀ a b : UnitAddTorus (Fin 2), torusDist a b < 1 / 8 →
          max |minDisp 0 a 0| |minDisp 0 a 1| < 5 / 16 →
          ‖counterexampleField a - counterexampleField b‖ ≤ L_f * torusDist a b := by
        intro a b hab ha; set za := minDisp 0 a; set v := minDisp a b
        have hv : ‖v‖ = torusDist a b := norm_minDisp_eq_torusDist a b
        have hsum : ∀ i : Fin 2, |(za + v) i| < 1 / 2 := fun i ↦ by
          have hvi : |v i| < 1 / 8 := (abs_coord_le_norm v i).trans_lt (hv.symm ▸ hab)
          have hai : |za i| < 5 / 16 := by
            fin_cases i <;>
              first | exact (le_max_left _ _).trans_lt ha | exact (le_max_right _ _).trans_lt ha
          change |za i + v i| < 1 / 2; linarith [abs_add_le (za i) (v i)]
        have hzb : minDisp 0 b = za + v := by
          rw [← show Dynamics.toUnitAddTorus (za + v) = b by
            rw [toUnitAddTorus_add_eq_torusShift,
              show Dynamics.toUnitAddTorus za = a by
                simpa [torusShift_def] using torusShift_minDisp (0 : UnitAddTorus (Fin 2)) a,
              torusShift_minDisp]]
          exact minDisp_zero_toUnitAddTorus_of_abs_lt (hsum 0) (hsum 1)
        calc ‖counterexampleField a - counterexampleField b‖
            = ‖fEuc za - fEuc (za + v)‖ := by simp [counterexampleField, za, hzb]
          _ ≤ L_f * ‖za - (za + v)‖ := hlip _ _
          _ = L_f * torusDist a b := by rw [sub_add_cancel_left, norm_neg, hv]
      by_cases hx : max |minDisp 0 x 0| |minDisp 0 x 1| < 5 / 16
      · exact (hnear x y hd hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (torusDist_nonneg x y))
      · by_cases hy : max |minDisp 0 y 0| |minDisp 0 y 1| < 5 / 16
        · rw [norm_sub_rev, torusDist_comm]
          exact (hnear y x (torusDist_comm x y ▸ hd) hy).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (torusDist_nonneg y x))
        · push Not at hx hy
          have hz0 : ∀ z : EuclideanSpace ℝ (Fin 2), 5 / 16 ≤ max |z 0| |z 1| → fEuc z = 0 :=
            fun z hz ↦ by
              have hc : cutoffEuc z = 0 := clamp01_of_le_zero (by linarith)
              ext i; fin_cases i <;> simp [fEuc, vec2, hc]
          simp only [counterexampleField, hz0 _ hx, hz0 _ hy, sub_self, norm_zero]
          exact mul_nonneg hLt.le (torusDist_nonneg x y)
  refine Dynamics.isOpenQuotientMap_toUnitAddTorus.continuous_comp_iff.mp
    (Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L_t, div_pos hε hLt, fun y hy ↦ ?_⟩)
  rw [dist_eq_norm] at hy ⊢
  exact (htlip _ _).trans_lt ((mul_le_mul_of_nonneg_left (torusDist_toUnitAddTorus_le y x)
    hLt.le).trans_lt ((mul_lt_mul_of_pos_left hy hLt).trans_eq (mul_div_cancel₀ ε hLt.ne')))
private lemma continuous_fEuc : Continuous fEuc := by
  obtain ⟨_, _, L_f, hLf, _, hlip⟩ := exists_bdd_lip_fEuc
  refine Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε / L_f, div_pos hε hLf, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  exact (hlip w z).trans_lt ((mul_lt_mul_of_pos_left hw hLf).trans_eq (mul_div_cancel₀ ε hLf.ne'))
private noncomputable def counterexampleLagrangian
    (xv : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖xv.2 - counterexampleField xv.1‖ ^ 2 - torusGrad counterexamplePhi xv.1 xv.2
private lemma continuous_counterexampleLagrangian : Continuous counterexampleLagrangian :=
  (continuous_const.mul ((continuous_snd.sub
    (continuous_counterexampleField.comp continuous_fst)).norm.pow 2)).sub
    isC1Torus_counterexamplePhi.continuous_torusGrad_apply
private lemma isSuperlinearLagrangian_counterexampleLagrangian :
    IsSuperlinearLagrangian counterexampleLagrangian := by
  obtain ⟨M_f, hMf, _, _, hbdd, _⟩ := exists_bdd_lip_fEuc
  intro M; refine ⟨max (2 * (max M 0 + M_f + 7)) (max M_f 1), by positivity, fun x v hv ↦ ?_⟩
  have hv_Mf : M_f ≤ ‖v‖ := (le_max_left M_f 1).trans ((le_max_right _ _).trans hv)
  have hv_big : 2 * (max M 0 + M_f + 7) ≤ ‖v‖ := (le_max_left _ _).trans hv
  have hfx : ‖counterexampleField x‖ ≤ M_f := hbdd (minDisp 0 x)
  have hsq : (‖v‖ - M_f) ^ 2 ≤ ‖v - counterexampleField x‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [norm_sub_norm_le v (counterexampleField x)]) 2
  have hgrad : torusGrad counterexamplePhi x v ≤ 7 * ‖v‖ := by
    rw [torusGrad_counterexamplePhi]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (abs_gDerivCirc_le _) (abs_coord_le_norm v 0) (abs_nonneg _) (by norm_num)))
  unfold counterexampleLagrangian; nlinarith [le_max_left M 0, norm_nonneg v, sq_nonneg M_f]
private lemma isViscositySolution_counterexampleLagrangian :
    IsViscositySolution counterexampleLagrangian counterexamplePhi 0 := by
  have hH : ∀ x, legendreHamiltonian counterexampleLagrangian x (-torusGrad counterexamplePhi x) =
      0 := fun x ↦ by
    rw [legendreHamiltonian_apply]
    simp_rw [show ∀ v : EuclideanSpace ℝ (Fin 2), (-torusGrad counterexamplePhi x) v -
      counterexampleLagrangian (x, v) = -(1 / 2 : ℝ) * ‖v - counterexampleField x‖ ^ 2 from
      fun v ↦ by simp only [neg_apply, counterexampleLagrangian]; ring]
    exact le_antisymm
      (csSup_le ⟨0, counterexampleField x, by simp⟩
        (by rintro _ ⟨v, rfl⟩; nlinarith [sq_nonneg ‖v - counterexampleField x‖]))
      (le_csSup ⟨0, by rintro _ ⟨v, rfl⟩; nlinarith [sq_nonneg ‖v - counterexampleField x‖]⟩
        ⟨counterexampleField x, by simp⟩)
  refine ⟨isC1Torus_counterexamplePhi.continuous,
    ⟨isC1Torus_counterexamplePhi.continuous.upperSemicontinuous, fun x p hp ↦ by
      rw [isC1Torus_counterexamplePhi.hadamardSuperdiff_eq_singleton, Set.mem_singleton_iff] at hp
      rw [hp, hH]⟩,
    ⟨isC1Torus_counterexamplePhi.continuous.lowerSemicontinuous, fun x p hp ↦ by
      rw [isC1Torus_counterexamplePhi.hadamardSubdiff_eq_singleton, Set.mem_singleton_iff] at hp
      rw [hp, hH]⟩⟩
private lemma proximalAimingFeedback_counterexample {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    {x : UnitAddTorus (Fin 2)} (hx : |minDisp 0 x 0| ≤ 5 / 16) :
    proximalAimingFeedback counterexampleLagrangian counterexamplePhi κ x =
      counterexampleField (torusShift x (-EuclideanSpace.single (0 : Fin 2) κ)) := by
  set b₀ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single (0 : Fin 2) κ
  set y_x := torusShift x b₀
  set v_x := proximalAimingFeedback counterexampleLagrangian counterexamplePhi κ x
  have hsubg : ∀ w : EuclideanSpace ℝ (Fin 2), moreauSubgrad b₀ κ w = w 0 := fun w ↦ by
    rw [moreauSubgrad_apply, show ⟪b₀, w⟫_ℝ = -κ * w 0 by
      simp [b₀, inner_neg_left, EuclideanSpace.inner_single_left]]; field_simp [hκ.1.ne']
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 2), torusGrad counterexamplePhi y_x w = w 0 := fun w ↦ by
    rw [torusGrad_counterexamplePhi]; unfold gDerivCirc
    have hx0 : Dynamics.toUnitAddTorus (minDisp 0 x) = x := by
      simpa [torusShift_def] using torusShift_minDisp (0 : UnitAddTorus (Fin 2)) x
    have hy0 : y_x 0 = ((minDisp 0 x 0 - κ : ℝ) : UnitAddCircle) := by
      rw [show y_x = Dynamics.toUnitAddTorus (minDisp 0 x + b₀) by
        rw [toUnitAddTorus_add_eq_torusShift, hx0]]
      change (((minDisp 0 x + b₀) 0 : ℝ) : UnitAddCircle) = _; simp [b₀, sub_eq_add_neg]
    have habs : |minDisp 0 x 0 - κ| ≤ 3 / 8 := by
      linarith [abs_sub (minDisp 0 x 0) κ, abs_of_pos hκ.1, hκ.2]
    have hdist : dist (y_x 0) 0 ≤ 3 / 8 := by
      rw [hy0, dist_coe_unitAddCircle_zero_of_abs_le (habs.trans (by norm_num))]; exact habs
    rw [min_eq_left (by linarith), one_mul]
  have hspec := (isProximalAimingVelocity_iff.mp (isProximalAimingVelocity_proximalAimingFeedback
    continuous_counterexampleLagrangian isSuperlinearLagrangian_counterexampleLagrangian
    counterexamplePhi κ x)) (counterexampleField y_x)
  rw [moreauMinimizer_counterexamplePhi hκ hx] at hspec
  change -moreauSubgrad b₀ κ (counterexampleField y_x) -
      counterexampleLagrangian (y_x, counterexampleField y_x) ≤
    -moreauSubgrad b₀ κ v_x - counterexampleLagrangian (y_x, v_x) at hspec
  simp only [counterexampleLagrangian, hsubg, hgrad, sub_self, norm_zero] at hspec
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖v_x - counterexampleField y_x‖,
      norm_nonneg (v_x - counterexampleField y_x)]))

/-! ### Section 3: Explicit formulas on Corner 0 / Transit 0→1 and `Stage` operations -/

private lemma cutoffEuc_vec2_eq_one (x y : ℝ) (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    cutoffEuc (vec2 x y) = 1 := by
  unfold cutoffEuc; rw [vec2_zero, vec2_one]; exact clamp01_of_one_le (by linarith [max_le hx hy])
private lemma fEuc_corner0 {x y : ℝ} (hx0 : -1 / 4 ≤ x) (hx1 : x ≤ -1 / 16)
    (hy0 : -1 / 4 ≤ y) (hy1 : y ≤ -1 / 16) :
    fEuc (vec2 x y) = vec2 (-10 * (x + 1 / 8)) (y + 1 / 8) := by
  have hc := cutoffEuc_vec2_eq_one x y (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcx := clampHalf_of_Icc (t := x) (by linarith) (by linarith)
  have hcy := clampHalf_of_Icc (t := y) (by linarith) (by linarith)
  have hl1 : lamFun y = -10 := by unfold lamFun; rw [clamp01_of_le_zero (by linarith)]; ring
  have hl2 : lamFun (-x) = 1 := by unfold lamFun; rw [clamp01_of_one_le (by linarith)]; ring
  unfold fEuc; simp only [hc, one_mul, vec2_zero, vec2_one, hcx, hcy]; unfold f1Base
  rw [min_eq_right (by linarith : x + 1 / 16 ≤ 0), max_eq_left (by linarith : x - 1 / 16 ≤ 0),
    clamp01_of_le_zero (by linarith : 8 * x + 1 / 2 ≤ 0),
    min_eq_right (by linarith : y + 1 / 16 ≤ 0), max_eq_left (by linarith : y - 1 / 16 ≤ 0),
    clamp01_of_le_zero (by linarith : 8 * y + 1 / 2 ≤ 0), hl1, hl2]; congr 1 <;> ring
private lemma fEuc_transit01 {x y : ℝ} (hx0 : -1 / 4 ≤ x) (hx1 : x ≤ -1 / 16)
    (hy0 : -1 / 16 ≤ y) (hy1 : y ≤ 1 / 16) :
    fEuc (vec2 x y) = vec2 ((-10 + 88 * (y + 1 / 16)) * (x + 1 / 8))
      (1 / 16 + 9 / 2 * (y + 1 / 16)) := by
  have hc := cutoffEuc_vec2_eq_one x y (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcx := clampHalf_of_Icc (t := x) (by linarith) (by linarith)
  have hcy := clampHalf_of_Icc (t := y) (by linarith) (by linarith)
  have hl_y : lamFun y = -10 + 88 * (y + 1 / 16) := by
    unfold lamFun; rw [clamp01_of_Icc (by linarith) (by linarith)]; ring
  have hl_nx : lamFun (-x) = 1 := by unfold lamFun; rw [clamp01_of_one_le (by linarith)]; ring
  have hl_x : lamFun x = -10 := by unfold lamFun; rw [clamp01_of_le_zero (by linarith)]; ring
  unfold fEuc; simp only [hc, one_mul, vec2_zero, vec2_one, hcx, hcy]; unfold f1Base
  rw [min_eq_right (by linarith : x + 1 / 16 ≤ 0), max_eq_left (by linarith : x - 1 / 16 ≤ 0),
    clamp01_of_le_zero (by linarith : 8 * x + 1 / 2 ≤ 0),
    min_eq_left (by linarith : (0 : ℝ) ≤ y + 1 / 16), max_eq_left (by linarith : y - 1 / 16 ≤ 0),
    clamp01_of_Icc (by linarith : (0 : ℝ) ≤ 8 * y + 1 / 2) (by linarith : 8 * y + 1 / 2 ≤ 1),
    neg_neg, hl_y, hl_nx, hl_x]; congr 1 <;> ring
private structure Stage where
  dur : ℝ
  dur_pos : 0 < dur
  curve : ℝ → EuclideanSpace ℝ (Fin 2)
  cont : ContinuousOn curve (Set.Icc 0 dur)
  int_eq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ dur → curve b - curve a = ∫ u in a..b, fEuc (curve u)
  inBox : ∀ s ∈ Set.Icc 0 dur, |curve s 0| ≤ 1 / 8 ∧ |curve s 1| ≤ 1 / 8
private noncomputable def Stage.ofVec2 {dur : ℝ} (hdur : 0 < dur) (x y : ℝ → ℝ)
    (h : ∀ s ∈ Set.Icc 0 dur, HasDerivAt (fun t ↦ vec2 (x t) (y t))
      (fEuc (vec2 (x s) (y s))) s ∧ |x s| ≤ 1 / 8 ∧ |y s| ≤ 1 / 8) : Stage :=
  { dur, dur_pos := hdur, curve := fun t ↦ vec2 (x t) (y t)
    cont := fun s hs ↦ (h s hs).1.continuousAt.continuousWithinAt
    int_eq := fun a b ha hab hb ↦ by
      have hcc : ContinuousOn (fun t ↦ vec2 (x t) (y t)) (Set.Icc 0 dur) :=
        fun s hs ↦ (h s hs).1.continuousAt.continuousWithinAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (h s (Set.Icc_subset_Icc ha hb (Set.uIcc_of_le hab ▸ hs))).1)
        ((continuous_fEuc.comp_continuousOn (hcc.mono
          (Set.Icc_subset_Icc ha hb))).intervalIntegrable_of_Icc hab)).symm
    inBox := fun s hs ↦ (h s hs).2 }
private noncomputable def Stage.rot90 (S : Stage) : Stage :=
  { dur := S.dur, dur_pos := S.dur_pos, curve := fun t ↦ rot90CLM (S.curve t)
    cont := rot90CLM.continuous.comp_continuousOn S.cont
    int_eq := fun a b ha hab hb ↦ by
      have hi : IntervalIntegrable (fun u ↦ fEuc (S.curve u)) volume a b :=
        (continuous_fEuc.comp_continuousOn (S.cont.mono
          (Set.Icc_subset_Icc ha hb))).intervalIntegrable_of_Icc (μ := volume) hab
      rw [← map_sub, S.int_eq a b ha hab hb, ← rot90CLM.intervalIntegral_comp_comm hi]
      exact intervalIntegral.integral_congr fun u _ ↦ (fEuc_rot90 (S.curve u)).symm
    inBox := fun s hs ↦ by
      rw [rot90CLM_apply_zero, rot90CLM_apply_one, abs_neg]
      exact ⟨(S.inBox s hs).2, (S.inBox s hs).1⟩ }
private noncomputable def Stage.rotPow : ℕ → Stage → Stage
  | 0, S => S
  | m + 1, S => (Stage.rotPow m S).rot90
private lemma Stage.rotPow_dur (m : ℕ) (S : Stage) : (S.rotPow m).dur = S.dur := by
  induction m with | zero => rfl | succ k ih => exact ih
private lemma Stage.rotPow_curve (m : ℕ) (S : Stage) (t : ℝ) :
    (S.rotPow m).curve t = rot90CLM^[m] (S.curve t) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [Stage.rotPow, Stage.rot90, Function.iterate_succ_apply', ih]
private noncomputable def Stage.append (S₁ S₂ : Stage) (hmatch : S₁.curve S₁.dur = S₂.curve 0) :
    Stage := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if t ≤ S₁.dur then S₁.curve t else S₂.curve (t - S₁.dur)
  have hg1 : ∀ t ∈ Set.Icc 0 S₁.dur, g t = S₁.curve t :=
    fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht.2)
  have hg2 : ∀ t ∈ Set.Icc S₁.dur (S₁.dur + S₂.dur), g t = S₂.curve (t - S₁.dur) := fun t ht ↦ by
    dsimp only [g]; split_ifs with h
    · rw [le_antisymm h ht.1, sub_self, hmatch]
    · rfl
  have hcont : ContinuousOn g (Set.Icc 0 (S₁.dur + S₂.dur)) := by
    rw [(Icc_union_Icc_eq_Icc S₁.dur_pos.le (by linarith [S₂.dur_pos])).symm]
    exact ContinuousOn.union_of_isClosed (S₁.cont.congr hg1)
      ((S₂.cont.comp (continuous_sub_right S₁.dur).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr hg2) isClosed_Icc isClosed_Icc
  exact
    { dur := S₁.dur + S₂.dur, dur_pos := add_pos S₁.dur_pos S₂.dur_pos, curve := g, cont := hcont
      int_eq := fun a b ha hab hb ↦ by
        by_cases hb1 : b ≤ S₁.dur
        · rw [intervalIntegral.integral_congr (g := fun u ↦ fEuc (S₁.curve u)) fun u hu ↦ by
              rw [Set.uIcc_of_le hab] at hu; rw [hg1 u ⟨ha.trans hu.1, hu.2.trans hb1⟩],
            hg1 b ⟨ha.trans hab, hb1⟩, hg1 a ⟨ha, hab.trans hb1⟩]
          exact S₁.int_eq a b ha hab hb1
        · push Not at hb1
          by_cases ha1 : S₁.dur ≤ a
          · rw [intervalIntegral.integral_congr (g := fun u ↦ fEuc (S₂.curve (u - S₁.dur)))
                fun u hu ↦ by
                  rw [Set.uIcc_of_le hab] at hu; rw [hg2 u ⟨ha1.trans hu.1, hu.2.trans hb⟩],
              intervalIntegral.integral_comp_sub_right (fun u ↦ fEuc (S₂.curve u)) S₁.dur,
              hg2 b ⟨ha1.trans hab, hb⟩, hg2 a ⟨ha1, hab.trans hb⟩]
            exact S₂.int_eq (a - S₁.dur) (b - S₁.dur) (by linarith) (by linarith) (by linarith)
          · push Not at ha1
            have hc_fg : ContinuousOn (fun u ↦ fEuc (g u)) (Set.Icc 0 (S₁.dur + S₂.dur)) :=
              continuous_fEuc.comp_continuousOn hcont
            have hi1 := (hc_fg.mono (Set.Icc_subset_Icc ha
              (by linarith [S₂.dur_pos]))).intervalIntegrable_of_Icc (μ := volume) ha1.le
            have hi2 := (hc_fg.mono (Set.Icc_subset_Icc S₁.dur_pos.le hb)).intervalIntegrable_of_Icc
              (μ := volume) hb1.le
            have h1 : (∫ u in a..S₁.dur, fEuc (g u)) = ∫ u in a..S₁.dur, fEuc (S₁.curve u) :=
              intervalIntegral.integral_congr fun u hu ↦ by
                rw [Set.uIcc_of_le ha1.le] at hu; exact hg1 u ⟨ha.trans hu.1, hu.2⟩ ▸ rfl
            have h2 : (∫ u in S₁.dur..b, fEuc (g u)) =
                ∫ u in S₁.dur..b, fEuc (S₂.curve (u - S₁.dur)) :=
              intervalIntegral.integral_congr fun u hu ↦ by
                rw [Set.uIcc_of_le hb1.le] at hu; exact hg2 u ⟨hu.1, hu.2.trans hb⟩ ▸ rfl
            rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2,
              intervalIntegral.integral_comp_sub_right (fun u ↦ fEuc (S₂.curve u)) S₁.dur, sub_self,
              ← S₁.int_eq a S₁.dur ha ha1.le le_rfl,
              ← S₂.int_eq 0 (b - S₁.dur) le_rfl (by linarith) (by linarith),
              hg2 b ⟨hb1.le, hb⟩, hg1 a ⟨ha, ha1.le⟩, hmatch]; abel
      inBox := fun s hs ↦ by
        dsimp only [g]; split_ifs with hle
        · exact S₁.inBox s ⟨hs.1, hle⟩
        · push Not at hle; exact S₂.inBox (s - S₁.dur) ⟨by linarith, by linarith [hs.2]⟩ }
private lemma Stage.append_curve_zero (S₁ S₂ : Stage) (hmatch : S₁.curve S₁.dur = S₂.curve 0) :
    (S₁.append S₂ hmatch).curve 0 = S₁.curve 0 := by simp [Stage.append, S₁.dur_pos.le]
private lemma Stage.append_curve_dur (S₁ S₂ : Stage) (hmatch : S₁.curve S₁.dur = S₂.curve 0) :
    (S₁.append S₂ hmatch).curve (S₁.append S₂ hmatch).dur = S₂.curve S₂.dur := by
  simp [Stage.append, not_le.mpr S₂.dur_pos]
private lemma Stage.append_integral (S₁ S₂ : Stage) (hmatch : S₁.curve S₁.dur = S₂.curve 0)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Continuous h) :
    (∫ u in (0 : ℝ)..(S₁.append S₂ hmatch).dur, h ((S₁.append S₂ hmatch).curve u)) =
      (∫ u in (0 : ℝ)..S₁.dur, h (S₁.curve u)) + ∫ u in (0 : ℝ)..S₂.dur, h (S₂.curve u) := by
  set S := S₁.append S₂ hmatch
  have hcS : ContinuousOn (fun u ↦ h (S.curve u)) (Set.Icc 0 S.dur) := hh.comp_continuousOn S.cont
  have hi1 := (hcS.mono (Set.Icc_subset_Icc_right
    (by dsimp [S, Stage.append]; linarith [S₂.dur_pos]))).intervalIntegrable_of_Icc
    (μ := volume) S₁.dur_pos.le
  have hi2 := (hcS.mono (Set.Icc_subset_Icc_left S₁.dur_pos.le)).intervalIntegrable_of_Icc
    (μ := volume) (by dsimp [S, Stage.append]; linarith [S₂.dur_pos])
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le S₁.dur_pos.le] at hu; simp [S, Stage.append, hu.2]
  · rw [intervalIntegral.integral_congr (g := fun u ↦ h (S₂.curve (u - S₁.dur))) fun u hu ↦ by
        rw [Set.uIcc_of_le (by dsimp [S, Stage.append]; linarith [S₂.dur_pos])] at hu
        dsimp only [S, Stage.append]; split_ifs with hle
        · rw [le_antisymm hle hu.1, sub_self, hmatch]
        · rfl,
      show S.dur = S₁.dur + S₂.dur from rfl,
      intervalIntegral.integral_comp_sub_right (fun u ↦ h (S₂.curve u)) S₁.dur]
    simp

/-! ### Section 4: Four-saddle heteroclinic cycle and exact action bounds -/

private noncomputable def transitShift : ℝ := (2 / 81 : ℝ) * (101 * Real.log 10 - 99)
private lemma one_lt_log_ten : (1 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]; linarith [Real.exp_one_lt_d9]
private lemma transitShift_pos : 0 < transitShift := by
  unfold transitShift; linarith [one_lt_log_ten]
private noncomputable def dwellTime : ℕ → ℝ
  | 0 => 1
  | m + 1 => 10 * dwellTime m + transitShift
private lemma dwellTime_ge_pow (m : ℕ) : (10 : ℝ) ^ m ≤ dwellTime m := by
  induction m with
  | zero => simp [dwellTime]
  | succ k ih => rw [dwellTime, pow_succ']; linarith [transitShift_pos]
private lemma one_le_dwellTime (m : ℕ) : 1 ≤ dwellTime m :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans (dwellTime_ge_pow m)
private lemma sum_dwellTime_le (m : ℕ) :
    ∑ j ∈ Finset.range m, dwellTime j ≤ dwellTime m / 9 := by
  induction m with
  | zero => simp [dwellTime]
  | succ k ih => rw [Finset.sum_range_succ, dwellTime]; linarith [transitShift_pos]
private lemma hasDerivAt_exp_comp {p : ℝ → ℝ} {p' s : ℝ} (hp : HasDerivAt p p' s) :
    HasDerivAt (fun t ↦ Real.exp (p t)) (Real.exp (p s) * p') s :=
  (Real.hasDerivAt_exp (p s)).comp s hp
private noncomputable def corner0Stage (τ : ℝ) (hτ : 1 ≤ τ) : Stage :=
  Stage.ofVec2 (by linarith) (fun s ↦ -1 / 8 + (1 / 16) * Real.exp (-10 * s))
    (fun s ↦ -1 / 8 + (1 / 16) * Real.exp (s - τ)) fun s hs ↦ by
    have := Real.exp_le_one_iff.mpr (by linarith [hs.1] : -10 * s ≤ 0)
    have := Real.exp_le_one_iff.mpr (by linarith [hs.2] : s - τ ≤ 0)
    have := Real.exp_pos (-10 * s); have := Real.exp_pos (s - τ)
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [fEuc_corner0 (by linarith) (by linarith) (by linarith) (by linarith)]
    refine hasDerivAt_vec2 ?_ ?_
    · convert ((hasDerivAt_exp_comp ((hasDerivAt_id' s).const_mul (-10 : ℝ))).const_mul
        (1 / 16 : ℝ)).const_add (-1 / 8 : ℝ) using 1; ring
    · convert ((hasDerivAt_exp_comp ((hasDerivAt_id' s).sub_const τ)).const_mul
        (1 / 16 : ℝ)).const_add (-1 / 8 : ℝ) using 1; ring
private noncomputable def phiTrans (s : ℝ) : ℝ :=
  -(101 / 9 : ℝ) * s + (22 / 81 : ℝ) * (Real.exp ((9 / 2) * s) - 1)
private lemma phiTrans_nonpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ (2 / 9 : ℝ) * Real.log 10) :
    phiTrans s ≤ 0 := by
  let ψ : ℝ → ℝ := fun u ↦ 11 * (Real.exp u - 1) - 101 * u
  have hψd : ∀ u, HasDerivAt ψ (11 * Real.exp u - 101) u := fun u ↦
    (((Real.hasDerivAt_exp u).sub_const 1).const_mul (11 : ℝ)).sub
      (by simpa using (hasDerivAt_id' u).const_mul (101 : ℝ))
  set u := (9 / 2 : ℝ) * s; have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ Real.log 10 := by dsimp [u]; linarith
  rw [show phiTrans s = (2 / 81 : ℝ) * ψ u by dsimp [phiTrans, ψ, u]; ring]
  suffices ψ u ≤ 0 by linarith
  by_cases hcut : Real.exp u ≤ 101 / 11
  · exact (antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (fun x _ ↦ (hψd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψd x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hψd x).deriv]; linarith [Real.exp_le_exp.mpr hx.2.le])
      ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0).trans_eq (by simp [ψ])
  · push Not at hcut
    exact (monotoneOn_of_deriv_nonneg (convex_Icc u (Real.log 10))
      (fun x _ ↦ (hψd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψd x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hψd x).deriv]; linarith [Real.exp_le_exp.mpr hx.1.le])
      ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1).trans (by
        dsimp [ψ]; rw [Real.exp_log (by norm_num : (0 : ℝ) < 10)]; linarith [one_lt_log_ten])
private noncomputable def transit01Stage (τ : ℝ) (hτ : 1 ≤ τ) : Stage :=
  Stage.ofVec2 (mul_pos (by norm_num : (0 : ℝ) < 2 / 9) (Real.log_pos (by norm_num : (1 : ℝ) < 10)))
    (fun s ↦ -1 / 8 + (1 / 16) * Real.exp (-10 * τ) * Real.exp (phiTrans s))
    (fun s ↦ -1 / 16 + (1 / 72) * (Real.exp ((9 / 2) * s) - 1)) fun s hs ↦ by
    have : 0 < (1 / 16 : ℝ) * Real.exp (-10 * τ) := by positivity
    have : (1 / 16 : ℝ) * Real.exp (-10 * τ) < 1 / 16 := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -10 * τ < 0); linarith
    have := Real.exp_le_one_iff.mpr (phiTrans_nonpos hs.1 hs.2); have := Real.exp_pos (phiTrans s)
    have := Real.one_le_exp (by linarith [hs.1] : 0 ≤ (9 / 2) * s)
    have : Real.exp ((9 / 2) * s) ≤ 10 :=
      (Real.exp_le_exp.mpr (by linarith [hs.2] : (9 / 2) * s ≤ Real.log 10)).trans_eq
        (Real.exp_log (by norm_num))
    refine ⟨?_, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [fEuc_transit01 (by nlinarith) (by nlinarith) (by linarith) (by linarith)]
    have hphid : HasDerivAt phiTrans
        (-(101 / 9 : ℝ) + (11 / 9 : ℝ) * Real.exp ((9 / 2) * s)) s := by
      refine HasDerivAt.add ?_ ?_
      · convert (hasDerivAt_id' s).const_mul (-(101 / 9 : ℝ)) using 1; ring
      · convert ((hasDerivAt_exp_comp ((hasDerivAt_id' s).const_mul (9 / 2 : ℝ))).sub_const
          1).const_mul (22 / 81 : ℝ) using 1; ring
    refine hasDerivAt_vec2 ?_ ?_
    · convert ((hasDerivAt_exp_comp hphid).const_mul ((1 / 16) * Real.exp (-10 * τ))).const_add
        (-1 / 8 : ℝ) using 1; ring
    · convert (((hasDerivAt_exp_comp ((hasDerivAt_id' s).const_mul (9 / 2 : ℝ))).sub_const
        1).const_mul (1 / 72 : ℝ)).const_add (-1 / 16 : ℝ) using 1; ring
private lemma transit01Stage_dur_le (τ : ℝ) (hτ : 1 ≤ τ) : (transit01Stage τ hτ).dur ≤ 2 := by
  change (2 / 9 : ℝ) * Real.log 10 ≤ 2
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
private noncomputable def dwellStage (m : ℕ) : Stage :=
  (corner0Stage (dwellTime m) (one_le_dwellTime m)).rotPow m
private noncomputable def transitStage (m : ℕ) : Stage :=
  (transit01Stage (dwellTime m) (one_le_dwellTime m)).rotPow m
private lemma dwell_transit_match (m : ℕ) :
    (dwellStage m).curve (dwellStage m).dur = (transitStage m).curve 0 := by
  simp only [dwellStage, transitStage, Stage.rotPow_dur, Stage.rotPow_curve]
  congr 1; simp [corner0Stage, transit01Stage, Stage.ofVec2, phiTrans]; congr 1; ring
private lemma transit_dwell_match (m : ℕ) :
    (transitStage m).curve (transitStage m).dur = (dwellStage (m + 1)).curve 0 := by
  simp only [transitStage, dwellStage, Stage.rotPow_dur, Stage.rotPow_curve,
    Function.iterate_succ_apply]
  congr 1
  simp only [transit01Stage, corner0Stage, Stage.ofVec2, rot90CLM_vec2, mul_zero, Real.exp_zero,
    mul_one, zero_sub]
  have hexp9 : Real.exp ((9 / 2 : ℝ) * ((2 / 9 : ℝ) * Real.log 10)) = 10 := by
    rw [show (9 / 2 : ℝ) * ((2 / 9 : ℝ) * Real.log 10) = Real.log 10 by ring,
      Real.exp_log (by norm_num)]
  have hphi_end : phiTrans ((2 / 9 : ℝ) * Real.log 10) = -transitShift := by
    unfold phiTrans transitShift; rw [hexp9]; ring
  rw [hphi_end, hexp9, mul_assoc, ← Real.exp_add, dwellTime]
  congr 1
  · congr 2; ring
  · ring
private noncomputable def prefixStageAux :
    (m : ℕ) → { S : Stage // S.curve S.dur = (dwellStage m).curve (dwellStage m).dur }
  | 0 => ⟨dwellStage 0, rfl⟩
  | m + 1 =>
    let prev := prefixStageAux m
    let step := (transitStage m).append (dwellStage (m + 1)) (transit_dwell_match m)
    ⟨prev.1.append step (by rw [prev.2, Stage.append_curve_zero]; exact dwell_transit_match m),
      by rw [Stage.append_curve_dur, Stage.append_curve_dur]⟩
private noncomputable def prefixStage (m : ℕ) : Stage := (prefixStageAux m).1
private lemma prefixStage_succ (m : ℕ) :
    prefixStage (m + 1) = (prefixStage m).append
      ((transitStage m).append (dwellStage (m + 1)) (transit_dwell_match m))
      (by dsimp only [prefixStage]; rw [(prefixStageAux m).2, Stage.append_curve_zero];
          exact dwell_transit_match m) := rfl
private noncomputable def zInit : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-1 / 16) (-1 / 8 + (1 / 16) * Real.exp (-1))
private lemma prefixStage_curve_zero (m : ℕ) : (prefixStage m).curve 0 = zInit := by
  induction m with
  | zero =>
    unfold prefixStage prefixStageAux dwellStage Stage.rotPow corner0Stage Stage.ofVec2 zInit
      dwellTime
    simp only [mul_zero, Real.exp_zero, mul_one, zero_sub]; congr 1; ring
  | succ k ih => rw [prefixStage_succ, Stage.append_curve_zero, ih]
private lemma prefixStage_dur_succ (m : ℕ) :
    (prefixStage (m + 1)).dur = (prefixStage m).dur + (transitStage m).dur + dwellTime (m + 1) := by
  rw [prefixStage_succ]; simp only [Stage.append, dwellStage, Stage.rotPow_dur, corner0Stage,
    Stage.ofVec2]; ring
private lemma prefixStage_dur_ge (m : ℕ) : dwellTime m ≤ (prefixStage m).dur := by
  cases m with
  | zero => simp [prefixStage, prefixStageAux, dwellStage, Stage.rotPow_dur, corner0Stage,
      Stage.ofVec2]
  | succ k =>
    rw [prefixStage_dur_succ]; linarith [(prefixStage k).dur_pos, (transitStage k).dur_pos]
private lemma prefixStage_dur_le (m : ℕ) :
    (prefixStage m).dur ≤ (∑ j ∈ Finset.range (m + 1), dwellTime j) + 2 * m := by
  induction m with
  | zero => simp [prefixStage, prefixStageAux, dwellStage, Stage.rotPow_dur, corner0Stage,
      Stage.ofVec2]
  | succ k ih =>
    rw [prefixStage_dur_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have ht : (transitStage k).dur ≤ 2 := by
      rw [transitStage, Stage.rotPow_dur]; exact transit01Stage_dur_le _ _
    linarith
private noncomputable def exactIntegrand (κ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖fEuc z - fEuc (z + EuclideanSpace.single (0 : Fin 2) κ)‖ ^ 2
private lemma continuous_exactIntegrand (κ : ℝ) : Continuous (exactIntegrand κ) :=
  continuous_const.mul
    ((continuous_fEuc.sub (continuous_fEuc.comp (continuous_id.add continuous_const))).norm.pow 2)
private lemma exactIntegrand_le_of_lip {L_f κ : ℝ} (hκ : 0 ≤ κ)
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (z : EuclideanSpace ℝ (Fin 2)) :
    exactIntegrand κ z ≤ (1 / 2 : ℝ) * L_f ^ 2 * κ ^ 2 := by
  unfold exactIntegrand
  have hnorm : ‖z - (z + EuclideanSpace.single (0 : Fin 2) κ)‖ = κ := by
    rw [sub_add_cancel_left, norm_neg]
    have hsq : ‖EuclideanSpace.single (0 : Fin 2) κ‖ ^ 2 = κ ^ 2 := by rw [norm_sq_fin2]; simp
    have := Real.sqrt_sq (norm_nonneg (EuclideanSpace.single (0 : Fin 2) κ))
    rw [hsq, Real.sqrt_sq hκ] at this; exact this.symm
  have h1 : ‖fEuc z - fEuc (z + EuclideanSpace.single (0 : Fin 2) κ)‖ ≤ L_f * κ := by
    have h := hlip z (z + EuclideanSpace.single (0 : Fin 2) κ); rwa [hnorm] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
private lemma rot90_iterate_mod (m : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    rot90CLM^[m] z = rot90CLM^[m % 4] z := by
  have h4 : ∀ w : EuclideanSpace ℝ (Fin 2), rot90CLM^[4] w = w := fun w ↦ by
    ext i; fin_cases i <;> simp [rot90CLM_apply_zero, rot90CLM_apply_one]
  conv_lhs => rw [← Nat.div_add_mod m 4, add_comm, Function.iterate_add_apply]
  have h4k : ∀ k : ℕ, rot90CLM^[4 * k] z = z := fun k ↦ by
    induction k with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, h4, ih]
  rw [h4k]
private lemma exactIntegrand_corner0_rot {x y κ : ℝ} (hκ : 0 ≤ κ)
    (hx0 : -1 / 8 ≤ x) (hx1 : x ≤ -1 / 16) (hy0 : -1 / 8 ≤ y) (hy1 : y ≤ -1 / 16) :
    (x + κ ≤ -1 / 16 → exactIntegrand κ (vec2 x y) = 50 * κ ^ 2) ∧
    (y + κ ≤ -1 / 16 → exactIntegrand κ (rot90CLM (vec2 x y)) = (1 / 2 : ℝ) * κ ^ 2) ∧
    (κ ≤ 1 / 8 → exactIntegrand κ (rot90CLM^[2] (vec2 x y)) = 50 * κ ^ 2) ∧
    (κ ≤ 1 / 8 → exactIntegrand κ (rot90CLM^[3] (vec2 x y)) = (1 / 2 : ℝ) * κ ^ 2) := by
  have he_add : ∀ a b : ℝ, vec2 a b + EuclideanSpace.single (0 : Fin 2) κ = vec2 (a + κ) b :=
    fun a b ↦ by ext i; fin_cases i <;> simp [vec2]
  have hsub_sq : ∀ a b c d : ℝ, ‖vec2 a b - vec2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 :=
    fun a b c d ↦ by rw [norm_sq_fin2]; rfl
  refine ⟨fun hxk ↦ ?_, fun hyk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · unfold exactIntegrand
    rw [he_add, fEuc_corner0 (by linarith) hx1 (by linarith) hy1,
      fEuc_corner0 (by linarith) hxk (by linarith) hy1, hsub_sq]; ring
  · unfold exactIntegrand
    rw [rot90CLM_vec2, he_add,
      show vec2 (y + κ) (-x) = rot90CLM (vec2 x (y + κ)) by rw [rot90CLM_vec2],
      show vec2 y (-x) = rot90CLM (vec2 x y) by rw [rot90CLM_vec2],
      fEuc_rot90, fEuc_rot90, fEuc_corner0 (by linarith) hx1 (by linarith) hy1,
      fEuc_corner0 (by linarith) hx1 (by linarith) hyk, rot90CLM_vec2, rot90CLM_vec2, hsub_sq]; ring
  · unfold exactIntegrand
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot90CLM_vec2]
    rw [he_add, show vec2 (-x + κ) (-y) = rot90CLM (rot90CLM (vec2 (x - κ) y)) by
        simp [rot90CLM_vec2]; congr 1; ring,
      show vec2 (-x) (-y) = rot90CLM (rot90CLM (vec2 x y)) by simp [rot90CLM_vec2],
      fEuc_rot90, fEuc_rot90, fEuc_rot90, fEuc_rot90,
      fEuc_corner0 (by linarith) hx1 (by linarith) hy1,
      fEuc_corner0 (by linarith) (by linarith) (by linarith) hy1]
    simp only [rot90CLM_vec2]; rw [hsub_sq]; ring
  · unfold exactIntegrand
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot90CLM_vec2, neg_neg]
    rw [he_add, show vec2 (-y + κ) x = rot90CLM (rot90CLM (rot90CLM (vec2 x (y - κ)))) by
        simp [rot90CLM_vec2]; congr 1; ring,
      show vec2 (-y) x = rot90CLM (rot90CLM (rot90CLM (vec2 x y))) by simp [rot90CLM_vec2],
      fEuc_rot90, fEuc_rot90, fEuc_rot90, fEuc_rot90, fEuc_rot90, fEuc_rot90,
      fEuc_corner0 (by linarith) hx1 (by linarith) hy1,
      fEuc_corner0 (by linarith) hx1 (by linarith) (by linarith)]
    simp only [rot90CLM_vec2, neg_neg]; rw [hsub_sq]; ring
private lemma integral_dwellStage_bounds {κ L_f : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (m : ℕ) :
    (m % 4 = 0 → 50 * κ ^ 2 * (dwellTime m - 1 / 10) ≤
      ∫ u in (0 : ℝ)..(dwellStage m).dur, exactIntegrand κ ((dwellStage m).curve u)) ∧
    (m % 4 = 3 → (∫ u in (0 : ℝ)..(dwellStage m).dur,
      exactIntegrand κ ((dwellStage m).curve u)) = (1 / 2 : ℝ) * κ ^ 2 * dwellTime m) ∧
    (∫ u in (0 : ℝ)..(dwellStage m).dur, exactIntegrand κ ((dwellStage m).curve u)) ≤
      50 * κ ^ 2 * dwellTime m + (1 / 2 : ℝ) * L_f ^ 2 * κ ^ 2 := by
  set τ := dwellTime m; have hτ : 1 ≤ τ := one_le_dwellTime m
  have hdur : (dwellStage m).dur = τ := Stage.rotPow_dur m _
  have hcur : ∀ u, (dwellStage m).curve u =
      rot90CLM^[m % 4] (vec2 (-1 / 8 + (1 / 16) * Real.exp (-10 * u))
        (-1 / 8 + (1 / 16) * Real.exp (u - τ))) := fun u ↦ by
    rw [dwellStage, Stage.rotPow_curve, rot90_iterate_mod]; rfl
  have hexp_half : ∀ a : ℝ, a ≤ -1 → Real.exp a ≤ 1 / 2 := fun a ha ↦
    (Real.exp_le_exp.mpr ha).trans (by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)])
  have hc_int : ContinuousOn (fun u ↦ exactIntegrand κ ((dwellStage m).curve u)) (Set.Icc 0 τ) := by
    rw [← hdur]; exact (continuous_exactIntegrand κ).comp_continuousOn (dwellStage m).cont
  have hii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ τ →
      IntervalIntegrable (fun u ↦ exactIntegrand κ ((dwellStage m).curve u)) volume a b :=
    fun _ _ ha hab hb ↦ (hc_int.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
      (μ := volume) hab
  have hci : ∀ {a b c : ℝ}, a ≤ b →
      (∀ u ∈ Set.Icc a b, exactIntegrand κ ((dwellStage m).curve u) = c) →
      (∫ u in a..b, exactIntegrand κ ((dwellStage m).curve u)) = c * (b - a) :=
    fun {a b c} hab h ↦ by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ c) (fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu; exact h u hu), intervalIntegral.integral_const, smul_eq_mul]
      ring
  have hmod0 : m % 4 = 0 → 50 * κ ^ 2 * (τ - 1 / 10) ≤
      ∫ u in (0 : ℝ)..(dwellStage m).dur, exactIntegrand κ ((dwellStage m).curve u) ∧
      (∫ u in (0 : ℝ)..(dwellStage m).dur, exactIntegrand κ ((dwellStage m).curve u)) ≤
        50 * κ ^ 2 * τ + (1 / 2 : ℝ) * L_f ^ 2 * κ ^ 2 := fun hm ↦ by
    rw [hdur, ← intervalIntegral.integral_add_adjacent_intervals
      (hii 0 (1 / 10) le_rfl (by norm_num) (by linarith))
      (hii (1 / 10) τ (by norm_num) (by linarith) le_rfl),
      hci (by linarith : (1 / 10 : ℝ) ≤ τ) fun u hu ↦ by
        rw [hcur u, hm]; have := hexp_half (-10 * u) (by linarith [hu.1])
        have := Real.exp_le_one_iff.mpr (by linarith [hu.2] : u - τ ≤ 0)
        have := Real.exp_pos (-10 * u); have := Real.exp_pos (u - τ)
        exact (exactIntegrand_corner0_rot hκ.1.le (by linarith) (by linarith)
          (by linarith) (by linarith)).1 (by linarith [hκ.2])]
    have hge : 0 ≤ ∫ u in (0 : ℝ)..(1 / 10 : ℝ), exactIntegrand κ ((dwellStage m).curve u) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ by unfold exactIntegrand; positivity
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (hii 0 (1 / 10) le_rfl (by norm_num) (by linarith)) intervalIntegrable_const fun u _ ↦
        exactIntegrand_le_of_lip hκ.1.le hlip _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact ⟨by linarith, by nlinarith [sq_nonneg L_f, sq_nonneg κ]⟩
  have hmod3 : m % 4 = 3 → (∫ u in (0 : ℝ)..(dwellStage m).dur,
      exactIntegrand κ ((dwellStage m).curve u)) = (1 / 2 : ℝ) * κ ^ 2 * τ := fun hm ↦ by
    rw [hdur, show (1 / 2 : ℝ) * κ ^ 2 * τ = (1 / 2 : ℝ) * κ ^ 2 * (τ - 0) by ring]
    exact hci (by linarith) fun u hu ↦ by
      rw [hcur u, hm]; have := Real.exp_le_one_iff.mpr (by linarith [hu.1] : -10 * u ≤ 0)
      have := Real.exp_le_one_iff.mpr (by linarith [hu.2] : u - τ ≤ 0)
      have := Real.exp_pos (-10 * u); have := Real.exp_pos (u - τ)
      exact (exactIntegrand_corner0_rot hκ.1.le (by linarith) (by linarith)
        (by linarith) (by linarith)).2.2.2 (by linarith [hκ.2])
  refine ⟨fun hm ↦ (hmod0 hm).1, hmod3, ?_⟩
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with hm | hm | hm | hm
  · exact (hmod0 hm).2
  · rw [hdur, ← intervalIntegral.integral_add_adjacent_intervals
      (hii 0 (τ - 1) le_rfl (by linarith) (by linarith))
      (hii (τ - 1) τ (by linarith) (by linarith) le_rfl),
      hci (by linarith : (0 : ℝ) ≤ τ - 1) fun u hu ↦ by
        rw [hcur u, hm]; have := Real.exp_le_one_iff.mpr (by linarith [hu.1] : -10 * u ≤ 0)
        have := hexp_half (u - τ) (by linarith [hu.2])
        have := Real.exp_pos (-10 * u); have := Real.exp_pos (u - τ)
        exact (exactIntegrand_corner0_rot hκ.1.le (by linarith) (by linarith)
          (by linarith) (by linarith)).2.1 (by linarith [hκ.2])]
    have htail := intervalIntegral.integral_mono_on (by linarith : τ - 1 ≤ τ)
      (hii (τ - 1) τ (by linarith) (by linarith) le_rfl) intervalIntegrable_const fun u _ ↦
        exactIntegrand_le_of_lip hκ.1.le hlip _
    rw [intervalIntegral.integral_const, smul_eq_mul] at htail; nlinarith [sq_nonneg κ]
  · rw [hdur, hci (by linarith : (0 : ℝ) ≤ τ) fun u hu ↦ by
      rw [hcur u, hm]; have := Real.exp_le_one_iff.mpr (by linarith [hu.1] : -10 * u ≤ 0)
      have := Real.exp_le_one_iff.mpr (by linarith [hu.2] : u - τ ≤ 0)
      have := Real.exp_pos (-10 * u); have := Real.exp_pos (u - τ)
      exact (exactIntegrand_corner0_rot hκ.1.le (by linarith) (by linarith)
        (by linarith) (by linarith)).2.2.1 (by linarith [hκ.2])]
    nlinarith [sq_nonneg L_f, sq_nonneg κ]
  · rw [hmod3 hm]; nlinarith [sq_nonneg L_f, sq_nonneg κ]
private lemma integral_transitStage_le {κ L_f : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (m : ℕ) :
    (∫ u in (0 : ℝ)..(transitStage m).dur, exactIntegrand κ ((transitStage m).curve u)) ≤
      L_f ^ 2 * κ ^ 2 := by
  have h := intervalIntegral.integral_mono_on (transitStage m).dur_pos.le
    (((continuous_exactIntegrand κ).comp_continuousOn
      (transitStage m).cont).intervalIntegrable_of_Icc (μ := volume) (transitStage m).dur_pos.le)
    intervalIntegrable_const fun u _ ↦ exactIntegrand_le_of_lip hκ.1.le hlip _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have hdur : (transitStage m).dur ≤ 2 := by
    rw [transitStage, Stage.rotPow_dur]; exact transit01Stage_dur_le _ _
  calc _ ≤ (transitStage m).dur * ((1 / 2 : ℝ) * L_f ^ 2 * κ ^ 2) := h
    _ ≤ 2 * ((1 / 2 : ℝ) * L_f ^ 2 * κ ^ 2) := mul_le_mul_of_nonneg_right hdur (by positivity)
    _ = L_f ^ 2 * κ ^ 2 := by ring
private lemma integral_prefixStage_le {κ L_f : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (m : ℕ) :
    (∫ u in (0 : ℝ)..(prefixStage m).dur, exactIntegrand κ ((prefixStage m).curve u)) ≤
      50 * κ ^ 2 * (∑ j ∈ Finset.range (m + 1), dwellTime j) +
        2 * ((m : ℝ) + 1) * L_f ^ 2 * κ ^ 2 := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have h := (integral_dwellStage_bounds hκ hlip 0).2.2
    change (∫ u in (0 : ℝ)..(dwellStage 0).dur, exactIntegrand κ ((dwellStage 0).curve u)) ≤ _
    simp only [Nat.cast_zero, zero_add, mul_one]; nlinarith [sq_nonneg L_f, sq_nonneg κ]
  | succ k ih =>
    rw [prefixStage_succ, Stage.append_integral _ _ _ (continuous_exactIntegrand κ),
      Stage.append_integral _ _ _ (continuous_exactIntegrand κ), Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    nlinarith [integral_transitStage_le hκ hlip k, (integral_dwellStage_bounds hκ hlip (k + 1)).2.2,
      sq_nonneg L_f, sq_nonneg κ]
private lemma integral_prefixStage_mod0_ge {κ L_f : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (k : ℕ) :
    50 * κ ^ 2 * (dwellTime (4 * k) - 1 / 10) ≤
      ∫ u in (0 : ℝ)..(prefixStage (4 * k)).dur,
        exactIntegrand κ ((prefixStage (4 * k)).curve u) := by
  cases k with
  | zero => exact (integral_dwellStage_bounds hκ hlip 0).1 rfl
  | succ j =>
    rw [show 4 * (j + 1) = (4 * j + 3) + 1 by omega, prefixStage_succ,
      Stage.append_integral _ _ _ (continuous_exactIntegrand κ),
      Stage.append_integral _ _ _ (continuous_exactIntegrand κ)]
    have hnn : ∀ S : Stage, 0 ≤ ∫ u in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve u) := fun S ↦
      intervalIntegral.integral_nonneg S.dur_pos.le fun _ _ ↦ by unfold exactIntegrand; positivity
    linarith [hnn (prefixStage (4 * j + 3)), hnn (transitStage (4 * j + 3)),
      (integral_dwellStage_bounds hκ hlip (4 * j + 3 + 1)).1 (by omega)]
private lemma integral_prefixStage_mod3_le {κ L_f : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖) (k : ℕ) :
    (∫ u in (0 : ℝ)..(prefixStage (4 * k + 3)).dur,
        exactIntegrand κ ((prefixStage (4 * k + 3)).curve u)) ≤
      (109 / 18 : ℝ) * κ ^ 2 * dwellTime (4 * k + 3) +
        2 * ((4 * k + 4 : ℕ) : ℝ) * L_f ^ 2 * κ ^ 2 := by
  rw [show 4 * k + 3 = (4 * k + 2) + 1 by omega, prefixStage_succ,
    Stage.append_integral _ _ _ (continuous_exactIntegrand κ),
    Stage.append_integral _ _ _ (continuous_exactIntegrand κ),
    (integral_dwellStage_bounds hκ hlip (4 * k + 2 + 1)).2.1 (by omega),
    show ((4 * k + 4 : ℕ) : ℝ) = ((4 * k + 2 : ℕ) : ℝ) + 2 by push_cast; ring]
  nlinarith [integral_prefixStage_le hκ hlip (4 * k + 2), sum_dwellTime_le (4 * k + 3),
    integral_transitStage_le hκ hlip (4 * k + 2), sq_nonneg L_f, sq_nonneg κ]

/-! ### Section 5: Discrete Gronwall comparison and feedback trajectory approximation -/

private noncomputable def eucEulerNodes (z₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (Δ : TimePartition r) (j : Fin (Δ.n + 1)) : EuclideanSpace ℝ (Fin 2) :=
  Fin.induction (motive := fun _ ↦ EuclideanSpace ℝ (Fin 2)) z₀
    (fun i prev ↦ prev + (Δ.pts i.succ - Δ.pts i.castSucc) • fEuc prev) j
private lemma eucEulerNodes_succ (z₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (Δ : TimePartition r) (i : Fin Δ.n) :
    eucEulerNodes z₀ r Δ i.succ = eucEulerNodes z₀ r Δ i.castSucc +
      (Δ.pts i.succ - Δ.pts i.castSucc) • fEuc (eucEulerNodes z₀ r Δ i.castSucc) :=
  Fin.induction_succ (motive := fun _ ↦ EuclideanSpace ℝ (Fin 2)) z₀
    (fun k prev ↦ prev + (Δ.pts k.succ - Δ.pts k.castSucc) • fEuc prev) i
private lemma gronwall_eucEulerNodes {M_f L_f : ℝ} (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f)
    (hbdd : ∀ z, ‖fEuc z‖ ≤ M_f) (hlip : ∀ z w, ‖fEuc z - fEuc w‖ ≤ L_f * ‖z - w‖)
    (S : Stage) (Δ : TimePartition S.dur) (j : Fin (Δ.n + 1)) :
    ‖eucEulerNodes (S.curve 0) S.dur Δ j - S.curve (Δ.pts j)‖ ≤
      M_f * Δ.fineness * (Real.exp (L_f * Δ.pts j) - 1) := by
  refine Fin.induction (by simp [eucEulerNodes, Δ.pts_zero]) (fun i ih ↦ ?_) j
  set a := Δ.pts i.castSucc; set b := Δ.pts i.succ; set h := b - a
  set zi := eucEulerNodes (S.curve 0) S.dur Δ i.castSucc
  have hh_pos : 0 < h := Δ.step_pos i; have hab : a ≤ b := sub_nonneg.mp hh_pos.le
  have hh_le : h ≤ Δ.fineness := Δ.step_le_fineness i
  have hdiff_eq : eucEulerNodes (S.curve 0) S.dur Δ i.succ - S.curve b =
      (zi - S.curve a) + ∫ u in a..b, (fEuc zi - fEuc (S.curve u)) := by
    have hint2 : IntervalIntegrable (fun u ↦ fEuc (S.curve u)) volume a b :=
      (continuous_fEuc.comp_continuousOn (S.cont.mono
        (Set.Icc_subset_Icc (Δ.pts_nonneg i.castSucc) (Δ.pts_le i.succ)))).intervalIntegrable_of_Icc
        (μ := volume) hab
    rw [eucEulerNodes_succ, intervalIntegral.integral_sub intervalIntegrable_const hint2,
      intervalIntegral.integral_const,
      ← S.int_eq a b (Δ.pts_nonneg i.castSucc) hab (Δ.pts_le i.succ)]
    change zi + (b - a) • fEuc zi - S.curve b =
      (zi - S.curve a) + ((b - a) • fEuc zi - (S.curve b - S.curve a)); abel
  have hint_norm : ‖∫ u in a..b, (fEuc zi - fEuc (S.curve u))‖ ≤
      L_f * (‖zi - S.curve a‖ + M_f * h) * h := by
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u ↦
        fEuc zi - fEuc (S.curve u)) (C := L_f * (‖zi - S.curve a‖ + M_f * h)) fun u hu ↦ by
      rw [Set.uIoc_of_le hab] at hu
      have hstep : ‖S.curve u - S.curve a‖ ≤ M_f * h := by
        rw [S.int_eq a u (Δ.pts_nonneg i.castSucc) hu.1.le (hu.2.trans (Δ.pts_le i.succ))]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := u) (C := M_f)
          (fun t _ ↦ hbdd (S.curve t))
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at h1; nlinarith [hu.2]
      have htri : ‖zi - S.curve u‖ ≤ ‖zi - S.curve a‖ + M_f * h := by
        have := norm_sub_le (zi - S.curve a) (S.curve u - S.curve a)
        rw [sub_sub_sub_cancel_right] at this; linarith
      exact (hlip zi (S.curve u)).trans (mul_le_mul_of_nonneg_left htri hLf)
    rwa [abs_of_nonneg hh_pos.le] at hnb
  have hquad : L_f * M_f * h * h ≤ L_f * M_f * Δ.fineness * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le (mul_nonneg hLf hMf)) hh_pos.le
  have hstep1 : ‖eucEulerNodes (S.curve 0) S.dur Δ i.succ - S.curve b‖ ≤
      (1 + L_f * h) * ‖zi - S.curve a‖ + L_f * M_f * Δ.fineness * h := by
    rw [hdiff_eq]
    linarith [norm_add_le (zi - S.curve a) (∫ u in a..b, (fEuc zi - fEuc (S.curve u)))]
  have hmul : (1 + L_f * h) * Real.exp (L_f * a) ≤ Real.exp (L_f * b) :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (L_f * h)] :
      1 + L_f * h ≤ Real.exp (L_f * h)) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp [h]; ring)
  nlinarith [mul_nonneg hMf Δ.fineness_pos.le, mul_nonneg hLf hh_pos.le]
private lemma sum_integral_partition {g : ℝ → ℝ} {r : ℝ} (Δ : TimePartition r)
    (hg : ContinuousOn g (Set.Icc 0 r)) :
    (∫ t in (0 : ℝ)..r, g t) = ∑ i : Fin Δ.n, ∫ t in Δ.pts i.castSucc..Δ.pts i.succ, g t := by
  let ext : ℕ → ℝ := fun k ↦ if hk : k ≤ Δ.n then Δ.pts ⟨k, Nat.lt_succ_of_le hk⟩ else r
  have hcast : ∀ i : Fin Δ.n, ext i.val = Δ.pts i.castSucc :=
    fun i ↦ by simp only [ext, i.isLt.le, ↓reduceDIte]; rfl
  have hsucc : ∀ i : Fin Δ.n, ext (i.val + 1) = Δ.pts i.succ :=
    fun i ↦ by simp only [ext, Nat.succ_le_of_lt i.isLt, ↓reduceDIte]; rfl
  have hint : ∀ k < Δ.n, IntervalIntegrable g volume (ext k) (ext (k + 1)) := fun k hk ↦ by
    let i : Fin Δ.n := ⟨k, hk⟩; rw [hcast i, hsucc i]
    exact (hg.mono (Set.Icc_subset_Icc (Δ.pts_nonneg i.castSucc)
      (Δ.pts_le i.succ))).intervalIntegrable_of_Icc (μ := volume) (sub_nonneg.mp (Δ.step_pos i).le)
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals hint).symm
  have h0 : ext 0 = 0 := by simp only [ext, Nat.zero_le, ↓reduceDIte]; exact Δ.pts_zero
  have hn : ext Δ.n = r := by simp only [ext, le_rfl, ↓reduceDIte]; exact Δ.pts_last
  rw [h0, hn, ← Fin.sum_univ_eq_sum_range] at hsum
  exact hsum.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hcast i, hsucc i])
private lemma feedback_avg_action_approx {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000))
    (S : Stage) (hS0 : S.curve 0 = zInit) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δ : TimePartition S.dur in finenessFilter S.dur,
      |((1 / S.dur) * ∫ t in (0 : ℝ)..S.dur, counterexampleLagrangian
          (feedbackTrajectory counterexampleLagrangian counterexamplePhi
            (Dynamics.toUnitAddTorus (zInit + EuclideanSpace.single (0 : Fin 2) κ)) κ S.dur Δ t,
           feedbackControl counterexampleLagrangian counterexamplePhi
            (Dynamics.toUnitAddTorus (zInit + EuclideanSpace.single (0 : Fin 2) κ)) κ S.dur Δ t)) -
        ((1 / S.dur) * ∫ t in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve t))| ≤
      ε + 14 / S.dur := by
  obtain ⟨M_f, hMf, L_f, hLf, hbdd, hlip⟩ := exists_bdd_lip_fEuc
  set eκ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) κ
  set y : UnitAddTorus (Fin 2) := Dynamics.toUnitAddTorus (zInit + eκ)
  set fb := proximalAimingFeedback counterexampleLagrangian counterexamplePhi κ
  set E_r : ℝ := Real.exp (L_f * S.dur); have hEr_pos : 0 < E_r := Real.exp_pos _
  set C_r : ℝ := 2 * M_f ^ 2 * L_f * (2 * E_r + 3); have hCr_pos : 0 < C_r := by positivity
  set δ : ℝ := min (1 / (32 * M_f * (E_r + 1))) (ε / C_r)
  filter_upwards [eventually_fineness_le (r := S.dur)
    (lt_min (by positivity) (div_pos hε hCr_pos) : 0 < δ)] with Δ hΔ
  have herr_small : M_f * Δ.fineness * (E_r + 1) ≤ 1 / 32 := by
    have hp : 0 < 32 * M_f * (E_r + 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_right (hΔ.trans (min_le_left _ _)) hp.le
    rw [one_div_mul_cancel hp.ne'] at h2; linarith
  have hCr_le : C_r * Δ.fineness ≤ ε := by
    have h2 := mul_le_mul_of_nonneg_left (hΔ.trans (min_le_right _ _)) hCr_pos.le
    rwa [mul_div_cancel₀ _ hCr_pos.ne'] at h2
  have hgron : ∀ j : Fin (Δ.n + 1),
      ‖eucEulerNodes zInit S.dur Δ j - S.curve (Δ.pts j)‖ ≤ M_f * Δ.fineness * (E_r - 1) :=
    fun j ↦ by
      rw [← hS0]; refine (gronwall_eucEulerNodes hMf.le hLf.le hbdd hlip S Δ j).trans ?_
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Δ.pts_le j) hLf.le)
      nlinarith [mul_nonneg hMf.le Δ.fineness_pos.le]
  have hfb_at : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ s ∈ Set.Icc 0 S.dur, ‖z - S.curve s‖ ≤ 1 / 32 →
      fb (Dynamics.toUnitAddTorus (z + eκ)) = fEuc z ∧
        counterexampleField (Dynamics.toUnitAddTorus (z + eκ)) = fEuc (z + eκ) :=
    fun z s hs hz ↦ by
      have hbox := S.inBox s hs
      have hzi : ∀ i : Fin 2, |z i| ≤ 5 / 32 := fun i ↦ by
        have h1 : |z i - S.curve s i| ≤ 1 / 32 := (abs_coord_le_norm (z - S.curve s) i).trans hz
        have h2 : |z i| ≤ |z i - S.curve s i| + |S.curve s i| := by
          simpa using abs_add_le (z i - S.curve s i) (S.curve s i)
        have h3 : |S.curve s i| ≤ 1 / 8 := by fin_cases i <;> first | exact hbox.1 | exact hbox.2
        linarith
      have hz0 := hzi 0; have hz1 := hzi 1
      have hze0 : |(z + eκ) 0| ≤ 5 / 16 := by
        change |z 0 + eκ 0| ≤ 5 / 16; rw [show eκ 0 = κ by simp [eκ]]
        linarith [abs_add_le (z 0) κ, abs_of_pos hκ.1, hκ.2]
      have hze1 : |(z + eκ) 1| < 1 / 2 := by
        change |z 1 + eκ 1| < 1 / 2; rw [show eκ 1 = 0 by simp [eκ], add_zero]; linarith
      have hmd_ze := minDisp_zero_toUnitAddTorus_of_abs_lt (z := z + eκ) (by linarith) hze1
      have hmd_z := minDisp_zero_toUnitAddTorus_of_abs_lt (z := z) (by linarith) (by linarith)
      refine ⟨?_, by simp [counterexampleField, hmd_ze]⟩
      dsimp only [fb]; rw [proximalAimingFeedback_counterexample hκ (by rw [hmd_ze]; exact hze0),
        ← toUnitAddTorus_add_eq_torusShift, add_neg_cancel_right]; simp [counterexampleField, hmd_z]
  have hnodes : ∀ j : Fin (Δ.n + 1),
      eulerNodes fb y S.dur Δ j = Dynamics.toUnitAddTorus (eucEulerNodes zInit S.dur Δ j + eκ) := by
    intro j; refine Fin.induction rfl (fun i ih ↦ ?_) j
    have hfb_i := (hfb_at (eucEulerNodes zInit S.dur Δ i.castSucc) (Δ.pts i.castSucc)
      (Δ.pts_mem_Icc i.castSucc)
      (by nlinarith [hgron i.castSucc, mul_nonneg hMf.le Δ.fineness_pos.le])).1
    rw [eulerNodes_succ, eucEulerNodes_succ, ih, hfb_i, ← toUnitAddTorus_add_eq_torusShift]
    congr 1; abel
  set xΔ := feedbackTrajectory counterexampleLagrangian counterexamplePhi y κ S.dur Δ
  set vΔ := feedbackControl counterexampleLagrangian counterexamplePhi y κ S.dur Δ
  let Lq : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun xv ↦ (1 / 2 : ℝ) * ‖xv.2 - counterexampleField xv.1‖ ^ 2
  have hLq_cont : Continuous Lq := continuous_const.mul
    ((continuous_snd.sub (continuous_counterexampleField.comp continuous_fst)).norm.pow 2)
  have hL_split : (∫ t in (0 : ℝ)..S.dur, counterexampleLagrangian (xΔ t, vΔ t)) =
      (∫ t in (0 : ℝ)..S.dur, Lq (xΔ t, vΔ t)) -
        (counterexamplePhi (xΔ S.dur) - counterexamplePhi (xΔ 0)) := by
    have hcp := isControlledProcess_feedback counterexampleLagrangian counterexamplePhi y κ
      S.dur_pos Δ
    have hi_q : IntervalIntegrable (fun t ↦ Lq (xΔ t, vΔ t)) volume 0 S.dur :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le S.dur_pos.le).mpr
        ((integrableOn_lagrangian_euler hLq_cont fb y S.dur_pos Δ).mono_set Ioc_subset_Icc_self)
    have hi_g : IntervalIntegrable (fun t ↦ torusGrad counterexamplePhi (xΔ t) (vΔ t))
        volume 0 S.dur := (intervalIntegrable_iff_integrableOn_Ioc_of_le S.dur_pos.le).mpr
      ((isC1Torus_counterexamplePhi.integrableOn_torusGrad_of_isControlledProcess hcp).mono_set
        Ioc_subset_Icc_self)
    rw [isC1Torus_counterexamplePhi.sub_eq_intervalIntegral_torusGrad S.dur_pos.le hcp,
      ← intervalIntegral.integral_sub hi_q hi_g]; rfl
  have hsub_diff : ∀ i : Fin Δ.n,
      |(∫ t in Δ.pts i.castSucc..Δ.pts i.succ, Lq (torusShift (eulerNodes fb y S.dur Δ i.castSucc)
            ((t - Δ.pts i.castSucc) • fb (eulerNodes fb y S.dur Δ i.castSucc)),
          fb (eulerNodes fb y S.dur Δ i.castSucc))) -
       (∫ t in Δ.pts i.castSucc..Δ.pts i.succ, exactIntegrand κ (S.curve t))| ≤
      C_r * Δ.fineness * (Δ.pts i.succ - Δ.pts i.castSucc) := fun i ↦ by
    set a := Δ.pts i.castSucc; set b := Δ.pts i.succ
    set zi := eucEulerNodes zInit S.dur Δ i.castSucc
    have hh_pos : 0 < b - a := Δ.step_pos i; have hab : a ≤ b := sub_nonneg.mp hh_pos.le
    have hfb_i := (hfb_at zi a (Δ.pts_mem_Icc i.castSucc)
      (by nlinarith [hgron i.castSucc, mul_nonneg hMf.le Δ.fineness_pos.le])).1
    have hhi1 : IntervalIntegrable (fun t ↦ Lq (torusShift (eulerNodes fb y S.dur Δ i.castSucc)
        ((t - a) • fb (eulerNodes fb y S.dur Δ i.castSucc)),
        fb (eulerNodes fb y S.dur Δ i.castSucc))) volume a b := by
      refine Continuous.intervalIntegrable ?_ a b; simp_rw [torusShift_def]
      exact hLq_cont.comp ((continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
        ((continuous_id.sub continuous_const).smul continuous_const))).prodMk continuous_const)
    have hhi2 : IntervalIntegrable (fun t ↦ exactIntegrand κ (S.curve t)) volume a b :=
      ((continuous_exactIntegrand κ).comp_continuousOn (S.cont.mono
        (Set.Icc_subset_Icc (Δ.pts_nonneg i.castSucc) (Δ.pts_le i.succ)))).intervalIntegrable_of_Icc
        (μ := volume) hab
    rw [← intervalIntegral.integral_sub hhi1 hhi2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_r * Δ.fineness)
      fun t ht ↦ ?_).trans_eq (by rw [abs_of_nonneg hh_pos.le])
    rw [Set.uIoc_of_le hab] at ht; set wt := zi + (t - a) • fEuc zi
    have hcurve_step : ‖S.curve t - S.curve a‖ ≤ M_f * Δ.fineness := by
      rw [S.int_eq a t (Δ.pts_nonneg i.castSucc) ht.1.le (ht.2.trans (Δ.pts_le i.succ))]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := M_f)
        (fun u _ ↦ hbdd (S.curve u))
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at h1; nlinarith [ht.2, Δ.step_le_fineness i]
    have hwt_zi : ‖wt - zi‖ ≤ M_f * Δ.fineness := by
      rw [show wt - zi = (t - a) • fEuc zi by dsimp [wt]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      nlinarith [hbdd zi, ht.2, Δ.step_le_fineness i, sub_nonneg.mpr ht.1.le]
    have hzi_st : ‖zi - S.curve t‖ ≤ M_f * Δ.fineness * E_r := by
      have := norm_sub_le (zi - S.curve a) (S.curve t - S.curve a)
      rw [sub_sub_sub_cancel_right] at this; linarith [hgron i.castSucc]
    have hwt_st : ‖wt - S.curve t‖ ≤ M_f * Δ.fineness * (E_r + 1) := by
      have := norm_add_le (wt - zi) (zi - S.curve t); rw [sub_add_sub_cancel] at this; linarith
    rw [show torusShift (eulerNodes fb y S.dur Δ i.castSucc)
        ((t - a) • fb (eulerNodes fb y S.dur Δ i.castSucc)) = Dynamics.toUnitAddTorus (wt + eκ) by
        rw [hnodes i.castSucc, hfb_i, ← toUnitAddTorus_add_eq_torusShift]
        congr 1; dsimp [wt]; abel,
      hnodes i.castSucc, hfb_i]
    dsimp only [Lq, exactIntegrand]
    rw [(hfb_at wt t ⟨(Δ.pts_nonneg i.castSucc).trans ht.1.le,
      ht.2.trans (Δ.pts_le i.succ)⟩ (hwt_st.trans herr_small)).2]
    set u := fEuc zi - fEuc (wt + eκ); set u₀ := fEuc (S.curve t) - fEuc (S.curve t + eκ)
    have : ‖u‖ ≤ 2 * M_f := (norm_sub_le _ _).trans (by linarith [hbdd zi, hbdd (wt + eκ)])
    have : ‖u₀‖ ≤ 2 * M_f :=
      (norm_sub_le _ _).trans (by linarith [hbdd (S.curve t), hbdd (S.curve t + eκ)])
    have hu_diff : ‖u - u₀‖ ≤ L_f * M_f * (2 * E_r + 1) * Δ.fineness := by
      have : ‖u - u₀‖ ≤ ‖fEuc zi - fEuc (S.curve t)‖ +
          ‖fEuc (wt + eκ) - fEuc (S.curve t + eκ)‖ := by
        rw [show u - u₀ = (fEuc zi - fEuc (S.curve t)) -
          (fEuc (wt + eκ) - fEuc (S.curve t + eκ)) by dsimp [u, u₀]; abel]; exact norm_sub_le _ _
      have := (hlip zi (S.curve t)).trans (mul_le_mul_of_nonneg_left hzi_st hLf.le)
      have : ‖fEuc (wt + eκ) - fEuc (S.curve t + eκ)‖ ≤ L_f * (M_f * Δ.fineness * (E_r + 1)) := by
        calc ‖fEuc (wt + eκ) - fEuc (S.curve t + eκ)‖ ≤ L_f * ‖wt + eκ - (S.curve t + eκ)‖ :=
              hlip _ _
          _ = L_f * ‖wt - S.curve t‖ := by rw [add_sub_add_right_eq_sub]
          _ ≤ L_f * (M_f * Δ.fineness * (E_r + 1)) := mul_le_mul_of_nonneg_left hwt_st hLf.le
      linarith
    rw [Real.norm_eq_abs, show (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 =
        (1 / 2 : ℝ) * (‖u‖ - ‖u₀‖) * (‖u‖ + ‖u₀‖) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖u₀‖)]
    have := mul_le_mul ((abs_norm_sub_norm_le u u₀).trans hu_diff)
      (by linarith : ‖u‖ + ‖u₀‖ ≤ 4 * M_f) (by positivity) (by have := Δ.fineness_pos; positivity)
    have : (1 / 2 : ℝ) * (L_f * M_f * (2 * E_r + 1) * Δ.fineness * (4 * M_f)) ≤ C_r * Δ.fineness :=
      by dsimp [C_r]; nlinarith [mul_nonneg (sq_nonneg M_f) hLf.le, Δ.fineness_pos]
    linarith
  set Iq := ∫ t in (0 : ℝ)..S.dur, Lq (xΔ t, vΔ t)
  set Ie := ∫ t in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve t)
  set dφ := counterexamplePhi (xΔ S.dur) - counterexamplePhi (xΔ 0)
  have htot : |Iq - Ie| ≤ C_r * Δ.fineness * S.dur := by
    change |(∫ t in (0 : ℝ)..S.dur, Lq (eulerTrajectory fb y S.dur Δ t,
      eulerControl fb y S.dur Δ t)) -
      ∫ t in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve t)| ≤ C_r * Δ.fineness * S.dur
    rw [intervalIntegral_lagrangian_euler hLq_cont fb y Δ,
      sum_integral_partition Δ (g := fun t ↦ exactIntegrand κ (S.curve t))
        ((continuous_exactIntegrand κ).comp_continuousOn S.cont), ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hsub_diff i).trans_eq
      (by rw [← Finset.mul_sum, Δ.sum_pts_sub]))
  have hphi_diff : |dφ| ≤ 14 := by
    linarith [abs_sub (counterexamplePhi (xΔ S.dur)) (counterexamplePhi (xΔ 0)),
      abs_counterexamplePhi_le (xΔ S.dur), abs_counterexamplePhi_le (xΔ 0)]
  change |((1 / S.dur) * ∫ t in (0 : ℝ)..S.dur, counterexampleLagrangian (xΔ t, vΔ t)) -
    (1 / S.dur) * Ie| ≤ ε + 14 / S.dur
  rw [hL_split, show (1 / S.dur) * (Iq - dφ) - (1 / S.dur) * Ie =
    (1 / S.dur) * (Iq - Ie) - (1 / S.dur) * dφ by ring]
  have htri := abs_sub ((1 / S.dur) * (Iq - Ie)) ((1 / S.dur) * dφ)
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr S.dur_pos)] at htri
  have h1 : (1 / S.dur) * |Iq - Ie| ≤ ε :=
    (mul_le_mul_of_nonneg_left htot (one_div_nonneg.mpr S.dur_pos.le)).trans
      (by rw [show (1 / S.dur) * (C_r * Δ.fineness * S.dur) = C_r * Δ.fineness by
        field_simp [S.dur_pos.ne']]; exact hCr_le)
  have h2 : (1 / S.dur) * |dφ| ≤ 14 / S.dur := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hphi_diff S.dur_pos.le
  linarith

/-! ### Section 6: Counterexample theorems in `EReal` and `ℝ` -/

private lemma exists_large_oscillation_horizons {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 (1 / 10000)) :
    let y := Dynamics.toUnitAddTorus (zInit + EuclideanSpace.single (0 : Fin 2) κ)
    let A := fun (r : ℝ) (Δ : TimePartition r) ↦ (1 / r) * ∫ t in (0 : ℝ)..r,
      counterexampleLagrangian
        (feedbackTrajectory counterexampleLagrangian counterexamplePhi y κ r Δ t,
         feedbackControl counterexampleLagrangian counterexamplePhi y κ r Δ t)
    (∀ R : ℝ, ∃ r ≥ R, 0 < r ∧ (∀ᶠ Δ in finenessFilter r, 35 * κ ^ 2 ≤ A r Δ) ∧
      ∃ B : ℝ, ∀ᶠ Δ in finenessFilter r, A r Δ ≤ B) ∧
    (∀ R : ℝ, ∃ r ≥ R, 0 < r ∧ (∀ᶠ Δ in finenessFilter r, A r Δ ≤ 10 * κ ^ 2) ∧
      ∃ B : ℝ, ∀ᶠ Δ in finenessFilter r, B ≤ A r Δ) := by
  intro y A; obtain ⟨_, _, L_f, _, _, hlip⟩ := exists_bdd_lip_fEuc
  have hpow_gt : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M * ((n : ℝ) + 1) ≤ (10 : ℝ) ^ n := fun M ↦ by
    have h2 : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]; linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5))) (max M 0)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [show (10 : ℝ) ^ n = (5 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    exact (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)).trans
      (mul_le_mul (hN n hn) (h2 n) (by positivity) (by positivity))
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ.1
  have hbase : ∀ (R C : ℝ) (m : ℕ),
      max (max R 1) (max C (14 / κ ^ 2)) * ((m : ℝ) + 1) ≤ dwellTime m →
      R ≤ (prefixStage m).dur ∧ 14 / (prefixStage m).dur ≤ κ ^ 2 ∧
        C * ((m : ℝ) + 1) ≤ dwellTime m := fun R C m hbig ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hR : R ≤ dwellTime m := by
      have := (le_max_left R 1).trans (le_max_left _ (max C (14 / κ ^ 2)))
      have := (le_max_right R 1).trans (le_max_left _ (max C (14 / κ ^ 2))); nlinarith
    have h14 : 14 / (prefixStage m).dur ≤ κ ^ 2 := by
      have := (le_max_right C (14 / κ ^ 2)).trans (le_max_right (max R 1) _)
      have h2 : 14 / κ ^ 2 ≤ (prefixStage m).dur := by
        nlinarith [prefixStage_dur_ge m, show (0 : ℝ) ≤ 14 / κ ^ 2 by positivity]
      rw [div_le_iff₀ (prefixStage m).dur_pos]; rw [div_le_iff₀ hκ2] at h2; linarith
    exact ⟨hR.trans (prefixStage_dur_ge m), h14,
      by nlinarith [(le_max_left C (14 / κ ^ 2)).trans (le_max_right (max R 1) _)]⟩
  constructor
  · intro R; obtain ⟨N, hN⟩ := hpow_gt (max (max R 1) (max 1000 (14 / κ ^ 2)))
    set m := 4 * N; set S := prefixStage m
    obtain ⟨hR, h14, h1000⟩ := hbase R 1000 m ((hN m (by omega)).trans (dwellTime_ge_pow m))
    have hdur_le : S.dur ≤ (10 / 9 + 2 / 1000) * dwellTime m := by
      have h1 := prefixStage_dur_le m; rw [Finset.sum_range_succ] at h1
      linarith [sum_dwellTime_le m, Nat.cast_nonneg (α := ℝ) m]
    have hint_ge : 40 * κ ^ 2 ≤
        (1 / S.dur) * ∫ u in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve u) := by
      rw [one_div_mul_eq_div, le_div_iff₀ S.dur_pos]
      nlinarith [integral_prefixStage_mod0_ge hκ hlip N, one_le_dwellTime m]
    have happrox := feedback_avg_action_approx hκ S (prefixStage_curve_zero m) hκ2
    refine ⟨S.dur, hR, S.dur_pos, ?_,
      (1 / S.dur) * (∫ u in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve u)) + 2 * κ ^ 2, ?_⟩
    · filter_upwards [happrox] with Δ hΔ; dsimp only [A, y]; linarith [(abs_le.mp hΔ).1]
    · filter_upwards [happrox] with Δ hΔ; dsimp only [A, y]; linarith [(abs_le.mp hΔ).2]
  · intro R; obtain ⟨N, hN⟩ := hpow_gt (max (max R 1) (max (10 * L_f ^ 2) (14 / κ ^ 2)))
    set m := 4 * N + 3; set S := prefixStage m
    obtain ⟨hR, h14, hC⟩ := hbase R (10 * L_f ^ 2) m ((hN m (by omega)).trans (dwellTime_ge_pow m))
    have hLf_big : 2 * ((4 * N + 4 : ℕ) : ℝ) * L_f ^ 2 ≤ dwellTime m := by
      rw [show ((4 * N + 4 : ℕ) : ℝ) = (m : ℝ) + 1 by dsimp [m]; push_cast; ring]
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
    have hint_le : (1 / S.dur) * ∫ u in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve u) ≤
        8 * κ ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ S.dur_pos]
      nlinarith [integral_prefixStage_mod3_le hκ hlip N, prefixStage_dur_ge m, one_le_dwellTime m]
    have happrox := feedback_avg_action_approx hκ S (prefixStage_curve_zero m) hκ2
    refine ⟨S.dur, hR, S.dur_pos, ?_,
      (1 / S.dur) * (∫ u in (0 : ℝ)..S.dur, exactIntegrand κ (S.curve u)) - 2 * κ ^ 2, ?_⟩
    · filter_upwards [happrox] with Δ hΔ; dsimp only [A, y]; linarith [(abs_le.mp hΔ).2]
    · filter_upwards [happrox] with Δ hΔ; dsimp only [A, y]; linarith [(abs_le.mp hΔ).1]

/-- Refutation of the literal `\lim_{r \to +\infty}` claim in Corollary 5.2 in `EReal`: there
exist a continuous superlinear Lagrangian `L`
and viscosity solution `(φ, 0)` on `UnitAddTorus (Fin 2)` such that for every `κ₀ > 0`, there exist
`κ ∈ (0, κ₀]` and an initial point `y` for which the `EReal`-valued mesh-refinement upper limit of
the averaged proximal aiming action has `liminf < limsup` as `r → +∞` and hence does not converge
in `EReal`. -/
theorem exists_feedback_avg_action_not_tendsto :
    ∃ (L : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ : UnitAddTorus (Fin 2) → ℝ) (H_bar : ℝ),
      Continuous L ∧ IsSuperlinearLagrangian L ∧ IsViscositySolution L φ H_bar ∧
      ∀ κ₀ > 0, ∃ κ ∈ Set.Ioc 0 κ₀, ∃ y : UnitAddTorus (Fin 2),
        Filter.liminf (fun r : ℝ ↦ Filter.limsup (fun Δ : TimePartition r ↦
          (((1 / r) * ∫ t in (0 : ℝ)..r,
            L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
          (finenessFilter r)) atTop <
        Filter.limsup (fun r : ℝ ↦ Filter.limsup (fun Δ : TimePartition r ↦
          (((1 / r) * ∫ t in (0 : ℝ)..r,
            L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
          (finenessFilter r)) atTop ∧
        ¬ ∃ l : EReal, Tendsto (fun r : ℝ ↦ Filter.limsup (fun Δ : TimePartition r ↦
          (((1 / r) * ∫ t in (0 : ℝ)..r,
            L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
          (finenessFilter r)) atTop (𝓝 l) := by
  refine ⟨counterexampleLagrangian, counterexamplePhi, 0,
    continuous_counterexampleLagrangian, isSuperlinearLagrangian_counterexampleLagrangian,
    isViscositySolution_counterexampleLagrangian, fun κ₀ hκ₀ ↦ ?_⟩
  set κ : ℝ := min κ₀ (1 / 10000); have hκ_pos : 0 < κ := lt_min hκ₀ (by norm_num)
  set y := Dynamics.toUnitAddTorus (zInit + EuclideanSpace.single (0 : Fin 2) κ)
  refine ⟨κ, ⟨hκ_pos, min_le_left _ _⟩, y, ?_⟩
  obtain ⟨hhi, hlo⟩ := exists_large_oscillation_horizons ⟨hκ_pos, min_le_right _ _⟩
  set F : ℝ → EReal := fun r ↦ Filter.limsup (fun Δ : TimePartition r ↦
    (((1 / r) * ∫ t in (0 : ℝ)..r, counterexampleLagrangian
        (feedbackTrajectory counterexampleLagrangian counterexamplePhi y κ r Δ t,
         feedbackControl counterexampleLagrangian counterexamplePhi y κ r Δ t) : ℝ) : EReal))
    (finenessFilter r)
  have hfreq_hi : ∃ᶠ r in (atTop : Filter ℝ), ((35 * κ ^ 2 : ℝ) : EReal) ≤ F r := by
    rw [Filter.frequently_atTop]; intro R; obtain ⟨r, hrR, hr_pos, hge, -⟩ := hhi R
    have _hne := finenessFilter_neBot hr_pos
    exact ⟨r, hrR, Filter.le_limsup_of_frequently_le
      (hge.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h).frequently⟩
  have hfreq_lo : ∃ᶠ r in (atTop : Filter ℝ), F r ≤ ((10 * κ ^ 2 : ℝ) : EReal) := by
    rw [Filter.frequently_atTop]; intro R; obtain ⟨r, hrR, _, hle, -⟩ := hlo R
    exact ⟨r, hrR, Filter.limsup_le_of_le (by isBoundedDefault)
      (hle.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)⟩
  have hstrict : Filter.liminf F atTop < Filter.limsup F atTop :=
    lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' hfreq_lo)
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by nlinarith [sq_pos_of_pos hκ_pos]))
        (Filter.le_limsup_of_frequently_le' hfreq_hi))
  exact ⟨hstrict, fun ⟨l, hl⟩ ↦ by
    rw [hl.liminf_eq, hl.limsup_eq] at hstrict; exact lt_irrefl l hstrict⟩

/-- Real-valued counterpart of `exists_feedback_avg_action_not_tendsto`: for the same continuous
superlinear Lagrangian `L` and viscosity solution `(φ, 0)` on `UnitAddTorus (Fin 2)`, for every
`κ₀ > 0` there exist `κ ∈ (0, κ₀]` and `y` such that the real-valued mesh-refinement upper limit
of the averaged proximal aiming action has no finite limit as `r → +∞`. -/
theorem exists_feedback_avg_action_real_not_tendsto :
    ∃ (L : UnitAddTorus (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ : UnitAddTorus (Fin 2) → ℝ) (H_bar : ℝ),
      Continuous L ∧ IsSuperlinearLagrangian L ∧ IsViscositySolution L φ H_bar ∧
      ∀ κ₀ > 0, ∃ κ ∈ Set.Ioc 0 κ₀, ∃ y : UnitAddTorus (Fin 2),
        ¬ ∃ l : ℝ, Tendsto (fun r : ℝ ↦ Filter.limsup (fun Δ : TimePartition r ↦
          (1 / r) * ∫ t in (0 : ℝ)..r,
            L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t))
          (finenessFilter r)) atTop (𝓝 l) := by
  refine ⟨counterexampleLagrangian, counterexamplePhi, 0,
    continuous_counterexampleLagrangian, isSuperlinearLagrangian_counterexampleLagrangian,
    isViscositySolution_counterexampleLagrangian, fun κ₀ hκ₀ ↦ ?_⟩
  set κ : ℝ := min κ₀ (1 / 10000); have hκ_pos : 0 < κ := lt_min hκ₀ (by norm_num)
  set y := Dynamics.toUnitAddTorus (zInit + EuclideanSpace.single (0 : Fin 2) κ)
  refine ⟨κ, ⟨hκ_pos, min_le_left _ _⟩, y, ?_⟩
  obtain ⟨hhi, hlo⟩ := exists_large_oscillation_horizons ⟨hκ_pos, min_le_right _ _⟩
  set F : ℝ → ℝ := fun r ↦ Filter.limsup (fun Δ : TimePartition r ↦ (1 / r) * ∫ t in (0 : ℝ)..r,
    counterexampleLagrangian
      (feedbackTrajectory counterexampleLagrangian counterexamplePhi y κ r Δ t,
       feedbackControl counterexampleLagrangian counterexamplePhi y κ r Δ t)) (finenessFilter r)
  rintro ⟨l, hl⟩
  have hfreq_hi : ∃ᶠ r in (atTop : Filter ℝ), 35 * κ ^ 2 ≤ F r := by
    rw [Filter.frequently_atTop]; intro R; obtain ⟨r, hrR, hr_pos, hge, B, hB⟩ := hhi R
    have _hne := finenessFilter_neBot hr_pos
    exact ⟨r, hrR, Filter.le_limsup_of_frequently_le hge.frequently ⟨B, hB⟩⟩
  have hfreq_lo : ∃ᶠ r in (atTop : Filter ℝ), F r ≤ 10 * κ ^ 2 := by
    rw [Filter.frequently_atTop]; intro R; obtain ⟨r, hrR, hr_pos, hle, B, hB⟩ := hlo R
    have _hne := finenessFilter_neBot hr_pos
    exact ⟨r, hrR, Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le (finenessFilter r) hB) hle⟩
  nlinarith [ge_of_tendsto_of_frequently hl hfreq_hi, le_of_tendsto_of_frequently hl hfreq_lo,
    sq_pos_of_pos hκ_pos]

end Papers.arxiv_2506_21373
