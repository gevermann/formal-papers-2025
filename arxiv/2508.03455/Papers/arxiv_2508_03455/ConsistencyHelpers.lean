module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_03455.CompositionEstimates
public import Papers.arxiv_2508_03455.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2508_03455.AdvectiveStep
import Papers.arxiv_2508_03455.PeriodicSobolev
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Taylor, Fubini–Sobolev, and Time-Increment Helpers for Consistency

Auxiliary fourth-order Taylor integral remainder, parametric-integral $H^s(\mathbb{T})$
regularity, uniform time-increment bounds, and temporal consistency helpers for `arXiv:2508.03455v2`
Section 3.1 under standard Lean axioms.

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Section 3.1.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### 1. Fourth-order Taylor formula and Fubini–Sobolev integral helpers -/

/-- Fourth-order Taylor expansion with integral remainder for `ContDiff ℝ 4 g`. -/
theorem taylor4_integral_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (x δ : ℝ) :
    g (x + δ) = g x + deriv g x * δ + (1 / 2 : ℝ) * iteratedDeriv 2 g x * δ ^ 2 +
      (1 / 6 : ℝ) * iteratedDeriv 3 g x * δ ^ 3 + (1 / 6 : ℝ) * δ ^ 4 *
        ∫ θ in (0 : ℝ)..1, (1 - θ) ^ 3 * iteratedDeriv 4 g (x + θ * δ) := by
  let F : ℝ → ℝ := fun θ ↦ g (x + θ * δ) + (1 - θ) * δ * iteratedDeriv 1 g (x + θ * δ) +
    ((1 - θ) ^ 2 / 2) * δ ^ 2 * iteratedDeriv 2 g (x + θ * δ) +
    ((1 - θ) ^ 3 / 6) * δ ^ 3 * iteratedDeriv 3 g (x + θ * δ)
  have hF : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (((1 - θ) ^ 3 / 6) * δ ^ 4 * iteratedDeriv 4 g (x + θ * δ)) θ := fun θ _ ↦ by
    have h1m := (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
    have hg' (k : ℕ) (hk : k < 4) : HasDerivAt (fun t ↦ iteratedDeriv k g (x + t * δ))
        (iteratedDeriv (k + 1) g (x + θ * δ) * δ) θ := by
      simpa [Function.comp_def, ← iteratedDeriv_succ] using (hg.differentiable_iteratedDeriv k
        (by exact_mod_cast hk) (x + θ * δ)).hasDerivAt.comp θ
        ((hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).mul_const δ))
    have hp (j : ℕ) (c : ℝ) := ((h1m.fun_pow j).div_const c).mul_const (δ ^ j)
    exact ((((iteratedDeriv_zero (f := g) ▸ hg' 0 (by omega)).fun_add ((h1m.mul_const δ).fun_mul
      (hg' 1 (by omega)))).fun_add ((hp 2 2).fun_mul (hg' 2 (by omega)))).fun_add
      ((hp 3 6).fun_mul (hg' 3 (by omega)))).congr_deriv (by simp; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((((continuous_const.sub continuous_id).pow 3 |>.div_const 6 |>.mul continuous_const).mul
      ((hg.continuous_iteratedDeriv 4 (by norm_num)).comp
        (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
  rw [show F 1 = g (x + δ) by simp [F], show F 0 = g x + deriv g x * δ + (1 / 2 : ℝ) *
      iteratedDeriv 2 g x * δ ^ 2 + (1 / 6 : ℝ) * iteratedDeriv 3 g x * δ ^ 3 by
      simp [F, iteratedDeriv_one]; ring,
    show (fun θ ↦ ((1 - θ) ^ 3 / 6) * δ ^ 4 * iteratedDeriv 4 g (x + θ * δ)) = fun θ ↦
      ((1 / 6 : ℝ) * δ ^ 4) * ((1 - θ) ^ 3 * iteratedDeriv 4 g (x + θ * δ)) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul] at hint
  linarith

private theorem intervalIntegral_sq_le_sub_mul {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf1 : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (f · ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.mpr (by simp)
  simpa [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    max_eq_left (sub_nonneg.mpr hab)] using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) ((MeasureTheory.memLp_two_iff_integrable_sq
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf1).aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2))

private theorem intervalIntegrable_sq_periodicLift {g : UnitAddCircle → ℝ}
    (hg : MemLp g 2 (volume : Measure UnitAddCircle)) :
    IntervalIntegrable (fun r ↦ periodicLift g r ^ 2) volume 0 1 := by
  have h := (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hg.integrable_sq
  rw [zero_add] at h; simpa [IntegrableOn, Function.comp_def, periodicLift_apply, sq_abs] using
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h

private theorem lpNormT_integral_le {a b c B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) {φ : ℝ → ℝ → ℝ}
    {w : UnitAddCircle → ℝ}
    (hφ2 : IntegrableOn (fun p : ℝ × ℝ ↦ φ p.1 p.2 ^ 2) (uIoc a b ×ˢ uIoc 0 1) volume)
    (hw_lp : MemLp w 2 (volume : Measure UnitAddCircle))
    (hw_ae : ∀ᵐ r ∂(volume.restrict (Ioc 0 1)), periodicLift w r = c * ∫ τ in a..b, φ τ r)
    (hr_le : ∀ᵐ r ∂(volume.restrict (Ioc 0 1)),
      (∫ τ in a..b, φ τ r) ^ 2 ≤ (b - a) * ∫ τ in a..b, φ τ r ^ 2)
    (hτ_bd : ∀ τ ∈ Icc a b, ∫ r in (0 : ℝ)..1, φ τ r ^ 2 ≤ B ^ 2) :
    lpNormT 2 w ≤ |c| * (b - a) * B := by
  have hφ2_p : Integrable (fun p : ℝ × ℝ ↦ φ p.1 p.2 ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← uIoc_of_le hab,
      ← uIoc_of_le zero_le_one]
  refine le_of_sq_le_sq ?_ (by positivity); rw [lpNormT_two_sq_eq_intervalIntegral hw_lp]
  have hmono : ∫ r in (0 : ℝ)..1, periodicLift w r ^ 2 ≤
      ∫ r in (0 : ℝ)..1, c ^ 2 * (b - a) * ∫ τ in a..b, φ τ r ^ 2 := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_sq_periodicLift hw_lp))
      (by simpa only [intervalIntegral.integral_of_le hab] using
        hφ2_p.integral_prod_right.const_mul (c ^ 2 * (b - a))) ?_
    filter_upwards [hw_ae, hr_le] with r hwe hle
    rw [hwe, mul_pow]; exact (mul_le_mul_of_nonneg_left hle (sq_nonneg c)).trans_eq (by ring)
  refine hmono.trans ?_; rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral_intervalIntegral_swap (F := fun τ r ↦ φ τ r ^ 2) hφ2]
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (by
      simpa only [IntegrableOn, intervalIntegral.integral_of_le zero_le_one] using
        hφ2_p.integral_prod_left)) intervalIntegrable_const hτ_bd) (by positivity)).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow, mul_pow, sq_abs]; ring)

private theorem sobolevSeminormT_le_of_continuousOn_integral {k : ℕ} {a b c B : ℝ} (hab : a ≤ b)
    (hB : 0 ≤ B) {v : ℝ → UnitAddCircle → ℝ} {w : UnitAddCircle → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (periodicLift (v p.1)) p.2)
      (Icc a b ×ˢ univ))
    (hv_lp : ∀ τ ∈ Icc a b,
      MemLp (periodicIteratedDeriv k (v τ)) 2 (volume : Measure UnitAddCircle))
    (hw_lp : MemLp (periodicIteratedDeriv k w) 2 (volume : Measure UnitAddCircle))
    (hw_eq : ∀ r : ℝ, periodicIteratedDeriv k w (r : UnitAddCircle) =
      c * ∫ τ in a..b, iteratedDeriv k (periodicLift (v τ)) r)
    (hv_bd : ∀ τ ∈ Icc a b, sobolevSeminormT k 2 (v τ) ≤ B) :
    sobolevSeminormT k 2 w ≤ |c| * (b - a) * B := by
  let φ : ℝ → ℝ → ℝ := fun τ r ↦ iteratedDeriv k (periodicLift (v τ)) r
  have hφ_c : ContinuousOn (Function.uncurry φ) (Icc a b ×ˢ Icc 0 1) :=
    hcont.mono (Set.prod_mono le_rfl (Set.subset_univ _))
  rw [sobolevSeminormT_def]
  refine lpNormT_integral_le hab hB (((hφ_c.pow 2).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (by
      rw [uIoc_of_le hab, uIoc_of_le zero_le_one]
      exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)) hw_lp
    (Eventually.of_forall fun r ↦ by simp [periodicLift_apply, hw_eq, φ])
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦ by
      have hc1 : ContinuousOn (fun τ ↦ φ τ r) (uIcc a b) := hφ_c.comp
        (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ by
          rw [uIcc_of_le hab] at hτ; exact ⟨hτ, Ioc_subset_Icc_self hr⟩
      exact intervalIntegral_sq_le_sub_mul hab hc1.intervalIntegrable
        (hc1.pow 2).intervalIntegrable)) fun τ hτ ↦ by
      rw [show (fun r ↦ φ τ r ^ 2) = fun r ↦ periodicLift (periodicIteratedDeriv k (v τ)) r ^ 2
        from funext fun _ ↦ by simp [φ], ← lpNormT_two_sq_eq_intervalIntegral (hv_lp τ hτ),
        ← sobolevSeminormT_def]
      exact pow_le_pow_left₀ (sobolevSeminormT_nonneg k 2 (v τ)) (hv_bd τ hτ) 2

private noncomputable def D₂ : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, H => H | k + 1, H => fun p ↦ fderiv ℝ (D₂ k H) p (0, 1)

private theorem contDiff_D₂ {k m : ℕ} (hkm : k ≤ m) {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ m H) :
    ContDiff ℝ (m - k : ℕ) (D₂ k H) := by
  induction k generalizing m with
  | zero => exact hH
  | succ k ih =>
    exact ((@ih m (by omega) hH).fderiv_right (m := (m - (k + 1) : ℕ))
      (by exact_mod_cast (by omega : m - (k + 1) + 1 ≤ m - k))).clm_apply
      (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))

private theorem iteratedDeriv_eq_D₂ {k : ℕ} {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ k H) (θ r : ℝ) :
    iteratedDeriv k (fun t ↦ H (θ, t)) r = D₂ k H (θ, r) := by
  induction k generalizing r with
  | zero => simp [D₂]
  | succ k ih =>
    have hd := (((contDiff_D₂ (by omega : k ≤ k + 1) hH).of_le (by exact_mod_cast (by omega :
      1 ≤ k + 1 - k))).differentiable one_ne_zero (θ, r)).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right θ r)
    rw [iteratedDeriv_succ]; change deriv (fun t ↦ iteratedDeriv k (fun y ↦ H (θ, y)) t) r = _
    rw [show (fun t ↦ iteratedDeriv k (fun y ↦ H (θ, y)) t) = D₂ k H ∘ (fun f ↦ (θ, f)) from
      funext fun t ↦ ih (hH.of_le (by exact_mod_cast Nat.le_succ k)) t, hd.hasDerivAt.deriv]
    simp [D₂, ContinuousLinearMap.inr_apply]

private theorem iteratedDeriv_integral_zero_one {j n : ℕ} (hjn : j ≤ n) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ n (Function.uncurry F)) (r : ℝ) :
    iteratedDeriv j (fun t ↦ ∫ θ in (0 : ℝ)..1, F θ t) r =
      ∫ θ in (0 : ℝ)..1, iteratedDeriv j (F θ) r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    have hcd1 : ContDiff ℝ 1 (D₂ j (Function.uncurry F)) :=
      (contDiff_D₂ (by omega : j ≤ n) hF).of_le (by exact_mod_cast (by omega : 1 ≤ n - j))
    have hc1 := (contDiff_D₂ hjn hF).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (r - 1) (r + 1) ×ˢ
      Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      (hc1.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    let μ01 : Measure ℝ := volume.restrict (Ioc 0 1)
    let _ : IsFiniteMeasure μ01 := isFiniteMeasure_restrict.mpr (by simp)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ01)
      (F := fun t θ ↦ D₂ j (Function.uncurry F) (θ, t))
      (F' := fun t θ ↦ D₂ (j + 1) (Function.uncurry F) (θ, t)) (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun _ ↦
        (hcd1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((hcd1.continuous.comp (continuous_id.prodMk continuous_const)
        ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hc1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        exact hC (t, θ) ⟨⟨by linarith, by linarith⟩, Ioc_subset_Icc_self hθ⟩))
      (integrable_const C) (Eventually.of_forall fun θ t _ ↦
        (((hcd1.differentiable one_ne_zero (θ, t)).hasFDerivAt.comp t
          (hasFDerivAt_prodMk_right θ t)).hasDerivAt.congr_deriv
          (by rw [D₂]; simp [ContinuousLinearMap.inr_apply])))).2
    rw [iteratedDeriv_succ]
    change deriv (fun t ↦ iteratedDeriv j (fun y ↦ ∫ θ in (0 : ℝ)..1, F θ y) t) r = _
    rw [show (fun t ↦ iteratedDeriv j (fun y ↦ ∫ θ in (0 : ℝ)..1, F θ y) t) =
        fun t ↦ ∫ θ, D₂ j (Function.uncurry F) (θ, t) ∂μ01 from funext fun t ↦ by
      rw [ih (by omega) t, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
        iteratedDeriv_eq_D₂ (hF.of_le (by exact_mod_cast (by omega : j ≤ n))) θ t,
      hd.deriv, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun θ _ ↦
      (iteratedDeriv_eq_D₂ (hF.of_le (by exact_mod_cast hjn)) θ r).symm

/-- $H^s(\mathbb{T})$ membership and $L^2(\mathbb{T})/|\cdot|_{s,2}$ bounds for
$\int_0^1 G(\theta, \cdot)\,\mathrm{d}\theta$ of uniformly bounded $H^s(\mathbb{T})$ maps. -/
theorem memPeriodicHs_and_norm_parametric_integral {s : ℕ} (hs : 2 ≤ s)
    {G : ℝ → UnitAddCircle → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hG_mem : ∀ θ ∈ Icc (0 : ℝ) 1, MemPeriodicHs s (G θ))
    (hG_l2 : ∀ θ ∈ Icc (0 : ℝ) 1, lpNormT 2 (G θ) ≤ B)
    (hG_hs : ∀ θ ∈ Icc (0 : ℝ) 1, sobolevSeminormT s 2 (G θ) ≤ B)
    (hG_cd : ContDiff ℝ (s - 1 : ℕ) (fun p : ℝ × ℝ ↦ periodicLift (G p.1) p.2)) :
    let hper : Function.Periodic (fun r ↦ ∫ θ in (0 : ℝ)..1, periodicLift (G θ) r) 1 :=
      fun r ↦ intervalIntegral.integral_congr fun θ _ ↦ periodic_periodicLift (G θ) r
    let I := Function.Periodic.lift hper
    MemPeriodicHs s I ∧ lpNormT 2 I ≤ B ∧ sobolevSeminormT s 2 I ≤ B := by
  intro hper I; let F : ℝ → ℝ → ℝ := fun θ r ↦ periodicLift (G θ) r
  let D : ℝ → ℝ → ℝ := fun θ r ↦ iteratedDeriv s (F θ) r
  let μ01 : Measure ℝ := volume.restrict (Ioc 0 1)
  have hI_cd : ContDiff ℝ (s - 1 : ℕ) (periodicLift I) := (show periodicLift I = fun r ↦
      ∫ θ in Ioc (0 : ℝ) 1, F θ r from funext fun _ ↦ by simp [I, F, periodicLift_apply,
        Function.Periodic.lift_coe, intervalIntegral.integral_of_le zero_le_one]).symm ▸
    ContDiff.parametric_integral (𝕜 := ℝ) (n := ((s - 1 : ℕ) : ℕ∞)) isCompact_Icc
      Ioc_subset_Icc_self (by simp) (hG_cd.comp (contDiff_snd.prodMk contDiff_fst))
  have hI_l2 : lpNormT 2 I ≤ B := sobolevSeminormT_zero 2 I ▸ by
    simpa using sobolevSeminormT_le_of_continuousOn_integral (k := 0) zero_le_one hB (v := G)
      (w := I) (c := 1) (by simpa [iteratedDeriv_zero] using hG_cd.continuous.continuousOn)
      (fun θ hθ ↦ by simpa using (hG_mem θ hθ).memLp_periodicIteratedDeriv (Nat.zero_le s))
      (by simpa using
        memLp_two_unitAddCircle_of_continuous (continuous_of_periodicLift hI_cd.continuous))
      (fun r ↦ by simp [I, Function.Periodic.lift_coe]) (fun θ hθ ↦ by simpa using hG_l2 θ hθ)
  have hD_sm : StronglyMeasurable (Function.uncurry D) := (show Function.uncurry D =
      fun p : ℝ × ℝ ↦ deriv (fun y ↦ D₂ (s - 1) (Function.uncurry F) (p.1, y)) p.2 from
      funext fun ⟨θ, r⟩ ↦ by
        change iteratedDeriv s (F θ) r = _; rw [show s = (s - 1) + 1 by omega, iteratedDeriv_succ]
        congr 1; ext y; exact iteratedDeriv_eq_D₂ hG_cd θ y) ▸ stronglyMeasurable_deriv_with_param
      (f := fun θ y ↦ D₂ (s - 1) (Function.uncurry F) (θ, y)) (contDiff_D₂ le_rfl hG_cd).continuous
  have hD_l2 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun r ↦ D θ r ^ 2) (Ioc 0 1) volume ∧
        ∫ r in Ioc (0 : ℝ) 1, D θ r ^ 2 ≤ B ^ 2 := by
    have hlp := (hG_mem θ hθ).memLp_periodicIteratedDeriv le_rfl
    have heq : (fun r ↦ D θ r ^ 2) = fun r ↦ periodicLift (periodicIteratedDeriv s (G θ)) r ^ 2 :=
      funext fun _ ↦ by simp only [D, F, periodicLift_periodicIteratedDeriv]
    refine ⟨heq ▸ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_sq_periodicLift hlp), ?_⟩
    rw [heq, ← intervalIntegral.integral_of_le zero_le_one,
      ← lpNormT_two_sq_eq_intervalIntegral hlp, ← sobolevSeminormT_def]
    exact pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) (hG_hs θ hθ) 2
  have hD2_prod : IntegrableOn (fun p : ℝ × ℝ ↦ D p.1 p.2 ^ 2) (Ioc 0 1 ×ˢ Ioc 0 1) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine ⟨(hD_sm.pow 2).aestronglyMeasurable, (MeasureTheory.lintegral_prod_le _).trans_lt ?_⟩
    refine (setLIntegral_mono_ae aemeasurable_const (g := fun _ ↦ ENNReal.ofReal (B ^ 2))
      (Eventually.of_forall fun θ hθ ↦ ?_)).trans_lt
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
    have h := hD_l2 (Ioc_subset_Icc_self hθ)
    rw [show (fun r ↦ ‖D θ r ^ 2‖ₑ) = fun r ↦ ENNReal.ofReal (D θ r ^ 2) from funext fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)],
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h.1
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h.2
  have hD_01 : IntegrableOn (Function.uncurry D) (Ioc 0 1 ×ˢ Ioc 0 1) volume :=
    ((integrableOn_const (by simp [Measure.volume_eq_prod]) : IntegrableOn
      (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Ioc 0 1 ×ˢ Ioc 0 1) volume).add hD2_prod).mono'
      hD_sm.aestronglyMeasurable.restrict (Eventually.of_forall fun p ↦ by
        change |D p.1 p.2| ≤ 1 + D p.1 p.2 ^ 2
        nlinarith [sq_abs (D p.1 p.2), sq_nonneg (|D p.1 p.2| - 1)])
  have hD_prod {a b : ℝ} (hab : a ≤ b) :
      IntegrableOn (Function.uncurry D) (uIoc 0 1 ×ˢ uIoc a b) volume := by
    rw [uIoc_of_le zero_le_one, uIoc_of_le hab]
    refine (MeasureTheory.integrableOn_finset_iUnion.mpr fun (n : ℤ) _ ↦ ?_ : IntegrableOn
      (Function.uncurry D) (⋃ n ∈ Finset.Ico ⌊a⌋ ⌈b⌉,
        Ioc (0 : ℝ) 1 ×ˢ Ioc (n : ℝ) ((n : ℝ) + 1)) volume).mono_set fun ⟨θ, r⟩ ⟨hθ, hr⟩ ↦ ?_
    · have hmp : MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun r : ℝ ↦ r - (n : ℝ)))
          volume volume :=
        Measure.volume_eq_prod ℝ ℝ ▸ (MeasurePreserving.id _).prod (measurePreserving_add_right _ _)
      have hpre : Prod.map (id : ℝ → ℝ) (fun r : ℝ ↦ r - (n : ℝ)) ⁻¹'
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) = Ioc (0 : ℝ) 1 ×ˢ Ioc (n : ℝ) ((n : ℝ) + 1) := by
        ext ⟨θ, r⟩; simp only [mem_preimage, Prod.map_apply, id_eq, mem_prod, mem_Ioc]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      have hcomp : Function.uncurry D ∘ Prod.map (id : ℝ → ℝ) (fun r : ℝ ↦ r - (n : ℝ)) =
          Function.uncurry D := by
        ext ⟨θ, r⟩
        simpa only [D, F, Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair,
          zsmul_eq_mul, mul_one] using
          (Function.Periodic.iteratedDeriv (periodic_periodicLift (G θ)) s).sub_zsmul_eq n
      have h := (hmp.integrableOn_comp_preimage ((Homeomorph.refl ℝ).prodCongr
        (Homeomorph.addRight (-(n : ℝ)))).toMeasurableEquiv.measurableEmbedding).mpr hD_01
      rwa [hpre, hcomp] at h
    · dsimp only at hr; have hce := Int.ceil_mono hr.2
      have hfl : ⌊a⌋ < ⌈r⌉ := by
        exact_mod_cast (Int.floor_le a).trans_lt (hr.1.trans_le (Int.le_ceil r))
      refine mem_iUnion₂.mpr ⟨⌈r⌉ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hθ, ?_⟩
      push_cast; exact ⟨by linarith [Int.ceil_lt_add_one r], by linarith [Int.le_ceil r]⟩
  let J : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..1, D θ r
  have hJ_int {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable J volume a b := by
    have hp := hD_prod hab; rw [uIoc_of_le zero_le_one, uIoc_of_le hab, IntegrableOn,
      Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (by
      simpa only [J, IntegrableOn, intervalIntegral.integral_of_le zero_le_one, Function.uncurry]
        using hp.integral_prod_right)
  have hsub_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ) (hx : x ∈ Icc a b) :
      iteratedDeriv (s - 1) (periodicLift I) x - iteratedDeriv (s - 1) (periodicLift I) a =
        ∫ t in a..x, J t := by
    have hiter (y : ℝ) := (show periodicLift I = fun r ↦ ∫ θ in (0 : ℝ)..1, F θ r from
      funext fun _ ↦ by simp [I, F, periodicLift_apply, Function.Periodic.lift_coe]).symm ▸
      iteratedDeriv_integral_zero_one le_rfl hG_cd y
    have hc_iter (y : ℝ) : IntervalIntegrable (fun θ ↦ iteratedDeriv (s - 1) (F θ) y) volume 0 1 :=
      (funext fun θ ↦ iteratedDeriv_eq_D₂ hG_cd θ y) ▸ ((contDiff_D₂ le_rfl hG_cd).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    rw [hiter x, hiter a, ← intervalIntegral.integral_sub (hc_iter x) (hc_iter a)]
    refine (intervalIntegral.integral_congr fun θ hθ ↦ ?_).trans
      (intervalIntegral_intervalIntegral_swap (hD_prod hx.1))
    rw [uIcc_of_le zero_le_one] at hθ
    rw [← (((memPeriodicHs_succ_iff (s - 1) (G θ)).mp
      (Nat.sub_add_cancel (by omega : 1 ≤ s) ▸ hG_mem θ hθ)).2.1 a x hx.1).integral_deriv_eq_sub]
    congr 1; ext t; simp [D, F, ← iteratedDeriv_succ, Nat.sub_add_cancel (by omega : 1 ≤ s),
      periodicLift_def]
  have hI_ac (a b : ℝ) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (iteratedDeriv (s - 1) (periodicLift I)) a b :=
    ((contDiffOn_const (c := iteratedDeriv (s - 1) (periodicLift I) a)
      ).absolutelyContinuousOnInterval.add ((hJ_int hab
      ).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp [hab]))).congr
      fun x hx ↦ by rw [uIcc_of_le hab] at hx; dsimp; linarith [hsub_eq hab x hx]
  have hI_deriv_ae : ∀ᵐ r ∂μ01, iteratedDeriv s (periodicLift I) r = J r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hJ_int (by norm_num : (-1 : ℝ) ≤ 2)).ae_hasDerivAt_integral] with r hr hrIoc
    have hd_J := (hr (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hrIoc.1],
      by linarith [hrIoc.2]⟩) (-1) (by rw [uIcc_of_le (by norm_num)]; norm_num)).const_add
      (iteratedDeriv (s - 1) (periodicLift I) (-1))
    have hnhds : Ioo (-1 : ℝ) 2 ∈ 𝓝 r :=
      Ioo_mem_nhds (by linarith [hrIoc.1]) (by linarith [hrIoc.2])
    rw [show s = (s - 1) + 1 by omega, iteratedDeriv_succ, (hd_J.congr_of_eventuallyEq
      (Filter.Eventually.mono hnhds fun t ht ↦ by
        linarith [hsub_eq (by norm_num : (-1 : ℝ) ≤ 2) t (Ioo_subset_Icc_self ht)])).deriv]
  have hD_p01 : Integrable (Function.uncurry D) (μ01.prod μ01) :=
    by rw [Integrable, Measure.prod_restrict]; exact hD_01
  have hD2_p01 : Integrable (fun p : ℝ × ℝ ↦ D p.1 p.2 ^ 2) (μ01.prod μ01) :=
    by rw [Integrable, Measure.prod_restrict]; exact hD2_prod
  have hJ2_le_ae : ∀ᵐ r ∂μ01, J r ^ 2 ≤ ∫ θ in (0 : ℝ)..1, D θ r ^ 2 := by
    filter_upwards [hD_p01.prod_left_ae, hD2_p01.prod_left_ae] with r hr1 hr2
    simpa only [J, Function.uncurry_apply_pair, sub_zero, one_mul] using
      intervalIntegral_sq_le_sub_mul zero_le_one
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hr1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hr2)
  have hI_lp : MemLp (periodicIteratedDeriv s I) 2 (volume : Measure UnitAddCircle) := by
    have hmp : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)
        (volume : Measure UnitAddCircle) μ01 := by
      simpa [μ01] using (measurePreserving_subtype_coe measurableSet_Ioc).comp
        (AddCircle.measurePreserving_equivIoc 1 (a := (0 : ℝ)))
    have hJ_int01 : Integrable J μ01 := by
      simpa only [J, intervalIntegral.integral_of_le zero_le_one, Function.uncurry] using
        hD_p01.integral_prod_right
    refine (((MeasureTheory.memLp_two_iff_integrable_sq hJ_int01.aestronglyMeasurable).mpr
      ((by simpa only [μ01, intervalIntegral.integral_of_le zero_le_one] using
          hD2_p01.integral_prod_right : Integrable (fun r ↦ ∫ θ in (0 : ℝ)..1, D θ r ^ 2) μ01
        ).mono' (hJ_int01.aestronglyMeasurable.pow 2) (hJ2_le_ae.mono fun r hr ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (J r))] using hr))
      ).comp_measurePreserving hmp).ae_eq ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae hI_deriv_ae] with x hx
    rw [← periodicIteratedDeriv_coe] at hx; simpa [AddCircle.coe_equivIoc] using hx.symm
  refine ⟨Nat.sub_add_cancel (by omega : 1 ≤ s) ▸ (memPeriodicHs_succ_iff (s - 1) I).mpr
    ⟨hI_cd, hI_ac, (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm ▸ hI_lp⟩, hI_l2, ?_⟩
  rw [sobolevSeminormT_def]
  simpa using lpNormT_integral_le (a := 0) (b := 1) (c := 1) zero_le_one hB
    (by rw [uIoc_of_le zero_le_one]; exact hD2_prod) hI_lp
    (hI_deriv_ae.mono fun r hr ↦ by simp [periodicLift_apply, periodicIteratedDeriv_coe, hr]; rfl)
    (hJ2_le_ae.mono fun r hr ↦ by simpa [J] using hr)
    fun θ hθ ↦ by rw [intervalIntegral.integral_of_le zero_le_one]; exact (hD_l2 hθ).2

/-! ### 2. Sobolev, algebraic, uniform regularity increment, and `tauH1` bounds -/

/-- Continuity of `f` from `MemWInftyR 1 f`. -/
theorem continuous_of_memWInftyR {f : ℝ → ℝ} (hf : MemWInftyR 1 f) : Continuous f := by
  simpa [iteratedDeriv_zero] using continuous_iteratedDeriv_of_memWInftyR zero_lt_one hf

/-- Fourth-power triangle inequality $(a + b)^4 \le 8(a^4 + b^4)$. -/
theorem add_four_pow_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), pow_le_pow_left₀ (sq_nonneg (a + b))
    (by nlinarith [sq_nonneg (a - b)] : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)) 2]

/-- Quadratic envelope $x^k \le 1 + x^2$ for $k \le 2$. -/
theorem pow_le_one_add_sq {x : ℝ} {k : ℕ} (hk : k ≤ 2) : x ^ k ≤ 1 + x ^ 2 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    nlinarith [sq_nonneg x, sq_nonneg (x - 1 / 2)]

/-- Quartic envelope $x^k \le (1 + x^2)^2$ for $x \ge 0$ and $k \le 4$. -/
theorem pow_le_one_add_sq_sq {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 4) :
    x ^ k ≤ (1 + x ^ 2) ^ 2 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ hx h).trans (by nlinarith [sq_nonneg x])
  · exact (pow_le_pow_right₀ h hk).trans (by nlinarith [sq_nonneg x])

/-- Monomial dominance $\nu^a w_f^b M^c \le (1 + \nu^2)(1 + w_f^2)^2(1 + M^2)$. -/
theorem monomial_le_quad {ν wf M : ℝ} (hwf : 0 ≤ wf) (hM : 0 ≤ M) {a b c : ℕ} (ha : a ≤ 2)
    (hb : b ≤ 4) (hc : c ≤ 2) :
    ν ^ a * wf ^ b * M ^ c ≤ (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) :=
  mul_le_mul (mul_le_mul (pow_le_one_add_sq ha) (pow_le_one_add_sq_sq hwf hb) (pow_nonneg hwf b)
    (by positivity)) (pow_le_one_add_sq hc) (pow_nonneg hM c) (by positivity)

/-- Monotonicity of `sobolevSeminormT k 2 v ≤ sobolevNormT s v` for `k ≤ s`. -/
theorem sobolevSeminormT_le_sobolevNormT {k s : ℕ} (hks : k ≤ s) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT k 2 v ≤ sobolevNormT s v :=
  sobolevNormT_def s v ▸ Real.sqrt_sq (sobolevSeminormT_nonneg k 2 v) ▸ Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun i ↦ sobolevSeminormT i 2 v ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hks)))

/-- Monotonicity of `sobolevNormT` in the Sobolev order. -/
theorem sobolevNormT_mono {k s : ℕ} (hks : k ≤ s) (v : UnitAddCircle → ℝ) :
    sobolevNormT k v ≤ sobolevNormT s v := sobolevNormT_def k v ▸ sobolevNormT_def s v ▸
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hks)) fun _ _ _ ↦ sq_nonneg _)

/-- Bound `sobolevNormT (s - 1) (periodicDeriv v) ≤ sobolevNormT s v` for `1 ≤ s`. -/
theorem sobolevNormT_periodicDeriv_le {s : ℕ} (hs : 1 ≤ s) (v : UnitAddCircle → ℝ) :
    sobolevNormT (s - 1) (periodicDeriv v) ≤ sobolevNormT s v := by
  rw [sobolevNormT_def, sobolevNormT_def, Nat.sub_add_cancel hs]; apply Real.sqrt_le_sqrt
  rw [show ∑ k ∈ Finset.range s, sobolevSeminormT k 2 (periodicDeriv v) ^ 2 = ∑ k ∈ Finset.range s,
      sobolevSeminormT (k + 1) 2 v ^ 2 from Finset.sum_congr rfl fun k _ ↦ by
      simp [sobolevSeminormT_def, periodicDeriv_def, periodicIteratedDeriv_periodicIteratedDeriv],
    Finset.sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)

/-- Pointwise Sobolev embedding bound for spatial derivatives up to order `s + 3`. -/
theorem abs_periodicIteratedDeriv_le_two_sobolevNormT {j s : ℕ} (hjs : j ≤ s + 3)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs (s + 4) v) (x : UnitAddCircle) :
    |periodicIteratedDeriv j v x| ≤ 2 * sobolevNormT (s + 4) v :=
  (sobolevSeminormT_def j ∞ v ▸ abs_le_lpNormT_top_of_continuous
    (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : j < s + 4) hv) x).trans
    ((sobolevSeminormT_top_le_wInftyNormT (by omega) v).trans
      ((wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hv).trans
        (mul_le_mul_of_nonneg_left (hsStarNorm_le_sobolevNormT (by omega) v) zero_le_two)))

/-- Constant functions belong to `MemPeriodicHs s` for every `s`. -/
theorem memPeriodicHs_const_c (s : ℕ) (c : ℝ) : MemPeriodicHs s (fun _ : UnitAddCircle ↦ c) := by
  cases s with
  | zero =>
    exact (memPeriodicHs_zero_iff _).mpr (memLp_two_unitAddCircle_of_continuous continuous_const)
  | succ m =>
    have hl : periodicLift (fun _ : UnitAddCircle ↦ c) = fun _ ↦ c := funext fun _ ↦ by
      simp [periodicLift_apply]
    refine (memPeriodicHs_succ_iff m _).mpr ⟨hl ▸ contDiff_const, fun _ _ _ ↦ hl ▸
      (contDiff_iteratedDeriv_nat (j := m) (m := 1)
        contDiff_const).contDiffOn.absolutelyContinuousOnInterval,
      by rw [periodicIteratedDeriv_const (Nat.succ_pos m) c]; simp⟩

/-- Exact `hsStarNorm s` of a constant function for `1 ≤ s`. -/
theorem hsStarNorm_const_c (s : ℕ) (hs : 1 ≤ s) (c : ℝ) :
    hsStarNorm s (fun _ : UnitAddCircle ↦ c) = |c| := by
  rw [hsStarNorm_def, lpNormT_const (by norm_num), sobolevSeminormT_const hs]
  simpa using Real.sqrt_sq_eq_abs c

/-- Triangle upper bound `hsStarNorm s v ≤ lpNormT 2 v + sobolevSeminormT s 2 v`. -/
theorem hsStarNorm_le_sum_c (s : ℕ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s v ≤ lpNormT 2 v + sobolevSeminormT s 2 v := by
  rw [hsStarNorm_def, Real.sqrt_le_left
    (add_nonneg (lpNormT_nonneg 2 v) (sobolevSeminormT_nonneg s 2 v))]
  nlinarith [lpNormT_nonneg 2 v, sobolevSeminormT_nonneg s 2 v]

/-- Scaled $H^s(\mathbb{T})$ product bound from bounds on each factor. -/
theorem hsStarNorm_mul_le_of {s : ℕ} (hs : 1 ≤ s) {v w : UnitAddCircle → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hbv : hsStarNorm s v ≤ A) (hbw : hsStarNorm s w ≤ B) : MemPeriodicHs s (fun x ↦ v x * w x) ∧
      hsStarNorm s (fun x ↦ v x * w x) ≤ ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) * A * B :=
  ⟨hv.mul hs hw, (hsStarNorm_mul_le hs hv hw).trans (mul_le_mul (mul_le_mul_of_nonneg_left hbv
    (by positivity)) hbw (hsStarNorm_nonneg _ _) (by positivity))⟩

/-- Scaled $H^s(\mathbb{T})$ square bound from a bound on the factor. -/
theorem mem_sq_hsStar {s : ℕ} (hs : 1 ≤ s) {w : UnitAddCircle → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hw : MemPeriodicHs s w) (hb : hsStarNorm s w ≤ A) : MemPeriodicHs s (fun x ↦ w x ^ 2) ∧
      hsStarNorm s (fun x ↦ w x ^ 2) ≤ ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) * A ^ 2 := by
  simpa only [pow_two, mul_assoc] using hsStarNorm_mul_le_of hs hA hw hw hb hb

/-- Bound on `hsStarNorm s (periodicIteratedDeriv k v)` for `k ≤ 4` from `sobolevNormT (s + 4)`. -/
theorem hsStarNorm_periodicIteratedDeriv_le {k s : ℕ} (hks : k ≤ 4) {v : UnitAddCircle → ℝ}
    {M : ℝ} (hM : sobolevNormT (s + 4) v ≤ M) :
    hsStarNorm s (periodicIteratedDeriv k v) ≤ 2 * M := by
  have h1 := (sobolevSeminormT_def k 2 v ▸
    sobolevSeminormT_le_sobolevNormT (by omega : k ≤ s + 4) v).trans hM
  have h2 := (sobolevSeminormT_le_sobolevNormT (by omega : s + k ≤ s + 4) v).trans hM
  rw [sobolevSeminormT_def, ← periodicIteratedDeriv_periodicIteratedDeriv,
    ← sobolevSeminormT_def] at h2
  linarith [hsStarNorm_le_sum_c s (periodicIteratedDeriv k v)]

/-- $L^2(\mathbb{T})$ product bound when the left factor is continuous and uniformly bounded. -/
theorem lpNormT_two_mul_le_of_forall_le {a b : UnitAddCircle → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : Continuous a) (hb : MemLp b 2 (volume : Measure UnitAddCircle))
    (hba : ∀ x : UnitAddCircle, |a x| ≤ C) : MemLp (fun x ↦ a x * b x) 2
      (volume : Measure UnitAddCircle) ∧ lpNormT 2 (fun x ↦ a x * b x) ≤ C * lpNormT 2 b := by
  have he : eLpNorm (fun x ↦ a x * b x) 2 volume ≤ eLpNorm (fun y ↦ C * b y) 2 volume :=
    eLpNorm_mono (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC] using
        mul_le_mul_of_nonneg_right (hba x) (abs_nonneg _)
  refine ⟨memLp_iff.mpr (he.trans_lt (memLp_iff.mp (hb.const_mul C))), ?_⟩
  rw [← abs_of_nonneg hC, ← lpNormT_const_smul 2 C b, lpNormT_def, lpNormT_def, ← toReal_eLpNorm,
    ← toReal_eLpNorm]; exact ENNReal.toReal_mono (memLp_iff.mp (hb.const_mul C)).ne he

/-- Pointwise bound on `f (u x)` from `wInftyNormR 1 f ≤ wf`. -/
theorem abs_f_comp_le {wf : ℝ} {f : ℝ → ℝ} (hf : MemWInftyR 1 f) (hwf : wInftyNormR 1 f ≤ wf)
    (u : UnitAddCircle → ℝ) (x : UnitAddCircle) : |f (u x)| ≤ wf :=
  (iteratedDeriv_zero (f := f) ▸ abs_iteratedDeriv_le_wInftySeminormR zero_lt_one hf (u x)).trans
    ((wInftySeminormR_le_wInftyNormR (Nat.zero_le 1) f).trans hwf)

/-- Polynomial $H^s(\mathbb{T})$ bound on `f ∘ u` in terms of `compHsBoundPoly s M * wf`. -/
theorem hsStarNorm_f_comp_le {s : ℕ} (hs : 2 ≤ s) {wf M : ℝ} {f : ℝ → ℝ} {u : UnitAddCircle → ℝ}
    (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf) (hu : MemPeriodicHs (s + 4) u)
    (hM : sobolevNormT (s + 4) u ≤ M) :
    MemPeriodicHs s (fun x ↦ f (u x)) ∧
      hsStarNorm s (fun x ↦ f (u x)) ≤ compHsBoundPoly s M * wf :=
  ⟨MemPeriodicHs.comp_memWInftyR hs (hf.mono (Nat.le_succ s)) (hu.mono (by omega)),
    (hsStarNorm_comp_le hs (hf.mono (Nat.le_succ s)) (hu.mono (by omega))).trans (mul_le_mul
      (compHsBoundPoly_mono s (hsStarNorm_nonneg _ _)
        ((hsStarNorm_le_sobolevNormT (by omega) u).trans
          ((sobolevNormT_mono (by omega : s ≤ s + 4) u).trans hM)))
      ((wInftyNormR_mono (Nat.le_succ s) f).trans hwf) (wInftyNormR_nonneg _ _)
      (compHsBoundPoly_pos s M).le)⟩

/-- Uniform $O(t_2 - t_1)$ bound on spatial Sobolev seminorms of `u t₂ - u t₁` for `k ≤ s + 2`. -/
theorem sobolevSeminormT_time_sub_le {s q k : ℕ} {T M t₁ t₂ : ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hreg : SolutionBochnerRegularity T s q u) (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (ht2 : t₂ ≤ T) (hk : k ≤ s + 2) :
    sobolevSeminormT k 2 (fun x ↦ u t₂ x - u t₁ x) ≤ (t₂ - t₁) * M := by
  rw [solutionBochnerRegularity_iff] at hreg
  have h1 : t₁ ∈ Icc 0 T := ⟨ht1, ht12.trans ht2⟩; have h2 : t₂ ∈ Icc 0 T := ⟨ht1.trans ht12, ht2⟩
  have hcd {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ k (periodicLift (u t)) :=
    (contDiff_periodicLift_of_memPeriodicHs (by omega) (hreg.1 t ht).1).of_le
      (by exact_mod_cast (by omega : k ≤ s + 3))
  refine (sobolevSeminormT_le_of_continuousOn_integral ht12 ((sobolevNormT_nonneg (s + 4)
    (u t₁)).trans (hM t₁ h1).1) (c := 1) (v := fun τ x ↦ deriv (fun σ ↦ u σ x) τ)
    ((hreg.2.1 k hk).2.1.mono (Set.prod_mono (Icc_subset_Icc ht1 ht2) le_rfl)) (fun τ hτ ↦
    (hreg.1 τ (Icc_subset_Icc ht1 ht2 hτ)).2.2.memLp_periodicIteratedDeriv hk)
    (((hreg.1 t₂ h2).1.sub (hreg.1 t₁ h1).1).memLp_periodicIteratedDeriv (by omega : k ≤ s + 4))
    (fun r ↦ ?_) fun τ hτ ↦ (sobolevSeminormT_le_sobolevNormT hk _).trans
    (hM τ (Icc_subset_Icc ht1 ht2 hτ)).2).trans_eq (by simp)
  rw [one_mul, periodicIteratedDeriv_sub (hcd h2) (hcd h1)]; dsimp
  simp_rw [periodicIteratedDeriv_coe]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ (hreg.2.1 k hk).2.2 τ
    (by rw [uIcc_of_le ht12] at hτ; exact ⟨ht1.trans hτ.1, hτ.2.trans ht2⟩) r) (((hreg.2.1 k hk
    ).2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ by
      rw [uIcc_of_le ht12] at hτ; exact ⟨⟨ht1.trans hτ.1, hτ.2.trans ht2⟩, trivial⟩
    ).intervalIntegrable)).symm

/-- $H^s(\mathbb{T})$ Lipschitz time-increment bound for `f ∘ u t₂ - f ∘ u t₁`. -/
theorem hsStarNorm_f_time_sub_le {s q : ℕ} {T wf M t₁ t₂ : ℝ} {f : ℝ → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hf : MemWInftyR (s + 1) f)
    (hwf : wInftyNormR (s + 1) f ≤ wf) (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) (ht1 : 0 ≤ t₁)
    (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ T) : hsStarNorm s (fun x ↦ f (u t₂ x) - f (u t₁ x)) ≤
      (1 + compDiffHsBoundPoly s M M) * wf * (2 * (t₂ - t₁) * M) := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have hdu {t : ℝ} (ht : t ∈ Icc 0 T) := (sobolevNormT_periodicDeriv_le (by omega)
    (u t)).trans ((sobolevNormT_mono (by omega : s ≤ s + 4) _).trans (hM t ht).1)
  have h0 : lpNormT 2 (fun x ↦ u t₂ x - u t₁ x) ≤ (t₂ - t₁) * M := sobolevSeminormT_zero 2 _ ▸
    sobolevSeminormT_time_sub_le hreg hM ht1 ht12 ht2 (Nat.zero_le _)
  have hs' := sobolevSeminormT_time_sub_le hreg hM ht1 ht12 ht2 (by omega : s ≤ s + 2)
  have hcd0 : 0 ≤ 1 + compDiffHsBoundPoly s M M := by linarith [compDiffHsBoundPoly_pos s M M]
  have hcm := add_le_add (le_refl (1 : ℝ)) (compDiffHsBoundPoly_mono s (sobolevNormT_nonneg _ _)
    (hdu ⟨ht1.trans ht12, ht2⟩) (sobolevNormT_nonneg _ _) (hdu ⟨ht1, ht12.trans ht2⟩))
  exact (hsStarNorm_comp_sub_comp_le hs hf ((hreg'.1 t₂ ⟨ht1.trans ht12, ht2⟩).1.mono (by omega))
    ((hreg'.1 t₁ ⟨ht1, ht12.trans ht2⟩).1.mono (by omega))).trans (mul_le_mul (mul_le_mul hcm hwf
      (wInftyNormR_nonneg _ _) hcd0) ((hsStarNorm_le_sum_c s _).trans (by linarith))
    (hsStarNorm_nonneg _ _) (mul_nonneg hcd0 ((wInftyNormR_nonneg (s + 1) f).trans hwf)))

/-- Temporal remainder $\tau_{h1}^n = \frac{1}{\Delta t}(u^n - u^{n-1}) - \partial_t u^{n-1}$. -/
noncomputable def tauH1 (dt tPrev : ℝ) (u : ℝ → UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  (1 / dt) * (u (tPrev + dt) x - u tPrev x) - deriv (fun τ ↦ u τ x) tPrev

/-- Pointwise evaluation of `tauH1`. -/
@[simp] theorem tauH1_apply (dt tPrev : ℝ) (u : ℝ → UnitAddCircle → ℝ) (x : UnitAddCircle) :
    tauH1 dt tPrev u x =
      (1 / dt) * (u (tPrev + dt) x - u tPrev x) - deriv (fun τ ↦ u τ x) tPrev := by rfl

/-- PDE difference identity for $\partial_t u(\tau) - \partial_t u(t_{\mathrm{prev}})$. -/
theorem v_sub_eq_of_sol {s q : ℕ} {ν T τ tPrev : ℝ} {f : ℝ → ℝ} {u₀ : UnitAddCircle → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hτT : τ ∈ Icc 0 T) (htP : tPrev ∈ Icc 0 T)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u) (hreg : SolutionBochnerRegularity T s q u) :
    (fun x ↦ deriv (fun σ ↦ u σ x) τ - deriv (fun σ ↦ u σ x) tPrev) = fun x ↦
      ν * periodicIteratedDeriv 2 (fun y ↦ u τ y - u tPrev y) x +
      (-(periodicDeriv (u τ) x * (f (u τ x) - f (u tPrev x))) +
        -(f (u tPrev x) * periodicDeriv (fun y ↦ u τ y - u tPrev y) x)) := by
  rw [isDiffusiveConservationSolution_iff] at hsol; rw [solutionBochnerRegularity_iff] at hreg
  have hcd (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (periodicLift (u t)) :=
    (contDiff_periodicLift_of_memPeriodicHs (by omega) (hreg.1 t ht).1).of_le
      (by exact_mod_cast (by omega : 2 ≤ s + 3))
  ext x; have h2 := congrFun (periodicIteratedDeriv_sub (hcd τ hτT) (hcd tPrev htP)) x
  have h1 := congrFun (periodicIteratedDeriv_sub (k := 1) ((hcd τ hτT).of_le (by norm_num))
    ((hcd tPrev htP).of_le (by norm_num))) x
  simp_rw [← periodicDeriv_def] at h1; rw [h2, h1]; linarith [hsol.2 τ hτT x, hsol.2 tPrev htP x]

/-- Reduction of $|\tau_{h1}^n|_{k,2}$ to
$|\partial_t u(\tau) - \partial_t u(t_{\mathrm{prev}})|_{k,2}$. -/
theorem sobolevSeminormT_tauH1_le_of_bound {s q k : ℕ} {dt T tPrev B : ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hdt0 : 0 < dt) (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T)
    (hB : 0 ≤ B) (hk : k ≤ s) (hreg : SolutionBochnerRegularity T s q u)
    (hv_bd : ∀ τ ∈ Icc tPrev (tPrev + dt), sobolevSeminormT k 2
      (fun x ↦ deriv (fun σ ↦ u σ x) τ - deriv (fun σ ↦ u σ x) tPrev) ≤ B * dt) :
    MemLp (periodicIteratedDeriv k (tauH1 dt tPrev u)) 2 (volume : Measure UnitAddCircle) ∧
      sobolevSeminormT k 2 (tauH1 dt tPrev u) ≤ B * dt := by
  rw [solutionBochnerRegularity_iff] at hreg
  let v : ℝ → UnitAddCircle → ℝ := fun τ x ↦ deriv (fun σ ↦ u σ x) τ
  let w' : ℝ → UnitAddCircle → ℝ := fun τ x ↦ v τ x - v tPrev x
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have hsubI : Icc tPrev (tPrev + dt) ⊆ Icc 0 T := fun _ hτ ↦ ⟨ht0.trans hτ.1, hτ.2.trans htT⟩
  have hv_cd (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ k (periodicLift (v τ)) :=
    (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s + 2) (hreg.1 τ hτ).2.2).of_le
      (by exact_mod_cast (by omega : k ≤ s + 1))
  have hc_u (g : UnitAddCircle → ℝ) (hg : MemPeriodicHs (s + 4) g) :
      ContDiff ℝ k (periodicLift g) := (contDiff_periodicLift_of_memPeriodicHs (by omega)
    hg).of_le (by exact_mod_cast (by omega : k ≤ s + 3))
  have huC := (hreg.1 (tPrev + dt) ⟨by linarith, htT⟩).1
  have huP := (hreg.1 tPrev htPrev).1; have hvP := (hreg.1 tPrev htPrev).2.2
  have hw_lp := (((((huC.sub huP).const_mul (1 / dt)).mono (by omega : s + 2 ≤ s + 4)).sub
    hvP).mono (by omega : s ≤ s + 2)).memLp_periodicIteratedDeriv hk
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (periodicLift (w' p.1)) p.2)
      (Icc tPrev (tPrev + dt) ×ˢ univ) := (((hreg.2.1 k (by omega)).2.1.mono (Set.prod_mono hsubI
      le_rfl)).sub ((hreg.2.1 k (by omega)).2.1.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ _ ↦ ⟨htPrev, trivial⟩)).congr fun ⟨τ, r⟩ hpr ↦ by
    dsimp; simp_rw [← periodicIteratedDeriv_coe]
    exact congrFun (periodicIteratedDeriv_sub (hv_cd τ (hsubI hpr.1)) (hv_cd tPrev htPrev)) _
  have hw_eq (r : ℝ) : periodicIteratedDeriv k (tauH1 dt tPrev u) (r : UnitAddCircle) =
      (1 / dt) * ∫ τ in tPrev..(tPrev + dt), iteratedDeriv k (periodicLift (w' τ)) r := by
    have hc1 : ContinuousOn (fun τ ↦ iteratedDeriv k (periodicLift (v τ)) r)
        (uIcc tPrev (tPrev + dt)) := (hreg.2.1 k (by omega)).2.1.comp
      (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ by
        rw [uIcc_of_le (by linarith)] at hτ; exact ⟨hsubI hτ, trivial⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := tPrev) (b := tPrev + dt)
      (fun τ hτ ↦ (hreg.2.1 k (by omega)).2.2 τ
        (by rw [uIcc_of_le (by linarith)] at hτ; exact hsubI hτ) r) hc1.intervalIntegrable
    rw [show tauH1 dt tPrev u = fun x ↦ (1 / dt) * (u (tPrev + dt) x - u tPrev x) - v tPrev x
        from funext (tauH1_apply dt tPrev u), periodicIteratedDeriv_sub (hc_u _
        ((huC.sub huP).const_mul _)) (hv_cd tPrev htPrev), periodicIteratedDeriv_const_mul,
      periodicIteratedDeriv_sub (hc_u _ huC) (hc_u _ huP)]
    dsimp; simp_rw [periodicIteratedDeriv_coe]
    rw [← hftc, show (1 / dt) * (∫ τ in tPrev..(tPrev + dt), iteratedDeriv k (periodicLift (v τ))
        r) - iteratedDeriv k (periodicLift (v tPrev)) r = (1 / dt) * ∫ τ in tPrev..(tPrev + dt),
        (iteratedDeriv k (periodicLift (v τ)) r - iteratedDeriv k (periodicLift (v tPrev)) r) by
        rw [intervalIntegral.integral_sub hc1.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; field_simp [hdt0.ne']; ring]
    exact congrArg ((1 / dt) * ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le (by linarith)] at hτ; simp_rw [← periodicIteratedDeriv_coe]
      exact (congrFun (periodicIteratedDeriv_sub (hv_cd τ (hsubI hτ)) (hv_cd tPrev htPrev)) r).symm)
  have hle := sobolevSeminormT_le_of_continuousOn_integral (by linarith) (by positivity) (v := w')
    (w := tauH1 dt tPrev u) hcont (fun τ hτ ↦ ((hreg.1 τ (hsubI hτ)).2.2.sub
      hvP).memLp_periodicIteratedDeriv (by omega)) hw_lp hw_eq hv_bd
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / dt)] at hle
  exact ⟨hw_lp, hle.trans_eq (by field_simp [hdt0.ne']; ring)⟩

/-- $L^2(\mathbb{T})$ consistency estimate for `tauH1`. -/
theorem tauH1_l2_le {s q : ℕ} {ν dt T tPrev wf M : ℝ} {f : ℝ → ℝ} {u₀ : UnitAddCircle → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (ht0 : 0 ≤ tPrev)
    (htT : tPrev + dt ≤ T) (hf : MemWInftyR 1 f) (hwf : wInftyNormR 1 f ≤ wf)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u) (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) :
    MemLp (tauH1 dt tPrev u) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (tauH1 dt tPrev u) ≤ (ν * M + 2 * M ^ 2 * wf + wf * M) * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg _ _).trans (hM tPrev htPrev).1
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg 1 f).trans hwf
  simpa only [periodicIteratedDeriv_zero, sobolevSeminormT_zero] using
    sobolevSeminormT_tauH1_le_of_bound hdt0 ht0 htT (by positivity) (Nat.zero_le s) hreg
      fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨ht0.trans hτ.1, hτ.2.trans htT⟩
    have huτ := (hreg'.1 τ hτT).1; have huP := (hreg'.1 tPrev htPrev).1; have hm_u := huτ.sub huP
    have hfuP_c := (continuous_of_memWInftyR hf).comp
      (continuous_of_memPeriodicHs (by omega : 1 ≤ s + 4) huP)
    have hsub {k : ℕ} (hk : k ≤ s + 2) := (sobolevSeminormT_time_sub_le hreg hM ht0 hτ.1
      (hτ.2.trans htT) hk).trans
      (mul_le_mul_of_nonneg_right (by linarith [hτ.2] : τ - tPrev ≤ dt) hM0)
    obtain ⟨hm2, ht2'⟩ := lpNormT_two_mul_le_of_forall_le (mul_nonneg zero_le_two hM0)
      (periodicDeriv_def _ ▸ continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega) huτ)
      (memLp_two_unitAddCircle_of_continuous (((continuous_of_memWInftyR hf).comp
        (continuous_of_memPeriodicHs (by omega : 1 ≤ s + 4) huτ)).sub hfuP_c)) fun x ↦
      periodicDeriv_def _ ▸ (abs_periodicIteratedDeriv_le_two_sobolevNormT (by omega : 1 ≤ s + 3)
        huτ x).trans (mul_le_mul_of_nonneg_left (hM τ hτT).1 zero_le_two)
    obtain ⟨_, h3⟩ := lpNormT_two_mul_le_of_forall_le hwf0 hfuP_c
      (hm_u.memLp_periodicIteratedDeriv (by omega : 1 ≤ s + 4)) (abs_f_comp_le hf hwf (u tPrev))
    rw [sobolevSeminormT_zero, v_sub_eq_of_sol hs hτT htPrev hsol hreg]
    have hb1 : lpNormT 2 (fun x ↦ ν * periodicIteratedDeriv 2 (fun y ↦ u τ y - u tPrev y) x) ≤
        ν * dt * M := by
      rw [lpNormT_const_smul, abs_of_nonneg hν, ← sobolevSeminormT_def]
      exact (mul_le_mul_of_nonneg_left (hsub (by omega)) hν).trans_eq (by ring)
    have hb2 : lpNormT 2 (fun x ↦ -(periodicDeriv (u τ) x * (f ∘ u τ - f ∘ u tPrev) x)) ≤
        2 * M * wf * dt * M := by
      rw [lpNormT_neg]
      exact (ht2'.trans (mul_le_mul_of_nonneg_left ((lpNormT_comp_sub_comp_le
        le_rfl hf huτ huP).trans (mul_le_mul ((wInftySeminormR_le_wInftyNormR le_rfl f).trans hwf)
        (sobolevSeminormT_zero 2 _ ▸ hsub (Nat.zero_le _)) (lpNormT_nonneg _ _) hwf0))
        (by positivity))).trans_eq (by ring)
    have hb3 : lpNormT 2
        (fun x ↦ -((f ∘ u tPrev) x * periodicDeriv (fun y ↦ u τ y - u tPrev y) x)) ≤
        wf * dt * M := by
      rw [lpNormT_neg]; simp_rw [periodicDeriv_def]
      exact (h3.trans (mul_le_mul_of_nonneg_left
        (sobolevSeminormT_def 1 2 _ ▸ hsub (by omega)) hwf0)).trans_eq (by ring)
    refine ((lpNormT_add_le one_le_two ((hm_u.memLp_periodicIteratedDeriv
      (by omega : 2 ≤ s + 4)).const_mul ν)).trans (add_le_add hb1 ((lpNormT_add_le one_le_two
        hm2.neg).trans (add_le_add hb2 hb3)))).trans_eq (by ring)

/-- $H^s(\mathbb{T})$-seminorm consistency estimate for `tauH1`. -/
theorem tauH1_hs_le {s q : ℕ} {ν dt T tPrev wf M : ℝ} {f : ℝ → ℝ} {u₀ : UnitAddCircle → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (ht0 : 0 ≤ tPrev)
    (htT : tPrev + dt ≤ T) (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u) (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) :
    sobolevSeminormT s 2 (tauH1 dt tPrev u) ≤
      (2 * ν * (1 + M ^ 2) + 2 * (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ) *
        (1 + compDiffHsBoundPoly s M M + compHsBoundPoly s M) * wf * (1 + M ^ 2)) * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg _ _).trans (hM tPrev htPrev).1
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  set Cm : ℝ := (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ); set Cd := compDiffHsBoundPoly s M M
  set Cc := compHsBoundPoly s M
  have hCd0 : 0 ≤ 1 + Cd := by linarith [compDiffHsBoundPoly_pos s M M]
  have hCc0 : 0 ≤ Cc := (compHsBoundPoly_pos s M).le
  refine (sobolevSeminormT_tauH1_le_of_bound hdt0 ht0 htT (by positivity) le_rfl hreg
    fun τ hτ ↦ ?_).2
  have hτT : τ ∈ Icc 0 T := ⟨ht0.trans hτ.1, hτ.2.trans htT⟩
  have huτ := (hreg'.1 τ hτT).1; have huP := (hreg'.1 tPrev htPrev).1; have hm_u := huτ.sub huP
  have hsub_star {k : ℕ} (hk : k ≤ 2) :
      hsStarNorm s (periodicIteratedDeriv k (fun y ↦ u τ y - u tPrev y)) ≤ 2 * M * dt := by
    have hb {j : ℕ} (hj : j ≤ s + 2) := (sobolevSeminormT_time_sub_le hreg hM ht0 hτ.1
      (hτ.2.trans htT) hj).trans
      (mul_le_mul_of_nonneg_right (by linarith [hτ.2] : τ - tPrev ≤ dt) hM0)
    have h0 := hb (by omega : k ≤ s + 2); have h1 := hb (by omega : s + k ≤ s + 2)
    rw [sobolevSeminormT_def, ← periodicIteratedDeriv_periodicIteratedDeriv] at h1
    exact (hsStarNorm_le_sum_c s _).trans (by rw [sobolevSeminormT_def] at h0 ⊢; linarith)
  have hm_d {k : ℕ} (hk : k ≤ 2) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs (s + 4) v) :=
    (memPeriodicHs_periodicIteratedDeriv (by omega : k ≤ s + 4) hv).mono (by omega : s ≤ s + 4 - k)
  obtain ⟨hm_fP, hfP_b⟩ := hsStarNorm_f_comp_le hs hf hwf huP (hM tPrev htPrev).1
  have h1_b : hsStarNorm s (fun x ↦ ν * periodicIteratedDeriv 2 (fun y ↦ u τ y - u tPrev y) x) ≤
      2 * ν * M * dt := by
    rw [hsStarNorm_const_mul, abs_of_nonneg hν]
    exact (mul_le_mul_of_nonneg_left (hsub_star le_rfl) hν).trans_eq (by ring)
  obtain ⟨hm2', h2_b'⟩ := hsStarNorm_mul_le_of (by omega) hM0 (periodicDeriv_def _ ▸ hm_d
    (by omega) huτ) ((MemPeriodicHs.comp_memWInftyR hs (hf.mono (Nat.le_succ s))
      (huτ.mono (by omega))).sub (MemPeriodicHs.comp_memWInftyR hs (hf.mono (Nat.le_succ s))
      (huP.mono (by omega)))) ((hsStarNorm_le_sobolevNormT (by omega) _).trans
      ((sobolevNormT_periodicDeriv_le (by omega : 1 ≤ s + 1) _).trans ((sobolevNormT_mono
      (by omega : s + 1 ≤ s + 4) _).trans (hM τ hτT).1))) ((hsStarNorm_f_time_sub_le hs hf hwf hreg
      hM ht0 hτ.1 (hτ.2.trans htT)).trans (mul_le_mul_of_nonneg_left (by nlinarith [hτ.2] :
      2 * (τ - tPrev) * M ≤ 2 * M * dt) (mul_nonneg hCd0 hwf0)))
  obtain ⟨hm3', h3_b'⟩ := hsStarNorm_mul_le_of (by omega) (mul_nonneg hCc0 hwf0) hm_fP
    (periodicDeriv_def _ ▸ hm_d (by omega) hm_u) hfP_b
    (by simpa only [periodicDeriv_def] using hsub_star (by omega))
  rw [v_sub_eq_of_sol hs hτT htPrev hsol hreg]
  have htri := (sobolevSeminormT_le_hsStarNorm le_rfl (((hm_d le_rfl hm_u).const_mul ν).add
    (hm2'.neg.add hm3'.neg))).trans ((hsStarNorm_add_le ((hm_d le_rfl hm_u).const_mul ν)
    (hm2'.neg.add hm3'.neg)).trans (add_le_add h1_b ((hsStarNorm_add_le hm2'.neg hm3'.neg).trans
      (by simpa only [hsStarNorm_neg] using add_le_add h2_b' h3_b'))))
  have hbd : 2 * ν * M + (2 * Cm * (1 + Cd) * wf * M ^ 2 + 2 * Cm * Cc * wf * M) ≤
      2 * ν * (1 + M ^ 2) + (2 * Cm * (1 + Cd) * wf * (1 + M ^ 2) +
        2 * Cm * Cc * wf * (1 + M ^ 2)) := by
    have : M ≤ 1 + M ^ 2 := by simpa using pow_le_one_add_sq (x := M) (k := 1) (by omega)
    have : M ^ 2 ≤ 1 + M ^ 2 := by linarith
    gcongr
  exact (htri.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (hbd.trans_eq (by dsimp [Cm, Cd, Cc]; ring)) hdt0.le)

end Papers.arxiv_2508_03455
