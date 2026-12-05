module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.SchemeConvergence

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2501_18428.WeakL1Compactness
import TauCeti.Analysis.Distribution.AELeOfIntegral

/-!
# Periodic Fejér Kernel Limit (`M_ℓ → ∞` at Fixed `P ≥ 1`) for Proposition 1

This module establishes the first limiting stage (`ℓ → ∞` at fixed period `P ≥ 1`) in the proof
of Proposition 1 (`\label{prop.PMinfty}`, Section 2.3 & Appendix B of `arXiv:2501.18428`) under
standard Lean axioms:

1. Measure-independent `L¹ + entropyF` upper bound `llogLGradEntropySumBound` from a Zygmund
   `llogLNorm` bound (`integral_abs_le_one_add_llogLNorm`,
   `integral_abs_add_entropyF_le_of_llogLNorm`).
2. Periodic AddCircle lifting `periodicLiftAddCircle`, periodic convolution associativity and
   re-indexing (`periodicConv_eq_two_mul_re_circleConv`, `periodicConv_periodicKernel_eq_Ioc`),
   and uniform Fejér kernel convergence `tendstoUniformlyOn_velCont_fixed_P`:
   `velCont P K (M ℓ) (u ℓ) → (K^P ∗ uLim) - 4 * kernelTailMass K P * uLim` uniformly on
   `ℝ × [0, T]`.
3. Fixed-`P` limit extraction `periodic_fejer_limit_step`, producing `(uP, uxP)` with
   `P`-independent regularity constants and `P`-independent slicewise `L¹ + entropyF` gradient
   bounds.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Appendix B (`\label{app.proofPMinfty}`), Step 1 (`main.tex` lines 1445–1493):
  `tendstoUniformlyOn_velCont_fixed_P`, `periodic_fejer_limit_step`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Measure-Independent `L¹ + entropyF` Control from `llogLNorm` -/

/-- Any function `w ∈ L log L(μ)` satisfies `∫ |w| dμ ≤ 1 + ‖w‖_{L log L(μ)}` on any measure space
`μ`, independently of `μ(univ)`. -/
theorem integral_abs_le_one_add_llogLNorm {α : Type*} [MeasurableSpace α]
    {w : α → ℝ} {μ : Measure α} (hw : MemLlogL w μ) :
    ∫ x, |w x| ∂μ ≤ 1 + llogLNorm w μ := by
  let c : ℝ := 1 + llogLNorm w μ
  have hc_ge1 : 1 ≤ c := by linarith [llogLNorm_nonneg w μ]
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  let cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hlint : ∫⁻ x, zygmundYoung (‖w x‖₊ / cNN) ∂μ ≤ 1 :=
    lintegral_zygmund_div_le_one hw hc_pos (by linarith : llogLNorm w μ ≤ c)
  have hle_lint : ∫⁻ x, ENNReal.ofReal (|w x| / c) ∂μ ≤ 1 := by
    refine (lintegral_mono fun x ↦ ?_).trans hlint
    rw [zygmundYoung_apply]
    have hcoe : ((‖w x‖₊ / cNN : ℝ≥0) : ℝ) = |w x| / c := by
      rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
    rw [hcoe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog1 : 1 ≤ Real.log (Real.exp 1 + |w x| / c) := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (le_add_of_nonneg_right (div_nonneg (abs_nonneg (w x)) hc_pos.le))
      rwa [Real.log_exp] at h
    exact le_mul_of_one_le_right (div_nonneg (abs_nonneg (w x)) hc_pos.le) hlog1
  have hint_div : Integrable (fun x ↦ |w x| / c) μ := hw.integrable.abs.div_const c
  have hofReal : ENNReal.ofReal (∫ x, |w x| / c ∂μ) = ∫⁻ x, ENNReal.ofReal (|w x| / c) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint_div
      (Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg (w x)) hc_pos.le)
  have hdiv_le : ∫ x, |w x| / c ∂μ ≤ 1 := by
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 ?_
    rw [hofReal, ENNReal.ofReal_one]
    exact hle_lint
  rw [integral_div] at hdiv_le
  exact (div_le_one hc_pos).1 hdiv_le

/-- Explicit `μ`-independent upper bound on `∫ |w| + ∫ f(|w|)` from `‖w‖_{L log L(μ)} ≤ B`. -/
noncomputable def llogLGradEntropySumBound (B : ℝ) : ℝ :=
  2 + 2 * B + (1 + B) * Real.log (1 + B)

theorem llogLGradEntropySumBound_def (B : ℝ) :
    llogLGradEntropySumBound B = 2 + 2 * B + (1 + B) * Real.log (1 + B) := by rfl

theorem llogLGradEntropySumBound_nonneg {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ llogLGradEntropySumBound B := by
  rw [llogLGradEntropySumBound_def]
  have hlog : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  positivity

theorem integral_abs_add_entropyF_le_of_llogLNorm {α : Type*} [MeasurableSpace α]
    {w : α → ℝ} {μ : Measure α} (hw : MemLlogL w μ) {B : ℝ} (hB : 0 ≤ B)
    (hnorm : llogLNorm w μ ≤ B) :
    Integrable w μ ∧ Integrable (fun x ↦ entropyF |w x|) μ ∧
      (∫ x, |w x| ∂μ) + (∫ x, entropyF |w x| ∂μ) ≤ llogLGradEntropySumBound B := by
  have hw_int : Integrable w μ := hw.integrable
  have hwa_mem : MemLlogL (fun x ↦ |w x|) μ := memLlogL_abs hw
  have hf_int : Integrable (fun x ↦ entropyF |w x|) μ :=
    (integrable_entropyF_iff_memLlogL hw_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).2
      hwa_mem
  have h1 : ∫ x, |w x| ∂μ ≤ 1 + B :=
    (integral_abs_le_one_add_llogLNorm hw).trans (by linarith)
  have h_ent := integral_entropyF_le_llogLNorm hwa_mem (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [llogLNorm_abs] at h_ent
  have hlog_le : Real.log (1 + llogLNorm w μ) ≤ Real.log (1 + B) :=
    Real.log_le_log (by linarith [llogLNorm_nonneg w μ]) (by linarith)
  have hlog_nn : 0 ≤ Real.log (1 + llogLNorm w μ) :=
    Real.log_nonneg (by linarith [llogLNorm_nonneg w μ])
  have hint_nn : 0 ≤ ∫ x, |w x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hprod : (∫ x, |w x| ∂μ) * Real.log (1 + llogLNorm w μ) ≤ (1 + B) * Real.log (1 + B) :=
    mul_le_mul h1 hlog_le hlog_nn (by linarith)
  rw [llogLGradEntropySumBound_def]
  exact ⟨hw_int, hf_int, by linarith⟩

/-! ### Periodic Torus Lifting, Convolution Associativity, and Uniform Fejér Limit -/

/-- Lift of a `2 * P`-periodic function `w : ℝ → ℝ` to `AddCircle (2 * P) → ℂ`. -/
noncomputable def periodicLiftAddCircle (P : ℝ) (w : ℝ → ℝ) : AddCircle (2 * P) → ℂ :=
  if hP : 0 < P then
    let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
    AddCircle.liftIco (2 * P) (-P) (fun y ↦ (w y : ℂ))
  else 0

theorem periodicLiftAddCircle_coe {P : ℝ} (hP : 0 < P) {w : ℝ → ℝ}
    (hw_per : ∀ x, w (x + 2 * P) = w x) (x : ℝ) :
    periodicLiftAddCircle P w (x : AddCircle (2 * P)) = (w x : ℂ) := by
  have h2P : 0 < 2 * P := by linarith
  let _ : Fact (0 < 2 * P) := ⟨h2P⟩
  simp only [periodicLiftAddCircle, dite_eq_left hP]
  rcases (existsUnique_add_zsmul_mem_Ico h2P x (-P)).exists with ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  set y : ℝ := x + (k : ℝ) * (2 * P)
  have hy_mem : y ∈ Ico (-P) (-P + 2 * P) := ⟨hk.1, by linarith [hk.2]⟩
  have hcoe : (x : AddCircle (2 * P)) = (y : AddCircle (2 * P)) := by
    have heq : y = x + (k : ℤ) • (2 * P) := by simp [y, zsmul_eq_mul]
    rw [heq, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hw_eq : w y = w x := Function.Periodic.int_mul hw_per k x
  rw [hcoe, AddCircle.liftIco_coe_apply hy_mem, hw_eq]

theorem continuous_periodicLiftAddCircle {P : ℝ} (hP : 0 < P) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_per : ∀ x, w (x + 2 * P) = w x) :
    Continuous (periodicLiftAddCircle P w) := by
  have h2P : 0 < 2 * P := by linarith
  let _ : Fact (0 < 2 * P) := ⟨h2P⟩
  have hfun : periodicLiftAddCircle P w =
      AddCircle.liftIco (2 * P) (-P) (fun y ↦ (w y : ℂ)) := by
    ext z; simp [periodicLiftAddCircle, hP]
  rw [hfun]
  refine AddCircle.liftIco_continuous ?_ (Complex.continuous_ofReal.comp hw_cont).continuousOn
  have heq := hw_per (-P)
  rw [show -P + 2 * P = -P + 2 * P from rfl]
  exact congrArg ((↑) : ℝ → ℂ) heq.symm

private lemma circleConv_assoc {T : ℝ} [Fact (0 < T)] {k₁ k₂ g : AddCircle T → ℂ}
    (hk₁ : Integrable k₁ AddCircle.haarAddCircle)
    (hk₂ : Integrable k₂ AddCircle.haarAddCircle) (hg : Continuous g) :
    AddCircle.circleConv (AddCircle.circleConv k₁ k₂) g =
      AddCircle.circleConv k₁ (AddCircle.circleConv k₂ g) := by
  let μA : Measure (AddCircle T) := AddCircle.haarAddCircle
  ext x
  rw [AddCircle.circleConv_apply, AddCircle.circleConv_apply]
  have hconv_int : ∀ z, Integrable (fun y : AddCircle T ↦ k₁ y * k₂ (z - y)) μA →
      (∫ y : AddCircle T, k₁ y * k₂ (z - y) ∂μA) * g (x - z) =
        ∫ y : AddCircle T, k₁ y * k₂ (z - y) * g (x - z) ∂μA := fun z _ ↦
    (integral_mul_const (g (x - z)) _).symm
  have hk_prod : Integrable (fun p : AddCircle T × AddCircle T ↦ k₁ p.2 * k₂ (p.1 - p.2))
      (μA.prod μA) :=
    hk₁.convolution_integrand (ContinuousLinearMap.lsmul ℂ ℂ) hk₂
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hprod : Integrable (fun p : AddCircle T × AddCircle T ↦
      (k₁ p.2 * k₂ (p.1 - p.2)) * g (x - p.1)) (μA.prod μA) := by
    refine (hk_prod.norm.mul_const (max Mg 0)).mono'
      (hk_prod.aestronglyMeasurable.mul
        ((hg.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMg (x - p.1) (mem_univ _)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hae_slice : ∀ᵐ z ∂μA,
      (∫ y : AddCircle T, k₁ y • k₂ (z - y) ∂μA) • g (x - z) =
        ∫ y : AddCircle T, k₁ y * k₂ (z - y) * g (x - z) ∂μA := by
    filter_upwards [AddCircle.ae_integrable_circleConv_slice hk₁ hk₂] with z hz
    simp only [smul_eq_mul] at hz ⊢
    exact hconv_int z hz
  have hconv_eq : (fun z : AddCircle T ↦ AddCircle.circleConv k₁ k₂ z • g (x - z)) =
      fun z ↦ (∫ y : AddCircle T, k₁ y • k₂ (z - y) ∂μA) • g (x - z) :=
    funext fun z ↦ by rw [AddCircle.circleConv_apply]
  rw [hconv_eq, integral_congr_ae hae_slice, integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hmul : (fun z : AddCircle T ↦ k₁ y * k₂ (z - y) * g (x - z)) =
      fun z ↦ k₁ y * (k₂ (z - y) * g (x - z)) := by ext z; ring
  rw [hmul, integral_const_mul]
  congr 1
  rw [AddCircle.circleConv_apply,
    ← integral_add_right_eq_self (μ := μA) (fun u ↦ k₂ (u - y) * g (x - u)) y]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, show x - (u + y) = (x - y) - u by abel, smul_eq_mul]

private lemma periodicConv_eq_two_mul_re_circleConv {P : ℝ} (hP : 0 < P)
    [Fact (0 < 2 * P)] {k : AddCircle (2 * P) → ℂ}
    (hk : Integrable k AddCircle.haarAddCircle)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_per : ∀ x, w (x + 2 * P) = w x) (x : ℝ) :
    periodicConv P (fun z ↦ (k (z : AddCircle (2 * P))).re) w x =
      2 * P *
        (AddCircle.circleConv k (periodicLiftAddCircle P w) (x : AddCircle (2 * P))).re := by
  let wC : AddCircle (2 * P) → ℂ := periodicLiftAddCircle P w
  have hwC_cont : Continuous wC := continuous_periodicLiftAddCircle hP hw_cont hw_per
  have hint : Integrable (fun y : AddCircle (2 * P) ↦ k ((x : AddCircle (2 * P)) - y) * wC y)
      AddCircle.haarAddCircle := by
    have hk_sub : Integrable (fun y : AddCircle (2 * P) ↦ k ((x : AddCircle (2 * P)) - y))
        AddCircle.haarAddCircle :=
      (Measure.measurePreserving_sub_left AddCircle.haarAddCircle _).integrable_comp_of_integrable
        hk
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hwC_cont.continuousOn
    refine (hk_sub.norm.mul_const (max Mw 0)).mono'
      (hk_sub.aestronglyMeasurable.mul hwC_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMw y (mem_univ y)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hre : (AddCircle.circleConv k wC (x : AddCircle (2 * P))).re =
      ∫ y : AddCircle (2 * P),
        (k ((x : AddCircle (2 * P)) - y) * wC y).re ∂AddCircle.haarAddCircle := by
    rw [AddCircle.circleConv_eq_swap]
    simp_rw [smul_eq_mul]
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  let f : AddCircle (2 * P) → ℝ := fun y ↦ (k ((x : AddCircle (2 * P)) - y) * wC y).re
  have hpre := AddCircle.integral_preimage (2 * P) (-P) f
  rw [show -P + 2 * P = P by ring, ← intervalIntegral.integral_of_le (by linarith : -P ≤ P)]
    at hpre
  have hhaar := AddCircle.integral_haarAddCircle (f := f)
  rw [smul_eq_mul, ← hpre] at hhaar
  have h2P_ne : 2 * P ≠ 0 := by linarith
  have hmul : 2 * P * ∫ y : AddCircle (2 * P), f y ∂AddCircle.haarAddCircle =
      ∫ y in (-P)..P, f (y : AddCircle (2 * P)) := by
    rw [hhaar, ← mul_assoc, mul_inv_cancel₀ h2P_ne, one_mul]
  rw [hmul, periodicConv_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  dsimp only [f, wC]
  rw [← AddCircle.coe_sub (2 * P) x y, periodicLiftAddCircle_coe hP hw_per y, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma velCont_eq_circleCesaroMean {P : ℝ} (hP : 0 < P) [Fact (0 < 2 * P)]
    {K : ℝ → ℝ} (hK : Integrable K volume) (M : ℕ) {u : ℝ × ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t)) (x t : ℝ) :
    let uC : AddCircle (2 * P) → ℂ := periodicLiftAddCircle P (fun y ↦ u (y, t))
    velCont P K M u x t = 2 * P *
      (AddCircle.circleCesaroMean M (AddCircle.circleConv (periodicKernel K P) uC)
          (x : AddCircle (2 * P)) -
        ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
          AddCircle.circleCesaroMean M (AddCircle.circleCesaroMean (2 * M) uC)
            (x : AddCircle (2 * P))).re := by
  let uC : AddCircle (2 * P) → ℂ := periodicLiftAddCircle P (fun y ↦ u (y, t))
  have hu_t_cont : Continuous (fun y ↦ u (y, t)) :=
    hu_cont.comp (continuous_id.prodMk continuous_const)
  have huC_cont : Continuous uC :=
    continuous_periodicLiftAddCircle hP hu_t_cont (fun y ↦ hu_per y t)
  have huC_int : Integrable uC AddCircle.haarAddCircle :=
    huC_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hkC_int : Integrable (cesaroKernel K P M) AddCircle.haarAddCircle :=
    (continuous_cesaroKernel K P M).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hvel := periodicConv_eq_two_mul_re_circleConv hP hkC_int hu_t_cont
    (fun y ↦ hu_per y t) x
  have hkern : (fun z : ℝ ↦ (cesaroKernel K P M (z : AddCircle (2 * P))).re) =
      cesaroRealKernel K P M := funext fun z ↦ (cesaroRealKernel_def K P M z).symm
  rw [hkern] at hvel
  rw [velCont_def, hvel]
  congr 2
  have hmod_int := integrable_modifiedPeriodicKernel (P := P) hK M
  have hfejer_int : Integrable (AddCircle.circleFejerKernel (T := 2 * P) M)
      AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleFejerKernel M).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hck : cesaroKernel K P M =
      AddCircle.circleConv (AddCircle.circleFejerKernel (T := 2 * P) M)
        (modifiedPeriodicKernel K P M) := by
    ext z
    rw [cesaroKernel_apply_of_pos, AddCircle.circleCesaroMean_eq_circleConv M hmod_int]
  rw [hck, circleConv_assoc hfejer_int hmod_int huC_cont]
  have hconv_mod : AddCircle.circleConv (modifiedPeriodicKernel K P M) uC =
      AddCircle.circleConv (periodicKernel K P) uC -
        ((2 / P * kernelTailMass K P : ℝ) : ℂ) • AddCircle.circleCesaroMean (2 * M) uC := by
    rw [AddCircle.circleConv_comm (modifiedPeriodicKernel K P M) uC]
    have hsplit : modifiedPeriodicKernel K P M = periodicKernel K P -
        fun z ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
          AddCircle.circleFejerKernel (2 * M) z := by
      rw [modifiedPeriodicKernel_def]; rfl
    have hk1 := integrable_periodicKernel (P := P) hK
    have hk2 : Integrable (fun z : AddCircle (2 * P) ↦
        ((2 / P * kernelTailMass K P : ℝ) : ℂ) * AddCircle.circleFejerKernel (2 * M) z)
        AddCircle.haarAddCircle :=
      (continuous_const.mul
        (AddCircle.continuous_circleFejerKernel (2 * M))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hsplit, AddCircle.circleConv_sub_right_of_continuous_left huC_cont hk1 hk2,
      AddCircle.circleConv_comm uC (periodicKernel K P)]
    congr 1
    ext z
    rw [Pi.smul_apply, AddCircle.circleConv_comm uC,
      AddCircle.circleCesaroMean_eq_circleConv (2 * M) huC_int,
      AddCircle.circleConv_apply, AddCircle.circleConv_apply, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [smul_eq_mul, mul_assoc]
  have hg1_int : Integrable (AddCircle.circleConv (periodicKernel K P) uC)
      AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleConv_right (integrable_periodicKernel (P := P) hK)
      huC_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg2_int : Integrable (AddCircle.circleCesaroMean (T := 2 * P) (2 * M) uC)
      AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleCesaroMean (2 * M) uC).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hconv_mod, AddCircle.circleConv_sub_right_of_continuous_left
    (AddCircle.continuous_circleFejerKernel M) hg1_int (hg2_int.smul _),
    Pi.sub_apply, ← AddCircle.circleCesaroMean_eq_circleConv M hg1_int]
  congr 1
  rw [AddCircle.circleConv_apply]
  simp_rw [Pi.smul_apply]
  have hsm : (fun y : AddCircle (2 * P) ↦ AddCircle.circleFejerKernel M y •
      (((2 / P * kernelTailMass K P : ℝ) : ℂ) • AddCircle.circleCesaroMean (2 * M) uC
        ((x : AddCircle (2 * P)) - y))) =
      fun y ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) • (AddCircle.circleFejerKernel M y •
        AddCircle.circleCesaroMean (2 * M) uC ((x : AddCircle (2 * P)) - y)) := by
    ext y; simp [smul_eq_mul]; ring
  rw [hsm, integral_smul, ← AddCircle.circleConv_apply,
    ← AddCircle.circleCesaroMean_eq_circleConv M hg2_int, smul_eq_mul]

private lemma circleCesaroMean_sub_eq {T : ℝ} [Fact (0 < T)] (M : ℕ)
    (f g : C(AddCircle T, ℂ)) (z : AddCircle T) :
    AddCircle.circleCesaroMean M f z - AddCircle.circleCesaroMean M g z =
      AddCircle.circleCesaroMeanContinuousMap M (f - g) z := by
  have hfg : AddCircle.circleCesaroMeanContinuousMap M (f - g) z =
      AddCircle.circleCesaroMean M (⇑(f - g)) z := by
    simp only [AddCircle.coe_circleCesaroMeanContinuousMap]
  rw [hfg, AddCircle.circleCesaroMean_eq_sum, AddCircle.circleCesaroMean_eq_sum,
    AddCircle.circleCesaroMean_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hf_int : Integrable (⇑f) AddCircle.haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_int : Integrable (⇑g) AddCircle.haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfsub := congr_fun (fourierCoeff.add hf_int hg_int.neg) m
  have hfneg : fourierCoeff (-⇑g) m = -fourierCoeff (⇑g) m := by
    have h1 : (-⇑g : AddCircle T → ℂ) = (-1 : ℂ) • ⇑g := by ext y; simp
    rw [h1, fourierCoeff.const_smul, neg_one_smul]
  change ((1 - |(m : ℝ)| / M : ℝ) : ℂ) • (fourier m z • fourierCoeff (⇑f) m) -
      ((1 - |(m : ℝ)| / M : ℝ) : ℂ) • (fourier m z • fourierCoeff (⇑g) m) =
    ((1 - |(m : ℝ)| / M : ℝ) : ℂ) • (fourier m z • fourierCoeff (⇑(f - g)) m)
  have hcoe : (⇑(f - g) : AddCircle T → ℂ) = ⇑f + -⇑g := by ext y; rfl
  rw [hcoe, hfsub, Pi.add_apply, hfneg, ← sub_eq_add_neg]
  simp only [smul_eq_mul]; ring

private lemma tendstoUniformlyOn_circleCesaroMean_compact {P T : ℝ} [Fact (0 < 2 * P)]
    (g : ℝ → C(AddCircle (2 * P), ℂ)) (hg_cont : ContinuousOn g (Icc 0 T)) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ t ∈ Icc 0 T, ∀ z : AddCircle (2 * P),
      ‖AddCircle.circleCesaroMean M (g t) z - g t z‖ < ε := by
  intro ε hε
  have hS_comp : IsCompact (g '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hg_cont
  by_cases hne : (Icc (0 : ℝ) T).Nonempty
  · classical
    obtain ⟨T₀, hT₀_sub, hT₀_fin, hT₀_cov⟩ :=
      hS_comp.elim_finite_subcover_image
        (c := fun f : C(AddCircle (2 * P), ℂ) ↦ Metric.ball f (ε / 3))
        (fun _ _ ↦ Metric.isOpen_ball)
        (fun f hf ↦ mem_biUnion hf (Metric.mem_ball_self (by positivity)))
    have hM_each : ∀ f ∈ T₀, ∃ Nf : ℕ, ∀ M ≥ Nf,
        ‖AddCircle.circleCesaroMeanContinuousMap M f - f‖ < ε / 3 := fun f _ ↦ by
      have hlim := AddCircle.tendsto_norm_circleCesaroMeanContinuousMap_sub f
      exact eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity)))
    choose Nf hNf using fun f : T₀ ↦ hM_each f.1 f.2
    let M₀ : ℕ := hT₀_fin.toFinset.sup fun f ↦ if hf : f ∈ T₀ then Nf ⟨f, hf⟩ else 0
    refine ⟨M₀, fun M hM t ht z ↦ ?_⟩
    have hg_mem : g t ∈ g '' Icc 0 T := ⟨t, ht, rfl⟩
    obtain ⟨f, hf_mem, hdist_f⟩ := mem_iUnion₂.1 (hT₀_cov hg_mem)
    have hM_ge : Nf ⟨f, hf_mem⟩ ≤ M := by
      have hle : Nf ⟨f, hf_mem⟩ ≤ M₀ := by
        have hmem_fin : f ∈ hT₀_fin.toFinset := hT₀_fin.mem_toFinset.2 hf_mem
        have hsup := Finset.le_sup (f := fun g ↦ if hg : g ∈ T₀ then Nf ⟨g, hg⟩ else 0)
          hmem_fin
        simpa [dite_eq_left hf_mem] using hsup
      exact hle.trans hM
    have hnorm_f := hNf ⟨f, hf_mem⟩ M hM_ge
    have htri : ‖AddCircle.circleCesaroMean M (g t) z - g t z‖ ≤
        ‖AddCircle.circleCesaroMeanContinuousMap M (g t - f) z‖ +
          ‖AddCircle.circleCesaroMeanContinuousMap M f z - f z‖ +
          ‖f z - g t z‖ := by
      have hlin : AddCircle.circleCesaroMean M (g t) z - g t z =
          (AddCircle.circleCesaroMean M (g t) z - AddCircle.circleCesaroMean M f z) +
            (AddCircle.circleCesaroMean M f z - f z) + (f z - g t z) := by ring
      rw [hlin, circleCesaroMean_sub_eq, ← AddCircle.coe_circleCesaroMeanContinuousMap M f]
      calc ‖(AddCircle.circleCesaroMeanContinuousMap M (g t - f) z +
              (AddCircle.circleCesaroMeanContinuousMap M f z - f z)) + (f z - g t z)‖
          ≤ ‖AddCircle.circleCesaroMeanContinuousMap M (g t - f) z +
              (AddCircle.circleCesaroMeanContinuousMap M f z - f z)‖ + ‖f z - g t z‖ :=
            norm_add_le _ _
        _ ≤ ‖AddCircle.circleCesaroMeanContinuousMap M (g t - f) z‖ +
              ‖AddCircle.circleCesaroMeanContinuousMap M f z - f z‖ + ‖f z - g t z‖ := by
            gcongr; exact norm_add_le _ _
    have h1 : ‖AddCircle.circleCesaroMeanContinuousMap M (g t - f) z‖ ≤ ε / 3 := by
      have hc1 :=
        ContinuousMap.norm_coe_le_norm (AddCircle.circleCesaroMeanContinuousMap M (g t - f)) z
      have hc2 := AddCircle.norm_circleCesaroMeanContinuousMap_le M (g t - f)
      have hc3 : ‖g t - f‖ < ε / 3 := by simpa [dist_eq_norm] using hdist_f
      linarith
    have h2 : ‖AddCircle.circleCesaroMeanContinuousMap M f z - f z‖ < ε / 3 := by
      have hc1 := ContinuousMap.norm_coe_le_norm (AddCircle.circleCesaroMeanContinuousMap M f - f) z
      exact hc1.trans_lt hnorm_f
    have h3 : ‖f z - g t z‖ < ε / 3 := by
      have hc1 := ContinuousMap.norm_coe_le_norm (f - g t) z
      rw [norm_sub_rev] at hc1
      have hc2 : ‖g t - f‖ < ε / 3 := by simpa [dist_eq_norm] using hdist_f
      exact hc1.trans_lt hc2
    linarith
  · exact ⟨0, fun _ _ t ht _ ↦ (hne ⟨t, ht⟩).elim⟩

private lemma continuousOn_periodicLiftAddCircle_family {P T : ℝ} (hP : 0 < P)
    [Fact (0 < 2 * P)] {u : ℝ × ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t)) :
    ContinuousOn (fun t : ℝ ↦ (⟨periodicLiftAddCircle P (fun y ↦ u (y, t)),
      continuous_periodicLiftAddCircle hP (hu_cont.comp (continuous_id.prodMk continuous_const))
        (fun y ↦ hu_per y t)⟩ : C(AddCircle (2 * P), ℂ))) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hK_comp : IsCompact (Icc (-P) P ×ˢ Icc (min 0 T - 1) (max 0 T + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn u (Icc (-P) P ×ˢ Icc (min 0 T - 1) (max 0 T + 1)) :=
    hK_comp.uniformContinuousOn_of_continuous hu_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun t ht hdt ↦ ?_⟩
  have ht_sub : |t - t₀| < min 1 δ₀ := by simpa [Real.dist_eq] using hdt
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro z
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * P)) z
  have hz_eq : z = (y : AddCircle (2 * P)) := hy.symm
  have h2P : 0 < 2 * P := by linarith
  rcases (existsUnique_add_zsmul_mem_Ico h2P y (-P)).exists with ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  set y₀ : ℝ := y + (k : ℝ) * (2 * P)
  have hy₀_mem : y₀ ∈ Icc (-P) P := ⟨hk.1, by linarith [hk.2]⟩
  have hcoe : (y : AddCircle (2 * P)) = (y₀ : AddCircle (2 * P)) := by
    have heq : y₀ = y + (k : ℤ) • (2 * P) := by simp [y₀, zsmul_eq_mul]
    rw [heq, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hz_eq, hcoe]
  change ‖periodicLiftAddCircle P (fun x ↦ u (x, t)) (y₀ : AddCircle (2 * P)) -
      periodicLiftAddCircle P (fun x ↦ u (x, t₀)) (y₀ : AddCircle (2 * P))‖ < ε
  rw [periodicLiftAddCircle_coe hP (fun x ↦ hu_per x t) y₀,
    periodicLiftAddCircle_coe hP (fun x ↦ hu_per x t₀) y₀,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hp1 : (y₀, t) ∈ Icc (-P) P ×ˢ Icc (min 0 T - 1) (max 0 T + 1) :=
    ⟨hy₀_mem, ⟨by linarith [min_le_left (0 : ℝ) T, ht.1],
      by linarith [le_max_right (0 : ℝ) T, ht.2]⟩⟩
  have hp0 : (y₀, t₀) ∈ Icc (-P) P ×ˢ Icc (min 0 T - 1) (max 0 T + 1) :=
    ⟨hy₀_mem, ⟨by linarith [min_le_left (0 : ℝ) T, ht₀.1],
      by linarith [le_max_right (0 : ℝ) T, ht₀.2]⟩⟩
  have hdp : dist (y₀, t) (y₀, t₀) < δ₀ := by
    change max (dist y₀ y₀) (dist t t₀) < δ₀
    simpa [Real.dist_eq] using ht_sub.trans_le (min_le_right _ _)
  have hres := hclose (y₀, t) hp1 (y₀, t₀) hp0 hdp
  rw [Real.dist_eq] at hres
  linarith [half_lt_self hε]

/-- Uniform convergence of the regularized periodic velocity `velCont P K (M ℓ) (u ℓ)` to
`(K^P ∗ uLim) - 4 * kernelTailMass K P * uLim` on `ℝ × [0, T]` as `ℓ → ∞` at fixed `P > 0`. -/
theorem tendstoUniformlyOn_velCont_fixed_P {P T : ℝ} (hP : 0 < P) (_hT : 0 < T)
    {K : ℝ → ℝ} (hK : Integrable K volume) {M : ℕ → ℕ} (hM_pos : ∀ ℓ, 0 < M ℓ)
    (hM_tend : Tendsto M atTop atTop) {u : ℕ → ℝ × ℝ → ℝ} {uLim : ℝ × ℝ → ℝ}
    (hu_cont : ∀ ℓ, Continuous (u ℓ)) (_hu_per : ∀ ℓ x t, u ℓ (x + 2 * P, t) = u ℓ (x, t))
    (huLim_cont : Continuous uLim) (huLim_per : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t))
    (hu_unif : TendstoUniformly u uLim atTop) :
    TendstoUniformlyOn
      (fun ℓ (p : ℝ × ℝ) ↦ velCont P K (M ℓ) (u ℓ) p.1 p.2)
      (fun p : ℝ × ℝ ↦ periodicConv P
        (fun z ↦ let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
          (periodicKernel K P (z : AddCircle (2 * P))).re)
        (fun y ↦ uLim (y, p.2)) p.1 - 4 * kernelTailMass K P * uLim p)
      atTop (univ ×ˢ Icc 0 T) := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let uC : ℝ → C(AddCircle (2 * P), ℂ) := fun t ↦
    ⟨periodicLiftAddCircle P (fun y ↦ uLim (y, t)),
      continuous_periodicLiftAddCircle hP (huLim_cont.comp (continuous_id.prodMk continuous_const))
        (fun y ↦ huLim_per y t)⟩
  have huC_cont : ContinuousOn uC (Icc 0 T) :=
    continuousOn_periodicLiftAddCircle_family hP huLim_cont huLim_per
  have hk_int := integrable_periodicKernel (P := P) hK
  let convC : ℝ → C(AddCircle (2 * P), ℂ) := fun t ↦
    ⟨AddCircle.circleConv (periodicKernel K P) (uC t),
      AddCircle.continuous_circleConv_right hk_int (uC t).continuous⟩
  have hconvC_cont : ContinuousOn convC (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    let normK : ℝ := ∫ y : AddCircle (2 * P), ‖periodicKernel K P y‖ ∂AddCircle.haarAddCircle
    have hnormK_nn : 0 ≤ normK := integral_nonneg fun _ ↦ norm_nonneg _
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousOn_iff.1 huC_cont) t₀ ht₀
      (ε / (2 * (normK + 1))) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
    have hdu := hclose t ht hdt
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro z
    have hdiff : AddCircle.circleConv (periodicKernel K P) (uC t) z -
        AddCircle.circleConv (periodicKernel K P) (uC t₀) z =
        AddCircle.circleConv (periodicKernel K P) (uC t - uC t₀) z := by
      rw [AddCircle.circleConv_apply, AddCircle.circleConv_apply, AddCircle.circleConv_apply,
        ← integral_sub
          (AddCircle.integrable_circleConv_slice_of_norm_le hk_int
            (uC t).continuous.aestronglyMeasurable
            (fun w ↦ ContinuousMap.norm_coe_le_norm (uC t) w) z)
          (AddCircle.integrable_circleConv_slice_of_norm_le hk_int
            (uC t₀).continuous.aestronglyMeasurable
            (fun w ↦ ContinuousMap.norm_coe_le_norm (uC t₀) w) z)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [smul_eq_mul, ContinuousMap.coe_sub, Pi.sub_apply, mul_sub]
    change ‖AddCircle.circleConv (periodicKernel K P) (uC t) z -
        AddCircle.circleConv (periodicKernel K P) (uC t₀) z‖ < ε
    rw [hdiff]
    have hbd := AddCircle.norm_circleConv_le_of_norm_le hk_int
      (fun w ↦ ContinuousMap.norm_coe_le_norm (uC t - uC t₀) w) z
    have hlt : ‖uC t - uC t₀‖ < ε / (2 * (normK + 1)) := by rwa [← dist_eq_norm]
    have h1 : normK * ‖uC t - uC t₀‖ ≤ normK * (ε / (2 * (normK + 1))) :=
      mul_le_mul_of_nonneg_left hlt.le hnormK_nn
    have h2 : normK * (ε / (2 * (normK + 1))) < ε := by
      calc normK * (ε / (2 * (normK + 1)))
          ≤ (normK + 1) * (ε / (2 * (normK + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp [(by positivity : normK + 1 ≠ 0)]
        _ < ε := half_lt_self hε
    exact hbd.trans_lt (h1.trans_lt h2)
  let tailC : ℝ := 2 / P * kernelTailMass K P
  have htailC_nn : 0 ≤ tailC :=
    mul_nonneg (div_nonneg zero_le_two hP.le) (kernelTailMass_nonneg K P)
  let velLim : ℝ × ℝ → ℝ := fun p ↦ periodicConv P
    (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re) (fun y ↦ uLim (y, p.2)) p.1 -
    4 * kernelTailMass K P * uLim p
  have hvelLim_eq : ∀ x, ∀ t, velLim (x, t) = 2 * P *
      (convC t (x : AddCircle (2 * P)) - (tailC : ℂ) * uC t (x : AddCircle (2 * P))).re := by
    intro x t
    dsimp only [velLim, convC, tailC]
    rw [Complex.sub_re, mul_sub]
    have h1 := periodicConv_eq_two_mul_re_circleConv hP hk_int
      (w := fun y ↦ uLim (y, t))
      (huLim_cont.comp (continuous_id.prodMk continuous_const)) (fun y ↦ huLim_per y t) x
    have h2_re : 2 * P * (((2 / P * kernelTailMass K P : ℝ) : ℂ) *
        uC t (x : AddCircle (2 * P))).re = 4 * kernelTailMass K P * uLim (x, t) := by
      change 2 * P * (((2 / P * kernelTailMass K P : ℝ) : ℂ) *
          periodicLiftAddCircle P (fun y ↦ uLim (y, t)) (x : AddCircle (2 * P))).re = _
      rw [periodicLiftAddCircle_coe hP (fun y ↦ huLim_per y t) x,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hP.ne']; ring
    change periodicConv P (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re)
        (fun y ↦ uLim (y, t)) x - 4 * kernelTailMass K P * uLim (x, t) =
      2 * P * (AddCircle.circleConv (periodicKernel K P) (uC t) (x : AddCircle (2 * P))).re -
        2 * P * (((2 / P * kernelTailMass K P : ℝ) : ℂ) * uC t (x : AddCircle (2 * P))).re
    rw [h1, h2_re]
    rfl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let A : ℝ := 5 * l1NormReal K + 1
  have hA_pos : 0 < A := by linarith [l1NormReal_nonneg K]
  have h2P_pos : 0 < 2 * P := by linarith
  let δ₁ : ℝ := (ε / 4) / A
  have hδ₁ : 0 < δ₁ := div_pos (by positivity) hA_pos
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hu_unif) δ₁ hδ₁)
  let δ₂ : ℝ := (ε / 4) / (2 * P)
  have hδ₂ : 0 < δ₂ := div_pos (by positivity) h2P_pos
  obtain ⟨M₁, hM₁⟩ := tendstoUniformlyOn_circleCesaroMean_compact convC hconvC_cont δ₂ hδ₂
  let δ₃ : ℝ := (ε / 4) / (2 * P * (tailC + 1))
  have hδ₃ : 0 < δ₃ := div_pos (by positivity) (by positivity)
  obtain ⟨M₂, hM₂⟩ :=
    tendstoUniformlyOn_circleCesaroMean_compact uC huC_cont (δ₃ / 2) (half_pos hδ₃)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    (hM_tend.eventually (eventually_ge_atTop (max M₁ M₂)))
  refine eventually_atTop.2 ⟨max L₁ L₂, fun ℓ hℓ p hp ↦ ?_⟩
  have hℓ₁ : L₁ ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ₂ : L₂ ≤ ℓ := (le_max_right _ _).trans hℓ
  have hMℓ_1 : M₁ ≤ M ℓ := (le_max_left _ _).trans (hL₂ ℓ hℓ₂)
  have hMℓ_2 : M₂ ≤ M ℓ := (le_max_right _ _).trans (hL₂ ℓ hℓ₂)
  have hMℓ_22 : M₂ ≤ 2 * M ℓ := hMℓ_2.trans (by omega)
  have ht : p.2 ∈ Icc 0 T := hp.2
  have herr_u : |velCont P K (M ℓ) (u ℓ) p.1 p.2 - velCont P K (M ℓ) uLim p.1 p.2| ≤
      ε / 4 := by
    rw [velCont_def, velCont_def, periodicConv_def, periodicConv_def,
      intervalIntegral.integral_of_le (by linarith : -P ≤ P),
      intervalIntegral.integral_of_le (by linarith : -P ≤ P),
      ← setIntegral_congr_set Ico_ae_eq_Ioc,
      ← setIntegral_congr_set Ico_ae_eq_Ioc]
    have hi1 : IntegrableOn (fun y ↦ cesaroRealKernel K P (M ℓ) (p.1 - y) * u ℓ (y, p.2))
        (Ico (-P) P) volume :=
      (((continuous_cesaroRealKernel K P (M ℓ)).comp (continuous_const.sub continuous_id)).mul
        ((hu_cont ℓ).comp (continuous_id.prodMk continuous_const))).integrableOn_Icc.mono_set
        Ico_subset_Icc_self
    have hi2 : IntegrableOn (fun y ↦ cesaroRealKernel K P (M ℓ) (p.1 - y) * uLim (y, p.2))
        (Ico (-P) P) volume :=
      (((continuous_cesaroRealKernel K P (M ℓ)).comp (continuous_const.sub continuous_id)).mul
        (huLim_cont.comp (continuous_id.prodMk continuous_const))).integrableOn_Icc.mono_set
        Ico_subset_Icc_self
    rw [← integral_sub hi1 hi2]
    have hnorm_le := norm_integral_le_integral_norm
      (fun y ↦ cesaroRealKernel K P (M ℓ) (p.1 - y) * u ℓ (y, p.2) -
        cesaroRealKernel K P (M ℓ) (p.1 - y) * uLim (y, p.2)) (μ := volume.restrict (Ico (-P) P))
    rw [Real.norm_eq_abs] at hnorm_le
    have hpt : ∀ y : ℝ, ‖cesaroRealKernel K P (M ℓ) (p.1 - y) * u ℓ (y, p.2) -
        cesaroRealKernel K P (M ℓ) (p.1 - y) * uLim (y, p.2)‖ ≤
        |cesaroRealKernel K P (M ℓ) (p.1 - y)| * δ₁ := fun y ↦ by
      rw [Real.norm_eq_abs, show cesaroRealKernel K P (M ℓ) (p.1 - y) * u ℓ (y, p.2) -
        cesaroRealKernel K P (M ℓ) (p.1 - y) * uLim (y, p.2) =
        cesaroRealKernel K P (M ℓ) (p.1 - y) * (u ℓ (y, p.2) - uLim (y, p.2)) by ring, abs_mul]
      have hdu := (hL₁ ℓ hℓ₁ (y, p.2)).le
      rw [dist_comm, Real.dist_eq] at hdu
      exact mul_le_mul_of_nonneg_left hdu (abs_nonneg _)
    have hint_k : IntegrableOn (fun y ↦ |cesaroRealKernel K P (M ℓ) (p.1 - y)|)
        (Ico (-P) P) volume :=
      ((continuous_cesaroRealKernel K P (M ℓ)).comp
        (continuous_const.sub continuous_id)).abs.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hmono := setIntegral_mono_on (hi1.sub hi2).norm (hint_k.mul_const δ₁)
      measurableSet_Ico fun y _ ↦ hpt y
    rw [integral_mul_const] at hmono
    have hper_k : ∫ y in Ico (-P) P, |cesaroRealKernel K P (M ℓ) (p.1 - y)| =
        ∫ z in Ico (-P) P, |cesaroRealKernel K P (M ℓ) z| := by
      rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun z ↦ |cesaroRealKernel K P (M ℓ) z|) p.1 (a := -P) (b := P)
      rw [hsub]
      have hper_abs : Function.Periodic (fun z ↦ |cesaroRealKernel K P (M ℓ) z|) (2 * P) :=
        fun z ↦ by dsimp only; rw [cesaroRealKernel_per K hP (M ℓ) z]
      have heq := hper_abs.intervalIntegral_add_eq (p.1 - P) (-P)
      rw [show p.1 - P + 2 * P = p.1 - (-P) by ring, show -P + 2 * P = P by ring] at heq
      exact heq
    have hk_le := integral_abs_cesaroRealKernel_le hK hP (hM_pos ℓ)
    rw [hper_k] at hmono
    have hk_bound : (∫ z in Ico (-P) P, |cesaroRealKernel K P (M ℓ) z|) * δ₁ ≤ ε / 4 := by
      calc (∫ z in Ico (-P) P, |cesaroRealKernel K P (M ℓ) z|) * δ₁
          ≤ (5 * l1NormReal K) * δ₁ := mul_le_mul_of_nonneg_right hk_le hδ₁.le
        _ ≤ A * δ₁ := mul_le_mul_of_nonneg_right (by linarith : 5 * l1NormReal K ≤ A) hδ₁.le
        _ = ε / 4 := by dsimp only [δ₁]; field_simp [hA_pos.ne']
    exact hnorm_le.trans (hmono.trans hk_bound)
  have herr_fejer : |velCont P K (M ℓ) uLim p.1 p.2 - velLim p| < ε / 2 := by
    have hvc := velCont_eq_circleCesaroMean hP hK (M ℓ) huLim_cont huLim_per p.1 p.2
    have hvl := hvelLim_eq p.1 p.2
    rw [hvc, hvl, ← mul_sub, abs_mul, abs_of_pos h2P_pos, ← Complex.sub_re]
    have h1 := hM₁ (M ℓ) hMℓ_1 p.2 ht (p.1 : AddCircle (2 * P))
    have h2 : ‖AddCircle.circleCesaroMean (M ℓ) (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2))
        (p.1 : AddCircle (2 * P)) - uC p.2 (p.1 : AddCircle (2 * P))‖ < δ₃ := by
      let f2 : C(AddCircle (2 * P), ℂ) :=
        AddCircle.circleCesaroMeanContinuousMap (2 * M ℓ) (uC p.2)
      have htri : ‖AddCircle.circleCesaroMean (M ℓ) (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2))
          (p.1 : AddCircle (2 * P)) - uC p.2 (p.1 : AddCircle (2 * P))‖ ≤
          ‖AddCircle.circleCesaroMeanContinuousMap (M ℓ) (f2 - uC p.2)
            (p.1 : AddCircle (2 * P))‖ +
            ‖AddCircle.circleCesaroMean (M ℓ) (uC p.2) (p.1 : AddCircle (2 * P)) -
              uC p.2 (p.1 : AddCircle (2 * P))‖ := by
        have hlin : AddCircle.circleCesaroMean (M ℓ) f2 (p.1 : AddCircle (2 * P)) -
            uC p.2 (p.1 : AddCircle (2 * P)) =
            (AddCircle.circleCesaroMean (M ℓ) f2 (p.1 : AddCircle (2 * P)) -
              AddCircle.circleCesaroMean (M ℓ) (uC p.2) (p.1 : AddCircle (2 * P))) +
              (AddCircle.circleCesaroMean (M ℓ) (uC p.2) (p.1 : AddCircle (2 * P)) -
                uC p.2 (p.1 : AddCircle (2 * P))) := by ring
        rw [circleCesaroMean_sub_eq] at hlin
        have hlin' : AddCircle.circleCesaroMean (M ℓ)
            (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2)) (p.1 : AddCircle (2 * P)) -
            uC p.2 (p.1 : AddCircle (2 * P)) =
            AddCircle.circleCesaroMeanContinuousMap (M ℓ) (f2 - uC p.2)
              (p.1 : AddCircle (2 * P)) +
            (AddCircle.circleCesaroMean (M ℓ) (uC p.2) (p.1 : AddCircle (2 * P)) -
              uC p.2 (p.1 : AddCircle (2 * P))) := by
          simpa only [f2, AddCircle.coe_circleCesaroMeanContinuousMap] using hlin
        rw [hlin']
        exact norm_add_le _ _
      have ha : ‖AddCircle.circleCesaroMeanContinuousMap (M ℓ) (f2 - uC p.2)
          (p.1 : AddCircle (2 * P))‖ < δ₃ / 2 := by
        have hc1 := ContinuousMap.norm_coe_le_norm
          (AddCircle.circleCesaroMeanContinuousMap (M ℓ) (f2 - uC p.2))
          (p.1 : AddCircle (2 * P))
        have hc2 := AddCircle.norm_circleCesaroMeanContinuousMap_le (M ℓ) (f2 - uC p.2)
        have hnorm_lt : ‖f2 - uC p.2‖ < δ₃ / 2 := by
          rw [ContinuousMap.norm_lt_iff _ (half_pos hδ₃)]
          intro z
          simpa only [f2, ContinuousMap.coe_sub, Pi.sub_apply,
            AddCircle.coe_circleCesaroMeanContinuousMap] using hM₂ (2 * M ℓ) hMℓ_22 p.2 ht z
        linarith
      have hb : ‖AddCircle.circleCesaroMean (M ℓ) (uC p.2) (p.1 : AddCircle (2 * P)) -
          uC p.2 (p.1 : AddCircle (2 * P))‖ < δ₃ / 2 := hM₂ (M ℓ) hMℓ_2 p.2 ht _
      linarith
    have hre_bd : |((AddCircle.circleCesaroMean (M ℓ)
          (AddCircle.circleConv (periodicKernel K P) (uC p.2)) (p.1 : AddCircle (2 * P)) -
        (tailC : ℂ) * AddCircle.circleCesaroMean (M ℓ)
          (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2)) (p.1 : AddCircle (2 * P))) -
        (convC p.2 (p.1 : AddCircle (2 * P)) -
          (tailC : ℂ) * uC p.2 (p.1 : AddCircle (2 * P)))).re| < δ₂ + tailC * δ₃ := by
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      have hrearr :
          (AddCircle.circleCesaroMean (M ℓ)
              (AddCircle.circleConv (periodicKernel K P) (uC p.2)) (p.1 : AddCircle (2 * P)) -
            (tailC : ℂ) * AddCircle.circleCesaroMean (M ℓ)
              (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2)) (p.1 : AddCircle (2 * P))) -
            (convC p.2 (p.1 : AddCircle (2 * P)) -
              (tailC : ℂ) * uC p.2 (p.1 : AddCircle (2 * P))) =
          (AddCircle.circleCesaroMean (M ℓ)
              (AddCircle.circleConv (periodicKernel K P) (uC p.2)) (p.1 : AddCircle (2 * P)) -
            convC p.2 (p.1 : AddCircle (2 * P))) -
            (tailC : ℂ) * (AddCircle.circleCesaroMean (M ℓ)
              (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2)) (p.1 : AddCircle (2 * P)) -
              uC p.2 (p.1 : AddCircle (2 * P))) := by ring
      rw [hrearr]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htailC_nn]
      have h1' : ‖AddCircle.circleCesaroMean (M ℓ)
          (AddCircle.circleConv (periodicKernel K P) (uC p.2)) (p.1 : AddCircle (2 * P)) -
          convC p.2 (p.1 : AddCircle (2 * P))‖ < δ₂ := h1
      have h2' : tailC * ‖AddCircle.circleCesaroMean (M ℓ)
          (AddCircle.circleCesaroMean (2 * M ℓ) (uC p.2)) (p.1 : AddCircle (2 * P)) -
          uC p.2 (p.1 : AddCircle (2 * P))‖ ≤ tailC * δ₃ :=
        mul_le_mul_of_nonneg_left h2.le htailC_nn
      linarith
    have hmul_lt := mul_lt_mul_of_pos_left hre_bd h2P_pos
    have hcalc : 2 * P * (δ₂ + tailC * δ₃) ≤ ε / 2 := by
      have h2P2 : 2 * P * δ₂ = ε / 4 := by dsimp only [δ₂]; field_simp [h2P_pos.ne']
      have h2P3 : 2 * P * (tailC * δ₃) ≤ ε / 4 := by
        have hle1 : tailC ≤ tailC + 1 := by linarith
        calc 2 * P * (tailC * δ₃)
            ≤ 2 * P * ((tailC + 1) * δ₃) := by gcongr
          _ = ε / 4 := by
              dsimp only [δ₃]
              field_simp [h2P_pos.ne', (by positivity : tailC + 1 ≠ 0)]
      linarith
    exact hmul_lt.trans_le hcalc
  rw [dist_comm, Real.dist_eq]
  have htri := abs_sub_le (velCont P K (M ℓ) (u ℓ) p.1 p.2)
    (velCont P K (M ℓ) uLim p.1 p.2) (velLim p)
  linarith

/-! ### Step 1 (`ℓ → ∞` at Fixed `P ≥ 1`): Uniform Extraction and Periodic Limit PDE -/

/-- Convolution with `periodicKernel K P` equals the integral of `K z * w (x - z)` over
`(-P, P]`. -/
theorem periodicConv_periodicKernel_eq_Ioc {P : ℝ} (hP : 0 < P)
    {K : ℝ → ℝ} (_hK : Integrable K volume) {w : ℝ → ℝ}
    (_hw_cont : Continuous w) (hw_per : ∀ y, w (y + 2 * P) = w y) (x : ℝ) :
    periodicConv P (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re) w x =
      ∫ z in Ioc (-P) P, K z * w (x - z) := by
  rw [periodicConv_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun z : ℝ ↦ (periodicKernel K P (z : AddCircle (2 * P))).re * w (x - z)) x
    (a := -P) (b := P)
  simp only [sub_sub_cancel] at hsub
  rw [hsub]
  have hper : Function.Periodic
      (fun z : ℝ ↦ (periodicKernel K P (z : AddCircle (2 * P))).re * w (x - z)) (2 * P) := by
    intro z; dsimp only
    have hk : ((z + 2 * P : ℝ) : AddCircle (2 * P)) = (z : AddCircle (2 * P)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have hw' := hw_per (x - z - 2 * P)
    rw [show x - z - 2 * P + 2 * P = x - z by ring] at hw'
    rw [hk, show x - (z + 2 * P) = x - z - 2 * P by ring, hw']
  have heq := hper.intervalIntegral_add_eq (x - P) (-P)
  rw [show x - P + 2 * P = x - (-P) by ring, show -P + 2 * P = P by ring] at heq
  rw [heq, intervalIntegral.integral_of_le (by linarith : -P ≤ P)]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  rw [periodicKernel_coe_apply K hP hz, Complex.ofReal_re]

private lemma continuous_periodicConv_periodicKernel {P : ℝ} (hP : 0 < P)
    {K : ℝ → ℝ} (hK : Integrable K volume) {u : ℝ × ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : ∀ x t, u (x + 2 * P, t) = u (x, t))
    {α : ℝ} (hu_linf : ∀ x t, |u (x, t)| ≤ α) :
    Continuous (fun p : ℝ × ℝ ↦ periodicConv P
      (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re)
      (fun y ↦ u (y, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ periodicConv P
      (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re)
      (fun y ↦ u (y, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ ∫ z in Ioc (-P) P, K z * u (p.1 - z, p.2) := by
    ext p
    exact periodicConv_periodicKernel_eq_Ioc hP hK
      (hu_cont.comp (continuous_id.prodMk continuous_const)) (fun y ↦ hu_per y p.2) p.1
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : ℝ × ℝ) (z : ℝ) ↦ K z * u (p.1 - z, p.2))
    (bound := fun z ↦ |K z| * max α 0)
    (fun p ↦ ((hK.integrableOn (s := Ioc (-P) P)).aestronglyMeasurable.mul
      ((hu_cont.comp ((continuous_const.sub continuous_id).prodMk
        continuous_const : Continuous fun z : ℝ ↦ (p.1 - z, p.2))).aestronglyMeasurable)))
    (fun p ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hu_linf _ _).trans (le_max_left _ _)) (abs_nonneg _))
    (hK.integrableOn.abs.mul_const (max α 0))
    (Eventually.of_forall fun z ↦ continuous_const.mul
      (hu_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))

private lemma ae_nonneg_of_weak_limit_Ico' {P T : ℝ}
    {w : ℕ → ℝ × ℝ → ℝ} (hw_nn : ∀ m, ∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), 0 ≤ w m p)
    {w₀ : ℝ × ℝ → ℝ} (hw₀_int : IntegrableOn w₀ (Ico (-P) P ×ˢ Ioo 0 T) volume)
    (hw_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w k p * ψ p)
        atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * ψ p))) :
    ∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), 0 ≤ w₀ p := by
  let Ω₀ : Set (ℝ × ℝ) := Ioo (-P) P ×ˢ Ioo 0 T
  have hμ_eq : volume.restrict Ω₀ = volume.restrict (Ico (-P) P ×ˢ Ioo 0 T) := by
    dsimp only [Ω₀]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  let f : ℝ × ℝ → ℝ := Ω₀.indicator w₀
  have hf_int : Integrable f volume :=
    (hw₀_int.mono_set (prod_mono Ioo_subset_Ico_self Subset.rfl)).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)
  let U : TopologicalSpace.Opens (ℝ × ℝ) := ⊤
  let ρ : Measure U := (volume : Measure (ℝ × ℝ)).comap Subtype.val
  have hfU_loc : LocallyIntegrable (fun x : U ↦ f x.1) ρ :=
    (locallyIntegrable_comap MeasurableSet.univ).mpr hf_int.integrableOn.locallyIntegrableOn
  have hfU_nonneg : ∀ᵐ x : U ∂ρ, 0 ≤ f x.1 := by
    refine TauCeti.ae_nonneg_of_forall_integral_mul_nonneg hfU_loc fun ψ hψ_nn ↦ ?_
    let φ : ℝ × ℝ → ℝ := ψ
    have hlim := hw_test φ ψ.continuous ψ.hasCompactSupport
    have hlim_nn : 0 ≤ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * φ p := by
      refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw_nn k] with p hp
      exact mul_nonneg hp (hψ_nn p)
    have heq_sub : ∫ x : U, ψ x * f x.1 ∂ρ =
        ∫ p in (Set.univ : Set (ℝ × ℝ)), φ p * f p := by
      have h1 := integral_subtype_comap (μ := (volume : Measure (ℝ × ℝ)))
        U.isOpen.measurableSet (fun p ↦ φ p * f p)
      change ∫ x : U, ψ x * f x.1 ∂ρ = _
      rwa [show (U : Set (ℝ × ℝ)) = Set.univ from TopologicalSpace.Opens.coe_top] at h1
    have heq_f : ∫ p : ℝ × ℝ, φ p * f p = ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * φ p := by
      dsimp only [f]
      rw [show (fun p : ℝ × ℝ ↦ φ p * Ω₀.indicator w₀ p) =
          Ω₀.indicator (fun p ↦ w₀ p * φ p) from by
        ext p; by_cases hp : p ∈ Ω₀ <;> simp [hp, mul_comm]]
      rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      change ∫ p, w₀ p * φ p ∂(volume.restrict Ω₀) =
        ∫ p, w₀ p * φ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T))
      rw [hμ_eq]
    rw [heq_sub, setIntegral_univ, heq_f]
    exact hlim_nn
  have hf_nonneg : ∀ᵐ p ∂volume, 0 ≤ f p := by
    rwa [← Measure.restrict_univ (μ := volume), ae_restrict_iff_subtype MeasurableSet.univ]
  rw [← hμ_eq]
  have hf_res : ∀ᵐ p ∂(volume.restrict Ω₀), 0 ≤ f p := ae_restrict_of_ae hf_nonneg
  filter_upwards [hf_res, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp1 hp2
  simpa [f, hp2] using hp1

private lemma integrableOn_of_slicewise_l1_bound' {P T A : ℝ}
    {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)))
    (hf_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ f (x, t)) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |f (x, t)|) ≤ A) :
    IntegrableOn f (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  let μI : Measure ℝ := volume.restrict (Ico (-P) P)
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μΩ : Measure (ℝ × ℝ) := volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)
  have hμΩ : μΩ = μI.prod μT := (Measure.prod_restrict (Ico (-P) P) (Ioo 0 T)).symm
  have hmeas_prod : AEMeasurable (fun p ↦ ‖f p‖ₑ) (μI.prod μT) := by
    rw [← hμΩ]; exact hf_meas.eNorm
  have hlint_le : ∫⁻ p, ‖f p‖ₑ ∂μΩ ≤ ENNReal.ofReal T * ENNReal.ofReal A := by
    rw [hμΩ, lintegral_prod_symm _ hmeas_prod]
    have hslice_enorm : ∀ᵐ t ∂μT, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ≤ ENNReal.ofReal A := by
      filter_upwards [hf_slice] with t ⟨hint, hle⟩
      have h1 : ∫⁻ x, ‖f (x, t)‖ₑ ∂μI = ENNReal.ofReal (∫ x, |f (x, t)| ∂μI) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        simp [Real.eNorm_eq_ofReal_abs]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ t, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ∂μT
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal A ∂μT := lintegral_mono_ae hslice_enorm
      _ = ENNReal.ofReal T * ENNReal.ofReal A := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  exact ⟨hf_meas, hlint_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

private lemma tendsto_integral_uniform_mul' {P T : ℝ} (hP : 0 < P) (hT : 0 < T)
    {uSeq : ℕ → ℝ × ℝ → ℝ} {uLim g : ℝ × ℝ → ℝ}
    (hu_unif : TendstoUniformly uSeq uLim atTop)
    (hu_cont : ∀ k, Continuous (uSeq k)) (hg_cont : Continuous g) :
    Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uSeq k p * g p) atTop
      (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uLim p * g p)) := by
  let Ω : Set (ℝ × ℝ) := Ico (-P) P ×ˢ Ioo 0 T
  let K : Set (ℝ × ℝ) := Icc (-P) P ×ˢ Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  set B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hvol_real : volume.real Ω = 2 * P * T := by
    rw [show Ω = Ico (-P) P ×ˢ Ioo 0 T from rfl, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero,
      show P - -P = 2 * P by ring, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.toReal_ofReal (by positivity)]
  have huLim_cont : Continuous uLim :=
    hu_unif.continuous ((Eventually.of_forall (f := atTop) hu_cont).frequently)
  have hΩ_sub : Ω ⊆ K := prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self
  have hint_lim : IntegrableOn (fun p ↦ uLim p * g p) Ω volume :=
    ((huLim_cont.mul hg_cont).continuousOn.integrableOn_compact hK_comp).mono_set hΩ_sub
  have hint_seq : ∀ k, IntegrableOn (fun p ↦ uSeq k p * g p) Ω volume := fun k ↦
    (((hu_cont k).mul hg_cont).continuousOn.integrableOn_compact hK_comp).mono_set hΩ_sub
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := max ((2 * P * T) * B₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((Metric.tendstoUniformly_iff.1 hu_unif) (ε / (2 * M)) (div_pos hε (by linarith)))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_seq k) hint_lim]
  have hle : |∫ p in Ω, (uSeq k p * g p - uLim p * g p)| ≤
      (2 * P * T) * (B₀ * (ε / (2 * M))) := by
    have hnorm := norm_integral_le_integral_norm (fun p ↦ uSeq k p * g p - uLim p * g p)
      (μ := volume.restrict Ω)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hpt : ∀ p ∈ Ω, ‖uSeq k p * g p - uLim p * g p‖ ≤ B₀ * (ε / (2 * M)) := fun p hp ↦ by
      rw [Real.norm_eq_abs, show uSeq k p * g p - uLim p * g p = (uSeq k p - uLim p) * g p by ring,
        abs_mul, mul_comm]
      have hg_bd : |g p| ≤ B₀ := (hB p (hΩ_sub hp)).trans (le_max_left B 0)
      have hdu : |uSeq k p - uLim p| ≤ ε / (2 * M) := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hK₀ k hk p).le
      exact mul_le_mul hg_bd hdu (abs_nonneg _) hB₀_nn
    have hmono := setIntegral_mono_on ((hint_seq k).sub hint_lim).norm
      (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (measurableSet_Ico.prod measurableSet_Ioo) hpt
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, hvol_real]
  have hM_ge : 2 * P * T * B₀ ≤ M := le_max_left _ _
  calc |∫ p in Ω, (uSeq k p * g p - uLim p * g p)|
      ≤ (2 * P * T * B₀) * (ε / (2 * M)) := by linarith
    _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hM_ge (div_pos hε (by linarith)).le
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

private lemma continuous_deriv_fst_comp' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd_comp' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma periodic_test_cutoff_eq' {P T : ℝ}
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) :
    let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (P + 1 - |x|))
    let ψc : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p
    Continuous ψc ∧ HasCompactSupport ψc ∧
      ∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T, ψc p = ψ p := by
  rcases hψ_supp with ⟨δ, hδ0, hδT, hψ0⟩
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (P + 1 - |x|))
  let ψc : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  refine ⟨(hχ_cont.comp continuous_fst).mul hψ_cont, ?_, fun p hp ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-(P + 1)) (P + 1) ×ˢ Icc 0 T)) ?_
    rintro ⟨x, t⟩ hne
    rw [Function.mem_support] at hne
    have hχ_ne : χ x ≠ 0 := fun h0 ↦ hne (by change χ x * ψ (x, t) = 0; rw [h0, zero_mul])
    have hψ_ne : ψ (x, t) ≠ 0 := fun h0 ↦ hne (by change χ x * ψ (x, t) = 0; rw [h0, mul_zero])
    have hx_abs : |x| ≤ P + 1 := by
      by_contra hgt
      have hgt' : P + 1 < |x| := not_le.1 hgt
      apply hχ_ne
      simp only [χ, min_eq_right (by linarith : P + 1 - |x| ≤ 1),
        max_eq_left (by linarith : P + 1 - |x| ≤ 0)]
    have ht_mem : t ∈ Icc δ (T - δ) := by
      by_contra hnot
      exact hψ_ne (hψ0 x t hnot)
    exact ⟨abs_le.1 hx_abs, ⟨hδ0.le.trans ht_mem.1, ht_mem.2.trans (by linarith)⟩⟩
  · have hx_abs : |p.1| ≤ P := abs_le.2 ⟨hp.1.1, hp.1.2.le⟩
    have hχ_one : χ p.1 = 1 := by
      simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ P + 1 - |p.1|),
        max_eq_right zero_le_one]
    change χ p.1 * ψ p = ψ p
    rw [hχ_one, one_mul]

/-- **Step 1 of Appendix B** (`ℓ → ∞` at fixed `P > 0`): extracts a subsequence `ψ` along which
`u (ψ j) → uP` uniformly on `ℝ × ℝ`, `ux (ψ j) → uxP` weakly in `L¹(Ico (-P) P ×ˢ Ioo 0 T)`
with `P`-independent slicewise `L¹ + entropyF` bound `llogLGradEntropySumBound dxBound`, and
`(uP, uxP)` solves the limiting periodic nonlocal PDE (`main.tex` lines 1445–1493). -/
theorem periodic_fejer_limit_step
    {P LP T α dxBound dtBound cBound : ℝ} (hP : 0 < P) (hT : 0 < T)
    (hLP : 0 ≤ LP) (hdx_nn : 0 ≤ dxBound) (hc_nn : 0 ≤ cBound)
    {K u₀ : ℝ → ℝ} (hK : IsKernelH2 K) {M : ℕ → ℕ} (hM_pos : ∀ ℓ, 0 < M ℓ)
    (hM_tend : Tendsto M atTop atTop) {u ux ut : ℕ → ℝ × ℝ → ℝ}
    (hreg : ∀ ℓ, IsPeriodicLimitRegularity P LP T α dxBound dtBound cBound u₀ (u ℓ) (ux ℓ) (ut ℓ))
    (hpde : ∀ ℓ, IsDistributionalPeriodicSolution P LP T (M ℓ) K u₀ (u ℓ) (ux ℓ)) :
    ∃ (ψ : ℕ → ℕ) (uP uxP : ℝ × ℝ → ℝ),
      StrictMono ψ ∧
      Continuous uP ∧
      (∀ x t, uP (x + 2 * P, t) = uP (x, t)) ∧
      (∀ x t, uP (x, t) = uP (x, min (max t 0) T)) ∧
      (∀ x, uP (x, 0) = u₀ x) ∧
      (∀ x t, |uP (x, t)| ≤ α) ∧
      (∀ t, Monotone (fun x ↦ uP (x, t) + LP * x)) ∧
      (∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
        |uP (x₂, t₂) - uP (x₁, t₁)| ≤
          6 * cBound * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) ∧
      TendstoUniformly (fun j p ↦ u (ψ j) p) uP atTop ∧
      (∀ x t, uxP (x + 2 * P, t) = uxP (x, t)) ∧
      AEStronglyMeasurable uxP (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)) ∧
      IntegrableOn uxP (Ico (-P) P ×ˢ Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), 0 ≤ uxP p + LP) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        IntegrableOn (fun x ↦ uxP (x, t)) (Ico (-P) P) volume ∧
        IntegrableOn (fun x ↦ entropyF |uxP (x, t)|) (Ico (-P) P) volume ∧
        (∫ x in Ico (-P) P, |uxP (x, t)|) + (∫ x in Ico (-P) P, entropyF |uxP (x, t)|) ≤
          llogLGradEntropySumBound dxBound) ∧
      (∀ ψt : ℝ × ℝ → ℝ, Continuous ψt → HasCompactSupport ψt →
        Tendsto (fun j ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, ux (ψ j) p * ψt p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxP p * ψt p))) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
        (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
        ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uP p * deriv (fun x ↦ φ (x, p.2)) p.1 =
          - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxP p * φ p) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
        (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
        - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uP p * deriv (fun t ↦ φ (p.1, t)) p.2 =
          ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
            (periodicConv P (fun z ↦ let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
              (periodicKernel K P (z : AddCircle (2 * P))).re)
              (fun y ↦ uP (y, p.2)) p.1 - 4 * kernelTailMass K P * uP p) *
            (uxP p + LP) * φ p) := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let Ω : Set (ℝ × ℝ) := Ico (-P) P ×ˢ Ioo 0 T
  obtain ⟨ψ₁, g₀, hψ₁, _, hunif_K⟩ := exists_subseq_tendstoUniformly_Icc_box (R := P) (T := T)
    (α := α) hc_nn (fun ℓ ↦ (hreg ℓ).cont)
    (fun ℓ p _ ↦ (hreg ℓ).u_linf p.1 p.2)
    (fun ℓ p₁ p₂ hp₁ hp₂ ↦ (hreg ℓ).modulus_signed hp₁.2 hp₂.2)
  let clampT : ℝ → ℝ := fun t ↦ min (max t 0) T
  let proj : ℝ × ℝ → ℝ × ℝ := fun p ↦ (wrapPeriodic P p.1, clampT p.2)
  let uP : ℝ × ℝ → ℝ := fun p ↦ g₀ (proj p)
  have hproj_mem : ∀ p : ℝ × ℝ, proj p ∈ Icc (-P) P ×ˢ Icc 0 T := fun p ↦
    ⟨⟨(wrapPeriodic_mem_Ico hP p.1).1, (wrapPeriodic_mem_Ico hP p.1).2.le⟩,
      ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩⟩
  have hu_proj : ∀ ℓ p, u ℓ p = u ℓ (proj p) := fun ℓ p ↦ by
    dsimp only [proj, clampT]
    rw [(hreg ℓ).clamp]
    exact (periodic_comp_wrapPeriodic (P := P) (f := fun x ↦ u ℓ (x, min (max p.2 0) T))
      (fun x ↦ (hreg ℓ).per x (min (max p.2 0) T)) p.1).symm
  have hunif₁ : TendstoUniformly (fun j p ↦ u (ψ₁ j) p) uP atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif_K) ε hε)
    refine eventually_atTop.2 ⟨K₀, fun j hj p ↦ ?_⟩
    rw [hu_proj (ψ₁ j) p]
    exact hK₀ j hj (proj p) (hproj_mem p)
  have huP_cont : Continuous uP :=
    hunif₁.continuous ((Eventually.of_forall (f := atTop) fun j ↦ (hreg (ψ₁ j)).cont).frequently)
  have huP_per : ∀ x t, uP (x + 2 * P, t) = uP (x, t) := fun x t ↦ by
    dsimp only [uP, proj]; rw [wrapPeriodic_per hP x]
  have huP_clamp : ∀ x t, uP (x, t) = uP (x, min (max t 0) T) := fun x t ↦ by
    dsimp only [uP, proj, clampT]
    rw [max_eq_left (le_min (le_max_right t 0) hT.le), min_eq_left (min_le_right _ _)]
  let Ax : ℝ := llogLGradEntropySumBound dxBound
  have hAx_nn : 0 ≤ Ax := llogLGradEntropySumBound_nonneg hdx_nn
  have hux_slice : ∀ j, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ ux (ψ₁ j) (x, t)) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |ux (ψ₁ j) (x, t)|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |ux (ψ₁ j) (x, t)|) +
        (∫ x in Ico (-P) P, entropyF |ux (ψ₁ j) (x, t)|) ≤ Ax := fun j ↦ by
    filter_upwards [(hreg (ψ₁ j)).grad_llogL] with t ⟨hmem, _, hnorm, _⟩
    exact integral_abs_add_entropyF_le_of_llogLNorm hmem hdx_nn hnorm
  obtain ⟨ψ₂, ux₀, hψ₂, hux₀_meas, hux₀_slice, hux₀_test⟩ :=
    exists_subseq_weak_l1_compactness measurableSet_Ico hT hAx_nn
      (fun j ↦ (hreg (ψ₁ j)).ux_meas) hux_slice
  let ψ : ℕ → ℕ := fun j ↦ ψ₁ (ψ₂ j)
  have hψ : StrictMono ψ := hψ₁.comp hψ₂
  let uxP : ℝ × ℝ → ℝ := fun p ↦ ux₀ (wrapPeriodic P p.1, p.2)
  have hunif : TendstoUniformly (fun j p ↦ u (ψ j) p) uP atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif₁) ε hε)
    exact eventually_atTop.2 ⟨K₀, fun j hj p ↦ hK₀ (ψ₂ j) (hj.trans (hψ₂.id_le j)) p⟩
  have huP_init : ∀ x, uP (x, 0) = u₀ x := fun x ↦ by
    have ht1 := hunif.tendsto_at (x, 0)
    have ht2 : Tendsto (fun j ↦ u (ψ j) (x, 0)) atTop (𝓝 (u₀ x)) := by
      simp_rw [(hreg _).init x]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have huP_linf : ∀ x t, |uP (x, t)| ≤ α := fun x t ↦
    le_of_tendsto (hunif.tendsto_at (x, t)).abs
      (Eventually.of_forall fun j ↦ (hreg (ψ j)).u_linf x t)
  have huP_mono : ∀ t, Monotone (fun x ↦ uP (x, t) + LP * x) := fun t x₁ x₂ h12 ↦
    le_of_tendsto_of_tendsto'
      ((hunif.tendsto_at (x₁, t)).add tendsto_const_nhds)
      ((hunif.tendsto_at (x₂, t)).add tendsto_const_nhds)
      fun j ↦ (hreg (ψ j)).ramp_mono t h12
  have huP_mod : ∀ {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |uP (x₂, t₂) - uP (x₁, t₁)| ≤
        6 * cBound * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) := fun ht₁ ht₂ ↦
    le_of_tendsto (((hunif.tendsto_at _).sub (hunif.tendsto_at _)).abs)
      (Eventually.of_forall fun j ↦ (hreg (ψ j)).modulus_signed ht₁ ht₂)
  have huxP_eq_on : ∀ p ∈ Ω, uxP p = ux₀ p := fun p hp ↦ by
    dsimp only [uxP]; rw [wrapPeriodic_eq_self hP hp.1]
  have huxP_per : ∀ x t, uxP (x + 2 * P, t) = uxP (x, t) := fun x t ↦ by
    dsimp only [uxP]; rw [wrapPeriodic_per hP x]
  have huxP_meas : AEStronglyMeasurable uxP (volume.restrict Ω) :=
    hux₀_meas.congr ((ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)).mono
      fun p hp ↦ (huxP_eq_on p hp).symm)
  have hux₀_int : IntegrableOn ux₀ Ω volume :=
    integrableOn_of_slicewise_l1_bound' hux₀_meas (by
      filter_upwards [hux₀_slice] with t ht
      exact ⟨ht.1, (le_add_of_nonneg_right
        (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans ht.2.2⟩)
  have huxP_int : IntegrableOn uxP Ω volume :=
    hux₀_int.congr_fun (fun p hp ↦ (huxP_eq_on p hp).symm)
      (measurableSet_Ico.prod measurableSet_Ioo)
  have huxP_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ uxP (x, t)) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |uxP (x, t)|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |uxP (x, t)|) + (∫ x in Ico (-P) P, entropyF |uxP (x, t)|) ≤ Ax := by
    filter_upwards [hux₀_slice] with t ht
    have heq_t : EqOn (fun x ↦ uxP (x, t)) (fun x ↦ ux₀ (x, t)) (Ico (-P) P) := fun x hx ↦ by
      dsimp only [uxP]; rw [wrapPeriodic_eq_self hP hx]
    have heq_ent : EqOn (fun x ↦ entropyF |uxP (x, t)|) (fun x ↦ entropyF |ux₀ (x, t)|)
        (Ico (-P) P) := fun x hx ↦ congrArg (fun r ↦ entropyF |r|) (heq_t hx)
    refine ⟨ht.1.congr_fun (fun x hx ↦ (heq_t hx).symm) measurableSet_Ico,
      ht.2.1.congr_fun (fun x hx ↦ (heq_ent hx).symm) measurableSet_Ico, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ico fun x hx ↦ congrArg abs (heq_t hx),
      setIntegral_congr_fun measurableSet_Ico heq_ent]
    exact ht.2.2
  have hux_test : ∀ ψt : ℝ × ℝ → ℝ, Continuous ψt → HasCompactSupport ψt →
      Tendsto (fun j ↦ ∫ p in Ω, ux (ψ j) p * ψt p)
        atTop (𝓝 (∫ p in Ω, uxP p * ψt p)) := fun ψt hψc hψs ↦ by
    have hlim := hux₀_test ψt hψc hψs
    have hrhs : ∫ p in Ω, ux₀ p * ψt p = ∫ p in Ω, uxP p * ψt p :=
      setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ by
        rw [huxP_eq_on p hp]
    exact hrhs ▸ hlim
  have huxP_nn : ∀ᵐ p ∂(volume.restrict Ω), 0 ≤ uxP p + LP := by
    have hLP_int : IntegrableOn (fun _ : ℝ × ℝ ↦ LP) Ω volume := integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hae_w0 := ae_nonneg_of_weak_limit_Ico' (P := P) (T := T)
      (w := fun j p ↦ ux (ψ j) p + LP) (fun j ↦ (hreg (ψ j)).ux_add_LP_ae_nonneg)
      (hux₀_int.add hLP_int) (fun ψt hψc hψs ↦ by
        have hbase := hux₀_test ψt hψc hψs
        have hψLP : IntegrableOn (fun p : ℝ × ℝ ↦ LP * ψt p) Ω volume :=
          ((continuous_const.mul hψc).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-P) P ×ˢ Icc 0 T))).mono_set
            (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
        have hadd := hbase.add_const (∫ p in Ω, LP * ψt p)
        have hlim_rhs : (∫ p in Ω, ux₀ p * ψt p) + ∫ p in Ω, LP * ψt p =
            ∫ p in Ω, (ux₀ p + LP) * ψt p := by
          obtain ⟨Bψ, hBψ⟩ := hψs.exists_bound_of_continuous hψc
          have hint1 : IntegrableOn (fun p ↦ ux₀ p * ψt p) Ω volume := by
            refine (hux₀_int.norm.mul_const (max Bψ 0)).mono'
              (hux₀_meas.mul hψc.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hBψ p).trans (le_max_left _ _)) (abs_nonneg _)
          rw [← integral_add hint1 hψLP]
          exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by
            ring
        rw [hlim_rhs] at hadd
        refine hadd.congr' (Eventually.of_forall fun j ↦ ?_)
        obtain ⟨Bψ, hBψ⟩ := hψs.exists_bound_of_continuous hψc
        have hint_j : IntegrableOn (fun p ↦ ux (ψ j) p * ψt p) Ω volume := by
          refine ((hreg (ψ j)).ux_int.norm.mul_const (max Bψ 0)).mono'
            ((hreg (ψ j)).ux_meas.mul hψc.aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hBψ p).trans (le_max_left _ _)) (abs_nonneg _)
        rw [← integral_add hint_j hψLP]
        exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by
          ring)
    filter_upwards [hae_w0, ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with
      p hp1 hp2
    rw [huxP_eq_on p hp2]; exact hp1
  have hwd_x : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
      ∫ p in Ω, uP p * deriv (fun x ↦ φ (x, p.2)) p.1 = - ∫ p in Ω, uxP p * φ p := by
    intro φ hφ hφ_per hφ_supp
    have hlhs := tendsto_integral_uniform_mul' hP hT hunif (fun j ↦ (hreg (ψ j)).cont)
      (continuous_deriv_fst_comp' (hφ.of_le (by simp)))
    obtain ⟨hφc_cont, hφc_supp, hφc_eq⟩ := periodic_test_cutoff_eq' hφ.continuous hφ_supp
    have hrhs := (hux_test _ hφc_cont hφc_supp).neg
    have hrhs' : Tendsto (fun j ↦ - ∫ p in Ω, ux (ψ j) p * φ p) atTop
        (𝓝 (- ∫ p in Ω, uxP p * φ p)) := by
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
        congrArg (uxP p * ·) (hφc_eq p hp)] at hrhs
      refine hrhs.congr' (Eventually.of_forall fun j ↦ ?_)
      congr 1
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
        congrArg (_ * ·) (hφc_eq p hp)
    exact tendsto_nhds_unique hlhs (hrhs'.congr fun j ↦ ((hpde (ψ j)).weakDeriv_x φ hφ hφ_per
      hφ_supp).symm)
  let velLim : ℝ × ℝ → ℝ := fun p ↦ periodicConv P
    (fun z ↦ (periodicKernel K P (z : AddCircle (2 * P))).re) (fun y ↦ uP (y, p.2)) p.1 -
    4 * kernelTailMass K P * uP p
  have hvelLim_cont : Continuous velLim :=
    (continuous_periodicConv_periodicKernel hP hK.integrable huP_cont huP_per huP_linf).sub
      (continuous_const.mul huP_cont)
  have hvel_unif := tendstoUniformlyOn_velCont_fixed_P hP hT hK.integrable
    (fun j ↦ hM_pos (ψ j)) (hM_tend.comp hψ.tendsto_atTop)
    (fun j ↦ (hreg (ψ j)).cont) (fun j x t ↦ (hreg (ψ j)).per x t) huP_cont huP_per hunif
  have hpde_lim : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x t, φ (x + 2 * P, t) = φ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → φ (x, t) = 0) →
      - ∫ p in Ω, uP p * deriv (fun t ↦ φ (p.1, t)) p.2 =
        ∫ p in Ω, velLim p * (uxP p + LP) * φ p := by
    intro φ hφ hφ_per hφ_supp
    have hlhs := (tendsto_integral_uniform_mul' hP hT hunif (fun j ↦ (hreg (ψ j)).cont)
      (continuous_deriv_snd_comp' (hφ.of_le (by simp)))).neg
    obtain ⟨hφc_cont, hφc_supp, hφc_eq⟩ := periodic_test_cutoff_eq' hφ.continuous hφ_supp
    let φc : ℝ × ℝ → ℝ := fun p ↦ max 0 (min 1 (P + 1 - |p.1|)) * φ p
    have hweak_g :
        Tendsto (fun j ↦ ∫ p in Ω, ux (ψ j) p * (velLim p * φc p)) atTop
          (𝓝 (∫ p in Ω, uxP p * (velLim p * φc p))) :=
      hux_test (fun p ↦ velLim p * φc p) (hvelLim_cont.mul hφc_cont) hφc_supp.mul_left
    have hKbox : IsCompact (Icc (-P) P ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
    have hΩ_sub : Ω ⊆ Icc (-P) P ×ˢ Icc 0 T := prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self
    have hΩ_ne_top : volume Ω ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hLP_int : IntegrableOn (fun p : ℝ × ℝ ↦ LP * (velLim p * φ p)) Ω volume :=
      ((continuous_const.mul (hvelLim_cont.mul hφ.continuous)).continuousOn.integrableOn_compact
        hKbox).mono_set hΩ_sub
    obtain ⟨Bv, hBv⟩ := hKbox.exists_bound_of_continuousOn
      (hvelLim_cont.mul hφ.continuous).continuousOn
    have hux_vel_int : ∀ {w : ℝ × ℝ → ℝ}, IntegrableOn w Ω volume →
        IntegrableOn (fun p ↦ w p * (velLim p * φ p)) Ω volume := fun {w} hw ↦ by
      refine (hw.norm.mul_const (max Bv 0)).mono'
        (hw.aestronglyMeasurable.mul (hvelLim_cont.mul hφ.continuous).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hbd : |velLim p * φ p| ≤ max Bv 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBv p (hΩ_sub hp))).trans (le_max_left Bv 0)
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    have hweak_ux : Tendsto (fun j ↦ ∫ p in Ω, ux (ψ j) p * (velLim p * φ p))
        atTop (𝓝 (∫ p in Ω, uxP p * (velLim p * φ p))) := by
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
        congrArg (fun z ↦ uxP p * (velLim p * z)) (hφc_eq p hp)] at hweak_g
      refine hweak_g.congr' (Eventually.of_forall fun j ↦ ?_)
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
        congrArg (fun z ↦ ux (ψ j) p * (velLim p * z)) (hφc_eq p hp)
    have hweak_rhs : Tendsto (fun j ↦ ∫ p in Ω, velLim p * (ux (ψ j) p + LP) * φ p) atTop
        (𝓝 (∫ p in Ω, velLim p * (uxP p + LP) * φ p)) := by
      have hadd := hweak_ux.add_const (∫ p in Ω, LP * (velLim p * φ p))
      have hrhs_eq : (∫ p in Ω, uxP p * (velLim p * φ p)) + ∫ p in Ω, LP * (velLim p * φ p) =
          ∫ p in Ω, velLim p * (uxP p + LP) * φ p := by
        rw [← integral_add (hux_vel_int huxP_int) hLP_int]
        exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by
          ring
      rw [hrhs_eq] at hadd
      refine hadd.congr' (Eventually.of_forall fun j ↦ ?_)
      rw [← integral_add (hux_vel_int (hreg (ψ j)).ux_int) hLP_int]
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by
        ring
    have hvol_real : volume.real Ω = 2 * P * T := by
      rw [show Ω = Ico (-P) P ×ˢ Ioo 0 T from rfl, measureReal_def, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero,
        show P - -P = 2 * P by ring, ← ENNReal.ofReal_mul (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
    have hL1_bound : ∀ j, ∫ p in Ω, |ux (ψ j) p + LP| ≤ T * Ax + 2 * P * T * LP := fun j ↦ by
      let μI : Measure ℝ := volume.restrict (Ico (-P) P)
      let μT : Measure ℝ := volume.restrict (Ioo 0 T)
      let μΩ : Measure (ℝ × ℝ) := volume.restrict Ω
      have hμΩ : μΩ = μI.prod μT := (Measure.prod_restrict (Ico (-P) P) (Ioo 0 T)).symm
      have hmeas_prod : AEMeasurable (fun p ↦ ‖ux (ψ j) p‖ₑ) (μI.prod μT) := by
        rw [← hμΩ]; exact (hreg (ψ j)).ux_meas.eNorm
      have hlint_le : ∫⁻ p, ‖ux (ψ j) p‖ₑ ∂μΩ ≤ ENNReal.ofReal T * ENNReal.ofReal Ax := by
        rw [hμΩ, lintegral_prod_symm _ hmeas_prod]
        have hslice_e : ∀ᵐ t ∂μT, ∫⁻ x, ‖ux (ψ j) (x, t)‖ₑ ∂μI ≤ ENNReal.ofReal Ax := by
          filter_upwards [hux_slice (ψ₂ j)] with t ⟨hint, _, hsum⟩
          have hint' : IntegrableOn (fun x ↦ ux (ψ j) (x, t)) (Ico (-P) P) volume := hint
          have hsum' : (∫ x in Ico (-P) P, |ux (ψ j) (x, t)|) +
              (∫ x in Ico (-P) P, entropyF |ux (ψ j) (x, t)|) ≤ Ax := hsum
          have hle : ∫ x, |ux (ψ j) (x, t)| ∂μI ≤ Ax :=
            (le_add_of_nonneg_right
              (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans hsum'
          have h1 : ∫⁻ x, ‖ux (ψ j) (x, t)‖ₑ ∂μI =
              ENNReal.ofReal (∫ x, |ux (ψ j) (x, t)| ∂μI) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint'.abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)]
            exact lintegral_congr fun x ↦ by simp [Real.eNorm_eq_ofReal_abs]
          rw [h1]
          exact ENNReal.ofReal_le_ofReal hle
        calc ∫⁻ t, ∫⁻ x, ‖ux (ψ j) (x, t)‖ₑ ∂μI ∂μT
            ≤ ∫⁻ _ : ℝ, ENNReal.ofReal Ax ∂μT := lintegral_mono_ae hslice_e
          _ = ENNReal.ofReal T * ENNReal.ofReal Ax := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
      have hofReal_ux : ENNReal.ofReal (∫ p in Ω, |ux (ψ j) p|) =
          ∫⁻ p, ‖ux (ψ j) p‖ₑ ∂μΩ := by
        rw [ofReal_integral_eq_lintegral_ofReal (hreg (ψ j)).ux_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun p ↦ by simp [Real.eNorm_eq_ofReal_abs]
      have hux_l1 : ∫ p in Ω, |ux (ψ j) p| ≤ T * Ax := by
        refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hAx_nn)).1 ?_
        rw [hofReal_ux, ENNReal.ofReal_mul hT.le]
        exact hlint_le
      have hLP_c : IntegrableOn (fun _ : ℝ × ℝ ↦ LP) Ω volume := integrableOn_const hΩ_ne_top
      have htri : ∫ p in Ω, |ux (ψ j) p + LP| ≤ ∫ p in Ω, (|ux (ψ j) p| + |LP|) :=
        setIntegral_mono ((hreg (ψ j)).ux_int.add hLP_c).abs
          ((hreg (ψ j)).ux_int.abs.add hLP_c.abs) fun p ↦ abs_add_le (ux (ψ j) p) LP
      have hadd_eq : ∫ p in Ω, (|ux (ψ j) p| + |LP|) =
          (∫ p in Ω, |ux (ψ j) p|) + ∫ p in Ω, |LP| :=
        integral_add (hreg (ψ j)).ux_int.abs hLP_c.abs
      rw [hadd_eq, setIntegral_const, smul_eq_mul, hvol_real, abs_of_nonneg hLP] at htri
      linarith
    obtain ⟨Bφ, hBφ⟩ := hKbox.exists_bound_of_continuousOn hφ.continuous.continuousOn
    set Bφ₀ : ℝ := max Bφ 0
    have hBφ₀_nn : 0 ≤ Bφ₀ := le_max_right Bφ 0
    let G : ℝ := max (Bφ₀ * (T * Ax + 2 * P * T * LP)) 1
    have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hvel_err : Tendsto (fun j ↦ ∫ p in Ω,
        (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
          (ux (ψ j) p + LP) * φ p)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 hvel_unif) (ε / (2 * G)) (div_pos hε (by positivity)))
      refine ⟨L₀, fun j hj ↦ ?_⟩
      rw [Real.dist_0_eq_abs]
      have hLP_c : IntegrableOn (fun _ : ℝ × ℝ ↦ LP) Ω volume := integrableOn_const hΩ_ne_top
      have hw_int : IntegrableOn (fun p ↦ ux (ψ j) p + LP) Ω volume :=
        (hreg (ψ j)).ux_int.add hLP_c
      have hvc_cont : Continuous (fun p : ℝ × ℝ ↦
          (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) * φ p) :=
        ((continuous_velCont hP K (M (ψ j)) (hreg (ψ j)).cont).sub hvelLim_cont).mul
          hφ.continuous
      have hmeas_err : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) * (ux (ψ j) p + LP) * φ p)
          (volume.restrict Ω) := by
        have hrew : (fun p : ℝ × ℝ ↦
              (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
                (ux (ψ j) p + LP) * φ p) =
            fun p ↦ ((velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) * φ p) *
              (ux (ψ j) p + LP) := by ext p; ring
        rw [hrew]
        exact hvc_cont.aestronglyMeasurable.mul hw_int.aestronglyMeasurable
      have hpt_bd : ∀ᵐ p ∂(volume.restrict Ω),
          ‖(velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
            (ux (ψ j) p + LP) * φ p‖ ≤
            (ε / (2 * G) * Bφ₀) * |ux (ψ j) p + LP| := by
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
        have hv_d := hL₀ j hj p ⟨mem_univ p.1, Ioo_subset_Icc_self hp.2⟩
        rw [dist_comm, Real.dist_eq] at hv_d
        have hφ_bd : |φ p| ≤ Bφ₀ :=
          ((Real.norm_eq_abs _).symm.trans_le (hBφ p (hΩ_sub hp))).trans (le_max_left Bφ 0)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p| * |ux (ψ j) p + LP| * |φ p|
            = (|velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p| * |φ p|) *
                |ux (ψ j) p + LP| := by ring
          _ ≤ (ε / (2 * G) * Bφ₀) * |ux (ψ j) p + LP| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hv_d.le hφ_bd (abs_nonneg _) (div_pos hε (by positivity)).le)
                (abs_nonneg _)
      have hint_dom : IntegrableOn (fun p ↦ (ε / (2 * G) * Bφ₀) * |ux (ψ j) p + LP|) Ω volume :=
        hw_int.abs.const_mul _
      have hint_err : IntegrableOn (fun p ↦
          (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
            (ux (ψ j) p + LP) * φ p)
          Ω volume :=
        hint_dom.mono' hmeas_err hpt_bd
      have hnorm := norm_integral_le_integral_norm (μ := volume.restrict Ω)
        (fun p ↦ (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
          (ux (ψ j) p + LP) * φ p)
      rw [Real.norm_eq_abs] at hnorm
      have hint_le := integral_mono_ae hint_err.norm hint_dom hpt_bd
      rw [integral_const_mul] at hint_le
      have hL1 := hL1_bound j
      have hprod_le : (ε / (2 * G) * Bφ₀) * ∫ p in Ω, |ux (ψ j) p + LP| ≤
          (ε / (2 * G)) * (Bφ₀ * (T * Ax + 2 * P * T * LP)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hL1 hBφ₀_nn) (div_pos hε (by positivity)).le
      have hG_ge : Bφ₀ * (T * Ax + 2 * P * T * LP) ≤ G := le_max_left _ _
      calc |∫ p in Ω, (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
              (ux (ψ j) p + LP) * φ p|
          ≤ (ε / (2 * G)) * (Bφ₀ * (T * Ax + 2 * P * T * LP)) :=
            hnorm.trans (hint_le.trans hprod_le)
        _ ≤ (ε / (2 * G)) * G := mul_le_mul_of_nonneg_left hG_ge (div_pos hε (by positivity)).le
        _ = ε / 2 := by field_simp [hG_pos.ne']
        _ < ε := half_lt_self hε
    have hrhs_lim : Tendsto (fun j ↦ ∫ p in Ω,
        velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 * (ux (ψ j) p + LP) * φ p)
        atTop (𝓝 (∫ p in Ω, velLim p * (uxP p + LP) * φ p)) := by
      have hadd := hvel_err.add hweak_rhs
      rw [zero_add] at hadd
      refine hadd.congr' (Eventually.of_forall fun j ↦ ?_)
      have hLP_c : IntegrableOn (fun _ : ℝ × ℝ ↦ LP) Ω volume := integrableOn_const hΩ_ne_top
      have hw_int : IntegrableOn (fun p ↦ ux (ψ j) p + LP) Ω volume :=
        (hreg (ψ j)).ux_int.add hLP_c
      have hvc_cont : Continuous (fun p : ℝ × ℝ ↦
          (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) * φ p) :=
        ((continuous_velCont hP K (M (ψ j)) (hreg (ψ j)).cont).sub hvelLim_cont).mul
          hφ.continuous
      obtain ⟨Bd, hBd⟩ := hKbox.exists_bound_of_continuousOn hvc_cont.continuousOn
      have h1 : IntegrableOn (fun p ↦
          (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
            (ux (ψ j) p + LP) * φ p)
          Ω volume := by
        refine (hw_int.norm.mul_const (max Bd 0)).mono'
          ((hvc_cont.aestronglyMeasurable.mul hw_int.aestronglyMeasurable).congr
            (Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply]; ring)) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
        rw [Real.norm_eq_abs, show (velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) *
            (ux (ψ j) p + LP) * φ p =
          ((velCont P K (M (ψ j)) (u (ψ j)) p.1 p.2 - velLim p) * φ p) *
            (ux (ψ j) p + LP) by ring, abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (((Real.norm_eq_abs _).symm.trans_le (hBd p (hΩ_sub hp))).trans (le_max_left Bd 0))
          (abs_nonneg _)
      have h2 : IntegrableOn (fun p ↦ velLim p * (ux (ψ j) p + LP) * φ p) Ω volume := by
        refine ((hux_vel_int (hreg (ψ j)).ux_int).add hLP_int).congr_fun ?_
          (measurableSet_Ico.prod measurableSet_Ioo)
        intro p _; dsimp only [Pi.add_apply]; ring
      rw [← integral_add h1 h2]
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by ring
    refine tendsto_nhds_unique hlhs (hrhs_lim.congr fun j ↦ ?_)
    have hpj := (hpde (ψ j)).pde φ hφ hφ_per hφ_supp
    simp_rw [← velCont_def] at hpj
    exact hpj.symm
  exact ⟨ψ, uP, uxP, hψ, huP_cont, huP_per, huP_clamp, huP_init, huP_linf, huP_mono, huP_mod,
    hunif, huxP_per, huxP_meas, huxP_int, huxP_nn, huxP_slice, hux_test, hwd_x, hpde_lim⟩

end Papers.arxiv_2501_18428
