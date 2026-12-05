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

public import Papers.arxiv_2501_18428.SchemeCompactness

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2501_18428.WeakL1Compactness

/-!
# Section 5.3 Kernel Bounds and Piecewise-Constant Gradient `thetaPW` (`\label{sec.identi}`)

Formalizes the first half of Section 5.3 (`\label{sec.identi}`) of `arXiv:2501.18428` under
standard Lean axioms:

1. Periodic kernel bounds for `cesaroRealKernel`: `integral_abs_cesaroRealKernel_le`
   (`‖σ_M^P‖_{L¹(I_P)} ≤ 5 ‖K‖_{L¹(ℝ)}`) and `abs_cesaroRealKernel_sub_le`
   (`|σ_M^P(z₁) - σ_M^P(z₂)| ≤ (2 P)⁻¹ (5 ‖K‖_{L¹}) fejerDerivBound P M |z₁ - z₂|`).
2. Piecewise-constant spatial gradient `thetaPW` (`θ^{P, m}_M`), cell-time and spatial `L¹`
   identities (`time_idx_of_Ioo`, `thetaPW_eq_q1ExtDx_gridTime`, `integral_thetaPW_add_LP`,
   `integrableOn_thetaPW_prod`), and weak-`L¹` limit identification
   `thetaPW_weak_limit_eq_uxLim` (`θ_lim =ᵃᵉ uxLim`).

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 5.3 (`\label{sec.identi}`, `\label{weakL1.thetam}`): `integral_abs_cesaroRealKernel_le`,
  `abs_cesaroRealKernel_sub_le`, `thetaPW`, `integral_thetaPW_add_LP`,
  `thetaPW_weak_limit_eq_uxLim`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Continuous Periodic Kernel `L¹` and Lipschitz Bounds -/

private lemma norm_circleFejerKernel_eq_re' {T : ℝ} [Fact (0 < T)] (N : ℕ) (x : AddCircle T) :
    ‖AddCircle.circleFejerKernel N x‖ = (AddCircle.circleFejerKernel N x).re := by
  have hz : ((AddCircle.circleFejerKernel N x).re : ℂ) = AddCircle.circleFejerKernel N x :=
    Complex.ext rfl (AddCircle.circleFejerKernel_im N x).symm
  conv_lhs => rw [← hz]
  rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg N x)]

private lemma integral_circleFejerKernel_sub_eq {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 0 < M)
    (y : AddCircle (2 * P)) :
    ∫ x in Ico (-P) P,
      (AddCircle.circleFejerKernel (T := 2 * P) M ((x : AddCircle (2 * P)) - y)).re = 2 * P := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let f : AddCircle (2 * P) → ℝ :=
    fun z ↦ (AddCircle.circleFejerKernel (T := 2 * P) M (z - y)).re
  have hpre := AddCircle.integral_preimage (2 * P) (-P) f
  rw [show -P + 2 * P = P by ring, ← setIntegral_congr_set Ico_ae_eq_Ioc] at hpre
  have hhaar := AddCircle.integral_haarAddCircle (f := f)
  have htrans : ∫ z : AddCircle (2 * P),
      AddCircle.circleFejerKernel (T := 2 * P) M (z - y) ∂AddCircle.haarAddCircle = 1 := by
    rw [integral_sub_right_eq_self (μ := AddCircle.haarAddCircle)
      (AddCircle.circleFejerKernel (T := 2 * P) M) y,
      AddCircle.integral_circleFejerKernel hM]
  have hcont_c : Continuous (fun z : AddCircle (2 * P) ↦
      AddCircle.circleFejerKernel (T := 2 * P) M (z - y)) :=
    (AddCircle.continuous_circleFejerKernel M).comp
      ((continuous_id : Continuous fun z : AddCircle (2 * P) ↦ z).sub continuous_const)
  have hint_c : Integrable (fun z : AddCircle (2 * P) ↦
      AddCircle.circleFejerKernel (T := 2 * P) M (z - y)) AddCircle.haarAddCircle :=
    hcont_c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre_comm : (∫ z : AddCircle (2 * P),
      AddCircle.circleFejerKernel (T := 2 * P) M (z - y) ∂AddCircle.haarAddCircle).re =
      ∫ z : AddCircle (2 * P), f z ∂AddCircle.haarAddCircle :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  have hhaar_val : ∫ z : AddCircle (2 * P), f z ∂AddCircle.haarAddCircle = 1 := by
    rw [← hre_comm, htrans, Complex.one_re]
  rw [hhaar_val, smul_eq_mul] at hhaar
  have h2P_eq : ∫ z : AddCircle (2 * P), f z = 2 * P := by
    have hmul := congrArg ((2 * P) * ·) hhaar
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * P ≠ 0), one_mul] at hmul
    exact hmul.symm
  rw [hpre, h2P_eq]

private lemma haar_integral_norm_modifiedPeriodicKernel_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 0 < M) :
    ∫ y : AddCircle (2 * P),
        ‖modifiedPeriodicKernel K P M y‖ ∂(let _ : Fact (0 < 2 * P) := ⟨by linarith⟩;
          AddCircle.haarAddCircle) ≤
      (2 * P)⁻¹ * (5 * l1NormReal K) := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hpre := AddCircle.integral_preimage (2 * P) (-P)
    (fun y : AddCircle (2 * P) ↦ ‖modifiedPeriodicKernel K P M y‖)
  rw [show -P + 2 * P = P by ring,
    ← intervalIntegral.integral_of_le (by linarith : -P ≤ P)] at hpre
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← hpre]
  exact mul_le_mul_of_nonneg_left (integral_norm_modifiedPeriodicKernel_le hK hP hM)
    (inv_nonneg.2 (by linarith))

/-- Continuous `L¹(I_P)` bound `∫_{-P}^P |σ_M^P(x)| dx ≤ 5 ‖K‖_{L¹(ℝ)}`. -/
theorem integral_abs_cesaroRealKernel_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 0 < M) :
    ∫ x in Ico (-P) P, |cesaroRealKernel K P M x| ≤ 5 * l1NormReal K := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hmod_int := integrable_modifiedPeriodicKernel (P := P) hK M
  let F := AddCircle.circleFejerKernel (T := 2 * P) M
  let modK := modifiedPeriodicKernel K P M
  let μI : Measure ℝ := volume.restrict (Ico (-P) P)
  let μA : Measure (AddCircle (2 * P)) := AddCircle.haarAddCircle
  have hfinI : IsFiniteMeasure μI := ⟨by simp⟩
  have hpt : ∀ x : ℝ, |cesaroRealKernel K P M x| ≤
      ∫ y : AddCircle (2 * P),
        (F ((x : AddCircle (2 * P)) - y)).re * ‖modK y‖ ∂μA := fun x ↦ by
    rw [cesaroRealKernel_def, cesaroKernel_apply_of_pos,
      AddCircle.circleCesaroMean_eq_circleConv M hmod_int, AddCircle.circleConv_eq_swap]
    have h1 : |(∫ y : AddCircle (2 * P), F ((x : AddCircle (2 * P)) - y) • modK y ∂μA).re| ≤
        ∫ y : AddCircle (2 * P), ‖F ((x : AddCircle (2 * P)) - y) • modK y‖ ∂μA :=
      (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
    refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
    dsimp only
    rw [norm_smul, norm_circleFejerKernel_eq_re']
  have hmk : Continuous (fun x : ℝ ↦ (x : AddCircle (2 * P))) := continuous_quotient_mk'
  have hcont_F : Continuous (fun p : ℝ × AddCircle (2 * P) ↦
      (F ((p.1 : AddCircle (2 * P)) - p.2)).re) :=
    Complex.continuous_re.comp ((AddCircle.continuous_circleFejerKernel M).comp
      ((hmk.comp continuous_fst).sub continuous_snd))
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Complex.continuous_re.comp
      (AddCircle.continuous_circleFejerKernel (T := 2 * P) M)).continuousOn
  have h_prod_int : Integrable (fun p : ℝ × AddCircle (2 * P) ↦
      (F ((p.1 : AddCircle (2 * P)) - p.2)).re * ‖modK p.2‖) (μI.prod μA) := by
    have hdom : Integrable (fun p : ℝ × AddCircle (2 * P) ↦ max CF 0 * ‖modK p.2‖)
        (μI.prod μA) :=
      (integrable_const (max CF 0)).mul_prod hmod_int.norm
    refine hdom.mono' (hcont_F.aestronglyMeasurable.mul
      hmod_int.norm.aestronglyMeasurable.comp_snd) (Eventually.of_forall fun p ↦ ?_)
    have hbd_p : |(F ((p.1 : AddCircle (2 * P)) - p.2)).re| ≤ max CF 0 :=
      ((Real.norm_eq_abs _).symm.trans_le
        (hCF ((p.1 : AddCircle (2 * P)) - p.2) (mem_univ _))).trans (le_max_left CF 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hbd_p (norm_nonneg _)
  have hlhs_int : Integrable (fun x ↦ |cesaroRealKernel K P M x|) μI :=
    (continuous_cesaroRealKernel K P M).abs.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hmono := integral_mono hlhs_int h_prod_int.integral_prod_left hpt
  rw [integral_integral_swap h_prod_int] at hmono
  have hswap_eq : ∫ y : AddCircle (2 * P),
      (∫ x in Ico (-P) P, (F ((x : AddCircle (2 * P)) - y)).re * ‖modK y‖) ∂μA =
      (2 * P) * ∫ y : AddCircle (2 * P), ‖modK y‖ ∂μA := by
    have hpt_y : ∀ y : AddCircle (2 * P),
        (∫ x in Ico (-P) P, (F ((x : AddCircle (2 * P)) - y)).re * ‖modK y‖) =
          (2 * P) * ‖modK y‖ := fun y ↦ by
      rw [integral_mul_const, integral_circleFejerKernel_sub_eq hP hM y]
    simp_rw [hpt_y, integral_const_mul]
  rw [hswap_eq] at hmono
  have hhaar_le := mul_le_mul_of_nonneg_left
    (haar_integral_norm_modifiedPeriodicKernel_le hK hP hM) (by linarith : 0 ≤ 2 * P)
  rw [← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * P ≠ 0), one_mul] at hhaar_le
  exact hmono.trans hhaar_le

/-- Global Lipschitz estimate for `cesaroRealKernel K P M`:
`|σ_M^P(z₁) - σ_M^P(z₂)| ≤ (2 P)⁻¹ * (5 ‖K‖_{L¹}) * fejerDerivBound P M * |z₁ - z₂|`. -/
theorem abs_cesaroRealKernel_sub_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 0 < M) (z₁ z₂ : ℝ) :
    |cesaroRealKernel K P M z₁ - cesaroRealKernel K P M z₂| ≤
      (2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M * |z₁ - z₂| := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  have hmod_int := integrable_modifiedPeriodicKernel (P := P) hK M
  let F := AddCircle.circleFejerKernel (T := 2 * P) M
  let modK := modifiedPeriodicKernel K P M
  let μA : Measure (AddCircle (2 * P)) := AddCircle.haarAddCircle
  have hrep : ∀ z : ℝ, cesaroRealKernel K P M z =
      ∫ y : AddCircle (2 * P), (F ((z : AddCircle (2 * P)) - y)).re * (modK y).re ∂μA := by
    intro z
    rw [cesaroRealKernel_def, cesaroKernel_apply_of_pos,
      AddCircle.circleCesaroMean_eq_circleConv M hmod_int, AddCircle.circleConv_eq_swap]
    have hint_c : Integrable (fun y : AddCircle (2 * P) ↦
        F ((z : AddCircle (2 * P)) - y) * modK y) μA := by
      have hc : Continuous (fun y : AddCircle (2 * P) ↦ F ((z : AddCircle (2 * P)) - y)) :=
        (AddCircle.continuous_circleFejerKernel M).comp
          (continuous_const.sub (continuous_id : Continuous fun y : AddCircle (2 * P) ↦ y))
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      refine (hmod_int.norm.const_mul (max C 0)).mono'
        (hc.aestronglyMeasurable.mul hmod_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC y (mem_univ y)).trans (le_max_left _ _))
        (norm_nonneg _)
    simp_rw [smul_eq_mul]
    have hre : (∫ y : AddCircle (2 * P), F ((z : AddCircle (2 * P)) - y) * modK y ∂μA).re =
        ∫ y : AddCircle (2 * P), (F ((z : AddCircle (2 * P)) - y) * modK y).re ∂μA :=
      (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [F, modK]
      rw [Complex.mul_re, AddCircle.circleFejerKernel_im, zero_mul, sub_zero])
  have hint_g : ∀ z : ℝ, Integrable (fun y : AddCircle (2 * P) ↦
      (F ((z : AddCircle (2 * P)) - y)).re * (modK y).re) μA := fun z ↦ by
    have hc : Continuous (fun y : AddCircle (2 * P) ↦
        (F ((z : AddCircle (2 * P)) - y)).re) :=
      Complex.continuous_re.comp ((AddCircle.continuous_circleFejerKernel M).comp
        (continuous_const.sub (continuous_id : Continuous fun y : AddCircle (2 * P) ↦ y)))
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine (hmod_int.norm.const_mul (max C 0)).mono'
      (hc.aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable hmod_int.aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hC y (mem_univ y)) |>.trans
      (le_max_left _ _)) (Complex.abs_re_le_norm _) (abs_nonneg _) (le_max_right _ _)
  rw [hrep z₁, hrep z₂, ← integral_sub (hint_g z₁) (hint_g z₂)]
  have h1 : |∫ y : AddCircle (2 * P), ((F ((z₁ : AddCircle (2 * P)) - y)).re * (modK y).re -
        (F ((z₂ : AddCircle (2 * P)) - y)).re * (modK y).re) ∂μA| ≤
      ∫ y : AddCircle (2 * P), (fejerDerivBound P M * |z₁ - z₂|) * ‖modK y‖ ∂μA := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono ((hint_g z₁).sub (hint_g z₂)).norm
        (hmod_int.norm.const_mul (fejerDerivBound P M * |z₁ - z₂|)) fun y ↦ ?_)
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    change |((F ((z₁ : AddCircle (2 * P)) - (s : AddCircle (2 * P)))).re *
          (modK (s : AddCircle (2 * P))).re -
        (F ((z₂ : AddCircle (2 * P)) - (s : AddCircle (2 * P)))).re *
          (modK (s : AddCircle (2 * P))).re)| ≤
      (fejerDerivBound P M * |z₁ - z₂|) * ‖modK (s : AddCircle (2 * P))‖
    rw [← sub_mul, abs_mul, ← AddCircle.coe_sub (2 * P) z₁ s,
      ← AddCircle.coe_sub (2 * P) z₂ s]
    have hlip := abs_circleFejerKernel_re_sub_le hP M (z₁ - s) (z₂ - s)
    rw [show (z₁ - s) - (z₂ - s) = z₁ - z₂ by ring] at hlip
    exact mul_le_mul hlip (Complex.abs_re_le_norm _) (abs_nonneg _)
      (mul_nonneg (fejerDerivBound_nonneg hP.le M) (abs_nonneg _))
  rw [integral_const_mul] at h1
  have hhaar_le := mul_le_mul_of_nonneg_left
    (haar_integral_norm_modifiedPeriodicKernel_le hK hP hM)
    (mul_nonneg (fejerDerivBound_nonneg hP.le M) (abs_nonneg (z₁ - z₂)))
  calc |∫ y : AddCircle (2 * P), ((F ((z₁ : AddCircle (2 * P)) - y)).re * (modK y).re -
          (F ((z₂ : AddCircle (2 * P)) - y)).re * (modK y).re) ∂μA|
      ≤ (fejerDerivBound P M * |z₁ - z₂|) * ∫ y : AddCircle (2 * P), ‖modK y‖ ∂μA := h1
    _ ≤ (fejerDerivBound P M * |z₁ - z₂|) * ((2 * P)⁻¹ * (5 * l1NormReal K)) := hhaar_le
    _ = (2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M * |z₁ - z₂| := by ring

/-! ### Piecewise Spatial Gradient `thetaPW` and Elementary Properties -/

/-- Piecewise-constant spatial gradient `θ^{P, m}_M` on `[x_i, x_{i+1}) × [t_n, t_{n+1})`
(`main.tex` line 1231). -/
noncomputable def thetaPW (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) : ℝ :=
  if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
    let k : ℤ := ⌊x / gridDx P N⌋
    let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
    discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (k : ZMod (2 * N))
  else 0

theorem thetaPW_def (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    thetaPW P T N NT u x t =
      if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
        let k : ℤ := ⌊x / gridDx P N⌋
        let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
        let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
        discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (k : ZMod (2 * N))
      else 0 := by rfl

private lemma floor_add_two_period_si {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ⌊(x + 2 * P) / gridDx P N⌋ = ⌊x / gridDx P N⌋ + (2 * N : ℤ) := by
  have h2P : (x + 2 * P) / gridDx P N = x / gridDx P N + ((2 * N : ℤ) : ℝ) := by
    rw [gridDx_def]; push_cast; field_simp [hP.ne', Nat.cast_ne_zero.mpr hN.ne']
  rw [h2P, Int.floor_add_intCast]

private lemma intCast_add_two_mul_zmod_si (N : ℕ) (k : ℤ) :
    ((k + (2 * N : ℤ) : ℤ) : ZMod (2 * N)) = (k : ZMod (2 * N)) := by
  rw [Int.cast_add, show ((2 * N : ℤ) : ZMod (2 * N)) = ((2 * N : ℕ) : ZMod (2 * N)) by
    push_cast; rfl, ZMod.natCast_self, add_zero]

/-- Spatial `2 * P`-periodicity of `thetaPW`. -/
theorem thetaPW_per {P T : ℝ} (hP : 0 < P) {N NT : ℕ} (hN : 0 < N)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    thetaPW P T N NT u (x + 2 * P) t = thetaPW P T N NT u x t := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · simp only [thetaPW_def, dite_eq_left h, floor_add_two_period_si hP hN x,
      intCast_add_two_mul_zmod_si]
  · simp only [thetaPW_def, dite_eq_right h]

/-- Time cell index `n < NT` with `t ∈ [n Δt, (n + 1) Δt)` for `t ∈ (0, T)`. -/
theorem time_idx_of_Ioo {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    n < NT ∧ t ∈ Ico ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT) := by
  have hdt := gridDt_pos hT hNT
  have hcl : min (max t 0) T = t := by
    rw [max_eq_left ht.1.le, min_eq_left ht.2.le]
  have hfl_nn : 0 ≤ ⌊t / gridDt T NT⌋ := Int.floor_nonneg.2 (div_nonneg ht.1.le hdt.le)
  have hfl_lt : ⌊t / gridDt T NT⌋ < (NT : ℤ) := Int.floor_lt.2 <| by
    have hmul : (NT : ℝ) * gridDt T NT = T := by
      rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr hNT.ne']
    exact (div_lt_iff₀ hdt).2 (ht.2.trans_eq hmul.symm)
  have hn_eq : min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋) =
      Int.toNat ⌊t / gridDt T NT⌋ := by
    rw [hcl]; exact min_eq_right (by omega)
  dsimp only
  rw [hn_eq]
  have hcast : (Int.toNat ⌊t / gridDt T NT⌋ : ℝ) = (⌊t / gridDt T NT⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  refine ⟨by omega, ?_⟩
  rw [hcast]
  exact ⟨(le_div_iff₀ hdt).1 (Int.floor_le _), (div_lt_iff₀ hdt).1 (Int.lt_floor_add_one _)⟩

/-- `thetaPW` agrees with `q1ExtDx` evaluated at the left time node `n Δt` on `(0, T)`. -/
theorem thetaPW_eq_q1ExtDx_gridTime {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let n := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    thetaPW P T N NT u x t = q1ExtDx P T N NT u x ((n : ℝ) * gridDt T NT) := by
  intro n
  have hcond : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT := ⟨hP, hT, hN, hNT⟩
  obtain ⟨hn_lt, _⟩ := time_idx_of_Ioo hT hNT ht
  have hdx := gridDx_pos hP hN
  have hdt := gridDt_pos hT hNT
  set k : ℤ := ⌊x / gridDx P N⌋
  have hx_mem : x ∈ Ico ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N) :=
    ⟨(le_div_iff₀ hdx).1 (Int.floor_le _), (div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)⟩
  have hs_mem : (n : ℝ) * gridDt T NT ∈
      Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT) := ⟨le_rfl, by linarith⟩
  rw [thetaPW_def, dite_eq_left hcond]
  have hcell := q1ExtDx_cell_eq hP hT hN hNT u hn_lt hx_mem hs_mem
  rw [hcell, sub_self, zero_div, zero_mul, sub_zero, one_mul, zero_add]

theorem measurable_thetaPW (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    Measurable (Function.uncurry (thetaPW P T N NT u)) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · let idx : ℝ × ℝ → ℕ :=
      fun p ↦ min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋)
    have hidx_meas : Measurable idx :=
      (measurable_from_top (f := fun z : ℤ ↦ min (NT - 1) (Int.toNat z))).comp
        ((((measurable_snd.max measurable_const).min measurable_const).div_const _).floor)
    have hfloor_meas : Measurable (fun p : ℝ × ℝ ↦ ⌊p.1 / gridDx P N⌋) :=
      (measurable_fst.div_const _).floor
    have heq : Function.uncurry (thetaPW P T N NT u) = fun p : ℝ × ℝ ↦
        ∑ m : Fin NT, if idx p = m.1 then
          discreteGrad P N (u m.castSucc) (⌊p.1 / gridDx P N⌋ : ZMod (2 * N)) else 0 := by
      ext ⟨x, t⟩
      simp only [Function.uncurry_apply_pair, thetaPW_def, dite_eq_left h]
      let m₀ : Fin NT := ⟨idx (x, t), Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩
      rw [Fintype.sum_eq_single m₀ fun m hm ↦ ite_eq_right_iff.mpr fun h1 ↦
        (hm (Fin.ext h1.symm)).elim, ite_eq_left_iff.mpr fun h1 ↦ (h1 rfl).elim]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun m _ ↦
      Measurable.ite (hidx_meas (measurableSet_singleton m.1)) ?_ measurable_const
    exact (measurable_from_top (f := fun k : ℤ ↦
      discreteGrad P N (u m.castSucc) (k : ZMod (2 * N)))).comp hfloor_meas
  · rw [show Function.uncurry (thetaPW P T N NT u) = 0 by
      ext ⟨x, t⟩; simp [thetaPW_def, h]]
    exact measurable_const

theorem thetaPW_add_LP_nonneg (P T LP : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (hLP : 0 ≤ LP) (hgrad : ∀ n i, 0 ≤ discreteGrad P N (u n) i + LP) (x t : ℝ) :
    0 ≤ thetaPW P T N NT u x t + LP := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rw [thetaPW_def, dite_eq_left h]; exact hgrad _ _
  · rw [thetaPW_def, dite_eq_right h, zero_add]; exact hLP

/-- Spatial integral `∫_{-P}^P (θ^{P, m}_M(x, t) + L^P) dx = 2 P L^P` for `t ∈ (0, T)`. -/
theorem integral_thetaPW_add_LP {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x in Ico (-P) P, (thetaPW P T N NT u x t + LP) = 2 * P * LP := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hdx := gridDx_pos hP hN
  obtain ⟨hn_lt, _⟩ := time_idx_of_Ioo hT hNT ht
  let n : Fin (NT + 1) :=
    ⟨min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋), Nat.lt_succ_of_lt hn_lt⟩
  have hper : Function.Periodic (fun x ↦ thetaPW P T N NT u x t + LP) (2 * P) := fun x ↦ by
    dsimp only; rw [thetaPW_per hP hN u x t]
  have hint_all : ∀ a b : ℝ,
      IntervalIntegrable (fun x ↦ thetaPW P T N NT u x t + LP) volume a b := fun a b ↦ by
    have hmeas : Measurable (fun x ↦ thetaPW P T N NT u x t + LP) :=
      ((measurable_thetaPW P T N NT u).comp (measurable_id.prodMk measurable_const)).add_const LP
    let S : Finset (ZMod (2 * N)) := Finset.univ
    let B : ℝ := S.sup' ⟨0, Finset.mem_univ _⟩ fun j ↦ |discreteGrad P N (u n) j + LP|
    have hint_uIcc : IntegrableOn (fun x ↦ thetaPW P T N NT u x t + LP) (uIcc a b) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) := ⟨by simp [uIcc]⟩
      refine (integrable_const B).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, thetaPW_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
      exact Finset.le_sup' (f := fun j : ZMod (2 * N) ↦ |discreteGrad P N (u n) j + LP|)
        (Finset.mem_univ _)
    exact hint_uIcc.intervalIntegrable
  rw [setIntegral_Ico_eq_sum_cells hP hN _ hper hint_all]
  have hcell : ∀ j ∈ Finset.range (2 * N),
      ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
        (thetaPW P T N NT u x t + LP) =
      gridDx P N * (discreteGrad P N (u n) (j : ZMod (2 * N)) + LP) := fun j _ ↦ by
    set xj : ℝ := (j : ℝ) * gridDx P N
    rw [show ((j + 1 : ℕ) : ℝ) * gridDx P N = xj + gridDx P N by dsimp only [xj]; push_cast; ring,
      intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_congr_set Ico_ae_eq_Ioc]
    have hcongr : EqOn (fun x ↦ thetaPW P T N NT u x t + LP)
        (fun _ ↦ discreteGrad P N (u n) (j : ZMod (2 * N)) + LP) (Ico xj (xj + gridDx P N)) :=
      fun x hx ↦ by
        have hfl : ⌊x / gridDx P N⌋ = (j : ℤ) := Int.floor_eq_iff.2
          ⟨(le_div_iff₀ hdx).2 (by dsimp only [xj] at hx; exact hx.1),
            (div_lt_iff₀ hdx).2 (by dsimp only [xj] at hx; push_cast; linarith [hx.2])⟩
        dsimp only
        rw [thetaPW_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
        dsimp only [n]
        rw [hfl, Int.cast_natCast]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [Finset.sum_congr rfl hcell, show ∑ j ∈ Finset.range (2 * N),
      gridDx P N * (discreteGrad P N (u n) (j : ZMod (2 * N)) + LP) =
      ∑ j : ZMod (2 * N), gridDx P N * (discreteGrad P N (u n) j + LP) by
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod (2 * N))) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb heq ↦ by
        rw [Finset.mem_range] at ha hb
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this)
      (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
      (fun _ _ ↦ rfl),
    sum_dx_discreteGrad_add_LP hP hN]

/-! ### Identification of `thetaPW` Limit with `uxLim` -/

/-- Spatial cutoff of a periodic test function supported in `ℝ × [δ, T - δ]` coinciding with `ψ`
on `Ico (-P) P ×ˢ Ioo 0 T`. -/
theorem periodic_test_cutoff_eq {P T : ℝ}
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
      by_contra hnot; exact hψ_ne (hψ0 x t hnot)
    exact ⟨abs_le.1 hx_abs, ⟨hδ0.le.trans ht_mem.1, ht_mem.2.trans (by linarith)⟩⟩
  · have hx_abs : |p.1| ≤ P := abs_le.2 ⟨hp.1.1, hp.1.2.le⟩
    have hχ_one : χ p.1 = 1 := by
      simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ P + 1 - |p.1|),
        max_eq_right zero_le_one]
    change χ p.1 * ψ p = ψ p; rw [hχ_one, one_mul]

/-- `thetaPW` is integrable on `Ico (-P) P ×ˢ Ioo 0 T`. -/
theorem integrableOn_thetaPW_prod {P T : ℝ} {N NT : ℕ}
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    IntegrableOn (Function.uncurry (thetaPW P T N NT u)) (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    let S : Finset (Fin (NT + 1) × ZMod (2 * N)) := Finset.univ
    let B : ℝ := S.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun p ↦ |discreteGrad P N (u p.1) p.2|
    have hfin : IsFiniteMeasure (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)) := by
      rw [Measure.volume_eq_prod]
      exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
                exact ENNReal.mul_lt_top (by simp) (by simp)⟩
    refine (integrable_const B).mono' (measurable_thetaPW P T N NT u).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, thetaPW_def, dite_eq_left h]
    dsimp only [B, S]
    exact Finset.le_sup' (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2|)
      (Finset.mem_univ (⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋), _⟩,
        (⌊p.1 / gridDx P N⌋ : ZMod (2 * N))))
  · rw [show Function.uncurry (thetaPW P T N NT u) = 0 by
      ext ⟨x, t⟩; simp [Function.uncurry_apply_pair, thetaPW_def, h]]
    exact integrableOn_zero

private lemma compactSupport_Ioo_margins {P T : ℝ} (hP : 0 < P) (hT : 0 < T)
    {η : ℝ × ℝ → ℝ} (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo (-P) P ×ˢ Ioo 0 T) :
    (∃ r > 0, r ≤ P / 2 ∧ tsupport η ⊆ Ioo (-P + r) (P - r) ×ˢ Ioo 0 T) ∧
      (∃ δ > 0, δ < T / 2 ∧ tsupport η ⊆ Ioo (-P) P ×ˢ Icc δ (T - δ)) := by
  have hcomp : IsCompact (tsupport η) := hη_supp
  constructor
  · let U : ℕ → Set (ℝ × ℝ) := fun k ↦
      Ioo (-P + 1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1)) ×ˢ Ioo 0 T
    have hU_cov : tsupport η ⊆ ⋃ k : ℕ, U k := fun p hp ↦ by
      have hp' := hη_sub hp
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hp'.1.1) (sub_pos.2 hp'.1.2))
      exact mem_iUnion.2 ⟨k, ⟨by linarith [hk.trans_le (min_le_left _ _)],
        by linarith [hk.trans_le (min_le_right _ _)]⟩, hp'.2⟩
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U (fun _ ↦ isOpen_Ioo.prod isOpen_Ioo) hU_cov
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (half_pos hP)
    set k := max (t.sup id) k₁
    have hleP : 1 / ((k : ℝ) + 1) ≤ P / 2 :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1)).trans hk₁.le
    refine ⟨1 / ((k : ℝ) + 1), by positivity, hleP, fun p hp ↦ ?_⟩
    obtain ⟨m, hm_mem, hpm⟩ := mem_iUnion₂.1 (ht hp)
    have h12 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ((Finset.le_sup (f := id) hm_mem).trans
          (le_max_left _ _)) 1)
    exact ⟨⟨by linarith [hpm.1.1], by linarith [hpm.1.2]⟩, hpm.2⟩
  · let V : ℕ → Set (ℝ × ℝ) := fun k ↦
      Ioo (-P) P ×ˢ Ioo (min (T / 3) (1 / ((k : ℝ) + 1))) (T - min (T / 3) (1 / ((k : ℝ) + 1)))
    have hV_cov : tsupport η ⊆ ⋃ k : ℕ, V k := fun p hp ↦ by
      have hp' := hη_sub hp
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hp'.2.1 (sub_pos.2 hp'.2.2))
      refine mem_iUnion.2 ⟨k, hp'.1, ?_, ?_⟩
      · exact (min_le_right _ _).trans_lt (hk.trans_le (min_le_left _ _))
      · linarith [min_le_right (T / 3) (1 / ((k : ℝ) + 1)), hk.trans_le (min_le_right _ _)]
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover V (fun _ ↦ isOpen_Ioo.prod isOpen_Ioo) hV_cov
    set k₀ := t.sup id
    set δ := min (T / 3) (1 / ((k₀ : ℝ) + 1))
    refine ⟨δ, lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), fun p hp ↦ ?_⟩
    obtain ⟨m, hm_mem, hpm⟩ := mem_iUnion₂.1 (ht hp)
    have hle : δ ≤ min (T / 3) (1 / ((m : ℝ) + 1)) :=
      min_le_min_left _ (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := id) hm_mem) 1))
    exact ⟨hpm.1, ⟨(hle.trans_lt hpm.2.1).le, by linarith [hpm.2.2]⟩⟩

private lemma wrapPeriodic_contDiff_of_margin {P T r : ℝ} (hP : 0 < P) (hr0 : 0 < r)
    (_hrP : r ≤ P / 2) {η : ℝ × ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hr_sub : tsupport η ⊆ Ioo (-P + r) (P - r) ×ˢ Ioo 0 T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ η (wrapPeriodic P p.1, p.2)) := by
  let ηP : ℝ × ℝ → ℝ := fun p ↦ η (wrapPeriodic P p.1, p.2)
  have h2P : 0 < 2 * P := by linarith
  have hzero_edge : ∀ x t, P - r ≤ |wrapPeriodic P x| → ηP (x, t) = 0 := fun x t hx ↦ by
    refine image_eq_zero_of_notMem_tsupport (f := η) fun hmem ↦ ?_
    have hm1 := (hr_sub hmem).1
    dsimp only at hm1
    have hlt : |wrapPeriodic P x| < P - r := abs_lt.2 ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
    linarith
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x₀, t₀⟩
  set w₀ : ℝ := wrapPeriodic P x₀
  have hw₀ := wrapPeriodic_mem_Ico hP x₀
  by_cases hmid : w₀ ∈ Ioo (-P + r / 2) (P - r / 2)
  · set k : ℤ := ⌊(x₀ + P) / (2 * P)⌋
    have hx₀_eq : x₀ = w₀ + (k : ℝ) * (2 * P) := by
      dsimp only [w₀]; rw [wrapPeriodic_def]; ring
    have hx₀_mem : x₀ ∈ Ioo ((k : ℝ) * (2 * P) - P + r / 2) ((k : ℝ) * (2 * P) + P - r / 2) :=
      ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    have hev : ηP =ᶠ[𝓝 (x₀, t₀)] fun p ↦ η (p.1 - (k : ℝ) * (2 * P), p.2) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx₀_mem, mem_univ _⟩] with p hp
      have hfl_p : ⌊(p.1 + P) / (2 * P)⌋ = k := Int.floor_eq_iff.2
        ⟨(le_div_iff₀ h2P).2 (by linarith [hp.1.1]), (div_lt_iff₀ h2P).2 (by linarith [hp.1.2])⟩
      dsimp only [ηP]
      rw [wrapPeriodic_def, hfl_p]
    exact ((hη.comp ((contDiff_fst.sub contDiff_const).prodMk
      contDiff_snd)).contDiffAt).congr_of_eventuallyEq hev
  · have hw₀_edge : P - r / 2 ≤ |w₀| := by
      rcases le_or_gt w₀ (-P + r / 2) with hlo | hhi
      · rw [abs_of_neg (by linarith)]; linarith
      · have hge : P - r / 2 ≤ w₀ := not_lt.1 fun hlt ↦ hmid ⟨hhi, hlt⟩
        rw [abs_of_nonneg (by linarith)]
        exact hge
    have hev : ηP =ᶠ[𝓝 (x₀, t₀)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self (by positivity : 0 < r / 4), mem_univ _⟩] with p hp
      refine hzero_edge p.1 p.2 ?_
      have hdist : |p.1 - x₀| < r / 4 := by
        simpa [Real.dist_eq] using hp.1
      set m : ℤ := ⌊(x₀ + P) / (2 * P)⌋ - ⌊(p.1 + P) / (2 * P)⌋
      have hm : wrapPeriodic P p.1 = w₀ + (p.1 - x₀) + (m : ℝ) * (2 * P) := by
        dsimp only [w₀, m]; rw [wrapPeriodic_def, wrapPeriodic_def]; push_cast; ring
      have hwp := wrapPeriodic_mem_Ico hP p.1
      have hm_abs : |m| ≤ 1 := by
        by_contra hm_gt
        have h2_le : (2 : ℤ) ≤ |m| := by omega
        have h4P_le : 4 * P ≤ |(m : ℝ) * (2 * P)| := by
          rw [abs_mul, abs_of_pos h2P]
          have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h2_le
          nlinarith
        have h1 : (m : ℝ) * (2 * P) = (wrapPeriodic P p.1 - w₀) - (p.1 - x₀) := by linarith
        have h2 : |wrapPeriodic P p.1 - w₀| < 2 * P := abs_lt.2
          ⟨by linarith [hwp.1, hw₀.2], by linarith [hwp.2, hw₀.1]⟩
        have h3 := (abs_sub (wrapPeriodic P p.1 - w₀) (p.1 - x₀)).trans
          (add_le_add h2.le hdist.le)
        rw [← h1] at h3
        linarith
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by rw [abs_le] at hm_abs; omega
      rcases hcases with hm_eq | hm_eq | hm_eq <;> rw [hm_eq] at hm
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hm
        have hneg : wrapPeriodic P p.1 < 0 := by linarith [hw₀.2, (abs_lt.1 hdist).2]
        rw [abs_of_neg hneg]; linarith [hw₀.2, (abs_lt.1 hdist).2]
      · rw [Int.cast_zero, zero_mul, add_zero] at hm
        have h1 : |w₀| ≤ |wrapPeriodic P p.1| + |p.1 - x₀| := by
          rw [hm]
          calc |w₀| = |(w₀ + (p.1 - x₀)) - (p.1 - x₀)| := by ring_nf
            _ ≤ |w₀ + (p.1 - x₀)| + |p.1 - x₀| := abs_sub _ _
        linarith [(abs_lt.1 hdist).2]
      · rw [Int.cast_one, one_mul] at hm
        have hpos : 0 ≤ wrapPeriodic P p.1 := by linarith [hw₀.1, (abs_lt.1 hdist).1]
        rw [abs_of_nonneg hpos]; linarith [hw₀.1, (abs_lt.1 hdist).1]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma extend_compactSupport_Ioo_to_periodic {P T : ℝ} (hP : 0 < P) (hT : 0 < T)
    {η : ℝ × ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo (-P) P ×ˢ Ioo 0 T) :
    ∃ ηP : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ηP ∧ (∀ x t, ηP (x + 2 * P, t) = ηP (x, t)) ∧
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ηP (x, t) = 0) ∧
      (∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T, ηP p = η p) ∧
      (∀ p ∈ Ioo (-P) P ×ˢ Ioo 0 T,
        deriv (fun x ↦ ηP (x, p.2)) p.1 = deriv (fun x ↦ η (x, p.2)) p.1) := by
  obtain ⟨⟨r, hr0, hrP, hr_sub⟩, ⟨δ, hδ0, hδT, hδ_sub⟩⟩ :=
    compactSupport_Ioo_margins hP hT hη_supp hη_sub
  let ηP : ℝ × ℝ → ℝ := fun p ↦ η (wrapPeriodic P p.1, p.2)
  refine ⟨ηP, wrapPeriodic_contDiff_of_margin hP hr0 hrP hη hr_sub,
    fun x t ↦ by dsimp only [ηP]; rw [wrapPeriodic_per hP x],
    ⟨δ, hδ0, hδT, fun x t ht ↦ image_eq_zero_of_notMem_tsupport (f := η) fun hm ↦ ht (hδ_sub hm).2⟩,
    fun p hp ↦ by dsimp only [ηP]; rw [wrapPeriodic_eq_self hP hp.1], fun p hp ↦ ?_⟩
  have hev : (fun x ↦ ηP (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ η (x, p.2) := by
    filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with x hx
    dsimp only [ηP]; rw [wrapPeriodic_eq_self hP (Ioo_subset_Ico_self hx)]
  exact hev.deriv_eq

/-- Any weak-`L¹` limit `θLim` of `thetaPW` agrees almost everywhere on `Ico (-P) P ×ˢ Ioo 0 T`
with the spatial weak derivative `uxLim` (`\label{weakL1.thetam}`). -/
theorem thetaPW_weak_limit_eq_uxLim
    {T P C_mod : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hNT : ∀ m, 0 < NT m)
    (hdt_tend : Tendsto (fun m ↦ gridDt T (NT m)) atTop (𝓝 0))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    {uLim uxLim : ℝ × ℝ → ℝ}
    (hu_unif : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N k) (NT k) (uSeq k) p.1 p.2) uLim atTop)
    (hu_mod : ∀ k x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T (N k) (NT k) (uSeq k) x₂ t₂ - q1Ext P T (N k) (NT k) (uSeq k) x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    (hC : 0 ≤ C_mod)
    (hux_loc : LocallyIntegrableOn uxLim (Ioo (-P) P ×ˢ Ioo 0 T) volume)
    (hwd_x : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ x t, ψ (x + 2 * P, t) = ψ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) →
      ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uLim p * deriv (fun x ↦ ψ (x, p.2)) p.1 =
        - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxLim p * ψ p)
    {θLim : ℝ × ℝ → ℝ}
    (hθ_loc : LocallyIntegrableOn θLim (Ioo (-P) P ×ˢ Ioo 0 T) volume)
    (hθ_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 * ψ p)
        atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, θLim p * ψ p))) :
    ∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), θLim p = uxLim p := by
  let Ω : Set (ℝ × ℝ) := Ico (-P) P ×ˢ Ioo 0 T
  let Ω₀ : Set (ℝ × ℝ) := Ioo (-P) P ×ˢ Ioo 0 T
  have hμ_eq : volume.restrict Ω₀ = volume.restrict Ω := by
    dsimp only [Ω₀, Ω]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have hzero_ae : ∀ᵐ p ∂(volume.restrict Ω₀), θLim p - uxLim p = 0 := by
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
      (IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (isOpen_Ioo.prod isOpen_Ioo)
        (hθ_loc.sub hux_loc) fun η hη hη_supp hη_sub ↦ ?_)
    obtain ⟨ηP, hηP_sm, hηP_per, hηP_t, hηP_eq, hηP_dx⟩ :=
      extend_compactSupport_Ioo_to_periodic hP hT hη hη_supp hη_sub
    have hwd := hwd_x ηP hηP_sm hηP_per hηP_t
    have hwd' : ∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1 = - ∫ p in Ω, uxLim p * η p := by
      have hL : ∫ p in Ω, uLim p * deriv (fun x ↦ ηP (x, p.2)) p.1 =
          ∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1 := by
        rw [← hμ_eq]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
        rw [hηP_dx p hp]
      have hR : ∫ p in Ω, uxLim p * ηP p = ∫ p in Ω, uxLim p * η p :=
        setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ by
          rw [hηP_eq p hp]
      rwa [hL, hR] at hwd
    have ht_lim : Tendsto (fun k ↦ ∫ p in Ω,
        thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 * η p) atTop
        (𝓝 (∫ p in Ω, θLim p * η p)) := hθ_test η hη.continuous hη_supp
    have hdx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ η (x, p.2)) p.1) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun x ↦ η (x, p.2)) p.1) = fun p ↦ fderiv ℝ η p (1, 0) from
        funext fun p ↦ (((hη.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
      exact ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
    obtain ⟨Bη, hBη⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hdx_cont.continuousOn
    have hint_th : ∀ k, IntegrableOn
        (fun p : ℝ × ℝ ↦ thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 * η p) Ω volume := fun k ↦ by
      obtain ⟨Mη, hMη⟩ := hη_supp.exists_bound_of_continuous hη.continuous
      refine ((integrableOn_thetaPW_prod (P := P) (T := T) (N := N k) (NT := NT k)
        (uSeq k)).norm.mul_const (max Mη 0)).mono' ?_ ?_
      · exact ((measurable_thetaPW P T (N k) (NT k) (uSeq k)).mul hη.continuous.measurable
          ).aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hMη p).trans (le_max_left _ _)) (abs_nonneg _)
    have hseq_eq : ∀ k, ∫ p in Ω, thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 * η p =
        - ∫ t in Ioo 0 T, ∫ x in Ico (-P) P,
          q1Ext P T (N k) (NT k) (uSeq k) x
            ((min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋) : ℕ) *
              gridDt T (NT k)) * deriv (fun y ↦ η (y, t)) x := fun k ↦ by
      have hth_k := hint_th k
      rw [Measure.volume_eq_prod] at hth_k
      rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
        setIntegral_prod (fun z : ℝ × ℝ ↦
          thetaPW P T (N k) (NT k) (uSeq k) z.swap.1 z.swap.2 * η z.swap) hth_k.swap,
        ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      set n := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
      obtain ⟨hn_lt, _⟩ := time_idx_of_Ioo hT (hNT k) ht
      have hdt := gridDt_pos hT (hNT k)
      have hs_mem : (n : ℝ) * gridDt T (NT k) ∈ Icc 0 T := by
        have hmul : (NT k : ℝ) * gridDt T (NT k) = T := by
          rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr (hNT k).ne']
        exact ⟨mul_nonneg (Nat.cast_nonneg n) hdt.le,
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le : (n : ℝ) ≤ NT k)
            hdt.le).trans_eq hmul⟩
      let φt : ℝ × ℝ → ℝ := fun p ↦ η (p.1, t)
      have hφt : ContDiff ℝ 1 φt := (hη.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_const)
      have hibp := intervalIntegral_q1Ext_mul_deriv_x hP hT (hN k) (hNT k) (uSeq k)
        hφt hs_mem (-P) P
      have hbd0 : ∀ x, x ∉ Ioo (-P) P → η (x, t) = 0 := fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_sub hm).1
      have hPm : q1Ext P T (N k) (NT k) (uSeq k) P ((n : ℝ) * gridDt T (NT k)) *
            φt (P, (n : ℝ) * gridDt T (NT k)) -
          q1Ext P T (N k) (NT k) (uSeq k) (-P) ((n : ℝ) * gridDt T (NT k)) *
            φt (-P, (n : ℝ) * gridDt T (NT k)) = 0 := by
        change q1Ext P T (N k) (NT k) (uSeq k) P ((n : ℝ) * gridDt T (NT k)) * η (P, t) -
          q1Ext P T (N k) (NT k) (uSeq k) (-P) ((n : ℝ) * gridDt T (NT k)) * η (-P, t) = 0
        rw [hbd0 P (by simp), hbd0 (-P) (by simp), mul_zero, mul_zero, sub_self]
      rw [hPm, zero_sub] at hibp
      have heq_t : ∫ x in (-P)..P, thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
          ∫ x in (-P)..P,
            q1ExtDx P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
              φt (x, (n : ℝ) * gridDt T (NT k)) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          change thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
            q1ExtDx P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) * η (x, t)
          rw [thetaPW_eq_q1ExtDx_gridTime hP hT (hN k) (hNT k) (uSeq k) x ht]
      rw [← heq_t] at hibp
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_congr_set Ico_ae_eq_Ioc, ← setIntegral_congr_set Ico_ae_eq_Ioc] at hibp
      change ∫ x in Ico (-P) P, thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
        - ∫ x in Ico (-P) P, q1Ext P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
          deriv (fun y ↦ η (y, t)) x
      change ∫ x in Ico (-P) P,
          q1Ext P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
            deriv (fun y ↦ η (y, t)) x = - ∫ x in Ico (-P) P,
          thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) at hibp
      linarith
    have hu_cont : Continuous uLim := hu_unif.continuous ((Eventually.of_forall fun k ↦
      continuous_q1Ext P T (N k) (NT k) (uSeq k)).frequently)
    have hint_lim : IntegrableOn (fun p : ℝ × ℝ ↦ uLim p * deriv (fun x ↦ η (x, p.2)) p.1)
        Ω volume :=
      ((hu_cont.mul hdx_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
    have hsnap_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ∫ x in Ico (-P) P,
        q1Ext P T (N k) (NT k) (uSeq k) x
          ((min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋) : ℕ) *
            gridDt T (NT k)) * deriv (fun y ↦ η (y, t)) x) atTop
        (𝓝 (∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1)) := by
      have h_rhs : ∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1 =
          ∫ t in Ioo 0 T, ∫ x in Ico (-P) P, uLim (x, t) * deriv (fun y ↦ η (y, t)) x := by
        have hint_lim' := hint_lim
        rw [Measure.volume_eq_prod] at hint_lim'
        rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
          setIntegral_prod (fun z : ℝ × ℝ ↦
            uLim z.swap * deriv (fun x ↦ η (x, z.swap.2)) z.swap.1) hint_lim'.swap]
        rfl
      rw [h_rhs]
      let Mη := max Bη 0
      have hMη_nn : 0 ≤ Mη := le_max_right Bη 0
      have hBdx : ∀ p ∈ Ω, |deriv (fun y ↦ η (y, p.2)) p.1| ≤ Mη := fun p hp ↦
        ((Real.norm_eq_abs _).symm.trans_le
          (hBη p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp))).trans (le_max_left _ _)
      let scale : ℝ := max (2 * P * T * Mη) 1
      have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
        ((Metric.tendstoUniformly_iff.1 hu_unif) (ε / (4 * scale)) (div_pos hε (by positivity)))
      have hlog_tend : Tendsto (fun k ↦ 6 * C_mod * logModulus (gridDt T (NT k)))
          atTop (𝓝 0) := by
        simpa [logModulus_zero] using
          ((continuous_logModulus.tendsto 0).comp hdt_tend).const_mul (6 * C_mod)
      obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.1 hlog_tend) (ε / (4 * scale))
        (div_pos hε (by positivity))
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      let sn : ℝ → ℝ := fun t ↦
        (min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋) : ℕ) * gridDt T (NT k)
      let g₁ : ℝ → ℝ := fun t ↦ ∫ x in Ico (-P) P,
        q1Ext P T (N k) (NT k) (uSeq k) x (sn t) * deriv (fun y ↦ η (y, t)) x
      let g₀ : ℝ → ℝ := fun t ↦ ∫ x in Ico (-P) P,
        uLim (x, t) * deriv (fun y ↦ η (y, t)) x
      have hg₁_int : IntegrableOn g₁ (Ioo 0 T) volume := by
        have hth_k := hint_th k
        rw [Measure.volume_eq_prod] at hth_k
        have hth_prod := hth_k.swap
        rw [IntegrableOn, ← Measure.prod_restrict] at hth_prod
        have hslice : IntegrableOn (fun t ↦ - ∫ x in Ico (-P) P,
            thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t)) (Ioo 0 T) volume :=
          hth_prod.integral_prod_left.neg
        refine hslice.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        set n := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
        obtain ⟨hn_lt, _⟩ := time_idx_of_Ioo hT (hNT k) ht
        have hdt := gridDt_pos hT (hNT k)
        have hs_mem : (n : ℝ) * gridDt T (NT k) ∈ Icc 0 T := by
          have hmul : (NT k : ℝ) * gridDt T (NT k) = T := by
            rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr (hNT k).ne']
          exact ⟨mul_nonneg (Nat.cast_nonneg n) hdt.le,
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le : (n : ℝ) ≤ NT k)
              hdt.le).trans_eq hmul⟩
        let φt : ℝ × ℝ → ℝ := fun p ↦ η (p.1, t)
        have hφt : ContDiff ℝ 1 φt := (hη.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_const)
        have hibp := intervalIntegral_q1Ext_mul_deriv_x hP hT (hN k) (hNT k) (uSeq k)
          hφt hs_mem (-P) P
        have hbd0 : ∀ x, x ∉ Ioo (-P) P → η (x, t) = 0 := fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_sub hm).1
        have hPm : q1Ext P T (N k) (NT k) (uSeq k) P ((n : ℝ) * gridDt T (NT k)) *
              φt (P, (n : ℝ) * gridDt T (NT k)) -
            q1Ext P T (N k) (NT k) (uSeq k) (-P) ((n : ℝ) * gridDt T (NT k)) *
              φt (-P, (n : ℝ) * gridDt T (NT k)) = 0 := by
          change q1Ext P T (N k) (NT k) (uSeq k) P ((n : ℝ) * gridDt T (NT k)) * η (P, t) -
            q1Ext P T (N k) (NT k) (uSeq k) (-P) ((n : ℝ) * gridDt T (NT k)) * η (-P, t) = 0
          rw [hbd0 P (by simp), hbd0 (-P) (by simp), mul_zero, mul_zero, sub_self]
        rw [hPm, zero_sub] at hibp
        have heq_t : ∫ x in (-P)..P, thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
            ∫ x in (-P)..P,
              q1ExtDx P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
                φt (x, (n : ℝ) * gridDt T (NT k)) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            change thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
              q1ExtDx P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) * η (x, t)
            rw [thetaPW_eq_q1ExtDx_gridTime hP hT (hN k) (hNT k) (uSeq k) x ht]
        rw [← heq_t] at hibp
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ico_ae_eq_Ioc, ← setIntegral_congr_set Ico_ae_eq_Ioc] at hibp
        dsimp only [g₁, sn]
        change - ∫ x in Ico (-P) P, thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) =
          ∫ x in Ico (-P) P, q1Ext P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
            deriv (fun y ↦ η (y, t)) x
        change ∫ x in Ico (-P) P,
            q1Ext P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) *
              deriv (fun y ↦ η (y, t)) x = - ∫ x in Ico (-P) P,
            thetaPW P T (N k) (NT k) (uSeq k) x t * η (x, t) at hibp
        exact hibp.symm
      have hg₀_int : IntegrableOn g₀ (Ioo 0 T) volume := by
        have hint_lim' := hint_lim
        rw [Measure.volume_eq_prod] at hint_lim'
        have hlim_prod := hint_lim'.swap
        rw [IntegrableOn, ← Measure.prod_restrict] at hlim_prod
        exact hlim_prod.integral_prod_left
      have hdiff_t : ∀ t ∈ Ioo 0 T, |g₁ t - g₀ t| ≤ 2 * P * (Mη * (ε / (2 * scale))) := by
        intro t ht
        obtain ⟨hn_lt, ht_cell⟩ := time_idx_of_Ioo hT (hNT k) ht
        have hdt := gridDt_pos hT (hNT k)
        have hsn_mem : sn t ∈ Icc 0 T := by
          have hmul : (NT k : ℝ) * gridDt T (NT k) = T := by
            rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr (hNT k).ne']
          let m := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
          have hle_m : (m : ℝ) ≤ NT k := by exact_mod_cast hn_lt.le
          exact ⟨mul_nonneg (Nat.cast_nonneg _) hdt.le,
            (mul_le_mul_of_nonneg_right hle_m hdt.le).trans_eq hmul⟩
        have hsn_dist : |t - sn t| ≤ gridDt T (NT k) := by
          rw [abs_le]; constructor <;> dsimp only [sn] <;> linarith [ht_cell.1, ht_cell.2]
        have hmod_le : 6 * C_mod * logModulus (gridDt T (NT k)) ≤ ε / (4 * scale) := by
          have h2 := hK₂ k ((le_max_right K₁ K₂).trans hk)
          rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (logModulus_nonneg _))] at h2
          exact h2.le
        have h1_int : IntegrableOn (fun x ↦ q1Ext P T (N k) (NT k) (uSeq k) x (sn t) *
            deriv (fun y ↦ η (y, t)) x) (Ico (-P) P) volume :=
          ((((continuous_q1Ext P T (N k) (NT k) (uSeq k)).comp
              (continuous_id.prodMk continuous_const)).mul
            (hdx_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
            ).mono_set Ico_subset_Icc_self
        have h0_int : IntegrableOn (fun x ↦ uLim (x, t) * deriv (fun y ↦ η (y, t)) x)
            (Ico (-P) P) volume :=
          (((hu_cont.comp (continuous_id.prodMk continuous_const)).mul
            (hdx_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
            ).mono_set Ico_subset_Icc_self
        dsimp only [g₁, g₀]
        rw [← integral_sub h1_int h0_int, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt_x : ∀ x ∈ Ico (-P) P,
            ‖q1Ext P T (N k) (NT k) (uSeq k) x (sn t) * deriv (fun y ↦ η (y, t)) x -
              uLim (x, t) * deriv (fun y ↦ η (y, t)) x‖ ≤ Mη * (ε / (2 * scale)) := by
          intro x hx
          have hmod_x := hu_mod k x x (sn t) t hsn_mem (Ioo_subset_Icc_self ht)
          rw [sub_self, abs_zero, logModulus_zero, zero_add,
            abs_sub_comm (q1Ext P T (N k) (NT k) (uSeq k) x t)] at hmod_x
          have hlog_mono : logModulus |t - sn t| ≤ logModulus (gridDt T (NT k)) :=
            monotone_logModulus hsn_dist
          have hunif_x := (hK₁ k ((le_max_left K₁ K₂).trans hk) (x, t)).le
          dsimp only at hunif_x
          rw [Real.dist_eq, abs_sub_comm] at hunif_x
          have hdu_x : |q1Ext P T (N k) (NT k) (uSeq k) x (sn t) - uLim (x, t)| ≤
              ε / (2 * scale) := by
            have htri := abs_sub_le (q1Ext P T (N k) (NT k) (uSeq k) x (sn t))
              (q1Ext P T (N k) (NT k) (uSeq k) x t) (uLim (x, t))
            have hm_nn : 0 ≤ 6 * C_mod := by positivity
            have hmod_dt := mul_le_mul_of_nonneg_left hlog_mono hm_nn
            linarith [show ε / (4 * scale) + ε / (4 * scale) = ε / (2 * scale) by ring]
          rw [Real.norm_eq_abs, show q1Ext P T (N k) (NT k) (uSeq k) x (sn t) *
              deriv (fun y ↦ η (y, t)) x - uLim (x, t) * deriv (fun y ↦ η (y, t)) x =
            (q1Ext P T (N k) (NT k) (uSeq k) x (sn t) - uLim (x, t)) *
              deriv (fun y ↦ η (y, t)) x by ring, abs_mul, mul_comm]
          exact mul_le_mul (hBdx (x, t) ⟨hx, ht⟩) hdu_x (abs_nonneg _) hMη_nn
        have hmono := setIntegral_mono_on (h1_int.sub h0_int).norm
          (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico hpt_x
        refine hmono.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [Real.dist_eq]
      change |(∫ t in Ioo 0 T, g₁ t) - ∫ t in Ioo 0 T, g₀ t| < ε
      rw [← integral_sub hg₁_int hg₀_int]
      have hnorm : |∫ t in Ioo 0 T, (g₁ t - g₀ t)| ≤
          T * (2 * P * (Mη * (ε / (2 * scale)))) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono : ∫ t in Ioo 0 T, ‖(g₁ - g₀) t‖ ≤
            ∫ _ in Ioo 0 T, (2 * P * (Mη * (ε / (2 * scale)))) :=
          setIntegral_mono_on (hg₁_int.sub hg₀_int).norm
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun t ht ↦
            by rw [Real.norm_eq_abs]; exact hdiff_t t ht
        refine hmono.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hT.le]
      have hscale_ge : 2 * P * T * Mη ≤ scale := le_max_left _ _
      calc |∫ t in Ioo 0 T, (g₁ t - g₀ t)|
          ≤ (2 * P * T * Mη) * (ε / (2 * scale)) := by linarith
        _ ≤ scale * (ε / (2 * scale)) :=
            mul_le_mul_of_nonneg_right hscale_ge (div_nonneg hε.le (by positivity))
        _ = ε / 2 := by field_simp [hscale_pos.ne']
        _ < ε := half_lt_self hε
    have ht_lim2 : Tendsto (fun k ↦ ∫ p in Ω, thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 * η p)
        atTop (𝓝 (- ∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1)) := by
      refine hsnap_tend.neg.congr' (Eventually.of_forall fun k ↦ (hseq_eq k).symm)
    have heq_int : ∫ p in Ω, θLim p * η p = - ∫ p in Ω, uLim p * deriv (fun x ↦ η (x, p.2)) p.1 :=
      tendsto_nhds_unique ht_lim ht_lim2
    rw [hwd', neg_neg] at heq_int
    have hcomp_η : IsCompact (tsupport η) := hη_supp
    have hθ_int : IntegrableOn (fun p ↦ θLim p * η p) Ω volume := by
      have hmul : ((tsupport η).indicator θLim • η) = fun p ↦ θLim p * η p := by
        ext p; simp only [smul_eq_mul]
        by_cases hp : p ∈ tsupport η
        · simp [hp]
        · simp [hp, image_eq_zero_of_notMem_tsupport hp]
      have hint := ((integrable_indicator_iff hcomp_η.measurableSet).2
        (hθ_loc.integrableOn_compact_subset hη_sub hcomp_η)).smul_of_top_left
        (hη.continuous.memLp_top_of_hasCompactSupport hη_supp volume)
      rw [hmul] at hint
      exact hint.integrableOn
    have hux_int : IntegrableOn (fun p ↦ uxLim p * η p) Ω volume := by
      have hmul : ((tsupport η).indicator uxLim • η) = fun p ↦ uxLim p * η p := by
        ext p; simp only [smul_eq_mul]
        by_cases hp : p ∈ tsupport η
        · simp [hp]
        · simp [hp, image_eq_zero_of_notMem_tsupport hp]
      have hint := ((integrable_indicator_iff hcomp_η.measurableSet).2
        (hux_loc.integrableOn_compact_subset hη_sub hcomp_η)).smul_of_top_left
        (hη.continuous.memLp_top_of_hasCompactSupport hη_supp volume)
      rw [hmul] at hint
      exact hint.integrableOn
    have hsub_int : ∫ p in Ω₀, η p • (θLim p - uxLim p) =
        (∫ p in Ω, θLim p * η p) - ∫ p in Ω, uxLim p * η p := by
      rw [← integral_sub hθ_int hux_int]
      change ∫ p, η p • (θLim p - uxLim p) ∂(volume.restrict Ω₀) =
        ∫ p, (θLim p * η p - uxLim p * η p) ∂(volume.restrict Ω)
      rw [hμ_eq]
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by
        rw [smul_eq_mul]; ring
    have hset_eq : ∫ p : ℝ × ℝ, η p • (θLim p - uxLim p) =
        ∫ p in Ω₀, η p • (θLim p - uxLim p) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hη_sub hm), zero_smul]
    rw [hset_eq, hsub_int, heq_int, sub_self]
  rw [← hμ_eq]
  filter_upwards [hzero_ae] with p hp; linarith

end Papers.arxiv_2501_18428
