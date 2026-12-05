module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Volterra Picard Solver and Extended Quiescent Rate Helper

This module isolates the radial Volterra Picard iteration `radialVolterraIter`, its limit
`radialVolterra`, Bielecki-weighted Grönwall stability `radialVolterra_stability`, the truncated
extension `hExt`, and shared interval-integral helpers needed for both the quiescent-core profile
`V(r, ρ)` and its variational `ρ`-derivative `Φ'(ρ)` in Junde Wu, Hao Xu, and Yuehong Zhuang,
*Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors*
(`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.hExt`: monotonic Lipschitz extension of `h` below `σ₀`.
- `Papers.arxiv_2501_04212.radialVolterraIter`, `Papers.arxiv_2501_04212.radialVolterra`:
  Picard iteration and limit for the non-singular radial Volterra equation
  `v(r) = a + ∫₀^r τ (∫₀¹ u² G(τ u, v(τ u)) du) dτ`.
- `Papers.arxiv_2501_04212.radialVolterra_stability`: Bielecki-weighted stability bound.

## Source correspondence

- `main.tex`, Section 2.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Extended Rate Function and Integral Helpers -/

/-- Constant extension `h(max σ₀ s)` of `h` below `σ₀`. -/
def hExt (h : ℝ → ℝ) (σ₀ s : ℝ) : ℝ := h (max σ₀ s)

theorem hExt_def (h : ℝ → ℝ) (σ₀ s : ℝ) : hExt h σ₀ s = h (max σ₀ s) := rfl

@[simp, grind =]
theorem hExt_eq_h {h : ℝ → ℝ} {σ₀ s : ℝ} (hs : σ₀ ≤ s) : hExt h σ₀ s = h s := by
  simp [hExt_def, max_eq_right hs]

theorem hExt_nonneg {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (s : ℝ) : 0 ≤ hExt h σ₀ s :=
  hA1.h_nonneg (le_max_left σ₀ s)

theorem hExt_monotone {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : Monotone (hExt h σ₀) := fun x y hxy ↦
  hA1.strictMonoOn_h.monotoneOn (le_max_left σ₀ x) (le_max_left σ₀ y) (max_le_max le_rfl hxy)

theorem hExt_continuous {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : Continuous (hExt h σ₀) :=
  hA1.contDiffOn_h.continuousOn.comp_continuous (continuous_const.max continuous_id)
    fun x ↦ le_max_left σ₀ x

private lemma abs_max_sub_max_le (σ₀ x y : ℝ) : |max σ₀ x - max σ₀ y| ≤ |x - y| := by
  rw [abs_le]; rcases le_total σ₀ x with hx | hx <;> rcases le_total σ₀ y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [le_abs_self (x - y)]⟩
  · simp only [max_eq_right hx, max_eq_left hy]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · simp only [max_eq_left hx, max_eq_right hy]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [max_eq_left hx, max_eq_left hy]

theorem hExt_lipschitz {f h : ℝ → ℝ} {σ₀ σQ : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) :
    ∃ Mh : ℝ, 0 ≤ Mh ∧ (∀ s ∈ Ici σ₀, |derivWithin h (Ici σ₀) s| ≤ Mh) ∧
      ∀ x y : ℝ, |hExt h σ₀ x - hExt h σ₀ y| ≤ Mh * |x - y| := by
  obtain ⟨Mh, hMh0, hMh⟩ := hA1.bdd_deriv_h
  refine ⟨Mh, hMh0, hMh, fun x y ↦ ?_⟩
  have hlip := (convex_Ici σ₀).norm_image_sub_le_of_norm_derivWithin_le
    (hA1.contDiffOn_h.differentiableOn one_ne_zero) hMh (le_max_left σ₀ y) (le_max_left σ₀ x)
  simp only [Real.norm_eq_abs] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le σ₀ x y) hMh0)

theorem derivWithin_h_nonneg {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) {s : ℝ} (_hs : s ∈ Ici σ₀) :
    0 ≤ derivWithin h (Ici σ₀) s :=
  hA1.strictMonoOn_h.monotoneOn.derivWithin_nonneg

theorem continuousOn_derivWithin_h {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : ContinuousOn (derivWithin h (Ici σ₀)) (Ici σ₀) :=
  hA1.contDiffOn_h.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl

theorem hasDerivAt_h_of_gt {f h : ℝ → ℝ} {σ₀ σQ s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hs : σ₀ < s) :
    HasDerivAt h (derivWithin h (Ici σ₀) s) s := by
  have hmem : Ici σ₀ ∈ 𝓝 s := mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hs⟩
  exact ((hA1.contDiffOn_h.differentiableOn one_ne_zero).differentiableAt
    hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm

private lemma integral_sq_mul_const (r c : ℝ) : ∫ s in (0 : ℝ)..r, s ^ 2 * c = r ^ 3 / 3 * c := by
  rw [intervalIntegral.integral_mul_const, integral_pow]; ring

theorem continuousOn_integral_unit {F : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ Icc 0 1)) (hs_comp : IsCompact s) :
    ContinuousOn (fun τ ↦ ∫ u in (0 : ℝ)..1, F τ u) s := by
  have hunif := (hs_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]; intro τ hτ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun τ' hτ' hττ' ↦ ?_⟩
  have hc1 : ContinuousOn (F τ') (Icc 0 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hτ', hu⟩
  have hc2 : ContinuousOn (F τ) (Icc 0 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hτ, hu⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (hc1.intervalIntegrable_of_Icc zero_le_one) (hc2.intervalIntegrable_of_Icc zero_le_one)]
  have habs : |∫ u in (0 : ℝ)..1, (F τ' u - F τ u)| ≤ ε / 2 :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        ((hc1.fun_sub hc2).abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun u hu ↦
        (hdist (τ', u) ⟨hτ', hu⟩ (τ, u) ⟨hτ, hu⟩
          (by simpa [Prod.dist_eq, Real.dist_eq] using hττ')).le).trans_eq (by simp))
  linarith

theorem continuousOn_unit_slice {G : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {s T τ : ℝ}
    (hτ : τ ∈ Icc 0 s) (hs : s ≤ T) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun u ↦ G (τ * u) (v (τ * u))) (Icc 0 1) := by
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, τ * u ∈ Icc 0 T := fun u hu ↦
    ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hs)⟩
  exact hG.comp ((continuousOn_const.mul continuousOn_id).prodMk
    (hv.comp (continuousOn_const.mul continuousOn_id) hm)) fun u hu ↦ ⟨hm u hu, trivial⟩

theorem continuousOn_radialVolterraKernel {G : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T : ℝ}
    (_hT : 0 ≤ T) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (v (τ * u))) (Icc 0 T) := by
  refine continuousOn_id.mul (continuousOn_integral_unit ?_ isCompact_Icc)
  have hm : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1, p.1 * p.2 ∈ Icc 0 T := fun p hp ↦
    ⟨mul_nonneg hp.1.1 hp.2.1, (mul_le_of_le_one_right hp.1.1 hp.2.2).trans hp.1.2⟩
  exact (continuousOn_snd.pow 2).mul (hG.comp ((continuousOn_fst.mul continuousOn_snd).prodMk
    (hv.comp (continuousOn_fst.mul continuousOn_snd) hm)) fun p hp ↦ ⟨hm p hp, trivial⟩)

theorem continuousOn_primitive_Icc {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (Icc 0 T) := by
  have hi : IntegrableOn g (Icc 0 T) volume := hg.integrableOn_Icc
  rw [← uIcc_of_le hT] at hi
  have hp := intervalIntegral.continuousOn_primitive_interval hi
  rwa [uIcc_of_le hT] at hp

private lemma bielecki_volterra_bound {e : ℝ → ℝ} {T C₀ K₁ : ℝ}
    (hT : 0 ≤ T) (_hC₀ : 0 ≤ C₀) (hK₁ : 0 ≤ K₁) (he : ContinuousOn e (Icc 0 T))
    (hineq : ∀ r ∈ Icc 0 T,
      |e r| ≤ C₀ + K₁ * ∫ τ in (0 : ℝ)..r, ∫ u in (0 : ℝ)..1, |e (τ * u)|) :
    ∀ r ∈ Icc 0 T, |e r| ≤ 2 * C₀ * Real.exp (2 * (K₁ + 1) * r) := by
  let L : ℝ := 2 * (K₁ + 1); have hL_pos : 0 < L := by dsimp [L]; linarith
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * |e r|
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul he.abs
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hφ_cont
  let M : ℝ := φ r₀; have hM_nn : 0 ≤ M := by dsimp [M, φ]; positivity
  have hbound : ∀ s ∈ Icc 0 T, |e s| ≤ M * Real.exp (L * s) := fun s hs ↦
    (by rw [← mul_assoc, ← Real.exp_add]; simp :
      |e s| = Real.exp (L * s) * (Real.exp (-L * s) * |e s|)).symm ▸
      ((mul_le_mul_of_nonneg_left (hmax hs) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  have hM_step : ∀ r ∈ Icc 0 T, φ r ≤ C₀ + (1 / 2 : ℝ) * M := fun r hr ↦ by
    have hτ_cont : ContinuousOn (fun τ ↦ ∫ u in (0 : ℝ)..1, |e (τ * u)|) (Icc 0 r) :=
      continuousOn_integral_unit (he.abs.comp (continuousOn_fst.mul continuousOn_snd) fun p hp ↦
        ⟨mul_nonneg hp.1.1 hp.2.1, (mul_le_of_le_one_right hp.1.1 hp.2.2).trans
          (hp.1.2.trans hr.2)⟩) isCompact_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ Real.exp (L * τ) / L) (f' := fun τ ↦ Real.exp (L * τ)) (a := 0) (b := r)
      (fun τ _ ↦ by simpa [mul_comm, mul_div_cancel_left₀ _ hL_pos.ne'] using
        ((hasDerivAt_id τ).const_mul L).exp.div_const L)
      ((by fun_prop : ContinuousOn (fun τ ↦ Real.exp (L * τ)) (Icc 0 r)).intervalIntegrable_of_Icc
        hr.1)
    have hint_le : ∫ τ in (0 : ℝ)..r, (∫ u in (0 : ℝ)..1, |e (τ * u)|) ≤
        M / L * (Real.exp (L * r) - 1) := by
      have hm := intervalIntegral.integral_mono_on hr.1
        (hτ_cont.intervalIntegrable_of_Icc (μ := volume) hr.1)
        ((by fun_prop : ContinuousOn (fun τ ↦ M * Real.exp (L * τ)) (Icc 0 r)
          ).intervalIntegrable_of_Icc (μ := volume) hr.1) fun τ hτ ↦ by
        have huc : ContinuousOn (fun u : ℝ ↦ |e (τ * u)|) (Icc 0 1) :=
          he.abs.comp (continuousOn_const.mul continuousOn_id) fun (u : ℝ) (hu : u ∈ Icc 0 1) ↦
            ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hr.2)⟩
        exact (intervalIntegral.integral_mono_on zero_le_one
          (huc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun u hu ↦
          (hbound _ ⟨mul_nonneg hτ.1 hu.1,
            (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hr.2)⟩).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hτ.1 hu.2) hL_pos.le)) hM_nn)).trans_eq (by simp)
      rw [intervalIntegral.integral_const_mul, hftc] at hm
      refine hm.trans_eq ?_; simp only [mul_zero, Real.exp_zero]; ring
    have hKL : K₁ / L ≤ 1 / 2 := by
      dsimp [L]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hK_le : K₁ * (M / L * (Real.exp (L * r) - 1)) ≤ (1 / 2 : ℝ) * M * Real.exp (L * r) :=
      (by ring : K₁ * (M / L * (Real.exp (L * r) - 1)) =
        (K₁ / L) * M * (Real.exp (L * r) - 1)).symm ▸
        mul_le_mul (mul_le_mul_of_nonneg_right hKL hM_nn) (by linarith)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL_pos.le hr.1))) (by positivity)
    have h_er := (hineq r hr).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hint_le hK₁).trans hK_le))
    have hexp_le : Real.exp (-L * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1, hL_pos.le])
    calc φ r = Real.exp (-L * r) * |e r| := rfl
      _ ≤ Real.exp (-L * r) * (C₀ + (1 / 2 : ℝ) * M * Real.exp (L * r)) :=
          mul_le_mul_of_nonneg_left h_er (Real.exp_pos _).le
      _ = Real.exp (-L * r) * C₀ + (1 / 2 : ℝ) * M := by
          rw [mul_add, ← mul_assoc (Real.exp (-L * r)), mul_comm (Real.exp (-L * r)) ((1 / 2) * M),
            mul_assoc ((1 / 2) * M), ← Real.exp_add]; simp [mul_comm]
      _ ≤ 1 * C₀ + (1 / 2 : ℝ) * M := by gcongr
      _ = C₀ + (1 / 2 : ℝ) * M := by ring
  have hM_le : M ≤ 2 * C₀ := by linarith [hM_step r₀ hr₀]
  intro r hr; exact (hbound r hr).trans (mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le)

theorem r_mul_integral_unit_sq (F : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * (∫ u in (0 : ℝ)..1, u ^ 2 * F (r * u)) =
      (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * F s := by
  have hconv : ∫ u in (0 : ℝ)..1, u ^ 2 * F (r * u) =
      (1 / r ^ 2) * ∫ u in (0 : ℝ)..1, (r * u) ^ 2 * F (r * u) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; field_simp [hr]
  have hsub := intervalIntegral.integral_comp_mul_left (fun s ↦ s ^ 2 * F s) (c := r) hr
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub; rw [hconv, hsub]; field_simp [hr]

/-! ### 2. General Radial Volterra Picard Solver and Stability -/

/-- Picard iterate for `v(r) = a + ∫₀^r τ (∫₀¹ u² G(τ u, v(τ u)) du) dτ`. -/
noncomputable def radialVolterraIter (G : ℝ → ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => a
  | n + 1, r => a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterraIter G a n (τ * u))

@[simp]
theorem radialVolterraIter_zero (G : ℝ → ℝ → ℝ) (a r : ℝ) :
    radialVolterraIter G a 0 r = a := rfl

theorem radialVolterraIter_succ (G : ℝ → ℝ → ℝ) (a : ℝ) (n : ℕ) (r : ℝ) :
    radialVolterraIter G a (n + 1) r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterraIter G a n (τ * u)) := rfl

/-- Telescoping Picard limit of `radialVolterraIter`. -/
noncomputable def radialVolterra (G : ℝ → ℝ → ℝ) (a r : ℝ) : ℝ :=
  a + ∑' n : ℕ, (radialVolterraIter G a (n + 1) |r| - radialVolterraIter G a n |r|)

theorem radialVolterra_def (G : ℝ → ℝ → ℝ) (a r : ℝ) :
    radialVolterra G a r =
      a + ∑' n : ℕ, (radialVolterraIter G a (n + 1) |r| - radialVolterraIter G a n |r|) := rfl

theorem continuousOn_radialVolterraIter {G : ℝ → ℝ → ℝ} {a T : ℝ}
    (hT : 0 ≤ T) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ)) :
    ∀ n : ℕ, ContinuousOn (radialVolterraIter G a n) (Icc 0 T)
  | 0 => continuousOn_const
  | n + 1 => continuousOn_const.add (continuousOn_primitive_Icc hT
      (continuousOn_radialVolterraKernel hT hG (continuousOn_radialVolterraIter hT hG (a := a) n)))

private lemma radialVolterra_step_diff_le {G₁ G₂ : ℝ → ℝ → ℝ} {v₁ v₂ : ℝ → ℝ}
    {τ C : ℝ} (hτ : 0 ≤ τ)
    (h1 : ContinuousOn (fun u ↦ G₁ (τ * u) (v₁ (τ * u))) (Icc 0 1))
    (h2 : ContinuousOn (fun u ↦ G₂ (τ * u) (v₂ (τ * u))) (Icc 0 1))
    (hle : ∀ u ∈ Icc (0 : ℝ) 1, |G₁ (τ * u) (v₁ (τ * u)) - G₂ (τ * u) (v₂ (τ * u))| ≤ C) :
    |(τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) -
      (τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u)))| ≤ (τ / 3) * C := by
  have hu1 : ContinuousOn (fun u ↦ u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) (Icc 0 1) :=
    (continuousOn_id.pow 2).mul h1
  have hu2 : ContinuousOn (fun u ↦ u ^ 2 * G₂ (τ * u) (v₂ (τ * u))) (Icc 0 1) :=
    (continuousOn_id.pow 2).mul h2
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (hu1.intervalIntegrable_of_Icc zero_le_one) (hu2.intervalIntegrable_of_Icc zero_le_one),
    abs_mul, abs_of_nonneg hτ]
  have hiu : |∫ u in (0 : ℝ)..1,
      (u ^ 2 * G₁ (τ * u) (v₁ (τ * u)) - u ^ 2 * G₂ (τ * u) (v₂ (τ * u)))| ≤ (1 / 3 : ℝ) * C :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        ((hu1.fun_sub hu2).abs.intervalIntegrable_of_Icc zero_le_one)
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * C) (Icc 0 1)).intervalIntegrable_of_Icc
          zero_le_one)
        fun u hu ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u)]
          exact mul_le_mul_of_nonneg_left (hle u hu) (sq_nonneg u)).trans_eq
        (by rw [integral_sq_mul_const]; ring))
  exact (mul_le_mul_of_nonneg_left hiu hτ).trans_eq (by ring)

private lemma radialVolterraIter_diff_le {G : ℝ → ℝ → ℝ} {a T M B : ℝ}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, |G s y₁ - G s y₂| ≤ M * |y₁ - y₂|)
    (hB : ∀ s ∈ Icc 0 T, |G s a| ≤ B) :
    ∀ n : ℕ, ∀ r ∈ Icc 0 T,
      |radialVolterraIter G a (n + 1) r - radialVolterraIter G a n r| ≤
        (T ^ 2 / 6 * B) * (M * T * r) ^ n / (n.factorial : ℝ)
  | 0, r, hr => by
    simp only [radialVolterraIter, add_sub_cancel_left]
    have hcont := continuousOn_radialVolterraKernel hr.1
      (hG.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
      (continuousOn_const (c := a))
    calc |∫ τ in (0 : ℝ)..r, τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) a|
        ≤ ∫ τ in (0 : ℝ)..r, τ / 3 * B :=
          (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
            (intervalIntegral.integral_mono_on hr.1 (hcont.abs.intervalIntegrable_of_Icc hr.1)
              ((by fun_prop : ContinuousOn (fun τ : ℝ ↦ τ / 3 * B) (Icc 0 r)
                ).intervalIntegrable_of_Icc hr.1) fun τ hτ ↦ by
                simpa using radialVolterra_step_diff_le (G₁ := G) (G₂ := fun _ _ ↦ 0)
                  (v₁ := fun _ ↦ a) (v₂ := fun _ ↦ 0) hτ.1
                  (continuousOn_unit_slice hτ hr.2 hG continuousOn_const) continuousOn_const
                  fun u hu ↦ by simpa using hB (τ * u) ⟨mul_nonneg hτ.1 hu.1,
                    (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hr.2)⟩)
      _ = r ^ 2 / 6 * B := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id]; ring
      _ ≤ (T ^ 2 / 6 * B) * (M * T * r) ^ 0 / (Nat.factorial 0 : ℝ) := by
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
          gcongr; exacts [hr.1, hr.2]
  | n + 1, r, hr => by
    have ih := radialVolterraIter_diff_le hT hM0 hB0 hG hlip hB n
    have hc1 := continuousOn_radialVolterraIter hT hG (a := a) (n + 1)
    have hc0 := continuousOn_radialVolterraIter hT hG (a := a) n
    let f1 : ℝ → ℝ := fun τ ↦
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterraIter G a (n + 1) (τ * u))
    let f0 : ℝ → ℝ := fun τ ↦
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterraIter G a n (τ * u))
    have hf1 := continuousOn_radialVolterraKernel hr.1
      (hG.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
      (hc1.mono (Icc_subset_Icc_right hr.2))
    have hf0 := continuousOn_radialVolterraKernel hr.1
      (hG.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
      (hc0.mono (Icc_subset_Icc_right hr.2))
    let C₀ := T ^ 2 / 6 * B
    have heq_sub : radialVolterraIter G a (n + 2) r - radialVolterraIter G a (n + 1) r =
        ∫ τ in (0 : ℝ)..r, (f1 τ - f0 τ) := by
      change (a + ∫ τ in (0 : ℝ)..r, f1 τ) - (a + ∫ τ in (0 : ℝ)..r, f0 τ) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hf1.intervalIntegrable_of_Icc hr.1) (hf0.intervalIntegrable_of_Icc hr.1)]
    rw [show n + 1 + 1 = n + 2 from rfl, heq_sub]
    calc |∫ τ in (0 : ℝ)..r, (f1 τ - f0 τ)|
        ≤ ∫ τ in (0 : ℝ)..r, C₀ * (M * T) ^ (n + 1) / (n.factorial : ℝ) * τ ^ n :=
          (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
            (intervalIntegral.integral_mono_on hr.1
              ((hf1.fun_sub hf0).abs.intervalIntegrable_of_Icc hr.1)
              ((by fun_prop : ContinuousOn (fun τ : ℝ ↦
                C₀ * (M * T) ^ (n + 1) / (n.factorial : ℝ) * τ ^ n) (Icc 0 r)
                ).intervalIntegrable_of_Icc hr.1) fun τ hτ ↦ by
                have hm : ∀ u ∈ Icc (0 : ℝ) 1, τ * u ∈ Icc 0 T := fun u hu ↦
                  ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hr.2)⟩
                have hsd := radialVolterra_step_diff_le hτ.1
                  (continuousOn_unit_slice hτ hr.2 hG hc1)
                  (continuousOn_unit_slice hτ hr.2 hG hc0)
                  (C := M * (C₀ * (M * T * τ) ^ n / (n.factorial : ℝ))) fun u hu ↦
                    (hlip _ (hm u hu) _ _).trans (mul_le_mul_of_nonneg_left ((ih _ (hm u hu)).trans
                      (by gcongr
                          · exact mul_nonneg (mul_nonneg hM0 hT) (mul_nonneg hτ.1 hu.1)
                          · exact mul_le_of_le_one_right hτ.1 hu.2)) hM0)
                have hnn : 0 ≤ M * (C₀ * (M * T * τ) ^ n / (n.factorial : ℝ)) := by
                  have : 0 ≤ M * T * τ := mul_nonneg (mul_nonneg hM0 hT) hτ.1; positivity
                have hτT : τ / 3 ≤ T := by linarith [hτ.2.trans hr.2, hT]
                exact hsd.trans ((mul_le_mul_of_nonneg_right hτT hnn).trans_eq
                  (by rw [mul_pow, pow_succ]; ring)))
      _ = C₀ * (M * T * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one, mul_pow, mul_pow]
          simp; field_simp; ring

theorem tendstoUniformlyOn_radialVolterraIter {G : ℝ → ℝ → ℝ} {a T M : ℝ}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, |G s y₁ - G s y₂| ≤ M * |y₁ - y₂|) :
    TendstoUniformlyOn (radialVolterraIter G a) (radialVolterra G a) atTop (Icc 0 T) := by
  have hB_cont : ContinuousOn (fun s ↦ |G s a|) (Icc 0 T) :=
    (hG.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩).abs
  obtain ⟨sB, _, hsB_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hB_cont
  let C₀ := T ^ 2 / 6 * |G sB a|; have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let u : ℕ → ℝ := fun n ↦ C₀ * (M * T ^ 2) ^ n / (n.factorial : ℝ)
  have hu : Summable u := by
    simpa [u, mul_div_assoc] using (Real.summable_pow_div_factorial (M * T ^ 2)).mul_left C₀
  have hbound : ∀ n r, r ∈ Icc 0 T →
      ‖radialVolterraIter G a (n + 1) r - radialVolterraIter G a n r‖ ≤ u n := fun n r hr ↦ by
    rw [Real.norm_eq_abs]
    exact (radialVolterraIter_diff_le hT hM0 (abs_nonneg _) hG hlip
      (fun _ hs ↦ hsB_max hs) n r hr).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hM0 hT) hr.1)
          ((mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hM0 hT)).trans_eq (by ring)) n) hC₀_nn)
        (Nat.cast_nonneg _))
  have ht := tendstoUniformlyOn_tsum_nat hu hbound
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢; intro ε hε
  filter_upwards [ht ε hε] with n hn r hr
  have hsum := Finset.sum_range_sub (fun k ↦ radialVolterraIter G a k r) n
  change ∑ k ∈ Finset.range n, (radialVolterraIter G a (k + 1) r - radialVolterraIter G a k r) =
    radialVolterraIter G a n r - a at hsum
  rw [Real.dist_eq, radialVolterra_def, abs_of_nonneg hr.1]
  have h_eq : (a + ∑' k : ℕ, (radialVolterraIter G a (k + 1) r - radialVolterraIter G a k r)) -
      radialVolterraIter G a n r =
      (∑' k : ℕ, (radialVolterraIter G a (k + 1) r - radialVolterraIter G a k r)) +
        ∑ k ∈ Finset.range n, radialVolterraIter G a k r -
        ∑ k ∈ Finset.range n, radialVolterraIter G a (k + 1) r := by
    rw [Finset.sum_sub_distrib] at hsum; linarith
  rw [h_eq]; simpa [Real.dist_eq] using hn r hr

theorem continuousOn_radialVolterra {G : ℝ → ℝ → ℝ} {a T M : ℝ}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, |G s y₁ - G s y₂| ≤ M * |y₁ - y₂|) :
    ContinuousOn (radialVolterra G a) (Icc 0 T) :=
  (tendstoUniformlyOn_radialVolterraIter hT hM0 hG hlip (a := a)).continuousOn
    (Eventually.of_forall (continuousOn_radialVolterraIter hT hG (a := a))).frequently

theorem radialVolterra_integral_eq {G : ℝ → ℝ → ℝ} {a T M : ℝ}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, |G s y₁ - G s y₂| ≤ M * |y₁ - y₂|) :
    ∀ r ∈ Icc 0 T, radialVolterra G a r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterra G a (τ * u)) := by
  intro r hr
  have ht := tendstoUniformlyOn_radialVolterraIter hT hM0 hG hlip (a := a)
  have hW := continuousOn_radialVolterra hT hM0 hG hlip (a := a)
  have hRHS_lim : Tendsto
      (fun n ↦ a + ∫ τ in (0 : ℝ)..r,
        τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterraIter G a n (τ * u)))
      atTop (𝓝 (a + ∫ τ in (0 : ℝ)..r,
        τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G (τ * u) (radialVolterra G a (τ * u)))) := by
    refine tendsto_const_nhds.add ?_; rw [Metric.tendsto_atTop]; intro ε hε
    let δ := ε / (r ^ 2 / 6 * M + 1); have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp ht) δ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_bound : ∀ s ∈ Icc 0 r, |radialVolterraIter G a n s - radialVolterra G a s| ≤ δ :=
      fun s hs ↦ by simpa [Real.dist_eq, abs_sub_comm] using (hN n hn s ⟨hs.1, hs.2.trans hr.2⟩).le
    have hfn := continuousOn_radialVolterraKernel hr.1
      (hG.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
      ((continuousOn_radialVolterraIter hT hG (a := a) n).mono (Icc_subset_Icc_right hr.2))
    have hfW := continuousOn_radialVolterraKernel hr.1
      (hG.mono (Set.prod_mono (Icc_subset_Icc_right hr.2) Subset.rfl))
      (hW.mono (Icc_subset_Icc_right hr.2))
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (hfn.intervalIntegrable_of_Icc hr.1) (hfW.intervalIntegrable_of_Icc hr.1)]
    calc |∫ τ in (0 : ℝ)..r, _ - _|
        ≤ ∫ τ in (0 : ℝ)..r, τ / 3 * (M * δ) :=
          (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
            (intervalIntegral.integral_mono_on hr.1
              ((hfn.fun_sub hfW).abs.intervalIntegrable_of_Icc hr.1)
              ((by fun_prop : ContinuousOn (fun τ : ℝ ↦ τ / 3 * (M * δ)) (Icc 0 r)
                ).intervalIntegrable_of_Icc hr.1) fun τ hτ ↦
                radialVolterra_step_diff_le hτ.1
                  (continuousOn_unit_slice hτ hr.2 hG
                    (continuousOn_radialVolterraIter hT hG (a := a) n))
                  (continuousOn_unit_slice hτ hr.2 hG hW) fun u hu ↦
                  (hlip _ ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans
                    (hτ.2.trans hr.2)⟩ _ _).trans (mul_le_mul_of_nonneg_left
                    (hn_bound _ ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans
                      hτ.2⟩) hM0))
      _ = (r ^ 2 / 6 * M) * δ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id]; ring
      _ < ε := by dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hLHS_lim : Tendsto (fun n ↦ radialVolterraIter G a (n + 1) r) atTop
      (𝓝 (radialVolterra G a r)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp ht) ε hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq, abs_sub_comm] using hN (k + 1) (Nat.le_succ_of_le hk) r hr
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun _ ↦ rfl)

theorem radialVolterra_stability {G₁ G₂ : ℝ → ℝ → ℝ} {v₁ v₂ : ℝ → ℝ}
    {a₁ a₂ T M C₀ ε : ℝ} (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hε0 : 0 ≤ ε)
    (ha : |a₁ - a₂| ≤ C₀) (hG₁_cont : ContinuousOn (Function.uncurry G₁) (Icc 0 T ×ˢ univ))
    (hG₂_cont : ContinuousOn (fun s ↦ G₂ s (v₂ s)) (Icc 0 T))
    (hv₁_cont : ContinuousOn v₁ (Icc 0 T)) (hv₂_cont : ContinuousOn v₂ (Icc 0 T))
    (hlip : ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, |G₁ s y₁ - G₁ s y₂| ≤ M * |y₁ - y₂|)
    (hpert : ∀ s ∈ Icc 0 T, |G₁ s (v₂ s) - G₂ s (v₂ s)| ≤ ε)
    (hv₁_eq : ∀ r ∈ Icc 0 T, v₁ r = a₁ + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₁ (τ * u) (v₁ (τ * u)))
    (hv₂_eq : ∀ r ∈ Icc 0 T, v₂ r = a₂ + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u))) :
    ∀ r ∈ Icc 0 T, |v₁ r - v₂ r| ≤ 2 * (C₀ + T ^ 2 / 2 * ε) * Real.exp (2 * (M * T + 1) * r) := by
  let e : ℝ → ℝ := fun s ↦ v₁ s - v₂ s
  have he_cont : ContinuousOn e (Icc 0 T) := hv₁_cont.fun_sub hv₂_cont
  refine bielecki_volterra_bound hT (by positivity) (mul_nonneg hM0 hT) he_cont fun s hs ↦ ?_
  have hf1 := continuousOn_radialVolterraKernel hs.1
    (hG₁_cont.mono (Set.prod_mono (Icc_subset_Icc_right hs.2) Subset.rfl))
    (hv₁_cont.mono (Icc_subset_Icc_right hs.2))
  have hf2 : ContinuousOn
      (fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u))) (Icc 0 s) := by
    refine continuousOn_id.mul (continuousOn_integral_unit ?_ isCompact_Icc)
    refine (continuousOn_snd.pow 2).mul (hG₂_cont.comp (continuousOn_fst.mul continuousOn_snd) ?_)
    rintro ⟨τ, u⟩ ⟨hτ, hu⟩
    exact ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hs.2)⟩
  have hτ_e : ContinuousOn (fun τ ↦ ∫ u in (0 : ℝ)..1, |e (τ * u)|) (Icc 0 s) :=
    continuousOn_integral_unit (he_cont.abs.comp (continuousOn_fst.mul continuousOn_snd)
      fun p hp ↦ ⟨mul_nonneg hp.1.1 hp.2.1,
        (mul_le_of_le_one_right hp.1.1 hp.2.2).trans (hp.1.2.trans hs.2)⟩) isCompact_Icc
  have hstep : ∀ τ ∈ Icc 0 s,
      |(τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) -
        (τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u)))| ≤
        τ * ε + (M * T) * ∫ u in (0 : ℝ)..1, |e (τ * u)| := fun τ hτ ↦ by
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, τ * u ∈ Icc 0 T := fun u hu ↦
      ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hs.2)⟩
    have hu1 : ContinuousOn (fun u ↦ u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) (Icc 0 1) :=
      (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ hs.2 hG₁_cont hv₁_cont)
    have hu2 : ContinuousOn (fun u ↦ u ^ 2 * G₂ (τ * u) (v₂ (τ * u))) (Icc 0 1) :=
      (continuousOn_id.pow 2).mul (hG₂_cont.comp (continuousOn_const.mul continuousOn_id) hm)
    have hue : ContinuousOn (fun u ↦ |e (τ * u)|) (Icc 0 1) :=
      he_cont.abs.comp (continuousOn_const.mul continuousOn_id) hm
    rw [← mul_sub τ, ← intervalIntegral.integral_sub
      (hu1.intervalIntegrable_of_Icc zero_le_one) (hu2.intervalIntegrable_of_Icc zero_le_one),
      abs_mul, abs_of_nonneg hτ.1]
    have hiu2 : ContinuousOn (fun u : ℝ ↦ M * |e (τ * u)|) (Icc 0 1) := continuousOn_const.mul hue
    have hsum_c : ContinuousOn (fun u : ℝ ↦ ε + M * |e (τ * u)|) (Icc 0 1) :=
      continuousOn_const.add hiu2
    have hiu : |∫ u in (0 : ℝ)..1,
        (u ^ 2 * G₁ (τ * u) (v₁ (τ * u)) - u ^ 2 * G₂ (τ * u) (v₂ (τ * u)))| ≤
        ε + M * ∫ u in (0 : ℝ)..1, |e (τ * u)| :=
      (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one
          ((hu1.fun_sub hu2).abs.intervalIntegrable_of_Icc zero_le_one)
          (hsum_c.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦ by
            have hu2' : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
            have heq : u ^ 2 * G₁ (τ * u) (v₁ (τ * u)) - u ^ 2 * G₂ (τ * u) (v₂ (τ * u)) =
                u ^ 2 * (G₁ (τ * u) (v₁ (τ * u)) - G₁ (τ * u) (v₂ (τ * u)) +
                  (G₁ (τ * u) (v₂ (τ * u)) - G₂ (τ * u) (v₂ (τ * u)))) := by ring
            rw [heq, abs_mul, abs_of_nonneg (sq_nonneg u)]
            calc u ^ 2 * |_| ≤ 1 * (M * |e (τ * u)| + ε) := mul_le_mul hu2'
                  ((abs_add_le _ _).trans (add_le_add (hlip _ (hm u hu) _ _)
                    (hpert _ (hm u hu)))) (abs_nonneg _) zero_le_one
              _ = ε + M * |e (τ * u)| := by ring).trans_eq (by
            rw [intervalIntegral.integral_add
              (continuousOn_const.intervalIntegrable_of_Icc zero_le_one)
              (hiu2.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const_mul]
            simp))
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..1, |e (τ * u)| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hMT_le : M * τ * ∫ u in (0 : ℝ)..1, |e (τ * u)| ≤
        M * T * ∫ u in (0 : ℝ)..1, |e (τ * u)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ.2.trans hs.2) hM0) hint_nn
    calc τ * |∫ u in (0 : ℝ)..1, _| ≤ τ * (ε + M * ∫ u in (0 : ℝ)..1, |e (τ * u)|) :=
          mul_le_mul_of_nonneg_left hiu hτ.1
      _ = τ * ε + M * τ * ∫ u in (0 : ℝ)..1, |e (τ * u)| := by ring
      _ ≤ τ * ε + (M * T) * ∫ u in (0 : ℝ)..1, |e (τ * u)| := by linarith
  have hi1 := (by fun_prop : ContinuousOn (fun τ : ℝ ↦ τ * ε) (Icc 0 s)).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  have hi2 : IntervalIntegrable (fun τ ↦ (M * T) * ∫ u in (0 : ℝ)..1, |e (τ * u)|) volume 0 s :=
    (continuousOn_const.mul hτ_e).intervalIntegrable_of_Icc hs.1
  have hsub : |∫ τ in (0 : ℝ)..s,
      ((τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) -
        (τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u))))| ≤
      (s ^ 2 / 2) * ε + (M * T) * ∫ τ in (0 : ℝ)..s, ∫ u in (0 : ℝ)..1, |e (τ * u)| :=
    (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
      ((intervalIntegral.integral_mono_on hs.1
        ((hf1.fun_sub hf2).abs.intervalIntegrable_of_Icc hs.1) (hi1.add hi2) hstep).trans_eq (by
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
          integral_id, intervalIntegral.integral_const_mul]; ring))
  have hsT : s ^ 2 / 2 * ε ≤ T ^ 2 / 2 * ε := by gcongr; exacts [hs.1, hs.2]
  have hes : e s = (a₁ - a₂) + ∫ τ in (0 : ℝ)..s,
      ((τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₁ (τ * u) (v₁ (τ * u))) -
        (τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (v₂ (τ * u)))) := by
    dsimp [e]; rw [hv₁_eq s hs, hv₂_eq s hs, add_sub_add_comm, ← intervalIntegral.integral_sub
      (hf1.intervalIntegrable_of_Icc hs.1) (hf2.intervalIntegrable_of_Icc hs.1)]
  change |e s| ≤ _
  rw [hes]
  exact (abs_add_le _ _).trans ((add_le_add ha hsub).trans (by linarith))

end Papers.arxiv_2501_04212
