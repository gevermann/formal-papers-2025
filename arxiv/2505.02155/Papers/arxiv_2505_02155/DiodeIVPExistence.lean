module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02155.DiodeSystem
public import Papers.arxiv_2505_02155.EffectivePotential
public import Papers.arxiv_2505_02155.Errata

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Existence for the Magnetically Insulated Diode Initial Value Problem

Proves local existence of solutions `(u, v)` to the magnetically insulated diode initial value
problem `IsDiodeIVPSol` on `[0, ε)` for all positive current densities `j_x > 0` and arbitrary
magnetic cathode slopes `β : ℝ`, together with concrete `j_x = 1, β = 1` inhabitation witnesses
instantiating the compiled-source discrepancies refutations in `Errata`.

## Main declarations

- `diodeIVPY0`, `diodeIVPY0_def`, `diodeIVPEps`, `diodeIVPEps_def`:
  canonical small positive effective-potential cutoff `y₀ = min (1 / 2) (1 / (2 * (|γ| + 1)))`
  and local existence horizon `ε = quadTime j_x γ y₀ > 0` for `γ = β ^ 2 / (2 * j_x)`.
- `exists_isDiodeIVPSol`:
  for every `j_x > 0` and `β : ℝ`, there exist `ε > 0` and `u, v : ℝ → ℝ` such that
  `IsDiodeIVPSol j_x β ε u v`.
- `exists_erratum_gamma_sign_witness`, `exists_erratum_first_order_witness`:
  concrete `j_x = 1, β = 1` witnesses demonstrating non-vacuous inhabitation of
  `erratum_gamma_sign_refutation` and `erratum_first_order_near_zero_refutation`.

## Source correspondence

- Section 3, Definition 3.1 (lines 169–177) and Proposition `\ref{prop:effectivePot}`
  (lines 179–189) of `sidsin1251arxivNEW.tex`: non-vacuity and local existence of solutions
  `IsDiodeIVPSol j_x β ε u v` to the diode IVP `\eqref{31}`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2505_02155

/-- Cutoff effective-potential amplitude `y₀ = min (1 / 2) (1 / (2 * (|γ| + 1)))` on which
`s ^ 2 - γ * s + 1 ≥ 1 / 2` for every `s ∈ [0, y₀]`. -/
noncomputable def diodeIVPY0 (γ : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (1 / (2 * (|γ| + 1)))

/-- Definitional expansion of `diodeIVPY0`. -/
theorem diodeIVPY0_def (γ : ℝ) :
    diodeIVPY0 γ = min (1 / 2 : ℝ) (1 / (2 * (|γ| + 1))) := rfl

private lemma diodeIVPY0_pos (γ : ℝ) : 0 < diodeIVPY0 γ := by
  rw [diodeIVPY0_def]
  exact lt_min (by norm_num) (by positivity)

private lemma quadPoly_ge_half_on_Icc {γ s : ℝ} (hs : s ∈ Icc (0 : ℝ) (diodeIVPY0 γ)) :
    (1 / 2 : ℝ) ≤ s ^ 2 - γ * s + 1 := by
  have hs_le : s ≤ 1 / (2 * (|γ| + 1)) := hs.2.trans (min_le_right _ _)
  have hden_pos : 0 < |γ| + 1 := by positivity
  have h1 : |γ| * s ≤ (|γ| + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs.1
  have h2 : (|γ| + 1) * s ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hs_le hden_pos.le
    have heq : (|γ| + 1) * (1 / (2 * (|γ| + 1))) = 1 / 2 := by
      field_simp [hden_pos.ne']
    linarith
  have hgs : γ * s ≤ 1 / 2 := (le_abs_self (γ * s)).trans (by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact h1.trans h2)
  have hsq : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

/-- Local IVP horizon `ε = quadTime j_x γ (diodeIVPY0 γ)` where `γ = β ^ 2 / (2 * j_x)`. -/
noncomputable def diodeIVPEps (j_x β : ℝ) : ℝ :=
  quadTime j_x (β ^ 2 / (2 * j_x)) (diodeIVPY0 (β ^ 2 / (2 * j_x)))

/-- Definitional expansion of `diodeIVPEps`. -/
theorem diodeIVPEps_def (j_x β : ℝ) :
    diodeIVPEps j_x β = quadTime j_x (β ^ 2 / (2 * j_x)) (diodeIVPY0 (β ^ 2 / (2 * j_x))) := rfl

private lemma diodeIVPEps_pos {j_x : ℝ} (hj : 0 < j_x) (β : ℝ) : 0 < diodeIVPEps j_x β := by
  let γ := β ^ 2 / (2 * j_x)
  let y₀ := diodeIVPY0 γ
  have hy₀_pos : 0 < y₀ := diodeIVPY0_pos γ
  have hpoly : ∀ s ∈ Icc (0 : ℝ) y₀, 0 < s ^ 2 - γ * s + 1 :=
    fun s hs ↦ by linarith [quadPoly_ge_half_on_Icc hs]
  have hmono := quadTime_strictMonoOn hj (left_mem_Icc.mpr hy₀_pos.le) (convex_Icc 0 y₀)
    (fun _ h ↦ h.1) hpoly
  have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
  rw [diodeIVPEps_def]
  calc
    (0 : ℝ) = quadTime j_x γ 0 := hT0.symm
    _ < quadTime j_x γ y₀ :=
      hmono (left_mem_Icc.mpr hy₀_pos.le) (right_mem_Icc.mpr hy₀_pos.le) hy₀_pos

private theorem isEffectivePotential_local_of_quadTime {j_x γ : ℝ} (hj : 0 < j_x) :
    let y₀ := diodeIVPY0 γ
    let ε := quadTime j_x γ y₀
    let I := Ico (0 : ℝ) y₀
    let Y := Function.invFunOn (quadTime j_x γ) I
    let D := fun x ↦ Y x ^ 2
    0 < ε ∧ ContDiffOn ℝ 1 D (Ico 0 ε) ∧ ContDiffOn ℝ 2 D (Ioo 0 ε) ∧
      D 0 = 0 ∧ derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioo 0 ε, 0 < D x) ∧
      (∀ x ∈ Ioo 0 ε,
        deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) ∧
      (∀ x ∈ Ioo 0 ε,
        deriv D x ^ 2 =
          8 * j_x * D x ^ (3 / 2 : ℝ) - 4 * (2 * j_x * γ) * D x + 8 * j_x * Real.sqrt (D x)) := by
  intro y₀ ε I Y D
  have hy₀_pos : 0 < y₀ := diodeIVPY0_pos γ
  have hpoly_Icc : ∀ s ∈ Icc (0 : ℝ) y₀, 0 < s ^ 2 - γ * s + 1 :=
    fun s hs ↦ by linarith [quadPoly_ge_half_on_Icc hs]
  have h0 : (0 : ℝ) ∈ I := left_mem_Ico.mpr hy₀_pos
  have hI_conv : Convex ℝ I := convex_Ico 0 y₀
  have hI_nn : ∀ y ∈ I, 0 ≤ y := fun _ h ↦ h.1
  have hI_poly : ∀ y ∈ I, 0 < y ^ 2 - γ * y + 1 := fun y hy ↦ hpoly_Icc y ⟨hy.1, hy.2.le⟩
  have hT_mono : StrictMonoOn (quadTime j_x γ) I :=
    quadTime_strictMonoOn hj h0 hI_conv hI_nn hI_poly
  have hT_mono_cc : StrictMonoOn (quadTime j_x γ) (Icc 0 y₀) :=
    quadTime_strictMonoOn hj (left_mem_Icc.mpr hy₀_pos.le) (convex_Icc 0 y₀)
      (fun _ h ↦ h.1) hpoly_Icc
  have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
  have hε_pos : 0 < ε := by
    change 0 < quadTime j_x γ y₀
    rw [← hT0]
    exact hT_mono_cc (left_mem_Icc.mpr hy₀_pos.le) (right_mem_Icc.mpr hy₀_pos.le) hy₀_pos
  have hcont_cc : ContinuousOn (quadTime j_x γ) (Icc 0 y₀) := by
    have hint : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 y₀ :=
      (quadIntegrand_continuousOn hpoly_Icc hj).intervalIntegrable_of_Icc hy₀_pos.le
    change ContinuousOn (fun u ↦ quadTime j_x γ u) (Icc 0 y₀)
    have heq_fn : (fun u ↦ quadTime j_x γ u) = fun u ↦ ∫ s in (0 : ℝ)..u, quadIntegrand j_x γ s :=
      funext (quadTime_def j_x γ)
    rw [heq_fn, ← uIcc_of_le hy₀_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hT_map : MapsTo (quadTime j_x γ) I (Ico 0 ε) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp [hT0]
      · exact (hT0 ▸ hT_mono h0 hy hy_pos).le
    · exact hT_mono_cc ⟨hy.1, hy.2.le⟩ (right_mem_Icc.mpr hy₀_pos.le) hy.2
  have hT_surj : SurjOn (quadTime j_x γ) I (Ico 0 ε) := by
    intro x hx
    obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc hy₀_pos.le hcont_cc
      (by rw [hT0]; exact ⟨hx.1, hx.2.le⟩)
    have hy_lt : y < y₀ := by
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact absurd hy_eq (show quadTime j_x γ y₀ ≠ x from hx.2.ne')
      · exact hlt
    exact ⟨y, ⟨hy.1, hy_lt⟩, hy_eq⟩
  have hY_prop : ∀ x ∈ Ico 0 ε, Y x ∈ I ∧ quadTime j_x γ (Y x) = x :=
    fun x hx ↦ ⟨Function.invFunOn_mem (hT_surj hx), Function.invFunOn_eq (hT_surj hx)⟩
  have hY_mono : StrictMonoOn Y (Ico 0 ε) := invFunOn_strictMonoOn hT_mono hT_surj
  have hY0 : Y 0 = 0 := by
    have h := hT_mono.injOn.leftInvOn_invFunOn h0
    simpa [hT0] using h
  have hY_pos : ∀ x ∈ Ioo 0 ε, 0 < Y x := by
    intro x hx
    rw [← hY0]
    exact hY_mono (left_mem_Ico.mpr hε_pos) (Ioo_subset_Ico_self hx) hx.1
  let V := Ioo (0 : ℝ) y₀
  have hVs : V ⊆ I := Ioo_subset_Ico_self
  have hY_maps_V : MapsTo Y (Ioo 0 ε) V := fun x hx ↦
    ⟨hY_pos x hx, (hY_prop x (Ioo_subset_Ico_self hx)).1.2⟩
  have hT_deriv_V : ∀ y ∈ V, HasDerivAt (quadTime j_x γ) (quadIntegrand j_x γ y) y :=
    fun y hy ↦ quadTime_hasDerivAt hj hy.1.le
      (fun s hs ↦ hpoly_Icc s ⟨hs.1, hs.2.trans hy.2.le⟩) hy.1
  have hg_ne_V : ∀ y ∈ V, quadIntegrand j_x γ y ≠ 0 :=
    fun y hy ↦ (quadIntegrand_pos hj hy.1 (hI_poly y (hVs hy))).ne'
  have hg_c1_V : ContDiffOn ℝ 1 (fun y ↦ (quadIntegrand j_x γ y)⁻¹) V :=
    quadIntegrand_inv_contDiffOn hj (fun _ hy ↦ hy.1) (fun y hy ↦ hI_poly y (hVs hy))
  have hY_c2 : ContDiffOn ℝ 2 Y (Ioo 0 ε) :=
    invFunOn_contDiffOn_two isOpen_Ioo isOpen_Ioo Ioo_subset_Ico_self hVs hT_mono hT_map hT_surj
      hY_maps_V hT_deriv_V hg_ne_V hg_c1_V
  have hD_c2 : ContDiffOn ℝ 2 D (Ioo 0 ε) := hY_c2.pow 2
  have hD0 : D 0 = 0 := by simp [D, hY0]
  have hD_pos : ∀ x ∈ Ioo 0 ε, 0 < D x := fun x hx ↦ sq_pos_of_pos (hY_pos x hx)
  have hY_deriv : ∀ x ∈ Ioo 0 ε, HasDerivAt Y (1 / quadIntegrand j_x γ (Y x)) x := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hmem : Ico 0 ε ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ico_self
    have h := invFunOn_hasDerivAt hT_mono hT_map hT_surj hmem
      (mem_of_superset (isOpen_Ioo.mem_nhds hx_V) hVs) (hT_deriv_V (Y x) hx_V)
      (hg_ne_V (Y x) hx_V)
    simpa [one_div] using h
  have hD_deriv_eq : ∀ x ∈ Ioo 0 ε,
      deriv D x = 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)) := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hYx_pos : 0 < Y x := hx_V.1
    have hq_pos : 0 < Y x ^ 2 - γ * Y x + 1 := hI_poly (Y x) (hVs hx_V)
    have hDd : HasDerivAt D (2 * Y x * (1 / quadIntegrand j_x γ (Y x))) x := by
      convert (hY_deriv x hx).fun_pow 2 using 1
      ring
    rw [hDd.deriv, quadIntegrand_def, one_div, ← Real.sqrt_inv, inv_div]
    have hsq_eq : Y x * Real.sqrt (2 * j_x * (Y x ^ 2 - γ * Y x + 1) / Y x) =
        Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)) := by
      nth_rw 1 [← Real.sqrt_sq hYx_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      have hne : Y x ≠ 0 := hYx_pos.ne'
      field_simp [hne]
    rw [mul_assoc, hsq_eq]
  have hY_cont : ContinuousOn Y (Ico 0 ε) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hmem : Ico 0 ε ∈ 𝓝[≥] 0 := Ico_mem_nhdsGE hε_pos
      refine (hY_mono.continuousWithinAt_right_of_image_mem_nhdsWithin hmem ?_).mono
        (fun _ hz ↦ hz.1)
      rw [invFunOn_image_eq hT_map hT_surj hT_mono.injOn, hY0]
      exact Ico_mem_nhdsGE hy₀_pos
    · exact (invFunOn_continuousAt hT_mono hT_map hT_surj
        (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx_pos, hx.2⟩) Ioo_subset_Ico_self)
        (mem_of_superset (isOpen_Ioo.mem_nhds (hY_maps_V ⟨hx_pos, hx.2⟩)) hVs)).continuousWithinAt
  have hD_cont : ContinuousOn D (Ico 0 ε) := hY_cont.pow 2
  have hDd_lim : Tendsto (deriv D) (𝓝[>] 0) (𝓝 0) := by
    have hlim_Y : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hY_cont 0 (left_mem_Ico.mpr hε_pos)).mono_left
        (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hε_pos))
      rwa [hY0] at h1
    have hcont_rhs : Continuous fun y : ℝ ↦
        2 * Real.sqrt (2 * j_x * y * (y ^ 2 - γ * y + 1)) := by fun_prop
    have hlim_rhs : Tendsto (fun x ↦ 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have hcomp : Tendsto ((fun y ↦ 2 * Real.sqrt (2 * j_x * y * (y ^ 2 - γ * y + 1))) ∘ Y)
          (𝓝[>] 0) (𝓝 (2 * Real.sqrt (2 * j_x * 0 * (0 ^ 2 - γ * 0 + 1)))) :=
        hcont_rhs.continuousAt.tendsto.comp hlim_Y
      change Tendsto (fun x ↦ 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)))
        (𝓝[>] 0) (𝓝 (2 * Real.sqrt (2 * j_x * 0 * (0 ^ 2 - γ * 0 + 1)))) at hcomp
      simpa only [mul_zero, zero_mul, Real.sqrt_zero] using hcomp
    refine hlim_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε_pos] with x hx
    exact (hD_deriv_eq x hx).symm
  have hD_diff_Ioo : DifferentiableOn ℝ D (Ioo 0 ε) := hD_c2.differentiableOn (by norm_num)
  have hD_hasDeriv0 : HasDerivWithinAt D 0 (Ico 0 ε) 0 := by
    have hIoo_mem : Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε_pos
    have hcont0 : ContinuousWithinAt D (Ioo 0 ε) 0 :=
      (hD_cont 0 (left_mem_Ico.mpr hε_pos)).mono Ioo_subset_Ico_self
    have hIci := hasDerivWithinAt_Ici_of_tendsto_deriv hD_diff_Ioo hcont0 hIoo_mem hDd_lim
    have hmem : Ici (0 : ℝ) =ᶠ[𝓝 (0 : ℝ)] Ico 0 ε := by
      filter_upwards [isOpen_Iio.mem_nhds hε_pos] with z hz
      exact ⟨fun h ↦ ⟨h, hz⟩, fun h ↦ h.1⟩
    exact hIci.congr_set hmem
  have hD_d0 : derivWithin D (Ici 0) 0 = 0 := by
    rw [← derivWithin_Ico_eq_derivWithin_Ici D hε_pos]
    exact hD_hasDeriv0.derivWithin ((uniqueDiffOn_Ico 0 ε) 0 (left_mem_Ico.mpr hε_pos))
  have hD_c1 : ContDiffOn ℝ 1 D (Ico 0 ε) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 ε)]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact hD_hasDeriv0.differentiableWithinAt
      · exact ((hD_diff_Ioo x ⟨hx_pos, hx.2⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hx_pos, hx.2⟩)).differentiableWithinAt
    · intro x hx
      have hd_eq : EqOn (derivWithin D (Ico 0 ε)) (deriv D) (Ioo 0 ε) := derivWithin_Ico_eqOn_Ioo D
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hlim0 : Tendsto (derivWithin D (Ico 0 ε)) (𝓝[>] 0) (𝓝 0) :=
          hDd_lim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hε_pos) fun z hz ↦ (hd_eq hz).symm)
        have hd0_Ico : derivWithin D (Ico 0 ε) 0 = 0 := by
          rw [derivWithin_Ico_eq_derivWithin_Ici D hε_pos, hD_d0]
        have hIci : ContinuousWithinAt (derivWithin D (Ico 0 ε)) (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          simpa [ContinuousWithinAt, hd0_Ico] using hlim0
        exact hIci.mono (fun _ h ↦ h.1)
      · exact ((hD_c2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousAt
          (isOpen_Ioo.mem_nhds ⟨hx_pos, hx.2⟩)).continuousWithinAt.congr_of_eventuallyEq
          (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hx_pos, hx.2⟩)) hd_eq)
          (hd_eq ⟨hx_pos, hx.2⟩)
  have hD_ode : ∀ x ∈ Ioo 0 ε,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hYx_pos : 0 < Y x := hx_V.1
    have hq_pos : 0 < Y x ^ 2 - γ * Y x + 1 := hI_poly (Y x) (hVs hx_V)
    have hY1 : HasDerivAt Y (deriv Y x) x :=
      ((hY_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    let q3 : ℝ → ℝ := fun y ↦ 2 * j_x * y * (y ^ 2 - γ * y + 1)
    have hq3_pos : 0 < q3 (Y x) :=
      mul_pos (mul_pos (mul_pos two_pos hj) hYx_pos) hq_pos
    have hY_d_eq : deriv Y x = Real.sqrt (q3 (Y x)) / Y x := by
      have hd1 := (hY_deriv x hx).deriv
      rw [hd1, one_div, quadIntegrand_def, ← Real.sqrt_inv, inv_div]
      have h_eq : 2 * j_x * (Y x ^ 2 - γ * Y x + 1) / Y x = q3 (Y x) / Y x ^ 2 := by
        have hne : Y x ≠ 0 := hYx_pos.ne'
        dsimp only [q3]
        field_simp [hne]
      rw [h_eq, Real.sqrt_div hq3_pos.le, Real.sqrt_sq hYx_pos.le]
    have hq3_d : HasDerivAt q3 (2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1)) (Y x) := by
      have hd_poly : HasDerivAt (fun y : ℝ ↦ 2 * j_x * y * (y ^ 2 - γ * y + 1))
          ((2 * j_x * 1) * (Y x ^ 2 - γ * Y x + 1) +
            2 * j_x * Y x * (2 * Y x - γ * 1)) (Y x) := by
        convert ((hasDerivAt_id' (Y x)).const_mul (2 * j_x)).fun_mul
          (((hasDerivAt_pow 2 (Y x)).fun_sub
            ((hasDerivAt_id' (Y x)).const_mul γ)).add_const 1) using 1
        norm_num
      convert hd_poly using 1
      ring
    have hcomp_d : HasDerivAt (fun t ↦ 2 * Real.sqrt (q3 (Y t)))
        (2 * ((2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1) * deriv Y x) /
          (2 * Real.sqrt (q3 (Y x))))) x :=
      ((hq3_d.comp x hY1).sqrt hq3_pos.ne').const_mul 2
    have heq_d : (fun t ↦ 2 * Real.sqrt (q3 (Y t))) =ᶠ[𝓝 x] deriv D := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hD_deriv_eq t ht).symm
    have hdd := (hcomp_d.congr_of_eventuallyEq heq_d.symm).deriv
    rw [hdd, hY_d_eq]
    have hsqrt_D : Real.sqrt (D x) = Y x := Real.sqrt_sq hYx_pos.le
    rw [hsqrt_D]
    have hsq_ne : Real.sqrt (q3 (Y x)) ≠ 0 := (Real.sqrt_pos.mpr hq3_pos).ne'
    have hY_ne : Y x ≠ 0 := hYx_pos.ne'
    change 2 * (2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1) *
        (Real.sqrt (q3 (Y x)) / Y x) / (2 * Real.sqrt (q3 (Y x)))) =
      j_x * (6 * Y x + 2 / Y x - 4 * γ)
    field_simp [hsq_ne, hY_ne]
    ring
  have hfi := firstIntegral_of_Ico hε_pos hD_c1 hD_c2 hD0 hD_d0 hD_pos hD_ode
  have hD_fi : ∀ x ∈ Ioo 0 ε,
      deriv D x ^ 2 =
        8 * j_x * D x ^ (3 / 2 : ℝ) - 4 * (2 * j_x * γ) * D x + 8 * j_x * Real.sqrt (D x) := by
    intro x hx
    have hDx_pos : 0 < D x := hD_pos x hx
    have hsq_sq : Real.sqrt (D x) ^ 2 = D x := Real.sq_sqrt hDx_pos.le
    have h32 : D x ^ (3 / 2 : ℝ) = D x * Real.sqrt (D x) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hDx_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    rw [hfi x hx, h32]
    calc
      8 * j_x * Real.sqrt (D x) * (D x - γ * Real.sqrt (D x) + 1)
          = 8 * j_x * (D x * Real.sqrt (D x)) - 8 * j_x * γ * Real.sqrt (D x) ^ 2 +
              8 * j_x * Real.sqrt (D x) := by ring
      _ = 8 * j_x * (D x * Real.sqrt (D x)) - 4 * (2 * j_x * γ) * D x +
            8 * j_x * Real.sqrt (D x) := by rw [hsq_sq]; ring
  exact ⟨hε_pos, hD_c1, hD_c2, hD0, hD_d0, hD_pos, hD_ode, hD_fi⟩

/-- Local existence of solutions to the magnetically insulated diode initial value problem
`\eqref{31}`: for every current density `j_x > 0` and every cathode slope `β : ℝ`, there exist
`ε > 0` and `u, v : ℝ → ℝ` satisfying `IsDiodeIVPSol j_x β ε u v`. -/
theorem exists_isDiodeIVPSol {j_x : ℝ} (hj : 0 < j_x) (β : ℝ) :
    ∃ ε > 0, ∃ u v : ℝ → ℝ, IsDiodeIVPSol j_x β ε u v := by
  let γ := β ^ 2 / (2 * j_x)
  let y₀ := diodeIVPY0 γ
  let ε := quadTime j_x γ y₀
  let Y := Function.invFunOn (quadTime j_x γ) (Ico 0 y₀)
  let D := fun x ↦ Y x ^ 2
  obtain ⟨hε_pos, hD_c1, hD_c2, hD0, hD_d0, hD_pos, hD_ode, hD_fi⟩ :=
    isEffectivePotential_local_of_quadTime (j_x := j_x) (γ := γ) hj
  have hR_pos : ∀ x ∈ Ico 0 ε, 0 < 1 + D x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · linarith [hD0]
    · linarith [hD_pos x ⟨hx_pos, hx.2⟩]
  let η : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, β / (1 + D t)
  let R : ℝ → ℝ := fun x ↦ Real.sqrt (1 + D x)
  let u : ℝ → ℝ := fun x ↦ R x * Real.cosh (η x)
  let v : ℝ → ℝ := fun x ↦ R x * Real.sinh (η x)
  have h1D_c1 : ContDiffOn ℝ 1 (fun x ↦ 1 + D x) (Ico 0 ε) := contDiffOn_const.add hD_c1
  have h1D_c2 : ContDiffOn ℝ 2 (fun x ↦ 1 + D x) (Ioo 0 ε) := contDiffOn_const.add hD_c2
  have hR_c1 : ContDiffOn ℝ 1 R (Ico 0 ε) := h1D_c1.sqrt (fun x hx ↦ (hR_pos x hx).ne')
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 ε) :=
    h1D_c2.sqrt (fun x hx ↦ (hR_pos x (Ioo_subset_Ico_self hx)).ne')
  have hinv_c1 : ContDiffOn ℝ 1 (fun x ↦ β / (1 + D x)) (Ico 0 ε) :=
    contDiffOn_const.div h1D_c1 (fun x hx ↦ (hR_pos x hx).ne')
  have hinv_c2 : ContDiffOn ℝ 2 (fun x ↦ β / (1 + D x)) (Ioo 0 ε) :=
    contDiffOn_const.div h1D_c2 (fun x hx ↦ (hR_pos x (Ioo_subset_Ico_self hx)).ne')
  have hη_hasDeriv_Ioo : ∀ x ∈ Ioo 0 ε, HasDerivAt η (β / (1 + D x)) x := by
    intro x hx
    have hcont_x : ContinuousOn (fun t ↦ β / (1 + D t)) (Icc 0 x) :=
      hinv_c1.continuousOn.mono (Icc_subset_Ico_right hx.2)
    have hint_x : IntervalIntegrable (fun t ↦ β / (1 + D t)) MeasureTheory.volume 0 x :=
      hcont_x.intervalIntegrable_of_Icc hx.1.le
    have hIoo_mem : Ioo 0 ε ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hcont_at : ContinuousAt (fun t ↦ β / (1 + D t)) x :=
      (hinv_c1.continuousOn.mono Ioo_subset_Ico_self).continuousAt hIoo_mem
    exact intervalIntegral.integral_hasDerivAt_right hint_x
      ((hinv_c1.continuousOn.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter
        isOpen_Ioo x hx) hcont_at
  have hη_hasDerivWithin : ∀ x ∈ Ico 0 ε, HasDerivWithinAt η (β / (1 + D x)) (Ico 0 ε) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hcont_sub : ContinuousOn (fun t ↦ β / (1 + D t)) (Icc 0 (ε / 2)) :=
        hinv_c1.continuousOn.mono (Icc_subset_Ico_right (half_lt_self hε_pos))
      have hint_sub : IntervalIntegrable (fun t ↦ β / (1 + D t)) MeasureTheory.volume 0 (ε / 2) :=
        hcont_sub.intervalIntegrable_of_Icc (half_pos hε_pos).le
      have hη_cont_sub : ContinuousOn η (Icc 0 (ε / 2)) := by
        change ContinuousOn (fun u ↦ ∫ t in (0 : ℝ)..u, β / (1 + D t)) (Icc 0 (ε / 2))
        rw [← uIcc_of_le (half_pos hε_pos).le]
        exact intervalIntegral.continuousOn_primitive_interval' hint_sub left_mem_uIcc
      have hη_cont_Ici : ContinuousWithinAt η (Ici 0) 0 :=
        (hη_cont_sub 0 (left_mem_Icc.mpr (half_pos hε_pos).le)).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGE (half_pos hε_pos)))
      have hη_cont0 : ContinuousWithinAt η (Ioo 0 ε) 0 := hη_cont_Ici.mono (fun _ h ↦ h.1.le)
      have hη_diff_Ioo : DifferentiableOn ℝ η (Ioo 0 ε) :=
        fun y hy ↦ (hη_hasDeriv_Ioo y hy).differentiableAt.differentiableWithinAt
      have hη_d_lim : Tendsto (deriv η) (𝓝[>] 0) (𝓝 (β / (1 + D 0))) := by
        have hlim_rhs : Tendsto (fun t ↦ β / (1 + D t)) (𝓝[>] 0) (𝓝 (β / (1 + D 0))) :=
          (hinv_c1.continuousOn 0 (left_mem_Ico.mpr hε_pos)).mono_left
            (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hε_pos))
        refine hlim_rhs.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε_pos] with y hy
        exact (hη_hasDeriv_Ioo y hy).deriv.symm
      have hIci := hasDerivWithinAt_Ici_of_tendsto_deriv hη_diff_Ioo hη_cont0
        (Ioo_mem_nhdsGT hε_pos) hη_d_lim
      have hmem : Ici (0 : ℝ) =ᶠ[𝓝 (0 : ℝ)] Ico 0 ε := by
        filter_upwards [isOpen_Iio.mem_nhds hε_pos] with z hz
        exact ⟨fun h ↦ ⟨h, hz⟩, fun h ↦ h.1⟩
      exact hIci.congr_set hmem
    · exact (hη_hasDeriv_Ioo x ⟨hx_pos, hx.2⟩).hasDerivWithinAt
  have hη_c1 : ContDiffOn ℝ 1 η (Ico 0 ε) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 ε)]
    refine ⟨fun x hx ↦ (hη_hasDerivWithin x hx).differentiableWithinAt, ?_⟩
    have hd_eq : EqOn (derivWithin η (Ico 0 ε)) (fun x ↦ β / (1 + D x)) (Ico 0 ε) :=
      fun x hx ↦ (hη_hasDerivWithin x hx).derivWithin ((uniqueDiffOn_Ico 0 ε) x hx)
    exact hinv_c1.continuousOn.congr hd_eq
  have hη_c2 : ContDiffOn ℝ 2 η (Ioo 0 ε) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hη_hasDeriv_Ioo x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    have hd_eq : EqOn (deriv η) (fun x ↦ β / (1 + D x)) (Ioo 0 ε) :=
      fun x hx ↦ (hη_hasDeriv_Ioo x hx).deriv
    exact (hinv_c2.of_le one_le_two).congr hd_eq
  have hu_c1 : ContDiffOn ℝ 1 u (Ico 0 ε) := hR_c1.mul (ContDiffOn.cosh hη_c1)
  have hv_c1 : ContDiffOn ℝ 1 v (Ico 0 ε) := hR_c1.mul (ContDiffOn.sinh hη_c1)
  have hu_c2 : ContDiffOn ℝ 2 u (Ioo 0 ε) := hR_c2.mul (ContDiffOn.cosh hη_c2)
  have hv_c2 : ContDiffOn ℝ 2 v (Ioo 0 ε) := hR_c2.mul (ContDiffOn.sinh hη_c2)
  have hθ_eq : ∀ x, effectivePotentialUV u v x = D x := by
    intro x
    rw [effectivePotentialUV_apply]
    have h1D_nn : 0 ≤ 1 + D x := by
      have : 0 ≤ Y x ^ 2 := sq_nonneg _
      linarith
    have hR_sq : R x ^ 2 = 1 + D x := Real.sq_sqrt h1D_nn
    have hcosh : Real.cosh (η x) ^ 2 - Real.sinh (η x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (η x)
    calc
      (R x * Real.cosh (η x)) ^ 2 - 1 - (R x * Real.sinh (η x)) ^ 2
          = R x ^ 2 * (Real.cosh (η x) ^ 2 - Real.sinh (η x) ^ 2) - 1 := by ring
      _ = (1 + D x) * 1 - 1 := by rw [hR_sq, hcosh]
      _ = D x := by ring
  have hθ_pos : ∀ x ∈ Ioo 0 ε, 0 < effectivePotentialUV u v x := by
    intro x hx
    rw [hθ_eq x]
    exact hD_pos x hx
  have hη0 : η 0 = 0 := by simp [η]
  have hD0' : D 0 = 0 := hD0
  have hR0_val : R 0 = 1 := by dsimp only [R]; rw [hD0']; norm_num
  have hu0 : u 0 = 1 := by simp [u, hR0_val, hη0]
  have hv0 : v 0 = 0 := by simp [v, hR0_val, hη0]
  have hR_deriv0 : HasDerivWithinAt R 0 (Ico 0 ε) 0 := by
    have hD_has0 : HasDerivWithinAt D 0 (Ico 0 ε) 0 := by
      have hd := ((hD_c1.differentiableOn one_ne_zero) 0 (left_mem_Ico.mpr hε_pos)).hasDerivWithinAt
      rwa [derivWithin_Ico_eq_derivWithin_Ici D hε_pos, hD_d0] at hd
    have h1D_has0 : HasDerivWithinAt (fun x ↦ 1 + D x) 0 (Ico 0 ε) 0 := by
      convert (hasDerivWithinAt_const (0 : ℝ) (Ico 0 ε) (1 : ℝ)).add hD_has0 using 1
      ring
    have hsqrt_has0 := h1D_has0.sqrt (by linarith [hD0'] : (1 + D 0) ≠ 0)
    simpa [R] using hsqrt_has0
  have hη_deriv0 : HasDerivWithinAt η β (Ico 0 ε) 0 := by
    have h := hη_hasDerivWithin 0 (left_mem_Ico.mpr hε_pos)
    rw [hD0', add_zero, div_one] at h
    exact h
  have hu_d0 : derivWithin u (Ici 0) 0 = 0 := by
    have hcosh0 : HasDerivWithinAt (fun x ↦ Real.cosh (η x)) (Real.sinh (η 0) * β) (Ico 0 ε) 0 :=
      HasDerivAt.comp_hasDerivWithinAt 0 (Real.hasDerivAt_cosh (η 0)) hη_deriv0
    have hu_has0 : HasDerivWithinAt u (0 * Real.cosh (η 0) + R 0 * (Real.sinh (η 0) * β))
        (Ico 0 ε) 0 := hR_deriv0.mul hcosh0
    have hval : 0 * Real.cosh (η 0) + R 0 * (Real.sinh (η 0) * β) = 0 := by
      simp [hη0]
    rw [hval] at hu_has0
    rw [← derivWithin_Ico_eq_derivWithin_Ici u hε_pos]
    exact hu_has0.derivWithin ((uniqueDiffOn_Ico 0 ε) 0 (left_mem_Ico.mpr hε_pos))
  have hv_d0 : derivWithin v (Ici 0) 0 = β := by
    have hsinh0 : HasDerivWithinAt (fun x ↦ Real.sinh (η x)) (Real.cosh (η 0) * β) (Ico 0 ε) 0 :=
      HasDerivAt.comp_hasDerivWithinAt 0 (Real.hasDerivAt_sinh (η 0)) hη_deriv0
    have hv_has0 : HasDerivWithinAt v (0 * Real.sinh (η 0) + R 0 * (Real.cosh (η 0) * β))
        (Ico 0 ε) 0 := hR_deriv0.mul hsinh0
    have hval : 0 * Real.sinh (η 0) + R 0 * (Real.cosh (η 0) * β) = β := by
      simp [hR0_val, hη0]
    rw [hval] at hv_has0
    rw [← derivWithin_Ico_eq_derivWithin_Ici v hε_pos]
    exact hv_has0.derivWithin ((uniqueDiffOn_Ico 0 ε) 0 (left_mem_Ico.mpr hε_pos))
  have hode_helper : ∀ x ∈ Ioo 0 ε,
      deriv (deriv R) x + R x * deriv η x ^ 2 = j_x * R x / Real.sqrt (D x) ∧
        2 * deriv R x * deriv η x + R x * deriv (deriv η) x = 0 := by
    intro x hx
    obtain ⟨hD1, hD2⟩ := hasDerivAt_of_contDiffOn_two_Ioo hD_c2 hx
    have h1D_pos : 0 < 1 + D x := hR_pos x (Ioo_subset_Ico_self hx)
    have hR_pos_x : 0 < R x := Real.sqrt_pos.mpr h1D_pos
    have hR_sq : R x ^ 2 = 1 + D x := Real.sq_sqrt h1D_pos.le
    have hR_deriv_x : HasDerivAt R (deriv D x / (2 * R x)) x :=
      (hD1.const_add 1).sqrt h1D_pos.ne'
    have hRd_eq : ∀ y ∈ Ioo 0 ε, deriv R y = deriv D y / (2 * R y) := by
      intro y hy
      have hDy1 := (hasDerivAt_of_contDiffOn_two_Ioo hD_c2 hy).1
      exact ((hDy1.const_add 1).sqrt (hR_pos y (Ioo_subset_Ico_self hy)).ne').deriv
    have hR_dd : HasDerivAt (fun y ↦ deriv D y / (2 * R y))
        ((deriv (deriv D) x * (2 * R x) - deriv D x * (2 * (deriv D x / (2 * R x)))) /
          (2 * R x) ^ 2) x :=
      hD2.div (hR_deriv_x.const_mul 2) (mul_ne_zero two_ne_zero hR_pos_x.ne')
    have heq_R : (fun y ↦ deriv D y / (2 * R y)) =ᶠ[𝓝 x] deriv R := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hRd_eq y hy).symm
    have hR2_val : deriv (deriv R) x =
        (2 * (1 + D x) * deriv (deriv D) x - deriv D x ^ 2) / (4 * (1 + D x) * R x) := by
      rw [(hR_dd.congr_of_eventuallyEq heq_R.symm).deriv]
      have hR_ne : R x ≠ 0 := hR_pos_x.ne'
      have h1D_ne : 1 + D x ≠ 0 := h1D_pos.ne'
      field_simp [hR_ne, h1D_ne]
      rw [hR_sq]
      ring
    have hηd_eq : ∀ y ∈ Ioo 0 ε, deriv η y = β / (1 + D y) :=
      fun y hy ↦ (hη_hasDeriv_Ioo y hy).deriv
    have hη_dd : HasDerivAt (fun y ↦ β / (1 + D y))
        ((-β * deriv D x) / (1 + D x) ^ 2) x := by
      have hd := (hasDerivAt_const x β).div (hD1.const_add 1) h1D_pos.ne'
      convert hd using 1
      ring
    have heq_η : (fun y ↦ β / (1 + D y)) =ᶠ[𝓝 x] deriv η := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hηd_eq y hy).symm
    have hη2_val : deriv (deriv η) x = -β * deriv D x / (1 + D x) ^ 2 :=
      (hη_dd.congr_of_eventuallyEq heq_η.symm).deriv
    have h1D_ne : 1 + D x ≠ 0 := h1D_pos.ne'
    have hR_ne : R x ≠ 0 := hR_pos_x.ne'
    have hD_pos_x : 0 < D x := hD_pos x hx
    have hsq_ne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hD_pos_x).ne'
    constructor
    · rw [hR2_val, hηd_eq x hx, hD_ode x hx]
      have hfi_x := hD_fi x hx
      have h2jg : 2 * j_x * γ = β ^ 2 := by
        dsimp only [γ]
        field_simp [hj.ne']
      rw [h2jg] at hfi_x
      have hD32 : D x ^ (3 / 2 : ℝ) = D x * Real.sqrt (D x) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hD_pos_x.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
        norm_num
      have hsq_sq : Real.sqrt (D x) ^ 2 = D x := Real.sq_sqrt hD_pos_x.le
      rw [hD32] at hfi_x
      change deriv D x ^ 2 =
        8 * j_x * (D x * Real.sqrt (D x)) - 4 * β ^ 2 * D x + 8 * j_x * Real.sqrt (D x) at hfi_x
      have hnum : (2 * (1 + D x) * (j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) -
            deriv D x ^ 2) + 4 * β ^ 2 =
          4 * j_x * (1 + D x) ^ 2 / Real.sqrt (D x) := by
        rw [hfi_x]
        have hγ_eq : 4 * γ = 2 * β ^ 2 / j_x := by
          dsimp only [γ]
          field_simp [hj.ne']
          ring
        rw [hγ_eq]
        field_simp [hsq_ne, hj.ne']
        ring_nf
        simp only [hsq_sq]
        ring
      calc
        (2 * (1 + D x) * (j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) -
              deriv D x ^ 2) / (4 * (1 + D x) * R x) + R x * (β / (1 + D x)) ^ 2
            = ((2 * (1 + D x) * (j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) -
                  deriv D x ^ 2) + 4 * β ^ 2) / (4 * (1 + D x) * R x) := by
              field_simp [h1D_ne, hR_ne]
              rw [hR_sq]
              ring
        _ = (4 * j_x * (1 + D x) ^ 2 / Real.sqrt (D x)) / (4 * (1 + D x) * R x) := by
              rw [hnum]
        _ = j_x * R x / Real.sqrt (D x) := by
              field_simp [h1D_ne, hR_ne, hsq_ne]
              rw [hR_sq]
    · rw [hRd_eq x hx, hηd_eq x hx, hη2_val]
      field_simp [h1D_ne, hR_ne]
      rw [hR_sq]
      ring
  have hu_ode : ∀ x ∈ Ioo 0 ε,
      deriv (deriv u) x = j_x * u x / Real.sqrt (effectivePotentialUV u v x) := by
    intro x hx
    rw [hθ_eq x]
    have hR1 := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hx).1
    have hR2 := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hx).2
    have hη1 := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hx).1
    have hη2 := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hx).2
    have hud_eq : ∀ y ∈ Ioo 0 ε,
        deriv u y = deriv R y * Real.cosh (η y) + R y * Real.sinh (η y) * deriv η y := by
      intro y hy
      have hyR := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hy).1
      have hyη := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hy).1
      have hcosh : HasDerivAt (fun t ↦ Real.cosh (η t)) (Real.sinh (η y) * deriv η y) y :=
        (Real.hasDerivAt_cosh (η y)).comp y hyη
      have hprod := (hyR.fun_mul hcosh).deriv
      change deriv u y = deriv R y * Real.cosh (η y) + R y * Real.sinh (η y) * deriv η y
      rw [show u = fun t ↦ R t * Real.cosh (η t) from rfl, hprod]
      ring
    have hud_deriv : HasDerivAt
        (fun y ↦ deriv R y * Real.cosh (η y) + R y * Real.sinh (η y) * deriv η y)
        ((deriv (deriv R) x + R x * deriv η x ^ 2) * Real.cosh (η x) +
          (2 * deriv R x * deriv η x + R x * deriv (deriv η) x) * Real.sinh (η x)) x := by
      have hcosh1 : HasDerivAt (fun t ↦ Real.cosh (η t)) (Real.sinh (η x) * deriv η x) x :=
        (Real.hasDerivAt_cosh (η x)).comp x hη1
      have hsinh1 : HasDerivAt (fun t ↦ Real.sinh (η t)) (Real.cosh (η x) * deriv η x) x :=
        (Real.hasDerivAt_sinh (η x)).comp x hη1
      have h1 := hR2.fun_mul hcosh1
      have h2 := (hR1.fun_mul hsinh1).fun_mul hη2
      convert h1.fun_add h2 using 1
      ring
    have heq_du :
        (fun y ↦ deriv R y * Real.cosh (η y) + R y * Real.sinh (η y) * deriv η y) =ᶠ[𝓝 x]
          deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hud_eq y hy).symm
    have hudd := (hud_deriv.congr_of_eventuallyEq heq_du.symm).deriv
    obtain ⟨hcosh_part, hsinh_part⟩ := hode_helper x hx
    rw [hudd, hcosh_part, hsinh_part, zero_mul, add_zero]
    dsimp only [u]
    ring
  have hv_ode : ∀ x ∈ Ioo 0 ε,
      deriv (deriv v) x = j_x * v x / Real.sqrt (effectivePotentialUV u v x) := by
    intro x hx
    rw [hθ_eq x]
    have hR1 := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hx).1
    have hR2 := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hx).2
    have hη1 := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hx).1
    have hη2 := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hx).2
    have hvd_eq : ∀ y ∈ Ioo 0 ε,
        deriv v y = deriv R y * Real.sinh (η y) + R y * Real.cosh (η y) * deriv η y := by
      intro y hy
      have hyR := (hasDerivAt_of_contDiffOn_two_Ioo hR_c2 hy).1
      have hyη := (hasDerivAt_of_contDiffOn_two_Ioo hη_c2 hy).1
      have hsinh : HasDerivAt (fun t ↦ Real.sinh (η t)) (Real.cosh (η y) * deriv η y) y :=
        (Real.hasDerivAt_sinh (η y)).comp y hyη
      have hprod := (hyR.fun_mul hsinh).deriv
      change deriv v y = deriv R y * Real.sinh (η y) + R y * Real.cosh (η y) * deriv η y
      rw [show v = fun t ↦ R t * Real.sinh (η t) from rfl, hprod]
      ring
    have hvd_deriv : HasDerivAt
        (fun y ↦ deriv R y * Real.sinh (η y) + R y * Real.cosh (η y) * deriv η y)
        ((deriv (deriv R) x + R x * deriv η x ^ 2) * Real.sinh (η x) +
          (2 * deriv R x * deriv η x + R x * deriv (deriv η) x) * Real.cosh (η x)) x := by
      have hsinh1 : HasDerivAt (fun t ↦ Real.sinh (η t)) (Real.cosh (η x) * deriv η x) x :=
        (Real.hasDerivAt_sinh (η x)).comp x hη1
      have hcosh1 : HasDerivAt (fun t ↦ Real.cosh (η t)) (Real.sinh (η x) * deriv η x) x :=
        (Real.hasDerivAt_cosh (η x)).comp x hη1
      have h1 := hR2.fun_mul hsinh1
      have h2 := (hR1.fun_mul hcosh1).fun_mul hη2
      convert h1.fun_add h2 using 1
      ring
    have heq_dv :
        (fun y ↦ deriv R y * Real.sinh (η y) + R y * Real.cosh (η y) * deriv η y) =ᶠ[𝓝 x]
          deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hvd_eq y hy).symm
    have hvdd := (hvd_deriv.congr_of_eventuallyEq heq_dv.symm).deriv
    obtain ⟨hsinh_part, hcosh_part⟩ := hode_helper x hx
    rw [hvdd, hsinh_part, hcosh_part, zero_mul, add_zero]
    dsimp only [v]
    ring
  exact ⟨ε, hε_pos, u, v, ⟨hu_c1, hu_c2⟩, ⟨hv_c1, hv_c2⟩, hθ_pos, hu_ode, hv_ode,
    hu0, hu_d0, hv0, hv_d0⟩

/-- Concrete non-vacuity witness at `j_x = 1, β = 1` inhabiting `erratum_gamma_sign_refutation`. -/
theorem exists_erratum_gamma_sign_witness :
    ∃ ε > 0, ∃ u v : ℝ → ℝ, ∃ x ∈ Ioo 0 ε,
      IsDiodeIVPSol 1 1 ε u v ∧
      let θ := effectivePotentialUV u v
      deriv (deriv θ) x <
        1 * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) -
          4 * paperEffectivePotGamma 1 1) := by
  obtain ⟨ε, hε, u, v, hsol⟩ := exists_isDiodeIVPSol (j_x := 1) one_pos 1
  refine ⟨ε, hε, u, v, ε / 2, ⟨half_pos hε, half_lt_self hε⟩, hsol, ?_⟩
  exact (erratum_gamma_sign_refutation one_pos one_pos hε hsol ⟨half_pos hε, half_lt_self hε⟩).1

/-- Concrete non-vacuity witness at `j_x = 1, β = 1` inhabiting
`erratum_first_order_near_zero_refutation`. -/
theorem exists_erratum_first_order_witness (k : ℝ) :
    ∃ ε > 0, ∃ u v : ℝ → ℝ, ∃ δ > 0, δ ≤ ε ∧
      IsDiodeIVPSol 1 1 ε u v ∧
      ∀ x ∈ Ioo 0 δ,
        deriv (effectivePotentialUV u v) x ^ 2 <
          paperFirstOrderRHS 1 1 k (effectivePotentialUV u v x) := by
  obtain ⟨ε, hε, u, v, hsol⟩ := exists_isDiodeIVPSol (j_x := 1) one_pos 1
  obtain ⟨δ, hδ_pos, hδ_le, href⟩ :=
    erratum_first_order_near_zero_refutation one_pos one_pos hε hsol k
  exact ⟨ε, hε, u, v, δ, hδ_pos, hδ_le, hsol, fun x hx ↦ (href x hx).1⟩

end Papers.arxiv_2505_02155
