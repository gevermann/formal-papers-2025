module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.HighRelativeDegree
public import Papers.arxiv_2508_20822.SafetyFilter

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Activated Backstepping Control Barrier Functions (ABCs)

Formalizes Section III of Gacsi, Cohen, and Molnar (`arXiv:2508.20822v1`):

1. **ReQU and rectified extended class-$\mathcal{K}$ activations** (`requ`, `rectifiedExtClassK`,
   `signedSq`, `hasDerivAt_rectifiedExtClassK`, `contDiff_rectifiedExtClassK`):
   `Θ(s) = ReLU(γ(s))`, `C¹` regularity, equivalence `eq:theta_prop`, and the quadratic
   specialization `Θ(s) = ReQU(s) / (2 * μ)`.
2. **Switching function and Activated Backstepping CBF (ABC)** (`switchingFun`,
   `activatedBacksteppingCBF`, `activatedBacksteppingCBF_eq_ite`):
   definitions (`eq:newCBF`, `eq:switching`, `eq:activated`), `S ⊂ C`, and `C¹` regularity.
3. **Lie-derivative formulas and Theorem 2 / Corollary 1**
   (`switchingFun_lieDeriv_f`, `switchingFun_fderiv_comp_g`,
   `activatedBacksteppingCBF_lieDeriv_f`, `activatedBacksteppingCBF_fderiv_comp_g`,
   `activatedBacksteppingCBF_fderiv_comp_g_eq_zero_iff`,
   `isControlBarrierFunctionWith_activatedBacksteppingCBF`,
   `isSafeOn_activatedBacksteppingCBF`):
   (`eq:hdot_activated`, `eq:Lfs_Lgs`, `eq:activated_Lgh_vs_s`), Theorem 2 (`theo:newCBF`),
   Corollary 1, and constructive single-integrator virtual controller design via
   `smoothSafetyFilter`.
4. **Comparison with backstepping and ReCBFs (Remark 1)** (`rem:comparison`):
   bypassing `Dκ` and `L_g h = 0` (`qpSafetyFilter ... = k_d` on `0 ≤ s`), and safe-set
   comparison against `backsteppingCBF`.

## Main declarations

* `Papers.arxiv_2508_20822.requ`, `Papers.arxiv_2508_20822.rectifiedExtClassK`,
  `Papers.arxiv_2508_20822.signedSq`
* `Papers.arxiv_2508_20822.switchingFun`,
  `Papers.arxiv_2508_20822.activatedBacksteppingCBF`,
  `Papers.arxiv_2508_20822.activatedBacksteppingCBF_eq_ite`,
  `Papers.arxiv_2508_20822.activatedBacksteppingCBF_safeSet_subset_constraintSet`
* `Papers.arxiv_2508_20822.isControlBarrierFunctionWith_activatedBacksteppingCBF`,
  `Papers.arxiv_2508_20822.isSafeOn_activatedBacksteppingCBF`,
  `Papers.arxiv_2508_20822.singleIntSmoothVirtualControl_topdyn`
* `Papers.arxiv_2508_20822.qpSafetyFilter_activatedBacksteppingCBF_of_nonneg`,
  `Papers.arxiv_2508_20822.backsteppingCBF_le_activatedBacksteppingCBF_of_nonneg`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section III):
  - `\label{eq:newCBF}`, `\label{eq:activated}`:
    `switchingFun`, `activatedBacksteppingCBF`, `activatedBacksteppingCBF_eq_ite`.
  - `\label{theo:newCBF}`, `\label{eq:activated_Lgh_vs_s}`:
    `hasDerivAt_rectifiedExtClassK`, `rectifiedExtClassK_neg_eq_zero_iff`,
    `activatedBacksteppingCBF_lieDeriv_f`, `activatedBacksteppingCBF_fderiv_comp_g`,
    `switchingFun_lieDeriv_f`, `switchingFun_fderiv_comp_g`,
    `activatedBacksteppingCBF_fderiv_comp_g_eq_zero_iff`,
    `isControlBarrierFunctionWith_activatedBacksteppingCBF`.
  - Corollary 1 and `\label{rem:comparison}`:
    `isSafeOn_activatedBacksteppingCBF`,
    `qpSafetyFilter_activatedBacksteppingCBF_of_nonneg`,
    `backsteppingCBF_le_activatedBacksteppingCBF_of_nonneg`,
    `backsteppingCBF_le_activatedBacksteppingCBF_signedSq`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2508_20822

/-! ### ReQU and Rectified Extended Class-K Activations -/

section Activation

/-- Rectified quadratic unit `ReQU(s) = (ReLU s) ^ 2` (`line 496`). -/
def requ (s : ℝ) : ℝ := Real.relu s ^ 2

theorem requ_def (s : ℝ) : requ s = Real.relu s ^ 2 := by rfl

@[simp, grind =]
theorem requ_of_nonpos {s : ℝ} (hs : s ≤ 0) : requ s = 0 := by
  rw [requ_def, Real.relu_of_nonpos hs, sq, mul_zero]

@[simp, grind =]
theorem requ_of_pos {s : ℝ} (hs : 0 < s) : requ s = s ^ 2 := by
  rw [requ_def, Real.relu_of_nonneg hs.le]

/-- Nonnegativity of `requ`. -/
theorem requ_nonneg (s : ℝ) : 0 ≤ requ s := sq_nonneg _

/-- Exact derivative of `requ` everywhere on `ℝ`: `deriv requ s = 2 * Real.relu s`. -/
theorem hasDerivAt_requ (s : ℝ) : HasDerivAt requ (2 * Real.relu s) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [Real.relu_of_nonpos hs_neg.le, mul_zero]
    have hev : requ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with t ht
      exact requ_of_nonpos (le_of_lt ht)
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [Real.relu_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsq0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (t ^ 2 - 0 ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa only [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp h0
    refine squeeze_zero_norm ?_ (by simpa only [norm_zero] using hsq0.norm)
    intro t
    rw [zero_add, requ_of_nonpos le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total t 0 with ht | ht
    · rw [requ_of_nonpos ht, abs_zero]
      exact abs_nonneg _
    · rw [requ_def, Real.relu_of_nonneg ht]
      simp
  · rw [Real.relu_of_nonneg hs_pos.le]
    have hev : requ =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs_pos] with t ht
      exact requ_of_pos ht
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact hpow.congr_of_eventuallyEq hev

/-- `requ` is `C^1` on `ℝ`. -/
theorem contDiff_requ : ContDiff ℝ 1 requ := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_requ s).differentiableAt, ?_⟩
  rw [show deriv requ = fun s ↦ 2 * Real.relu s from funext fun s ↦ (hasDerivAt_requ s).deriv]
  exact continuous_const.mul Real.continuous_relu

/-- Rectified extended class-$\mathcal{K}$ activation `Θ(s) = ReLU(γ(s))` (`eq:activated`). -/
def rectifiedExtClassK (γ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.relu (γ s)

theorem rectifiedExtClassK_def (γ : ℝ → ℝ) (s : ℝ) :
    rectifiedExtClassK γ s = Real.relu (γ s) := by rfl

/-- Nonnegativity of `rectifiedExtClassK`. -/
theorem rectifiedExtClassK_nonneg (γ : ℝ → ℝ) (s : ℝ) : 0 ≤ rectifiedExtClassK γ s :=
  Real.relu_nonneg (γ s)

/-- `rectifiedExtClassK γ (-s) = 0 ↔ 0 ≤ s` for extended class-$\mathcal{K}$ `γ`
(`eq:theta_prop`). -/
theorem rectifiedExtClassK_neg_eq_zero_iff {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    {s : ℝ} :
    rectifiedExtClassK γ (-s) = 0 ↔ 0 ≤ s := by
  rw [rectifiedExtClassK_def, Real.relu_def, max_eq_left_iff]
  constructor
  · intro hle
    by_contra hs
    exact absurd (hγ.pos_of_pos (neg_pos.mpr (not_le.mp hs))) (not_lt.mpr hle)
  · intro hs
    exact hγ.nonpos_of_nonpos (neg_nonpos.mpr hs)

/-- Exact derivative of `rectifiedExtClassK γ` everywhere on `ℝ` (`theo:newCBF`). -/
theorem hasDerivAt_rectifiedExtClassK {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) (s : ℝ) :
    HasDerivAt (rectifiedExtClassK γ) (if s ≤ 0 then 0 else deriv γ s) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · split_ifs with h
    · have hev : rectifiedExtClassK γ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs_neg] with t ht
        rw [rectifiedExtClassK_def]
        exact Real.relu_of_nonpos (hγ.nonpos_of_nonpos (le_of_lt ht))
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · exact absurd hs_neg.le h
  · split_ifs with h
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : deriv γ 0 = 0 := (hγ0 0).mpr rfl
      have hslope_γ : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ t - γ 0)) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [zero_add, h0, smul_eq_mul] using
          hasDerivAt_iff_tendsto_slope_zero.mp
            (((hγ_c1.differentiable one_ne_zero 0).hasDerivAt).congr_deriv h0)
      refine squeeze_zero_norm ?_ (by simpa only [norm_zero] using hslope_γ.norm)
      intro t
      rw [zero_add, rectifiedExtClassK_def, rectifiedExtClassK_def,
        Real.relu_of_nonpos (x := γ 0) hγ.map_zero.le, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases le_total t 0 with ht | ht
      · rw [Real.relu_of_nonpos (x := γ t) (hγ.nonpos_of_nonpos ht), abs_zero]
        exact abs_nonneg _
      · rw [Real.relu_of_nonneg (x := γ t) (hγ.nonneg_of_nonneg ht), hγ.map_zero, sub_zero]
    · exact absurd le_rfl h
  · split_ifs with h
    · exact absurd hs_pos (not_lt.mpr h)
    · have hev : rectifiedExtClassK γ =ᶠ[𝓝 s] γ := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t ht
        rw [rectifiedExtClassK_def]
        exact Real.relu_of_nonneg (hγ.nonneg_of_nonneg (le_of_lt ht))
      exact ((hγ_c1.differentiable one_ne_zero s).hasDerivAt).congr_of_eventuallyEq hev

/-- `rectifiedExtClassK γ` is `C^1` on `ℝ` (`theo:newCBF`). -/
theorem contDiff_rectifiedExtClassK {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    ContDiff ℝ 1 (rectifiedExtClassK γ) := by
  rw [contDiff_one_iff_deriv]
  have hderiv : ∀ s, deriv (rectifiedExtClassK γ) s = if s ≤ 0 then 0 else deriv γ s :=
    fun s ↦ (hasDerivAt_rectifiedExtClassK hγ hγ_c1 hγ0 s).deriv
  refine ⟨fun s ↦ (hasDerivAt_rectifiedExtClassK hγ hγ_c1 hγ0 s).differentiableAt, ?_⟩
  rw [show deriv (rectifiedExtClassK γ) = fun s ↦ if s ≤ 0 then 0 else deriv γ s from
    funext hderiv]
  refine Continuous.if_le continuous_const (hγ_c1.continuous_deriv le_rfl)
    continuous_id continuous_const fun s hs ↦ ?_
  have hs0 : s = 0 := by linarith
  subst hs0
  simp [(hγ0 0).mpr rfl]

/-- Zero-derivative characterization of `rectifiedExtClassK γ` (`eq:theta_prop`):
`deriv (rectifiedExtClassK γ) (-s) = 0 ↔ 0 ≤ s`. -/
theorem deriv_rectifiedExtClassK_neg_eq_zero_iff {γ : ℝ → ℝ} (hγ : Dynamics.IsExtendedClassK γ)
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ0 : ∀ t, deriv γ t = 0 ↔ t = 0) {s : ℝ} :
    deriv (rectifiedExtClassK γ) (-s) = 0 ↔ 0 ≤ s := by
  rw [(hasDerivAt_rectifiedExtClassK hγ hγ_c1 hγ0 (-s)).deriv]
  split_ifs with h
  · exact iff_of_true rfl (by linarith)
  · refine iff_of_false ?_ (by linarith)
    intro hzero
    have hneg0 : -s = 0 := (hγ0 (-s)).mp hzero
    linarith

/-- Odd quadratic extended class-$\mathcal{K}$ function `s ↦ c * |s| * s` yielding
`rectifiedExtClassK (signedSq c) s = c * requ s` (`line 496`). -/
def signedSq (c s : ℝ) : ℝ := c * |s| * s

theorem signedSq_def (c s : ℝ) : signedSq c s = c * |s| * s := by rfl

/-- `signedSq c` belongs to extended class-$\mathcal{K}$ for `0 < c`. -/
theorem isExtendedClassK_signedSq {c : ℝ} (hc : 0 < c) :
    Dynamics.IsExtendedClassK (signedSq c) := by
  refine ⟨by simp [signedSq_def], fun a b hab ↦ ?_⟩
  dsimp only [signedSq]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith
    nlinarith
  · linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    have hnonpos : c * (-a) * a ≤ 0 := by
      have : 0 ≤ c * (-a) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      nlinarith
    rcases eq_or_lt_of_le ha with rfl | ha_lt
    · have hb_pos : 0 < b := hab
      have : 0 < c * b ^ 2 := mul_pos hc (sq_pos_of_pos hb_pos)
      nlinarith
    · have ha_pos : 0 < -a := neg_pos.mpr ha_lt
      have : 0 < c * (-a) ^ 2 := mul_pos hc (sq_pos_of_pos ha_pos)
      have hnonneg : 0 ≤ c * b ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    have hsq : b ^ 2 < a ^ 2 := by nlinarith
    nlinarith

/-- Exact derivative of `signedSq c`: `deriv (signedSq c) s = 2 * c * |s|`. -/
theorem hasDerivAt_signedSq (c s : ℝ) : HasDerivAt (signedSq c) (2 * c * |s|) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [abs_of_neg hs_neg]
    have hev : signedSq c =ᶠ[𝓝 s] fun t : ℝ ↦ -(c * t ^ 2) := by
      filter_upwards [Iio_mem_nhds hs_neg] with t ht
      rw [signedSq_def, abs_of_neg ht]
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ -(c * t ^ 2)) (2 * c * (-s)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul c
      have h2 := h1.neg
      exact h2.congr_deriv (by ring)
    exact hpow.congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlin : Tendsto (fun t : ℝ ↦ |c| * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |c| * |t|) := continuous_const.mul continuous_abs
      have ht0 : Tendsto (fun t : ℝ ↦ |c| * |t|) (𝓝 0) (𝓝 0) := by
        simpa using hcont.continuousAt.tendsto (x := 0)
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm ?_ hlin
    intro t
    rw [zero_add, signedSq_def, signedSq_def, abs_zero, mul_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_abs]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [abs_inv]
      exact le_of_eq (calc |t|⁻¹ * (|c| * |t| * |t|) = |c| * |t| * (|t|⁻¹ * |t|) := by ring
        _ = |c| * |t| := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht), mul_one])
  · rw [abs_of_pos hs_pos]
    have hev : signedSq c =ᶠ[𝓝 s] fun t : ℝ ↦ c * t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs_pos] with t ht
      rw [signedSq_def, abs_of_pos ht]
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * s) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul c
      exact h1.congr_deriv (by ring)
    exact hpow.congr_of_eventuallyEq hev

/-- `signedSq c` is `C^1` with `deriv (signedSq c) s = 0 ↔ s = 0` when `0 < c`. -/
theorem contDiff_signedSq (c : ℝ) : ContDiff ℝ 1 (signedSq c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_signedSq c s).differentiableAt, ?_⟩
  rw [show deriv (signedSq c) = fun s ↦ 2 * c * |s| from
    funext fun s ↦ (hasDerivAt_signedSq c s).deriv]
  exact continuous_const.mul continuous_abs

theorem deriv_signedSq_eq_zero_iff {c : ℝ} (hc : 0 < c) (s : ℝ) :
    deriv (signedSq c) s = 0 ↔ s = 0 := by
  rw [(hasDerivAt_signedSq c s).deriv, mul_eq_zero]
  simp [hc.ne']

/-- `rectifiedExtClassK (signedSq c) s = c * requ s` for `0 ≤ c` (`line 496`). -/
theorem rectifiedExtClassK_signedSq {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    rectifiedExtClassK (signedSq c) s = c * requ s := by
  rw [rectifiedExtClassK_def, signedSq_def]
  rcases le_total s 0 with hs | hs
  · rw [requ_of_nonpos hs, mul_zero, abs_of_nonpos hs]
    exact Real.relu_of_nonpos (by nlinarith [mul_nonneg hc (mul_nonneg (neg_nonneg.mpr hs)
      (neg_nonneg.mpr hs))])
  · rw [requ_def, Real.relu_of_nonneg hs, abs_of_nonneg hs]
    have heq : c * s * s = c * s ^ 2 := by ring
    rw [heq]
    exact Real.relu_of_nonneg (mul_nonneg hc (sq_nonneg s))

end Activation

/-! ### Activated Backstepping CBF and Theorem 2 -/

section ActivatedBackstepping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Switching function (`eq:switching`):
`s(x) = dotPsi ψ (y x) (dotY f y x) - dotPsi ψ (y x) (κ (y x))`. -/
noncomputable def switchingFun {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : E) : ℝ :=
  dotPsi ψ (y x) (dotY f y x) - dotPsi ψ (y x) (κ (y x))

theorem switchingFun_def {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : E) :
    switchingFun f y ψ κ x = dotPsi ψ (y x) (dotY f y x) - dotPsi ψ (y x) (κ (y x)) := by rfl

/-- Vector-difference form of `switchingFun` (`eq:switching` second line). -/
theorem switchingFun_eq_dotPsi_sub {p : ℕ} (f : E → E) (y : E → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → ℝ) (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : E) :
    switchingFun f y ψ κ x = dotPsi ψ (y x) (dotY f y x - κ (y x)) := by
  rw [switchingFun_def, dotPsi_sub]

/-- When `fderiv ℝ ψ (y x) = 0`, `switchingFun f y ψ κ x = 0` (`line 569`). -/
theorem switchingFun_eq_zero_of_fderiv_eq_zero {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {x : E}
    (h0 : fderiv ℝ ψ (y x) = 0) :
    switchingFun f y ψ κ x = 0 := by
  simp [switchingFun_def, dotPsi_def, h0]

/-- Activated Backstepping CBF (`eq:activated`):
`h(x) = ψ(y(x)) - rectifiedExtClassK γ (-switchingFun f y ψ κ x)`. -/
noncomputable def activatedBacksteppingCBF {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (γ : ℝ → ℝ) (x : E) : ℝ :=
  ψ (y x) - rectifiedExtClassK γ (-switchingFun f y ψ κ x)

theorem activatedBacksteppingCBF_def {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (γ : ℝ → ℝ) (x : E) :
    activatedBacksteppingCBF f y ψ κ γ x =
      ψ (y x) - rectifiedExtClassK γ (-switchingFun f y ψ κ x) := by rfl

/-- Piecewise form (`eq:newCBF`): `ψ(y(x))` on `0 ≤ s(x)` and `ψ(y(x)) - γ(-s(x))` on
`s(x) < 0`. -/
theorem activatedBacksteppingCBF_eq_ite {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {γ : ℝ → ℝ}
    (hγ : Dynamics.IsExtendedClassK γ) (x : E) :
    activatedBacksteppingCBF f y ψ κ γ x =
      if 0 ≤ switchingFun f y ψ κ x then ψ (y x)
      else ψ (y x) - γ (-switchingFun f y ψ κ x) := by
  rw [activatedBacksteppingCBF_def, rectifiedExtClassK_def]
  split_ifs with hs
  · rw [Real.relu_of_nonpos (hγ.nonpos_of_nonpos (neg_nonpos.mpr hs)), sub_zero]
  · rw [Real.relu_of_nonneg (hγ.nonneg_of_nonneg (neg_nonneg.mpr (le_of_not_ge hs)))]

/-- On `0 ≤ switchingFun f y ψ κ x`, `activatedBacksteppingCBF` coincides with `ψ ∘ y`. -/
theorem activatedBacksteppingCBF_eq_of_nonneg {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {γ : ℝ → ℝ}
    (hγ : Dynamics.IsExtendedClassK γ) {x : E} (hs : 0 ≤ switchingFun f y ψ κ x) :
    activatedBacksteppingCBF f y ψ κ γ x = ψ (y x) := by
  rw [activatedBacksteppingCBF_eq_ite f y ψ κ hγ x]
  split_ifs
  rfl

/-- `activatedBacksteppingCBF` never exceeds `ψ ∘ y` (`line 520`). -/
theorem activatedBacksteppingCBF_le_psi_comp_y {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (γ : ℝ → ℝ) (x : E) :
    activatedBacksteppingCBF f y ψ κ γ x ≤ ψ (y x) := by
  rw [activatedBacksteppingCBF_def]
  linarith [rectifiedExtClassK_nonneg γ (-switchingFun f y ψ κ x)]

/-- Safe set of `activatedBacksteppingCBF` is contained in `constraintSet y ψ` (`S ⊂ C`). -/
theorem activatedBacksteppingCBF_safeSet_subset_constraintSet {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (γ : ℝ → ℝ) :
    Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ constraintSet y ψ := fun x hx ↦
  (mem_constraintSet_iff y ψ x).mpr
    (((Dynamics.mem_safeSet_iff _ x).mp hx).trans
      (activatedBacksteppingCBF_le_psi_comp_y f y ψ κ γ x))

/-- Regularity (`C^1` on `E_dom`) of `switchingFun` when `κ` is `C^1` on `Y_dom` and
`MapsTo y E_dom Y_dom` (`theo:newCBF`). -/
theorem contDiffOn_switchingFun_on {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hy_mem : MapsTo y E_dom Y_dom)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom) :
    ContDiffOn ℝ 1 (switchingFun f y ψ κ) E_dom := by
  have hfψ : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hdiff : ContDiffOn ℝ 1 (fun x ↦ dotY f y x - κ (y x)) E_dom :=
    hdy.sub (hκ.comp hy hy_mem)
  have heq : switchingFun f y ψ κ = fun x ↦ fderiv ℝ ψ (y x) (dotY f y x - κ (y x)) := by
    funext x
    rw [switchingFun_eq_dotPsi_sub, dotPsi_def]
  rw [heq]
  exact (hfψ.comp_contDiffOn hy).clm_apply hdiff

/-- Regularity (`C^1` on `E_dom`) of `switchingFun` (`theo:newCBF`). -/
theorem contDiffOn_switchingFun {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {E_dom : Set E}
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiff ℝ 1 κ) :
    ContDiffOn ℝ 1 (switchingFun f y ψ κ) E_dom :=
  contDiffOn_switchingFun_on (mapsTo_univ y E_dom) hy hdy hψ hκ.contDiffOn

theorem contDiffOn_activatedBacksteppingCBF_on {p : ℕ} {f : E → E}
    {y : E → EuclideanSpace ℝ (Fin p)} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {γ : ℝ → ℝ}
    {E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hy_mem : MapsTo y E_dom Y_dom)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    ContDiffOn ℝ 1 (activatedBacksteppingCBF f y ψ κ γ) E_dom := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ_comp : ContDiffOn ℝ 1 (fun x ↦ ψ (y x)) E_dom := hψ1.comp_contDiffOn hy
  have hs_c1 : ContDiffOn ℝ 1 (fun x ↦ -switchingFun f y ψ κ x) E_dom :=
    (contDiffOn_switchingFun_on hy_mem hy hdy hψ hκ).neg
  exact hψ_comp.sub ((contDiff_rectifiedExtClassK hγ_K hγ_c1 hγ0).comp_contDiffOn hs_c1)

theorem contDiffOn_activatedBacksteppingCBF {p : ℕ} {f : E → E}
    {y : E → EuclideanSpace ℝ (Fin p)} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {γ : ℝ → ℝ} {E_dom : Set E}
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiff ℝ 1 κ)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    ContDiffOn ℝ 1 (activatedBacksteppingCBF f y ψ κ γ) E_dom :=
  contDiffOn_activatedBacksteppingCBF_on (mapsTo_univ y E_dom) hy hdy hψ hκ.contDiffOn
    hγ_K hγ_c1 hγ0

/-- Expansion of `L_f s(x)` (`eq:Lfs_Lgs` first line). -/
theorem switchingFun_lieDeriv_f {p : ℕ} {f : E → E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x)) :
    Dynamics.lieDeriv f (switchingFun f y ψ κ) x =
      fderiv ℝ (fun w ↦ dotPsi ψ w (dotY f y x - κ w)) (y x) (dotY f y x) +
        dotPsi ψ (y x) (Dynamics.lieDeriv f (dotY f y) x) := by
  let err0 : EuclideanSpace ℝ (Fin p) := dotY f y x - κ (y x)
  have hfψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (y x) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (y x)
  have hκ_comp : DifferentiableAt ℝ (fun z ↦ κ (y z)) x := hκ.comp x hy
  have herr_diff : DifferentiableAt ℝ (fun z ↦ dotY f y z - κ (y z)) x := hdy.sub hκ_comp
  have hfψ_comp : HasFDerivAt (fun z ↦ fderiv ℝ ψ (y z))
      ((fderiv ℝ (fderiv ℝ ψ) (y x)).comp (fderiv ℝ y x)) x :=
    (hfψ_diff.hasFDerivAt.comp x hy.hasFDerivAt)
  have hclm_prod : HasFDerivAt (fun z ↦ fderiv ℝ ψ (y z) (dotY f y z - κ (y z)))
      ((fderiv ℝ ψ (y x)).comp (fderiv ℝ (fun z ↦ dotY f y z - κ (y z)) x) +
        ((fderiv ℝ (fderiv ℝ ψ) (y x)).comp (fderiv ℝ y x)).flip err0) x :=
    hfψ_comp.clm_apply herr_diff.hasFDerivAt
  have hs_eq : switchingFun f y ψ κ = fun z ↦ fderiv ℝ ψ (y z) (dotY f y z - κ (y z)) := by
    funext z
    rw [switchingFun_eq_dotPsi_sub, dotPsi_def]
  have h1 : HasFDerivAt (fun w ↦ dotPsi ψ w (dotY f y x - κ w))
      ((fderiv ℝ (fderiv ℝ ψ) (y x)).flip (dotY f y x - κ (y x)) -
        (fderiv ℝ ψ (y x)).comp (fderiv ℝ κ (y x))) (y x) := by
    have heq_fn : (fun w ↦ dotPsi ψ w (dotY f y x - κ w)) =
        fun w ↦ fderiv ℝ ψ w (dotY f y x - κ w) := by
      funext w
      rw [dotPsi_def]
    rw [heq_fn]
    have hdiff_w : HasFDerivAt (fun w ↦ dotY f y x - κ w) (-(fderiv ℝ κ (y x))) (y x) :=
      hκ.hasFDerivAt.const_sub (dotY f y x)
    have hclm1 := hfψ_diff.hasFDerivAt.clm_apply hdiff_w
    rw [ContinuousLinearMap.comp_neg, add_comm, ← sub_eq_add_neg] at hclm1
    exact hclm1
  have herr_fd : fderiv ℝ (fun z ↦ dotY f y z - κ (y z)) x =
      fderiv ℝ (dotY f y) x - fderiv ℝ (fun z ↦ κ (y z)) x :=
    (hdy.hasFDerivAt.sub hκ_comp.hasFDerivAt).fderiv
  rw [Dynamics.lieDeriv_def, hs_eq, hclm_prod.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, herr_fd, sub_apply,
    show fderiv ℝ (fun z ↦ κ (y z)) x = (fderiv ℝ κ (y x)).comp (fderiv ℝ y x) from
      (hκ.hasFDerivAt.comp x hy.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    h1.fderiv, sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  simp only [dotPsi_def, dotY_def, Dynamics.lieDeriv_def, err0, map_sub,
    ContinuousLinearMap.comp_apply]
  ring

/-- Identity `L_g s(x) = (∂ψ/∂y)(y x) ∘ L_g L_f y(x)` under `L_g y(x) = 0` (`eq:Lfs_Lgs`). -/
theorem switchingFun_fderiv_comp_g {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hlg : (fderiv ℝ y x).comp (g x) = 0) :
    (fderiv ℝ (switchingFun f y ψ κ) x).comp (g x) =
      (fderiv ℝ ψ (y x)).comp (decouplingMap f g y x) := by
  let err0 : EuclideanSpace ℝ (Fin p) := dotY f y x - κ (y x)
  have hfψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (y x) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (y x)
  have hκ_comp : DifferentiableAt ℝ (fun z ↦ κ (y z)) x := hκ.comp x hy
  have herr_diff : DifferentiableAt ℝ (fun z ↦ dotY f y z - κ (y z)) x := hdy.sub hκ_comp
  have hfψ_comp : HasFDerivAt (fun z ↦ fderiv ℝ ψ (y z))
      ((fderiv ℝ (fderiv ℝ ψ) (y x)).comp (fderiv ℝ y x)) x :=
    (hfψ_diff.hasFDerivAt.comp x hy.hasFDerivAt)
  have hclm_prod : HasFDerivAt (fun z ↦ fderiv ℝ ψ (y z) (dotY f y z - κ (y z)))
      ((fderiv ℝ ψ (y x)).comp (fderiv ℝ (fun z ↦ dotY f y z - κ (y z)) x) +
        ((fderiv ℝ (fderiv ℝ ψ) (y x)).comp (fderiv ℝ y x)).flip err0) x :=
    hfψ_comp.clm_apply herr_diff.hasFDerivAt
  have hs_eq : switchingFun f y ψ κ = fun z ↦ fderiv ℝ ψ (y z) (dotY f y z - κ (y z)) := by
    funext z
    rw [switchingFun_eq_dotPsi_sub, dotPsi_def]
  have herr_fd : fderiv ℝ (fun z ↦ dotY f y z - κ (y z)) x =
      fderiv ℝ (dotY f y) x - fderiv ℝ (fun z ↦ κ (y z)) x :=
    (hdy.hasFDerivAt.sub hκ_comp.hasFDerivAt).fderiv
  ext u
  rw [ContinuousLinearMap.comp_apply, hs_eq, hclm_prod.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, herr_fd, sub_apply,
    show fderiv ℝ (fun z ↦ κ (y z)) x = (fderiv ℝ κ (y x)).comp (fderiv ℝ y x) from
      (hκ.hasFDerivAt.comp x hy.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,
    show fderiv ℝ y x (g x u) = 0 from DFunLike.congr_fun hlg u,
    map_zero, sub_zero, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    show fderiv ℝ y x (g x u) = 0 from DFunLike.congr_fun hlg u,
    map_zero, zero_apply, add_zero, ContinuousLinearMap.comp_apply, decouplingMap_def,
    ContinuousLinearMap.comp_apply]

/-- Drift and control Lie derivatives of `activatedBacksteppingCBF` (`eq:hdot_activated`). -/
theorem activatedBacksteppingCBF_fderiv {p : ℕ} {f : E → E}
    {y : E → EuclideanSpace ℝ (Fin p)} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {γ : ℝ → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    fderiv ℝ (activatedBacksteppingCBF f y ψ κ γ) x =
      fderiv ℝ (fun z ↦ ψ (y z)) x +
        deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) •
          fderiv ℝ (switchingFun f y ψ κ) x := by
  have hψ_diff : DifferentiableAt ℝ ψ (y x) :=
    (hψ.of_le (by norm_num) |>.differentiable one_ne_zero) (y x)
  have hψ_comp : DifferentiableAt ℝ (fun z ↦ ψ (y z)) x := hψ_diff.comp x hy
  have hfψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (y x) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (y x)
  have herr_diff : DifferentiableAt ℝ (fun z ↦ dotY f y z - κ (y z)) x :=
    hdy.sub (hκ.comp x hy)
  have hs_diff : DifferentiableAt ℝ (switchingFun f y ψ κ) x := by
    have hs_eq : switchingFun f y ψ κ = fun z ↦ fderiv ℝ ψ (y z) (dotY f y z - κ (y z)) := by
      funext z
      rw [switchingFun_eq_dotPsi_sub, dotPsi_def]
    rw [hs_eq]
    exact (hfψ_diff.comp x hy).clm_apply herr_diff
  have hΘ_at : HasDerivAt (rectifiedExtClassK γ)
      (deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x))
      (-switchingFun f y ψ κ x) := by
    have hd := hasDerivAt_rectifiedExtClassK hγ_K hγ_c1 hγ0 (-switchingFun f y ψ κ x)
    rwa [← hd.deriv] at hd
  have hs_neg : HasFDerivAt (fun z ↦ -switchingFun f y ψ κ z)
      (-fderiv ℝ (switchingFun f y ψ κ) x) x := hs_diff.hasFDerivAt.neg
  have hcomp_at : HasFDerivAt
      (fun z ↦ rectifiedExtClassK γ (-switchingFun f y ψ κ z))
      (deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) •
        (-fderiv ℝ (switchingFun f y ψ κ) x)) x := by
    simpa only [Function.comp_def] using hΘ_at.comp_hasFDerivAt x hs_neg
  have hres := (hψ_comp.hasFDerivAt.sub hcomp_at).fderiv
  rw [smul_neg, sub_neg_eq_add] at hres
  exact hres

theorem activatedBacksteppingCBF_lieDeriv_f {p : ℕ} {f : E → E}
    {y : E → EuclideanSpace ℝ (Fin p)} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {γ : ℝ → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) :
    Dynamics.lieDeriv f (activatedBacksteppingCBF f y ψ κ γ) x =
      dotPsi ψ (y x) (dotY f y x) +
        deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) *
          Dynamics.lieDeriv f (switchingFun f y ψ κ) x := by
  have hψ_diff : DifferentiableAt ℝ ψ (y x) :=
    (hψ.of_le (by norm_num) |>.differentiable one_ne_zero) (y x)
  rw [Dynamics.lieDeriv_def, activatedBacksteppingCBF_fderiv hy hdy hψ hκ hγ_K hγ_c1 hγ0,
    add_apply, smul_apply, smul_eq_mul, ← Dynamics.lieDeriv_def,
    ← Dynamics.lieDeriv_def, lieDeriv_comp_y hy hψ_diff]

theorem activatedBacksteppingCBF_fderiv_comp_g {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hlg : (fderiv ℝ y x).comp (g x) = 0) :
    (fderiv ℝ (activatedBacksteppingCBF f y ψ κ γ) x).comp (g x) =
      deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) •
        (fderiv ℝ ψ (y x)).comp (decouplingMap f g y x) := by
  have hψ_diff : DifferentiableAt ℝ ψ (y x) :=
    (hψ.of_le (by norm_num) |>.differentiable one_ne_zero) (y x)
  have hψ_g : (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) = 0 := by
    rw [show (fun z ↦ ψ (y z)) = ψ ∘ y from rfl, fderiv_comp x hψ_diff hy,
      ContinuousLinearMap.comp_assoc, hlg, ContinuousLinearMap.comp_zero]
  rw [activatedBacksteppingCBF_fderiv hy hdy hψ hκ hγ_K hγ_c1 hγ0,
    ContinuousLinearMap.add_comp, hψ_g, zero_add, ContinuousLinearMap.smul_comp,
    switchingFun_fderiv_comp_g hy hdy hψ hκ hlg]

/-- Singular-locus characterization (`eq:activated_Lgh_vs_s`): under Assumption 1,
`L_g h(x) = 0 ↔ Θ'(-s(x)) = 0 ↔ s(x) ≥ 0`. -/
theorem activatedBacksteppingCBF_fderiv_comp_g_eq_zero_iff {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ → ℝ} {E_dom : Set E} {x : E} (hx : x ∈ E_dom)
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom) :
    ((fderiv ℝ (activatedBacksteppingCBF f y ψ κ γ) x).comp (g x) = 0 ↔
      deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0) ∧
    (deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 ↔
      0 ≤ switchingFun f y ψ κ x) := by
  have htheta : deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 ↔
      0 ≤ switchingFun f y ψ κ x :=
    deriv_rectifiedExtClassK_neg_eq_zero_iff hγ_K hγ_c1 hγ0
  have hlg : (fderiv ℝ y x).comp (g x) = 0 :=
    ((hasRelDegTwoAssumption_iff f g y E_dom).mp hreldeg x hx).1
  refine ⟨?_, htheta⟩
  rw [activatedBacksteppingCBF_fderiv_comp_g hy hdy hψ hκ hγ_K hγ_c1 hγ0 hlg]
  constructor
  · intro hprod
    rcases smul_eq_zero.mp hprod with h0 | hcomp0
    · exact h0
    · have hψ0 : fderiv ℝ ψ (y x) = 0 := hreldeg.left_nullspace_trivial hx hcomp0
      have hs0 : switchingFun f y ψ κ x = 0 :=
        switchingFun_eq_zero_of_fderiv_eq_zero f y ψ κ hψ0
      exact htheta.mpr (hs0 ▸ le_rfl)
  · intro h0
    rw [h0, zero_smul]

private lemma activatedBacksteppingCBF_pointwise_cbf_on {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hE_open : IsOpen E_dom) (hY_open : IsOpen Y_dom)
    (hy_mem : MapsTo y E_dom Y_dom)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x))) :
    ∀ x ∈ E_dom,
      (fderiv ℝ (activatedBacksteppingCBF f y ψ κ γ) x).comp (g x) = 0 →
        -α (activatedBacksteppingCBF f y ψ κ γ x) <
          Dynamics.lieDeriv f (activatedBacksteppingCBF f y ψ κ γ) x := by
  intro x hx
  have hy_diff : DifferentiableAt ℝ y x :=
    (hy.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hdy_diff : DifferentiableAt ℝ (dotY f y) x :=
    (hdy.contDiffAt (hE_open.mem_nhds hx)).differentiableAt one_ne_zero
  have hκ_diff : DifferentiableAt ℝ κ (y x) :=
    (hκ.contDiffAt (hY_open.mem_nhds (hy_mem hx))).differentiableAt one_ne_zero
  intro hlg_h
  have hchar := activatedBacksteppingCBF_fderiv_comp_g_eq_zero_iff hx hy_diff hdy_diff hψ hκ_diff
    hγ_K hγ_c1 hγ0 hreldeg
  have hθ0 : deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 := hchar.1.mp hlg_h
  have hs0 : 0 ≤ switchingFun f y ψ κ x := hchar.2.mp hθ0
  rw [activatedBacksteppingCBF_eq_of_nonneg f y ψ κ hγ_K hs0,
    activatedBacksteppingCBF_lieDeriv_f hy_diff hdy_diff hψ hκ_diff hγ_K hγ_c1 hγ0,
    hθ0, zero_mul, add_zero]
  have hge_κ : dotPsi ψ (y x) (κ (y x)) ≤ dotPsi ψ (y x) (dotY f y x) := by
    rw [switchingFun_def] at hs0
    linarith
  exact lt_of_lt_of_le (htop x hx) hge_κ

/-- **Theorem 2 (`theo:newCBF`, open output domain `Y_dom`)**: under Assumption 1
(`assum:reldeg`) and top-dynamics virtual controller condition (`eq:topdyn`) for `κ` `C^1` on an
open output set `Y_dom ⊇ y '' E_dom`, `activatedBacksteppingCBF` is a valid CBF on `E_dom`. -/
theorem isControlBarrierFunctionWith_activatedBacksteppingCBF_on {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hE_open : IsOpen E_dom) (hY_open : IsOpen Y_dom)
    (hy_mem : MapsTo y E_dom Y_dom)
    (hSE : Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x))) :
    IsControlBarrierFunctionWith f g (activatedBacksteppingCBF f y ψ κ γ) α E_dom :=
  cbf_lemma_with.mpr ⟨hE_open, hSE, hα_cont, hα_K,
    activatedBacksteppingCBF_pointwise_cbf_on hE_open hY_open hy_mem hγ_K hγ_c1 hγ0 hy hdy hψ
      hκ hreldeg htop⟩

/-- **Theorem 2 (`theo:newCBF`, restricted state-space domain `X_dom`)**: when the system is
posed on an open state-space domain `X_dom` (`X_dom ∩ safeSet h ⊆ E_dom`),
`activatedBacksteppingCBF` is a valid CBF on `X_dom`. -/
theorem isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {X_dom E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hX_open : IsOpen X_dom) (hE_open : IsOpen E_dom) (hY_open : IsOpen Y_dom)
    (hy_mem : MapsTo y E_dom Y_dom)
    (hXSE : X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x))) :
    IsControlBarrierFunctionWithOn f g (activatedBacksteppingCBF f y ψ κ γ) α X_dom E_dom :=
  cbf_lemma_with_on.mpr ⟨hX_open, hE_open, hXSE, hα_cont, hα_K,
    activatedBacksteppingCBF_pointwise_cbf_on hE_open hY_open hy_mem hγ_K hγ_c1 hγ0 hy hdy hψ
      hκ hreldeg htop⟩

/-- **Theorem 2 (`theo:newCBF`)**: under Assumption 1 (`assum:reldeg`) and top-dynamics virtual
controller condition (`eq:topdyn`), `activatedBacksteppingCBF` is a valid CBF on `E_dom`. -/
theorem isControlBarrierFunctionWith_activatedBacksteppingCBF {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {E_dom : Set E}
    (hE_open : IsOpen E_dom)
    (hSE : Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiff ℝ 1 κ)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x))) :
    IsControlBarrierFunctionWith f g (activatedBacksteppingCBF f y ψ κ γ) α E_dom :=
  isControlBarrierFunctionWith_activatedBacksteppingCBF_on hE_open isOpen_univ
    (mapsTo_univ y E_dom) hSE hα_cont hα_K hγ_K hγ_c1 hγ0 hy hdy hψ hκ.contDiffOn hreldeg htop

/-- **Corollary 1 (open output domain `Y_dom`)**: safety invariance for `activatedBacksteppingCBF`
when `κ` is `C^1` on open `Y_dom ⊇ y '' E_dom`. -/
theorem isSafeOn_activatedBacksteppingCBF_on [ProperSpace E] {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    {k : E → EuclideanSpace ℝ (Fin m)}
    (hE_open : IsOpen E_dom) (hY_open : IsOpen Y_dom)
    (hy_mem : MapsTo y E_dom Y_dom)
    (hSE : Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x)))
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ),
      -α (activatedBacksteppingCBF f y ψ κ γ x) ≤
        dotH f g (activatedBacksteppingCBF f y ψ κ γ) x (k x)) :
    IsSafeOn (closedLoopField f g k) E_dom
        (Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ)) ∧
      Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ constraintSet y ψ :=
  ⟨isSafeOn_of_cbf
      (isControlBarrierFunctionWith_activatedBacksteppingCBF_on hE_open hY_open hy_mem hSE
        hα_cont hα_K hγ_K hγ_c1 hγ0 hy hdy hψ hκ hreldeg htop)
      (contDiffOn_activatedBacksteppingCBF_on hy_mem hy hdy hψ hκ hγ_K hγ_c1 hγ0)
      hf hg hk hsafe,
    activatedBacksteppingCBF_safeSet_subset_constraintSet f y ψ κ γ⟩

/-- **Corollary 1**: any locally Lipschitz controller satisfying the CBF condition for
`activatedBacksteppingCBF` renders `Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆
constraintSet y ψ` safe under the closed-loop flow (`eq:closedloop`). -/
theorem isSafeOn_activatedBacksteppingCBF [ProperSpace E] {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {E_dom : Set E} {k : E → EuclideanSpace ℝ (Fin m)}
    (hE_open : IsOpen E_dom)
    (hSE : Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiff ℝ 1 κ)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x)))
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ),
      -α (activatedBacksteppingCBF f y ψ κ γ x) ≤
        dotH f g (activatedBacksteppingCBF f y ψ κ γ) x (k x)) :
    IsSafeOn (closedLoopField f g k) E_dom
        (Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ)) ∧
      Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ constraintSet y ψ :=
  isSafeOn_activatedBacksteppingCBF_on hE_open isOpen_univ (mapsTo_univ y E_dom) hSE
    hα_cont hα_K hγ_K hγ_c1 hγ0 hy hdy hψ hκ.contDiffOn hreldeg htop hf hg hk hsafe

/-- **Corollary 1 (restricted state-space domain `X_dom`)**: safety invariance on
`X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ constraintSet y ψ` along
closed-loop trajectories in `E_dom ∩ X_dom`. -/
theorem isSafeOn_activatedBacksteppingCBF_on_domain [ProperSpace E] {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α γ : ℝ → ℝ} {X_dom E_dom : Set E} {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    {k : E → EuclideanSpace ℝ (Fin m)}
    (hX_open : IsOpen X_dom) (hE_open : IsOpen E_dom) (hY_open : IsOpen Y_dom)
    (hy_mem : MapsTo y E_dom Y_dom)
    (hXSE : X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ E_dom)
    (hα_cont : Continuous α) (hα_K : Dynamics.IsExtendedClassK α)
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hy : ContDiffOn ℝ 1 y E_dom) (hdy : ContDiffOn ℝ 1 (dotY f y) E_dom)
    (hψ : ContDiff ℝ 2 ψ) (hκ : ContDiffOn ℝ 1 κ Y_dom)
    (hreldeg : HasRelDegTwoAssumption f g y E_dom)
    (htop : ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x)))
    (hf : LocallyLipschitzOn E_dom f)
    (hg : LocallyLipschitzOn E_dom g)
    (hk : LocallyLipschitzOn E_dom k)
    (hsafe : ∀ x ∈ X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ),
      -α (activatedBacksteppingCBF f y ψ κ γ x) ≤
        dotH f g (activatedBacksteppingCBF f y ψ κ γ) x (k x)) :
    IsSafeOn (closedLoopField f g k) (E_dom ∩ X_dom)
        (X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ)) ∧
      X_dom ∩ Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ γ) ⊆ constraintSet y ψ :=
  ⟨isSafeOn_of_cbf_on
      (isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on hX_open hE_open hY_open hy_mem
        hXSE hα_cont hα_K hγ_K hγ_c1 hγ0 hy hdy hψ hκ hreldeg htop)
      (contDiffOn_activatedBacksteppingCBF_on hy_mem hy hdy hψ hκ hγ_K hγ_c1 hγ0)
      hf hg hk hsafe,
    inter_subset_right.trans (activatedBacksteppingCBF_safeSet_subset_constraintSet f y ψ κ γ)⟩

end ActivatedBackstepping

section SingleIntVirtual

/-- Constructive single-integrator virtual controller (`line 412` / `eq:obst_av_k0`): applying
`smoothSafetyFilter` with `σ > 0` and unit weights `Γ = 1` to the single integrator
`f = 0, g = id` produces a virtual controller `κ` strictly satisfying (`eq:topdyn`) whenever
`ψ` satisfies Assumption 2 (`assum:singleint`). -/
theorem singleIntSmoothVirtualControl_topdyn {E : Type*} {p : ℕ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α : ℝ → ℝ} {σ : ℝ}
    (hα_K : Dynamics.IsExtendedClassK α) (hσ : 0 < σ)
    (κ_d : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hsingle : HasSingleIntAssumption (fun z : EuclideanSpace ℝ (Fin p) ↦ z) ψ Y_dom)
    {y : E → EuclideanSpace ℝ (Fin p)} {E_dom : Set E}
    (hy_mem : ∀ x ∈ E_dom, y x ∈ Y_dom) :
    let κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      smoothSafetyFilter 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))
        ψ (fun _ ↦ 1) α σ κ_d
    ∀ x ∈ E_dom, -α (ψ (y x)) < dotPsi ψ (y x) (κ (y x)) := by
  intro κ x hx
  have hΓ : ∀ _ : Fin p, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hpt : (fderiv ℝ ψ (y x)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) = 0 →
      -α (ψ (y x)) < Dynamics.lieDeriv (0 : EuclideanSpace ℝ (Fin p) →
        EuclideanSpace ℝ (Fin p)) ψ (y x) := by
    intro h0
    rw [ContinuousLinearMap.comp_id] at h0
    rw [Dynamics.lieDeriv_zero_field]
    have hψ_pos : 0 < ψ (y x) :=
      (hasSingleIntAssumption_iff _ ψ Y_dom).mp hsingle (y x) (hy_mem x hx) h0
    have hpos : 0 < α (ψ (y x)) := hα_K.pos_of_pos hψ_pos
    linarith
  have hstrict := smoothSafetyFilter_strict
    (0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))
    ψ hΓ α hσ κ_d (y x) hpt
  simpa only [dotH_def, Dynamics.lieDeriv_zero_field, zero_add, ContinuousLinearMap.comp_id,
    dotPsi_def] using hstrict

/-- Smoothness (`C^n` on `Y_dom`) of the constructive single-integrator virtual controller
`κ` built via `smoothSafetyFilter` under Assumption 2 (`eq:obst_av_k0`). -/
theorem contDiffOn_singleIntSmoothVirtualControl {p : ℕ} {n : WithTop ℕ∞}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α : ℝ → ℝ} {σ : ℝ}
    (hα_K : Dynamics.IsExtendedClassK α) (hσ : 0 < σ)
    (hα_cn : ContDiff ℝ n α) (hψ_cn : ContDiff ℝ (n + 1) ψ)
    {κ_d : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Y_dom : Set (EuclideanSpace ℝ (Fin p))}
    (hκd_cn : ContDiffOn ℝ n κ_d Y_dom)
    (hsingle : HasSingleIntAssumption (fun z : EuclideanSpace ℝ (Fin p) ↦ z) ψ Y_dom) :
    ContDiffOn ℝ n
      (smoothSafetyFilter 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))
        ψ (fun _ ↦ 1) α σ κ_d) Y_dom := by
  let gId : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))
  let bFn : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    cbfGradientVec gId ψ (fun _ ↦ 1)
  let aFn : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦
    dotH (0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) gId ψ z (κ_d z) + α (ψ z)
  let BFn : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ weightedNormSq (fun _ ↦ 1) (bFn z)
  have hfψ : ContDiff ℝ n (fderiv ℝ ψ) := hψ_cn.fderiv_right (m := n) le_rfl
  have hb_eq : bFn = fun z ↦ WithLp.toLp 2 fun i : Fin p ↦
      fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    funext z; ext i
    simp [bFn, cbfGradientVec_apply, gId]
  have hb_cn : ContDiffOn ℝ n bFn Y_dom := by
    rw [hb_eq]
    have htoLp : ContDiff ℝ n (WithLp.toLp (2 : ENNReal) :
        (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.contDiff
    refine htoLp.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    exact (hfψ.clm_apply contDiff_const).contDiffOn
  have ha_eq : aFn = fun z ↦ fderiv ℝ ψ z (κ_d z) + α (ψ z) := by
    funext z
    simp [aFn, dotH_def, Dynamics.lieDeriv_zero_field, gId]
  have ha_cn : ContDiffOn ℝ n aFn Y_dom := by
    rw [ha_eq]
    have hψn : ContDiff ℝ n ψ := hψ_cn.of_le le_self_add
    exact (hfψ.contDiffOn.clm_apply hκd_cn).add (hα_cn.comp_contDiffOn hψn.contDiffOn)
  have hB_eq : BFn = fun z ↦ ‖bFn z‖ ^ 2 := by
    funext z
    exact weightedNormSq_one (bFn z)
  have hB_cn : ContDiffOn ℝ n BFn Y_dom := by
    rw [hB_eq]
    exact hb_cn.norm_sq ℝ
  have hmaps : MapsTo (fun z ↦ (aFn z, BFn z)) Y_dom {q : ℝ × ℝ | 0 < q.1 ∨ 0 < q.2} := by
    intro z hz
    dsimp only [mem_ofPred_eq]
    by_cases h0 : fderiv ℝ ψ z = 0
    · left
      have hψ_pos : 0 < ψ z :=
        (hasSingleIntAssumption_iff _ ψ Y_dom).mp hsingle z hz h0
      have ha_val : aFn z = α (ψ z) := by
        rw [ha_eq]
        dsimp only
        rw [h0, zero_apply, zero_add]
      rw [ha_val]
      exact hα_K.pos_of_pos hψ_pos
    · right
      have hΓ1 : ∀ _ : Fin p, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
      have hB_nonneg : 0 ≤ BFn z := weightedNormSq_nonneg hΓ1 (bFn z)
      refine lt_of_le_of_ne hB_nonneg (fun hB0 ↦ h0 ?_)
      have hb0 : bFn z = 0 := (weightedNormSq_eq_zero_iff hΓ1).mp hB0.symm
      have hcomp0 : (fderiv ℝ ψ z).comp (gId z) = 0 :=
        (cbfGradientVec_eq_zero_iff hΓ1 z).mp hb0
      rwa [ContinuousLinearMap.comp_id] at hcomp0
  have hlam : ContDiffOn ℝ n (fun z ↦ lambdaSmooth σ (aFn z) (BFn z)) Y_dom :=
    ((contDiffOn_lambdaSmooth hσ).of_le le_top).comp (ha_cn.prodMk hB_cn) hmaps
  have hfilt : smoothSafetyFilter 0 gId ψ (fun _ ↦ 1) α σ κ_d =
      fun z ↦ κ_d z + lambdaSmooth σ (aFn z) (BFn z) • bFn z :=
    funext fun z ↦ smoothSafetyFilter_def 0 gId ψ (fun _ ↦ 1) α σ κ_d z
  rw [hfilt]
  exact hκd_cn.add (hlam.smul hb_cn)

end SingleIntVirtual

section ActivatedBackstepping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Remark 1: Computational Bypass and Safe-Set Comparison -/

/-- **Remark 1 (`rem:comparison`) — bypass of `Dκ` and `u`**: on `0 ≤ switchingFun f y ψ κ x`
with `L_g y(x) = 0`, `dotH f g (activatedBacksteppingCBF ...) x u` equals
`dotPsi ψ (y x) (dotY f y x)`. -/
theorem activatedBacksteppingCBF_dotH_of_nonneg {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ → ℝ} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hlg : (fderiv ℝ y x).comp (g x) = 0)
    (hs : 0 ≤ switchingFun f y ψ κ x) (u : EuclideanSpace ℝ (Fin m)) :
    dotH f g (activatedBacksteppingCBF f y ψ κ γ) x u = dotPsi ψ (y x) (dotY f y x) := by
  have hθ0 : deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 :=
    (deriv_rectifiedExtClassK_neg_eq_zero_iff hγ_K hγ_c1 hγ0).mpr hs
  have hlie := activatedBacksteppingCBF_lieDeriv_f hy hdy hψ hκ hγ_K hγ_c1 hγ0
  have hcomp := activatedBacksteppingCBF_fderiv_comp_g hy hdy hψ hκ hγ_K hγ_c1 hγ0 hlg
  rw [hθ0, zero_mul, add_zero] at hlie
  rw [hθ0, zero_smul] at hcomp
  rw [dotH_def, hlie, hcomp, zero_apply, add_zero]

/-- **Remark 1 (`rem:comparison`) — QP safety-filter bypass**: when `0 ≤ switchingFun f y ψ κ x`
and `L_g y(x) = 0`, `qpSafetyFilter` returns the nominal controller `k_d x` directly without
needing `dotH` or `fderiv κ`. -/
theorem qpSafetyFilter_activatedBacksteppingCBF_of_nonneg {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {γ α : ℝ → ℝ} {Γ : Fin m → ℝ} {k_d : E → EuclideanSpace ℝ (Fin m)} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hlg : (fderiv ℝ y x).comp (g x) = 0)
    (hs : 0 ≤ switchingFun f y ψ κ x) :
    qpSafetyFilter f g (activatedBacksteppingCBF f y ψ κ γ) Γ α k_d x = k_d x := by
  have hθ0 : deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 :=
    (deriv_rectifiedExtClassK_neg_eq_zero_iff hγ_K hγ_c1 hγ0).mpr hs
  have hcomp := activatedBacksteppingCBF_fderiv_comp_g hy hdy hψ hκ hγ_K hγ_c1 hγ0 hlg
  rw [hθ0, zero_smul] at hcomp
  have hb0 : cbfGradientVec g (activatedBacksteppingCBF f y ψ κ γ) Γ x = 0 := by
    ext i
    simp [cbfGradientVec_apply, hcomp]
  have hB0 : weightedNormSq Γ (cbfGradientVec g (activatedBacksteppingCBF f y ψ κ γ) Γ x) = 0 := by
    rw [hb0, weightedNormSq_def]
    simp
  rw [qpSafetyFilter_def, hB0, lambdaQP_of_nonpos le_rfl, zero_smul, add_zero]

/-- Smooth safety-filter analog of `qpSafetyFilter_activatedBacksteppingCBF_of_nonneg`. -/
theorem smoothSafetyFilter_activatedBacksteppingCBF_of_nonneg {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {γ α : ℝ → ℝ} {σ : ℝ} {Γ : Fin m → ℝ} {k_d : E → EuclideanSpace ℝ (Fin m)} {x : E}
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hκ : DifferentiableAt ℝ κ (y x))
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0)
    (hlg : (fderiv ℝ y x).comp (g x) = 0)
    (hs : 0 ≤ switchingFun f y ψ κ x) :
    smoothSafetyFilter f g (activatedBacksteppingCBF f y ψ κ γ) Γ α σ k_d x = k_d x := by
  have hθ0 : deriv (rectifiedExtClassK γ) (-switchingFun f y ψ κ x) = 0 :=
    (deriv_rectifiedExtClassK_neg_eq_zero_iff hγ_K hγ_c1 hγ0).mpr hs
  have hcomp := activatedBacksteppingCBF_fderiv_comp_g hy hdy hψ hκ hγ_K hγ_c1 hγ0 hlg
  rw [hθ0, zero_smul] at hcomp
  have hb0 : cbfGradientVec g (activatedBacksteppingCBF f y ψ κ γ) Γ x = 0 := by
    ext i
    simp [cbfGradientVec_apply, hcomp]
  have hB0 : weightedNormSq Γ (cbfGradientVec g (activatedBacksteppingCBF f y ψ κ γ) Γ x) = 0 := by
    rw [hb0, weightedNormSq_def]
    simp
  rw [smoothSafetyFilter_def, hB0, lambdaSmooth_zero_right, zero_smul, add_zero]

/-- **Remark 1 (`rem:comparison`) — pointwise dominance on `s ≥ 0`**: on `0 ≤ s(x)`,
`backsteppingCBF ≤ activatedBacksteppingCBF`, strictly whenever `dotY f y x ≠ κ (y x)`. -/
theorem backsteppingCBF_le_activatedBacksteppingCBF_of_nonneg {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {γ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hγ : Dynamics.IsExtendedClassK γ) {x : E}
    (hs : 0 ≤ switchingFun f y ψ κ x) :
    backsteppingCBF f y ψ κ μ x ≤ activatedBacksteppingCBF f y ψ κ γ x := by
  rw [activatedBacksteppingCBF_eq_of_nonneg f y ψ κ hγ hs]
  exact backsteppingCBF_le_psi_comp_y f y ψ κ hμ x

theorem backsteppingCBF_lt_activatedBacksteppingCBF_of_nonneg {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {γ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hγ : Dynamics.IsExtendedClassK γ) {x : E}
    (hs : 0 ≤ switchingFun f y ψ κ x) (hne : dotY f y x ≠ κ (y x)) :
    backsteppingCBF f y ψ κ μ x < activatedBacksteppingCBF f y ψ κ γ x := by
  rw [activatedBacksteppingCBF_eq_of_nonneg f y ψ κ hγ hs, backsteppingCBF_def]
  have hpos : 0 < (1 / (2 * μ)) * ‖dotY f y x - κ (y x)‖ ^ 2 :=
    mul_pos (div_pos one_pos (by linarith)) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

/-- **Remark 1 (`rem:comparison`) — pointwise dominance everywhere for scaled ReQU**: when
`‖fderiv ℝ ψ (y x)‖ ^ 2 * μ_bs ≤ μ_abc`, `backsteppingCBF` is pointwise bounded above by
`activatedBacksteppingCBF` with `γ = signedSq (1 / (2 * μ_abc))`. -/
theorem backsteppingCBF_le_activatedBacksteppingCBF_signedSq {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {μ_bs μ_abc : ℝ}
    (hμ_bs : 0 < μ_bs) (hμ_abc : 0 < μ_abc) {x : E}
    (hgrad : ‖fderiv ℝ ψ (y x)‖ ^ 2 * μ_bs ≤ μ_abc) :
    backsteppingCBF f y ψ κ μ_bs x ≤
      activatedBacksteppingCBF f y ψ κ (signedSq (1 / (2 * μ_abc))) x := by
  have hγ : Dynamics.IsExtendedClassK (signedSq (1 / (2 * μ_abc))) :=
    isExtendedClassK_signedSq (div_pos one_pos (by linarith))
  rcases le_or_gt 0 (switchingFun f y ψ κ x) with hs | hs
  · exact backsteppingCBF_le_activatedBacksteppingCBF_of_nonneg f y ψ κ hμ_bs hγ hs
  · rw [activatedBacksteppingCBF_eq_ite f y ψ κ hγ x, ite_eq_right (not_le.mpr hs),
      backsteppingCBF_def, signedSq_def, abs_of_pos (neg_pos.mpr hs)]
    have hcs : (-switchingFun f y ψ κ x) ^ 2 ≤
        ‖fderiv ℝ ψ (y x)‖ ^ 2 * ‖dotY f y x - κ (y x)‖ ^ 2 := by
      have hlin : |-switchingFun f y ψ κ x| ≤ ‖fderiv ℝ ψ (y x)‖ * ‖dotY f y x - κ (y x)‖ := by
        rw [switchingFun_eq_dotPsi_sub, dotPsi_def, abs_neg]
        exact (fderiv ℝ ψ (y x)).le_opNorm (dotY f y x - κ (y x))
      have hsq : |-switchingFun f y ψ κ x| ^ 2 ≤
          (‖fderiv ℝ ψ (y x)‖ * ‖dotY f y x - κ (y x)‖) ^ 2 := by
        nlinarith [abs_nonneg (-switchingFun f y ψ κ x),
          mul_nonneg (norm_nonneg (fderiv ℝ ψ (y x))) (norm_nonneg (dotY f y x - κ (y x)))]
      simpa only [sq_abs, mul_pow] using hsq
    have hinv : ‖fderiv ℝ ψ (y x)‖ ^ 2 / μ_abc ≤ 1 / μ_bs := by
      rw [div_le_div_iff₀ hμ_abc hμ_bs]
      linarith
    have hcoef : (1 / (2 * μ_abc)) * (‖fderiv ℝ ψ (y x)‖ ^ 2 * ‖dotY f y x - κ (y x)‖ ^ 2) ≤
        (1 / (2 * μ_bs)) * ‖dotY f y x - κ (y x)‖ ^ 2 := by
      have heq1 : (1 / (2 * μ_abc)) * (‖fderiv ℝ ψ (y x)‖ ^ 2 * ‖dotY f y x - κ (y x)‖ ^ 2) =
          (‖fderiv ℝ ψ (y x)‖ ^ 2 / μ_abc) * (‖dotY f y x - κ (y x)‖ ^ 2 / 2) := by ring
      have heq2 : (1 / (2 * μ_bs)) * ‖dotY f y x - κ (y x)‖ ^ 2 =
          (1 / μ_bs) * (‖dotY f y x - κ (y x)‖ ^ 2 / 2) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have hterm : (1 / (2 * μ_abc)) * (-switchingFun f y ψ κ x) * (-switchingFun f y ψ κ x) ≤
        (1 / (2 * μ_bs)) * ‖dotY f y x - κ (y x)‖ ^ 2 := by
      have hpow : (1 / (2 * μ_abc)) * (-switchingFun f y ψ κ x) * (-switchingFun f y ψ κ x) =
          (1 / (2 * μ_abc)) * (-switchingFun f y ψ κ x) ^ 2 := by ring
      rw [hpow]
      have h2abc_nonneg : 0 ≤ 1 / (2 * μ_abc) := by positivity
      exact (mul_le_mul_of_nonneg_left hcs h2abc_nonneg).trans hcoef
    nlinarith

/-- **Remark 1 (`rem:comparison`) — safe-set inclusion**: under the gradient bound on
`Dynamics.safeSet (backsteppingCBF f y ψ κ μ_bs)`, the backstepping safe set is contained in the
activated backstepping safe set. -/
theorem backsteppingCBF_safeSet_subset_activatedBacksteppingCBF {p : ℕ} (f : E → E)
    (y : E → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin p) → ℝ)
    (κ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) {μ_bs μ_abc : ℝ}
    (hμ_bs : 0 < μ_bs) (hμ_abc : 0 < μ_abc)
    (hgrad : ∀ x ∈ Dynamics.safeSet (backsteppingCBF f y ψ κ μ_bs),
      ‖fderiv ℝ ψ (y x)‖ ^ 2 * μ_bs ≤ μ_abc) :
    Dynamics.safeSet (backsteppingCBF f y ψ κ μ_bs) ⊆
      Dynamics.safeSet (activatedBacksteppingCBF f y ψ κ (signedSq (1 / (2 * μ_abc)))) :=
  fun x hx ↦ (Dynamics.mem_safeSet_iff _ x).mpr <|
    ((Dynamics.mem_safeSet_iff _ x).mp hx).trans
      (backsteppingCBF_le_activatedBacksteppingCBF_signedSq f y ψ κ hμ_bs hμ_abc (hgrad x hx))

/-- **Remark 1 (`rem:comparison`) — `recbf` with `ε = 0` fails strict CBF inequality** at any
point where `hocbf f y ψ α x = 0`. -/
theorem recbf_zero_not_strict_cbf_at {m p : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {y : E → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {α γ : ℝ → ℝ} {x : E}
    (hγ_K : Dynamics.IsExtendedClassK γ) (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ0 : ∀ s, deriv γ s = 0 ↔ s = 0) (hα_c1 : ContDiff ℝ 1 α)
    (hy : DifferentiableAt ℝ y x) (hdy : DifferentiableAt ℝ (dotY f y) x)
    (hψ : ContDiff ℝ 2 ψ) (hlg : (fderiv ℝ y x).comp (g x) = 0)
    (hr0 : hocbf f y ψ α x = 0) (u : EuclideanSpace ℝ (Fin m)) :
    dotH f g (recbf f y ψ α γ 0) x u = -α (recbf f y ψ α γ 0 x) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ_diff : DifferentiableAt ℝ ψ (y x) := (hψ1.differentiable one_ne_zero) (y x)
  have hψ_comp_diff : DifferentiableAt ℝ (fun z ↦ ψ (y z)) x := hψ_diff.comp x hy
  have hfψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (y x) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (y x)
  have hdot_diff : DifferentiableAt ℝ (fun z ↦ dotPsi ψ (y z) (dotY f y z)) x := by
    have heq : (fun z ↦ dotPsi ψ (y z) (dotY f y z)) = fun z ↦ fderiv ℝ ψ (y z) (dotY f y z) := by
      funext z
      rw [dotPsi_def]
    rw [heq]
    exact (hfψ_diff.comp x hy).clm_apply hdy
  have hr_diff : DifferentiableAt ℝ (hocbf f y ψ α) x := by
    have heq : hocbf f y ψ α =
        fun z ↦ dotPsi ψ (y z) (dotY f y z) + α (ψ (y z)) := funext (hocbf_def f y ψ α)
    rw [heq]
    exact hdot_diff.add (((hα_c1.differentiable one_ne_zero) (ψ (y x))).comp x hψ_comp_diff)
  have hΦ_at : HasDerivAt (fun s ↦ Real.relu (-γ s)) 0 (hocbf f y ψ α x - 0) := by
    rw [hr0, sub_zero]
    have hgd : HasDerivAt γ 0 0 := by
      simpa only [(hγ0 0).mpr rfl] using (hγ_c1.differentiable one_ne_zero 0).hasDerivAt
    have hslope_γ : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ t - γ 0)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hgd
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm ?_ (by simpa only [norm_zero] using hslope_γ.norm)
    intro t
    rw [zero_add, Real.relu_of_nonpos (x := -γ 0) (by rw [hγ_K.map_zero, neg_zero]),
      sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total t 0 with ht | ht
    · rw [Real.relu_of_nonneg (x := -γ t) (neg_nonneg.mpr (hγ_K.nonpos_of_nonpos ht)),
        hγ_K.map_zero, sub_zero, abs_neg]
    · rw [Real.relu_of_nonpos (x := -γ t) (neg_nonpos.mpr (hγ_K.nonneg_of_nonneg ht)), abs_zero]
      exact abs_nonneg _
  have hsub_at : HasFDerivAt (fun z ↦ hocbf f y ψ α z - 0) (fderiv ℝ (hocbf f y ψ α) x) x :=
    hr_diff.hasFDerivAt.sub_const 0
  have hΦ_comp : HasFDerivAt (fun z ↦ Real.relu (-γ (hocbf f y ψ α z - 0)))
      ((0 : ℝ) • fderiv ℝ (hocbf f y ψ α) x) x := by
    simpa only [Function.comp_def] using hΦ_at.comp_hasFDerivAt x hsub_at
  have hrec_fderiv : fderiv ℝ (recbf f y ψ α γ 0) x = fderiv ℝ (fun z ↦ ψ (y z)) x := by
    have hrec_eq : recbf f y ψ α γ 0 =
        fun z ↦ ψ (y z) - Real.relu (-γ (hocbf f y ψ α z - 0)) := funext (recbf_def f y ψ α γ 0)
    rw [hrec_eq]
    have hfd : fderiv ℝ (fun z ↦ ψ (y z) - Real.relu (-γ (hocbf f y ψ α z - 0))) x =
        fderiv ℝ (fun z ↦ ψ (y z)) x - (0 : ℝ) • fderiv ℝ (hocbf f y ψ α) x :=
      (hψ_comp_diff.hasFDerivAt.sub hΦ_comp).fderiv
    rw [hfd, zero_smul, sub_zero]
  have hrec_val : recbf f y ψ α γ 0 x = ψ (y x) := by
    rw [recbf_def, hr0, sub_zero, hγ_K.map_zero, neg_zero, Real.relu_zero, sub_zero]
  have hψ_g : (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) = 0 := by
    rw [show (fun z ↦ ψ (y z)) = ψ ∘ y from rfl, fderiv_comp x hψ_diff hy,
      ContinuousLinearMap.comp_assoc, hlg, ContinuousLinearMap.comp_zero]
  rw [dotH_def, Dynamics.lieDeriv_def, hrec_fderiv]
  have hcomp0 : (fderiv ℝ (fun z ↦ ψ (y z)) x).comp (g x) u = 0 := by
    rw [hψ_g, zero_apply]
  rw [hcomp0, add_zero, ← Dynamics.lieDeriv_def, lieDeriv_comp_y hy hψ_diff, hrec_val]
  rw [hocbf_def] at hr0
  linarith

end ActivatedBackstepping

end Papers.arxiv_2508_20822
