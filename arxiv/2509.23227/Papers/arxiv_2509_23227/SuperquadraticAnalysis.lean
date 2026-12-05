module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2509_23227.AppendixAB
import Papers.arxiv_2509_23227.AppendixC
import Papers.arxiv_2509_23227.AppendixD
import Papers.arxiv_2509_23227.SphereZonal

/-!
# Superquadratic Transition Branches and Energy-Comparison Analysis on $\mathbb{S}^2$

One-dimensional phase-transition and energy-comparison analysis for $m > 2$ under standard Lean
axioms: closed-form evaluations at $d = 2$, unimodality of $F(\phi)$ about $\bar{\phi}(m)$,
critical ordering $\kappa_3 < \kappa_2 < \kappa_1$, parameterized branches
$\phi_{\kappa,1}, \phi_{\kappa,2}, \eta_\kappa$, solution classification of $F(\phi) = \kappa^{-1}$,
monotonicity of $\bar{h}(\phi)$ and $h(\eta)$, and $\phi \to 0^+$ divergence of
$\bar{g}_1(\phi)\bar{g}_2(\phi)$.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`: `\label{lem:F-monotone-mg2}`, `\label{subsect:gmin-mg2}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped Topology

/-! ### Closed-form evaluations at $d = 2$ -/

private lemma one_sub_cos_pos {φ : ℝ} (hφ : φ ∈ Ioc 0 Real.pi) : 0 < 1 - Real.cos φ := by
  linarith [Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2⟩ hφ.1]

/-- Area of the two-dimensional Euclidean unit disk: $w_2 = \pi$. -/
theorem unitBallVolume_two : Metric.unitBallVolume 2 = Real.pi := by
  have h := roundSphereVolume_one
  rw [roundSphereVolume_eq_sphereSurfaceArea 1,
    sphereSurfaceArea_eq_mul_unitBallVolume (d := 2) (by norm_num)] at h
  push_cast at h; linarith

private lemma integral_cos_sub_rpow_mul_sin {α φ : ℝ} (hα : 0 < α) (hφ : φ ∈ Icc 0 Real.pi) :
    ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ α * Real.sin θ =
      (1 / (α + 1)) * (1 - Real.cos φ) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ0
  · simp [Real.zero_rpow hα1.ne']
  · let u : ℝ → ℝ := fun θ ↦ -(1 / (α + 1)) * max (Real.cos θ - Real.cos φ) 0 ^ (α + 1)
    let u' : ℝ → ℝ := fun θ ↦ (Real.cos θ - Real.cos φ) ^ α * Real.sin θ
    have hu_c : ContinuousOn u (Icc 0 φ) := (continuous_const.mul
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα1.le)).continuousOn
    have hu_d : ∀ θ ∈ Ioo 0 φ, HasDerivAt u (u' θ) θ := fun θ hθ ↦ by
      have hp : ∀ x ∈ Ioo 0 φ, 0 < Real.cos x - Real.cos φ := fun x hx ↦
        sub_pos.mpr (Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans hφ.2⟩ ⟨hφ0.le, hφ.2⟩ hx.2)
      have hloc : u =ᶠ[𝓝 θ] fun x ↦ -(1 / (α + 1)) * (Real.cos x - Real.cos φ) ^ (α + 1) := by
        filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx; simp [u, max_eq_left (hp x hx).le]
      have hd1 : HasDerivAt (fun x ↦ Real.cos x - Real.cos φ) (-Real.sin θ) θ := by
        simpa using (Real.hasDerivAt_cos θ).sub_const (Real.cos φ)
      exact (((hd1.rpow_const (Or.inl (hp θ hθ).ne')).const_mul (-(1 / (α + 1)))).congr_deriv
        (by dsimp [u']; rw [add_sub_cancel_right]; field_simp [hα1.ne'])).congr_of_eventuallyEq hloc
    have hu'_i : IntervalIntegrable u' volume 0 φ := ((Continuous.rpow_const (by fun_prop)
      fun _ ↦ Or.inr hα.le).mul Real.continuous_sin).intervalIntegrable 0 φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφ0.le hu_c hu_d hu'_i,
      show u φ = 0 by simp [u, Real.zero_rpow hα1.ne'], show u 0 = -(1 / (α + 1)) *
        (1 - Real.cos φ) ^ (α + 1) by simp [u, max_eq_left (sub_nonneg.mpr (Real.cos_le_one φ))]]
    ring

/-- Closed-form evaluation of $\bar{I}_0(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in [0, \pi]$. -/
theorem csKernel0_two {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Icc 0 Real.pi) :
    csKernel0 2 m φ = ((m - 1) / m) * (1 - Real.cos φ) ^ (m / (m - 1)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  rw [csKernel0_def, show (2 : ℕ) - 1 = 1 from rfl]; simp only [pow_one]
  rw [integral_cos_sub_rpow_mul_sin (one_div_pos.mpr hm1) hφ,
    show 1 / (m - 1) + 1 = m / (m - 1) by field_simp [hm1.ne']; ring,
    show 1 / (m / (m - 1)) = (m - 1) / m by field_simp [hm1.ne', hm0.ne']]

/-- Closed-form evaluation of $\bar{I}_1(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in [0, \pi]$. -/
theorem csKernel1_two {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Icc 0 Real.pi) :
    csKernel1 2 m φ = ((m - 1) / (2 * m - 1)) * (1 - Real.cos φ) ^ ((2 * m - 1) / (m - 1)) +
      ((m - 1) / m) * Real.cos φ * (1 - Real.cos φ) ^ (m / (m - 1)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
  have hβ : 0 < m / (m - 1) := div_pos hm0 hm1
  let f₁ : ℝ → ℝ := fun θ ↦ (Real.cos θ - Real.cos φ) ^ (m / (m - 1)) * Real.sin θ
  let f₂ : ℝ → ℝ := fun θ ↦ Real.cos φ * ((Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ)
  have hf₁ : IntervalIntegrable f₁ volume 0 φ := ((Continuous.rpow_const (by fun_prop)
    fun _ ↦ Or.inr hβ.le).mul Real.continuous_sin).intervalIntegrable 0 φ
  have hf₂ : IntervalIntegrable f₂ volume 0 φ := (continuous_const.mul ((Continuous.rpow_const
    (by fun_prop) fun _ ↦ Or.inr hα.le).mul Real.continuous_sin)).intervalIntegrable 0 φ
  have hc : (∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ *
      Real.cos θ) = ∫ θ in (0 : ℝ)..φ, f₁ θ + f₂ θ := intervalIntegral.integral_congr fun θ hθ ↦ by
    rw [uIcc_of_le hφ.1] at hθ
    dsimp [f₁, f₂]; rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [hm1.ne']; ring,
      Real.rpow_add_one' (sub_nonneg.mpr (Real.antitoneOn_cos ⟨hθ.1, hθ.2.trans hφ.2⟩ hφ hθ.2))
        (by linarith)]; ring
  rw [csKernel1_def, show (2 : ℕ) - 1 = 1 from rfl]; simp only [pow_one]
  rw [hc, intervalIntegral.integral_add hf₁ hf₂, show (∫ θ in (0 : ℝ)..φ, f₂ θ) = Real.cos φ *
      ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ from
      intervalIntegral.integral_const_mul _ _, integral_cos_sub_rpow_mul_sin hβ hφ,
    integral_cos_sub_rpow_mul_sin hα hφ,
    show m / (m - 1) + 1 = (2 * m - 1) / (m - 1) by field_simp [hm1.ne']; ring,
    show 1 / (m - 1) + 1 = m / (m - 1) by field_simp [hm1.ne']; ring,
    show 1 / ((2 * m - 1) / (m - 1)) = (m - 1) / (2 * m - 1) by field_simp [hm1.ne', h2m1.ne'],
    show 1 / (m / (m - 1)) = (m - 1) / m by field_simp [hm1.ne', hm0.ne']]; ring

/-- Factored closed form of $\bar{I}_1(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in [0, \pi]$. -/
theorem csKernel1_two_factored {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Icc 0 Real.pi) :
    csKernel1 2 m φ = ((m - 1) ^ 2 / (m * (2 * m - 1))) * (1 - Real.cos φ) ^ (m / (m - 1)) *
      (m / (m - 1) + Real.cos φ) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  rw [csKernel1_two hm hφ,
    show (2 * m - 1) / (m - 1) = m / (m - 1) + 1 by field_simp [hm1.ne']; ring,
    Real.rpow_add_one' (sub_nonneg.mpr (Real.cos_le_one φ)) (by positivity)]
  generalize (1 - Real.cos φ) ^ (m / (m - 1)) = P; grind

/-- Explicit closed form of $F(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in (0, \pi]$. -/
theorem transitionF_two {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    transitionF 2 m φ = ((m - 1) ^ 2 / (m * (2 * m - 1))) * ((m - 1) / m) ^ (m - 1) *
      (2 * Real.pi) ^ (m - 1) * (1 - Real.cos φ) ^ m * (1 / (m - 1) + 1 + Real.cos φ) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hqm : 0 < (m - 1) / m := div_pos hm1 (by linarith)
  have hc := one_sub_cos_pos hφ
  rw [transitionF_def, unitBallVolume_two, csKernel1_two_factored hm ⟨hφ.1.le, hφ.2⟩,
    csKernel0_two hm ⟨hφ.1.le, hφ.2⟩, Nat.cast_ofNat,
    Real.mul_rpow hqm.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le,
    show m / (m - 1) + Real.cos φ = 1 / (m - 1) + 1 + Real.cos φ by field_simp [hm1.ne']; ring]
  have hpow_qm : ((m - 1) / m) * ((m - 1) / m) ^ (m - 2) = ((m - 1) / m) ^ (m - 1) := by
    nth_rw 1 [← Real.rpow_one ((m - 1) / m)]; rw [← Real.rpow_add hqm]; congr 1; ring
  have hpow_c : (1 - Real.cos φ) ^ (m / (m - 1)) * (1 - Real.cos φ) ^ (m / (m - 1) * (m - 2)) =
      (1 - Real.cos φ) ^ m := by rw [← Real.rpow_add hc]; congr 1; field_simp [hm1.ne']; ring
  linear_combination (norm := ring)
    ((m - 1) ^ 2 / (m * (2 * m - 1))) * (2 * Real.pi) ^ (m - 1) * (1 / (m - 1) + 1 + Real.cos φ) *
      ((1 - Real.cos φ) ^ (m / (m - 1)) * (1 - Real.cos φ) ^ (m / (m - 1) * (m - 2)) * hpow_qm +
        ((m - 1) / m) ^ (m - 1) * hpow_c)

/-- Closed-form derivative of $F(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in (0, \pi)$. -/
theorem hasDerivAt_transitionF_two {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (transitionF 2 m)
      (((m - 1) ^ 2 / (m * (2 * m - 1))) * ((m - 1) / m) ^ (m - 1) * (2 * Real.pi) ^ (m - 1) *
        (m + 1) * Real.sin φ * (1 - Real.cos φ) ^ (m - 1) *
        ((m ^ 2 - m + 1) / (m ^ 2 - 1) + Real.cos φ)) φ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm21 : m ^ 2 - 1 ≠ 0 := by nlinarith
  have hc := one_sub_cos_pos ⟨hφ.1, hφ.2.le⟩
  let C := ((m - 1) ^ 2 / (m * (2 * m - 1))) * ((m - 1) / m) ^ (m - 1) * (2 * Real.pi) ^ (m - 1)
  have hloc : transitionF 2 m =ᶠ[𝓝 φ]
      fun x ↦ C * ((1 - Real.cos x) ^ m * (1 / (m - 1) + 1 + Real.cos x)) := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx
    rw [transitionF_two hm ⟨hx.1, hx.2.le⟩]; dsimp [C]; ring
  have hdc : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin φ) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_sub 1
  have hdl : HasDerivAt (fun x ↦ 1 / (m - 1) + 1 + Real.cos x) (-Real.sin φ) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_add (1 / (m - 1) + 1)
  refine ((((hdc.rpow_const (p := m) (Or.inl hc.ne')).mul hdl).const_mul
    C).congr_of_eventuallyEq hloc).congr_deriv ?_
  have hrp : (1 - Real.cos φ) ^ m = (1 - Real.cos φ) ^ (m - 1) * (1 - Real.cos φ) := by
    rw [← Real.rpow_add_one hc.ne' (m - 1), sub_add_cancel]
  dsimp [C]; rw [hrp]; field_simp [hm1.ne', hm21]; ring

/-! ### Unimodality of $F(\phi)$ about $\bar{\phi}(m)$ and threshold ordering -/

private lemma barPhi_ratio_mem_Ioo {m : ℝ} (hm : 2 < m) :
    (m ^ 2 - m + 1) / (m ^ 2 - 1) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by nlinarith) (by nlinarith), (div_lt_one (by nlinarith)).mpr (by nlinarith)⟩

/-- For $m > 2$, the turning-point angle $\bar{\phi}(m)$ lies strictly in $(\pi / 2, \pi)$. -/
theorem barPhi_mem_Ioo {m : ℝ} (hm : 2 < m) : barPhi m ∈ Ioo (Real.pi / 2) Real.pi := by
  have hr := barPhi_ratio_mem_Ioo hm; rw [barPhi_def]
  exact ⟨by linarith [Real.arccos_lt_pi_div_two.mpr hr.1], by linarith [Real.arccos_pos.mpr hr.2]⟩

/-- For $m > 2$, $\bar{\phi}(m) \in (0, \pi)$. -/
theorem barPhi_mem_Ioo_zero_pi {m : ℝ} (hm : 2 < m) : barPhi m ∈ Ioo 0 Real.pi :=
  ⟨by linarith [Real.pi_pos, (barPhi_mem_Ioo hm).1], (barPhi_mem_Ioo hm).2⟩

/-- Cosine of the turning-point angle $\bar{\phi}(m)$ for $m > 2$. -/
theorem cos_barPhi {m : ℝ} (hm : 2 < m) :
    Real.cos (barPhi m) = -((m ^ 2 - m + 1) / (m ^ 2 - 1)) := by
  have hr := barPhi_ratio_mem_Ioo hm
  rw [barPhi_def, Real.cos_pi_sub, Real.cos_arccos (by linarith [hr.1]) hr.2.le]

private lemma transitionF_two_deriv_prefactor_pos {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < ((m - 1) ^ 2 / (m * (2 * m - 1))) * ((m - 1) / m) ^ (m - 1) * (2 * Real.pi) ^ (m - 1) *
        (m + 1) * Real.sin φ * (1 - Real.cos φ) ^ (m - 1) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hc := one_sub_cos_pos ⟨hφ.1, hφ.2.le⟩
  positivity

/-- For $m > 2$ and $\phi \in (0, \bar{\phi}(m))$, $F'(\phi) > 0$ at $d = 2$. -/
theorem deriv_transitionF_two_pos {m φ : ℝ} (hm : 2 < m) (hφ : φ ∈ Ioo 0 (barPhi m)) :
    0 < deriv (transitionF 2 m) φ := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hφ_all : φ ∈ Ioo 0 Real.pi := ⟨hφ.1, hφ.2.trans hb.2⟩
  rw [(hasDerivAt_transitionF_two (by linarith) hφ_all).deriv]
  have hc := Real.strictAntiOn_cos ⟨hφ.1.le, hφ_all.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hφ.2
  rw [cos_barPhi hm] at hc
  exact mul_pos (transitionF_two_deriv_prefactor_pos (by linarith) hφ_all) (by linarith)

/-- At $\phi = \bar{\phi}(m)$, the derivative $F'(\bar{\phi}(m))$ vanishes for $m > 2, d = 2$. -/
theorem deriv_transitionF_two_barPhi {m : ℝ} (hm : 2 < m) :
    deriv (transitionF 2 m) (barPhi m) = 0 := by
  rw [(hasDerivAt_transitionF_two (by linarith) (barPhi_mem_Ioo_zero_pi hm)).deriv, cos_barPhi hm]
  ring

/-- For $m > 2$ and $\phi \in (\bar{\phi}(m), \pi)$, $F'(\phi) < 0$ at $d = 2$. -/
theorem deriv_transitionF_two_neg {m φ : ℝ} (hm : 2 < m) (hφ : φ ∈ Ioo (barPhi m) Real.pi) :
    deriv (transitionF 2 m) φ < 0 := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hφ_all : φ ∈ Ioo 0 Real.pi := ⟨hb.1.trans hφ.1, hφ.2⟩
  rw [(hasDerivAt_transitionF_two (by linarith) hφ_all).deriv]
  have hc := Real.strictAntiOn_cos ⟨hb.1.le, hb.2.le⟩ ⟨hφ_all.1.le, hφ.2.le⟩ hφ.1
  rw [cos_barPhi hm] at hc
  exact mul_neg_of_pos_of_neg (transitionF_two_deriv_prefactor_pos (by linarith) hφ_all)
    (by linarith)

/-- For $m > 2$ and $d = 2$, $F(\phi)$ is strictly increasing on $(0, \bar{\phi}(m)]$. -/
theorem strictMonoOn_transitionF_two_left {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (transitionF 2 m) (Ioc 0 (barPhi m)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (barPhi m))
    ((continuousOn_transitionF (d := 2) (by norm_num) (by linarith)).mono
      (Ioc_subset_Ioc_right (barPhi_mem_Ioo_zero_pi hm).2.le)) ?_
  rw [interior_Ioc]; exact fun φ hφ ↦ deriv_transitionF_two_pos hm hφ

/-- For $m > 2$ and $d = 2$, $F(\phi)$ is strictly decreasing on $[\bar{\phi}(m), \pi]$. -/
theorem strictAntiOn_transitionF_two_right {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (transitionF 2 m) (Icc (barPhi m) Real.pi) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  refine strictAntiOn_of_deriv_neg (convex_Icc (barPhi m) Real.pi)
    ((continuousOn_transitionF (d := 2) (by norm_num) (by linarith)).mono
      fun φ hφ ↦ ⟨hb.1.trans_le hφ.1, hφ.2⟩) ?_
  rw [interior_Icc]; exact fun φ hφ ↦ deriv_transitionF_two_neg hm hφ

/-- Global strict maximum of $F(\phi)$ on $(0, \pi]$ at $\bar{\phi}(m)$ for $m > 2, d = 2$. -/
theorem transitionF_two_lt_barPhi {m φ : ℝ} (hm : 2 < m) (hφ : φ ∈ Ioc 0 Real.pi)
    (hne : φ ≠ barPhi m) : transitionF 2 m φ < transitionF 2 m (barPhi m) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_transitionF_two_left hm ⟨hφ.1, hlt.le⟩ ⟨hb.1, le_rfl⟩ hlt
  · exact strictAntiOn_transitionF_two_right hm ⟨le_rfl, hb.2.le⟩ ⟨hgt.le, hφ.2⟩ hgt

/-- Strict positivity of the third critical threshold $\kappa_3(m)$ for $m > 2$. -/
theorem kappa3_pos {m : ℝ} (hm : 2 < m) : 0 < kappa3 m := by
  have hb := barPhi_mem_Ioo_zero_pi hm; rw [kappa3_def]
  exact inv_pos.mpr (transitionF_pos (d := 2) (by norm_num) (by linarith) ⟨hb.1, hb.2.le⟩)

/-- Strict inequality $\kappa_3(m) < \kappa_2(2, m)$ for $m > 2$. -/
theorem kappa3_lt_kappa2 {m : ℝ} (hm : 2 < m) : kappa3 m < kappa2 2 m := by
  rw [kappa3_def, kappa2_def, ← transitionF_pi]
  exact inv_strictAnti₀
    (transitionF_pos (d := 2) (by norm_num) (by linarith) ⟨Real.pi_pos, le_rfl⟩)
    (transitionF_two_lt_barPhi hm ⟨Real.pi_pos, le_rfl⟩ (barPhi_mem_Ioo_zero_pi hm).2.ne')

/-- Strict inequality $\kappa_3(m) < \kappa_1(2, m)$ for $m > 2$. -/
theorem kappa3_lt_kappa1 {m : ℝ} (hm : 2 < m) : kappa3 m < kappa1 2 m :=
  (kappa3_lt_kappa2 hm).trans (kappa2_lt_kappa1 (by norm_num) hm)

/-! ### Parameterized root branches $\phi_{\kappa,1}$, $\phi_{\kappa,2}$, and $\eta_\kappa$ -/

private lemma continuousOn_of_strictMonoOn_ordConnected {g : ℝ → ℝ} {s : Set ℝ}
    [s.OrdConnected] (hg : StrictMonoOn g s) (hconn : (g '' s).OrdConnected) :
    ContinuousOn g s := by
  have := @orderTopology_of_ordConnected ℝ _ _ _ (g '' s) hconn
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (hg.orderIso g s).continuous)

private lemma continuousOn_of_strictAntiOn_ordConnected {g : ℝ → ℝ} {s : Set ℝ}
    [s.OrdConnected] (hg : StrictAntiOn g s) (hconn : (g '' s).OrdConnected) :
    ContinuousOn g s := by
  have hc : ((fun x ↦ -g x) '' s).OrdConnected := ⟨by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ z hz
    simp only at hz
    have hmem : -z ∈ Icc (g x₂) (g x₁) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    obtain ⟨c, hc, hgc⟩ := hconn.out ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ hmem
    exact ⟨c, hc, by dsimp; linarith⟩⟩
  exact ((continuousOn_of_strictMonoOn_ordConnected (fun _ hx _ hy h ↦ neg_lt_neg (hg hx hy h))
    hc).neg).congr fun x _ ↦ (neg_neg (g x)).symm

private lemma hasDerivAt_inv_branch {f g : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : ContinuousAt g κ)
    (hf : DifferentiableAt ℝ f (g κ)) (hf' : deriv f (g κ) ≠ 0) (heq : f (g κ) = κ⁻¹)
    (hcomp : (f ∘ g) =ᶠ[𝓝 κ] fun x ↦ x⁻¹) :
    HasDerivAt g (-(f (g κ)) ^ 2 / deriv f (g κ)) κ :=
  HasDerivAt.of_comp_left hg hf.hasDerivAt
    ((hasDerivAt_inv hκ.ne').congr_deriv (by rw [heq, inv_pow])) hf' hcomp

private lemma image_transitionF_two_Ioc_barPhi {m : ℝ} (hm : 2 < m) :
    transitionF 2 m '' Ioc 0 (barPhi m) = Ioc 0 (kappa3 m)⁻¹ := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hm1 : 1 < m := by linarith
  have hf0 : transitionF 2 m 0 = 0 := by simp [transitionF_def, csKernel1_def]
  have hcont : ContinuousOn (transitionF 2 m) (Icc 0 (barPhi m)) := fun φ hφ ↦ by
    rcases eq_or_lt_of_le hφ.1 with rfl | hφ0
    · have hc0 : ContinuousWithinAt (transitionF 2 m) (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hf0]
        exact tendsto_transitionF_nhdsGT_zero (d := 2) (by norm_num) hm1
      exact (continuousWithinAt_Ioi_iff_Ici.mp hc0).mono Icc_subset_Ici_self
    · refine ((continuousOn_transitionF (d := 2) (by norm_num) hm1 φ
        ⟨hφ0, hφ.2.trans hb.2.le⟩).mono (Ioc_subset_Ioc_right hb.2.le)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hφ0)] with _ hx1 hx2
        using ⟨hx2, hx1.2⟩
  have hmono : StrictMonoOn (transitionF 2 m) (Icc 0 (barPhi m)) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [hf0]
      exact transitionF_pos (d := 2) (by norm_num) hm1 ⟨hx.1.trans_lt hxy, hy.2.trans hb.2.le⟩
    · exact strictMonoOn_transitionF_two_left hm ⟨hx0, hx.2⟩ ⟨hx.1.trans_lt hxy, hy.2⟩ hxy
  rw [hcont.image_Ioc_of_strictMonoOn hb.1.le hmono, hf0, kappa3_def, inv_inv]

private lemma image_transitionF_two_Icc_barPhi_pi {m : ℝ} (hm : 2 < m) :
    transitionF 2 m '' Icc (barPhi m) Real.pi = Icc (kappa2 2 m)⁻¹ (kappa3 m)⁻¹ := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hcont : ContinuousOn (transitionF 2 m) (Icc (barPhi m) Real.pi) :=
    (continuousOn_transitionF (d := 2) (by norm_num) (by linarith)).mono
      fun φ hφ ↦ ⟨hb.1.trans_le hφ.1, hφ.2⟩
  rw [hcont.image_Icc_of_antitoneOn hb.2.le (strictAntiOn_transitionF_two_right hm).antitoneOn,
    transitionF_pi, kappa2_def, kappa3_def, inv_inv, inv_inv]

/-- Lower cap-radius branch $\phi_{\kappa,1} \in (0, \bar{\phi}(m)]$ solving $F(\phi) = \kappa^{-1}$
at $d = 2$ for $m > 2$ and $\kappa \ge \kappa_3(m)$. -/
def phiBranch1 (m κ : ℝ) : ℝ := Function.invFunOn (transitionF 2 m) (Ioc 0 (barPhi m)) κ⁻¹

/-- Definitional unfolding of `phiBranch1`. -/
theorem phiBranch1_def (m κ : ℝ) :
    phiBranch1 m κ = Function.invFunOn (transitionF 2 m) (Ioc 0 (barPhi m)) κ⁻¹ := by rfl

private lemma inv_mem_image_phiBranch1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ) :
    κ⁻¹ ∈ transitionF 2 m '' Ioc 0 (barPhi m) := by
  rw [image_transitionF_two_Ioc_barPhi hm]
  exact ⟨inv_pos.mpr ((kappa3_pos hm).trans_le hκ), inv_anti₀ (kappa3_pos hm) hκ⟩

/-- For $m > 2$ and $\kappa \ge \kappa_3(m)$, $\phi_{\kappa,1} \in (0, \bar{\phi}(m)]$. -/
theorem phiBranch1_mem_Ioc {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ) :
    phiBranch1 m κ ∈ Ioc 0 (barPhi m) :=
  phiBranch1_def m κ ▸ Function.invFunOn_mem (inv_mem_image_phiBranch1 hm hκ)

/-- For $m > 2$ and $\kappa \ge \kappa_3(m)$, $F(\phi_{\kappa,1}) = \kappa^{-1}$ at $d = 2$. -/
theorem transitionF_phiBranch1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ) :
    transitionF 2 m (phiBranch1 m κ) = κ⁻¹ :=
  phiBranch1_def m κ ▸ Function.invFunOn_eq (inv_mem_image_phiBranch1 hm hκ)

/-- Uniqueness of $\phi_{\kappa,1}$ in $(0, \bar{\phi}(m)]$ for $m > 2, \kappa \ge \kappa_3(m)$. -/
theorem eq_phiBranch1_iff {m κ φ : ℝ} (hm : 2 < m) (hκ : kappa3 m ≤ κ)
    (hφ : φ ∈ Ioc 0 (barPhi m)) : transitionF 2 m φ = κ⁻¹ ↔ φ = phiBranch1 m κ :=
  ⟨fun h ↦ (strictMonoOn_transitionF_two_left hm).injOn hφ (phiBranch1_mem_Ioc hm hκ)
    (h.trans (transitionF_phiBranch1 hm hκ).symm), fun h ↦ h ▸ transitionF_phiBranch1 hm hκ⟩

/-- At $\kappa = \kappa_3(m)$, $\phi_{\kappa_3,1} = \bar{\phi}(m)$. -/
theorem phiBranch1_kappa3 {m : ℝ} (hm : 2 < m) : phiBranch1 m (kappa3 m) = barPhi m :=
  ((eq_phiBranch1_iff hm le_rfl ⟨(barPhi_mem_Ioo_zero_pi hm).1, le_rfl⟩).mp
    (by rw [kappa3_def, inv_inv])).symm

/-- Strict decrease of $\kappa \mapsto \phi_{\kappa,1}$ on $[\kappa_3(m), \infty)$ for $m > 2$. -/
theorem strictAntiOn_phiBranch1 {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (phiBranch1 m) (Ici (kappa3 m)) := fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ by
  refine ((strictMonoOn_transitionF_two_left hm).lt_iff_lt
    (phiBranch1_mem_Ioc hm hκ₂) (phiBranch1_mem_Ioc hm hκ₁)).mp ?_
  rw [transitionF_phiBranch1 hm hκ₂, transitionF_phiBranch1 hm hκ₁]
  exact inv_strictAnti₀ ((kappa3_pos hm).trans_le hκ₁) hlt

/-- For $m > 2$ and $\kappa > \kappa_3(m)$, $\phi_{\kappa,1} \in (0, \bar{\phi}(m))$. -/
theorem phiBranch1_mem_Ioo {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m < κ) :
    phiBranch1 m κ ∈ Ioo 0 (barPhi m) :=
  ⟨(phiBranch1_mem_Ioc hm hκ.le).1,
   phiBranch1_kappa3 hm ▸ strictAntiOn_phiBranch1 hm self_mem_Ici hκ.le hκ⟩

/-- Continuity of $\kappa \mapsto \phi_{\kappa,1}$ on $[\kappa_3(m), \infty)$ for $m > 2$. -/
theorem continuousOn_phiBranch1 {m : ℝ} (hm : 2 < m) :
    ContinuousOn (phiBranch1 m) (Ici (kappa3 m)) := by
  have himg : phiBranch1 m '' Ici (kappa3 m) = Ioc 0 (barPhi m) := by
    refine Subset.antisymm (fun _ ⟨κ, hκ, h⟩ ↦ h ▸ phiBranch1_mem_Ioc hm hκ) fun φ hφ ↦ ?_
    have hF : transitionF 2 m φ ∈ Ioc 0 (kappa3 m)⁻¹ :=
      image_transitionF_two_Ioc_barPhi hm ▸ ⟨φ, hφ, rfl⟩
    have hκ : kappa3 m ≤ (transitionF 2 m φ)⁻¹ := by simpa [inv_inv] using inv_anti₀ hF.1 hF.2
    exact ⟨(transitionF 2 m φ)⁻¹, hκ, ((eq_phiBranch1_iff hm hκ hφ).mp (inv_inv _).symm).symm⟩
  exact continuousOn_of_strictAntiOn_ordConnected (strictAntiOn_phiBranch1 hm)
    (himg ▸ ordConnected_Ioc)

/-- Concentration limit $\lim_{\kappa \to \infty} \phi_{\kappa,1} = 0$ for $m > 2$. -/
theorem tendsto_phiBranch1_atTop {m : ℝ} (hm : 2 < m) : Tendsto (phiBranch1 m) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ici_mem_atTop (kappa3 m)] with κ hκ using hb.trans (phiBranch1_mem_Ioc hm hκ).1
  · let c := min (b / 2) (barPhi m)
    have hc : c ∈ Ioc 0 (barPhi m) :=
      ⟨lt_min (by positivity) (barPhi_mem_Ioo_zero_pi hm).1, min_le_right _ _⟩
    have hF : transitionF 2 m c ∈ Ioc 0 (kappa3 m)⁻¹ :=
      image_transitionF_two_Ioc_barPhi hm ▸ ⟨c, hc, rfl⟩
    have hκ₀ : kappa3 m ≤ (transitionF 2 m c)⁻¹ := by simpa [inv_inv] using inv_anti₀ hF.1 hF.2
    have hφ₀ := ((eq_phiBranch1_iff hm hκ₀ hc).mp (inv_inv _).symm).symm
    filter_upwards [Ici_mem_atTop (transitionF 2 m c)⁻¹] with κ hκ
    exact ((strictAntiOn_phiBranch1 hm).antitoneOn hκ₀ (hκ₀.trans hκ) hκ).trans_lt
      (hφ₀.trans_lt ((min_le_left _ _).trans_lt (by linarith)))

/-- Derivative of $\phi_{\kappa,1}$ with respect to $\kappa$ for $m > 2$ and $\kappa > \kappa_3$. -/
theorem hasDerivAt_phiBranch1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m < κ) :
    HasDerivAt (phiBranch1 m)
      (-(transitionF 2 m (phiBranch1 m κ)) ^ 2 / deriv (transitionF 2 m) (phiBranch1 m κ)) κ := by
  have hφ := phiBranch1_mem_Ioo hm hκ
  refine hasDerivAt_inv_branch ((kappa3_pos hm).trans hκ)
    ((continuousOn_phiBranch1 hm).continuousAt (Ici_mem_nhds hκ))
    (hasDerivAt_transitionF_two (by linarith)
      ⟨hφ.1, hφ.2.trans (barPhi_mem_Ioo_zero_pi hm).2⟩).differentiableAt
    (deriv_transitionF_two_pos hm hφ).ne' (transitionF_phiBranch1 hm hκ.le) ?_
  filter_upwards [Ioi_mem_nhds hκ] with x hx using transitionF_phiBranch1 hm hx.le

/-- Upper cap-radius branch $\phi_{\kappa,2} \in [\bar{\phi}(m), \pi]$ solving
$F(\phi) = \kappa^{-1}$ at $d = 2$ for $m > 2$ and $\kappa \in [\kappa_3(m), \kappa_2(2, m)]$. -/
def phiBranch2 (m κ : ℝ) : ℝ := Function.invFunOn (transitionF 2 m) (Icc (barPhi m) Real.pi) κ⁻¹

/-- Definitional unfolding of `phiBranch2`. -/
theorem phiBranch2_def (m κ : ℝ) :
    phiBranch2 m κ = Function.invFunOn (transitionF 2 m) (Icc (barPhi m) Real.pi) κ⁻¹ := by rfl

private lemma inv_mem_image_phiBranch2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) :
    κ⁻¹ ∈ transitionF 2 m '' Icc (barPhi m) Real.pi := by
  have hk3 := kappa3_pos hm; rw [image_transitionF_two_Icc_barPhi_pi hm]
  exact ⟨inv_anti₀ (hk3.trans_le hκ.1) hκ.2, inv_anti₀ hk3 hκ.1⟩

/-- Membership $\phi_{\kappa,2} \in [\bar{\phi}(m), \pi]$ for $\kappa \in [\kappa_3, \kappa_2]$. -/
theorem phiBranch2_mem_Icc {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) :
    phiBranch2 m κ ∈ Icc (barPhi m) Real.pi :=
  phiBranch2_def m κ ▸ Function.invFunOn_mem (inv_mem_image_phiBranch2 hm hκ)

/-- Identity $F(\phi_{\kappa,2}) = \kappa^{-1}$ at $d = 2$ on $[\kappa_3(m), \kappa_2(2, m)]$. -/
theorem transitionF_phiBranch2 {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m)) :
    transitionF 2 m (phiBranch2 m κ) = κ⁻¹ :=
  phiBranch2_def m κ ▸ Function.invFunOn_eq (inv_mem_image_phiBranch2 hm hκ)

/-- Uniqueness of $\phi_{\kappa,2}$ in $[\bar{\phi}(m), \pi]$ on $[\kappa_3(m), \kappa_2(2, m)]$. -/
theorem eq_phiBranch2_iff {m κ φ : ℝ} (hm : 2 < m) (hκ : κ ∈ Icc (kappa3 m) (kappa2 2 m))
    (hφ : φ ∈ Icc (barPhi m) Real.pi) : transitionF 2 m φ = κ⁻¹ ↔ φ = phiBranch2 m κ :=
  ⟨fun h ↦ (strictAntiOn_transitionF_two_right hm).injOn hφ (phiBranch2_mem_Icc hm hκ)
    (h.trans (transitionF_phiBranch2 hm hκ).symm), fun h ↦ h ▸ transitionF_phiBranch2 hm hκ⟩

/-- At $\kappa = \kappa_3(m)$, $\phi_{\kappa_3,2} = \bar{\phi}(m)$. -/
theorem phiBranch2_kappa3 {m : ℝ} (hm : 2 < m) : phiBranch2 m (kappa3 m) = barPhi m :=
  ((eq_phiBranch2_iff hm ⟨le_rfl, (kappa3_lt_kappa2 hm).le⟩
    ⟨le_rfl, (barPhi_mem_Ioo_zero_pi hm).2.le⟩).mp (by rw [kappa3_def, inv_inv])).symm

/-- At $\kappa = \kappa_2(2, m)$, $\phi_{\kappa_2,2} = \pi$. -/
theorem phiBranch2_kappa2 {m : ℝ} (hm : 2 < m) : phiBranch2 m (kappa2 2 m) = Real.pi :=
  ((eq_phiBranch2_iff hm ⟨(kappa3_lt_kappa2 hm).le, le_rfl⟩
    ⟨(barPhi_mem_Ioo_zero_pi hm).2.le, le_rfl⟩).mp
    (by rw [kappa2_def, transitionF_pi, inv_inv])).symm

/-- Strict increase of $\kappa \mapsto \phi_{\kappa,2}$ on $[\kappa_3(m), \kappa_2(2, m)]$. -/
theorem strictMonoOn_phiBranch2 {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (phiBranch2 m) (Icc (kappa3 m) (kappa2 2 m)) := fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ by
  have hF : transitionF 2 m (phiBranch2 m κ₂) < transitionF 2 m (phiBranch2 m κ₁) := by
    rw [transitionF_phiBranch2 hm hκ₂, transitionF_phiBranch2 hm hκ₁]
    exact inv_strictAnti₀ ((kappa3_pos hm).trans_le hκ₁.1) hlt
  exact lt_of_not_ge fun hge ↦ not_le_of_gt hF ((strictAntiOn_transitionF_two_right hm).antitoneOn
    (phiBranch2_mem_Icc hm hκ₂) (phiBranch2_mem_Icc hm hκ₁) hge)

/-- Interior membership $\phi_{\kappa,2} \in (\bar{\phi}(m), \pi)$ on $(\kappa_3, \kappa_2)$. -/
theorem phiBranch2_mem_Ioo {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Ioo (kappa3 m) (kappa2 2 m)) :
    phiBranch2 m κ ∈ Ioo (barPhi m) Real.pi := by
  have hk32 := (kappa3_lt_kappa2 hm).le
  exact ⟨phiBranch2_kappa3 hm ▸ strictMonoOn_phiBranch2 hm ⟨le_rfl, hk32⟩ ⟨hκ.1.le, hκ.2.le⟩ hκ.1,
    phiBranch2_kappa2 hm ▸ strictMonoOn_phiBranch2 hm ⟨hκ.1.le, hκ.2.le⟩ ⟨hk32, le_rfl⟩ hκ.2⟩

/-- Strict separation $\phi_{\kappa,1} < \phi_{\kappa,2}$ on $(\kappa_3(m), \kappa_2(2, m)]$. -/
theorem phiBranch1_lt_phiBranch2 {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Ioc (kappa3 m) (kappa2 2 m)) :
    phiBranch1 m κ < phiBranch2 m κ :=
  (phiBranch1_mem_Ioo hm hκ.1).2.trans_le (phiBranch2_mem_Icc hm ⟨hκ.1.le, hκ.2⟩).1

/-- Continuity of $\kappa \mapsto \phi_{\kappa,2}$ on $[\kappa_3(m), \kappa_2(2, m)]$. -/
theorem continuousOn_phiBranch2 {m : ℝ} (hm : 2 < m) :
    ContinuousOn (phiBranch2 m) (Icc (kappa3 m) (kappa2 2 m)) := by
  have himg : phiBranch2 m '' Icc (kappa3 m) (kappa2 2 m) = Icc (barPhi m) Real.pi := by
    refine Subset.antisymm (fun _ ⟨κ, hκ, h⟩ ↦ h ▸ phiBranch2_mem_Icc hm hκ) fun φ hφ ↦ ?_
    have hF : transitionF 2 m φ ∈ Icc (kappa2 2 m)⁻¹ (kappa3 m)⁻¹ :=
      image_transitionF_two_Icc_barPhi_pi hm ▸ ⟨φ, hφ, rfl⟩
    have hk2 : 0 < (kappa2 2 m)⁻¹ := inv_pos.mpr (kappa2_pos (d := 2) (by norm_num) (by linarith))
    have hκ : (transitionF 2 m φ)⁻¹ ∈ Icc (kappa3 m) (kappa2 2 m) :=
      ⟨by simpa [inv_inv] using inv_anti₀ (hk2.trans_le hF.1) hF.2,
       by simpa [inv_inv] using inv_anti₀ hk2 hF.1⟩
    exact ⟨(transitionF 2 m φ)⁻¹, hκ, ((eq_phiBranch2_iff hm hκ hφ).mp (inv_inv _).symm).symm⟩
  exact continuousOn_of_strictMonoOn_ordConnected (strictMonoOn_phiBranch2 hm)
    (himg ▸ ordConnected_Icc)

/-- Derivative of $\phi_{\kappa,2}$ with respect to $\kappa$ on $(\kappa_3(m), \kappa_2(2, m))$. -/
theorem hasDerivAt_phiBranch2 {m κ : ℝ} (hm : 2 < m) (hκ : κ ∈ Ioo (kappa3 m) (kappa2 2 m)) :
    HasDerivAt (phiBranch2 m)
      (-(transitionF 2 m (phiBranch2 m κ)) ^ 2 / deriv (transitionF 2 m) (phiBranch2 m κ)) κ := by
  have hφ := phiBranch2_mem_Ioo hm hκ
  refine hasDerivAt_inv_branch ((kappa3_pos hm).trans hκ.1)
    ((continuousOn_phiBranch2 hm).continuousAt (Icc_mem_nhds hκ.1 hκ.2))
    (hasDerivAt_transitionF_two (by linarith)
      ⟨(barPhi_mem_Ioo_zero_pi hm).1.trans hφ.1, hφ.2⟩).differentiableAt
    (deriv_transitionF_two_neg hm hφ).ne (transitionF_phiBranch2 hm ⟨hκ.1.le, hκ.2.le⟩) ?_
  filter_upwards [Ioo_mem_nhds hκ.1 hκ.2] with x hx using
    transitionF_phiBranch2 hm ⟨hx.1.le, hx.2.le⟩

/-! ### Complete classification of solutions to $F(\phi) = \kappa^{-1}$ on $(0, \pi]$ at $d = 2$ -/

/-- Absence of solutions to $F(\phi) = \kappa^{-1}$ on $(0, \pi]$ when $0 < \kappa < \kappa_3$. -/
theorem transitionF_two_ne_inv_of_lt_kappa3 {m κ φ : ℝ} (hm : 2 < m) (hκ0 : 0 < κ)
    (hκ : κ < kappa3 m) (hφ : φ ∈ Ioc 0 Real.pi) : transitionF 2 m φ ≠ κ⁻¹ := by
  have hle : transitionF 2 m φ ≤ transitionF 2 m (barPhi m) := by
    by_cases hne : φ = barPhi m; · rw [hne]
    · exact (transitionF_two_lt_barPhi hm hφ hne).le
  exact (hle.trans_lt (by simpa [kappa3_def, inv_inv] using inv_strictAnti₀ hκ0 hκ)).ne

/-- Unique solution $\bar{\phi}(m)$ of $F(\phi) = \kappa_3(m)^{-1}$ on $(0, \pi]$ for $m > 2$. -/
theorem transitionF_two_eq_inv_kappa3_iff {m φ : ℝ} (hm : 2 < m) :
    φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = (kappa3 m)⁻¹ ↔ φ = barPhi m := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  refine ⟨fun ⟨hφ, hF⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · have hlt := transitionF_two_lt_barPhi hm hφ hne
    rw [hF, kappa3_def, inv_inv] at hlt; exact lt_irrefl _ hlt
  · rw [h, kappa3_def, inv_inv]; exact ⟨⟨hb.1, hb.2.le⟩, rfl⟩

/-- Two-branch solution classification of $F(\phi) = \kappa^{-1}$ on $(\kappa_3, \kappa_2)$. -/
theorem transitionF_two_eq_inv_iff_of_mem_Ioo {m κ φ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa2 2 m)) :
    φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = κ⁻¹ ↔ φ = phiBranch1 m κ ∨ φ = phiBranch2 m κ := by
  have hb := barPhi_mem_Ioo_zero_pi hm; constructor
  · rintro ⟨hφ, hF⟩; rcases le_or_gt φ (barPhi m) with hle | hgt
    · exact Or.inl ((eq_phiBranch1_iff hm hκ.1.le ⟨hφ.1, hle⟩).mp hF)
    · exact Or.inr ((eq_phiBranch2_iff hm ⟨hκ.1.le, hκ.2.le⟩ ⟨hgt.le, hφ.2⟩).mp hF)
  · rintro (rfl | rfl)
    · exact ⟨⟨(phiBranch1_mem_Ioo hm hκ.1).1, (phiBranch1_mem_Ioo hm hκ.1).2.le.trans hb.2.le⟩,
        transitionF_phiBranch1 hm hκ.1.le⟩
    · exact ⟨⟨hb.1.trans (phiBranch2_mem_Ioo hm hκ).1, (phiBranch2_mem_Ioo hm hκ).2.le⟩,
        transitionF_phiBranch2 hm ⟨hκ.1.le, hκ.2.le⟩⟩

/-- Solution classification of $F(\phi) = \kappa_2(2, m)^{-1}$ on $(0, \pi]$ and $(0, \pi)$. -/
theorem transitionF_two_eq_inv_kappa2_iff {m φ : ℝ} (hm : 2 < m) :
    (φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = (kappa2 2 m)⁻¹ ↔
        φ = phiBranch1 m (kappa2 2 m) ∨ φ = Real.pi) ∧
      (φ ∈ Ioo 0 Real.pi ∧ transitionF 2 m φ = (kappa2 2 m)⁻¹ ↔
        φ = phiBranch1 m (kappa2 2 m)) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hk32 := kappa3_lt_kappa2 hm
  have h1 : φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = (kappa2 2 m)⁻¹ ↔
      φ = phiBranch1 m (kappa2 2 m) ∨ φ = Real.pi := ⟨fun ⟨hφ, hF⟩ ↦ by
    rcases le_or_gt φ (barPhi m) with hle | hgt
    · exact Or.inl ((eq_phiBranch1_iff hm hk32.le ⟨hφ.1, hle⟩).mp hF)
    · rw [← phiBranch2_kappa2 hm]
      exact Or.inr ((eq_phiBranch2_iff hm ⟨hk32.le, le_rfl⟩ ⟨hgt.le, hφ.2⟩).mp hF), fun h ↦ by
    rcases h with rfl | rfl
    · exact ⟨⟨(phiBranch1_mem_Ioo hm hk32).1, (phiBranch1_mem_Ioo hm hk32).2.le.trans hb.2.le⟩,
        transitionF_phiBranch1 hm hk32.le⟩
    · exact ⟨⟨Real.pi_pos, le_rfl⟩, by rw [transitionF_pi, kappa2_def, inv_inv]⟩⟩
  exact ⟨h1, ⟨fun ⟨hφ, hF⟩ ↦ (h1.mp ⟨⟨hφ.1, hφ.2.le⟩, hF⟩).resolve_right hφ.2.ne, fun h ↦ h ▸
    ⟨⟨(phiBranch1_mem_Ioo hm hk32).1, (phiBranch1_mem_Ioo hm hk32).2.trans hb.2⟩,
      transitionF_phiBranch1 hm hk32.le⟩⟩⟩

/-- Unique solution $\phi_{\kappa,1}$ of $F(\phi) = \kappa^{-1}$ on $(0, \pi]$ for
$\kappa > \kappa_2(2, m)$. -/
theorem transitionF_two_eq_inv_iff_of_gt_kappa2 {m κ φ : ℝ} (hm : 2 < m) (hκ : kappa2 2 m < κ) :
    φ ∈ Ioc 0 Real.pi ∧ transitionF 2 m φ = κ⁻¹ ↔ φ = phiBranch1 m κ := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hk3 := (kappa3_lt_kappa2 hm).trans hκ
  refine ⟨fun ⟨hφ, hF⟩ ↦ ?_, fun h ↦ h ▸
    ⟨⟨(phiBranch1_mem_Ioo hm hk3).1, (phiBranch1_mem_Ioo hm hk3).2.le.trans hb.2.le⟩,
      transitionF_phiBranch1 hm hk3.le⟩⟩
  rcases le_or_gt φ (barPhi m) with hle | hgt
  · exact (eq_phiBranch1_iff hm hk3.le ⟨hφ.1, hle⟩).mp hF
  · have hge : (kappa2 2 m)⁻¹ ≤ transitionF 2 m φ := by
      simpa [transitionF_pi, kappa2_def, inv_inv] using
        (strictAntiOn_transitionF_two_right hm).antitoneOn ⟨hgt.le, hφ.2⟩ ⟨hb.2.le, le_rfl⟩ hφ.2
    linarith [inv_strictAnti₀ (kappa2_pos (d := 2) (by norm_num) (by linarith)) hκ]

/-! ### Parameterized full-support root branch $\eta_\kappa$ on $\mathbb{S}^d$ -/

private lemma image_transitionH_Iic {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    transitionH d m '' Iic (-1) = Ioc (kappa1 d m)⁻¹ (kappa2 d m)⁻¹ := by
  have hm1 : 1 < m := by linarith
  have hmono := strictMonoOn_transitionH hd hm
  refine Subset.antisymm (fun _ ⟨η, hη, h⟩ ↦ ?_) fun y hy ↦ ?_
  · subst h; have hη' : η ≤ -1 := hη
    have hge : (kappa1 d m)⁻¹ ≤ transitionH d m (η - 1) := by
      refine le_of_tendsto (tendsto_transitionH_atBot hd hm1) ?_
      filter_upwards [Iic_mem_atBot (η - 1)] with t ht
      have ht' : t ≤ η - 1 := ht
      exact hmono.monotoneOn (by linarith : t ≤ -1) (by linarith : η - 1 ≤ -1) ht'
    exact ⟨hge.trans_lt (hmono (by linarith : η - 1 ≤ -1) hη (by linarith)),
      by rw [kappa2_def, inv_inv]; exact hmono.monotoneOn hη self_mem_Iic hη'⟩
  · rcases (((tendsto_transitionH_atBot hd hm1).eventually (Iio_mem_nhds hy.1)).and
      (Iic_mem_atBot (-1 : ℝ))).exists with ⟨η₀, hlt, hη₀⟩
    rcases intermediate_value_Icc hη₀ ((continuousOn_transitionH hm1).mono Icc_subset_Iic_self)
      ⟨hlt.le, by simpa [kappa2_def, inv_inv] using hy.2⟩ with ⟨η, hη, hH⟩
    exact ⟨η, hη.2, hH⟩

/-- Full-support parameter branch $\eta_\kappa \le -1$ solving $H(\eta) = \kappa^{-1}$ for
$d \ge 1$, $m > 2$, and $\kappa \in [\kappa_2(d, m), \kappa_1(d, m))$. -/
def etaBranch (d : ℕ) (m κ : ℝ) : ℝ := Function.invFunOn (transitionH d m) (Iic (-1)) κ⁻¹

/-- Definitional unfolding of `etaBranch`. -/
theorem etaBranch_def (d : ℕ) (m κ : ℝ) :
    etaBranch d m κ = Function.invFunOn (transitionH d m) (Iic (-1)) κ⁻¹ := by rfl

private lemma inv_mem_image_etaBranch {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 d m) (kappa1 d m)) : κ⁻¹ ∈ transitionH d m '' Iic (-1) := by
  have hk2 := kappa2_pos hd (m := m) (by linarith); rw [image_transitionH_Iic hd hm]
  exact ⟨inv_strictAnti₀ (hk2.trans_le hκ.1) hκ.2, inv_anti₀ hk2 hκ.1⟩

/-- Membership $\eta_\kappa \le -1$ for $\kappa \in [\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem etaBranch_le_neg_one {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 d m) (kappa1 d m)) : etaBranch d m κ ≤ -1 :=
  etaBranch_def d m κ ▸ Function.invFunOn_mem (inv_mem_image_etaBranch hd hm hκ)

/-- Identity $H(\eta_\kappa) = \kappa^{-1}$ for $\kappa \in [\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem transitionH_etaBranch {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 d m) (kappa1 d m)) : transitionH d m (etaBranch d m κ) = κ⁻¹ :=
  etaBranch_def d m κ ▸ Function.invFunOn_eq (inv_mem_image_etaBranch hd hm hκ)

/-- Uniqueness of $\eta_\kappa$ in $(-\infty, -1]$ on $[\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem eq_etaBranch_iff {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ico (kappa2 d m) (kappa1 d m)) (hη : η ≤ -1) :
    transitionH d m η = κ⁻¹ ↔ η = etaBranch d m κ :=
  ⟨fun h ↦ (strictMonoOn_transitionH hd hm).injOn hη (etaBranch_le_neg_one hd hm hκ)
    (h.trans (transitionH_etaBranch hd hm hκ).symm), fun h ↦ h ▸ transitionH_etaBranch hd hm hκ⟩

/-- At $\kappa = \kappa_2(d, m)$, $\eta_{\kappa_2} = -1$. -/
theorem etaBranch_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    etaBranch d m (kappa2 d m) = -1 :=
  ((eq_etaBranch_iff hd hm ⟨le_rfl, kappa2_lt_kappa1 hd hm⟩ le_rfl).mp
    (by rw [kappa2_def, inv_inv])).symm

/-- Strict decrease of $\kappa \mapsto \eta_\kappa$ on $[\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem strictAntiOn_etaBranch {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (etaBranch d m) (Ico (kappa2 d m) (kappa1 d m)) := fun κ₁ hκ₁ κ₂ hκ₂ hlt ↦ by
  refine ((strictMonoOn_transitionH hd hm).lt_iff_lt
    (etaBranch_le_neg_one hd hm hκ₂) (etaBranch_le_neg_one hd hm hκ₁)).mp ?_
  rw [transitionH_etaBranch hd hm hκ₂, transitionH_etaBranch hd hm hκ₁]
  exact inv_strictAnti₀ ((kappa2_pos hd (m := m) (by linarith)).trans_le hκ₁.1) hlt

/-- Strict inequality $\eta_\kappa < -1$ on $(\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem etaBranch_lt_neg_one {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) : etaBranch d m κ < -1 :=
  etaBranch_kappa2 hd hm ▸ strictAntiOn_etaBranch hd hm
    ⟨le_rfl, kappa2_lt_kappa1 hd hm⟩ ⟨hκ.1.le, hκ.2⟩ hκ.1

/-- Continuity of $\kappa \mapsto \eta_\kappa$ on $[\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem continuousOn_etaBranch {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    ContinuousOn (etaBranch d m) (Ico (kappa2 d m) (kappa1 d m)) := by
  have himg : etaBranch d m '' Ico (kappa2 d m) (kappa1 d m) = Iic (-1) := by
    refine Subset.antisymm (fun _ ⟨κ, hκ, h⟩ ↦ h ▸ etaBranch_le_neg_one hd hm hκ) fun η hη ↦ ?_
    have hH : transitionH d m η ∈ Ioc (kappa1 d m)⁻¹ (kappa2 d m)⁻¹ :=
      image_transitionH_Iic hd hm ▸ ⟨η, hη, rfl⟩
    have hk1 : 0 < (kappa1 d m)⁻¹ := by
      rw [kappa1_def]; have := TauCeti.roundSphereVolume_pos d; positivity
    have hκ : (transitionH d m η)⁻¹ ∈ Ico (kappa2 d m) (kappa1 d m) :=
      ⟨by simpa [inv_inv] using inv_anti₀ (hk1.trans hH.1) hH.2,
       by simpa [inv_inv] using inv_strictAnti₀ hk1 hH.1⟩
    exact ⟨(transitionH d m η)⁻¹, hκ, ((eq_etaBranch_iff hd hm hκ hη).mp (inv_inv _).symm).symm⟩
  exact continuousOn_of_strictAntiOn_ordConnected (strictAntiOn_etaBranch hd hm)
    (himg ▸ ordConnected_Iic)

/-- Bifurcation limit $\lim_{\kappa \to \kappa_1^-} \eta_\kappa = -\infty$ for $d \ge 1, m > 2$. -/
theorem tendsto_etaBranch_nhdsLT_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (etaBranch d m) (𝓝[<] (kappa1 d m)) atBot := by
  rw [tendsto_atBot]; intro B
  let M := min B (-2)
  have hM : M < -1 := (min_le_right B (-2)).trans_lt (by norm_num)
  have hH : transitionH d m M ∈ Ioc (kappa1 d m)⁻¹ (kappa2 d m)⁻¹ :=
    image_transitionH_Iic hd hm ▸ ⟨M, hM.le, rfl⟩
  have hk1 : 0 < (kappa1 d m)⁻¹ := by
    rw [kappa1_def]; have := TauCeti.roundSphereVolume_pos d; positivity
  have hκ₀ : (transitionH d m M)⁻¹ ∈ Ico (kappa2 d m) (kappa1 d m) :=
    ⟨by simpa [inv_inv] using inv_anti₀ (hk1.trans hH.1) hH.2,
     by simpa [inv_inv] using inv_strictAnti₀ hk1 hH.1⟩
  have hη₀ := ((eq_etaBranch_iff hd hm hκ₀ hM.le).mp (inv_inv _).symm).symm
  filter_upwards [Ioo_mem_nhdsLT hκ₀.2] with κ hκ
  exact ((strictAntiOn_etaBranch hd hm).antitoneOn hκ₀ ⟨hκ₀.1.trans hκ.1.le, hκ.2⟩ hκ.1.le).trans
    (hη₀.trans_le (min_le_left B (-2)))

/-- Derivative of $\eta_\kappa$ with respect to $\kappa$ on $(\kappa_2(d, m), \kappa_1(d, m))$. -/
theorem hasDerivAt_etaBranch {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) :
    HasDerivAt (etaBranch d m)
      (-(transitionH d m (etaBranch d m κ)) ^ 2 / deriv (transitionH d m) (etaBranch d m κ)) κ := by
  have hη := etaBranch_lt_neg_one hd hm hκ
  refine hasDerivAt_inv_branch ((kappa2_pos hd (m := m) (by linarith)).trans hκ.1)
    ((continuousOn_etaBranch hd hm).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hκ.1 hκ.2) Ioo_subset_Ico_self))
    (hasDerivAt_transitionH (d := d) (by linarith) hη).differentiableAt
    (deriv_transitionH_pos hd hm hη).ne' (transitionH_etaBranch hd hm ⟨hκ.1.le, hκ.2⟩) ?_
  filter_upwards [Ioo_mem_nhds hκ.1 hκ.2] with x hx using
    transitionH_etaBranch hd hm ⟨hx.1.le, hx.2⟩

/-! ### Auxiliary weights $\bar{h}(\phi)$, $h(\eta)$ and superquadratic energy asymptotics -/

/-- Closed-form evaluation of $\bar{h}(\phi)$ at $d = 2$ for $m > 1$ and $\phi \in (0, \pi]$. -/
theorem csAuxH_two_eq {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    csAuxH 2 m φ = (1 / (2 * (m - 1) * (2 * m - 1) * (2 * Real.pi) ^ (m - 1))) *
      (m / (m - 1)) ^ m * (1 - Real.cos φ) ^ (-m) * (m + (m - 1) * Real.cos φ) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hqm : 0 < (m - 1) / m := div_pos hm1 hm0
  have hpi : 0 < 2 * Real.pi := by positivity
  have hc := one_sub_cos_pos hφ
  rw [csAuxH_def, unitBallVolume_two, Nat.cast_ofNat, csKernel1_two_factored hm ⟨hφ.1.le, hφ.2⟩,
    csKernel0_two hm ⟨hφ.1.le, hφ.2⟩, Real.mul_rpow hqm.le (Real.rpow_nonneg hc.le _),
    ← Real.rpow_mul hc.le,
    show m / (m - 1) + Real.cos φ = (m + (m - 1) * Real.cos φ) / (m - 1) by field_simp [hm1.ne']]
  have hinv_qm : (((m - 1) / m) ^ m)⁻¹ = (m / (m - 1)) ^ m := by
    rw [← Real.inv_rpow hqm.le, inv_div]
  have hc_div : (1 - Real.cos φ) ^ (m / (m - 1)) / (1 - Real.cos φ) ^ (m / (m - 1) * m) =
      (1 - Real.cos φ) ^ (-m) := by rw [← Real.rpow_sub hc]; congr 1; field_simp [hm1.ne']; ring
  rw [← hinv_qm, ← hc_div]
  have hp1 := (Real.rpow_pos_of_pos hpi (m - 1)).ne'
  have hp2 := (Real.rpow_pos_of_pos hqm m).ne'
  have hp3 := (Real.rpow_pos_of_pos hc (m / (m - 1) * m)).ne'
  field_simp [hm1.ne', hm0.ne', h2m1.ne', hp1, hp2, hp3]

/-- For $m > 2$ and $\phi \in (0, \pi)$, $\bar{h}'(\phi) < 0$ at $d = 2$. -/
theorem deriv_csAuxH_two_neg {m φ : ℝ} (hm : 2 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    deriv (csAuxH 2 m) φ < 0 := by
  have hm1 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hc := one_sub_cos_pos ⟨hφ.1, hφ.2.le⟩
  let C := (1 / (2 * (m - 1) * (2 * m - 1) * (2 * Real.pi) ^ (m - 1))) * (m / (m - 1)) ^ m
  have hloc : csAuxH 2 m =ᶠ[𝓝 φ]
      fun x ↦ C * ((1 - Real.cos x) ^ (-m) * (m + (m - 1) * Real.cos x)) := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with x hx
    rw [csAuxH_two_eq (by linarith) ⟨hx.1, hx.2.le⟩]; dsimp [C]; ring
  have hdc : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin φ) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_sub 1
  have hdl : HasDerivAt (fun x ↦ m + (m - 1) * Real.cos x) ((m - 1) * -Real.sin φ) φ := by
    simpa using ((Real.hasDerivAt_cos φ).const_mul (m - 1)).const_add m
  have hrp : (1 - Real.cos φ) ^ (-m) = (1 - Real.cos φ) ^ (-m - 1) * (1 - Real.cos φ) := by
    rw [← Real.rpow_add_one hc.ne' (-m - 1), sub_add_cancel]
  have hd : HasDerivAt (csAuxH 2 m) (-((C * Real.sin φ * (1 - Real.cos φ) ^ (-m - 1)) *
      (m ^ 2 + m - 1 + (m - 1) ^ 2 * Real.cos φ))) φ :=
    ((((hdc.rpow_const (p := -m) (Or.inl hc.ne')).mul hdl).const_mul C).congr_of_eventuallyEq
      hloc).congr_deriv (by rw [hrp]; ring)
  have hq : 0 < m ^ 2 + m - 1 + (m - 1) ^ 2 * Real.cos φ := by
    nlinarith [Real.neg_one_le_cos φ, sq_nonneg (m - 1)]
  rw [hd.deriv]; exact neg_neg_of_pos (mul_pos (by dsimp [C]; positivity) hq)

/-- For $m > 2$ and $d = 2$, $\bar{h}(\phi)$ is strictly decreasing on $(0, \pi]$. -/
theorem strictAntiOn_csAuxH_two {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (csAuxH 2 m) (Ioc 0 Real.pi) := by
  have hm1 : 1 < m := by linarith
  let C := m / (2 * (m - 1) ^ 2 * ((2 : ℝ) * Metric.unitBallVolume 2) ^ (m - 1))
  have hcont : ContinuousOn (csAuxH 2 m) (Ioc 0 Real.pi) :=
    (continuousOn_const (c := C) |>.mul ((continuousOn_csKernel1 2 hm1).div
      ((continuousOn_csKernel0 2 hm1).rpow_const fun _ hφ ↦
        Or.inl (csKernel0_pos (by norm_num) hm1 hφ).ne')
      fun _ hφ ↦ (Real.rpow_pos_of_pos (csKernel0_pos (by norm_num) hm1 hφ) _).ne')).congr
      fun φ _ ↦ csAuxH_def 2 m φ
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) hcont ?_
  rw [interior_Ioc]; exact fun φ hφ ↦ deriv_csAuxH_two_neg hm hφ

/-- Reflection inequality $\int_0^\pi (\cos\theta - \eta)^{\frac{1}{m-1}-1}\sin^{d-1}\theta
\cos\theta\,\mathrm{d}\theta < 0$ for $m > 2$ and $\eta < -1$. -/
theorem integral_cos_sub_rpow_sub_one_mul_sin_pow_mul_cos_neg {d : ℕ} {m η : ℝ} (hm : 2 < m)
    (hη : η < -1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ < 0 := by
  let β := 1 / (m - 1) - 1
  have hβ : β < 0 := by dsimp [β]; rw [sub_lt_zero, one_div_lt (by linarith) zero_lt_one]; linarith
  have hb1 : ∀ θ : ℝ, 0 < Real.cos θ - η := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hb2 : ∀ θ : ℝ, 0 < -Real.cos θ - η := fun θ ↦ by linarith [Real.cos_le_one θ]
  let g : ℝ → ℝ := fun θ ↦ (Real.cos θ - η) ^ β * Real.sin θ ^ (d - 1) * Real.cos θ
  have hg : Continuous g := ((Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hb1 θ).ne').mul
    (by fun_prop)).mul Real.continuous_cos
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, g θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (Real.pi - θ) := by
    have h := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rwa [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, eq_comm] at h
  change ∫ θ in (0 : ℝ)..Real.pi, g θ < 0
  have hg_comp : IntervalIntegrable (fun θ ↦ g (Real.pi - θ)) volume 0 (Real.pi / 2) :=
    (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (Real.pi / 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (Real.pi / 2))
    (hg.intervalIntegrable (Real.pi / 2) Real.pi), hrefl,
    ← intervalIntegral.integral_add (hg.intervalIntegrable 0 (Real.pi / 2)) hg_comp,
    show (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ + g (Real.pi - θ)) = -∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-Real.cos θ - η) ^ β - (Real.cos θ - η) ^ β) * Real.sin θ ^ (d - 1) * Real.cos θ by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [g]; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring, neg_lt_zero]
  have hcp : Continuous fun θ : ℝ ↦
      ((-Real.cos θ - η) ^ β - (Real.cos θ - η) ^ β) * Real.sin θ ^ (d - 1) * Real.cos θ :=
    (((Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hb2 θ).ne').sub
      (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hb1 θ).ne')).mul
      (by fun_prop)).mul Real.continuous_cos
  refine intervalIntegral.integral_pos (by positivity) hcp.continuousOn (fun θ hθ ↦ mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hb2 θ)
      (by linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]) hβ.le))
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])) _))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h4 := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h4
  exact mul_pos (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by linarith)
    (by linarith [Real.sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)]) hβ)) (by positivity)) (by positivity)

private lemma deriv_fsKernel0_neg {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    deriv (fsKernel0 d m) η < 0 := by
  have hb : ∀ θ : ℝ, 0 < Real.cos θ - η := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hc : Continuous fun θ : ℝ ↦ (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) :=
    (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hb θ).ne').mul (by fun_prop)
  have hJ0 : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) :=
    intervalIntegral.integral_pos Real.pi_pos hc.continuousOn (fun θ hθ ↦ mul_nonneg
      (Real.rpow_nonneg (hb θ).le _)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _))
      ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, one_pow, mul_one]
        exact Real.rpow_pos_of_pos (by linarith) _⟩
  rw [(hasDerivAt_fsKernel0 (d := d) hm.ne' hη).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr hm))) hJ0

/-- For $d \ge 1$ and $m > 2$, $h(\eta)$ is strictly increasing on $(-\infty, -1]$. -/
theorem strictMonoOn_fsAuxH {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (fsAuxH d m) (Iic (-1)) := by
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m - 1 := sub_pos.mpr hm1
  have hw := mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)
  let K := m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))
  have hcont : ContinuousOn (fsAuxH d m) (Iic (-1)) :=
    (continuousOn_const (c := K) |>.mul (((continuous_fsKernel1 (d := d) hm1).continuousOn).div
      ((continuous_fsKernel0 (d := d) hm1).continuousOn.rpow_const fun _ hη ↦
        Or.inl (fsKernel0_pos hm1 hη).ne')
      fun _ hη ↦ (Real.rpow_pos_of_pos (fsKernel0_pos hm1 hη) _).ne')).congr
      fun η _ ↦ fsAuxH_def d m η
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1)) hcont fun η hη ↦ ?_
  rw [interior_Iic, mem_Iio] at hη
  have hk0 := fsKernel0_pos (d := d) hm1 hη.le
  have hd0 := (hasDerivAt_fsKernel0 (d := d) hm1.ne' hη).differentiableAt.hasDerivAt
  have hd1 := (hasDerivAt_fsKernel1 (d := d) hm1.ne' hη).differentiableAt.hasDerivAt
  have hev : fsAuxH d m =ᶠ[𝓝 η] fun x ↦ K * (fsKernel1 d m x * (fsKernel0 d m x) ^ (-m)) := by
    filter_upwards [Iio_mem_nhds hη] with x hx
    rw [fsAuxH_def, Real.rpow_neg (fsKernel0_pos hm1 hx.le).le]; dsimp [K]; ring
  rw [(((hd1.mul (hd0.rpow_const (p := -m) (Or.inl hk0.ne'))).const_mul K).congr_of_eventuallyEq
    hev).deriv]
  have hd1_pos : 0 < deriv (fsKernel1 d m) η := by
    rw [(hasDerivAt_fsKernel1 (d := d) hm1.ne' hη).deriv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.mpr hm0))
      (integral_cos_sub_rpow_sub_one_mul_sin_pow_mul_cos_neg hm hη)
  exact mul_pos (by dsimp [K]; positivity) (add_pos
    (mul_pos hd1_pos (Real.rpow_pos_of_pos hk0 (-m)))
    (mul_pos (fsKernel1_pos (d := d) hm1 hη.le)
      (mul_pos (mul_pos_of_neg_of_neg (deriv_fsKernel0_neg (d := d) hm1 hη) (by linarith))
        (Real.rpow_pos_of_pos hk0 (-m - 1)))))

/-- Continuity of $\bar{g}_1(\phi)\bar{g}_2(\phi)$ on $(0, \pi]$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_csG1_mul_csG2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fun φ ↦ csG1 d m φ * csG2 d m φ) (Ioc 0 Real.pi) := by
  have hcg1 : ContinuousOn (csG1 d m) (Ioc 0 Real.pi) :=
    ((continuousOn_const.mul (continuousOn_csKernel1 d hm)).add
      ((continuousOn_const.mul Real.continuous_cos.continuousOn).mul
        (continuousOn_csKernel0 d hm))).congr fun φ hφ ↦ csG1_eq hm hφ
  set D := 2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sub_pos.mpr hm).ne')
    (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)) _).ne'
  exact hcg1.mul ((continuousOn_const.div ((continuousOn_const (c := D)).mul
    ((continuousOn_csKernel0 d hm).rpow_const fun _ hφ ↦ Or.inl (csKernel0_pos hd hm hφ).ne'))
    fun _ hφ ↦ mul_ne_zero hD (Real.rpow_pos_of_pos (csKernel0_pos hd hm hφ) _).ne').congr
    fun φ _ ↦ csG2_def d m φ)

/-- Strict decrease of $\bar{g}_1(\phi)\bar{g}_2(\phi)$ on $(0, \bar{\phi}(m)]$ at $d = 2$. -/
theorem strictAntiOn_csG1_mul_csG2_two_left {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (fun φ ↦ csG1 2 m φ * csG2 2 m φ) (Ioc 0 (barPhi m)) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (barPhi m))
    ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num) (by linarith)).mono
      (Ioc_subset_Ioc_right hb.2.le)) ?_
  rw [interior_Ioc]; intro φ hφ
  nlinarith [deriv_transitionF_two_pos hm hφ,
    deriv_csG1_mul_csG2_mul_deriv_transitionF_neg (d := 2) (by norm_num) (by linarith)
      ⟨hφ.1, hφ.2.trans hb.2⟩ (deriv_transitionF_two_pos hm hφ).ne']

/-- Strict increase of $\bar{g}_1(\phi)\bar{g}_2(\phi)$ on $[\bar{\phi}(m), \pi]$ at $d = 2$. -/
theorem strictMonoOn_csG1_mul_csG2_two_right {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (fun φ ↦ csG1 2 m φ * csG2 2 m φ) (Icc (barPhi m) Real.pi) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  refine strictMonoOn_of_deriv_pos (convex_Icc (barPhi m) Real.pi)
    ((continuousOn_csG1_mul_csG2 (d := 2) (by norm_num) (by linarith)).mono
      fun φ hφ ↦ ⟨hb.1.trans_le hφ.1, hφ.2⟩) ?_
  rw [interior_Icc]; intro φ hφ
  nlinarith [deriv_transitionF_two_neg hm hφ,
    deriv_csG1_mul_csG2_mul_deriv_transitionF_neg (d := 2) (by norm_num) (by linarith)
      ⟨hb.1.trans hφ.1, hφ.2⟩ (deriv_transitionF_two_neg hm hφ).ne]

/-- Divergence $\lim_{\phi \to 0^+} \bar{g}_1(\phi)\bar{g}_2(\phi) = +\infty$ at $d = 2, m > 2$. -/
theorem tendsto_csG1_mul_csG2_nhdsGT_zero {m : ℝ} (hm : 2 < m) :
    Tendsto (fun φ ↦ csG1 2 m φ * csG2 2 m φ) (𝓝[>] 0) atTop := by
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := by linarith
  have hm_sub : 0 < m - 1 := sub_pos.mpr hm1
  have hqm : 0 < (m - 1) / m := div_pos hm_sub hm0
  have hpi : 0 < 2 * Real.pi := by positivity
  let C := (1 / 2 : ℝ) / ((m - 1) * (2 * Real.pi) ^ (m - 1) * ((m - 1) / m) ^ (m - 1))
  have hc_zero : Tendsto (fun φ : ℝ ↦ (1 - Real.cos φ) ^ m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun φ : ℝ ↦ 1 - Real.cos φ) (𝓝[>] 0) (𝓝 (1 - Real.cos 0)) :=
        ((continuous_const.sub Real.continuous_cos).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      simp only [Real.cos_zero, sub_self] at h1
      simpa only [Function.comp_def, Real.zero_rpow hm0.ne'] using
        (Real.continuousAt_rpow_const 0 m (Or.inr hm0.le)).tendsto.comp h1
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ
        using Real.rpow_pos_of_pos (one_sub_cos_pos ⟨hφ.1, hφ.2.le⟩) m
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (Tendsto.const_mul_atTop (r := C) (by dsimp [C]; positivity)
      (tendsto_inv_nhdsGT_zero.comp hc_zero))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 3)] with φ hφ
  have hφ_Ioc : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, (hφ.2.trans (by linarith [Real.pi_pos])).le⟩
  have hcos_half : (1 / 2 : ℝ) < Real.cos φ := Real.cos_pi_div_three ▸
    Real.strictAntiOn_cos ⟨hφ.1.le, hφ_Ioc.2⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hφ.2
  have hc_pos := one_sub_cos_pos hφ_Ioc
  have hk0_pos := csKernel0_pos (d := 2) (by norm_num) hm1 hφ_Ioc
  have hg2_pos : 0 < csG2 2 m φ := by rw [csG2_def, unitBallVolume_two, Nat.cast_ofNat]; positivity
  have hg1_ge : 2 * Real.cos φ * csKernel0 2 m φ ≤ csG1 2 m φ := by
    rw [csG1_eq hm1 hφ_Ioc]; nlinarith [csKernel1_pos (d := 2) (by norm_num) hm1 hφ_Ioc]
  have hk0_pow : (csKernel0 2 m φ) ^ m =
      csKernel0 2 m φ * (((m - 1) / m) ^ (m - 1) * (1 - Real.cos φ) ^ m) := by
    have hpow : (csKernel0 2 m φ) ^ m = (csKernel0 2 m φ) ^ (1 + (m - 1)) := by congr 1; ring
    rw [hpow, Real.rpow_add hk0_pos, Real.rpow_one]
    nth_rw 2 [csKernel0_two hm1 ⟨hφ.1.le, hφ_Ioc.2⟩]
    rw [Real.mul_rpow hqm.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
      show m / (m - 1) * (m - 1) = m by field_simp [hm_sub.ne']]
  have hstep : C * ((1 - Real.cos φ) ^ m)⁻¹ ≤ (2 * Real.cos φ * csKernel0 2 m φ) * csG2 2 m φ := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcos_half.le (by positivity))
      (by positivity)).trans_eq ?_
    rw [csG2_def, unitBallVolume_two, Nat.cast_ofNat, hk0_pow]
    have hp1 := (Real.rpow_pos_of_pos hpi (m - 1)).ne'
    have hp2 := (Real.rpow_pos_of_pos hqm (m - 1)).ne'
    have hp3 := (Real.rpow_pos_of_pos hc_pos m).ne'
    field_simp [hm_sub.ne', hk0_pos.ne', hp1, hp2, hp3]
  exact hstep.trans (mul_le_mul_of_nonneg_right hg1_ge hg2_pos.le)

/-! ### Chain-rule $\kappa$-derivatives and branch auxiliary-weight comparisons -/

/-- Chain-rule $\kappa$-derivative of $\bar{g}_1(\phi_{\kappa,1})\bar{g}_2(\phi_{\kappa,1})$. -/
theorem hasDerivAt_csG1_mul_csG2_comp_phiBranch1 {m κ : ℝ} (hm : 2 < m) (hκ : kappa3 m < κ) :
    HasDerivAt (fun x ↦ csG1 2 m (phiBranch1 m x) * csG2 2 m (phiBranch1 m x))
      ((m - 1) * csAuxH 2 m (phiBranch1 m κ) * κ⁻¹) κ := by
  have hφ := phiBranch1_mem_Ioo hm hκ
  have hφ_all : phiBranch1 m κ ∈ Ioo 0 Real.pi := ⟨hφ.1, hφ.2.trans (barPhi_mem_Ioo_zero_pi hm).2⟩
  have hF :=
    (transitionF_pos (d := 2) (by norm_num) (m := m) (by linarith) ⟨hφ_all.1, hφ_all.2.le⟩).ne'
  refine ((hasDerivAt_csG1_mul_csG2 (d := 2) (by norm_num) (by linarith) hφ_all).comp κ
    (hasDerivAt_phiBranch1 hm hκ)).congr_deriv ?_
  field_simp [hF, (deriv_transitionF_two_pos hm hφ).ne']
  rw [transitionF_phiBranch1 hm hκ.le, div_eq_mul_inv]

/-- Chain-rule $\kappa$-derivative of $\bar{g}_1(\phi_{\kappa,2})\bar{g}_2(\phi_{\kappa,2})$. -/
theorem hasDerivAt_csG1_mul_csG2_comp_phiBranch2 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 m) (kappa2 2 m)) :
    HasDerivAt (fun x ↦ csG1 2 m (phiBranch2 m x) * csG2 2 m (phiBranch2 m x))
      ((m - 1) * csAuxH 2 m (phiBranch2 m κ) * κ⁻¹) κ := by
  have hφ := phiBranch2_mem_Ioo hm hκ
  have hφ_all : phiBranch2 m κ ∈ Ioo 0 Real.pi := ⟨(barPhi_mem_Ioo_zero_pi hm).1.trans hφ.1, hφ.2⟩
  have hF :=
    (transitionF_pos (d := 2) (by norm_num) (m := m) (by linarith) ⟨hφ_all.1, hφ_all.2.le⟩).ne'
  refine ((hasDerivAt_csG1_mul_csG2 (d := 2) (by norm_num) (by linarith) hφ_all).comp κ
    (hasDerivAt_phiBranch2 hm hκ)).congr_deriv ?_
  field_simp [hF, (deriv_transitionF_two_neg hm hφ).ne]
  rw [transitionF_phiBranch2 hm ⟨hκ.1.le, hκ.2.le⟩, div_eq_mul_inv]

/-- Chain-rule $\kappa$-derivative of $g_1(\eta_\kappa)g_2(\eta_\kappa)$. -/
theorem hasDerivAt_fsG1_mul_fsG2_comp_etaBranch {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) :
    HasDerivAt (fun x ↦ fsG1 d m (etaBranch d m x) * fsG2 d m (etaBranch d m x))
      ((m - 1) * fsAuxH d m (etaBranch d m κ) * κ⁻¹) κ := by
  have hη := etaBranch_lt_neg_one hd hm hκ
  refine ((hasDerivAt_fsG1_mul_fsG2 hd (by linarith) hη).comp κ
    (hasDerivAt_etaBranch hd hm hκ)).congr_deriv ?_
  field_simp [(transitionH_pos hd (m := m) (by linarith) hη.le).ne',
    (deriv_transitionH_pos hd hm hη).ne']
  rw [transitionH_etaBranch hd hm ⟨hκ.1.le, hκ.2⟩, div_eq_mul_inv]

/-- Ordering $\bar{h}(\phi_{\kappa,2}) < \bar{h}(\phi_{\kappa,1})$ on $(\kappa_3, \kappa_2]$. -/
theorem csAuxH_phiBranch2_lt_phiBranch1 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioc (kappa3 m) (kappa2 2 m)) :
    csAuxH 2 m (phiBranch2 m κ) < csAuxH 2 m (phiBranch1 m κ) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  exact strictAntiOn_csAuxH_two hm
    ⟨(phiBranch1_mem_Ioo hm hκ.1).1, (phiBranch1_mem_Ioo hm hκ.1).2.le.trans hb.2.le⟩
    ⟨hb.1.trans_le (phiBranch2_mem_Icc hm ⟨hκ.1.le, hκ.2⟩).1,
      (phiBranch2_mem_Icc hm ⟨hκ.1.le, hκ.2⟩).2⟩
    (phiBranch1_lt_phiBranch2 hm hκ)

/-- Ordering $h(\eta_\kappa) < \bar{h}(\phi_{\kappa,1})$ on $(\kappa_2(2, m), \kappa_1(2, m))$. -/
theorem fsAuxH_etaBranch_lt_csAuxH_phiBranch1 {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 2 m) (kappa1 2 m)) :
    fsAuxH 2 m (etaBranch 2 m κ) < csAuxH 2 m (phiBranch1 m κ) := by
  have hb := barPhi_mem_Ioo_zero_pi hm
  have hk3 := (kappa3_lt_kappa2 hm).trans hκ.1
  have hη := etaBranch_lt_neg_one (d := 2) (by norm_num) hm hκ
  have hφ := (phiBranch1_mem_Ioo hm hk3).2.trans hb.2
  linarith [strictMonoOn_fsAuxH (d := 2) (by norm_num) hm hη.le self_mem_Iic hη,
    strictAntiOn_csAuxH_two hm ⟨(phiBranch1_mem_Ioo hm hk3).1, hφ.le⟩ ⟨Real.pi_pos, le_rfl⟩ hφ,
    csAuxH_pi 2 m]

end Papers.arxiv_2509_23227
