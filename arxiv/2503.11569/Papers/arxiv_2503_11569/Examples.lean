module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2503_11569.DECollocation
public import Papers.arxiv_2503_11569.SECollocation
public import Papers.arxiv_2503_11569.ShamlooSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Examples and Domain-Regularity Analysis (Section 5)

This module formalizes Section 5 of Okayama (`arXiv:2503.11569v3`):

* **Example 5.1 (`ex:1`)**: $u(t) - \int_0^t (t s) u(s)\,\mathrm{d}s -
  \int_0^1 (t s) u(s)\,\mathrm{d}s = \frac{2}{3} t - \frac{1}{3} t^4$ on $[0, 1]$ with exact
  solution $u(t) = t$, proving homogeneous uniqueness (`ex1_injective`), all hypotheses of
  `seSincCollocation_convergence` ($\alpha = 1$, $d = 3.14$) and `deSincCollocation_convergence`
  ($\alpha = 1$, $d = 1.57$, lifted to the Riemann surface `StripClosure 1.57`), and
  non-membership of $u$ in Shamloo et al.'s vanishing space
  $\mathbf{L}_1(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ (`ex1_notMem_lAlpha`).
* **Example 5.2 (`ex:2`)**: $u(t) - \int_0^t s^{t+1/2} u(s)\,\mathrm{d}s -
  \int_0^1 (1 - s)^t u(s)\,\mathrm{d}s = \sqrt{t} - \frac{t^{t+2}}{t+2} -
  \mathrm{B}\left(\frac{3}{2}, t + 1\right)$ on $[0, 1]$ with exact unique continuous solution
  $u(t) = \sqrt{t}$ (`ex2_is_solution`, `ex2_solution_unique`). We also formalize exact
  domain-regularity counterexamples explaining why the text's claimed hypotheses at $d = 3.14$ (SE)
  and $d = 1.11$ (DE) fail (both on `deDomain 0 1 1.11` and for any Riemann-surface lift on
  `StripClosure 1.11`), why $k_2(t, s) = (1 - s)^t$ is discontinuous at $(0, 1)$ on
  $[0, 1] \times [0, 1]$ and fails `IsUniformDEKernelHC d` for any lift on `StripClosure d`,
  and the positive partial repair `ex2_k1_se_isUniformKernelHC` for $k_1$ on
  $\psi^{\mathrm{SE}}(\mathscr{D}_d)$ when $0 < d < \pi / 2$.

## Main declarations

* Example 5.1: `ex1K`, `ex1RHS`, `ex1Sol`, `ex1RHS_icc`, `ex1_isUniformKernelHC`,
  `ex1_isUniformLeftMAlpha`, `ex1_isMemMAlpha`, `ex1_is_solution`, `ex1_injective`,
  `ex1_se_convergence`, `ex1_de_convergence`, `ex1_notMem_lAlpha`.
* Example 5.2: `ex2K₁`, `ex2K₁_def`, `ex2K₂`, `ex2K₂_def`, `ex2RHS`, `ex2Sol`,
  `ex2_is_solution`, `ex2_solution_unique`, `ex2_k2_not_continuousOn_Icc_prod`,
  `ex2_neg_one_add_I_mem_seDomain`, `ex2_k1_se_not_isUniformKernelHC`,
  `ex2_k2_se_not_isUniformKernelHC`, `ex2_k1_de_not_isUniformKernelHC_111`,
  `ex2_k1_strip_not_isUniformDEKernelHC`, `ex2_k2_de_not_isUniformKernelHC`,
  `ex2_k2_strip_not_isUniformDEKernelHC`, `ex2_k1_se_isUniformKernelHC`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 5, Example 5.1 (`\label{ex:1}`, lines 1119–1152): `ex1K`, `ex1RHS`, `ex1Sol`,
  `ex1_is_solution`, `ex1_injective`, `ex1_se_convergence`, `ex1_de_convergence`,
  `ex1_notMem_lAlpha`.
* Section 5, Example 5.2 (`\label{ex:2}`, lines 1159–1190): `ex2K₁`, `ex2K₂`, `ex2RHS`, `ex2Sol`,
  `ex2_is_solution`, `ex2_solution_unique`, and the verified domain/regularity counterexamples.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 5, Example 5.2 (lines 1171–1175):
* Lines 1171–1174 state that the assumptions of `thm:SE-Sinc-collocation` hold with $\alpha = 1/2$,
  $d = 3.14$ and those of `thm:DE-Sinc-collocation` hold with $\alpha = 1/2$, $d = 1.11$, whereas
  `(-1 + I) ∈ seDomain 0 1 3.14` and `ζ = -log(3/2) + (π/3) I ∈ openStrip 1.11` (with
  `Re(deTransform 0 1 ζ) < -1/2`) yield unbounded `ex2K₁` (even for any Riemann-surface lift on
  `StripClosure 1.11`); moreover `ex2K₂` is discontinuous at `(0, 1) ∈ [0, 1] × [0, 1]`, ruling
  out `IsUniformKernelHC` and `IsUniformDEKernelHC` for any `0 < d < π / 2`.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### 1. Example 5.1 (`ex:1`): Smooth Linear Problem on `[0, 1]` -/

/-- Linear test kernel $k_1(z, w) = k_2(z, w) = z w$ on `[0, 1]`. -/
def ex1K (z w : ℂ) : ℂ := z * w

/-- Definitional expansion of `ex1K`. -/
theorem ex1K_def (z w : ℂ) : ex1K z w = z * w := by rfl

@[simp, grind =] theorem ex1K_apply (z w : ℂ) : ex1K z w = z * w := by rfl

/-- Right-hand side $g(z) = \frac{2}{3} z - \frac{1}{3} z^4$ for the linear test equation. -/
noncomputable def ex1RHS (z : ℂ) : ℂ := (2 / 3 : ℂ) * z - (1 / 3 : ℂ) * z ^ 4

/-- Definitional expansion of `ex1RHS`. -/
theorem ex1RHS_def (z : ℂ) : ex1RHS z = (2 / 3 : ℂ) * z - (1 / 3 : ℂ) * z ^ 4 := by rfl

@[simp, grind =] theorem ex1RHS_apply (z : ℂ) :
    ex1RHS z = (2 / 3 : ℂ) * z - (1 / 3 : ℂ) * z ^ 4 := by rfl

/-- Exact solution $u(t) = t$ on `[0, 1]` for the linear test equation. -/
noncomputable def ex1Sol : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun t ↦ (t : ℝ), by fun_prop⟩

/-- Definitional evaluation of `ex1Sol`. -/
theorem ex1Sol_def (t : Set.Icc (0 : ℝ) 1) : ex1Sol t = (t : ℝ) := by rfl

@[simp, grind =] theorem ex1Sol_apply (t : Set.Icc (0 : ℝ) 1) : ex1Sol t = (t : ℝ) := by rfl

/-- Right-hand side `ex1RHS` restricted to `C(Set.Icc 0 1, ℂ)`. -/
noncomputable def ex1RHS_icc : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun t ↦ ex1RHS (t : ℝ), by
  unfold ex1RHS; fun_prop⟩

/-- Definitional evaluation of `ex1RHS_icc`. -/
theorem ex1RHS_icc_def (t : Set.Icc (0 : ℝ) 1) : ex1RHS_icc t = ex1RHS (t : ℝ) := by rfl

@[simp, grind =] theorem ex1RHS_icc_apply (t : Set.Icc (0 : ℝ) 1) :
    ex1RHS_icc t = ex1RHS (t : ℝ) := by rfl

/-- The kernel `ex1K` satisfies `IsUniformKernelHC D ex1K` on every complex domain `D`. -/
theorem ex1_isUniformKernelHC (D : Set ℂ) : IsUniformKernelHC D ex1K := by
  rw [isUniformKernelHC_iff]
  simp only [isMemHC_iff]
  refine ⟨?_, fun z _ ↦ ⟨?_, ?_⟩, fun w _ ↦ ⟨?_, ?_⟩⟩
  · change ContinuousOn (fun p : ℂ × ℂ ↦ p.1 * p.2) (closure D ×ˢ closure D)
    fun_prop
  · change DifferentiableOn ℂ (fun w ↦ z * w) D; fun_prop
  · change ContinuousOn (fun w ↦ z * w) (closure D); fun_prop
  · change DifferentiableOn ℂ (fun z ↦ z * w) D; fun_prop
  · change ContinuousOn (fun z ↦ z * w) (closure D); fun_prop

/-- On any bounded domain `D`, `ex1K` satisfies `IsUniformLeftMAlpha a b 1 D ex1K`. -/
theorem ex1_isUniformLeftMAlpha (a b : ℝ) {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) :
    IsUniformLeftMAlpha a b 1 D ex1K := by
  rw [isUniformLeftMAlpha_iff]
  refine ⟨fun w hw ↦ (ex1_isUniformKernelHC D).isMemHC_left hw, ?_⟩
  rcases eq_empty_or_nonempty (closure D) with hempty | hne
  · refine ⟨0, fun w hw ↦ by simp [hempty] at hw⟩
  obtain ⟨M, hM⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun z : ℂ ↦ z) (closure D))
  refine ⟨max M 0, fun w hw z _ ↦ ?_⟩
  have hwM : ‖w‖ ≤ max M 0 := (hM w hw).trans (le_max_left _ _)
  simp only [ex1K_apply, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · calc ‖z * w - (a : ℂ) * w‖ = ‖(z - a) * w‖ := by ring_nf
      _ = ‖z - a‖ * ‖w‖ := norm_mul _ _
      _ ≤ max M 0 * ‖z - a‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hwM (norm_nonneg _)
  · calc ‖(b : ℂ) * w - z * w‖ = ‖((b : ℂ) - z) * w‖ := by ring_nf
      _ = ‖(b : ℂ) - z‖ * ‖w‖ := norm_mul _ _
      _ ≤ max M 0 * ‖(b : ℂ) - z‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hwM (norm_nonneg _)

/-- On any bounded domain `D`, `ex1RHS` satisfies `IsMemMAlpha a b 1 D ex1RHS`. -/
theorem ex1_isMemMAlpha (a b : ℝ) {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) :
    IsMemMAlpha a b 1 D ex1RHS := by
  rw [isMemMAlpha_iff, isMemHC_iff]
  refine ⟨⟨by unfold ex1RHS; fun_prop, by unfold ex1RHS; fun_prop⟩, ?_⟩
  rcases eq_empty_or_nonempty (closure D) with hempty | hne
  · refine ⟨0, fun z hz ↦ by exfalso; exact Set.notMem_empty z (hempty ▸ subset_closure hz)⟩
  obtain ⟨M, hM⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun z : ℂ ↦ z) (closure D))
  set R : ℝ := max (max M |a|) |b|
  have hR : 0 ≤ R := (abs_nonneg b).trans (le_max_right _ _)
  have haR : ‖(a : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (le_max_right M |a|).trans (le_max_left _ _)
  have hbR : ‖(b : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_right _ _
  set C : ℝ := 2 / 3 + 4 / 3 * R ^ 3
  refine ⟨C, fun z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := ((hM z (subset_closure hz)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hpow : ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖ex1RHS u - ex1RHS v‖ ≤ C * ‖u - v‖ := fun u v hu hv ↦ by
    have hfac : ex1RHS u - ex1RHS v =
        (u - v) * ((2 / 3 : ℂ) - (1 / 3 : ℂ) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)) := by
      unfold ex1RHS; ring
    rw [hfac, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hpoly : ‖u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3‖ ≤ 4 * R ^ 3 := by
      have h1 : ‖u ^ 3‖ ≤ R ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu 3
      have h2 : ‖u ^ 2 * v‖ ≤ R ^ 3 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) hv (norm_nonneg _)
          (pow_nonneg hR 2)).trans_eq (by ring)
      have h3 : ‖u * v ^ 2‖ ≤ R ^ 3 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) hv 2) (pow_nonneg (norm_nonneg _) 2)
          hR).trans_eq (by ring)
      have h4 : ‖v ^ 3‖ ≤ R ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hv 3
      linarith [norm_add_le (u ^ 3 + u ^ 2 * v + u * v ^ 2) (v ^ 3),
        norm_add_le (u ^ 3 + u ^ 2 * v) (u * v ^ 2), norm_add_le (u ^ 3) (u ^ 2 * v)]
    have htri := norm_sub_le (2 / 3 : ℂ)
      ((1 / 3 : ℂ) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3))
    have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_mul, h23, h13] at htri
    dsimp [C]; linarith
  simpa only [Real.rpow_one] using ⟨hpow z a hzR haR, hpow b z hbR hzR⟩

/-- `ex1Sol` is a solution of the linear test Volterra–Fredholm integral equation on `[0, 1]`. -/
theorem ex1_is_solution :
    let hD := isAdmissibleStripImageDomain_seDomain zero_lt_one (by norm_num : (0 : ℝ) < 3.14)
      Real.pi_gt_d2
    IsVFIESolutionIcc 0 1 zero_le_one ex1K ex1K
      ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD)
      ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD)
      ex1RHS_icc ex1Sol := by
  intro hD
  rw [isVFIESolutionIcc_iff_forall]
  intro t
  have hV : (∫ s in (0 : ℝ)..(t : ℝ), ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s)) =
      ((t : ℂ) ^ 4 / 3) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s) = (t : ℂ) * ((s : ℂ) ^ 2) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le t.2.1] at hs; exact ⟨hs.1, hs.2.trans t.2.2⟩
      simp [ex1K_apply, Set.projIcc_of_mem zero_le_one hsIcc]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsq : ∫ s in (0 : ℝ)..(t : ℝ), (s : ℂ) ^ 2 = (t : ℂ) ^ 3 / 3 := by
      have hR : ∫ s in (0 : ℝ)..(t : ℝ), s ^ 2 = (t : ℝ) ^ 3 / 3 := by
        rw [integral_pow]; ring
      have hc := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := (t : ℝ))
        (f := fun s : ℝ ↦ s ^ 2)
      rw [hR] at hc
      simpa using hc
    rw [hsq]; ring
  have hK : (∫ s in (0 : ℝ)..1, ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s)) =
      ((t : ℂ) / 3) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s) = (t : ℂ) * ((s : ℂ) ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp [ex1K_apply, Set.projIcc_of_mem zero_le_one hs]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsq : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 = (1 : ℂ) / 3 := by
      have hR : ∫ s in (0 : ℝ)..1, s ^ 2 = (1 : ℝ) / 3 := by
        rw [integral_pow]; norm_num
      have hc := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun s : ℝ ↦ s ^ 2)
      rw [hR] at hc
      simpa using hc
    rw [hsq]; ring
  rw [ex1Sol_apply, hV, hK, ex1RHS_icc_apply, ex1RHS_apply]; ring

/-- Uniqueness (injectivity of $I - \mathcal{V} - \mathcal{K}$) on `C(Set.Icc 0 1, ℂ)` for
the linear test kernel `ex1K`, proved by solving $Y'(t) = t^2 Y(t)$ via integrating factor
$e^{-t^3 / 3}$ and verifying $2 e^{-1/3} \ne 1$. -/
theorem ex1_injective (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf :
      let hD := isAdmissibleStripImageDomain_seDomain zero_lt_one (by norm_num : (0 : ℝ) < 3.14)
        Real.pi_gt_d2
      f - (volterraOpIcc 0 1 zero_le_one ex1K
          ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD) +
        fredholmOpIcc 0 1 zero_le_one ex1K
          ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD)) f = 0) :
    f = 0 := by
  dsimp only at hf
  let φ : ℝ → ℂ := fun s ↦ (s : ℂ) * f (Set.projIcc 0 1 zero_le_one s)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.mul (f.continuous.comp continuous_projIcc)
  let c : ℂ := ∫ s in (0 : ℝ)..1, φ s
  let Y : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, φ s
  have hf_eq : ∀ t : Set.Icc (0 : ℝ) 1, f t = (t : ℂ) * Y (t : ℝ) := fun t ↦ by
    have h0 := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ g t) hf
    simp only [ContinuousMap.sub_apply, add_apply, ContinuousMap.add_apply,
      ContinuousMap.zero_apply, volterraOpIcc_apply, fredholmOpIcc_apply, ex1K_apply] at h0
    have hv : (∫ s in (0 : ℝ)..(t : ℝ), (t : ℂ) * (s : ℂ) * f (Set.projIcc 0 1 zero_le_one s)) =
        (t : ℂ) * ∫ s in (0 : ℝ)..(t : ℝ), φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [φ]; ring
    have hk : (∫ s in (0 : ℝ)..1, (t : ℂ) * (s : ℂ) * f (Set.projIcc 0 1 zero_le_one s)) =
        (t : ℂ) * c := by
      dsimp [c]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [φ]; ring
    rw [hv, hk] at h0
    dsimp [Y]; linear_combination h0
  have hY_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Y ((t : ℂ) ^ 2 * Y t) t := fun t ht ↦ by
    have hI : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, φ s) (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t)
        (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
    have hY' := hI.const_add c
    have hφ_eq : φ t = (t : ℂ) ^ 2 * Y t := by
      dsimp [φ]; rw [Set.projIcc_of_mem zero_le_one ht, hf_eq ⟨t, ht⟩]; ring
    rwa [hφ_eq] at hY'
  let Z : ℝ → ℂ := fun t ↦ Complex.exp (-((t : ℂ) ^ 3) / 3) * Y t
  have hZ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z 0 t := fun t ht ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 3) / 3) (-((t : ℂ) ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h3 := h1.pow 3
      refine ((h3.neg.div_const (3 : ℂ))).congr_deriv ?_; push_cast; ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 3) / 3))
        (Complex.exp (-((t : ℂ) ^ 3) / 3) * (-((t : ℂ) ^ 2))) t :=
      (Complex.hasDerivAt_exp _).comp t hpow
    refine (hexp.mul (hY_deriv t ht)).congr_deriv ?_; ring
  have hZ_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t = Z 0 := fun t ht ↦ by
    have hint : ∫ x in (0 : ℝ)..t, (0 : ℂ) = Z t - Z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hZ_deriv x (by rw [Set.uIcc_of_le ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩))
        intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hZ1 := hZ_const 1 ⟨zero_le_one, le_rfl⟩
  have hZ0_eq : Z 0 = c := by simp [Z, Y]
  have hZ1_eq : Z 1 = 2 * Complex.exp (-((1 : ℂ) / 3)) * c := by
    simp only [Z, Y, Complex.ofReal_one, one_pow]
    rw [neg_div]
    change Complex.exp (-(1 / 3 : ℂ)) * (c + c) = 2 * Complex.exp (-((1 : ℂ) / 3)) * c
    ring
  have hfac_ne : 2 * Complex.exp (-((1 : ℂ) / 3)) ≠ 1 := by
    intro heq
    have hexp13 : Complex.exp ((1 : ℂ) / 3) = 2 := by
      have hmul := congrArg (fun z : ℂ ↦ z * Complex.exp ((1 : ℂ) / 3)) heq
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hmul
      exact hmul.symm
    have hexp1 : Complex.exp 1 = 8 := by
      calc Complex.exp 1 = Complex.exp (((3 : ℕ) : ℂ) * ((1 : ℂ) / 3)) := by norm_num
        _ = (Complex.exp ((1 : ℂ) / 3)) ^ 3 := Complex.exp_nat_mul _ 3
        _ = 8 := by rw [hexp13]; norm_num
    have hnorm : Real.exp 1 = 8 := by
      have := congrArg (fun z : ℂ ↦ ‖z‖) hexp1
      simpa [← Complex.ofReal_one, Complex.norm_exp, Complex.ofReal_re] using this
    linarith [Real.exp_one_lt_d9]
  have hc0 : c = 0 := by
    have hmul : (2 * Complex.exp (-((1 : ℂ) / 3)) - 1) * c = 0 := by
      have h_eq : 2 * Complex.exp (-((1 : ℂ) / 3)) * c = c := hZ1_eq.symm.trans (hZ1.trans hZ0_eq)
      linear_combination h_eq
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hfac_ne)
  ext t
  have hZt := hZ_const t.1 t.2
  rw [hZ0_eq, hc0] at hZt
  have hYt : Y t.1 = 0 :=
    (mul_eq_zero.mp hZt).resolve_left (Complex.exp_ne_zero _)
  simp [hf_eq t, hYt]

/-- Instantiation of `seSincCollocation_convergence` for `ex1K` and `ex1RHS` (`α = 1`,
`d = 3.14`), recovering `u_icc = ex1Sol` with root-exponential convergence
$O(\sqrt{N} e^{-\sqrt{3.14 \pi N}})$. -/
theorem ex1_se_convergence :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := seStepSize 3.14 1 N
      ∀ hh : 0 < h,
        let A := volterraSEMatrix 0 1 ex1K N h + fredholmSEMatrix 0 1 ex1K N h
        IsUnit (1 - A) ∧
          ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
            (1 - A) *ᵥ c =
                (fun i ↦ ex1RHS_icc (Sinc.genSincNode (Sinc.seReal_mem_Ioo zero_lt_one) N h i)) →
              ‖ex1Sol - vSEApprox zero_lt_one N hh c‖ ≤
                C * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * 3.14 * 1 * N)) := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hD := isAdmissibleStripImageDomain_seDomain zero_lt_one hd0 hdπ
  obtain ⟨u_hc, u_icc, _, _, hu_sol, hu_uniq, N₀, hN₀, C, hC, hconv⟩ :=
    seSincCollocation_convergence zero_lt_one zero_lt_one le_rfl hd0 hdπ
      (ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14))
      (ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14))
      (ex1_isUniformLeftMAlpha 0 1 hD.isBounded)
      (ex1_isUniformLeftMAlpha 0 1 hD.isBounded)
      (ex1_isMemMAlpha 0 1 hD.isBounded)
      ex1_injective
  have hg_eq : restrictClosedDomainToIcc hD (ex1_isMemMAlpha 0 1 hD.isBounded).isMemHC =
      ex1RHS_icc := by ext t; simp
  have hsol_ex1 : IsVFIESolutionIcc 0 1 zero_le_one ex1K ex1K
      ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD)
      ((ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD)
      (restrictClosedDomainToIcc hD (ex1_isMemMAlpha 0 1 hD.isBounded).isMemHC) ex1Sol := by
    rw [hg_eq]; exact ex1_is_solution
  have hu_eq : ex1Sol = u_icc := hu_uniq ex1Sol hsol_ex1
  refine ⟨N₀, hN₀, C, hC, fun N hN hh ↦ ?_⟩
  obtain ⟨hunit, hbd⟩ := hconv N hN hh
  refine ⟨hunit, fun c hc ↦ ?_⟩
  rw [hu_eq]; refine hbd c ?_; refine funext fun i ↦ ?_; rw [congr_fun hc i]; simp

/-- Instantiation of `deSincCollocation_convergence` for `ex1K` and `ex1RHS` (`α = 1`,
`d = 1.57`), lifting along `deProj 0 1 1.57` and recovering `u_icc = ex1Sol` with convergence
$O(e^{-1.57 \pi N / \log(3.14 N)})$. -/
theorem ex1_de_convergence :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 1 < 2 * (1.57 : ℝ) * N₀ / 1 ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := deStepSize 1.57 1 N
      ∀ hh : 0 < h,
        let A := volterraDEMatrix 0 1 ex1K N h + fredholmDEMatrix 0 1 ex1K N h
        IsUnit (1 - A) ∧
          ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
            (1 - A) *ᵥ c =
                (fun i ↦ ex1RHS_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo zero_lt_one) N h i)) →
              ‖ex1Sol - vDEApprox zero_lt_one N hh c‖ ≤
                C * Real.exp (-Real.pi * 1.57 * N / Real.log (2 * 1.57 * N / 1)) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  let k_lift : StripClosure 1.57 → StripClosure 1.57 → ℂ :=
    fun p q ↦ ex1K (deProj 0 1 1.57 p) (deProj 0 1 1.57 q)
  let g_lift : StripClosure 1.57 → ℂ := fun p ↦ ex1RHS (deProj 0 1 1.57 p)
  have hproj_hc := isMemStripHC_deProj zero_lt_one hd0 hdπ
  have hproj_cont := continuous_deProj zero_lt_one hd0 hdπ
  have hk_hc : IsUniformDEKernelHC 1.57 k_lift := by
    refine IsUniformDEKernelHC.mk ?_ (fun p ↦ ?_) (fun q ↦ ?_)
    · change Continuous (fun r : StripClosure 1.57 × StripClosure 1.57 ↦
        deProj 0 1 1.57 r.1 * deProj 0 1 1.57 r.2)
      exact (hproj_cont.comp continuous_fst).mul (hproj_cont.comp continuous_snd)
    · simpa [k_lift, ex1K_apply] using hproj_hc.smul (deProj 0 1 1.57 p)
    · simpa [k_lift, ex1K_apply, mul_comm] using hproj_hc.smul (deProj 0 1 1.57 q)
  have hk_α : IsUniformLeftDEMAlpha 0 1 1 1.57 k_lift := by
    obtain ⟨_, C_p, hC_p⟩ :=
      isMemDEMAlpha_iff.mp (isMemDEMAlpha_deProj zero_lt_one zero_lt_one le_rfl hd0 hdπ)
    let _ : CompactSpace (StripClosure 1.57) := compactSpace_stripClosure hd0
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hproj_cont.continuousOn
    refine IsUniformLeftDEMAlpha.mk (fun q ↦ hk_hc.isMemStripHC_left q)
      ⟨max C_p 0 * max M 0, fun q ζ hζ ↦ ?_⟩
    have hζc := Quadrature.openStrip_subset_closedStrip 1.57 hζ
    have hMq : ‖deProj 0 1 1.57 q‖ ≤ max M 0 := (hM q trivial).trans (le_max_left M 0)
    have hCp_nn : 0 ≤ max C_p 0 := le_max_right C_p 0
    have hL : ‖stripEval (deProj 0 1 1.57) ζ - deProj 0 1 1.57 .left‖ ≤
        max C_p 0 * ‖Sinc.deTransform 0 1 ζ - (0 : ℝ)‖ ^ (1 : ℝ) :=
      (hC_p ζ hζ).1.trans (mul_le_mul_of_nonneg_right (le_max_left C_p 0)
        (Real.rpow_nonneg (norm_nonneg _) 1))
    have hR : ‖deProj 0 1 1.57 .right - stripEval (deProj 0 1 1.57) ζ‖ ≤
        max C_p 0 * ‖((1 : ℝ) : ℂ) - Sinc.deTransform 0 1 ζ‖ ^ (1 : ℝ) :=
      (hC_p ζ hζ).2.trans (mul_le_mul_of_nonneg_right (le_max_left C_p 0)
        (Real.rpow_nonneg (norm_nonneg _) 1))
    simp only [k_lift, ex1K_apply, stripEval_of_mem _ hζc]
    constructor
    · calc ‖deProj 0 1 1.57 (.pt ⟨ζ, hζc⟩) * deProj 0 1 1.57 q -
              deProj 0 1 1.57 .left * deProj 0 1 1.57 q‖
          = ‖stripEval (deProj 0 1 1.57) ζ - deProj 0 1 1.57 .left‖ * ‖deProj 0 1 1.57 q‖ := by
              rw [stripEval_of_mem _ hζc, ← sub_mul, norm_mul]
        _ ≤ (max C_p 0 * ‖Sinc.deTransform 0 1 ζ - (0 : ℝ)‖ ^ (1 : ℝ)) * max M 0 :=
            mul_le_mul hL hMq (norm_nonneg _) (by positivity)
        _ = (max C_p 0 * max M 0) * ‖Sinc.deTransform 0 1 ζ - (0 : ℝ)‖ ^ (1 : ℝ) := by ring
    · calc ‖deProj 0 1 1.57 .right * deProj 0 1 1.57 q -
              deProj 0 1 1.57 (.pt ⟨ζ, hζc⟩) * deProj 0 1 1.57 q‖
          = ‖deProj 0 1 1.57 .right - stripEval (deProj 0 1 1.57) ζ‖ * ‖deProj 0 1 1.57 q‖ := by
              rw [stripEval_of_mem _ hζc, ← sub_mul, norm_mul]
        _ ≤ (max C_p 0 * ‖((1 : ℝ) : ℂ) - Sinc.deTransform 0 1 ζ‖ ^ (1 : ℝ)) * max M 0 :=
            mul_le_mul hR hMq (norm_nonneg _) (by positivity)
        _ = (max C_p 0 * max M 0) * ‖((1 : ℝ) : ℂ) - Sinc.deTransform 0 1 ζ‖ ^ (1 : ℝ) := by ring
  have hg_α : IsMemDEMAlpha 0 1 1 1.57 g_lift := by
    have hp := isMemDEMAlpha_deProj (a := (0 : ℝ)) (b := 1) (α := 1) zero_lt_one zero_lt_one le_rfl
      hd0 hdπ
    have hp2 := hp.mul hd0 hp
    have hp4 := hp2.mul hd0 hp2
    have hsub := (hp.smul (2 / 3 : ℂ)).sub (hp4.smul (1 / 3 : ℂ))
    have hfun : (fun p ↦ (2 / 3 : ℂ) * deProj 0 1 1.57 p) -
        (fun p ↦ (1 / 3 : ℂ) * (deProj 0 1 1.57 p * deProj 0 1 1.57 p *
          (deProj 0 1 1.57 p * deProj 0 1 1.57 p))) = g_lift := by
      ext p; simp only [Pi.sub_apply, g_lift, ex1RHS_apply]; ring
    rwa [hfun] at hsub
  have hk_eq : ∀ t s : Set.Icc (0 : ℝ) 1,
      restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift (t : ℝ) (s : ℝ) =
        ex1K (t : ℝ) (s : ℝ) := fun t s ↦ by
    rw [restrictDEKernel_eq]; simp [k_lift]
  have hD := isAdmissibleStripImageDomain_seDomain zero_lt_one (by norm_num : (0 : ℝ) < 3.14)
    Real.pi_gt_d2
  have hk_icc : ContinuousOn (Function.uncurry ex1K)
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    (ex1_isUniformKernelHC (Sinc.seDomain 0 1 3.14)).continuousOn_Icc_prod hD
  have hinj_lift : ∀ f : C(Set.Icc (0 : ℝ) 1, ℂ),
      f - (volterraOpIcc 0 1 zero_le_one (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
              (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le) +
            fredholmOpIcc 0 1 zero_le_one (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
              (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le)) f = 0 → f = 0 := by
    intro f hf
    apply ex1_injective f
    convert hf using 2
    ext t
    simp only [add_apply, ContinuousMap.add_apply]
    have hV : volterraOpIcc 0 1 zero_le_one ex1K hk_icc f t =
        volterraOpIcc 0 1 zero_le_one (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
          (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le) f t := by
      rw [volterraOpIcc_apply, volterraOpIcc_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [hk_eq t ⟨s, hs.1, hs.2.trans t.2.2⟩]
    have hK : fredholmOpIcc 0 1 zero_le_one ex1K hk_icc f t =
        fredholmOpIcc 0 1 zero_le_one (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
          (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le) f t := by
      rw [fredholmOpIcc_apply, fredholmOpIcc_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [hk_eq t ⟨s, hs⟩]
    rw [hV, hK]
  obtain ⟨u_icc, _, ⟨_, hu_uniq⟩, _, _, N₀, hN₀, hN₀_log, C, hC, hconv⟩ :=
    deSincCollocation_convergence zero_lt_one zero_lt_one le_rfl hd0 hdπ
      hk_hc hk_hc hk_α hk_α hg_α hinj_lift
  have hg_eq : restrictStripToIcc zero_lt_one hd0.le hg_α.isMemStripHC.continuous = ex1RHS_icc := by
    ext t; simp [g_lift]
  have hsol_ex1 : IsVFIESolutionIcc 0 1 zero_le_one
      (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
      (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift)
      (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le)
      (hk_hc.continuousOn_restrictDEKernel zero_lt_one hd0.le)
      (restrictStripToIcc zero_lt_one hd0.le hg_α.isMemStripHC.continuous) ex1Sol := by
    rw [hg_eq, isVFIESolutionIcc_iff_forall]
    intro t
    have hex := (isVFIESolutionIcc_iff_forall.mp ex1_is_solution) t
    have hV : (∫ s in (0 : ℝ)..(t : ℝ),
          restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift (t : ℝ) s *
            ex1Sol (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [hk_eq t ⟨s, hs.1, hs.2.trans t.2.2⟩]
    have hK : (∫ s in (0 : ℝ)..1,
          restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift (t : ℝ) s *
            ex1Sol (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0 : ℝ)..1, ex1K (t : ℝ) s * ex1Sol (Set.projIcc 0 1 zero_le_one s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [hk_eq t ⟨s, hs⟩]
    rwa [hV, hK]
  have hu_eq : ex1Sol = u_icc := hu_uniq ex1Sol hsol_ex1
  refine ⟨N₀, hN₀, hN₀_log, C, hC, fun N hN hh ↦ ?_⟩
  obtain ⟨hunit, hbd⟩ := hconv N hN hh
  have hmat_eq :
      volterraDEMatrix 0 1 (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift) N
          (deStepSize 1.57 1 N) +
        fredholmDEMatrix 0 1 (restrictDEKernel 0 1 1.57 zero_lt_one hd0.le k_lift) N
          (deStepSize 1.57 1 N) =
      volterraDEMatrix 0 1 ex1K N (deStepSize 1.57 1 N) +
        fredholmDEMatrix 0 1 ex1K N (deStepSize 1.57 1 N) := by
    ext i j
    simp only [Matrix.add_apply, volterraDEMatrix_apply, fredholmDEMatrix_apply]
    have hi := Sinc.deReal_mem_Ioo zero_lt_one ((i : ℤ) * deStepSize 1.57 1 N)
    have hj := Sinc.deReal_mem_Ioo zero_lt_one ((j : ℤ) * deStepSize 1.57 1 N)
    rw [hk_eq ⟨_, hi.1.le, hi.2.le⟩ ⟨_, hj.1.le, hj.2.le⟩]
  rw [hmat_eq] at hunit
  refine ⟨hunit, fun c hc ↦ ?_⟩
  rw [hu_eq]; refine hbd c ?_
  rw [hmat_eq, hc]
  ext i; simp [hg_eq]

/-- Non-vanishing obstruction to Shamloo et al.'s $\mathbf{L}_1$ regularity for `ex1Sol`:
the solution $u(z) = z$ does not vanish at $z = 1$, hence
$u \notin \mathbf{L}_1(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ for any $0 < d \le \pi / 2$. -/
theorem ex1_notMem_lAlpha {d : ℝ} : ¬ IsMemLAlpha 0 1 1 d (fun z : ℂ ↦ z) := by
  intro hL
  have h1 := (hL.eq_zero_endpoints (u := ex1Sol) zero_lt_one fun t _ ↦ by rfl).2
  simp at h1

/-! ### 2. Example 5.2 (`ex:2`): Endpoint-Singular Equation, Exact Solution & Domain Errata -/

/-- Endpoint-singular Volterra kernel $k_1(z, w) = w^{z + 1/2}$. -/
noncomputable def ex2K₁ (z w : ℂ) : ℂ := w ^ (z + (1 / 2 : ℂ))

/-- Definitional expansion of `ex2K₁`. -/
theorem ex2K₁_def (z w : ℂ) : ex2K₁ z w = w ^ (z + (1 / 2 : ℂ)) := by rfl

@[simp, grind =] theorem ex2K₁_apply (z w : ℂ) : ex2K₁ z w = w ^ (z + (1 / 2 : ℂ)) := by rfl

/-- Endpoint-singular Fredholm kernel $k_2(z, w) = (1 - w)^z$. -/
noncomputable def ex2K₂ (z w : ℂ) : ℂ := (1 - w) ^ z

/-- Definitional expansion of `ex2K₂`. -/
theorem ex2K₂_def (z w : ℂ) : ex2K₂ z w = (1 - w) ^ z := by rfl

@[simp, grind =] theorem ex2K₂_apply (z w : ℂ) : ex2K₂ z w = (1 - w) ^ z := by rfl

/-- Right-hand side $g(z) = z^{1/2} - \frac{z^{z+2}}{z+2} - \mathrm{B}\left(\frac{3}{2},
z + 1\right)$ for the endpoint-singular integral equation. -/
noncomputable def ex2RHS (z : ℂ) : ℂ :=
  z ^ ((1 / 2 : ℝ) : ℂ) - z ^ (z + 2) / (z + 2) - Complex.betaIntegral (3 / 2) (z + 1)

/-- Definitional expansion of `ex2RHS`. -/
theorem ex2RHS_def (z : ℂ) :
    ex2RHS z = z ^ ((1 / 2 : ℝ) : ℂ) - z ^ (z + 2) / (z + 2) -
      Complex.betaIntegral (3 / 2) (z + 1) := by rfl

@[simp, grind =] theorem ex2RHS_apply (z : ℂ) :
    ex2RHS z = z ^ ((1 / 2 : ℝ) : ℂ) - z ^ (z + 2) / (z + 2) -
      Complex.betaIntegral (3 / 2) (z + 1) := by rfl

/-- Exact solution $u(t) = \sqrt{t}$ on `[0, 1]` for the endpoint-singular integral equation. -/
noncomputable def ex2Sol : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun t ↦ (Real.sqrt (t : ℝ) : ℂ), by fun_prop⟩

/-- Definitional evaluation of `ex2Sol`. -/
theorem ex2Sol_def (t : Set.Icc (0 : ℝ) 1) : ex2Sol t = (Real.sqrt (t : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem ex2Sol_apply (t : Set.Icc (0 : ℝ) 1) :
    ex2Sol t = (Real.sqrt (t : ℝ) : ℂ) := by rfl

/-- `ex2Sol` ($u(t) = \sqrt{t}$) satisfies the endpoint-singular Volterra–Fredholm integral
equation (`ex2K₁`, `ex2K₂`, `ex2RHS`) pointwise at every $t \in [0, 1]$. -/
theorem ex2_is_solution (t : Set.Icc (0 : ℝ) 1) :
    ex2Sol t -
        (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * ex2Sol (Set.projIcc 0 1 zero_le_one s)) -
        (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * ex2Sol (Set.projIcc 0 1 zero_le_one s)) =
      ex2RHS (t : ℝ) := by
  have hsqrt_cpow : ∀ s : ℝ, 0 ≤ s → (Real.sqrt s : ℂ) = (s : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    intro s hs
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  have hV : (∫ s in (0 : ℝ)..(t : ℝ),
        ex2K₁ (t : ℝ) s * ex2Sol (Set.projIcc 0 1 zero_le_one s)) =
      ((t : ℝ) : ℂ) ^ ((t : ℂ) + 2) / ((t : ℂ) + 2) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        ex2K₁ (t : ℝ) s * ex2Sol (Set.projIcc 0 1 zero_le_one s) =
          (s : ℂ) ^ ((t : ℂ) + 1) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le t.2.1] at hs; exact ⟨hs.1, hs.2.trans t.2.2⟩
      rw [Set.projIcc_of_mem zero_le_one hsIcc, ex2K₁_apply, ex2Sol_apply,
        hsqrt_cpow s hsIcc.1]
      rcases eq_or_lt_of_le hsIcc.1 with rfl | hs0
      · have hne2 : ((t : ℂ) + 1) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith [t.2.1]
        simp [hne2]
      · rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs0.ne')]
        congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hre : -1 < ((t : ℂ) + 1).re := by simp; linarith [t.2.1]
    have hint := integral_cpow (a := (0 : ℝ)) (b := (t : ℝ)) (Or.inl hre)
    have hne : ((t : ℂ) + 1 + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [t.2.1]
    rw [hint, Complex.ofReal_zero, Complex.zero_cpow hne, sub_zero]
    rw [show ((t : ℂ) + 1 + 1) = (t : ℂ) + 2 by ring]
  have hK : (∫ s in (0 : ℝ)..1,
        ex2K₂ (t : ℝ) s * ex2Sol (Set.projIcc 0 1 zero_le_one s)) =
      Complex.betaIntegral (3 / 2) ((t : ℂ) + 1) := by
    rw [Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [Set.projIcc_of_mem zero_le_one hs, ex2K₂_apply, ex2Sol_apply, hsqrt_cpow s hs.1]
    have h1 : (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((t : ℂ) + 1) - 1 = (t : ℂ) := by ring
    rw [h1, h2, mul_comm]
  rw [ex2Sol_apply, hsqrt_cpow t.1 t.2.1, hV, hK, ex2RHS_apply]

/-- Uniqueness of continuous solutions in `C(Set.Icc 0 1, ℂ)` for the endpoint-singular
equation (`ex2K₁`, `ex2K₂`, `ex2RHS`): any two solutions agree on `[0, 1]`. -/
theorem ex2_solution_unique {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℂ)}
    (hu₁ : ∀ t : Set.Icc (0 : ℝ) 1,
      u₁ t - (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * u₁ (Set.projIcc 0 1 zero_le_one s)) -
        (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * u₁ (Set.projIcc 0 1 zero_le_one s)) = ex2RHS (t : ℝ))
    (hu₂ : ∀ t : Set.Icc (0 : ℝ) 1,
      u₂ t - (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * u₂ (Set.projIcc 0 1 zero_le_one s)) -
        (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * u₂ (Set.projIcc 0 1 zero_le_one s)) =
          ex2RHS (t : ℝ)) :
    u₁ = u₂ := by
  let f : C(Set.Icc (0 : ℝ) 1, ℂ) := u₁ - u₂
  suffices hf0 : f = 0 from sub_eq_zero.mp hf0
  have hk1_int : ∀ (t : Set.Icc (0 : ℝ) 1) (w : C(Set.Icc (0 : ℝ) 1, ℂ)),
      ContinuousOn (fun s : ℝ ↦ ex2K₁ (t : ℝ) s * w (Set.projIcc 0 1 zero_le_one s))
        (Set.Icc 0 1) := by
    intro t w
    refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun s hs ↦ ?_)
      (w.continuous.comp
        (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).continuousOn
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [hs.1]))
      (by simp; linarith [t.2.1])).comp Complex.continuous_ofReal.continuousAt
  have hk2_int : ∀ (t : Set.Icc (0 : ℝ) 1) (w : C(Set.Icc (0 : ℝ) 1, ℂ)),
      ContinuousOn (fun s : ℝ ↦ ex2K₂ (t : ℝ) s * w (Set.projIcc 0 1 zero_le_one s))
        (Set.Icc 0 1) := by
    intro t w
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · have heq : (fun s : ℝ ↦ ex2K₂ (t : ℝ) s * w (Set.projIcc 0 1 zero_le_one s)) =
          fun s : ℝ ↦ w (Set.projIcc 0 1 zero_le_one s) := by
        ext s; simp [ex2K₂_apply, ← ht0]
      rw [heq]
      exact (w.continuous.comp
        (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).continuousOn
    · refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun s hs ↦ ?_)
        (w.continuous.comp
          (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).continuousOn
      exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith [hs.2]))
        (by simpa)).comp (by fun_prop)
  have hf_hom : ∀ t : Set.Icc (0 : ℝ) 1,
      f t = (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)) +
        (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)) := fun t ↦ by
    have hsub := congrArg₂ (· - ·) (hu₁ t) (hu₂ t)
    rw [sub_self] at hsub
    have hV : (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * u₁ (Set.projIcc 0 1 zero_le_one s)) -
        (∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * u₂ (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s) := by
      have hi1 := ((hk1_int t u₁).mono (Set.uIcc_of_le t.2.1 ▸
        Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable (μ := MeasureTheory.volume)
      have hi2 := ((hk1_int t u₂).mono (Set.uIcc_of_le t.2.1 ▸
        Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable (μ := MeasureTheory.volume)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp [f, mul_sub]
    have hK : (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * u₁ (Set.projIcc 0 1 zero_le_one s)) -
        (∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * u₂ (Set.projIcc 0 1 zero_le_one s)) =
        ∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s) := by
      have hi1 := ((hk2_int t u₁).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        (μ := MeasureTheory.volume)
      have hi2 := ((hk2_int t u₂).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        (μ := MeasureTheory.volume)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp [f, mul_sub]
    have hdiff : f t = u₁ t - u₂ t := rfl
    linear_combination hsub + hV + hK + hdiff
  have hle_pos : ∀ t : Set.Icc (0 : ℝ) 1, 0 < (t : ℝ) → ‖f‖ > 0 → ‖f t‖ < ‖f‖ := by
    intro t htpos hfpos
    have ht1 : t.1 ≤ 1 := t.2.2
    have hbdV : ‖∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)‖ ≤
        ‖f‖ * (t.1 ^ (t.1 + 3 / 2) / (t.1 + 3 / 2)) := by
      have hint : ∫ s in (0 : ℝ)..(t : ℝ), ‖f‖ * (s ^ (t.1 + 1 / 2)) =
          ‖f‖ * (t.1 ^ (t.1 + 3 / 2) / (t.1 + 3 / 2)) := by
        rw [intervalIntegral.integral_const_mul]
        have hr := integral_rpow (a := (0 : ℝ)) (b := t.1)
          (Or.inl (by linarith [htpos] : (-1 : ℝ) < t.1 + 1 / 2))
        rw [Real.zero_rpow (by linarith [htpos]), sub_zero] at hr
        rw [hr, show t.1 + 1 / 2 + 1 = t.1 + 3 / 2 by ring]
      rw [← hint]
      have hi1 := (((hk1_int t f).norm).mono (Set.uIcc_of_le t.2.1 ▸
        Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable (μ := MeasureTheory.volume)
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ ‖f‖ * (s ^ (t.1 + 1 / 2)))
          MeasureTheory.volume 0 t.1 := by
        refine (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
            Or.inr (by linarith [htpos]))).intervalIntegrable_of_Icc t.2.1
      refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
        (intervalIntegral.integral_mono_on t.2.1 hi1 hi2 fun s hs ↦ ?_)
      rw [norm_mul, ex2K₁_apply]
      have hnc : ‖((s : ℝ) : ℂ) ^ ((t.1 : ℂ) + 1 / 2)‖ = s ^ (t.1 + 1 / 2) := by
        have hne : ((t.1 : ℂ) + 1 / 2) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [Complex.ofReal_zero, Complex.zero_cpow hne, norm_zero, Real.zero_rpow (by linarith)]
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos hs0]; simp
      rw [hnc, mul_comm]; exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm f _) (Real.rpow_nonneg hs.1 _)
    have hbdK : ‖∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)‖ ≤
        ‖f‖ * (1 / (t.1 + 1)) := by
      have hint : ∫ s in (0 : ℝ)..1, ‖f‖ * ((1 - s) ^ t.1) = ‖f‖ * (1 / (t.1 + 1)) := by
        rw [intervalIntegral.integral_const_mul]
        have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ t.1) (1 : ℝ)
          (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero, sub_self] at hc
        have hr := integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ))
          (Or.inl (by linarith [htpos] : (-1 : ℝ) < t.1))
        rw [Real.one_rpow, Real.zero_rpow (by linarith [htpos]), sub_zero] at hr
        rw [hc, hr]
      rw [← hint]
      have hi1 := (((hk2_int t f).norm).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable (μ := MeasureTheory.volume)
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ ‖f‖ * ((1 - s) ^ t.1))
          MeasureTheory.volume 0 1 := by
        refine (ContinuousOn.mul continuousOn_const
          ((continuous_const.sub continuous_id).continuousOn.rpow_const fun s _ ↦
            Or.inr htpos.le)).intervalIntegrable_of_Icc zero_le_one
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun s hs ↦ ?_)
      rw [norm_mul, ex2K₂_apply]
      have hnc : ‖(1 - (s : ℂ)) ^ (t.1 : ℂ)‖ = (1 - s) ^ t.1 := by
        rcases eq_or_lt_of_le hs.2 with h1s | h1s
        · subst h1s; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr htpos.ne'),
            Real.zero_rpow htpos.ne']
        · have h1s' : (0 : ℝ) < 1 - s := sub_pos.mpr h1s
          simpa [Complex.ofReal_sub] using Complex.norm_cpow_eq_rpow_re_of_pos h1s' (t.1 : ℂ)
      rw [hnc, mul_comm]; exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm f _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    have hrpow : t.1 ^ (t.1 + 3 / 2) ≤ t.1 := by
      calc t.1 ^ (t.1 + 3 / 2) ≤ t.1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by linarith)
        _ = t.1 := Real.rpow_one t.1
    have hcoeff : t.1 ^ (t.1 + 3 / 2) / (t.1 + 3 / 2) + 1 / (t.1 + 1) < 1 := by
      have h1 : t.1 ^ (t.1 + 3 / 2) / (t.1 + 3 / 2) ≤ t.1 / (t.1 + 3 / 2) :=
        div_le_div_of_nonneg_right hrpow (by linarith)
      have h2 : t.1 / (t.1 + 3 / 2) + 1 / (t.1 + 1) < 1 := by
        rw [div_add_div _ _ (by linarith) (by linarith), div_lt_one (by positivity)]
        nlinarith
      linarith
    calc ‖f t‖ ≤ ‖∫ s in (0 : ℝ)..(t : ℝ), ex2K₁ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)‖ +
          ‖∫ s in (0 : ℝ)..1, ex2K₂ (t : ℝ) s * f (Set.projIcc 0 1 zero_le_one s)‖ := by
          rw [hf_hom t]; exact norm_add_le _ _
      _ ≤ ‖f‖ * (t.1 ^ (t.1 + 3 / 2) / (t.1 + 3 / 2) + 1 / (t.1 + 1)) := by linarith
      _ < ‖f‖ * 1 := mul_lt_mul_of_pos_left hcoeff hfpos
      _ = ‖f‖ := mul_one _
  by_contra hfne
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hfne
  have hf0_lt : ‖f ⟨0, le_rfl, zero_le_one⟩‖ < ‖f‖ := by
    have h0_eq : f ⟨0, le_rfl, zero_le_one⟩ =
        ∫ s in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one s) := by
      have hh := hf_hom ⟨0, le_rfl, zero_le_one⟩
      simp only [intervalIntegral.integral_same, zero_add] at hh
      rw [hh]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [ex2K₂_apply]
    have hgap_pos : 0 < ∫ s in (0 : ℝ)..1, (‖f‖ - ‖f (Set.projIcc 0 1 zero_le_one s)‖) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_const.sub (continuous_norm.comp
          (f.continuous.comp continuous_projIcc))).continuousOn.intervalIntegrable_of_Icc
          zero_le_one)
        (fun s hs ↦ ?_) zero_lt_one
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩]
      exact sub_pos.mpr (hle_pos ⟨s, hs.1.le, hs.2.le⟩ hs.1 hfpos)
    have hdiff : ∫ s in (0 : ℝ)..1, (‖f‖ - ‖f (Set.projIcc 0 1 zero_le_one s)‖) =
        ‖f‖ - ∫ s in (0 : ℝ)..1, ‖f (Set.projIcc 0 1 zero_le_one s)‖ := by
      have hi_f : IntervalIntegrable (fun s : ℝ ↦ ‖f (Set.projIcc 0 1 zero_le_one s)‖)
          MeasureTheory.volume 0 1 :=
        ((continuous_norm.comp
          (f.continuous.comp continuous_projIcc)).continuousOn.intervalIntegrable_of_Icc
            zero_le_one)
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi_f]
      simp
    have hbd0 : ‖f ⟨0, le_rfl, zero_le_one⟩‖ ≤
        ∫ s in (0 : ℝ)..1, ‖f (Set.projIcc 0 1 zero_le_one s)‖ := by
      rw [h0_eq]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    linarith
  have hlt_all : ∀ t : Set.Icc (0 : ℝ) 1, ‖f t‖ < ‖f‖ := fun t ↦ by
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · have hsub : t = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext ht0.symm
      rwa [hsub]
    · exact hle_pos t ht0 hfpos
  obtain ⟨t_max, -, ht_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  have hnorm_le : ‖f‖ ≤ ‖f t_max‖ :=
    ContinuousMap.norm_le f (norm_nonneg _) |>.mpr fun t ↦ isMaxOn_iff.mp ht_max t (Set.mem_univ t)
  exact (hlt_all t_max).not_ge hnorm_le

/-- The Fredholm kernel $k_2(z, w) = (1 - w)^z$ fails joint continuity on
$[0, 1] \times [0, 1]$ at $(0, 1)$: approaching along $(0, 1 - 1/(n+2))$ gives limit $1$,
whereas approaching along $(1/(n+2), 1)$ gives limit $0$. -/
theorem ex2_k2_not_continuousOn_Icc_prod :
    ¬ ContinuousOn (Function.uncurry ex2K₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) := by
  intro hc
  have h01 : ((0 : ℂ), (1 : ℂ)) ∈
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
  let seq₁ : ℕ → ℂ × ℂ := fun n ↦ ((0 : ℂ), ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ))
  let seq₂ : ℕ → ℂ × ℂ := fun n ↦ (((1 / ((n : ℝ) + 2) : ℝ) : ℂ), (1 : ℂ))
  have hmem₁ : ∀ n : ℕ, seq₁ n ∈
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    fun n ↦ ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
      ⟨1 - 1 / ((n : ℝ) + 2), ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),
        sub_le_self _ (by positivity)⟩, rfl⟩⟩
  have hmem₂ : ∀ n : ℕ, seq₂ n ∈
      ((((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    fun n ↦ ⟨⟨1 / ((n : ℝ) + 2), ⟨by positivity,
      div_le_one_of_le₀ (by linarith) (by positivity)⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim₁_in : Tendsto seq₁ atTop (𝓝 ((0 : ℂ), (1 : ℂ))) := by
    refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp hsub
  have hlim₂_in : Tendsto seq₂ atTop (𝓝 ((0 : ℂ), (1 : ℂ))) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact (Complex.continuous_ofReal.tendsto 0).comp hinv_tend
  have hlim₁ := (hc ((0 : ℂ), (1 : ℂ)) h01).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim₁_in, Eventually.of_forall hmem₁⟩)
  have hlim₂ := (hc ((0 : ℂ), (1 : ℂ)) h01).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim₂_in, Eventually.of_forall hmem₂⟩)
  have hval₁ : ∀ n : ℕ, Function.uncurry ex2K₂ (seq₁ n) = 1 := fun n ↦ by
    simp only [seq₁, Function.uncurry_apply_pair, ex2K₂_apply, Complex.ofReal_sub,
      Complex.ofReal_one, sub_sub_cancel, Complex.cpow_zero]
  have hval₂ : ∀ n : ℕ, Function.uncurry ex2K₂ (seq₂ n) = 0 := fun n ↦ by
    simp only [seq₂, Function.uncurry_apply_pair, ex2K₂_apply, sub_self]
    exact Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by positivity))
  simp only [Function.comp_def, hval₁] at hlim₁
  simp only [Function.comp_def, hval₂] at hlim₂
  have h1 : Function.uncurry ex2K₂ ((0 : ℂ), (1 : ℂ)) = 1 :=
    tendsto_nhds_unique hlim₁ tendsto_const_nhds
  have h2 : Function.uncurry ex2K₂ ((0 : ℂ), (1 : ℂ)) = 0 :=
    tendsto_nhds_unique hlim₂ tendsto_const_nhds
  exact one_ne_zero (h1.symm.trans h2)

/-- The point `-1 + I` lies in `Sinc.seDomain 0 1 3.14` (because $3.14 > \pi / 2$). -/
theorem ex2_neg_one_add_I_mem_seDomain : ((-1 + Complex.I : ℂ)) ∈ Sinc.seDomain 0 1 3.14 := by
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rw [Sinc.mem_seDomain_iff zero_lt_one hd0 hdπ]
  set z : ℂ := -1 + Complex.I
  set w : ℂ := (z - 0) / ((1 : ℂ) - z)
  have hza : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this
  have hzb : z ≠ 1 := by intro h; have := congrArg Complex.re h; simp [z] at this; norm_num at this
  have hw_eq : w = (-3 / 5 : ℝ) + (1 / 5 : ℝ) * Complex.I := by
    dsimp [w, z]; simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hden : (1 : ℂ) - (-1 + Complex.I) ≠ 0 := sub_ne_zero.mpr (by simpa [z] using hzb.symm)
    rw [div_eq_iff hden]; ring_nf; simp [Complex.I_sq]; ring
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hw_eq]))
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hw_norm_sq : ‖w‖ ^ 2 = 2 / 5 := by
    have hns : Complex.normSq w = 2 / 5 := by
      rw [hw_eq, Complex.normSq_apply]; norm_num
    rw [← Complex.normSq_eq_norm_sq, hns]
  have hw_norm : ‖w‖ = Real.sqrt (2 / 5) := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
  have hcos_arg : Real.cos |Complex.arg w| = -3 / (5 * Real.sqrt (2 / 5)) := by
    rw [Real.cos_abs, Complex.cos_arg hw0, hw_norm, hw_eq]; simp; ring
  have hcos_gt : -96 / 100 < Real.cos |Complex.arg w| := by
    rw [hcos_arg]
    have hsqrt_pos : 0 < Real.sqrt (2 / 5) := Real.sqrt_pos.mpr (by norm_num)
    have hsq : 9 / 10 < (96 / 100 : ℝ) ^ 2 := by norm_num
    have hrt : 3 / (5 * Real.sqrt (2 / 5)) < 96 / 100 := by
      have h1 : Real.sqrt (9 / 10) < 96 / 100 := (Real.sqrt_lt' (by norm_num)).mpr hsq
      have h2 : (3 / (5 * Real.sqrt (2 / 5))) ^ 2 = 9 / 10 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h3 : 3 / (5 * Real.sqrt (2 / 5)) = Real.sqrt (9 / 10) :=
        calc 3 / (5 * Real.sqrt (2 / 5)) = Real.sqrt ((3 / (5 * Real.sqrt (2 / 5))) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt (9 / 10) := by rw [h2]
      linarith
    rw [show (-3 : ℝ) / (5 * Real.sqrt (2 / 5)) = -(3 / (5 * Real.sqrt (2 / 5))) by ring,
      show (-96 : ℝ) / 100 = -(96 / 100) by ring]
    exact neg_lt_neg hrt
  have hcos_314 : Real.cos 3.14 < -96 / 100 := by
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hcos_sub := Real.cos_pi_sub 3.14
    have h1 : 1 - (Real.pi - 3.14) ^ 2 / 2 ≤ Real.cos (Real.pi - 3.14) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq : (Real.pi - 3.14) ^ 2 < 0.002 ^ 2 := by
      have h0 : 0 ≤ Real.pi - 3.14 := by linarith
      exact pow_lt_pow_left₀ (by linarith) h0 two_ne_zero
    linarith
  have harg_lt : |Complex.arg w| < 3.14 := by
    by_contra! hge
    have hmono := Real.antitoneOn_cos ⟨hd0.le, hdπ.le⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hge
    linarith
  exact ⟨by simpa [z] using hza, by simpa [z] using hzb, by simpa [w, z] using hslit,
    by simpa [w, z] using harg_lt⟩

/-- Refutation of `IsUniformKernelHC (Sinc.seDomain 0 1 3.14) ex2K₁` on the SE domain. -/
theorem ex2_k1_se_not_isUniformKernelHC : ¬ IsUniformKernelHC (Sinc.seDomain 0 1 3.14) ex2K₁ := by
  intro hk
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  obtain ⟨K, _, hK⟩ := hk.exists_norm_le (Sinc.isBounded_seDomain zero_lt_one hd0 hdπ)
  have hcl : ∀ x ∈ Set.Icc (0 : ℝ) 1, (x : ℂ) ∈ closure (Sinc.seDomain 0 1 3.14) := fun x hx ↦
    (isAdmissibleStripImageDomain_seDomain zero_lt_one hd0 hdπ).mem_closure_of_mem_Icc hx
  set n : ℕ := Nat.ceil (K ^ 2) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hw_mem : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 _) (by positivity)⟩
  have hbd := hK (-1 + Complex.I) (subset_closure ex2_neg_one_add_I_mem_seDomain)
    ((1 / (n : ℝ) : ℝ) : ℂ) (hcl _ hw_mem)
  have hval : ‖ex2K₁ (-1 + Complex.I) ((1 / (n : ℝ) : ℝ) : ℂ)‖ = Real.sqrt n := by
    rw [ex2K₁_apply, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    have hre : ((-1 + Complex.I : ℂ) + (1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp; norm_num
    rw [hre, one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]
  rw [hval] at hbd
  have hlt : K ^ 2 < (n : ℝ) :=
    (Nat.le_ceil (K ^ 2)).trans_lt (by dsimp [n]; push_cast; linarith)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  nlinarith [Real.sqrt_nonneg n]

/-- Refutation of `IsUniformKernelHC (Sinc.seDomain 0 1 3.14) ex2K₂` on the SE domain. -/
theorem ex2_k2_se_not_isUniformKernelHC : ¬ IsUniformKernelHC (Sinc.seDomain 0 1 3.14) ex2K₂ := by
  intro hk
  have hd0 : (0 : ℝ) < 3.14 := by norm_num
  have hdπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  exact ex2_k2_not_continuousOn_Icc_prod
    (hk.continuousOn_Icc_prod (isAdmissibleStripImageDomain_seDomain zero_lt_one hd0 hdπ))

private lemma tanh_re_of_add_mul_I {u v : ℝ} (hden : 0 < Real.cosh (2 * u) + Real.cos (2 * v)) :
    (Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)).re =
      Real.sinh (2 * u) / (Real.cosh (2 * u) + Real.cos (2 * v)) := by
  have hsinh : Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.sinh u * Real.cos v : ℝ) : ℂ) + ((Real.cosh u * Real.sin v : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hcosh : Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.cosh u * Real.cos v : ℝ) : ℂ) + ((Real.sinh u * Real.sin v : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hns : Complex.normSq (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)) =
      (Real.cosh (2 * u) + Real.cos (2 * v)) / 2 := by
    rw [hcosh, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq v, Real.cosh_sq_sub_sinh_sq u, Real.cosh_two_mul u,
      Real.cos_two_mul v]
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.div_re, hns, hsinh, hcosh]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hnum : (Real.sinh u * Real.cos v) * (Real.cosh u * Real.cos v) +
      (Real.cosh u * Real.sin v) * (Real.sinh u * Real.sin v) = Real.sinh (2 * u) / 2 := by
    calc (Real.sinh u * Real.cos v) * (Real.cosh u * Real.cos v) +
          (Real.cosh u * Real.sin v) * (Real.sinh u * Real.sin v)
        = Real.sinh u * Real.cosh u * (Real.cos v ^ 2 + Real.sin v ^ 2) := by ring
      _ = Real.sinh (2 * u) / 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one, Real.sinh_two_mul]; ring
  rw [← add_div, hnum]
  field_simp [hden.ne']

private lemma ex2_zeta_mem_openStrip_111 :
    ((-Real.log (3 / 2) : ℝ) : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * Complex.I ∈
      Quadrature.openStrip 1.11 := by
  rw [Quadrature.mem_openStrip_iff]
  have hpi : Real.pi / 3 < 1.11 := by linarith [Real.pi_lt_d4]
  simp [abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3)), hpi]

private lemma ex2_deTransform_zeta_re_lt_neg_half :
    (Sinc.deTransform 0 1
      (((-Real.log (3 / 2) : ℝ) : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * Complex.I)).re + 1 / 2 < 0 := by
  set x : ℝ := -Real.log (3 / 2)
  set y : ℝ := Real.pi / 3
  have hexp_x : Real.exp x = 2 / 3 := by
    dsimp [x]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hexp_neg_x : Real.exp (-x) = 3 / 2 := by
    dsimp [x]; rw [neg_neg, Real.exp_log (by norm_num)]
  have hsinh_x : Real.sinh x = -5 / 12 := by
    rw [Real.sinh_eq, hexp_x, hexp_neg_x]; norm_num
  have hcosh_x : Real.cosh x = 13 / 12 := by
    rw [Real.cosh_eq, hexp_x, hexp_neg_x]; norm_num
  have hsinh_z : Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((-5 / 24 : ℝ) : ℂ) + ((13 * Real.sqrt 3 / 24 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hsinh_x, hcosh_x]
    dsimp [y]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  set u : ℝ := -5 * Real.pi / 48
  set v : ℝ := 13 * Real.sqrt 3 * Real.pi / 48
  have hw_eq : ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [hsinh_z]; dsimp [u, v]; push_cast; ring
  set t : ℝ := 5 * Real.pi / 24
  have h2u : 2 * u = -t := by dsimp [u, t]; ring
  have ht_lb : 0.654 < t := by dsimp [t]; linarith [Real.pi_gt_d4]
  have ht_ub : t < 0.655 := by dsimp [t]; linarith [Real.pi_lt_d4]
  have hexp_t_lb : 1.914 < Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one] at hsum
    have hp2 : 0.654 ^ 2 < t ^ 2 := by nlinarith
    have hp3 : 0.654 ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht_lb (by norm_num) (by norm_num)
    linarith
  have hexp_t_ub : Real.exp t < 1.933 := by
    have hbd := Real.exp_bound (x := t) (by rw [abs_of_nonneg (by linarith)]; linarith) (n := 4)
      (by norm_num)
    rw [abs_of_nonneg (show 0 ≤ t by linarith)] at hbd
    have hsum_le : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) < 1.9165 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one,
        Nat.cast_ofNat, pow_zero, pow_one, div_one]
      have hp2 : t ^ 2 < 0.655 ^ 2 := by nlinarith
      have hp3 : t ^ 3 < 0.655 ^ 3 := pow_lt_pow_left₀ ht_ub (by linarith) (by norm_num)
      linarith
    have hp4 : t ^ 4 < 0.655 ^ 4 := pow_lt_pow_left₀ ht_ub (by linarith) (by norm_num)
    have herr : t ^ 4 * ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ) : ℝ)) < 0.016 := by
      norm_num; nlinarith
    linarith [(abs_sub_le_iff.mp hbd).1]
  have hexp_neg_t_ub : Real.exp (-t) < 0.523 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos t) (by norm_num)]
    linarith
  have hexp_neg_t_lb : 0.517 < Real.exp (-t) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos t)]
    linarith
  have hcosh_gt : 1.1 < Real.cosh (2 * u) := by
    rw [h2u, Real.cosh_neg, Real.cosh_eq]
    linarith
  have hden_pos : 0 < Real.cosh (2 * u) + Real.cos (2 * v) := by
    linarith [Real.neg_one_le_cos (2 * v)]
  have hsqrt3_lb : 1.73 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_ub : Real.sqrt 3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2v_lb : 2.942 < 2 * v := by
    have hpi_lb : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h1 : 1.73 * 3.1415 < Real.sqrt 3 * Real.pi := by nlinarith
    dsimp [v]; linarith
  have h2v_ub : 2 * v < 2.961 := by
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 : Real.sqrt 3 * Real.pi < 1.74 * 3.1416 := by nlinarith
    dsimp [v]; linarith
  have hcos_2v_ub : Real.cos (2 * v) ≤ -0.979 := by
    have hpi_diff0 : 0 ≤ Real.pi - 2 * v := by linarith [Real.pi_gt_d4]
    have hpi_diff1 : Real.pi - 2 * v < 0.201 := by linarith [Real.pi_lt_d4]
    have hcos_lb : 1 - (Real.pi - 2 * v) ^ 2 / 2 ≤ Real.cos (Real.pi - 2 * v) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq : (Real.pi - 2 * v) ^ 2 < 0.201 ^ 2 := by nlinarith
    have hcos_pi := Real.cos_pi_sub (2 * v)
    linarith
  have hnum_lt : Real.sinh (2 * u) + 2 * (Real.cosh (2 * u) + Real.cos (2 * v)) < 0 := by
    rw [h2u, Real.sinh_neg, Real.cosh_neg, Real.sinh_eq, Real.cosh_eq]
    linarith
  have htanh_lt : (Complex.tanh ((u : ℂ) + (v : ℂ) * Complex.I)).re < -2 := by
    rw [tanh_re_of_add_mul_I hden_pos, div_lt_iff₀ hden_pos]
    linarith
  rw [Sinc.deTransform_def, hw_eq]
  simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, Complex.ofReal_add,
    Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero, Complex.zero_re]
  linarith

/-- Refutation of `IsUniformKernelHC (Sinc.deDomain 0 1 1.11) ex2K₁` at the `v3` parameter
`d = 1.11`: at $\zeta = -\log(3/2) + \mathrm{i}\pi/3 \in \mathscr{D}_{1.11}$,
$\mathrm{Re}(\psi^{\mathrm{DE}}(\zeta)) + 1/2 < 0$, so $|k_1(\psi^{\mathrm{DE}}(\zeta), 1/n)| \to
\infty$
as $n \to \infty$. -/
theorem ex2_k1_de_not_isUniformKernelHC_111 :
    ¬ IsUniformKernelHC (Sinc.deDomain 0 1 1.11) ex2K₁ := by
  intro hk
  have hd0 : (0 : ℝ) < 1.11 := by norm_num
  have hdπ : (1.11 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  obtain ⟨K, _, hK⟩ := hk.exists_norm_le (Sinc.isBounded_deDomain zero_lt_one hd0 hdπ)
  let ζ : ℂ := ((-Real.log (3 / 2) : ℝ) : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * Complex.I
  have hζ_dom : Sinc.deTransform 0 1 ζ ∈ Sinc.deDomain 0 1 1.11 :=
    ⟨ζ, ex2_zeta_mem_openStrip_111, rfl⟩
  have hcl : ∀ x ∈ Set.Icc (0 : ℝ) 1, (x : ℂ) ∈ closure (Sinc.deDomain 0 1 1.11) := fun x hx ↦
    (isAdmissibleStripImageDomain_deDomain zero_lt_one hd0 hdπ).mem_closure_of_mem_Icc hx
  set e : ℝ := -(Sinc.deTransform 0 1 ζ).re - 1 / 2
  have he_pos : 0 < e := by dsimp [e]; linarith [ex2_deTransform_zeta_re_lt_neg_half]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn2, hnK⟩ :=
    ((eventually_ge_atTop 2).and (htend.eventually (eventually_gt_atTop K))).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hw_mem : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le⟩
  have hbd := hK (Sinc.deTransform 0 1 ζ) (subset_closure hζ_dom)
    ((1 / (n : ℝ) : ℝ) : ℂ) (hcl _ hw_mem)
  have hval : ‖ex2K₁ (Sinc.deTransform 0 1 ζ) ((1 / (n : ℝ) : ℝ) : ℂ)‖ = (n : ℝ) ^ e := by
    rw [ex2K₁_apply, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    have hre : (Sinc.deTransform 0 1 ζ + (1 / 2 : ℂ)).re = -e := by
      dsimp [e]; simp only [Complex.div_ofNat_re, Complex.one_re]; ring
    rw [hre, one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]
  linarith

/-- Riemann-surface refutation of `IsUniformDEKernelHC 1.11 k₁` for ANY lift
`k₁ : StripClosure 1.11 → StripClosure 1.11 → ℂ` agreeing with `ex2K₁` on `(0, 1)` via
`deRealEmbed`: by the identity theorem in the first variable on `Quadrature.openStrip 1.11`,
`k₁ (.pt ⟨ζ, _⟩) (deRealEmbed 0 1 1.11 (1/n))` equals `(1/n)^(deTransform 0 1 ζ + 1/2)`, whose
norm diverges as `n → ∞` at $\zeta = -\log(3/2) + \mathrm{i}\pi/3 \in \mathscr{D}_{1.11}$. -/
theorem ex2_k1_strip_not_isUniformDEKernelHC
    {k₁ : StripClosure 1.11 → StripClosure 1.11 → ℂ}
    (heq : ∀ t s : Set.Ioo (0 : ℝ) 1,
      k₁ (deRealEmbed 0 1 1.11 zero_lt_one (by norm_num) ⟨t.1, t.2.1.le, t.2.2.le⟩)
        (deRealEmbed 0 1 1.11 zero_lt_one (by norm_num) ⟨s.1, s.2.1.le, s.2.2.le⟩) =
        ex2K₁ (t : ℝ) (s : ℝ)) :
    ¬ IsUniformDEKernelHC 1.11 k₁ := by
  intro hk
  have hd0 : (0 : ℝ) < 1.11 := by norm_num
  have hdπ : (1.11 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  obtain ⟨K, _, hK⟩ := hk.exists_norm_le hd0
  let ζ : ℂ := ((-Real.log (3 / 2) : ℝ) : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * Complex.I
  have hζ_open : ζ ∈ Quadrature.openStrip 1.11 := ex2_zeta_mem_openStrip_111
  have hζ_cl : ζ ∈ Quadrature.closedStrip 1.11 :=
    Quadrature.openStrip_subset_closedStrip 1.11 hζ_open
  set e : ℝ := -(Sinc.deTransform 0 1 ζ).re - 1 / 2
  have he_pos : 0 < e := by dsimp [e]; linarith [ex2_deTransform_zeta_re_lt_neg_half]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn2, hnK⟩ :=
    ((eventually_ge_atTop 2).and (htend.eventually (eventually_gt_atTop K))).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set s : ℝ := 1 / (n : ℝ)
  have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, div_lt_one hn_pos |>.mpr (by exact_mod_cast (by omega : 1 < n))⟩
  let q_s : StripClosure 1.11 :=
    deRealEmbed 0 1 1.11 zero_lt_one hd0.le ⟨s, hs_ioo.1.le, hs_ioo.2.le⟩
  let f₁ : ℂ → ℂ := fun z ↦ stripEval (fun p ↦ k₁ p q_s) z
  let f₂ : ℂ → ℂ := fun z ↦ ex2K₁ (Sinc.deTransform 0 1 z) (s : ℂ)
  have hf₁_diff : DifferentiableOn ℂ f₁ (Quadrature.openStrip 1.11) :=
    (hk.isMemStripHC_left q_s).differentiableOn
  have hf₂_diff : DifferentiableOn ℂ f₂ (Quadrature.openStrip 1.11) := by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ioo.1.ne'
    have hent : Differentiable ℂ (fun w : ℂ ↦ ex2K₁ w (s : ℂ)) := by
      have : (fun w : ℂ ↦ ex2K₁ w (s : ℂ)) =
          fun w : ℂ ↦ Complex.exp (Complex.log (s : ℂ) * (w + (1 / 2 : ℂ))) := by
        ext w; simp [ex2K₁_apply, Complex.cpow_def_of_ne_zero hs0]
      rw [this]
      exact Complex.differentiable_exp.comp
        ((differentiable_const _).mul (differentiable_id.add (differentiable_const _)))
    exact hent.comp_differentiableOn (Sinc.differentiableOn_deTransform 0 1 hd0 hdπ)
  have han : AnalyticOnNhd ℂ (fun z ↦ f₁ z - f₂ z) (Quadrature.openStrip 1.11) :=
    (hf₁_diff.sub hf₂_diff).analyticOnNhd (Quadrature.isOpen_openStrip 1.11)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f₁ z - f₂ z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    have htend0 : Tendsto (fun m : ℕ ↦ ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    obtain ⟨m, hm⟩ := (htend0.eventually hV).exists
    set x : ℝ := 1 / ((m : ℝ) + 2)
    set t : ℝ := Sinc.deReal 0 1 x
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := Sinc.deReal_mem_Ioo zero_lt_one x
    have hmem : (x : ℂ) ∈ Quadrature.closedStrip 1.11 := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    refine ⟨(x : ℂ), hm, sub_eq_zero.mpr ?_⟩
    have hf1_eq : f₁ (x : ℂ) = k₁ (deRealEmbed 0 1 1.11 zero_lt_one hd0.le
        ⟨t, ht_ioo.1.le, ht_ioo.2.le⟩) q_s := by
      dsimp [f₁]
      rw [stripEval_of_mem _ hmem, deRealEmbed_Ioo 0 1 1.11 zero_lt_one hd0.le ht_ioo,
        Sinc.deInv_deReal zero_lt_one]
    have hf2_eq : f₂ (x : ℂ) = ex2K₁ (t : ℝ) (s : ℝ) := by
      dsimp [f₂, t]; rw [Sinc.deTransform_ofReal]
    rw [hf1_eq, hf2_eq]
    exact heq ⟨t, ht_ioo⟩ ⟨s, hs_ioo⟩
  have hzero : (0 : ℂ) ∈ Quadrature.openStrip 1.11 := by
    simp [Quadrature.mem_openStrip_iff, hd0]
  have hid := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isConvex_openStrip 1.11).isPreconnected hzero hfreq
  have hζ_eq : k₁ (.pt ⟨ζ, hζ_cl⟩) q_s = ex2K₁ (Sinc.deTransform 0 1 ζ) (s : ℂ) := by
    have h0 := sub_eq_zero.mp (hid hζ_open)
    simpa [f₁, f₂, stripEval_of_mem _ hζ_cl] using h0
  have hbd := hK (.pt ⟨ζ, hζ_cl⟩) q_s
  rw [hζ_eq] at hbd
  have hval : ‖ex2K₁ (Sinc.deTransform 0 1 ζ) (s : ℂ)‖ = (n : ℝ) ^ e := by
    rw [ex2K₁_apply, Complex.norm_cpow_eq_rpow_re_of_pos hs_ioo.1]
    have hre : (Sinc.deTransform 0 1 ζ + (1 / 2 : ℂ)).re = -e := by
      dsimp [e]; simp only [Complex.div_ofNat_re, Complex.one_re]; ring
    rw [hre]
    dsimp [s]
    rw [one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]
  linarith

/-- Refutation of `IsUniformKernelHC (Sinc.deDomain 0 1 d) ex2K₂` for every $0 < d < \pi / 2$. -/
theorem ex2_k2_de_not_isUniformKernelHC {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ¬ IsUniformKernelHC (Sinc.deDomain 0 1 d) ex2K₂ := by
  intro hk
  exact ex2_k2_not_continuousOn_Icc_prod
    (hk.continuousOn_Icc_prod (isAdmissibleStripImageDomain_deDomain zero_lt_one hd0 hdπ))

/-- Riemann-surface refutation of `IsUniformDEKernelHC d k₂` for any $0 < d < \pi / 2$ and ANY
lift `k₂ : StripClosure d → StripClosure d → ℂ` agreeing with `ex2K₂` on `[0, 1] × [0, 1]` via
`deRealEmbed`, since joint continuity on `StripClosure d × StripClosure d` forces joint continuity
of `ex2K₂` on `[0, 1] × [0, 1]`, contradicting `ex2_k2_not_continuousOn_Icc_prod`. -/
theorem ex2_k2_strip_not_isUniformDEKernelHC {d : ℝ} (hd0 : 0 < d) (_hdπ : d < Real.pi / 2)
    {k₂ : StripClosure d → StripClosure d → ℂ}
    (heq : ∀ t s : Set.Icc (0 : ℝ) 1,
      k₂ (deRealEmbed 0 1 d zero_lt_one hd0.le t) (deRealEmbed 0 1 d zero_lt_one hd0.le s) =
        ex2K₂ (t : ℝ) (s : ℝ)) :
    ¬ IsUniformDEKernelHC d k₂ :=
  fun hk ↦ ex2_k2_not_continuousOn_Icc_prod (hk.continuousOn_Icc_prod_of_eq zero_lt_one hd0.le heq)

private lemma re_pos_of_mem_seDomain_zero_one {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {w : ℂ} (hw : w ∈ Sinc.seDomain 0 1 d) : 0 < w.re := by
  have hdπ' : d < Real.pi := by linarith [Real.pi_pos]
  rw [Sinc.mem_seDomain_iff zero_lt_one hd0 hdπ'] at hw
  obtain ⟨hw0, hw1, hu_slit, hu_arg⟩ := hw
  set u : ℂ := (w - 0) / ((1 : ℂ) - w)
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu_slit
  have hcos_pos : 0 < Real.cos (Complex.arg u) := by
    have hmem : Complex.arg u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [Set.mem_Ioo, ← abs_lt]; exact hu_arg.trans hdπ
    exact Real.cos_pos_of_mem_Ioo hmem
  have hu_re : 0 < u.re := by
    have hcos := Complex.cos_arg hu0
    have hre : u.re = ‖u‖ * Real.cos (Complex.arg u) := by
      rw [hcos, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu0)]
    rw [hre]; exact mul_pos (norm_pos_iff.mpr hu0) hcos_pos
  have h1u_ne : (1 : ℂ) + u ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hw_eq : w = u / (1 + u) := by
    have hden : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hu_eq : u * ((1 : ℂ) - w) = w := by
      dsimp [u]; rw [sub_zero, div_mul_cancel₀ _ hden]
    rw [eq_div_iff h1u_ne]; linear_combination -hu_eq
  rw [hw_eq, Complex.div_re, ← add_div]
  have hns : 0 < Complex.normSq (1 + u) := Complex.normSq_pos.mpr h1u_ne
  have hnum : 0 < u.re * (1 + u).re + u.im * (1 + u).im := by
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  exact div_pos hnum hns

private lemma re_nonneg_of_mem_closure_seDomain_zero_one {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {w : ℂ} (hw : w ∈ closure (Sinc.seDomain 0 1 d)) : 0 ≤ w.re := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have hsub : closure (Sinc.seDomain 0 1 d) ⊆ {z : ℂ | 0 ≤ z.re} :=
    closure_minimal (fun z hz ↦ (re_pos_of_mem_seDomain_zero_one hd0 hdπ hz).le) hcl
  exact hsub hw

/-- Positive partial repair on the SE domain: for every $0 < d < \pi / 2$, `Sinc.seDomain 0 1 d`
lies strictly in `{w : ℂ | 0 < w.re}`, so the Volterra kernel $k_1(z, w) = w^{z + 1/2}$ satisfies
`IsUniformKernelHC (Sinc.seDomain 0 1 d) ex2K₁`. -/
theorem ex2_k1_se_isUniformKernelHC {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsUniformKernelHC (Sinc.seDomain 0 1 d) ex2K₁ := by
  have hre_pos : ∀ z ∈ Sinc.seDomain 0 1 d, 0 < z.re :=
    fun z hz ↦ re_pos_of_mem_seDomain_zero_one hd0 hdπ hz
  have hre_cl : ∀ z ∈ closure (Sinc.seDomain 0 1 d), 0 ≤ z.re :=
    fun z hz ↦ re_nonneg_of_mem_closure_seDomain_zero_one hd0 hdπ hz
  have hjoint : ContinuousOn (Function.uncurry ex2K₁)
      (closure (Sinc.seDomain 0 1 d) ×ˢ closure (Sinc.seDomain 0 1 d)) := by
    refine continuousOn_of_forall_continuousAt fun ⟨z, w⟩ ⟨hz, hw⟩ ↦ ?_
    have hcp : ContinuousAt (fun p : ℂ × ℂ ↦ p.1 ^ p.2) (w, z + (1 / 2 : ℂ)) :=
      Complex.continuousAt_cpow_of_re_pos (Or.inl (hre_cl w hw))
        (by rw [Complex.add_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]; linarith [hre_cl z hz])
    have hswap : ContinuousAt (fun p : ℂ × ℂ ↦ (p.2, p.1 + (1 / 2 : ℂ))) (z, w) := by fun_prop
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ p.1 ^ p.2)
      (f := fun p : ℂ × ℂ ↦ (p.2, p.1 + (1 / 2 : ℂ))) (x := (z, w)) hcp hswap
  rw [isUniformKernelHC_iff]
  simp only [isMemHC_iff]
  refine ⟨hjoint, fun z hz ↦ ⟨?_, ?_⟩, fun w hw ↦ ⟨?_, ?_⟩⟩
  · intro w hw
    exact ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos w hw)))).differentiableWithinAt)
  · exact hjoint.comp (continuousOn_const.prodMk continuousOn_id) fun w hw' ↦ ⟨hz, hw'⟩
  · rcases eq_or_ne w 0 with rfl | hw0
    · refine (differentiableOn_const (0 : ℂ)).congr fun z hz' ↦ ?_
      have hne : z + (1 / 2 : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith [hre_pos z hz']
      rw [ex2K₁_apply, Complex.zero_cpow (by simpa [one_div] using hne)]
    · have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.log w * (z + (1 / 2 : ℂ)))) :=
        Complex.differentiable_exp.comp (differentiable_const _ |>.mul
          (differentiable_id.add (differentiable_const _)))
      refine hdiff.differentiableOn.congr fun z _ ↦ ?_
      simp [ex2K₁_apply, Complex.cpow_def_of_ne_zero hw0]
  · exact hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun z hz' ↦ ⟨hz', hw⟩

end Papers.arxiv_2503_11569
