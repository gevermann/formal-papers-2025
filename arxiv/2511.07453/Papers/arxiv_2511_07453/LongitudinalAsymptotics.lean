module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2511_07453.Eigenmodes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Longitudinal Spectral Asymptotics and Perfect-Contact Spectrum

Establishes asymptotic decomposition, window approximations, continuity, and root-to-eigenvalue
lifting for the longitudinal characteristic equation (`\eqref{Tang}`), and proves the existence of
infinitely many positive eigenvalues in the perfect-contact case `μ̄ = 0` (`R = 0`).

## Main declarations

* `Papers.arxiv_2511_07453.lonA`, `Papers.arxiv_2511_07453.lonB`,
  `Papers.arxiv_2511_07453.lonCF1`, `Papers.arxiv_2511_07453.lonCDF1`,
  `Papers.arxiv_2511_07453.lonW1`, `Papers.arxiv_2511_07453.lonG`: reduced characteristic
  functions parametrized by layer-2 wavenumber `u = ω₂`.
* `Papers.arxiv_2511_07453.lonG_eq_lon`, `Papers.arxiv_2511_07453.lonG_at_lonCDF1_zero`,
  `Papers.arxiv_2511_07453.lonW1_bounds`, `Papers.arxiv_2511_07453.lonW1_lip`,
  `Papers.arxiv_2511_07453.lon_window_approx`,
  `Papers.arxiv_2511_07453.infinite_of_lon_roots`: uniform asymptotic estimates.
* `Papers.arxiv_2511_07453.exists_infinite_pos_longitudinalEigenvalues_mu_zero`: infinite
  positive longitudinal spectrum when `μ̄ = 0` (`R = 0`).

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{Omegas}`–`\label{Tang}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter Set TopologicalSpace

/-! ### 1. Asymptotic Trigonometric & Eigenmode Bounds -/

private theorem exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : s * f a < 0) (hb : 0 < s * f b) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hs : s ≠ 0 := fun h ↦ by simp [h] at ha
  have hfa : f a ≠ 0 := fun h ↦ by simp [h] at ha
  have hfb : f b ≠ 0 := fun h ↦ by simp [h] at hb
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases lt_or_gt_of_ne hs with h | h
    · exact intermediate_value_Icc' hab.le hf ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc hab.le hf ⟨by nlinarith, by nlinarith⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hfa (h ▸ hfx),
    lt_of_le_of_ne hx.2 fun h ↦ hfb (h.symm ▸ hfx)⟩, hfx⟩

private theorem abs_mul_le_mul {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d :=
  (abs_mul a b).symm ▸ mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

private theorem abs_mul_cs_le {a c x : ℝ} (ha : |a| ≤ c) : |a * Real.cos x| ≤ c :=
  (abs_mul_le_mul ha (Real.abs_cos_le_one x)).trans_eq (mul_one _)

private theorem abs_mul_sn_le {a c x : ℝ} (ha : |a| ≤ c) : |a * Real.sin x| ≤ c :=
  (abs_mul_le_mul ha (Real.abs_sin_le_one x)).trans_eq (mul_one _)

private theorem abs_trig_sub_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h1 : ∀ z, |deriv f z| ≤ 1)
    (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 1)
    (fun z _ ↦ hf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h1 z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h; exact h

private theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| :=
  abs_trig_sub_le (fun _ ↦ Real.differentiableAt_cos)
    (fun z ↦ by simpa [Real.deriv_cos] using Real.abs_sin_le_one z) x y

private theorem abs_sin_sub_self_le (t : ℝ) : |Real.sin t - t| ≤ t ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.sin s - s
  have hb : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), ‖deriv g s‖ ≤ |t| := fun s hs ↦ by
    have hds : deriv g s = Real.cos s - 1 := ((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).deriv
    rw [hds, Real.norm_eq_abs]
    exact (by simpa using abs_cos_sub_cos_le s 0 : |Real.cos s - 1| ≤ |s|).trans (abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hs.1,
        hs.2.trans (max_le (abs_nonneg t) (le_abs_self t))⟩)
  simpa [g, Real.norm_eq_abs, sq] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := g) (fun _ _ ↦ Real.differentiableAt_sin.sub differentiableAt_id) hb (convex_Icc _ _)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

private theorem neg_one_pow_sq (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← mul_pow]; norm_num

private theorem abs_trig_lin_le (a b θ : ℝ) : |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| :=
  (abs_add_le _ _).trans (add_le_add (abs_mul_cs_le le_rfl) (abs_mul_sn_le le_rfl))

/-- Uniform upper bound `|f₁(x̄₁)| ≤ 1 + |Bī_A|` for `|Bī_A| + 1 ≤ ω₁`. -/
theorem abs_f1Mode_le {biABar w1 x1 : ℝ} (hw : |biABar| + 1 ≤ w1) :
    |f1Mode biABar w1 x1| ≤ 1 + |biABar| := by
  have hwp : 0 < w1 := by linarith [abs_nonneg biABar]
  have hbw : |biABar| / w1 ≤ |biABar| :=
    div_le_self (abs_nonneg _) (by linarith [abs_nonneg biABar])
  rw [f1Mode_apply]
  exact (by simpa only [one_mul] using abs_trig_lin_le 1 (biABar / w1) (w1 * x1) :
    |Real.cos (w1 * x1) + biABar / w1 * Real.sin (w1 * x1)| ≤ |1| + |biABar / w1|).trans
    (by rw [abs_one, abs_div, abs_of_pos hwp]; linarith)

/-- Sign-matching positivity of `c * f₁(x̄₁)` when `|c| > 1/2` and `|f₁(x̄₁) - c| ≤ 5/64`. -/
theorem f1Mode_mul_trig_pos {c biABar w1 x1 : ℝ} (hc : 1 / 2 < |c|)
    (hf : |f1Mode biABar w1 x1 - c| ≤ 5 / 64) : 0 < c * f1Mode biABar w1 x1 := by
  have h1 : |c * (f1Mode biABar w1 x1 - c)| ≤ |c| * (5 / 64) :=
    (abs_mul c _).symm ▸ mul_le_mul_of_nonneg_left hf (abs_nonneg c)
  nlinarith only [hc, h1, sq_abs c, neg_abs_le (c * (f1Mode biABar w1 x1 - c))]

/-! ### 2. Reduced Longitudinal Characteristic Function `lonG` -/

/-- Layer-2 right-boundary auxiliary trig polynomial `u sin(u x₂') + Bī_B cos(u x₂')`. -/
def lonA (biBBar x2' u : ℝ) : ℝ := u * Real.sin (u * x2') + biBBar * Real.cos (u * x2')

theorem lonA_def : lonA = fun biBBar x2' u ↦
    u * Real.sin (u * x2') + biBBar * Real.cos (u * x2') := by rfl
@[simp] theorem lonA_apply (biBBar x2' u : ℝ) :
    lonA biBBar x2' u = u * Real.sin (u * x2') + biBBar * Real.cos (u * x2') := by rfl

/-- Layer-2 right-boundary bounded trig term `cos(u x₂') - (Bī_B / u) sin(u x₂')`. -/
def lonB (biBBar x2' u : ℝ) : ℝ := Real.cos (u * x2') - (biBBar / u) * Real.sin (u * x2')

theorem lonB_def : lonB = fun biBBar x2' u ↦
    Real.cos (u * x2') - (biBBar / u) * Real.sin (u * x2') := by rfl
@[simp] theorem lonB_apply (biBBar x2' u : ℝ) :
    lonB biBBar x2' u = Real.cos (u * x2') - (biBBar / u) * Real.sin (u * x2') := by rfl

/-- Coefficient multiplying `f₁(x̄₁)` in the expanded characteristic function `lonG`. -/
def lonCF1 (si : ScaledInterface) (biBBar x2' u : ℝ) : ℝ :=
  -lonA biBBar x2' u * si.phiBar + lonB biBBar x2' u * si.etaBar

theorem lonCF1_def : lonCF1 = fun si biBBar x2' u ↦
    -lonA biBBar x2' u * si.phiBar + lonB biBBar x2' u * si.etaBar := by rfl
@[simp] theorem lonCF1_apply (si : ScaledInterface) (biBBar x2' u : ℝ) :
    lonCF1 si biBBar x2' u =
      -lonA biBBar x2' u * si.phiBar + lonB biBBar x2' u * si.etaBar := by rfl

/-- Coefficient multiplying `f₁'(x̄₁)` in the expanded characteristic function `lonG`. -/
def lonCDF1 (si : ScaledInterface) (biBBar x2' u : ℝ) : ℝ :=
  -lonA biBBar x2' u * si.muBar + lonB biBBar x2' u * si.varphiBar

theorem lonCDF1_def : lonCDF1 = fun si biBBar x2' u ↦
    -lonA biBBar x2' u * si.muBar + lonB biBBar x2' u * si.varphiBar := by rfl
@[simp] theorem lonCDF1_apply (si : ScaledInterface) (biBBar x2' u : ℝ) :
    lonCDF1 si biBBar x2' u =
      -lonA biBBar x2' u * si.muBar + lonB biBBar x2' u * si.varphiBar := by rfl

/-- Layer-1 wavenumber expressed as a function of `u = ω₂`: `√(u² / ᾱ + C₁)`. -/
def lonW1 (α C1 u : ℝ) : ℝ := Real.sqrt (u ^ 2 / α + C1)

theorem lonW1_def : lonW1 = fun α C1 u ↦ Real.sqrt (u ^ 2 / α + C1) := by rfl
@[simp] theorem lonW1_apply (α C1 u : ℝ) : lonW1 α C1 u = Real.sqrt (u ^ 2 / α + C1) := by rfl

/-- Longitudinal characteristic function `longitudinalEigenEq` parametrized by `u = ω₂`. -/
def lonG (si : ScaledInterface) (biABar biBBar x1 α C1 u : ℝ) : ℝ :=
  let w1 := lonW1 α C1 u
  longitudinalEigenEq biBBar u (a2Coeff u x1 (interfaceValJ1 si biABar w1 x1)
    (interfaceFluxJ2 si biABar w1 x1)) (b2Coeff u x1 (interfaceValJ1 si biABar w1 x1)
    (interfaceFluxJ2 si biABar w1 x1))

theorem lonG_def : lonG = fun si biABar biBBar x1 α C1 u ↦
    let w1 := lonW1 α C1 u
    longitudinalEigenEq biBBar u (a2Coeff u x1 (interfaceValJ1 si biABar w1 x1)
      (interfaceFluxJ2 si biABar w1 x1)) (b2Coeff u x1 (interfaceValJ1 si biABar w1 x1)
      (interfaceFluxJ2 si biABar w1 x1)) := by rfl

@[simp] theorem lonG_apply (si : ScaledInterface) (biABar biBBar x1 α C1 u : ℝ) :
    lonG si biABar biBBar x1 α C1 u =
      longitudinalEigenEq biBBar u (a2Coeff u x1 (interfaceValJ1 si biABar (lonW1 α C1 u) x1)
        (interfaceFluxJ2 si biABar (lonW1 α C1 u) x1))
        (b2Coeff u x1 (interfaceValJ1 si biABar (lonW1 α C1 u) x1)
        (interfaceFluxJ2 si biABar (lonW1 α C1 u) x1)) := by rfl

/-- Trigonometric identity decomposing `lonG` into `f₁(x̄₁)` and `f₁'(x̄₁)` contributions. -/
theorem lonG_eq_lon (si : ScaledInterface) (biABar biBBar x1 α C1 : ℝ) {u : ℝ}
    (hu : u ≠ 0) :
    lonG si biABar biBBar x1 α C1 u =
      lonCF1 si biBBar (1 - x1) u * f1Mode biABar (lonW1 α C1 u) x1 +
        lonCDF1 si biBBar (1 - x1) u * (biABar * Real.cos (lonW1 α C1 u * x1) -
          lonW1 α C1 u * Real.sin (lonW1 α C1 u * x1)) := by
  let w1 := lonW1 α C1 u
  have hs : Real.sin (u * x1) * Real.cos u - Real.cos (u * x1) * Real.sin u =
      -Real.sin (u * (1 - x1)) := by
    have h := Real.sin_sub (u * x1) u
    rw [show u * x1 - u = -(u * (1 - x1)) by ring, Real.sin_neg] at h; linarith
  have hc : Real.cos (u * x1) * Real.cos u + Real.sin (u * x1) * Real.sin u =
      Real.cos (u * (1 - x1)) := by
    have h := Real.cos_sub (u * x1) u
    rw [show u * x1 - u = -(u * (1 - x1)) by ring, Real.cos_neg] at h; linarith
  set j1 := interfaceValJ1 si biABar w1 x1; set j2 := interfaceFluxJ2 si biABar w1 x1
  have h1 : lonG si biABar biBBar x1 α C1 u =
      -lonA biBBar (1 - x1) u * j1 + lonB biBBar (1 - x1) u * j2 := by
    rw [lonG_apply, longitudinalEigenEq_apply, a2Coeff_apply, b2Coeff_apply,
      lonA_apply, lonB_apply]
    field_simp [hu]
    linear_combination (u ^ 2 * j1 + biBBar * j2) * hs + (-u * biBBar * j1 + u * j2) * hc
  rw [h1, lonCF1_apply, lonCDF1_apply]; simp only [j1, j2, interfaceValJ1_apply,
    interfaceFluxJ2_apply]; ring

/-- Determinant simplification of `μ̄ * lonG` at zeros of `lonCDF1`. -/
theorem lonG_at_lonCDF1_zero (si : ScaledInterface) (biABar biBBar x1 α C1 : ℝ)
    {u : ℝ} (hu : 0 < u) (hz : lonCDF1 si biBBar (1 - x1) u = 0) :
    si.muBar * lonG si biABar biBBar x1 α C1 u =
      -lonB biBBar (1 - x1) u * (si.phiBar * si.varphiBar - si.etaBar * si.muBar) *
        f1Mode biABar (lonW1 α C1 u) x1 := by
  rw [lonG_eq_lon si biABar biBBar x1 α C1 hu.ne', hz, zero_mul, add_zero]
  have hdet : si.muBar * lonCF1 si biBBar (1 - x1) u - si.phiBar * lonCDF1 si biBBar (1 - x1) u =
      -lonB biBBar (1 - x1) u * (si.phiBar * si.varphiBar - si.etaBar * si.muBar) := by
    simp only [lonCF1_apply, lonCDF1_apply]; ring
  rw [hz, mul_zero, sub_zero] at hdet; rw [← mul_assoc, hdet]

/-- Asymptotic growth and approximation bounds for `lonW1 α C1 u` at large `u`. -/
theorem lonW1_bounds {α C1 u : ℝ} (hα : 0 < α) (hu1 : 1 ≤ u)
    (hur : 2 * (|C1| + 1) / (1 / Real.sqrt α) ≤ u) :
    0 < u ^ 2 / α + C1 ∧ (1 / Real.sqrt α) / 2 * u ≤ lonW1 α C1 u ∧
      lonW1 α C1 u ≤ 2 * (1 / Real.sqrt α) * u ∧
      |lonW1 α C1 u - (1 / Real.sqrt α) * u| ≤ |C1| / ((1 / Real.sqrt α) * u) := by
  let r := 1 / Real.sqrt α; have hr : 0 < r := by positivity
  have hru : 2 * (|C1| + 1) ≤ r * u := by linarith [(div_le_iff₀ hr).mp hur]
  have hsq : u ^ 2 / α = (r * u) ^ 2 := by rw [mul_pow]; simp [r, Real.sq_sqrt hα.le]; ring
  have hpos : 0 < u ^ 2 / α + C1 := by rw [hsq]; nlinarith [neg_abs_le C1, abs_nonneg C1]
  refine ⟨hpos, Real.le_sqrt_of_sq_le (by rw [hsq]; nlinarith [neg_abs_le C1, abs_nonneg C1]),
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [hsq]; nlinarith [le_abs_self C1, abs_nonneg C1]⟩, ?_⟩
  have hmul : (lonW1 α C1 u - r * u) * (lonW1 α C1 u + r * u) = C1 := by
    rw [lonW1_apply, show (Real.sqrt (u ^ 2 / α + C1) - r * u) *
      (Real.sqrt (u ^ 2 / α + C1) + r * u) = Real.sqrt (u ^ 2 / α + C1) ^ 2 - (r * u) ^ 2 by ring,
      Real.sq_sqrt hpos.le, hsq]; ring
  rw [le_div_iff₀ (mul_pos hr (by linarith))]
  have hw0 : 0 ≤ lonW1 α C1 u := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left ((by linarith only [hw0] :
    r * u ≤ lonW1 α C1 u + r * u).trans (le_abs_self _)) (abs_nonneg (lonW1 α C1 u - r * u))
  rwa [← abs_mul, hmul] at h1

/-- Uniform Lipschitz bound for `lonW1 α C1` on large `u, v`. -/
theorem lonW1_lip {α C1 u v : ℝ} (hα : 0 < α) (h1 : 1 ≤ min u v)
    (hur : 2 * (|C1| + 1) / (1 / Real.sqrt α) ≤ min u v) :
    |lonW1 α C1 u - lonW1 α C1 v| ≤ 2 * (1 / Real.sqrt α) * |u - v| := by
  wlog huv : u ≤ v
  · rw [abs_sub_comm (lonW1 α C1 u), abs_sub_comm u]
    exact this hα (min_comm u v ▸ h1) (min_comm u v ▸ hur) (le_of_not_ge huv)
  let r := 1 / Real.sqrt α; have hr : 0 < r := by positivity
  have hu := lonW1_bounds hα (h1.trans (min_le_left u v)) (hur.trans (min_le_left u v))
  have hv := lonW1_bounds hα (h1.trans (min_le_right u v)) (hur.trans (min_le_right u v))
  have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith only [h1.trans (min_le_left u v), huv]
  have hle : lonW1 α C1 u ≤ lonW1 α C1 v := by
    rw [lonW1_apply, lonW1_apply]; exact Real.sqrt_le_sqrt (by gcongr)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
  have hr2 : r ^ 2 = 1 / α := by simp [r, Real.sq_sqrt hα.le]
  have hprod : (lonW1 α C1 v - lonW1 α C1 u) * (lonW1 α C1 v + lonW1 α C1 u) =
      r ^ 2 * (v - u) * (v + u) := by
    rw [lonW1_apply, lonW1_apply,
      show (Real.sqrt (v ^ 2 / α + C1) - Real.sqrt (u ^ 2 / α + C1)) *
        (Real.sqrt (v ^ 2 / α + C1) + Real.sqrt (u ^ 2 / α + C1)) =
      Real.sqrt (v ^ 2 / α + C1) ^ 2 - Real.sqrt (u ^ 2 / α + C1) ^ 2 by ring,
      Real.sq_sqrt hv.1.le, Real.sq_sqrt hu.1.le, hr2]; ring
  have h1' : (lonW1 α C1 v - lonW1 α C1 u) * (r / 2 * (v + u)) ≤ r ^ 2 * (v - u) * (v + u) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2.1, hv.2.1]) (sub_nonneg.mpr hle)
  exact le_of_mul_le_mul_right (by nlinarith : _ ≤ 2 * r * (v - u) * (r / 2 * (v + u)))
    (mul_pos (half_pos hr) (by linarith only [h1.trans (min_le_left u v), huv]))

/-- Local window estimates for `lonA` and `lonB` near `u₀ = m π / x₂'`. -/
theorem lon_window_approx (biBBar x2' D : ℝ) {m : ℕ} {u0 δ : ℝ} (hx2 : 0 < x2')
    (hu0_eq : u0 = (m : ℝ) * Real.pi / x2') (hu0_1 : 1 ≤ u0) (hu0_2D : 2 * D ≤ u0)
    (hδ : |δ| ≤ D) :
    u0 / 2 ≤ u0 + δ / u0 ∧ u0 + δ / u0 ≤ 3 / 2 * u0 ∧
      |(-1 : ℝ) ^ m * lonA biBBar x2' (u0 + δ / u0) - (δ * x2' + biBBar)| ≤
        ((D * x2') ^ 2 + D + |biBBar| * (D * x2')) / u0 ∧
      |(-1 : ℝ) ^ m * lonB biBBar x2' (u0 + δ / u0) - 1| ≤ (D * x2' + 2 * |biBBar|) / u0 := by
  have hu0_pos : 0 < u0 := by linarith
  have hD_nn : 0 ≤ D := (abs_nonneg δ).trans hδ
  have hdu : |δ / u0| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hu0_pos, div_le_iff₀ hu0_pos]; linarith
  have hu_lo : u0 / 2 ≤ u0 + δ / u0 := by linarith [neg_abs_le (δ / u0)]
  have hu_hi : u0 + δ / u0 ≤ 3 / 2 * u0 := by linarith [le_abs_self (δ / u0)]
  let t := δ * x2' / u0
  have harg : (u0 + δ / u0) * x2' = t + (m : ℝ) * Real.pi := by
    have hmul : u0 * x2' = (m : ℝ) * Real.pi := by rw [hu0_eq, div_mul_cancel₀ _ hx2.ne']
    dsimp only [t]; linear_combination hmul
  have hs := congrArg Real.sin harg; rw [Real.sin_add_nat_mul_pi] at hs
  have hc := congrArg Real.cos harg; rw [Real.cos_add_nat_mul_pi] at hc
  have hm2 := neg_one_pow_sq m
  have ht : |t| ≤ D * x2' / u0 := by
    rw [abs_div, abs_mul, abs_of_pos hx2, abs_of_pos hu0_pos]; gcongr
  have hcos1 : |Real.cos t - 1| ≤ D * x2' / u0 :=
    (by simpa using abs_cos_sub_cos_le t 0 : |Real.cos t - 1| ≤ |t|).trans ht
  refine ⟨hu_lo, hu_hi, ?_, ?_⟩
  · have hmul : u0 * t = δ * x2' := by dsimp only [t]; field_simp [hu0_pos.ne']
    have hA_eq : (-1 : ℝ) ^ m * lonA biBBar x2' (u0 + δ / u0) - (δ * x2' + biBBar) =
        u0 * (Real.sin t - t) + (δ / u0) * Real.sin t + biBBar * (Real.cos t - 1) := by
      rw [lonA_apply, hs, hc, ← hmul]
      linear_combination ((u0 + δ / u0) * Real.sin t + biBBar * Real.cos t) * hm2
    have h1 : |u0 * (Real.sin t - t)| ≤ (D * x2') ^ 2 / u0 := by
      rw [abs_mul, abs_of_pos hu0_pos]
      have hsq : |Real.sin t - t| ≤ (D * x2' / u0) ^ 2 := (abs_sin_sub_self_le t).trans
        (by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2)
      exact (mul_le_mul_of_nonneg_left hsq hu0_pos.le).trans_eq (by field_simp [hu0_pos.ne'])
    have h2 : |(δ / u0) * Real.sin t| ≤ D / u0 := abs_mul_sn_le
      (by rw [abs_div, abs_of_pos hu0_pos]; exact div_le_div_of_nonneg_right hδ hu0_pos.le)
    have h3 : |biBBar * (Real.cos t - 1)| ≤ |biBBar| * (D * x2') / u0 := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hcos1 (abs_nonneg _)
    rw [hA_eq, add_div, add_div]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  · have hB_eq : (-1 : ℝ) ^ m * lonB biBBar x2' (u0 + δ / u0) - 1 =
        (Real.cos t - 1) - (biBBar / (u0 + δ / u0)) * Real.sin t := by
      rw [lonB_apply, hs, hc]
      linear_combination (Real.cos t - biBBar / (u0 + δ / u0) * Real.sin t) * hm2
    have h2 : |(biBBar / (u0 + δ / u0)) * Real.sin t| ≤ 2 * |biBBar| / u0 := abs_mul_sn_le (by
      rw [abs_div, abs_of_pos (show 0 < u0 + δ / u0 by linarith only [hu_lo, hu0_pos])]
      exact (div_le_div_of_nonneg_left (abs_nonneg biBBar) (half_pos hu0_pos) hu_lo).trans_eq
        (by ring))
    rw [hB_eq, add_div]; exact (abs_sub _ _).trans (by linarith [hcos1, h2])

private theorem continuousOn_lonG (si : ScaledInterface) (biABar biBBar x1 α C1 : ℝ)
    {a b : ℝ} (ha : 0 < a) (hw1 : ∀ u ∈ Set.Icc a b, lonW1 α C1 u ≠ 0) :
    ContinuousOn (lonG si biABar biBBar x1 α C1) (Set.Icc a b) := by
  have hw_c : ContinuousOn (lonW1 α C1) (Set.Icc a b) := by
    simp only [lonW1_def]
    exact (Continuous.sqrt (((continuous_pow 2).div_const α).add continuous_const)).continuousOn
  have hu_ne : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu ↦ (lt_of_lt_of_le ha hu.1).ne'
  have hc1 : ContinuousOn (fun u ↦ Real.cos (lonW1 α C1 u * x1)) (Set.Icc a b) :=
    Real.continuous_cos.comp_continuousOn (hw_c.mul continuousOn_const)
  have hs1 : ContinuousOn (fun u ↦ Real.sin (lonW1 α C1 u * x1)) (Set.Icc a b) :=
    Real.continuous_sin.comp_continuousOn (hw_c.mul continuousOn_const)
  have hf1 : ContinuousOn (fun u ↦ f1Mode biABar (lonW1 α C1 u) x1) (Set.Icc a b) := by
    simp only [f1Mode_def]; exact hc1.add ((continuousOn_const.div hw_c hw1).mul hs1)
  have hdf1 : ContinuousOn (fun u ↦ biABar * Real.cos (lonW1 α C1 u * x1) -
      lonW1 α C1 u * Real.sin (lonW1 α C1 u * x1)) (Set.Icc a b) :=
    (continuousOn_const.mul hc1).sub (hw_c.mul hs1)
  have hj1 : ContinuousOn (fun u ↦ interfaceValJ1 si biABar (lonW1 α C1 u) x1) (Set.Icc a b) := by
    simp only [interfaceValJ1_def]
    exact (continuousOn_const.mul hf1).add (continuousOn_const.mul hdf1)
  have hj2 :
      ContinuousOn (fun u ↦ interfaceFluxJ2 si biABar (lonW1 α C1 u) x1) (Set.Icc a b) := by
    simp only [interfaceFluxJ2_def]
    exact (continuousOn_const.mul hf1).add (continuousOn_const.mul hdf1)
  have hc2 : ContinuousOn (fun u ↦ Real.cos (u * x1)) (Set.Icc a b) :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
  have hs2 : ContinuousOn (fun u ↦ Real.sin (u * x1)) (Set.Icc a b) :=
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn
  have ha2 : ContinuousOn (fun u ↦ a2Coeff u x1 (interfaceValJ1 si biABar (lonW1 α C1 u) x1)
      (interfaceFluxJ2 si biABar (lonW1 α C1 u) x1)) (Set.Icc a b) := by
    simp only [a2Coeff_def]; exact (hc2.mul hj1).sub ((hs2.div continuousOn_id hu_ne).mul hj2)
  have hb2 : ContinuousOn (fun u ↦ b2Coeff u x1 (interfaceValJ1 si biABar (lonW1 α C1 u) x1)
      (interfaceFluxJ2 si biABar (lonW1 α C1 u) x1)) (Set.Icc a b) := by
    simp only [b2Coeff_def]; exact (hs2.mul hj1).add ((hc2.div continuousOn_id hu_ne).mul hj2)
  simp only [lonG_def, longitudinalEigenEq_def]
  exact (((continuousOn_id.mul hb2).sub (continuousOn_const.mul ha2)).mul
    Real.continuous_cos.continuousOn).sub
    (((continuousOn_const.mul hb2).add (continuousOn_id.mul ha2)).mul
      Real.continuous_sin.continuousOn)

/-- Continuity of `lonG` on `[a, b]` above the threshold `U0`. -/
theorem continuousOn_lonG_Icc (si : ScaledInterface) (biABar biBBar x1 α C1 : ℝ)
    (hα : 0 < α) {a b U0 : ℝ} (h1 : 1 ≤ U0) (hur : 2 * (|C1| + 1) / (1 / Real.sqrt α) ≤ U0)
    (ha : U0 ≤ a) : ContinuousOn (lonG si biABar biBBar x1 α C1) (Set.Icc a b) :=
  continuousOn_lonG si biABar biBBar x1 α C1 (by linarith) fun u hu ↦ by
    rw [lonW1_apply]
    exact (Real.sqrt_pos.mpr (lonW1_bounds hα (h1.trans (ha.trans hu.1))
      (hur.trans (ha.trans hu.1))).1).ne'

/-- Continuity of `lonCDF1` on positive compact intervals `[a, b]`. -/
theorem continuousOn_lonCDF1 (si : ScaledInterface) (biBBar x2' : ℝ) {a b : ℝ}
    (ha : 0 < a) : ContinuousOn (lonCDF1 si biBBar x2') (Set.Icc a b) := by
  have hu_ne : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu ↦ (lt_of_lt_of_le ha hu.1).ne'
  have hc : ContinuousOn (fun u ↦ Real.cos (u * x2')) (Set.Icc a b) :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
  have hs : ContinuousOn (fun u ↦ Real.sin (u * x2')) (Set.Icc a b) :=
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn
  simp only [lonCDF1_def, lonA_def, lonB_def]
  exact (((continuousOn_id.mul hs).add (continuousOn_const.mul hc)).neg.mul
    continuousOn_const).add
    ((hc.sub ((continuousOn_const.div continuousOn_id hu_ne).mul hs)).mul continuousOn_const)

/-- Lift a strictly increasing unbounded sequence of positive roots of `lonG` to an infinite set
of positive longitudinal eigenvalues solving `longitudinalEigenEq = 0`. -/
theorem infinite_of_lon_roots (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (si : ScaledInterface) (eps1 eps2 U0 : ℝ) (hU0_1 : 1 ≤ U0)
    (hU0_c2 : |eps2 ^ 2 - sp.psi2| + 1 ≤ U0 ^ 2)
    (hU0_c1 : |(eps2 ^ 2 - sp.psi2 + sp.psi1) / d.alphaBar - eps1 ^ 2| + 1 ≤ U0 ^ 2 / d.alphaBar)
    (u : ℕ → ℝ) (hu_ge : ∀ n, U0 ≤ u n) (hu_inc : ∀ n, u n < u (n + 1))
    (hu_root : ∀ n, lonG si sp.biABar sp.biBBar d.x1Bar d.alphaBar
      ((eps2 ^ 2 - sp.psi2 + sp.psi1) / d.alphaBar - eps1 ^ 2) (u n) = 0) :
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  let C2 := eps2 ^ 2 - sp.psi2; let C1 := (eps2 ^ 2 - sp.psi2 + sp.psi1) / d.alphaBar - eps1 ^ 2
  let lam : ℕ → ℝ := fun n ↦ Real.sqrt ((u n) ^ 2 + C2)
  have hpos_arg : ∀ n, 0 < (u n) ^ 2 + C2 := fun n ↦ by
    have hsq : U0 ^ 2 ≤ (u n) ^ 2 := by nlinarith [hu_ge n]
    nlinarith [neg_abs_le C2]
  have hlam_mono : StrictMono lam := strictMono_nat_of_lt_succ fun n ↦
    Real.sqrt_lt_sqrt (hpos_arg n).le (by nlinarith [hu_ge n, hu_inc n])
  refine Set.infinite_of_injective_forall_mem hlam_mono.injective fun n ↦ ?_
  have hu_pos : 0 < u n := by linarith [hu_ge n]
  have hsq2 : lam n ^ 2 = (u n) ^ 2 + C2 := Real.sq_sqrt (hpos_arg n).le
  have h2 : lam n ^ 2 + sp.psi2 - eps2 ^ 2 = (u n) ^ 2 := by dsimp only [C2] at hsq2; linarith
  have h1 : (lam n ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 = (u n) ^ 2 / d.alphaBar + C1 := by
    dsimp only [C1, C2] at hsq2 ⊢; rw [hsq2]; ring
  have hpos1 : 0 < (lam n ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 := by
    rw [h1]
    have hsq : U0 ^ 2 / d.alphaBar ≤ (u n) ^ 2 / d.alphaBar :=
      div_le_div_of_nonneg_right (by nlinarith [hu_ge n]) d.alphaBar_pos.le
    nlinarith [neg_abs_le C1]
  refine ⟨Real.sqrt_pos.mpr (hpos_arg n), hpos1, by rw [h2]; exact sq_pos_of_pos hu_pos, ?_⟩
  rw [show omega2 sp (lam n) eps2 = u n by rw [omega2_apply, h2, Real.sqrt_sq hu_pos.le],
    show omega1 d sp (lam n) eps1 = lonW1 d.alphaBar C1 (u n) by
      rw [omega1_apply, h1, lonW1_apply]]
  have hr := hu_root n
  rwa [lonG_apply] at hr

/-! ### 3. Perfect-Contact Spectrum (`μ̄ = 0`) -/

private theorem lonG_mu_zero_err (si : ScaledInterface) (hmu : si.muBar = 0)
    {biABar biBBar x1 r α C1 u : ℝ} (hu1 : 1 ≤ u) (hr : 0 < r)
    (hw1_bi : |biABar| + 1 ≤ lonW1 α C1 u) (hw1_lo : r / 2 * u ≤ lonW1 α C1 u)
    (hw1_hi : lonW1 α C1 u ≤ 2 * r * u) (hw1_diff : |lonW1 α C1 u - r * u| ≤ |C1| / (r * u)) :
    |lonG si biABar biBBar x1 α C1 u +
        u * (si.phiBar * Real.cos (lonW1 α C1 u * x1) * Real.sin (u * (1 - x1)) +
          si.varphiBar * r * Real.sin (lonW1 α C1 u * x1) * Real.cos (u * (1 - x1)))| ≤
      (2 / r) * |si.phiBar| * |biABar| + |biBBar| * |si.phiBar| * (1 + |biABar|) +
        (|si.etaBar| * (1 + |biABar|) + |si.varphiBar| * |biABar|) +
        |si.varphiBar| * (|C1| / r) +
        |biBBar| * (|si.etaBar| * (1 + |biABar|) + |si.varphiBar| * (|biABar| + 2 * r)) := by
  let w1 := lonW1 α C1 u; have hw_pos : 0 < w1 := by linarith [abs_nonneg biABar]
  have hu_pos : 0 < u := by linarith
  have heq : lonG si biABar biBBar x1 α C1 u +
        u * (si.phiBar * Real.cos (w1 * x1) * Real.sin (u * (1 - x1)) +
          si.varphiBar * r * Real.sin (w1 * x1) * Real.cos (u * (1 - x1))) =
      -(u / w1) * si.phiBar * biABar * Real.sin (u * (1 - x1)) * Real.sin (w1 * x1) -
      biBBar * si.phiBar * Real.cos (u * (1 - x1)) * f1Mode biABar w1 x1 +
      Real.cos (u * (1 - x1)) * (si.etaBar * f1Mode biABar w1 x1 +
        si.varphiBar * biABar * Real.cos (w1 * x1)) -
      si.varphiBar * (w1 - r * u) * Real.cos (u * (1 - x1)) * Real.sin (w1 * x1) -
      biBBar * Real.sin (u * (1 - x1)) * (si.etaBar * (f1Mode biABar w1 x1 / u) +
        si.varphiBar * ((biABar / u) * Real.cos (w1 * x1) - (w1 / u) * Real.sin (w1 * x1))) := by
    rw [lonG_eq_lon si biABar biBBar x1 α C1 hu_pos.ne', lonCF1_apply, lonCDF1_apply,
      lonA_apply, lonB_apply, hmu, f1Mode_apply]
    dsimp only [w1]
    field_simp [hu_pos.ne', hw_pos.ne']; ring
  have hf1 := abs_f1Mode_le (x1 := x1) hw1_bi
  have huw : u / w1 ≤ 2 / r := by rw [div_le_div_iff₀ hw_pos hr]; linarith
  have h1 : |-(u / w1) * si.phiBar * biABar * Real.sin (u * (1 - x1)) * Real.sin (w1 * x1)| ≤
      (2 / r) * |si.phiBar| * |biABar| := abs_mul_sn_le (abs_mul_sn_le (by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hu_pos, abs_of_pos hw_pos]
    gcongr))
  have h2 : |biBBar * si.phiBar * Real.cos (u * (1 - x1)) * f1Mode biABar w1 x1| ≤
      |biBBar| * |si.phiBar| * (1 + |biABar|) :=
    abs_mul_le_mul (abs_mul_cs_le (by rw [abs_mul])) hf1
  have h3 : |Real.cos (u * (1 - x1)) * (si.etaBar * f1Mode biABar w1 x1 +
      si.varphiBar * biABar * Real.cos (w1 * x1))| ≤
      |si.etaBar| * (1 + |biABar|) + |si.varphiBar| * |biABar| :=
    (abs_mul_le_mul (Real.abs_cos_le_one _) ((abs_add_le _ _).trans (add_le_add
      (abs_mul_le_mul (le_refl |si.etaBar|) hf1) (abs_mul_cs_le (by rw [abs_mul]))))).trans_eq
      (one_mul _)
  have h4 : |si.varphiBar * (w1 - r * u) * Real.cos (u * (1 - x1)) * Real.sin (w1 * x1)| ≤
      |si.varphiBar| * (|C1| / r) := abs_mul_sn_le (abs_mul_cs_le (by
    have hru := div_le_div_of_nonneg_left (abs_nonneg C1) hr (le_mul_of_one_le_right hr.le hu1)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw1_diff.trans hru) (abs_nonneg _)))
  have h5 : |biBBar * Real.sin (u * (1 - x1)) * (si.etaBar * (f1Mode biABar w1 x1 / u) +
      si.varphiBar * ((biABar / u) * Real.cos (w1 * x1) - (w1 / u) * Real.sin (w1 * x1)))| ≤
      |biBBar| * (|si.etaBar| * (1 + |biABar|) + |si.varphiBar| * (|biABar| + 2 * r)) := by
    have h1u := div_le_self (abs_nonneg biABar) hu1
    have hf1u := (div_le_self (abs_nonneg (f1Mode biABar w1 x1)) hu1).trans hf1
    have hwu : w1 / u ≤ 2 * r := (div_le_iff₀ hu_pos).mpr hw1_hi
    have htrig : |(biABar / u) * Real.cos (w1 * x1) - (w1 / u) * Real.sin (w1 * x1)| ≤
        |biABar| + 2 * r := by
      have ht := abs_trig_lin_le (biABar / u) (-(w1 / u)) (w1 * x1)
      rw [abs_neg, abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos hw_pos,
        show (biABar / u) * Real.cos (w1 * x1) + -(w1 / u) * Real.sin (w1 * x1) =
          (biABar / u) * Real.cos (w1 * x1) - (w1 / u) * Real.sin (w1 * x1) by ring] at ht
      exact ht.trans (add_le_add h1u hwu)
    exact abs_mul_le_mul (abs_mul_sn_le (le_refl |biBBar|))
      ((abs_add_le _ _).trans (add_le_add (abs_mul_le_mul (le_refl _)
        (by rw [abs_div, abs_of_pos hu_pos]; exact hf1u)) (abs_mul_le_mul (le_refl _) htrig)))
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)

private theorem mu_zero_sign_at {A B θ1 θ2 u M0 g s : ℝ} (hAB : 0 < A * B) (hu : 0 < u)
    (hM : M0 < u * ((|A + B| - |B - A|) / 2))
    (herr : |g + u * (A * Real.cos θ1 * Real.sin θ2 + B * Real.sin θ1 * Real.cos θ2)| ≤ M0)
    (hs : s = 1 ∨ s = -1) (hsin : Real.sin (θ1 + θ2) = s) : s * (A + B) * g < 0 := by
  let c0 := (|A + B| - |B - A|) / 2
  have hc0 : 0 < c0 := by
    have hsq : |B - A| ^ 2 < |A + B| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith
    have : |B - A| < |A + B| := by nlinarith [abs_nonneg (A + B), abs_nonneg (B - A)]
    dsimp only [c0]; linarith
  have hAB_ne : A + B ≠ 0 := fun h ↦ by simp [c0, h] at hc0; linarith [abs_nonneg (B - A)]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let L := A * Real.cos θ1 * Real.sin θ2 + B * Real.sin θ1 * Real.cos θ2
  have hLid : 2 * L = (A + B) * Real.sin (θ1 + θ2) + (B - A) * Real.sin (θ1 - θ2) := by
    dsimp only [L]; rw [Real.sin_add, Real.sin_sub]; ring
  have h2 : 2 * (s * (A + B) * L) =
      (A + B) ^ 2 + s * (A + B) * (B - A) * Real.sin (θ1 - θ2) := by
    rw [show 2 * (s * (A + B) * L) = s * (A + B) * (2 * L) by ring, hLid, hsin]
    linear_combination (A + B) ^ 2 * hs2
  have hrem : |s * (A + B) * (B - A) * Real.sin (θ1 - θ2)| ≤ |A + B| * |B - A| :=
    abs_mul_sn_le (by rw [abs_mul, abs_mul, hs_abs, one_mul])
  have hL : |A + B| * c0 ≤ s * (A + B) * L := by
    have h4 : |A + B| * (2 * c0) = (A + B) ^ 2 - |A + B| * |B - A| := by
      rw [← sq_abs (A + B)]; dsimp only [c0]; ring
    linarith [neg_abs_le (s * (A + B) * (B - A) * Real.sin (θ1 - θ2))]
  have hE : s * (A + B) * (g + u * L) ≤ |A + B| * M0 := (le_abs_self _).trans (by
    rw [mul_assoc, abs_mul, hs_abs, one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left herr (abs_nonneg _))
  rw [show s * (A + B) * g = s * (A + B) * (g + u * L) - u * (s * (A + B) * L) by ring]
  have huL := mul_le_mul_of_nonneg_left hL hu.le
  have hlt : |A + B| * M0 < u * (|A + B| * c0) := by
    rw [show u * (|A + B| * c0) = |A + B| * (u * c0) by ring]
    exact mul_lt_mul_of_pos_left hM (abs_pos.mpr hAB_ne)
  linarith only [hE, huL, hlt]

private theorem sq_div_ge_of_r {U C α : ℝ} (hα : 0 < α)
    (hU : 2 * (|C| + 1) / (1 / Real.sqrt α) ≤ U) : |C| + 1 ≤ U ^ 2 / α := by
  have hr : 0 < 1 / Real.sqrt α := by positivity
  have hru : 2 * (|C| + 1) ≤ (1 / Real.sqrt α) * U := by linarith only [(div_le_iff₀ hr).mp hU]
  have hsq : U ^ 2 / α = ((1 / Real.sqrt α) * U) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hα.le]; ring
  rw [hsq]; nlinarith only [hru, abs_nonneg C]

/-- Infinitely many positive longitudinal eigenvalues in the perfect-contact case `μ̄ = 0` (`R = 0`)
when `φ̄ ϕ̄ - η̄ μ̄ > 0`. -/
theorem exists_infinite_pos_longitudinalEigenvalues_mu_zero
    (d : DimlessCoefficients) (sp : ShiftedCoefficients) (si : ScaledInterface)
    (eps1 eps2 : ℝ) (hmu : si.muBar = 0)
    (hdet : 0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar) :
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  let x1 := d.x1Bar; let x2' := 1 - d.x1Bar
  have hx1 := d.x1Bar_pos; have hx2 : 0 < x2' := sub_pos.mpr d.x1Bar_lt_one
  have hα := d.alphaBar_pos; let r := 1 / Real.sqrt d.alphaBar; have hr : 0 < r := by positivity
  let C2 := eps2 ^ 2 - sp.psi2; let C1 := (eps2 ^ 2 - sp.psi2 + sp.psi1) / d.alphaBar - eps1 ^ 2
  let w1Fn := lonW1 d.alphaBar C1; let G := lonG si sp.biABar sp.biBBar x1 d.alphaBar C1
  let A := si.phiBar; let B := si.varphiBar * r; let c0 := (|A + B| - |B - A|) / 2
  have hAB : 0 < A * B := by
    have hphi : 0 < si.phiBar * si.varphiBar := by simpa [hmu] using hdet
    dsimp only [A, B]; nlinarith only [hphi, hr]
  have hc0 : 0 < c0 := by
    have hsq : |B - A| ^ 2 < |A + B| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith only [hAB]
    have : |B - A| < |A + B| := by nlinarith only [hsq, abs_nonneg (A + B), abs_nonneg (B - A)]
    dsimp only [c0]; linarith only [this]
  let M0 := (2 / r) * |si.phiBar| * |sp.biABar| + |sp.biBBar| * |si.phiBar| * (1 + |sp.biABar|) +
    (|si.etaBar| * (1 + |sp.biABar|) + |si.varphiBar| * |sp.biABar|) +
    |si.varphiBar| * (|C1| / r) +
    |sp.biBBar| * (|si.etaBar| * (1 + |sp.biABar|) + |si.varphiBar| * (|sp.biABar| + 2 * r))
  let U0 := max 1 (max (|C2| + 1) (max (2 * (|C1| + 1) / r)
    (max (2 * (|sp.biABar| + 1) / r) ((M0 + 1) / c0))))
  have hU0 : 1 ≤ U0 ∧ |C2| + 1 ≤ U0 ∧ 2 * (|C1| + 1) / r ≤ U0 ∧
      2 * (|sp.biABar| + 1) / r ≤ U0 ∧ (M0 + 1) / c0 ≤ U0 := by
    simp only [U0, le_max_iff, le_rfl, or_true, true_or, and_self]
  have hU0_c2 : |C2| + 1 ≤ U0 ^ 2 := by nlinarith only [hU0.1, hU0.2.1, abs_nonneg C2]
  have hU0_c1 : |C1| + 1 ≤ U0 ^ 2 / d.alphaBar := sq_div_ge_of_r hα hU0.2.2.1
  let Φ : ℝ → ℝ := fun u ↦ w1Fn u * x1 + u * x2'
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ, w1Fn]
    simp only [lonW1_def]
    exact ((Continuous.sqrt (((continuous_pow 2).div_const d.alphaBar).add
      continuous_const)).mul continuous_const).add (continuous_id.mul continuous_const)
  have hΦ_mono : ∀ {a b}, U0 ≤ a → a < b → Φ a < Φ b := fun {a b} ha hab ↦ by
    have ha1 := (lonW1_bounds hα (hU0.1.trans ha) (hU0.2.2.1.trans ha)).1
    have hsq : a ^ 2 < b ^ 2 := by nlinarith only [hU0.1, ha, hab]
    have hw_lt : w1Fn a < w1Fn b := by
      dsimp only [w1Fn]; simp only [lonW1_apply]
      exact Real.sqrt_lt_sqrt ha1.le (by gcongr)
    dsimp only [Φ]
    linarith only [mul_lt_mul_of_pos_right hw_lt hx1, mul_lt_mul_of_pos_right hab hx2]
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Φ U0 / (2 * Real.pi))
  have hk0_gt : Φ U0 < (2 * (k0 : ℝ) + 1 / 2) * Real.pi := by
    linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk0, Real.pi_pos]
  have hUc0 : ∀ {u}, U0 ≤ u → M0 < u * c0 := fun {u} hu ↦
    by linarith only [(div_le_iff₀ hc0).mp (hU0.2.2.2.2.trans hu)]
  have hG_err : ∀ {u}, U0 ≤ u → |G u + u * (A * Real.cos (w1Fn u * x1) * Real.sin (u * x2') +
      B * Real.sin (w1Fn u * x1) * Real.cos (u * x2'))| ≤ M0 := fun {u} hu ↦ by
    have hw := lonW1_bounds hα (hU0.1.trans hu) (hU0.2.2.1.trans hu)
    have hbi2 : |sp.biABar| + 1 ≤ r / 2 * u :=
      by linarith only [(div_le_iff₀ hr).mp (hU0.2.2.2.1.trans hu)]
    exact lonG_mu_zero_err si hmu (hU0.1.trans hu) hr (hbi2.trans hw.2.1) hw.2.1 hw.2.2.1 hw.2.2.2
  have hex : ∀ n : ℕ, ∃ u1 u2, U0 ≤ u1 ∧ u1 < u2 ∧
      Φ u1 = (2 * ((n + k0 : ℕ) : ℝ) + 1 / 2) * Real.pi ∧
      Φ u2 = (2 * ((n + k0 : ℕ) : ℝ) + 3 / 2) * Real.pi ∧ (∃ u ∈ Set.Ioo u1 u2, G u = 0) :=
    fun n ↦ by
      let θ1 := (2 * ((n + k0 : ℕ) : ℝ) + 1 / 2) * Real.pi
      let θ2 := (2 * ((n + k0 : ℕ) : ℝ) + 3 / 2) * Real.pi
      let M := max U0 (θ2 / x2' + 1)
      have hΦ1 : Φ U0 < θ1 := by
        have hk : (k0 : ℝ) ≤ (n + k0 : ℕ) := by exact_mod_cast Nat.le_add_left k0 n
        have hle : (2 * (k0 : ℝ) + 1 / 2) * Real.pi ≤ θ1 := by dsimp only [θ1]; gcongr
        linarith only [hk0_gt, hle]
      have hθ12 : θ1 < θ2 := by dsimp only [θ1, θ2]; linarith [Real.pi_pos]
      have hΦM : θ2 < Φ M := by
        have hM1 : θ2 + x2' ≤ M * x2' := by
          have := mul_le_mul_of_nonneg_right (le_max_right U0 (θ2 / x2' + 1)) hx2.le
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hx2.ne'] at this
        have hwM : 0 ≤ w1Fn M := by dsimp only [w1Fn]; rw [lonW1_apply]; exact Real.sqrt_nonneg _
        dsimp only [Φ]; nlinarith only [hM1, hwM, hx1, hx2]
      obtain ⟨u1, hu1_Icc, hu1_eq⟩ := intermediate_value_Icc (le_max_left _ _)
        hΦ_cont.continuousOn ⟨hΦ1.le, (hθ12.trans hΦM).le⟩
      obtain ⟨u2, hu2_Icc, hu2_eq⟩ := intermediate_value_Icc (le_max_left _ _)
        hΦ_cont.continuousOn ⟨(hΦ1.trans hθ12).le, hΦM.le⟩
      have hu12 : u1 < u2 := by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
        · linarith only [heq ▸ hu2_eq, hu1_eq, hθ12]
        · linarith only [hΦ_mono hu2_Icc.1 hgt, hu1_eq, hu2_eq, hθ12]
      have hsin1 : Real.sin (w1Fn u1 * x1 + u1 * x2') = 1 := by
        change Real.sin (Φ u1) = 1; rw [hu1_eq]; dsimp only [θ1]
        rw [show (2 * ((n + k0 : ℕ) : ℝ) + 1 / 2) * Real.pi =
            Real.pi / 2 + ((2 * (n + k0) : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]; simp [pow_mul]
      have hsin2 : Real.sin (w1Fn u2 * x1 + u2 * x2') = -1 := by
        change Real.sin (Φ u2) = -1; rw [hu2_eq]; dsimp only [θ2]
        rw [show (2 * ((n + k0 : ℕ) : ℝ) + 3 / 2) * Real.pi =
            Real.pi / 2 + ((2 * (n + k0) + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]; simp [pow_add, pow_mul]
      have hGa : (A + B) * G u1 < 0 := by
        simpa using mu_zero_sign_at hAB (by linarith only [hU0.1, hu1_Icc.1])
          (hUc0 hu1_Icc.1) (hG_err hu1_Icc.1) (Or.inl rfl) hsin1
      have hGb : 0 < (A + B) * G u2 := by
        linarith only [mu_zero_sign_at hAB (by linarith only [hU0.1, hu1_Icc.1, hu12])
          (hUc0 (hu1_Icc.1.trans hu12.le)) (hG_err (hu1_Icc.1.trans hu12.le)) (Or.inr rfl) hsin2]
      exact ⟨u1, u2, hu1_Icc.1, hu12, hu1_eq, hu2_eq, exists_root_Ioo_of_mul_neg hu12
        (continuousOn_lonG_Icc si sp.biABar sp.biBBar x1 d.alphaBar C1 hα hU0.1 hU0.2.2.1
          hu1_Icc.1) hGa hGb⟩
  choose u1 u2 hu1_U0 hu12 hΦ1 hΦ2 hroot using hex
  choose u hu_Ioo hu_G using fun n ↦ hroot n
  refine infinite_of_lon_roots d sp si eps1 eps2 U0 hU0.1 hU0_c2 hU0_c1 u
    (fun n ↦ (hu1_U0 n).trans (hu_Ioo n).1.le) (fun n ↦ ?_) hu_G
  have hlt_u2_u1 : u2 n < u1 (n + 1) := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · have hlt := congrArg Φ heq
      rw [hΦ2 n, hΦ1 (n + 1)] at hlt; push_cast at hlt; linarith [Real.pi_pos]
    · have hlt := hΦ_mono (hu1_U0 (n + 1)) hgt
      rw [hΦ2 n, hΦ1 (n + 1)] at hlt; push_cast at hlt; linarith [Real.pi_pos]
  exact ((hu_Ioo n).2.trans hlt_u2_u1).trans (hu_Ioo (n + 1)).1

end Papers.arxiv_2511_07453
