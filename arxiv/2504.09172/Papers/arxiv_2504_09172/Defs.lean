module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Zhiwen Xiong, Xu Xu, https://arxiv.org/abs/2504.09172 (v1, (c) 2025
   authors, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no
   author endorsement implied (see README.md). -/
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv

/-!
# Foundations for Generalized Hyperbolic Circle Patterns and Curvature Flows

Shared geometric, combinatorial, variational, and dynamical-systems foundations for Zhiwen Xiong
and Xu Xu, *Generalized circle patterns on surfaces with cusps*, arXiv:2504.09172
(`20250412.tex`), supporting both the `(1, 1, 0)` theory
(Sections 2–3) and the `(0, 0, δ)` theory (Sections 4–5).

## Main declarations

- `GeneralizedCirclePattern.angleInterval`, `GeneralizedCirclePattern.radiusInterval`:
  open parameter intervals $\mathring{I}_\delta$ and $J_\mu$.
- `GeneralizedCirclePattern.arccot`, `GeneralizedCirclePattern.uOfRadius`,
  `GeneralizedCirclePattern.radiusOfU`, `GeneralizedCirclePattern.negOrthant`,
  `GeneralizedCirclePattern.uVecOfRadius`, `GeneralizedCirclePattern.radiusVecOfU`: principal
  arccotangent $\pi / 2 - \arctan x \in (0, \pi)$ and conformal coordinate $u = -2 e^{-r}$.
- `GeneralizedCirclePattern.CellularSurface`, `GeneralizedCirclePattern.combCurvatureFromAngles`,
  `GeneralizedCirclePattern.sum_combCurvatureFromAngles_eq`,
  `GeneralizedCirclePattern.sum_combCurvatureFromAngles_lt`,
  `GeneralizedCirclePattern.surfacePotentialFromEdges`: cellular surface incidence data,
  combinatorial curvature, face-edge double counting, and surface potential assembly.
- `GeneralizedCirclePattern.strictConvexOn_of_negDef_jacobian`,
  `GeneralizedCirclePattern.isOpen_image_of_negDef_jacobian`,
  `GeneralizedCirclePattern.contDiffOn_invFunOn_of_negDef_jacobian`: Guo–Luo variational convexity,
  injectivity, and smooth open-embedding bridge.
- `GeneralizedCirclePattern.isBounded_sublevel_of_strictConvexOn`,
  `GeneralizedCirclePattern.exists_compact_iccBox_subset_negOrthant`: sublevel coercivity and
  compact box trapping in $(-\infty, 0)^F$.
- `GeneralizedCirclePattern.ricciEnergy`, `GeneralizedCirclePattern.calabiEnergy`,
  `GeneralizedCirclePattern.ricciFlowField`, `GeneralizedCirclePattern.calabiFlowField`,
  `GeneralizedCirclePattern.radiusFlowField`,
  `GeneralizedCirclePattern.existsUnique_globalForwardODESol_of_lyapunov_trap`,
  `GeneralizedCirclePattern.isGlobalForwardODESol_radiusFlowField_iff`,
  `GeneralizedCirclePattern.exists_radius_exp_decay_of_uVec_exp_decay`,
  `GeneralizedCirclePattern.le_of_local_deriv_neg`,
  `GeneralizedCirclePattern.eq_zero_of_isGlobalForwardODESol_tendsto`,
  `GeneralizedCirclePattern.eq_zero_of_isGlobalForwardODESol_exp_decay`,
  `GeneralizedCirclePattern.eq_zero_of_isGlobalForwardODESol_map_exp_decay`: combinatorial
  Ricci/Calabi energies and flows, global ODE convergence, coordinate transfer, upper-barrier, and
  necessity bridges.

## Source correspondence

- Section 1 parameter intervals $\mathring{I}_\delta, J_\mu$: `angleInterval`, `radiusInterval`.
- Section 1 cellular incidence and generalized combinatorial curvature (lines 100–125):
  `CellularSurface`, `combCurvatureFromAngles`.
- `\label{Thm: GL}` (Theorem 1.2): `strictConvexOn_of_negDef_jacobian`, `injOn_of_negDef_jacobian`,
  `isOpen_image_of_negDef_jacobian`, `contDiffOn_invFunOn_of_negDef_jacobian`.
- `\label{defn of comb flows}`, `\label{Eq: CRF}`, `\label{Eq: CCF}` (Definition 1.4):
  `genRadiusFlowFactor`, `ricciEnergy`, `calabiEnergy`, `ricciFlowField`, `calabiFlowField`,
  `radiusFlowField`, `isGlobalForwardODESol_radiusFlowField_iff`.

-/
@[expose] public section
namespace Papers.arxiv_2504_09172
namespace GeneralizedCirclePattern
open Set Filter
open scoped Topology
noncomputable section
/-! ### 1. Type-Dependent Angle and Radius Parameter Intervals -/

/-- Open generalized intersection-angle interval $\mathring{I}_\delta$: `(0, π)` when `δ = 1`
and `(0, ∞)` otherwise (`δ = 0` or `δ = -1`). -/
def angleInterval (δ : ℤ) : Set ℝ := if δ = 1 then Set.Ioo 0 Real.pi else Set.Ioi 0

theorem angleInterval_def (δ : ℤ) :
    angleInterval δ = if δ = 1 then Set.Ioo 0 Real.pi else Set.Ioi 0 := rfl
@[simp, grind =] theorem angleInterval_one : angleInterval 1 = Set.Ioo 0 Real.pi := by
  simp [angleInterval_def]

/-- For `δ ≠ 1`, `angleInterval δ` equals `(0, ∞)`. -/
@[grind =] theorem angleInterval_of_ne_one {δ : ℤ} (hδ : δ ≠ 1) : angleInterval δ = Set.Ioi 0 := by
  simp [angleInterval_def, hδ]

@[simp, grind =] theorem angleInterval_zero : angleInterval 0 = Set.Ioi 0 := rfl
@[simp, grind =] theorem angleInterval_neg_one : angleInterval (-1) = Set.Ioi 0 := rfl
@[simp, grind =] theorem mem_angleInterval_iff {δ : ℤ} {θ : ℝ} :
    θ ∈ angleInterval δ ↔ 0 < θ ∧ (δ = 1 → θ < Real.pi) := by
  by_cases h : δ = 1 <;> simp [angleInterval_def, h]

/-- Every angle in `angleInterval δ` is strictly positive. -/
theorem pos_of_mem_angleInterval {δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ) : 0 < θ :=
  (mem_angleInterval_iff.mp hθ).1

/-- Every angle in `angleInterval 1` is strictly less than `π`. -/
theorem lt_pi_of_mem_angleInterval_one {θ : ℝ} (hθ : θ ∈ angleInterval 1) : θ < Real.pi := hθ.2

/-- `angleInterval δ` is open in `ℝ`. -/
theorem isOpen_angleInterval (δ : ℤ) : IsOpen (angleInterval δ) := by
  by_cases h : δ = 1 <;> simp [angleInterval_def, h, isOpen_Ioo, isOpen_Ioi]

/-- `angleInterval δ` is convex in `ℝ`. -/
theorem convex_angleInterval (δ : ℤ) : Convex ℝ (angleInterval δ) := by
  by_cases h : δ = 1 <;> simp [angleInterval_def, h, convex_Ioo, convex_Ioi]

/-- `angleInterval δ` is nonempty. -/
theorem nonempty_angleInterval (δ : ℤ) : (angleInterval δ).Nonempty :=
  ⟨Real.pi / 2, mem_angleInterval_iff.mpr ⟨half_pos Real.pi_pos, fun _ ↦ by linarith [Real.pi_pos]⟩⟩

/-- Generalized radius parameter domain $J_\mu$: `Set.univ` when `μ = 0` and `(0, ∞)` otherwise. -/
def radiusInterval (μ : ℤ) : Set ℝ := if μ = 0 then Set.univ else Set.Ioi 0
theorem radiusInterval_def (μ : ℤ) :
    radiusInterval μ = if μ = 0 then Set.univ else Set.Ioi 0 := rfl
@[simp, grind =] theorem radiusInterval_zero : radiusInterval 0 = Set.univ := rfl

/-- For `μ ≠ 0`, `radiusInterval μ` equals `(0, ∞)`. -/
@[grind =] theorem radiusInterval_of_ne_zero {μ : ℤ} (hμ : μ ≠ 0) :
    radiusInterval μ = Set.Ioi 0 := by simp [radiusInterval_def, hμ]

@[simp, grind =] theorem radiusInterval_one : radiusInterval 1 = Set.Ioi 0 := rfl
@[simp, grind =] theorem radiusInterval_neg_one : radiusInterval (-1) = Set.Ioi 0 := rfl
@[simp, grind =] theorem mem_radiusInterval_iff {μ : ℤ} {r : ℝ} :
    r ∈ radiusInterval μ ↔ (μ ≠ 0 → 0 < r) := by
  by_cases h : μ = 0 <;> simp [radiusInterval_def, h]

/-- `radiusInterval μ` is open in `ℝ`. -/
theorem isOpen_radiusInterval (μ : ℤ) : IsOpen (radiusInterval μ) := by
  by_cases h : μ = 0 <;> simp [radiusInterval_def, h, isOpen_univ, isOpen_Ioi]

/-- `radiusInterval μ` is convex in `ℝ`. -/
theorem convex_radiusInterval (μ : ℤ) : Convex ℝ (radiusInterval μ) := by
  by_cases h : μ = 0 <;> simp [radiusInterval_def, h, convex_univ, convex_Ioi]

/-- `radiusInterval μ` is nonempty. -/
theorem nonempty_radiusInterval (μ : ℤ) : (radiusInterval μ).Nonempty :=
  ⟨1, mem_radiusInterval_iff.mpr fun _ ↦ zero_lt_one⟩

/-! ### 2. Principal Arccotangent and Conformal-Radius Diffeomorphism -/

/-- Smooth principal arccotangent `x ↦ π / 2 - arctan x`, taking values in `(0, π)`. -/
def arccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x
theorem arccot_def (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := rfl
@[simp, grind =] theorem arccot_zero : arccot 0 = Real.pi / 2 := by simp [arccot_def]

/-- `arccot x` is strictly positive for every `x : ℝ`. -/
theorem arccot_pos (x : ℝ) : 0 < arccot x := sub_pos.mpr (Real.arctan_lt_pi_div_two x)

/-- `arccot x` is strictly less than `π` for every `x : ℝ`. -/
theorem arccot_lt_pi (x : ℝ) : arccot x < Real.pi := by
  have h := Real.neg_pi_div_two_lt_arctan x; rw [arccot_def]; linarith

/-- `arccot x` lies in `(0, π)` for every `x : ℝ`. -/
theorem mem_Ioo_arccot (x : ℝ) : arccot x ∈ Set.Ioo 0 Real.pi := ⟨arccot_pos x, arccot_lt_pi x⟩

/-- Sine of `arccot x`: `sin (arccot x) = 1 / √(1 + x ^ 2)`. -/
theorem sin_arccot (x : ℝ) : Real.sin (arccot x) = 1 / Real.sqrt (1 + x ^ 2) := by
  rw [arccot_def, Real.sin_pi_div_two_sub, Real.cos_arctan]

/-- Cosine of `arccot x`: `cos (arccot x) = x / √(1 + x ^ 2)`. -/
theorem cos_arccot (x : ℝ) : Real.cos (arccot x) = x / Real.sqrt (1 + x ^ 2) := by
  rw [arccot_def, Real.cos_pi_div_two_sub, Real.sin_arctan]

@[simp, grind =] theorem cot_arccot (x : ℝ) : Real.cot (arccot x) = x := by
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cot_eq_cos_div_sin, cos_arccot, sin_arccot]; field_simp [hpos.ne']

/-- Left-inverse identity `arccot (cot θ) = θ` for `θ ∈ (0, π)`. -/
theorem arccot_cot {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : arccot (Real.cot θ) = θ := by
  have htan : Real.cot θ = Real.tan (Real.pi / 2 - θ) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_two_sub]
  rw [arccot_def, htan, Real.arctan_tan (by linarith [hθ.2]) (by linarith [hθ.1])]; ring

/-- Reflection identity `arccot (-x) = π - arccot x`. -/
theorem arccot_neg (x : ℝ) : arccot (-x) = Real.pi - arccot x := by
  rw [arccot_def, arccot_def, Real.arctan_neg]; ring

/-- `arccot` is strictly decreasing on `ℝ`. -/
theorem strictAnti_arccot : StrictAnti arccot := fun _ _ hxy ↦
  sub_lt_sub_left (Real.arctan_strictMono hxy) (Real.pi / 2)

/-- `arccot` is injective on `ℝ`. -/
theorem arccot_injective : Function.Injective arccot := strictAnti_arccot.injective
@[simp, grind =] theorem arccot_lt_arccot_iff {x y : ℝ} : arccot x < arccot y ↔ y < x :=
  strictAnti_arccot.lt_iff_gt
@[simp, grind =] theorem arccot_inj {x y : ℝ} : arccot x = arccot y ↔ x = y :=
  arccot_injective.eq_iff

/-- `arccot` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_arccot : ContDiff ℝ ⊤ arccot := contDiff_const.sub Real.contDiff_arctan

/-- `arccot` is continuous on `ℝ`. -/
theorem continuous_arccot : Continuous arccot := contDiff_arccot.continuous

/-- Derivative of `arccot`: `d/dx (arccot x) = -1 / (1 + x ^ 2)`. -/
theorem hasDerivAt_arccot (x : ℝ) : HasDerivAt arccot (-1 / (1 + x ^ 2)) x :=
  ((hasDerivAt_const x (Real.pi / 2)).sub (Real.hasDerivAt_arctan x)).congr_deriv (by ring)

/-- Limit `lim_{x → +∞} arccot x = 0`. -/
theorem tendsto_arccot_atTop : Tendsto arccot atTop (𝓝 0) := by
  rw [← sub_self (Real.pi / 2), show arccot = fun x ↦ Real.pi / 2 - Real.arctan x from rfl]
  exact tendsto_const_nhds.sub (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1

/-- Limit `lim_{x → -∞} arccot x = π`. -/
theorem tendsto_arccot_atBot : Tendsto arccot atBot (𝓝 Real.pi) := by
  have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  rw [← hpi, show arccot = fun x ↦ Real.pi / 2 - Real.arctan x from rfl]
  exact tendsto_const_nhds.sub (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1

/-- Conformal coordinate `u = -2 e^{-r} ∈ (-∞, 0)` associated to a generalized radius `r : ℝ`. -/
def uOfRadius (r : ℝ) : ℝ := -2 * Real.exp (-r)
theorem uOfRadius_def (r : ℝ) : uOfRadius r = -2 * Real.exp (-r) := rfl

/-- Inverse radius coordinate `r = -log (-u / 2)` for `u ∈ (-∞, 0)`. -/
def radiusOfU (u : ℝ) : ℝ := -Real.log (-u / 2)
theorem radiusOfU_def (u : ℝ) : radiusOfU u = -Real.log (-u / 2) := rfl

/-- `uOfRadius r` is strictly negative for every `r : ℝ`. -/
theorem uOfRadius_neg (r : ℝ) : uOfRadius r < 0 := by
  rw [uOfRadius_def]; linarith [Real.exp_pos (-r)]

/-- `uOfRadius r` is nonzero for every `r : ℝ`. -/
theorem uOfRadius_ne_zero (r : ℝ) : uOfRadius r ≠ 0 := (uOfRadius_neg r).ne

/-- Algebraic identity `exp (-r) = -uOfRadius r / 2`. -/
theorem exp_neg_eq_neg_uOfRadius_div_two (r : ℝ) : Real.exp (-r) = -uOfRadius r / 2 := by
  rw [uOfRadius_def]; ring

/-- Algebraic identity `exp r = -2 / uOfRadius r`. -/
theorem exp_eq_neg_two_div_uOfRadius (r : ℝ) : Real.exp r = -2 / uOfRadius r := by
  rw [uOfRadius_def, Real.exp_neg]; field_simp [(Real.exp_pos (-r)).ne', (Real.exp_pos r).ne']

@[simp, grind =] theorem radiusOfU_uOfRadius (r : ℝ) : radiusOfU (uOfRadius r) = r := by
  rw [radiusOfU_def, uOfRadius_def, show -(-2 * Real.exp (-r)) / 2 = Real.exp (-r) by ring,
    Real.log_exp, neg_neg]

/-- Right-inverse identity `uOfRadius (radiusOfU u) = u` for `u < 0`. -/
theorem uOfRadius_radiusOfU {u : ℝ} (hu : u < 0) : uOfRadius (radiusOfU u) = u := by
  rw [uOfRadius_def, radiusOfU_def, neg_neg, Real.exp_log (by linarith : 0 < -u / 2)]; ring

/-- `uOfRadius` is strictly increasing on `ℝ`. -/
theorem strictMono_uOfRadius : StrictMono uOfRadius := fun r₁ r₂ hlt ↦ by
  rw [uOfRadius_def, uOfRadius_def]; linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]

/-- `uOfRadius` is injective on `ℝ`. -/
theorem uOfRadius_injective : Function.Injective uOfRadius := strictMono_uOfRadius.injective
@[simp, grind =] theorem uOfRadius_lt_uOfRadius_iff {r₁ r₂ : ℝ} :
    uOfRadius r₁ < uOfRadius r₂ ↔ r₁ < r₂ := strictMono_uOfRadius.lt_iff_lt
@[simp, grind =] theorem uOfRadius_inj {r₁ r₂ : ℝ} : uOfRadius r₁ = uOfRadius r₂ ↔ r₁ = r₂ :=
  uOfRadius_injective.eq_iff

/-- `radiusOfU` is strictly increasing on `(-∞, 0)`. -/
theorem strictMonoOn_radiusOfU : StrictMonoOn radiusOfU (Set.Iio 0) := fun _ _ u₂ hu₂ hlt ↦ by
  rw [radiusOfU_def, radiusOfU_def, neg_lt_neg_iff]
  exact Real.log_lt_log (by linarith [mem_Iio.mp hu₂]) (by linarith)

/-- `uOfRadius` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_uOfRadius : ContDiff ℝ ⊤ uOfRadius :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)

/-- `uOfRadius` is continuous on `ℝ`. -/
theorem continuous_uOfRadius : Continuous uOfRadius := contDiff_uOfRadius.continuous

/-- `radiusOfU` is real-analytic (`ContDiffAt ℝ ⊤`) at every `u < 0`. -/
theorem contDiffAt_radiusOfU {u : ℝ} (hu : u < 0) : ContDiffAt ℝ ⊤ radiusOfU u :=
  ((Real.contDiffAt_log.mpr (by linarith : -u / 2 ≠ 0)).comp u
    (contDiff_id.neg.div_const 2).contDiffAt).neg

/-- `radiusOfU` is real-analytic (`ContDiffOn ℝ ⊤`) on `(-∞, 0)`. -/
theorem contDiffOn_radiusOfU : ContDiffOn ℝ ⊤ radiusOfU (Set.Iio 0) :=
  fun _ hu ↦ (contDiffAt_radiusOfU hu).contDiffWithinAt

/-- `radiusOfU` is continuous on `(-∞, 0)`. -/
theorem continuousOn_radiusOfU : ContinuousOn radiusOfU (Set.Iio 0) :=
  contDiffOn_radiusOfU.continuousOn

/-- Derivative of `uOfRadius`: `d/dr (-2 e^{-r}) = 2 e^{-r}`. -/
theorem hasDerivAt_uOfRadius (r : ℝ) : HasDerivAt uOfRadius (2 * Real.exp (-r)) r :=
  (((hasDerivAt_id r).neg.exp).const_mul (-2)).congr_deriv (by simp)

/-- Derivative of `radiusOfU` at `u < 0`: `d/du (-log (-u / 2)) = -1 / u`. -/
theorem hasDerivAt_radiusOfU {u : ℝ} (hu : u < 0) : HasDerivAt radiusOfU (-1 / u) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) u :=
    (((hasDerivAt_id u).neg).div_const 2).congr_deriv (by simp)
  exact (hd.log (by linarith : -u / 2 ≠ 0)).neg.congr_deriv (by field_simp [hu.ne])

private lemma abs_radiusOfU_sub_le_of_lt {u₁ u₂ ε : ℝ} (hε : 0 < ε) (hu₂ : u₂ ≤ -ε)
    (hlt : u₁ < u₂) : |radiusOfU u₁ - radiusOfU u₂| ≤ (1 / ε) * |u₁ - u₂| := by
  have hsub : Icc u₁ u₂ ⊆ Iio (0 : ℝ) := fun x hx ↦ mem_Iio.mpr (by linarith [hx.2])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope radiusOfU (fun x ↦ -1 / x) hlt
    (continuousOn_radiusOfU.mono hsub)
    (fun x hx ↦ hasDerivAt_radiusOfU (hsub (Ioo_subset_Icc_self hx)))
  have hbound : -1 / c ≤ 1 / ε := by
    rw [show -1 / c = 1 / (-c) by ring]; exact one_div_le_one_div_of_le hε (by linarith [hc.2])
  have hdiff : radiusOfU u₂ - radiusOfU u₁ = (-1 / c) * (u₂ - u₁) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMonoOn_radiusOfU (hsub ⟨le_rfl, hlt.le⟩)
    (hsub ⟨hlt.le, le_rfl⟩) hlt)), abs_sub_comm u₁ u₂, abs_of_pos (sub_pos.mpr hlt), hdiff]
  exact mul_le_mul_of_nonneg_right hbound (sub_pos.mpr hlt).le

/-- Mean-value Lipschitz estimate for `radiusOfU` on `(-∞, -ε]`. -/
theorem abs_radiusOfU_sub_le {u₁ u₂ ε : ℝ} (hε : 0 < ε) (hu₁ : u₁ ≤ -ε) (hu₂ : u₂ ≤ -ε) :
    |radiusOfU u₁ - radiusOfU u₂| ≤ (1 / ε) * |u₁ - u₂| := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact abs_radiusOfU_sub_le_of_lt hε hu₂ hlt
  · simp
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]; exact abs_radiusOfU_sub_le_of_lt hε hu₁ hgt

/-- Limit `lim_{r → +∞} uOfRadius r = 0`. -/
theorem tendsto_uOfRadius_atTop : Tendsto uOfRadius atTop (𝓝 0) := by
  rw [← mul_zero (-2 : ℝ), show uOfRadius = fun r ↦ -2 * Real.exp (-r) from rfl]
  exact tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Limit `lim_{r → -∞} uOfRadius r = -∞`. -/
theorem tendsto_uOfRadius_atBot : Tendsto uOfRadius atBot atBot :=
  Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)

/-- Admissible conformal-coordinate negative orthant $U = (-\infty, 0)^F$. -/
def negOrthant (F : Type*) : Set (F → ℝ) := {u | ∀ f, u f < 0}
theorem negOrthant_def (F : Type*) : negOrthant F = {u | ∀ f, u f < 0} := rfl
@[simp, grind =] theorem mem_negOrthant_iff {F : Type*} {u : F → ℝ} :
    u ∈ negOrthant F ↔ ∀ f, u f < 0 := Iff.rfl

/-- `negOrthant F` is open in `F → ℝ` when `F` is finite. -/
theorem isOpen_negOrthant (F : Type*) [Finite F] : IsOpen (negOrthant F) := by
  rw [show negOrthant F = ⋂ f : F, (fun u : F → ℝ ↦ u f) ⁻¹' Set.Iio 0 by ext u; simp]
  exact isOpen_iInter_of_finite fun f ↦ isOpen_Iio.preimage (continuous_apply f)

/-- `negOrthant F` is convex in `F → ℝ`. -/
theorem convex_negOrthant (F : Type*) : Convex ℝ (negOrthant F) := by
  intro u hu v hv a b ha hb hab f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hv f
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos (hu f))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv f).le)

/-- `negOrthant F` is nonempty (`fun _ ↦ -1 ∈ negOrthant F`). -/
theorem nonempty_negOrthant (F : Type*) : (negOrthant F).Nonempty :=
  ⟨fun _ ↦ -1, fun _ ↦ neg_one_lt_zero⟩

/-- Coordinatewise conformal map `r ↦ (f ↦ -2 e^{-r_f})` from `F → ℝ` into `negOrthant F`. -/
def uVecOfRadius {F : Type*} (r : F → ℝ) (f : F) : ℝ := uOfRadius (r f)
theorem uVecOfRadius_def {F : Type*} (r : F → ℝ) : uVecOfRadius r = fun f ↦ uOfRadius (r f) := rfl
@[simp, grind =] theorem uVecOfRadius_apply {F : Type*} (r : F → ℝ) (f : F) :
    uVecOfRadius r f = uOfRadius (r f) := rfl

/-- Coordinatewise inverse radius map `u ↦ (f ↦ -log (-u_f / 2))` on `negOrthant F`. -/
def radiusVecOfU {F : Type*} (u : F → ℝ) (f : F) : ℝ := radiusOfU (u f)
theorem radiusVecOfU_def {F : Type*} (u : F → ℝ) : radiusVecOfU u = fun f ↦ radiusOfU (u f) := rfl
@[simp, grind =] theorem radiusVecOfU_apply {F : Type*} (u : F → ℝ) (f : F) :
    radiusVecOfU u f = radiusOfU (u f) := rfl

/-- `uVecOfRadius r` belongs to `negOrthant F` for every `r : F → ℝ`. -/
theorem uVecOfRadius_mem_negOrthant {F : Type*} (r : F → ℝ) : uVecOfRadius r ∈ negOrthant F :=
  fun f ↦ uOfRadius_neg (r f)
@[simp, grind =] theorem radiusVecOfU_uVecOfRadius {F : Type*} (r : F → ℝ) :
    radiusVecOfU (uVecOfRadius r) = r := funext fun f ↦ radiusOfU_uOfRadius (r f)

/-- Right-inverse identity `uVecOfRadius (radiusVecOfU u) = u` on `negOrthant F`. -/
theorem uVecOfRadius_radiusVecOfU {F : Type*} {u : F → ℝ} (hu : u ∈ negOrthant F) :
    uVecOfRadius (radiusVecOfU u) = u := funext fun f ↦ uOfRadius_radiusOfU (hu f)

/-- `uVecOfRadius` is injective on `F → ℝ`. -/
theorem uVecOfRadius_injective (F : Type*) : Function.Injective (uVecOfRadius (F := F)) :=
  fun _ _ h ↦ funext fun f ↦ uOfRadius_injective (congrFun h f)

/-- Unique existence of `r : F → ℝ` satisfying `P (uVecOfRadius r)` is equivalent to unique
existence of `u ∈ negOrthant F` satisfying `P u`. -/
theorem existsUnique_uVecOfRadius_iff {F : Type*} (P : (F → ℝ) → Prop) :
    (∃! r : F → ℝ, P (uVecOfRadius r)) ↔ (∃! u : F → ℝ, u ∈ negOrthant F ∧ P u) := by
  constructor
  · rintro ⟨r, hPr, huniq⟩
    refine ⟨uVecOfRadius r, ⟨uVecOfRadius_mem_negOrthant r, hPr⟩, fun u ⟨hu, hPu⟩ ↦ ?_⟩
    rw [← uVecOfRadius_radiusVecOfU hu, huniq (radiusVecOfU u)
      (by dsimp only; rwa [uVecOfRadius_radiusVecOfU hu])]
  · rintro ⟨u, ⟨hu, hPu⟩, huniq⟩
    refine ⟨radiusVecOfU u, by dsimp only; rwa [uVecOfRadius_radiusVecOfU hu], fun r hPr ↦ ?_⟩
    rw [← radiusVecOfU_uVecOfRadius r, huniq (uVecOfRadius r) ⟨uVecOfRadius_mem_negOrthant r, hPr⟩]

/-! ### 3. Abstract Cellular Surface Decomposition and Combinatorial Curvature -/

/-- A cellular decomposition of a surface with vertex type `V`, edge type `E`, and face type `F`,
recording the two endpoint vertices and two incident faces of every edge, with every face incident
to at least one edge. -/
@[ext]
structure CellularSurface (V E F : Type*) where
  /-- Left endpoint vertex of an edge. -/
  endLeft : E → V
  /-- Right endpoint vertex of an edge. -/
  endRight : E → V
  /-- Left incident face of an edge. -/
  faceLeft : E → F
  /-- Right incident face of an edge. -/
  faceRight : E → F
  /-- Every face is incident to at least one edge. -/
  face_incident : ∀ f : F, ∃ e : E, faceLeft e = f ∨ faceRight e = f

/-- Concrete nontrivial two-face, three-edge theta-graph cellular surface on `Fin 2`. -/
@[simps]
def twoFaceSurface : CellularSurface (Fin 2) (Fin 3) (Fin 2) where
  endLeft _ := 0
  endRight _ := 1
  faceLeft _ := 0
  faceRight _ := 1
  face_incident f := ⟨0, by fin_cases f <;> simp⟩

/-- Concrete nontrivial three-face, three-edge banana cellular decomposition of the sphere. -/
@[simps]
def threeFaceSurface : CellularSurface (Fin 2) (Fin 3) (Fin 3) where
  endLeft _ := 0
  endRight _ := 1
  faceLeft e := e
  faceRight e := e + 1
  face_incident f := ⟨f, Or.inl rfl⟩

section SurfaceEdges

variable {V E F : Type*} [Fintype E] [DecidableEq F]

/-- Edges of `S` incident to at least one face in `F'`. -/
def CellularSurface.incidentEdges (S : CellularSurface V E F) (F' : Finset F) : Finset E :=
  Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∨ S.faceRight e ∈ F'
theorem CellularSurface.incidentEdges_def (S : CellularSurface V E F) (F' : Finset F) :
    S.incidentEdges F' = Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∨ S.faceRight e ∈ F' := rfl
@[simp, grind =] theorem CellularSurface.mem_incidentEdges_iff (S : CellularSurface V E F)
    (F' : Finset F) (e : E) :
    e ∈ S.incidentEdges F' ↔ S.faceLeft e ∈ F' ∨ S.faceRight e ∈ F' := by simp [incidentEdges_def]

/-- Interior edges of `F'`: edges whose both incident faces belong to `F'`. -/
def CellularSurface.interiorEdges (S : CellularSurface V E F) (F' : Finset F) : Finset E :=
  Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∧ S.faceRight e ∈ F'
theorem CellularSurface.interiorEdges_def (S : CellularSurface V E F) (F' : Finset F) :
    S.interiorEdges F' = Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∧ S.faceRight e ∈ F' := rfl
@[simp, grind =] theorem CellularSurface.mem_interiorEdges_iff (S : CellularSurface V E F)
    (F' : Finset F) (e : E) :
    e ∈ S.interiorEdges F' ↔ S.faceLeft e ∈ F' ∧ S.faceRight e ∈ F' := by simp [interiorEdges_def]

/-- Left-boundary edges of `F'`: edges with `faceLeft e ∈ F'` and `faceRight e ∉ F'`. -/
def CellularSurface.leftBdryEdges (S : CellularSurface V E F) (F' : Finset F) : Finset E :=
  Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∧ S.faceRight e ∉ F'
theorem CellularSurface.leftBdryEdges_def (S : CellularSurface V E F) (F' : Finset F) :
    S.leftBdryEdges F' = Finset.univ.filter fun e ↦ S.faceLeft e ∈ F' ∧ S.faceRight e ∉ F' := rfl
@[simp, grind =] theorem CellularSurface.mem_leftBdryEdges_iff (S : CellularSurface V E F)
    (F' : Finset F) (e : E) :
    e ∈ S.leftBdryEdges F' ↔ S.faceLeft e ∈ F' ∧ S.faceRight e ∉ F' := by simp [leftBdryEdges_def]

/-- Right-boundary edges of `F'`: edges with `faceLeft e ∉ F'` and `faceRight e ∈ F'`. -/
def CellularSurface.rightBdryEdges (S : CellularSurface V E F) (F' : Finset F) : Finset E :=
  Finset.univ.filter fun e ↦ S.faceLeft e ∉ F' ∧ S.faceRight e ∈ F'
theorem CellularSurface.rightBdryEdges_def (S : CellularSurface V E F) (F' : Finset F) :
    S.rightBdryEdges F' = Finset.univ.filter fun e ↦ S.faceLeft e ∉ F' ∧ S.faceRight e ∈ F' := rfl
@[simp, grind =] theorem CellularSurface.mem_rightBdryEdges_iff (S : CellularSurface V E F)
    (F' : Finset F) (e : E) : e ∈ S.rightBdryEdges F' ↔ S.faceLeft e ∉ F' ∧ S.faceRight e ∈ F' := by
  simp [rightBdryEdges_def]

/-- For every nonempty face subset `F'`, `S.incidentEdges F'` is nonempty. -/
theorem CellularSurface.incidentEdges_nonempty (S : CellularSurface V E F) {F' : Finset F}
    (hF' : F'.Nonempty) : (S.incidentEdges F').Nonempty := by
  obtain ⟨f, hf⟩ := hF'; obtain ⟨e, he⟩ := S.face_incident f
  exact ⟨e, (S.mem_incidentEdges_iff F' e).mpr
    (he.imp (fun h ↦ by rw [h]; exact hf) (fun h ↦ by rw [h]; exact hf))⟩

/-- Interior edges and left-boundary edges of `F'` are disjoint. -/
theorem CellularSurface.disjoint_interiorEdges_leftBdryEdges (S : CellularSurface V E F)
    (F' : Finset F) : Disjoint (S.interiorEdges F') (S.leftBdryEdges F') :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (S.mem_leftBdryEdges_iff F' _).mp h₂ |>.2
    ((S.mem_interiorEdges_iff F' _).mp h₁).2

/-- Interior edges and right-boundary edges of `F'` are disjoint. -/
theorem CellularSurface.disjoint_interiorEdges_rightBdryEdges (S : CellularSurface V E F)
    (F' : Finset F) : Disjoint (S.interiorEdges F') (S.rightBdryEdges F') :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (S.mem_rightBdryEdges_iff F' _).mp h₂ |>.1
    ((S.mem_interiorEdges_iff F' _).mp h₁).1

/-- Left-boundary edges and right-boundary edges of `F'` are disjoint. -/
theorem CellularSurface.disjoint_leftBdryEdges_rightBdryEdges (S : CellularSurface V E F)
    (F' : Finset F) : Disjoint (S.leftBdryEdges F') (S.rightBdryEdges F') :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (S.mem_rightBdryEdges_iff F' _).mp h₂ |>.1
    ((S.mem_leftBdryEdges_iff F' _).mp h₁).1

/-- Partition of `S.incidentEdges F'` into interior, left-boundary, and right-boundary edges. -/
theorem CellularSurface.interiorEdges_union_bdryEdges [DecidableEq E] (S : CellularSurface V E F)
    (F' : Finset F) :
    S.interiorEdges F' ∪ S.leftBdryEdges F' ∪ S.rightBdryEdges F' = S.incidentEdges F' := by
  ext e; simp only [Finset.mem_union, mem_interiorEdges_iff, mem_leftBdryEdges_iff,
    mem_rightBdryEdges_iff, mem_incidentEdges_iff]
  by_cases hL : S.faceLeft e ∈ F' <;> by_cases hR : S.faceRight e ∈ F' <;> simp [hL, hR]

/-- Cardinality decomposition `|E'| = |E_int| + |E_left| + |E_right|`. -/
theorem CellularSurface.card_incidentEdges_eq (S : CellularSurface V E F) (F' : Finset F) :
    (S.incidentEdges F').card =
      (S.interiorEdges F').card + (S.leftBdryEdges F').card + (S.rightBdryEdges F').card := by
  classical
  rw [← S.interiorEdges_union_bdryEdges F', Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint (S.disjoint_interiorEdges_leftBdryEdges F')]
  exact Finset.disjoint_union_left.mpr
    ⟨S.disjoint_interiorEdges_rightBdryEdges F', S.disjoint_leftBdryEdges_rightBdryEdges F'⟩

/-- Generalized combinatorial curvature $K_f(x) = \sum_{e < f} 2 \beta_{(e, f)}(x)$ assembled from
left/right edge corner angles `β₁, β₂ : E → (F → ℝ) → ℝ`. -/
def combCurvatureFromAngles (S : CellularSurface V E F)
    (β₁ β₂ : E → (F → ℝ) → ℝ) (x : F → ℝ) (f : F) : ℝ :=
  ∑ e : E, ((if S.faceLeft e = f then 2 * β₁ e x else 0) +
    (if S.faceRight e = f then 2 * β₂ e x else 0))
theorem combCurvatureFromAngles_def (S : CellularSurface V E F)
    (β₁ β₂ : E → (F → ℝ) → ℝ) (x : F → ℝ) (f : F) :
    combCurvatureFromAngles S β₁ β₂ x f =
      ∑ e : E, ((if S.faceLeft e = f then 2 * β₁ e x else 0) +
        (if S.faceRight e = f then 2 * β₂ e x else 0)) := rfl

/-- Strictly positive corner angles yield strictly positive combinatorial curvature. -/
theorem combCurvatureFromAngles_pos (S : CellularSurface V E F)
    {β₁ β₂ : E → (F → ℝ) → ℝ} {x : F → ℝ}
    (hβ₁ : ∀ e, 0 < β₁ e x) (hβ₂ : ∀ e, 0 < β₂ e x) (f : F) :
    0 < combCurvatureFromAngles S β₁ β₂ x f := by
  obtain ⟨e₀, he₀⟩ := S.face_incident f
  refine Finset.sum_pos' (fun e _ ↦ add_nonneg ?_ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · split_ifs <;> linarith [hβ₁ e]
  · split_ifs <;> linarith [hβ₂ e]
  · rcases he₀ with hL | hR
    · have h2 : 0 ≤ if S.faceRight e₀ = f then 2 * β₂ e₀ x else 0 := by
        split_ifs <;> linarith [hβ₂ e₀]
      simp only [hL, ↓reduceIte]; linarith [hβ₁ e₀]
    · have h1 : 0 ≤ if S.faceLeft e₀ = f then 2 * β₁ e₀ x else 0 := by
        split_ifs <;> linarith [hβ₁ e₀]
      simp only [hR, ↓reduceIte]; linarith [hβ₂ e₀]

/-- **Exact face-edge double-counting identity**: the curvature sum over `F'` decomposes into
`2 * (β₁ + β₂)` on interior edges plus `2 * β₁` and `2 * β₂` on left/right boundary edges. -/
theorem sum_combCurvatureFromAngles_eq (S : CellularSurface V E F)
    (β₁ β₂ : E → (F → ℝ) → ℝ) (x : F → ℝ) (F' : Finset F) :
    ∑ f ∈ F', combCurvatureFromAngles S β₁ β₂ x f =
      (∑ e ∈ S.interiorEdges F', 2 * (β₁ e x + β₂ e x)) +
        (∑ e ∈ S.leftBdryEdges F', 2 * β₁ e x) + (∑ e ∈ S.rightBdryEdges F', 2 * β₂ e x) := by
  simp only [combCurvatureFromAngles_def, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := F'), CellularSurface.interiorEdges_def,
    CellularSurface.leftBdryEdges_def, CellularSurface.rightBdryEdges_def, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_ite_eq]
  by_cases hL : S.faceLeft e ∈ F' <;> by_cases hR : S.faceRight e ∈ F' <;> simp [hL, hR, mul_add]

/-- **Angle-sum upper bound**: if `β₁ e x < π`, `β₂ e x < π`, and `β₁ e x + β₂ e x < π` for all `e`,
then `∑ f ∈ F', K_f(x) < 2 * |E(F')| * π` for every nonempty `F' : Finset F`. -/
theorem sum_combCurvatureFromAngles_lt (S : CellularSurface V E F)
    {β₁ β₂ : E → (F → ℝ) → ℝ} {x : F → ℝ}
    (hβ : ∀ e, 0 < β₁ e x ∧ β₁ e x < Real.pi ∧ 0 < β₂ e x ∧ β₂ e x < Real.pi ∧
      β₁ e x + β₂ e x < Real.pi)
    {F' : Finset F} (hF' : F'.Nonempty) :
    ∑ f ∈ F', combCurvatureFromAngles S β₁ β₂ x f < 2 * (S.incidentEdges F').card * Real.pi := by
  classical
  rw [sum_combCurvatureFromAngles_eq]
  have hdisj₁ := S.disjoint_interiorEdges_leftBdryEdges F'
  have hdisj₂ := Finset.disjoint_union_left.mpr
    ⟨S.disjoint_interiorEdges_rightBdryEdges F', S.disjoint_leftBdryEdges_rightBdryEdges F'⟩
  let term : E → ℝ := fun e ↦ if S.faceLeft e ∈ F' then
    (if S.faceRight e ∈ F' then 2 * (β₁ e x + β₂ e x) else 2 * β₁ e x) else 2 * β₂ e x
  have hsum_eq : (∑ e ∈ S.interiorEdges F', 2 * (β₁ e x + β₂ e x)) +
      (∑ e ∈ S.leftBdryEdges F', 2 * β₁ e x) + (∑ e ∈ S.rightBdryEdges F', 2 * β₂ e x) =
      ∑ e ∈ S.incidentEdges F', term e := by
    rw [← S.interiorEdges_union_bdryEdges F', Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        obtain ⟨hL, hR⟩ := (S.mem_interiorEdges_iff F' e).mp he; simp [term, hL, hR]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        obtain ⟨hL, hR⟩ := (S.mem_leftBdryEdges_iff F' e).mp he; simp [term, hL, hR]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨hL, _⟩ := (S.mem_rightBdryEdges_iff F' e).mp he; simp [term, hL]
  rw [hsum_eq]
  have hlt : ∑ e ∈ S.incidentEdges F', term e < ∑ _e ∈ S.incidentEdges F', (2 * Real.pi) := by
    refine Finset.sum_lt_sum_of_nonempty (S.incidentEdges_nonempty hF') fun e _ ↦ ?_
    obtain ⟨_, h₁, _, h₂, h₁₂⟩ := hβ e; dsimp only [term]; split_ifs <;> linarith
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hlt

end SurfaceEdges

/-! ### 4. Variational, Open-Embedding, and Negative-Definite Matrix Bridges -/

/-- Continuous linear functional `v ↦ ∑ f, w f * v f` (`dotProduct w v`) on `F → ℝ`. -/
def covectorCLM {F : Type*} [Fintype F] (w : F → ℝ) : (F → ℝ) →L[ℝ] ℝ :=
  ∑ f : F, w f • ContinuousLinearMap.proj f
theorem covectorCLM_def {F : Type*} [Fintype F] (w : F → ℝ) :
    covectorCLM w = ∑ f : F, w f • ContinuousLinearMap.proj f := rfl
@[simp, grind =] theorem covectorCLM_apply {F : Type*} [Fintype F] (w v : F → ℝ) :
    covectorCLM w v = ∑ f : F, w f * v f := by simp [covectorCLM_def]

/-- Evaluation of `covectorCLM w` agrees with `dotProduct w`. -/
theorem covectorCLM_eq_dotProduct {F : Type*} [Fintype F] (w v : F → ℝ) :
    covectorCLM w v = dotProduct w v := by simp [dotProduct]
@[simp, grind =] theorem covectorCLM_zero (F : Type*) [Fintype F] :
    covectorCLM (0 : F → ℝ) = 0 := by ext v; simp
@[simp, grind =] theorem covectorCLM_neg {F : Type*} [Fintype F] (w : F → ℝ) :
    covectorCLM (-w) = -covectorCLM w := by ext v; simp [Finset.sum_neg_distrib]

/-- `covectorCLM` preserves addition of covector weights. -/
theorem covectorCLM_add {F : Type*} [Fintype F] (w₁ w₂ : F → ℝ) :
    covectorCLM (w₁ + w₂) = covectorCLM w₁ + covectorCLM w₂ := by
  ext v; simp [add_mul, Finset.sum_add_distrib]

/-- `covectorCLM` preserves subtraction of covector weights. -/
theorem covectorCLM_sub {F : Type*} [Fintype F] (w₁ w₂ : F → ℝ) :
    covectorCLM (w₁ - w₂) = covectorCLM w₁ - covectorCLM w₂ := by
  ext v; simp [sub_mul, Finset.sum_sub_distrib]

/-- Fréchet derivative of a linear pairing `u ↦ ∑ f, c f * u f` on `F → ℝ`. -/
theorem hasFDerivAt_sum_mul {F : Type*} [Fintype F] (c u : F → ℝ) :
    HasFDerivAt (fun x : F → ℝ ↦ ∑ f : F, c f * x f) (covectorCLM c) u := by
  rw [show (fun x : F → ℝ ↦ ∑ f : F, c f * x f) = ⇑(covectorCLM c) by ext x; simp]
  exact (covectorCLM c).hasFDerivAt

/-- Surface potential $\mathcal{E}(u) = \sum_{e \in E} 2 \mathcal{E}_e(u_{e_-}, u_{e_+})$. -/
def surfacePotentialFromEdges {V E F : Type*} [Fintype E]
    (S : CellularSurface V E F) (edgePot : E → ℝ → ℝ → ℝ) (u : F → ℝ) : ℝ :=
  ∑ e : E, 2 * edgePot e (u (S.faceLeft e)) (u (S.faceRight e))

theorem surfacePotentialFromEdges_def {V E F : Type*} [Fintype E]
    (S : CellularSurface V E F) (edgePot : E → ℝ → ℝ → ℝ) (u : F → ℝ) :
    surfacePotentialFromEdges S edgePot u =
      ∑ e : E, 2 * edgePot e (u (S.faceLeft e)) (u (S.faceRight e)) := rfl

/-- Assembling local edge potentials with partial derivatives `-b₁, -b₂` yields Fréchet derivative
`covectorCLM (-combCurvatureFromAngles S ... u)`. -/
theorem hasFDerivAt_surfacePotentialFromEdges {V E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq F] (S : CellularSurface V E F) (edgePot b₁ b₂ : E → ℝ → ℝ → ℝ) (u : F → ℝ)
    (hedge : ∀ e : E, HasFDerivAt (fun p : ℝ × ℝ ↦ edgePot e p.1 p.2)
      ((-b₁ e (u (S.faceLeft e)) (u (S.faceRight e))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b₂ e (u (S.faceLeft e)) (u (S.faceRight e))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u (S.faceLeft e), u (S.faceRight e))) :
    HasFDerivAt (surfacePotentialFromEdges S edgePot)
      (covectorCLM (-combCurvatureFromAngles S
        (fun e x ↦ b₁ e (x (S.faceLeft e)) (x (S.faceRight e)))
        (fun e x ↦ b₂ e (x (S.faceLeft e)) (x (S.faceRight e))) u)) u := by
  let projPair (e : E) : (F → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (S.faceLeft e)).prod (ContinuousLinearMap.proj (S.faceRight e))
  have hsum : HasFDerivAt (surfacePotentialFromEdges S edgePot)
      (∑ e : E, (2 : ℝ) • (((-b₁ e (u (S.faceLeft e)) (u (S.faceRight e))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b₂ e (u (S.faceLeft e)) (u (S.faceRight e))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).comp (projPair e))) u := by
    rw [show surfacePotentialFromEdges S edgePot =
      fun y ↦ ∑ e : E, 2 * edgePot e ((projPair e y).1) ((projPair e y).2) from rfl]
    exact HasFDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) ↦
      ((hedge e).comp u (projPair e).hasFDerivAt).const_mul 2
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, covectorCLM_apply, Pi.neg_apply, combCurvatureFromAngles_def,
    smul_eq_mul, projPair]
  have h1 : ∀ e : E, 2 * (-b₁ e (u (S.faceLeft e)) (u (S.faceRight e)) * v (S.faceLeft e) +
      -b₂ e (u (S.faceLeft e)) (u (S.faceRight e)) * v (S.faceRight e)) =
      ∑ f : F, -(
        ((if S.faceLeft e = f then 2 * b₁ e (u (S.faceLeft e)) (u (S.faceRight e)) else 0) +
          (if S.faceRight e = f then 2 * b₂ e (u (S.faceLeft e)) (u (S.faceRight e)) else 0)) *
            v f) := fun e ↦ by
    simp only [Finset.sum_neg_distrib, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [h1, Finset.sum_comm (s := (Finset.univ : Finset E)), neg_mul, Finset.sum_mul,
    Finset.sum_neg_distrib]

/-- If `M` is symmetric and negative definite (`v ⬝ᵥ (M *ᵥ v) < 0` for `v ≠ 0`), `(-M).PosDef`. -/
theorem posDef_neg_of_isSymm_negDef {F : Type*} [Fintype F] {M : Matrix F F ℝ} (hSymm : M.IsSymm)
    (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) : (-M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      hSymm.eq]
  · simpa [Matrix.neg_mulVec, dotProduct_neg] using hNeg v hv

/-- If `M` has strictly negative quadratic form on nonzero vectors, `M.mulVec` is injective. -/
theorem mulVec_injective_of_dotProduct_mulVec_neg {F : Type*} [Fintype F] {M : Matrix F F ℝ}
    (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) :
    Function.Injective M.mulVec := by
  intro u v huv; by_contra hne
  have hlt := hNeg (u - v) (sub_ne_zero.mpr hne)
  simp [Matrix.mulVec_sub, huv] at hlt

/-- Every real matrix with strictly negative quadratic form is Hurwitz stable. -/
theorem isHurwitzStable_of_dotProduct_mulVec_neg {F : Type*} [Fintype F] [DecidableEq F]
    {M : Matrix F F ℝ} (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  let u : F → ℝ := fun f ↦ (w f).re
  let v : F → ℝ := fun f ↦ (w f).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h
    exact hw (funext fun f ↦ Complex.ext (congrFun h.1 f) (congrFun h.2 f))
  have hMu : M.mulVec u = z.re • u - z.im • v := by
    ext f; simpa [Matrix.mulVec, dotProduct, Complex.mul_re, u, v] using
      congrArg Complex.re (congrFun hMw f)
  have hMv : M.mulVec v = z.im • u + z.re • v := by
    ext f; simpa [Matrix.mulVec, dotProduct, Complex.mul_im, u, v, add_comm] using
      congrArg Complex.im (congrFun hMw f)
  have hrate : dotProduct u (M.mulVec u) + dotProduct v (M.mulVec v) =
      z.re * (dotProduct u u + dotProduct v v) := by
    rw [hMu, hMv, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm v u]; ring
  have hu_le : dotProduct u (M.mulVec u) ≤ 0 := if hu : u = 0 then by simp [hu] else (hNeg u hu).le
  have hv_le : dotProduct v (M.mulVec v) ≤ 0 := if hv : v = 0 then by simp [hv] else (hNeg v hv).le
  have hsum_neg : dotProduct u (M.mulVec u) + dotProduct v (M.mulVec v) < 0 :=
    huv_ne.elim (fun hu ↦ add_lt_of_lt_of_nonpos (hNeg u hu) hv_le)
      (fun hv ↦ add_lt_of_nonpos_of_lt hu_le (hNeg v hv))
  have hnorm_pos : 0 < dotProduct u u + dotProduct v v := by
    have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun f _ ↦ mul_self_nonneg (u f)
    have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun f _ ↦ mul_self_nonneg (v f)
    rcases huv_ne with hu | hv
    · obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hu
      exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun f _ ↦ mul_self_nonneg (u f))
        ⟨f₀, Finset.mem_univ f₀, mul_self_pos.mpr hf₀⟩) hv_nn
    · obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hv
      exact add_pos_of_nonneg_of_pos hu_nn (Finset.sum_pos' (fun f _ ↦ mul_self_nonneg (v f))
        ⟨f₀, Finset.mem_univ f₀, mul_self_pos.mpr hf₀⟩)
  nlinarith

/-- Continuous linear equivalence `(F → ℝ) ≃L[ℝ] (F → ℝ)` induced by a negative-definite `M`. -/
def mulVecCLEOfNeg {F : Type*} [Fintype F] {M : Matrix F F ℝ}
    (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) : (F → ℝ) ≃L[ℝ] (F → ℝ) :=
  (LinearEquiv.ofInjectiveEndo M.mulVecLin
    (mulVec_injective_of_dotProduct_mulVec_neg hNeg)).toContinuousLinearEquiv

@[simp] theorem mulVecCLEOfNeg_toContinuousLinearMap {F : Type*} [Fintype F] {M : Matrix F F ℝ}
    (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) :
    (mulVecCLEOfNeg hNeg : (F → ℝ) →L[ℝ] (F → ℝ)) =
      LinearMap.toContinuousLinearMap M.mulVecLin := by ext v f; rfl

/-- If `M` is symmetric and negative definite, `-(M * M)` is Hurwitz stable. -/
theorem isHurwitzStable_neg_sq_of_isSymm_negDef {F : Type*} [Fintype F] [DecidableEq F]
    {M : Matrix F F ℝ} (hSymm : M.IsSymm)
    (hNeg : ∀ v : F → ℝ, v ≠ 0 → dotProduct v (M.mulVec v) < 0) :
    (-(M * M)).IsHurwitzStable := by
  refine isHurwitzStable_of_dotProduct_mulVec_neg fun v hv ↦ ?_
  have hMv : M.mulVec v ≠ 0 := fun h0 ↦
    hv (mulVec_injective_of_dotProduct_mulVec_neg hNeg (by simpa using h0))
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hMv
  rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hSymm.eq, neg_lt_zero]
  exact Finset.sum_pos' (fun f _ ↦ mul_self_nonneg (M.mulVec v f))
    ⟨f₀, Finset.mem_univ f₀, mul_self_pos.mpr hf₀⟩

private lemma strictMonoOn_segment_pairing {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ} (hΩ_conv : Convex ℝ Ω)
    (hK : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0)
    {u₁ u₂ : F → ℝ} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) (hne : u₁ ≠ u₂) :
    StrictMonoOn (fun t : ℝ ↦ -covectorCLM (u₂ - u₁) (K ((1 - t) • u₁ + t • u₂))) (Icc 0 1) := by
  let d : F → ℝ := u₂ - u₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let γ : ℝ → F → ℝ := fun t ↦ (1 - t) • u₁ + t • u₂
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hΩ_conv hu₁ hu₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u₁).add
      ((hasDerivAt_id t).smul_const u₂)).congr_deriv
      (by ext f; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d]; ring)
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ -covectorCLM d (K (γ s))) (-dotProduct d ((J (γ t)).mulVec d)) t :=
    fun t ht ↦ ((-covectorCLM d).hasFDerivAt.comp_hasDerivAt t
      ((hK (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_d t))).congr_deriv
      (by simp only [neg_apply, covectorCLM_eq_dotProduct, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply])
  intro s₁ hs₁ s₂ hs₂ hlt
  have hsub : Icc s₁ s₂ ⊆ Icc 0 1 := fun s hs ↦ ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ -covectorCLM d (K (γ s)))
    (fun t ↦ -dotProduct d ((J (γ t)).mulVec d)) hlt
    (fun t ht ↦ (hψ_d t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_d t (hsub (Ioo_subset_Icc_self ht)))
  have hpos := neg_pos.mpr (hJ_neg (γ c) (hγ_mem c (hsub (Ioo_subset_Icc_self hc))) d hd_ne)
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_pos] at hpos; exact hpos

/-- **Strict monotonicity of negative-Jacobian maps on convex sets**:
`dotProduct (K u₂ - K u₁) (u₂ - u₁) < 0` for distinct `u₁, u₂ ∈ Ω`. -/
theorem dotProduct_sub_neg_of_negDef_jacobian {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ} (hΩ_conv : Convex ℝ Ω)
    (hK : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0)
    {u₁ u₂ : F → ℝ} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) (hne : u₁ ≠ u₂) :
    dotProduct (K u₂ - K u₁) (u₂ - u₁) < 0 := by
  have hlt := strictMonoOn_segment_pairing hΩ_conv hK hJ_neg hu₁ hu₂ hne
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add,
    covectorCLM_eq_dotProduct] at hlt
  rw [sub_dotProduct, dotProduct_comm (K u₂), dotProduct_comm (K u₁)]; linarith

/-- **Global injectivity of `K` on convex domains** under a negative-definite Jacobian. -/
theorem injOn_of_negDef_jacobian {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ} (hΩ_conv : Convex ℝ Ω)
    (hK : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0) :
    Set.InjOn K Ω := fun _ hu₁ _ hu₂ heq ↦ by
  by_contra hne
  have hlt := dotProduct_sub_neg_of_negDef_jacobian hΩ_conv hK hJ_neg hu₁ hu₂ hne
  simp [heq] at hlt

/-- **Guo–Luo strict convexity bridge**: if `Ω` is convex, `∇Φ(u) = -K(u)`, and `K` has
negative-definite Jacobian `J(u)` on `Ω`, then `StrictConvexOn ℝ Ω Φ`. -/
theorem strictConvexOn_of_negDef_jacobian {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {Φ : (F → ℝ) → ℝ} {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ}
    (hΩ_conv : Convex ℝ Ω) (hΦ : ∀ u ∈ Ω, HasFDerivAt Φ (covectorCLM (-K u)) u)
    (hK : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0) :
    StrictConvexOn ℝ Ω Φ := by
  refine ⟨hΩ_conv, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
  let γ : ℝ → F → ℝ := fun t ↦ (1 - t) • u₁ + t • u₂
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (u₂ - u₁) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u₁).add
      ((hasDerivAt_id t).smul_const u₂)).congr_deriv
      (by ext f; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (Φ ∘ γ) (-covectorCLM (u₂ - u₁) (K (γ t))) t := fun t ht ↦
    ((hΦ (γ t) (hΩ_conv hu₁ hu₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))).comp_hasDerivAt
      t (hγ_d t)).congr_deriv (by simp only [covectorCLM_neg, neg_apply, covectorCLM_eq_dotProduct,
        dotProduct_comm])
  have hsc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (Φ ∘ γ) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hφ_d t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    exact ((strictMonoOn_segment_pairing hΩ_conv hK hJ_neg hu₁ hu₂ hne).mono
      Ioo_subset_Icc_self).congr fun t ht ↦ ((hφ_d t (Ioo_subset_Icc_self ht)).deriv).symm
  have hγb : γ b = a • u₁ + b • u₂ := by simp [γ, show 1 - b = a by linarith]
  simpa [γ, hγb] using hsc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one ha hb hab

/-- **Inverse-function open-image bridge**: `IsOpen (K '' Ω)` for smooth `K` with
negative-definite Jacobian on open `Ω`. -/
theorem isOpen_image_of_negDef_jacobian {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ} (hΩ_open : IsOpen Ω)
    (hK_smooth : ContDiffOn ℝ ⊤ K Ω)
    (hK_deriv : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0) :
    IsOpen (K '' Ω) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨u, hu, rfl⟩
  have hf_cd : ContDiffAt ℝ ⊤ K u := (hK_smooth u hu).contDiffAt (hΩ_open.mem_nhds hu)
  let e : (F → ℝ) ≃L[ℝ] (F → ℝ) := mulVecCLEOfNeg (hJ_neg u hu)
  have hf' : HasFDerivAt K (e : (F → ℝ) →L[ℝ] (F → ℝ)) u := by simpa [e] using hK_deriv u hu
  rw [← (hf_cd.hasStrictFDerivAt hf' (by simp)).map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hΩ_open.mem_nhds hu)

/-- **Smooth global inverse on the open image**: `Function.invFunOn K Ω` is `ContDiffOn ℝ ⊤` on
`K '' Ω` when `Ω` is open and convex. -/
theorem contDiffOn_invFunOn_of_negDef_jacobian {F : Type*} [Fintype F] {Ω : Set (F → ℝ)}
    {K : (F → ℝ) → (F → ℝ)} {J : (F → ℝ) → Matrix F F ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hK_smooth : ContDiffOn ℝ ⊤ K Ω)
    (hK_deriv : ∀ u ∈ Ω, HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hJ_neg : ∀ u ∈ Ω, ∀ v : F → ℝ, v ≠ 0 → dotProduct v ((J u).mulVec v) < 0) :
    ContDiffOn ℝ ⊤ (Function.invFunOn K Ω) (K '' Ω) := by
  have hleft := (injOn_of_negDef_jacobian hΩ_conv hK_deriv hJ_neg).leftInvOn_invFunOn
  rintro y ⟨u, hu, rfl⟩
  have hf_cd : ContDiffAt ℝ ⊤ K u := (hK_smooth u hu).contDiffAt (hΩ_open.mem_nhds hu)
  let e : (F → ℝ) ≃L[ℝ] (F → ℝ) := mulVecCLEOfNeg (hJ_neg u hu)
  have hf' : HasFDerivAt K (e : (F → ℝ) →L[ℝ] (F → ℝ)) u := by simpa [e] using hK_deriv u hu
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hsfd : HasStrictFDerivAt K (e : (F → ℝ) →L[ℝ] (F → ℝ)) u := hf_cd.hasStrictFDerivAt hf' hn
  have hev_eq : Function.invFunOn K Ω =ᶠ[𝓝 (K u)] hf_cd.localInverse hf' hn := by
    filter_upwards [hsfd.localInverse_tendsto (hΩ_open.mem_nhds hu),
      hsfd.eventually_right_inverse] with z hz_mem hz_eq
    exact (congrArg (Function.invFunOn K Ω) hz_eq.symm).trans (hleft hz_mem)
  exact ((hf_cd.to_localInverse hf' hn).congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-! ### 5. Coercivity of Strictly Convex Potentials and Compact Box Trapping -/

/-- A critical point `uStar ∈ Ω` of a strictly convex function `Ψ` on `Ω` is its strict global
minimizer. -/
theorem strictMin_of_strictConvexOn_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {Ψ : E → ℝ} {uStar : E}
    (hΨ_conv : StrictConvexOn ℝ Ω Ψ) (huStar : uStar ∈ Ω)
    (hderiv : HasFDerivAt Ψ (0 : E →L[ℝ] ℝ) uStar) {u : E} (hu : u ∈ Ω) (hne : u ≠ uStar) :
    Ψ uStar < Ψ u := by
  have hmin : ∀ w ∈ Ω, Ψ uStar ≤ Ψ w := fun w hw ↦ by
    let γ : ℝ → E := fun t ↦ (1 - t) • uStar + t • w
    have hγ0 : γ 0 = uStar := by simp [γ]
    have hγ_d : HasDerivAt γ (w - uStar) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const uStar).add
        ((hasDerivAt_id (0 : ℝ)).smul_const w)).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hderiv0 : HasFDerivAt Ψ (0 : E →L[ℝ] ℝ) (γ 0) := hγ0.symm ▸ hderiv
    have hcomp_d : HasDerivAt (Ψ ∘ γ) 0 0 := by simpa using hderiv0.comp_hasDerivAt (0 : ℝ) hγ_d
    have hslope_lim : Tendsto (fun t : ℝ ↦ (Ψ (γ t) - Ψ uStar) / t) (𝓝[>] 0) (𝓝 0) := by
      have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
        hcomp_d.hasDerivWithinAt
      exact hs.congr fun t ↦ by simp [slope_def_field, hγ0]
    have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Ψ (γ t) - Ψ uStar) / t ≤ Ψ w - Ψ uStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hci := hΨ_conv.convexOn.2 huStar hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hci; rw [div_le_iff₀ ht.1]; linarith
    linarith [le_of_tendsto hslope_lim hle_ev]
  have hle := hmin ((1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u)
    (hΨ_conv.1 huStar hu (by norm_num) (by norm_num) (by norm_num))
  have hlt : Ψ ((1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u) <
      (1 / 2 : ℝ) * Ψ uStar + (1 / 2 : ℝ) * Ψ u := by
    simpa [smul_eq_mul] using
      hΨ_conv.2 huStar hu hne.symm (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Sublevel boundedness of strictly convex functions around a critical point**: on a
finite-dimensional real normed space `E`, `{u ∈ Ω | Ψ u ≤ c}` is bounded for every `c : ℝ`. -/
theorem isBounded_sublevel_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {Ψ : E → ℝ} {uStar : E}
    (hΩ_open : IsOpen Ω) (hΨ_cont : ContinuousOn Ψ Ω) (hΨ_conv : StrictConvexOn ℝ Ω Ψ)
    (huStar : uStar ∈ Ω) (hderiv : HasFDerivAt Ψ (0 : E →L[ℝ] ℝ) uStar) (c : ℝ) :
    Bornology.IsBounded {u ∈ Ω | Ψ u ≤ c} := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact (Metric.isBounded_closedBall (x := uStar) (r := 0)).subset fun u _ ↦ by
      simp [Subsingleton.elim u uStar]
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds huStar)
  have hS_sub : Metric.sphere uStar r ⊆ Ω := Metric.sphere_subset_closedBall.trans hr_sub
  obtain ⟨z₀, hz₀, hz₀_min⟩ := (isCompact_sphere uStar r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hΨ_cont.mono hS_sub)
  have hz₀_ne : z₀ ≠ uStar := fun h ↦ by subst h; simp at hz₀; linarith
  have hδ_pos : 0 < Ψ z₀ - Ψ uStar := sub_pos.mpr
    (strictMin_of_strictConvexOn_hasFDerivAt_zero hΨ_conv huStar hderiv (hS_sub hz₀) hz₀_ne)
  set δ : ℝ := Ψ z₀ - Ψ uStar
  refine (Metric.isBounded_closedBall (x := uStar) (r := max r (r * (c - Ψ uStar) / δ))).subset ?_
  rintro u ⟨hu_mem, hu_le⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hnorm : ‖u - uStar‖ ≤ r
  · exact hnorm.trans (le_max_left _ _)
  push Not at hnorm
  have hnorm_pos : 0 < ‖u - uStar‖ := hr.trans hnorm
  let t : ℝ := r / ‖u - uStar‖
  have ht_pos : 0 < t := div_pos hr hnorm_pos
  have ht_lt : t < 1 := (div_lt_one hnorm_pos).mpr hnorm
  let z : E := (1 - t) • uStar + t • u
  have hz_sphere : z ∈ Metric.sphere uStar r := by
    rw [Metric.mem_sphere, dist_eq_norm, show z - uStar = t • (u - uStar) by dsimp [z]; module,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ r hnorm_pos.ne'
  have hmin_z : Ψ z₀ ≤ Ψ z := hz₀_min hz_sphere
  have hconv_z : Ψ z ≤ (1 - t) * Ψ uStar + t * Ψ u := by
    simpa [z, smul_eq_mul] using
      hΨ_conv.convexOn.2 huStar hu_mem (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
  have hδ_le : δ ≤ t * (c - Ψ uStar) :=
    (by dsimp [δ]; linarith : δ ≤ t * (Ψ u - Ψ uStar)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu_le _) ht_pos.le)
  have hnorm_bound : ‖u - uStar‖ ≤ r * (c - Ψ uStar) / δ := by
    rw [le_div_iff₀ hδ_pos]
    have hm := mul_le_mul_of_nonneg_right hδ_le hnorm_pos.le
    have ht_eq : t * (c - Ψ uStar) * ‖u - uStar‖ = r * (c - Ψ uStar) := by
      dsimp [t]; field_simp [hnorm_pos.ne']
    linarith
  exact hnorm_bound.trans (le_max_right _ _)

private lemma isCompact_iccBox {F : Type*} (a b : F → ℝ) :
    IsCompact {u : F → ℝ | ∀ f, u f ∈ Set.Icc (a f) (b f)} := by
  rw [show {u : F → ℝ | ∀ f, u f ∈ Set.Icc (a f) (b f)} =
    Set.pi Set.univ fun f ↦ Set.Icc (a f) (b f) by ext u; simp only [mem_ofPred_eq, mem_univ_pi]]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- If `∀ f, b f < 0`, the coordinate box `Icc a b` lies inside `negOrthant F`. -/
theorem iccBox_subset_negOrthant {F : Type*} {a b : F → ℝ} (hb : ∀ f, b f < 0) :
    {u : F → ℝ | ∀ f, u f ∈ Set.Icc (a f) (b f)} ⊆ negOrthant F :=
  fun _ hu f ↦ (hu f).2.trans_lt (hb f)

/-- Every bounded set `A ⊆ (F → ℝ)` (`[Finite F]`) with `u f ≤ b f < 0` is contained in a compact
coordinate box inside `negOrthant F`. -/
theorem exists_compact_iccBox_subset_negOrthant {F : Type*} [Finite F] {A : Set (F → ℝ)}
    {b : F → ℝ} (hA_bdd : Bornology.IsBounded A) (hb : ∀ f, b f < 0)
    (hA_up : ∀ u ∈ A, ∀ f, u f ≤ b f) :
    ∃ Kbox : Set (F → ℝ), IsCompact Kbox ∧ Kbox ⊆ negOrthant F ∧ A ⊆ Kbox := by
  cases nonempty_fintype F
  obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall 0
  let a : F → ℝ := fun f ↦ min (-R) (b f)
  refine ⟨{u : F → ℝ | ∀ f, u f ∈ Set.Icc (a f) (b f)}, isCompact_iccBox a b,
    iccBox_subset_negOrthant hb, fun u hu f ↦ ⟨?_, hA_up u hu f⟩⟩
  have hnorm : ‖u‖ ≤ R := by simpa using hR hu
  exact (min_le_left _ _).trans (neg_le_of_abs_le ((norm_le_pi_norm u f).trans hnorm))

/-! ### 6. Combinatorial Ricci/Calabi Energies, Vector Fields, and ODE Convergence Bridges -/

/-- Modified Ricci potential $\tilde{\mathcal{E}}(u) = \Phi(u) + \sum_f \hat{K}_f u_f$. -/
def ricciEnergy {F : Type*} [Fintype F] (Φ : (F → ℝ) → ℝ) (KHat u : F → ℝ) : ℝ :=
  Φ u + ∑ f : F, KHat f * u f
theorem ricciEnergy_def {F : Type*} [Fintype F] (Φ : (F → ℝ) → ℝ) (KHat u : F → ℝ) :
    ricciEnergy Φ KHat u = Φ u + ∑ f : F, KHat f * u f := rfl

/-- Combinatorial Calabi energy $\mathcal{C}(u) = \frac{1}{2} \sum_f (K_f(u) - \hat{K}_f)^2$. -/
def calabiEnergy {F : Type*} [Fintype F] (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ f : F, (K u f - KHat f) ^ 2
theorem calabiEnergy_def {F : Type*} [Fintype F] (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) :
    calabiEnergy K KHat u = (1 / 2 : ℝ) * ∑ f : F, (K u f - KHat f) ^ 2 := rfl

/-- Combinatorial Ricci flow vector field $u_f' = K_f(u) - \hat{K}_f$ in conformal coordinates. -/
def ricciFlowField {F : Type*} (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) : F → ℝ := K u - KHat
theorem ricciFlowField_def {F : Type*} (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) :
    ricciFlowField K KHat u = K u - KHat := rfl
@[simp, grind =] theorem ricciFlowField_apply {F : Type*} (K : (F → ℝ) → (F → ℝ))
    (KHat u : F → ℝ) (f : F) : ricciFlowField K KHat u f = K u f - KHat f := rfl

/-- Combinatorial Calabi flow vector field $u' = -J(u)(K(u) - \hat{K})$ in conformal coordinates. -/
def calabiFlowField {F : Type*} [Fintype F] (J : (F → ℝ) → Matrix F F ℝ)
    (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) : F → ℝ := -((J u).mulVec (K u - KHat))
theorem calabiFlowField_def {F : Type*} [Fintype F] (J : (F → ℝ) → Matrix F F ℝ)
    (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) :
    calabiFlowField J K KHat u = -((J u).mulVec (K u - KHat)) := rfl
@[simp, grind =] theorem calabiFlowField_apply {F : Type*} [Fintype F]
    (J : (F → ℝ) → Matrix F F ℝ) (K : (F → ℝ) → (F → ℝ)) (KHat u : F → ℝ) (f : F) :
    calabiFlowField J K KHat u f = -((J u).mulVec (K u - KHat) f) := rfl

/-- General radius-coordinate prefactor $\frac{1}{2} e^{r} - \frac{1}{2} \epsilon \delta e^{-r}$. -/
def genRadiusFlowFactor (ε δ : ℤ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp r - (1 / 2 : ℝ) * (ε : ℝ) * (δ : ℝ) * Real.exp (-r)
theorem genRadiusFlowFactor_def (ε δ : ℤ) (r : ℝ) :
    genRadiusFlowFactor ε δ r =
      (1 / 2 : ℝ) * Real.exp r - (1 / 2 : ℝ) * (ε : ℝ) * (δ : ℝ) * Real.exp (-r) := rfl
@[simp, grind =] theorem genRadiusFlowFactor_zero_right (ε : ℤ) (r : ℝ) :
    genRadiusFlowFactor ε 0 r = (1 / 2 : ℝ) * Real.exp r := by simp [genRadiusFlowFactor_def]
@[simp, grind =] theorem genRadiusFlowFactor_zero_left (δ : ℤ) (r : ℝ) :
    genRadiusFlowFactor 0 δ r = (1 / 2 : ℝ) * Real.exp r := by simp [genRadiusFlowFactor_def]

/-- Radius ODE vector field $r_f' = \frac{1}{2} e^{r_f} w_f(\mathrm{uVecOfRadius}(r))$. -/
def radiusFlowField {F : Type*} (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) (f : F) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (r f) * w (uVecOfRadius r) f
theorem radiusFlowField_def {F : Type*} (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) :
    radiusFlowField w r = fun f ↦ (1 / 2 : ℝ) * Real.exp (r f) * w (uVecOfRadius r) f := rfl
@[simp, grind =] theorem radiusFlowField_apply {F : Type*} (w : (F → ℝ) → (F → ℝ))
    (r : F → ℝ) (f : F) :
    radiusFlowField w r f = (1 / 2 : ℝ) * Real.exp (r f) * w (uVecOfRadius r) f := rfl

/-- Fréchet derivative of `ricciEnergy Φ KHat`: `∇Φ̃(u) = K̂ - K(u)`. -/
theorem hasFDerivAt_ricciEnergy {F : Type*} [Fintype F] {Φ : (F → ℝ) → ℝ}
    {K : (F → ℝ) → (F → ℝ)} {KHat u : F → ℝ} (hΦ : HasFDerivAt Φ (covectorCLM (-K u)) u) :
    HasFDerivAt (ricciEnergy Φ KHat) (covectorCLM (KHat - K u)) u :=
  (hΦ.add (hasFDerivAt_sum_mul KHat u)).congr_fderiv
    (by rw [← covectorCLM_add, show -K u + KHat = KHat - K u by abel])

/-- At an equilibrium `K uStar = KHat`, `ricciEnergy Φ KHat` has zero Fréchet derivative. -/
theorem hasFDerivAt_ricciEnergy_eq_zero {F : Type*} [Fintype F] {Φ : (F → ℝ) → ℝ}
    {K : (F → ℝ) → (F → ℝ)} {KHat uStar : F → ℝ}
    (hΦ : HasFDerivAt Φ (covectorCLM (-K uStar)) uStar) (heq : K uStar = KHat) :
    HasFDerivAt (ricciEnergy Φ KHat) (0 : (F → ℝ) →L[ℝ] ℝ) uStar := by
  have h := hasFDerivAt_ricciEnergy (KHat := KHat) hΦ
  rwa [heq, sub_self, covectorCLM_zero] at h

/-- Adding the linear pairing `∑ f, KHat f * u f` preserves strict convexity on `Ω`. -/
theorem strictConvexOn_ricciEnergy {F : Type*} [Fintype F] {Ω : Set (F → ℝ)} {Φ : (F → ℝ) → ℝ}
    (KHat : F → ℝ) (hΦ_conv : StrictConvexOn ℝ Ω Φ) :
    StrictConvexOn ℝ Ω (ricciEnergy Φ KHat) := by
  have hlin : ConvexOn ℝ Ω (fun u : F → ℝ ↦ ∑ f : F, KHat f * u f) := by
    rw [show (fun u : F → ℝ ↦ ∑ f : F, KHat f * u f) = ⇑(covectorCLM KHat) by ext u; simp]
    exact (covectorCLM KHat).toLinearMap.convexOn hΦ_conv.1
  exact hΦ_conv.add_convexOn hlin

/-- Fréchet derivative of `calabiEnergy K KHat`: when `J(u)` is symmetric,
`∇𝒞(u) = J(u)(K(u) - K̂)`. -/
theorem hasFDerivAt_calabiEnergy {F : Type*} [Fintype F] {K : (F → ℝ) → (F → ℝ)}
    {J : (F → ℝ) → Matrix F F ℝ} {KHat u : F → ℝ}
    (hK : HasFDerivAt K (LinearMap.toContinuousLinearMap (J u).mulVecLin) u)
    (hSymm : (J u).IsSymm) :
    HasFDerivAt (calabiEnergy K KHat) (covectorCLM ((J u).mulVec (K u - KHat))) u := by
  let projF (f : F) : (F → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f
  have hsum : HasFDerivAt (fun x : F → ℝ ↦ ∑ f : F, (K x f - KHat f) ^ 2)
      (∑ f : F, (2 * (K u f - KHat f)) •
        ((projF f).comp (LinearMap.toContinuousLinearMap (J u).mulVecLin))) u := by
    refine HasFDerivAt.fun_sum fun f (_ : f ∈ Finset.univ) ↦ ?_
    have hf := (((projF f).hasFDerivAt.comp u hK).sub
      (hasFDerivAt_const (KHat f) u)).congr_fderiv (sub_zero _)
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (K u f - KHat f)) (K u f - KHat f) := by
      simpa using hasDerivAt_pow 2 (K u f - KHat f)
    exact hsq.comp_hasFDerivAt u hf
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, projF,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, covectorCLM_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ f : F, (1 / 2 : ℝ) * (2 * (K u f - KHat f) * (J u).mulVec v f)
      = dotProduct (K u - KHat) ((J u).mulVec v) :=
          Finset.sum_congr rfl fun f _ ↦ by simp only [Pi.sub_apply]; ring
    _ = dotProduct ((J u).mulVec (K u - KHat)) v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]
    _ = ∑ f : F, (J u).mulVec (K u - KHat) f * v f := rfl

/-- **Linearization of the combinatorial Calabi flow at equilibrium**: `calabiFlowField J K KHat`
has Fréchet derivative `-(J uStar * J uStar)` at `uStar` when `K uStar = KHat`. -/
theorem hasFDerivAt_calabiFlowField_at_eq {F : Type*} [Fintype F] {J : (F → ℝ) → Matrix F F ℝ}
    {K : (F → ℝ) → (F → ℝ)} {KHat uStar : F → ℝ} (hJ_cont : ContinuousAt J uStar)
    (hK : HasFDerivAt K (LinearMap.toContinuousLinearMap (J uStar).mulVecLin) uStar)
    (heq : K uStar = KHat) :
    HasFDerivAt (calabiFlowField J K KHat)
      (LinearMap.toContinuousLinearMap (-(J uStar * J uStar)).mulVecLin) uStar := by
  let L : (F → ℝ) →L[ℝ] (F → ℝ) := LinearMap.toContinuousLinearMap (J uStar).mulVecLin
  have hsub : HasFDerivAt (fun u : F → ℝ ↦ K u - KHat) L uStar :=
    (hK.sub (hasFDerivAt_const KHat uStar)).congr_fderiv (sub_zero _)
  have hmain : HasFDerivAt (fun u : F → ℝ ↦ -((J uStar).mulVec (K u - KHat)))
      (LinearMap.toContinuousLinearMap (-(J uStar * J uStar)).mulVecLin) uStar :=
    ((-L).hasFDerivAt.comp uStar hsub).congr_fderiv (by ext v f; simp [L, Matrix.mulVec_mulVec])
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hsub hmain ⊢
  have hdiff_eq : (fun h : F → ℝ ↦ calabiFlowField J K KHat (uStar + h) -
      calabiFlowField J K KHat uStar -
      (LinearMap.toContinuousLinearMap (-(J uStar * J uStar)).mulVecLin) h) =
      (fun h : F → ℝ ↦ (-((J uStar).mulVec (K (uStar + h) - KHat)) -
        (-((J uStar).mulVec (K uStar - KHat))) -
        (LinearMap.toContinuousLinearMap (-(J uStar * J uStar)).mulVecLin) h) +
        ((J uStar - J (uStar + h)).mulVec (K (uStar + h) - KHat))) := by
    ext h f
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, calabiFlowField_apply, heq,
      sub_self, Matrix.mulVec_zero, neg_zero, sub_zero, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.sub_mulVec]
    ring
  rw [hdiff_eq]
  refine hmain.add ?_
  have hBigO_K : (fun h : F → ℝ ↦ K (uStar + h) - KHat) =O[𝓝 0] (fun h : F → ℝ ↦ h) := by
    have h1 : (fun h : F → ℝ ↦ K (uStar + h) - KHat - L h) =O[𝓝 0] (fun h : F → ℝ ↦ h) := by
      simpa [heq] using hsub.isBigO
    simpa using h1.add (L.isBigO_id (𝓝 0))
  let linMap : Matrix F F ℝ →ₗ[ℝ] ((F → ℝ) →L[ℝ] (F → ℝ)) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.mulVecLin
      map_add' := fun A B ↦ by ext v f; simp
      map_smul' := fun c A ↦ by ext v f; simp }
  have hop_cont : Continuous linMap := linMap.continuous_of_finiteDimensional
  have hop_lim : Tendsto (fun h : F → ℝ ↦ ‖linMap (J uStar - J (uStar + h))‖) (𝓝 0) (𝓝 0) := by
    have hadd : Tendsto (fun h : F → ℝ ↦ uStar + h) (𝓝 0) (𝓝 (uStar + 0)) :=
      (tendsto_const_nhds (x := uStar)).add tendsto_id
    rw [add_zero] at hadd
    have hJ_lim : Tendsto (fun h : F → ℝ ↦ linMap (J (uStar + h))) (𝓝 0) (𝓝 (linMap (J uStar))) :=
      (hop_cont.continuousAt.tendsto.comp hJ_cont.tendsto).comp hadd
    have hsub_lim : Tendsto (fun h : F → ℝ ↦ linMap (J uStar) - linMap (J (uStar + h)))
        (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := linMap (J uStar))).sub hJ_lim
    simpa [map_sub] using hsub_lim.norm
  obtain ⟨C, hC_pos, hC_bound⟩ := hBigO_K.exists_pos
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [hop_lim.eventually (gt_mem_nhds (div_pos hc hC_pos)), hC_bound.bound] with h
    hop hK_le
  calc ‖(J uStar - J (uStar + h)).mulVec (K (uStar + h) - KHat)‖
      = ‖(linMap (J uStar - J (uStar + h))) (K (uStar + h) - KHat)‖ := rfl
    _ ≤ ‖linMap (J uStar - J (uStar + h))‖ * ‖K (uStar + h) - KHat‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (c / C) * (C * ‖h‖) :=
        mul_le_mul hop.le hK_le (norm_nonneg _) (div_pos hc hC_pos).le
    _ = c * ‖h‖ := by field_simp [hC_pos.ne']

/-- **LaSalle subsequence convergence along compactly trapped dissipative trajectories**. -/
theorem exists_subseq_tendsto_of_lyapunov_dissipation {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {Ktrap : Set E} {uStar : E} {u : ℝ → E} {V diss : E → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hKtrap : IsCompact Ktrap)
    (hu_trap : ∀ t ≥ (0 : ℝ), u t ∈ Ktrap) (hV_cont : ContinuousOn V Ktrap)
    (hdiss_cont : ContinuousOn diss Ktrap) (hdiss_nn : ∀ z ∈ Ktrap, 0 ≤ diss z)
    (hdiss_zero : ∀ z ∈ Ktrap, diss z = 0 → z = uStar)
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt (V ∘ u) (-diss (u t)) t) :
    ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧ Tendsto (u ∘ seq) atTop (𝓝 uStar) := by
  have hVu_cont : ContinuousOn (V ∘ u) (Ici 0) := hV_cont.comp hu_cont fun t ht ↦ hu_trap t ht
  have hex_η : ∀ n : ℕ, ∃ η ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
      -diss (u η) = V (u ((n : ℝ) + 2)) - V (u ((n : ℝ) + 1)) := fun n ↦ by
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (V ∘ u) (fun t ↦ -diss (u t))
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      (hVu_cont.mono fun t ht ↦ mem_Ici.mpr (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]))
      (fun t ht ↦ hderiv t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]))
    exact ⟨η, hη, by simpa [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring] using hslope⟩
  choose η hη hη_eq using hex_η
  have hη_nn : ∀ n : ℕ, 0 ≤ η n := fun n ↦ by linarith [(hη n).1, Nat.cast_nonneg (α := ℝ) n]
  have hanti : Antitone (fun n : ℕ ↦ V (u ((n : ℝ) + 1))) := antitone_nat_of_succ_le fun n ↦ by
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    linarith [hη_eq n, hdiss_nn (u (η n)) (hu_trap (η n) (hη_nn n))]
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ V (u ((n : ℝ) + 1))) := by
    obtain ⟨z_min, _, hz_min⟩ := hKtrap.exists_isMinOn ⟨u 0, hu_trap 0 le_rfl⟩ hV_cont
    exact ⟨V z_min, by rintro _ ⟨n, rfl⟩; exact hz_min (hu_trap _ (by positivity))⟩
  have hlim_seq := tendsto_atTop_ciInf hanti hbdd
  have hshift : Tendsto (fun n : ℕ ↦ V (u ((n : ℝ) + 2))) atTop
      (𝓝 (⨅ n : ℕ, V (u ((n : ℝ) + 1)))) := by
    have hs := hlim_seq.comp (tendsto_add_atTop_nat 1)
    exact (show (fun n : ℕ ↦ V (u (((n + 1 : ℕ) : ℝ) + 1))) =
      fun n : ℕ ↦ V (u ((n : ℝ) + 2)) by ext n; push_cast; ring_nf) ▸ hs
  have hdiss_lim : Tendsto (fun n : ℕ ↦ diss (u (η n))) atTop (𝓝 0) := by
    simpa [← hη_eq] using (hshift.sub hlim_seq).neg
  obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ := hKtrap.tendsto_subseq fun n ↦ hu_trap (η n) (hη_nn n)
  have hφ_nhdsW : Tendsto (fun k : ℕ ↦ u (η (φ k))) atTop (𝓝[Ktrap] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ hu_trap (η (φ k)) (hη_nn _)⟩
  have hz_eq : z = uStar := hdiss_zero z hz_mem
    (tendsto_nhds_unique ((hdiss_cont z hz_mem).tendsto.comp hφ_nhdsW)
      (hdiss_lim.comp hφ_mono.tendsto_atTop))
  subst hz_eq
  refine ⟨fun k ↦ η (φ k), tendsto_atTop_mono (fun k ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ)),
    hφ_lim⟩
  have h1 : (φ k : ℝ) + 1 < η (φ k) := (hη (φ k)).1
  have h2 : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
  linarith

private lemma exists_exp_bound_of_tail {g : ℝ → ℝ} {T K₀ α : ℝ}
    (hg_nn : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hg_cont : ContinuousOn g (Icc 0 T)) (hT : 0 ≤ T)
    (hα : 0 < α) (htail : ∀ t ≥ T, g t ≤ K₀ * Real.exp (-α * t)) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), g t ≤ C * Real.exp (-α * t) := by
  obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hg_cont
  let C : ℝ := max 1 (max (g t_max * Real.exp (α * T)) K₀)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t T with hle | hgt
  · have hexp1 : 1 ≤ Real.exp (α * T) * Real.exp (-α * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    calc g t ≤ g t_max := ht_max ⟨ht, hle⟩
      _ = g t_max * 1 := (mul_one _).symm
      _ ≤ g t_max * (Real.exp (α * T) * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left hexp1 (hg_nn t_max ht_mem)
      _ = (g t_max * Real.exp (α * T)) * Real.exp (-α * t) := by ring
      _ ≤ C * Real.exp (-α * t) := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  · exact (htail t hgt.le).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- **Subsequence accumulation + Hurwitz linearization implies global exponential convergence**. -/
theorem exists_exp_decay_of_isGlobalForwardODESol_subseq {F : Type*} [Fintype F] [DecidableEq F]
    {v : (F → ℝ) → (F → ℝ)} {Ω : Set (F → ℝ)} {u₀ uStar : F → ℝ} {u : ℝ → F → ℝ}
    {JStar : Matrix F F ℝ} (hu : ODE.IsGlobalForwardODESol v Ω u₀ u) (hv0 : v uStar = 0)
    (hfderiv : HasFDerivAt v (LinearMap.toContinuousLinearMap JStar.mulVecLin) uStar)
    (hJ : JStar.IsHurwitzStable)
    (hacc : ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧ Tendsto (u ∘ seq) atTop (𝓝 uStar)) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ∧
        Tendsto u atTop (𝓝 uStar) := by
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hv0 hfderiv hJ
  obtain ⟨seq, hseq_top, hseq_lim⟩ := hacc
  have hev_ball : ∀ᶠ n in atTop, ‖u (seq n) - uStar‖ < δ := by
    filter_upwards [hseq_lim.eventually (Metric.ball_mem_nhds uStar hδ.1)] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  obtain ⟨n₀, ht₁, hx0⟩ := ((hseq_top.eventually (eventually_ge_atTop (0 : ℝ))).and hev_ball).exists
  set t₁ : ℝ := seq n₀
  have hshift := hu.shift ht₁
  have htail : ∀ t ≥ t₁, ‖u t - uStar‖ ≤ (K * Real.exp (α * t₁) * δ) * Real.exp (-α * t) := by
    intro t ht
    have hstep := (hdec (fun s ↦ u (s + t₁)) hshift.continuousOn
      (fun s hs' ↦ hshift.hasDerivWithinAt hs') (by simpa using hx0) (t - t₁)
      (sub_nonneg.mpr ht)).2
    simp only [sub_add_cancel, zero_add] at hstep
    calc ‖u t - uStar‖ ≤ K * Real.exp (-α * (t - t₁)) * δ :=
          hstep.trans (mul_le_mul_of_nonneg_left hx0.le (by positivity))
      _ = (K * Real.exp (α * t₁) * δ) * Real.exp (-α * t) := by
          rw [show -α * (t - t₁) = α * t₁ + -α * t by ring, Real.exp_add]; ring
  have hu_Icc : ContinuousOn u (Icc 0 t₁) := hu.continuousOn.mono fun _ ht ↦ mem_Ici.mpr ht.1
  have hg_cont : ContinuousOn (fun t : ℝ ↦ ‖u t - uStar‖) (Icc 0 t₁) :=
    continuous_norm.comp_continuousOn (hu_Icc.sub continuousOn_const)
  obtain ⟨C, hC, hbound⟩ := exists_exp_bound_of_tail (g := fun t : ℝ ↦ ‖u t - uStar‖)
    (fun _ _ ↦ norm_nonneg _) hg_cont ht₁ hα htail
  refine ⟨C, hC, α, hα, hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hneg_top : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hα tendsto_id)
  have hexp_zero : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp hneg_top)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbound t ht

/-- **Combined Lyapunov dissipation + compact-trapping global existence and exponential convergence
bridge**: if `V` has Fréchet derivative `V'` on `Ω` with `V' z (v z) = -diss z ≤ 0`, local solutions
satisfying `V (u t) ≤ V u₀` stay in compact `Ktrap ⊆ Ω`, `diss` vanishes on `Ktrap` only at `uStar`,
and `v` has Hurwitz-stable Jacobian at `uStar`, then `u' = v(u)` has a unique global forward
solution, which stays in `Ktrap` and converges exponentially fast to `uStar`. -/
theorem existsUnique_globalForwardODESol_of_lyapunov_trap {F : Type*} [Fintype F] [DecidableEq F]
    {v : (F → ℝ) → (F → ℝ)} {Ω Ktrap : Set (F → ℝ)} {u₀ uStar : F → ℝ}
    {V diss : (F → ℝ) → ℝ} {V' : (F → ℝ) → (F → ℝ) →L[ℝ] ℝ} {JStar : Matrix F F ℝ}
    (hΩ_open : IsOpen Ω) (hv_lip : LocallyLipschitzOn Ω v)
    (hKtrap : IsCompact Ktrap) (hKtrap_sub : Ktrap ⊆ Ω) (hu₀ : u₀ ∈ Ktrap)
    (hV' : ∀ z ∈ Ω, HasFDerivAt V (V' z) z)
    (hdiss_eq : ∀ z ∈ Ω, V' z (v z) = -diss z)
    (hdiss_cont : ContinuousOn diss Ktrap) (hdiss_nn : ∀ z ∈ Ω, 0 ≤ diss z)
    (hdiss_zero : ∀ z ∈ Ktrap, diss z = 0 → z = uStar)
    (htrap : ∀ T ≥ (0 : ℝ), ∀ u : ℝ → F → ℝ, ODE.IsLocalForwardODESol v Ω u₀ T u →
      (∀ t ∈ Icc 0 T, V (u t) ≤ V u₀) → ∀ t ∈ Icc 0 T, u t ∈ Ktrap)
    (hv0 : v uStar = 0)
    (hfderiv : HasFDerivAt v (LinearMap.toContinuousLinearMap JStar.mulVecLin) uStar)
    (hJ : JStar.IsHurwitzStable) :
    ∃ u : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v Ω u₀ u ∧
      (∀ t ≥ (0 : ℝ), u t ∈ Ktrap) ∧
      (∀ w : ℝ → F → ℝ, ODE.IsGlobalForwardODESol v Ω u₀ w → EqOn w u (Ici 0)) ∧
      (∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
        (∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t)) ∧
          Tendsto u atTop (𝓝 uStar)) := by
  have hV_cont_Ω : ContinuousOn V Ω := fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt
  have htrap' : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → F → ℝ, ODE.IsLocalForwardODESol v Ω u₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ Ktrap := by
    intro T hT x hx
    refine htrap T hT x hx fun t ht ↦ ?_
    have hcomp : ContinuousOn (V ∘ x) (Icc 0 t) :=
      hV_cont_Ω.comp (hx.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
        fun _ hs ↦ hx.mem_domain ⟨hs.1, hs.2.trans ht.2⟩
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
      (V' := fun s ↦ -diss (x s)) (lam := 0) hcomp
      (fun s hs ↦ ((hV' (x s) (hx.mem_domain ⟨hs.1, hs.2.le.trans ht.2⟩)).comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩)).congr_deriv
        (hdiss_eq _ (hx.mem_domain ⟨hs.1, hs.2.le.trans ht.2⟩)))
      (fun s hs ↦ by simp [hdiss_nn _ (hx.mem_domain ⟨hs.1, hs.2.le.trans ht.2⟩)])
      ⟨ht.1, le_rfl⟩
    simpa [hx.apply_zero] using hle
  obtain ⟨u, hu, hu_trap, hu_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    hΩ_open hv_lip hKtrap hKtrap_sub hu₀ htrap'
  have hacc := exists_subseq_tendsto_of_lyapunov_dissipation hu.continuousOn hKtrap hu_trap
    (hV_cont_Ω.mono hKtrap_sub) hdiss_cont (fun z hz ↦ hdiss_nn z (hKtrap_sub hz)) hdiss_zero
    fun t ht ↦ ((hV' (u t) (hu.mem_domain ht.le)).comp_hasDerivAt t (hu.hasDerivAt ht)).congr_deriv
      (hdiss_eq _ (hu.mem_domain ht.le))
  exact ⟨u, hu, hu_trap, hu_uniq,
    exists_exp_decay_of_isGlobalForwardODESol_subseq hu hv0 hfderiv hJ hacc⟩

/-- **Equivalence between radius- and conformal-coordinate global forward ODE solutions**. -/
theorem isGlobalForwardODESol_radiusFlowField_iff {F : Type*} [Fintype F]
    {w : (F → ℝ) → (F → ℝ)} {r₀ : F → ℝ} {r : ℝ → F → ℝ} :
    ODE.IsGlobalForwardODESol (radiusFlowField w) Set.univ r₀ r ↔
      ODE.IsGlobalForwardODESol w (negOrthant F) (uVecOfRadius r₀)
        (fun t ↦ uVecOfRadius (r t)) := by
  constructor
  · intro hr
    refine ⟨by simp [hr.apply_zero], fun t _ ↦ uVecOfRadius_mem_negOrthant (r t), fun t ht ↦ ?_⟩
    rw [hasDerivWithinAt_pi]; intro f
    refine ((hasDerivAt_uOfRadius (r t f)).comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mp (hr.hasDerivWithinAt ht) f)).congr_deriv ?_
    simp only [radiusFlowField_apply]
    have hexp : Real.exp (-r t f) * Real.exp (r t f) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 2 * Real.exp (-r t f) * (1 / 2 * Real.exp (r t f) * w (uVecOfRadius (r t)) f)
        = (Real.exp (-r t f) * Real.exp (r t f)) * w (uVecOfRadius (r t)) f := by ring
      _ = w (uVecOfRadius (r t)) f := by rw [hexp, one_mul]
  · intro hu
    refine ⟨uVecOfRadius_injective F hu.apply_zero, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
    rw [hasDerivWithinAt_pi]; intro f
    have hcomp := (hasDerivAt_radiusOfU (uOfRadius_neg (r t f))).comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mp (hu.hasDerivWithinAt ht) f)
    rw [show (radiusOfU ∘ fun x ↦ uVecOfRadius (r x) f) = fun s ↦ r s f by ext s; simp] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [radiusFlowField_apply, uOfRadius_def, Real.exp_neg]
    field_simp [(Real.exp_pos (r t f)).ne']

/-- Pushing a global forward ODE solution `u` on `negOrthant F` through `radiusVecOfU` yields a
global forward solution of `radiusFlowField w` on `F → ℝ`. -/
theorem isGlobalForwardODESol_radiusVecOfU {F : Type*} [Fintype F] {w : (F → ℝ) → (F → ℝ)}
    {u₀ : F → ℝ} {u : ℝ → F → ℝ} (hu : ODE.IsGlobalForwardODESol w (negOrthant F) u₀ u) :
    ODE.IsGlobalForwardODESol (radiusFlowField w) Set.univ (radiusVecOfU u₀)
      (fun t ↦ radiusVecOfU (u t)) := by
  rw [isGlobalForwardODESol_radiusFlowField_iff]
  have hu0 := uVecOfRadius_radiusVecOfU (hu.apply_zero ▸ hu.mem_domain (le_rfl : (0 : ℝ) ∈ Ici 0))
  have heq : EqOn (fun t ↦ uVecOfRadius (radiusVecOfU (u t))) u (Ici 0) :=
    fun t ht ↦ uVecOfRadius_radiusVecOfU (hu.mem_domain ht)
  refine ⟨by rw [heq (le_rfl : (0 : ℝ) ∈ Ici 0), hu.apply_zero, hu0],
    fun t ht ↦ by rw [heq ht]; exact hu.mem_domain ht, fun t ht ↦ ?_⟩
  rw [heq ht]; exact (hu.hasDerivWithinAt ht).congr heq (heq ht)

/-- **Exponential convergence transfer from conformal coordinates `u` to radii `r`**. -/
theorem exists_radius_exp_decay_of_uVec_exp_decay {F : Type*} [Fintype F] {u : ℝ → F → ℝ}
    {rStar : F → ℝ} {C α : ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ negOrthant F) (hC : 0 < C) (hα : 0 < α)
    (hdec : ∀ t ≥ (0 : ℝ), ‖u t - uVecOfRadius rStar‖ ≤ C * Real.exp (-α * t)) :
    ∃ C' > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖radiusVecOfU (u t) - rStar‖ ≤ C' * Real.exp (-α * t) := by
  by_cases hF : Nonempty F
  · have : Nonempty F := hF
    let uStar : F → ℝ := uVecOfRadius rStar
    let δ₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun f ↦ -uStar f) / 2
    have hδ₀_pos : 0 < δ₀ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun f _ ↦
      neg_pos.mpr (uVecOfRadius_mem_negOrthant rStar f))
    have huStar_le : ∀ f : F, uStar f ≤ -2 * δ₀ := fun f ↦ by
      have hle : 2 * δ₀ ≤ -uStar f := by
        dsimp [δ₀]; linarith [Finset.inf'_le (fun g ↦ -uStar g) (Finset.mem_univ f)]
      linarith
    let T₁ : ℝ := max 0 (Real.log (C / δ₀) / α)
    have htail : ∀ t ≥ T₁, ‖radiusVecOfU (u t) - rStar‖ ≤ (C / δ₀) * Real.exp (-α * t) := by
      intro t ht
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have hexp_le : C * Real.exp (-α * t) ≤ δ₀ := by
        have hmul : Real.log (C / δ₀) ≤ α * t := by
          rw [mul_comm]; exact (div_le_iff₀ hα).mp ((le_max_right _ _).trans ht)
        have hexp : C / δ₀ ≤ Real.exp (α * t) := by
          rw [← Real.exp_log (div_pos hC hδ₀_pos)]; exact Real.exp_le_exp.mpr hmul
        have hC_le : C ≤ δ₀ * Real.exp (α * t) := by
          rw [mul_comm]; exact (div_le_iff₀ hδ₀_pos).mp hexp
        calc C * Real.exp (-α * t)
            ≤ (δ₀ * Real.exp (α * t)) * Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
          _ = δ₀ * (Real.exp (α * t) * Real.exp (-α * t)) := by ring
          _ = δ₀ := by
              rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f ↦ ?_
      have hcoord : |u t f - uStar f| ≤ C * Real.exp (-α * t) :=
        (norm_le_pi_norm (u t - uStar) f).trans (hdec t ht0)
      have hutf_le : u t f ≤ -δ₀ := by
        linarith [(le_abs_self (u t f - uStar f)).trans (hcoord.trans hexp_le), huStar_le f]
      have hlip : |radiusOfU (u t f) - radiusOfU (uStar f)| ≤ (1 / δ₀) * |u t f - uStar f| :=
        abs_radiusOfU_sub_le hδ₀_pos hutf_le (by linarith [huStar_le f])
      have hrStar : radiusOfU (uStar f) = rStar f := radiusOfU_uOfRadius (rStar f)
      simpa [Real.norm_eq_abs, radiusVecOfU_apply, hrStar, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc] using
        hlip.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))
    have hr_cont : ContinuousOn (fun t : ℝ ↦ ‖radiusVecOfU (u t) - rStar‖) (Icc 0 T₁) := by
      refine continuous_norm.comp_continuousOn ((continuousOn_pi.mpr fun f ↦ ?_).sub
        continuousOn_const)
      exact continuousOn_radiusOfU.comp ((continuous_apply f).comp_continuousOn
        (hu_cont.mono fun _ ht ↦ mem_Ici.mpr ht.1)) fun t ht ↦ hu_mem t ht.1 f
    exact exists_exp_bound_of_tail (g := fun t : ℝ ↦ ‖radiusVecOfU (u t) - rStar‖)
      (fun _ _ ↦ norm_nonneg _) hr_cont (le_max_left _ _) hα htail
  · have : IsEmpty F := not_nonempty_iff.mp hF
    refine ⟨C, hC, fun t _ ↦ ?_⟩
    rw [Subsingleton.elim (radiusVecOfU (u t) - rStar) 0, norm_zero]; positivity

/-- **Asymptotic equilibrium necessity**: if a global forward ODE solution `u` of `u' = v(u)` on `Ω`
converges as `t → +∞` to `uStar`, and `v` is continuous within `Ω` at `uStar`, then
`v uStar = 0`. -/
theorem eq_zero_of_isGlobalForwardODESol_tendsto {F : Type*} [Fintype F] {v : (F → ℝ) → (F → ℝ)}
    {Ω : Set (F → ℝ)} {u₀ uStar : F → ℝ} {u : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol v Ω u₀ u) (hlim : Tendsto u atTop (𝓝 uStar))
    (hv_cont : ContinuousWithinAt v Ω uStar) : v uStar = 0 := by
  ext f
  have hex_η : ∀ n : ℕ, ∃ η ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
      v (u η) f = u ((n : ℝ) + 2) f - u ((n : ℝ) + 1) f := fun n ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ u t f) (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
      ((continuous_apply f).comp_continuousOn hu.continuousOn).mono fun t ht ↦
        mem_Ici.mpr (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
    have hder : ∀ t ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
        HasDerivAt (fun s : ℝ ↦ u s f) (v (u t) f) t :=
      fun t ht ↦ (hasDerivAt_pi.mp (hu.hasDerivAt
        (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]))) f
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ u s f)
      (fun t ↦ v (u t) f) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2) hcont hder
    exact ⟨η, hη, by simpa [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring] using hslope⟩
  choose η hη hη_eq using hex_η
  have hη_gt : ∀ n : ℕ, (n : ℝ) + 1 < η n := fun n ↦ (hη n).1
  have hη_top : Tendsto η atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [hη_gt n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  have huη_nhdsW : Tendsto (fun n : ℕ ↦ u (η n)) atTop (𝓝[Ω] uStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.comp hη_top, Eventually.of_forall fun n ↦
      hu.mem_domain (by linarith [hη_gt n, Nat.cast_nonneg (α := ℝ) n])⟩
  have hlhs : Tendsto (fun n : ℕ ↦ v (u (η n)) f) atTop (𝓝 (v uStar f)) :=
    (continuous_apply f).continuousAt.tendsto.comp (hv_cont.tendsto.comp huη_nhdsW)
  have hrhs : Tendsto (fun n : ℕ ↦ u ((n : ℝ) + 2) f - u ((n : ℝ) + 1) f) atTop (𝓝 0) := by
    have ht1 := tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht2 := tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (((continuous_apply f).continuousAt.tendsto.comp hlim).comp ht2).sub
      (((continuous_apply f).continuousAt.tendsto.comp hlim).comp ht1)
  simpa [Pi.zero_apply] using tendsto_nhds_unique hlhs (by simpa only [← hη_eq] using hrhs)

/-- **Upper-barrier comparison along a local forward ODE trajectory**: if `u` is a local forward
ODE solution of `u' = v(u)` in `negOrthant F` on `[0, T]` with `u₀ f ≤ c` and `v (u t) f < 0`
whenever `c < u t f`, then `u t f ≤ c` for all `t ∈ [0, T]`. -/
theorem le_of_local_deriv_neg {F : Type*} [Fintype F] {v : (F → ℝ) → (F → ℝ)} {u₀ : F → ℝ}
    {T : ℝ} {u : ℝ → F → ℝ} (hx : ODE.IsLocalForwardODESol v (negOrthant F) u₀ T u) (f : F)
    {c : ℝ} (hu₀ : u₀ f ≤ c) (hbar : ∀ t ∈ Icc 0 T, c < u t f → v (u t) f < 0) :
    ∀ t ∈ Icc 0 T, u t f ≤ c := by
  intro t₀ ht₀; by_contra hgt; push Not at hgt
  obtain ⟨tm, htm, htm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hx.nonneg⟩
    ((continuous_apply f).comp_continuousOn hx.continuousOn)
  have htm_gt : c < u tm f := hgt.trans_le (htm_max ht₀)
  have htm_pos : 0 < tm := (eq_or_lt_of_le htm.1).resolve_left fun h0 ↦ by
    subst h0; rw [hx.apply_zero] at htm_gt; linarith
  have hsub : Ico 0 tm ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans htm.2⟩
  have hder : HasDerivWithinAt (fun s ↦ u s f) (v (u tm) f) (Ico 0 tm) tm :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).hasFDerivAt.comp_hasDerivWithinAt
      tm (hx.hasDerivWithinAt htm)).mono hsub
  have hslope_lim : Tendsto (slope (fun s ↦ u s f) tm) (𝓝[Ico 0 tm] tm) (𝓝 (v (u tm) f)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hder
    rwa [Set.sdiff_singleton_eq_self fun h : tm ∈ Ico 0 tm ↦ h.2.false] at hs
  have : (𝓝[Ico 0 tm] tm).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico htm_pos.ne]; exact ⟨htm_pos.le, le_rfl⟩)
  have hslope_nn : ∀ᶠ s in 𝓝[Ico 0 tm] tm, 0 ≤ slope (fun s ↦ u s f) tm s := by
    filter_upwards [self_mem_nhdsWithin] with s hs; rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (htm_max (hsub hs))) (sub_nonpos.mpr hs.2.le)
  linarith [ge_of_tendsto hslope_lim hslope_nn, hbar tm htm htm_gt]

private lemma tendsto_of_exp_decay {E' : Type*} [SeminormedAddCommGroup E'] {x : ℝ → E'}
    {xStar : E'} {C α : ℝ} (hα : 0 < α)
    (hdec : ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ ≤ C * Real.exp (-α * t)) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hneg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hα tendsto_id)
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp hneg)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdec t ht

/-- **Asymptotic equilibrium necessity along a continuous coordinate map**: if `φ ∘ r` is a global
forward ODE solution of `v` on `Ω`, `r` decays exponentially to `rStar`, `φ` is continuous at
`rStar`, and `v` is continuous within `Ω` at `φ rStar`, then `v (φ rStar) = 0`. -/
theorem eq_zero_of_isGlobalForwardODESol_map_exp_decay {F : Type*} [Fintype F]
    {v φ : (F → ℝ) → (F → ℝ)} {Ω : Set (F → ℝ)} {r₀ rStar : F → ℝ} {r : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol v Ω (φ r₀) (fun t ↦ φ (r t))) (hφ_cont : ContinuousAt φ rStar)
    {C α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ (0 : ℝ), ‖r t - rStar‖ ≤ C * Real.exp (-α * t))
    (hv_cont : ContinuousWithinAt v Ω (φ rStar)) : v (φ rStar) = 0 :=
  eq_zero_of_isGlobalForwardODESol_tendsto hu (hφ_cont.tendsto.comp (tendsto_of_exp_decay hα hdec))
    hv_cont

/-- **Asymptotic equilibrium necessity under exponential decay**: if a global forward ODE solution
`u` of `u' = v(u)` on `Ω` decays exponentially to `uStar` (`α > 0`) and `v` is continuous within
`Ω` at `uStar`, then `v uStar = 0`. -/
theorem eq_zero_of_isGlobalForwardODESol_exp_decay {F : Type*} [Fintype F]
    {v : (F → ℝ) → (F → ℝ)} {Ω : Set (F → ℝ)} {u₀ uStar : F → ℝ} {u : ℝ → F → ℝ}
    (hu : ODE.IsGlobalForwardODESol v Ω u₀ u) {C α : ℝ} (hα : 0 < α)
    (hdec : ∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ C * Real.exp (-α * t))
    (hv_cont : ContinuousWithinAt v Ω uStar) : v uStar = 0 :=
  eq_zero_of_isGlobalForwardODESol_map_exp_decay hu continuousAt_id hα hdec hv_cont

end

end GeneralizedCirclePattern
end Papers.arxiv_2504_09172
