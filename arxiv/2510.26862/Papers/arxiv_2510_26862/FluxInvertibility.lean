module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for
   One-dimensional Shallow Water Models", arXiv:2510.26862 (v1),
   https://arxiv.org/abs/2510.26862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26862.MovingEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shallow Water Flux Invertibility, Critical-Point Detection, and Moving Witnesses

Froude critical-point criterion, regime-wise physical flux injectivity for Saint–Venant and
rotating shallow water systems, hydrostatic pressure flux invertibility at rest, and explicit
non-constant moving-water inhabitation and fourth-order accuracy witnesses for `arXiv:2510.26862v1`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `svFroudeNumber`, `svCriticalKappa`, `svFlux_one_pos`,
  `rswFlux_one_pos`, `svCriticalKappa_eq_froude`, `svCriticalKappa_le`, `svCriticalKappa_eq_iff`,
  `svFlux_injOn_subcritical`, `svFlux_injOn_supercritical`, `rswFlux_injOn_subcritical`,
  `rswFlux_injOn_supercritical`, `hydrostaticPressureFlux`, `hydrostaticDepthInv`,
  `hydrostaticPressureFlux_invertible`, `svMovingEquilibrium_nonvacuity`,
  `rswMovingEquilibrium_fourthOrder_nonvacuity`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Remark 3.5 (L1314–1320): `svFroudeNumber`, `svCriticalKappa`, `svFlux_one_pos`,
    `rswFlux_one_pos`, `svCriticalKappa_eq_froude`, `svCriticalKappa_le`,
    `svCriticalKappa_eq_iff`, `svFlux_injOn_subcritical`, `svFlux_injOn_supercritical`,
    `rswFlux_injOn_subcritical`, `rswFlux_injOn_supercritical`.
  - Proposition 3.4 `\label{prop3}` (L1245–1276): `svMovingEquilibrium_nonvacuity`,
    `rswMovingEquilibrium_fourthOrder_nonvacuity`.
  - Proposition 3.6(2) `\label{prop2}` (L1331–1370): `hydrostaticPressureFlux`,
    `hydrostaticDepthInv`, `hydrostaticPressureFlux_invertible`.
-/

public section

namespace Papers.arxiv_2510_26862

private theorem ext_fin2 {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem ext_fin3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Shallow Water Flux Invertibility and Critical-Point Detection -/

/-- Dimensionless Froude number $\mathrm{Fr} = u / \sqrt{gh}$ of a Saint–Venant state. -/
noncomputable def svFroudeNumber (g : ℝ) (u : Fin 2 → ℝ) : ℝ := svVelocity u / Real.sqrt (g * u 0)

@[simp] theorem svFroudeNumber_apply (g : ℝ) (u : Fin 2 → ℝ) :
    svFroudeNumber g u = svVelocity u / Real.sqrt (g * u 0) := by rfl

/-- Dimensionless flux-space critical-point indicator $\kappa = g f_1^4 / f_2^3$. -/
noncomputable def svCriticalKappa (g f1 f2 : ℝ) : ℝ := g * f1 ^ 4 / f2 ^ 3

@[simp] theorem svCriticalKappa_apply (g f1 f2 : ℝ) :
    svCriticalKappa g f1 f2 = g * f1 ^ 4 / f2 ^ 3 := by rfl

/-- Strict positivity of the momentum flux $f_2 > 0$ for wet states ($g > 0, h > 0$). -/
theorem svFlux_one_pos {g : ℝ} {u : Fin 2 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    0 < svFlux g u 1 := by simp only [svFlux_one, ne_of_gt hu, ↓reduceIte]; positivity

/-- Strict positivity of the longitudinal momentum flux $f_2 > 0$ for rotating shallow water. -/
theorem rswFlux_one_pos {g : ℝ} {u : Fin 3 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    0 < rswFlux g u 1 := by simp only [rswFlux_one, ne_of_gt hu, ↓reduceIte]; positivity

private theorem svFroudeNumber_sq {g : ℝ} {u : Fin 2 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    (svFroudeNumber g u) ^ 2 = (u 1) ^ 2 / (g * (u 0) ^ 3) := by
  simp only [svFroudeNumber_apply, svVelocity_apply, ne_of_gt hu, ↓reduceIte]
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hg hu))]
  field_simp [ne_of_gt hg, ne_of_gt hu]

/-- Exact rational expression $\kappa = 8\,\mathrm{Fr}^4 / (2\,\mathrm{Fr}^2 + 1)^3$. -/
theorem svCriticalKappa_eq_froude {g : ℝ} {u : Fin 2 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    svCriticalKappa g (svFlux g u 0) (svFlux g u 1) =
      8 * (svFroudeNumber g u) ^ 4 / (2 * (svFroudeNumber g u) ^ 2 + 1) ^ 3 := by
  have hDen : 0 < 2 * (u 1) ^ 2 + g * (u 0) ^ 3 := by positivity
  simp only [svCriticalKappa_apply, svFlux_zero, svFlux_one, ne_of_gt hu, ↓reduceIte]
  rw [show (svFroudeNumber g u) ^ 4 = ((svFroudeNumber g u) ^ 2) ^ 2 by ring,
    svFroudeNumber_sq hg hu]; field_simp [ne_of_gt hg, ne_of_gt hu, ne_of_gt hDen]; ring

/-- Sharp upper bound $\kappa \le 8/27$ on all wet shallow water states ($g > 0, h > 0$). -/
theorem svCriticalKappa_le {g : ℝ} {u : Fin 2 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    svCriticalKappa g (svFlux g u 0) (svFlux g u 1) ≤ 8 / 27 := by
  rw [svCriticalKappa_eq_froude hg hu]; let s := (svFroudeNumber g u) ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  rw [show (svFroudeNumber g u) ^ 4 = s ^ 2 by ring,
    show 2 * (svFroudeNumber g u) ^ 2 + 1 = 2 * s + 1 by rfl,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (s - 1),
    show 8 * (2 * s + 1) ^ 3 - 8 * s ^ 2 * 27 = 8 * (s - 1) ^ 2 * (8 * s + 1) by ring]

/-- Critical-flow detection criterion: $\kappa = 8/27 \iff \lvert u \rvert = \sqrt{gh}$. -/
theorem svCriticalKappa_eq_iff {g : ℝ} {u : Fin 2 → ℝ} (hg : 0 < g) (hu : 0 < u 0) :
    svCriticalKappa g (svFlux g u 0) (svFlux g u 1) = 8 / 27 ↔
      |svVelocity u| = Real.sqrt (g * u 0) := by
  rw [svCriticalKappa_eq_froude hg hu]; let s := (svFroudeNumber g u) ^ 2
  have hs : 0 ≤ s := sq_nonneg _; have hc := Real.sqrt_pos.mpr (mul_pos hg hu)
  rw [show (svFroudeNumber g u) ^ 4 = s ^ 2 by ring,
    show 2 * (svFroudeNumber g u) ^ 2 + 1 = 2 * s + 1 by rfl,
    div_eq_div_iff (by positivity) (by norm_num)]
  have hsEq : 8 * s ^ 2 * 27 = 8 * (2 * s + 1) ^ 3 ↔ s = 1 := ⟨fun h ↦ by
    rcases mul_eq_zero.mp (by linarith [show 8 * s ^ 2 * 27 - 8 * (2 * s + 1) ^ 3 =
      -8 * (s - 1) ^ 2 * (8 * s + 1) by ring] : (s - 1) ^ 2 * (8 * s + 1) = 0) with h1 | h2
    · linarith [sq_eq_zero_iff.mp h1]
    · linarith, fun h ↦ by rw [h]; norm_num⟩
  rw [hsEq]; dsimp only [s]
  rw [svFroudeNumber_apply, div_pow, div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hc)),
    ← sq_abs (svVelocity u), sq_eq_sq₀ (abs_nonneg _) (le_of_lt hc)]

private theorem svFlux_eq_imp_eq {g : ℝ} {u w : Fin 2 → ℝ} (hg : 0 < g) (hu0 : 0 < u 0)
    (hw0 : 0 < w 0) (hu1 : u 1 ≠ 0)
    (hReg : (|svVelocity u| < Real.sqrt (g * u 0) ∧ |svVelocity w| < Real.sqrt (g * w 0)) ∨
      (Real.sqrt (g * u 0) < |svVelocity u| ∧ Real.sqrt (g * w 0) < |svVelocity w|))
    (hFlux : svFlux g u = svFlux g w) : u = w := by
  have hSub {z} (hz : 0 < z 0) (h : |svVelocity z| < Real.sqrt (g * z 0)) :
      (svFroudeNumber g z) ^ 2 < 1 := by
    have hc := Real.sqrt_pos.mpr (mul_pos hg hz)
    rw [svFroudeNumber_apply, div_pow, div_lt_one (sq_pos_of_pos hc), ← sq_abs (svVelocity z)]
    nlinarith [abs_nonneg (svVelocity z)]
  have hSup {z} (hz : 0 < z 0) (h : Real.sqrt (g * z 0) < |svVelocity z|) :
      1 < (svFroudeNumber g z) ^ 2 := by
    have hc := Real.sqrt_pos.mpr (mul_pos hg hz)
    rw [svFroudeNumber_apply, div_pow, one_lt_div (sq_pos_of_pos hc), ← sq_abs (svVelocity z)]
    nlinarith [abs_nonneg (svVelocity z)]
  have hq : u 1 = w 1 := by simpa [svFlux_zero] using congr_fun hFlux 0
  let s₁ := (svFroudeNumber g u) ^ 2; let s₂ := (svFroudeNumber g w) ^ 2
  have hw1 : w 1 ≠ 0 := hq ▸ hu1
  have hs₁ : 0 < s₁ := by dsimp only [s₁]; rw [svFroudeNumber_sq hg hu0]; positivity
  have hs₂ : 0 < s₂ := by dsimp only [s₂]; rw [svFroudeNumber_sq hg hw0]; positivity
  have hKap : 8 * s₁ ^ 2 / (2 * s₁ + 1) ^ 3 = 8 * s₂ ^ 2 / (2 * s₂ + 1) ^ 3 := by
    have h1 := svCriticalKappa_eq_froude hg hu0; have h2 := svCriticalKappa_eq_froude hg hw0
    rw [show (svFroudeNumber g u) ^ 4 = s₁ ^ 2 by ring] at h1
    rw [show (svFroudeNumber g w) ^ 4 = s₂ ^ 2 by ring] at h2
    dsimp only [s₁, s₂] at *; rw [← h1, ← h2, hFlux]
  rw [div_eq_div_iff (by positivity) (by positivity)] at hKap
  have hsEq : s₁ = s₂ := by
    rcases mul_eq_zero.mp (by linarith [show s₁ ^ 2 * (2 * s₂ + 1) ^ 3 - s₂ ^ 2 * (2 * s₁ + 1) ^ 3
      = (s₁ - s₂) * (s₁ * (1 - s₂) + s₂ * (1 - s₁) + 8 * s₁ * s₂ * (1 - s₁ * s₂)) by ring] :
      (s₁ - s₂) * (s₁ * (1 - s₂) + s₂ * (1 - s₁) + 8 * s₁ * s₂ * (1 - s₁ * s₂)) = 0) with h | h
    · linarith
    exfalso; rcases hReg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := hSub hu0 h1; have b := hSub hw0 h2
      nlinarith [show s₁ * s₂ < 1 by nlinarith, mul_pos hs₁ hs₂]
    · have a := hSup hu0 h1; have b := hSup hw0 h2
      nlinarith [show 1 < s₁ * s₂ by nlinarith, mul_pos hs₁ hs₂]
  dsimp only [s₁, s₂] at hsEq; rw [svFroudeNumber_sq hg hu0, svFroudeNumber_sq hg hw0, hq,
    div_eq_div_iff (by positivity) (by positivity)] at hsEq
  have hCube : (u 0) ^ 3 = (w 0) ^ 3 :=
    mul_left_cancel₀ (ne_of_gt hg) (mul_left_cancel₀ (pow_ne_zero 2 hw1) (by linarith))
  exact ext_fin2 (by nlinarith [sq_nonneg (u 0 - w 0), mul_pos hu0 hw0]) hq

/-- Strict injectivity of the Saint–Venant physical flux on the subcritical moving-water regime. -/
theorem svFlux_injOn_subcritical {g : ℝ} (hg : 0 < g) :
    Set.InjOn (svFlux g)
      {u : Fin 2 → ℝ | 0 < u 0 ∧ u 1 ≠ 0 ∧ |svVelocity u| < Real.sqrt (g * u 0)} :=
  fun _ ⟨hu0, hu1, huSub⟩ _ ⟨hw0, _, hwSub⟩ hFlux ↦
    svFlux_eq_imp_eq hg hu0 hw0 hu1 (Or.inl ⟨huSub, hwSub⟩) hFlux

/-- Strict injectivity of the Saint–Venant physical flux on the supercritical regime. -/
theorem svFlux_injOn_supercritical {g : ℝ} (hg : 0 < g) :
    Set.InjOn (svFlux g) {u : Fin 2 → ℝ | 0 < u 0 ∧ Real.sqrt (g * u 0) < |svVelocity u|} := by
  rintro u ⟨hu0, huSup⟩ w ⟨hw0, hwSup⟩ hFlux
  have hu1 : u 1 ≠ 0 := fun h0 ↦ by
    have hc := Real.sqrt_pos.mpr (mul_pos hg hu0); simp [svVelocity_apply, h0] at huSup; linarith
  exact svFlux_eq_imp_eq hg hu0 hw0 hu1 (Or.inr ⟨huSup, hwSup⟩) hFlux

private theorem rswFlux_eq_imp_eq_of_sv {g : ℝ} {u w : Fin 3 → ℝ} (hu0 : 0 < u 0) (hu1 : u 1 ≠ 0)
    (h2D : (![u 0, u 1] : Fin 2 → ℝ) = ![w 0, w 1])
    (hFlux : rswFlux g u = rswFlux g w) : u = w := by
  have hh : u 0 = w 0 := congr_fun h2D 0; have hq : u 1 = w 1 := congr_fun h2D 1
  have hf3 := congr_fun hFlux 2
  simp only [rswFlux_two, ← hh, ← hq, ne_of_gt hu0, ↓reduceIte,
    div_left_inj₀ (ne_of_gt hu0)] at hf3
  exact ext_fin3 hh hq (mul_left_cancel₀ hu1 hf3)

/-- Strict injectivity of the rotating shallow water flux on the subcritical regime. -/
theorem rswFlux_injOn_subcritical {g : ℝ} (hg : 0 < g) :
    Set.InjOn (rswFlux g)
      {u : Fin 3 → ℝ | 0 < u 0 ∧ u 1 ≠ 0 ∧ |rswVelocityU u| < Real.sqrt (g * u 0)} :=
  fun _ ⟨hu0, hu1, huSub⟩ _ ⟨hw0, hw1, hwSub⟩ hFlux ↦
    rswFlux_eq_imp_eq_of_sv hu0 hu1 (svFlux_injOn_subcritical hg
      ⟨hu0, hu1, by simpa [svVelocity_apply, rswVelocityU_apply] using huSub⟩
      ⟨hw0, hw1, by simpa [svVelocity_apply, rswVelocityU_apply] using hwSub⟩
      (ext_fin2 (by simpa using congr_fun hFlux 0) (by simpa using congr_fun hFlux 1))) hFlux

/-- Strict injectivity of the rotating shallow water flux on the supercritical regime. -/
theorem rswFlux_injOn_supercritical {g : ℝ} (hg : 0 < g) :
    Set.InjOn (rswFlux g) {u : Fin 3 → ℝ | 0 < u 0 ∧ Real.sqrt (g * u 0) < |rswVelocityU u|} := by
  rintro u ⟨hu0, huSup⟩ w ⟨hw0, hwSup⟩ hFlux
  have hu1 : u 1 ≠ 0 := fun h0 ↦ by
    have hc := Real.sqrt_pos.mpr (mul_pos hg hu0); simp [rswVelocityU_apply, h0] at huSup; linarith
  exact rswFlux_eq_imp_eq_of_sv hu0 hu1 (svFlux_injOn_supercritical hg
    ⟨hu0, by simpa [svVelocity_apply, rswVelocityU_apply] using huSup⟩
    ⟨hw0, by simpa [svVelocity_apply, rswVelocityU_apply] using hwSup⟩
    (ext_fin2 (by simpa using congr_fun hFlux 0) (by simpa using congr_fun hFlux 1))) hFlux

/-! ### 2. Hydrostatic Pressure Flux Invertibility at Rest -/

/-- Hydrostatic pressure flux $f_2(h) = \frac{g}{2} h^2$ for shallow water states at rest. -/
noncomputable def hydrostaticPressureFlux (g h : ℝ) : ℝ := g / 2 * h ^ 2

@[simp] theorem hydrostaticPressureFlux_apply (g h : ℝ) :
    hydrostaticPressureFlux g h = g / 2 * h ^ 2 := by rfl

/-- Explicit inverse water depth $h(f_2) = \sqrt{2 f_2 / g}$ of the hydrostatic pressure flux. -/
noncomputable def hydrostaticDepthInv (g f2 : ℝ) : ℝ := Real.sqrt (2 * f2 / g)

@[simp] theorem hydrostaticDepthInv_apply (g f2 : ℝ) :
    hydrostaticDepthInv g f2 = Real.sqrt (2 * f2 / g) := by rfl

/-- Strict monotonicity, bijectivity, and Lipschitz inverse of $h \mapsto \frac{g}{2} h^2$. -/
theorem hydrostaticPressureFlux_invertible {g hMin : ℝ} (hg : 0 < g) (hhMin : 0 < hMin) :
    StrictMonoOn (hydrostaticPressureFlux g) {h : ℝ | 0 < h} ∧
    Set.BijOn (hydrostaticPressureFlux g) {h : ℝ | 0 < h} {y : ℝ | 0 < y} ∧
    (∀ h, 0 ≤ h → hydrostaticDepthInv g (hydrostaticPressureFlux g h) = h) ∧
    (∀ y, 0 ≤ y → hydrostaticPressureFlux g (hydrostaticDepthInv g y) = y) ∧
    (∀ y₁ y₂, hydrostaticPressureFlux g hMin ≤ y₁ → hydrostaticPressureFlux g hMin ≤ y₂ →
      |hydrostaticDepthInv g y₁ - hydrostaticDepthInv g y₂| ≤ (1 / (g * hMin)) * |y₁ - y₂|) := by
  have hL (h) (hh : 0 ≤ h) : hydrostaticDepthInv g (hydrostaticPressureFlux g h) = h := by
    rw [hydrostaticDepthInv_apply, hydrostaticPressureFlux_apply,
      show 2 * (g / 2 * h ^ 2) / g = h ^ 2 by field_simp [ne_of_gt hg], Real.sqrt_sq hh]
  have hR (y) (hy : 0 ≤ y) : hydrostaticPressureFlux g (hydrostaticDepthInv g y) = y := by
    rw [hydrostaticPressureFlux_apply, hydrostaticDepthInv_apply, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hg]
  have hMono : StrictMonoOn (hydrostaticPressureFlux g) {h : ℝ | 0 < h} :=
    fun h₁ hh₁ h₂ hh₂ hlt ↦ by
      change 0 < h₁ at hh₁; change 0 < h₂ at hh₂
      rw [hydrostaticPressureFlux_apply, hydrostaticPressureFlux_apply]
      exact mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by rwa [abs_of_pos hh₁, abs_of_pos hh₂]))
        (half_pos hg)
  refine ⟨hMono, ⟨fun h hh ↦ by
      change 0 < h at hh; change 0 < hydrostaticPressureFlux g h
      rw [hydrostaticPressureFlux_apply]; positivity,
    hMono.injOn, fun y hy ↦ ⟨hydrostaticDepthInv g y, Real.sqrt_pos.mpr
      (by change 0 < y at hy; positivity), hR y (le_of_lt hy)⟩⟩, hL, hR, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hLow {y} (hy : hydrostaticPressureFlux g hMin ≤ y) : hMin ≤ hydrostaticDepthInv g y := by
    rw [← hL hMin (le_of_lt hhMin), hydrostaticDepthInv_apply, hydrostaticDepthInv_apply]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (le_of_lt hg))
  have hs₁ := hLow hy₁; have hs₂ := hLow hy₂
  have hy₁E := hR y₁ (le_trans (by rw [hydrostaticPressureFlux_apply]; positivity) hy₁)
  have hy₂E := hR y₂ (le_trans (by rw [hydrostaticPressureFlux_apply]; positivity) hy₂)
  rw [hydrostaticPressureFlux_apply] at hy₁E hy₂E
  set s₁ := hydrostaticDepthInv g y₁; set s₂ := hydrostaticDepthInv g y₂
  have hId : |y₁ - y₂| = (g * (s₁ + s₂) / 2) * |s₁ - s₂| := by
    rw [← hy₁E, ← hy₂E, show g / 2 * s₁ ^ 2 - g / 2 * s₂ ^ 2 =
      (g * (s₁ + s₂) / 2) * (s₁ - s₂) by ring, abs_mul, abs_of_pos (by nlinarith)]
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hg hhMin), hId, mul_comm |s₁ - s₂|]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg (s₁ - s₂))

/-! ### 3. Explicit Moving-Water Inhabitation and Fourth-Order Witnesses -/

private theorem sv_moving_colloc_roots {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 24) :
    ∃ hM hR : ℝ, 2 ≤ hM ∧ 2 ≤ hR ∧ hR ≠ 2 ∧
      1 / hM + hM ^ 2 - 9 / 2 = c * hM ∧ 1 / hR + hR ^ 2 - 9 / 2 = hM / 12 := by
  let P₁ : ℝ → ℝ := fun h ↦ h ^ 3 - c * h ^ 2 - 9 / 2 * h + 1
  have hP₁0 : (0 : ℝ) ∈ Set.Icc (P₁ 2) (P₁ 3) := ⟨by dsimp only [P₁]; linarith,
    by dsimp only [P₁]; linarith⟩
  obtain ⟨hM, ⟨hhM2, hhM3⟩, hP₁M⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) (by dsimp only [P₁]; fun_prop) hP₁0
  let P₂ : ℝ → ℝ := fun h ↦ h ^ 3 - (9 / 2 + hM / 12) * h + 1
  have hP₂0 : (0 : ℝ) ∈ Set.Icc (P₂ 2) (P₂ 3) := ⟨by dsimp only [P₂]; linarith,
    by dsimp only [P₂]; linarith⟩
  obtain ⟨hR, ⟨hhR2, _⟩, hP₂R⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) (by dsimp only [P₂]; fun_prop) hP₂0
  have hhM_ne : hM ≠ 0 := by linarith
  have hhR_ne : hR ≠ 0 := by linarith
  refine ⟨hM, hR, hhM2, hhR2, fun hEq ↦ by subst hEq; dsimp only [P₂] at hP₂R; linarith, ?_, ?_⟩
  · dsimp only [P₁] at hP₁M; field_simp; linarith
  · dsimp only [P₂] at hP₂R; field_simp; linarith

/-- Explicit non-constant moving-water Saint–Venant inhabitation witness for both
`IsLobattoIIIAMovingEquilibrium` and `IsScLobattoIIIMovingEquilibrium` over non-flat topography. -/
theorem svMovingEquilibrium_nonvacuity :
    let dB : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then x * (x - 1 / 4) * (x - 1) else 0
    dB (1 / 2) ≠ 0 ∧
      (∃ uN uM : ℤ → Fin 2 → ℝ, IsLobattoIIIAMovingEquilibrium (svFlux 2) (svSource 2 0 dB) 0 1
          uN uM ∧ uN 0 0 ≠ uN 1 0 ∧ ∀ k, 0 < uN k 0 ∧ svVelocity (uN k) ≠ 0) ∧
      (∃ uN uA uM : ℤ → Fin 2 → ℝ, IsScLobattoIIIMovingEquilibrium (svFlux 2) (svSource 2 0 dB) 0 1
          uN uA uM ∧ uN 0 0 ≠ uN 1 0 ∧ ∀ k, 0 < uN k 0 ∧ svVelocity (uN k) ≠ 0) := by
  intro dB
  have hdB_node (k : ℤ) : dB (gridNode 0 1 k) = 0 := by
    simp only [dB, gridNode_apply, zero_add, mul_one, Set.mem_Ioo]
    split_ifs with h
    · exfalso; have h0 : (0 : ℤ) < k := by exact_mod_cast h.1
      have h1 : k < (1 : ℤ) := by exact_mod_cast h.2
      omega
    · rfl
  have hdB_mid (k : ℤ) : dB (cellMidpoint 0 1 k) = if k = 0 then -(1 / 16) else 0 := by
    simp only [dB, cellMidpoint_apply, zero_add, mul_one, Set.mem_Ioo]
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hk_out : ¬((0 : ℝ) < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < 1) := by
        rintro ⟨h1, h2⟩
        have hge : (0 : ℤ) ≤ k := by
          by_contra hc
          have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hc)
          linarith
        have hle : k ≤ (0 : ℤ) := by
          by_contra hc
          have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr (not_le.mp hc)
          linarith
        exact hk0 (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_out, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
  have hdB_qtr (k : ℤ) : dB (cellQuarter 0 1 k) = 0 := by
    simp only [dB, cellQuarter_apply, zero_add, mul_one, Set.mem_Ioo]
    split_ifs with h1
    · have hge : (0 : ℤ) ≤ k := by
        by_contra hc; have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hc)
        linarith [h1.1]
      have hle : k ≤ (0 : ℤ) := by
        by_contra hc; have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr (not_le.mp hc)
        linarith [h1.2]
      have hk0 : k = 0 := by omega
      subst hk0; norm_num
    · rfl
  have hSrc (u : Fin 2 → ℝ) (x : ℝ) : svSource 2 0 dB u x = ![0, -2 * u 0 * dB x] :=
    ext_fin2 (by simp) (by simp [svSource_one, manningFriction_apply])
  have hFlux {h : ℝ} (hh : 0 < h) : svFlux 2 ![h, 1] = ![1, 1 / h + h ^ 2] :=
    ext_fin2 (by simp) (by simp [svFlux_one, hh.ne'])
  refine ⟨by norm_num [dB, Set.mem_Ioo], ?_, ?_⟩
  · obtain ⟨hM, hR, hhM, hhR, hne, hEqM, hEqR⟩ :=
      sv_moving_colloc_roots (c := 1 / 24) (by norm_num) le_rfl
    let uN : ℤ → Fin 2 → ℝ := fun k ↦ if k ≤ 0 then ![2, 1] else ![hR, 1]
    let uM : ℤ → Fin 2 → ℝ :=
      fun k ↦ if k < 0 then ![2, 1] else if k = 0 then ![hM, 1] else ![hR, 1]
    refine ⟨uN, uM, ?_, by simp [uN, hne.symm], fun k ↦ ?_⟩
    · rw [isLobattoIIIAMovingEquilibrium_iff]; intro k
      rw [lobattoIIIACellHalf_apply, lobattoIIIACellFull_apply, hSrc, hSrc, hSrc,
        hdB_node k, hdB_node (k + 1), hdB_mid k]
      by_cases hk0 : k = 0
      · subst hk0
        have huN0 : uN 0 = ![2, 1] := by simp [uN]
        have huM0 : uM 0 = ![hM, 1] := by simp [uM]
        have huN1 : uN (0 + 1) = ![hR, 1] := by simp [uN]
        simp only [one_div] at hEqM hEqR
        rw [huN0, huM0, huN1, hFlux (by linarith), hFlux (by norm_num), hFlux (by linarith)]
        exact ⟨ext_fin2 (by simp) (by simp; linarith), ext_fin2 (by simp) (by simp; linarith)⟩
      · have hSameM : uM k = uN k := by
          simp only [uN, uM]; split_ifs <;> first | rfl | omega
        have hSameR : uN (k + 1) = uN k := by
          simp only [uN]; split_ifs <;> first | rfl | omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, hSameM, hSameR, sub_self]
        exact ⟨ext_fin2 (by simp) (by simp), ext_fin2 (by simp) (by simp)⟩
    · simp only [uN]; split_ifs
      · exact ⟨by norm_num, by simp [svVelocity_apply]⟩
      · exact ⟨by simp; linarith, by simp [svVelocity_apply, (by linarith : hR ≠ 0)]⟩
  · obtain ⟨hM, hR, hhM, hhR, hne, hEqM, hEqR⟩ :=
      sv_moving_colloc_roots (c := 1 / 96) (by norm_num) (by norm_num)
    let uN : ℤ → Fin 2 → ℝ := fun k ↦ if k ≤ 0 then ![2, 1] else ![hR, 1]
    let uM : ℤ → Fin 2 → ℝ :=
      fun k ↦ if k < 0 then ![2, 1] else if k = 0 then ![hM, 1] else ![hR, 1]
    let uA : ℤ → Fin 2 → ℝ := fun k ↦ (1 / 6 : ℝ) • uN k + (2 / 3 : ℝ) • uM k +
      (1 / 6 : ℝ) • uN (k + 1)
    refine ⟨uN, uA, uM, ?_, by simp [uN, hne.symm], fun k ↦ ?_⟩
    · rw [isScLobattoIIIMovingEquilibrium_iff]; intro k
      refine ⟨pampaRawMidpoint_of_simpson rfl, ?_⟩
      rw [scLobattoIIICellHalf_apply, scLobattoIIICellFull_apply, hSrc, hSrc, hSrc, hSrc,
        hdB_node k, hdB_qtr k, hdB_node (k + 1), hdB_mid k]
      by_cases hk0 : k = 0
      · subst hk0
        have huN0 : uN 0 = ![2, 1] := by simp [uN]
        have huM0 : uM 0 = ![hM, 1] := by simp [uM]
        have huN1 : uN (0 + 1) = ![hR, 1] := by simp [uN]
        simp only [one_div] at hEqM hEqR
        rw [huN0, huM0, huN1, hFlux (by linarith), hFlux (by norm_num), hFlux (by linarith)]
        exact ⟨ext_fin2 (by simp) (by simp; linarith), ext_fin2 (by simp) (by simp; linarith)⟩
      · have hSameM : uM k = uN k := by
          simp only [uN, uM]; split_ifs <;> first | rfl | omega
        have hSameR : uN (k + 1) = uN k := by
          simp only [uN]; split_ifs <;> first | rfl | omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, hSameM, hSameR, sub_self]
        exact ⟨ext_fin2 (by simp) (by simp), ext_fin2 (by simp) (by simp)⟩
    · simp only [uN]; split_ifs
      · exact ⟨by norm_num, by simp [svVelocity_apply]⟩
      · exact ⟨by simp; linarith, by simp [svVelocity_apply, (by linarith : hR ≠ 0)]⟩

/-- Explicit moving-water rotating shallow water witness inhabiting both
`IsLobattoIIIAMovingEquilibrium` and `IsScLobattoIIIMovingEquilibrium` and jointly instantiating
`lobattoIIIAMovingEquilibrium_fourthOrder_accuracy` and
`scLobattoIIIMovingEquilibrium_fourthOrder_accuracy`. -/
theorem rswMovingEquilibrium_fourthOrder_nonvacuity :
    let fCor := coriolisLinear 1 1
    let dB : ℝ → ℝ := fun x ↦ (1 + x) * (1 - x - x ^ 2 / 2)
    let uEx : ℝ → Fin 3 → ℝ := fun x ↦ ![1, 1, 1 - x - x ^ 2 / 2]
    fCor 0 ≠ fCor 1 ∧ dB 0 ≠ dB 1 ∧ rswVelocityU (uEx 0) ≠ 0 ∧ rswVelocityV (uEx 0) ≠ 0 ∧
      ∃ C_A > 0, ∃ C_sc > 0, ∀ N : ℕ, 1 ≤ N →
        let dx := (1 : ℝ) / (N : ℝ)
        dx * 4 ≤ 1 / 2 →
        ∃ uN uA uM : ℤ → Fin 3 → ℝ,
          IsLobattoIIIAMovingEquilibrium (rswFlux 1) (rswSource 1 dB fCor) 0 dx uN uM ∧
          IsScLobattoIIIMovingEquilibrium (rswFlux 1) (rswSource 1 dB fCor) 0 dx uN uA uM ∧
          rswVelocityU (uN 0) ≠ 0 ∧ uN 0 2 ≠ uN 1 2 ∧
          (∀ k : ℕ, k ≤ N →
            ‖uN (k : ℤ) - uEx (gridNode 0 dx (k : ℤ))‖ ≤ C_A * dx ^ 4 ∧
            ‖uN (k : ℤ) - uEx (gridNode 0 dx (k : ℤ))‖ ≤ C_sc * dx ^ 4) := by
  intro fCor dB uEx
  let D : Set (Fin 3 → ℝ) := {u | u 0 = 1 ∧ u 1 = 1}
  let uInv : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦ ![1, 1, y 2]
  have hfu_eq : rswFlux 1 ∘ uEx = fun x : ℝ ↦ ![(1 : ℝ), 3 / 2, 1 - x - x ^ 2 / 2] := by
    ext x i; fin_cases i
    · simp [Fin.zero_eta, rswFlux_zero, uEx]
    · simp only [Function.comp_apply, Fin.mk_one, rswFlux_one, uEx, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_ne_zero, ↓reduceIte]; norm_num
    · change rswFlux 1 (uEx x) 2 = _; rw [rswFlux_two]
      change (if (1 : ℝ) = 0 then 0 else 1 * (1 - x - x ^ 2 / 2) / 1) = _; norm_num
  have hq_cd : ContDiffOn ℝ 5 (fun x : ℝ ↦ 1 - x - x ^ 2 / 2) (Set.Icc 0 1) := by fun_prop
  have hu_cd : ContDiffOn ℝ 5 uEx (Set.Icc 0 1) := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact hq_cd]
  have hfu_cd : ContDiffOn ℝ 5 (rswFlux 1 ∘ uEx) (Set.Icc 0 1) := by
    rw [hfu_eq]; exact contDiffOn_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact hq_cd]
  have hSrc_uEx (x : ℝ) : rswSource 1 dB fCor (uEx x) x = ![0, 0, -(1 + x)] :=
    ext_fin3 (by simp) (by simp [rswSource_one, uEx, dB, fCor, coriolisLinear_apply])
      (by simp [rswSource_two, uEx, fCor, coriolisLinear_apply])
  have hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (rswFlux 1 ∘ uEx) (rswSource 1 dB fCor (uEx x) x) x := fun x _ ↦ by
    rw [hfu_eq, hSrc_uEx x]; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hasDerivAt_const x (1 : ℝ)
    · exact hasDerivAt_const x (3 / 2 : ℝ)
    · refine (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub
        (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv (by simp; ring)
  have hInv : ∀ u ∈ D, uInv (rswFlux 1 u) = u := fun u ⟨hu0, hu1⟩ ↦
    ext_fin3 hu0.symm hu1.symm (by simp [uInv, rswFlux_two, hu0, hu1])
  have hInvLip : ∀ y₁ y₂, ‖uInv y₁ - uInv y₂‖ ≤ 1 * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    fin_cases i
    · simp [uInv]
    · simp [uInv]
    · simpa [uInv] using norm_le_pi_norm (y₁ - y₂) 2
  have hSLipA : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ y₂,
      ‖rswSource 1 dB fCor (uInv y₁) x - rswSource 1 dB fCor (uInv y₂) x‖ ≤ 2 * ‖y₁ - y₂‖ :=
    fun x hx y₁ y₂ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hfC : |fCor x| ≤ 2 := by
        simp only [fCor, coriolisLinear_apply]; rw [abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hn2 : |y₁ 2 - y₂ 2| ≤ ‖y₁ - y₂‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) 2
      fin_cases i
      · simp [rswSource_zero]
      · simp only [Fin.mk_one, Pi.sub_apply, rswSource_one, uInv, Real.norm_eq_abs]
        change |-1 * 1 * dB x + fCor x * y₁ 2 - (-1 * 1 * dB x + fCor x * y₂ 2)| ≤ 2 * ‖y₁ - y₂‖
        rw [show (-1 * 1 * dB x + fCor x * y₁ 2) - (-1 * 1 * dB x + fCor x * y₂ 2) =
          fCor x * (y₁ 2 - y₂ 2) by ring, abs_mul]
        exact mul_le_mul hfC hn2 (abs_nonneg _) (by positivity)
      · simp [rswSource_two, uInv]
  have hSLipSc : ∀ v w x, x ∈ Set.Icc (0 : ℝ) 1 →
      ‖rswSource 1 dB fCor v x - rswSource 1 dB fCor w x‖ ≤ 4 * ‖v - w‖ :=
    fun v w x hx ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      have hfC : |fCor x| ≤ 2 := by
        simp only [fCor, coriolisLinear_apply]; rw [abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hqB : |1 - x - x ^ 2 / 2| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2, sq_nonneg x]⟩
      have hdBx : |dB x| ≤ 2 := by
        dsimp only [dB]; rw [abs_mul, abs_of_nonneg (by linarith [hx.1])]
        nlinarith [hx.1, hx.2, abs_nonneg (1 - x - x ^ 2 / 2)]
      have hn (m : Fin 3) : |v m - w m| ≤ ‖v - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) m
      fin_cases i
      · simp [rswSource_zero]
      · simp only [Fin.mk_one, Pi.sub_apply, rswSource_one, Real.norm_eq_abs]
        rw [show -1 * v 0 * dB x + fCor x * v 2 - (-1 * w 0 * dB x + fCor x * w 2) =
          -dB x * (v 0 - w 0) + fCor x * (v 2 - w 2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (-dB x), abs_neg, abs_mul (fCor x)]
        calc |dB x| * |v 0 - w 0| + |fCor x| * |v 2 - w 2|
            ≤ 2 * ‖v - w‖ + 2 * ‖v - w‖ := add_le_add
              (mul_le_mul hdBx (hn 0) (abs_nonneg _) (by positivity))
              (mul_le_mul hfC (hn 2) (abs_nonneg _) (by positivity))
          _ = 4 * ‖v - w‖ := by ring
      · change |rswSource 1 dB fCor v x 2 - rswSource 1 dB fCor w x 2| ≤ _
        rw [rswSource_two, rswSource_two,
          show -fCor x * v 1 - -fCor x * w 1 = -fCor x * (v 1 - w 1) by ring, abs_mul, abs_neg]
        linarith [mul_le_mul hfC (hn 1) (abs_nonneg _) (by positivity), norm_nonneg (v - w)]
  obtain ⟨CA, hCA0, hAccA⟩ := lobattoIIIAMovingEquilibrium_fourthOrder_accuracy zero_lt_one
    hfu_cd hODE hInv hSLipA hInvLip
  obtain ⟨Csc, hCsc0, hAccSc⟩ := scLobattoIIIMovingEquilibrium_fourthOrder_accuracy zero_lt_one
    hu_cd hfu_cd hODE hInv hSLipSc hInvLip
  refine ⟨by simp [fCor], by norm_num [dB], by simp [uEx, rswVelocityU_apply],
    by simp [uEx, rswVelocityV_apply], CA, hCA0, Csc, hCsc0, fun N hN hStep ↦ ?_⟩
  set dx := (1 : ℝ) / (N : ℝ)
  have hdx_pos : 0 < dx := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  let uN : ℤ → Fin 3 → ℝ := fun j ↦ uEx (gridNode 0 dx j)
  let uM : ℤ → Fin 3 → ℝ := fun j ↦ uEx (cellMidpoint 0 dx j)
  let uA : ℤ → Fin 3 → ℝ := fun j ↦ (1 / 6 : ℝ) • uN j + (2 / 3 : ℝ) • uM j +
    (1 / 6 : ℝ) • uN (j + 1)
  have huQ (j : ℤ) : pampaQuarterPoint (uN j) (uA j) (uN (j + 1)) = uEx (cellQuarter 0 dx j) := by
    rw [pampaQuarterPoint_of_simpson rfl]
    exact ext_fin3 (by simp [uN, uM, uEx]; ring) (by simp [uN, uM, uEx]; ring)
      (by simp [uN, uM, uEx, gridNode_apply, cellMidpoint_apply, cellQuarter_apply]; ring)
  have hFlux_uEx (x : ℝ) : rswFlux 1 (uEx x) = ![1, 3 / 2, 1 - x - x ^ 2 / 2] :=
    congr_fun hfu_eq x
  have hEqA : IsLobattoIIIAMovingEquilibrium (rswFlux 1) (rswSource 1 dB fCor) 0 dx uN uM := by
    rw [isLobattoIIIAMovingEquilibrium_iff]; intro j
    dsimp only [uN, uM]
    rw [lobattoIIIACellHalf_apply, lobattoIIIACellFull_apply, hFlux_uEx, hFlux_uEx, hFlux_uEx,
      hSrc_uEx, hSrc_uEx, hSrc_uEx]
    exact ⟨ext_fin3 (by simp) (by simp) (by simp [gridNode_apply, cellMidpoint_apply]; ring),
      ext_fin3 (by simp) (by simp) (by simp [gridNode_apply, cellMidpoint_apply]; ring)⟩
  have hEqSc : IsScLobattoIIIMovingEquilibrium (rswFlux 1) (rswSource 1 dB fCor) 0 dx uN uA uM := by
    rw [isScLobattoIIIMovingEquilibrium_iff]; intro j
    refine ⟨pampaRawMidpoint_of_simpson rfl, ?_⟩
    rw [huQ j]; dsimp only [uN, uM]
    rw [scLobattoIIICellHalf_apply, scLobattoIIICellFull_apply, hFlux_uEx, hFlux_uEx, hFlux_uEx,
      hSrc_uEx, hSrc_uEx, hSrc_uEx, hSrc_uEx]
    exact ⟨ext_fin3 (by simp) (by simp)
        (by simp [gridNode_apply, cellMidpoint_apply, cellQuarter_apply]; ring),
      ext_fin3 (by simp) (by simp) (by simp [gridNode_apply, cellMidpoint_apply]; ring)⟩
  have hStepA : ((1 - 0 : ℝ) / (N : ℝ)) * max 2 0 ≤ 1 / 2 := by
    rw [sub_zero, show max (2 : ℝ) 0 = 2 by norm_num]; linarith [hdx_pos]
  have hStepSc : ((1 - 0 : ℝ) / (N : ℝ)) * (max 4 0 * max 1 0) ≤ 1 / 2 := by
    rw [sub_zero, show max (4 : ℝ) 0 * max 1 0 = 4 by norm_num]; exact hStep
  have hdx_eq : (1 - 0 : ℝ) / (N : ℝ) = dx := by simp [dx]
  have hResA := hAccA N hN hStepA uN uM (hdx_eq ▸ hEqA.on_mesh N)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (by simp [uN, gridNode_apply])
  have hResSc := hAccSc N hN hStepSc uN uA uM (hdx_eq ▸ hEqSc.on_mesh N)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (by simp [uN, gridNode_apply])
  refine ⟨uN, uA, uM, hEqA, hEqSc, by simp [uN, uEx, gridNode_apply, rswVelocityU_apply],
    fun hEq ↦ by
      dsimp only [uN, uEx] at hEq
      rw [gridNode_apply, gridNode_apply] at hEq
      simp only [zero_add, Int.cast_zero, zero_mul, Int.cast_one, one_mul] at hEq
      change (1 - 0 - 0 ^ 2 / 2 : ℝ) = 1 - dx - dx ^ 2 / 2 at hEq
      nlinarith [hdx_pos],
    fun k hk ↦ ?_⟩
  have hA_k := (hResA k hk).2; have hSc_k := (hResSc k hk).2
  rw [hdx_eq, show max (1 : ℝ) 0 = 1 by norm_num, one_mul] at hA_k hSc_k
  exact ⟨hA_k, hSc_k⟩

end Papers.arxiv_2510_26862
