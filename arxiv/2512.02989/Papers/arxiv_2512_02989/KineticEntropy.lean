module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_02989.ContinuousEntropy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perthame Semi-Circle Kinetic Entropy and One-Cell Lax–Friedrichs Dissipation

Formalization of Perthame's semi-circle kinetic Maxwellian entropy framework underlying Section 4.4
Proposition 2 (`main_Tenna.tex:721-744`) of Tommaso Tenna (2025), *Relaxation Schemes for Flows
in Networks: Application to Shallow Water and Blood Flow Equations* (`arXiv:2512.02989v1`):
`swLFEntropyFlux`, `lfStarState`, `conservativeUpdate_lf_eq_convex_comb`,
`conservativeUpdate_lf_eq_convex_comb3`, `lfStarState_nonneg`, `lfStarState_dry_invariant`,
`swEntropy_convex_comb`, `swEntropy_convex_comb3`, `swSemiCircleMaxwellian`, `swKineticEntropy`,
five Maxwellian moments, `swKineticEntropy_sub_linear_ge`,
`swEntropy_le_integral_swKineticEntropy`, `swKineticEntropy_convex_comb`,
`swEntropy_twoState_lf_le`, and `swEntropy_conservativeUpdate_lf_le` (`main_Tenna.tex:729`).
-/

public section

noncomputable section

open NumericalAnalysis.FiniteVolume MeasureTheory Set

namespace Papers.arxiv_2512_02989

/-! ### 1. Discrete Lax–Friedrichs Entropy Flux and Intermediate State -/

section DiscreteLFEntropy

/-- Velocity across a reflective no-flux ghost state reverses sign. -/
@[simp]
theorem swVel_reflectiveGhost (u : Fin 2 → ℝ) : swVel (reflectiveGhost u) = -swVel u := by
  simp [swVel_def, reflectiveGhost_zero, reflectiveGhost_one, neg_div]

/-- Discrete Lax–Friedrichs numerical entropy flux
`G_LF(uL, uR) = (1 / 2) * (G(uL) + G(uR) - lam * (η(uR) - η(uL)))` for shallow water. -/
def swLFEntropyFlux (g lam : ℝ) (uL uR : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (swEntropyFlux g uL + swEntropyFlux g uR - lam * (swEntropy g uR - swEntropy g uL))

theorem swLFEntropyFlux_def (g lam : ℝ) (uL uR : Fin 2 → ℝ) :
    swLFEntropyFlux g lam uL uR = (1 / 2 : ℝ) *
      (swEntropyFlux g uL + swEntropyFlux g uR - lam * (swEntropy g uR - swEntropy g uL)) := by rfl

/-- Consistency of `swLFEntropyFlux` on equal states: `G_LF(u, u) = G(u)`. -/
@[simp]
theorem swLFEntropyFlux_self (g lam : ℝ) (u : Fin 2 → ℝ) :
    swLFEntropyFlux g lam u u = swEntropyFlux g u := by rw [swLFEntropyFlux_def]; ring

/-- Vanishing of `swLFEntropyFlux` on a left reflective boundary `(reflectiveGhost u, u)`. -/
@[simp]
theorem swLFEntropyFlux_reflectiveGhost_left (g lam : ℝ) (u : Fin 2 → ℝ) :
    swLFEntropyFlux g lam (reflectiveGhost u) u = 0 := by
  rw [swLFEntropyFlux_def, swEntropyFlux_reflectiveGhost, swEntropy_reflectiveGhost]; ring

/-- Vanishing of `swLFEntropyFlux` on a right reflective boundary `(u, reflectiveGhost u)`. -/
@[simp]
theorem swLFEntropyFlux_reflectiveGhost_right (g lam : ℝ) (u : Fin 2 → ℝ) :
    swLFEntropyFlux g lam u (reflectiveGhost u) = 0 := by
  rw [swLFEntropyFlux_def, swEntropyFlux_reflectiveGhost, swEntropy_reflectiveGhost]; ring

/-- Intermediate averaged Lax–Friedrichs Riemann state
`u^*(uL, uR) = (1 / 2) • (uL + uR) - (2 * lam)⁻¹ • (F(uR) - F(uL))`. -/
def lfStarState (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (uL uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • (uL + uR) - (2 * lam)⁻¹ • (F uR - F uL)

theorem lfStarState_def (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (uL uR : Fin 2 → ℝ) :
    lfStarState F lam uL uR = (1 / 2 : ℝ) • (uL + uR) - (2 * lam)⁻¹ • (F uR - F uL) := by rfl

@[simp, grind =]
theorem lfStarState_zero (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (uL uR : Fin 2 → ℝ) :
    lfStarState F lam uL uR 0 = (1 / 2 : ℝ) * (uL 0 + uR 0) - (2 * lam)⁻¹ * (F uR 0 - F uL 0) := by
  rw [lfStarState_def]; simp; ring

@[simp, grind =]
theorem lfStarState_one (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (lam : ℝ) (uL uR : Fin 2 → ℝ) :
    lfStarState F lam uL uR 1 = (1 / 2 : ℝ) * (uL 1 + uR 1) - (2 * lam)⁻¹ * (F uR 1 - F uL 1) := by
  rw [lfStarState_def]; simp; ring

/-- Two-term convex decomposition of `conservativeUpdate` with `laxFriedrichsFlux` onto `u i`
and `lfStarState F lam (u (i - 1)) (u (i + 1))` with weights `(1 - cfl, cfl)` (`0 ≤ cfl ≤ 1`). -/
theorem conservativeUpdate_lf_eq_convex_comb (dt dx : ℝ)
    (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℤ → Fin 2 → ℝ) (i : ℤ) :
    let cfl := (dt / dx) * lam
    conservativeUpdate dt dx u (fun k ↦ laxFriedrichsFlux F lam (u k) (u (k + 1))) i =
      (1 - cfl) • u i + cfl • lfStarState F lam (u (i - 1)) (u (i + 1)) := by
  have hi : i - 1 + 1 = i := by omega
  ext j; simp only [conservativeUpdate_def, laxFriedrichsFlux_def, lfStarState_def, hi,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hlam]; ring

/-- Three-term staggered decomposition of `conservativeUpdate` with `laxFriedrichsFlux` onto `u i`
and adjacent interface states `lfStarState` with weights `(1 - 2 * cfl, cfl, cfl)`. -/
theorem conservativeUpdate_lf_eq_convex_comb3 (dt dx : ℝ)
    (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℤ → Fin 2 → ℝ) (i : ℤ) :
    let cfl := (dt / dx) * lam
    conservativeUpdate dt dx u (fun k ↦ laxFriedrichsFlux F lam (u k) (u (k + 1))) i =
      (1 - 2 * cfl) • u i + cfl • lfStarState F lam (u (i - 1)) (u i) +
        cfl • lfStarState F lam (u i) (u (i + 1)) := by
  have hi : i - 1 + 1 = i := by omega
  ext j; simp only [conservativeUpdate_def, laxFriedrichsFlux_def, lfStarState_def, hi,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hlam]; ring

private lemma abs_discharge_lt_of_waveSpeed_le {g lam : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (h0 : 0 < u 0) (hws : |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) : |u 1| < lam * u 0 := by
  have hsqrt : 0 < Real.sqrt (2 * g * u 0) := Real.sqrt_pos.mpr (by positivity)
  have hv : |swVel u| < lam := by linarith
  rwa [swVel_def, abs_div, abs_of_pos h0, div_lt_iff₀ h0] at hv

private lemma abs_discharge_le_of_dry_waveSpeed {g lam : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (h0 : 0 ≤ u 0) (hdry : u 0 = 0 → u 1 = 0)
    (hws : 0 < u 0 → |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) : |u 1| ≤ lam * u 0 := by
  rcases h0.eq_or_lt with hz | hp
  · simp [← hz, hdry hz.symm]
  · exact (abs_discharge_lt_of_waveSpeed_le hg hp (hws hp)).le

private lemma lfStarState_sw_zero (g : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (uL uR : Fin 2 → ℝ) :
    lfStarState (swFlux g) lam uL uR 0 =
      (1 / 2 : ℝ) * ((uL 0 + uL 1 / lam) + (uR 0 - uR 1 / lam)) := by
  rw [lfStarState_zero, swFlux_zero, swFlux_zero]; field_simp [hlam]; ring

/-- Nonnegativity of water height for `lfStarState (swFlux g)` under `|u 1| ≤ lam * u 0`. -/
theorem lfStarState_nonneg (g : ℝ) {lam : ℝ} (hlam : 0 < lam) {uL uR : Fin 2 → ℝ}
    (hL : |uL 1| ≤ lam * uL 0) (hR : |uR 1| ≤ lam * uR 0) :
    0 ≤ lfStarState (swFlux g) lam uL uR 0 := by
  rw [lfStarState_sw_zero g hlam.ne']
  linarith [((le_div_iff₀ hlam).mpr (by linarith [(abs_le.mp hL).1]) : -uL 0 ≤ uL 1 / lam),
    ((div_le_iff₀ hlam).mpr (by linarith [(abs_le.mp hR).2]) : uR 1 / lam ≤ uR 0)]

private lemma dry_char_pos_iff {lam h : ℝ} (q : ℝ) (hlam : 0 < lam) (h0 : 0 ≤ h)
    (hdry : h = 0 → q = 0) (hvel : 0 < h → |q| < lam * h) :
    0 ≤ h + q / lam ∧ (h + q / lam = 0 → h = 0) := by
  rcases h0.eq_or_lt with hz | hp
  · simp [← hz, hdry hz.symm]
  · have hlt : -h < q / lam := (lt_div_iff₀ hlam).mpr (by linarith [(abs_lt.mp (hvel hp)).1])
    exact ⟨by linarith, fun hsum ↦ by linarith⟩

/-- Dry-state preservation for `lfStarState (swFlux g)`: under dry-safe strict wave-speed bounds,
zero intermediate height forces zero intermediate discharge. -/
theorem lfStarState_dry_invariant (g : ℝ) {lam : ℝ} (hlam : 0 < lam) {uL uR : Fin 2 → ℝ}
    (hL0 : 0 ≤ uL 0) (hLdry : uL 0 = 0 → uL 1 = 0) (hLvel : 0 < uL 0 → |uL 1| < lam * uL 0)
    (hR0 : 0 ≤ uR 0) (hRdry : uR 0 = 0 → uR 1 = 0) (hRvel : 0 < uR 0 → |uR 1| < lam * uR 0)
    (hstar0 : lfStarState (swFlux g) lam uL uR 0 = 0) :
    lfStarState (swFlux g) lam uL uR 1 = 0 := by
  obtain ⟨hLa, hLa0⟩ := dry_char_pos_iff (uL 1) hlam hL0 hLdry hLvel
  obtain ⟨hRb, hRb0⟩ := dry_char_pos_iff (-uR 1) hlam hR0 (fun hz ↦ by simp [hRdry hz])
    (fun hp ↦ by simpa [abs_neg] using hRvel hp)
  have hsub : uR 0 + (-uR 1) / lam = uR 0 - uR 1 / lam := by ring
  rw [lfStarState_sw_zero g hlam.ne'] at hstar0
  simp [lfStarState_one, hLa0 (by linarith), hLdry (hLa0 (by linarith)),
    hRb0 (by linarith), hRdry (hRb0 (by linarith))]

end DiscreteLFEntropy

/-! ### 2. Dry-Safe Convexity of Shallow Water Entropy -/

section DrySafeConvexity

private lemma swEntropy_convex_comb_zero_left {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) {u w : Fin 2 → ℝ} (hu0 : u 0 = 0) (hudry : u 0 = 0 → u 1 = 0)
    (hw0 : 0 ≤ w 0) (hwdry : w 0 = 0 → w 1 = 0) :
    swEntropy g (a • u + b • w) ≤ a * swEntropy g u + b * swEntropy g w := by
  have hu1 : u 1 = 0 := hudry hu0
  rcases hb.eq_or_lt with rfl | hbpos
  · simp [swEntropy_def, hu0, hu1]
  · rcases hw0.eq_or_lt with hwz | hwpos
    · simp [swEntropy_def, hu0, hu1, ← hwz, hwdry hwz.symm]
    · have hb1 : b ≤ 1 := by linarith
      have hkin : (1 / 2 : ℝ) * (b * w 1) ^ 2 / (b * w 0) = b * ((1 / 2 : ℝ) * w 1 ^ 2 / w 0) := by
        field_simp [hbpos.ne', hwpos.ne']
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * g * w 0 ^ 2 * b * (1 - b) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hb1)
      simp only [swEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0, hu1, mul_zero,
        zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      linarith

/-- Dry-safe two-term convexity of `swEntropy g` for nonnegative dry-safe states `0 ≤ u 0` with
`u 0 = 0 → u 1 = 0`. -/
theorem swEntropy_convex_comb {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {u w : Fin 2 → ℝ} (hu0 : 0 ≤ u 0) (hudry : u 0 = 0 → u 1 = 0)
    (hw0 : 0 ≤ w 0) (hwdry : w 0 = 0 → w 1 = 0) :
    swEntropy g (a • u + b • w) ≤ a * swEntropy g u + b * swEntropy g w := by
  rcases hu0.eq_or_lt with huz | hupos
  · exact swEntropy_convex_comb_zero_left hg ha hb hab huz.symm hudry hw0 hwdry
  · rcases hw0.eq_or_lt with hwz | hwpos
    · rw [add_comm (a • u) (b • w), add_comm (a * swEntropy g u) (b * swEntropy g w)]
      exact swEntropy_convex_comb_zero_left hg hb ha (by linarith) hwz.symm hwdry hupos.le hudry
    · exact (convexOn_swEntropy hg).2 hupos hwpos ha hb hab

/-- Dry-safe three-term convexity of `swEntropy g` for weights `(1 - cfl, cfl / 2, cfl / 2)`. -/
theorem swEntropy_convex_comb3 {g cfl : ℝ} (hg : 0 ≤ g) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    {u₀ u₁ u₂ : Fin 2 → ℝ} (h0 : 0 ≤ u₀ 0) (hdry0 : u₀ 0 = 0 → u₀ 1 = 0)
    (h1 : 0 ≤ u₁ 0) (hdry1 : u₁ 0 = 0 → u₁ 1 = 0)
    (h2 : 0 ≤ u₂ 0) (hdry2 : u₂ 0 = 0 → u₂ 1 = 0) :
    swEntropy g ((1 - cfl) • u₀ + (cfl / 2) • u₁ + (cfl / 2) • u₂) ≤
      (1 - cfl) * swEntropy g u₀ + (cfl / 2) * swEntropy g u₁ + (cfl / 2) * swEntropy g u₂ := by
  set w : Fin 2 → ℝ := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  have hw0 : 0 ≤ w 0 := by simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hwdry : w 0 = 0 → w 1 = 0 := fun hwz ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwz ⊢
    simp [hdry1 (by linarith), hdry2 (by linarith)]
  rw [show (1 - cfl) • u₀ + (cfl / 2) • u₁ + (cfl / 2) • u₂ = (1 - cfl) • u₀ + cfl • w by
    ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  linarith [swEntropy_convex_comb hg (sub_nonneg.mpr hcfl1) hcfl0 (by ring) h0 hdry0 hw0 hwdry,
    mul_le_mul_of_nonneg_left (swEntropy_convex_comb (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hg
      (by norm_num) (by norm_num) (by norm_num) h1 hdry1 h2 hdry2) hcfl0]

end DrySafeConvexity

/-! ### 3. Perthame Semi-Circle Kinetic Maxwellian and Five Moments -/

section SemiCircleKinetic

/-- Perthame's semi-circle kinetic Maxwellian
`M(g, h, v, ξ) = (1 / (π * g)) * √(max 0 (2 * g * h - (ξ - v)²))`. -/
def swSemiCircleMaxwellian (g h v ξ : ℝ) : ℝ :=
  (1 / (Real.pi * g)) * Real.sqrt (max 0 (2 * g * h - (ξ - v) ^ 2))

theorem swSemiCircleMaxwellian_def (g h v ξ : ℝ) :
    swSemiCircleMaxwellian g h v ξ =
      (1 / (Real.pi * g)) * Real.sqrt (max 0 (2 * g * h - (ξ - v) ^ 2)) := by rfl

theorem swSemiCircleMaxwellian_nonneg {g : ℝ} (hg : 0 ≤ g) (h v ξ : ℝ) :
    0 ≤ swSemiCircleMaxwellian g h v ξ := by
  rw [swSemiCircleMaxwellian_def]; have hpi : 0 ≤ Real.pi := Real.pi_pos.le; positivity

private lemma swSemiCircleMaxwellian_zero_height (g v ξ : ℝ) :
    swSemiCircleMaxwellian g 0 v ξ = 0 := by
  rw [swSemiCircleMaxwellian_def, max_eq_left (by nlinarith [sq_nonneg (ξ - v)]),
    Real.sqrt_zero, mul_zero]

private lemma continuous_swSemiCircleMaxwellian (g h v : ℝ) :
    Continuous (swSemiCircleMaxwellian g h v) := by
  rw [funext (swSemiCircleMaxwellian_def g h v)]; fun_prop

/-- Vanishing of `swSemiCircleMaxwellian g h v ξ` whenever `|ξ| ≥ lam ≥ |v| + √(2 * g * h)`. -/
theorem swSemiCircleMaxwellian_eq_zero_of_abs_ge {g h v lam ξ : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) (hξ : lam ≤ |ξ|) :
    swSemiCircleMaxwellian g h v ξ = 0 := by
  have hsq : 2 * g * h ≤ (ξ - v) ^ 2 := by
    rw [← sq_abs (ξ - v), ← Real.sq_sqrt (by positivity : 0 ≤ 2 * g * h)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [abs_sub_abs_le_abs_sub ξ v]) 2
  rw [swSemiCircleMaxwellian_def, max_eq_left (sub_nonpos.mpr hsq), Real.sqrt_zero, mul_zero]

/-- Perthame kinetic entropy density `H(g, f, ξ) = (1 / 2) * ξ² * f + (π² * g² / 6) * f³`. -/
def swKineticEntropy (g f ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ξ ^ 2 * f + (Real.pi ^ 2 * g ^ 2 / 6) * f ^ 3

theorem swKineticEntropy_def (g f ξ : ℝ) :
    swKineticEntropy g f ξ = (1 / 2 : ℝ) * ξ ^ 2 * f + (Real.pi ^ 2 * g ^ 2 / 6) * f ^ 3 := by
  rfl

@[simp]
theorem swKineticEntropy_zero (g ξ : ℝ) : swKineticEntropy g 0 ξ = 0 := by
  simp [swKineticEntropy_def]

theorem swKineticEntropy_nonneg (g : ℝ) {f : ℝ} (hf : 0 ≤ f) (ξ : ℝ) :
    0 ≤ swKineticEntropy g f ξ := by rw [swKineticEntropy_def]; positivity

private lemma continuous_swKineticEntropy (g : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ swKineticEntropy g (f ξ) ξ) := by
  simp_rw [swKineticEntropy_def]; fun_prop

private lemma intervalIntegral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  linarith [show (∫ x in (-a)..a, f (-x)) = ∫ x in (-a)..a, f x by
    simp [intervalIntegral.integral_comp_neg],
    show (∫ x in (-a)..a, f (-x)) = -∫ x in (-a)..a, f x by
    simp_rw [hodd, intervalIntegral.integral_neg]]

/-- Second moment of the unit semi-circle weight on `[-1, 1]`. -/
theorem integral_sq_mul_sqrt_one_sub_sq :
    ∫ w in (-1 : ℝ)..1, w ^ 2 * Real.sqrt (1 - w ^ 2) = Real.pi / 8 := by
  let g : ℝ → ℝ := fun w ↦ w ^ 2 * Real.sqrt (1 - w ^ 2)
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := Real.sin) (f' := Real.cos)
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun x _ ↦ Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn (by fun_prop : Continuous g)
  rw [show Real.sin (-(Real.pi / 2)) = -1 by simp [Real.sin_neg], Real.sin_pi_div_two] at hsub
  have hu : uIcc (-(Real.pi / 2)) (Real.pi / 2) = Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    uIcc_of_le (by linarith [Real.pi_pos])
  have hcongr : ∫ x in -(Real.pi / 2)..(Real.pi / 2), (g ∘ Real.sin) x * Real.cos x =
      ∫ x in -(Real.pi / 2)..(Real.pi / 2), Real.sin x ^ 2 * Real.cos x ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (hu ▸ hx)
      simp only [g, Function.comp_apply,
        show 1 - Real.sin x ^ 2 = Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
        Real.sqrt_sq hcos]; ring
  rw [← hsub, hcongr, integral_sin_sq_mul_cos_sq,
    show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring,
    show (4 : ℝ) * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi]; ring

/-- Odd first moment of the unit semi-circle weight on `[-1, 1]`. -/
theorem integral_mul_sqrt_one_sub_sq : ∫ w in (-1 : ℝ)..1, w * Real.sqrt (1 - w ^ 2) = 0 :=
  intervalIntegral_odd_eq_zero (fun w ↦ by simp only [neg_sq]; ring) 1

/-- Odd third moment of the unit semi-circle weight on `[-1, 1]`. -/
theorem integral_pow_three_mul_sqrt_one_sub_sq :
    ∫ w in (-1 : ℝ)..1, w ^ 3 * Real.sqrt (1 - w ^ 2) = 0 :=
  intervalIntegral_odd_eq_zero (fun w ↦ by simp only [neg_sq]; ring) 1

/-- Odd cubic semi-circle moment `∫ w in (-1)..1, w * (1 - w²) * √(1 - w²) = 0`. -/
theorem integral_mul_one_sub_sq_mul_sqrt_one_sub_sq :
    ∫ w in (-1 : ℝ)..1, w * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2) = 0 :=
  intervalIntegral_odd_eq_zero (fun w ↦ by simp only [neg_sq]; ring) 1

/-- Fourth-degree semi-circle moment `∫ w in (-1)..1, (1 - w²) * √(1 - w²) = 3 * π / 8`. -/
theorem integral_one_sub_sq_mul_sqrt_one_sub_sq :
    ∫ w in (-1 : ℝ)..1, (1 - w ^ 2) * Real.sqrt (1 - w ^ 2) = 3 * Real.pi / 8 := by
  rw [show (fun w : ℝ ↦ (1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) =
      fun w ↦ Real.sqrt (1 - w ^ 2) - w ^ 2 * Real.sqrt (1 - w ^ 2) by funext w; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sqrt_one_sub_sq, integral_sq_mul_sqrt_one_sub_sq]; ring

private lemma integral_unit_sc_poly (a b c d : ℝ) :
    ∫ w in (-1 : ℝ)..1, (a + b * w + c * w ^ 2 + d * w ^ 3) * Real.sqrt (1 - w ^ 2) =
      Real.pi * (a / 2 + c / 8) := by
  have ii : ∀ {φ : ℝ → ℝ}, Continuous φ → IntervalIntegrable φ volume (-1) 1 :=
    fun h ↦ h.intervalIntegrable _ _
  rw [show (fun w : ℝ ↦ (a + b * w + c * w ^ 2 + d * w ^ 3) * Real.sqrt (1 - w ^ 2)) =
      fun w ↦ a * Real.sqrt (1 - w ^ 2) + b * (w * Real.sqrt (1 - w ^ 2)) +
        c * (w ^ 2 * Real.sqrt (1 - w ^ 2)) + d * (w ^ 3 * Real.sqrt (1 - w ^ 2)) by
          funext w; ring,
    intervalIntegral.integral_add
      (((ii (by fun_prop)).add (ii (by fun_prop))).add (ii (by fun_prop))) (ii (by fun_prop)),
    intervalIntegral.integral_add ((ii (by fun_prop)).add (ii (by fun_prop))) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq,
    integral_mul_sqrt_one_sub_sq, integral_sq_mul_sqrt_one_sub_sq,
    integral_pow_three_mul_sqrt_one_sub_sq]; ring

private lemma integral_Icc_support {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hleft : ∀ x ∈ Icc a b, Φ x = 0)
    (hright : ∀ x ∈ Icc c d, Φ x = 0) : ∫ x in a..d, Φ x = ∫ x in b..c, Φ x := by
  have hi1 := hΦ.intervalIntegrable (μ := volume) a b
  have hi2 := hΦ.intervalIntegrable (μ := volume) b c
  have hi3 := hΦ.intervalIntegrable (μ := volume) c d
  linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    show ∫ x in a..b, Φ x = 0 by rw [intervalIntegral.integral_congr fun x hx ↦
      hleft x ((uIcc_of_le hab) ▸ hx), intervalIntegral.integral_zero],
    show ∫ x in c..d, Φ x = 0 by rw [intervalIntegral.integral_congr fun x hx ↦
      hright x ((uIcc_of_le hcd) ▸ hx), intervalIntegral.integral_zero]]

private lemma integral_sub_add_radius {Φ : ℝ → ℝ} {v r : ℝ} (hr : 0 < r) :
    ∫ ξ in (v - r)..(v + r), Φ ξ = r * ∫ w in (-1 : ℝ)..1, Φ (v + r * w) := by
  have hshift : ∫ y in (-r)..r, Φ (y + v) = ∫ ξ in (v - r)..(v + r), Φ ξ := by
    rw [intervalIntegral.integral_comp_add_right]; simp [sub_eq_add_neg, add_comm]
  rw [← hshift, show ∫ w in (-1 : ℝ)..1, Φ (v + r * w) = r⁻¹ * ∫ y in (-r)..r, Φ (y + v) by
      simpa [add_comm, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left (f := fun y ↦ Φ (y + v)) (a := -1) (b := 1) hr.ne',
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private lemma swSemiCircleMaxwellian_eval_unit {g h v r w : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hr : r = Real.sqrt (2 * g * h)) (hw : w ∈ Icc (-1 : ℝ) 1) :
    swSemiCircleMaxwellian g h v (v + r * w) = (r / (Real.pi * g)) * Real.sqrt (1 - w ^ 2) := by
  have hr2 : r ^ 2 = 2 * g * h := by rw [hr, Real.sq_sqrt (by positivity)]
  rw [swSemiCircleMaxwellian_def, show 2 * g * h - (v + r * w - v) ^ 2 = r ^ 2 * (1 - w ^ 2) by
      rw [← hr2]; ring,
    max_eq_right (mul_nonneg (sq_nonneg r) (by nlinarith [hw.1, hw.2])),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (hr ▸ Real.sqrt_nonneg _)]; ring

private lemma maxwellian_support_rescale {g h v lam : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hzero : ∀ ξ, swSemiCircleMaxwellian g h v ξ = 0 → Φ ξ = 0) :
    let r := Real.sqrt (2 * g * h)
    ∫ ξ in (-lam)..lam, Φ ξ = r * ∫ w in (-1 : ℝ)..1, Φ (v + r * w) := by
  intro r
  have hv := abs_le.mp (show |v| ≤ lam - r by linarith)
  have hM0 : ∀ ξ, r ≤ |ξ - v| → swSemiCircleMaxwellian g h v ξ = 0 := fun ξ hξ ↦ by
    have hsq : 2 * g * h ≤ (ξ - v) ^ 2 := by
      rw [← sq_abs (ξ - v), ← Real.sq_sqrt (by positivity : 0 ≤ 2 * g * h)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ 2
    rw [swSemiCircleMaxwellian_def, max_eq_left (sub_nonpos.mpr hsq), Real.sqrt_zero, mul_zero]
  rw [integral_Icc_support hΦ (b := v - r) (c := v + r) (by linarith [hv.1]) (by linarith [hv.2])
      (fun ξ hξ ↦ hzero ξ (hM0 ξ (le_trans (by linarith [hξ.2]) (neg_le_abs _))))
      (fun ξ hξ ↦ hzero ξ (hM0 ξ (le_trans (by linarith [hξ.1]) (le_abs_self _)))),
    integral_sub_add_radius (Real.sqrt_pos.mpr (by positivity))]

private lemma maxwellian_moment_eq {g h v lam : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) {P : ℝ → ℝ} (hP : Continuous P) :
    let r := Real.sqrt (2 * g * h)
    ∫ ξ in (-lam)..lam, P ξ * swSemiCircleMaxwellian g h v ξ =
      (2 * h / Real.pi) * ∫ w in (-1 : ℝ)..1, P (v + r * w) * Real.sqrt (1 - w ^ 2) := by
  intro r; have hM := continuous_swSemiCircleMaxwellian g h v
  rw [maxwellian_support_rescale hg hh hws (by fun_prop) (fun ξ hz ↦ by simp [hz]),
    intervalIntegral.integral_congr (g := fun w ↦ (r / (Real.pi * g)) *
      (P (v + r * w) * Real.sqrt (1 - w ^ 2))) fun w hw ↦ by
      rw [swSemiCircleMaxwellian_eval_unit hg hh rfl
        ((uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hw)]; dsimp only [r]; ring,
    intervalIntegral.integral_const_mul, ← mul_assoc,
    show r * (r / (Real.pi * g)) = 2 * h / Real.pi by
      field_simp [hg.ne', Real.pi_ne_zero]; linarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * g * h)]]

private lemma maxwellian_cube_moment_eq {g h v lam : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) {P : ℝ → ℝ} (hP : Continuous P) :
    let r := Real.sqrt (2 * g * h)
    ∫ ξ in (-lam)..lam, P ξ * swSemiCircleMaxwellian g h v ξ ^ 3 =
      (4 * h ^ 2 / (Real.pi ^ 3 * g)) *
        ∫ w in (-1 : ℝ)..1, P (v + r * w) * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2) := by
  intro r; have hM := continuous_swSemiCircleMaxwellian g h v
  have hr4 : r * r ^ 3 = 4 * g ^ 2 * h ^ 2 := by
    rw [← pow_succ', show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring
  rw [maxwellian_support_rescale hg hh hws (by fun_prop) (fun ξ hz ↦ by simp [hz]),
    intervalIntegral.integral_congr (g := fun w ↦ (r ^ 3 / (Real.pi ^ 3 * g ^ 3)) *
      (P (v + r * w) * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) fun w hw ↦ by
      have hw' := (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hw
      rw [swSemiCircleMaxwellian_eval_unit hg hh rfl hw', mul_pow,
        show Real.sqrt (1 - w ^ 2) ^ 3 = (1 - w ^ 2) * Real.sqrt (1 - w ^ 2) by
          rw [pow_succ, Real.sq_sqrt (by nlinarith [hw'.1, hw'.2])]]; dsimp only [r]; ring,
    intervalIntegral.integral_const_mul, ← mul_assoc,
    show r * (r ^ 3 / (Real.pi ^ 3 * g ^ 3)) = 4 * h ^ 2 / (Real.pi ^ 3 * g) by
      rw [← mul_div_assoc, hr4]; field_simp [hg.ne', Real.pi_ne_zero]]

/-- Zeroth moment of Perthame's semi-circle Maxwellian: `∫ M(ξ) = h`. -/
theorem integral_swSemiCircleMaxwellian {g h lam : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (v : ℝ)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) :
    ∫ ξ in (-lam)..lam, swSemiCircleMaxwellian g h v ξ = h := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [swSemiCircleMaxwellian_zero_height]
  · have hm := maxwellian_moment_eq hg hhpos hws continuous_const (P := fun _ ↦ 1)
    simp only [one_mul, integral_sqrt_one_sub_sq] at hm; rw [hm]; field_simp [Real.pi_ne_zero]

/-- First moment of Perthame's semi-circle Maxwellian: `∫ ξ M(ξ) = h * v`. -/
theorem integral_mul_swSemiCircleMaxwellian {g h lam : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (v : ℝ)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) :
    ∫ ξ in (-lam)..lam, ξ * swSemiCircleMaxwellian g h v ξ = h * v := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [swSemiCircleMaxwellian_zero_height]
  · set r := Real.sqrt (2 * g * h)
    rw [maxwellian_moment_eq hg hhpos hws continuous_id (P := fun ξ ↦ ξ),
      show (fun w : ℝ ↦ (v + r * w) * Real.sqrt (1 - w ^ 2)) =
        fun w ↦ (v + r * w + 0 * w ^ 2 + 0 * w ^ 3) * Real.sqrt (1 - w ^ 2) by funext w; ring,
      integral_unit_sc_poly]; field_simp [Real.pi_ne_zero]; ring

/-- Second moment of Perthame's semi-circle Maxwellian:
`∫ ξ² M(ξ) = h * v² + (1 / 2) * g * h²`. -/
theorem integral_sq_mul_swSemiCircleMaxwellian {g h lam : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (v : ℝ)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) :
    ∫ ξ in (-lam)..lam, ξ ^ 2 * swSemiCircleMaxwellian g h v ξ =
      h * v ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [swSemiCircleMaxwellian_zero_height]
  · set r := Real.sqrt (2 * g * h)
    rw [maxwellian_moment_eq hg hhpos hws (by fun_prop) (P := fun ξ ↦ ξ ^ 2),
      show (fun w : ℝ ↦ (v + r * w) ^ 2 * Real.sqrt (1 - w ^ 2)) =
        fun w ↦ (v ^ 2 + 2 * v * r * w + r ^ 2 * w ^ 2 + 0 * w ^ 3) * Real.sqrt (1 - w ^ 2) by
          funext w; ring,
      integral_unit_sc_poly, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]; ring

/-- Kinetic entropy moment of Perthame's semi-circle Maxwellian equals `swEntropy`. -/
theorem integral_swKineticEntropy_maxwellian {g h lam : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (v : ℝ)
    (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) :
    ∫ ξ in (-lam)..lam, swKineticEntropy g (swSemiCircleMaxwellian g h v ξ) ξ =
      (1 / 2 : ℝ) * h * v ^ 2 + (1 / 2 : ℝ) * g * h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [swSemiCircleMaxwellian_zero_height]
  · have hM := continuous_swSemiCircleMaxwellian g h v
    have hc := maxwellian_cube_moment_eq hg hhpos hws continuous_const (P := fun _ ↦ 1)
    simp only [one_mul, integral_one_sub_sq_mul_sqrt_one_sub_sq] at hc
    rw [show (fun ξ ↦ swKineticEntropy g (swSemiCircleMaxwellian g h v ξ) ξ) = fun ξ ↦
        (1 / 2 : ℝ) * (ξ ^ 2 * swSemiCircleMaxwellian g h v ξ) +
          (Real.pi ^ 2 * g ^ 2 / 6) * swSemiCircleMaxwellian g h v ξ ^ 3 by
          funext ξ; simp only [swKineticEntropy_def]; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_mul_swSemiCircleMaxwellian hg hhpos.le v hws,
      hc]; field_simp [hg.ne', Real.pi_ne_zero]; ring

/-- Kinetic entropy flux moment of Perthame's semi-circle Maxwellian equals `swEntropyFlux`. -/
theorem integral_mul_swKineticEntropy_maxwellian {g h lam : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (v : ℝ) (hws : |v| + Real.sqrt (2 * g * h) ≤ lam) :
    ∫ ξ in (-lam)..lam, ξ * swKineticEntropy g (swSemiCircleMaxwellian g h v ξ) ξ =
      ((1 / 2 : ℝ) * h * v ^ 2 + g * h ^ 2) * v := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [swSemiCircleMaxwellian_zero_height]
  · set r := Real.sqrt (2 * g * h); have hM := continuous_swSemiCircleMaxwellian g h v
    have hcube3 : ∫ ξ in (-lam)..lam, ξ ^ 3 * swSemiCircleMaxwellian g h v ξ =
        h * v ^ 3 + (3 / 2 : ℝ) * g * h ^ 2 * v := by
      rw [maxwellian_moment_eq hg hhpos hws (by fun_prop) (P := fun ξ ↦ ξ ^ 3),
        show (fun w : ℝ ↦ (v + r * w) ^ 3 * Real.sqrt (1 - w ^ 2)) = fun w ↦
          (v ^ 3 + 3 * v ^ 2 * r * w + 3 * v * r ^ 2 * w ^ 2 + r ^ 3 * w ^ 3) *
            Real.sqrt (1 - w ^ 2) by funext w; ring,
        integral_unit_sc_poly, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]; ring
    have hcube1 : ∫ ξ in (-lam)..lam, ξ * swSemiCircleMaxwellian g h v ξ ^ 3 =
        (3 * h ^ 2 * v) / (2 * Real.pi ^ 2 * g) := by
      rw [maxwellian_cube_moment_eq hg hhpos hws continuous_id (P := fun ξ ↦ ξ),
        show (fun w : ℝ ↦ (v + r * w) * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) = fun w ↦
          v * ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) +
            r * (w * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) by funext w; ring,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_one_sub_sq_mul_sqrt_one_sub_sq,
        integral_mul_one_sub_sq_mul_sqrt_one_sub_sq]; field_simp [hg.ne', Real.pi_ne_zero]; ring
    rw [show (fun ξ ↦ ξ * swKineticEntropy g (swSemiCircleMaxwellian g h v ξ) ξ) = fun ξ ↦
        (1 / 2 : ℝ) * (ξ ^ 3 * swSemiCircleMaxwellian g h v ξ) +
          (Real.pi ^ 2 * g ^ 2 / 6) * (ξ * swSemiCircleMaxwellian g h v ξ ^ 3) by
          funext ξ; simp only [swKineticEntropy_def]; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcube3, hcube1]
    field_simp [hg.ne', Real.pi_ne_zero]; ring

/-- Pointwise Gibbs minimization: for `0 < g` and `0 ≤ f`, the semi-circle Maxwellian
`M = swSemiCircleMaxwellian g h v ξ` minimizes `H(g, ·, ξ) - α ·` where
`α = -(1 / 2) * v² + g * h + v * ξ`. -/
theorem swKineticEntropy_sub_linear_ge {g h v ξ f : ℝ} (hg : 0 < g) (hf : 0 ≤ f) :
    let M := swSemiCircleMaxwellian g h v ξ
    let α := -(1 / 2 : ℝ) * v ^ 2 + g * h + v * ξ
    swKineticEntropy g M ξ - α * M ≤ swKineticEntropy g f ξ - α * f := by
  intro M α
  by_cases hpos : 0 < 2 * g * h - (ξ - v) ^ 2
  · have hM_nn : 0 ≤ M := swSemiCircleMaxwellian_nonneg hg.le h v ξ
    have hM2 : Real.pi ^ 2 * g ^ 2 * M ^ 2 = 2 * g * h - (ξ - v) ^ 2 := by
      simp only [M, swSemiCircleMaxwellian_def, max_eq_right hpos.le, mul_pow,
        Real.sq_sqrt hpos.le]; field_simp [hg.ne', Real.pi_ne_zero]
    have hlin : (1 / 2 : ℝ) * ξ ^ 2 - α = -(Real.pi ^ 2 * g ^ 2 / 2) * M ^ 2 := by
      rw [show (1 / 2 : ℝ) * ξ ^ 2 - α = -(1 / 2 : ℝ) * (2 * g * h - (ξ - v) ^ 2) by
        simp only [α]; ring, ← hM2]; ring
    have hdiff : (swKineticEntropy g f ξ - α * f) - (swKineticEntropy g M ξ - α * M) =
        (Real.pi ^ 2 * g ^ 2 / 6) * (f - M) ^ 2 * (f + 2 * M) := by
      rw [show (swKineticEntropy g f ξ - α * f) - (swKineticEntropy g M ξ - α * M) =
          ((1 / 2 : ℝ) * ξ ^ 2 - α) * (f - M) + (Real.pi ^ 2 * g ^ 2 / 6) * (f ^ 3 - M ^ 3) by
            simp only [swKineticEntropy_def]; ring, hlin]; ring
    linarith [hdiff, show 0 ≤ (Real.pi ^ 2 * g ^ 2 / 6) * (f - M) ^ 2 * (f + 2 * M) by positivity]
  · have hM0 : M = 0 := by simp only [M, swSemiCircleMaxwellian_def,
      max_eq_left (not_lt.mp hpos), Real.sqrt_zero, mul_zero]
    have hquad : 0 ≤ (ξ - v) ^ 2 - 2 * g * h := by linarith [not_lt.mp hpos]
    rw [hM0, swKineticEntropy_zero, mul_zero, sub_zero,
      show swKineticEntropy g f ξ - α * f =
        (1 / 2 : ℝ) * ((ξ - v) ^ 2 - 2 * g * h) * f + (Real.pi ^ 2 * g ^ 2 / 6) * f ^ 3 by
          simp only [swKineticEntropy_def, α]; ring]; positivity

private lemma integral_affine_mul {a v lam : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ ξ in (-lam)..lam, (a + v * ξ) * φ ξ =
      a * (∫ ξ in (-lam)..lam, φ ξ) + v * (∫ ξ in (-lam)..lam, ξ * φ ξ) := by
  rw [show (fun ξ : ℝ ↦ (a + v * ξ) * φ ξ) = fun ξ ↦ a * φ ξ + v * (ξ * φ ξ) by funext ξ; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Variational kinetic entropy inequality: for any continuous nonnegative distribution `f` on
`[-lam, lam]` whose first two moments `u = (∫ f, ∫ ξ f)` satisfy the dry-safe subcharacteristic
bound `|v| + √(2 * g * h) ≤ lam`, `swEntropy g u ≤ ∫ swKineticEntropy g (f ξ) ξ`. -/
theorem swEntropy_le_integral_swKineticEntropy {g lam : ℝ} (hg : 0 < g) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ ξ ∈ Icc (-lam) lam, 0 ≤ f ξ) :
    let u : Fin 2 → ℝ := ![∫ ξ in (-lam)..lam, f ξ, ∫ ξ in (-lam)..lam, ξ * f ξ]
    0 ≤ u 0 → (u 0 = 0 → u 1 = 0) → (0 < u 0 → |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) →
    swEntropy g u ≤ ∫ ξ in (-lam)..lam, swKineticEntropy g (f ξ) ξ := by
  intro u hu0 hudry huws
  rcases hu0.eq_or_lt with hz | hhpos
  · rw [show swEntropy g u = 0 by simp [swEntropy_def, ← hz, hudry hz.symm]]
    exact intervalIntegral.integral_nonneg (by linarith) fun ξ hξ ↦
      swKineticEntropy_nonneg g (hf_nonneg ξ hξ) ξ
  · set h : ℝ := u 0; set v : ℝ := swVel u; have hws := huws hhpos
    have hu_eq : u = swState h v := by
      ext i; revert i; rw [Fin.forall_fin_two]
      exact ⟨by simp [h],
        by simp only [swState_one, h, v, swVel_def, mul_div_cancel₀ _ hhpos.ne']⟩
    let M : ℝ → ℝ := fun ξ ↦ swSemiCircleMaxwellian g h v ξ
    let α : ℝ → ℝ := fun ξ ↦ -(1 / 2 : ℝ) * v ^ 2 + g * h + v * ξ
    have hM_cont := continuous_swSemiCircleMaxwellian g h v
    have hHML := continuous_swKineticEntropy g hM_cont
    have hHf := continuous_swKineticEntropy g hf_cont
    have hαM : Continuous fun ξ ↦ α ξ * M ξ := by fun_prop
    have hαf : Continuous fun ξ ↦ α ξ * f ξ := by fun_prop
    have ii : ∀ {φ : ℝ → ℝ}, Continuous φ → IntervalIntegrable φ volume (-lam) lam :=
      fun hφ ↦ hφ.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (ii (hHML.sub hαM)) (ii (hHf.sub hαf))
      fun ξ hξ ↦ swKineticEntropy_sub_linear_ge hg (hf_nonneg ξ hξ)
    have hαM_val : ∫ ξ in (-lam)..lam, α ξ * M ξ = (1 / 2 : ℝ) * h * v ^ 2 + g * h ^ 2 := by
      rw [integral_affine_mul hM_cont, integral_swSemiCircleMaxwellian hg hhpos.le v hws,
        integral_mul_swSemiCircleMaxwellian hg hhpos.le v hws]; ring
    have hαf_val : ∫ ξ in (-lam)..lam, α ξ * f ξ = (1 / 2 : ℝ) * h * v ^ 2 + g * h ^ 2 := by
      rw [integral_affine_mul hf_cont, show ∫ ξ in (-lam)..lam, f ξ = h from rfl,
        show ∫ ξ in (-lam)..lam, ξ * f ξ = h * v from by
          change u 1 = h * v; rw [hu_eq, swState_one]]; ring
    dsimp only [Pi.sub_apply] at hmono
    rw [intervalIntegral.integral_sub (ii hHML) (ii hαM),
      intervalIntegral.integral_sub (ii hHf) (ii hαf),
      hαM_val, hαf_val, integral_swKineticEntropy_maxwellian hg hhpos.le v hws] at hmono
    rw [hu_eq, swEntropy_swState g hhpos.ne' v]; linarith

/-- Convexity of the kinetic entropy `swKineticEntropy g · ξ` on `[0, ∞)`. -/
theorem swKineticEntropy_convex_comb (g : ℝ) {a b f₁ f₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (ξ : ℝ) :
    swKineticEntropy g (a * f₁ + b * f₂) ξ ≤
      a * swKineticEntropy g f₁ ξ + b * swKineticEntropy g f₂ ξ := by
  have hdiff : a * swKineticEntropy g f₁ ξ + b * swKineticEntropy g f₂ ξ -
      swKineticEntropy g (a * f₁ + b * f₂) ξ =
      (Real.pi ^ 2 * g ^ 2 / 6) * a * b * (f₁ - f₂) ^ 2 * ((1 + a) * f₁ + (1 + b) * f₂) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; simp only [swKineticEntropy_def]; ring
  linarith [hdiff, show 0 ≤ (Real.pi ^ 2 * g ^ 2 / 6) * a * b * (f₁ - f₂) ^ 2 *
    ((1 + a) * f₁ + (1 + b) * f₂) by positivity]

end SemiCircleKinetic

/-! ### 4. Two-State and One-Cell Discrete Entropy Inequalities -/

section DiscreteEntropyInequalities

private lemma sw_waveSpeed_of_dry {g lam : ℝ} (hlam : 0 < lam) {u : Fin 2 → ℝ} (h0 : 0 ≤ u 0)
    (hdry : u 0 = 0 → u 1 = 0) (hws : 0 < u 0 → |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) :
    (|swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) := by
  rcases h0.eq_or_lt with hz | hp
  · simp [← hz, swVel_def, hdry hz.symm, hlam.le]
  · exact hws hp

private lemma integral_lf_combo {lam : ℝ} {fL fR : ℝ → ℝ} (hfL : Continuous fL)
    (hfR : Continuous fR) :
    ∫ ξ in (-lam)..lam, (((1 / 2 : ℝ) + ξ / (2 * lam)) * fL ξ +
        ((1 / 2 : ℝ) - ξ / (2 * lam)) * fR ξ) =
      (1 / 2 : ℝ) * ((∫ ξ in (-lam)..lam, fL ξ) + (∫ ξ in (-lam)..lam, fR ξ)) -
        (2 * lam)⁻¹ * ((∫ ξ in (-lam)..lam, ξ * fR ξ) - (∫ ξ in (-lam)..lam, ξ * fL ξ)) := by
  have ii : ∀ {φ : ℝ → ℝ}, Continuous φ → IntervalIntegrable φ volume (-lam) lam :=
    fun h ↦ h.intervalIntegrable _ _
  rw [show (fun ξ : ℝ ↦ ((1 / 2 : ℝ) + ξ / (2 * lam)) * fL ξ +
      ((1 / 2 : ℝ) - ξ / (2 * lam)) * fR ξ) = fun ξ ↦ (1 / 2 : ℝ) * fL ξ +
        (2 * lam)⁻¹ * (ξ * fL ξ) + ((1 / 2 : ℝ) * fR ξ - (2 * lam)⁻¹ * (ξ * fR ξ)) by
          funext ξ; ring,
    intervalIntegral.integral_add ((ii (by fun_prop)).add (ii (by fun_prop)))
      ((ii (by fun_prop)).sub (ii (by fun_prop))),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul]; ring

private lemma integral_support_lam_L {lam L : ℝ} (hlam_L : lam ≤ L) {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ) (hzero : ∀ ξ : ℝ, lam ≤ |ξ| → Φ ξ = 0) :
    ∫ ξ in (-L)..L, Φ ξ = ∫ ξ in (-lam)..lam, Φ ξ :=
  integral_Icc_support hΦ (by linarith) hlam_L
    (fun ξ hξ ↦ hzero ξ (le_trans (by linarith [hξ.2]) (neg_le_abs _)))
    (fun ξ hξ ↦ hzero ξ (le_trans (by linarith [hξ.1]) (le_abs_self _)))

private lemma maxwellian_moments_of_state {g lam : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (h0 : 0 ≤ u 0) (hdry : u 0 = 0 → u 1 = 0)
    (hws : |swVel u| + Real.sqrt (2 * g * u 0) ≤ lam) :
    let M := fun ξ ↦ swSemiCircleMaxwellian g (u 0) (swVel u) ξ
    (∫ ξ in (-lam)..lam, M ξ = u 0) ∧ (∫ ξ in (-lam)..lam, ξ * M ξ = u 1) ∧
    (∫ ξ in (-lam)..lam, ξ ^ 2 * M ξ = swFlux g u 1) ∧
    (∫ ξ in (-lam)..lam, swKineticEntropy g (M ξ) ξ = swEntropy g u) ∧
    (∫ ξ in (-lam)..lam, ξ * swKineticEntropy g (M ξ) ξ = swEntropyFlux g u) := by
  intro M; dsimp only [M]
  rcases h0.eq_or_lt with hz | hp
  · simp [← hz, hdry hz.symm, swSemiCircleMaxwellian_zero_height, swEntropy_def,
      swEntropyFlux_def]
  · rw [integral_swSemiCircleMaxwellian hg hp.le _ hws,
      integral_mul_swSemiCircleMaxwellian hg hp.le _ hws,
      integral_sq_mul_swSemiCircleMaxwellian hg hp.le _ hws,
      integral_swKineticEntropy_maxwellian hg hp.le _ hws,
      integral_mul_swKineticEntropy_maxwellian hg hp.le _ hws,
      swFlux_one, swEntropy_def, swEntropyFlux_def, swVel_def]
    refine ⟨rfl, mul_div_cancel₀ _ hp.ne', ?_, ?_, ?_⟩ <;> · field_simp [hp.ne']

/-- Two-state Lax–Friedrichs entropy inequality for shallow water: for dry-safe states `uL`, `uR`
satisfying `|swVel u| + √(2 * g * u 0) ≤ lam`, `uStar = lfStarState (swFlux g) lam uL uR`
satisfies `η(uStar) ≤ (1 / 2) * (η(uL) + η(uR)) - (2 * lam)⁻¹ * (G(uR) - G(uL))`. -/
theorem swEntropy_twoState_lf_le {g lam : ℝ} (hg : 0 < g) (hlam : 0 < lam) {uL uR : Fin 2 → ℝ}
    (hL0 : 0 ≤ uL 0) (hLdry : uL 0 = 0 → uL 1 = 0)
    (hLws : 0 < uL 0 → |swVel uL| + Real.sqrt (2 * g * uL 0) ≤ lam)
    (hR0 : 0 ≤ uR 0) (hRdry : uR 0 = 0 → uR 1 = 0)
    (hRws : 0 < uR 0 → |swVel uR| + Real.sqrt (2 * g * uR 0) ≤ lam) :
    swEntropy g (lfStarState (swFlux g) lam uL uR) ≤
      (1 / 2 : ℝ) * (swEntropy g uL + swEntropy g uR) -
        (2 * lam)⁻¹ * (swEntropyFlux g uR - swEntropyFlux g uL) := by
  set uStar : Fin 2 → ℝ := lfStarState (swFlux g) lam uL uR
  have hLws' := sw_waveSpeed_of_dry hlam hL0 hLdry hLws
  have hRws' := sw_waveSpeed_of_dry hlam hR0 hRdry hRws
  have huStar0 : 0 ≤ uStar 0 := lfStarState_nonneg g hlam
    (abs_discharge_le_of_dry_waveSpeed hg hL0 hLdry hLws)
    (abs_discharge_le_of_dry_waveSpeed hg hR0 hRdry hRws)
  have huStar_dry : uStar 0 = 0 → uStar 1 = 0 := lfStarState_dry_invariant g hlam hL0 hLdry
    (fun hp ↦ abs_discharge_lt_of_waveSpeed_le hg hp (hLws hp))
    hR0 hRdry (fun hp ↦ abs_discharge_lt_of_waveSpeed_le hg hp (hRws hp))
  let ML : ℝ → ℝ := fun ξ ↦ swSemiCircleMaxwellian g (uL 0) (swVel uL) ξ
  let MR : ℝ → ℝ := fun ξ ↦ swSemiCircleMaxwellian g (uR 0) (swVel uR) ξ
  let fStar : ℝ → ℝ := fun ξ ↦
    ((1 / 2 : ℝ) + ξ / (2 * lam)) * ML ξ + ((1 / 2 : ℝ) - ξ / (2 * lam)) * MR ξ
  have hML_cont := continuous_swSemiCircleMaxwellian g (uL 0) (swVel uL)
  have hMR_cont := continuous_swSemiCircleMaxwellian g (uR 0) (swVel uR)
  have hf_cont : Continuous fStar := by fun_prop
  obtain ⟨hL0m, hL1m, hL2m, hLEm, hLFm⟩ := maxwellian_moments_of_state hg hL0 hLdry hLws'
  obtain ⟨hR0m, hR1m, hR2m, hREm, hRFm⟩ := maxwellian_moments_of_state hg hR0 hRdry hRws'
  have hw_nonneg : ∀ ξ ∈ Icc (-lam) lam,
      0 ≤ (1 / 2 : ℝ) + ξ / (2 * lam) ∧ 0 ≤ (1 / 2 : ℝ) - ξ / (2 * lam) := fun ξ hξ ↦ by
    have h1 : (1 / 2 : ℝ) + ξ / (2 * lam) = (lam + ξ) / (2 * lam) := by field_simp
    have h2 : (1 / 2 : ℝ) - ξ / (2 * lam) = (lam - ξ) / (2 * lam) := by field_simp
    exact ⟨h1 ▸ div_nonneg (by linarith [hξ.1]) (by positivity),
      h2 ▸ div_nonneg (by linarith [hξ.2]) (by positivity)⟩
  have hf_zero_outside : ∀ ξ : ℝ, lam ≤ |ξ| → fStar ξ = 0 := fun ξ hξ ↦ by
    dsimp only [fStar, ML, MR]
    rw [swSemiCircleMaxwellian_eq_zero_of_abs_ge hg.le hL0 hLws' hξ,
      swSemiCircleMaxwellian_eq_zero_of_abs_ge hg.le hR0 hRws' hξ]; ring
  have hf_int0 : ∫ ξ in (-lam)..lam, fStar ξ = uStar 0 := by
    dsimp only [uStar, fStar, ML, MR]
    rw [integral_lf_combo hML_cont hMR_cont, hL0m, hR0m, hL1m, hR1m, lfStarState_zero,
      swFlux_zero, swFlux_zero]
  have hf_int1 : ∫ ξ in (-lam)..lam, ξ * fStar ξ = uStar 1 := by
    dsimp only [uStar]
    rw [show (fun ξ ↦ ξ * fStar ξ) = fun ξ ↦ ((1 / 2 : ℝ) + ξ / (2 * lam)) * (ξ * ML ξ) +
        ((1 / 2 : ℝ) - ξ / (2 * lam)) * (ξ * MR ξ) by funext ξ; simp only [fStar]; ring,
      integral_lf_combo (by fun_prop) (by fun_prop), hL1m, hR1m,
      show (fun ξ ↦ ξ * (ξ * ML ξ)) = fun ξ ↦ ξ ^ 2 * ML ξ by funext ξ; ring,
      show (fun ξ ↦ ξ * (ξ * MR ξ)) = fun ξ ↦ ξ ^ 2 * MR ξ by funext ξ; ring,
      hL2m, hR2m, lfStarState_one]
  set L : ℝ := max lam (|swVel uStar| + Real.sqrt (2 * g * uStar 0))
  have hlam_L : lam ≤ L := le_max_left _ _
  have hf_nonneg_L : ∀ ξ ∈ Icc (-L) L, 0 ≤ fStar ξ := fun ξ _ ↦ by
    by_cases hmem : ξ ∈ Icc (-lam) lam
    · obtain ⟨hw1, hw2⟩ := hw_nonneg ξ hmem
      have := swSemiCircleMaxwellian_nonneg hg.le (uL 0) (swVel uL) ξ
      have := swSemiCircleMaxwellian_nonneg hg.le (uR 0) (swVel uR) ξ; positivity
    · rw [hf_zero_outside ξ (le_of_not_gt fun hlt ↦ hmem (abs_lt.mp hlt |>.imp le_of_lt le_of_lt))]
  have hL_int0 := (integral_support_lam_L hlam_L hf_cont hf_zero_outside).trans hf_int0
  have hL_int1 := (integral_support_lam_L hlam_L (by fun_prop) fun ξ hξ ↦ by
    rw [hf_zero_outside ξ hξ, mul_zero]).trans hf_int1
  have hH_cont := continuous_swKineticEntropy g hf_cont
  have huStar_vec : uStar = ![∫ ξ in (-L)..L, fStar ξ, ∫ ξ in (-L)..L, ξ * fStar ξ] := by
    ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨hL_int0.symm, hL_int1.symm⟩
  have hvar := swEntropy_le_integral_swKineticEntropy hg (lt_of_lt_of_le hlam hlam_L) hf_cont
    hf_nonneg_L (hL_int0.symm ▸ huStar0) (fun hz ↦ hL_int1.symm ▸ huStar_dry (hL_int0.symm ▸ hz))
    (fun _ ↦ huStar_vec ▸ le_max_right _ _)
  rw [← huStar_vec, integral_support_lam_L hlam_L hH_cont fun ξ hξ ↦ by
    rw [hf_zero_outside ξ hξ, swKineticEntropy_zero]] at hvar
  have hHML := continuous_swKineticEntropy g hML_cont
  have hHMR := continuous_swKineticEntropy g hMR_cont
  have hconv_int := intervalIntegral.integral_mono_on (by linarith)
    (hH_cont.intervalIntegrable (-lam) lam)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun ξ ↦
      ((1 / 2 : ℝ) + ξ / (2 * lam)) * swKineticEntropy g (ML ξ) ξ +
        ((1 / 2 : ℝ) - ξ / (2 * lam)) * swKineticEntropy g (MR ξ) ξ) (-lam) lam)
    fun ξ hξ ↦ swKineticEntropy_convex_comb g (hw_nonneg ξ hξ).1 (hw_nonneg ξ hξ).2 (by ring)
      (swSemiCircleMaxwellian_nonneg hg.le (uL 0) (swVel uL) ξ)
      (swSemiCircleMaxwellian_nonneg hg.le (uR 0) (swVel uR) ξ) ξ
  rw [integral_lf_combo hHML hHMR, hLEm, hREm, hLFm, hRFm] at hconv_int
  exact hvar.trans hconv_int

/-- One-cell discrete Lax–Friedrichs shallow water entropy inequality (`main_Tenna.tex:729`)
under the CFL condition `(dt / dx) * lam ≤ 1` and subcharacteristic wave-speed bounds on the
three-point stencil `{i - 1, i, i + 1}`. -/
theorem swEntropy_conservativeUpdate_lf_le {g dt dx lam : ℝ} (hg : 0 < g) (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (hlam : 0 < lam) (hcfl : (dt / dx) * lam ≤ 1) {u : ℤ → Fin 2 → ℝ} {i : ℤ}
    (hu : ∀ k ∈ ({i - 1, i, i + 1} : Set ℤ),
      0 ≤ u k 0 ∧ (u k 0 = 0 → u k 1 = 0) ∧
        (0 < u k 0 → |swVel (u k)| + Real.sqrt (2 * g * u k 0) ≤ lam)) :
    let uNew := conservativeUpdate dt dx u
      (fun k ↦ laxFriedrichsFlux (swFlux g) lam (u k) (u (k + 1))) i
    swEntropy g uNew - swEntropy g (u i) + (dt / dx) *
      (swLFEntropyFlux g lam (u i) (u (i + 1)) - swLFEntropyFlux g lam (u (i - 1)) (u i)) ≤
      0 := by
  intro uNew
  have hL := hu (i - 1) (by simp); have hC := hu i (by simp); have hR := hu (i + 1) (by simp)
  set cfl : ℝ := (dt / dx) * lam
  have hcfl0 : 0 ≤ cfl := mul_nonneg (div_nonneg hdt hdx.le) hlam.le
  set uStar : Fin 2 → ℝ := lfStarState (swFlux g) lam (u (i - 1)) (u (i + 1))
  have hconv : swEntropy g uNew ≤ (1 - cfl) * swEntropy g (u i) + cfl * swEntropy g uStar := by
    rw [show uNew = (1 - cfl) • u i + cfl • uStar from
      conservativeUpdate_lf_eq_convex_comb dt dx (swFlux g) hlam.ne' u i]
    exact swEntropy_convex_comb hg.le (sub_nonneg.mpr hcfl) hcfl0 (by ring) hC.1 hC.2.1
      (lfStarState_nonneg g hlam (abs_discharge_le_of_dry_waveSpeed hg hL.1 hL.2.1 hL.2.2)
        (abs_discharge_le_of_dry_waveSpeed hg hR.1 hR.2.1 hR.2.2))
      (lfStarState_dry_invariant g hlam hL.1 hL.2.1
        (fun hp ↦ abs_discharge_lt_of_waveSpeed_le hg hp (hL.2.2 hp)) hR.1 hR.2.1
        (fun hp ↦ abs_discharge_lt_of_waveSpeed_le hg hp (hR.2.2 hp)))
  have hid : (1 - cfl) * swEntropy g (u i) +
      cfl * ((1 / 2 : ℝ) * (swEntropy g (u (i - 1)) + swEntropy g (u (i + 1))) -
        (2 * lam)⁻¹ * (swEntropyFlux g (u (i + 1)) - swEntropyFlux g (u (i - 1)))) -
      swEntropy g (u i) + (dt / dx) * (swLFEntropyFlux g lam (u i) (u (i + 1)) -
        swLFEntropyFlux g lam (u (i - 1)) (u i)) = 0 := by
    simp only [cfl, swLFEntropyFlux_def]; field_simp [hlam.ne']; ring
  linarith [hconv, hid, mul_le_mul_of_nonneg_left
    (swEntropy_twoState_lf_le hg hlam hL.1 hL.2.1 hL.2.2 hR.1 hR.2.1 hR.2.2) hcfl0]

end DiscreteEntropyInequalities

end Papers.arxiv_2512_02989
