module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.PhasePlaneShooting
public import Papers.arxiv_2505_00431.RescaledTimeProfile
public import Papers.arxiv_2505_00431.SymmetricUnique

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Order.ProjIcc

/-!
# Asymmetric Positive Multiplicity for `λ ∈ (π² / 4, π²)` (`LGMHZ_25`, Section 5)

Formalizes the rescaled phase-plane shooting bridge for positive Moore–Nehari solutions attaining
their maximum in the central linear zone `((1 - h) / 2, (1 + h) / 2)`, the three-piece shooting
constructor and necessary-and-sufficient shooting characterization, and the large-norm multiplicity
theorem establishing at least two asymmetric positive solutions (plus the unique symmetric positive
solution) for `λ ∈ (π² / 4, π²)` and `h = h(R) → 1` as `R → +∞`, proved under standard Lean axioms.

## Main declarations

* `scaledNonlinearTime`, `scaledNonlinearTime_eq_integral`,
  `rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime`,
  `shootingSystem_scaledNonlinearTime_iff_rescaledTimeMap`:
  rescaled nonlinear transit time `S_𝒩(λ, R, θ)` and exact bridge `φ(R, θ) = 2 √λ S_𝒩(λ, R, θ)`.
* `nonlinearRayPeak`, `posCentralMaxSol`, `posCentralMaxSolC0`,
  `posCentralMaxSol_properties`, `posCentralMaxSolC0_properties`,
  `posCentralMaxSol_swap_angles`, `isSymmPosMooreNehariSol_posCentralMaxSol_of_eq`,
  `isAsymmPosMooreNehariSol_posCentralMaxSol_of_ne`:
  three-piece shooting constructor, supremum-norm and interior-maximum properties, reflection under
  swapping `(θ₀, θ₁)`, and symmetry versus asymmetry criteria.
* `exists_shooting_angles_of_isPosMooreNehariSol_centralMax`,
  `exists_isPosMooreNehariSolC0_centralMax_iff_shooting`,
  `exists_isPosMooreNehariSolC0_centralMax_iff_rescaledShooting`:
  necessary-and-sufficient shooting characterization for positive solutions with maximum in
  `((1 - h) / 2, (1 + h) / 2)`.
* `exists_asymm_shooting_angles_of_mem_Ioo_quarter_pi_sq`,
  `exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq`,
  `exists_pos_multiplicity_witness`:
  existence of asymmetric shooting pairs via mountain climbing and the intermediate value theorem,
  multiplicity of positive solutions for `λ ∈ (π² / 4, π²)` with `lim_{R → +∞} h(R) = 1`, and a
  concrete witness at `p = 3`, `λ = 6`.

## Source correspondence

- `LGMHZ_25.tex` (`arXiv:2505.00431`):
  - Finding `(F3)` (lines 225--229) and Theorem `\ref{th5.1}` (lines 1785--1877, eqs.
    `\label{v.13}`--`\label{5.19}`): `exists_asymm_shooting_angles_of_mem_Ioo_quarter_pi_sq`,
    `exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq`.
  - Section 5 shooting reduction (lines 1473--1566, eqs. `\label{5.2}`--`\label{5.9}`):
    `scaledNonlinearTime`, `scaledNonlinearTime_eq_integral`,
    `rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime`,
    `posCentralMaxSol`, `posCentralMaxSolC0`,
    `exists_shooting_angles_of_isPosMooreNehariSol_centralMax`,
    `exists_isPosMooreNehariSolC0_centralMax_iff_shooting`,
    `exists_isPosMooreNehariSolC0_centralMax_iff_rescaledShooting`.

## Formalization Notes

* In the proof of Theorem `\ref{th5.1}` (line 1854), there is a harmless typographical slip
  `γ₁(ŝ) < θ_M < γ₁(ŝ)` for `γ₁(ŝ) ≤ θ_M < γ₂(ŝ)`; moreover, as documented in
  `RescaledTimeProfile.lean`, unconditional piecewise monotonicity yields `γ₁(ŝ) ∈ (θ_m, θ_M]` and
  `γ₂(ŝ) ∈ (θ_M, θ_bar)`, which already guarantees `0 < γ₁(ŝ) < γ₂(ŝ) < π / 2` and
  `0 < (1 - h(ŝ)) √λ ≤ φ_M(R)` without requiring uniqueness of `θ_M`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2505_00431

/-! ### 1. Rescaled Nonlinear Time `S_𝒩` and Shooting System Equivalences -/

/-- Nonlinear forward transit time `S_𝒩(λ, R, θ) = T_𝒩(λ, 0, R cos θ)` from the positive velocity
axis to the ray `v = √λ tan θ u` at amplitude `u = R cos θ`. -/
noncomputable def scaledNonlinearTime (p lam R θ : ℝ) : ℝ :=
  nonlinearAngleTime p lam θ (R * Real.cos θ)

theorem scaledNonlinearTime_def (p lam R θ : ℝ) :
    scaledNonlinearTime p lam R θ = nonlinearAngleTime p lam θ (R * Real.cos θ) := by
  rfl

@[simp, grind =]
theorem scaledNonlinearTime_apply (p lam R θ : ℝ) :
    scaledNonlinearTime p lam R θ = nonlinearAngleTime p lam θ (R * Real.cos θ) := by
  rfl

/-- Algebraic integral representation of `scaledNonlinearTime` for `0 ≤ R` and `θ ∈ [0, π / 2)`. -/
theorem scaledNonlinearTime_eq_integral {p lam R θ : ℝ} (hR : 0 ≤ R)
    (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    scaledNonlinearTime p lam R θ =
      (Real.sqrt lam)⁻¹ * ∫ s in (0 : ℝ)..1,
        1 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2 +
          2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [scaledNonlinearTime_def, nonlinearAngleTime_def]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have htan : Real.tan θ ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcθ.ne']
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [htan, Real.mul_rpow hR hcθ.le, one_div]
  ring_nf

/-- Exact rescaling identity `rescaledTimeMap p lam R θ = 2 * √lam * scaledNonlinearTime p lam R θ`
for `0 < lam`, `0 ≤ R`, and `θ ∈ [0, π / 2)`. -/
theorem rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime {p lam R θ : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMap p lam R θ = 2 * Real.sqrt lam * scaledNonlinearTime p lam R θ := by
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [rescaledTimeMap_eq_integral_s hcθ, scaledNonlinearTime_eq_integral hR hθ, ← mul_assoc,
    mul_assoc 2 (Real.sqrt lam) (Real.sqrt lam)⁻¹, mul_inv_cancel₀ hsq, mul_one]

/-- Equivalence between the unscaled shooting system in terms of `scaledNonlinearTime` and the
rescaled shooting system in terms of `rescaledTimeMap` for `0 < lam`, `0 ≤ R`, and
`θ₀, θ₁ ∈ [0, π / 2)`. -/
theorem shootingSystem_scaledNonlinearTime_iff_rescaledTimeMap {p lam h R θ₀ θ₁ : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R)
    (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    ((θ₀ + θ₁) / Real.sqrt lam = h ∧
      scaledNonlinearTime p lam R θ₀ = (1 - h) / 2 ∧
      scaledNonlinearTime p lam R θ₁ = (1 - h) / 2) ↔
    (θ₀ + θ₁ = h * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_ne : Real.sqrt lam ≠ 0 := hsq_pos.ne'
  rw [rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime hlam hR hθ₀,
    rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime hlam hR hθ₁, div_eq_iff hsq_ne]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2]; ring, by rw [h3]; ring⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsq_ne)
      linarith
    · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsq_ne)
      linarith

/-! ### 2. Three-Piece Shooting Constructor and Central-Maximum Equivalence -/

/-- Positive turning-point amplitude `u_pk ≥ 0` on the autonomous nonlinear energy level curve
passing through `(R cos θ, √λ R sin θ)`. -/
noncomputable def nonlinearRayPeak (p lam R θ : ℝ) : ℝ :=
  sSup {u : ℝ | 0 ≤ u ∧
    nonlinearEnergy p lam u 0 ≤
      nonlinearEnergy p lam (R * Real.cos θ) (Real.sqrt lam * (R * Real.sin θ))}

theorem nonlinearRayPeak_def (p lam R θ : ℝ) :
    nonlinearRayPeak p lam R θ =
      sSup {u : ℝ | 0 ≤ u ∧
        nonlinearEnergy p lam u 0 ≤
          nonlinearEnergy p lam (R * Real.cos θ) (Real.sqrt lam * (R * Real.sin θ))} := by
  rfl

/-- Three-piece shooting function on `ℝ` gluing two outer `nonlinearOrbitByPeak` arcs to the
central trigonometric arc `linearPosOrbit lam R ((1 - h) / 2 + θ₀ / √λ)` across `(1 - h) / 2` and
`(1 + h) / 2`. -/
noncomputable def posCentralMaxSol (p lam h R θ₀ θ₁ x : ℝ) : ℝ :=
  ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2)
    (nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₀))
    (linearPosOrbit lam R ((1 - h) / 2 + θ₀ / Real.sqrt lam))
    (fun t ↦ nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₁) (1 - t))
    x

theorem posCentralMaxSol_def (p lam h R θ₀ θ₁ x : ℝ) :
    posCentralMaxSol p lam h R θ₀ θ₁ x =
      ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2)
        (nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₀))
        (linearPosOrbit lam R ((1 - h) / 2 + θ₀ / Real.sqrt lam))
        (fun t ↦ nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₁) (1 - t))
        x := by
  rfl

/-- Bundled `C([0, 1], ℝ)` continuous map associated to `posCentralMaxSol`, defaulting to `0`
outside the parameter locus where `posCentralMaxSol` is continuous on `[0, 1]`. -/
noncomputable def posCentralMaxSolC0 (p lam h R θ₀ θ₁ : ℝ) : C(Icc (0 : ℝ) 1, ℝ) := by
  classical
  exact if hcont : ContinuousOn (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1) then
    ⟨fun x ↦ posCentralMaxSol p lam h R θ₀ θ₁ x.1,
      hcont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  else 0

@[simp, grind =]
theorem posCentralMaxSolC0_apply_of_continuousOn {p lam h R θ₀ θ₁ : ℝ}
    (hcont : ContinuousOn (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1)) (x : Icc (0 : ℝ) 1) :
    posCentralMaxSolC0 p lam h R θ₀ θ₁ x = posCentralMaxSol p lam h R θ₀ θ₁ x.1 := by
  unfold posCentralMaxSolC0
  classical
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  rfl

@[simp, grind =]
theorem posCentralMaxSolC0_of_not_continuousOn {p lam h R θ₀ θ₁ : ℝ}
    (hcont : ¬ContinuousOn (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1)) :
    posCentralMaxSolC0 p lam h R θ₀ θ₁ = 0 := by
  unfold posCentralMaxSolC0
  classical
  rw [dite_eq_right_of_eq_false (eq_false hcont)]

private lemma nonlinearRayPeak_spec {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hR : 0 < R)
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    let uEll := R * Real.cos θ
    let vEll := Real.sqrt lam * (R * Real.sin θ)
    let uPk := nonlinearRayPeak p lam R θ
    0 < uEll ∧ 0 < vEll ∧ uEll < uPk ∧
      nonlinearEnergy p lam uPk 0 = nonlinearEnergy p lam uEll vEll := by
  dsimp only
  set uEll := R * Real.cos θ
  set vEll := Real.sqrt lam * (R * Real.sin θ)
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have huEll : 0 < uEll := mul_pos hR hcθ
  have hvEll : 0 < vEll := mul_pos (Real.sqrt_pos.mpr hlam) (mul_pos hR hsθ)
  let g : ℝ → ℝ := fun u ↦ nonlinearEnergy p lam u 0
  have hg_eq : ∀ u : ℝ, g u = lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) := fun u ↦ by
    simp [g, nonlinearEnergy_apply]
  have hg_mono : StrictMonoOn g (Ici 0) := by
    intro x hx y _ hxy
    rw [hg_eq x, hg_eq y]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ici.mp hx]
    have hrp : x ^ (p + 1) < y ^ (p + 1) :=
      Real.rpow_lt_rpow (mem_Ici.mp hx) hxy (by linarith)
    have h1 : lam * x ^ 2 / 2 < lam * y ^ 2 / 2 := by nlinarith
    have h2 : x ^ (p + 1) / (p + 1) < y ^ (p + 1) / (p + 1) :=
      div_lt_div_of_pos_right hrp (by linarith)
    linarith
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hc1 : ContinuousOn (fun u : ℝ ↦ lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1)) (Ici 0) :=
      ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2).add
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const (p + 1))
    exact hc1.congr fun u _ ↦ hg_eq u
  let E := nonlinearEnergy p lam uEll vEll
  have hg_lt_E : g uEll < E := by
    rw [hg_eq uEll]
    dsimp only [E]
    rw [nonlinearEnergy_apply]
    nlinarith [sq_pos_of_pos hvEll]
  have hE_pos : 0 < E := by
    have hg0 : 0 ≤ g uEll := by
      rw [hg_eq uEll]
      have : 0 ≤ uEll ^ (p + 1) := Real.rpow_nonneg huEll.le _
      positivity
    exact hg0.trans_lt hg_lt_E
  let B : ℝ := max uEll (Real.sqrt (2 * E / lam)) + 1
  have huEll_le_B : uEll ≤ B := by dsimp [B]; linarith [le_max_left uEll (Real.sqrt (2 * E / lam))]
  have hE_le_gB : E ≤ g B := by
    have hsq_lt : Real.sqrt (2 * E / lam) < B := by
      dsimp [B]; linarith [le_max_right uEll (Real.sqrt (2 * E / lam))]
    have hB_pos : 0 < B := huEll.trans_le huEll_le_B
    have hsq_B : 2 * E / lam < B ^ 2 := by
      have := pow_lt_pow_left₀ hsq_lt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    have h1 : E < lam * B ^ 2 / 2 := by
      rw [div_lt_iff₀ hlam] at hsq_B; linarith
    have h2 : 0 ≤ B ^ (p + 1) / (p + 1) :=
      div_nonneg (Real.rpow_nonneg hB_pos.le _) (by linarith)
    rw [hg_eq B]; linarith
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc huEll_le_B
    (hg_cont.mono fun x hx ↦ huEll.le.trans hx.1) ⟨hg_lt_E.le, hE_le_gB⟩
  have huEll_lt_u₀ : uEll < u₀ :=
    lt_of_le_of_ne hu₀_mem.1 fun h ↦ (h ▸ hu₀_eq ▸ hg_lt_E).false
  have hu₀_pos : 0 < u₀ := huEll.trans huEll_lt_u₀
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ g u ≤ E}
  have hu₀_S : u₀ ∈ S := ⟨hu₀_pos.le, hu₀_eq.le⟩
  have hS_ub : ∀ u ∈ S, u ≤ u₀ := fun u hu ↦ by
    by_contra hgt
    push Not at hgt
    have := hg_mono hu₀_pos.le hu.1 hgt
    linarith [hu.2, hu₀_eq]
  have hsup : nonlinearRayPeak p lam R θ = u₀ := by
    rw [nonlinearRayPeak_def]
    exact le_antisymm (csSup_le ⟨u₀, hu₀_S⟩ hS_ub) (le_csSup ⟨u₀, hS_ub⟩ hu₀_S)
  exact ⟨huEll, hvEll, hsup ▸ huEll_lt_u₀, hsup ▸ hu₀_eq⟩

private lemma nonlinearRayOrbit_connection {p lam h R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hφ : rescaledTimeMap p lam R θ = (1 - h) * Real.sqrt lam) :
    let uPk := nonlinearRayPeak p lam R θ
    let o := nonlinearOrbitByPeak p lam uPk
    let do_ := nonlinearOrbitByPeakDeriv p lam uPk
    0 < uPk ∧
      ContDiff ℝ 1 o ∧
      o 0 = 0 ∧
      o ((1 - h) / 2) = R * Real.cos θ ∧
      do_ ((1 - h) / 2) = Real.sqrt lam * (R * Real.sin θ) ∧
      (∀ x, HasDerivAt o (do_ x) x ∧ HasDerivAt do_ (nonlinearForce p lam (o x)) x) ∧
      (∀ x ∈ Ioo 0 ((1 - h) / 2), 0 < o x) ∧
      (∀ x ∈ Icc 0 ((1 - h) / 2), o x ≤ R * Real.cos θ) := by
  dsimp only
  set uPk := nonlinearRayPeak p lam R θ
  set o := nonlinearOrbitByPeak p lam uPk
  set do_ := nonlinearOrbitByPeakDeriv p lam uPk
  set uEll := R * Real.cos θ
  set vEll := Real.sqrt lam * (R * Real.sin θ)
  obtain ⟨huEll, hvEll, huEll_lt, hE⟩ := nonlinearRayPeak_spec hp hlam hR hθ
  have huPk : 0 < uPk := huEll.trans huEll_lt
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsq_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hvEll_ray : vEll = Real.sqrt lam * Real.tan θ * uEll := by
    dsimp [vEll, uEll]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcθ.ne']
  have hvel_eq : nonlinearVelTime p lam uEll vEll = (1 - h) / 2 := by
    rw [hvEll_ray, nonlinearVelTime_eq_nonlinearAngleTime hlam huEll, ← scaledNonlinearTime_def]
    have hbr := rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime (p := p) hlam hR.le
      ⟨hθ.1.le, hθ.2⟩
    rw [hφ] at hbr
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsq_ne)
    linarith
  obtain ⟨hxEll_mem, ho_a, hdo_a⟩ :=
    nonlinearOrbitByPeak_eval_at_velTime hp huPk (Or.inl hlam.le) huEll huEll_lt hvEll hE.symm
  rw [hvel_eq] at hxEll_mem ho_a hdo_a
  obtain ⟨hode, _, ho0, _, _, _, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp huPk (Or.inl hlam.le)
  have ho_c1 : ContDiff ℝ 1 o :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hode x).1.differentiableAt, by
      have heq : deriv o = do_ := funext fun x ↦ (hode x).1.deriv
      rw [heq]
      exact continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.continuousAt⟩
  have hpos_sub : ∀ x ∈ Ioo 0 ((1 - h) / 2), 0 < o x := fun x hx ↦
    hpos_oo x ⟨hx.1, hx.2.trans (by linarith [hxEll_mem.1, hxEll_mem.2])⟩
  -- Concavity of o on [0, (1 - h)/2] implies do_ is decreasing, hence do_ > 0, hence o is mono
  have hdo_anti : StrictAntiOn do_ (Icc 0 ((1 - h) / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ((1 - h) / 2))
      (continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.continuousAt).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hode x).2.deriv, nonlinearForce_apply]
    have hox : 0 < o x := hpos_sub x hx
    rw [superlinearPow_of_nonneg hp hox.le]
    have : 0 < lam * o x + o x ^ p := add_pos (mul_pos hlam hox) (Real.rpow_pos_of_pos hox p)
    linarith
  have ho_mono : StrictMonoOn o (Icc 0 ((1 - h) / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ((1 - h) / 2)) ho_c1.continuous.continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hode x).1.deriv]
    have hgt : do_ ((1 - h) / 2) < do_ x :=
      hdo_anti (Ioo_subset_Icc_self hx) ⟨by linarith [hh.2], le_rfl⟩ hx.2
    linarith [hdo_a, hvEll]
  have ho_le : ∀ x ∈ Icc 0 ((1 - h) / 2), o x ≤ uEll := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact ho_a.le
    · exact (ho_mono hx ⟨by linarith [hh.2], le_rfl⟩ hlt).le.trans ho_a.le
  exact ⟨huPk, ho_c1, ho0, ho_a, hdo_a, hode, hpos_sub, ho_le⟩

private lemma isMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) :
    IsMooreNehariSol p lam h u₁ ↔ IsMooreNehariSol p lam h u₂ := by
  suffices himp : ∀ {v₁ v₂ : ℝ → ℝ}, EqOn v₁ v₂ (Icc 0 1) →
      IsMooreNehariSol p lam h v₁ → IsMooreNehariSol p lam h v₂ from
    ⟨himp heq, himp heq.symm⟩
  intro v₁ v₂ hv hu
  have hc1 : ContDiffOn ℝ 1 v₂ (Icc 0 1) := hu.contDiffOn.congr hv.symm
  have hv0 : v₂ 0 = 0 := (hv zero_mem_Icc01).symm.trans hu.eq_zero_left
  have hv1 : v₂ 1 = 0 := (hv ⟨zero_le_one, le_rfl⟩).symm.trans hu.eq_zero_right
  refine ⟨hc1, hv0, hv1, fun x hx ↦ ?_⟩
  have hdu : ∀ z ∈ Icc (0 : ℝ) 1,
      derivWithin v₂ (Icc 0 1) z = derivWithin v₁ (Icc 0 1) z :=
    fun z hz ↦ derivWithin_congr hv.symm (hv hz).symm
  rw [hdu x hx, hdu 0 zero_mem_Icc01]
  have hint : ∫ t in (0 : ℝ)..x, (lam * v₂ t + mooreNehariWeight h t * superlinearPow p (v₂ t)) =
      ∫ t in (0 : ℝ)..x, (lam * v₁ t + mooreNehariWeight h t * superlinearPow p (v₁ t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx.1] at ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
      simp [hv ht01]
  rw [hint]
  exact hu.derivWithin_sub hx

private lemma isPosMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) :
    IsPosMooreNehariSol p lam h u₁ ↔ IsPosMooreNehariSol p lam h u₂ := by
  refine ⟨fun ⟨hs, hnn, x, hx, hpos⟩ ↦ ⟨(isMooreNehariSol_congr_Icc heq).mp hs,
      fun y hy ↦ heq hy ▸ hnn y hy, ⟨x, hx, heq hx ▸ hpos⟩⟩,
    fun ⟨hs, hnn, x, hx, hpos⟩ ↦ ⟨(isMooreNehariSol_congr_Icc heq).mpr hs,
      fun y hy ↦ (heq hy).symm ▸ hnn y hy, ⟨x, hx, (heq hx).symm ▸ hpos⟩⟩⟩

/-- Whenever `(θ₀, θ₁)` solves the rescaled shooting system for `1 < p`, `0 < lam`, `0 < R`, and
`h ∈ (0, 1)`, `posCentralMaxSol p lam h R θ₀ θ₁` is a globally `C¹` positive Moore–Nehari solution
bounded above by `R` on `[0, 1]`, attaining its unique maximum `R` at
`xm = (1 - h) / 2 + θ₀ / √λ ∈ ((1 - h) / 2, (1 + h) / 2)`. -/
theorem posCentralMaxSol_properties {p lam h R θ₀ θ₁ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hsum : θ₀ + θ₁ = h * Real.sqrt lam)
    (hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam)
    (hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) :
    let u := posCentralMaxSol p lam h R θ₀ θ₁
    let xm := (1 - h) / 2 + θ₀ / Real.sqrt lam
    ContDiff ℝ 1 u ∧
      IsPosMooreNehariSol p lam h u ∧
      xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2) ∧
      u xm = R ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u x ≤ R) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) ∧
      u ((1 - h) / 2) = R * Real.cos θ₀ ∧
      u ((1 + h) / 2) = R * Real.cos θ₁ := by
  dsimp only
  set xm := (1 - h) / 2 + θ₀ / Real.sqrt lam
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hxm_ioo : xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2) := by
    refine ⟨by dsimp [xm]; linarith [div_pos hθ₀.1 hsq_pos], ?_⟩
    have hlt : θ₀ < h * Real.sqrt lam := by linarith [hθ₁.1]
    have hdiv : θ₀ / Real.sqrt lam < h := (div_lt_iff₀ hsq_pos).mpr hlt
    dsimp [xm]; linarith
  obtain ⟨_, hL_c1, hL0, hLa, hdLa, hodeL_all, hposL, hleL⟩ :=
    nonlinearRayOrbit_connection hp hlam hR hh hθ₀ hφ₀
  obtain ⟨_, hR0_c1, hR0_zero, hR0_a, hdR0_a, hodeR_all, hposR0, hleR0⟩ :=
    nonlinearRayOrbit_connection hp hlam hR hh hθ₁ hφ₁
  set uL := nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₀)
  set uM := linearPosOrbit lam R xm
  let uR : ℝ → ℝ := fun t ↦ nonlinearOrbitByPeak p lam (nonlinearRayPeak p lam R θ₁) (1 - t)
  have hM_c1 : ContDiff ℝ 1 uM :=
    contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hR_c1 : ContDiff ℝ 1 uR := hR0_c1.comp (contDiff_const.sub contDiff_id)
  obtain ⟨hMa, hdMa, hMb, hdMb⟩ := linearPosOrbit_connection (R := R) hlam hsum
  have ha : uL ((1 - h) / 2) = uM ((1 - h) / 2) := hLa.trans hMa.symm
  have hb : uM ((1 + h) / 2) = uR ((1 + h) / 2) := by
    dsimp [uR]
    rw [show (1 : ℝ) - (1 + h) / 2 = (1 - h) / 2 by ring]
    exact hMb.trans hR0_a.symm
  have hda : deriv uL ((1 - h) / 2) = deriv uM ((1 - h) / 2) := by
    rw [(hodeL_all ((1 - h) / 2)).1.deriv, hdLa, hdMa]
  have hdb : deriv uM ((1 + h) / 2) = deriv uR ((1 + h) / 2) := by
    have hcomp : HasDerivAt uR
        (-nonlinearOrbitByPeakDeriv p lam (nonlinearRayPeak p lam R θ₁) (1 - (1 + h) / 2))
        ((1 + h) / 2) :=
      ((hodeR_all (1 - (1 + h) / 2)).1.comp ((1 + h) / 2)
        ((hasDerivAt_id ((1 + h) / 2)).const_sub 1)).congr_deriv (by ring)
    rw [hcomp.deriv, show (1 : ℝ) - (1 + h) / 2 = (1 - h) / 2 by ring, hdR0_a, hdMb]
  have hab : (1 - h) / 2 ≤ (1 + h) / 2 := by linarith [hh.1]
  have hu_c1 : ContDiff ℝ 1 (posCentralMaxSol p lam h R θ₀ θ₁) :=
    ODE.contDiff_one_glueThreePiece hab hL_c1 hM_c1 hR_c1 ha hb hda hdb
  have hsol : IsMooreNehariSol p lam h (posCentralMaxSol p lam h R θ₀ θ₁) := by
    refine isMooreNehariSol_glueThreePiece hp ⟨hh.1.le, hh.2.le⟩ hL_c1 hM_c1 hR_c1 hL0
      (by simp [hR0_zero]) ha hb hda hdb ?_ ?_ ?_
    · intro x hx
      have hev : deriv uL = nonlinearOrbitByPeakDeriv p lam (nonlinearRayPeak p lam R θ₀) :=
        funext fun t ↦ (hodeL_all t).1.deriv
      rw [hev]
      have hnn : 0 ≤ uL x := (hposL x hx).le
      have hd := (hodeL_all x).2
      rw [nonlinearForce_apply] at hd
      exact hd
    · intro x _
      exact (linearPosOrbit_second_hasDerivAt hlam R xm x).congr_deriv (by ring)
    · intro x hx
      have hev : deriv uR = fun t ↦
          -nonlinearOrbitByPeakDeriv p lam (nonlinearRayPeak p lam R θ₁) (1 - t) :=
        funext fun t ↦ (((hodeR_all (1 - t)).1.comp t
          ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)).deriv
      rw [hev]
      have hd2 : HasDerivAt
          (fun t ↦ -nonlinearOrbitByPeakDeriv p lam (nonlinearRayPeak p lam R θ₁) (1 - t))
          (nonlinearForce p lam (uR x)) x :=
        (((hodeR_all (1 - x)).2.comp x
          ((hasDerivAt_id x).const_sub 1)).neg).congr_deriv (by ring)
      rw [nonlinearForce_apply] at hd2
      exact hd2
  -- Positivity on (0, 1) and upper bound ≤ R on [0, 1]
  have hM_pos : ∀ x ∈ Icc ((1 - h) / 2) ((1 + h) / 2), 0 < uM x := fun x hx ↦ by
    dsimp only [uM]
    rw [linearPosOrbit_apply]
    refine mul_pos hR (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have h1 : -θ₀ ≤ Real.sqrt lam * (x - xm) := by
        have hsub : -(θ₀ / Real.sqrt lam) ≤ x - xm := by dsimp [xm]; linarith [hx.1]
        have hm := mul_le_mul_of_nonneg_left hsub hsq_pos.le
        rwa [mul_neg, mul_div_cancel₀ _ hsq_pos.ne'] at hm
      linarith [hθ₀.2]
    · have h2 : Real.sqrt lam * (x - xm) ≤ θ₁ := by
        have hxm_b : (1 + h) / 2 - xm = θ₁ / Real.sqrt lam := by
          dsimp [xm]; field_simp [hsq_pos.ne']; linarith [hsum]
        have hsub : x - xm ≤ θ₁ / Real.sqrt lam := by linarith [hx.2, hxm_b]
        have hm := mul_le_mul_of_nonneg_left hsub hsq_pos.le
        rwa [mul_div_cancel₀ _ hsq_pos.ne'] at hm
      linarith [hθ₁.2]
  have hu_pos_oo : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < posCentralMaxSol p lam h R θ₀ θ₁ x := fun x hx ↦ by
    rw [posCentralMaxSol_def]
    rcases lt_or_ge x ((1 - h) / 2) with hxL | hxL
    · rw [ODE.glueThreePiece_of_lt_left hxL]
      exact hposL x ⟨hx.1, hxL⟩
    · rcases le_or_gt x ((1 + h) / 2) with hxM | hxR
      · rw [ODE.glueThreePiece_of_mem_Icc ⟨hxL, hxM⟩]
        exact hM_pos x ⟨hxL, hxM⟩
      · rw [ODE.glueThreePiece_of_gt_right hab hxR]
        exact hposR0 (1 - x) ⟨by linarith [hx.2], by linarith [hxR]⟩
  have hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ posCentralMaxSol p lam h R θ₀ θ₁ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [hsol.eq_zero_left]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp [hsol.eq_zero_right]
      · exact (hu_pos_oo x ⟨hx0, hx1⟩).le
  have hu_le_R : ∀ x ∈ Icc (0 : ℝ) 1, posCentralMaxSol p lam h R θ₀ θ₁ x ≤ R := fun x hx ↦ by
    rw [posCentralMaxSol_def]
    rcases lt_or_ge x ((1 - h) / 2) with hxL | hxL
    · rw [ODE.glueThreePiece_of_lt_left hxL]
      exact (hleL x ⟨hx.1, hxL.le⟩).trans (mul_le_of_le_one_right hR.le (Real.cos_le_one _))
    · rcases le_or_gt x ((1 + h) / 2) with hxM | hxR
      · rw [ODE.glueThreePiece_of_mem_Icc ⟨hxL, hxM⟩]
        exact mul_le_of_le_one_right hR.le (Real.cos_le_one _)
      · rw [ODE.glueThreePiece_of_gt_right hab hxR]
        exact (hleR0 (1 - x) ⟨by linarith [hx.2], by linarith [hxR]⟩).trans
          (mul_le_of_le_one_right hR.le (Real.cos_le_one _))
  have hu_xm : posCentralMaxSol p lam h R θ₀ θ₁ xm = R := by
    rw [posCentralMaxSol_def, ODE.glueThreePiece_of_mem_Icc (Ioo_subset_Icc_self hxm_ioo),
      linearPosOrbit_apply, sub_self, mul_zero, Real.cos_zero, mul_one]
  have hu_left : posCentralMaxSol p lam h R θ₀ θ₁ ((1 - h) / 2) = R * Real.cos θ₀ := by
    rw [posCentralMaxSol_def, ODE.glueThreePiece_left hab, hMa]
  have hu_right : posCentralMaxSol p lam h R θ₀ θ₁ ((1 + h) / 2) = R * Real.cos θ₁ := by
    rw [posCentralMaxSol_def, ODE.glueThreePiece_right hab, hMb]
  have hpos_sol : IsPosMooreNehariSol p lam h (posCentralMaxSol p lam h R θ₀ θ₁) :=
    ⟨hsol, hu_nn, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hu_pos_oo (1 / 2) ⟨by norm_num, by norm_num⟩⟩⟩
  exact ⟨hu_c1, hpos_sol, hxm_ioo, hu_xm, hu_le_R, hu_pos_oo, hu_left, hu_right⟩

/-- Pointwise evaluation of `posCentralMaxSolC0` under the rescaled shooting hypotheses. -/
theorem posCentralMaxSolC0_apply_of_shooting {p lam h R θ₀ θ₁ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hsum : θ₀ + θ₁ = h * Real.sqrt lam)
    (hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam)
    (hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) (x : Icc (0 : ℝ) 1) :
    posCentralMaxSolC0 p lam h R θ₀ θ₁ x = posCentralMaxSol p lam h R θ₀ θ₁ x.1 := by
  obtain ⟨hc1, _⟩ := posCentralMaxSol_properties hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁
  exact posCentralMaxSolC0_apply_of_continuousOn hc1.continuous.continuousOn x

/-- Bundled `C([0, 1], ℝ)` solution and supremum-norm properties of `posCentralMaxSolC0`:
whenever `(θ₀, θ₁)` solves the rescaled shooting system, `posCentralMaxSolC0 p lam h R θ₀ θ₁` is a
positive Moore–Nehari solution of norm `R` attaining `R` inside `((1 - h) / 2, (1 + h) / 2)`. -/
theorem posCentralMaxSolC0_properties {p lam h R θ₀ θ₁ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hsum : θ₀ + θ₁ = h * Real.sqrt lam)
    (hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam)
    (hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) :
    let uC0 := posCentralMaxSolC0 p lam h R θ₀ θ₁
    let xm := (1 - h) / 2 + θ₀ / Real.sqrt lam
    IsPosMooreNehariSolC0 p lam h uC0 ∧
      ‖uC0‖ = R ∧
      xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2) ∧
      ∃ hxm : xm ∈ Icc (0 : ℝ) 1, uC0 ⟨xm, hxm⟩ = R := by
  dsimp only
  obtain ⟨_, hpos, hxm_ioo, hu_xm, hu_le_R, _, _, _⟩ :=
    posCentralMaxSol_properties hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁
  set uC0 := posCentralMaxSolC0 p lam h R θ₀ θ₁
  have happ : ∀ x : Icc (0 : ℝ) 1, uC0 x = posCentralMaxSol p lam h R θ₀ θ₁ x.1 :=
    posCentralMaxSolC0_apply_of_shooting hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁
  have heq_on : EqOn (posCentralMaxSol p lam h R θ₀ θ₁)
      (fun x ↦ uC0 (Set.projIcc 0 1 zero_le_one x)) (Icc 0 1) := fun x hx ↦ by
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one hx, happ ⟨x, hx⟩]
  have hposC0 : IsPosMooreNehariSolC0 p lam h uC0 :=
    (isPosMooreNehariSol_congr_Icc heq_on).mp hpos
  have hxm01 : (1 - h) / 2 + θ₀ / Real.sqrt lam ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hh.2, hxm_ioo.1], by linarith [hh.2, hxm_ioo.2]⟩
  have hnorm_le : ‖uC0‖ ≤ R := (ContinuousMap.norm_le uC0 hR.le).mpr fun x ↦ by
    rw [happ x, Real.norm_of_nonneg (hpos.nonneg x.2)]
    exact hu_le_R x.1 x.2
  have hnorm_ge : R ≤ ‖uC0‖ := by
    have hval : uC0 ⟨(1 - h) / 2 + θ₀ / Real.sqrt lam, hxm01⟩ = R :=
      (happ ⟨_, hxm01⟩).trans hu_xm
    calc R = ‖uC0 ⟨(1 - h) / 2 + θ₀ / Real.sqrt lam, hxm01⟩‖ := by
          rw [hval, Real.norm_of_nonneg hR.le]
      _ ≤ ‖uC0‖ := ContinuousMap.norm_coe_le_norm uC0 _
  exact ⟨hposC0, le_antisymm hnorm_le hnorm_ge, hxm_ioo, ⟨hxm01, (happ ⟨_, hxm01⟩).trans hu_xm⟩⟩

/-- Swapping `(θ₀, θ₁)` reflects `posCentralMaxSol` across `x = 1 / 2`:
`posCentralMaxSol p lam h R θ₁ θ₀ x = posCentralMaxSol p lam h R θ₀ θ₁ (1 - x)`. -/
theorem posCentralMaxSol_swap_angles {p lam h R θ₀ θ₁ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hsum : θ₀ + θ₁ = h * Real.sqrt lam)
    (hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam)
    (hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) (x : ℝ) :
    posCentralMaxSol p lam h R θ₁ θ₀ x = posCentralMaxSol p lam h R θ₀ θ₁ (1 - x) := by
  have hab : (1 - h) / 2 ≤ (1 + h) / 2 := by linarith [hh.1]
  have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  obtain ⟨_, _, _, hLa₀, _, _, _, _⟩ :=
    nonlinearRayOrbit_connection hp hlam hR hh hθ₀ hφ₀
  obtain ⟨_, _, _, hLa₁, _, _, _, _⟩ :=
    nonlinearRayOrbit_connection hp hlam hR hh hθ₁ hφ₁
  have hsum' : θ₁ + θ₀ = h * Real.sqrt lam := by linarith
  obtain ⟨hMa₀, _, hMb₀, _⟩ := linearPosOrbit_connection (R := R) hlam hsum
  obtain ⟨hMa₁, _, hMb₁, _⟩ := linearPosOrbit_connection (R := R) hlam hsum'
  have hmid_sym : ∀ t : ℝ,
      linearPosOrbit lam R ((1 - h) / 2 + θ₁ / Real.sqrt lam) t =
        linearPosOrbit lam R ((1 - h) / 2 + θ₀ / Real.sqrt lam) (1 - t) := fun t ↦ by
    rw [linearPosOrbit_apply, linearPosOrbit_apply]
    have harg : Real.sqrt lam * (1 - t - ((1 - h) / 2 + θ₀ / Real.sqrt lam)) =
        -(Real.sqrt lam * (t - ((1 - h) / 2 + θ₁ / Real.sqrt lam))) := by
      field_simp [hsq]; linarith [hsum]
    rw [harg, Real.cos_neg]
  rw [posCentralMaxSol_def, posCentralMaxSol_def]
  rcases lt_trichotomy x ((1 - h) / 2) with hxL | rfl | hxM
  · rw [ODE.glueThreePiece_of_lt_left hxL,
      ODE.glueThreePiece_of_gt_right hab (by linarith : (1 + h) / 2 < 1 - x)]
    simp
  · rw [ODE.glueThreePiece_left hab, show (1 : ℝ) - (1 - h) / 2 = (1 + h) / 2 by ring,
      ODE.glueThreePiece_right hab, hMa₁, hMb₀]
  · rcases lt_trichotomy x ((1 + h) / 2) with hxM' | rfl | hxR
    · rw [ODE.glueThreePiece_of_mem_Icc ⟨hxM.le, hxM'.le⟩,
        ODE.glueThreePiece_of_mem_Icc ⟨by linarith, by linarith⟩, hmid_sym x]
    · rw [ODE.glueThreePiece_right hab, show (1 : ℝ) - (1 + h) / 2 = (1 - h) / 2 by ring,
        ODE.glueThreePiece_left hab, hMb₁, hMa₀]
    · rw [ODE.glueThreePiece_of_gt_right hab hxR,
        ODE.glueThreePiece_of_lt_left (by linarith : 1 - x < (1 - h) / 2)]

/-- When `θ₀ = θ₁`, `posCentralMaxSol` is a symmetric positive Moore–Nehari solution. -/
theorem isSymmPosMooreNehariSol_posCentralMaxSol_of_eq {p lam h R θ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hsum : θ + θ = h * Real.sqrt lam)
    (hφ : rescaledTimeMap p lam R θ = (1 - h) * Real.sqrt lam) :
    IsSymmPosMooreNehariSol p lam h (posCentralMaxSol p lam h R θ θ) := by
  obtain ⟨_, hpos, _⟩ := posCentralMaxSol_properties hp hlam hR hh hθ hθ hsum hφ hφ
  refine ⟨hpos, fun x _ ↦ ?_⟩
  exact (posCentralMaxSol_swap_angles hp hlam hR hh hθ hθ hsum hφ hφ x).symm

/-- When `θ₀ ≠ θ₁`, `posCentralMaxSol p lam h R θ₀ θ₁` is an asymmetric positive Moore–Nehari
solution, and swapping `(θ₀, θ₁)` produces a distinct asymmetric positive solution reflected across
`x = 1 / 2`. -/
theorem isAsymmPosMooreNehariSol_posCentralMaxSol_of_ne {p lam h R θ₀ θ₁ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hne : θ₀ ≠ θ₁)
    (hsum : θ₀ + θ₁ = h * Real.sqrt lam)
    (hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam)
    (hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) :
    IsAsymmPosMooreNehariSol p lam h (posCentralMaxSol p lam h R θ₀ θ₁) ∧
      IsAsymmPosMooreNehariSol p lam h (posCentralMaxSol p lam h R θ₁ θ₀) ∧
      posCentralMaxSol p lam h R θ₀ θ₁ ((1 - h) / 2) ≠
        posCentralMaxSol p lam h R θ₁ θ₀ ((1 - h) / 2) ∧
      posCentralMaxSolC0 p lam h R θ₀ θ₁ ≠ posCentralMaxSolC0 p lam h R θ₁ θ₀ := by
  have hsum' : θ₁ + θ₀ = h * Real.sqrt lam := by linarith
  obtain ⟨_, hpos₀, _, _, _, _, hu₀_left, hu₀_right⟩ :=
    posCentralMaxSol_properties hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁
  obtain ⟨_, hpos₁, _, _, _, _, hu₁_left, hu₁_right⟩ :=
    posCentralMaxSol_properties hp hlam hR hh hθ₁ hθ₀ hsum' hφ₁ hφ₀
  have hcos_ne : Real.cos θ₀ ≠ Real.cos θ₁ := fun hcos ↦
    hne (Real.strictAntiOn_cos.injOn
      ⟨hθ₀.1.le, hθ₀.2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hθ₁.1.le, hθ₁.2.le.trans (by linarith [Real.pi_pos])⟩ hcos)
  have hR_cos_ne : R * Real.cos θ₀ ≠ R * Real.cos θ₁ := fun hmul ↦
    hcos_ne (mul_left_cancel₀ hR.ne' hmul)
  have ha_mem : (1 - h) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hnot_sym₀ : ¬IsSymmetricIcc01 (posCentralMaxSol p lam h R θ₀ θ₁) := fun hsym ↦ by
    have hpt := hsym ((1 - h) / 2) ha_mem
    rw [show (1 : ℝ) - (1 - h) / 2 = (1 + h) / 2 by ring, hu₀_right, hu₀_left] at hpt
    exact hR_cos_ne hpt.symm
  have hnot_sym₁ : ¬IsSymmetricIcc01 (posCentralMaxSol p lam h R θ₁ θ₀) := fun hsym ↦ by
    have hpt := hsym ((1 - h) / 2) ha_mem
    rw [show (1 : ℝ) - (1 - h) / 2 = (1 + h) / 2 by ring, hu₁_right, hu₁_left] at hpt
    exact hR_cos_ne hpt
  have hval_ne : posCentralMaxSol p lam h R θ₀ θ₁ ((1 - h) / 2) ≠
      posCentralMaxSol p lam h R θ₁ θ₀ ((1 - h) / 2) := by
    rw [hu₀_left, hu₁_left]; exact hR_cos_ne
  have hC0_ne : posCentralMaxSolC0 p lam h R θ₀ θ₁ ≠ posCentralMaxSolC0 p lam h R θ₁ θ₀ :=
    fun heq ↦ by
      have heval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨(1 - h) / 2, ha_mem⟩) heq
      rw [posCentralMaxSolC0_apply_of_shooting hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁,
        posCentralMaxSolC0_apply_of_shooting hp hlam hR hh hθ₁ hθ₀ hsum' hφ₁ hφ₀] at heval
      exact hval_ne heval
  exact ⟨⟨hpos₀, hnot_sym₀⟩, ⟨hpos₁, hnot_sym₁⟩, hval_ne, hC0_ne⟩

/-! ### 3. Converse Shooting Reduction and Necessary-and-Sufficient Equivalence -/

private lemma hasDerivAt_superlinearPow_posMult {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (superlinearPow p) (p * |u| ^ (p - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg : 0 < -u := neg_pos.mpr hu
    have hrp : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (p * (-u) ^ (p - 1)) u :=
      (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hneg.ne')).comp u
        ((hasDerivAt_id u).neg)).neg).congr_deriv (by ring)
    have hev : superlinearPow p =ᶠ[𝓝 u] fun x ↦ -((-x) ^ p) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      rw [superlinearPow_def, abs_of_neg hx]
      have hxp : (-x) ^ p = (-x) ^ (p - 1) * (-x) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]
      rw [hxp]; ring
    rw [abs_of_neg hu]; exact hrp.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have heq : slope (superlinearPow p) 0 =ᶠ[𝓝[≠] 0] fun x ↦ |x| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, superlinearPow_zero, sub_zero, sub_zero, superlinearPow_def,
        mul_div_cancel_right₀ _ hx]
    rw [tendsto_congr' heq]
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0).mono_left
        nhdsWithin_le_nhds
  · rw [abs_of_pos hu]
    refine (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact superlinearPow_of_nonneg hp hx.le

private lemma abs_superlinearPow_sub_le_posMult {p M u₁ u₂ : ℝ} (hp : 1 < p)
    (hu₁ : |u₁| ≤ M) (hu₂ : |u₂| ≤ M) :
    |superlinearPow p u₁ - superlinearPow p u₂| ≤ p * M ^ (p - 1) * |u₁ - u₂| := by
  have hbound : ∀ x ∈ Icc (-M) M, ‖p * |x| ^ (p - 1)‖ ≤ p * M ^ (p - 1) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg x) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (sub_pos.mpr hp).le) (by linarith)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := superlinearPow p) (f' := fun x ↦ p * |x| ^ (p - 1)) (s := Icc (-M) M)
    (C := p * M ^ (p - 1)) (fun x _ ↦ (hasDerivAt_superlinearPow_posMult hp x).hasDerivWithinAt)
    hbound (convex_Icc (-M) M) (abs_le.mp hu₂) (abs_le.mp hu₁)

private lemma rescaledTimeMap_eq_of_left_piece {p lam h R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    (hu_a : u ((1 - h) / 2) = R * Real.cos θ)
    (hdu_a : derivWithin u (Icc 0 1) ((1 - h) / 2) = Real.sqrt lam * (R * Real.sin θ)) :
    rescaledTimeMap p lam R θ = (1 - h) * Real.sqrt lam := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  set a := (1 - h) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  have ha_lt1 : a < 1 := by dsimp [a]; linarith [hh.1]
  have hsub01 : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ha_lt1.le
  let du : ℝ → ℝ := derivWithin u (Icc 0 1)
  have hdu0_pos : 0 < du 0 := hstr.2.2.1
  -- ODE for u on (0, a)
  have hode_u : ∀ x ∈ Ioo 0 a,
      HasDerivAt u (du x) x ∧ HasDerivAt du (-lam * u x - u x ^ p) x := fun x hx ↦ by
    have hx01_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ha_lt1⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx01_oo
    have hdu_x : HasDerivAt u (du x) x :=
      ((hu.isSol.contDiffOn.differentiableOn one_ne_zero x hx01).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx01_oo.1 hx01_oo.2)
    let f : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
    have hf_int := IsMooreNehariSol.intervalIntegrable_rhs (lam := lam) (h := h) hp.le
      hu.isSol.contDiffOn.continuousOn
    have heq : EqOn f (fun t ↦ lam * u t + superlinearPow p (u t)) (Ioo 0 a) := fun t ht ↦ by
      simp [f, mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht)]
    have hf_cont : ContinuousOn f (Ioo 0 a) :=
      ((continuousOn_const.mul (hu.isSol.contDiffOn.continuousOn.mono
        (Ioo_subset_Icc_self.trans hsub01))).add
        ((continuous_superlinearPow hp.le).comp_continuousOn
          (hu.isSol.contDiffOn.continuousOn.mono (Ioo_subset_Icc_self.trans hsub01)))).congr heq
    have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have hprim := (intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (h01 ▸ uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx01))
      (hf_cont.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo x hx)
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hx))).const_sub (du 0)
    have hev : du =ᶠ[𝓝 x] fun z ↦ du 0 - ∫ t in (0 : ℝ)..z, f t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx01_oo] with z hz
      linarith [hu.isSol.derivWithin_sub (Ioo_subset_Icc_self hz)]
    have hfx : -f x = -lam * u x - u x ^ p := by
      simp only [f, mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self hx), one_mul,
        superlinearPow_of_nonneg hp (hu.nonneg hx01)]
      ring
    exact ⟨hdu_x, (hprim.congr_of_eventuallyEq hev).congr_deriv hfx⟩
  -- Compare u with o = nonlinearOrbitByPeak p lam uPk
  set uPk := nonlinearRayPeak p lam R θ
  obtain ⟨huEll, hvEll, huEll_lt, hE_pk⟩ := nonlinearRayPeak_spec hp hlam hR hθ
  have huPk_pos : 0 < uPk := huEll.trans huEll_lt
  let o := nonlinearOrbitByPeak p lam uPk
  let do_ := nonlinearOrbitByPeakDeriv p lam uPk
  let T := nonlinearHalfTime p lam uPk
  obtain ⟨hxEll_mem, _, hdo_xEll⟩ :=
    nonlinearOrbitByPeak_eval_at_velTime hp huPk_pos (Or.inl hlam.le) huEll huEll_lt hvEll
      hE_pk.symm
  have hT_pos : 0 < T := hxEll_mem.1.trans hxEll_mem.2
  obtain ⟨ho_ode, ho_mem, ho0, hoT, ho2T, hdoT, ho_pos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp huPk_pos (Or.inl hlam.le)
  have hEu := nonlinearEnergy_eq_const_of_ode hp hode_u
    (hu.isSol.contDiffOn.continuousOn.mono hsub01)
    ((ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub01)
    0 ⟨le_rfl, ha_pos.le⟩ a ⟨ha_pos.le, le_rfl⟩
  dsimp only [du] at hEu
  rw [hu_a, hdu_a, ← hE_pk, nonlinearEnergy_apply, hu.isSol.eq_zero_left,
    Real.zero_rpow (by linarith : p + 1 ≠ 0)] at hEu
  simp only [zero_div, add_zero] at hEu
  have hEo := nonlinearEnergy_eq_const_of_ode hp (a := 0) (b := T)
    (fun t ht ↦ by
      have hd := ho_ode t
      have hd2 := hd.2
      rw [nonlinearForce_apply,
        superlinearPow_of_nonneg hp (ho_pos_oo t ⟨ht.1, by linarith [ht.2]⟩).le] at hd2
      exact ⟨hd.1, by convert hd2 using 1; ring⟩)
    (continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).1.continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).2.continuousAt).continuousOn
    0 ⟨le_rfl, hT_pos.le⟩ T ⟨hT_pos.le, le_rfl⟩
  rw [ho0, hoT, hdoT, nonlinearEnergy_apply, zero_pow two_ne_zero,
    Real.zero_rpow (by linarith : p + 1 ≠ 0)] at hEo
  simp only [mul_zero, zero_div, add_zero] at hEo
  have hdo0_nn : 0 ≤ do_ 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (ho_ode 0).1).mono_left
      (nhdsWithin_mono 0 fun y (hy : y ∈ Ioo 0 T) ↦ hy.1.ne')
    have hne : (𝓝[Ioo 0 T] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hT_pos.ne]; exact ⟨le_rfl, hT_pos.le⟩)
    refine ge_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ho0, sub_zero, sub_zero]
    exact div_nonneg (ho_pos_oo y ⟨hy.1, by linarith [hy.2]⟩).le hy.1.le
  have hdo0_eq : du 0 = do_ 0 :=
    (sq_eq_sq₀ hdu0_pos.le hdo0_nn).mp (by linarith [hEu, hEo])
  -- Gronwall uniqueness on [0, a]
  have huc : ContinuousOn u (Icc 0 a) := hu.isSol.contDiffOn.continuousOn.mono hsub01
  have hduc : ContinuousOn du (Icc 0 a) :=
    (ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub01
  have hoc : Continuous o := continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).1.continuousAt
  have hdoc : Continuous do_ := continuous_iff_continuousAt.mpr fun t ↦ (ho_ode t).2.continuousAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  let M : ℝ := max (max M₁ uPk) 0
  have hbu : ∀ t ∈ Icc 0 a, |u t| ≤ M := fun t ht ↦
    ((by simpa [Real.norm_eq_abs] using hM₁ t ht : |u t| ≤ M₁).trans
      (le_max_left M₁ uPk)).trans (le_max_left _ 0)
  have hbo : ∀ t : ℝ, |o t| ≤ M := fun t ↦
    ((abs_le.mpr (ho_mem t)).trans (le_max_right M₁ uPk)).trans (le_max_left _ 0)
  let K₀ : ℝ := |lam| + p * M ^ (p - 1)
  have hK₀_nn : 0 ≤ K₀ :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right _ _) _))
  let Φ : ℝ → ℝ := fun x ↦ |u x - o x| + |du x - do_ x|
  have hΦc : ContinuousOn Φ (Icc 0 a) :=
    (continuous_abs.comp_continuousOn (huc.sub hoc.continuousOn)).add
      (continuous_abs.comp_continuousOn (hduc.sub hdoc.continuousOn))
  have hΦ_bound : ∀ x ∈ Icc 0 a, Φ x ≤ 0 + (1 + K₀) * ∫ s in (0 : ℝ)..x, Φ s := fun x hx ↦ by
    have hw_eq : u x - o x = ∫ s in (0 : ℝ)..x, (du s - do_ s) := by
      have h0 : u 0 - o 0 = 0 := by dsimp [o]; rw [hu.isSol.eq_zero_left, ho0, sub_self]
      have hftc : (u x - o x) - (u 0 - o 0) = ∫ s in (0 : ℝ)..x, (du s - do_ s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          ((huc.sub hoc.continuousOn).mono (Icc_subset_Icc_right hx.2))
          (fun s hs ↦ (hode_u s ⟨hs.1, hs.2.trans_le hx.2⟩).1.sub (ho_ode s).1)
          ((hduc.sub hdoc.continuousOn).mono
            (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable).symm
      linarith
    have hw_le : |u x - o x| ≤ ∫ s in (0 : ℝ)..x, |du s - do_ s| :=
      hw_eq ▸ intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
    let r₁ : ℝ → ℝ := fun s ↦ lam * u s + superlinearPow p (u s)
    let r₂ : ℝ → ℝ := fun s ↦ lam * o s + superlinearPow p (o s)
    have hr₁_int : IntervalIntegrable r₁ volume 0 x :=
      (((continuousOn_const.mul huc).add
        ((continuous_superlinearPow hp.le).comp_continuousOn huc)).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable
    have hr₂_int : IntervalIntegrable r₂ volume 0 x :=
      (((continuous_const.mul hoc).add
        ((continuous_superlinearPow hp.le).comp hoc)).intervalIntegrable 0 x)
    have hdu_sub : du x - du 0 = -∫ s in (0 : ℝ)..x, r₁ s := by
      have hsub := hu.isSol.derivWithin_sub (hsub01 hx)
      have hc : ∫ s in (0 : ℝ)..x, (lam * u s + mooreNehariWeight h s * superlinearPow p (u s)) =
          ∫ s in (0 : ℝ)..x, r₁ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hx.1] at hs
          simp [r₁, mooreNehariWeight_of_mem_left ⟨hs.1, hs.2.trans hx.2⟩]
      linarith
    have hdo_sub : do_ x - do_ 0 = -∫ s in (0 : ℝ)..x, r₂ s := by
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        hdoc.continuousOn (fun s _ ↦ (ho_ode s).2)
        ((continuous_nonlinearForce hp.le lam).comp hoc |>.intervalIntegrable 0 x)).symm
      have hneg : (fun s ↦ nonlinearForce p lam (o s)) = fun s ↦ -r₂ s := funext fun _ ↦ rfl
      rw [hneg, intervalIntegral.integral_neg] at hftc
      linarith
    have hz_eq : du x - do_ x = -∫ s in (0 : ℝ)..x, (r₁ s - r₂ s) := by
      have := intervalIntegral.integral_sub hr₁_int hr₂_int
      linarith [hdo0_eq, hdu_sub, hdo_sub]
    have hz_le : |du x - do_ x| ≤ K₀ * ∫ s in (0 : ℝ)..x, |u s - o s| := by
      rw [hz_eq, abs_neg]
      calc |∫ s in (0 : ℝ)..x, (r₁ s - r₂ s)|
          ≤ ∫ s in (0 : ℝ)..x, |r₁ s - r₂ s| :=
            intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
        _ ≤ ∫ s in (0 : ℝ)..x, K₀ * |u s - o s| := by
            refine intervalIntegral.integral_mono_on hx.1 (hr₁_int.sub hr₂_int).abs
              ((continuousOn_const.mul (continuous_abs.comp_continuousOn
                (huc.sub hoc.continuousOn))).mono
                (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable fun s hs ↦ ?_
            have hlip := abs_superlinearPow_sub_le_posMult hp (hbu s ⟨hs.1, hs.2.trans hx.2⟩)
              (hbo s)
            dsimp [r₁, r₂]
            rw [show (lam * u s + superlinearPow p (u s)) -
                (lam * o s + superlinearPow p (o s)) =
                lam * (u s - o s) + (superlinearPow p (u s) - superlinearPow p (o s)) by ring]
            calc |lam * (u s - o s) + (superlinearPow p (u s) - superlinearPow p (o s))|
                ≤ |lam * (u s - o s)| + |superlinearPow p (u s) - superlinearPow p (o s)| :=
                  abs_add_le _ _
              _ ≤ |lam| * |u s - o s| + p * M ^ (p - 1) * |u s - o s| := by
                  rw [abs_mul]; exact add_le_add_right hlip _
              _ = K₀ * |u s - o s| := by dsimp [K₀]; ring
        _ = K₀ * ∫ s in (0 : ℝ)..x, |u s - o s| := intervalIntegral.integral_const_mul _ _
    have hwi : IntervalIntegrable (fun s ↦ |u s - o s|) volume 0 x :=
      ((continuous_abs.comp_continuousOn (huc.sub hoc.continuousOn)).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable
    have hzi : IntervalIntegrable (fun s ↦ |du s - do_ s|) volume 0 x :=
      ((continuous_abs.comp_continuousOn (hduc.sub hdoc.continuousOn)).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable
    have h_iw := intervalIntegral.integral_mono_on hx.1 hwi (hwi.add hzi) fun _ _ ↦
      le_add_of_nonneg_right (abs_nonneg _)
    have h_iz := intervalIntegral.integral_mono_on hx.1 hzi (hwi.add hzi) fun _ _ ↦
      le_add_of_nonneg_left (abs_nonneg _)
    calc Φ x ≤ (∫ s in (0 : ℝ)..x, |du s - do_ s|) + K₀ * ∫ s in (0 : ℝ)..x, |u s - o s| :=
          add_le_add hw_le hz_le
      _ ≤ (∫ s in (0 : ℝ)..x, Φ s) + K₀ * ∫ s in (0 : ℝ)..x, Φ s :=
          add_le_add h_iz (mul_le_mul_of_nonneg_left h_iw hK₀_nn)
      _ = 0 + (1 + K₀) * ∫ s in (0 : ℝ)..x, Φ s := by ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hΦc (by linarith : 0 ≤ 1 + K₀) hΦ_bound
  have heq_on : ∀ x ∈ Icc 0 a, u x = o x ∧ du x = do_ x := fun x hx ↦ by
    have hle0 := hgr x hx
    rw [zero_mul] at hle0
    have h0 : Φ x = 0 := le_antisymm hle0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (du x - do_ x)]) (abs_nonneg _))),
      sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (u x - o x)]) (abs_nonneg _)))⟩
  -- Deduce a < 2T and injectivity of do_ on [0, 2T] gives a = nonlinearVelTime
  have ha_lt_2T : a < 2 * T := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h2T_eq | h2T_lt
    · have : u a = 0 := (heq_on a ⟨ha_pos.le, le_rfl⟩).1.trans (h2T_eq ▸ ho2T)
      linarith [hu_a, huEll]
    · have hpos_2T : 0 < u (2 * T) := hstr.2.1 (2 * T) ⟨by linarith, h2T_lt.trans ha_lt1⟩
      have hzero_2T : u (2 * T) = 0 := (heq_on (2 * T) ⟨by linarith, h2T_lt.le⟩).1.trans ho2T
      linarith
  have hdo_anti : StrictAntiOn do_ (Icc 0 (2 * T)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (2 * T)) hdoc.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(ho_ode x).2.deriv, nonlinearForce_apply]
    have hox : 0 < o x := ho_pos_oo x hx
    rw [superlinearPow_of_nonneg hp hox.le]
    have : 0 < lam * o x + o x ^ p := add_pos (mul_pos hlam hox) (Real.rpow_pos_of_pos hox p)
    linarith
  have hdo_eq_xEll : do_ a = do_ (nonlinearVelTime p lam (R * Real.cos θ)
      (Real.sqrt lam * (R * Real.sin θ))) := by
    rw [← (heq_on a ⟨ha_pos.le, le_rfl⟩).2]
    dsimp [du, do_]
    rw [hdu_a, hdo_xEll]
  have ha_eq_xEll : a = nonlinearVelTime p lam (R * Real.cos θ)
      (Real.sqrt lam * (R * Real.sin θ)) :=
    hdo_anti.injOn ⟨ha_pos.le, ha_lt_2T.le⟩
      ⟨hxEll_mem.1.le, (hxEll_mem.2.trans (by linarith)).le⟩ hdo_eq_xEll
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hvEll_ray : Real.sqrt lam * (R * Real.sin θ) =
      Real.sqrt lam * Real.tan θ * (R * Real.cos θ) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcθ.ne']
  rw [hvEll_ray, nonlinearVelTime_eq_nonlinearAngleTime hlam huEll,
    ← scaledNonlinearTime_def] at ha_eq_xEll
  rw [rescaledTimeMap_eq_two_mul_sqrt_mul_scaledNonlinearTime hlam hR.le ⟨hθ.1.le, hθ.2⟩,
    ← ha_eq_xEll]
  dsimp [a]; ring

/-- Converse shooting theorem: if `u` is a positive Moore–Nehari solution for `1 < p`, `0 < lam`,
and `h ∈ (0, 1)` attaining its maximum `R = u(xm)` on `[0, 1]` at some
`xm ∈ ((1 - h) / 2, (1 + h) / 2)`, then `R > 0` and the angles
`θ₀ = √λ (xm - (1 - h) / 2)` and `θ₁ = √λ ((1 + h) / 2 - xm)` lie in `(0, π / 2)`, solve the
rescaled shooting system, and reconstruct `u` on `[0, 1]` via `posCentralMaxSol`. -/
theorem exists_shooting_angles_of_isPosMooreNehariSol_centralMax {p lam h xm : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    (hxm : xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2)) (hmax : IsMaxOn u (Icc 0 1) xm) :
    let R := u xm
    let θ₀ := Real.sqrt lam * (xm - (1 - h) / 2)
    let θ₁ := Real.sqrt lam * ((1 + h) / 2 - xm)
    0 < R ∧
      θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      θ₀ + θ₁ = h * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam ∧
      EqOn u (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1) := by
  dsimp only
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  have hxm01_oo : xm ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.2, hxm.1], by linarith [hh.2, hxm.2]⟩
  have hxm01 : xm ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxm01_oo
  set R := u xm
  have hR_pos : 0 < R := hstr.2.1 xm hxm01_oo
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set θ₀ := Real.sqrt lam * (xm - (1 - h) / 2)
  set θ₁ := Real.sqrt lam * ((1 + h) / 2 - xm)
  have hθ₀_pos : 0 < θ₀ := mul_pos hsq_pos (sub_pos.mpr hxm.1)
  have hθ₁_pos : 0 < θ₁ := mul_pos hsq_pos (sub_pos.mpr hxm.2)
  have hsum : θ₀ + θ₁ = h * Real.sqrt lam := by dsimp [θ₀, θ₁]; ring
  -- Fermat's theorem at interior global maximum xm
  have hloc_max : IsLocalMax u xm := hmax.isLocalMax (Icc_mem_nhds hxm01_oo.1 hxm01_oo.2)
  have hdu_xm : derivWithin u (Icc 0 1) xm = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm01_oo.1 hxm01_oo.2)]
    exact hloc_max.deriv_eq_zero
  -- Match u with g = linearPosOrbit lam R xm on [(1 - h)/2, (1 + h)/2] via linear energy
  obtain ⟨_, _, _, _, hc2M, _, _, hodeM, _⟩ :=
    (isMooreNehariSol_iff_piecewiseC2 hp hh fun _ hx ↦ hu.nonneg hx).mp hu.isSol
  set a := (1 - h) / 2
  set b := (1 + h) / 2
  have hab : a < b := by dsimp [a, b]; linarith [hh.1]
  have hsub_mid : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by dsimp [a]; linarith [hh.2]) (by dsimp [b]; linarith [hh.2])
  let du : ℝ → ℝ := derivWithin u (Icc 0 1)
  let g : ℝ → ℝ := linearPosOrbit lam R xm
  let w : ℝ → ℝ := fun x ↦ u x - g x
  let dw : ℝ → ℝ := fun x ↦ du x - deriv g x
  have hwc : ContinuousOn w (Icc a b) :=
    (hu.isSol.contDiffOn.continuousOn.mono hsub_mid).sub
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  have hdwc : ContinuousOn dw (Icc a b) :=
    ((ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono hsub_mid).sub
      ((contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))).continuous_deriv le_rfl
        |>.continuousOn)
  have hw_ode : ∀ t ∈ Ioo a b, HasDerivAt w (dw t) t ∧ HasDerivAt dw (-lam * w t) t :=
    fun t ht ↦ by
      have ht01_oo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(by dsimp [a]; linarith [hh.2] : 0 ≤ a).trans_lt ht.1,
          ht.2.trans_le (by dsimp [b]; linarith [hh.2])⟩
      have hdu_t : HasDerivAt u (du t) t :=
        ((hu.isSol.contDiffOn.differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht01_oo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht01_oo.1 ht01_oo.2)
      have hev_du : du =ᶠ[𝓝 t] deriv u :=
        Eventually.mono (isOpen_Ioo.mem_nhds ht01_oo) fun z hz ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
      have hd2u : DifferentiableAt ℝ (deriv u) t :=
        ((hc2M.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
          one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hddu_t : HasDerivAt du (-lam * u t) t := by
        have h1 := hd2u.hasDerivAt.congr_of_eventuallyEq hev_du
        have h2 := hodeM t ht
        exact h1.congr_deriv (by linarith)
      have hdg_t : HasDerivAt g (deriv g t) t :=
        (linearPosOrbit_hasDerivAt lam R xm t).congr_deriv
          (linearPosOrbit_hasDerivAt lam R xm t).deriv.symm
      have hddg_t : HasDerivAt (deriv g) (-lam * g t) t :=
        linearPosOrbit_second_hasDerivAt hlam R xm t
      exact ⟨hdu_t.sub hdg_t, (hddu_t.sub hddg_t).congr_deriv (by dsimp [w]; ring)⟩
  have hE_mid := linearEnergy_eq_const_of_ode hw_ode hwc hdwc
  have hw_xm : w xm = 0 := by simp [w, g, R]
  have hdw_xm : dw xm = 0 := by
    dsimp [dw, du, g]
    rw [hdu_xm, (linearPosOrbit_hasDerivAt lam R xm xm).deriv]
    simp
  have hmid_eq : ∀ x ∈ Icc a b, u x = g x ∧ du x = deriv g x := fun x hx ↦ by
    have hEx := hE_mid x hx xm (Ioo_subset_Icc_self hxm)
    rw [hw_xm, hdw_xm, linearEnergy_apply, linearEnergy_apply] at hEx
    have h1 : dw x ^ 2 = 0 ∧ w x ^ 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (dw x), sq_nonneg (w x), hlam]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1.2), sub_eq_zero.mp (sq_eq_zero_iff.mp h1.1)⟩
  -- Deduce θ₀ < π / 2 and θ₁ < π / 2 from strict positivity of u on [a, b]
  have hθ₀_lt : θ₀ < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    let xStar := xm - (Real.pi / 2) / Real.sqrt lam
    have hx_ge_a : a ≤ xStar := by
      have hdiv : (Real.pi / 2) / Real.sqrt lam ≤ xm - a :=
        (div_le_iff₀ hsq_pos).mpr (by dsimp [θ₀, a] at hge ⊢; linarith)
      dsimp [xStar]; linarith
    have hx_le_b : xStar ≤ b := by
      have : 0 < (Real.pi / 2) / Real.sqrt lam := by positivity
      dsimp [xStar]; linarith [hxm.2]
    have hx_01 : xStar ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by dsimp [a]; linarith [hh.2]) hx_ge_a,
        lt_of_le_of_lt hx_le_b (by dsimp [b]; linarith [hh.2])⟩
    have hu_pos : 0 < u xStar := hstr.2.1 xStar hx_01
    have hu_zero : u xStar = 0 := by
      rw [(hmid_eq xStar ⟨hx_ge_a, hx_le_b⟩).1]
      dsimp [g, xStar]
      have harg : Real.sqrt lam * (xm - Real.pi / 2 / Real.sqrt lam - xm) = -(Real.pi / 2) := by
        field_simp [hsq_pos.ne']; ring
      rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    linarith
  have hθ₁_lt : θ₁ < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    let xStar := xm + (Real.pi / 2) / Real.sqrt lam
    have hx_ge_a : a ≤ xStar := by
      have : 0 < (Real.pi / 2) / Real.sqrt lam := by positivity
      dsimp [xStar]; linarith [hxm.1]
    have hx_le_b : xStar ≤ b := by
      have hdiv : (Real.pi / 2) / Real.sqrt lam ≤ b - xm :=
        (div_le_iff₀ hsq_pos).mpr (by dsimp [θ₁, b] at hge ⊢; linarith)
      dsimp [xStar]; linarith
    have hx_01 : xStar ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by dsimp [a]; linarith [hh.2]) hx_ge_a,
        lt_of_le_of_lt hx_le_b (by dsimp [b]; linarith [hh.2])⟩
    have hu_pos : 0 < u xStar := hstr.2.1 xStar hx_01
    have hu_zero : u xStar = 0 := by
      rw [(hmid_eq xStar ⟨hx_ge_a, hx_le_b⟩).1]
      dsimp [g, xStar]
      have harg : Real.sqrt lam * (xm + Real.pi / 2 / Real.sqrt lam - xm) = Real.pi / 2 := by
        field_simp [hsq_pos.ne']; ring
      rw [harg, Real.cos_pi_div_two, mul_zero]
    linarith
  have hθ₀_ioo : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ₀_pos, hθ₀_lt⟩
  have hθ₁_ioo : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ₁_pos, hθ₁_lt⟩
  -- Endpoint matching at a and b
  have hxm_eq : a + θ₀ / Real.sqrt lam = xm := by
    dsimp [θ₀, a]; rw [mul_div_cancel_left₀ _ hsq_pos.ne']; ring
  have hconn := linearPosOrbit_connection (lam := lam) (h := h) (R := R)
    (theta0 := θ₀) (theta1 := θ₁) hlam hsum
  dsimp only at hconn
  rw [hxm_eq] at hconn
  obtain ⟨hg_a, hdg_a, hg_b, hdg_b⟩ := hconn
  have hu_a : u a = R * Real.cos θ₀ := (hmid_eq a ⟨le_rfl, hab.le⟩).1.trans hg_a
  have hdu_a : du a = Real.sqrt lam * (R * Real.sin θ₀) :=
    (hmid_eq a ⟨le_rfl, hab.le⟩).2.trans hdg_a
  have hu_b : u b = R * Real.cos θ₁ := (hmid_eq b ⟨hab.le, le_rfl⟩).1.trans hg_b
  have hdu_b : du b = -(Real.sqrt lam * (R * Real.sin θ₁)) :=
    (hmid_eq b ⟨hab.le, le_rfl⟩).2.trans hdg_b
  -- Deduce φ(R, θ₀) = (1 - h) √λ and, by reflection u(1 - ·), φ(R, θ₁) = (1 - h) √λ
  have hφ₀ : rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam :=
    rescaledTimeMap_eq_of_left_piece hp hlam hR_pos hh hθ₀_ioo hu hu_a hdu_a
  let uRef : ℝ → ℝ := fun x ↦ u (1 - x)
  have huRef_pos : IsPosMooreNehariSol p lam h uRef := by
    refine ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu.isSol,
      fun x hx ↦ hu.nonneg ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    dsimp [uRef]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  have huRef_a : uRef a = R * Real.cos θ₁ := by
    dsimp [uRef, a]
    rw [show (1 : ℝ) - (1 - h) / 2 = b by dsimp [b]; ring]
    exact hu_b
  have hduRef_a : derivWithin uRef (Icc 0 1) a = Real.sqrt lam * (R * Real.sin θ₁) := by
    have ha01_oo : a ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [a]; linarith [hh.2], by dsimp [a]; linarith [hh.1]⟩
    have hb01_oo : b ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [b]; linarith [hh.1], by dsimp [b]; linarith [hh.2]⟩
    have h1a : 1 - a = b := by dsimp [a, b]; ring
    have hd_b : HasDerivAt u (du b) b :=
      ((hu.isSol.contDiffOn.differentiableOn one_ne_zero b
        (Ioo_subset_Icc_self hb01_oo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hb01_oo.1 hb01_oo.2)
    have hd_ref : HasDerivAt uRef (-du b) a := by
      have hd_b' : HasDerivAt u (du b) (1 - a) := h1a.symm ▸ hd_b
      exact (hd_b'.comp a ((hasDerivAt_id a).const_sub 1)).congr_deriv (by ring)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ha01_oo.1 ha01_oo.2), hd_ref.deriv, hdu_b, neg_neg]
  have hφ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam :=
    rescaledTimeMap_eq_of_left_piece hp hlam hR_pos hh hθ₁_ioo huRef_pos huRef_a hduRef_a
  -- Global equality u = posCentralMaxSol on [0, 1] by Cauchy uniqueness at xm
  obtain ⟨hc1_pos, hpos_built, _, hbuilt_xm, _, _, _, _⟩ :=
    posCentralMaxSol_properties hp hlam hR_pos hh hθ₀_ioo hθ₁_ioo hsum hφ₀ hφ₁
  have hxm_built : (1 - h) / 2 + θ₀ / Real.sqrt lam = xm := hxm_eq
  rw [hxm_built] at hbuilt_xm
  have hd_built_xm : derivWithin (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1) xm = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm01_oo.1 hxm01_oo.2)]
    have hev : posCentralMaxSol p lam h R θ₀ θ₁ =ᶠ[𝓝 xm]
        linearPosOrbit lam R ((1 - h) / 2 + θ₀ / Real.sqrt lam) :=
      Eventually.mono (Ioo_mem_nhds hxm.1 hxm.2) fun z hz ↦ by
        rw [posCentralMaxSol_def, ODE.glueThreePiece_of_mem_Icc (Ioo_subset_Icc_self hz)]
    rw [Filter.EventuallyEq.deriv_eq hev, hxm_built, (linearPosOrbit_hasDerivAt lam R xm xm).deriv]
    simp
  have heq_all : EqOn u (posCentralMaxSol p lam h R θ₀ θ₁) (Icc 0 1) :=
    eqOn_of_isMooreNehariSol_of_derivWithin_eq hp hu.isSol hpos_built.isSol hxm01
      hbuilt_xm.symm (hdu_xm.trans hd_built_xm.symm)
  exact ⟨hR_pos, hθ₀_ioo, hθ₁_ioo, hsum, hφ₀, hφ₁, heq_all⟩

/-- Necessary-and-sufficient rescaled shooting characterization for positive `C([0, 1], ℝ)`
Moore–Nehari solutions attaining their supremum norm `R > 0` inside
`((1 - h) / 2, (1 + h) / 2)` (`1 < p`, `0 < lam`, `h ∈ (0, 1)`). -/
theorem exists_isPosMooreNehariSolC0_centralMax_iff_rescaledShooting {p lam h R : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (∃ u : C(Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h u ∧ ‖u‖ = R ∧
      ∃ xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2), ∃ hxm : xm ∈ Icc (0 : ℝ) 1, u ⟨xm, hxm⟩ = R) ↔
    (∃ θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      θ₀ + θ₁ = h * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam ∧
      rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam) := by
  constructor
  · rintro ⟨u, huC0, hnorm, xm, hxm_ioo, hxm01, huxm⟩
    let uFn : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
    have huFn_xm : uFn xm = R := by
      dsimp [uFn]; rwa [Set.projIcc_of_mem zero_le_one hxm01]
    have hmax : IsMaxOn uFn (Icc 0 1) xm := fun x hx ↦ by
      rw [huFn_xm]
      dsimp [uFn]
      rw [Set.projIcc_of_mem zero_le_one hx]
      calc u ⟨x, hx⟩ ≤ ‖u ⟨x, hx⟩‖ := le_abs_self _
        _ ≤ ‖u‖ := ContinuousMap.norm_coe_le_norm u ⟨x, hx⟩
        _ = R := hnorm
    obtain ⟨_, hθ₀, hθ₁, hsum, hφ₀, hφ₁, _⟩ :=
      exists_shooting_angles_of_isPosMooreNehariSol_centralMax (u := uFn) hp hlam hh huC0
        hxm_ioo hmax
    rw [huFn_xm] at hφ₀ hφ₁
    exact ⟨_, hθ₀, _, hθ₁, hsum, hφ₀, hφ₁⟩
  · rintro ⟨θ₀, hθ₀, θ₁, hθ₁, hsum, hφ₀, hφ₁⟩
    obtain ⟨hposC0, hnorm, hxm_ioo, hxm01, huxm⟩ :=
      posCentralMaxSolC0_properties hp hlam hR hh hθ₀ hθ₁ hsum hφ₀ hφ₁
    exact ⟨posCentralMaxSolC0 p lam h R θ₀ θ₁, hposC0, hnorm, _, hxm_ioo, hxm01, huxm⟩

/-- Necessary-and-sufficient unscaled shooting characterization in terms of `scaledNonlinearTime`
for positive `C([0, 1], ℝ)` Moore–Nehari solutions attaining their supremum norm `R > 0` inside
`((1 - h) / 2, (1 + h) / 2)` (`1 < p`, `0 < lam`, `h ∈ (0, 1)`). -/
theorem exists_isPosMooreNehariSolC0_centralMax_iff_shooting {p lam h R : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (∃ u : C(Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h u ∧ ‖u‖ = R ∧
      ∃ xm ∈ Ioo ((1 - h) / 2) ((1 + h) / 2), ∃ hxm : xm ∈ Icc (0 : ℝ) 1, u ⟨xm, hxm⟩ = R) ↔
    (∃ θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (θ₀ + θ₁) / Real.sqrt lam = h ∧
      scaledNonlinearTime p lam R θ₀ = (1 - h) / 2 ∧
      scaledNonlinearTime p lam R θ₁ = (1 - h) / 2) := by
  rw [exists_isPosMooreNehariSolC0_centralMax_iff_rescaledShooting hp hlam hR hh]
  constructor
  · rintro ⟨θ₀, hθ₀, θ₁, hθ₁, hres⟩
    exact ⟨θ₀, hθ₀, θ₁, hθ₁, (shootingSystem_scaledNonlinearTime_iff_rescaledTimeMap hlam hR.le
      ⟨hθ₀.1.le, hθ₀.2⟩ ⟨hθ₁.1.le, hθ₁.2⟩).mpr hres⟩
  · rintro ⟨θ₀, hθ₀, θ₁, hθ₁, hsc⟩
    exact ⟨θ₀, hθ₀, θ₁, hθ₁, (shootingSystem_scaledNonlinearTime_iff_rescaledTimeMap hlam hR.le
      ⟨hθ₀.1.le, hθ₀.2⟩ ⟨hθ₁.1.le, hθ₁.2⟩).mp hsc⟩

/-! ### 4. Large-Radius Asymmetric Multiplicity and `lim_{R → +∞} h(R) = 1` -/

/-- Existence of asymmetric shooting angles via mountain climbing and the intermediate value
theorem: for `1 < p` and `lam ∈ (π² / 4, π²)`, choosing
`ε = min (√lam - π / 2) (π - √lam) / 4 ∈ (0, π / 4)` yields a threshold `R_lam > 0` above which
every `R > R_lam` admits `sHat ∈ (0, 1)` along the mountain-climbing paths `(γ₁, γ₂)` solving
`γ₁(sHat) + γ₂(sHat) + φ(R, γ₁(sHat)) = √lam` with `0 < γ₁(sHat) < γ₂(sHat) < π / 2` and
`h = 1 - φ(R, γ₁(sHat)) / √lam ∈ (0, 1)`. -/
theorem exists_asymm_shooting_angles_of_mem_Ioo_quarter_pi_sq {p lam : ℝ} (hp : 1 < p)
    (hlam : lam ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2)) :
    let ε := min (Real.sqrt lam - Real.pi / 2) (Real.pi - Real.sqrt lam) / 4
    ε ∈ Ioo (0 : ℝ) (Real.pi / 4) ∧
    ∃ R_lam > 0, ∀ R > R_lam,
      ∃ h ∈ Ioo (0 : ℝ) 1, ∃ θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        θ₀ < θ₁ ∧
        θ₀ + θ₁ = h * Real.sqrt lam ∧
        rescaledTimeMap p lam R θ₀ = (1 - h) * Real.sqrt lam ∧
        rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam ∧
        h = 1 - rescaledTimeMap p lam R θ₀ / Real.sqrt lam ∧
        (1 - h) * Real.sqrt lam ∈
          Ioc (rescaledTimeMinVal p lam R ε) (rescaledTimeMax p lam R) := by
  dsimp only
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam.1
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq_gt : Real.pi / 2 < Real.sqrt lam := by
    have hq : Real.pi / 2 = Real.sqrt (Real.pi ^ 2 / 4) := by
      rw [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hq]
    exact Real.sqrt_lt_sqrt (by positivity) hlam.1
  have hsq_lt : Real.sqrt lam < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt hlam_pos.le hlam.2
  set ε := min (Real.sqrt lam - Real.pi / 2) (Real.pi - Real.sqrt lam) / 4
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos (lt_min (sub_pos.mpr hsq_gt) (sub_pos.mpr hsq_lt)) (by norm_num)
  have hε_lt : ε < Real.pi / 4 := by
    have hle : ε ≤ (Real.pi - Real.sqrt lam) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hsq_gt, Real.pi_pos]
  have hε_ioo : ε ∈ Ioo (0 : ℝ) (Real.pi / 4) := ⟨hε_pos, hε_lt⟩
  have hpi_add_lt : Real.pi / 2 + 2 * ε < Real.sqrt lam := by
    have hle : ε ≤ (Real.sqrt lam - Real.pi / 2) / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hsq_gt]
  have hsq_lt_pi_sub : Real.sqrt lam < Real.pi - 2 * ε := by
    have hle : ε ≤ (Real.pi - Real.sqrt lam) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hsq_lt]
  obtain ⟨RStar, hRStar_pos, hmc⟩ :=
    exists_threshold_mountain_climbing_rescaledTimeMap hp hlam_pos hε_ioo
  obtain ⟨RProf, hRProf_pos, hprof⟩ :=
    exists_threshold_rescaledTimeProfile hp hlam_pos hε_ioo
  refine ⟨hε_ioo, ⟨max RStar RProf, lt_of_lt_of_le hRStar_pos (le_max_left _ _), fun R hR ↦ ?_⟩⟩
  have hR_mc : RStar < R := (le_max_left RStar RProf).trans_lt hR
  have hR_pr : RProf < R := (le_max_right RStar RProf).trans_lt hR
  have hR_pos : 0 < R := hRStar_pos.trans hR_mc
  obtain ⟨hθm, hθM, hθbar, hf_θm, hf_θbar, _, _, hf_θM,
    γ₁, γ₂, hc₁, hc₂, hγ₁0, hγ₂0, hγ₁1, hγ₂1, hγ_int, hγ_eq⟩ := hmc R hR_mc
  obtain ⟨_, _, _, ⟨_, _, _, hgt_φm⟩, _, _, _, _, _, _⟩ := hprof R hR_pr
  set θm := rescaledTimeMinAngle p lam R ε
  set φm := rescaledTimeMinVal p lam R ε
  set θM := rescaledTimeMaxAngle p lam R ε
  set θbar := rescaledTimeRightAngle p lam R ε
  -- Continuity of g(s) = γ₁(s) + γ₂(s) + φ(R, γ₁(s)) on [0, 1]
  have hmaps₁ : MapsTo γ₁ (Icc 0 1) (Icc 0 (Real.pi / 2)) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hγ₁0]; exact ⟨hθm.1, by linarith [hθm.2, hε_lt]⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [hγ₁1]; exact ⟨by linarith [hε_pos, hε_lt, hθM.1], (hθM.2.trans hθbar).le⟩
      · have hm := (hγ_int s ⟨hs0, hs1⟩).1
        exact ⟨hθm.1.trans hm.1.le, hm.2.trans (hθM.2.trans hθbar).le⟩
  let g : ℝ → ℝ := fun s ↦ γ₁ s + γ₂ s + rescaledTimeMap p lam R (γ₁ s)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hc₁.add hc₂).add ((continuousOn_rescaledTimeMap_theta hp hlam_pos hR_pos).comp hc₁ hmaps₁)
  -- Endpoint inequalities g(0) < √lam < g(1)
  have hg0_lt : g 0 < Real.sqrt lam := by
    dsimp [g]
    rw [hγ₁0, hγ₂0, hf_θm, ← hf_θbar]
    have hθbar_ico : θbar ∈ Ico (0 : ℝ) (Real.pi / 2) :=
      ⟨by linarith [hε_pos, hε_lt, hθM.1, hθM.2], hθbar⟩
    have hlt_pi := rescaledTimeMap_lt_pi_sub_two_mul hp hlam_pos hR_pos hθbar_ico
    linarith [hθm.2, hθM.1, hθM.2, hpi_add_lt]
  have hg1_gt : Real.sqrt lam < g 1 := by
    dsimp [g]
    rw [hγ₁1, hγ₂1, hf_θM]
    have hM_pos := rescaledTimeMax_pos hp hlam_pos hR_pos
    linarith [hθM.1, hsq_lt_pi_sub]
  obtain ⟨sHat, hsHat_icc, hsHat_eq⟩ := intermediate_value_Icc zero_le_one hg_cont
    ⟨hg0_lt.le, hg1_gt.le⟩
  have hsHat_ne0 : sHat ≠ 0 := by rintro rfl; linarith [hsHat_eq, hg0_lt]
  have hsHat_ne1 : sHat ≠ 1 := by rintro rfl; linarith [hsHat_eq, hg1_gt]
  have hsHat_ioo : sHat ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hsHat_icc.1 hsHat_ne0.symm, lt_of_le_of_ne hsHat_icc.2 hsHat_ne1⟩
  obtain ⟨hθ₀_mem, hθ₁_mem⟩ := hγ_int sHat hsHat_ioo
  set θ₀ := γ₁ sHat
  set θ₁ := γ₂ sHat
  have hθ₀_ioo : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨lt_of_le_of_lt hθm.1 hθ₀_mem.1, lt_of_le_of_lt hθ₀_mem.2 (hθM.2.trans hθbar)⟩
  have hθ₁_ioo : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [hε_pos, hε_lt, hθM.1, hθ₁_mem.1], hθ₁_mem.2.trans hθbar⟩
  have hθ₀_lt_θ₁ : θ₀ < θ₁ := hθ₀_mem.2.trans_lt hθ₁_mem.1
  let h : ℝ := 1 - rescaledTimeMap p lam R θ₀ / Real.sqrt lam
  have hφ₀_pos : 0 < rescaledTimeMap p lam R θ₀ :=
    rescaledTimeMap_pos hp hlam_pos hR_pos.le ⟨hθ₀_ioo.1.le, hθ₀_ioo.2⟩
  have h1_sub_mul : (1 - h) * Real.sqrt lam = rescaledTimeMap p lam R θ₀ := by
    dsimp [h]; field_simp [hsq_pos.ne']; ring
  have hh_mul : h * Real.sqrt lam = θ₀ + θ₁ := by
    have : θ₀ + θ₁ + rescaledTimeMap p lam R θ₀ = Real.sqrt lam := hsHat_eq
    linarith [h1_sub_mul]
  have hh_pos : 0 < h := by
    have : 0 < h * Real.sqrt lam := by linarith [hh_mul, hθ₀_ioo.1, hθ₁_ioo.1]
    exact (mul_pos_iff_of_pos_right hsq_pos).mp this
  have hh_lt1 : h < 1 := by
    dsimp [h]
    have : 0 < rescaledTimeMap p lam R θ₀ / Real.sqrt lam := div_pos hφ₀_pos hsq_pos
    linarith
  have hφ_eq_θ₁ : rescaledTimeMap p lam R θ₁ = (1 - h) * Real.sqrt lam :=
    (hγ_eq sHat hsHat_icc).symm.trans h1_sub_mul.symm
  have hφ_gt_m : φm < rescaledTimeMap p lam R θ₀ :=
    hgt_φm θ₀ ⟨hθ₀_mem.1, hθ₀_mem.2.trans_lt hθM.2⟩
  have hφ_le_M : rescaledTimeMap p lam R θ₀ ≤ rescaledTimeMax p lam R :=
    le_rescaledTimeMax hp hlam_pos hR_pos ⟨hθ₀_ioo.1.le, hθ₀_ioo.2.le⟩
  exact ⟨h, ⟨hh_pos, hh_lt1⟩, θ₀, hθ₀_ioo, θ₁, hθ₁_ioo, hθ₀_lt_θ₁, hh_mul.symm,
    h1_sub_mul.symm, hφ_eq_θ₁, rfl, ⟨h1_sub_mul ▸ hφ_gt_m, h1_sub_mul ▸ hφ_le_M⟩⟩

/-- Multiplicity of positive Moore–Nehari solutions for `lam ∈ (π² / 4, π²)`: for every `1 < p`
and `lam ∈ (π² / 4, π²)`, there exist `R_lam > 0` and a parameter family `hOfR : ℝ → ℝ` with
`lim_{R → +∞} hOfR(R) = 1` such that for every `R > R_lam`, `hOfR R ∈ (0, 1)` and the boundary
value problem at `(p, lam, hOfR R)` admits at least two distinct asymmetric positive solutions
`u₁, u₂ ∈ C([0, 1], ℝ)` (reflections of each other across `1 / 2`, each of supremum norm `R`
attained inside `((1 - hOfR R) / 2, (1 + hOfR R) / 2)`), together with the unique symmetric
positive solution `symmPosSol p lam (hOfR R)`, giving at least three pairwise distinct positive
solutions in `C([0, 1], ℝ)`. -/
theorem exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq {p lam : ℝ} (hp : 1 < p)
    (hlam : lam ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2)) :
    ∃ R_lam > 0, ∃ hOfR : ℝ → ℝ,
      Tendsto hOfR atTop (𝓝 1) ∧
      ∀ R > R_lam,
        hOfR R ∈ Ioo (0 : ℝ) 1 ∧
        ∃ u₁ u₂ : C(Icc (0 : ℝ) 1, ℝ),
          u₁ ≠ u₂ ∧
          u₁ ≠ symmPosSol p lam (hOfR R) ∧
          u₂ ≠ symmPosSol p lam (hOfR R) ∧
          IsPosMooreNehariSolC0 p lam (hOfR R) u₁ ∧
          IsPosMooreNehariSolC0 p lam (hOfR R) u₂ ∧
          IsSymmPosMooreNehariSolC0 p lam (hOfR R) (symmPosSol p lam (hOfR R)) ∧
          IsAsymmPosMooreNehariSol p lam (hOfR R)
            (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) ∧
          IsAsymmPosMooreNehariSol p lam (hOfR R)
            (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) ∧
          (∀ x : Icc (0 : ℝ) 1,
            u₂ x = u₁ ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩) ∧
          ‖u₁‖ = R ∧ ‖u₂‖ = R ∧
          (∃ xm₁ ∈ Ioo ((1 - hOfR R) / 2) ((1 + hOfR R) / 2),
            ∃ hxm₁ : xm₁ ∈ Icc (0 : ℝ) 1, u₁ ⟨xm₁, hxm₁⟩ = R) ∧
          (∃ xm₂ ∈ Ioo ((1 - hOfR R) / 2) ((1 + hOfR R) / 2),
            ∃ hxm₂ : xm₂ ∈ Icc (0 : ℝ) 1, u₂ ⟨xm₂, hxm₂⟩ = R) := by
  classical
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam.1
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  obtain ⟨_, R_lam, hR_lam_pos, hex⟩ :=
    exists_asymm_shooting_angles_of_mem_Ioo_quarter_pi_sq hp hlam
  let hOfR : ℝ → ℝ := fun R ↦ if hR : R_lam < R then (hex R hR).choose else 1
  refine ⟨R_lam, hR_lam_pos, hOfR, ?_, fun R hR ↦ ?_⟩
  · have hlim_lb : Tendsto (fun R : ℝ ↦ 1 - rescaledTimeMax p lam R / Real.sqrt lam)
        atTop (𝓝 1) := by
      have h0 := (tendsto_rescaledTimeMax_atTop hp hlam_pos).div_const (Real.sqrt lam)
      rw [zero_div] at h0
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop R_lam] with R hR
      have hspec := (hex R hR).choose_spec
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hle_M⟩ := hspec
      have hh_eq : hOfR R = (hex R hR).choose := dite_eq_left_of_eq_true (eq_true hR)
      rw [← hh_eq] at hle_M
      have hdiv : 1 - hOfR R ≤ rescaledTimeMax p lam R / Real.sqrt lam :=
        (le_div_iff₀ hsq_pos).mpr hle_M
      linarith
    · filter_upwards [eventually_gt_atTop R_lam] with R hR
      have hh_mem := (hex R hR).choose_spec.1
      have hh_eq : hOfR R = (hex R hR).choose := dite_eq_left_of_eq_true (eq_true hR)
      linarith [hh_mem.2, hh_eq]
  · have hh_eq : hOfR R = (hex R hR).choose := dite_eq_left_of_eq_true (eq_true hR)
    obtain ⟨hh_ioo, θ₀, hθ₀, θ₁, hθ₁, hlt_θ, hsum, hφ₀, hφ₁, _, _⟩ := (hex R hR).choose_spec
    rw [← hh_eq] at hh_ioo hsum hφ₀ hφ₁
    have hR_pos : 0 < R := hR_lam_pos.trans hR
    have hsum' : θ₁ + θ₀ = hOfR R * Real.sqrt lam := by linarith
    set u₁ := posCentralMaxSolC0 p lam (hOfR R) R θ₀ θ₁
    set u₂ := posCentralMaxSolC0 p lam (hOfR R) R θ₁ θ₀
    obtain ⟨hpos₁, hnorm₁, hxm₁_ioo, hxm₁_01, hu₁_xm⟩ :=
      posCentralMaxSolC0_properties hp hlam_pos hR_pos hh_ioo hθ₀ hθ₁ hsum hφ₀ hφ₁
    obtain ⟨hpos₂, hnorm₂, hxm₂_ioo, hxm₂_01, hu₂_xm⟩ :=
      posCentralMaxSolC0_properties hp hlam_pos hR_pos hh_ioo hθ₁ hθ₀ hsum' hφ₁ hφ₀
    obtain ⟨hasym₁_raw, hasym₂_raw, _, hu_ne⟩ :=
      isAsymmPosMooreNehariSol_posCentralMaxSol_of_ne hp hlam_pos hR_pos hh_ioo hθ₀ hθ₁
        hlt_θ.ne hsum hφ₀ hφ₁
    have heq₁ : EqOn (posCentralMaxSol p lam (hOfR R) R θ₀ θ₁)
        (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) (Icc 0 1) := fun x hx ↦ by
      dsimp only
      rw [Set.projIcc_of_mem zero_le_one hx]
      exact (posCentralMaxSolC0_apply_of_shooting hp hlam_pos hR_pos hh_ioo hθ₀ hθ₁
        hsum hφ₀ hφ₁ ⟨x, hx⟩).symm
    have heq₂ : EqOn (posCentralMaxSol p lam (hOfR R) R θ₁ θ₀)
        (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) (Icc 0 1) := fun x hx ↦ by
      dsimp only
      rw [Set.projIcc_of_mem zero_le_one hx]
      exact (posCentralMaxSolC0_apply_of_shooting hp hlam_pos hR_pos hh_ioo hθ₁ hθ₀
        hsum' hφ₁ hφ₀ ⟨x, hx⟩).symm
    have hasym₁ : IsAsymmPosMooreNehariSol p lam (hOfR R)
        (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) := by
      refine ⟨hpos₁, fun hsym ↦ hasym₁_raw.2 fun x hx ↦ ?_⟩
      have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [heq₁ h1x, heq₁ hx]
      exact hsym x hx
    have hasym₂ : IsAsymmPosMooreNehariSol p lam (hOfR R)
        (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) := by
      refine ⟨hpos₂, fun hsym ↦ hasym₂_raw.2 fun x hx ↦ ?_⟩
      have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [heq₂ h1x, heq₂ hx]
      exact hsym x hx
    have hsym_sol : IsSymmPosMooreNehariSolC0 p lam (hOfR R) (symmPosSol p lam (hOfR R)) :=
      isSymmPosMooreNehariSolC0_symmPosSol hp ⟨hh_ioo.1.le, hh_ioo.2⟩ hlam.2
    have hu₁_ne_sym : u₁ ≠ symmPosSol p lam (hOfR R) := fun heq ↦
      hasym₁.2 (heq ▸ hsym_sol.2)
    have hu₂_ne_sym : u₂ ≠ symmPosSol p lam (hOfR R) := fun heq ↦
      hasym₂.2 (heq ▸ hsym_sol.2)
    have href : ∀ x : Icc (0 : ℝ) 1,
        u₂ x = u₁ ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ := fun x ↦ by
      rw [posCentralMaxSolC0_apply_of_shooting hp hlam_pos hR_pos hh_ioo hθ₁ hθ₀ hsum' hφ₁ hφ₀,
        posCentralMaxSolC0_apply_of_shooting hp hlam_pos hR_pos hh_ioo hθ₀ hθ₁ hsum hφ₀ hφ₁]
      exact posCentralMaxSol_swap_angles hp hlam_pos hR_pos hh_ioo hθ₀ hθ₁ hsum hφ₀ hφ₁ x.1
    exact ⟨hh_ioo, u₁, u₂, hu_ne, hu₁_ne_sym, hu₂_ne_sym, hpos₁, hpos₂, hsym_sol,
      hasym₁, hasym₂, href, hnorm₁, hnorm₂,
      ⟨_, hxm₁_ioo, hxm₁_01, hu₁_xm⟩, ⟨_, hxm₂_ioo, hxm₂_01, hu₂_xm⟩⟩

/-- Concrete intended-domain non-vacuity witness at `p = 3` and `lam = 6 ∈ (π² / 4, π²)`: there
exist `R > 0`, `h ∈ (0, 1)`, and three pairwise distinct positive Moore–Nehari solutions in
`C([0, 1], ℝ)` (one symmetric and two asymmetric of norm `R`). -/
theorem exists_pos_multiplicity_witness :
    6 ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2) ∧
    ∃ R > 0, ∃ h ∈ Ioo (0 : ℝ) 1, ∃ u₁ u₂ u₃ : C(Icc (0 : ℝ) 1, ℝ),
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      IsPosMooreNehariSolC0 3 6 h u₁ ∧
      IsPosMooreNehariSolC0 3 6 h u₂ ∧
      IsSymmPosMooreNehariSolC0 3 6 h u₃ ∧
      ‖u₁‖ = R ∧ ‖u₂‖ = R := by
  have h6 : (6 : ℝ) ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2) :=
    ⟨by nlinarith [Real.pi_lt_four, Real.pi_gt_three],
      by nlinarith [Real.pi_gt_three]⟩
  obtain ⟨R_lam, hR_pos, hOfR, _, hmult⟩ :=
    exists_pos_multiplicity_of_mem_Ioo_quarter_pi_sq (p := 3) (lam := 6) (by norm_num) h6
  obtain ⟨hh, u₁, u₂, h12, h13, h23, hp1, hp2, hs3, _, _, _, hn1, hn2, _, _⟩ :=
    hmult (R_lam + 1) (lt_add_one R_lam)
  exact ⟨h6, R_lam + 1, by linarith, hOfR (R_lam + 1), hh, u₁, u₂,
    symmPosSol 3 6 (hOfR (R_lam + 1)), h12, h13, h23, hp1, hp2, hs3, hn1, hn2⟩

end Papers.arxiv_2505_00431
