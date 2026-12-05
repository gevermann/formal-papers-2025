module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.TemporalModulation
public import Papers.arxiv_2508_17421.AirySuperposition

/-!
# Temporally Modulated Third-Order Evolution PDE and Bidirectional `T^*` Covariance

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
action of the involutory temporal modulation transformation `T^*` (`dt^* = ρ(t)^{-2} dt`,
`x^* = x`, `u^* = ρ(t)^{-1} u`, `ρ^* = ρ^{-1}`) on the third-order nonlinear evolution equation
`u_t + u_{xxx} + λ (t + a)^μ u^{-4} u_x = 0` in Section 3 (`lines 292–296`,
Eq. `(21)`) of Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov
symmetry reduction: nonlinear superposition principle and reciprocal transformation applications*
(`arXiv:2508.17421v2`, `OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.partialX_temporalModulationField`,
  `Papers.arxiv_2508_17421.partialXX_temporalModulationField`,
  `Papers.arxiv_2508_17421.partialXXX_temporalModulationField`,
  `Papers.arxiv_2508_17421.partialT_temporalModulationField`,
  `Papers.arxiv_2508_17421.isSpatiallyC2At_temporalModulationField_iff`,
  `Papers.arxiv_2508_17421.isSpatiallyC3At_temporalModulationField_iff`,
  `Papers.arxiv_2508_17421.differentiableAt_time_temporalModulationField_iff`: spatial and
  temporal partial derivative and regularity equivalences for
  `Papers.arxiv_2508_17421.temporalModulationField`.
* `Papers.arxiv_2508_17421.temporallyModulatedPDE_temporalModulationField_eq`,
  `Papers.arxiv_2508_17421.deriv_temporallyModulatedFlux`: exact PDE operator scaling identity
  under `T^*` and spatial conservation-law flux identity.
* `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_iff_dualTemporalModulation`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_temporalModulationField_iff`: solution
  predicate for the temporally modulated third-order evolution equation, equivalent dual-modulation
  `ρ^*` formulation, and bidirectional `T^*` covariance theorem with
  `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`.
* `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_ermakovSimilarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_airySymmetryProfile`: inherited
  Ermakov–Airy symmetry reduction and exact Airy–Ermakov solvability for temporally modulated
  third-order evolution equations (`μ = -2`).

## Source correspondence

- `OCNMP__3_.tex`, Section 3 (`lines 292–296`, Eq. `(21)`):
  - Embedding of `\label{ec}` into temporally modulated third-order evolution equations inheriting
    classical Ermakov symmetry reduction:
    `Papers.arxiv_2508_17421.partialX_temporalModulationField`,
    `Papers.arxiv_2508_17421.partialXX_temporalModulationField`,
    `Papers.arxiv_2508_17421.partialXXX_temporalModulationField`,
    `Papers.arxiv_2508_17421.isSpatiallyC2At_temporalModulationField_iff`,
    `Papers.arxiv_2508_17421.isSpatiallyC3At_temporalModulationField_iff`,
    `Papers.arxiv_2508_17421.differentiableAt_time_temporalModulationField_iff`,
    `Papers.arxiv_2508_17421.partialT_temporalModulationField`,
    `Papers.arxiv_2508_17421.temporallyModulatedPDE_temporalModulationField_eq`,
    `Papers.arxiv_2508_17421.deriv_temporallyModulatedFlux`,
    `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_def`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_iff`,
    `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn.mono`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_const_one_id_iff`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_iff_dualTemporalModulation`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_temporalModulationField_iff`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_ermakovSimilarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_airySymmetryProfile`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped Topology

/-! ### Temporally Modulated Third-Order Evolution PDE and Bidirectional `T^*` Covariance -/

/-- First spatial partial derivative of `Papers.arxiv_2508_17421.temporalModulationField`. -/
theorem partialX_temporalModulationField (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    partialX (temporalModulationField ρ τInv u) xStar tStar =
      (ρ (τInv tStar))⁻¹ * partialX u xStar (τInv tStar) := by
  rw [partialX_apply, partialX_apply, temporalModulationField_def, deriv_const_mul_field]

/-- Second spatial partial derivative of `Papers.arxiv_2508_17421.temporalModulationField`. -/
theorem partialXX_temporalModulationField (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    partialXX (temporalModulationField ρ τInv u) xStar tStar =
      (ρ (τInv tStar))⁻¹ * partialXX u xStar (τInv tStar) := by
  have h1 : deriv (fun y ↦ temporalModulationField ρ τInv u y tStar) =
      fun y ↦ (ρ (τInv tStar))⁻¹ * deriv (fun y ↦ u y (τInv tStar)) y := by
    ext y
    rw [← partialX_apply, ← partialX_apply, partialX_temporalModulationField]
  rw [partialXX_apply, h1, deriv_const_mul_field, partialXX_apply]

/-- Third spatial partial derivative of `Papers.arxiv_2508_17421.temporalModulationField`. -/
theorem partialXXX_temporalModulationField (ρ τInv : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    partialXXX (temporalModulationField ρ τInv u) xStar tStar =
      (ρ (τInv tStar))⁻¹ * partialXXX u xStar (τInv tStar) := by
  have h2 : deriv (deriv (fun y ↦ temporalModulationField ρ τInv u y tStar)) =
      fun y ↦ (ρ (τInv tStar))⁻¹ * deriv (deriv (fun y ↦ u y (τInv tStar))) y := by
    ext y
    rw [← partialXX_apply, ← partialXX_apply, partialXX_temporalModulationField]
  rw [partialXXX_apply, h2, deriv_const_mul_field, partialXXX_apply]

/-- Spatial `C^2` regularity equivalence for `Papers.arxiv_2508_17421.temporalModulationField`
when `ρ (τInv tStar) ≠ 0`. -/
theorem isSpatiallyC2At_temporalModulationField_iff {ρ τInv : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {xStar tStar : ℝ} (hρ : ρ (τInv tStar) ≠ 0) :
    IsSpatiallyC2At (temporalModulationField ρ τInv u) xStar tStar ↔
      IsSpatiallyC2At u xStar (τInv tStar) := by
  have hc : (ρ (τInv tStar))⁻¹ ≠ 0 := inv_ne_zero hρ
  have h1 : deriv (fun y ↦ temporalModulationField ρ τInv u y tStar) =
      fun y ↦ (ρ (τInv tStar))⁻¹ * deriv (fun y ↦ u y (τInv tStar)) y := by
    ext y
    rw [← partialX_apply, ← partialX_apply, partialX_temporalModulationField]
  rw [isSpatiallyC2At_iff, isSpatiallyC2At_iff, h1,
    show (fun y ↦ temporalModulationField ρ τInv u y tStar) =
      fun y ↦ (ρ (τInv tStar))⁻¹ * u y (τInv tStar) from
        funext fun y ↦ temporalModulationField_apply ρ τInv u y tStar,
    diffAt_const_mul_iff hc, diffAt_const_mul_iff hc]

/-- Spatial `C^3` regularity equivalence for `Papers.arxiv_2508_17421.temporalModulationField`
when `ρ (τInv tStar) ≠ 0`. -/
theorem isSpatiallyC3At_temporalModulationField_iff {ρ τInv : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {xStar tStar : ℝ} (hρ : ρ (τInv tStar) ≠ 0) :
    IsSpatiallyC3At (temporalModulationField ρ τInv u) xStar tStar ↔
      IsSpatiallyC3At u xStar (τInv tStar) := by
  have hc : (ρ (τInv tStar))⁻¹ ≠ 0 := inv_ne_zero hρ
  have h2 : deriv (deriv (fun y ↦ temporalModulationField ρ τInv u y tStar)) =
      fun y ↦ (ρ (τInv tStar))⁻¹ * deriv (deriv (fun y ↦ u y (τInv tStar))) y := by
    ext y
    rw [← partialXX_apply, ← partialXX_apply, partialXX_temporalModulationField]
  rw [isSpatiallyC3At_iff, ← and_assoc, ← isSpatiallyC2At_iff,
    isSpatiallyC2At_temporalModulationField_iff hρ, isSpatiallyC2At_iff, isSpatiallyC3At_iff,
    h2, diffAt_const_mul_iff hc, and_assoc]

private lemma hasDerivAt_time_temporalModulationField {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    {u : ℝ → ℝ → ℝ} {xStar tStar : ℝ} (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar)
    (htStar : tStar ∈ TStar) (hρ : DifferentiableAt ℝ ρ (τInv tStar))
    (hu : DifferentiableAt ℝ (fun r ↦ u xStar r) (τInv tStar)) :
    HasDerivAt (fun s ↦ temporalModulationField ρ τInv u xStar s)
      (-deriv ρ (τInv tStar) * u xStar (τInv tStar) +
        ρ (τInv tStar) * partialT u xStar (τInv tStar)) tStar := by
  have hd_dual := hasDerivAt_dualTemporalModulation hmap htStar hρ
  have hd_u := hu.hasDerivAt.comp tStar (hmap.hasDerivAt_inv htStar)
  have hev : (fun s ↦ temporalModulationField ρ τInv u xStar s) =ᶠ[𝓝 tStar]
      dualTemporalModulation ρ τInv * ((fun r ↦ u xStar r) ∘ τInv) :=
    Eventually.of_forall fun s ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [dualTemporalModulation_apply, temporalModulationField_apply]
  refine ((hd_dual.mul hd_u).congr_of_eventuallyEq hev).congr_deriv ?_
  have hne : ρ (τInv tStar) ≠ 0 := (hmap.rho_pos (hmap.mapsTo_inv htStar)).ne'
  dsimp only [Function.comp_apply]
  rw [dualTemporalModulation_apply, partialT_apply]
  field_simp [hne]

/-- Temporal differentiability equivalence between
`Papers.arxiv_2508_17421.temporalModulationField ρ τInv u` at `tStar ∈ TStar` and `u` at
`τInv tStar` under `Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem differentiableAt_time_temporalModulationField_iff {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    {u : ℝ → ℝ → ℝ} {xStar tStar : ℝ} (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar)
    (htStar : tStar ∈ TStar) (hρ : DifferentiableAt ℝ ρ (τInv tStar)) :
    DifferentiableAt ℝ (fun s ↦ temporalModulationField ρ τInv u xStar s) tStar ↔
      DifferentiableAt ℝ (fun r ↦ u xStar r) (τInv tStar) := by
  refine ⟨fun hd ↦ ?_,
    fun hu ↦ (hasDerivAt_time_temporalModulationField hmap htStar hρ hu).differentiableAt⟩
  let t : ℝ := τInv tStar
  have ht : t ∈ T := hmap.mapsTo_inv htStar
  have hts : τ t = tStar := hmap.right_inv htStar
  have hev : (fun r ↦ u xStar r) =ᶠ[𝓝 t]
      fun r ↦ ρ r * temporalModulationField ρ τInv u xStar (τ r) := by
    filter_upwards [hmap.isOpen_source.mem_nhds ht] with r hr
    rw [temporalModulationField_apply, hmap.left_inv hr,
      mul_inv_cancel_left₀ (hmap.rho_pos hr).ne']
  have hd_comp : DifferentiableAt ℝ
      (fun r ↦ ρ r * temporalModulationField ρ τInv u xStar (τ r)) t :=
    hρ.mul ((hts ▸ hd).comp t (hmap.hasDerivAt ht).differentiableAt)
  exact hd_comp.congr_of_eventuallyEq hev

/-- Temporal partial derivative formula for
`Papers.arxiv_2508_17421.temporalModulationField`:
`u^*_{t^*}(x^*, t^*) = -ρ'(t) u(x^*, t) + ρ(t) u_t(x^*, t)` where `t = τInv tStar`. -/
theorem partialT_temporalModulationField {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    {u : ℝ → ℝ → ℝ} {xStar tStar : ℝ} (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar)
    (htStar : tStar ∈ TStar) (hρ : DifferentiableAt ℝ ρ (τInv tStar))
    (hu : DifferentiableAt ℝ (fun r ↦ u xStar r) (τInv tStar)) :
    partialT (temporalModulationField ρ τInv u) xStar tStar =
      -deriv ρ (τInv tStar) * u xStar (τInv tStar) +
        ρ (τInv tStar) * partialT u xStar (τInv tStar) := by
  rw [partialT_apply]
  exact (hasDerivAt_time_temporalModulationField hmap htStar hρ hu).deriv

/-- **Exact PDE operator scaling identity under `T^*`.** Along
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn` at `tStar ∈ TStar` (`t = τInv tStar`) where
`ρ` and `u` are differentiable in time, the temporally modulated evolution operator applied to
`u^* = temporalModulationField ρ τInv u` equals `ρ(t)` times the canonical evolution operator of
`\label{ec}` applied to `u`. -/
theorem temporallyModulatedPDE_temporalModulationField_eq {lam a mu : ℝ} {ρ τ τInv : ℝ → ℝ}
    {T TStar : Set ℝ} {u : ℝ → ℝ → ℝ} {xStar tStar : ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar) (htStar : tStar ∈ TStar)
    (hρ : DifferentiableAt ℝ ρ (τInv tStar))
    (hu_t : DifferentiableAt ℝ (fun r ↦ u xStar r) (τInv tStar)) :
    let uStar := temporalModulationField ρ τInv u
    let t := τInv tStar
    partialT uStar xStar tStar + ρ t * deriv ρ t * uStar xStar tStar +
        (ρ t) ^ 2 * partialXXX uStar xStar tStar +
        lam * (t + a) ^ mu * (ρ t) ^ (-2 : ℤ) * (uStar xStar tStar) ^ (-4 : ℤ) *
          partialX uStar xStar tStar =
      ρ t * (partialT u xStar t + partialXXX u xStar t +
        lam * (t + a) ^ mu * (u xStar t) ^ (-4 : ℤ) * partialX u xStar t) := by
  intro uStar t
  dsimp only [uStar, t]
  have hne : ρ (τInv tStar) ≠ 0 := (hmap.rho_pos (hmap.mapsTo_inv htStar)).ne'
  rw [partialT_temporalModulationField hmap htStar hρ hu_t,
    partialX_temporalModulationField, partialXXX_temporalModulationField,
    temporalModulationField_apply, mul_zpow, inv_zpow, ← zpow_neg, neg_neg,
    zpow_neg, zpow_ofNat, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
  field_simp [hne]; ring

/-- Spatial conservation-law derivative identity for the temporally modulated PDE:
`∂_{x^*} (ρ^2 u^*_{x^* x^*} - (λ / 3) (t + a)^μ ρ^{-2} (u^*)^{-3}) =
ρ^2 u^*_{x^* x^* x^*} + λ (t + a)^μ ρ^{-2} (u^*)^{-4} u^*_{x^*}`. -/
theorem deriv_temporallyModulatedFlux {lam a mu : ℝ} {ρ τInv : ℝ → ℝ} {uStar : ℝ → ℝ → ℝ}
    {xStar tStar : ℝ} (hne : uStar xStar tStar ≠ 0) (hc3 : IsSpatiallyC3At uStar xStar tStar) :
    deriv (fun y ↦ (ρ (τInv tStar)) ^ 2 * partialXX uStar y tStar -
        (lam / 3) * (τInv tStar + a) ^ mu * (ρ (τInv tStar)) ^ (-2 : ℤ) *
          (uStar y tStar) ^ (-3 : ℤ)) xStar =
      (ρ (τInv tStar)) ^ 2 * partialXXX uStar xStar tStar +
        lam * (τInv tStar + a) ^ mu * (ρ (τInv tStar)) ^ (-2 : ℤ) *
          (uStar xStar tStar) ^ (-4 : ℤ) * partialX uStar xStar tStar := by
  obtain ⟨hc3_1, _, hc3_22⟩ := isSpatiallyC3At_iff.mp hc3
  have h1 : HasDerivAt (fun y ↦ (ρ (τInv tStar)) ^ 2 * partialXX uStar y tStar)
      ((ρ (τInv tStar)) ^ 2 * partialXXX uStar xStar tStar) xStar := by
    simpa only [partialXX_apply, partialXXX_apply] using
      hc3_22.hasDerivAt.const_mul ((ρ (τInv tStar)) ^ 2)
  have h_u : HasDerivAt (fun y ↦ uStar y tStar) (partialX uStar xStar tStar) xStar := by
    rw [partialX_apply]
    exact hc3_1.hasDerivAt
  have hzpow : HasDerivAt ((fun z : ℝ ↦ z ^ (-3 : ℤ)) ∘ fun y ↦ uStar y tStar)
      (((-3 : ℤ) * (uStar xStar tStar) ^ (-3 - 1 : ℤ)) * partialX uStar xStar tStar) xStar :=
    (hasDerivAt_zpow (-3) (uStar xStar tStar) (Or.inl hne)).comp xStar h_u
  have h2 := hzpow.const_mul ((lam / 3) * (τInv tStar + a) ^ mu * (ρ (τInv tStar)) ^ (-2 : ℤ))
  refine (h1.sub h2).deriv.trans ?_
  rw [show (-3 - 1 : ℤ) = -4 by norm_num]; push_cast; ring

/-- Solution predicate on `DStar ⊆ ℝ × ℝ` for the temporally modulated third-order nonlinear
evolution equation
`u^*_{t^*} + ρ(t) ρ'(t) u^* + ρ(t)^2 u^*_{x^* x^* x^*} + λ (t + a)^μ ρ(t)^{-2} (u^*)^{-4} u^*_{x^*}
= 0` (`t = τInv t^*`) obtained from `\label{ec}` under `T^*`. -/
def IsTemporallyModulatedPDESolOn (lam a mu : ℝ) (ρ τInv : ℝ → ℝ)
    (uStar : ℝ → ℝ → ℝ) (DStar : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ DStar, 0 < τInv q.2 + a ∧ 0 < ρ (τInv q.2) ∧ DifferentiableAt ℝ ρ (τInv q.2) ∧
    uStar q.1 q.2 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ uStar q.1 s) q.2 ∧
    IsSpatiallyC3At uStar q.1 q.2 ∧
    partialT uStar q.1 q.2 + ρ (τInv q.2) * deriv ρ (τInv q.2) * uStar q.1 q.2 +
      (ρ (τInv q.2)) ^ 2 * partialXXX uStar q.1 q.2 +
      lam * (τInv q.2 + a) ^ mu * (ρ (τInv q.2)) ^ (-2 : ℤ) *
        (uStar q.1 q.2) ^ (-4 : ℤ) * partialX uStar q.1 q.2 = 0

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn`. -/
theorem isTemporallyModulatedPDESolOn_def (lam a mu : ℝ) (ρ τInv : ℝ → ℝ)
    (uStar : ℝ → ℝ → ℝ) (DStar : Set (ℝ × ℝ)) :
    IsTemporallyModulatedPDESolOn lam a mu ρ τInv uStar DStar =
      (∀ q ∈ DStar, 0 < τInv q.2 + a ∧ 0 < ρ (τInv q.2) ∧ DifferentiableAt ℝ ρ (τInv q.2) ∧
        uStar q.1 q.2 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ uStar q.1 s) q.2 ∧
        IsSpatiallyC3At uStar q.1 q.2 ∧
        partialT uStar q.1 q.2 + ρ (τInv q.2) * deriv ρ (τInv q.2) * uStar q.1 q.2 +
          (ρ (τInv q.2)) ^ 2 * partialXXX uStar q.1 q.2 +
          lam * (τInv q.2 + a) ^ mu * (ρ (τInv q.2)) ^ (-2 : ℤ) *
            (uStar q.1 q.2) ^ (-4 : ℤ) * partialX uStar q.1 q.2 = 0) := by rfl

@[grind =] theorem isTemporallyModulatedPDESolOn_iff {lam a mu : ℝ} {ρ τInv : ℝ → ℝ}
    {uStar : ℝ → ℝ → ℝ} {DStar : Set (ℝ × ℝ)} :
    IsTemporallyModulatedPDESolOn lam a mu ρ τInv uStar DStar ↔
      ∀ q ∈ DStar, 0 < τInv q.2 + a ∧ 0 < ρ (τInv q.2) ∧ DifferentiableAt ℝ ρ (τInv q.2) ∧
        uStar q.1 q.2 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ uStar q.1 s) q.2 ∧
        IsSpatiallyC3At uStar q.1 q.2 ∧
        partialT uStar q.1 q.2 + ρ (τInv q.2) * deriv ρ (τInv q.2) * uStar q.1 q.2 +
          (ρ (τInv q.2)) ^ 2 * partialXXX uStar q.1 q.2 +
          lam * (τInv q.2 + a) ^ mu * (ρ (τInv q.2)) ^ (-2 : ℤ) *
            (uStar q.1 q.2) ^ (-4 : ℤ) * partialX uStar q.1 q.2 = 0 := by rfl

/-- Subset monotonicity of `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn`. -/
theorem IsTemporallyModulatedPDESolOn.mono {lam a mu : ℝ} {ρ τInv : ℝ → ℝ}
    {uStar : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsTemporallyModulatedPDESolOn lam a mu ρ τInv uStar D₂) (hsub : D₁ ⊆ D₂) :
    IsTemporallyModulatedPDESolOn lam a mu ρ τInv uStar D₁ :=
  fun q hq ↦ h q (hsub hq)

/-- At unit modulation `ρ = 1` and `τInv = id`,
`Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn` reduces identically to
`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`. -/
theorem isTemporallyModulatedPDESolOn_const_one_id_iff {lam a mu : ℝ} {u : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    IsTemporallyModulatedPDESolOn lam a mu (fun _ ↦ 1) id u D ↔
      IsModulatedThirdOrderPDESolOn lam a mu u D := by
  rw [isTemporallyModulatedPDESolOn_iff, isModulatedThirdOrderPDESolOn_iff]
  refine forall₂_congr fun q _ ↦ ?_
  simp [deriv_const]

/-- **Dual-modulation (`ρ^*`) formulation of
`Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn`.** Under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn ρ τ τInv T TStar` on `DStar ⊆ ℝ × TStar`,
writing `ρStar = dualTemporalModulation ρ τInv` rewrites the PDE directly in `t^*`-coordinates as
`u^*_{t^*} - (ρ^*)⁻¹ (ρ^*)' u^* + (ρ^*)^{-2} u^*_{x^* x^* x^*} +
λ (τInv t^* + a)^μ (ρ^*)^2 (u^*)^{-4} u^*_{x^*} = 0`. -/
theorem isTemporallyModulatedPDESolOn_iff_dualTemporalModulation {lam a mu : ℝ}
    {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ} {uStar : ℝ → ℝ → ℝ} {DStar : Set (ℝ × ℝ)}
    (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar) (hDStar : ∀ q ∈ DStar, q.2 ∈ TStar) :
    let ρStar := dualTemporalModulation ρ τInv
    IsTemporallyModulatedPDESolOn lam a mu ρ τInv uStar DStar ↔
      ∀ q ∈ DStar, 0 < τInv q.2 + a ∧ 0 < ρStar q.2 ∧ DifferentiableAt ℝ ρStar q.2 ∧
        uStar q.1 q.2 ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ uStar q.1 s) q.2 ∧
        IsSpatiallyC3At uStar q.1 q.2 ∧
        partialT uStar q.1 q.2 - (ρStar q.2)⁻¹ * deriv ρStar q.2 * uStar q.1 q.2 +
          (ρStar q.2) ^ (-2 : ℤ) * partialXXX uStar q.1 q.2 +
          lam * (τInv q.2 + a) ^ mu * (ρStar q.2) ^ 2 *
            (uStar q.1 q.2) ^ (-4 : ℤ) * partialX uStar q.1 q.2 = 0 := by
  intro ρStar
  rw [isTemporallyModulatedPDESolOn_iff]
  refine forall₂_congr fun q hq ↦ ?_
  have htStar : q.2 ∈ TStar := hDStar q hq
  have hpos_ρ : 0 < ρ (τInv q.2) := hmap.rho_pos (hmap.mapsTo_inv htStar)
  have hpos_ρStar : 0 < ρStar q.2 := dualTemporalModulation_pos hmap htStar
  have hdiff_iff := (differentiableAt_dualTemporalModulation_iff hmap htStar).symm
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨_, hρ_diff, hne, hut, hc3, hpde⟩
    refine ⟨hpos_ρStar, hdiff_iff.mp hρ_diff, hne, hut, hc3, ?_⟩
    have hd_ρStar := deriv_dualTemporalModulation hmap htStar hρ_diff
    have hval : ρStar q.2 = (ρ (τInv q.2))⁻¹ := dualTemporalModulation_apply ρ τInv q.2
    rw [hd_ρStar, hval, inv_inv, inv_zpow, ← zpow_neg, neg_neg, zpow_ofNat, inv_pow]
    rw [zpow_neg, zpow_ofNat] at hpde
    linear_combination hpde
  · rintro ⟨_, hρStar_diff, hne, hut, hc3, hpde⟩
    have hρ_diff : DifferentiableAt ℝ ρ (τInv q.2) := hdiff_iff.mpr hρStar_diff
    refine ⟨hpos_ρ, hρ_diff, hne, hut, hc3, ?_⟩
    have hd_ρStar := deriv_dualTemporalModulation hmap htStar hρ_diff
    have hval : ρStar q.2 = (ρ (τInv q.2))⁻¹ := dualTemporalModulation_apply ρ τInv q.2
    rw [hd_ρStar, hval, inv_inv, inv_zpow, ← zpow_neg, neg_neg, zpow_ofNat, inv_pow] at hpde
    rw [zpow_neg, zpow_ofNat]
    linear_combination hpde

/-- **Bidirectional `T^*` covariance theorem for the third-order nonlinear evolution PDE.** Under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn ρ τ τInv T TStar` with `ρ` differentiable on
`T` and `D ⊆ ℝ × T`, the transformed field
`Papers.arxiv_2508_17421.temporalModulationField ρ τInv u` solves
`Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn` on
`Papers.arxiv_2508_17421.temporalModulationDomain τInv TStar D` if and only if `u` solves
`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn` on `D`. -/
theorem isTemporallyModulatedPDESolOn_temporalModulationField_iff {lam a mu : ℝ}
    {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ} {u : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar)
    (hρ_diff : ∀ t ∈ T, DifferentiableAt ℝ ρ t) (hDT : ∀ p ∈ D, p.2 ∈ T) :
    IsTemporallyModulatedPDESolOn lam a mu ρ τInv
        (temporalModulationField ρ τInv u) (temporalModulationDomain τInv TStar D) ↔
      IsModulatedThirdOrderPDESolOn lam a mu u D := by
  rw [isTemporallyModulatedPDESolOn_iff, isModulatedThirdOrderPDESolOn_iff]
  constructor
  · intro hmod p hp
    have ht : p.2 ∈ T := hDT p hp
    have htStar : τ p.2 ∈ TStar := hmap.mapsTo ht
    have hleft : τInv (τ p.2) = p.2 := hmap.left_inv ht
    have hq_mem : (p.1, τ p.2) ∈ temporalModulationDomain τInv TStar D :=
      mem_temporalModulationDomain_iff.mpr ⟨htStar, by dsimp only; rwa [hleft]⟩
    obtain ⟨hta, hpos_ρ, hρ_d, hne_star, hut_star, hc3_star, hpde_star⟩ := hmod (p.1, τ p.2) hq_mem
    dsimp only at hta hpos_ρ hρ_d hne_star hut_star hc3_star hpde_star
    have hut : DifferentiableAt ℝ (fun r ↦ u p.1 r) (τInv (τ p.2)) :=
      (differentiableAt_time_temporalModulationField_iff hmap htStar hρ_d).mp hut_star
    have hc3 : IsSpatiallyC3At u p.1 (τInv (τ p.2)) :=
      (isSpatiallyC3At_temporalModulationField_iff hpos_ρ.ne').mp hc3_star
    have hne : u p.1 (τInv (τ p.2)) ≠ 0 := by
      rw [temporalModulationField_apply, mul_ne_zero_iff_left (inv_ne_zero hpos_ρ.ne')] at hne_star
      exact hne_star
    rw [temporallyModulatedPDE_temporalModulationField_eq hmap htStar hρ_d hut] at hpde_star
    have hpde := (mul_eq_zero.mp hpde_star).resolve_left hpos_ρ.ne'
    rw [hleft] at hta hne hut hc3 hpde
    exact ⟨hta, hne, hut, hc3, hpde⟩
  · intro hpde q hq
    obtain ⟨htStar, hp_mem⟩ := mem_temporalModulationDomain_iff.mp hq
    have ht : τInv q.2 ∈ T := hmap.mapsTo_inv htStar
    have hpos_ρ : 0 < ρ (τInv q.2) := hmap.rho_pos ht
    have hρ_d : DifferentiableAt ℝ ρ (τInv q.2) := hρ_diff (τInv q.2) ht
    obtain ⟨hta, hne, hut, hc3, hpde_u⟩ := hpde (q.1, τInv q.2) hp_mem
    dsimp only at hta hne hut hc3 hpde_u
    have hne_star : temporalModulationField ρ τInv u q.1 q.2 ≠ 0 := by
      rw [temporalModulationField_apply]
      exact mul_ne_zero (inv_ne_zero hpos_ρ.ne') hne
    refine ⟨hta, hpos_ρ, hρ_d, hne_star,
      (differentiableAt_time_temporalModulationField_iff hmap htStar hρ_d).mpr hut,
      (isSpatiallyC3At_temporalModulationField_iff hpos_ρ.ne').mpr hc3, ?_⟩
    rw [temporallyModulatedPDE_temporalModulationField_eq hmap htStar hρ_d hut, hpde_u, mul_zero]

/-- **Inherited Ermakov symmetry reduction for temporally modulated third-order evolution PDEs.**
Under a global `Papers.arxiv_2508_17421.IsTemporalModulationMap ρ τ τInv` with differentiable
`ρ`, the modulated similarity field
`temporalModulationField ρ τInv (ermakovSimilarityAnsatz a Ψ)` solves
`Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv` on
`{(x^*, t^*) | 0 < τInv t^* + a ∧ ermakovSimilarityVar a x^* (τInv t^*) ∈ I}` if and only if `Ψ`
solves `Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn lam Ψ I`. -/
theorem isTemporallyModulatedPDESolOn_ermakovSimilarityAnsatz_iff {lam a : ℝ}
    {ρ τ τInv Ψ : ℝ → ℝ} {I : Set ℝ}
    (hmap : IsTemporalModulationMap ρ τ τInv) (hρ_diff : Differentiable ℝ ρ) :
    IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv
        (temporalModulationField ρ τInv (ermakovSimilarityAnsatz a Ψ))
        {q : ℝ × ℝ | 0 < τInv q.2 + a ∧ ermakovSimilarityVar a q.1 (τInv q.2) ∈ I} ↔
      IsReducedThirdOrderODESolOn lam Ψ I := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 + a ∧ ermakovSimilarityVar a p.1 p.2 ∈ I}
  have hdom : {q : ℝ × ℝ | 0 < τInv q.2 + a ∧ ermakovSimilarityVar a q.1 (τInv q.2) ∈ I} =
      temporalModulationDomain τInv Set.univ D := by
    ext q; simp [D, mem_temporalModulationDomain_iff]
  rw [hdom, isTemporallyModulatedPDESolOn_temporalModulationField_iff
    (isTemporalModulationMapOn_univ.mpr hmap) (fun t _ ↦ hρ_diff t) (fun _ _ ↦ mem_univ _),
    isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_iff]

/-- **Airy–Ermakov exact solution of temporally modulated third-order evolution equations.** For any
global `Papers.arxiv_2508_17421.IsTemporalModulationMap ρ τ τInv` with differentiable `ρ`,
`0 < c₁`, `0 < c₁ * c₃ - c₂ ^ 2`, and Pinney determinant
`c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (airyErmakovScale / π)^2`, the temporally modulated
Airy similarity field solves `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn` on
`0 < τInv t^* + a`. -/
theorem isTemporallyModulatedPDESolOn_airySymmetryProfile {lam a c₁ c₂ c₃ : ℝ}
    {ρ τ τInv : ℝ → ℝ} (hmap : IsTemporalModulationMap ρ τ τInv) (hρ_diff : Differentiable ℝ ρ)
    (hc₁ : 0 < c₁) (hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2)
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv
      (temporalModulationField ρ τInv
        (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)))
      {q : ℝ × ℝ | 0 < τInv q.2 + a} := by
  have hdom : {q : ℝ × ℝ | 0 < τInv q.2 + a} =
      {q : ℝ × ℝ | 0 < τInv q.2 + a ∧
        ermakovSimilarityVar a q.1 (τInv q.2) ∈ (Set.univ : Set ℝ)} := by ext q; simp
  rw [hdom, isTemporallyModulatedPDESolOn_ermakovSimilarityAnsatz_iff hmap hρ_diff,
    isReducedThirdOrderODESolOn_univ]
  exact isReducedThirdOrderODESol_airySymmetryProfile hc₁ hdet_pos hdet

end Papers.arxiv_2508_17421
