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

public import Papers.arxiv_2508_17421.TemporalModulationPDE
public import Papers.arxiv_2508_17421.MovingBoundarySolvability

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Temporally Modulated Stefan Moving Boundary Problems and Smooth Airy–Ermakov Witness

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
action of the involutory temporal modulation transformation `T^*` (`dt^* = ρ(t)^{-2} dt`,
`x^* = x`, `u^* = ρ(t)^{-1} u`, `S^*(t^*) = S(t)`) on the Stefan-type moving boundary problem in
Section 3 (`lines 292–296`, Eq. `(21)`) of Colin Rogers and Adriana C. Briozzo, *Moving boundary
problems with Ermakov symmetry reduction: nonlinear superposition principle and reciprocal
transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`), together with an explicit non-constant
globally `C^∞` cubic-time modulation and Airy–Ermakov solution witness.

## Main declarations

* `Papers.arxiv_2508_17421.temporalModulationBoundary`,
  `Papers.arxiv_2508_17421.temporalModulationBoundary_involutive_on`,
  `Papers.arxiv_2508_17421.temporalModulationBoundary_involutive`,
  `Papers.arxiv_2508_17421.stefanInteriorDomain_temporalModulationBoundary_eq`,
  `Papers.arxiv_2508_17421.differentiableAt_temporalModulationBoundary_iff`,
  `Papers.arxiv_2508_17421.deriv_temporalModulationBoundary`,
  `Papers.arxiv_2508_17421.spatialFlux_temporalModulationField`: moving-interface
  transformation `S^*(t^*) = S(τInv t^*)`, involutory laws, interior-domain identification,
  interface-speed scaling, and boundary spatial-flux scaling under `T^*`.
* `Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_const_one_id_iff`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_iff_dualTemporalModulation`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff`,
  `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff_of_map`,
  `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isTemporallyModulatedStefanSol`:
  temporally modulated Stefan moving boundary solution predicate, dual-modulation `ρ^*`
  formulation, bidirectional `T^*` equivalence with
  `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`, and inherited Airy–Ermakov solvability.
* `Papers.arxiv_2508_17421.cubicTimeModulation`,
  `Papers.arxiv_2508_17421.cubicModulatedTime`,
  `Papers.arxiv_2508_17421.cubicModulatedTimeEquiv`,
  `Papers.arxiv_2508_17421.cubicModulatedTimeInv`,
  `Papers.arxiv_2508_17421.isTemporalModulationMap_cubicTimeModulation`,
  `Papers.arxiv_2508_17421.contDiff_cubicModulatedTimeInv`,
  `Papers.arxiv_2508_17421.exists_temporallyModulatedStefanSol_cubic_airy_witness`: explicit
  non-constant `C^∞` modulation `ρ(t) = (1 + t^2)^{-1/2}` integrating to `τ(t) = t + t^3 / 3`
  and concrete smooth positive Airy–Ermakov witness for temporally modulated Stefan problems.

## Source correspondence

- `OCNMP__3_.tex`, Section 3 (`lines 292–296`, Eq. `(21)`):
  - Temporally modulated Stefan-type moving boundary problem and inherited Ermakov–Airy
    solvability under `T^*`:
    `Papers.arxiv_2508_17421.temporalModulationBoundary`,
    `Papers.arxiv_2508_17421.temporalModulationBoundary_involutive_on`,
    `Papers.arxiv_2508_17421.temporalModulationBoundary_involutive`,
    `Papers.arxiv_2508_17421.stefanInteriorDomain_temporalModulationBoundary_eq`,
    `Papers.arxiv_2508_17421.differentiableAt_temporalModulationBoundary_iff`,
    `Papers.arxiv_2508_17421.deriv_temporalModulationBoundary`,
    `Papers.arxiv_2508_17421.spatialFlux_temporalModulationField`,
    `Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_const_one_id_iff`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_iff_dualTemporalModulation`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff`,
    `Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff_of_map`,
    `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isTemporallyModulatedStefanSol`,
    `Papers.arxiv_2508_17421.cubicTimeModulation`,
    `Papers.arxiv_2508_17421.cubicModulatedTime`,
    `Papers.arxiv_2508_17421.cubicModulatedTimeEquiv`,
    `Papers.arxiv_2508_17421.cubicModulatedTimeInv`,
    `Papers.arxiv_2508_17421.isTemporalModulationMap_cubicTimeModulation`,
    `Papers.arxiv_2508_17421.contDiff_cubicModulatedTimeInv`,
    `Papers.arxiv_2508_17421.exists_temporallyModulatedStefanSol_cubic_airy_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Moving Boundary Transformation and Temporally Modulated Stefan Equivalence -/

/-- Transformed moving boundary interface `S^*(t^*) = S(τInv t^*)` under the temporal modulation
transformation `T^*` (`x^* = x`, `t = τInv t^*`). -/
def temporalModulationBoundary (τInv S : ℝ → ℝ) (tStar : ℝ) : ℝ := S (τInv tStar)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.temporalModulationBoundary`. -/
theorem temporalModulationBoundary_def (τInv S : ℝ → ℝ) :
    temporalModulationBoundary τInv S = fun tStar ↦ S (τInv tStar) := by rfl

@[simp, grind =] theorem temporalModulationBoundary_apply (τInv S : ℝ → ℝ) (tStar : ℝ) :
    temporalModulationBoundary τInv S tStar = S (τInv tStar) := by rfl

/-- Pointwise involutory law `(S^*)^* = S` on `T` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem temporalModulationBoundary_involutive_on {ρ τ τInv : ℝ → ℝ} {T TStar : Set ℝ}
    (h : IsTemporalModulationMapOn ρ τ τInv T TStar) (S : ℝ → ℝ) {t : ℝ} (ht : t ∈ T) :
    temporalModulationBoundary τ (temporalModulationBoundary τInv S) t = S t := by
  rw [temporalModulationBoundary_apply, temporalModulationBoundary_apply, h.left_inv ht]

/-- Global involutory law `(S^*)^* = S` under
`Papers.arxiv_2508_17421.IsTemporalModulationMap`. -/
theorem temporalModulationBoundary_involutive {ρ τ τInv : ℝ → ℝ}
    (h : IsTemporalModulationMap ρ τ τInv) (S : ℝ → ℝ) :
    temporalModulationBoundary τ (temporalModulationBoundary τInv S) = S := by
  ext t
  exact temporalModulationBoundary_involutive_on
    (isTemporalModulationMapOn_univ.mpr h) S (mem_univ t)

/-- Identifies `Papers.arxiv_2508_17421.stefanInteriorDomain (temporalModulationBoundary τInv S)`
with `Papers.arxiv_2508_17421.temporalModulationDomain τInv (Set.Ioi 0) (stefanInteriorDomain S)`
when `(τ, τInv)` maps `(0, ∞)` onto `(0, ∞)`. -/
theorem stefanInteriorDomain_temporalModulationBoundary_eq {ρ τ τInv S : ℝ → ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv (Set.Ioi 0) (Set.Ioi 0)) :
    stefanInteriorDomain (temporalModulationBoundary τInv S) =
      temporalModulationDomain τInv (Set.Ioi 0) (stefanInteriorDomain S) := by
  ext ⟨xStar, tStar⟩
  rw [mem_stefanInteriorDomain_iff, mem_temporalModulationDomain_iff,
    mem_stefanInteriorDomain_iff, temporalModulationBoundary_apply]
  exact ⟨fun ⟨htStar, hx0, hxS⟩ ↦ ⟨htStar, hmap.mapsTo_inv htStar, hx0, hxS⟩,
    fun ⟨htStar, _, hx0, hxS⟩ ↦ ⟨htStar, hx0, hxS⟩⟩

/-- Differentiability equivalence between
`Papers.arxiv_2508_17421.temporalModulationBoundary τInv S` at `tStar ∈ TStar` and `S` at
`τInv tStar` under `Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem differentiableAt_temporalModulationBoundary_iff {ρ τ τInv S : ℝ → ℝ} {T TStar : Set ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar) :
    DifferentiableAt ℝ (temporalModulationBoundary τInv S) tStar ↔
      DifferentiableAt ℝ S (τInv tStar) := by
  refine ⟨fun hd ↦ ?_,
    fun hS ↦ hS.comp tStar (hmap.hasDerivAt_inv htStar).differentiableAt⟩
  let t : ℝ := τInv tStar
  have ht : t ∈ T := hmap.mapsTo_inv htStar
  have hts : τ t = tStar := hmap.right_inv htStar
  have hev : S =ᶠ[𝓝 t] fun r ↦ temporalModulationBoundary τInv S (τ r) := by
    filter_upwards [hmap.isOpen_source.mem_nhds ht] with r hr
    rw [temporalModulationBoundary_apply, hmap.left_inv hr]
  exact ((hts ▸ hd).comp t (hmap.hasDerivAt ht).differentiableAt).congr_of_eventuallyEq hev

/-- Interface speed transformation `dS^*/dt^*(t^*) = ρ(τInv t^*)^2 S'(τInv t^*)` under
`Papers.arxiv_2508_17421.IsTemporalModulationMapOn`. -/
theorem deriv_temporalModulationBoundary {ρ τ τInv S : ℝ → ℝ} {T TStar : Set ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv T TStar) {tStar : ℝ} (htStar : tStar ∈ TStar)
    (hS : DifferentiableAt ℝ S (τInv tStar)) :
    deriv (temporalModulationBoundary τInv S) tStar =
      (ρ (τInv tStar)) ^ 2 * deriv S (τInv tStar) := by
  rw [temporalModulationBoundary_def]
  exact (hS.hasDerivAt.comp tStar (hmap.hasDerivAt_inv htStar)).deriv.trans (mul_comm _ _)

/-- **Boundary spatial-flux scaling identity under `T^*`.** Whenever `ρ (τInv tStar) ≠ 0`, the
modulated Stefan boundary flux of `uStar = temporalModulationField ρ τInv u` at `(x, tStar)` equals
`(ρ (τInv tStar))⁻¹` times the canonical Stefan boundary flux of `u` at `(x, τInv tStar)`. -/
theorem spatialFlux_temporalModulationField {lam a : ℝ} {ρ τInv : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x tStar : ℝ} (hρ : ρ (τInv tStar) ≠ 0) :
    partialXX (temporalModulationField ρ τInv u) x tStar -
        (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
          (temporalModulationField ρ τInv u x tStar) ^ (-3 : ℤ) =
      (ρ (τInv tStar))⁻¹ *
        (partialXX u x (τInv tStar) -
          (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (u x (τInv tStar)) ^ (-3 : ℤ)) := by
  rw [partialXX_temporalModulationField, temporalModulationField_apply, mul_zpow, inv_zpow,
    ← zpow_neg, neg_neg, zpow_neg, zpow_ofNat, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
  field_simp [hρ]

/-- Classical solution predicate for the temporally modulated Stefan-type moving boundary problem
obtained by applying `T^*` (`dt^* = ρ(t)^{-2} dt`, `x^* = x`, `u^* = ρ(t)^{-1} u`) to
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`:
* `0 < a` and initial interface location `S^*(0) = S_0`;
* for `t^* > 0`: `0 < τInv t^*`, `0 < ρ (τInv t^*)`, `0 < S^*(t^*)`, and `S^*` differentiable at
  `t^*`;
* temporally modulated evolution PDE
  `Papers.arxiv_2508_17421.IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv uStar` on
  `0 < x^* < S^*(t^*)`, `t^* > 0`;
* Moving-interface Stefan flux condition
  `u^*_{x^* x^*}(S^*(t^*), t^*) - (λ / 3) (t + a)^{-2} ρ(t)^{-4} u^*(S^*(t^*), t^*)^{-3} =
  L_m ρ(t)^{-3} S^*(t^*)^i (S^*)'(t^*)` (`t = τInv t^*`) for `t^* > 0`;
* Moving-interface Dirichlet condition `u^*(S^*(t^*), t^*) = P_m ρ(t)^{-1} S^*(t^*)^j` for
  `t^* > 0`;
* Fixed-boundary flux condition
  `u^*_{x^* x^*}(0, t^*) - (λ / 3) (t + a)^{-2} ρ(t)^{-4} u^*(0, t^*)^{-3} =
  H_0 ρ(t)^{-1} (t + a)^k` at `x^* = 0` for `t^* > 0`. -/
def IsTemporallyModulatedStefanSol (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (ρ τInv SStar : ℝ → ℝ) (uStar : ℝ → ℝ → ℝ) : Prop :=
  0 < a ∧ SStar 0 = S0 ∧
  (∀ tStar > 0, 0 < τInv tStar ∧ 0 < ρ (τInv tStar) ∧ 0 < SStar tStar ∧
    DifferentiableAt ℝ SStar tStar) ∧
  IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv uStar (stefanInteriorDomain SStar) ∧
  (∀ tStar > 0, uStar (SStar tStar) tStar ≠ 0 ∧ IsSpatiallyC2At uStar (SStar tStar) tStar ∧
    partialXX uStar (SStar tStar) tStar -
        (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
          (uStar (SStar tStar) tStar) ^ (-3 : ℤ) =
      Lm * (ρ (τInv tStar)) ^ (-3 : ℤ) * (SStar tStar) ^ iExp * deriv SStar tStar) ∧
  (∀ tStar > 0, uStar (SStar tStar) tStar = Pm * (ρ (τInv tStar))⁻¹ * (SStar tStar) ^ jExp) ∧
  (∀ tStar > 0, uStar 0 tStar ≠ 0 ∧ IsSpatiallyC2At uStar 0 tStar ∧
    partialXX uStar 0 tStar -
        (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
          (uStar 0 tStar) ^ (-3 : ℤ) =
      H0 * (ρ (τInv tStar))⁻¹ * (τInv tStar + a) ^ kExp)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`. -/
theorem isTemporallyModulatedStefanSol_def (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (ρ τInv SStar : ℝ → ℝ) (uStar : ℝ → ℝ → ℝ) :
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 ρ τInv SStar uStar =
      (0 < a ∧ SStar 0 = S0 ∧
        (∀ tStar > 0, 0 < τInv tStar ∧ 0 < ρ (τInv tStar) ∧ 0 < SStar tStar ∧
          DifferentiableAt ℝ SStar tStar) ∧
        IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv uStar (stefanInteriorDomain SStar) ∧
        (∀ tStar > 0, uStar (SStar tStar) tStar ≠ 0 ∧ IsSpatiallyC2At uStar (SStar tStar) tStar ∧
          partialXX uStar (SStar tStar) tStar -
              (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
                (uStar (SStar tStar) tStar) ^ (-3 : ℤ) =
            Lm * (ρ (τInv tStar)) ^ (-3 : ℤ) * (SStar tStar) ^ iExp * deriv SStar tStar) ∧
        (∀ tStar > 0, uStar (SStar tStar) tStar = Pm * (ρ (τInv tStar))⁻¹ * (SStar tStar) ^ jExp) ∧
        (∀ tStar > 0, uStar 0 tStar ≠ 0 ∧ IsSpatiallyC2At uStar 0 tStar ∧
          partialXX uStar 0 tStar -
              (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
                (uStar 0 tStar) ^ (-3 : ℤ) =
            H0 * (ρ (τInv tStar))⁻¹ * (τInv tStar + a) ^ kExp)) := by rfl

@[grind =] theorem isTemporallyModulatedStefanSol_iff
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {ρ τInv SStar : ℝ → ℝ} {uStar : ℝ → ℝ → ℝ} :
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 ρ τInv SStar uStar ↔
      0 < a ∧ SStar 0 = S0 ∧
      (∀ tStar > 0, 0 < τInv tStar ∧ 0 < ρ (τInv tStar) ∧ 0 < SStar tStar ∧
        DifferentiableAt ℝ SStar tStar) ∧
      IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv uStar (stefanInteriorDomain SStar) ∧
      (∀ tStar > 0, uStar (SStar tStar) tStar ≠ 0 ∧ IsSpatiallyC2At uStar (SStar tStar) tStar ∧
        partialXX uStar (SStar tStar) tStar -
            (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
              (uStar (SStar tStar) tStar) ^ (-3 : ℤ) =
          Lm * (ρ (τInv tStar)) ^ (-3 : ℤ) * (SStar tStar) ^ iExp * deriv SStar tStar) ∧
      (∀ tStar > 0, uStar (SStar tStar) tStar = Pm * (ρ (τInv tStar))⁻¹ * (SStar tStar) ^ jExp) ∧
      (∀ tStar > 0, uStar 0 tStar ≠ 0 ∧ IsSpatiallyC2At uStar 0 tStar ∧
        partialXX uStar 0 tStar -
            (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρ (τInv tStar)) ^ (-4 : ℤ) *
              (uStar 0 tStar) ^ (-3 : ℤ) =
          H0 * (ρ (τInv tStar))⁻¹ * (τInv tStar + a) ^ kExp) := by rfl

/-- At unit modulation `ρ = 1` and `τInv = id`,
`Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol` reduces identically to
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem isTemporallyModulatedStefanSol_const_one_id_iff
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {S : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 (fun _ ↦ 1) id S u ↔
      IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u := by
  rw [isTemporallyModulatedStefanSol_iff, isTemporallyModulatedPDESolOn_const_one_id_iff,
    isStefanMovingBoundarySol_iff]
  simp only [id_eq, one_zpow, inv_one, mul_one, zero_lt_one, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun _ ↦ ⟨fun h ht ↦ (h ht).2, fun h ht ↦ ⟨ht, h ht⟩⟩

/-- **Dual-modulation (`ρ^*`) formulation of
`Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`.** Rewrites all boundary conditions
directly in terms of `ρStar tStar = dualTemporalModulation ρ τInv tStar`, turning negative `zpow`
factors of `ρ` into positive polynomial powers `(ρStar tStar) ^ 4`, `(ρStar tStar) ^ 3`, and
`ρStar tStar`. -/
theorem isTemporallyModulatedStefanSol_iff_dualTemporalModulation
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {ρ τInv SStar : ℝ → ℝ} {uStar : ℝ → ℝ → ℝ} :
    let ρStar := dualTemporalModulation ρ τInv
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 ρ τInv SStar uStar ↔
      0 < a ∧ SStar 0 = S0 ∧
      (∀ tStar > 0, 0 < τInv tStar ∧ 0 < ρStar tStar ∧ 0 < SStar tStar ∧
        DifferentiableAt ℝ SStar tStar) ∧
      IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv uStar (stefanInteriorDomain SStar) ∧
      (∀ tStar > 0, uStar (SStar tStar) tStar ≠ 0 ∧ IsSpatiallyC2At uStar (SStar tStar) tStar ∧
        partialXX uStar (SStar tStar) tStar -
            (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρStar tStar) ^ 4 *
              (uStar (SStar tStar) tStar) ^ (-3 : ℤ) =
          Lm * (ρStar tStar) ^ 3 * (SStar tStar) ^ iExp * deriv SStar tStar) ∧
      (∀ tStar > 0, uStar (SStar tStar) tStar = Pm * ρStar tStar * (SStar tStar) ^ jExp) ∧
      (∀ tStar > 0, uStar 0 tStar ≠ 0 ∧ IsSpatiallyC2At uStar 0 tStar ∧
        partialXX uStar 0 tStar -
            (lam / 3) * (τInv tStar + a) ^ (-2 : ℝ) * (ρStar tStar) ^ 4 *
              (uStar 0 tStar) ^ (-3 : ℤ) =
          H0 * ρStar tStar * (τInv tStar + a) ^ kExp) := by
  intro ρStar
  have hp4 : ∀ tStar : ℝ, (ρ (τInv tStar)) ^ (-4 : ℤ) = (ρStar tStar) ^ 4 := fun tStar ↦ by
    dsimp only [ρStar]; rw [dualTemporalModulation_apply, inv_pow, zpow_neg, zpow_ofNat]
  have hp3 : ∀ tStar : ℝ, (ρ (τInv tStar)) ^ (-3 : ℤ) = (ρStar tStar) ^ 3 := fun tStar ↦ by
    dsimp only [ρStar]; rw [dualTemporalModulation_apply, inv_pow, zpow_neg, zpow_ofNat]
  have hp1 : ∀ tStar : ℝ, (ρ (τInv tStar))⁻¹ = ρStar tStar := fun tStar ↦
    (dualTemporalModulation_apply ρ τInv tStar).symm
  have hpos_iff : ∀ tStar : ℝ, 0 < ρ (τInv tStar) ↔ 0 < ρStar tStar := fun tStar ↦ by
    dsimp only [ρStar]; rw [dualTemporalModulation_apply, inv_pos]
  rw [isTemporallyModulatedStefanSol_iff]
  simp only [hp4, hp3, hp1, hpos_iff]

private lemma halfLine_forall_comp_iff {ρ τ τInv : ℝ → ℝ} {PStar P : ℝ → Prop}
    (hmap : IsTemporalModulationMapOn ρ τ τInv (Set.Ioi 0) (Set.Ioi 0))
    (hpt : ∀ tStar > 0, PStar tStar ↔ P (τInv tStar)) :
    (∀ tStar > 0, PStar tStar) ↔ (∀ t > 0, P t) := by
  refine ⟨fun h t ht ↦ ?_,
    fun h tStar htStar ↦ (hpt tStar htStar).mpr (h _ (hmap.mapsTo_inv htStar))⟩
  have htStar : τ t > 0 := hmap.mapsTo ht
  have hp := (hpt (τ t) htStar).mp (h (τ t) htStar)
  rwa [hmap.left_inv ht] at hp

/-- **Bidirectional `T^*` equivalence for Stefan-type moving boundary problems.** Under a half-line
temporal modulation diffeomorphism `IsTemporalModulationMapOn ρ τ τInv (Set.Ioi 0) (Set.Ioi 0)`
anchored at `τInv 0 = 0` with `ρ` differentiable on `(0, ∞)`, the transformed pair
`(temporalModulationBoundary τInv S, temporalModulationField ρ τInv u)` solves
`Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol` if and only if `(S, u)` solves
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem isTemporallyModulatedStefanSol_temporalModulationField_iff
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {ρ τ τInv S : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv (Set.Ioi 0) (Set.Ioi 0))
    (hτInv0 : τInv 0 = 0) (hρ_diff : ∀ t > 0, DifferentiableAt ℝ ρ t) :
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 ρ τInv
        (temporalModulationBoundary τInv S) (temporalModulationField ρ τInv u) ↔
      IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u := by
  have hS0_iff : temporalModulationBoundary τInv S 0 = S0 ↔ S 0 = S0 := by
    rw [temporalModulationBoundary_apply, hτInv0]
  have hpde_iff : IsTemporallyModulatedPDESolOn lam a (-2) ρ τInv
        (temporalModulationField ρ τInv u)
        (stefanInteriorDomain (temporalModulationBoundary τInv S)) ↔
      IsModulatedThirdOrderPDESolOn lam a (-2) u (stefanInteriorDomain S) := by
    rw [stefanInteriorDomain_temporalModulationBoundary_eq hmap]
    exact isTemporallyModulatedPDESolOn_temporalModulationField_iff hmap hρ_diff
      fun _ hp ↦ (mem_stefanInteriorDomain_iff.mp hp).1
  have hbdry_reg_iff :
      (∀ tStar > 0, 0 < τInv tStar ∧ 0 < ρ (τInv tStar) ∧
        0 < temporalModulationBoundary τInv S tStar ∧
        DifferentiableAt ℝ (temporalModulationBoundary τInv S) tStar) ↔
      (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) :=
    halfLine_forall_comp_iff hmap fun tStar htStar ↦ by
      have ht : τInv tStar > 0 := hmap.mapsTo_inv htStar
      rw [differentiableAt_temporalModulationBoundary_iff hmap htStar,
        temporalModulationBoundary_apply]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ht, hmap.rho_pos ht, h⟩⟩
  rw [isTemporallyModulatedStefanSol_iff, isStefanMovingBoundarySol_iff,
    hS0_iff, hbdry_reg_iff, hpde_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hS_reg ↦
    and_congr_right fun _ ↦ ?_
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine halfLine_forall_comp_iff hmap fun tStar htStar ↦ ?_
    have ht : τInv tStar > 0 := hmap.mapsTo_inv htStar
    have hne_ρ : ρ (τInv tStar) ≠ 0 := (hmap.rho_pos ht).ne'
    have hdS := deriv_temporalModulationBoundary hmap htStar (hS_reg _ ht).2
    have hrhs : Lm * (ρ (τInv tStar)) ^ (-3 : ℤ) * (S (τInv tStar)) ^ iExp *
        ((ρ (τInv tStar)) ^ 2 * deriv S (τInv tStar)) =
        (ρ (τInv tStar))⁻¹ * (Lm * (S (τInv tStar)) ^ iExp * deriv S (τInv tStar)) := by
      rw [zpow_neg, zpow_ofNat]; field_simp [hne_ρ]
    rw [hdS, temporalModulationBoundary_apply, spatialFlux_temporalModulationField hne_ρ, hrhs,
      mul_right_inj' (inv_ne_zero hne_ρ), isSpatiallyC2At_temporalModulationField_iff hne_ρ,
      temporalModulationField_apply, mul_ne_zero_iff_left (inv_ne_zero hne_ρ)]
  · refine halfLine_forall_comp_iff hmap fun tStar htStar ↦ ?_
    have hne_ρ : ρ (τInv tStar) ≠ 0 := (hmap.rho_pos (hmap.mapsTo_inv htStar)).ne'
    rw [temporalModulationField_apply, temporalModulationBoundary_apply,
      show Pm * (ρ (τInv tStar))⁻¹ * (S (τInv tStar)) ^ jExp =
        (ρ (τInv tStar))⁻¹ * (Pm * (S (τInv tStar)) ^ jExp) by ring,
      mul_right_inj' (inv_ne_zero hne_ρ)]
  · refine halfLine_forall_comp_iff hmap fun tStar htStar ↦ ?_
    have hne_ρ : ρ (τInv tStar) ≠ 0 := (hmap.rho_pos (hmap.mapsTo_inv htStar)).ne'
    rw [spatialFlux_temporalModulationField hne_ρ,
      show H0 * (ρ (τInv tStar))⁻¹ * (τInv tStar + a) ^ kExp =
        (ρ (τInv tStar))⁻¹ * (H0 * (τInv tStar + a) ^ kExp) by ring,
      mul_right_inj' (inv_ne_zero hne_ρ), isSpatiallyC2At_temporalModulationField_iff hne_ρ,
      temporalModulationField_apply, mul_ne_zero_iff_left (inv_ne_zero hne_ρ)]

/-- Global specialization of
`Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff` for any
`Papers.arxiv_2508_17421.IsTemporalModulationMap ρ τ τInv` anchored at `τ 0 = 0` with
`Differentiable ℝ ρ`. -/
theorem isTemporallyModulatedStefanSol_temporalModulationField_iff_of_map
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {ρ τ τInv S : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hmap : IsTemporalModulationMap ρ τ τInv) (hτ0 : τ 0 = 0) (hρ_diff : Differentiable ℝ ρ) :
    IsTemporallyModulatedStefanSol lam a Lm Pm H0 iExp jExp kExp S0 ρ τInv
        (temporalModulationBoundary τInv S) (temporalModulationField ρ τInv u) ↔
      IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u := by
  have hmap_ioi := hmap.isTemporalModulationMapOn_Ioi 0
  rw [hτ0] at hmap_ioi
  have hτInv0 : τInv 0 = 0 := by nth_rw 1 [← hτ0]; exact hmap.left_inv 0
  exact isTemporallyModulatedStefanSol_temporalModulationField_iff
    hmap_ioi hτInv0 (fun t _ ↦ hρ_diff t)

/-- **Inherited Airy–Ermakov solvability of temporally modulated Stefan moving boundary problems.**
For any temporal modulation `(ρ, τ, τInv)` on `(0, ∞)` anchored at `τInv 0 = 0` with `ρ`
differentiable on `(0, ∞)`, and any `0 < λ`, `0 < a`, `0 < γ`, `0 < P_m`, there exist Airy
superposition parameters `(c₁, c₂, c₃)` yielding a strictly positive exact solution of
`Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`. -/
theorem exists_airySymmetryProfile_isTemporallyModulatedStefanSol
    {lam a gamma Pm : ℝ} {ρ τ τInv : ℝ → ℝ}
    (hmap : IsTemporalModulationMapOn ρ τ τInv (Set.Ioi 0) (Set.Ioi 0))
    (hτInv0 : τInv 0 = 0) (hρ_diff : ∀ t > 0, DifferentiableAt ℝ ρ t)
    (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      (∀ xStar tStar : ℝ, tStar > 0 →
        0 < temporalModulationField ρ τInv
          (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)) xStar tStar) ∧
      IsTemporallyModulatedStefanSol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        ρ τInv
        (temporalModulationBoundary τInv (similarityMovingBoundary gamma a))
        (temporalModulationField ρ τInv
          (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃))) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol⟩ :=
    exists_airySymmetryProfile_isStefanMovingBoundarySol hlam ha hgamma hPm
  refine ⟨c₁, c₂, c₃, hc₁, hdet, fun xStar tStar htStar ↦ ?_,
    (isTemporallyModulatedStefanSol_temporalModulationField_iff hmap hτInv0 hρ_diff).mpr hsol⟩
  have ht : 0 < τInv tStar := hmap.mapsTo_inv htStar
  rw [temporalModulationField_apply]
  exact mul_pos (inv_pos.mpr (hmap.rho_pos ht)) (hpos xStar (τInv tStar) (by linarith))

/-! ### 2. Explicit Non-Constant `C^∞` Cubic-Time Modulation and Airy–Ermakov Stefan Witness -/

/-- Explicit non-constant globally `C^∞` positive temporal modulation
`ρ(t) = (1 + t^2)^{-1 / 2}`, whose associated time differential `dt^* = ρ(t)^{-2} dt = (1 + t^2) dt`
integrates to the cubic bijection `t^*(t) = t + t^3 / 3`. -/
noncomputable def cubicTimeModulation (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-1 / 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.cubicTimeModulation`. -/
theorem cubicTimeModulation_def :
    cubicTimeModulation = fun t ↦ (1 + t ^ 2) ^ (-1 / 2 : ℝ) := by rfl

@[simp, grind =] theorem cubicTimeModulation_apply (t : ℝ) :
    cubicTimeModulation t = (1 + t ^ 2) ^ (-1 / 2 : ℝ) := by rfl

/-- Normalization `cubicTimeModulation 0 = 1`. -/
@[grind =] theorem cubicTimeModulation_zero : cubicTimeModulation 0 = 1 := by
  simp [cubicTimeModulation_apply]

/-- Non-constancy of `Papers.arxiv_2508_17421.cubicTimeModulation`:
`cubicTimeModulation 1 ≠ cubicTimeModulation 0`. -/
theorem cubicTimeModulation_one_ne_zero : cubicTimeModulation 1 ≠ cubicTimeModulation 0 := by
  rw [cubicTimeModulation_apply, cubicTimeModulation_zero]
  have hlt : ((1 + 1 ^ 2 : ℝ) ^ (-1 / 2 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) := by
    rw [show (1 + 1 ^ 2 : ℝ) = 2 by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  rw [Real.rpow_zero] at hlt
  exact hlt.ne

/-- Global strict positivity `0 < cubicTimeModulation t` for all `t : ℝ`. -/
theorem cubicTimeModulation_pos (t : ℝ) : 0 < cubicTimeModulation t := by
  rw [cubicTimeModulation_apply]
  exact Real.rpow_pos_of_pos (by positivity) (-1 / 2 : ℝ)

/-- Global `C^n` smoothness (including `C^∞`) of
`Papers.arxiv_2508_17421.cubicTimeModulation`. -/
@[fun_prop] theorem contDiff_cubicTimeModulation {n : WithTop ℕ∞} :
    ContDiff ℝ n cubicTimeModulation := by
  rw [cubicTimeModulation_def]
  exact ((contDiff_const (c := (1 : ℝ))).add (contDiff_id.pow 2)).rpow_const_of_ne
    fun _ ↦ by positivity

/-- Global differentiability of `Papers.arxiv_2508_17421.cubicTimeModulation`. -/
@[fun_prop] theorem differentiable_cubicTimeModulation : Differentiable ℝ cubicTimeModulation :=
  (contDiff_cubicTimeModulation (n := ∞)).differentiable (by simp)

/-- Exact algebraic identity `(cubicTimeModulation t) ^ (-2 : ℤ) = 1 + t ^ 2`. -/
@[grind =] theorem cubicTimeModulation_zpow_neg_two (t : ℝ) :
    (cubicTimeModulation t) ^ (-2 : ℤ) = 1 + t ^ 2 := by
  have hpos : 0 ≤ 1 + t ^ 2 := by positivity
  rw [cubicTimeModulation_apply, ← Real.rpow_intCast ((1 + t ^ 2) ^ (-1 / 2 : ℝ)) (-2),
    ← Real.rpow_mul hpos, show (-1 / 2 : ℝ) * ((-2 : ℤ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Forward cubic time-modulation map `τ(t) = t + t^3 / 3` integrating
`dt^* = (cubicTimeModulation t)^{-2} dt = (1 + t^2) dt` with `τ(0) = 0`. -/
noncomputable def cubicModulatedTime (t : ℝ) : ℝ := t + t ^ 3 / 3

/-- Definitional unfolding of `Papers.arxiv_2508_17421.cubicModulatedTime`. -/
theorem cubicModulatedTime_def : cubicModulatedTime = fun t ↦ t + t ^ 3 / 3 := by rfl

@[simp, grind =] theorem cubicModulatedTime_apply (t : ℝ) :
    cubicModulatedTime t = t + t ^ 3 / 3 := by rfl

/-- Anchor identity `cubicModulatedTime 0 = 0`. -/
@[grind =] theorem cubicModulatedTime_zero : cubicModulatedTime 0 = 0 := by
  norm_num [cubicModulatedTime_apply]

/-- Global `C^n` smoothness (including `C^∞`) of
`Papers.arxiv_2508_17421.cubicModulatedTime`. -/
@[fun_prop] theorem contDiff_cubicModulatedTime {n : WithTop ℕ∞} :
    ContDiff ℝ n cubicModulatedTime := by
  rw [cubicModulatedTime_def]; fun_prop

/-- Pointwise derivative `HasDerivAt cubicModulatedTime ((cubicTimeModulation t) ^ (-2 : ℤ)) t`. -/
theorem hasDerivAt_cubicModulatedTime (t : ℝ) :
    HasDerivAt cubicModulatedTime ((cubicTimeModulation t) ^ (-2 : ℤ)) t := by
  rw [cubicTimeModulation_zpow_neg_two, cubicModulatedTime_def]
  refine ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 3).div_const 3)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, Nat.cast_ofNat, id_eq]; ring

/-- Identifies `Papers.arxiv_2508_17421.modulatedTimeCoord cubicTimeModulation 0 0` with
`Papers.arxiv_2508_17421.cubicModulatedTime`. -/
theorem modulatedTimeCoord_cubicTimeModulation (t : ℝ) :
    modulatedTimeCoord cubicTimeModulation 0 0 t = cubicModulatedTime t := by
  have hcont : Continuous (fun s ↦ (cubicTimeModulation s) ^ (-2 : ℤ)) :=
    continuous_zpow_neg_two_of_pos (contDiff_cubicTimeModulation (n := ∞)).continuous
      cubicTimeModulation_pos
  rw [modulatedTimeCoord_apply, zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_cubicModulatedTime s)
      (hcont.intervalIntegrable 0 t),
    cubicModulatedTime_zero, sub_zero]

/-- Strict monotonicity of `Papers.arxiv_2508_17421.cubicModulatedTime` on `ℝ`. -/
theorem strictMono_cubicModulatedTime : StrictMono cubicModulatedTime := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_cubicModulatedTime t).deriv, cubicTimeModulation_zpow_neg_two]
  positivity

/-- Global surjectivity of `Papers.arxiv_2508_17421.cubicModulatedTime : ℝ → ℝ`. -/
theorem surjective_cubicModulatedTime : Function.Surjective cubicModulatedTime := by
  intro y
  let R : ℝ := |y| + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hlo : cubicModulatedTime (-R) ≤ y := by
    rw [cubicModulatedTime_apply, Odd.neg_pow (by decide : Odd 3)]
    have h1 : -|y| ≤ y := neg_abs_le y
    have h2 : 0 ≤ R ^ 3 / 3 := by positivity
    dsimp only [R]; linarith
  have hhi : y ≤ cubicModulatedTime R := by
    rw [cubicModulatedTime_apply]
    have h1 : y ≤ |y| := le_abs_self y
    have h2 : 0 ≤ R ^ 3 / 3 := by positivity
    dsimp only [R]; linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (contDiff_cubicModulatedTime (n := ∞)).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by the strictly increasing bijection
`Papers.arxiv_2508_17421.cubicModulatedTime`. -/
noncomputable def cubicModulatedTimeEquiv : ℝ ≃o ℝ :=
  strictMono_cubicModulatedTime.orderIsoOfSurjective cubicModulatedTime
    surjective_cubicModulatedTime

/-- Definitional unfolding of `Papers.arxiv_2508_17421.cubicModulatedTimeEquiv`. -/
theorem cubicModulatedTimeEquiv_def :
    cubicModulatedTimeEquiv =
      strictMono_cubicModulatedTime.orderIsoOfSurjective cubicModulatedTime
        surjective_cubicModulatedTime := by rfl

@[simp, grind =] theorem cubicModulatedTimeEquiv_apply (t : ℝ) :
    cubicModulatedTimeEquiv t = cubicModulatedTime t := by rfl

/-- Global inverse reparametrization `τInv : ℝ → ℝ` of
`Papers.arxiv_2508_17421.cubicModulatedTime`. -/
noncomputable def cubicModulatedTimeInv (tStar : ℝ) : ℝ := cubicModulatedTimeEquiv.symm tStar

/-- Definitional unfolding of `Papers.arxiv_2508_17421.cubicModulatedTimeInv`. -/
theorem cubicModulatedTimeInv_def :
    cubicModulatedTimeInv = fun tStar ↦ cubicModulatedTimeEquiv.symm tStar := by rfl

/-- Left-inverse identity `cubicModulatedTimeInv (cubicModulatedTime t) = t`. -/
@[grind =] theorem cubicModulatedTimeInv_cubicModulatedTime (t : ℝ) :
    cubicModulatedTimeInv (cubicModulatedTime t) = t := by
  rw [cubicModulatedTimeInv_def, ← cubicModulatedTimeEquiv_apply]
  exact cubicModulatedTimeEquiv.symm_apply_apply t

/-- Right-inverse identity `cubicModulatedTime (cubicModulatedTimeInv tStar) = tStar`. -/
@[grind =] theorem cubicModulatedTime_cubicModulatedTimeInv (tStar : ℝ) :
    cubicModulatedTime (cubicModulatedTimeInv tStar) = tStar := by
  rw [cubicModulatedTimeInv_def, ← cubicModulatedTimeEquiv_apply]
  exact cubicModulatedTimeEquiv.apply_symm_apply tStar

/-- Anchor identity `cubicModulatedTimeInv 0 = 0`. -/
@[simp, grind =] theorem cubicModulatedTimeInv_zero : cubicModulatedTimeInv 0 = 0 := by
  simpa only [cubicModulatedTime_zero] using cubicModulatedTimeInv_cubicModulatedTime 0

/-- Sign preservation `0 < cubicModulatedTimeInv tStar ↔ 0 < tStar`. -/
@[simp, grind =] theorem cubicModulatedTimeInv_pos_iff {tStar : ℝ} :
    0 < cubicModulatedTimeInv tStar ↔ 0 < tStar := by
  nth_rw 1 [← cubicModulatedTimeInv_zero]
  rw [cubicModulatedTimeInv_def]
  exact cubicModulatedTimeEquiv.symm.lt_iff_lt

/-- Nonnegativity preservation `0 ≤ cubicModulatedTimeInv tStar ↔ 0 ≤ tStar`. -/
@[simp, grind =] theorem cubicModulatedTimeInv_nonneg_iff {tStar : ℝ} :
    0 ≤ cubicModulatedTimeInv tStar ↔ 0 ≤ tStar := by
  nth_rw 1 [← cubicModulatedTimeInv_zero]
  rw [cubicModulatedTimeInv_def]
  exact cubicModulatedTimeEquiv.symm.le_iff_le

/-- **Global temporal modulation map instance for
`Papers.arxiv_2508_17421.cubicTimeModulation`.** -/
theorem isTemporalModulationMap_cubicTimeModulation :
    IsTemporalModulationMap cubicTimeModulation cubicModulatedTime cubicModulatedTimeInv :=
  isTemporalModulationMap_of_leftInverse_rightInverse cubicTimeModulation_pos
    hasDerivAt_cubicModulatedTime cubicModulatedTimeInv_cubicModulatedTime
    cubicModulatedTime_cubicModulatedTimeInv

/-- Global `C^n` smoothness (`n ≠ 0`, including `C^∞`) of
`Papers.arxiv_2508_17421.cubicModulatedTimeInv`. -/
theorem contDiff_cubicModulatedTimeInv {n : WithTop ℕ∞} (hn : n ≠ 0) :
    ContDiff ℝ n cubicModulatedTimeInv :=
  isTemporalModulationMap_cubicTimeModulation.contDiff_inv contDiff_cubicModulatedTime hn

/-- **Concrete non-constant smooth Airy–Ermakov witness for
`Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`.** For any `0 < λ`, `0 < a`, `0 < γ`,
and `0 < P_m`, combining the non-constant `C^∞` modulation
`Papers.arxiv_2508_17421.cubicTimeModulation` (`ρ(t) = (1 + t^2)^{-1 / 2}`) and its smooth
cubic-time inverse `Papers.arxiv_2508_17421.cubicModulatedTimeInv` with
`Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol` yields an exact
Airy–Ermakov solution `(S^*, u^*)` of `Papers.arxiv_2508_17421.IsTemporallyModulatedStefanSol`
that is jointly `C^∞` smooth and strictly positive on the entire physical half-space `t^* ≥ 0`
(and throughout `0 < cubicModulatedTimeInv t^* + a`). -/
theorem exists_temporallyModulatedStefanSol_cubic_airy_witness
    {lam a gamma Pm : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) :
    ∃ c₁ c₂ c₃ : ℝ,
      let uStar := temporalModulationField cubicTimeModulation cubicModulatedTimeInv
        (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃))
      let SStar := temporalModulationBoundary cubicModulatedTimeInv
        (similarityMovingBoundary gamma a)
      cubicTimeModulation 1 ≠ cubicTimeModulation 0 ∧
      ContDiff ℝ ∞ cubicTimeModulation ∧
      ContDiff ℝ ∞ cubicModulatedTimeInv ∧
      0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      ContDiffOn ℝ ∞ (Function.uncurry uStar)
        {q : ℝ × ℝ | 0 < cubicModulatedTimeInv q.2 + a} ∧
      (∀ xStar tStar : ℝ, 0 ≤ tStar →
        ContDiffAt ℝ ∞ (Function.uncurry uStar) (xStar, tStar) ∧ 0 < uStar xStar tStar) ∧
      IsTemporallyModulatedStefanSol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        cubicTimeModulation cubicModulatedTimeInv SStar uStar := by
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol⟩ :=
    exists_airySymmetryProfile_isStefanMovingBoundarySol hlam ha hgamma hPm
  have hk : 0 < ermakovCouplingConst lam := ermakovCouplingConst_pos_iff.mpr hlam
  have hW : ODE.airyErmakovScale / Real.pi ≠ 0 :=
    div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  have hΨ_smooth : ContDiff ℝ ∞ (airySymmetryProfile c₁ c₂ c₃) :=
    contDiff_airySymmetryProfile hc₁ hdet_pos
  have hinv_smooth : ContDiff ℝ ∞ cubicModulatedTimeInv :=
    contDiff_cubicModulatedTimeInv (by simp)
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < cubicModulatedTimeInv q.2 + a}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((hinv_smooth.continuous.comp continuous_snd).add continuous_const)
  let uStar := temporalModulationField cubicTimeModulation cubicModulatedTimeInv
    (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃))
  have huStar_eq : Function.uncurry uStar = fun p : ℝ × ℝ ↦
      (cubicTimeModulation (cubicModulatedTimeInv p.2))⁻¹ *
        ((cubicModulatedTimeInv p.2 + a) ^ (-1 / 3 : ℝ) *
          airySymmetryProfile c₁ c₂ c₃
            (p.1 / (cubicModulatedTimeInv p.2 + a) ^ (1 / 3 : ℝ))) := by
    ext p
    dsimp only [uStar, Function.uncurry_def]
    rw [temporalModulationField_apply, ermakovSimilarityAnsatz_apply, ermakovSimilarityVar_apply]
  have huStar_smooth : ContDiffOn ℝ ∞ (Function.uncurry uStar) U := by
    rw [huStar_eq]
    intro q hq
    have hta_pos : 0 < cubicModulatedTimeInv q.2 + a := hq
    have hshift : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ cubicModulatedTimeInv p.2 + a) q :=
      (hinv_smooth.contDiffAt.comp q contDiffAt_snd).add contDiffAt_const
    have hrpow1 : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ (cubicModulatedTimeInv p.2 + a) ^ (-1 / 3 : ℝ)) q :=
      hshift.rpow_const_of_ne hta_pos.ne'
    have hrpow2 : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ (cubicModulatedTimeInv p.2 + a) ^ (1 / 3 : ℝ)) q :=
      hshift.rpow_const_of_ne hta_pos.ne'
    have hvar : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ p.1 / (cubicModulatedTimeInv p.2 + a) ^ (1 / 3 : ℝ)) q :=
      contDiffAt_fst.div hrpow2 (Real.rpow_pos_of_pos hta_pos (1 / 3 : ℝ)).ne'
    have hΨ_comp : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ airySymmetryProfile c₁ c₂ c₃
          (p.1 / (cubicModulatedTimeInv p.2 + a) ^ (1 / 3 : ℝ))) q :=
      hΨ_smooth.contDiffAt.comp q hvar
    have hmod_inv : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ ↦ (cubicTimeModulation (cubicModulatedTimeInv p.2))⁻¹) q :=
      ((contDiff_cubicTimeModulation.contDiffAt.comp q
        (hinv_smooth.contDiffAt.comp q contDiffAt_snd)).inv
        (cubicTimeModulation_pos _).ne')
    exact (hmod_inv.mul (hrpow1.mul hΨ_comp)).contDiffWithinAt
  have hmod_sol : IsTemporallyModulatedStefanSol lam a Pm Pm 0 (-1) (-1) (-1)
      (gamma * a ^ (1 / 3 : ℝ)) cubicTimeModulation cubicModulatedTimeInv
      (temporalModulationBoundary cubicModulatedTimeInv (similarityMovingBoundary gamma a))
      uStar :=
    (isTemporallyModulatedStefanSol_temporalModulationField_iff_of_map
      isTemporalModulationMap_cubicTimeModulation cubicModulatedTime_zero
      differentiable_cubicTimeModulation).mpr hsol
  refine ⟨c₁, c₂, c₃, cubicTimeModulation_one_ne_zero, contDiff_cubicTimeModulation, hinv_smooth,
    hc₁, hdet, huStar_smooth, fun xStar tStar htStar ↦ ?_, hmod_sol⟩
  have ht_nonneg : 0 ≤ cubicModulatedTimeInv tStar := cubicModulatedTimeInv_nonneg_iff.mpr htStar
  have hqU : (xStar, tStar) ∈ U := by change 0 < cubicModulatedTimeInv tStar + a; linarith
  refine ⟨huStar_smooth.contDiffAt (hU_open.mem_nhds hqU), ?_⟩
  rw [temporalModulationField_apply]
  exact mul_pos (inv_pos.mpr (cubicTimeModulation_pos _))
    (hpos xStar (cubicModulatedTimeInv tStar) (by linarith))

end Papers.arxiv_2508_17421
