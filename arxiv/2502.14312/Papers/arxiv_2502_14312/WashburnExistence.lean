module
/- Source paper attribution (adapted work):
   Adapted from Isidora Rapajić, Srboljub Simić, Endre Süli (https://arxiv.org/abs/2502.14312);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2502_14312/README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence and Energy Bounds for Washburn's Equation with Slip

Global-interval existence, positivity, energy monotonicity, and sharp a priori bounds for the
transformed Washburn initial-value problem with wall slip (`arXiv:2502.14312`,
`CapillaryRiseWithSlip.tex`):
$$u''(s) + \frac{\beta}{\sqrt{\omega}} u'(s) + \sqrt{2 u(s)} = 1, \qquad
  u(0) = \frac{\alpha^2}{2}, \quad u'(0) = 0,$$
for $\omega > 0$, $\beta > 0$, and $\alpha \in [0, 3/2]$.

## Main declarations

- `CapillaryRiseWithSlip.IsTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.IsTransformedWashburnSol`,
  `CapillaryRiseWithSlip.IsPosPartWashburnSolOn`,
  `CapillaryRiseWithSlip.isTransformedWashburnSolOn_iff`,
  `CapillaryRiseWithSlip.isTransformedWashburnSol_iff`,
  `CapillaryRiseWithSlip.isTransformedWashburnSol_iff_forall_on`.
- `CapillaryRiseWithSlip.washburnEnergy`, `CapillaryRiseWithSlip.washburnEnergy_eq_rpow`,
  `CapillaryRiseWithSlip.posPartEnergy`, `CapillaryRiseWithSlip.hasDerivAt_posPartPotential`,
  `CapillaryRiseWithSlip.isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn`.
- `CapillaryRiseWithSlip.regVecField`, `CapillaryRiseWithSlip.lipschitzWith_regVecField`,
  `CapillaryRiseWithSlip.uReg`, `CapillaryRiseWithSlip.washburnKernel`,
  `CapillaryRiseWithSlip.washburnVolterra`, `CapillaryRiseWithSlip.regVolterra`,
  `CapillaryRiseWithSlip.exists_isTransformedWashburnSolOn`.
- `CapillaryRiseWithSlip.washburnEnergy_neg_of_mem_Ioc`,
  `CapillaryRiseWithSlip.pos_of_mem_Ioc_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.pos_of_mem_Icc_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.lt_nine_eighths_of_mem_Ioc_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.lt_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.abs_derivWithin_le_of_isTransformedWashburnSolOn`.
- `CapillaryRiseWithSlip.equilibrium_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.exists_nonconst_isTransformedWashburnSolOn_witness`.

## Source correspondence

- `CapillaryRiseWithSlip.tex`:
  - `\label{eq::transformisana_Ujednacina}`, `\label{eq::transformisani_pocetniUslovi}`:
    `IsTransformedWashburnSolOn`, `IsTransformedWashburnSol`.
  - `\label{eq::transformisana_Ujednacina1}`,
    `\label{eq::bd1}`: `IsPosPartWashburnSolOn`, `posPartEnergy`, `hasDerivAt_posPartPotential`,
    `isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn`.
  - `\label{eq::transformisana_Ujednacinae}`,
    `\label{eq::BD1}`: `regVecField`, `lipschitzWith_regVecField`, `uReg`,
    `uReg_sq_add_deriv_sq_le`.
  - `\label{eq::AA}`, `\label{eq::AA+}`: `washburnKernel`, `washburnVolterra`, `regVolterra`,
    `uReg_eq_regVolterra`, `isPosPartWashburnSolOn_of_eq_washburnVolterra`,
    `eq_washburnVolterra_of_isTransformedWashburnSolOn`, `exists_isTransformedWashburnSolOn`.
  - `\label{th::global}`, `\label{eq::EnergyEstimate}`: `washburnEnergy`,
    `washburnEnergy_neg_of_mem_Ioc`, `pos_of_mem_Ioc_of_isTransformedWashburnSolOn`,
    `pos_of_mem_Icc_of_isTransformedWashburnSolOn`,
    `lt_nine_eighths_of_mem_Ioc_of_isTransformedWashburnSolOn`,
    `lt_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn`,
    `le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn`,
    `abs_derivWithin_le_of_isTransformedWashburnSolOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace CapillaryRiseWithSlip

/-! ### 1. Solution Predicates and Derivative Accessors -/

section SolutionPredicates

/-- Predicate asserting that `u : ℝ → ℝ` is a nonnegative `C²` solution on `[0, S]` to the
transformed Washburn initial-value problem with parameters `ω, β > 0` and initial parameter
`α ≥ 0`. -/
def IsTransformedWashburnSolOn (ω β α S : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ s ∈ Icc 0 S, 0 ≤ u s) ∧
    ContDiffOn ℝ 2 u (Icc 0 S) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Icc 0 S) 0 = 0 ∧
    ∀ s ∈ Icc 0 S,
      derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s +
        (β / Real.sqrt ω) * derivWithin u (Icc 0 S) s + Real.sqrt (2 * u s) = 1

/-- Defining characterization of `CapillaryRiseWithSlip.IsTransformedWashburnSolOn`. -/
@[simp, grind =]
theorem isTransformedWashburnSolOn_iff (ω β α S : ℝ) (u : ℝ → ℝ) :
    IsTransformedWashburnSolOn ω β α S u ↔
      0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ s ∈ Icc 0 S, 0 ≤ u s) ∧
        ContDiffOn ℝ 2 u (Icc 0 S) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Icc 0 S) 0 = 0 ∧
        ∀ s ∈ Icc 0 S,
          derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s +
            (β / Real.sqrt ω) * derivWithin u (Icc 0 S) s + Real.sqrt (2 * u s) = 1 :=
  Iff.rfl

/-- Predicate asserting that `u : ℝ → ℝ` is a global nonnegative `C²` solution on `[0, ∞)` to the
transformed Washburn initial-value problem with parameters `ω, β > 0` and initial parameter
`α ≥ 0`. -/
def IsTransformedWashburnSol (ω β α : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ s ∈ Ici 0, 0 ≤ u s) ∧
    ContDiffOn ℝ 2 u (Ici 0) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Ici 0) 0 = 0 ∧
    ∀ s ∈ Ici 0,
      derivWithin (derivWithin u (Ici 0)) (Ici 0) s +
        (β / Real.sqrt ω) * derivWithin u (Ici 0) s + Real.sqrt (2 * u s) = 1

/-- Defining characterization of `CapillaryRiseWithSlip.IsTransformedWashburnSol`. -/
@[simp, grind =]
theorem isTransformedWashburnSol_iff (ω β α : ℝ) (u : ℝ → ℝ) :
    IsTransformedWashburnSol ω β α u ↔
      0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ (∀ s ∈ Ici 0, 0 ≤ u s) ∧
        ContDiffOn ℝ 2 u (Ici 0) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Ici 0) 0 = 0 ∧
        ∀ s ∈ Ici 0,
          derivWithin (derivWithin u (Ici 0)) (Ici 0) s +
            (β / Real.sqrt ω) * derivWithin u (Ici 0) s + Real.sqrt (2 * u s) = 1 :=
  Iff.rfl

/-- Positive-part relaxation of `CapillaryRiseWithSlip.IsTransformedWashburnSolOn` on `[0, S]`,
dropping the a priori sign constraint `0 ≤ u` and replacing `Real.sqrt (2 * u s)` by
`Real.sqrt (2 * max (u s) 0)`. -/
def IsPosPartWashburnSolOn (ω β α S : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧
    ContDiffOn ℝ 2 u (Icc 0 S) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Icc 0 S) 0 = 0 ∧
    ∀ s ∈ Icc 0 S,
      derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s +
        (β / Real.sqrt ω) * derivWithin u (Icc 0 S) s + Real.sqrt (2 * max (u s) 0) = 1

/-- Defining characterization of `CapillaryRiseWithSlip.IsPosPartWashburnSolOn`. -/
@[simp, grind =]
theorem isPosPartWashburnSolOn_iff (ω β α S : ℝ) (u : ℝ → ℝ) :
    IsPosPartWashburnSolOn ω β α S u ↔
      0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧
        ContDiffOn ℝ 2 u (Icc 0 S) ∧ u 0 = α ^ 2 / 2 ∧ derivWithin u (Icc 0 S) 0 = 0 ∧
        ∀ s ∈ Icc 0 S,
          derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s +
            (β / Real.sqrt ω) * derivWithin u (Icc 0 S) s + Real.sqrt (2 * max (u s) 0) = 1 :=
  Iff.rfl

private lemma contDiffOn_two_hasDerivWithinAt {T : Set ℝ} {u : ℝ → ℝ} (hT : UniqueDiffOn ℝ T)
    (hu : ContDiffOn ℝ 2 u T) :
    (∀ s ∈ T, HasDerivWithinAt u (derivWithin u T s) T s) ∧
      (∀ s ∈ T, HasDerivWithinAt (derivWithin u T) (derivWithin (derivWithin u T) T s) T s) := by
  have hd1 : DifferentiableOn ℝ u T := hu.differentiableOn two_ne_zero
  have hu' : ContDiffOn ℝ 1 (derivWithin u T) T := hu.derivWithin hT le_rfl
  have hd2 : DifferentiableOn ℝ (derivWithin u T) T := hu'.differentiableOn one_ne_zero
  exact ⟨fun s hs ↦ (hd1 s hs).hasDerivWithinAt, fun s hs ↦ (hd2 s hs).hasDerivWithinAt⟩

/-- First derivative along `[0, S]` for a transformed Washburn solution. -/
theorem IsTransformedWashburnSolOn.hasDerivWithinAt_first {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt u (derivWithin u (Icc 0 S) s) (Icc 0 S) s :=
  (contDiffOn_two_hasDerivWithinAt (uniqueDiffOn_Icc hu.1) hu.2.2.2.2.2.1).1 s hs

/-- Second derivative along `[0, S]` for a transformed Washburn solution. -/
theorem IsTransformedWashburnSolOn.hasDerivWithinAt_second {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (derivWithin u (Icc 0 S))
      (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s) (Icc 0 S) s :=
  (contDiffOn_two_hasDerivWithinAt (uniqueDiffOn_Icc hu.1) hu.2.2.2.2.2.1).2 s hs

/-- Right-hand first derivative on `[0, S)` for a transformed Washburn solution. -/
theorem IsTransformedWashburnSolOn.hasDerivWithinAt_Ici_first {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Ico 0 S) :
    HasDerivWithinAt u (derivWithin u (Icc 0 S) s) (Ici s) s :=
  (hu.hasDerivWithinAt_first (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs)

/-- Right-hand second derivative on `[0, S)` for a transformed Washburn solution. -/
theorem IsTransformedWashburnSolOn.hasDerivWithinAt_Ici_second {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Ico 0 S) :
    HasDerivWithinAt (derivWithin u (Icc 0 S))
      (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s) (Ici s) s :=
  (hu.hasDerivWithinAt_second (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs)

/-- First derivative along `[0, S]` for a positive-part Washburn solution. -/
theorem IsPosPartWashburnSolOn.hasDerivWithinAt_first {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsPosPartWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt u (derivWithin u (Icc 0 S) s) (Icc 0 S) s :=
  (contDiffOn_two_hasDerivWithinAt (uniqueDiffOn_Icc hu.1) hu.2.2.2.2.1).1 s hs

/-- Second derivative along `[0, S]` for a positive-part Washburn solution. -/
theorem IsPosPartWashburnSolOn.hasDerivWithinAt_second {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsPosPartWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (derivWithin u (Icc 0 S))
      (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s) (Icc 0 S) s :=
  (contDiffOn_two_hasDerivWithinAt (uniqueDiffOn_Icc hu.1) hu.2.2.2.2.1).2 s hs

private lemma derivWithin_eqOn_of_subset {A B : Set ℝ} {u : ℝ → ℝ} (hA : UniqueDiffOn ℝ A)
    (hB : UniqueDiffOn ℝ B) (hAB : A ⊆ B) (hcont : ContDiffOn ℝ 2 u B) :
    EqOn (derivWithin u A) (derivWithin u B) A ∧
      EqOn (derivWithin (derivWithin u A) A) (derivWithin (derivWithin u B) B) A := by
  have hdB := contDiffOn_two_hasDerivWithinAt hB hcont
  have heq1 : EqOn (derivWithin u A) (derivWithin u B) A := fun s hs ↦
    ((hdB.1 s (hAB hs)).mono hAB).derivWithin (hA s hs)
  refine ⟨heq1, fun s hs ↦ ?_⟩
  have hd2 : HasDerivWithinAt (derivWithin u A)
      (derivWithin (derivWithin u B) B s) A s :=
    ((hdB.2 s (hAB hs)).mono hAB).congr (fun _ ht ↦ heq1 ht) (heq1 hs)
  exact hd2.derivWithin (hA s hs)

/-- Restriction of a transformed Washburn solution on `[0, S]` to a smaller interval `[0, S']`. -/
theorem IsTransformedWashburnSolOn.mono {ω β α S S' : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hS' : 0 < S') (hS'S : S' ≤ S) :
    IsTransformedWashburnSolOn ω β α S' u := by
  rcases hu with ⟨hS, hω, hβ, hα, hnonneg, hcont, hu0, hu'0, hode⟩
  have hsub : Icc 0 S' ⊆ Icc 0 S := Icc_subset_Icc_right hS'S
  have heq := derivWithin_eqOn_of_subset (uniqueDiffOn_Icc hS') (uniqueDiffOn_Icc hS) hsub hcont
  refine ⟨hS', hω, hβ, hα, fun s hs ↦ hnonneg s (hsub hs), hcont.mono hsub, hu0, ?_, fun s hs ↦ ?_⟩
  · rw [heq.1 ⟨le_rfl, hS'.le⟩, hu'0]
  · rw [heq.2 hs, heq.1 hs]
    exact hode s (hsub hs)

/-- Restriction of a global transformed Washburn solution on `[0, ∞)` to `[0, S]`. -/
theorem IsTransformedWashburnSol.toOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSol ω β α u) (hS : 0 < S) :
    IsTransformedWashburnSolOn ω β α S u := by
  rcases hu with ⟨hω, hβ, hα, hnonneg, hcont, hu0, hu'0, hode⟩
  have hsub : Icc 0 S ⊆ Ici 0 := Icc_subset_Ici_self
  have heq := derivWithin_eqOn_of_subset (uniqueDiffOn_Icc hS) (uniqueDiffOn_Ici 0) hsub hcont
  refine ⟨hS, hω, hβ, hα, fun s hs ↦ hnonneg s (hsub hs), hcont.mono hsub, hu0, ?_, fun s hs ↦ ?_⟩
  · rw [heq.1 ⟨le_rfl, hS.le⟩, hu'0]
  · rw [heq.2 hs, heq.1 hs]
    exact hode s (hsub hs)

/-- A function `u : ℝ → ℝ` is a global transformed Washburn solution on `[0, ∞)` if and only if
its restriction is a solution on `[0, S]` for every `S > 0`. -/
theorem isTransformedWashburnSol_iff_forall_on (ω β α : ℝ) (u : ℝ → ℝ) :
    IsTransformedWashburnSol ω β α u ↔ ∀ S > 0, IsTransformedWashburnSolOn ω β α S u := by
  refine ⟨fun hu _ hS ↦ hu.toOn hS, fun h ↦ ?_⟩
  have h1 := h 1 zero_lt_one
  rcases h1 with ⟨_, hω, hβ, hα, _, _, hu0, _, _⟩
  have hcont : ContDiffOn ℝ 2 u (Ici 0) := by
    intro s hs
    have hS : 0 < s + 1 := by linarith [mem_Ici.mp hs]
    have hnhds : Icc 0 (s + 1) ∈ 𝓝[Ici 0] s := by
      refine mem_nhdsWithin.mpr ⟨Iio (s + 1), isOpen_Iio, by simp, fun t ht ↦ ?_⟩
      exact ⟨ht.2, ht.1.le⟩
    exact ((h (s + 1) hS).2.2.2.2.2.1 s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨hω, hβ, hα, fun s hs ↦ ?_, hcont, hu0, ?_, fun s hs ↦ ?_⟩
  · exact (h (s + 1) (by linarith [mem_Ici.mp hs])).2.2.2.2.1 s ⟨hs, by linarith⟩
  · have heq := derivWithin_eqOn_of_subset (uniqueDiffOn_Icc zero_lt_one) (uniqueDiffOn_Ici 0)
      Icc_subset_Ici_self hcont
    rw [← heq.1 ⟨le_rfl, zero_le_one⟩]
    exact (h 1 zero_lt_one).2.2.2.2.2.2.2.1
  · have hS : 0 < s + 1 := by linarith [mem_Ici.mp hs]
    have heq := derivWithin_eqOn_of_subset (uniqueDiffOn_Icc hS) (uniqueDiffOn_Ici 0)
      Icc_subset_Ici_self hcont
    have hsS : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
    rw [← heq.2 hsS, ← heq.1 hsS]
    exact (h (s + 1) hS).2.2.2.2.2.2.2.2 s hsS

end SolutionPredicates

/-! ### 2. Modified Energy, Potential Regularity, and Nonnegativity Equivalence -/

section EnergyAndEquivalence

/-- Modified Washburn energy functional
`E(u, u') = (1 / 2) * (u')² - u + (2 * √2 / 3) * (u * √u)`. -/
noncomputable def washburnEnergy (u u' : ℝ) : ℝ :=
  (1 / 2) * u' ^ 2 - u + (2 * Real.sqrt 2 / 3) * (u * Real.sqrt u)

/-- Defining formula for `CapillaryRiseWithSlip.washburnEnergy`. -/
theorem washburnEnergy_def (u u' : ℝ) :
    washburnEnergy u u' = (1 / 2) * u' ^ 2 - u + (2 * Real.sqrt 2 / 3) * (u * Real.sqrt u) :=
  rfl

private lemma mul_sqrt_eq_rpow {u : ℝ} (hu : 0 ≤ u) :
    u * Real.sqrt u = u ^ ((3 : ℝ) / 2) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

/-- Power-law expression for `CapillaryRiseWithSlip.washburnEnergy` when `0 ≤ u`. -/
theorem washburnEnergy_eq_rpow {u : ℝ} (hu : 0 ≤ u) (u' : ℝ) :
    washburnEnergy u u' = (1 / 2) * u' ^ 2 - u + (2 * Real.sqrt 2 / 3) * u ^ ((3 : ℝ) / 2) := by
  rw [washburnEnergy_def, mul_sqrt_eq_rpow hu]

/-- Everywhere-regularized positive-part Washburn energy
`E₊(u, u') = washburnEnergy (max u 0) u' - min u 0`. -/
noncomputable def posPartEnergy (u u' : ℝ) : ℝ :=
  washburnEnergy (max u 0) u' - min u 0

/-- Defining formula for `CapillaryRiseWithSlip.posPartEnergy`. -/
theorem posPartEnergy_def (u u' : ℝ) :
    posPartEnergy u u' = washburnEnergy (max u 0) u' - min u 0 :=
  rfl

@[simp, grind =]
theorem posPartEnergy_of_nonneg {u : ℝ} (hu : 0 ≤ u) (u' : ℝ) :
    posPartEnergy u u' = washburnEnergy u u' := by
  simp [posPartEnergy, max_eq_left hu, min_eq_right hu]

@[simp, grind =]
theorem posPartEnergy_of_nonpos {u : ℝ} (hu : u ≤ 0) (u' : ℝ) :
    posPartEnergy u u' = (1 / 2) * u' ^ 2 - u := by
  simp [posPartEnergy, washburnEnergy, max_eq_right hu, min_eq_left hu]

private lemma posPartEnergy_eq_add (u u' : ℝ) :
    posPartEnergy u u' =
      (1 / 2) * u' ^ 2 - u + (2 * Real.sqrt 2 / 3) * (max u 0 * Real.sqrt (max u 0)) := by
  rw [posPartEnergy_def, washburnEnergy_def]
  have hmaxmin : max u 0 + min u 0 = u := by simp [max_add_min]
  linarith

/-- Global differentiability of the positive-part potential `t ↦ (2√2/3) [t]₊^{3/2}` everywhere
on `ℝ` (including at `t = 0`), with derivative `√(2 [t]₊)`. -/
theorem hasDerivAt_posPartPotential (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 * Real.sqrt 2 / 3) * (max x 0 * Real.sqrt (max x 0)))
      (Real.sqrt (2 * max t 0)) t := by
  let P : ℝ → ℝ := fun x ↦ (2 * Real.sqrt 2 / 3) * (max x 0 * Real.sqrt (max x 0))
  change HasDerivAt P (Real.sqrt (2 * max t 0)) t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hzero : P =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [P, max_eq_right hx.le]
    rw [max_eq_right ht.le, mul_zero, Real.sqrt_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
  · rw [max_self, mul_zero, Real.sqrt_zero, hasDerivAt_iff_tendsto_slope,
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (2 * Real.sqrt 2 / 3) * Real.sqrt |x|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ (2 * Real.sqrt 2 / 3) * Real.sqrt |x|) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    have hP0 : P 0 = 0 := by simp [P]
    have hmax_le : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    have hP_nonneg : 0 ≤ P x := by positivity
    have hP_le : P x ≤ (2 * Real.sqrt 2 / 3) * (|x| * Real.sqrt |x|) := by
      dsimp [P]
      gcongr
    rw [slope_def_field, sub_zero, hP0, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hP_nonneg, div_le_iff₀ (abs_pos.mpr hx0)]
    linarith [hP_le]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := Ioi_mem_nhds ht
    have heq : P =ᶠ[𝓝 t] fun x ↦ (2 * Real.sqrt 2 / 3) * (x * Real.sqrt x) :=
      hpos.mono fun x hx ↦ by simp [P, max_eq_left hx.le]
    have hsq : HasDerivAt (fun x ↦ x * Real.sqrt x)
        (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')
    have hval : (2 * Real.sqrt 2 / 3) * (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) =
        Real.sqrt (2 * max t 0) := by
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      rw [max_eq_left ht.le, Real.sqrt_mul (by norm_num)]
      field_simp
      linarith
    exact ((hsq.const_mul (2 * Real.sqrt 2 / 3)).congr_of_eventuallyEq heq).congr_deriv hval

private lemma hasDerivWithinAt_posPartEnergy_of_isPosPartWashburnSolOn {ω β α S : ℝ}
    {u : ℝ → ℝ} (hu : IsPosPartWashburnSolOn ω β α S u) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun t ↦ posPartEnergy (u t) (derivWithin u (Icc 0 S) t))
      (-(β / Real.sqrt ω) * derivWithin u (Icc 0 S) s ^ 2) (Icc 0 S) s := by
  let u' := derivWithin u (Icc 0 S)
  let u'' := derivWithin u' (Icc 0 S)
  have hd1 := hu.hasDerivWithinAt_first hs
  have hkin := ((hu.hasDerivWithinAt_second hs).pow 2).const_mul (1 / 2 : ℝ)
  have hpot := (hasDerivAt_posPartPotential (u s)).comp_hasDerivWithinAt s hd1
  have hcongr : (fun t ↦ posPartEnergy (u t) (u' t)) =
      fun t ↦ (1 / 2) * u' t ^ 2 - u t +
        (2 * Real.sqrt 2 / 3) * (max (u t) 0 * Real.sqrt (max (u t) 0)) := by
    ext t; exact posPartEnergy_eq_add (u t) (u' t)
  rw [hcongr]
  refine ((hkin.sub hd1).add hpot).congr_deriv ?_
  have hode := hu.2.2.2.2.2.2.2 s hs
  change u'' s + (β / Real.sqrt ω) * u' s + Real.sqrt (2 * max (u s) 0) = 1 at hode
  calc
    (1 / 2) * (2 * u' s ^ (2 - 1) * u'' s) - u' s + Real.sqrt (2 * max (u s) 0) * u' s
      = u' s * (u'' s + Real.sqrt (2 * max (u s) 0) - 1) := by ring
    _ = u' s * (-(β / Real.sqrt ω) * u' s) := by congr 1; linarith
    _ = -(β / Real.sqrt ω) * u' s ^ 2 := by ring

/-- Monotonicity of `posPartEnergy` along any positive-part Washburn solution on `[0, S]`. -/
theorem antitoneOn_posPartEnergy_of_isPosPartWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsPosPartWashburnSolOn ω β α S u) :
    AntitoneOn (fun t ↦ posPartEnergy (u t) (derivWithin u (Icc 0 S) t)) (Icc 0 S) := by
  have hω : 0 < ω := hu.2.1
  have hβ : 0 < β := hu.2.2.1
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 S)
    (fun s hs ↦ (hasDerivWithinAt_posPartEnergy_of_isPosPartWashburnSolOn hu hs).continuousWithinAt)
    (fun s hs ↦ (hasDerivWithinAt_posPartEnergy_of_isPosPartWashburnSolOn hu
      (interior_subset hs)).mono interior_subset) fun s _ ↦ ?_
  have hnonneg : 0 ≤ β / Real.sqrt ω * derivWithin u (Icc 0 S) s ^ 2 := by positivity
  linarith

private lemma washburnEnergy_init_eq {α : ℝ} (hα : 0 ≤ α) :
    washburnEnergy (α ^ 2 / 2) 0 = -(α ^ 2 / 2) * (1 - 2 * α / 3) := by
  rw [washburnEnergy_def, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; ring

/-- Value of `posPartEnergy` at `s = 0` for a positive-part Washburn solution. -/
theorem posPartEnergy_zero_of_isPosPartWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsPosPartWashburnSolOn ω β α S u) :
    posPartEnergy (u 0) (derivWithin u (Icc 0 S) 0) = -(α ^ 2 / 2) * (1 - 2 * α / 3) := by
  have hα : 0 ≤ α := hu.2.2.2.1
  rw [hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, posPartEnergy_of_nonneg (by positivity),
    washburnEnergy_init_eq hα]

/-- Every positive-part Washburn solution with `α ≤ 3 / 2` is nonnegative on `[0, S]`. -/
theorem nonneg_of_isPosPartWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsPosPartWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2) :
    ∀ s ∈ Icc 0 S, 0 ≤ u s := by
  intro s hs
  by_contra hneg
  push Not at hneg
  have h0_mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hu.1.le⟩
  have hle : posPartEnergy (u s) (derivWithin u (Icc 0 S) s) ≤
      posPartEnergy (u 0) (derivWithin u (Icc 0 S) 0) :=
    antitoneOn_posPartEnergy_of_isPosPartWashburnSolOn hu h0_mem hs hs.1
  rw [posPartEnergy_zero_of_isPosPartWashburnSolOn hu, posPartEnergy_of_nonpos hneg.le] at hle
  have hinit : -(α ^ 2 / 2) * (1 - 2 * α / 3) ≤ 0 := by
    have h1 : 0 ≤ α ^ 2 / 2 := by positivity
    have h2 : 0 ≤ 1 - 2 * α / 3 := by linarith
    nlinarith
  nlinarith [sq_nonneg (derivWithin u (Icc 0 S) s)]

/-- For `α ≤ 3 / 2`, transformed Washburn solutions and positive-part Washburn solutions on
`[0, S]` coincide. -/
theorem isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn {ω β α S : ℝ}
    (hα : α ≤ 3 / 2) (u : ℝ → ℝ) :
    IsTransformedWashburnSolOn ω β α S u ↔ IsPosPartWashburnSolOn ω β α S u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rcases hu with ⟨hS, hω, hβ, hα0, hnonneg, hcont, hu0, hu'0, hode⟩
    refine ⟨hS, hω, hβ, hα0, hcont, hu0, hu'0, fun s hs ↦ ?_⟩
    simpa [max_eq_left (hnonneg s hs)] using hode s hs
  · have hnonneg := nonneg_of_isPosPartWashburnSolOn hu hα
    rcases hu with ⟨hS, hω, hβ, hα0, hcont, hu0, hu'0, hode⟩
    refine ⟨hS, hω, hβ, hα0, hnonneg, hcont, hu0, hu'0, fun s hs ↦ ?_⟩
    simpa [max_eq_left (hnonneg s hs)] using hode s hs

end EnergyAndEquivalence

/-! ### 3. Regularized IVP, Uniform `C¹` Bound, and Volterra Representation -/

section RegularizedAndVolterra

/-- First-order phase-plane vector field for the `ε`-regularized positive-part Washburn
equation on `ℝ × ℝ`. -/
noncomputable def regVecField (ω β ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * max p.1 0 + ε))

/-- Defining formula for `CapillaryRiseWithSlip.regVecField`. -/
theorem regVecField_def (ω β ε : ℝ) (p : ℝ × ℝ) :
    regVecField ω β ε p =
      (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * max p.1 0 + ε)) :=
  rfl

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma abs_sqrt_two_max_add_sub_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |Real.sqrt (2 * max x 0 + ε) - Real.sqrt (2 * max y 0 + ε)| ≤
      (1 / Real.sqrt ε) * |x - y| := by
  set a := 2 * max x 0 + ε
  set b := 2 * max y 0 + ε
  have ha : ε ≤ a := by linarith [le_max_right x 0]
  have hb : ε ≤ b := by linarith [le_max_right y 0]
  have hsq_a : Real.sqrt ε ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsq_b : Real.sqrt ε ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
      Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt (hε.le.trans ha),
      Real.sq_sqrt (hε.le.trans hb)]
  have hab : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) =
      2 * |max x 0 - max y 0| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff,
      show a - b = 2 * (max x 0 - max y 0) by dsimp [a, b]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hle1 : |Real.sqrt a - Real.sqrt b| * (2 * Real.sqrt ε) ≤ 2 * |x - y| :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
      (hab.le.trans (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) (by norm_num)))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hsε]
  linarith

/-- For every `ε > 0`, `CapillaryRiseWithSlip.regVecField ω β ε` is globally Lipschitz on
`ℝ × ℝ`. -/
theorem lipschitzWith_regVecField (ω β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (max 1 (|β / Real.sqrt ω| + 1 / Real.sqrt ε)).toNNReal
      (regVecField ω β ε) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  set K := max 1 (|β / Real.sqrt ω| + 1 / Real.sqrt ε)
  have hK1 : 1 ≤ K := le_max_left _ _
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  rw [Real.coe_toNNReal K (zero_le_one.trans hK1), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le (h2.trans (le_mul_of_one_le_left dist_nonneg hK1)) ?_
  have hid :
      (1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * max p.1 0 + ε)) -
          (1 - (β / Real.sqrt ω) * q.2 - Real.sqrt (2 * max q.1 0 + ε)) =
        -(β / Real.sqrt ω) * (p.2 - q.2) -
          (Real.sqrt (2 * max p.1 0 + ε) - Real.sqrt (2 * max q.1 0 + ε)) := by ring
  have hreg :
      |(1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * max p.1 0 + ε)) -
          (1 - (β / Real.sqrt ω) * q.2 - Real.sqrt (2 * max q.1 0 + ε))| ≤
        (|β / Real.sqrt ω| + 1 / Real.sqrt ε) * dist p q := by
    rw [hid]
    calc
      |-(β / Real.sqrt ω) * (p.2 - q.2) -
          (Real.sqrt (2 * max p.1 0 + ε) - Real.sqrt (2 * max q.1 0 + ε))|
        ≤ |-(β / Real.sqrt ω) * (p.2 - q.2)| +
            |Real.sqrt (2 * max p.1 0 + ε) - Real.sqrt (2 * max q.1 0 + ε)| := abs_sub _ _
      _ = |β / Real.sqrt ω| * |p.2 - q.2| +
            |Real.sqrt (2 * max p.1 0 + ε) - Real.sqrt (2 * max q.1 0 + ε)| := by
          rw [abs_mul, abs_neg]
      _ ≤ |β / Real.sqrt ω| * dist p q + (1 / Real.sqrt ε) * |p.1 - q.1| := by
          gcongr; exact abs_sqrt_two_max_add_sub_le hε p.1 q.1
      _ ≤ |β / Real.sqrt ω| * dist p q + (1 / Real.sqrt ε) * dist p q := by gcongr
      _ = (|β / Real.sqrt ω| + 1 / Real.sqrt ε) * dist p q := by ring
  exact hreg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Global solution `u_ε : ℝ → ℝ` to the `ε`-regularized positive-part Washburn initial-value
problem constructed via `TauCeti.flowOfLipschitz` (for `ε > 0`, and `0` otherwise). -/
noncomputable def uReg (ω β α ε : ℝ) (s : ℝ) : ℝ :=
  if hε : 0 < ε then
    (TauCeti.flowOfLipschitz (regVecField ω β ε) (lipschitzWith_regVecField ω β hε) s
      (α ^ 2 / 2, 0)).1
  else 0

/-- Defining formula for `CapillaryRiseWithSlip.uReg`. -/
theorem uReg_def (ω β α ε s : ℝ) :
    uReg ω β α ε s =
      if hε : 0 < ε then
        (TauCeti.flowOfLipschitz (regVecField ω β ε) (lipschitzWith_regVecField ω β hε) s
          (α ^ 2 / 2, 0)).1
      else 0 :=
  rfl

private noncomputable def vReg (ω β α ε : ℝ) (s : ℝ) : ℝ :=
  if hε : 0 < ε then
    (TauCeti.flowOfLipschitz (regVecField ω β ε) (lipschitzWith_regVecField ω β hε) s
      (α ^ 2 / 2, 0)).2
  else 0

private lemma hasDerivAt_uReg_pair (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t ↦ (uReg ω β α ε t, vReg ω β α ε t))
      (regVecField ω β ε (uReg ω β α ε s, vReg ω β α ε s)) s := by
  have heq : (fun t ↦ (uReg ω β α ε t, vReg ω β α ε t)) =
      fun t ↦ TauCeti.flowOfLipschitz (regVecField ω β ε) (lipschitzWith_regVecField ω β hε) t
        (α ^ 2 / 2, 0) := by
    ext t <;> simp [uReg, vReg, hε]
  rw [heq]
  simpa [uReg, vReg, hε] using
    TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_regVecField ω β hε) (α ^ 2 / 2, 0) s

private lemma hasDerivAt_uReg (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (uReg ω β α ε) (vReg ω β α ε s) s :=
  (hasDerivAt_uReg_pair ω β α hε s).fst

private lemma deriv_uReg_eq_vReg (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deriv (uReg ω β α ε) = vReg ω β α ε := by
  ext s
  exact (hasDerivAt_uReg ω β α hε s).deriv

private lemma hasDerivAt_deriv_uReg (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (deriv (uReg ω β α ε))
      (1 - (β / Real.sqrt ω) * deriv (uReg ω β α ε) s -
        Real.sqrt (2 * max (uReg ω β α ε s) 0 + ε)) s := by
  rw [deriv_uReg_eq_vReg ω β α hε]
  exact (hasDerivAt_uReg_pair ω β α hε s).snd

/-- Initial height condition for `CapillaryRiseWithSlip.uReg` when `ε > 0`. -/
theorem uReg_zero (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) : uReg ω β α ε 0 = α ^ 2 / 2 := by
  simp [uReg, hε]

/-- Initial velocity condition for `CapillaryRiseWithSlip.uReg` when `ε > 0`. -/
theorem deriv_uReg_zero (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) : deriv (uReg ω β α ε) 0 = 0 := by
  simp [deriv_uReg_eq_vReg ω β α hε, vReg, hε]

/-- Regularized second-order ODE satisfied globally by `CapillaryRiseWithSlip.uReg` for `ε > 0`. -/
theorem uReg_ode (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (deriv (uReg ω β α ε)) s + (β / Real.sqrt ω) * deriv (uReg ω β α ε) s +
      Real.sqrt (2 * max (uReg ω β α ε s) 0 + ε) = 1 := by
  have hd := (hasDerivAt_deriv_uReg ω β α hε s).deriv
  linarith

/-- Global `C²` regularity of `CapillaryRiseWithSlip.uReg` for `ε > 0`. -/
theorem contDiff_uReg (ω β α : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (uReg ω β α ε) := by
  have hu_diff : Differentiable ℝ (uReg ω β α ε) :=
    fun s ↦ (hasDerivAt_uReg ω β α hε s).differentiableAt
  have hv_diff : Differentiable ℝ (deriv (uReg ω β α ε)) :=
    fun s ↦ (hasDerivAt_deriv_uReg ω β α hε s).differentiableAt
  have hv_cont_deriv : Continuous (deriv (deriv (uReg ω β α ε))) := by
    have heq : deriv (deriv (uReg ω β α ε)) =
        fun s ↦ 1 - (β / Real.sqrt ω) * deriv (uReg ω β α ε) s -
          Real.sqrt (2 * max (uReg ω β α ε s) 0 + ε) := by
      ext s
      exact (hasDerivAt_deriv_uReg ω β α hε s).deriv
    rw [heq]
    have hu_cont : Continuous (uReg ω β α ε) := hu_diff.continuous
    have hv_cont : Continuous (deriv (uReg ω β α ε)) := hv_diff.continuous
    fun_prop
  have hv_c1 : ContDiff ℝ 1 (deriv (uReg ω β α ε)) :=
    contDiff_one_iff_deriv.mpr ⟨hv_diff, hv_cont_deriv⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hu_diff, by simp, hv_c1⟩

/-- Uniform `C¹` Grönwall bound for `CapillaryRiseWithSlip.uReg` on `[0, S]` for `ε ∈ (0, 1]`. -/
theorem uReg_sq_add_deriv_sq_le (ω β α : ℝ) {S ε : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 S) :
    uReg ω β α ε s ^ 2 + deriv (uReg ω β α ε) s ^ 2 + 1 ≤
      ((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S) := by
  let g : ℝ → ℝ := fun t ↦ uReg ω β α ε t ^ 2 + deriv (uReg ω β α ε) t ^ 2 + 1
  let g' : ℝ → ℝ := fun t ↦
    2 * uReg ω β α ε t * deriv (uReg ω β α ε) t +
      2 * deriv (uReg ω β α ε) t *
        (1 - (β / Real.sqrt ω) * deriv (uReg ω β α ε) t -
          Real.sqrt (2 * max (uReg ω β α ε t) 0 + ε))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 := ((hasDerivAt_uReg ω β α hε t).congr_deriv
      (congrFun (deriv_uReg_eq_vReg ω β α hε) t).symm).pow 2
    have h2 := (hasDerivAt_deriv_uReg ω β α hε t).pow 2
    simpa [g, g', mul_assoc] using (h1.add h2).add_const 1
  have hg_le : ∀ t ∈ Ico 0 S, g' t ≤ -(-4) * g t := fun t _ ↦ by
    set u := uReg ω β α ε t
    set v := deriv (uReg ω β α ε) t
    set r := Real.sqrt (2 * max u 0 + ε)
    have hr_sq : r ^ 2 = 2 * max u 0 + ε := Real.sq_sqrt (by positivity)
    have hmax_le : max u 0 ≤ |u| := max_le (le_abs_self u) (abs_nonneg u)
    have h2u : 2 * |u| ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hvr : -2 * v * r ≤ v ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (v + r)]
    have huv : 2 * u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have h2v : 2 * v ≤ v ^ 2 + 1 := by nlinarith [sq_nonneg (v - 1)]
    have hdamp : 0 ≤ 2 * (β / Real.sqrt ω) * v ^ 2 := by positivity
    have hr_bound : r ^ 2 ≤ u ^ 2 + 2 := by linarith
    have hg'_expand : g' t = 2 * u * v + 2 * v - 2 * (β / Real.sqrt ω) * v ^ 2 - 2 * v * r := by
      dsimp [g', u, v, r]; ring
    have hg_expand : -(-4) * g t = 4 * u ^ 2 + 4 * v ^ 2 + 4 := by
      dsimp [g, u, v]; ring
    linarith [sq_nonneg u, sq_nonneg v]
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := g) (V' := g')
    (a := 0) (b := S) (lam := -4)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hg_le hs
  have hg0 : g 0 = (α ^ 2 / 2) ^ 2 + 1 := by
    simp [g, uReg_zero ω β α hε, deriv_uReg_zero ω β α hε]
  have hexp : Real.exp (-(-4 * (s - 0))) ≤ Real.exp (4 * S) := by
    rw [sub_zero, neg_mul, neg_neg]
    exact Real.exp_le_exp.mpr (by linarith [hs.2])
  calc
    g s ≤ g 0 * Real.exp (-(-4 * (s - 0))) := hcomp
    _ ≤ g 0 * Real.exp (4 * S) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S) := by rw [hg0]

private lemma abs_uReg_le (ω β α : ℝ) {S ε : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 S) :
    |uReg ω β α ε s| ≤ Real.sqrt (((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S)) := by
  have hbd := uReg_sq_add_deriv_sq_le ω β α hω hβ hε hε1 hs
  have hsq : uReg ω β α ε s ^ 2 ≤ ((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S) := by
    linarith [sq_nonneg (deriv (uReg ω β α ε) s)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma abs_deriv_uReg_le (ω β α : ℝ) {S ε : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 S) :
    |deriv (uReg ω β α ε) s| ≤ Real.sqrt (((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S)) := by
  have hbd := uReg_sq_add_deriv_sq_le ω β α hω hβ hε hε1 hs
  have hsq : deriv (uReg ω β α ε) s ^ 2 ≤ ((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S) := by
    linarith [sq_nonneg (uReg ω β α ε s)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Volterra integral kernel `(√ω / β) * (1 - exp (-(β / √ω) * d))` for the transformed
Washburn equation. -/
noncomputable def washburnKernel (ω β d : ℝ) : ℝ :=
  (Real.sqrt ω / β) * (1 - Real.exp (-(β / Real.sqrt ω) * d))

/-- Defining formula for `CapillaryRiseWithSlip.washburnKernel`. -/
theorem washburnKernel_def (ω β d : ℝ) :
    washburnKernel ω β d = (Real.sqrt ω / β) * (1 - Real.exp (-(β / Real.sqrt ω) * d)) :=
  rfl

@[simp, grind =]
theorem washburnKernel_zero (ω β : ℝ) : washburnKernel ω β 0 = 0 := by
  simp [washburnKernel]

@[continuity, fun_prop]
theorem continuous_washburnKernel (ω β : ℝ) : Continuous (washburnKernel ω β) := by
  have h : washburnKernel ω β =
      fun d ↦ (Real.sqrt ω / β) * (1 - Real.exp (-(β / Real.sqrt ω) * d)) :=
    funext (washburnKernel_def ω β)
  rw [h]
  fun_prop

private lemma washburnKernel_nonneg {ω β d : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hd : 0 ≤ d) :
    0 ≤ washburnKernel ω β d := by
  rw [washburnKernel_def]
  have h1 : Real.exp (-(β / Real.sqrt ω) * d) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) hd)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)

private lemma washburnKernel_le_div {ω β d : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    washburnKernel ω β d ≤ Real.sqrt ω / β := by
  rw [washburnKernel_def]
  have hexp : 0 ≤ Real.exp (-(β / Real.sqrt ω) * d) := (Real.exp_pos _).le
  have h2 : 0 ≤ Real.sqrt ω / β := by positivity
  nlinarith

/-- Volterra integral operator corresponding to the positive-part transformed Washburn equation. -/
noncomputable def washburnVolterra (ω β α : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  α ^ 2 / 2 + ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0))

/-- Defining formula for `CapillaryRiseWithSlip.washburnVolterra`. -/
theorem washburnVolterra_def (ω β α : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    washburnVolterra ω β α u s =
      α ^ 2 / 2 +
        ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0)) :=
  rfl

@[simp, grind =]
theorem washburnVolterra_zero (ω β α : ℝ) (u : ℝ → ℝ) :
    washburnVolterra ω β α u 0 = α ^ 2 / 2 := by
  simp [washburnVolterra]

/-- Regularized Volterra integral operator corresponding to `CapillaryRiseWithSlip.uReg`. -/
noncomputable def regVolterra (ω β α ε : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  α ^ 2 / 2 +
    ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0 + ε))

/-- Defining formula for `CapillaryRiseWithSlip.regVolterra`. -/
theorem regVolterra_def (ω β α ε : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    regVolterra ω β α ε u s =
      α ^ 2 / 2 +
        ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0 + ε)) :=
  rfl

@[simp, grind =]
theorem regVolterra_zero (ω β α ε : ℝ) (u : ℝ → ℝ) :
    regVolterra ω β α ε u 0 = α ^ 2 / 2 := by
  simp [regVolterra]

private lemma hasDerivWithinAt_primitive_Icc {S : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 S)) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun r ↦ ∫ t in (0 : ℝ)..r, f t) (f s) (Icc 0 S) s := by
  have hfact : Fact (s ∈ Icc 0 S) := ⟨hs⟩
  have hsub : uIcc 0 s ⊆ Icc 0 S := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hint : IntervalIntegrable f volume 0 s := (hf.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

private lemma hasDerivWithinAt_exp_mul (c : ℝ) (T : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) T s := by
  have h : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).exp
  exact h.hasDerivWithinAt

private lemma hasDerivWithinAt_volterraKernel_integral {ω β S : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 S))
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun r ↦ ∫ t in (0 : ℝ)..r, washburnKernel ω β (r - t) * f t)
      (Real.exp (-(β / Real.sqrt ω) * s) *
        ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * f t)
      (Icc 0 S) s := by
  set γ : ℝ := β / Real.sqrt ω
  let F₁ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, f t
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * f t
  let F₂ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g₂ t
  have hg₂_cont : ContinuousOn g₂ (Icc 0 S) := (Continuous.continuousOn (by fun_prop)).mul hf
  have hdexp : HasDerivWithinAt (fun r ↦ (Real.sqrt ω / β) * Real.exp (-γ * r))
      (-Real.exp (-γ * s)) (Icc 0 S) s := by
    refine ((hasDerivWithinAt_exp_mul (-γ) (Icc 0 S) s).const_mul (Real.sqrt ω / β)).congr_deriv ?_
    dsimp [γ]; have hω_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'; field_simp
  have hsub := ((hasDerivWithinAt_primitive_Icc hf hs).const_mul (Real.sqrt ω / β)).sub
    (hdexp.mul (hasDerivWithinAt_primitive_Icc hg₂_cont hs))
  have hcongr : EqOn (fun r ↦ ∫ t in (0 : ℝ)..r, washburnKernel ω β (r - t) * f t)
      (fun r ↦ (Real.sqrt ω / β) * F₁ r - (Real.sqrt ω / β) * Real.exp (-γ * r) * F₂ r)
      (Icc 0 S) := fun r hr ↦ by
    have hr_sub : uIcc 0 r ⊆ Icc 0 S := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have heq_int : (fun t ↦ washburnKernel ω β (r - t) * f t) =
        fun t ↦ (Real.sqrt ω / β) * f t - (Real.sqrt ω / β) * Real.exp (-γ * r) * g₂ t := by
      ext t; rw [washburnKernel_def, show -(β / Real.sqrt ω) * (r - t) = -γ * r + γ * t by
        dsimp [γ]; ring, Real.exp_add]; dsimp [g₂]; ring
    have hint_eq : ∫ t in (0 : ℝ)..r, washburnKernel ω β (r - t) * f t =
        ∫ t in (0 : ℝ)..r, ((Real.sqrt ω / β) * f t -
          (Real.sqrt ω / β) * Real.exp (-γ * r) * g₂ t) :=
      intervalIntegral.integral_congr fun t _ ↦ congrFun heq_int t
    dsimp only [F₁, F₂]
    rw [hint_eq, intervalIntegral.integral_sub ((hf.mono hr_sub).const_mul _).intervalIntegrable
      ((hg₂_cont.mono hr_sub).const_mul _).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (hsub.congr hcongr (hcongr hs)).congr_deriv ?_
  have hcancel : Real.exp (-γ * s) * g₂ s = f s := by
    dsimp [g₂]
    rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * s = 0 by ring, Real.exp_zero, one_mul]
  calc
    (Real.sqrt ω / β) * f s -
        (-Real.exp (-γ * s) * F₂ s + (Real.sqrt ω / β) * Real.exp (-γ * s) * g₂ s)
      = (Real.sqrt ω / β) * f s - (-Real.exp (-γ * s) * F₂ s + (Real.sqrt ω / β) * f s) := by
          rw [mul_assoc, hcancel]
    _ = Real.exp (-γ * s) * F₂ s := by ring

private lemma eq_const_zero_of_hasDerivWithinAt_zero_Icc {S : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 S)) (hφ0 : φ 0 = 0)
    (hderiv : ∀ s ∈ Icc 0 S, HasDerivWithinAt φ 0 (Icc 0 S) s) :
    ∀ s ∈ Icc 0 S, φ s = 0 := by
  have hmono : MonotoneOn φ (Icc 0 S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S) hcont
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn φ (Icc 0 S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 S) hcont
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  intro s hs
  have h0_mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  exact le_antisymm ((hanti h0_mem hs hs.1).trans_eq hφ0)
    (hφ0.symm.trans_le (hmono h0_mem hs hs.1))

private lemma integral_exp_and_volterra_of_ode {ω β S : ℝ} (hω : 0 < ω)
    (hβ : 0 < β) {u v f : ℝ → ℝ}
    (hu : ∀ s ∈ Icc 0 S, HasDerivWithinAt u (v s) (Icc 0 S) s)
    (hv : ∀ s ∈ Icc 0 S, HasDerivWithinAt v (f s - (β / Real.sqrt ω) * v s) (Icc 0 S) s)
    (hv0 : v 0 = 0) (hf : ContinuousOn f (Icc 0 S)) :
    (∀ s ∈ Icc 0 S, v s = Real.exp (-(β / Real.sqrt ω) * s) *
        ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * f t) ∧
      (∀ s ∈ Icc 0 S, u s = u 0 + ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * f t) := by
  set γ : ℝ := β / Real.sqrt ω
  let g : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * f t
  have hg_cont : ContinuousOn g (Icc 0 S) := (Continuous.continuousOn (by fun_prop)).mul hf
  let φ : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * v s - ∫ t in (0 : ℝ)..s, g t
  have hφ_deriv : ∀ s ∈ Icc 0 S, HasDerivWithinAt φ 0 (Icc 0 S) s := fun s hs ↦ by
    have hmul := (hasDerivWithinAt_exp_mul γ (Icc 0 S) s).mul (hv s hs)
    refine (hmul.sub (hasDerivWithinAt_primitive_Icc hg_cont hs)).congr_deriv ?_
    dsimp [g, γ]; ring
  have hφ_zero := eq_const_zero_of_hasDerivWithinAt_zero_Icc
    (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt) (by simp [φ, hv0]) hφ_deriv
  have hv_eq : ∀ s ∈ Icc 0 S, v s = Real.exp (-γ * s) * ∫ t in (0 : ℝ)..s, g t := by
    intro s hs
    have h1 : Real.exp (γ * s) * v s = ∫ t in (0 : ℝ)..s, g t := sub_eq_zero.mp (hφ_zero s hs)
    calc
      v s = Real.exp (-γ * s) * (Real.exp (γ * s) * v s) := by
            rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * s = 0 by ring,
              Real.exp_zero, one_mul]
      _ = Real.exp (-γ * s) * ∫ t in (0 : ℝ)..s, g t := by rw [h1]
  refine ⟨hv_eq, fun s hs ↦ ?_⟩
  let ψ : ℝ → ℝ := fun r ↦ u r - (u 0 + ∫ t in (0 : ℝ)..r, washburnKernel ω β (r - t) * f t)
  have hψ_deriv : ∀ r ∈ Icc 0 S, HasDerivWithinAt ψ 0 (Icc 0 S) r := fun r hr ↦ by
    have hvol := (hasDerivWithinAt_volterraKernel_integral hω hβ hf hr).const_add (u 0)
    refine ((hu r hr).sub hvol).congr_deriv ?_
    rw [hv_eq r hr, sub_self]
  exact sub_eq_zero.mp (eq_const_zero_of_hasDerivWithinAt_zero_Icc
    (fun r hr ↦ (hψ_deriv r hr).continuousWithinAt) (by simp [ψ]) hψ_deriv s hs)

/-- The regularized solution `CapillaryRiseWithSlip.uReg` satisfies the Volterra integral
equation `CapillaryRiseWithSlip.regVolterra` on `[0, S]`. -/
theorem uReg_eq_regVolterra {ω β α S ε : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hε : 0 < ε) :
    ∀ s ∈ Icc 0 S, uReg ω β α ε s = regVolterra ω β α ε (uReg ω β α ε) s := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * max (uReg ω β α ε t) 0 + ε)
  have hu_cont : Continuous (uReg ω β α ε) := (contDiff_uReg ω β α hε).continuous
  have hf_cont : ContinuousOn f (Icc 0 S) := (by fun_prop : Continuous f).continuousOn
  have hpair := integral_exp_and_volterra_of_ode hω hβ
    (u := uReg ω β α ε) (v := deriv (uReg ω β α ε)) (f := f)
    (fun s _ ↦ ((hasDerivAt_uReg ω β α hε s).congr_deriv
      (congrFun (deriv_uReg_eq_vReg ω β α hε) s).symm).hasDerivWithinAt)
    (fun s _ ↦ ((hasDerivAt_deriv_uReg ω β α hε s).congr_deriv
      (by dsimp [f]; ring)).hasDerivWithinAt)
    (deriv_uReg_zero ω β α hε) hf_cont
  intro s hs
  simpa [regVolterra_def, uReg_zero ω β α hε, f] using hpair.2 s hs

/-- Derivative formula (`eq::AA+`) for a continuous fixed point of
`CapillaryRiseWithSlip.washburnVolterra` on `[0, S]`. -/
theorem derivWithin_eq_of_eq_washburnVolterra {ω β α S : ℝ} (hS : 0 < S) (hω : 0 < ω)
    (hβ : 0 < β) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 S))
    (hvol : ∀ s ∈ Icc 0 S, u s = washburnVolterra ω β α u s) :
    ∀ s ∈ Icc 0 S,
      derivWithin u (Icc 0 S) s =
        Real.exp (-(β / Real.sqrt ω) * s) *
          ∫ t in (0 : ℝ)..s,
            Real.exp ((β / Real.sqrt ω) * t) * (1 - Real.sqrt (2 * max (u t) 0)) := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * max (u t) 0)
  have hf_cont : ContinuousOn f (Icc 0 S) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (hu.sup continuousOn_const)))
  intro s hs
  have hvol_deriv :=
    (hasDerivWithinAt_volterraKernel_integral hω hβ hf_cont hs).const_add (α ^ 2 / 2)
  have hu_deriv : HasDerivWithinAt u (Real.exp (-(β / Real.sqrt ω) * s) *
      ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * f t) (Icc 0 S) s :=
    hvol_deriv.congr (fun t ht ↦ hvol t ht) (hvol s hs)
  exact hu_deriv.derivWithin (uniqueDiffOn_Icc hS s hs)

/-- Any continuous fixed point of `CapillaryRiseWithSlip.washburnVolterra` on `[0, S]` is a `C²`
solution of the positive-part transformed Washburn IVP (`IsPosPartWashburnSolOn`). -/
theorem isPosPartWashburnSolOn_of_eq_washburnVolterra {ω β α S : ℝ} (hS : 0 < S) (hω : 0 < ω)
    (hβ : 0 < β) (hα : 0 ≤ α) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 S))
    (hvol : ∀ s ∈ Icc 0 S, u s = washburnVolterra ω β α u s) :
    IsPosPartWashburnSolOn ω β α S u := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * max (u t) 0)
  have hf_cont : ContinuousOn f (Icc 0 S) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (hu.sup continuousOn_const)))
  let v : ℝ → ℝ := fun s ↦
    Real.exp (-(β / Real.sqrt ω) * s) *
      ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * f t
  have hv_eq : EqOn (derivWithin u (Icc 0 S)) v (Icc 0 S) :=
    fun s hs ↦ derivWithin_eq_of_eq_washburnVolterra hS hω hβ hu hvol s hs
  have hv_deriv : ∀ s ∈ Icc 0 S,
      HasDerivWithinAt v (-(β / Real.sqrt ω) * v s + f s) (Icc 0 S) s := fun s hs ↦ by
    have hg_cont : ContinuousOn (fun t ↦ Real.exp ((β / Real.sqrt ω) * t) * f t) (Icc 0 S) :=
      (Continuous.continuousOn (by fun_prop)).mul hf_cont
    have hexp := hasDerivWithinAt_exp_mul (-(β / Real.sqrt ω)) (Icc 0 S) s
    refine (hexp.mul (hasDerivWithinAt_primitive_Icc hg_cont hs)).congr_deriv ?_
    have hcancel : Real.exp (-(β / Real.sqrt ω) * s) * (Real.exp ((β / Real.sqrt ω) * s) * f s) =
        f s := by
      rw [← mul_assoc, ← Real.exp_add, show -(β / Real.sqrt ω) * s + (β / Real.sqrt ω) * s = 0
        by ring, Real.exp_zero, one_mul]
    dsimp [v]; rw [mul_assoc, hcancel]; ring
  have hu_deriv : ∀ s ∈ Icc 0 S, HasDerivWithinAt u (v s) (Icc 0 S) s := fun s hs ↦
    ((hasDerivWithinAt_volterraKernel_integral hω hβ hf_cont hs).const_add (α ^ 2 / 2)).congr
      (fun t ht ↦ hvol t ht) (hvol s hs)
  have hu'_deriv : ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (derivWithin u (Icc 0 S)) (-(β / Real.sqrt ω) * v s + f s) (Icc 0 S) s :=
    fun s hs ↦ (hv_deriv s hs).congr hv_eq (hv_eq hs)
  have hv_cont : ContinuousOn v (Icc 0 S) := fun s hs ↦ (hv_deriv s hs).continuousWithinAt
  have hu''_eq : EqOn (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S))
      (fun s ↦ -(β / Real.sqrt ω) * v s + f s) (Icc 0 S) :=
    fun s hs ↦ (hu'_deriv s hs).derivWithin (uniqueDiffOn_Icc hS s hs)
  have hu''_cont : ContinuousOn (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S)) (Icc 0 S) :=
    ((continuousOn_const.mul hv_cont).add hf_cont).congr hu''_eq
  have hu'_c1 : ContDiffOn ℝ 1 (derivWithin u (Icc 0 S)) (Icc 0 S) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hS)).mpr
      ⟨fun s hs ↦ (hu'_deriv s hs).differentiableWithinAt, hu''_cont⟩
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 S) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hS)]
    exact ⟨fun s hs ↦ (hu_deriv s hs).differentiableWithinAt, by simp, hu'_c1⟩
  refine ⟨hS, hω, hβ, hα, hu_c2, ?_, ?_, fun s hs ↦ ?_⟩
  · rw [hvol 0 ⟨le_rfl, hS.le⟩, washburnVolterra_zero]
  · rw [hv_eq ⟨le_rfl, hS.le⟩]; simp [v]
  · rw [hu''_eq hs, hv_eq hs]; dsimp [f]; ring

private lemma integral_exp_and_volterra_of_isTransformedWashburnSolOn {ω β α S : ℝ}
    {u : ℝ → ℝ} (hu : IsTransformedWashburnSolOn ω β α S u) :
    (∀ s ∈ Icc 0 S, derivWithin u (Icc 0 S) s = Real.exp (-(β / Real.sqrt ω) * s) *
        ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * (1 - Real.sqrt (2 * u t))) ∧
      (∀ s ∈ Icc 0 S, u s = u 0 +
        ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * u t))) := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * u t)
  have hf_cont : ContinuousOn f (Icc 0 S) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul hu.2.2.2.2.2.1.continuousOn))
  have hv_ode : ∀ s ∈ Icc 0 S,
      HasDerivWithinAt (derivWithin u (Icc 0 S))
        (f s - (β / Real.sqrt ω) * derivWithin u (Icc 0 S) s) (Icc 0 S) s := fun s hs ↦ by
    have hode := hu.2.2.2.2.2.2.2.2 s hs
    refine (hu.hasDerivWithinAt_second hs).congr_deriv ?_
    dsimp [f]; linarith
  exact integral_exp_and_volterra_of_ode hu.2.1 hu.2.2.1
    (fun s hs ↦ hu.hasDerivWithinAt_first hs) hv_ode hu.2.2.2.2.2.2.2.1 hf_cont

/-- Forward derivative identity (`eq::AA+`) satisfied by any `IsTransformedWashburnSolOn` on
`[0, S]`. -/
theorem derivWithin_eq_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) :
    ∀ s ∈ Icc 0 S,
      derivWithin u (Icc 0 S) s =
        Real.exp (-(β / Real.sqrt ω) * s) *
          ∫ t in (0 : ℝ)..s, Real.exp ((β / Real.sqrt ω) * t) * (1 - Real.sqrt (2 * u t)) :=
  (integral_exp_and_volterra_of_isTransformedWashburnSolOn hu).1

/-- Forward Volterra integral representation (`eq::AA`) satisfied by any
`IsTransformedWashburnSolOn` on `[0, S]`. -/
theorem eq_washburnVolterra_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) :
    ∀ s ∈ Icc 0 S, u s = washburnVolterra ω β α u s := by
  intro s hs
  rw [washburnVolterra_def, ← hu.2.2.2.2.2.2.1]
  have heq_int :
      (∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0))) =
        ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * u t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs.1] at ht
    rw [max_eq_left (hu.2.2.2.2.1 t ⟨ht.1, ht.2.trans hs.2⟩)]
  rw [heq_int]
  exact (integral_exp_and_volterra_of_isTransformedWashburnSolOn hu).2 s hs

end RegularizedAndVolterra

/-! ### 4. Arzelà–Ascoli Compactness and Global-Interval Existence -/

section Existence

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (abs_nonneg _)]
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rwa [abs_sub_comm, sub_sq_comm]
  have hsqrt_le : b ≤ Real.sqrt a * Real.sqrt b := by
    calc
      b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg b)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  calc
    (Real.sqrt a - Real.sqrt b) ^ 2
      = Real.sqrt a ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 := by ring
    _ = a - 2 * (Real.sqrt a * Real.sqrt b) + b := by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ a - 2 * b + b := by linarith
    _ = a - b := by ring

private lemma dist_sqrt_two_max_le {ε x y : ℝ} (hε : 0 ≤ ε) :
    |Real.sqrt (2 * max x 0 + ε) - Real.sqrt (2 * max y 0)| ≤
      Real.sqrt (2 * |x - y| + ε) := by
  have ha : 0 ≤ 2 * max x 0 + ε := by positivity
  have hb : 0 ≤ 2 * max y 0 := by positivity
  have h1 := abs_sqrt_sub_sqrt_le ha hb
  have hdiff : |2 * max x 0 + ε - 2 * max y 0| ≤ 2 * |x - y| + ε := by
    calc
      |2 * max x 0 + ε - 2 * max y 0|
        = |2 * (max x 0 - max y 0) + ε| := by congr 1; ring
      _ ≤ |2 * (max x 0 - max y 0)| + |ε| := abs_add_le _ _
      _ = 2 * |max x 0 - max y 0| + ε := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hε]
      _ ≤ 2 * |x - y| + ε := by
          linarith [mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) (by norm_num : (0 : ℝ) ≤ 2)]
  exact h1.trans (Real.sqrt_le_sqrt hdiff)

/-- Existence of a `C²` positive-part solution on `[0, S]` for any `S > 0`, `ω > 0`, `β > 0`,
and `α ≥ 0`. -/
theorem exists_isPosPartWashburnSolOn {ω β α S : ℝ} (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β)
    (hα : 0 ≤ α) :
    ∃ u : ℝ → ℝ, IsPosPartWashburnSolOn ω β α S u := by
  let eps : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n ↦ by
    dsimp [eps]; rw [div_le_one (by positivity)]; linarith
  have heps_tendsto : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let M : ℝ := ((α ^ 2 / 2) ^ 2 + 1) * Real.exp (4 * S)
  let C : ℝ := Real.sqrt M
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  let F : ℕ → C(Icc (0 : ℝ) S, ℝ) := fun n ↦
    ⟨fun s ↦ uReg ω β α (eps n) s,
      (contDiff_uReg ω β α (heps_pos n)).continuous.comp continuous_subtype_val⟩
  have hF_bd : ∀ n : ℕ, ∀ s : Icc (0 : ℝ) S, F n s ∈ Icc (-C) C := fun n s ↦
    abs_le.mp (abs_uReg_le ω β α hω hβ (heps_pos n) (heps_le n) s.2)
  have hF_lip : ∀ n : ℕ, LipschitzWith C.toNNReal (fun s : Icc (0 : ℝ) S ↦ F n s) := by
    intro n
    have hlipOn : LipschitzOnWith C.toNNReal (uReg ω β α (eps n)) (Icc 0 S) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 S)
        (fun s _ ↦ ((hasDerivAt_uReg ω β α (heps_pos n) s).congr_deriv
          (congrFun (deriv_uReg_eq_vReg ω β α (heps_pos n)) s).symm).hasDerivWithinAt)
        fun s hs ↦ ?_
      change ‖deriv (uReg ω β α (eps n)) s‖₊ ≤ C.toNNReal
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal C hC_nonneg]
      exact abs_deriv_uReg_le ω β α hω hβ (heps_pos n) (heps_le n) hs
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Subtype.dist_eq]
    simpa [F, Real.coe_toNNReal C hC_nonneg] using hlipOn.dist_le_mul x x.2 y y.2
  have hF_equi : Equicontinuous fun n ↦ ⇑(F n) :=
    Metric.equicontinuous_of_continuity_modulus (fun h ↦ C * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C) _ fun x y n ↦ by
        simpa [Real.coe_toNNReal C hC_nonneg] using (hF_lip n).dist_le_mul x y
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi
      fun s ↦ ⟨Icc (-C) C, isCompact_Icc, fun n ↦ hF_bd n s⟩).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif : TendstoUniformly (fun n (s : Icc (0 : ℝ) S) ↦ F (φ n) s) g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  let u : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 S hS.le s)
  have hu_cont : Continuous u := g.continuous.comp continuous_projIcc
  have hu_eq : ∀ s (hs : s ∈ Icc 0 S), u s = g ⟨s, hs⟩ := fun s hs ↦ by
    dsimp [u]; rw [Set.projIcc_of_mem hS.le hs]
  have hvol : ∀ s ∈ Icc 0 S, u s = washburnVolterra ω β α u s := by
    intro s hs
    have hlhs : Tendsto (fun n ↦ uReg ω β α (eps (φ n)) s) atTop (𝓝 (u s)) := by
      rw [hu_eq s hs]
      exact hunif.tendsto_at ⟨s, hs⟩
    have hrhs : Tendsto (fun n ↦ regVolterra ω β α (eps (φ n)) (uReg ω β α (eps (φ n))) s)
        atTop (𝓝 (washburnVolterra ω β α u s)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      set K : ℝ := Real.sqrt ω / β
      have hK_pos : 0 < K := by positivity
      set η : ℝ := δ / (S * K + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
        ((Metric.tendstoUniformly_iff.1 hunif) (η ^ 2 / 4) (by positivity))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 (heps_tendsto.comp hφ.tendsto_atTop))
        (η ^ 2 / 2) (by positivity)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      let fn : ℝ → ℝ := fun t ↦
        washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (uReg ω β α (eps (φ n)) t) 0 +
          eps (φ n)))
      let f0 : ℝ → ℝ := fun t ↦
        washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (u t) 0))
      have hfn_cont : Continuous fn := by
        have huc := (contDiff_uReg ω β α (heps_pos (φ n))).continuous
        fun_prop
      have hf0_cont : Continuous f0 := by fun_prop
      have hsub_eq :
          regVolterra ω β α (eps (φ n)) (uReg ω β α (eps (φ n))) s -
            washburnVolterra ω β α u s =
          ∫ t in (0 : ℝ)..s, (fn t - f0 t) := by
        rw [regVolterra_def, washburnVolterra_def, add_sub_add_left_eq_sub,
          intervalIntegral.integral_sub (hfn_cont.intervalIntegrable 0 s)
            (hf0_cont.intervalIntegrable 0 s)]
      have hbound : ∀ t ∈ uIoc 0 s, ‖fn t - f0 t‖ ≤ K * η := fun t ht ↦ by
        rw [uIoc_of_le hs.1] at ht
        have ht_mem : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.trans hs.2⟩
        have hker_nonneg : 0 ≤ washburnKernel ω β (s - t) :=
          washburnKernel_nonneg hω hβ (sub_nonneg.mpr ht.2)
        have hker_le : washburnKernel ω β (s - t) ≤ K := washburnKernel_le_div hω hβ
        have hdiff_u : |uReg ω β α (eps (φ n)) t - u t| < η ^ 2 / 4 := by
          have hd := hN₁ n hn1 ⟨t, ht_mem⟩
          rw [Real.dist_eq, abs_sub_comm] at hd
          simpa [F, hu_eq t ht_mem] using hd
        have heps_n : eps (φ n) < η ^ 2 / 2 := by
          have hd := hN₂ n hn2
          rw [Function.comp_apply, Real.dist_eq, sub_zero,
            abs_of_pos (heps_pos (φ n))] at hd
          exact hd
        have hsqrt_le : |Real.sqrt (2 * max (uReg ω β α (eps (φ n)) t) 0 + eps (φ n)) -
            Real.sqrt (2 * max (u t) 0)| ≤ η := by
          have h1 := dist_sqrt_two_max_le (x := uReg ω β α (eps (φ n)) t) (y := u t)
            (heps_pos (φ n)).le
          have h2 : 2 * |uReg ω β α (eps (φ n)) t - u t| + eps (φ n) ≤ η ^ 2 := by linarith
          exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hη_pos.le))
        have hfn_sub : fn t - f0 t = washburnKernel ω β (s - t) *
            (Real.sqrt (2 * max (u t) 0) -
              Real.sqrt (2 * max (uReg ω β α (eps (φ n)) t) 0 + eps (φ n))) := by
          dsimp [fn, f0]; ring
        rw [Real.norm_eq_abs, hfn_sub, abs_mul, abs_of_nonneg hker_nonneg, abs_sub_comm]
        exact mul_le_mul hker_le hsqrt_le (abs_nonneg _) hK_pos.le
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.dist_eq, hsub_eq, ← Real.norm_eq_abs]
      refine hint_bd.trans_lt ?_
      rw [sub_zero, abs_of_nonneg hs.1]
      have hmul : K * η * s ≤ K * η * S :=
        mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hK_pos.le hη_pos.le)
      have hlt : K * η * S < δ := by
        dsimp [η]
        have hden : 0 < S * K + 1 := by positivity
        calc
          K * (δ / (S * K + 1)) * S = δ * (S * K / (S * K + 1)) := by ring
          _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hδ
          _ = δ := mul_one δ
      linarith
    have heq_seq : (fun n ↦ uReg ω β α (eps (φ n)) s) =
        fun n ↦ regVolterra ω β α (eps (φ n)) (uReg ω β α (eps (φ n))) s := by
      ext n
      exact uReg_eq_regVolterra hω hβ (heps_pos (φ n)) s hs
    exact tendsto_nhds_unique hlhs (heq_seq ▸ hrhs)
  exact ⟨u, isPosPartWashburnSolOn_of_eq_washburnVolterra hS hω hβ hα hu_cont.continuousOn hvol⟩

/-- Existence of a nonnegative `C²` solution on `[0, S]` to the transformed Washburn initial-value
problem for any `S > 0`, `ω > 0`, `β > 0`, and `α ∈ [0, 3 / 2]`. -/
theorem exists_isTransformedWashburnSolOn {ω β α S : ℝ} (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    ∃ u : ℝ → ℝ, IsTransformedWashburnSolOn ω β α S u := by
  obtain ⟨u, hu⟩ := exists_isPosPartWashburnSolOn hS hω hβ hα0
  exact ⟨u, (isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn hα1 u).mpr hu⟩

end Existence

/-! ### 5. Energy Monotonicity, Strict Negativity, and Solution Bounds -/

section EnergyBounds

/-- Monotonicity of `CapillaryRiseWithSlip.washburnEnergy` along any transformed Washburn
solution on `[0, S]`. -/
theorem antitoneOn_washburnEnergy_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) :
    AntitoneOn (fun t ↦ washburnEnergy (u t) (derivWithin u (Icc 0 S) t)) (Icc 0 S) := by
  rcases hu with ⟨hS, hω, hβ, hα0, hnonneg, hcont, hu0, hu'0, hode⟩
  have hpos : IsPosPartWashburnSolOn ω β α S u := by
    refine ⟨hS, hω, hβ, hα0, hcont, hu0, hu'0, fun s hs ↦ ?_⟩
    simpa [max_eq_left (hnonneg s hs)] using hode s hs
  have hanti := antitoneOn_posPartEnergy_of_isPosPartWashburnSolOn hpos
  intro a ha b hb hab
  have h1 := hanti ha hb hab
  simpa only [posPartEnergy_of_nonneg (hnonneg a ha),
    posPartEnergy_of_nonneg (hnonneg b hb)] using h1

/-- Initial value of `CapillaryRiseWithSlip.washburnEnergy` at `s = 0` along a transformed
Washburn solution. -/
theorem washburnEnergy_zero_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) :
    washburnEnergy (u 0) (derivWithin u (Icc 0 S) 0) = -(α ^ 2 / 2) * (1 - 2 * α / 3) := by
  rw [hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1]
  exact washburnEnergy_init_eq hu.2.2.2.1

private lemma washburnEnergy_neg_of_init_zero {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    (hinit : -(α ^ 2 / 2) * (1 - 2 * α / 3) = 0)
    {s : ℝ} (hs : s ∈ Ioc 0 S) :
    washburnEnergy (u s) (derivWithin u (Icc 0 S) s) < 0 := by
  have hs0 : 0 < s := hs.1
  have hs_mem : s ∈ Icc 0 S := ⟨hs0.le, hs.2⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hu.1.le⟩
  have hanti := antitoneOn_washburnEnergy_of_isTransformedWashburnSolOn hu
  by_contra hnot
  push Not at hnot
  have hE_zero : ∀ t ∈ Icc 0 s,
      washburnEnergy (u t) (derivWithin u (Icc 0 S) t) = 0 := fun t ht ↦ by
    have ht_mem : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans hs.2⟩
    have ht_le : (fun r ↦ washburnEnergy (u r) (derivWithin u (Icc 0 S) r)) t ≤
        (fun r ↦ washburnEnergy (u r) (derivWithin u (Icc 0 S) r)) 0 :=
      hanti h0_mem ht_mem ht.1
    dsimp only at ht_le
    rw [washburnEnergy_zero_of_isTransformedWashburnSolOn hu, hinit] at ht_le
    exact le_antisymm ht_le (hnot.trans (hanti ht_mem hs_mem ht.2))
  have hpos : IsPosPartWashburnSolOn ω β α S u :=
    (isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn hα u).mp hu
  have hu'_zero : ∀ t ∈ Ioo 0 s, derivWithin u (Icc 0 S) t = 0 := fun t ht ↦ by
    have ht_mem : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.le.trans hs.2⟩
    have hd_pos := hasDerivWithinAt_posPartEnergy_of_isPosPartWashburnSolOn hpos ht_mem
    have hd_eq : (fun r ↦ posPartEnergy (u r) (derivWithin u (Icc 0 S) r)) =ᶠ[𝓝 t]
        fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      have hr_mem : r ∈ Icc 0 S := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      rw [posPartEnergy_of_nonneg (hu.2.2.2.2.1 r hr_mem)]
      exact hE_zero r ⟨hr.1.le, hr.2.le⟩
    have hd1 := hd_pos.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))
    have hd2 : HasDerivAt (fun r ↦ posPartEnergy (u r) (derivWithin u (Icc 0 S) r)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hd_eq
    have hmul := hd1.unique hd2
    have hω := hu.2.1
    have hβ := hu.2.2.1
    by_contra hne
    have hpos_sq : 0 < (β / Real.sqrt ω) * derivWithin u (Icc 0 S) t ^ 2 :=
      mul_pos (by positivity) (sq_pos_iff.mpr hne)
    linarith
  let s₁ := s / 2
  have hs₁ : s₁ ∈ Ioo 0 s := ⟨half_pos hs0, half_lt_self hs0⟩
  have hs₁_mem : s₁ ∈ Icc 0 S := ⟨hs₁.1.le, hs₁.2.le.trans hs.2⟩
  have hu'_at_s₁ : derivWithin u (Icc 0 S) s₁ = 0 := hu'_zero s₁ hs₁
  have hu''_at_s₁ : derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S) s₁ = 0 := by
    have hd := (hu.hasDerivWithinAt_second hs₁_mem).hasDerivAt
      (Icc_mem_nhds hs₁.1 (hs₁.2.trans_le hs.2))
    have hd0 : HasDerivAt (derivWithin u (Icc 0 S)) 0 s₁ :=
      (hasDerivAt_const s₁ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs₁) fun r hr ↦ hu'_zero r hr)
    rw [← hd.deriv]
    exact hd0.deriv
  have hus₁ : u s₁ = α ^ 2 / 2 := by
    have hu_cont : ContinuousOn u (Icc 0 s₁) :=
      hu.2.2.2.2.2.1.continuousOn.mono (Icc_subset_Icc_right (hs₁.2.le.trans hs.2))
    have hu_mvt : ∀ t ∈ Ioo 0 s₁, HasDerivAt u 0 t := fun t ht ↦ by
      have ht_oo : t ∈ Ioo 0 s := ⟨ht.1, ht.2.trans hs₁.2⟩
      have hd := (hu.hasDerivWithinAt_first ⟨ht.1.le, ht_oo.2.le.trans hs.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht_oo.2.trans_le hs.2))
      rwa [hu'_zero t ht_oo] at hd
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ (0 : ℝ)) hs₁.1 hu_cont hu_mvt
    have hdiv : (u s₁ - u 0) / (s₁ - 0) = 0 := hc.symm
    rw [div_eq_zero_iff, sub_zero, sub_eq_zero] at hdiv
    rcases hdiv with h | h
    · exact h.trans hu.2.2.2.2.2.2.1
    · linarith [hs₁.1]
  have hode := hu.2.2.2.2.2.2.2.2 s₁ hs₁_mem
  rw [hu''_at_s₁, hu'_at_s₁, hus₁] at hode
  have hsq_eq : Real.sqrt (2 * (α ^ 2 / 2)) = α := by
    rw [show (2 : ℝ) * (α ^ 2 / 2) = α ^ 2 by ring, Real.sqrt_sq hu.2.2.2.1]
  rw [hsq_eq] at hode
  have hα_eq : α = 1 := by linarith
  subst hα_eq
  norm_num at hinit

/-- Strict negativity of `CapillaryRiseWithSlip.washburnEnergy` on `(0, S]` along any
transformed Washburn solution with `α ∈ [0, 3 / 2]`. -/
theorem washburnEnergy_neg_of_mem_Ioc {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Ioc 0 S) :
    washburnEnergy (u s) (derivWithin u (Icc 0 S) s) < 0 := by
  have hinit_le : -(α ^ 2 / 2) * (1 - 2 * α / 3) ≤ 0 := by
    have h1 : 0 ≤ α ^ 2 / 2 := by positivity
    have h2 : 0 ≤ 1 - 2 * α / 3 := by linarith
    nlinarith
  rcases lt_or_eq_of_le hinit_le with hlt | heq
  · have hs_mem : s ∈ Icc 0 S := ⟨hs.1.le, hs.2⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hu.1.le⟩
    have hle := antitoneOn_washburnEnergy_of_isTransformedWashburnSolOn hu h0_mem hs_mem hs.1.le
    dsimp only at hle
    rw [washburnEnergy_zero_of_isTransformedWashburnSolOn hu] at hle
    exact hle.trans_lt hlt
  · exact washburnEnergy_neg_of_init_zero hu hα heq hs

private lemma pos_and_lt_nine_eighths_of_washburnEnergy_neg {x y : ℝ} (hx : 0 ≤ x)
    (hE : washburnEnergy x y < 0) :
    0 < x ∧ x < 9 / 8 := by
  rw [washburnEnergy_def] at hE
  have hy_nonneg : 0 ≤ (1 / 2 : ℝ) * y ^ 2 := by positivity
  have hpot : -x + (2 * Real.sqrt 2 / 3) * (x * Real.sqrt x) < 0 := by linarith
  have hx_pos : 0 < x := by
    rcases hx.eq_or_lt with rfl | hx_lt
    · simp at hpot
    · exact hx_lt
  refine ⟨hx_pos, ?_⟩
  by_contra hge
  push Not at hge
  have hsqrt : 3 / (2 * Real.sqrt 2) ≤ Real.sqrt x := by
    have hsq : (3 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / (2 * Real.sqrt 2)), hsq]
    exact Real.sqrt_le_sqrt hge
  have hprod : 1 ≤ (2 * Real.sqrt 2 / 3) * Real.sqrt x := by
    have hinv : (2 * Real.sqrt 2 / 3) * (3 / (2 * Real.sqrt 2)) = 1 := by
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    calc
      1 = (2 * Real.sqrt 2 / 3) * (3 / (2 * Real.sqrt 2)) := hinv.symm
      _ ≤ (2 * Real.sqrt 2 / 3) * Real.sqrt x := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hge_x : x ≤ (2 * Real.sqrt 2 / 3) * (x * Real.sqrt x) := by
    calc
      x = x * 1 := (mul_one x).symm
      _ ≤ x * ((2 * Real.sqrt 2 / 3) * Real.sqrt x) := mul_le_mul_of_nonneg_left hprod hx
      _ = (2 * Real.sqrt 2 / 3) * (x * Real.sqrt x) := by ring
  linarith

/-- Strict positivity on `(0, S]` for any transformed Washburn solution with `α ∈ [0, 3 / 2]`. -/
theorem pos_of_mem_Ioc_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Ioc 0 S) :
    0 < u s :=
  (pos_and_lt_nine_eighths_of_washburnEnergy_neg (hu.2.2.2.2.1 s ⟨hs.1.le, hs.2⟩)
    (washburnEnergy_neg_of_mem_Ioc hu hα hs)).1

/-- Strict positivity on `[0, S]` for any transformed Washburn solution with `α ∈ (0, 3 / 2]`. -/
theorem pos_of_mem_Icc_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα0 : 0 < α) (hα1 : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    0 < u s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hu.2.2.2.2.2.2.1]; positivity
  · exact pos_of_mem_Ioc_of_isTransformedWashburnSolOn hu hα1 ⟨hs_pos, hs.2⟩

/-- Strict upper bound `u(s) < 9 / 8` on `(0, S]` for any transformed Washburn solution with
`α ∈ [0, 3 / 2]`. -/
theorem lt_nine_eighths_of_mem_Ioc_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Ioc 0 S) :
    u s < 9 / 8 :=
  (pos_and_lt_nine_eighths_of_washburnEnergy_neg (hu.2.2.2.2.1 s ⟨hs.1.le, hs.2⟩)
    (washburnEnergy_neg_of_mem_Ioc hu hα hs)).2

/-- Strict upper bound `u(s) < 9 / 8` on `[0, S]` for any transformed Washburn solution with
`α ∈ [0, 3 / 2)`. -/
theorem lt_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα1 : α < 3 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    u s < 9 / 8 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hu.2.2.2.2.2.2.1]; nlinarith [hu.2.2.2.1]
  · exact lt_nine_eighths_of_mem_Ioc_of_isTransformedWashburnSolOn hu hα1.le ⟨hs_pos, hs.2⟩

/-- Upper bound `u(s) ≤ 9 / 8` on `[0, S]` for any transformed Washburn solution with
`α ∈ [0, 3 / 2]`. -/
theorem le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    u s ≤ 9 / 8 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hu.2.2.2.2.2.2.1]; nlinarith [hu.2.2.2.1]
  · exact (lt_nine_eighths_of_mem_Ioc_of_isTransformedWashburnSolOn hu hα ⟨hs_pos, hs.2⟩).le

/-- Uniform derivative bound `|u'(s)| ≤ S` on `[0, S]` for any transformed Washburn solution with
`α ∈ [0, 3 / 2]`. -/
theorem abs_derivWithin_le_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hα : α ≤ 3 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    |derivWithin u (Icc 0 S) s| ≤ S := by
  rw [derivWithin_eq_of_isTransformedWashburnSolOn hu s hs]
  have hω : 0 < ω := hu.2.1
  have hβ : 0 < β := hu.2.2.1
  have hu_cont : ContinuousOn u (Icc 0 S) := hu.2.2.2.2.2.1.continuousOn
  have hfun_cont : ContinuousOn
      (fun t ↦ Real.exp ((β / Real.sqrt ω) * t) * (1 - Real.sqrt (2 * u t))) (Icc 0 S) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.sub
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hu_cont)))
  rw [← intervalIntegral.integral_const_mul]
  have hbound : ∀ t ∈ uIoc 0 s,
      ‖Real.exp (-(β / Real.sqrt ω) * s) *
          (Real.exp ((β / Real.sqrt ω) * t) * (1 - Real.sqrt (2 * u t)))‖ ≤ (1 : ℝ) := by
    intro t ht
    rw [uIoc_of_le hs.1] at ht
    have ht_mem : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.trans hs.2⟩
    have hut_le : u t ≤ 9 / 8 :=
      le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn hu hα ht_mem
    have hsqrt_le : Real.sqrt (2 * u t) ≤ 3 / 2 := by
      calc
        Real.sqrt (2 * u t) ≤ Real.sqrt (2 * (9 / 8)) := Real.sqrt_le_sqrt (by linarith)
        _ = 3 / 2 := by
          rw [show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have habs_factor : |1 - Real.sqrt (2 * u t)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith [Real.sqrt_nonneg (2 * u t)]⟩
    have hexp_eq : Real.exp (-(β / Real.sqrt ω) * s) * Real.exp ((β / Real.sqrt ω) * t) =
        Real.exp (-(β / Real.sqrt ω) * (s - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(β / Real.sqrt ω) * (s - t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ (β / Real.sqrt ω) * (s - t) := mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
      linarith
    rw [Real.norm_eq_abs, ← mul_assoc, hexp_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-(β / Real.sqrt ω) * (s - t)) * |1 - Real.sqrt (2 * u t)|
        ≤ 1 * 1 := mul_le_mul hexp_le habs_factor (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hs.1), sub_zero] at hnorm_le
  exact hnorm_le.trans hs.2

end EnergyBounds

/-! ### 6. Concrete Equilibrium and Non-Constant Witnesses -/

section Witnesses

/-- The constant equilibrium height `u ≡ 1 / 2` solves the transformed Washburn initial-value
problem on `[0, S]` at `α = 1` for every `ω > 0`, `β > 0`, and `S > 0`. -/
theorem equilibrium_isTransformedWashburnSolOn {ω β S : ℝ} (hS : 0 < S) (hω : 0 < ω)
    (hβ : 0 < β) :
    IsTransformedWashburnSolOn ω β 1 S (fun _ ↦ 1 / 2) := by
  have hc : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 S) := contDiffOn_const
  have hd1 : ∀ s ∈ Icc 0 S, derivWithin (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 S) s = 0 := fun s hs ↦
    (hasDerivWithinAt_const s (Icc 0 S) (1 / 2 : ℝ)).derivWithin (uniqueDiffOn_Icc hS s hs)
  have hd2 : ∀ s ∈ Icc 0 S,
      derivWithin (derivWithin (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 S)) (Icc 0 S) s = 0 :=
    fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 S) (0 : ℝ)).congr
      (fun t ht ↦ hd1 t ht) (hd1 s hs)).derivWithin (uniqueDiffOn_Icc hS s hs)
  refine ⟨hS, hω, hβ, zero_le_one, fun _ _ ↦ by norm_num, hc, by norm_num,
    hd1 0 ⟨le_rfl, hS.le⟩, fun s hs ↦ ?_⟩
  rw [hd2 s hs, hd1 s hs]
  norm_num

/-- Non-constant existence and sharp-bound witness at `(ω, β, α, S) = (1, 1 / 2, 1 / 4, 1)`:
there exists a non-constant `C²` solution `u` on `[0, 1]` satisfying `0 < u s < 9 / 8` and
`|u'(s)| ≤ 1` throughout `[0, 1]`. -/
theorem exists_nonconst_isTransformedWashburnSolOn_witness :
    ∃ u : ℝ → ℝ,
      IsTransformedWashburnSolOn 1 (1 / 2) (1 / 4) 1 u ∧
        (∃ s ∈ Icc (0 : ℝ) 1, u s ≠ u 0) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, 0 < u s ∧ u s < 9 / 8) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) s| ≤ 1) := by
  obtain ⟨u, hu⟩ := exists_isTransformedWashburnSolOn
    (ω := 1) (β := 1 / 2) (α := 1 / 4) (S := 1)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, hu, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra hconst
    push Not at hconst
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hd1_eq : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t = 0 := fun t ht ↦
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (u 0)).congr
        (fun r hr ↦ hconst r hr) (hconst t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)
    have hd1 : derivWithin u (Icc 0 1) (1 / 2) = 0 := hd1_eq (1 / 2) hhalf
    have hd2 : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) (1 / 2) = 0 :=
      ((hasDerivWithinAt_const (1 / 2 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr
        (fun t ht ↦ hd1_eq t ht) hd1).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hhalf)
    have hode := hu.2.2.2.2.2.2.2.2 (1 / 2) hhalf
    rw [hd2, hd1, hconst (1 / 2) hhalf, hu.2.2.2.2.2.2.1] at hode
    have hsq : Real.sqrt (2 * ((1 / 4 : ℝ) ^ 2 / 2)) = 1 / 4 := by
      rw [show (2 : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2) = (1 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsq] at hode
    norm_num at hode
  · exact ⟨pos_of_mem_Icc_of_isTransformedWashburnSolOn hu (by norm_num) (by norm_num) hs,
      lt_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn hu (by norm_num) hs⟩
  · exact abs_derivWithin_le_of_isTransformedWashburnSolOn hu (by norm_num) hs

end Witnesses

end CapillaryRiseWithSlip
