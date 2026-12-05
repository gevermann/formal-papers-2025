module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction

/-!
# Definitions for Peridynamic Fractional $A$-Energies and Matuszewska Growth at Zero

Foundational definitions for the local $\Delta_2^0$ and $\Delta_2^\infty$ conditions, the
Matuszewska function at zero, rapid decay at zero, and the peridynamic fractional $A$-energy
functionals from `CFBS_arxiv.tex` (`arXiv:2502.07568v2`,
Section 2.1 lines 255–266 and Section 4 lines 741–825).

## Main declarations

* **Local $\Delta_2^0$, $\Delta_2^\infty$, Matuszewska function at zero, and rapid decay**:
  `SatisfiesDelta2Zero`, `satisfiesDelta2Zero_iff`,
  `SatisfiesDelta2Infty`, `satisfiesDelta2Infty_iff`,
  `matuszewskaZero`, `matuszewskaZero_def`,
  `matuszewskaZero_zero`, `matuszewskaZero_one`,
  `HasRapidDecayAtZero`, `hasRapidDecayAtZero_iff`.
* **Peridynamic fractional $A$-energy**:
  `peridynamicEnergyDensity`, `peridynamicEnergyDensity_def`,
  `peridynamicEnergy`, `peridynamicEnergy_def`,
  `peridynamicNormalizedDensity`, `peridynamicNormalizedDensity_def`.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 2.1, lines 255–262: `SatisfiesDelta2Zero`, `SatisfiesDelta2Infty`.
* Section 4, lines 744 and 781–784: `peridynamicEnergyDensity`,
  `peridynamicEnergy`, `peridynamicNormalizedDensity`.
* Section 4, lines 785–788: `matuszewskaZero`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_07568

section Definitions

/-- An $N$-function `A : ℝ → ℝ` satisfies the local $\Delta_2^0$ condition at zero if there exist
`C₀ ≥ 2` and `T₀ > 0` such that `A (2 * t) ≤ C₀ * A t` for all `t ∈ [0, T₀]`. -/
def SatisfiesDelta2Zero (A : ℝ → ℝ) : Prop :=
  ∃ C₀ ≥ (2 : ℝ), ∃ T₀ > (0 : ℝ), ∀ t, 0 ≤ t → t ≤ T₀ → A (2 * t) ≤ C₀ * A t

/-- Definitional characterization of `SatisfiesDelta2Zero`. -/
@[simp, grind =]
theorem satisfiesDelta2Zero_iff {A : ℝ → ℝ} :
    SatisfiesDelta2Zero A ↔
      ∃ C₀ ≥ (2 : ℝ), ∃ T₀ > (0 : ℝ), ∀ t, 0 ≤ t → t ≤ T₀ → A (2 * t) ≤ C₀ * A t :=
  Iff.rfl

/-- An $N$-function `A : ℝ → ℝ` satisfies the $\Delta_2^\infty$ condition at infinity if there
exist `C_inf ≥ 2` and `T_inf ≥ 0` such that `A (2 * t) ≤ C_inf * A t` for all `t ≥ T_inf`. -/
def SatisfiesDelta2Infty (A : ℝ → ℝ) : Prop :=
  ∃ C_inf ≥ (2 : ℝ), ∃ T_inf ≥ (0 : ℝ), ∀ t ≥ T_inf, A (2 * t) ≤ C_inf * A t

/-- Definitional characterization of `SatisfiesDelta2Infty`. -/
@[simp, grind =]
theorem satisfiesDelta2Infty_iff {A : ℝ → ℝ} :
    SatisfiesDelta2Infty A ↔
      ∃ C_inf ≥ (2 : ℝ), ∃ T_inf ≥ (0 : ℝ), ∀ t ≥ T_inf, A (2 * t) ≤ C_inf * A t :=
  Iff.rfl

/-- The Matuszewska function of `A : ℝ → ℝ` at zero,
`matuszewskaZero A t = limsup_{δ → 0⁺} ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)`. -/
def matuszewskaZero (A : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  limsup (fun δ : ℝ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)) (𝓝[>] 0)

/-- Definitional unfolding of `matuszewskaZero`. -/
theorem matuszewskaZero_def (A : ℝ → ℝ) (t : ℝ) :
    matuszewskaZero A t =
      limsup (fun δ : ℝ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)) (𝓝[>] 0) :=
  (rfl)

/-- For any $N$-function `A`, `matuszewskaZero A 0 = 0`. -/
theorem matuszewskaZero_zero {A : ℝ → ℝ} (hA : IsNFunction A) :
    matuszewskaZero A 0 = 0 := by
  rw [matuszewskaZero_def]
  have h0 : (fun δ : ℝ ↦ ENNReal.ofReal (A (0 * δ)) / ENNReal.ofReal (A δ)) =
      fun _ ↦ (0 : ℝ≥0∞) := by
    ext δ; simp [hA.map_zero]
  rw [h0, limsup_const]

/-- For any $N$-function `A`, `matuszewskaZero A 1 = 1`. -/
theorem matuszewskaZero_one {A : ℝ → ℝ} (hA : IsNFunction A) :
    matuszewskaZero A 1 = 1 := by
  rw [matuszewskaZero_def]
  have hev : (fun δ : ℝ ↦ ENNReal.ofReal (A (1 * δ)) / ENNReal.ofReal (A δ)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hpos : 0 < ENNReal.ofReal (A δ) := ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero hδ.ne')
    rw [one_mul, ENNReal.div_self hpos.ne' ENNReal.ofReal_ne_top]
  rw [limsup_congr hev, limsup_const]

/-- Rapid decay at zero: for every `t > 1`,
`ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ) → ∞` as `δ → 0⁺`. -/
def HasRapidDecayAtZero (A : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 < t →
    Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)) (𝓝[>] 0) (𝓝 ∞)

/-- Definitional characterization of `HasRapidDecayAtZero`. -/
@[simp, grind =]
theorem hasRapidDecayAtZero_iff {A : ℝ → ℝ} :
    HasRapidDecayAtZero A ↔
      ∀ t : ℝ, 1 < t →
        Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ)) (𝓝[>] 0) (𝓝 ∞) :=
  Iff.rfl

section PeridynamicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Pointwise peridynamic fractional $A$-energy density at `x : E` with horizon `δ` and order `s`,
`∫⁻ y in Metric.ball x δ, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-d)) ∂μ`,
where `d = Module.finrank ℝ E`. -/
def peridynamicEnergyDensity (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ) (x : E) :
    ℝ≥0∞ :=
  ∫⁻ y in Metric.ball x δ,
    ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) *
      ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ

/-- Definitional unfolding of `peridynamicEnergyDensity`. -/
theorem peridynamicEnergyDensity_def (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ)
    (x : E) :
    peridynamicEnergyDensity A μ s δ u x =
      ∫⁻ y in Metric.ball x δ,
        ENNReal.ofReal
          (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ :=
  (rfl)

/-- Total peridynamic fractional $A$-energy `∫⁻ x, peridynamicEnergyDensity A μ s δ u x ∂μ`. -/
def peridynamicEnergy (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, peridynamicEnergyDensity A μ s δ u x ∂μ

/-- Definitional unfolding of `peridynamicEnergy`. -/
theorem peridynamicEnergy_def (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ) :
    peridynamicEnergy A μ s δ u = ∫⁻ x, peridynamicEnergyDensity A μ s δ u x ∂μ :=
  (rfl)

/-- Normalized peridynamic fractional $A$-energy density at `x : E`,
`(ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ * peridynamicEnergyDensity A μ s δ u x`. -/
def peridynamicNormalizedDensity (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ) (x : E) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ * peridynamicEnergyDensity A μ s δ u x

/-- Definitional unfolding of `peridynamicNormalizedDensity`. -/
theorem peridynamicNormalizedDensity_def (A : ℝ → ℝ) (μ : Measure E) (s δ : ℝ) (u : E → ℝ)
    (x : E) :
    peridynamicNormalizedDensity A μ s δ u x =
      (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ * peridynamicEnergyDensity A μ s δ u x :=
  (rfl)

end PeridynamicDefs

end Definitions

end Papers.arxiv_2502_07568
