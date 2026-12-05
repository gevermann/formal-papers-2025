module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Trajectory and Fokker–Planck Stationarity and Reversibility

This module formalizes generator-level stationarity and detailed-balance reversibility together with
their distributional Fokker–Planck formulation from Section 2.1 of Ayala, Dirr, Pavliotis, and
Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Generator stationarity and reversibility**: `IsStationaryFor` and `IsReversibleFor`, the
   proof that reversibility implies stationarity (`IsReversibleFor.isStationaryFor`), and an
   explicit finite-state three-cycle witness showing that stationarity does not imply reversibility
   (`exists_isStationaryFor_and_not_isReversibleFor`).
2. **Distributional and density-adjoint Fokker–Planck equivalence**: `generatorDualPairing`,
   `IsDensityAdjointOn`, equivalence between trajectory stationarity of $p\,\mathrm{vol}$ and weak
   Fokker–Planck annihilation (`isStationaryFor_withDensity_iff`), and localization to $L^* p = 0$
   on $C_c^\infty(\mathbb{R}^d)$ (`smoothCompactSupport`,
   `isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero`).

## Main declarations

* `Papers.arxiv_2511_03347.IsStationaryFor`, `Papers.arxiv_2511_03347.IsReversibleFor`,
  `Papers.arxiv_2511_03347.IsReversibleFor.isStationaryFor`
* `Papers.arxiv_2511_03347.cyclicShiftGenerator`,
  `Papers.arxiv_2511_03347.uniformFin3Measure`,
  `Papers.arxiv_2511_03347.isProbabilityMeasure_uniformFin3Measure`,
  `Papers.arxiv_2511_03347.exists_isStationaryFor_and_not_isReversibleFor`
* `Papers.arxiv_2511_03347.generatorDualPairing`, `Papers.arxiv_2511_03347.IsDensityAdjointOn`,
  `Papers.arxiv_2511_03347.isStationaryFor_withDensity_iff`,
  `Papers.arxiv_2511_03347.smoothCompactSupport`,
  `Papers.arxiv_2511_03347.isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero`

## Source correspondence

Corresponds to `main.tex`:
* `\label{def.stat-rev-SDE}` (`main.tex:207-232`): `IsStationaryFor`, `IsReversibleFor`,
  `IsReversibleFor.isStationaryFor`, `cyclicShiftGenerator`, `uniformFin3Measure`,
  `isProbabilityMeasure_uniformFin3Measure`, `exists_isStationaryFor_and_not_isReversibleFor`.
* `\label{def.stat-rev-FP}` (`main.tex:234-316`): `generatorDualPairing`, `IsDensityAdjointOn`,
  `isStationaryFor_withDensity_iff`, `smoothCompactSupport`,
  `isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set
open scoped ContDiff

/-! ### Generator-level stationarity and reversibility -/

/-- Infinitesimal-generator stationarity of a measure $\mu$ on a test domain $\mathcal{D}$:
every $L f$ for $f \in \mathcal{D}$ is $\mu$-integrable and satisfies $\int L f\,d\mu = 0$. -/
def IsStationaryFor {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) : Prop :=
  (∀ f ∈ 𝒟, Integrable (L f) μ) ∧ ∀ f ∈ 𝒟, ∫ x, L f x ∂μ = 0

/-- Definitional proposition equality for `IsStationaryFor`. -/
theorem isStationaryFor_def {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) :
    IsStationaryFor L 𝒟 μ =
      ((∀ f ∈ 𝒟, Integrable (L f) μ) ∧ ∀ f ∈ 𝒟, ∫ x, L f x ∂μ = 0) := by rfl

/-- Logical characterization of `IsStationaryFor`. -/
@[simp, grind =] theorem isStationaryFor_iff {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) :
    IsStationaryFor L 𝒟 μ ↔
      (∀ f ∈ 𝒟, Integrable (L f) μ) ∧ ∀ f ∈ 𝒟, ∫ x, L f x ∂μ = 0 := by rfl

/-- Infinitesimal-generator reversibility (detailed balance / $L^2(\mu)$ symmetry) on a test
domain $\mathcal{D}$: every product $f \cdot L g$ is $\mu$-integrable and
$\int f\,(L g)\,d\mu = \int g\,(L f)\,d\mu$ for all $f, g \in \mathcal{D}$. -/
def IsReversibleFor {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) : Prop :=
  (∀ f ∈ 𝒟, ∀ g ∈ 𝒟, Integrable (fun x ↦ f x * L g x) μ) ∧
    ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ∫ x, f x * L g x ∂μ = ∫ x, g x * L f x ∂μ

/-- Definitional proposition equality for `IsReversibleFor`. -/
theorem isReversibleFor_def {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) :
    IsReversibleFor L 𝒟 μ =
      ((∀ f ∈ 𝒟, ∀ g ∈ 𝒟, Integrable (fun x ↦ f x * L g x) μ) ∧
        ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ∫ x, f x * L g x ∂μ = ∫ x, g x * L f x ∂μ) := by rfl

/-- Logical characterization of `IsReversibleFor`. -/
@[simp, grind =] theorem isReversibleFor_iff {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (μ : Measure M) :
    IsReversibleFor L 𝒟 μ ↔
      (∀ f ∈ 𝒟, ∀ g ∈ 𝒟, Integrable (fun x ↦ f x * L g x) μ) ∧
        ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ∫ x, f x * L g x ∂μ = ∫ x, g x * L f x ∂μ := by rfl

/-- Every reversible generator on a domain containing the unit constant (with $L 1 = 0$) leaves
the reference measure stationary. -/
theorem IsReversibleFor.isStationaryFor {M : Type*} [MeasurableSpace M]
    {L : (M → ℝ) → M → ℝ} {𝒟 : Set (M → ℝ)} {μ : Measure M}
    (hrev : IsReversibleFor L 𝒟 μ) (h1 : (fun _ ↦ (1 : ℝ)) ∈ 𝒟)
    (hL1 : L (fun _ ↦ (1 : ℝ)) = 0) :
    IsStationaryFor L 𝒟 μ := by
  rw [isReversibleFor_iff] at hrev
  rw [isStationaryFor_iff]
  refine ⟨fun f hf ↦ by simpa using hrev.1 (fun _ ↦ 1) h1 f hf, fun f hf ↦ ?_⟩
  simpa [hL1] using hrev.2 (fun _ ↦ 1) h1 f hf

/-- Asymmetric three-state continuous-time cyclic shift Markov generator
$(L f)(i) = f(i + 1) - f(i)$ on $\mathrm{Fin}\,3$. -/
def cyclicShiftGenerator (f : Fin 3 → ℝ) (i : Fin 3) : ℝ := f (i + 1) - f i

/-- Definitional function equality for `cyclicShiftGenerator`. -/
theorem cyclicShiftGenerator_def (f : Fin 3 → ℝ) :
    cyclicShiftGenerator f = fun i ↦ f (i + 1) - f i := by rfl

/-- Pointwise evaluation of `cyclicShiftGenerator`. -/
@[simp, grind =] theorem cyclicShiftGenerator_apply (f : Fin 3 → ℝ) (i : Fin 3) :
    cyclicShiftGenerator f i = f (i + 1) - f i := by rfl

/-- `cyclicShiftGenerator` annihilates constant functions. -/
@[simp] theorem cyclicShiftGenerator_const (c : ℝ) :
    cyclicShiftGenerator (fun _ ↦ c) = 0 := by ext i; simp

/-- Uniform probability measure $\frac{1}{3}\sum_{i=0}^2 \delta_i$ on $\mathrm{Fin}\,3$. -/
noncomputable def uniformFin3Measure : Measure (Fin 3) := (3 : ENNReal)⁻¹ • Measure.count

/-- Definitional equality for `uniformFin3Measure`. -/
theorem uniformFin3Measure_def :
    uniformFin3Measure = (3 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 3)) := by rfl

/-- `uniformFin3Measure` is a genuine probability measure on $\mathrm{Fin}\,3$. -/
theorem isProbabilityMeasure_uniformFin3Measure : IsProbabilityMeasure uniformFin3Measure := by
  refine ⟨?_⟩
  rw [uniformFin3Measure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Stationarity does not imply reversibility: the uniform probability measure on $\mathrm{Fin}\,3$
is stationary for `cyclicShiftGenerator` (which annihilates constants on `Set.univ`), yet detailed
balance fails. -/
theorem exists_isStationaryFor_and_not_isReversibleFor :
    ∃ (L : (Fin 3 → ℝ) → Fin 3 → ℝ) (𝒟 : Set (Fin 3 → ℝ)) (μ : Measure (Fin 3)),
      IsProbabilityMeasure μ ∧ (fun _ ↦ (1 : ℝ)) ∈ 𝒟 ∧ L (fun _ ↦ (1 : ℝ)) = 0 ∧
        IsStationaryFor L 𝒟 μ ∧ ¬ IsReversibleFor L 𝒟 μ := by
  have hprob : IsProbabilityMeasure uniformFin3Measure := isProbabilityMeasure_uniformFin3Measure
  refine ⟨cyclicShiftGenerator, Set.univ, uniformFin3Measure, hprob, Set.mem_univ _,
    cyclicShiftGenerator_const 1, ?_, ?_⟩
  · rw [isStationaryFor_iff]
    refine ⟨fun _ _ ↦ Integrable.of_finite, fun f _ ↦ ?_⟩
    rw [uniformFin3Measure_def, integral_smul_measure, integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      cyclicShiftGenerator_apply, Fin.sum_univ_three]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show f 1 - f 0 + (f 2 - f 1) + (f 0 - f 2) = 0 by ring,
      smul_zero]
  · rw [isReversibleFor_iff]
    intro hrev
    have hsym := hrev.2 ![1, 0, 0] (Set.mem_univ _) ![0, 1, 0] (Set.mem_univ _)
    rw [uniformFin3Measure_def, integral_smul_measure, integral_smul_measure,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite] at hsym
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one,
      cyclicShiftGenerator_apply, Fin.sum_univ_three, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul] at hsym
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at hsym
    norm_num at hsym

/-! ### Distributional and density-adjoint Fokker–Planck characterization -/

/-- Distributional Fokker–Planck dual pairing $\langle L^* \mu, f \rangle := \int L f\,d\mu$. -/
noncomputable def generatorDualPairing {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (μ : Measure M) (f : M → ℝ) : ℝ := ∫ x, L f x ∂μ

/-- Definitional function equality for `generatorDualPairing`. -/
theorem generatorDualPairing_def {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (μ : Measure M) :
    generatorDualPairing L μ = fun f ↦ ∫ x, L f x ∂μ := by rfl

/-- Pointwise evaluation of `generatorDualPairing`. -/
@[simp, grind =] theorem generatorDualPairing_apply {M : Type*} [MeasurableSpace M]
    (L : (M → ℝ) → M → ℝ) (μ : Measure M) (f : M → ℝ) :
    generatorDualPairing L μ f = ∫ x, L f x ∂μ := by rfl

/-- Density-form Fokker–Planck adjoint relation $\int (L f)\,p\,d\mathrm{vol} =
\int f\,(L^* p)\,d\mathrm{vol}$ on a test domain $\mathcal{D}$. -/
def IsDensityAdjointOn {M : Type*} [MeasurableSpace M]
    (L Lstar : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (vol : Measure M) (p : M → ℝ) : Prop :=
  (∀ f ∈ 𝒟, Integrable (fun x ↦ L f x * p x) vol ∧ Integrable (fun x ↦ f x * Lstar p x) vol) ∧
    ∀ f ∈ 𝒟, ∫ x, L f x * p x ∂vol = ∫ x, f x * Lstar p x ∂vol

/-- Definitional proposition equality for `IsDensityAdjointOn`. -/
theorem isDensityAdjointOn_def {M : Type*} [MeasurableSpace M]
    (L Lstar : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (vol : Measure M) (p : M → ℝ) :
    IsDensityAdjointOn L Lstar 𝒟 vol p =
      ((∀ f ∈ 𝒟,
          Integrable (fun x ↦ L f x * p x) vol ∧ Integrable (fun x ↦ f x * Lstar p x) vol) ∧
        ∀ f ∈ 𝒟, ∫ x, L f x * p x ∂vol = ∫ x, f x * Lstar p x ∂vol) := by rfl

/-- Logical characterization of `IsDensityAdjointOn`. -/
@[simp, grind =] theorem isDensityAdjointOn_iff {M : Type*} [MeasurableSpace M]
    (L Lstar : (M → ℝ) → M → ℝ) (𝒟 : Set (M → ℝ)) (vol : Measure M) (p : M → ℝ) :
    IsDensityAdjointOn L Lstar 𝒟 vol p ↔
      (∀ f ∈ 𝒟,
          Integrable (fun x ↦ L f x * p x) vol ∧ Integrable (fun x ↦ f x * Lstar p x) vol) ∧
        ∀ f ∈ 𝒟, ∫ x, L f x * p x ∂vol = ∫ x, f x * Lstar p x ∂vol := by rfl

/-- Equivalence between trajectory stationarity of $p\,\mathrm{vol}$ and weak Fokker–Planck
stationarity $\int f\,(L^* p)\,d\mathrm{vol} = 0$ across $f \in \mathcal{D}$. -/
theorem isStationaryFor_withDensity_iff {M : Type*} [MeasurableSpace M]
    {L Lstar : (M → ℝ) → M → ℝ} {𝒟 : Set (M → ℝ)} {vol : Measure M} {p : M → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hadj : IsDensityAdjointOn L Lstar 𝒟 vol p) :
    IsStationaryFor L 𝒟 (vol.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      ∀ f ∈ 𝒟, ∫ x, f x * Lstar p x ∂vol = 0 := by
  rw [isDensityAdjointOn_iff] at hadj
  rw [isStationaryFor_iff]
  have hmeas_enn : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hlt_top : ∀ᵐ x ∂vol, ENNReal.ofReal (p x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_eq : ∀ f ∈ 𝒟,
      ∫ x, L f x ∂vol.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
        ∫ x, f x * Lstar p x ∂vol := fun f hf ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_enn hlt_top]
    have hcongr : (fun x ↦ (ENNReal.ofReal (p x)).toReal • L f x) = fun x ↦ L f x * p x :=
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp_nonneg x), smul_eq_mul, mul_comm]
    rw [hcongr, hadj.2 f hf]
  refine ⟨fun hstat f hf ↦ (hint_eq f hf).symm.trans (hstat.2 f hf), fun hfp ↦ ⟨?_, ?_⟩⟩
  · intro f hf
    rw [integrable_withDensity_iff hmeas_enn hlt_top]
    simpa [ENNReal.toReal_ofReal (hp_nonneg _)] using (hadj.1 f hf).1
  · intro f hf; rw [hint_eq f hf, hfp f hf]

/-- Space $C_c^\infty(\mathbb{R}^d)$ of smooth compactly supported test functions on
$\mathrm{Fin}\,d \to \mathbb{R}$. -/
def smoothCompactSupport (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}

/-- Definitional set equality for `smoothCompactSupport`. -/
theorem smoothCompactSupport_def (d : ℕ) :
    smoothCompactSupport d = {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f} := by rfl

/-- Membership characterization for `smoothCompactSupport`. -/
@[simp, grind =] theorem mem_smoothCompactSupport_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ smoothCompactSupport d ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f := by rfl

/-- On $\mathbb{R}^d$ with test space $C_c^\infty(\mathbb{R}^d)$, trajectory stationarity of a
measure with density $p \ge 0$ and continuous density-adjoint $L^* p$ holds if and only if the
stationary Fokker–Planck equation $L^* p = 0$ holds pointwise everywhere. -/
theorem isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero {d : ℕ}
    {L Lstar : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hadj : IsDensityAdjointOn L Lstar (smoothCompactSupport d) volume p)
    (hcont : Continuous (Lstar p)) :
    IsStationaryFor L (smoothCompactSupport d)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Lstar p = 0 := by
  rw [isStationaryFor_withDensity_iff hp_meas hp_nonneg hadj]
  refine ⟨fun hzero ↦ ?_, fun hzero f _ ↦ by simp [hzero]⟩
  have hae : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), Lstar p x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun g hgd hgs ↦ by
      simpa [smul_eq_mul] using hzero g (mem_smoothCompactSupport_iff.mpr ⟨hgd, hgs⟩)
  ext x₀; by_contra hne
  exact ((isOpen_ne_fun hcont continuous_const).measure_pos volume ⟨x₀, hne⟩).ne' (ae_iff.mp hae)

end Papers.arxiv_2511_03347
end
