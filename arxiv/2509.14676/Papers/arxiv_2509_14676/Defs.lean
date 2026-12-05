module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Spectral Barron spaces
   arising from quantum harmonic analysis", arXiv:2509.14676, https://arxiv.org/abs/2509.14676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuantumHarmonic.TwistedConvolution
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Spectral Barron Spaces of Compact Operators: Definitions, Isometries, and Completeness

Formalization of Sections 2.3 and 3 (through Theorem 3.5) of Yaogan Mensah, "Spectral Barron spaces
arising from quantum harmonic analysis" (`arXiv:2509.14676`), on the canonical
`PaperLib.Analysis.Fourier.QuantumHarmonic` stack. All definitions, compatibility theorems,
normed-space constructions, and Theorems 3.2–3.5 are proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Preliminaries §2.3 (`qBarron_spaces.tex:170-181`): `fulsche_prop_6_26`, `fulsche_prop_6_26_Lp`,
  `fulsche_cor_6_24`, `fulsche_cor_6_24_apply`, `fulsche_cor_6_24_schatten`.
* Section 3, Definition 3.1 (`qBarron_spaces.tex:210-221`): `IsBarronWeight`,
  `barronSymbolWeight`, `MemSpectralBarron`, `SpectralBarronSpace`.
* Section 3, Theorem 3.2 (`qBarron_spaces.tex:224-231`):
  `spectralBarronZeroEquivL1`, `spectralBarronSpace_zero_completeSpace`.
* Section 3, Theorem 3.3 (`qBarron_spaces.tex:234-245`): `barronTransformer`,
  `fourierSymbol_barronTransformer`, `fourierSymbol_barronTransformer_symm`,
  `norm_barronTransformer`, `barronTransformer_surjective`.
* Section 3, Corollary 3.4 (`qBarron_spaces.tex:247-252`): `spectralBarronSpace_completeSpace`.
* Section 3, Theorem 3.5 (`qBarron_spaces.tex:257-265`): `barronTransformerToCompact`,
  `norm_barronTransformerToCompact_apply_le`, `norm_barronTransformerToCompact_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_14676

open Filter MeasureTheory Set Topology
open TauCeti (SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

/-! ### 1. Fulsche–Galke Quantum Harmonic Analysis Preliminaries -/

section FulschePreliminaries

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- **Fulsche–Galke Proposition 6.26** (`qBarron_spaces.tex:170-173`): under the canonical
Plancherel–Weyl dual Haar measure `hm.plancherelMeasure hirr hsq`, the inverse quantum Fourier
transform `invQuantumFourier hm hirr hsq f hf` of any integrable function `f : PontryaginDual G → ℂ`
is a compact operator on `H` with operator norm at most `∫ ξ, ‖f ξ‖ ∂(hm.plancherelMeasure ...)`. -/
theorem fulsche_prop_6_26 {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    {f : PontryaginDual G → ℂ} (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    IsCompactOperator (QuantumHarmonic.invQuantumFourier hm hirr hsq f hf) ∧
      ‖QuantumHarmonic.invQuantumFourier hm hirr hsq f hf‖ ≤
        ∫ ξ : PontryaginDual G, ‖f ξ‖ ∂(hm.plancherelMeasure hirr hsq) :=
  ⟨QuantumHarmonic.isCompactOperator_invQuantumFourier hm hirr hsq hf,
    QuantumHarmonic.norm_invQuantumFourier_le hm hirr hsq f hf⟩

/-- `Lp ℂ 1` formulation of **Fulsche–Galke Proposition 6.26**: `invQuantumFourierL1` maps
`Lp ℂ 1 (hm.plancherelMeasure hirr hsq)` contractively into compact operators on `H`. -/
theorem fulsche_prop_6_26_Lp {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    IsCompactOperator (QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ) ∧
      ‖QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ‖ ≤ ‖ψ‖ :=
  ⟨QuantumHarmonic.isCompactOperator_invQuantumFourierL1 hm hirr hsq ψ,
    QuantumHarmonic.norm_invQuantumFourierL1_apply_le hm hirr hsq ψ⟩

/-- Pointwise **Fulsche–Galke Corollary 6.24** (`qBarron_spaces.tex:178-181`): for trace-class
operators `S T : SchattenEnd ℂ H 1 le_rfl` and `ξ : PontryaginDual G`, the quantum Fourier
transform of `S ∘L T` equals the twisted convolution of `quantumFourierOfTraceClass hm S` and
`quantumFourierOfTraceClass hm T` at `ξ`. -/
theorem fulsche_cor_6_24_apply
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (S T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    QuantumHarmonic.quantumFourierOfCLM hm
        (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (QuantumHarmonic.quantumFourierOfTraceClass hm S)
        (QuantumHarmonic.quantumFourierOfTraceClass hm T) ξ :=
  QuantumHarmonic.quantumFourierOfCLM_comp_of_mem_traceClass hm hirr hsq S T ξ

/-- Functional form of **Fulsche–Galke Corollary 6.24** (`qBarron_spaces.tex:178-181`). -/
theorem fulsche_cor_6_24
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (S T : SchattenEnd ℂ H 1 le_rfl) :
    QuantumHarmonic.quantumFourierOfCLM hm
        (S.toContinuousLinearMap.comp T.toContinuousLinearMap) =
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (QuantumHarmonic.quantumFourierOfTraceClass hm S)
        (QuantumHarmonic.quantumFourierOfTraceClass hm T) :=
  funext (fulsche_cor_6_24_apply hm hirr hsq S T)

/-- Bundled trace-class form of **Fulsche–Galke Corollary 6.24**. -/
theorem fulsche_cor_6_24_schatten
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    {S T ST : SchattenEnd ℂ H 1 le_rfl}
    (hST : ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap) :
    QuantumHarmonic.quantumFourierOfTraceClass hm ST =
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (QuantumHarmonic.quantumFourierOfTraceClass hm S)
        (QuantumHarmonic.quantumFourierOfTraceClass hm T) :=
  funext (QuantumHarmonic.quantumFourierOfTraceClass_comp hm hirr hsq hST)

end FulschePreliminaries

/-! ### 2. Barron Weights and Polynomial Phase-Space Weights -/

section BarronWeights

/-- A measurable strictly positive real-valued weight `γ : K → (0, ∞)`. -/
structure IsBarronWeight {K : Type*} [MeasurableSpace K] (γ : K → ℝ) : Prop where
  /-- Measurability of the weight `γ`. -/
  measurable : Measurable γ
  /-- Strict positivity `0 < γ ξ` everywhere on `K`. -/
  pos : ∀ ξ : K, 0 < γ ξ

theorem isBarronWeight_def {K : Type*} [MeasurableSpace K] :
    IsBarronWeight (K := K) = fun γ ↦ Measurable γ ∧ ∀ ξ : K, 0 < γ ξ := by
  ext γ
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
theorem isBarronWeight_iff {K : Type*} [MeasurableSpace K] (γ : K → ℝ) :
    IsBarronWeight γ ↔ Measurable γ ∧ ∀ ξ : K, 0 < γ ξ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every Barron weight is nonnegative everywhere. -/
theorem IsBarronWeight.nonneg {K : Type*} [MeasurableSpace K] {γ : K → ℝ}
    (hγ : IsBarronWeight γ) (ξ : K) : 0 ≤ γ ξ :=
  le_of_lt (hγ.pos ξ)

/-- Any continuous strictly positive function into `ℝ` on a Borel measurable space is an
`IsBarronWeight`. -/
theorem isBarronWeight_of_continuous {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] {γ : K → ℝ} (hcont : Continuous γ) (hpos : ∀ ξ : K, 0 < γ ξ) :
    IsBarronWeight γ :=
  ⟨hcont.measurable, hpos⟩

/-- Pulling back an `IsBarronWeight` from `G` to `PontryaginDual G` along the inverse symplectic
homeomorphism `hm.symplecticEquiv.symm`. -/
theorem IsBarronWeight.pullbackSymplectic {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) {γ : G → ℝ} (hγ : IsBarronWeight γ) :
    IsBarronWeight (fun ξ : PontryaginDual G ↦ γ (hm.symplecticEquiv.symm ξ)) :=
  ⟨hγ.measurable.comp (map_continuous hm.symplecticEquiv.symm).measurable,
    fun ξ ↦ hγ.pos (hm.symplecticEquiv.symm ξ)⟩

/-- Polynomial spectral Barron symbol weight `(1 + γ ξ ^ 2) ^ (s / 2)`. -/
def barronSymbolWeight {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) : ℝ :=
  (1 + γ ξ ^ 2) ^ (s / 2)

theorem barronSymbolWeight_def {K : Type*} (γ : K → ℝ) (s : ℝ) :
    barronSymbolWeight γ s = fun ξ ↦ (1 + γ ξ ^ 2) ^ (s / 2) := by rfl

@[simp, grind =]
theorem barronSymbolWeight_apply {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    barronSymbolWeight γ s ξ = (1 + γ ξ ^ 2) ^ (s / 2) := by rfl

theorem barronSymbolWeight_pos {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    0 < barronSymbolWeight γ s ξ := by
  rw [barronSymbolWeight_apply]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem barronSymbolWeight_nonneg {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    0 ≤ barronSymbolWeight γ s ξ :=
  le_of_lt (barronSymbolWeight_pos γ s ξ)

theorem barronSymbolWeight_ne_zero {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    barronSymbolWeight γ s ξ ≠ 0 :=
  ne_of_gt (barronSymbolWeight_pos γ s ξ)

theorem one_le_barronSymbolWeight {K : Type*} (γ : K → ℝ) {s : ℝ} (hs : 0 ≤ s) (ξ : K) :
    1 ≤ barronSymbolWeight γ s ξ :=
  Real.one_le_rpow (by linarith [sq_nonneg (γ ξ)]) (div_nonneg hs zero_le_two)

theorem barronSymbolWeight_le_one_of_nonpos {K : Type*} (γ : K → ℝ) {s : ℝ} (hs : s ≤ 0)
    (ξ : K) : barronSymbolWeight γ s ξ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (γ ξ)])
    (div_nonpos_of_nonpos_of_nonneg hs zero_le_two)

theorem barronSymbolWeight_zero {K : Type*} (γ : K → ℝ) (ξ : K) :
    barronSymbolWeight γ 0 ξ = 1 := by simp

theorem barronSymbolWeight_two {K : Type*} (γ : K → ℝ) (ξ : K) :
    barronSymbolWeight γ 2 ξ = 1 + γ ξ ^ 2 := by simp

theorem barronSymbolWeight_two_mul {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    barronSymbolWeight γ (2 * s) ξ = (1 + γ ξ ^ 2) ^ s := by
  rw [barronSymbolWeight_apply, mul_div_cancel_left₀ s two_ne_zero]

theorem barronSymbolWeight_add {K : Type*} (γ : K → ℝ) (s t : ℝ) (ξ : K) :
    barronSymbolWeight γ (s + t) ξ = barronSymbolWeight γ s ξ * barronSymbolWeight γ t ξ := by
  simp only [barronSymbolWeight_apply, add_div]
  exact Real.rpow_add (by positivity) _ _

theorem barronSymbolWeight_mul_weight {K : Type*} (γ : K → ℝ) (s t : ℝ) (ξ : K) :
    barronSymbolWeight γ s ξ * barronSymbolWeight γ t ξ = barronSymbolWeight γ (s + t) ξ :=
  (barronSymbolWeight_add γ s t ξ).symm

theorem barronSymbolWeight_neg {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    barronSymbolWeight γ (-s) ξ = (barronSymbolWeight γ s ξ)⁻¹ := by
  simp only [barronSymbolWeight_apply, neg_div]
  exact Real.rpow_neg (by positivity) _

theorem barronSymbolWeight_neg_mul_pos {K : Type*} (γ : K → ℝ) (s : ℝ) (ξ : K) :
    barronSymbolWeight γ (-s) ξ * barronSymbolWeight γ s ξ = 1 := by
  rw [barronSymbolWeight_neg, inv_mul_cancel₀ (barronSymbolWeight_ne_zero γ s ξ)]

theorem barronSymbolWeight_sub {K : Type*} (γ : K → ℝ) (s t : ℝ) (ξ : K) :
    barronSymbolWeight γ (s - t) ξ = barronSymbolWeight γ s ξ * barronSymbolWeight γ (-t) ξ := by
  rw [sub_eq_add_neg, barronSymbolWeight_add]

theorem barronSymbolWeight_rpow {K : Type*} (γ : K → ℝ) (s α : ℝ) (ξ : K) :
    barronSymbolWeight γ s ξ ^ α = barronSymbolWeight γ (α * s) ξ := by
  simp only [barronSymbolWeight_apply, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + γ ξ ^ 2)]
  ring_nf

theorem barronSymbolWeight_mono {K : Type*} (γ : K → ℝ) {s t : ℝ} (hst : s ≤ t) (ξ : K) :
    barronSymbolWeight γ s ξ ≤ barronSymbolWeight γ t ξ :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (γ ξ)])
    (div_le_div_of_nonneg_right hst zero_le_two)

theorem IsBarronWeight.measurable_barronSymbolWeight {K : Type*} [MeasurableSpace K] {γ : K → ℝ}
    (hγ : IsBarronWeight γ) (s : ℝ) : Measurable (barronSymbolWeight γ s) := by
  rw [barronSymbolWeight_def]
  exact ((hγ.measurable.pow_const 2).const_add 1).pow_const (s / 2)

theorem IsBarronWeight.aestronglyMeasurable_barronSymbolWeight_complex {K : Type*}
    [MeasurableSpace K] {γ : K → ℝ} (hγ : IsBarronWeight γ) {ν : Measure K} (s : ℝ) :
    AEStronglyMeasurable (fun ξ : K ↦ (barronSymbolWeight γ s ξ : ℂ)) ν :=
  (Complex.continuous_ofReal.measurable.comp
    (hγ.measurable_barronSymbolWeight s)).aestronglyMeasurable

end BarronWeights

/-! ### 3. Spectral Barron Membership and Operator-Ideal Compatibility -/

section Membership

/-- An operator `T : H →L[ℂ] H` belongs to the spectral Barron class `𝔟^s_γ(H)` (Definition 3.1,
`qBarron_spaces.tex:212-221`) if `T = invQuantumFourierL1 hm hirr hsq ψ` for some
`ψ ∈ Lp ℂ 1 (hm.plancherelMeasure hirr hsq)` whose weighted symbol
`ξ ↦ (1 + γ ξ ^ 2) ^ (s / 2) * ψ ξ` is `hm.plancherelMeasure hirr hsq`-integrable. -/
def MemSpectralBarron {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) (s : ℝ) (T : H →L[ℂ] H) : Prop :=
  ∃ ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq),
    QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ = T ∧
      Integrable (fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
        (hm.plancherelMeasure hirr hsq)

theorem memSpectralBarron_def {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) (s : ℝ) :
    MemSpectralBarron hm hirr hsq γ s = fun T ↦
      ∃ ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq),
        QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ = T ∧
          Integrable (fun ξ : PontryaginDual G ↦
            (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
            (hm.plancherelMeasure hirr hsq) := by
  rfl

@[simp, grind =]
theorem memSpectralBarron_iff {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) (s : ℝ) (T : H →L[ℂ] H) :
    MemSpectralBarron hm hirr hsq γ s T ↔
      ∃ ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq),
        QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ = T ∧
          Integrable (fun ξ : PontryaginDual G ↦
            (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
            (hm.plancherelMeasure hirr hsq) := by
  rfl

section VectorOps

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
  {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
  {γ : PontryaginDual G → ℝ} {s : ℝ}

theorem memSpectralBarron_zero : MemSpectralBarron hm hirr hsq γ s 0 := by
  refine ⟨0, map_zero _, (integrable_zero _ ℂ (hm.plancherelMeasure hirr hsq)).congr ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 1 (hm.plancherelMeasure hirr hsq)] with ξ hξ
  simp only [hξ, Pi.zero_apply, mul_zero]

theorem MemSpectralBarron.add {S T : H →L[ℂ] H}
    (hS : MemSpectralBarron hm hirr hsq γ s S) (hT : MemSpectralBarron hm hirr hsq γ s T) :
    MemSpectralBarron hm hirr hsq γ s (S + T) := by
  rcases hS with ⟨ψ₁, rfl, hψ₁⟩
  rcases hT with ⟨ψ₂, rfl, hψ₂⟩
  refine ⟨ψ₁ + ψ₂, map_add _ _ _, (hψ₁.add hψ₂).congr ?_⟩
  filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with ξ hξ
  simp only [Pi.add_apply, hξ, mul_add]

theorem MemSpectralBarron.neg {T : H →L[ℂ] H} (hT : MemSpectralBarron hm hirr hsq γ s T) :
    MemSpectralBarron hm hirr hsq γ s (-T) := by
  rcases hT with ⟨ψ, rfl, hψ⟩
  refine ⟨-ψ, map_neg _ _, hψ.neg.congr ?_⟩
  filter_upwards [Lp.coeFn_neg ψ] with ξ hξ
  simp only [Pi.neg_apply, hξ, mul_neg]

theorem MemSpectralBarron.sub {S T : H →L[ℂ] H}
    (hS : MemSpectralBarron hm hirr hsq γ s S) (hT : MemSpectralBarron hm hirr hsq γ s T) :
    MemSpectralBarron hm hirr hsq γ s (S - T) :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

theorem MemSpectralBarron.smul (c : ℂ) {T : H →L[ℂ] H}
    (hT : MemSpectralBarron hm hirr hsq γ s T) :
    MemSpectralBarron hm hirr hsq γ s (c • T) := by
  rcases hT with ⟨ψ, rfl, hψ⟩
  refine ⟨c • ψ, map_smul _ _ _, (hψ.const_mul c).congr ?_⟩
  filter_upwards [Lp.coeFn_smul c ψ] with ξ hξ
  simp only [Pi.smul_apply, smul_eq_mul, hξ]
  ring

theorem memSpectralBarron_zero_iff (T : H →L[ℂ] H) :
    MemSpectralBarron hm hirr hsq γ 0 T ↔
      ∃ ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq),
        QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ = T :=
  ⟨fun ⟨ψ, hψ, _⟩ ↦ ⟨ψ, hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ, by
    simpa only [barronSymbolWeight_zero, Complex.ofReal_one, one_mul] using
      L1.integrable_coeFn ψ⟩⟩

theorem memSpectralBarron_of_integrable_weighted {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hfw : Integrable (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) * f ξ)
      (hm.plancherelMeasure hirr hsq)) :
    MemSpectralBarron hm hirr hsq γ s (QuantumHarmonic.invQuantumFourier hm hirr hsq f hf) :=
  ⟨(memLp_one_iff_integrable.mpr hf).toLp f,
    QuantumHarmonic.invQuantumFourierL1_toLp hm hirr hsq hf,
    hfw.congr ((memLp_one_iff_integrable.mpr hf).coeFn_toLp.mono fun _ hξ ↦ by
      dsimp only
      rw [hξ])⟩

theorem MemSpectralBarron.of_le {t : ℝ} (hst : s ≤ t) (hγ : IsBarronWeight γ) {T : H →L[ℂ] H}
    (hT : MemSpectralBarron hm hirr hsq γ t T) : MemSpectralBarron hm hirr hsq γ s T := by
  rcases hT with ⟨ψ, hψ, hψt⟩
  refine ⟨ψ, hψ, Integrable.mono' hψt.norm
    ((hγ.aestronglyMeasurable_barronSymbolWeight_complex s).mul (Lp.aestronglyMeasurable ψ))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ),
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ t ξ)]
  exact mul_le_mul_of_nonneg_right (barronSymbolWeight_mono γ hst ξ) (norm_nonneg _)

end VectorOps

section Compatibility

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Characterization of `MemSpectralBarron` on Hilbert–Schmidt operators
`T : SchattenEnd ℂ H 2 one_le_two` for `0 ≤ s`. -/
theorem memSpectralBarron_iff_of_isHilbertSchmidt
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) (T : SchattenEnd ℂ H 2 one_le_two) :
    MemSpectralBarron hm hirr hsq γ s T.toContinuousLinearMap ↔
      Integrable (fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ s ξ : ℂ) *
          (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ)
        (hm.plancherelMeasure hirr hsq) := by
  refine ⟨fun ⟨ψ, hψ, hψw⟩ ↦ hψw.congr
    ((QuantumHarmonic.ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq
      hm hirr hsq T hψ).mono fun _ hξ ↦ by dsimp only; rw [hξ]), fun hTw ↦ ?_⟩
  have hf_int : Integrable
      (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)
      (hm.plancherelMeasure hirr hsq) :=
    hTw.norm.mono' (Lp.aestronglyMeasurable _) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_barronSymbolWeight γ hs ξ))
  exact ⟨(memLp_one_iff_integrable.mpr hf_int).toLp _,
    (QuantumHarmonic.invQuantumFourierL1_toLp hm hirr hsq hf_int).trans
      (QuantumHarmonic.eq_invQuantumFourier_of_ae_eq hm hirr hsq T hf_int
        Filter.EventuallyEq.rfl).symm,
    hTw.congr ((memLp_one_iff_integrable.mpr hf_int).coeFn_toLp.mono fun _ hξ ↦ by
      dsimp only
      rw [hξ])⟩

/-- Characterization of `MemSpectralBarron` on trace-class operators
`T : SchattenEnd ℂ H 1 le_rfl` for `0 ≤ s`. -/
theorem memSpectralBarron_iff_of_mem_traceClass
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) (T : SchattenEnd ℂ H 1 le_rfl) :
    MemSpectralBarron hm hirr hsq γ s T.toContinuousLinearMap ↔
      Integrable (fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ s ξ : ℂ) * QuantumHarmonic.quantumFourierOfTraceClass hm T ξ)
        (hm.plancherelMeasure hirr hsq) := by
  let T₂ : SchattenEnd ℂ H 2 one_le_two := T.ofLe one_le_two one_le_two
  have hae := QuantumHarmonic.quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq T
  rw [← SchattenSpace.toContinuousLinearMap_ofLe one_le_two one_le_two T,
    memSpectralBarron_iff_of_isHilbertSchmidt hm hirr hsq γ hs T₂]
  exact ⟨fun h ↦ h.congr (hae.mono fun _ hξ ↦ by dsimp only; rw [hξ]),
    fun h ↦ h.congr (hae.symm.mono fun _ hξ ↦ by dsimp only; rw [hξ])⟩

end Compatibility
end Membership

/-! ### 4. The Normed Space `SpectralBarronSpace` -/

section SpectralBarronSpaceSection

/-- The spectral Barron space `𝔟^s_γ(H)` (Definition 3.1, `qBarron_spaces.tex:212-221`) of
bounded operators `T` on `H` satisfying `MemSpectralBarron hm hirr hsq γ s T`, equipped with the
weighted `L¹(ν_U)` norm of the unique quantum Fourier symbol. -/
@[ext]
structure SpectralBarronSpace
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) where
  /-- Underlying bounded linear operator on `H`. -/
  toContinuousLinearMap : H →L[ℂ] H
  /-- Proof that `toContinuousLinearMap` belongs to the spectral Barron space. -/
  mem_spectralBarron : MemSpectralBarron hm hirr hsq γ s toContinuousLinearMap

namespace SpectralBarronSpace

section API

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
  {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
  {γ : PontryaginDual G → ℝ} {hγ : IsBarronWeight γ} {s : ℝ}

theorem toContinuousLinearMap_inj {S T : SpectralBarronSpace hm hirr hsq γ hγ s} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  ⟨fun h ↦ SpectralBarronSpace.ext h, fun h ↦ h ▸ rfl⟩

theorem toContinuousLinearMap_injective :
    Function.Injective (SpectralBarronSpace.toContinuousLinearMap :
      SpectralBarronSpace hm hirr hsq γ hγ s → H →L[ℂ] H) :=
  fun _ _ h ↦ SpectralBarronSpace.ext h

/-- Complex vector-space addition and negation on `SpectralBarronSpace ... s`. -/
instance instAddCommGroupSpectralBarronSpace :
    AddCommGroup (SpectralBarronSpace hm hirr hsq γ hγ s) where
  zero := ⟨0, memSpectralBarron_zero⟩
  add S T := ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    S.mem_spectralBarron.add T.mem_spectralBarron⟩
  neg T := ⟨-T.toContinuousLinearMap, T.mem_spectralBarron.neg⟩
  sub S T := ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    S.mem_spectralBarron.sub T.mem_spectralBarron⟩
  nsmul n T := ⟨n • T.toContinuousLinearMap, by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ n] using T.mem_spectralBarron.smul (n : ℂ)⟩
  zsmul z T := ⟨z • T.toContinuousLinearMap, by
    simpa only [← Int.cast_smul_eq_zsmul ℂ z] using T.mem_spectralBarron.smul (z : ℂ)⟩
  zero_add _ := SpectralBarronSpace.ext (zero_add _)
  add_zero _ := SpectralBarronSpace.ext (add_zero _)
  add_assoc _ _ _ := SpectralBarronSpace.ext (add_assoc _ _ _)
  neg_add_cancel _ := SpectralBarronSpace.ext (neg_add_cancel _)
  add_comm _ _ := SpectralBarronSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SpectralBarronSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SpectralBarronSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := SpectralBarronSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := SpectralBarronSpace.ext (zero_smul ℤ _)
  zsmul_succ' n T := SpectralBarronSpace.ext (by
    change (((n + 1 : ℕ) : ℤ) • T.toContinuousLinearMap) =
      (n : ℤ) • T.toContinuousLinearMap + T.toContinuousLinearMap
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n T := SpectralBarronSpace.ext (by
    change (Int.negSucc n • T.toContinuousLinearMap) = -((n.succ : ℤ) • T.toContinuousLinearMap)
    rw [negSucc_zsmul, natCast_zsmul])

/-- Complex scalar multiplication on `SpectralBarronSpace ... s`. -/
instance instModuleComplexSpectralBarronSpace :
    Module ℂ (SpectralBarronSpace hm hirr hsq γ hγ s) where
  smul c T := ⟨c • T.toContinuousLinearMap, T.mem_spectralBarron.smul c⟩
  one_smul _ := SpectralBarronSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := SpectralBarronSpace.ext (mul_smul _ _ _)
  smul_zero _ := SpectralBarronSpace.ext (smul_zero _)
  smul_add _ _ _ := SpectralBarronSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := SpectralBarronSpace.ext (add_smul _ _ _)
  zero_smul _ := SpectralBarronSpace.ext (zero_smul ℂ _)

@[simp, grind =]
theorem toContinuousLinearMap_zero :
    (0 : SpectralBarronSpace hm hirr hsq γ hγ s).toContinuousLinearMap = 0 := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_add (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_neg (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_sub (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_smul (c : ℂ) (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := by rfl

/-- The unique `L¹(ν_U)` quantum Fourier symbol `ℱ_U(T)` of `T ∈ 𝔟^s_γ(H)`. -/
def fourierSymbol :
    SpectralBarronSpace hm hirr hsq γ hγ s →ₗ[ℂ] Lp ℂ 1 (hm.plancherelMeasure hirr hsq) where
  toFun T := Classical.choose T.mem_spectralBarron
  map_add' S T := QuantumHarmonic.invQuantumFourierL1_injective hm hirr hsq <| by
    rw [map_add, (Classical.choose_spec S.mem_spectralBarron).1,
      (Classical.choose_spec T.mem_spectralBarron).1,
      (Classical.choose_spec (S + T).mem_spectralBarron).1, toContinuousLinearMap_add]
  map_smul' c T := QuantumHarmonic.invQuantumFourierL1_injective hm hirr hsq <| by
    rw [RingHom.id_apply, map_smul, (Classical.choose_spec T.mem_spectralBarron).1,
      (Classical.choose_spec (c • T).mem_spectralBarron).1, toContinuousLinearMap_smul]

theorem invQuantumFourierL1_fourierSymbol (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    QuantumHarmonic.invQuantumFourierL1 hm hirr hsq T.fourierSymbol =
      T.toContinuousLinearMap :=
  (Classical.choose_spec T.mem_spectralBarron).1

@[simp, grind =]
theorem invQuantumFourier_fourierSymbol (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    QuantumHarmonic.invQuantumFourier hm hirr hsq (T.fourierSymbol : PontryaginDual G → ℂ)
        (L1.integrable_coeFn T.fourierSymbol) =
      T.toContinuousLinearMap := by
  simpa only [QuantumHarmonic.invQuantumFourierL1_apply] using T.invQuantumFourierL1_fourierSymbol

theorem fourierSymbol_of_invQuantumFourierL1 (T : SpectralBarronSpace hm hirr hsq γ hγ s)
    {ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)}
    (hψ : QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ = T.toContinuousLinearMap) :
    T.fourierSymbol = ψ :=
  QuantumHarmonic.invQuantumFourierL1_injective hm hirr hsq
    (T.invQuantumFourierL1_fourierSymbol.trans hψ.symm)

theorem fourierSymbol_injective :
    Function.Injective (SpectralBarronSpace.fourierSymbol :
      SpectralBarronSpace hm hirr hsq γ hγ s → Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :=
  fun S T hST ↦ SpectralBarronSpace.ext <| by
    rw [← S.invQuantumFourierL1_fourierSymbol, ← T.invQuantumFourierL1_fourierSymbol, hST]

theorem integrable_weighted_fourierSymbol (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    Integrable (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq) :=
  (Classical.choose_spec T.mem_spectralBarron).2

theorem fourierSymbol_ae_of_isHilbertSchmidt [SecondCountableTopology G]
    (T : SpectralBarronSpace hm hirr hsq γ hγ s)
    (T₂ : SchattenEnd ℂ H 2 one_le_two) (hT : T₂.toContinuousLinearMap = T.toContinuousLinearMap) :
    (T.fourierSymbol : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ : PontryaginDual G → ℂ) :=
  QuantumHarmonic.ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq hm hirr hsq T₂
    (T.invQuantumFourierL1_fourierSymbol.trans hT.symm)

theorem fourierSymbol_ae_of_mem_traceClass [SecondCountableTopology G]
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) (T₁ : SchattenEnd ℂ H 1 le_rfl)
    (hT : T₁.toContinuousLinearMap = T.toContinuousLinearMap) :
    (T.fourierSymbol : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      QuantumHarmonic.quantumFourierOfTraceClass hm T₁ :=
  (T.fourierSymbol_ae_of_isHilbertSchmidt (T₁.ofLe one_le_two one_le_two)
    (by rw [SchattenSpace.toContinuousLinearMap_ofLe, hT])).trans
    (QuantumHarmonic.quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq T₁)

/-- The weighted Fourier symbol `(1 + γ ξ ^ 2) ^ (s / 2) * ℱ_U(T)(ξ)` viewed in `Lp ℂ 1 ν_U`. -/
def weightedFourierLp :
    SpectralBarronSpace hm hirr hsq γ hγ s →ₗ[ℂ] Lp ℂ 1 (hm.plancherelMeasure hirr hsq) where
  toFun T := (memLp_one_iff_integrable.mpr T.integrable_weighted_fourierSymbol).toLp
    (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ)
  map_add' S T := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add S.fourierSymbol T.fourierSymbol] with ξ hξ
    rw [map_add, Pi.add_apply]
    simp only [Pi.add_apply] at hξ
    rw [hξ, mul_add]
  map_smul' c T := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c T.fourierSymbol] with ξ hξ
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul] at hξ
    rw [hξ]
    ring

theorem weightedFourierLp_ae (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (T.weightedFourierLp : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ s ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ :=
  (memLp_one_iff_integrable.mpr T.integrable_weighted_fourierSymbol).coeFn_toLp

theorem weightedFourierLp_injective :
    Function.Injective (SpectralBarronSpace.weightedFourierLp :
      SpectralBarronSpace hm hirr hsq γ hγ s → Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) := by
  intro S T hST
  have hsub : (S - T).weightedFourierLp = 0 := by rw [map_sub, hST, sub_self]
  have hae0 : ((S - T).weightedFourierLp : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq] 0 :=
    hsub ▸ Lp.coeFn_zero ℂ 1 (hm.plancherelMeasure hirr hsq)
  have hae_sym : ((S - T).fourierSymbol : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq] 0 := by
    filter_upwards [hae0, (S - T).weightedFourierLp_ae] with ξ h0 h1
    exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_left
      (Complex.ofReal_ne_zero.mpr (barronSymbolWeight_ne_zero γ s ξ))
  exact sub_eq_zero.mp (fourierSymbol_injective
    ((Lp.ext_iff.mpr (hae_sym.trans (Lp.coeFn_zero ℂ 1 _).symm)).trans (map_zero _).symm))

/-- Induced `NormedAddCommGroup` structure on `SpectralBarronSpace ... s` pulled back from
`Lp ℂ 1 ν_U` along `weightedFourierLp`. -/
instance instNormedAddCommGroupSpectralBarronSpace :
    NormedAddCommGroup (SpectralBarronSpace hm hirr hsq γ hγ s) :=
  NormedAddCommGroup.induced (SpectralBarronSpace hm hirr hsq γ hγ s)
    (Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    SpectralBarronSpace.weightedFourierLp weightedFourierLp_injective

/-- Induced `NormedSpace ℂ` structure on `SpectralBarronSpace ... s`. -/
instance instNormedSpaceComplexSpectralBarronSpace :
    NormedSpace ℂ (SpectralBarronSpace hm hirr hsq γ hγ s) :=
  NormedSpace.induced ℂ (SpectralBarronSpace hm hirr hsq γ hγ s)
    (Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    SpectralBarronSpace.weightedFourierLp

theorem norm_def (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖T‖ = ‖T.weightedFourierLp‖ := by rfl

theorem norm_eq_norm_weightedFourierLp (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖T‖ = ‖T.weightedFourierLp‖ := by rfl

theorem norm_eq_integral (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖T‖ = ∫ ξ : PontryaginDual G,
      barronSymbolWeight γ s ξ * ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖
      ∂(hm.plancherelMeasure hirr hsq) := by
  rw [norm_eq_norm_weightedFourierLp, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [T.weightedFourierLp_ae] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]

theorem norm_eq_integral_of_isHilbertSchmidt [SecondCountableTopology G]
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) (T₂ : SchattenEnd ℂ H 2 one_le_two)
    (hT : T₂.toContinuousLinearMap = T.toContinuousLinearMap) :
    ‖T‖ = ∫ ξ : PontryaginDual G, barronSymbolWeight γ s ξ *
      ‖(QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ : PontryaginDual G → ℂ) ξ‖
      ∂(hm.plancherelMeasure hirr hsq) :=
  T.norm_eq_integral.trans <| integral_congr_ae <|
    (T.fourierSymbol_ae_of_isHilbertSchmidt T₂ hT).mono fun _ hξ ↦ by dsimp only; rw [hξ]

theorem norm_eq_integral_of_mem_traceClass [SecondCountableTopology G]
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) (T₁ : SchattenEnd ℂ H 1 le_rfl)
    (hT : T₁.toContinuousLinearMap = T.toContinuousLinearMap) :
    ‖T‖ = ∫ ξ : PontryaginDual G, barronSymbolWeight γ s ξ *
      ‖QuantumHarmonic.quantumFourierOfTraceClass hm T₁ ξ‖
      ∂(hm.plancherelMeasure hirr hsq) :=
  T.norm_eq_integral.trans <| integral_congr_ae <|
    (T.fourierSymbol_ae_of_mem_traceClass T₁ hT).mono fun _ hξ ↦ by dsimp only; rw [hξ]

theorem toContinuousLinearMap_norm_le_of_nonneg (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ := by
  rw [← T.invQuantumFourierL1_fourierSymbol, T.norm_eq_integral]
  refine (QuantumHarmonic.norm_invQuantumFourierL1_apply_le hm hirr hsq T.fourierSymbol).trans ?_
  rw [L1.norm_eq_integral_norm]
  exact integral_mono (L1.integrable_coeFn T.fourierSymbol).norm
    (T.integrable_weighted_fourierSymbol.norm.congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]))
    fun ξ ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_barronSymbolWeight γ hs ξ)

theorem isCompactOperator_toContinuousLinearMap
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    IsCompactOperator T.toContinuousLinearMap :=
  T.invQuantumFourierL1_fourierSymbol ▸ (fulsche_prop_6_26_Lp hm hirr hsq T.fourierSymbol).1

theorem toContinuousLinearMap_mem_compactOperator
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    T.toContinuousLinearMap ∈ compactOperator (RingHom.id ℂ) H H :=
  T.isCompactOperator_toContinuousLinearMap

section ExplicitAPI

variable (hm hirr hsq γ hγ s)

/-- Construct an element of `SpectralBarronSpace` from a `ψ : Lp ℂ 1 ν_U` whose weighted product
`(barronSymbolWeight γ s · : ℂ) * ψ` is `ν_U`-integrable. -/
def mkOfWeightedSymbol (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    (hψ : Integrable (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq)) :
    SpectralBarronSpace hm hirr hsq γ hγ s :=
  ⟨QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ, ⟨ψ, rfl, hψ⟩⟩

@[simp, grind =]
theorem toContinuousLinearMap_mkOfWeightedSymbol (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    (hψ : Integrable (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq)) :
    (mkOfWeightedSymbol hm hirr hsq γ hγ s ψ hψ).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ := by rfl

@[simp, grind =]
theorem fourierSymbol_mkOfWeightedSymbol (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    (hψ : Integrable (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq)) :
    (mkOfWeightedSymbol hm hirr hsq γ hγ s ψ hψ).fourierSymbol = ψ :=
  fourierSymbol_of_invQuantumFourierL1 _
    (toContinuousLinearMap_mkOfWeightedSymbol hm hirr hsq γ hγ s ψ hψ)

/-- Continuous inclusion `SpectralBarronSpace ... s →L[ℂ] (H →L[ℂ] H)` for `0 ≤ s`. -/
def toContinuousLinearMapCLM (hs : 0 ≤ s) :
    SpectralBarronSpace hm hirr hsq γ hγ s →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := SpectralBarronSpace.toContinuousLinearMap
      map_add' := toContinuousLinearMap_add
      map_smul' := toContinuousLinearMap_smul }
    1 fun T ↦ by rw [one_mul]; exact T.toContinuousLinearMap_norm_le_of_nonneg hs

theorem toContinuousLinearMapCLM_def (hs : 0 ≤ s) :
    (toContinuousLinearMapCLM hm hirr hsq γ hγ s hs :
      SpectralBarronSpace hm hirr hsq γ hγ s → H →L[ℂ] H) =
      SpectralBarronSpace.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMapCLM_apply (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    toContinuousLinearMapCLM hm hirr hsq γ hγ s hs T = T.toContinuousLinearMap := by rfl

theorem norm_toContinuousLinearMapCLM_le (hs : 0 ≤ s) :
    ‖toContinuousLinearMapCLM hm hirr hsq γ hγ s hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ExplicitAPI
end API
end SpectralBarronSpace

end SpectralBarronSpaceSection

/-! ### 5. Banach Completeness, the Transformer `𝔔_{γ,s}`, and Compactness -/

section CompletenessAndTransformer

private lemma integrable_zero_weight {K : Type*} [MeasurableSpace K] {ν : Measure K}
    (γ : K → ℝ) (ψ : Lp ℂ 1 ν) :
    Integrable (fun ξ : K ↦ (barronSymbolWeight γ 0 ξ : ℂ) * (ψ : K → ℂ) ξ) ν := by
  simpa only [barronSymbolWeight_zero, Complex.ofReal_one, one_mul] using L1.integrable_coeFn ψ

private lemma integrable_neg_weight_mul {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {γ : K → ℝ} (hγ : IsBarronWeight γ) {s : ℝ} (hs : 0 ≤ s) (ψ : Lp ℂ 1 ν) :
    Integrable (fun ξ : K ↦ (((1 + γ ξ ^ 2) ^ (-s) : ℝ) : ℂ) * (ψ : K → ℂ) ξ) ν := by
  have hmeas : AEStronglyMeasurable (fun ξ : K ↦ (((1 + γ ξ ^ 2) ^ (-s) : ℝ) : ℂ)) ν := by
    simpa only [barronSymbolWeight_def, neg_mul, neg_div, mul_div_cancel_left₀ s two_ne_zero] using
      hγ.aestronglyMeasurable_barronSymbolWeight_complex (-(2 * s))
  refine (L1.integrable_coeFn ψ).norm.mono' (hmeas.mul (Lp.aestronglyMeasurable ψ))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hle : (1 + γ ξ ^ 2) ^ (-s) ≤ 1 := by
    simpa only [barronSymbolWeight_apply, neg_mul, neg_div,
      mul_div_cancel_left₀ s two_ne_zero] using
      barronSymbolWeight_le_one_of_nonpos γ (by linarith : -(2 * s) ≤ 0) ξ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

private lemma integrable_weighted_invSymbol {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {γ : K → ℝ} (hγ : IsBarronWeight γ) {s : ℝ} (hs : 0 ≤ s) (ψ : Lp ℂ 1 ν) :
    Integrable (fun ξ : K ↦ (barronSymbolWeight γ (2 * s) ξ : ℂ) *
      (((memLp_one_iff_integrable.mpr (integrable_neg_weight_mul hγ hs ψ)).toLp _) : K → ℂ) ξ)
      ν := by
  refine (L1.integrable_coeFn ψ).congr ?_
  filter_upwards [(memLp_one_iff_integrable.mpr (integrable_neg_weight_mul hγ hs ψ)).coeFn_toLp]
    with ξ hξ
  rw [hξ, barronSymbolWeight_two_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

section MainTheorems

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

/-- **Theorem 3.2** (`qBarron_spaces.tex:224-231`): linear isometric
isomorphism `𝔟^0_γ(H) ≃ₗᵢ[ℂ] L¹(ν_U)` given by the quantum Fourier symbol `T ↦ ℱ_U(T)` and
inverse `ψ ↦ ℱ_U⁻¹(ψ)`. -/
def spectralBarronZeroEquivL1 :
    SpectralBarronSpace hm hirr hsq γ hγ 0 ≃ₗᵢ[ℂ] Lp ℂ 1 (hm.plancherelMeasure hirr hsq) where
  toLinearEquiv :=
    { toFun := SpectralBarronSpace.fourierSymbol
      invFun := fun ψ ↦ SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ 0 ψ
        (integrable_zero_weight γ ψ)
      left_inv := fun T ↦ SpectralBarronSpace.ext <| by
        rw [SpectralBarronSpace.toContinuousLinearMap_mkOfWeightedSymbol,
          SpectralBarronSpace.invQuantumFourierL1_fourierSymbol]
      right_inv := fun ψ ↦ SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol
        hm hirr hsq γ hγ 0 ψ (integrable_zero_weight γ ψ)
      map_add' := map_add _
      map_smul' := map_smul _ }
  norm_map' := fun T ↦ by
    change ‖T.fourierSymbol‖ = ‖T‖
    rw [SpectralBarronSpace.norm_eq_integral, L1.norm_eq_integral_norm]
    simp only [barronSymbolWeight_zero, one_mul]

@[simp, grind =]
theorem spectralBarronZeroEquivL1_apply (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    spectralBarronZeroEquivL1 hm hirr hsq γ hγ T = T.fourierSymbol := by rfl

@[simp, grind =]
theorem fourierSymbol_spectralBarronZeroEquivL1_symm
    (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    ((spectralBarronZeroEquivL1 hm hirr hsq γ hγ).symm ψ).fourierSymbol = ψ :=
  SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol
    hm hirr hsq γ hγ 0 ψ (integrable_zero_weight γ ψ)

@[simp, grind =]
theorem toContinuousLinearMap_spectralBarronZeroEquivL1_symm
    (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    ((spectralBarronZeroEquivL1 hm hirr hsq γ hγ).symm ψ).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourierL1 hm hirr hsq ψ := by rfl

/-- **Theorem 3.2** (`qBarron_spaces.tex:224-231`): `𝔟^0_γ(H)` is a complete normed space. -/
instance spectralBarronSpace_zero_completeSpace :
    CompleteSpace (SpectralBarronSpace hm hirr hsq γ hγ 0) :=
  (spectralBarronZeroEquivL1 hm hirr hsq γ hγ).toIsometryEquiv.completeSpace

/-- **Theorem 3.3** (`qBarron_spaces.tex:234-245`): for `s ≥ 0`, the
transformer `𝔔_{γ,s}(T) = ℱ_U⁻¹[(1 + γ(ξ)²)^s ℱ_U(T)]` is a linear isometric isomorphism from
`𝔟^{2s}_γ(H)` onto `𝔟^0_γ(H)`. -/
def barronTransformer (s : ℝ) (hs : 0 ≤ s) :
    SpectralBarronSpace hm hirr hsq γ hγ (2 * s) ≃ₗᵢ[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ 0 where
  toLinearEquiv :=
    { toFun := fun T ↦ (spectralBarronZeroEquivL1 hm hirr hsq γ hγ).symm T.weightedFourierLp
      invFun := fun S ↦
        SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ (2 * s)
          ((memLp_one_iff_integrable.mpr (integrable_neg_weight_mul hγ hs S.fourierSymbol)).toLp _)
          (integrable_weighted_invSymbol hγ hs S.fourierSymbol)
      left_inv := fun T ↦ by
        apply SpectralBarronSpace.fourierSymbol_injective
        rw [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol, Lp.ext_iff]
        set S := (spectralBarronZeroEquivL1 hm hirr hsq γ hγ).symm T.weightedFourierLp
        filter_upwards [(memLp_one_iff_integrable.mpr
          (integrable_neg_weight_mul hγ hs S.fourierSymbol)).coeFn_toLp, T.weightedFourierLp_ae]
          with ξ hξ1 hξ2
        rw [hξ1, fourierSymbol_spectralBarronZeroEquivL1_symm, hξ2, barronSymbolWeight_two_mul,
          ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_add_cancel,
          Real.rpow_zero, Complex.ofReal_one, one_mul]
      right_inv := fun S ↦ by
        apply SpectralBarronSpace.fourierSymbol_injective
        rw [fourierSymbol_spectralBarronZeroEquivL1_symm, Lp.ext_iff]
        set T := SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ (2 * s) _
          (integrable_weighted_invSymbol hγ hs S.fourierSymbol)
        filter_upwards [T.weightedFourierLp_ae, (memLp_one_iff_integrable.mpr
          (integrable_neg_weight_mul hγ hs S.fourierSymbol)).coeFn_toLp] with ξ hξ1 hξ2
        rw [hξ1, SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol, hξ2,
          barronSymbolWeight_two_mul, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one,
          one_mul]
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
  norm_map' := fun T ↦ by
    change ‖(spectralBarronZeroEquivL1 hm hirr hsq γ hγ).symm T.weightedFourierLp‖ = ‖T‖
    rw [LinearIsometryEquiv.norm_map, SpectralBarronSpace.norm_eq_norm_weightedFourierLp]

theorem toContinuousLinearMap_barronTransformer (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    (barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourierL1 hm hirr hsq T.weightedFourierLp := by rfl

theorem fourierSymbol_barronTransformer_eq_weightedFourierLp (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    (barronTransformer hm hirr hsq γ hγ s hs T).fourierSymbol = T.weightedFourierLp :=
  fourierSymbol_spectralBarronZeroEquivL1_symm hm hirr hsq γ hγ T.weightedFourierLp

theorem fourierSymbol_barronTransformer (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    ((barronTransformer hm hirr hsq γ hγ s hs T).fourierSymbol : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (((1 + γ ξ ^ 2) ^ s : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  rw [fourierSymbol_barronTransformer_eq_weightedFourierLp]
  filter_upwards [T.weightedFourierLp_ae] with ξ hξ
  rw [hξ, barronSymbolWeight_two_mul]

theorem norm_barronTransformer (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    ‖barronTransformer hm hirr hsq γ hγ s hs T‖ = ‖T‖ :=
  (barronTransformer hm hirr hsq γ hγ s hs).norm_map T

theorem fourierSymbol_barronTransformer_symm (s : ℝ) (hs : 0 ≤ s)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (((barronTransformer hm hirr hsq γ hγ s hs).symm S).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (((1 + γ ξ ^ 2) ^ (-s) : ℝ) : ℂ) * (S.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  change ((SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ (2 * s)
    ((memLp_one_iff_integrable.mpr (integrable_neg_weight_mul hγ hs S.fourierSymbol)).toLp _)
    (integrable_weighted_invSymbol hγ hs S.fourierSymbol)).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq] _
  rw [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol]
  exact (memLp_one_iff_integrable.mpr
    (integrable_neg_weight_mul hγ hs S.fourierSymbol)).coeFn_toLp

theorem barronTransformer_surjective (s : ℝ) (hs : 0 ≤ s) :
    Function.Surjective (barronTransformer hm hirr hsq γ hγ s hs) :=
  (barronTransformer hm hirr hsq γ hγ s hs).surjective

/-- **Corollary 3.4** (`qBarron_spaces.tex:247-252`): for every `s ≥ 0`, the spectral Barron space
`𝔟^s_γ(H)` is complete. -/
theorem spectralBarronSpace_completeSpace (s : ℝ) (hs : 0 ≤ s) :
    CompleteSpace (SpectralBarronSpace hm hirr hsq γ hγ s) := by
  have hcomp : CompleteSpace (SpectralBarronSpace hm hirr hsq γ hγ (2 * (s / 2))) :=
    (barronTransformer hm hirr hsq γ hγ (s / 2)
      (div_nonneg hs zero_le_two)).toIsometryEquiv.completeSpace
  rwa [show 2 * (s / 2) = s by ring] at hcomp

/-- **Theorem 3.5** (`qBarron_spaces.tex:257-265`): for `s ≥ 0`, the transformer `𝔔_{γ,s}`
viewed as a map into compact operators `𝔟^{2s}_γ(H) →L[ℂ] compactOperator (RingHom.id ℂ) H H`
is bounded with operator norm `≤ 1`. -/
def barronTransformerToCompact (s : ℝ) (hs : 0 ≤ s) :
    SpectralBarronSpace hm hirr hsq γ hγ (2 * s) →L[ℂ]
      compactOperator (RingHom.id ℂ) H H :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        (⟨(barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap,
          SpectralBarronSpace.toContinuousLinearMap_mem_compactOperator _⟩ :
          compactOperator (RingHom.id ℂ) H H)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    1 fun T ↦ by
      rw [one_mul]
      change ‖(barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap‖ ≤ ‖T‖
      exact (SpectralBarronSpace.toContinuousLinearMap_norm_le_of_nonneg le_rfl _).trans_eq
        (norm_barronTransformer hm hirr hsq γ hγ s hs T)

theorem barronTransformerToCompact_def (s : ℝ) (hs : 0 ≤ s) :
    (fun T ↦ ((barronTransformerToCompact hm hirr hsq γ hγ s hs T :
        compactOperator (RingHom.id ℂ) H H) : H →L[ℂ] H)) =
      fun T ↦ (barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem barronTransformerToCompact_apply_coe (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    ((barronTransformerToCompact hm hirr hsq γ hγ s hs T :
        compactOperator (RingHom.id ℂ) H H) : H →L[ℂ] H) =
      (barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap := by rfl

theorem norm_barronTransformerToCompact_apply_le (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (2 * s)) :
    ‖barronTransformerToCompact hm hirr hsq γ hγ s hs T‖ ≤ ‖T‖ :=
  ((SpectralBarronSpace.toContinuousLinearMap_norm_le_of_nonneg le_rfl _).trans_eq
    (norm_barronTransformer hm hirr hsq γ hγ s hs T) :
    ‖(barronTransformer hm hirr hsq γ hγ s hs T).toContinuousLinearMap‖ ≤ ‖T‖)

theorem norm_barronTransformerToCompact_le (s : ℝ) (hs : 0 ≤ s) :
    ‖barronTransformerToCompact hm hirr hsq γ hγ s hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end MainTheorems
end CompletenessAndTransformer

end Papers.arxiv_2509_14676
