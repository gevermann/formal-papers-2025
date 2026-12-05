module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On Laplace transform on
   semitattices", arXiv:2512.06857, https://arxiv.org/abs/2512.06857v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SemicharacterLaplace
public import PaperLib.Order.MobiusInversion.SubsetInclusion
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Inverse Formula for the Laplace Transform on Discrete Semilattices

This module formalizes Section 2.2 ("The inverse formula for the Laplace transform on discrete
semilattices") of A. R. Mirotin, *"On Laplace transform on semitattices"* (`arXiv:2512.06857v1`),
under standard Lean axioms, building directly on `PaperLib.Analysis.SemicharacterLaplace`
and `PaperLib.Order.MobiusInversion.SubsetInclusion`.

## Main declarations

- **Discrete Laplace transform evaluation**:
  `discreteMeasure_laplaceTransform_eq_measure`, `discreteMeasure_integrableSemicharacter_iff`,
  `discreteMeasure_laplaceTransform_eq_measure_of_discrete`.
- **Summable set-ring $\mathfrak{R}$ and weighted atomic measure $\mu_\Phi$**:
  `summableSetRing`, `summableSetRing_def`, `mem_summableSetRing_iff`,
  `empty_mem_summableSetRing`, `subset_mem_summableSetRing`, `sdiff_mem_summableSetRing`,
  `inter_mem_summableSetRing`, `union_mem_summableSetRing`, `downwardSection_mem_summableSetRing`,
  `phiMeasure`, `phiMeasure_def`, `phiMeasure_apply`, `phiMeasure_ne_top_of_mem_ring`,
  `phiMeasure_lt_top_of_mem_ring`, `phiMeasure_real_eq_tsum`, `phiMeasure_iUnion`,
  `phiMeasure_real_iUnion`.
- **Finite-subset evaluation and hereditary function Laplace transform**:
  `phiMeasure_integrableSemicharacter_finite`, `phiMeasure_laplaceTransform_finite_eq_measure`,
  `phiMeasure_laplaceTransform_finset_eq_measure`, `phiMeasure_laplaceTransform_finite`,
  `phiMeasure_laplaceTransform_finite_re`, `phiMeasure_laplaceTransform_finite_eq_tsum`,
  `phiMeasure_laplaceTransform_finset`, `phiMeasure_laplaceTransform_finset_re`,
  `phiMeasure_laplaceTransform_hereditary`, `phiMeasure_laplaceTransform_hereditary_re`,
  `hereditaryFunctionLaplace_inversion`.
- **Quantum statistical mechanics lattice Hamiltonians**:
  `latticeHamiltonian_inversion`, `latticeHamiltonian_matrix2_witness`.
- **Combinatorial identity and Discrete Laplace Inversion Theorem**:
  `alternating_powerset_interval_sum`, `discrete_laplace_inversion_pointwise`,
  `discrete_laplace_inversion_pointwise_real`, `discrete_laplace_inversion_theorem`,
  `discrete_laplace_inversion_theorem_complex`,
  `discrete_laplace_inversion_theorem_of_discrete`,
  `discrete_laplace_inversion_theorem_complex_of_discrete`,
  `discrete_laplace_inversion_finset`, `discrete_laplace_inversion_finset_real`,
  `discrete_laplace_inversion_infinite_witness`.

## Source correspondence

Source file: `LaplaceTr.tex` (`arXiv:2512.06857v1`, Section 2.2,
lines 171--256):

- `LaplaceTr.tex:174--178`: `discreteMeasure_laplaceTransform_eq_measure`,
  `discreteMeasure_integrableSemicharacter_iff`,
  `discreteMeasure_laplaceTransform_eq_measure_of_discrete`.
- `LaplaceTr.tex:180--189`, Eq. `\ref{mu}`: `summableSetRing`, `summableSetRing_def`,
  `mem_summableSetRing_iff`, `empty_mem_summableSetRing`, `subset_mem_summableSetRing`,
  `sdiff_mem_summableSetRing`, `inter_mem_summableSetRing`, `union_mem_summableSetRing`,
  `downwardSection_mem_summableSetRing`, `phiMeasure`, `phiMeasure_def`, `phiMeasure_apply`,
  `phiMeasure_ne_top_of_mem_ring`, `phiMeasure_lt_top_of_mem_ring`, `phiMeasure_real_eq_tsum`,
  `phiMeasure_iUnion`, `phiMeasure_real_iUnion`.
- `LaplaceTr.tex:191--194`, Eq. `\ref{Hamiltonian}`:
  `phiMeasure_integrableSemicharacter_finite`, `phiMeasure_laplaceTransform_finite_eq_measure`,
  `phiMeasure_laplaceTransform_finset_eq_measure`, `phiMeasure_laplaceTransform_finite`,
  `phiMeasure_laplaceTransform_finite_re`, `phiMeasure_laplaceTransform_finite_eq_tsum`,
  `phiMeasure_laplaceTransform_finset`, `phiMeasure_laplaceTransform_finset_re`.
- `LaplaceTr.tex:196--201`, Remark & Eq. `\ref{Laplace for Phi}`:
  `phiMeasure_laplaceTransform_hereditary`, `phiMeasure_laplaceTransform_hereditary_re`,
  `hereditaryFunctionLaplace_inversion`.
- `LaplaceTr.tex:204--205`, Example `\ref{ex:02}`:
  `latticeHamiltonian_inversion`, `latticeHamiltonian_matrix2_witness`.
- `LaplaceTr.tex:209--255`, Eq. `\ref{sum}`, Theorem `\ref{th:Laplace Inverse}`,
  Eq. `\ref{discretL-1}`: `alternating_powerset_interval_sum`,
  `discrete_laplace_inversion_pointwise`, `discrete_laplace_inversion_pointwise_real`,
  `discrete_laplace_inversion_theorem`, `discrete_laplace_inversion_theorem_complex`,
  `discrete_laplace_inversion_theorem_of_discrete`,
  `discrete_laplace_inversion_theorem_complex_of_discrete`,
  `discrete_laplace_inversion_finset`, `discrete_laplace_inversion_finset_real`,
  `discrete_laplace_inversion_infinite_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_06857

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### 1. Discrete Laplace transform evaluation -/

section DiscreteEvaluation

/-- Evaluation of the Laplace transform of a measure `μ` on a union semilattice
`SetSemilattice S` at the principal support indicator semicharacter
`SetSemilattice.supportIndicatorSemichar S X`. -/
theorem discreteMeasure_laplaceTransform_eq_measure {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    (μ : Measure (SetSemilattice S)) (X : Set M)
    (hmeas : MeasurableSet {A : SetSemilattice S | (A : Set M) ⊆ X}) :
    measureLaplaceTransform μ (SetSemilattice.supportIndicatorSemichar S X) =
      ((μ.real {A : SetSemilattice S | (A : Set M) ⊆ X} : ℝ) : ℂ) :=
  measureLaplaceTransform_eq_of_eq_indicator μ hmeas
    (SetSemilattice.coe_supportIndicatorSemichar_eq_indicator S X)

/-- Admissibility (`IntegrableSemicharacter`) of `SetSemilattice.supportIndicatorSemichar S X`
against a measure `μ` on `SetSemilattice S` holds if and only if the downward section
`{A : SetSemilattice S | (A : Set M) ⊆ X}` has finite `μ`-measure. -/
theorem discreteMeasure_integrableSemicharacter_iff {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    (μ : Measure (SetSemilattice S)) (X : Set M)
    (hmeas : MeasurableSet {A : SetSemilattice S | (A : Set M) ⊆ X}) :
    IntegrableSemicharacter μ (SetSemilattice.supportIndicatorSemichar S X) ↔
      μ {A : SetSemilattice S | (A : Set M) ⊆ X} < ⊤ := by
  rw [integrableSemicharacter_iff, SetSemilattice.coe_supportIndicatorSemichar_eq_indicator]
  exact and_iff_right_of_imp (fun _ ↦ measurable_const.indicator hmeas)
    |>.trans (integrable_indicator_one_iff μ hmeas)

/-- On a discretely measurable union semilattice `SetSemilattice S`, the Laplace transform of
`μ` at `SetSemilattice.supportIndicatorSemichar S X` evaluates unconditionally to the complexified
real measure of `{A : SetSemilattice S | (A : Set M) ⊆ X}`. -/
theorem discreteMeasure_laplaceTransform_eq_measure_of_discrete {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [DiscreteMeasurableSpace (SetSemilattice S)]
    (μ : Measure (SetSemilattice S)) (X : Set M) :
    measureLaplaceTransform μ (SetSemilattice.supportIndicatorSemichar S X) =
      ((μ.real {A : SetSemilattice S | (A : Set M) ⊆ X} : ℝ) : ℂ) :=
  discreteMeasure_laplaceTransform_eq_measure S μ X MeasurableSet.of_discrete

end DiscreteEvaluation

/-! ### 2. Summable set-ring and weighted atomic measure -/

section SummableRingAndMeasure

/-- The set-ring of families `𝒜 ⊆ SetSemilattice S` consisting of finite subsets of `M` on
which `Φ : SetSemilattice S → ℝ` is summable. -/
def summableSetRing {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ) :
    Set (Set (SetSemilattice S)) :=
  discreteSummableRing S Φ

/-- Definitional unfolding of `summableSetRing`. -/
theorem summableSetRing_def {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ) :
    summableSetRing S Φ =
      {𝒜 : Set (SetSemilattice S) |
        (∀ A ∈ 𝒜, (A : Set M).Finite) ∧ Summable (fun A : 𝒜 ↦ Φ A)} := rfl

/-- Membership characterization for `summableSetRing`. -/
@[simp, grind =]
theorem mem_summableSetRing_iff {M : Type*} (S : Set (Set M)) (Φ : SetSemilattice S → ℝ)
    (𝒜 : Set (SetSemilattice S)) :
    𝒜 ∈ summableSetRing S Φ ↔
      (∀ A ∈ 𝒜, (A : Set M).Finite) ∧ Summable (fun A : 𝒜 ↦ Φ A) := Iff.rfl

/-- The empty family belongs to `summableSetRing S Φ`. -/
theorem empty_mem_summableSetRing {M : Type*} (S : Set (Set M))
    (Φ : SetSemilattice S → ℝ) :
    (∅ : Set (SetSemilattice S)) ∈ summableSetRing S Φ :=
  empty_mem_discreteSummableRing S Φ

/-- Downward closure of `summableSetRing S Φ` under subset inclusion. -/
theorem subset_mem_summableSetRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)} (hsub : 𝒜₁ ⊆ 𝒜₂)
    (h₂ : 𝒜₂ ∈ summableSetRing S Φ) : 𝒜₁ ∈ summableSetRing S Φ :=
  subset_mem_discreteSummableRing hsub h₂

/-- Closure of `summableSetRing S Φ` under set difference. -/
theorem sdiff_mem_summableSetRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ summableSetRing S Φ) : 𝒜₁ \ 𝒜₂ ∈ summableSetRing S Φ :=
  sdiff_mem_discreteSummableRing h₁

/-- Closure of `summableSetRing S Φ` under binary intersection. -/
theorem inter_mem_summableSetRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ summableSetRing S Φ) : 𝒜₁ ∩ 𝒜₂ ∈ summableSetRing S Φ :=
  inter_mem_discreteSummableRing h₁

/-- For non-negative `Φ`, `summableSetRing S Φ` is closed under binary union. -/
theorem union_mem_summableSetRing {M : Type*} {S : Set (Set M)}
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜₁ 𝒜₂ : Set (SetSemilattice S)}
    (h₁ : 𝒜₁ ∈ summableSetRing S Φ) (h₂ : 𝒜₂ ∈ summableSetRing S Φ) :
    𝒜₁ ∪ 𝒜₂ ∈ summableSetRing S Φ :=
  union_mem_discreteSummableRing hΦ h₁ h₂

/-- For any finite subset `X : Set M`, the downward section `{A : SetSemilattice S | A ⊆ X}`
belongs to `summableSetRing S Φ`. -/
theorem downwardSection_mem_summableSetRing {M : Type*} (S : Set (Set M))
    (Φ : SetSemilattice S → ℝ) {X : Set M} (hX : X.Finite) :
    {A : SetSemilattice S | (A : Set M) ⊆ X} ∈ summableSetRing S Φ :=
  downwardSection_mem_discreteSummableRing S Φ hX

/-- Atomic Borel measure on `SetSemilattice S` assigning mass `ENNReal.ofReal (Φ A)` to each
singleton `{A}`. -/
noncomputable def phiMeasure {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] (Φ : SetSemilattice S → ℝ) :
    Measure (SetSemilattice S) :=
  discreteWeightMeasure S Φ

/-- Definitional unfolding of `phiMeasure`. -/
theorem phiMeasure_def {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] (Φ : SetSemilattice S → ℝ) :
    phiMeasure S Φ =
      Measure.sum fun A : SetSemilattice S ↦ ENNReal.ofReal (Φ A) • Measure.dirac A := rfl

/-- Evaluation of `phiMeasure S Φ` on any measurable family `𝒜`. -/
theorem phiMeasure_apply {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)]
    (Φ : SetSemilattice S → ℝ) {𝒜 : Set (SetSemilattice S)} (h𝒜 : MeasurableSet 𝒜) :
    phiMeasure S Φ 𝒜 = ∑' A : 𝒜, ENNReal.ofReal (Φ A.1) :=
  discreteWeightMeasure_apply S Φ h𝒜

/-- Any measurable family `𝒜 ∈ summableSetRing S Φ` has non-top `phiMeasure S Φ` mass. -/
theorem phiMeasure_ne_top_of_mem_ring {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)}
    (h𝒜m : MeasurableSet 𝒜) (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    phiMeasure S Φ 𝒜 ≠ ⊤ :=
  discreteWeightMeasure_ne_top_of_mem_ring hΦ h𝒜m h𝒜

/-- Any measurable family `𝒜 ∈ summableSetRing S Φ` has finite `phiMeasure S Φ` measure. -/
theorem phiMeasure_lt_top_of_mem_ring {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)}
    (h𝒜m : MeasurableSet 𝒜) (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    phiMeasure S Φ 𝒜 < ⊤ :=
  (phiMeasure_ne_top_of_mem_ring S hΦ h𝒜m h𝒜).lt_top

/-- Real-valued measure `(phiMeasure S Φ).real 𝒜` on any measurable family
`𝒜 ∈ summableSetRing S Φ`. -/
theorem phiMeasure_real_eq_tsum {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)}
    (h𝒜m : MeasurableSet 𝒜) (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    (phiMeasure S Φ).real 𝒜 = ∑' A : 𝒜, Φ A.1 :=
  discreteWeightMeasure_real_of_mem_ring hΦ h𝒜m h𝒜

/-- Countable additivity of `phiMeasure S Φ` on pairwise disjoint measurable families. -/
theorem phiMeasure_iUnion {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] (Φ : SetSemilattice S → ℝ)
    {𝒜 : ℕ → Set (SetSemilattice S)} (h𝒜m : ∀ n, MeasurableSet (𝒜 n))
    (hdisj : Pairwise fun i j ↦ Disjoint (𝒜 i) (𝒜 j)) :
    phiMeasure S Φ (⋃ n, 𝒜 n) = ∑' n, phiMeasure S Φ (𝒜 n) :=
  measure_iUnion hdisj h𝒜m

/-- Countable additivity of `(phiMeasure S Φ).real` on pairwise disjoint measurable sequences in
`summableSetRing S Φ` whose countable union remains in `summableSetRing S Φ`. -/
theorem phiMeasure_real_iUnion {M : Type*} (S : Set (Set M))
    [MeasurableSpace (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : ℕ → Set (SetSemilattice S)}
    (h𝒜m : ∀ n, MeasurableSet (𝒜 n)) (hdisj : Pairwise fun i j ↦ Disjoint (𝒜 i) (𝒜 j))
    (hunion : (⋃ n, 𝒜 n) ∈ summableSetRing S Φ) :
    (phiMeasure S Φ).real (⋃ n, 𝒜 n) = ∑' n, (phiMeasure S Φ).real (𝒜 n) := by
  simp only [Measure.real, measure_iUnion hdisj h𝒜m]
  exact ENNReal.tsum_toReal_eq fun n ↦
    phiMeasure_ne_top_of_mem_ring S hΦ (h𝒜m n)
      (subset_mem_summableSetRing (Set.subset_iUnion 𝒜 n) hunion)

end SummableRingAndMeasure

/-! ### 3. Finite-subset evaluation and hereditary function Laplace transform -/

section FiniteAndHereditary

/-- For any non-negative weight `Φ` and any finite subset `X : Set M`, the principal support
indicator semicharacter `SetSemilattice.supportIndicatorSemichar S X` is admissible
(`IntegrableSemicharacter`) for `phiMeasure S Φ`. -/
theorem phiMeasure_integrableSemicharacter_finite {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {X : Set M} (hX : X.Finite) :
    IntegrableSemicharacter (phiMeasure S Φ) (SetSemilattice.supportIndicatorSemichar S X) := by
  have h𝒜m : MeasurableSet {A : SetSemilattice S | (A : Set M) ⊆ X} :=
    (finite_downwardSection S hX).measurableSet
  refine ⟨?_, integrable_supportIndicatorSemichar_discreteWeightMeasure S hΦ hX⟩
  rw [SetSemilattice.coe_supportIndicatorSemichar_eq_indicator]
  exact measurable_const.indicator h𝒜m

/-- Evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S X` for a finite subset `X : Set M` in terms of
the real measure of `{A : SetSemilattice S | (A : Set M) ⊆ X}`. -/
theorem phiMeasure_laplaceTransform_finite_eq_measure {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] (Φ : SetSemilattice S → ℝ)
    {X : Set M} (hX : X.Finite) :
    measureLaplaceTransform (phiMeasure S Φ) (SetSemilattice.supportIndicatorSemichar S X) =
      (((phiMeasure S Φ).real {A : SetSemilattice S | (A : Set M) ⊆ X} : ℝ) : ℂ) :=
  discreteMeasure_laplaceTransform_eq_measure S (phiMeasure S Φ) X
    (finite_downwardSection S hX).measurableSet

/-- Evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S (X : Set M)` for `X : Finset M` in terms of
the real measure of `{A : SetSemilattice S | (A : Set M) ⊆ (X : Set M)}`. -/
theorem phiMeasure_laplaceTransform_finset_eq_measure {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] (Φ : SetSemilattice S → ℝ)
    (X : Finset M) :
    measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      (((phiMeasure S Φ).real {A : SetSemilattice S | (A : Set M) ⊆ (X : Set M)} : ℝ) : ℂ) :=
  phiMeasure_laplaceTransform_finite_eq_measure S Φ X.finite_toSet

/-- Evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S (X : Set M)` for `X : Finset M` as a finite sum over
`Y ∈ X.powerset` with `(Y : Set M) ∈ S`. -/
theorem phiMeasure_laplaceTransform_finset {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (X : Finset M) :
    measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      ∑ Y ∈ X.powerset,
        @dite ℂ ((Y : Set M) ∈ S) (Classical.propDecidable _)
          (fun hY ↦ ((Φ ⟨Y, hY⟩ : ℝ) : ℂ)) (fun _ ↦ 0) :=
  measureLaplaceTransform_discreteWeightMeasure S hΦ X

/-- Real-part evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S (X : Set M)` for `X : Finset M`. -/
theorem phiMeasure_laplaceTransform_finset_re {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (X : Finset M) :
    (measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re =
      ∑ Y ∈ X.powerset,
        @dite ℝ ((Y : Set M) ∈ S) (Classical.propDecidable _)
          (fun hY ↦ Φ ⟨Y, hY⟩) (fun _ ↦ 0) := by
  rw [phiMeasure_laplaceTransform_finset S hΦ X, Complex.re_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs <;> simp

/-- Evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S X` for any finite subset `X : Set M` as a finite sum
over `Y ∈ hX.toFinset.powerset`. -/
theorem phiMeasure_laplaceTransform_finite {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {X : Set M} (hX : X.Finite) :
    measureLaplaceTransform (phiMeasure S Φ) (SetSemilattice.supportIndicatorSemichar S X) =
      ∑ Y ∈ hX.toFinset.powerset,
        @dite ℂ ((Y : Set M) ∈ S) (Classical.propDecidable _)
          (fun hY ↦ ((Φ ⟨Y, hY⟩ : ℝ) : ℂ)) (fun _ ↦ 0) := by
  have h := phiMeasure_laplaceTransform_finset S hΦ hX.toFinset
  rwa [hX.coe_toFinset] at h

/-- Real-part evaluation of the Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S X` for any finite subset `X : Set M`. -/
theorem phiMeasure_laplaceTransform_finite_re {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {X : Set M} (hX : X.Finite) :
    (measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S X)).re =
      ∑ Y ∈ hX.toFinset.powerset,
        @dite ℝ ((Y : Set M) ∈ S) (Classical.propDecidable _)
          (fun hY ↦ Φ ⟨Y, hY⟩) (fun _ ↦ 0) := by
  have h := phiMeasure_laplaceTransform_finset_re S hΦ hX.toFinset
  rwa [hX.coe_toFinset] at h

/-- Real-part evaluation of the Laplace transform of `phiMeasure S Φ` at a finite set `X : Set M`
as the `tsum` over `{A : SetSemilattice S | (A : Set M) ⊆ X}`. -/
theorem phiMeasure_laplaceTransform_finite_eq_tsum {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {X : Set M} (hX : X.Finite) :
    (measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S X)).re =
      ∑' A : {A : SetSemilattice S | (A : Set M) ⊆ X}, Φ A.1 := by
  rw [phiMeasure_laplaceTransform_finite_eq_measure S Φ hX, Complex.ofReal_re]
  exact phiMeasure_real_eq_tsum S hΦ (finite_downwardSection S hX).measurableSet
    (downwardSection_mem_summableSetRing S Φ hX)

/-- When `S` is hereditary (`∀ ⦃A B : Set M⦄, A ∈ S → B ⊆ A → B ∈ S`) and `(X : Set M) ∈ S`,
the measure Laplace transform of `phiMeasure S Φ` at
`SetSemilattice.supportIndicatorSemichar S (X : Set M)` agrees with
`functionLaplaceTransform Ψ X` for any `Ψ : Finset M → ℂ` extending `Φ`. -/
theorem phiMeasure_laplaceTransform_hereditary {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] (hhered : ∀ ⦃A B : Set M⦄, A ∈ S → B ⊆ A → B ∈ S)
    [MeasurableSpace (SetSemilattice S)] [MeasurableSingletonClass (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) (Ψ : Finset M → ℂ)
    (hΨ : ∀ (Y : Finset M) (hY : (Y : Set M) ∈ S), Ψ Y = ((Φ ⟨Y, hY⟩ : ℝ) : ℂ))
    (X : Finset M) (hX : (X : Set M) ∈ S) :
    measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      functionLaplaceTransform Ψ X :=
  measureLaplaceTransform_eq_functionLaplaceTransform_of_hereditary S hhered hΦ Ψ hΨ X hX

/-- Real-valued version of `phiMeasure_laplaceTransform_hereditary` for any real function
`Ψ : Finset M → ℝ` extending `Φ` on `S`. -/
theorem phiMeasure_laplaceTransform_hereditary_re {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] (hhered : ∀ ⦃A B : Set M⦄, A ∈ S → B ⊆ A → B ∈ S)
    [MeasurableSpace (SetSemilattice S)] [MeasurableSingletonClass (SetSemilattice S)]
    {Φ : SetSemilattice S → ℝ} (hΦ : ∀ A, 0 ≤ Φ A) (Ψ : Finset M → ℝ)
    (hΨ : ∀ (Y : Finset M) (hY : (Y : Set M) ∈ S), Ψ Y = Φ ⟨Y, hY⟩)
    (X : Finset M) (hX : (X : Set M) ∈ S) :
    (measureLaplaceTransform (phiMeasure S Φ)
        (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re =
      functionLaplaceTransform Ψ X := by
  have hC := phiMeasure_laplaceTransform_hereditary S hhered hΦ
    (fun Y ↦ ((Ψ Y : ℝ) : ℂ)) (fun Y hY ↦ by rw [hΨ Y hY]) X hX
  rw [hC, functionLaplaceTransform_apply, functionLaplaceTransform_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ Complex.ofReal_re (Ψ Y)

/-- **Hereditary function Laplace inversion** in any `R`-module `E`: recovers `Φ A` from
`functionLaplaceTransform Φ` via alternating powerset summation. -/
theorem hereditaryFunctionLaplace_inversion {M E R : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] (Φ : Finset M → E) (A : Finset M) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • functionLaplaceTransform Φ X = Φ A :=
  functionLaplaceTransform_inversion (R := R) Φ A

end FiniteAndHereditary

/-! ### 4. Quantum statistical mechanics example on `ℤ^n` -/

section QuantumLatticeHamiltonian

/-- **$C^*$-algebraic lattice Hamiltonian inversion on $\mathbb{Z}^n$**: for an interaction
potential `Φ : Finset (Fin n → ℤ) → 𝒜` taking values in a $C^*$-algebra `𝒜`, the local
Hamiltonian `Λ ↦ functionLaplaceTransform Φ Λ` is inverted by alternating powerset summation. -/
theorem latticeHamiltonian_inversion {n : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜]
    (Φ : Finset (Fin n → ℤ) → 𝒜) (Λ : Finset (Fin n → ℤ)) :
    ∑ X ∈ Λ.powerset, (-1 : ℤ) ^ (Λ.card + X.card) • functionLaplaceTransform Φ X = Φ Λ :=
  functionLaplaceTransform_lattice_inversion Φ Λ

/-- Concrete non-vacuity witness for `latticeHamiltonian_inversion` on `Fin 2 → ℤ` valued in
the non-commutative $C^*$-algebra `Matrix (Fin 2) (Fin 2) ℂ`: constructs a non-commuting
two-site interaction potential using Pauli-type matrices `![![0, 1], ![1, 0]]` and
`![![1, 0], ![0, -1]]`, verifies non-commutativity of the interaction terms, and confirms
exact recovery of the two-site interaction `Φ Λ`. -/
theorem latticeHamiltonian_matrix2_witness :
    let σx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let σz : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
    let x₀ : Fin 2 → ℤ := ![0, 0]
    let x₁ : Fin 2 → ℤ := ![1, 0]
    let Λ : Finset (Fin 2 → ℤ) := {x₀, x₁}
    let Φ : Finset (Fin 2 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun A ↦
      if A = {x₀} then σx
      else if A = {x₁} then σz
      else if A = Λ then σx * σz
      else 0
    σx * σz ≠ σz * σx ∧
      ∑ X ∈ Λ.powerset, (-1 : ℤ) ^ (Λ.card + X.card) • functionLaplaceTransform Φ X =
        σx * σz := by
  classical
  let _ : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instCStarAlgebra
  intro σx σz x₀ x₁ Λ Φ
  have hnoncomm : σx * σz ≠ σz * σx := by
    intro h
    have h01 : (σx * σz) 0 1 = (σz * σx) 0 1 := congrArg (fun M ↦ M 0 1) h
    simp [σx, σz, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hinv := latticeHamiltonian_inversion Φ Λ
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have h0 : x₀ 0 = x₁ 0 := congrArg (fun x ↦ x 0) h
    simp [x₀, x₁] at h0
  have hΛ_ne_x0 : Λ ≠ {x₀} := by
    intro h
    have hx1 : x₁ ∈ ({x₀} : Finset (Fin 2 → ℤ)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)
    exact hx01 (Finset.mem_singleton.mp hx1).symm
  have hΛ_ne_x1 : Λ ≠ {x₁} := by
    intro h
    have hx0 : x₀ ∈ ({x₁} : Finset (Fin 2 → ℤ)) := h ▸ Finset.mem_insert_self x₀ {x₁}
    exact hx01 (Finset.mem_singleton.mp hx0)
  have hΦΛ : Φ Λ = σx * σz := by
    dsimp [Φ]
    rw [ite_eq_right hΛ_ne_x0, ite_eq_right hΛ_ne_x1]
  exact ⟨hnoncomm, hinv.trans hΦΛ⟩

end QuantumLatticeHamiltonian

/-! ### 5. Combinatorial lemma and Discrete Laplace Inversion Theorem -/

section MainInversionTheorem

/-- Alternating cardinality sum `∑ X ∈ A.powerset with Y ⊆ X, (-1 : ℤ) ^ X.card` over
intermediate subsets `Y ⊆ X ⊆ A`. -/
theorem alternating_powerset_interval_sum {M : Type*} [DecidableEq M]
    {Y A : Finset M} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : ℤ) ^ X.card =
      if Y = A then (-1 : ℤ) ^ A.card else 0 :=
  Finset.sum_powerset_filter_neg_one_pow (R := ℤ) hYA

/-- Pointwise complex discrete Laplace inversion recovering `((Φ A : ℝ) : ℂ)` for any finite
member `A : SetSemilattice S`. -/
theorem discrete_laplace_inversion_pointwise {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {A : SetSemilattice S} (hA : (A : Set M).Finite) :
    ∑ X ∈ hA.toFinset.powerset,
        (-1 : ℂ) ^ (hA.toFinset.card + X.card) *
          measureLaplaceTransform (phiMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M)) =
      ((Φ A : ℝ) : ℂ) :=
  _root_.discrete_laplace_inversion_pointwise S hΦ hA

/-- Pointwise real discrete Laplace inversion recovering `Φ A` for any finite member
`A : SetSemilattice S`. -/
theorem discrete_laplace_inversion_pointwise_real {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {A : SetSemilattice S} (hA : (A : Set M).Finite) :
    ∑ X ∈ hA.toFinset.powerset,
        (-1 : ℝ) ^ (hA.toFinset.card + X.card) *
          (measureLaplaceTransform (phiMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re =
      Φ A := by
  have hC := congrArg Complex.re (discrete_laplace_inversion_pointwise S hΦ hA)
  rw [Complex.re_sum, Complex.ofReal_re] at hC
  refine Eq.trans ?_ hC
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Complex.mul_re, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Discrete Laplace Inversion Theorem (complex-valued form)**: for any non-negative weight
`Φ : SetSemilattice S → ℝ` on a union semilattice `S` over `M`, and any measurable family
`𝒜 ∈ summableSetRing S Φ`, recovers `((phiMeasure S Φ).real 𝒜 : ℂ)` by alternating powerset
summation of the Laplace transform. -/
theorem discrete_laplace_inversion_theorem_complex {M : Type*}
    (S : Set (Set M)) [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)} (h𝒜m : MeasurableSet 𝒜)
    (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    ((phiMeasure S Φ).real 𝒜 : ℂ) =
      ∑' A : 𝒜,
        ∑ X ∈ (h𝒜.1 A.1 A.2).toFinset.powerset,
          (-1 : ℂ) ^ ((h𝒜.1 A.1 A.2).toFinset.card + X.card) *
            measureLaplaceTransform (phiMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set M)) := by
  rw [phiMeasure_real_eq_tsum S hΦ h𝒜m h𝒜]
  exact (Complex.ofRealCLM.map_tsum h𝒜.2).trans
    (tsum_congr fun A ↦ (discrete_laplace_inversion_pointwise S hΦ (h𝒜.1 A.1 A.2)).symm)

/-- **Discrete Laplace Inversion Theorem (real-valued form)**: for any non-negative weight
`Φ : SetSemilattice S → ℝ` on a union semilattice `S` over `M`, and any measurable family
`𝒜 ∈ summableSetRing S Φ`, recovers `(phiMeasure S Φ).real 𝒜` by alternating powerset summation
of the real part of the Laplace transform. -/
theorem discrete_laplace_inversion_theorem {M : Type*}
    (S : Set (Set M)) [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)} (h𝒜m : MeasurableSet 𝒜)
    (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    (phiMeasure S Φ).real 𝒜 =
      ∑' A : 𝒜,
        ∑ X ∈ (h𝒜.1 A.1 A.2).toFinset.powerset,
          (-1 : ℝ) ^ ((h𝒜.1 A.1 A.2).toFinset.card + X.card) *
            (measureLaplaceTransform (phiMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re := by
  rw [phiMeasure_real_eq_tsum S hΦ h𝒜m h𝒜]
  exact tsum_congr fun A ↦ (discrete_laplace_inversion_pointwise_real S hΦ (h𝒜.1 A.1 A.2)).symm

/-- Discrete-measurable corollary of `discrete_laplace_inversion_theorem` where measurability of
`𝒜` holds automatically. -/
theorem discrete_laplace_inversion_theorem_of_discrete {M : Type*}
    (S : Set (Set M)) [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [DiscreteMeasurableSpace (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)} (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    (phiMeasure S Φ).real 𝒜 =
      ∑' A : 𝒜,
        ∑ X ∈ (h𝒜.1 A.1 A.2).toFinset.powerset,
          (-1 : ℝ) ^ ((h𝒜.1 A.1 A.2).toFinset.card + X.card) *
            (measureLaplaceTransform (phiMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re :=
  discrete_laplace_inversion_theorem S hΦ MeasurableSet.of_discrete h𝒜

/-- Discrete-measurable corollary of `discrete_laplace_inversion_theorem_complex` where
measurability of `𝒜` holds automatically. -/
theorem discrete_laplace_inversion_theorem_complex_of_discrete {M : Type*}
    (S : Set (Set M)) [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [DiscreteMeasurableSpace (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) {𝒜 : Set (SetSemilattice S)} (h𝒜 : 𝒜 ∈ summableSetRing S Φ) :
    ((phiMeasure S Φ).real 𝒜 : ℂ) =
      ∑' A : 𝒜,
        ∑ X ∈ (h𝒜.1 A.1 A.2).toFinset.powerset,
          (-1 : ℂ) ^ ((h𝒜.1 A.1 A.2).toFinset.card + X.card) *
            measureLaplaceTransform (phiMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set M)) :=
  discrete_laplace_inversion_theorem_complex S hΦ MeasurableSet.of_discrete h𝒜

/-- Finite-family specialization of `discrete_laplace_inversion_theorem_complex` over
`𝒜 : Finset (SetSemilattice S)`. -/
theorem discrete_laplace_inversion_finset {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (𝒜 : Finset (SetSemilattice S))
    (h𝒜 : ∀ A ∈ 𝒜, (A : Set M).Finite) :
    ((phiMeasure S Φ).real (𝒜 : Set (SetSemilattice S)) : ℂ) =
      ∑ A ∈ 𝒜.attach, ∑ X ∈ (h𝒜 A.1 A.2).toFinset.powerset,
        (-1 : ℂ) ^ ((h𝒜 A.1 A.2).toFinset.card + X.card) *
          measureLaplaceTransform (phiMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M)) :=
  _root_.discrete_laplace_inversion_finset S hΦ 𝒜 h𝒜

/-- Finite-family real-valued specialization of `discrete_laplace_inversion_theorem` over
`𝒜 : Finset (SetSemilattice S)`. -/
theorem discrete_laplace_inversion_finset_real {M : Type*} (S : Set (Set M))
    [IsUnionSemilattice S] [MeasurableSpace (SetSemilattice S)]
    [MeasurableSingletonClass (SetSemilattice S)] {Φ : SetSemilattice S → ℝ}
    (hΦ : ∀ A, 0 ≤ Φ A) (𝒜 : Finset (SetSemilattice S))
    (h𝒜 : ∀ A ∈ 𝒜, (A : Set M).Finite) :
    (phiMeasure S Φ).real (𝒜 : Set (SetSemilattice S)) =
      ∑ A ∈ 𝒜.attach, ∑ X ∈ (h𝒜 A.1 A.2).toFinset.powerset,
        (-1 : ℝ) ^ ((h𝒜 A.1 A.2).toFinset.card + X.card) *
          (measureLaplaceTransform (phiMeasure S Φ)
            (SetSemilattice.supportIndicatorSemichar S (X : Set M))).re := by
  classical
  have h𝒜m : MeasurableSet (𝒜 : Set (SetSemilattice S)) := 𝒜.finite_toSet.measurableSet
  have h𝒜ring : (𝒜 : Set (SetSemilattice S)) ∈ summableSetRing S Φ :=
    ⟨h𝒜, 𝒜.finite_toSet.summable Φ⟩
  rw [phiMeasure_real_eq_tsum S hΦ h𝒜m h𝒜ring]
  have htsum :
      (∑' A : (𝒜 : Set (SetSemilattice S)), Φ A.1) = ∑ A ∈ 𝒜.attach, Φ A.1 :=
    tsum_eq_sum (s := 𝒜.attach) fun A hA ↦ False.elim (hA (Finset.mem_attach 𝒜 A))
  rw [htsum]
  exact Finset.sum_congr rfl fun A _ ↦
    (discrete_laplace_inversion_pointwise_real S hΦ (h𝒜 A.1 A.2)).symm

/-- Concrete non-vacuity witness on infinite `M = ℕ` with the finite-subset union semilattice
`S = {A : Set ℕ | A.Finite}`, geometric weight `Φ A = (1 / 2 : ℝ) ^ (sup A + 1)`, and the
infinite singleton family `𝒜 = {A : SetSemilattice S | ∃ n : ℕ, (A : Set ℕ) = {n}}`:
establishes `𝒜.Infinite`, `𝒜 ∈ summableSetRing S Φ`, `(phiMeasure S Φ).real 𝒜 = 1`, the
discrete Laplace inversion identity on `𝒜`, and pointwise inversion on the non-singleton
set `{0, 1}`. -/
theorem discrete_laplace_inversion_infinite_witness :
    let S : Set (Set ℕ) := {A : Set ℕ | A.Finite}
    let _ : IsUnionSemilattice S :=
      { empty_mem := Set.finite_empty
        union_mem := fun _ _ hA hB ↦ hA.union hB }
    let _ : MeasurableSpace (SetSemilattice S) := ⊤
    let _ : DiscreteMeasurableSpace (SetSemilattice S) := ⟨fun _ ↦ trivial⟩
    let Φ : SetSemilattice S → ℝ := fun A ↦ (1 / 2 : ℝ) ^ (A.coe_mem.toFinset.sup id + 1)
    let 𝒜 : Set (SetSemilattice S) := {A : SetSemilattice S | ∃ n : ℕ, (A : Set ℕ) = {n}}
    ∃ h𝒜 : 𝒜 ∈ summableSetRing S Φ,
      𝒜.Infinite ∧
        (phiMeasure S Φ).real 𝒜 = 1 ∧
        (∑' A : 𝒜,
          ∑ X ∈ (h𝒜.1 A.1 A.2).toFinset.powerset,
            (-1 : ℝ) ^ ((h𝒜.1 A.1 A.2).toFinset.card + X.card) *
              (measureLaplaceTransform (phiMeasure S Φ)
                (SetSemilattice.supportIndicatorSemichar S (X : Set ℕ))).re = 1) ∧
        (∑ X ∈ ({0, 1} : Finset ℕ).powerset,
          (-1 : ℝ) ^ (({0, 1} : Finset ℕ).card + X.card) *
            (measureLaplaceTransform (phiMeasure S Φ)
              (SetSemilattice.supportIndicatorSemichar S (X : Set ℕ))).re =
          (1 / 4 : ℝ)) := by
  intro S _ _ _ Φ 𝒜
  let g : ℕ → SetSemilattice S := fun n ↦ ⟨{n}, Set.finite_singleton n⟩
  have hg_inj : Function.Injective g := fun m n hmn ↦ by
    have hset : ({m} : Set ℕ) = {n} := congrArg SetSemilattice.coe hmn
    exact Set.singleton_eq_singleton_iff.mp hset
  have h𝒜_inf : 𝒜.Infinite :=
    Set.infinite_of_injective_forall_mem hg_inj fun n ↦ ⟨n, rfl⟩
  let e : ℕ ≃ 𝒜 :=
    { toFun := fun n ↦ ⟨g n, n, rfl⟩
      invFun := fun A ↦ Classical.choose A.2
      left_inv := fun n ↦ hg_inj (SetSemilattice.coe_injective
        (Classical.choose_spec (⟨n, rfl⟩ : ∃ m : ℕ, (g n : Set ℕ) = {m})).symm)
      right_inv := fun A ↦ Subtype.ext (SetSemilattice.coe_injective
        (Classical.choose_spec A.2).symm) }
  have hΦ_e : ∀ n : ℕ, Φ (e n).1 = (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    dsimp [Φ, e, g]
    have hfin : (Set.finite_singleton n).toFinset = {n} := by
      ext k
      simp
    rw [hfin, Finset.sup_singleton, id_eq]
  have hsum_nat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hsum_𝒜 : Summable (fun A : 𝒜 ↦ Φ A.1) := by
    rw [← e.summable_iff]
    simpa [Function.comp_def, hΦ_e] using hsum_nat
  have h𝒜_ring : 𝒜 ∈ summableSetRing S Φ := ⟨fun A _ ↦ A.coe_mem, hsum_𝒜⟩
  have hΦ_nonneg : ∀ A : SetSemilattice S, 0 ≤ Φ A := fun A ↦ by
    dsimp [Φ]
    positivity
  have hmeas_one : (phiMeasure S Φ).real 𝒜 = 1 := by
    rw [phiMeasure_real_eq_tsum S hΦ_nonneg MeasurableSet.of_discrete h𝒜_ring,
      ← e.tsum_eq (fun A : 𝒜 ↦ Φ A.1)]
    simp_rw [hΦ_e, pow_succ', tsum_mul_left, tsum_geometric_two]
    norm_num
  have hinv := discrete_laplace_inversion_theorem_of_discrete S hΦ_nonneg h𝒜_ring
  have hA0_fin : ({0, 1} : Set ℕ).Finite := (Set.finite_singleton 1).insert 0
  have hA0_toFinset : hA0_fin.toFinset = ({0, 1} : Finset ℕ) := by
    ext k
    simp
  have hΦ_A0 : Φ ⟨{0, 1}, hA0_fin⟩ = (1 / 4 : ℝ) := by
    dsimp [Φ]
    rw [hA0_toFinset]
    simp
    norm_num
  have hinv_A0 := discrete_laplace_inversion_pointwise_real (A := ⟨{0, 1}, hA0_fin⟩) S
    hΦ_nonneg hA0_fin
  rw [hA0_toFinset, hΦ_A0] at hinv_A0
  exact ⟨h𝒜_ring, h𝒜_inf, hmeas_one, hinv.symm.trans hmeas_one, hinv_A0⟩

end MainInversionTheorem

end Papers.arxiv_2512_06857
