module

public import PaperLib.MeasureTheory.Measure.DiscreteComplex
public import Papers.arxiv_2510_11061.AlmostPeriodicCluster

/-!
# Fourier Quasicrystals, Almost Periodic Measures, and Uniformly Spread Supports

Formalization under standard Lean axioms of Section 5, Part 2 of A. Dudko and S. Favorov,
*A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`, lines 603–645):

1. **Fourier quasicrystals and almost periodic measures**:
   Canonical definitions `Papers.arxiv_2510_11061.IsFourierQuasicrystal` and
   `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure` on `EuclideanSpace ℝ (Fin d)` via atomic
   mass functions `a : EuclideanSpace ℝ (Fin d) → ℂ`, total variation `discreteVariationMeasure a`,
   tempered distribution `discreteToTemperedDistribution a`, and convolution `discreteConv a φ`.
   Proves the Meyer–Favorov theorem
   (`Papers.arxiv_2510_11061.IsFourierQuasicrystal.isAlmostPeriodicMeasure_of_nonneg`)
   that every nonnegative Fourier quasicrystal is an almost periodic measure.
2. **Fourier quasicrystals with unit masses (Theorem 6)**:
   Proves under standard Lean axioms that the support `Λ` of any unit-mass Fourier quasicrystal is
   an almost periodic discrete set
   (`Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal`)
   and, when `d ≥ 1` and `Λ` is nonempty, satisfies both the uniform `O(R ^ (d - 1))` ball
   discrepancy asymptotic and the bounded-displacement bijection `σ : D ^ (-1 / d) · ℤ^d ≃ Λ`
   (`Papers.arxiv_2510_11061.theorem_6`).
3. **Positive-integer-mass Fourier quasicrystals**:
   Proves under standard Lean axioms that any nonempty Fourier quasicrystal with natural-number
   masses `m` admits an enumeration `a : ℕ → ℝ^d` realizing each multiplicity `m x` as an almost
   periodic multiset satisfying the uniform `O(R ^ (d - 1))` ball discrepancy asymptotic and bounded
   perturbation bijection onto `D ^ (-1 / d) · ℤ^d`
   (`Papers.arxiv_2510_11061.theorem_6_posIntMasses`).
4. **Uniformly discrete complex Fourier quasicrystals (Favorov 2019)**:
   Proves under standard Lean axioms that any Fourier quasicrystal with uniformly discrete support
   (`Metric.IsUniformlyDiscrete`) is an almost periodic measure
   (`Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal`),
   and when `inf_{x ∈ supp a} ‖a x‖ > 0`, its support is an almost periodic set satisfying both
   conclusions of Theorem 6
   (`Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal`,
   `Papers.arxiv_2510_11061.theorem_6_uniformlyDiscrete_complexMasses`).
5. **Joint intended-domain non-vacuity witness**:
   Proves that the standard integer-lattice Dirac comb `MeasureTheory.intLatticeMass d` on
   `EuclideanSpace ℝ (Fin d)` is a uniformly discrete Fourier quasicrystal of density `1`
   jointly satisfying all hypotheses of the main theorems
   (`Papers.arxiv_2510_11061.theorem_6_witness_intLattice`).

## Main declarations

- **Fourier quasicrystals and almost periodic measures**:
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal`,
  `Papers.arxiv_2510_11061.isFourierQuasicrystal_def`,
  `Papers.arxiv_2510_11061.isFourierQuasicrystal_iff`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.hasDiscreteSupport`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.hasTemperateGrowth`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.isLocallyFiniteSet_support`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.isBohrAlmostPeriodic_discreteConv_schwartz`,
  `Papers.arxiv_2510_11061.isFourierQuasicrystal_zero`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.neg`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.smul`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.add`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_def`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_iff`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure.hasDiscreteSupport`,
  `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure.isBohrAlmostPeriodic_discreteConv`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_zero`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.isAlmostPeriodicMeasure_of_nonneg`.
- **Unit-mass Fourier quasicrystals**:
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal`,
  `Papers.arxiv_2510_11061.theorem_6`.
- **Positive-integer-mass Fourier quasicrystals**:
  `Papers.arxiv_2510_11061.theorem_6_posIntMasses`.
- **Uniformly discrete complex Fourier quasicrystals**:
  `Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal`,
  `Papers.arxiv_2510_11061.theorem_6_uniformlyDiscrete_complexMasses`.
- **Joint intended-domain non-vacuity witness (`ℤ^d`)**:
  `Papers.arxiv_2510_11061.support_intLatticeMass_eq_scaledIntLattice`,
  `Papers.arxiv_2510_11061.intLatticeMass_eq_indicator_scaledIntLattice`,
  `Papers.arxiv_2510_11061.isFourierQuasicrystal_intLatticeMass`,
  `Papers.arxiv_2510_11061.isUniformlyDiscrete_support_intLatticeMass`,
  `Papers.arxiv_2510_11061.density_scaledIntLattice_one`,
  `Papers.arxiv_2510_11061.theorem_6_witness_intLattice`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`), Section 5
(`lines 603–645`):
- Definition of Fourier quasicrystal (`lines 604–608`):
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal`.
- Definition of almost periodic measure and Meyer–Favorov theorem (`\cite{M}`, `\cite{F1}`,
  `lines 620–621`): `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure`,
  `Papers.arxiv_2510_11061.IsFourierQuasicrystal.isAlmostPeriodicMeasure_of_nonneg`.
- Unit-mass Fourier quasicrystals (`eq. \label{a}`, `\cite{FRR}`, `\cite{FK}`, `lines 611–623`):
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal`.
- Theorem 6 (`\label{T6}`, `lines 626–635`): `Papers.arxiv_2510_11061.theorem_6`.
- Positive-integer-mass Fourier quasicrystals (`lines 639–642`):
  `Papers.arxiv_2510_11061.theorem_6_posIntMasses`.
- Uniformly discrete complex Fourier quasicrystals (`\cite[Lemmas 3–4 and Theorem 11]{F0}`,
  `lines 643–645`):
  `Papers.arxiv_2510_11061.isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal`,
  `Papers.arxiv_2510_11061.theorem_6_uniformlyDiscrete_complexMasses`.

## Formalization Notes

In `PPF63.tex` (`arXiv:2510.11061`), Theorem 6 (`\label{T6}`,
lines 626–635) and its positive-integer and uniformly-discrete complex-mass generalizations
(`lines 639–645`) omit the nonemptiness hypothesis `Λ.Nonempty` (equivalently `μ ≠ 0`): the zero
measure `μ = 0` (`Λ = ∅`, `a = 0`) is trivially a Fourier quasicrystal with `μ̂ = 0`, yet admits no
density `D > 0` and no bijection `σ : D ^ (-1 / d) · ℤ^d ≃ ∅`. Accordingly,
`Papers.arxiv_2510_11061.theorem_6`, `Papers.arxiv_2510_11061.theorem_6_posIntMasses`, and
`Papers.arxiv_2510_11061.theorem_6_uniformlyDiscrete_complexMasses` include `Λ.Nonempty` /
`(Function.support m).Nonempty` / `(Function.support a).Nonempty` (alongside the standard positive
dimension hypothesis `[NeZero d]`); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap

/-! ### Private bridge helpers -/

private lemma hasDiscreteSupport_iff_isLocallyFiniteSet {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    MeasureTheory.HasDiscreteSupport a ↔
      ProbabilityTheory.IsLocallyFiniteSet (Function.support a) := by
  rw [MeasureTheory.hasDiscreteSupport_iff, isLocallyFiniteSet_iff_forall_ball_finite]

private lemma theorem_6_conclusion_of_isAlmostPeriodicSet {d : ℕ} [NeZero d]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛap : IsAlmostPeriodicSet Λ)
    (hΛne : Λ.Nonempty) :
    ∃ D : ℝ, 0 < D ∧
      (∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
        |((Λ ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
          K * R ^ (d - 1)) ∧
      (∃ C : ℝ, ∃ σ : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))) ≃ Λ,
        ∀ h : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))),
          ‖(σ h : EuclideanSpace ℝ (Fin d)) - (h : EuclideanSpace ℝ (Fin d))‖ < C) := by
  let hΛrsi : IsRoughlyShiftInvariant Λ := hΛap.isRoughlyShiftInvariant
  refine ⟨density hΛrsi hΛne, density_pos hΛrsi hΛne, hΛap.ball_asymptotic hΛne, ?_⟩
  obtain ⟨_, C, Θ, hΘ⟩ := theorem_2 hΛrsi hΛne
  refine ⟨C, Θ.symm, fun h ↦ ?_⟩
  have h1 := hΘ (Θ.symm h)
  have hEq : (Θ (Θ.symm h) : EuclideanSpace ℝ (Fin d)) = (h : EuclideanSpace ℝ (Fin d)) :=
    congrArg Subtype.val (Θ.apply_symm_apply h)
  rwa [hEq] at h1

/-! ### 1. Fourier quasicrystals, almost periodic measures, and Meyer–Favorov theorem -/

/-- A discrete complex measure `∑_{x ∈ supp a} a(x) δ_x` on `ℝ^d` is a *Fourier quasicrystal* if
`a` has discrete support, its total variation `discreteVariationMeasure a` has temperate growth, and
the distributional Fourier transform of `discreteToTemperedDistribution a` equals
`discreteToTemperedDistribution b` for an atomic mass function `b : ℝ^d → ℂ` with discrete support
and temperate total variation. -/
def IsFourierQuasicrystal {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MeasureTheory.HasDiscreteSupport a ∧
  ∃ (ha : (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth),
    ∃ (b : EuclideanSpace ℝ (Fin d) → ℂ)
      (hb : (MeasureTheory.discreteVariationMeasure b).HasTemperateGrowth),
      MeasureTheory.HasDiscreteSupport b ∧
      𝓕 (@MeasureTheory.discreteToTemperedDistribution
          (EuclideanSpace ℝ (Fin d)) _ _ _ _ a ha) =
        @MeasureTheory.discreteToTemperedDistribution
          (EuclideanSpace ℝ (Fin d)) _ _ _ _ b hb

/-- Definitional unfolding of `Papers.arxiv_2510_11061.IsFourierQuasicrystal`. -/
theorem isFourierQuasicrystal_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsFourierQuasicrystal a =
      (MeasureTheory.HasDiscreteSupport a ∧
      ∃ (ha : (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth),
        ∃ (b : EuclideanSpace ℝ (Fin d) → ℂ)
          (hb : (MeasureTheory.discreteVariationMeasure b).HasTemperateGrowth),
          MeasureTheory.HasDiscreteSupport b ∧
          𝓕 (@MeasureTheory.discreteToTemperedDistribution
              (EuclideanSpace ℝ (Fin d)) _ _ _ _ a ha) =
            @MeasureTheory.discreteToTemperedDistribution
              (EuclideanSpace ℝ (Fin d)) _ _ _ _ b hb) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2510_11061.IsFourierQuasicrystal`. -/
@[grind =]
theorem isFourierQuasicrystal_iff {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsFourierQuasicrystal a ↔
      MeasureTheory.HasDiscreteSupport a ∧
      ∃ (ha : (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth),
        ∃ (b : EuclideanSpace ℝ (Fin d) → ℂ)
          (hb : (MeasureTheory.discreteVariationMeasure b).HasTemperateGrowth),
          MeasureTheory.HasDiscreteSupport b ∧
          𝓕 (@MeasureTheory.discreteToTemperedDistribution
              (EuclideanSpace ℝ (Fin d)) _ _ _ _ a ha) =
            @MeasureTheory.discreteToTemperedDistribution
              (EuclideanSpace ℝ (Fin d)) _ _ _ _ b hb :=
  Iff.rfl

/-- Any Fourier quasicrystal mass function has discrete support. -/
theorem IsFourierQuasicrystal.hasDiscreteSupport {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfq : IsFourierQuasicrystal a) :
    MeasureTheory.HasDiscreteSupport a :=
  hfq.1

/-- Any Fourier quasicrystal has a total variation measure of temperate growth. -/
theorem IsFourierQuasicrystal.hasTemperateGrowth {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfq : IsFourierQuasicrystal a) :
    (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth :=
  hfq.2.choose

/-- The support of any Fourier quasicrystal is locally finite in `ℝ^d`. -/
theorem IsFourierQuasicrystal.isLocallyFiniteSet_support {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a) :
    ProbabilityTheory.IsLocallyFiniteSet (Function.support a) :=
  (hasDiscreteSupport_iff_isLocallyFiniteSet a).mp hfq.hasDiscreteSupport

/-- For any Fourier quasicrystal `a` and any Schwartz test function `φ`, the discrete convolution
`MeasureTheory.discreteConv a φ` is Bohr almost periodic. -/
theorem IsFourierQuasicrystal.isBohrAlmostPeriodic_discreteConv_schwartz {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ) := by
  obtain ⟨_, ha, b, hb, _, hF⟩ := hfq
  exact @MeasureTheory.isBohrAlmostPeriodic_discreteConv_schwartz
    (EuclideanSpace ℝ (Fin d)) _ _ _ _ _ a b ha hb hF φ

/-- The zero measure is trivially a Fourier quasicrystal. -/
@[simp]
theorem isFourierQuasicrystal_zero {d : ℕ} :
    IsFourierQuasicrystal (0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
  refine ⟨MeasureTheory.hasDiscreteSupport_zero, inferInstance, 0, inferInstance,
    MeasureTheory.hasDiscreteSupport_zero, ?_⟩
  rw [MeasureTheory.discreteToTemperedDistribution_zero, FourierTransform.fourier_zero]

/-- Complex scalar multiplication preserves the Fourier quasicrystal property. -/
theorem IsFourierQuasicrystal.smul {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfq : IsFourierQuasicrystal a) (c : ℂ) :
    IsFourierQuasicrystal (c • a) := by
  obtain ⟨ha_disc, ha_tg, b, hb_tg, hb_disc, hF⟩ := hfq
  have hsa_tg : (MeasureTheory.discreteVariationMeasure (c • a)).HasTemperateGrowth :=
    @MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_smul
      (EuclideanSpace ℝ (Fin d)) _ _ _ a ha_tg c
  have hsb_tg : (MeasureTheory.discreteVariationMeasure (c • b)).HasTemperateGrowth :=
    @MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_smul
      (EuclideanSpace ℝ (Fin d)) _ _ _ b hb_tg c
  refine ⟨ha_disc.smul c, hsa_tg, c • b, hsb_tg, hb_disc.smul c, ?_⟩
  rw [@MeasureTheory.discreteToTemperedDistribution_smul
      (EuclideanSpace ℝ (Fin d)) _ _ _ _ a ha_tg c hsa_tg,
    @MeasureTheory.discreteToTemperedDistribution_smul
      (EuclideanSpace ℝ (Fin d)) _ _ _ _ b hb_tg c hsb_tg,
    FourierTransform.fourier_smul, hF]

/-- Negation preserves the Fourier quasicrystal property. -/
theorem IsFourierQuasicrystal.neg {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfq : IsFourierQuasicrystal a) :
    IsFourierQuasicrystal (-a) := by
  have heq : -a = (-1 : ℂ) • a := by ext x; simp
  rw [heq]
  exact hfq.smul (-1 : ℂ)

/-- Pointwise sum of two Fourier quasicrystals is a Fourier quasicrystal. -/
theorem IsFourierQuasicrystal.add {d : ℕ} {a₁ a₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : IsFourierQuasicrystal a₁) (h₂ : IsFourierQuasicrystal a₂) :
    IsFourierQuasicrystal (a₁ + a₂) := by
  obtain ⟨ha₁_disc, ha₁_tg, b₁, hb₁_tg, hb₁_disc, hF₁⟩ := h₁
  obtain ⟨ha₂_disc, ha₂_tg, b₂, hb₂_tg, hb₂_disc, hF₂⟩ := h₂
  have hsa_tg : (MeasureTheory.discreteVariationMeasure (a₁ + a₂)).HasTemperateGrowth :=
    @MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_add
      (EuclideanSpace ℝ (Fin d)) _ _ _ a₁ a₂ ha₁_tg ha₂_tg
  have hsb_tg : (MeasureTheory.discreteVariationMeasure (b₁ + b₂)).HasTemperateGrowth :=
    @MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_add
      (EuclideanSpace ℝ (Fin d)) _ _ _ b₁ b₂ hb₁_tg hb₂_tg
  refine ⟨ha₁_disc.add ha₂_disc, hsa_tg, b₁ + b₂, hsb_tg, hb₁_disc.add hb₂_disc, ?_⟩
  rw [@MeasureTheory.discreteToTemperedDistribution_add
      (EuclideanSpace ℝ (Fin d)) _ _ _ _ a₁ a₂ ha₁_tg ha₂_tg hsa_tg,
    @MeasureTheory.discreteToTemperedDistribution_add
      (EuclideanSpace ℝ (Fin d)) _ _ _ _ b₁ b₂ hb₁_tg hb₂_tg hsb_tg,
    FourierTransform.fourier_add, hF₁, hF₂]

/-- A discrete complex measure `∑_{x ∈ supp a} a(x) δ_x` on `ℝ^d` is an *almost periodic measure*
if `a` has discrete support and the convolution `MeasureTheory.discreteConv a φ` is Bohr almost
periodic for every compactly supported continuous function `φ : ℝ^d → ℂ`. -/
def IsAlmostPeriodicMeasure {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MeasureTheory.HasDiscreteSupport a ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
    Continuous φ → HasCompactSupport φ →
    Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ)

/-- Definitional unfolding of `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure`. -/
theorem isAlmostPeriodicMeasure_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsAlmostPeriodicMeasure a =
      (MeasureTheory.HasDiscreteSupport a ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
        Continuous φ → HasCompactSupport φ →
        Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2510_11061.IsAlmostPeriodicMeasure`. -/
@[grind =]
theorem isAlmostPeriodicMeasure_iff {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsAlmostPeriodicMeasure a ↔
      MeasureTheory.HasDiscreteSupport a ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
        Continuous φ → HasCompactSupport φ →
        Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ) :=
  Iff.rfl

/-- Any almost periodic discrete measure has discrete support. -/
theorem IsAlmostPeriodicMeasure.hasDiscreteSupport {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hap : IsAlmostPeriodicMeasure a) :
    MeasureTheory.HasDiscreteSupport a :=
  hap.1

/-- Convolution of an almost periodic discrete measure with any continuous compactly supported
function is Bohr almost periodic. -/
theorem IsAlmostPeriodicMeasure.isBohrAlmostPeriodic_discreteConv {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hap : IsAlmostPeriodicMeasure a)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hcont : Continuous φ) (hcpt : HasCompactSupport φ) :
    Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ) :=
  hap.2 φ hcont hcpt

/-- The zero measure is trivially an almost periodic discrete measure. -/
@[simp]
theorem isAlmostPeriodicMeasure_zero {d : ℕ} :
    IsAlmostPeriodicMeasure (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨MeasureTheory.hasDiscreteSupport_zero, fun φ _ _ ↦ by
    rw [MeasureTheory.discreteConv_zero_left]
    exact Fourier.isBohrAlmostPeriodic_const 0⟩

/-- **Meyer–Favorov theorem**: every nonnegative Fourier quasicrystal on `ℝ^d` is an almost
periodic measure. -/
theorem IsFourierQuasicrystal.isAlmostPeriodicMeasure_of_nonneg {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a)
    (ha_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ (a x).re ∧ (a x).im = 0) :
    IsAlmostPeriodicMeasure a := by
  obtain ⟨ha_disc, ha_tg, b, hb_tg, _, hF⟩ := hfq
  refine ⟨ha_disc, fun φ hφ_cont hφ_cpt ↦ ?_⟩
  exact @MeasureTheory.isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport_of_nonneg
    (EuclideanSpace ℝ (Fin d)) _ _ _ _ _ a b ha_disc ha_tg hb_tg hF ha_nonneg φ hφ_cont hφ_cpt

/-! ### 2. Unit-mass Fourier quasicrystals and ball-discrepancy / lattice structure -/

/-- The support `Λ` of any unit-mass Fourier quasicrystal `∑_{λ ∈ Λ} δ_λ` on `ℝ^d` is an almost
periodic discrete set. -/
theorem isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hfq : IsFourierQuasicrystal (Λ.indicator fun _ ↦ (1 : ℂ))) :
    IsAlmostPeriodicSet Λ := by
  have hsupp : Function.support (Λ.indicator fun _ ↦ (1 : ℂ)) = Λ := by
    ext x
    by_cases hx : x ∈ Λ <;> simp [hx]
  have hΛ_loc : ProbabilityTheory.IsLocallyFiniteSet Λ := by
    rw [← hsupp]
    exact hfq.isLocallyFiniteSet_support
  refine isAlmostPeriodicSet_of_bohrAlmostPeriodic_schwartz_sum hΛ_loc fun φ _ ↦ ?_
  let e : Function.support (Λ.indicator fun _ ↦ (1 : ℂ)) ≃ Λ :=
    Equiv.subtypeEquivRight fun y ↦ by rw [hsupp]
  refine (hfq.isBohrAlmostPeriodic_discreteConv_schwartz φ).congr fun x ↦ ?_
  rw [MeasureTheory.discreteConv_apply, ← e.tsum_eq]
  congr 1 with y
  have hy : (y : EuclideanSpace ℝ (Fin d)) ∈ Λ := (Set.ext_iff.mp hsupp y).mp y.2
  simp [Set.indicator_of_mem hy, e]

/-- **Unit-mass Fourier quasicrystal structure**: for the nonempty support `Λ ⊆ ℝ^d` (`d ≥ 1`) of
any unit-mass Fourier quasicrystal `∑_{λ ∈ Λ} δ_λ`, there exists a positive density `D > 0` such
that `#(Λ ∩ B(x, R)) = D · m_d(B(x, R)) + O(R ^ (d - 1))` uniformly in `x ∈ ℝ^d` as `R → ∞`, and
there exist `C : ℝ` and a bijection `σ : D ^ (-1 / d) · ℤ^d ≃ Λ` satisfying `‖σ h - h‖ < C`
uniformly in `h ∈ D ^ (-1 / d) · ℤ^d`. -/
theorem theorem_6 {d : ℕ} [NeZero d] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛne : Λ.Nonempty) (hfq : IsFourierQuasicrystal (Λ.indicator fun _ ↦ (1 : ℂ))) :
    ∃ D : ℝ, 0 < D ∧
      (∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
        |((Λ ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
          K * R ^ (d - 1)) ∧
      (∃ C : ℝ, ∃ σ : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))) ≃ Λ,
        ∀ h : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))),
          ‖(σ h : EuclideanSpace ℝ (Fin d)) - (h : EuclideanSpace ℝ (Fin d))‖ < C) :=
  theorem_6_conclusion_of_isAlmostPeriodicSet
    (isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal hfq) hΛne

/-! ### 3. Positive-integer-mass Fourier quasicrystals -/

/-- **Positive-integer-mass Fourier quasicrystal structure**: if `m : ℝ^d → ℕ` (`d ≥ 1`) has
nonempty support and `∑_{x ∈ supp m} m(x) δ_x` is a Fourier quasicrystal, then there exists an
enumeration `a : ℕ → ℝ^d` realizing each multiplicity `m x` that is an almost periodic multiset,
admits a positive density `D > 0` with uniform `O(R ^ (d - 1))` ball counting asymptotic, and
admits `C : ℝ` and a bijection `σ : D ^ (-1 / d) · ℤ^d ≃ ℕ` satisfying `‖a (σ h) - h‖ < C`
uniformly in `h ∈ D ^ (-1 / d) · ℤ^d`. -/
theorem theorem_6_posIntMasses {d : ℕ} [NeZero d] (m : EuclideanSpace ℝ (Fin d) → ℕ)
    (hne : (Function.support m).Nonempty)
    (hfq : IsFourierQuasicrystal (fun x ↦ (m x : ℂ))) :
    ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicMultiset a ∧
      (∀ x : EuclideanSpace ℝ (Fin d), {n : ℕ | a n = x}.ncard = m x) ∧
      ∃ D : ℝ, 0 < D ∧
        (∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
          |(multisetCard a (Metric.ball x R) : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
            K * R ^ (d - 1)) ∧
        (∃ C : ℝ, ∃ σ : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))) ≃ ℕ,
          ∀ h : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))),
            ‖a (σ h) - (h : EuclideanSpace ℝ (Fin d))‖ < C) := by
  classical
  have hsupp : Function.support (fun x ↦ (m x : ℂ)) = Function.support m := by
    ext x
    simp
  have hloc : ProbabilityTheory.IsLocallyFiniteSet (Function.support m) := by
    rw [← hsupp]
    exact hfq.isLocallyFiniteSet_support
  let e : Function.support (fun x ↦ (m x : ℂ)) ≃ Function.support m :=
    Equiv.subtypeEquivRight fun y ↦ by rw [hsupp]
  have hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑' y : Function.support m, (m y : ℂ) * φ (x - y)) := by
    intro φ _
    refine (hfq.isBohrAlmostPeriodic_discreteConv_schwartz φ).congr fun x ↦ ?_
    rw [MeasureTheory.discreteConv_apply, ← e.tsum_eq]
    rfl
  obtain ⟨a, ha_ap, ha_card⟩ := exists_enum_isAlmostPeriodicMultiset_of_posInt hloc hne hbohr
  have ha_mult : ∀ x : EuclideanSpace ℝ (Fin d), {n : ℕ | a n = x}.ncard = m x := by
    intro x
    have hcard_x := ha_card {x} Bornology.isBounded_singleton
    rw [multisetCard_def] at hcard_x
    change (a ⁻¹' {x}).ncard = _ at hcard_x
    have hpre : a ⁻¹' {x} = {n : ℕ | a n = x} := rfl
    rw [hpre] at hcard_x
    rw [hcard_x]
    let F : Finset (EuclideanSpace ℝ (Fin d)) :=
      (ProbabilityTheory.isLocallyFiniteSet_iff.mp hloc
        (Bornology.isBounded_singleton (x := x))).toFinset
    by_cases hx : x ∈ Function.support m
    · have hF : F = {x} := by
        ext y
        simp [F, hx]
      change ∑ y ∈ F, m y = m x
      rw [hF, Finset.sum_singleton]
    · have hF : F = ∅ := by
        ext y
        simp only [F, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_singleton_iff,
          Finset.notMem_empty, iff_false, not_and]
        rintro hym rfl
        exact hx hym
      change ∑ y ∈ F, m y = m x
      rw [hF, Finset.sum_empty, Function.notMem_support.mp hx]
  let ha_rsi := ha_ap.isRoughlyShiftInvariantMultiset
  let D : ℝ := multisetDensity ha_rsi
  obtain ⟨_, C, Θ, hΘ⟩ := theorem_5 ha_rsi
  refine ⟨a, ha_ap, ha_mult, D, multisetDensity_pos ha_rsi, ha_ap.ball_asymptotic,
    C, Θ.symm, fun h ↦ ?_⟩
  have h1 := hΘ (Θ.symm h)
  have hEq : (Θ (Θ.symm h) : EuclideanSpace ℝ (Fin d)) = (h : EuclideanSpace ℝ (Fin d)) :=
    congrArg Subtype.val (Θ.apply_symm_apply h)
  rwa [hEq] at h1

/-! ### 4. Uniformly discrete complex Fourier quasicrystals (Favorov 2019) -/

/-- **Favorov's theorem (2019, Lemma 4 and Theorem 11)** under standard Lean axioms: any Fourier
quasicrystal on `ℝ^d` whose support `Function.support a` is uniformly discrete is an almost
periodic discrete measure. -/
theorem isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a)
    (hud : Metric.IsUniformlyDiscrete (Function.support a)) :
    IsAlmostPeriodicMeasure a := by
  classical
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isUniformlyDiscrete_iff.mp hud
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Complex.ofRealCLM ∘ ρ
  have hgcpt : HasCompactSupport g := ρ.hasCompactSupport.comp_left rfl
  have hgsmooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hgcpt.toSchwartzMap hgsmooth
  have hbohr : Fourier.IsBohrAlmostPeriodic (MeasureTheory.discreteConv a φ) :=
    hfq.isBohrAlmostPeriodic_discreteConv_schwartz φ
  obtain ⟨ha_disc, ha_tg, b, hb_tg, hb_disc, hF⟩ := hfq
  obtain ⟨B, hB_nn, hB⟩ := hbohr.exists_bound
  have ha_bound : ∀ y : EuclideanSpace ℝ (Fin d), ‖a y‖ ≤ B := by
    intro y
    by_cases hy : y ∈ Function.support a
    · have hsingle : MeasureTheory.discreteConv a φ y = a y := by
        rw [MeasureTheory.discreteConv_apply, tsum_eq_single (⟨y, hy⟩ : Function.support a)]
        · have hy0 : φ 0 = 1 := by
            have hρ1 : ρ (0 : EuclideanSpace ℝ (Fin d)) = 1 :=
              ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
            simp [φ, g, hρ1]
          rw [sub_self, hy0, mul_one]
        · intro z hz
          have hne : y ≠ (z : EuclideanSpace ℝ (Fin d)) := fun h ↦ hz (Subtype.ext h.symm)
          have hsep : δ ≤ ‖y - (z : EuclideanSpace ℝ (Fin d))‖ := by
            rw [← dist_eq_norm]
            exact hδ y hy z z.2 hne
          have hrOut : ρ.rOut = δ / 2 := rfl
          have hρ0 : ρ (y - (z : EuclideanSpace ℝ (Fin d))) = 0 :=
            ρ.zero_of_le_dist (by rw [dist_zero_right, hrOut]; linarith)
          have hφ0 : φ (y - (z : EuclideanSpace ℝ (Fin d))) = 0 := by
            simp [φ, g, hρ0]
          rw [hφ0, mul_zero]
      rw [← hsingle]
      exact hB y
    · rw [Function.notMem_support.mp hy, norm_zero]
      exact hB_nn
  have htbv : ∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      ((MeasureTheory.discreteVariationMeasure a) (Metric.ball x R)).toReal ≤ M := by
    intro R
    have htb : TotallyBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).totallyBounded
    obtain ⟨C, hC_fin, hC_cov⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (half_pos hδ_pos)
    let Cfin : Finset (EuclideanSpace ℝ (Fin d)) := hC_fin.toFinset
    refine ⟨(Cfin.card : ℝ) * B, fun x ↦ ?_⟩
    rw [MeasureTheory.toReal_discreteVariationMeasure_eq_sum_of_isBounded
      ha_disc Metric.isBounded_ball]
    let S : Finset (EuclideanSpace ℝ (Fin d)) :=
      (ha_disc.inter_finite_of_isBounded (Metric.isBounded_ball (x := x) (r := R))).toFinset
    have hS_sub : S ⊆ Cfin.biUnion fun c ↦ (ha_disc (x + c) (δ / 2)).toFinset := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      have hy0 : y - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Metric.mem_ball.mp hy.2).le
      have hyC := hC_cov hy0
      simp only [Set.mem_iUnion, Metric.mem_ball] at hyC
      obtain ⟨c, hcC, hyc⟩ := hyC
      rw [Finset.mem_biUnion]
      refine ⟨c, hC_fin.mem_toFinset.mpr hcC, (ha_disc (x + c) (δ / 2)).mem_toFinset.mpr ?_⟩
      refine ⟨hy.1, ?_⟩
      rw [dist_eq_norm] at hyc
      rw [Metric.mem_ball, dist_eq_norm, show y - (x + c) = (y - x) - c by abel]
      exact hyc
    have hsub_le1 : ∀ c : EuclideanSpace ℝ (Fin d),
        (ha_disc (x + c) (δ / 2)).toFinset.card ≤ 1 := by
      intro c
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [Set.Finite.mem_toFinset] at hy₁ hy₂
      by_contra hne
      have hsep : δ ≤ dist y₁ y₂ := hδ y₁ hy₁.1 y₂ hy₂.1 hne
      have h1 : dist y₁ (x + c) < δ / 2 := hy₁.2
      have h2 : dist y₂ (x + c) < δ / 2 := hy₂.2
      have htri : dist y₁ y₂ < δ := by
        calc dist y₁ y₂ ≤ dist y₁ (x + c) + dist (x + c) y₂ := dist_triangle y₁ (x + c) y₂
          _ = dist y₁ (x + c) + dist y₂ (x + c) := by rw [dist_comm (x + c) y₂]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      linarith
    have hS_card : S.card ≤ Cfin.card := by
      calc S.card
          ≤ (Cfin.biUnion fun c ↦ (ha_disc (x + c) (δ / 2)).toFinset).card :=
            Finset.card_le_card hS_sub
        _ ≤ ∑ c ∈ Cfin, (ha_disc (x + c) (δ / 2)).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ Cfin, 1 := Finset.sum_le_sum fun c _ ↦ hsub_le1 c
        _ = Cfin.card := by simp
    calc ∑ y ∈ S, ‖a y‖
        ≤ ∑ _y ∈ S, B := Finset.sum_le_sum fun y _ ↦ ha_bound y
      _ = (S.card : ℝ) * B := by simp
      _ ≤ (Cfin.card : ℝ) * B :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) hB_nn
  refine ⟨ha_disc, fun ψ hψ_cont hψ_cpt ↦ ?_⟩
  exact @MeasureTheory.isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport
    (EuclideanSpace ℝ (Fin d)) _ _ _ _ _ a b ha_disc ha_tg hb_tg hF htbv ψ hψ_cont hψ_cpt

/-- **Favorov's criterion (2019, Lemma 3)** for Fourier quasicrystals under standard Lean axioms:
if `a : ℝ^d → ℂ` is a Fourier quasicrystal with uniformly discrete support `Function.support a`
and `inf_{x ∈ supp a} ‖a x‖ > 0`, then `Function.support a` is an almost periodic discrete set. -/
theorem isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a)
    (hud : Metric.IsUniformlyDiscrete (Function.support a))
    (hinf : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Function.support a, c ≤ ‖a x‖) :
    IsAlmostPeriodicSet (Function.support a) := by
  refine isAlmostPeriodicSet_of_uniformlyDiscrete_bohrAlmostPeriodic hud hinf fun φ _ ↦ ?_
  exact (hfq.isBohrAlmostPeriodic_discreteConv_schwartz φ).congr fun x ↦
    MeasureTheory.discreteConv_apply a φ x

/-- **Uniformly discrete complex Fourier quasicrystal structure**: if `a : ℝ^d → ℂ` (`d ≥ 1`) is
a Fourier quasicrystal with nonempty uniformly discrete support `Λ = Function.support a` and
`inf_{x ∈ Λ} ‖a x‖ > 0`, then `Λ` is an almost periodic discrete set and satisfies both the
uniform `O(R ^ (d - 1))` ball discrepancy asymptotic and the bounded-displacement bijection
`σ : D ^ (-1 / d) · ℤ^d ≃ Λ` for some density `D > 0`. -/
theorem theorem_6_uniformlyDiscrete_complexMasses {d : ℕ} [NeZero d]
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (hfq : IsFourierQuasicrystal a)
    (hud : Metric.IsUniformlyDiscrete (Function.support a))
    (hinf : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Function.support a, c ≤ ‖a x‖)
    (hne : (Function.support a).Nonempty) :
    IsAlmostPeriodicSet (Function.support a) ∧
      ∃ D : ℝ, 0 < D ∧
        (∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
          |((Function.support a ∩ Metric.ball x R).ncard : ℝ) -
            D * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1)) ∧
        (∃ C : ℝ, ∃ σ : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))) ≃ Function.support a,
          ∀ h : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))),
            ‖(σ h : EuclideanSpace ℝ (Fin d)) - (h : EuclideanSpace ℝ (Fin d))‖ < C) := by
  have hΛ_ap := isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal hfq hud hinf
  exact ⟨hΛ_ap, theorem_6_conclusion_of_isAlmostPeriodicSet hΛ_ap hne⟩

/-! ### 5. Joint intended-domain non-vacuity witness (`ℤ^d` Dirac comb) -/

/-- The support of `MeasureTheory.intLatticeMass d` coincides with `scaledIntLattice (d := d) 1`. -/
theorem support_intLatticeMass_eq_scaledIntLattice (d : ℕ) :
    Function.support (MeasureTheory.intLatticeMass d) = scaledIntLattice (d := d) 1 := by
  rw [MeasureTheory.support_intLatticeMass, scaledIntLattice_def]
  ext x
  simp [intLatticeVec_def]

/-- `MeasureTheory.intLatticeMass d` is the unit-mass indicator of `scaledIntLattice (d := d) 1`. -/
theorem intLatticeMass_eq_indicator_scaledIntLattice (d : ℕ) :
    MeasureTheory.intLatticeMass d = (scaledIntLattice (d := d) 1).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [MeasureTheory.intLatticeMass_def, scaledIntLattice_def]
  congr 1
  ext x
  simp [intLatticeVec_def]

/-- The standard integer-lattice Dirac comb `MeasureTheory.intLatticeMass d` on `ℝ^d` is a
Fourier quasicrystal. -/
theorem isFourierQuasicrystal_intLatticeMass (d : ℕ) :
    IsFourierQuasicrystal (MeasureTheory.intLatticeMass d) :=
  ⟨MeasureTheory.hasDiscreteSupport_intLatticeMass d,
    MeasureTheory.instHasTemperateGrowthDiscreteVariationMeasureIntLatticeMass d,
    MeasureTheory.intLatticeMass d,
    MeasureTheory.instHasTemperateGrowthDiscreteVariationMeasureIntLatticeMass d,
    MeasureTheory.hasDiscreteSupport_intLatticeMass d,
    MeasureTheory.fourier_discreteToTemperedDistribution_intLatticeMass d⟩

/-- The support of `MeasureTheory.intLatticeMass d` is uniformly discrete with separation `1`. -/
theorem isUniformlyDiscrete_support_intLatticeMass (d : ℕ) :
    Metric.IsUniformlyDiscrete (Function.support (MeasureTheory.intLatticeMass d)) := by
  rw [Metric.isUniformlyDiscrete_iff]
  refine ⟨1, zero_lt_one, fun x hx y hy hne ↦ ?_⟩
  rw [MeasureTheory.support_intLatticeMass] at hx hy
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  have hne_coord : ∃ j : Fin d, z j ≠ w j := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    simp [hall j]
  obtain ⟨j, hj⟩ := hne_coord
  have h1_int : (1 : ℤ) ≤ |z j - w j| := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have h1_real : (1 : ℝ) ≤ |(z j : ℝ) - (w j : ℝ)| := by exact_mod_cast h1_int
  have hle : ‖(WithLp.toLp 2 (fun i ↦ (z i : ℝ)) - WithLp.toLp 2 (fun i ↦ (w i : ℝ))) j‖ ≤
      ‖WithLp.toLp 2 (fun i ↦ (z i : ℝ)) - WithLp.toLp 2 (fun i ↦ (w i : ℝ))‖ :=
    PiLp.norm_apply_le _ j
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1_real.trans hle

/-- The asymptotic density of the standard integer lattice `scaledIntLattice (d := d) 1` in `ℝ^d`
(`d ≥ 1`) equals `1`. -/
theorem density_scaledIntLattice_one (d : ℕ) [NeZero d]
    (h_rsi : IsRoughlyShiftInvariant (scaledIntLattice (d := d) 1))
    (h_ne : (scaledIntLattice (d := d) 1).Nonempty) :
    density h_rsi h_ne = 1 := by
  refine density_eq_of_tendsto_cube h_rsi h_ne ?_
  have hloc := h_rsi.isLocallyFiniteSet
  let f : ℝ → ℝ := fun T ↦
    T ^ (-(d : ℝ)) * ((scaledIntLattice (d := d) 1 ∩
      halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ)
  let g_lo : ℝ → ℝ := fun T ↦ ((T - 1) / T) ^ d
  let g_hi : ℝ → ℝ := fun T ↦ ((T + 1) / T) ^ d
  have hg_lo : Tendsto g_lo atTop (nhds 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) - 1 / T) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun T : ℝ ↦ (T - 1) / T) atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    simpa only [g_lo, one_pow] using h2.pow d
  have hg_hi : Tendsto g_hi atTop (nhds 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) + 1 / T) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    have h2 : Tendsto (fun T : ℝ ↦ (T + 1) / T) atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    simpa only [g_hi, one_pow] using h2.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lo hg_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    let N : ℕ := Nat.floor T
    have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have hN_ncard : (scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard = N ^ d := by
      simpa only [intLatticeVec_zero, smul_zero] using
        ncard_scaledIntLattice_one_inter_halfClosedCube (d := d) 0 N
    have hcard_le : N ^ d ≤ (scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard := by
      rw [← hN_ncard]
      exact Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ (halfClosedCube_subset_halfClosedCube 0 hN_le))
        (inter_halfClosedCube_finite_of_isLocallyFiniteSet hloc 0 T)
    have hTm1_le : T - 1 ≤ (N : ℝ) := by linarith
    have hTm1_pow : (T - 1) ^ d ≤ (N : ℝ) ^ d :=
      pow_le_pow_left₀ (by linarith) hTm1_le d
    have hpow_le : (T - 1) ^ d ≤ ((scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) :=
      hTm1_pow.trans (by exact_mod_cast hcard_le)
    simp only [g_lo, Real.rpow_neg hT_pos.le, Real.rpow_natCast, div_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow_le (pow_nonneg hT_pos.le d)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    let N : ℕ := Nat.floor T
    have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have hN1_ncard : (scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((N + 1 : ℕ) : ℝ)).ncard = (N + 1) ^ d := by
      simpa only [intLatticeVec_zero, smul_zero] using
        ncard_scaledIntLattice_one_inter_halfClosedCube (d := d) 0 (N + 1)
    have hcard_le : (scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard ≤ (N + 1) ^ d := by
      rw [← hN1_ncard]
      refine Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ (halfClosedCube_subset_halfClosedCube 0 ?_))
        (inter_halfClosedCube_finite_of_isLocallyFiniteSet hloc 0 ((N + 1 : ℕ) : ℝ))
      push_cast
      exact hT_lt.le
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ T + 1 := by push_cast; linarith
    have hN1_pow : ((N + 1 : ℕ) : ℝ) ^ d ≤ (T + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) hN1_le d
    have hpow_le : ((scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) ≤ (T + 1) ^ d :=
      (by exact_mod_cast hcard_le : ((scaledIntLattice (d := d) 1 ∩
        halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) ^ d).trans hN1_pow
    simp only [g_hi, Real.rpow_neg hT_pos.le, Real.rpow_natCast, div_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow_le (pow_nonneg hT_pos.le d)

/-- **Joint intended-domain non-vacuity witness**: in every positive dimension `d ≥ 1`, the
standard integer lattice `scaledIntLattice (d := d) 1` and its Dirac comb
`MeasureTheory.intLatticeMass d` jointly satisfy all hypotheses of the density, uniformly spread,
ball-asymptotic, unit-mass Fourier quasicrystal, and uniformly discrete complex Fourier
quasicrystal theorems with density `D = 1`. -/
theorem theorem_6_witness_intLattice (d : ℕ) [NeZero d] :
    ∃ (h_rsi : IsRoughlyShiftInvariant (scaledIntLattice (d := d) 1))
      (h_ne : (scaledIntLattice (d := d) 1).Nonempty),
      density h_rsi h_ne = 1 ∧
      IsAlmostPeriodicSet (scaledIntLattice (d := d) 1) ∧
      Metric.IsUniformlyDiscrete (Function.support (MeasureTheory.intLatticeMass d)) ∧
      IsFourierQuasicrystal ((scaledIntLattice (d := d) 1).indicator fun _ ↦ (1 : ℂ)) ∧
      IsFourierQuasicrystal (MeasureTheory.intLatticeMass d) ∧
      (∃ c : ℝ, 0 < c ∧
        ∀ x ∈ Function.support (MeasureTheory.intLatticeMass d),
          c ≤ ‖MeasureTheory.intLatticeMass d x‖) ∧
      (Function.support (MeasureTheory.intLatticeMass d)).Nonempty ∧
      IsAlmostPeriodicMeasure (MeasureTheory.intLatticeMass d) := by
  have h_rsi : IsRoughlyShiftInvariant (scaledIntLattice (d := d) 1) :=
    isRoughlyShiftInvariant_scaledIntLattice (d := d) one_ne_zero
  have h_ne : (scaledIntLattice (d := d) 1).Nonempty := scaledIntLattice_nonempty 1
  have hfq_mass : IsFourierQuasicrystal (MeasureTheory.intLatticeMass d) :=
    isFourierQuasicrystal_intLatticeMass d
  have hfq_ind : IsFourierQuasicrystal ((scaledIntLattice (d := d) 1).indicator fun _ ↦ (1 : ℂ)) :=
    (intLatticeMass_eq_indicator_scaledIntLattice d) ▸ hfq_mass
  have hud : Metric.IsUniformlyDiscrete (Function.support (MeasureTheory.intLatticeMass d)) :=
    isUniformlyDiscrete_support_intLatticeMass d
  have h_ap_set : IsAlmostPeriodicSet (scaledIntLattice (d := d) 1) :=
    isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal hfq_ind
  have h_ap_meas : IsAlmostPeriodicMeasure (MeasureTheory.intLatticeMass d) :=
    isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal hfq_mass hud
  have h_inf : ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Function.support (MeasureTheory.intLatticeMass d),
        c ≤ ‖MeasureTheory.intLatticeMass d x‖ := by
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [MeasureTheory.support_intLatticeMass] at hx
    rw [MeasureTheory.intLatticeMass_def, Set.indicator_of_mem hx, norm_one]
  have h_ne_supp : (Function.support (MeasureTheory.intLatticeMass d)).Nonempty := by
    rw [support_intLatticeMass_eq_scaledIntLattice]
    exact h_ne
  exact ⟨h_rsi, h_ne, density_scaledIntLattice_one d h_rsi h_ne, h_ap_set, hud,
    hfq_ind, hfq_mass, h_inf, h_ne_supp, h_ap_meas⟩

end Papers.arxiv_2510_11061

end
