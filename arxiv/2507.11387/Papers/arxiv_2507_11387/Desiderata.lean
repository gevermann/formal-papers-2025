module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.DesiderataBase
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Desiderata for High-Dimensional Divergences

Analytical, topological, and computational desiderata for probability divergences on `ℝⁿ`,
kinetic divergence bridges, and non-vacuity witnesses on the canonical carriers from
`DesiderataBase`, under standard Lean axioms.

## Main declarations

- Desiderata: `IsDivMetricOn`, `IsDivMetric`, `IsDiffParamFamily`, `IsDiffAlongFamilyOn`,
  `IsDiffAlongFamily`, `rightDerivAlong`, `IsDivEquivOn`, `IsDivEquiv`, `IsConvSubadditiveOn`,
  `IsConvSubadditive`, `IsConvexConvSubadditiveOn`, `IsConvexConvSubadditive`, `IsScaleSensitiveOn`,
  `IsScaleSensitive`, `IsZolotarevIdealOn`, `IsZolotarevIdeal`, `IsScaleInvariantOn`,
  `IsScaleInvariant`, `HasPolyComplexity`, `HasUnbiasedGradientOn`, `HasUnbiasedGradient`.
- Kinetic bridges & witnesses: `convergence_rate_of_le_mul_rpow`, `IsDivEquivOn.convergence_rate`,
  `not_isDivMetric_and_isScaleInvariant`, `not_isDiffParamFamily_probDirac_shift`, `klDivProb`,
  `chiSqDivProb`, `fisherInfoProb`, `stdGaussianProb`, `exists_distinct_mem_probIdCov`,
  `boundedTestSqDiv_hasUnbiasedGradient`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2507_11387

/-! ### Section 5 Desiderata: Analytical, Topological, and Computational Properties -/

section Desiderata

/-- A divergence `D` is a metric on a domain `S ⊆ 𝒫(ℝⁿ)`. -/
structure IsDivMetricOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) : Prop where
  nonneg : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D μ ν
  eq_zero_iff : ∀ μ ∈ S, ∀ ν ∈ S, (D μ ν = 0 ↔ μ = ν)
  symm : ∀ μ ∈ S, ∀ ν ∈ S, D μ ν = D ν μ
  triangle : ∀ μ ∈ S, ∀ ν ∈ S, ∀ ζ ∈ S, D μ ν ≤ D μ ζ + D ζ ν

/-- A divergence `D` is a metric on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsDivMetric {n : ℕ} (D : ProbDiv n) : Prop := IsDivMetricOn D Set.univ

/-- Definitional unfolding of `IsDivMetric`. -/
theorem isDivMetric_def {n : ℕ} (D : ProbDiv n) : IsDivMetric D = IsDivMetricOn D Set.univ := rfl

/-- Characterization of `IsDivMetric D` as `IsDivMetricOn D Set.univ`. -/
@[simp, grind =]
theorem isDivMetric_iff {n : ℕ} {D : ProbDiv n} :
    IsDivMetric D ↔ IsDivMetricOn D Set.univ := Iff.rfl

/-- Restriction of a metric divergence from `S` to any subset `T ⊆ S`. -/
theorem IsDivMetricOn.mono {n : ℕ} {D : ProbDiv n} {S T : Set (ProbMeasure n)}
    (hTS : T ⊆ S) (hD : IsDivMetricOn D S) : IsDivMetricOn D T where
  nonneg _ hμ _ hν := hD.nonneg _ (hTS hμ) _ (hTS hν)
  eq_zero_iff _ hμ _ hν := hD.eq_zero_iff _ (hTS hμ) _ (hTS hν)
  symm _ hμ _ hν := hD.symm _ (hTS hμ) _ (hTS hν)
  triangle _ hμ _ hν _ hζ := hD.triangle _ (hTS hμ) _ (hTS hν) _ (hTS hζ)

/-- Nonnegativity of a global divergence metric `D`. -/
theorem IsDivMetric.nonneg {n : ℕ} {D : ProbDiv n} (hD : IsDivMetric D) (μ ν : ProbMeasure n) :
    0 ≤ D μ ν := IsDivMetricOn.nonneg hD μ (mem_univ μ) ν (mem_univ ν)

/-- Positivity-definiteness of a global divergence metric `D`. -/
theorem IsDivMetric.eq_zero_iff {n : ℕ} {D : ProbDiv n} (hD : IsDivMetric D)
    (μ ν : ProbMeasure n) : D μ ν = 0 ↔ μ = ν :=
  IsDivMetricOn.eq_zero_iff hD μ (mem_univ μ) ν (mem_univ ν)

/-- Symmetry of a global divergence metric `D`. -/
theorem IsDivMetric.symm {n : ℕ} {D : ProbDiv n} (hD : IsDivMetric D) (μ ν : ProbMeasure n) :
    D μ ν = D ν μ := IsDivMetricOn.symm hD μ (mem_univ μ) ν (mem_univ ν)

/-- Triangle inequality for a global divergence metric `D`. -/
theorem IsDivMetric.triangle {n : ℕ} {D : ProbDiv n} (hD : IsDivMetric D)
    (μ ν ζ : ProbMeasure n) : D μ ν ≤ D μ ζ + D ζ ν :=
  IsDivMetricOn.triangle hD μ (mem_univ μ) ν (mem_univ ν) ζ (mem_univ ζ)

/-- Right-hand derivative `∂_θ D(P_θ, Q) = lim_{h → 0^+} (D(P_{θ+h}, Q) - D(P_θ, Q)) / h`. -/
def rightDerivAlong {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (θ : ℝ)
    (Q : ProbMeasure n) : ℝ :=
  derivWithin (fun t ↦ D (P t) Q) (Set.Ici θ) θ

/-- Definitional unfolding of `rightDerivAlong`. -/
theorem rightDerivAlong_def {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (θ : ℝ)
    (Q : ProbMeasure n) :
    rightDerivAlong D P θ Q = derivWithin (fun t ↦ D (P t) Q) (Set.Ici θ) θ := by rfl

/-- Parametric differentiability in quadratic mean along `P : ℝ → 𝒫(ℝⁿ)` on `I : Set ℝ`. -/
@[expose] def IsDiffParamFamily {n : ℕ} (P : ℝ → ProbMeasure n) (I : Set ℝ) : Prop :=
  ∀ θ ∈ I, ∃ u : Lp ℝ 2 (P θ : Measure (EuclidVec n)),
    InformationTheory.HasScoreAt (fun t ↦ (P t : Measure (EuclidVec n))) θ u

/-- Definitional unfolding of `IsDiffParamFamily`. -/
theorem isDiffParamFamily_def {n : ℕ} (P : ℝ → ProbMeasure n) (I : Set ℝ) :
    IsDiffParamFamily P I =
      (∀ θ ∈ I, ∃ u : Lp ℝ 2 (P θ : Measure (EuclidVec n)),
        InformationTheory.HasScoreAt (fun t ↦ (P t : Measure (EuclidVec n))) θ u) := rfl

/-- Equivalence characterizing `IsDiffParamFamily P I` via `InformationTheory.HasScoreAt`. -/
@[grind =]
theorem isDiffParamFamily_iff {n : ℕ} {P : ℝ → ProbMeasure n} {I : Set ℝ} :
    IsDiffParamFamily P I ↔ ∀ θ ∈ I, ∃ u : Lp ℝ 2 (P θ : Measure (EuclidVec n)),
      InformationTheory.HasScoreAt (fun t ↦ (P t : Measure (EuclidVec n))) θ u := Iff.rfl

/-- Differentiability of `D` along a differentiable parametric family `P : ℝ → 𝒫(ℝⁿ)` on
`I : Set ℝ` against targets `Q ∈ S`. -/
@[expose] def IsDiffAlongFamilyOn {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (I : Set ℝ)
    (S : Set (ProbMeasure n)) : Prop :=
  IsDiffParamFamily P I ∧
    ∀ θ ∈ I, ∀ Q ∈ S, DifferentiableWithinAt ℝ (fun t ↦ D (P t) Q) (Set.Ici θ) θ

/-- Definitional unfolding of `IsDiffAlongFamilyOn`. -/
theorem isDiffAlongFamilyOn_def {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (I : Set ℝ)
    (S : Set (ProbMeasure n)) :
    IsDiffAlongFamilyOn D P I S =
      (IsDiffParamFamily P I ∧
        ∀ θ ∈ I, ∀ Q ∈ S, DifferentiableWithinAt ℝ (fun t ↦ D (P t) Q) (Set.Ici θ) θ) := rfl

/-- Extracting `IsDiffParamFamily` from `IsDiffAlongFamilyOn`. -/
theorem IsDiffAlongFamilyOn.isDiffParamFamily {n : ℕ} {D : ProbDiv n} {P : ℝ → ProbMeasure n}
    {I : Set ℝ} {S : Set (ProbMeasure n)} (h : IsDiffAlongFamilyOn D P I S) :
    IsDiffParamFamily P I := h.1

/-- Restriction of `IsDiffAlongFamilyOn` to smaller parameter and target subsets. -/
theorem IsDiffAlongFamilyOn.mono {n : ℕ} {D : ProbDiv n} {P : ℝ → ProbMeasure n}
    {I J : Set ℝ} {S T : Set (ProbMeasure n)} (hJI : J ⊆ I) (hTS : T ⊆ S)
    (h : IsDiffAlongFamilyOn D P I S) : IsDiffAlongFamilyOn D P J T :=
  ⟨fun θ hθ ↦ h.1 θ (hJI hθ), fun θ hθ Q hQ ↦ h.2 θ (hJI hθ) Q (hTS hQ)⟩

/-- Differentiability of `D` along a differentiable parametric family `P : ℝ → 𝒫(ℝⁿ)` on
`I : Set ℝ` for all target distributions `Q ∈ 𝒫(ℝⁿ)`. -/
@[expose] def IsDiffAlongFamily {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (I : Set ℝ) :
    Prop :=
  IsDiffAlongFamilyOn D P I Set.univ

/-- Definitional unfolding of `IsDiffAlongFamily`. -/
theorem isDiffAlongFamily_def {n : ℕ} (D : ProbDiv n) (P : ℝ → ProbMeasure n) (I : Set ℝ) :
    IsDiffAlongFamily D P I = IsDiffAlongFamilyOn D P I Set.univ := rfl

private lemma hasDerivWithinAt_Ici_iff_tendsto_right {f : ℝ → ℝ} {d θ : ℝ} :
    HasDerivWithinAt f d (Set.Ici θ) θ ↔
      Tendsto (fun h : ℝ ↦ (f (θ + h) - f θ) / h) (𝓝[>] 0) (𝓝 d) := by
  have hdiff : Set.Ici θ \ {θ} = Set.Ioi θ := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hmap : Filter.map (fun h : ℝ ↦ θ + h) (𝓝[>] 0) = 𝓝[>] θ := by simp
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff, ← hmap, Filter.tendsto_map'_iff]
  refine tendsto_congr' (.of_forall fun h ↦ ?_)
  simp [slope_def_field]

/-- Characterization of `IsDiffAlongFamilyOn` via right difference-quotient limits. -/
theorem isDiffAlongFamilyOn_iff_tendsto_right {n : ℕ} {D : ProbDiv n}
    {P : ℝ → ProbMeasure n} {I : Set ℝ} {S : Set (ProbMeasure n)} :
    IsDiffAlongFamilyOn D P I S ↔
      IsDiffParamFamily P I ∧ ∀ θ ∈ I, ∀ Q ∈ S, ∃ d : ℝ,
        Tendsto (fun h : ℝ ↦ (D (P (θ + h)) Q - D (P θ) Q) / h) (𝓝[>] 0) (𝓝 d) := by
  exact ⟨fun h ↦ ⟨h.1, fun θ hθ Q hQ ↦
      ⟨_, hasDerivWithinAt_Ici_iff_tendsto_right.mp (h.2 θ hθ Q hQ).hasDerivWithinAt⟩⟩,
    fun h ↦ ⟨h.1, fun θ hθ Q hQ ↦ let ⟨_, hd⟩ := h.2 θ hθ Q hQ
      (hasDerivWithinAt_Ici_iff_tendsto_right.mpr hd).differentiableWithinAt⟩⟩

/-- Right difference quotients converge to `rightDerivAlong` under `IsDiffAlongFamilyOn`. -/
theorem IsDiffAlongFamilyOn.tendsto_rightDerivAlong {n : ℕ} {D : ProbDiv n}
    {P : ℝ → ProbMeasure n} {I : Set ℝ} {S : Set (ProbMeasure n)}
    (h : IsDiffAlongFamilyOn D P I S) {θ : ℝ} (hθ : θ ∈ I) {Q : ProbMeasure n} (hQ : Q ∈ S) :
    Tendsto (fun h : ℝ ↦ (D (P (θ + h)) Q - D (P θ) Q) / h) (𝓝[>] 0)
      (𝓝 (rightDerivAlong D P θ Q)) := by
  exact hasDerivWithinAt_Ici_iff_tendsto_right.mp (h.2 θ hθ Q hQ).hasDerivWithinAt

/-- Characterization of `IsDiffAlongFamily` via right difference-quotient limits. -/
theorem isDiffAlongFamily_iff_tendsto_right {n : ℕ} {D : ProbDiv n}
    {P : ℝ → ProbMeasure n} {I : Set ℝ} :
    IsDiffAlongFamily D P I ↔ IsDiffParamFamily P I ∧ ∀ θ ∈ I, ∀ Q : ProbMeasure n, ∃ d : ℝ,
      Tendsto (fun h : ℝ ↦ (D (P (θ + h)) Q - D (P θ) Q) / h) (𝓝[>] 0) (𝓝 d) := by
  rw [isDiffAlongFamily_def, isDiffAlongFamilyOn_iff_tendsto_right]
  simp

/-- Right difference quotients converge to `rightDerivAlong` under `IsDiffAlongFamily`. -/
theorem IsDiffAlongFamily.tendsto_rightDerivAlong {n : ℕ} {D : ProbDiv n}
    {P : ℝ → ProbMeasure n} {I : Set ℝ} (h : IsDiffAlongFamily D P I)
    {θ : ℝ} (hθ : θ ∈ I) (Q : ProbMeasure n) :
    Tendsto (fun h : ℝ ↦ (D (P (θ + h)) Q - D (P θ) Q) / h) (𝓝[>] 0)
      (𝓝 (rightDerivAlong D P θ Q)) :=
  IsDiffAlongFamilyOn.tendsto_rightDerivAlong h hθ (mem_univ Q)

/-- Distinct point masses have squared Hellinger distance `1`. -/
theorem sqHellingerDist_dirac_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (hxy : x ≠ y) :
    InformationTheory.sqHellingerDist (Measure.dirac x) (Measure.dirac y) = 1 := by
  let μ : Measure α := Measure.dirac x + Measure.dirac y
  have hms_xy : Measure.dirac x ⟂ₘ Measure.dirac y :=
    Measure.MutuallySingular.mk (s := {x}ᶜ) (t := {y}ᶜ) (by simp) (by simp) fun z _ ↦ by
      by_cases hzx : z = x
      · exact Or.inr (by simp [hzx, hxy])
      · exact Or.inl (by simp [hzx])
  have hms_yx : Measure.dirac y ⟂ₘ Measure.dirac x := hms_xy.symm
  have hae_yx : (Measure.dirac y).rnDeriv μ =ᵐ[Measure.dirac x] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hms_yx
      (Measure.AbsolutelyContinuous.rfl.add_right (Measure.dirac y))
  have hae_xy : (Measure.dirac x).rnDeriv μ =ᵐ[Measure.dirac y] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hms_xy
      (Measure.AbsolutelyContinuous.rfl.add_right' (Measure.dirac x))
  rw [InformationTheory.sqHellingerDist_eq_half_add_sub_integral]
  have hint_zero :
      ∫ z, √(((Measure.dirac x).rnDeriv μ z).toReal * ((Measure.dirac y).rnDeriv μ z).toReal)
        ∂μ = 0 := by
    have hint1 : Integrable (fun z : α ↦
        √(((Measure.dirac x).rnDeriv μ z).toReal * ((Measure.dirac y).rnDeriv μ z).toReal))
        (Measure.dirac x) := integrable_dirac eNorm_lt_top
    have hint2 : Integrable (fun z : α ↦
        √(((Measure.dirac x).rnDeriv μ z).toReal * ((Measure.dirac y).rnDeriv μ z).toReal))
        (Measure.dirac y) := integrable_dirac eNorm_lt_top
    have hae1 : (fun z : α ↦
        √(((Measure.dirac x).rnDeriv μ z).toReal * ((Measure.dirac y).rnDeriv μ z).toReal)) =ᵐ[
          Measure.dirac x] fun _ ↦ 0 := by
      filter_upwards [hae_yx] with z hz
      simp [hz]
    have hae2 : (fun z : α ↦
        √(((Measure.dirac x).rnDeriv μ z).toReal * ((Measure.dirac y).rnDeriv μ z).toReal)) =ᵐ[
          Measure.dirac y] fun _ ↦ 0 := by
      filter_upwards [hae_xy] with z hz
      simp [hz]
    change ∫ z, _ ∂(Measure.dirac x + Measure.dirac y) = 0
    rw [integral_add_measure hint1 hint2, integral_congr_ae hae1, integral_congr_ae hae2,
      integral_zero, integral_zero, add_zero]
  rw [hint_zero, probReal_univ, probReal_univ]
  norm_num

/-- The Dirac shift family `t ↦ δ_{t • e₀}` (`e₀ ≠ 0`) fails parametric differentiability in
quadratic mean at every `θ ∈ I`. -/
theorem not_isDiffParamFamily_probDirac_shift {n : ℕ} {e0 : EuclidVec n} {I : Set ℝ} {θ : ℝ}
    (he0 : e0 ≠ 0) (hθ : θ ∈ I) :
    ¬ IsDiffParamFamily (fun t ↦ probDirac (t • e0)) I := by
  intro h
  obtain ⟨u, hu⟩ := h θ hθ
  have hlim0 : Tendsto (fun t : ℝ ↦ InformationTheory.sqHellingerDist
      (Measure.dirac (θ • e0)) (Measure.dirac ((θ + t) • e0))) (𝓝 0) (𝓝 0) := by
    simpa [probDirac_toMeasure] using hu.tendsto_sqHellingerDist
  have hlim1 : Tendsto (fun t : ℝ ↦ InformationTheory.sqHellingerDist
      (Measure.dirac (θ • e0)) (Measure.dirac ((θ + t) • e0))) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : θ • e0 ≠ (θ + t) • e0 := by
      intro heq
      have h0 : t • e0 = 0 := by
        rw [add_smul] at heq
        exact add_left_cancel (heq.symm.trans (add_zero _).symm)
      rcases smul_eq_zero.mp h0 with rfl | h'
      · exact ht rfl
      · exact he0 h'
    exact (sqHellingerDist_dirac_ne hne).symm
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (hlim0.mono_left nhdsWithin_le_nhds) hlim1
  norm_num at h01

/-- Power-law equivalence between divergences `D` and `D'` on a domain `S ⊆ 𝒫(ℝⁿ)`. -/
@[expose] def IsDivEquivOn {n : ℕ} (D D' : ProbDiv n) (S : Set (ProbMeasure n)) : Prop :=
  ∃ c_l c_u r s : ℝ, 0 < c_l ∧ 0 < c_u ∧ 0 < r ∧ 0 < s ∧
    ∀ μ ∈ S, ∀ ν ∈ S, c_l * (D μ ν) ^ r ≤ D' μ ν ∧ D' μ ν ≤ c_u * (D μ ν) ^ s

/-- Power-law equivalence between divergences `D` and `D'` on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsDivEquiv {n : ℕ} (D D' : ProbDiv n) : Prop := IsDivEquivOn D D' Set.univ

/-- Definitional unfolding of `IsDivEquivOn`. -/
theorem isDivEquivOn_def {n : ℕ} (D D' : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsDivEquivOn D D' S = (∃ c_l c_u r s : ℝ, 0 < c_l ∧ 0 < c_u ∧ 0 < r ∧ 0 < s ∧
      ∀ μ ∈ S, ∀ ν ∈ S, c_l * (D μ ν) ^ r ≤ D' μ ν ∧ D' μ ν ≤ c_u * (D μ ν) ^ s) := rfl

/-- Definitional unfolding of `IsDivEquiv`. -/
theorem isDivEquiv_def {n : ℕ} (D D' : ProbDiv n) :
    IsDivEquiv D D' = IsDivEquivOn D D' Set.univ := rfl

/-- Restriction of power-law equivalence to a subset `T ⊆ S`. -/
theorem IsDivEquivOn.mono {n : ℕ} {D D' : ProbDiv n} {S T : Set (ProbMeasure n)}
    (hTS : T ⊆ S) (h : IsDivEquivOn D D' S) : IsDivEquivOn D D' T := by
  rcases h with ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, hbd⟩
  exact ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, fun μ hμ ν hν ↦ hbd μ (hTS hμ) ν (hTS hν)⟩

/-- Reflexivity of `IsDivEquivOn` on any domain `S`. -/
theorem IsDivEquivOn.refl {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsDivEquivOn D D S :=
  ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ _ _ ↦ by simp⟩

/-- Symmetry of `IsDivEquivOn` for nonnegative divergences on `S`. -/
theorem IsDivEquivOn.symm {n : ℕ} {D D' : ProbDiv n} {S : Set (ProbMeasure n)}
    (hD : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D μ ν) (hD' : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D' μ ν)
    (h : IsDivEquivOn D D' S) : IsDivEquivOn D' D S := by
  rcases h with ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, hbd⟩
  refine ⟨c_u ^ (-(1 / s)), c_l ^ (-(1 / r)), 1 / s, 1 / r,
    rpow_pos_of_pos hcu _, rpow_pos_of_pos hcl _, one_div_pos.mpr hs, one_div_pos.mpr hr,
    fun μ hμ ν hν ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd μ hμ ν hν
  have hDnn := hD μ hμ ν hν
  have hD'nn := hD' μ hμ ν hν
  refine ⟨?_, ?_⟩
  · have hrp := rpow_le_rpow (div_nonneg hD'nn hcu.le) ((div_le_iff₀' hcu).mpr hhi)
      (one_div_nonneg.mpr hs.le)
    rw [← rpow_mul hDnn, mul_one_div_cancel hs.ne', rpow_one,
      div_rpow hD'nn hcu.le, div_eq_mul_inv, ← rpow_neg hcu.le, mul_comm] at hrp
    exact hrp
  · have hrp := rpow_le_rpow (rpow_nonneg hDnn r) ((le_div_iff₀' hcl).mpr hlo)
      (one_div_nonneg.mpr hr.le)
    rw [← rpow_mul hDnn, mul_one_div_cancel hr.ne', rpow_one,
      div_rpow hD'nn hcl.le, div_eq_mul_inv, ← rpow_neg hcl.le, mul_comm] at hrp
    exact hrp

/-- Transitivity of `IsDivEquivOn` when `D₁` is nonnegative on `S`. -/
theorem IsDivEquivOn.trans {n : ℕ} {D₁ D₂ D₃ : ProbDiv n} {S : Set (ProbMeasure n)}
    (hD₁ : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D₁ μ ν)
    (h₁₂ : IsDivEquivOn D₁ D₂ S) (h₂₃ : IsDivEquivOn D₂ D₃ S) : IsDivEquivOn D₁ D₃ S := by
  rcases h₁₂ with ⟨c₁, c₂, r₁, s₁, hc₁, hc₂, hr₁, hs₁, hbd₁⟩
  rcases h₂₃ with ⟨d₁, d₂, r₂, s₂, hd₁, hd₂, hr₂, hs₂, hbd₂⟩
  refine ⟨d₁ * c₁ ^ r₂, d₂ * c₂ ^ s₂, r₁ * r₂, s₁ * s₂,
    mul_pos hd₁ (rpow_pos_of_pos hc₁ _), mul_pos hd₂ (rpow_pos_of_pos hc₂ _),
    mul_pos hr₁ hr₂, mul_pos hs₁ hs₂, fun μ hμ ν hν ↦ ?_⟩
  obtain ⟨hlo₁, hhi₁⟩ := hbd₁ μ hμ ν hν
  obtain ⟨hlo₂, hhi₂⟩ := hbd₂ μ hμ ν hν
  have h1nn := hD₁ μ hμ ν hν
  refine ⟨?_, ?_⟩
  · calc d₁ * c₁ ^ r₂ * D₁ μ ν ^ (r₁ * r₂) = d₁ * (c₁ * D₁ μ ν ^ r₁) ^ r₂ := by
          rw [mul_rpow hc₁.le (rpow_nonneg h1nn r₁), rpow_mul h1nn]; ring
      _ ≤ d₁ * D₂ μ ν ^ r₂ := by gcongr
      _ ≤ D₃ μ ν := hlo₂
  · calc D₃ μ ν ≤ d₂ * D₂ μ ν ^ s₂ := hhi₂
      _ ≤ d₂ * (c₂ * D₁ μ ν ^ s₁) ^ s₂ := by
          have h2nn : 0 ≤ D₂ μ ν := le_trans (mul_nonneg hc₁.le (rpow_nonneg h1nn r₁)) hlo₁
          gcongr
      _ = d₂ * c₂ ^ s₂ * D₁ μ ν ^ (s₁ * s₂) := by
          rw [mul_rpow hc₂.le (rpow_nonneg h1nn s₁), rpow_mul h1nn]; ring

/-- Convergence-rate transfer under power-law upper equivalence (Section 5 Remark). -/
theorem convergence_rate_of_le_mul_rpow {n : ℕ} {D D' : ProbDiv n}
    {μs : ℕ → ProbMeasure n} {μ : ProbMeasure n} {c_u s p : ℝ}
    (hcu : 0 ≤ c_u) (hs : 0 < s) (hnonneg : ∀ k ≥ 1, 0 ≤ D (μs k) μ)
    (hrate : ∀ k ≥ 1, D (μs k) μ ≤ (k : ℝ) ^ (-p))
    (hle : ∀ k ≥ 1, D' (μs k) μ ≤ c_u * (D (μs k) μ) ^ s) :
    ∀ k ≥ 1, D' (μs k) μ ≤ c_u * (k : ℝ) ^ (-s * p) := by
  intro k hk
  have hpow := rpow_le_rpow (hnonneg k hk) (hrate k hk) hs.le
  rw [← rpow_mul (Nat.cast_nonneg k)] at hpow
  calc D' (μs k) μ ≤ c_u * (D (μs k) μ) ^ s := hle k hk
    _ ≤ c_u * (k : ℝ) ^ (-p * s) := mul_le_mul_of_nonneg_left hpow hcu
    _ = c_u * (k : ℝ) ^ (-s * p) := by ring_nf

/-- Convergence-rate transfer from `IsDivEquivOn`. -/
theorem IsDivEquivOn.convergence_rate {n : ℕ} {D D' : ProbDiv n} {S : Set (ProbMeasure n)}
    (heq : IsDivEquivOn D D' S) {μs : ℕ → ProbMeasure n} {μ : ProbMeasure n}
    (hμ : μ ∈ S) (hμs : ∀ k ≥ 1, μs k ∈ S) {p : ℝ}
    (hnonneg : ∀ k ≥ 1, 0 ≤ D (μs k) μ) (hrate : ∀ k ≥ 1, D (μs k) μ ≤ (k : ℝ) ^ (-p)) :
    ∃ c_u s : ℝ, 0 < c_u ∧ 0 < s ∧ ∀ k ≥ 1, D' (μs k) μ ≤ c_u * (k : ℝ) ^ (-s * p) := by
  rcases heq with ⟨_, c_u, _, s, _, hcu, _, hs, hbd⟩
  exact ⟨c_u, s, hcu, hs,
    convergence_rate_of_le_mul_rpow hcu.le hs hnonneg hrate
      fun k hk ↦ (hbd (μs k) (hμs k hk) μ hμ).2⟩

/-- Sub-additivity by convolution on a domain `S ⊆ 𝒫(ℝⁿ)`. -/
@[expose] def IsConvSubadditiveOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) : Prop :=
  ∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ η ∈ S, D (probConv μ ρ) (probConv ν η) ≤ D μ ν + D ρ η

/-- Sub-additivity by convolution on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsConvSubadditive {n : ℕ} (D : ProbDiv n) : Prop := IsConvSubadditiveOn D Set.univ

/-- Definitional unfolding of `IsConvSubadditiveOn`. -/
theorem isConvSubadditiveOn_def {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsConvSubadditiveOn D S =
      (∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ η ∈ S, D (probConv μ ρ) (probConv ν η) ≤ D μ ν + D ρ η) :=
  rfl

/-- Definitional unfolding of `IsConvSubadditive`. -/
theorem isConvSubadditive_def {n : ℕ} (D : ProbDiv n) :
    IsConvSubadditive D = IsConvSubadditiveOn D Set.univ := rfl

/-- Random-vector form of convolution sub-additivity for independent pairs `(X, Z)`, `(Y, W)`. -/
theorem IsConvSubadditiveOn.indepFun {n : ℕ} {D : ProbDiv n} {S : Set (ProbMeasure n)}
    (hD : IsConvSubadditiveOn D S)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X Z : Ω₁ → EuclidVec n} {Y W : Ω₂ → EuclidVec n}
    (hX : AEMeasurable X P₁) (hZ : AEMeasurable Z P₁)
    (hY : AEMeasurable Y P₂) (hW : AEMeasurable W P₂)
    (hXZ : IndepFun X Z P₁) (hYW : IndepFun Y W P₂)
    (hX_S : (⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hY_S : (⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hZ_S : (⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hW_S : (⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S) :
    D ⟨P₁.map (X + Z), (Measure.isProbabilityMeasure_map_iff (hX.add hZ)).mpr inferInstance⟩
        ⟨P₂.map (Y + W), (Measure.isProbabilityMeasure_map_iff (hY.add hW)).mpr inferInstance⟩ ≤
      D ⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
          ⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ +
        D ⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
          ⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ := by
  rw [← probConv_map_eq_map_add_of_indepFun hX hZ hXZ,
    ← probConv_map_eq_map_add_of_indepFun hY hW hYW]
  exact hD _ hX_S _ hY_S _ hZ_S _ hW_S

/-- Sub-additivity by convex convolutions `√λ X + √(1-λ) Z` for `λ ∈ (0, 1)` on `S`. -/
@[expose] def IsConvexConvSubadditiveOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    Prop :=
  ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ η ∈ S,
    D (probConv (probScale (√lam) μ) (probScale (√(1 - lam)) ρ))
        (probConv (probScale (√lam) ν) (probScale (√(1 - lam)) η)) ≤
      √lam * D μ ν + √(1 - lam) * D ρ η

/-- Sub-additivity by convex convolutions on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsConvexConvSubadditive {n : ℕ} (D : ProbDiv n) : Prop :=
  IsConvexConvSubadditiveOn D Set.univ

/-- Definitional unfolding of `IsConvexConvSubadditiveOn`. -/
theorem isConvexConvSubadditiveOn_def {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsConvexConvSubadditiveOn D S =
      (∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ μ ∈ S, ∀ ν ∈ S, ∀ ρ ∈ S, ∀ η ∈ S,
        D (probConv (probScale (√lam) μ) (probScale (√(1 - lam)) ρ))
            (probConv (probScale (√lam) ν) (probScale (√(1 - lam)) η)) ≤
          √lam * D μ ν + √(1 - lam) * D ρ η) := rfl

/-- Definitional unfolding of `IsConvexConvSubadditive`. -/
theorem isConvexConvSubadditive_def {n : ℕ} (D : ProbDiv n) :
    IsConvexConvSubadditive D = IsConvexConvSubadditiveOn D Set.univ := rfl

private lemma probScale_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (c : ℝ) {U : Ω → EuclidVec n} (hU : AEMeasurable U P) :
    probScale c ⟨P.map U, (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance⟩ =
      ⟨P.map (fun ω ↦ c • U ω),
        (Measure.isProbabilityMeasure_map_iff (hU.const_smul c)).mpr inferInstance⟩ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  calc ((probScale c (⟨P.map U, (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance⟩ :
        ProbMeasure n)) : Measure (EuclidVec n))
      = (P.map U).map (fun x ↦ c • x) := probScale_toMeasure c _
    _ = P.map (fun ω ↦ c • U ω) :=
        AEMeasurable.map_map_of_aemeasurable (continuous_const_smul c).aemeasurable hU

/-- Random-vector form of convex-convolution sub-additivity for independent pairs. -/
theorem IsConvexConvSubadditiveOn.indepFun {n : ℕ} {D : ProbDiv n} {S : Set (ProbMeasure n)}
    (hD : IsConvexConvSubadditiveOn D S) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X Z : Ω₁ → EuclidVec n} {Y W : Ω₂ → EuclidVec n}
    (hX : AEMeasurable X P₁) (hZ : AEMeasurable Z P₁)
    (hY : AEMeasurable Y P₂) (hW : AEMeasurable W P₂)
    (hXZ : IndepFun X Z P₁) (hYW : IndepFun Y W P₂)
    (hX_S : (⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hY_S : (⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hZ_S : (⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S)
    (hW_S : (⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ :
      ProbMeasure n) ∈ S) :
    D ⟨P₁.map (fun ω ↦ √lam • X ω + √(1 - lam) • Z ω),
        (Measure.isProbabilityMeasure_map_iff
          ((hX.const_smul (√lam)).add (hZ.const_smul (√(1 - lam))))).mpr inferInstance⟩
        ⟨P₂.map (fun ω ↦ √lam • Y ω + √(1 - lam) • W ω),
          (Measure.isProbabilityMeasure_map_iff
            ((hY.const_smul (√lam)).add (hW.const_smul (√(1 - lam))))).mpr inferInstance⟩ ≤
      √lam * D ⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
          ⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ +
        √(1 - lam) * D ⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
          ⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ := by
  have h1 : IndepFun (fun ω ↦ √lam • X ω) (fun ω ↦ √(1 - lam) • Z ω) P₁ :=
    hXZ.comp (continuous_const_smul (√lam)).measurable
      (continuous_const_smul (√(1 - lam))).measurable
  have h2 : IndepFun (fun ω ↦ √lam • Y ω) (fun ω ↦ √(1 - lam) • W ω) P₂ :=
    hYW.comp (continuous_const_smul (√lam)).measurable
      (continuous_const_smul (√(1 - lam))).measurable
  have hL :
      (⟨P₁.map (fun ω ↦ √lam • X ω + √(1 - lam) • Z ω),
        (Measure.isProbabilityMeasure_map_iff
          ((hX.const_smul (√lam)).add (hZ.const_smul (√(1 - lam))))).mpr inferInstance⟩ :
        ProbMeasure n) =
        probConv
          (probScale (√lam) ⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩)
          (probScale (√(1 - lam))
            ⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩) := by
    rw [probScale_map_eq (√lam) hX, probScale_map_eq (√(1 - lam)) hZ]
    exact (probConv_map_eq_map_add_of_indepFun
      (hX.const_smul (√lam)) (hZ.const_smul (√(1 - lam))) h1).symm
  have hR :
      (⟨P₂.map (fun ω ↦ √lam • Y ω + √(1 - lam) • W ω),
        (Measure.isProbabilityMeasure_map_iff
          ((hY.const_smul (√lam)).add (hW.const_smul (√(1 - lam))))).mpr inferInstance⟩ :
        ProbMeasure n) =
        probConv
          (probScale (√lam) ⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩)
          (probScale (√(1 - lam))
            ⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩) := by
    rw [probScale_map_eq (√lam) hY, probScale_map_eq (√(1 - lam)) hW]
    exact (probConv_map_eq_map_add_of_indepFun
      (hY.const_smul (√lam)) (hW.const_smul (√(1 - lam))) h2).symm
  rw [hL, hR]
  exact hD lam hlam _ hX_S _ hY_S _ hZ_S _ hW_S

/-- `p`-scale sensitivity on `S ⊆ 𝒫(ℝⁿ)`: `D(c X, c Y) = |c|^p D(X, Y)`. -/
@[expose] def IsScaleSensitiveOn {n : ℕ} (D : ProbDiv n) (p : ℝ) (S : Set (ProbMeasure n)) :
    Prop :=
  ∀ (c : ℝ), ∀ μ ∈ S, ∀ ν ∈ S, D (probScale c μ) (probScale c ν) = |c| ^ p * D μ ν

/-- `p`-scale sensitivity on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsScaleSensitive {n : ℕ} (D : ProbDiv n) (p : ℝ) : Prop :=
  IsScaleSensitiveOn D p Set.univ

/-- Definitional unfolding of `IsScaleSensitiveOn`. -/
theorem isScaleSensitiveOn_def {n : ℕ} (D : ProbDiv n) (p : ℝ) (S : Set (ProbMeasure n)) :
    IsScaleSensitiveOn D p S =
      (∀ (c : ℝ), ∀ μ ∈ S, ∀ ν ∈ S, D (probScale c μ) (probScale c ν) = |c| ^ p * D μ ν) := rfl

/-- Definitional unfolding of `IsScaleSensitive`. -/
theorem isScaleSensitive_def {n : ℕ} (D : ProbDiv n) (p : ℝ) :
    IsScaleSensitive D p = IsScaleSensitiveOn D p Set.univ := rfl

/-- Convolution sub-additivity plus `p`-scale sensitivity (`p ≥ 1`) implies convex-convolution
sub-additivity whenever `S` is closed under positive scaling. -/
theorem isConvexConvSubadditiveOn_of_isConvSubadditiveOn_of_isScaleSensitiveOn {n : ℕ}
    {D : ProbDiv n} {p : ℝ} {S : Set (ProbMeasure n)} (hp : 1 ≤ p)
    (hnn : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D μ ν)
    (hS : ∀ ⦃c : ℝ⦄, 0 < c → ∀ μ ∈ S, probScale c μ ∈ S)
    (hconv : IsConvSubadditiveOn D S) (hscale : IsScaleSensitiveOn D p S) :
    IsConvexConvSubadditiveOn D S := by
  intro lam hlam μ hμ ν hν ρ hρ η hη
  have h1 : 0 < √lam := Real.sqrt_pos.mpr hlam.1
  have h2 : 0 < √(1 - lam) := Real.sqrt_pos.mpr (sub_pos.mpr hlam.2)
  have h1le : √lam ≤ 1 := Real.sqrt_le_one.mpr hlam.2.le
  have h2le : √(1 - lam) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hlam.1])
  calc D (probConv (probScale (√lam) μ) (probScale (√(1 - lam)) ρ))
          (probConv (probScale (√lam) ν) (probScale (√(1 - lam)) η))
      ≤ D (probScale (√lam) μ) (probScale (√lam) ν) +
          D (probScale (√(1 - lam)) ρ) (probScale (√(1 - lam)) η) :=
        hconv _ (hS h1 μ hμ) _ (hS h1 ν hν) _ (hS h2 ρ hρ) _ (hS h2 η hη)
    _ = (√lam) ^ p * D μ ν + (√(1 - lam)) ^ p * D ρ η := by
        rw [hscale (√lam) μ hμ ν hν, hscale (√(1 - lam)) ρ hρ η hη,
          abs_of_pos h1, abs_of_pos h2]
    _ ≤ √lam * D μ ν + √(1 - lam) * D ρ η := by
        have hp1 := rpow_le_rpow_of_exponent_ge h1 h1le hp
        have hp2 := rpow_le_rpow_of_exponent_ge h2 h2le hp
        rw [rpow_one] at hp1 hp2
        gcongr
        · exact hnn μ hμ ν hν
        · exact hnn ρ hρ η hη

/-- Zolotarev ideal divergence on `S`: sub-additive by convolution and `1`-scale sensitive. -/
@[expose] def IsZolotarevIdealOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) : Prop :=
  IsConvSubadditiveOn D S ∧ IsScaleSensitiveOn D 1 S

/-- Zolotarev ideal divergence on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsZolotarevIdeal {n : ℕ} (D : ProbDiv n) : Prop := IsZolotarevIdealOn D Set.univ

/-- Definitional unfolding of `IsZolotarevIdealOn`. -/
theorem isZolotarevIdealOn_def {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsZolotarevIdealOn D S = (IsConvSubadditiveOn D S ∧ IsScaleSensitiveOn D 1 S) := rfl

/-- Characterization of `IsZolotarevIdealOn D S`. -/
@[grind =]
theorem isZolotarevIdealOn_iff {n : ℕ} {D : ProbDiv n} {S : Set (ProbMeasure n)} :
    IsZolotarevIdealOn D S ↔ IsConvSubadditiveOn D S ∧ IsScaleSensitiveOn D 1 S := Iff.rfl

/-- Every nonnegative Zolotarev ideal divergence on a dilation-closed domain `S` is
convex-convolution sub-additive. -/
theorem IsZolotarevIdealOn.isConvexConvSubadditiveOn {n : ℕ} {D : ProbDiv n}
    {S : Set (ProbMeasure n)} (hnn : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ D μ ν)
    (hS : ∀ ⦃c : ℝ⦄, 0 < c → ∀ μ ∈ S, probScale c μ ∈ S) (hZ : IsZolotarevIdealOn D S) :
    IsConvexConvSubadditiveOn D S :=
  isConvexConvSubadditiveOn_of_isConvSubadditiveOn_of_isScaleSensitiveOn le_rfl hnn hS hZ.1 hZ.2

/-- Independent positive diagonal scale invariance `D(Q X, Q' Y) = D(X, Y)` on `S`. -/
@[expose] def IsScaleInvariantOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) : Prop :=
  ∀ ⦃q q' : Fin n → ℝ⦄, IsPosDiag q → IsPosDiag q' →
    ∀ μ ∈ S, ∀ ν ∈ S, D (probDiagScale q μ) (probDiagScale q' ν) = D μ ν

/-- Independent positive diagonal scale invariance on all of `𝒫(ℝⁿ)`. -/
@[expose] def IsScaleInvariant {n : ℕ} (D : ProbDiv n) : Prop := IsScaleInvariantOn D Set.univ

/-- Definitional unfolding of `IsScaleInvariantOn`. -/
theorem isScaleInvariantOn_def {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) :
    IsScaleInvariantOn D S = (∀ ⦃q q' : Fin n → ℝ⦄, IsPosDiag q → IsPosDiag q' →
      ∀ μ ∈ S, ∀ ν ∈ S, D (probDiagScale q μ) (probDiagScale q' ν) = D μ ν) := rfl

/-- Definitional unfolding of `IsScaleInvariant`. -/
theorem isScaleInvariant_def {n : ℕ} (D : ProbDiv n) :
    IsScaleInvariant D = IsScaleInvariantOn D Set.univ := rfl

/-- On any domain `S` closed under a nontrivial positive diagonal scaling of some `μ ∈ S`, a
divergence cannot simultaneously be a metric on `S` and scale invariant on `S`. -/
theorem not_isDivMetricOn_and_isScaleInvariantOn_of_exists {n : ℕ} {D : ProbDiv n}
    {S : Set (ProbMeasure n)}
    (hw : ∃ μ ∈ S, ∃ q : Fin n → ℝ, IsPosDiag q ∧ probDiagScale q μ ∈ S ∧
      probDiagScale q μ ≠ μ) : ¬ (IsDivMetricOn D S ∧ IsScaleInvariantOn D S) := by
  rintro ⟨hM, hI⟩
  rcases hw with ⟨μ, hμ, q, hq, hqμ, hne⟩
  have hzero : D (probDiagScale q μ) μ = 0 := by
    have h1 := hI hq (isPosDiag_const zero_lt_one) μ hμ μ hμ
    rw [probDiagScale_one] at h1
    rw [h1, (hM.eq_zero_iff μ hμ μ hμ).mpr rfl]
  exact hne ((hM.eq_zero_iff (probDiagScale q μ) hqμ μ hμ).mp hzero)

/-- In positive dimension `n ≥ 1`, no metric on all of `𝒫(ℝⁿ)` can be scale invariant. -/
theorem not_isDivMetric_and_isScaleInvariant {n : ℕ} [NeZero n] (D : ProbDiv n) :
    ¬ (IsDivMetric D ∧ IsScaleInvariant D) := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  let μ : ProbMeasure n := probDirac e0
  have hne : probDiagScale (fun _ ↦ 2) μ ≠ μ := by
    intro heq
    have hint := congrArg (fun ρ : ProbMeasure n ↦ ∫ y, y ∂(ρ : Measure (EuclidVec n))) heq
    rw [probDiagScale_const, probScale_toMeasure, probDirac_toMeasure,
      Measure.map_dirac' (continuous_const_smul 2).measurable] at hint
    simp only [integral_dirac] at hint
    have h0 := congrArg (fun v : EuclidVec n ↦ v 0) hint
    simp only [PiLp.smul_apply, smul_eq_mul, e0] at h0
    norm_num at h0
  exact not_isDivMetricOn_and_isScaleInvariantOn_of_exists
    ⟨μ, mem_univ _, fun _ ↦ 2, isPosDiag_const zero_lt_two, mem_univ _, hne⟩

/-- Asymptotic complexity bound `O(N^p)` for `N ≥ 1`. -/
@[expose] def HasPolyComplexity (p : ℝ) (cost : ℕ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ N ≥ 1, cost N ≤ C * (N : ℝ) ^ p

/-- Definitional unfolding of `HasPolyComplexity`. -/
theorem hasPolyComplexity_def (p : ℝ) (cost : ℕ → ℝ) :
    HasPolyComplexity p cost = (∃ C ≥ 0, ∀ N ≥ 1, cost N ≤ C * (N : ℝ) ^ p) := rfl

/-- Characterization of `HasPolyComplexity p cost`. -/
@[grind =]
theorem hasPolyComplexity_iff {p : ℝ} {cost : ℕ → ℝ} :
    HasPolyComplexity p cost ↔ ∃ C ≥ 0, ∀ N ≥ 1, cost N ≤ C * (N : ℝ) ^ p := Iff.rfl

/-- Sum of two `O(N^p)` cost functions is `O(N^p)`. -/
theorem HasPolyComplexity.add {p : ℝ} {f g : ℕ → ℝ}
    (hf : HasPolyComplexity p f) (hg : HasPolyComplexity p g) :
    HasPolyComplexity p (fun N ↦ f N + g N) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun N hN ↦ (add_le_add (hf N hN) (hg N hN)).trans_eq
    (add_mul _ _ _).symm⟩

/-- Monotonicity of `HasPolyComplexity` in the degree `p ≤ q`. -/
theorem HasPolyComplexity.mono {p q : ℝ} {f : ℕ → ℝ} (hpq : p ≤ q)
    (hf : HasPolyComplexity p f) : HasPolyComplexity q f := by
  rcases hf with ⟨C, hC, hf⟩
  exact ⟨C, hC, fun N hN ↦ (hf N hN).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hpq) hC)⟩

/-- Operation-count invariance: `O(N^p) + O(1) = O(N^p)` for `p ≥ 0`. -/
theorem HasPolyComplexity.add_const {p : ℝ} (hp : 0 ≤ p) {f : ℕ → ℝ} (c : ℝ)
    (hf : HasPolyComplexity p f) : HasPolyComplexity p (fun N ↦ f N + c) := by
  refine hf.add ⟨max c 0, le_max_right c 0, fun N hN ↦ ?_⟩
  calc c ≤ max c 0 := le_max_left c 0
    _ = max c 0 * 1 := (mul_one _).symm
    _ ≤ max c 0 * (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left (one_le_rpow (by exact_mod_cast hN) hp) (le_max_right c 0)

/-- Operation-count invariance: `O(N^p) + O(N) = O(N^p)` for `p ≥ 1`. -/
theorem HasPolyComplexity.add_linear {p : ℝ} (hp : 1 ≤ p) {f : ℕ → ℝ} (c : ℝ)
    (hf : HasPolyComplexity p f) : HasPolyComplexity p (fun N ↦ f N + c * N) :=
  hf.add (HasPolyComplexity.mono hp ⟨max c 0, le_max_right c 0, fun N _ ↦ by
    rw [rpow_one]; exact mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg N)⟩)

/-- Unbiased stochastic gradient property on a domain `S ⊆ 𝒫(ℝⁿ)`:
`𝔼_{X⁽¹⁾,…,X⁽ᴺ⁾}[∂_θ D(μ_N, ν_θ)] = ∂_θ D(μ, ν_θ)`. -/
@[expose] def HasUnbiasedGradientOn {n : ℕ} (D : ProbDiv n) (S : Set (ProbMeasure n)) : Prop :=
  ∀ (N : ℕ) [NeZero N] (μ : ProbMeasure n), μ ∈ S →
    ∀ (ν : ℝ → ProbMeasure n) (I : Set ℝ) (θ : ℝ), θ ∈ I → (∀ t ∈ I, ν t ∈ S) →
      (∀ x : Fin N → EuclidVec n, empiricalMeasureN x ∈ S) →
      (∀ x : Fin N → EuclidVec n,
        DifferentiableWithinAt ℝ (fun t ↦ D (empiricalMeasureN x) (ν t)) I θ) →
      DifferentiableWithinAt ℝ (fun t ↦ D μ (ν t)) I θ →
      Integrable (fun x : Fin N → EuclidVec n ↦
        derivWithin (fun t ↦ D (empiricalMeasureN x) (ν t)) I θ)
        (Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) →
      ∫ x : Fin N → EuclidVec n,
          derivWithin (fun t ↦ D (empiricalMeasureN x) (ν t)) I θ
        ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
        derivWithin (fun t ↦ D μ (ν t)) I θ

/-- Unbiased stochastic gradient property on all of `𝒫(ℝⁿ)`. -/
@[expose] def HasUnbiasedGradient {n : ℕ} (D : ProbDiv n) : Prop :=
  HasUnbiasedGradientOn D Set.univ

/-- Definitional unfolding of `HasUnbiasedGradient`. -/
theorem hasUnbiasedGradient_def {n : ℕ} (D : ProbDiv n) :
    HasUnbiasedGradient D = HasUnbiasedGradientOn D Set.univ := rfl

end Desiderata

/-! ### Kinetic divergence bridges (KL, Fisher, chi-squared) and non-vacuity witnesses -/

section KineticBridges

/-- Relative entropy (Kullback–Leibler divergence) `H(μ | ν)` on `𝒫(ℝⁿ)`. -/
def klDivProb {n : ℕ} (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n))

/-- Definitional unfolding of `klDivProb`. -/
theorem klDivProb_def {n : ℕ} (μ ν : ProbMeasure n) :
    klDivProb μ ν =
      InformationTheory.klDiv (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n)) := by rfl

/-- Relative entropy vanishes iff the two probability measures coincide. -/
@[simp, grind =]
theorem klDivProb_eq_zero_iff {n : ℕ} {μ ν : ProbMeasure n} :
    klDivProb μ ν = 0 ↔ μ = ν := by
  rw [klDivProb_def, InformationTheory.klDiv_eq_zero_iff]
  exact ProbabilityMeasure.toMeasure_injective.eq_iff

/-- Under absolute continuity `μ ≪ ν`, `(klDivProb μ ν).toReal` equals `∫ llr μ ν dμ`. -/
theorem klDivProb_eq_integral_llr {n : ℕ} {μ ν : ProbMeasure n}
    (hac : (μ : Measure (EuclidVec n)) ≪ (ν : Measure (EuclidVec n))) :
    (klDivProb μ ν).toReal =
      ∫ x, MeasureTheory.llr (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n)) x
        ∂(μ : Measure (EuclidVec n)) := by
  exact InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)

/-- Relative entropy is invariant under shared positive diagonal scaling. -/
theorem klDivProb_probDiagScale_same {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    (μ ν : ProbMeasure n) :
    klDivProb (probDiagScale q μ) (probDiagScale q ν) = klDivProb μ ν := by
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal q)
  let Dinv := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ (q i)⁻¹)
  have hcomp₁ : Dinv ∘ D = id := by
    ext x i
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (q j)⁻¹)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal q) x)).ofLp i = x.ofLp i
    simp [Matrix.mulVec_diagonal, (hq i).ne']
  rw [klDivProb_def, klDivProb_def]
  refine le_antisymm ?_ ?_
  · rw [probDiagScale_toMeasure, probDiagScale_toMeasure]
    exact InformationTheory.klDiv_map_le (μ := (μ : Measure (EuclidVec n)))
      (ν := (ν : Measure (EuclidVec n))) D.continuous.measurable
  · have hmap (ρ : ProbMeasure n) :
        (probDiagScale q ρ : Measure (EuclidVec n)).map Dinv = (ρ : Measure (EuclidVec n)) := by
      rw [probDiagScale_toMeasure,
        Measure.map_map Dinv.continuous.measurable
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal q)).continuous.measurable]
      change (ρ : Measure (EuclidVec n)).map (Dinv ∘ D) = _
      rw [hcomp₁, Measure.map_id]
    have hle := InformationTheory.klDiv_map_le (μ := (probDiagScale q μ : Measure (EuclidVec n)))
      (ν := (probDiagScale q ν : Measure (EuclidVec n))) Dinv.continuous.measurable
    rw [hmap μ, hmap ν] at hle
    exact hle

/-- Pearson `χ²`-divergence on `𝒫(ℝⁿ)`. -/
def chiSqDivProb {n : ℕ} (μ ν : ProbMeasure n) : ℝ≥0∞ :=
  InformationTheory.chiSqDiv (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n))

/-- Definitional unfolding of `chiSqDivProb`. -/
theorem chiSqDivProb_def {n : ℕ} (μ ν : ProbMeasure n) :
    chiSqDivProb μ ν =
      InformationTheory.chiSqDiv (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n)) := by
  rfl

/-- Pearson `χ²`-divergence vanishes iff the two probability measures coincide. -/
@[simp, grind =]
theorem chiSqDivProb_eq_zero_iff {n : ℕ} {μ ν : ProbMeasure n} :
    chiSqDivProb μ ν = 0 ↔ μ = ν := by
  rw [chiSqDivProb_def, InformationTheory.chiSqDiv_eq_zero_iff]
  exact ProbabilityMeasure.toMeasure_injective.eq_iff

/-- Relative entropy is bounded above by Pearson `χ²`-divergence. -/
theorem klDivProb_le_chiSqDivProb {n : ℕ} (μ ν : ProbMeasure n) :
    klDivProb μ ν ≤ chiSqDivProb μ ν := by
  exact InformationTheory.klDiv_le_chiSqDiv _ _

/-- Logarithmic `χ²` upper bound on relative entropy `H(μ | ν) ≤ log (1 + χ²(μ, ν))`. -/
theorem klDivProb_le_log_one_add_chiSqDivProb {n : ℕ} {μ ν : ProbMeasure n}
    (hχ : chiSqDivProb μ ν ≠ ∞) :
    klDivProb μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDivProb μ ν).toReal)) := by
  exact InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ

/-- Bretagnolle–Huber inequality between total variation distance and relative entropy. -/
theorem tvDist_sq_le_bretagnolleHuber {n : ℕ} {μ ν : ProbMeasure n}
    (hkl : klDivProb μ ν ≠ ∞) :
    MeasureTheory.tvDist (μ : Measure (EuclidVec n)) (ν : Measure (EuclidVec n)) ^ 2 ≤
      4 * (1 - Real.exp (-(klDivProb μ ν).toReal)) := by
  exact InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hkl

/-- Relative entropy `klDivProb` is asymmetric in positive dimension `n ≥ 1`. -/
theorem klDivProb_not_symm {n : ℕ} [NeZero n] :
    ∃ μ ν : ProbMeasure n, klDivProb μ ν ≠ klDivProb ν μ := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  let μ : ProbMeasure n := probDirac 0
  let ν : ProbMeasure n := empiricalMeasureN ![0, e0]
  have hne : e0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclidVec n ↦ v 0) h; simp [e0] at h0
  have hac : (μ : Measure (EuclidVec n)) ≪ (ν : Measure (EuclidVec n)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    by_cases h0 : (0 : EuclidVec n) ∈ s
    · have hpt : (ν : Measure (EuclidVec n)) {0} ≠ 0 := by
        simp [ν, empiricalMeasureN_toMeasure, Fin.sum_univ_two]
      exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr h0) hs0) hpt
    · simp [μ, Measure.dirac_apply' _ hs, h0]
  have hfin : klDivProb μ ν ≠ ∞ := by
    rw [klDivProb_def, InformationTheory.klDiv_ne_top_iff]
    refine ⟨hac, ?_⟩
    dsimp only [μ]
    rw [probDirac_toMeasure]
    exact integrable_dirac eNorm_lt_top
  have hnot_ac : ¬ (ν : Measure (EuclidVec n)) ≪ (μ : Measure (EuclidVec n)) := by
    intro h
    have hμ0 : (μ : Measure (EuclidVec n)) {e0} = 0 := by
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton e0), hne.symm]
    have hν0 := h hμ0
    simp [ν, empiricalMeasureN_toMeasure, Fin.sum_univ_two] at hν0
  exact ⟨μ, ν, fun h ↦ hfin (h.trans (InformationTheory.klDiv_of_not_ac hnot_ac))⟩

/-- Parametric Fisher information `I_P(θ)` along a family `P : ℝ → 𝒫(ℝⁿ)`. -/
def fisherInfoProb {n : ℕ} (P : ℝ → ProbMeasure n) (θ : ℝ) : ℝ≥0∞ :=
  InformationTheory.fisherInfo (fun t ↦ (P t : Measure (EuclidVec n))) θ

/-- Definitional unfolding of `fisherInfoProb`. -/
theorem fisherInfoProb_def {n : ℕ} (P : ℝ → ProbMeasure n) (θ : ℝ) :
    fisherInfoProb P θ =
      InformationTheory.fisherInfo (fun t ↦ (P t : Measure (EuclidVec n))) θ := by rfl

/-- Parametric Fisher information of a constant family vanishes. -/
@[simp]
theorem fisherInfoProb_const {n : ℕ} (μ : ProbMeasure n) (θ : ℝ) :
    fisherInfoProb (fun _ ↦ μ) θ = 0 := by
  exact InformationTheory.fisherInfo_const (μ : Measure (EuclidVec n)) θ

/-- Fisher information vanishes iff `0` is a parametric quadratic-mean score at `θ`. -/
@[simp]
theorem fisherInfoProb_eq_zero_iff {n : ℕ} {P : ℝ → ProbMeasure n} {θ : ℝ} :
    fisherInfoProb P θ = 0 ↔
      InformationTheory.HasScoreAt (fun t ↦ (P t : Measure (EuclidVec n))) θ 0 := by
  exact InformationTheory.fisherInfo_eq_zero_iff

/-- Infinitesimal vanishing of the Hellinger derivative `∂_t H²(P_θ, P_t)|_{t=θ} = 0` under
parametric quadratic-mean score existence. -/
theorem hasDerivAt_sqHellingerDist_of_hasScoreAt {n : ℕ} {P : ℝ → ProbMeasure n} {θ : ℝ}
    {u : Lp ℝ 2 (P θ : Measure (EuclidVec n))}
    (h : InformationTheory.HasScoreAt (fun t ↦ (P t : Measure (EuclidVec n))) θ u) :
    HasDerivAt (fun t ↦ InformationTheory.sqHellingerDist
      (P θ : Measure (EuclidVec n)) (P t : Measure (EuclidVec n))) 0 θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ ↦ t * (t⁻¹ ^ 2 *
      InformationTheory.sqHellingerDist (P θ : Measure (EuclidVec n))
        (P (θ + t) : Measure (EuclidVec n)))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul h.tendsto_sqHellingerDist_div_sq
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [InformationTheory.sqHellingerDist_self, sub_zero, smul_eq_mul]
  field_simp [ht0]

end KineticBridges

/-! ### Non-vacuity and nontriviality witnesses -/

section Witnesses

/-- Canonical standard Gaussian probability measure on `ℝⁿ`. -/
def stdGaussianProb (n : ℕ) : ProbMeasure n :=
  ⟨ProbabilityTheory.stdGaussian (EuclidVec n), inferInstance⟩

/-- Underlying measure of `stdGaussianProb n` is `ProbabilityTheory.stdGaussian (EuclidVec n)`. -/
@[simp]
theorem stdGaussianProb_toMeasure (n : ℕ) :
    (stdGaussianProb n : Measure (EuclidVec n)) =
      ProbabilityTheory.stdGaussian (EuclidVec n) := by
  rfl

/-- The standard Gaussian belongs to the identity-covariance set `ProbIdCov n`. -/
theorem stdGaussianProb_mem_probIdCov (n : ℕ) : stdGaussianProb n ∈ ProbIdCov n := by
  rw [mem_probIdCov_iff, stdGaussianProb_toMeasure,
    ← ProbabilityTheory.multivariateGaussian_zero_one]
  exact ⟨ProbabilityTheory.IsGaussian.memLp_two_id,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one⟩

/-- The standard Gaussian has positive definite covariance matrix. -/
theorem stdGaussianProb_hasPosDefCov (n : ℕ) : HasPosDefCov (stdGaussianProb n) := by
  exact hasPosDefCov_of_mem_probIdCov (stdGaussianProb_mem_probIdCov n)

/-- The standard Gaussian has finite real moments of every positive order `r > 0`. -/
theorem stdGaussianProb_hasRealMoment (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasRealMoment r (stdGaussianProb n) := by
  rw [hasRealMoment_iff_hasFiniteMoment hr, hasFiniteMoment_iff_memLp_id, stdGaussianProb_toMeasure]
  exact ProbabilityTheory.IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top

/-- For `n ≥ 1`, `ProbIdCov n` contains at least two distinct probability measures. -/
theorem exists_distinct_mem_probIdCov (n : ℕ) [NeZero n] :
    ∃ μ ν : ProbMeasure n, μ ∈ ProbIdCov n ∧ ν ∈ ProbIdCov n ∧ μ ≠ ν := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  let μ : ProbMeasure n := stdGaussianProb n
  let ν : ProbMeasure n := ⟨ProbabilityTheory.multivariateGaussian e0 1, inferInstance⟩
  have hν_mem : ν ∈ ProbIdCov n := by
    have hν_to : (ν : Measure (EuclidVec n)) = ProbabilityTheory.multivariateGaussian e0 1 := rfl
    rw [mem_probIdCov_iff, hν_to]
    exact ⟨ProbabilityTheory.IsGaussian.memLp_two_id,
      TauCeti.Probability.covMatrix_multivariateGaussian e0 Matrix.PosSemidef.one⟩
  refine ⟨μ, ν, stdGaussianProb_mem_probIdCov n, hν_mem, fun heq ↦ ?_⟩
  have hm := congrArg (fun ρ : ProbMeasure n ↦ ∫ x, x ∂(ρ : Measure (EuclidVec n))) heq
  dsimp only [μ, ν] at hm
  rw [stdGaussianProb_toMeasure, ProbabilityTheory.integral_id_stdGaussian] at hm
  change 0 = ∫ x, x ∂(ProbabilityTheory.multivariateGaussian e0 1) at hm
  rw [ProbabilityTheory.integral_id_multivariateGaussian] at hm
  have h0 := congrArg (fun v : EuclidVec n ↦ v 0) hm.symm
  simp [e0] at h0

/-- Covariance matrix of a diagonally scaled standard Gaussian equals `diag(i ↦ (q i)^2)`. -/
theorem covMatrix_probDiagScale_stdGaussianProb {n : ℕ} (q : Fin n → ℝ) :
    TauCeti.covMatrix (probDiagScale q (stdGaussianProb n) : Measure (EuclidVec n)) =
      Matrix.diagonal (fun i ↦ q i ^ 2) := by
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal q)
  have hmem : MemLp id 2 ((stdGaussian (EuclidVec n)).map D) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id D.continuous.aemeasurable]
    exact D.comp_memLp' ProbabilityTheory.IsGaussian.memLp_two_id
  have hDadj : D.adjoint = D := by simp [D, Matrix.adjoint_toEuclideanCLM]
  have hbilin (x y : EuclidVec n) :
      ⟪x, (TauCeti.covMatrix ((stdGaussian (EuclidVec n)).map D)).toEuclideanLin y⟫ =
        ⟪x, (Matrix.diagonal (fun i ↦ q i ^ 2)).toEuclideanLin y⟫ := by
    rw [← TauCeti.covarianceBilin_eq_covMatrix _ hmem,
      ProbabilityTheory.covarianceBilin_map ProbabilityTheory.IsGaussian.memLp_two_id D,
      ProbabilityTheory.covarianceBilin_stdGaussian, innerSL_apply_apply, hDadj]
    simp only [D, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [probDiagScale_toMeasure, stdGaussianProb_toMeasure]
  exact Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ hbilin x y)

/-- Scaling `stdGaussianProb n` (`n ≥ 1`) by `2` yields a distinct probability measure. -/
theorem probDiagScale_nontrivial {n : ℕ} [NeZero n] :
    probDiagScale (fun _ ↦ 2) (stdGaussianProb n) ≠ stdGaussianProb n := by
  intro heq
  have hcov := congrArg (fun ρ : ProbMeasure n ↦ TauCeti.covMatrix (ρ : Measure (EuclidVec n))) heq
  rw [covMatrix_probDiagScale_stdGaussianProb, (stdGaussianProb_mem_probIdCov n).2] at hcov
  have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M 0 0) hcov
  norm_num at h0

/-- A concrete symmetric, nonnegative bounded-kernel divergence satisfying `HasUnbiasedGradient`. -/
def boundedTestSqDiv {n : ℕ} (μ ν : ProbMeasure n) : ℝ :=
  ((∫ x, (1 + ‖x‖ ^ 2)⁻¹ ∂(μ : Measure (EuclidVec n))) -
    (∫ y, (1 + ‖y‖ ^ 2)⁻¹ ∂(ν : Measure (EuclidVec n)))) ^ 2

/-- Definitional unfolding of `boundedTestSqDiv`. -/
theorem boundedTestSqDiv_def {n : ℕ} (μ ν : ProbMeasure n) :
    boundedTestSqDiv μ ν =
      ((∫ x, (1 + ‖x‖ ^ 2)⁻¹ ∂(μ : Measure (EuclidVec n))) -
        (∫ y, (1 + ‖y‖ ^ 2)⁻¹ ∂(ν : Measure (EuclidVec n)))) ^ 2 := by rfl

/-- `boundedTestSqDiv` satisfies the unbiased stochastic gradient property on `𝒫(ℝⁿ)`. -/
theorem boundedTestSqDiv_hasUnbiasedGradient (n : ℕ) :
    HasUnbiasedGradient (boundedTestSqDiv (n := n)) := by
  let φ : EuclidVec n → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖))
  have hφ_bd : ∀ x : EuclidVec n, ‖φ x‖ ≤ 1 := fun x ↦ by
    have hpos : 0 < 1 + ‖x‖ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
  have hφ_int (ρ : ProbMeasure n) : Integrable φ (ρ : Measure (EuclidVec n)) :=
    .of_bound hφ_cont.aestronglyMeasurable 1 (.of_forall hφ_bd)
  intro N _ μ _ ν I θ _ _ _ hx_diff _ _
  let m : ℝ → ℝ := fun t ↦ ∫ y, φ y ∂(ν t : Measure (EuclidVec n))
  let M : ℝ := ∫ x, φ x ∂(μ : Measure (EuclidVec n))
  let M_emp : (Fin N → EuclidVec n) → ℝ :=
    fun x ↦ ∫ y, φ y ∂(empiricalMeasureN x : Measure (EuclidVec n))
  have hm_diff : DifferentiableWithinAt ℝ m I θ := by
    by_cases hn : n = 0
    · subst hn
      have hconst : ∀ t : ℝ, m t = 1 := fun t ↦ by
        simp [m, φ, show ∀ y : EuclidVec 0, y = 0 from fun y ↦ Subsingleton.elim y 0]
      exact (differentiableWithinAt_const (1 : ℝ)).congr (fun t _ ↦ hconst t) (hconst θ)
    · have : NeZero n := ⟨hn⟩
      let e0 : EuclidVec n := EuclideanSpace.single 0 1
      let x₀ : Fin N → EuclidVec n := fun _ ↦ 0
      let x₁ : Fin N → EuclidVec n := fun _ ↦ e0
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hM0 : M_emp x₀ = 1 := by
        dsimp [M_emp]
        rw [integral_empiricalMeasureN _ hφ_cont.stronglyMeasurable]
        simp [φ, x₀, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne N))]
      have hM1 : M_emp x₁ = 2⁻¹ := by
        dsimp [M_emp]
        rw [integral_empiricalMeasureN _ hφ_cont.stronglyMeasurable]
        simp only [φ, x₁, he0, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          smul_eq_mul]
        norm_num
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne N)), one_mul]
      have hsub := (hx_diff x₀).sub (hx_diff x₁)
      have hlin : (fun t ↦ (M_emp x₀ - m t) ^ 2 - (M_emp x₁ - m t) ^ 2) =
          fun t ↦ (3 / 4 : ℝ) - m t := by ext t; rw [hM0, hM1]; ring
      change DifferentiableWithinAt ℝ (fun t ↦ (M_emp x₀ - m t) ^ 2 - (M_emp x₁ - m t) ^ 2)
        I θ at hsub
      rw [hlin] at hsub
      exact ((differentiableWithinAt_const (3 / 4 : ℝ)).sub hsub).congr
        (fun t _ ↦ by simp) (by simp)
  have hderiv_sq (c : ℝ) :
      derivWithin (fun t ↦ (c - m t) ^ 2) I θ = -2 * (c - m θ) * derivWithin m I θ := by
    by_cases hu : UniqueDiffWithinAt ℝ I θ
    · have hd := ((hasDerivWithinAt_const θ I c).fun_sub hm_diff.hasDerivWithinAt).fun_pow 2
      rw [hd.derivWithin hu]; simp
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
  change ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ (M_emp x - m t) ^ 2) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
    derivWithin (fun t ↦ (M - m t) ^ 2) I θ
  simp_rw [hderiv_sq]
  let Ppi := Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))
  have hMemp_eq : M_emp = fun x : Fin N → EuclidVec n ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (x i) :=
    funext fun x ↦ by simpa [M_emp, smul_eq_mul] using
      integral_empiricalMeasureN x hφ_cont.stronglyMeasurable
  have hint_coord (i : Fin N) : Integrable (fun x : Fin N → EuclidVec n ↦ φ (x i)) Ppi :=
    integrable_comp_eval (hφ_int μ)
  have hMemp_int : Integrable M_emp Ppi := by
    rw [hMemp_eq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _
  have hMemp_mean : ∫ x, M_emp x ∂Ppi = M := by
    rw [hMemp_eq, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    have hcoord (i : Fin N) : ∫ x : Fin N → EuclidVec n, φ (x i) ∂Ppi = M :=
      integral_comp_eval hφ_cont.aestronglyMeasurable
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne N)), one_mul]
  have hrew : (fun x : Fin N → EuclidVec n ↦ -2 * (M_emp x - m θ) * derivWithin m I θ) =
      fun x ↦ (-2 * derivWithin m I θ) * (M_emp x - m θ) := funext fun x ↦ by ring
  rw [hrew, integral_const_mul, integral_sub hMemp_int (integrable_const (m θ)),
    hMemp_mean, integral_const, probReal_univ, one_smul]
  ring

end Witnesses

end Papers.arxiv_2507_11387
