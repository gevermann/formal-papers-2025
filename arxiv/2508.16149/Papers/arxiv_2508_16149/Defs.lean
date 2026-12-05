module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2508_16149.LossCalculus
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Population and Sample M-Estimator Objectives, Curvature Supremum, and Support Assumptions

Formalizes in Lean with standard axioms the sectional curvature supremum `Δ`, curvature-dependent
support radii `r₀`, population and sample M-estimator objectives and minimizer sets (Definition 1),
integrability and ball-support assumptions `(A1)` and `(A2)`, geodesic support degeneracy, and
empirical-to-population bridge lemmas over `TauCeti.Probability.empiricalFiniteMeasure` from
Jongmin Lee and Sungkyu Jung, *General M-estimators of location on Riemannian manifolds: existence
and uniqueness* (`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.IsSectionalCurvatureLe`,
  `Papers.arxiv_2508_16149.sectionalCurvatureSet`,
  `Papers.arxiv_2508_16149.sectionalCurvatureSup`,
  `Papers.arxiv_2508_16149.supportRadiusC2OfBound`,
  `Papers.arxiv_2508_16149.supportRadiusC3OfBound`,
  `Papers.arxiv_2508_16149.supportRadiusC2`,
  `Papers.arxiv_2508_16149.supportRadiusC3`:
  upper sectional curvature bounds, curvature supremum `Δ`, and support radii `r₀`.
- `Papers.arxiv_2508_16149.populationObjective`,
  `Papers.arxiv_2508_16149.populationMEstimatorSet`,
  `Papers.arxiv_2508_16149.sampleObjective`,
  `Papers.arxiv_2508_16149.sampleMEstimatorSet`:
  population and sample M-estimator objectives and minimizer sets.
- `Papers.arxiv_2508_16149.IsIntegrableLoss`,
  `Papers.arxiv_2508_16149.IsSupportedInBall`,
  `Papers.arxiv_2508_16149.IsSupportedOnGeodesic`:
  assumptions `(A1)` and `(A2)`, geodesic support degeneracy, and empirical-measure bridges using
  `TauCeti.Probability.empiricalFiniteMeasure`.

## Source correspondence

Corresponds to `main.tex`:
- Definition 1 (`F`, `E`, `F_n`, `E_n`): `populationObjective`, `populationMEstimatorSet`,
  `sampleObjective`, `sampleMEstimatorSet`.
- Section 2 (`Δ`, `ℙ_n`): `sectionalCurvatureSup`, `TauCeti.Probability.empiricalFiniteMeasure`.
- Section 3, Assumptions `(A1)`, `(A2)` and `\label{eq:r_0}`: `IsIntegrableLoss`,
  `IsSupportedInBall`, `supportRadiusC2`, `supportRadiusC3`, `IsSupportedOnGeodesic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti.Manifold
  TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

/-! ### 1. Sectional Curvature Supremum and Support Radii -/

section CurvatureAndRadii

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- Global upper sectional curvature bound `K ≤ Δ` across all linearly independent tangent
two-planes of a Riemannian manifold `M`. -/
@[expose] def IsSectionalCurvatureLe (Δ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v ≤ Δ

/-- Definitional formula for `IsSectionalCurvatureLe`. -/
theorem isSectionalCurvatureLe_def (Δ : ℝ) :
    IsSectionalCurvatureLe I M Δ =
      (∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ Δ) :=
  rfl

/-- Pointwise characterization of `IsSectionalCurvatureLe`. -/
theorem isSectionalCurvatureLe_iff (Δ : ℝ) :
    IsSectionalCurvatureLe I M Δ ↔
      ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ Δ :=
  Iff.rfl

/-- Equivalent numerator-form bound for `IsSectionalCurvatureLe` without linear-independence
side conditions, ready for Hessian comparison arguments. -/
theorem IsSectionalCurvatureLe.inner_curvatureTensor_le {Δ : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u ≤
      Δ * (Matrix.gram ℝ ![u, v]).det :=
  ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) x v Δ).mp (fun w hw ↦ hΔ x w v hw) u

variable (I M) in
/-- The set of all sectional curvatures attained on linearly independent tangent two-planes of
`M`. -/
@[expose] def sectionalCurvatureSet : Set ℝ :=
  {K | ∃ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] ∧
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v = K}

/-- Definitional formula for `sectionalCurvatureSet`. -/
theorem sectionalCurvatureSet_def :
    sectionalCurvatureSet I M =
      {K | ∃ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v = K} :=
  rfl

/-- Membership characterization for `sectionalCurvatureSet`. -/
@[simp, grind =]
theorem mem_sectionalCurvatureSet_iff {K : ℝ} :
    K ∈ sectionalCurvatureSet I M ↔
      ∃ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v = K :=
  Iff.rfl

variable (I M) in
/-- The least upper bound `Δ ∈ [-∞, ∞]` of the sectional curvatures of `M`, valued in `EReal`. -/
@[expose] def sectionalCurvatureSup : EReal :=
  sSup ((↑) '' sectionalCurvatureSet I M)

/-- Definitional formula for `sectionalCurvatureSup`. -/
theorem sectionalCurvatureSup_def :
    sectionalCurvatureSup I M = sSup ((↑) '' sectionalCurvatureSet I M) :=
  rfl

/-- The supremum `sectionalCurvatureSup I M` is bounded above by `(Δ : EReal)` if and only if
`IsSectionalCurvatureLe I M Δ` holds. -/
@[simp]
theorem sectionalCurvatureSup_le_coe_iff (Δ : ℝ) :
    sectionalCurvatureSup I M ≤ (Δ : EReal) ↔ IsSectionalCurvatureLe I M Δ := by
  rw [sectionalCurvatureSup_def, sSup_le_iff]
  constructor
  · intro h x u v huv
    exact EReal.coe_le_coe_iff.mp (h _ ⟨_, ⟨x, u, v, huv, rfl⟩, rfl⟩)
  · rintro h _ ⟨K, ⟨x, u, v, huv, rfl⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h x u v huv)

/-- Any real upper sectional curvature bound implies `sectionalCurvatureSup I M < ⊤`. -/
theorem IsSectionalCurvatureLe.sectionalCurvatureSup_lt_top {Δ : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) : sectionalCurvatureSup I M < ⊤ :=
  ((sectionalCurvatureSup_le_coe_iff Δ).mpr hΔ).trans_lt (EReal.coe_lt_top Δ)

/-- Whenever `sectionalCurvatureSup I M < ⊤`, its real projection
`(sectionalCurvatureSup I M).toReal` is an upper sectional curvature bound for `M` (including the
vacuous `⊥` case when `dim M ≤ 1`). -/
theorem isSectionalCurvatureLe_toReal_sectionalCurvatureSup
    (hΔ : sectionalCurvatureSup I M < ⊤) :
    IsSectionalCurvatureLe I M (sectionalCurvatureSup I M).toReal := by
  by_cases hbot : sectionalCurvatureSup I M = ⊥
  · intro x u v huv
    have hle : ((leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v : EReal) ≤ sectionalCurvatureSup I M :=
      le_sSup ⟨_, ⟨x, u, v, huv, rfl⟩, rfl⟩
    rw [hbot] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  · rw [← sectionalCurvatureSup_le_coe_iff, EReal.coe_toReal hΔ.ne hbot]

variable (I M) in
/-- Support radius `(1 / 2) * min (π / (2 √Δ)) (injectivityRadius I M)` associated with a real
sectional curvature upper bound `Δ` under `IsLossC2`, using `⊤` when `Δ ≤ 0`. -/
@[expose] def supportRadiusC2OfBound (Δ : ℝ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) *
    min (if 0 < Δ then ENNReal.ofReal (Real.pi / (2 * √Δ)) else ⊤) (injectivityRadius I M)

/-- Definitional formula for `supportRadiusC2OfBound`. -/
theorem supportRadiusC2OfBound_def (Δ : ℝ) :
    supportRadiusC2OfBound I M Δ =
      (2⁻¹ : ℝ≥0∞) *
        min (if 0 < Δ then ENNReal.ofReal (Real.pi / (2 * √Δ)) else ⊤) (injectivityRadius I M) :=
  rfl

variable (I M) in
/-- Support radius `(1 / 2) * min (π / √Δ) (injectivityRadius I M)` associated with a real
sectional curvature upper bound `Δ` under `IsLossC3`, using `⊤` when `Δ ≤ 0`. -/
@[expose] def supportRadiusC3OfBound (Δ : ℝ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) *
    min (if 0 < Δ then ENNReal.ofReal (Real.pi / √Δ) else ⊤) (injectivityRadius I M)

/-- Definitional formula for `supportRadiusC3OfBound`. -/
theorem supportRadiusC3OfBound_def (Δ : ℝ) :
    supportRadiusC3OfBound I M Δ =
      (2⁻¹ : ℝ≥0∞) *
        min (if 0 < Δ then ENNReal.ofReal (Real.pi / √Δ) else ⊤) (injectivityRadius I M) :=
  rfl

variable (I M) in
/-- Canonical support radius `r₀` under `IsLossC2` defined from `sectionalCurvatureSup I M`
(and set to `0` if sectional curvature is unbounded above). -/
@[expose] def supportRadiusC2 : ℝ≥0∞ :=
  if sectionalCurvatureSup I M = ⊤ then 0
  else supportRadiusC2OfBound I M (sectionalCurvatureSup I M).toReal

/-- Definitional formula for `supportRadiusC2`. -/
theorem supportRadiusC2_def :
    supportRadiusC2 I M =
      if sectionalCurvatureSup I M = ⊤ then 0
      else supportRadiusC2OfBound I M (sectionalCurvatureSup I M).toReal :=
  rfl

variable (I M) in
/-- Canonical support radius `r₀` under `IsLossC3` defined from `sectionalCurvatureSup I M`
(and set to `0` if sectional curvature is unbounded above). -/
@[expose] def supportRadiusC3 : ℝ≥0∞ :=
  if sectionalCurvatureSup I M = ⊤ then 0
  else supportRadiusC3OfBound I M (sectionalCurvatureSup I M).toReal

/-- Definitional formula for `supportRadiusC3`. -/
theorem supportRadiusC3_def :
    supportRadiusC3 I M =
      if sectionalCurvatureSup I M = ⊤ then 0
      else supportRadiusC3OfBound I M (sectionalCurvatureSup I M).toReal :=
  rfl

/-- For any curvature parameter `Δ`, the `(C2)` support radius does not exceed the `(C3)` support
radius. -/
theorem supportRadiusC2OfBound_le_supportRadiusC3OfBound (Δ : ℝ) :
    supportRadiusC2OfBound I M Δ ≤ supportRadiusC3OfBound I M Δ := by
  rw [supportRadiusC2OfBound_def, supportRadiusC3OfBound_def]
  gcongr
  split_ifs with hΔ
  · refine ENNReal.ofReal_le_ofReal ?_
    have hs : 0 < √Δ := Real.sqrt_pos.mpr hΔ
    exact div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith)
  · exact le_rfl

/-- The canonical `(C2)` support radius does not exceed the canonical `(C3)` support radius. -/
theorem supportRadiusC2_le_supportRadiusC3 :
    supportRadiusC2 I M ≤ supportRadiusC3 I M := by
  rw [supportRadiusC2_def, supportRadiusC3_def]
  split_ifs
  · exact le_rfl
  · exact supportRadiusC2OfBound_le_supportRadiusC3OfBound _

/-- `supportRadiusC2OfBound I M` is antitone in the upper curvature parameter `Δ`. -/
theorem supportRadiusC2OfBound_anti {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    supportRadiusC2OfBound I M Δ₂ ≤ supportRadiusC2OfBound I M Δ₁ := by
  rw [supportRadiusC2OfBound_def, supportRadiusC2OfBound_def]
  gcongr
  by_cases h₂ : 0 < Δ₂
  · simp only [h₂, ↓reduceIte]
    by_cases h₁ : 0 < Δ₁
    · simp only [h₁, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs₁ : 0 < 2 * √Δ₁ := mul_pos zero_lt_two (Real.sqrt_pos.mpr h₁)
      have hs : 2 * √Δ₁ ≤ 2 * √Δ₂ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔ) zero_le_two
      exact div_le_div_of_nonneg_left Real.pi_pos.le hs₁ hs
    · simp only [h₁, ↓reduceIte, le_top]
  · have h₁ : ¬ 0 < Δ₁ := fun h ↦ h₂ (h.trans_le hΔ)
    simp only [h₂, h₁, ↓reduceIte, le_rfl]

/-- `supportRadiusC3OfBound I M` is antitone in the upper curvature parameter `Δ`. -/
theorem supportRadiusC3OfBound_anti {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    supportRadiusC3OfBound I M Δ₂ ≤ supportRadiusC3OfBound I M Δ₁ := by
  rw [supportRadiusC3OfBound_def, supportRadiusC3OfBound_def]
  gcongr
  by_cases h₂ : 0 < Δ₂
  · simp only [h₂, ↓reduceIte]
    by_cases h₁ : 0 < Δ₁
    · simp only [h₁, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr h₁) (Real.sqrt_le_sqrt hΔ)
    · simp only [h₁, ↓reduceIte, le_top]
  · have h₁ : ¬ 0 < Δ₁ := fun h ↦ h₂ (h.trans_le hΔ)
    simp only [h₂, h₁, ↓reduceIte, le_rfl]

/-- For any upper curvature bound `IsSectionalCurvatureLe I M Δ`, `supportRadiusC2OfBound I M Δ`
is at most `supportRadiusC2 I M`. -/
theorem IsSectionalCurvatureLe.supportRadiusC2OfBound_le {Δ : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) :
    supportRadiusC2OfBound I M Δ ≤ supportRadiusC2 I M := by
  have hlt := hΔ.sectionalCurvatureSup_lt_top
  simp only [supportRadiusC2_def, hlt.ne, ↓reduceIte]
  by_cases hbot : sectionalCurvatureSup I M = ⊥
  · rw [hbot, EReal.toReal_bot]
    by_cases hpos : 0 < Δ
    · exact supportRadiusC2OfBound_anti hpos.le
    · simp only [supportRadiusC2OfBound_def, hpos, lt_irrefl, ↓reduceIte, le_rfl]
  · refine supportRadiusC2OfBound_anti ?_
    exact EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal hlt.ne hbot]
      exact (sectionalCurvatureSup_le_coe_iff Δ).mpr hΔ)

/-- For any upper curvature bound `IsSectionalCurvatureLe I M Δ`, `supportRadiusC3OfBound I M Δ`
is at most `supportRadiusC3 I M`. -/
theorem IsSectionalCurvatureLe.supportRadiusC3OfBound_le {Δ : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) :
    supportRadiusC3OfBound I M Δ ≤ supportRadiusC3 I M := by
  have hlt := hΔ.sectionalCurvatureSup_lt_top
  simp only [supportRadiusC3_def, hlt.ne, ↓reduceIte]
  by_cases hbot : sectionalCurvatureSup I M = ⊥
  · rw [hbot, EReal.toReal_bot]
    by_cases hpos : 0 < Δ
    · exact supportRadiusC3OfBound_anti hpos.le
    · simp only [supportRadiusC3OfBound_def, hpos, lt_irrefl, ↓reduceIte, le_rfl]
  · refine supportRadiusC3OfBound_anti ?_
    exact EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal hlt.ne hbot]
      exact (sectionalCurvatureSup_le_coe_iff Δ).mpr hΔ)

end CurvatureAndRadii

/-! ### 2. Population and Sample Objectives, Estimator Sets, and Support Assumptions -/

section EmpiricalMeasure

/-- On a `T₁` topological space with measurable open sets, the support of the canonical empirical
measure `(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)` is `Set.range x`. -/
theorem support_empiricalFiniteMeasure {M κ : Type*} [TopologicalSpace M] [T1Space M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [Fintype κ] (x : κ → M) :
    (empiricalFiniteMeasure x : Measure M).support = Set.range x := by
  ext y
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hy
    by_contra hy_not
    have hclosed : IsClosed (Set.range x) := (Set.finite_range x).isClosed
    have hopen : IsOpen (Set.range x)ᶜ := hclosed.isOpen_compl
    have hpos := hy (Set.range x)ᶜ (hopen.mem_nhds hy_not)
    have hzero : (empiricalFiniteMeasure x : Measure M) (Set.range x)ᶜ = 0 := by
      rw [empiricalFiniteMeasure_apply hopen.measurableSet]
      have hsum : ∑ i : κ, ((Set.range x)ᶜ : Set M).indicator 1 (x i) = (0 : ℝ≥0∞) :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp) _
      rw [hsum, mul_zero]
    exact hpos.ne' hzero
  · rintro ⟨i, rfl⟩ U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [empiricalFiniteMeasure_apply hVopen.measurableSet]
    have hpos_card : 0 < ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    refine ENNReal.mul_pos hpos_card.ne' ?_
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)))
    simp [hxV]

end EmpiricalMeasure

section MetricObjectives

variable {M : Type*} [MetricSpace M]

/-- The population M-estimator objective `F(m) = ∫⁻ x, ENNReal.ofReal (ρ (dist x m)) ∂μ` valued in
`[0, ∞]`. -/
@[expose] def populationObjective [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) (m : M) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ (dist x m)) ∂μ

/-- Definitional formula for `populationObjective`. -/
theorem populationObjective_def [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) (m : M) :
    populationObjective ρ μ m = ∫⁻ x, ENNReal.ofReal (ρ (dist x m)) ∂μ :=
  rfl

/-- The population M-estimator set `E = argmin_{m ∈ M} F(m)`. -/
@[expose] def populationMEstimatorSet [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) : Set M :=
  {m : M | ∀ m' : M, populationObjective ρ μ m ≤ populationObjective ρ μ m'}

/-- Definitional formula for `populationMEstimatorSet`. -/
theorem populationMEstimatorSet_def [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) :
    populationMEstimatorSet ρ μ =
      {m : M | ∀ m' : M, populationObjective ρ μ m ≤ populationObjective ρ μ m'} :=
  rfl

/-- Membership characterization for `populationMEstimatorSet`. -/
@[simp, grind =]
theorem mem_populationMEstimatorSet_iff [MeasurableSpace M] {ρ : ℝ → ℝ} {μ : Measure M} {m : M} :
    m ∈ populationMEstimatorSet ρ μ ↔
      ∀ m' : M, populationObjective ρ μ m ≤ populationObjective ρ μ m' :=
  Iff.rfl

/-- Integrability assumption `(A1)` on the population objective: `F(m) < ∞` for every `m ∈ M`. -/
@[expose] def IsIntegrableLoss [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) : Prop :=
  ∀ m : M, populationObjective ρ μ m < ⊤

/-- Definitional formula for `IsIntegrableLoss`. -/
theorem isIntegrableLoss_def [MeasurableSpace M] (ρ : ℝ → ℝ) (μ : Measure M) :
    IsIntegrableLoss ρ μ = (∀ m : M, populationObjective ρ μ m < ⊤) :=
  rfl

/-- Pointwise characterization of `IsIntegrableLoss`. -/
theorem isIntegrableLoss_iff [MeasurableSpace M] {ρ : ℝ → ℝ} {μ : Measure M} :
    IsIntegrableLoss ρ μ ↔ ∀ m : M, populationObjective ρ μ m < ⊤ :=
  Iff.rfl

/-- Under `IsLossC1` and `IsIntegrableLoss`, `x ↦ ρ (dist x m)` is Bochner integrable with respect
to `μ` for every `m ∈ M`. -/
theorem IsIntegrableLoss.integrable [MeasurableSpace M] [OpensMeasurableSpace M] {ρ : ℝ → ℝ}
    {μ : Measure M} (hA1 : IsIntegrableLoss ρ μ) (hC1 : IsLossC1 ρ) (m : M) :
    Integrable (fun x ↦ ρ (dist x m)) μ := by
  have hcont : Continuous (fun x : M ↦ ρ (dist x m)) :=
    hC1.continuousOn.comp_continuous (continuous_id.dist continuous_const) fun _ ↦ dist_nonneg
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ x, ‖ρ (dist x m)‖ₑ ∂μ = populationObjective ρ μ m := by
    refine lintegral_congr fun x ↦ ?_
    exact Real.eNorm_eq_ofReal (hC1.nonneg dist_nonneg)
  rw [hasFiniteIntegral_def, hfin]
  exact hA1 m

/-- Under `IsLossC1` and `IsIntegrableLoss`, `populationObjective ρ μ m` agrees with
`ENNReal.ofReal` of the Bochner integral `∫ x, ρ (dist x m) ∂μ`. -/
theorem populationObjective_eq_ofReal_integral [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} {μ : Measure M} (hC1 : IsLossC1 ρ) (hA1 : IsIntegrableLoss ρ μ) (m : M) :
    populationObjective ρ μ m = ENNReal.ofReal (∫ x, ρ (dist x m) ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (hA1.integrable hC1 m)
    (ae_of_all μ fun _ ↦ hC1.nonneg dist_nonneg)).symm

/-- Under `IsLossC1` and `IsIntegrableLoss`, comparing `populationObjective` values is equivalent
to comparing real Bochner integrals `∫ x, ρ (dist x m) ∂μ`. -/
theorem populationObjective_le_iff_integral_le [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} {μ : Measure M} (hC1 : IsLossC1 ρ) (hA1 : IsIntegrableLoss ρ μ) (m m' : M) :
    populationObjective ρ μ m ≤ populationObjective ρ μ m' ↔
      ∫ x, ρ (dist x m) ∂μ ≤ ∫ x, ρ (dist x m') ∂μ := by
  rw [populationObjective_eq_ofReal_integral hC1 hA1 m,
    populationObjective_eq_ofReal_integral hC1 hA1 m']
  exact ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ hC1.nonneg dist_nonneg)

/-- Under `IsLossC1` and `IsIntegrableLoss`, `m` belongs to `populationMEstimatorSet ρ μ` if and
only if it minimizes the Bochner integral `m' ↦ ∫ x, ρ (dist x m') ∂μ`. -/
theorem mem_populationMEstimatorSet_iff_integral_le [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} {μ : Measure M} (hC1 : IsLossC1 ρ) (hA1 : IsIntegrableLoss ρ μ) {m : M} :
    m ∈ populationMEstimatorSet ρ μ ↔
      ∀ m' : M, ∫ x, ρ (dist x m) ∂μ ≤ ∫ x, ρ (dist x m') ∂μ := by
  simp_rw [mem_populationMEstimatorSet_iff, populationObjective_le_iff_integral_le hC1 hA1]

/-- The sample M-estimator objective `F_n(m) = n⁻¹ * ∑_{i=1}^n ρ(d(x_i, m))` for a finite
sample `x : Fin n → M`. -/
@[expose] def sampleObjective {n : ℕ} (ρ : ℝ → ℝ) (x : Fin n → M) (m : M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (dist (x i) m)

/-- Definitional formula for `sampleObjective`. -/
theorem sampleObjective_def {n : ℕ} (ρ : ℝ → ℝ) (x : Fin n → M) (m : M) :
    sampleObjective ρ x m = (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (dist (x i) m) :=
  rfl

/-- The sample M-estimator set `E_n = argmin_{m ∈ M} F_n(m)` for a finite sample `x : Fin n → M`.
-/
@[expose] def sampleMEstimatorSet {n : ℕ} (ρ : ℝ → ℝ) (x : Fin n → M) : Set M :=
  {m : M | ∀ m' : M, sampleObjective ρ x m ≤ sampleObjective ρ x m'}

/-- Definitional formula for `sampleMEstimatorSet`. -/
theorem sampleMEstimatorSet_def {n : ℕ} (ρ : ℝ → ℝ) (x : Fin n → M) :
    sampleMEstimatorSet ρ x = {m : M | ∀ m' : M, sampleObjective ρ x m ≤ sampleObjective ρ x m'} :=
  rfl

/-- Membership characterization for `sampleMEstimatorSet`. -/
@[simp, grind =]
theorem mem_sampleMEstimatorSet_iff {n : ℕ} {ρ : ℝ → ℝ} {x : Fin n → M} {m : M} :
    m ∈ sampleMEstimatorSet ρ x ↔ ∀ m' : M, sampleObjective ρ x m ≤ sampleObjective ρ x m' :=
  Iff.rfl

/-- Under `IsLossC1`, the population objective with respect to
`(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)` equals
`ENNReal.ofReal (sampleObjective ρ x m)`. -/
theorem populationObjective_empiricalFiniteMeasure [MeasurableSpace M] [OpensMeasurableSpace M]
    {n : ℕ} [NeZero n] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (x : Fin n → M) (m : M) :
    populationObjective ρ (empiricalFiniteMeasure x : Measure M) m =
      ENNReal.ofReal (sampleObjective ρ x m) := by
  have hcont : Continuous (fun y : M ↦ ρ (dist y m)) :=
    hC1.continuousOn.comp_continuous (continuous_id.dist continuous_const) fun _ ↦ dist_nonneg
  have hmeas : Measurable (fun y : M ↦ ENNReal.ofReal (ρ (dist y m))) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  rw [populationObjective_def, lintegral_empiricalFiniteMeasure hmeas, Fintype.card_fin]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [sampleObjective_def, ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hC1.nonneg dist_nonneg]

/-- Under `IsLossC1`, `(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)` satisfies
`IsIntegrableLoss`. -/
theorem isIntegrableLoss_empiricalFiniteMeasure [MeasurableSpace M] [OpensMeasurableSpace M]
    {n : ℕ} [NeZero n] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (x : Fin n → M) :
    IsIntegrableLoss ρ (empiricalFiniteMeasure x : Measure M) := fun m ↦ by
  rw [populationObjective_empiricalFiniteMeasure hC1 x m]
  exact ENNReal.ofReal_lt_top

/-- Under `IsLossC1`, the sample M-estimator set `sampleMEstimatorSet ρ x` coincides with the
population M-estimator set for `(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)`. -/
theorem sampleMEstimatorSet_eq_populationMEstimatorSet [MeasurableSpace M]
    [OpensMeasurableSpace M] {n : ℕ} [NeZero n] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (x : Fin n → M) :
    sampleMEstimatorSet ρ x =
      populationMEstimatorSet ρ (empiricalFiniteMeasure x : Measure M) := by
  ext m
  simp only [mem_sampleMEstimatorSet_iff, mem_populationMEstimatorSet_iff,
    populationObjective_empiricalFiniteMeasure hC1 x]
  refine forall_congr' fun m' ↦ ?_
  have hnonneg : 0 ≤ sampleObjective ρ x m' := by
    rw [sampleObjective_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hC1.nonneg dist_nonneg)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).symm

/-- Support concentration assumption `(A2)`: the topological support of `μ` is contained in an
open extended-metric ball `Metric.eball p₀ r₀` for some `p₀ ∈ M`. -/
@[expose] def IsSupportedInBall [MeasurableSpace M] (μ : Measure M) (r₀ : ℝ≥0∞) : Prop :=
  ∃ p₀ : M, μ.support ⊆ Metric.eball p₀ r₀

/-- Definitional formula for `IsSupportedInBall`. -/
theorem isSupportedInBall_def [MeasurableSpace M] (μ : Measure M) (r₀ : ℝ≥0∞) :
    IsSupportedInBall μ r₀ = (∃ p₀ : M, μ.support ⊆ Metric.eball p₀ r₀) :=
  rfl

/-- At infinite radius `r₀ = ⊤`, `IsSupportedInBall μ ⊤` holds if and only if `M` is nonempty
(since `Metric.eball p₀ ⊤ = Set.univ`). -/
@[simp]
theorem isSupportedInBall_top_iff [MeasurableSpace M] (μ : Measure M) :
    IsSupportedInBall μ ⊤ ↔ Nonempty M := by
  simp [IsSupportedInBall]

/-- On any nonempty metric space, `IsSupportedInBall μ ⊤` holds unconditionally. -/
theorem isSupportedInBall_top [MeasurableSpace M] [Nonempty M] (μ : Measure M) :
    IsSupportedInBall μ ⊤ :=
  (isSupportedInBall_top_iff μ).mpr ‹Nonempty M›

/-- For a finite radius `r : ℝ`, `IsSupportedInBall μ (ENNReal.ofReal r)` is equivalent to
containment of `μ.support` in a metric open ball `Metric.ball p₀ r` (in particular for `0 < r`). -/
@[simp]
theorem isSupportedInBall_ofReal_iff [MeasurableSpace M] (μ : Measure M) (r : ℝ) :
    IsSupportedInBall μ (ENNReal.ofReal r) ↔ ∃ p₀ : M, μ.support ⊆ Metric.ball p₀ r := by
  simp [IsSupportedInBall]

/-- Monotonicity of `IsSupportedInBall` in the radius parameter. -/
theorem IsSupportedInBall.mono [MeasurableSpace M] {μ : Measure M} {r₁ r₂ : ℝ≥0∞}
    (h : IsSupportedInBall μ r₁) (hr : r₁ ≤ r₂) : IsSupportedInBall μ r₂ := by
  rcases h with ⟨p₀, hp₀⟩
  exact ⟨p₀, hp₀.trans (Metric.eball_subset_eball hr)⟩

/-- For `(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)`, `IsSupportedInBall` is
equivalent to the sample points `Set.range x` residing in a single open ball of radius `r₀`. -/
theorem isSupportedInBall_empiricalFiniteMeasure_iff [MeasurableSpace M] [OpensMeasurableSpace M]
    {n : ℕ} (x : Fin n → M) (r₀ : ℝ≥0∞) :
    IsSupportedInBall (empiricalFiniteMeasure x : Measure M) r₀ ↔
      ∃ p₀ : M, Set.range x ⊆ Metric.eball p₀ r₀ := by
  rw [IsSupportedInBall, support_empiricalFiniteMeasure]

end MetricObjectives

section GeodesicSupport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Geodesic support degeneracy: the topological support of `μ` lies entirely in the image of a
single geodesic `γ : ℝ → M`. -/
@[expose] def IsSupportedOnGeodesic [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ μ.support ⊆ Set.range γ

/-- Definitional formula for `IsSupportedOnGeodesic`. -/
theorem isSupportedOnGeodesic_def [MeasurableSpace M] (μ : Measure M) :
    IsSupportedOnGeodesic I μ = (∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ μ.support ⊆ Set.range γ) :=
  rfl

/-- Pointwise characterization of `IsSupportedOnGeodesic`. -/
theorem isSupportedOnGeodesic_iff [MeasurableSpace M] {μ : Measure M} :
    IsSupportedOnGeodesic I μ ↔ ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ μ.support ⊆ Set.range γ :=
  Iff.rfl

/-- On a `T₁` Riemannian manifold with measurable open sets,
`(TauCeti.Probability.empiricalFiniteMeasure x : Measure M)` is supported on a single geodesic if
and only if all sample points `Set.range x` lie on a single geodesic. -/
theorem isSupportedOnGeodesic_empiricalFiniteMeasure_iff [T1Space M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {n : ℕ} (x : Fin n → M) :
    IsSupportedOnGeodesic I (empiricalFiniteMeasure x : Measure M) ↔
      ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ Set.range x ⊆ Set.range γ := by
  rw [IsSupportedOnGeodesic, support_empiricalFiniteMeasure]

end GeodesicSupport

end

end Papers.arxiv_2508_16149
