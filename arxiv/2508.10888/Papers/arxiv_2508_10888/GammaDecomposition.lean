module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.Scaling
public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure

import Papers.arxiv_2508_10888.PolishWeak
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Semi-Coupling Space and Augmented CGW Taylor Decomposition

Formalizes the weak topology on the semi-coupling space `Γ(μ_X, μ_Y)`, the augmented CGW loss
`Ĥ_δ`, the functionals `U, V, W`, and Lemma 6 of
`CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`) on arbitrary Polish
measure networks under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 4.2 (`\label{eqn:augmented_CGW}`, lines 849–863): `SemiCouplingSpace`,
    `augmentedCGWLoss`, `augmentedCGWLoss_eq`, `lowerSemicontinuousOn_augmentedCGWLoss`.
  - Section 4.2, Lemma 6 (`\label{lem:H_hat_decomposition}`, Eq. `\label{eqn:H_hat_decomposition}`,
    lines 913–929): `cgwFunctionalU`, `cgwFunctionalU_nonneg`, `cgwFunctionalU_eq_zero_iff`,
    `cgwFunctionalU_eq_zero_iff_cases`, `lowerSemicontinuousOn_cgwFunctionalU`, `cgwFunctionalV`,
    `cgwFunctionalV_nonneg`, `cgwFunctionalV_eq_of_eq_smul`, `upperSemicontinuousOn_cgwFunctionalV`,
    `cgwFunctionalW`, `cgwFunctionalW_nonneg`, `cgwFunctionalW_le`,
    `augmentedCGWLoss_eq_decomposition`, `augmentedCGWLoss_nonneg`.

## Formalization Notes

- Section 4.2, Lemma 6 (`CGW_arXiv_revised.tex:921`): the
  equality condition for `U` is stated in the source as `γ₀ = (μ_Y(Y) / μ_X(X)) γ₁`, whereas
  matching total masses (as in the proof at line 949) gives `γ₁ = (μ_Y(Y) / μ_X(X)) • γ₀`
  (equivalently `μ_Y(Y) • γ₀ = μ_X(X) • γ₁`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v

/-! ### 1. Semi-Coupling Space and Augmented CGW Loss -/

section GammaDecomp

/-- Space of heterogeneous semi-couplings `Γ(NX.μ, NY.μ)` equipped with the weak topology. -/
@[expose] def SemiCouplingSpace (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    Type (max u v) :=
  {p : FiniteMeasure (NX.Carrier × NY.Carrier) × FiniteMeasure (NX.Carrier × NY.Carrier) //
    IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ}

instance instTopologicalSpaceSemiCouplingSpace (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) : TopologicalSpace (SemiCouplingSpace NX NY) :=
  inferInstanceAs (TopologicalSpace {p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
    FiniteMeasure (NX.Carrier × NY.Carrier) //
    IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ})

instance instT2SpaceSemiCouplingSpace (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    T2Space (SemiCouplingSpace NX NY) :=
  inferInstanceAs (T2Space {p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
    FiniteMeasure (NX.Carrier × NY.Carrier) //
    IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ})

instance instPolishSpaceSemiCouplingSpace (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    PolishSpace (SemiCouplingSpace NX NY) :=
  (isClosed_isHeteroSemiCoupling ⟨NX.μ, inferInstance⟩ ⟨NY.μ, inferInstance⟩).polishSpace

instance instFirstCountableTopologySemiCouplingSpace (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) : FirstCountableTopology (SemiCouplingSpace NX NY) := by
  let _ : MetricSpace (SemiCouplingSpace NX NY) :=
    TopologicalSpace.metrizableSpaceMetric (SemiCouplingSpace NX NY)
  infer_instance

instance instCompactSpaceSemiCouplingSpace (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    [CompactSpace NX.Carrier] [CompactSpace NY.Carrier] :
    CompactSpace (SemiCouplingSpace NX NY) := by
  let _ : MetricSpace NX.Carrier := TopologicalSpace.metrizableSpaceMetric NX.Carrier
  let _ : MetricSpace NY.Carrier := TopologicalSpace.metrizableSpaceMetric NY.Carrier
  exact isCompact_iff_compactSpace.1
    (isCompact_isHeteroSemiCoupling ⟨NX.μ, inferInstance⟩ ⟨NY.μ, inferInstance⟩)

instance instNonemptySemiCouplingSpace (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    [Nonempty NX.Carrier] [Nonempty NY.Carrier] :
    Nonempty (SemiCouplingSpace NX NY) := by
  obtain ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling NX.μ NY.μ
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  exact ⟨⟨(⟨γ₀, inferInstance⟩, ⟨γ₁, inferInstance⟩), hγ⟩⟩

/-- Augmented Conic Gromov–Wasserstein loss `Ĥ_δ(γ₀, γ₁)`. -/
def augmentedCGWLoss (δ : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : ℝ :=
  cgwLoss δ Ω NX NY γ₀ γ₁ - 4 * δ ^ 2 * (NX.μ.real Set.univ - NY.μ.real Set.univ) ^ 2

theorem augmentedCGWLoss_def (δ : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ =
      cgwLoss δ Ω NX NY γ₀ γ₁ - 4 * δ ^ 2 * (NX.μ.real Set.univ - NY.μ.real Set.univ) ^ 2 := by
  rfl

/-- **Eq.**: Product-Hellinger formula for `augmentedCGWLoss` on
`Γ(NX.μ, NY.μ)`. -/
theorem augmentedCGWLoss_eq (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ = 8 * δ ^ 2 * (NX.μ.real Set.univ * NY.μ.real Set.univ -
      prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁) := by
  rw [augmentedCGWLoss_def, cgwLoss_eq_prodHellingerPairing δ hΩ hγ]; ring

/-- Weak lower semicontinuity of `augmentedCGWLoss` on `Γ(NX.μ, NY.μ)`. -/
theorem lowerSemicontinuousOn_augmentedCGWLoss {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    LowerSemicontinuousOn
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        augmentedCGWLoss δ Ω NX NY (p.1 : Measure _) (p.2 : Measure _))
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ} := by
  simp_rw [augmentedCGWLoss_def, sub_eq_add_neg]
  exact (lowerSemicontinuousOn_cgwLoss hδ hΩ hΩc NX NY).add continuousOn_const.lowerSemicontinuousOn

/-! ### 2. Decomposition Functionals `U`, `V`, `W` (Lemma 6) -/

/-- Mass-matching functional `U(γ₀, γ₁) = μ_X(X) μ_Y(Y) - H(1; γ₀ ⊗ γ₀, γ₁ ⊗ γ₁)`. -/
def cgwFunctionalU (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : ℝ :=
  NX.μ.real Set.univ * NY.μ.real Set.univ - prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁

theorem cgwFunctionalU_def (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    cgwFunctionalU NX NY γ₀ γ₁ =
      NX.μ.real Set.univ * NY.μ.real Set.univ -
        prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ := by rfl

/-- Nonnegativity of `cgwFunctionalU` on `Γ(NX.μ, NY.μ)`. -/
theorem cgwFunctionalU_nonneg {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    0 ≤ cgwFunctionalU NX NY γ₀ γ₁ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have hcs := hellingerPairing_const_one_le_sqrt γ₀ γ₁
  have hnn := hellingerPairing_nonneg (fun _ ↦ zero_le_one) γ₀ γ₁
  have hsq : hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ^ 2 ≤ NX.μ.real univ * NY.μ.real univ := by
    calc hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ^ 2
        ≤ Real.sqrt (γ₀.real univ * γ₁.real univ) ^ 2 := by gcongr
      _ = NX.μ.real univ * NY.μ.real univ := by
          rw [hγ.real_univ_left, hγ.real_univ_right,
            Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  rw [cgwFunctionalU_def, prodHellingerPairing_const_one, ← sq]; linarith

/-- Zero-locus characterization of `cgwFunctionalU` on `Γ(NX.μ, NY.μ)` (repaired ratio). -/
theorem cgwFunctionalU_eq_zero_iff {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwFunctionalU NX NY γ₀ γ₁ = 0 ↔
      γ₀ = 0 ∨ γ₁ = 0 ∨ NY.μ Set.univ • γ₀ = NX.μ Set.univ • γ₁ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  set H := hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁
  set S := Real.sqrt (γ₀.real univ * γ₁.real univ)
  have hU_eq : cgwFunctionalU NX NY γ₀ γ₁ = S ^ 2 - H ^ 2 := by
    rw [cgwFunctionalU_def, prodHellingerPairing_const_one, ← sq]; dsimp only [S]
    rw [hγ.real_univ_left, hγ.real_univ_right,
      Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  have hiff : cgwFunctionalU NX NY γ₀ γ₁ = 0 ↔ γ₁ univ • γ₀ = γ₀ univ • γ₁ := by
    rw [hU_eq, sub_eq_zero, eq_comm,
      sq_eq_sq₀ (hellingerPairing_nonneg (fun _ ↦ zero_le_one) γ₀ γ₁) (Real.sqrt_nonneg _),
      hellingerPairing_const_one_eq_sqrt_iff]
  rw [hiff, hγ.measure_univ_left, hγ.measure_univ_right]
  refine ⟨fun h ↦ Or.inr (Or.inr h), ?_⟩
  rintro (rfl | rfl | h)
  · simp [show NX.μ = 0 by rw [← hγ.fst_eq, Measure.map_zero]]
  · simp [show NY.μ = 0 by rw [← hγ.snd_eq, Measure.map_zero]]
  · exact h

/-- Zero-locus characterization of `cgwFunctionalU` in explicit mass-ratio form matching Section
4.2 (`γ₀ = 0 ∨ γ₁ = 0 ∨ (0 < μ_X(X) ∧ γ₁ = (μ_Y(Y) / μ_X(X)) • γ₀)`). -/
theorem cgwFunctionalU_eq_zero_iff_cases {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwFunctionalU NX NY γ₀ γ₁ = 0 ↔
      γ₀ = 0 ∨ γ₁ = 0 ∨
        (0 < NX.μ.real Set.univ ∧
          γ₁ = ENNReal.ofReal (NY.μ.real Set.univ / NX.μ.real Set.univ) • γ₀) := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  rw [cgwFunctionalU_eq_zero_iff hγ]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · by_cases hγ₀ : γ₀ = 0
      · exact Or.inl hγ₀
      · have hXne : NX.μ univ ≠ 0 := by rwa [← hγ.measure_univ_left, Measure.measure_univ_ne_zero]
        have hXpos : 0 < NX.μ.real univ := ENNReal.toReal_pos hXne (measure_ne_top NX.μ _)
        refine Or.inr (Or.inr ⟨hXpos, ?_⟩)
        have hratio : ENNReal.ofReal (NY.μ.real univ / NX.μ.real univ) =
            (NX.μ univ)⁻¹ * NY.μ univ := by
          rw [Measure.real_def, Measure.real_def, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
            ENNReal.ofReal_inv_of_pos (by simpa only [Measure.real_def] using hXpos),
            ENNReal.ofReal_toReal (measure_ne_top NX.μ _),
            ENNReal.ofReal_toReal (measure_ne_top NY.μ _)]
        rw [hratio, mul_smul, h, smul_smul,
          ENNReal.inv_mul_cancel hXne (measure_ne_top NX.μ _), one_smul]
  · rintro (rfl | rfl | ⟨hXpos, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_)
      have hXtop : NX.μ univ ≠ ⊤ := measure_ne_top NX.μ _
      have hYtop : NY.μ univ ≠ ⊤ := measure_ne_top NY.μ _
      rw [h, smul_smul, show ENNReal.ofReal (NY.μ.real univ / NX.μ.real univ) =
          NY.μ univ / NX.μ univ by
        rw [Measure.real_def, Measure.real_def,
          ENNReal.ofReal_div_of_pos (by simpa only [Measure.real_def] using hXpos),
          ENNReal.ofReal_toReal hYtop, ENNReal.ofReal_toReal hXtop],
        ENNReal.mul_div_cancel (ENNReal.toReal_pos_iff.1 hXpos).1.ne' hXtop]

/-- Weak lower semicontinuity of `cgwFunctionalU` on `FiniteMeasure _ × FiniteMeasure _`. -/
theorem lowerSemicontinuousOn_cgwFunctionalU (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    LowerSemicontinuousOn
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        cgwFunctionalU NX NY (p.1 : Measure _) (p.2 : Measure _))
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ} := by
  have husc : UpperSemicontinuous
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        prodHellingerPairing
          (BoundedContinuousFunction.const
            ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) (1 : ℝ))
          p.1.toMeasure p.2.toMeasure p.1.toMeasure p.2.toMeasure) :=
    (upperSemicontinuous_prodHellingerPairing_polish
      (BoundedContinuousFunction.const
        ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) (1 : ℝ))
      (fun _ ↦ zero_le_one)).comp (continuous_id.prodMk continuous_id)
  have heq :
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        cgwFunctionalU NX NY (p.1 : Measure _) (p.2 : Measure _)) =
      fun p ↦ NX.μ.real Set.univ * NY.μ.real Set.univ +
        (-prodHellingerPairing
          (BoundedContinuousFunction.const
            ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) (1 : ℝ))
          p.1.toMeasure p.2.toMeasure p.1.toMeasure p.2.toMeasure) := by
    ext p; rw [cgwFunctionalU_def, sub_eq_add_neg]; rfl
  rw [heq]
  exact (continuous_const.lowerSemicontinuous.add husc.neg).lowerSemicontinuousOn _

/-- Quadratic distortion functional `V(γ₀, γ₁) = H((ω_X - ω_Y)^2; γ₀ ⊗ γ₀, γ₁ ⊗ γ₁)`. -/
def cgwFunctionalV (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : ℝ :=
  prodHellingerPairing
    (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2)
    γ₀ γ₁ γ₀ γ₁

theorem cgwFunctionalV_def (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    cgwFunctionalV NX NY γ₀ γ₁ =
      prodHellingerPairing (fun q ↦ (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2)
        γ₀ γ₁ γ₀ γ₁ := by rfl

/-- Nonnegativity of `cgwFunctionalV`. -/
theorem cgwFunctionalV_nonneg (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : 0 ≤ cgwFunctionalV NX NY γ₀ γ₁ :=
  prodHellingerPairing_nonneg (fun _ ↦ sq_nonneg _) γ₀ γ₁ γ₀ γ₁

/-- Measurability of the squared kernel difference `(ω_X - ω_Y)^2`. -/
theorem measurable_cgwDiffSq (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    Measurable (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2) :=
  ((NX.measurable_ω.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).sub (NY.measurable_ω.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))).pow_const
    2

private lemma withDensity_const_eq_smul {Z : Type*} [MeasurableSpace Z] (γ : Measure Z)
    (c : ℝ≥0∞) : γ.withDensity (fun _ ↦ c) = c • γ := by
  ext s hs; rw [withDensity_apply _ hs, setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]

/-- Explicit formula for `cgwFunctionalV` when `γ₁ = ENNReal.ofReal α • γ₀` (`0 ≤ α`). -/
theorem cgwFunctionalV_eq_of_eq_smul (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ : Measure (NX.Carrier × NY.Carrier)) [IsFiniteMeasure γ₀] {α : ℝ} (hα : 0 ≤ α) :
    cgwFunctionalV NX NY γ₀ (ENNReal.ofReal α • γ₀) =
      α * ∫ q, (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(γ₀.prod γ₀) := by
  have : IsFiniteMeasure (ENNReal.ofReal α • γ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ₀ _)⟩
  have hwd : ENNReal.ofReal α • γ₀ = γ₀.withDensity (fun _ ↦ ENNReal.ofReal α) :=
    (withDensity_const_eq_smul γ₀ (ENNReal.ofReal α)).symm
  have hac : ENNReal.ofReal α • γ₀ ≪ γ₀ := hwd ▸ withDensity_absolutelyContinuous γ₀ _
  have hrn : (ENNReal.ofReal α • γ₀).rnDeriv γ₀ =ᵐ[γ₀] fun _ ↦ ENNReal.ofReal α :=
    hwd ▸ Measure.rnDeriv_withDensity γ₀ measurable_const
  rw [cgwFunctionalV_def, prodHellingerPairing_eq_of_ac (measurable_cgwDiffSq NX NY)
      (fun _ ↦ sq_nonneg _) .rfl hac .rfl hac, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_self γ₀),
    Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_self γ₀),
    Measure.quasiMeasurePreserving_fst.ae hrn,
    Measure.quasiMeasurePreserving_snd.ae hrn] with q h01 h02 h11 h12
  rw [h01, h02, h11, h12, ENNReal.toReal_one, Real.sqrt_one, ENNReal.toReal_ofReal hα,
    Real.mul_self_sqrt hα]
  ring

private lemma hellingerPairing_indicator_le_sqrt_local {Z : Type*} [MeasurableSpace Z]
    {A : Set Z} (hA : MeasurableSet A) (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν ≤ Real.sqrt (μ.real A * ν.real univ) := by
  have hwd : μ.restrict A = (μ + ν).withDensity (A.indicator (μ.rnDeriv (μ + ν))) := by
    ext s hs; rw [Measure.restrict_apply hs]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ (μ + ν)
      (Measure.le_add_right le_rfl).absolutelyContinuous]
    rw [withDensity_apply _ (hs.inter hA), withDensity_apply _ hs,
      ← lintegral_indicator (hs.inter hA), ← lintegral_indicator hs]
    exact lintegral_congr_ae (Eventually.of_forall fun z ↦ by
      by_cases hzs : z ∈ s <;> by_cases hzA : z ∈ A <;> simp [hzs, hzA])
  have heq : hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν =
      hellingerPairing (fun _ ↦ (1 : ℝ)) (μ.restrict A) ν := by
    rw [hellingerPairing_def, hellingerPairing_eq_of_ac (γ := μ + ν) measurable_const
      (fun _ ↦ zero_le_one) (Measure.restrict_le_self.trans
        (Measure.le_add_right le_rfl)).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous]
    refine integral_congr_ae ?_; filter_upwards [hwd ▸ Measure.rnDeriv_withDensity (μ + ν)
      ((Measure.measurable_rnDeriv μ (μ + ν)).indicator hA)] with z hz
    rw [hz]; by_cases hzA : z ∈ A <;> simp [hzA]
  exact heq ▸ (hellingerPairing_const_one_le_sqrt (μ.restrict A) ν).trans_eq
    (by rw [Measure.real_def, Measure.restrict_apply .univ, univ_inter, ← Measure.real_def])

private lemma abs_prodHellingerPairing_sub_le_of_bound {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {Φ Ψ : (X × Y) × (X × Y) → ℝ} (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦnn : ∀ p, 0 ≤ Φ p) (hΨnn : ∀ p, 0 ≤ Ψ p) {B : ℝ} (hB : 0 ≤ B)
    (hΦb : ∀ p, |Φ p| ≤ B) (hΨb : ∀ p, |Ψ p| ≤ B)
    {SX : Set (X × X)} (hSX : MeasurableSet SX) {SY : Set (Y × Y)} (hSY : MeasurableSet SY)
    (hagree : ∀ p : (X × Y) × (X × Y), (p.1.1, p.2.1) ∉ SX → (p.1.2, p.2.2) ∉ SY → Φ p = Ψ p)
    {μX : Measure X} {μY : Measure Y} [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {γ₀ γ₁ : Measure (X × Y)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ μX μY) :
    |prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ - prodHellingerPairing Ψ γ₀ γ₁ γ₀ γ₁| ≤
      2 * B * (Real.sqrt ((μX.prod μX).real SX) * μY.real univ +
        μX.real univ * Real.sqrt ((μY.prod μY).real SY)) := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  set μ := γ₀.prod γ₀; set ν := γ₁.prod γ₁; set σ := μ + ν
  let gX : (X × Y) × (X × Y) → X × X := Prod.map Prod.fst Prod.fst
  let gY : (X × Y) × (X × Y) → Y × Y := Prod.map Prod.snd Prod.snd
  have hgX : Measurable gX := measurable_fst.prodMap measurable_fst
  have hgY : Measurable gY := measurable_snd.prodMap measurable_snd
  set A := gX ⁻¹' SX; set Bset := gY ⁻¹' SY
  have hInd := fun {S : Set _} (hS : MeasurableSet S) ↦ integrable_hellinger_integrand
    (Φ := S.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hS) (M := 1)
    (fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]) μ ν σ
  have hmX : μ.real A = (μX.prod μX).real SX := by
    rw [← show μ.map gX = μX.prod μX by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, hγ.fst_eq],
      Measure.real_def, Measure.real_def, Measure.map_apply hgX hSX]
  have hmY : ν.real Bset = (μY.prod μY).real SY := by
    rw [← show ν.map gY = μY.prod μY by
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, hγ.snd_eq],
      Measure.real_def, Measure.real_def, Measure.map_apply hgY hSY]
  have huX : μ.real univ = μX.real univ ^ 2 := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, hγ.real_univ_left, sq]
  have huY : ν.real univ = μY.real univ ^ 2 := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, hγ.real_univ_right, sq]
  have h1 := hellingerPairing_indicator_le_sqrt_local (hgX hSX) μ ν
  have h2 := hellingerPairing_indicator_le_sqrt_local (hgY hSY) ν μ
  rw [mul_comm (ν.real Bset)] at h2
  rw [hmX, huY, Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq measureReal_nonneg] at h1
  rw [hmY, huX, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq measureReal_nonneg] at h2
  have hint : |prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ - prodHellingerPairing Ψ γ₀ γ₁ γ₀ γ₁| ≤
      2 * B * (hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν +
        hellingerPairing (Bset.indicator fun _ ↦ (1 : ℝ)) ν μ) := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod hΦm hΦnn,
      prodHellingerPairing_eq_hellingerPairing_prod hΨm hΨnn,
      hellingerPairing_comm (Bset.indicator _) ν μ, hellingerPairing_def, hellingerPairing_def,
      hellingerPairing_def, hellingerPairing_def,
      ← integral_sub (integrable_hellinger_integrand hΦm hΦb μ ν σ)
        (integrable_hellinger_integrand hΨm hΨb μ ν σ),
      ← integral_add (hInd (hgX hSX)) (hInd (hgY hSY)), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((integrable_hellinger_integrand hΦm hΦb μ ν σ).sub
        (integrable_hellinger_integrand hΨm hΨb μ ν σ)).abs
      (((hInd (hgX hSX)).add (hInd (hgY hSY))).const_mul (2 * B)) fun z ↦ ?_)
    have hw : 0 ≤ Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal := by
      positivity
    have hd : |Φ z - Ψ z| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hΦb z, hΨb z])
    dsimp only [Pi.sub_apply]
    rw [show Φ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal -
        Ψ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal =
      (Φ z - Ψ z) * (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) by ring,
      abs_mul, abs_of_nonneg hw, mul_assoc (A.indicator _ z), mul_assoc (Bset.indicator _ z)]
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ Bset
    · rw [indicator_of_mem hzA, indicator_of_mem hzB]; nlinarith
    · rw [indicator_of_mem hzA, indicator_of_notMem hzB]; nlinarith
    · rw [indicator_of_notMem hzA, indicator_of_mem hzB]; nlinarith
    · rw [indicator_of_notMem hzA, indicator_of_notMem hzB, hagree z hzA hzB]
      simp
  exact hint.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))

/-- Weak upper semicontinuity of `cgwFunctionalV` on `Γ(NX.μ, NY.μ)`. -/
theorem upperSemicontinuousOn_cgwFunctionalV (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    UpperSemicontinuousOn
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        cgwFunctionalV NX NY (p.1 : Measure _) (p.2 : Measure _))
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ} := by
  obtain ⟨MX, hMX⟩ := NX.bdd_ω; obtain ⟨MY, hMY⟩ := NY.bdd_ω
  set M₀ : ℝ := max (max MX 0) (max MY 0)
  have hM₀_nn : 0 ≤ M₀ := (le_max_right MX 0).trans (le_max_left _ _)
  set B : ℝ := M₀ ^ 2; have hB : 0 ≤ B := sq_nonneg _
  have hΦ_bdd : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |(NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2| ≤ B := fun q ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hM₀_nn]
    exact abs_le.2
      ⟨by linarith [NX.nonneg_ω (q.1.1, q.2.1), hMY (q.1.2, q.2.2),
            (le_max_left MY 0).trans (le_max_right (max MX 0) (max MY 0))],
       by linarith [NY.nonneg_ω (q.1.2, q.2.2), hMX (q.1.1, q.2.1),
            (le_max_left MX 0).trans (le_max_left (max MX 0) (max MY 0))]⟩
  intro p hp c hlt
  set ε : ℝ := (c - cgwFunctionalV NX NY (p.1 : Measure _) (p.2 : Measure _)) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith [hlt]
  set C : ℝ := NY.μ.real univ + NX.μ.real univ
  set η : ℝ := (ε / (2 * (B + 1) * (C + 1))) ^ 2; have hη : 0 < η := by positivity
  obtain ⟨FX, ωXc, hFXc, hFXm, hωXc_Icc, hωXc⟩ :=
    exists_boundedContinuous_omega_near (μ := NX.μ) NX.measurable_ω NX.nonneg_ω hMX hη
  obtain ⟨FY, ωYc, hFYc, hFYm, hωYc_Icc, hωYc⟩ :=
    exists_boundedContinuous_omega_near (μ := NY.μ) NY.measurable_ω NY.nonneg_ω hMY hη
  have hsq_le_B : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      (ωXc (q.1.1, q.2.1) - ωYc (q.1.2, q.2.2)) ^ 2 ≤ B := fun q ↦ by
    have hX := hωXc_Icc (q.1.1, q.2.1)
    have hY := hωYc_Icc (q.1.2, q.2.2)
    rw [sq_le_sq, abs_of_nonneg hM₀_nn]
    exact abs_le.2
      ⟨by linarith [hX.1, hY.2, le_max_right (max MX 0) (max MY 0)],
       by linarith [hY.1, hX.2, le_max_left (max MX 0) (max MY 0)]⟩
  let Φc : ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun q ↦ (ωXc (q.1.1, q.2.1) - ωYc (q.1.2, q.2.2)) ^ 2,
        ((ωXc.continuous.comp (continuous_fst.prodMap continuous_fst)).sub
          (ωYc.continuous.comp (continuous_snd.prodMap continuous_snd))).pow 2⟩
      B fun q₁ q₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff, ContinuousMap.coe_mk]
        constructor <;> linarith [sq_nonneg (ωXc (q₁.1.1, q₁.2.1) - ωYc (q₁.1.2, q₁.2.2)),
          sq_nonneg (ωXc (q₂.1.1, q₂.2.1) - ωYc (q₂.1.2, q₂.2.2)), hsq_le_B q₁, hsq_le_B q₂]
  have hΦc_bdd : ∀ q, |Φc q| ≤ B := fun q ↦ by
    change |(ωXc (q.1.1, q.2.1) - ωYc (q.1.2, q.2.2)) ^ 2| ≤ B
    rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_le_B q
  have hnear : ∀ γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier),
      IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ →
      |cgwFunctionalV NX NY γ₀ γ₁ - prodHellingerPairing Φc γ₀ γ₁ γ₀ γ₁| < ε := fun γ₀ γ₁ hγ ↦ by
    have hle := abs_prodHellingerPairing_sub_le_of_bound (measurable_cgwDiffSq NX NY)
      Φc.continuous.measurable (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hB hΦ_bdd hΦc_bdd
      hFXc.isOpen_compl.measurableSet hFYc.isOpen_compl.measurableSet (fun q hqX hqY ↦ by
        change (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 =
          (ωXc (q.1.1, q.2.1) - ωYc (q.1.2, q.2.2)) ^ 2
        rw [hωXc _ (notMem_compl_iff.1 hqX), hωYc _ (notMem_compl_iff.1 hqY)]) hγ
    have hsX : Real.sqrt ((NX.μ.prod NX.μ).real FXᶜ) ≤ ε / (2 * (B + 1) * (C + 1)) :=
      (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFXm).le).trans_eq
        (Real.sqrt_sq (by positivity))
    have hsY : Real.sqrt ((NY.μ.prod NY.μ).real FYᶜ) ≤ ε / (2 * (B + 1) * (C + 1)) :=
      (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFYm).le).trans_eq
        (Real.sqrt_sq (by positivity))
    have h1 := mul_le_mul_of_nonneg_right hsX (measureReal_nonneg (μ := NY.μ) (s := univ))
    have h2 := mul_le_mul_of_nonneg_left hsY (measureReal_nonneg (μ := NX.μ) (s := univ))
    have hB1 : 0 < B + 1 := by positivity
    have hC1 : 0 < C + 1 := by positivity
    have hfrac : (B / (B + 1)) * (C / (C + 1)) < 1 := by
      have hb : B / (B + 1) ≤ 1 := (div_le_one hB1).2 (by linarith)
      have hc : C / (C + 1) < 1 := (div_lt_one hC1).2 (lt_add_one C)
      calc (B / (B + 1)) * (C / (C + 1)) ≤ 1 * (C / (C + 1)) := by gcongr
        _ < 1 := by simpa using hc
    have hlt' : 2 * B * (C * (ε / (2 * (B + 1) * (C + 1)))) < ε := by
      rw [show 2 * B * (C * (ε / (2 * (B + 1) * (C + 1)))) =
          ε * ((B / (B + 1)) * (C / (C + 1))) by field_simp]
      exact mul_lt_of_lt_one_right hε hfrac
    refine hle.trans_lt (lt_of_le_of_lt ?_ hlt'); gcongr; dsimp only [C]; linarith
  have husc : UpperSemicontinuous (fun q : FiniteMeasure (NX.Carrier × NY.Carrier) ×
      FiniteMeasure (NX.Carrier × NY.Carrier) ↦
      prodHellingerPairing Φc (q.1 : Measure _) (q.2 : Measure _)
        (q.1 : Measure _) (q.2 : Measure _)) :=
    (upperSemicontinuous_prodHellingerPairing_polish Φc (fun _ ↦ sq_nonneg _)).comp
      (continuous_id.prodMk continuous_id)
  have hp1 := (abs_lt.1 (hnear _ _ hp)).1
  rw [eventually_nhdsWithin_iff]
  filter_upwards [((upperSemicontinuous_iff_isOpen_preimage.1 husc) (c - ε)).mem_nhds
    (by change prodHellingerPairing Φc _ _ _ _ < c - ε; dsimp only [ε] at hp1 ⊢; linarith)] with
    p' hp'U hp'S
  have hp'2 := (abs_lt.1 (hnear _ _ hp'S)).2
  change prodHellingerPairing Φc _ _ _ _ < c - ε at hp'U; linarith

/-- Quartic remainder functional `W(δ, γ₀, γ₁)` in the Taylor decomposition of
`augmentedCGWLoss`. -/
def cgwFunctionalW (δ C C' : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : ℝ :=
  if C' = 0 then 0 else
    (16 * δ ^ 4 / C') * prodHellingerPairing
      (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
        let z := |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)
        Ω z - (1 - C * z ^ 2)) γ₀ γ₁ γ₀ γ₁

theorem cgwFunctionalW_def (δ C C' : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁ =
      if C' = 0 then 0 else
        (16 * δ ^ 4 / C') * prodHellingerPairing
          (fun q ↦ let z := |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)
            Ω z - (1 - C * z ^ 2)) γ₀ γ₁ γ₀ γ₁ := by rfl

/-- Nonnegativity of `cgwFunctionalW` whenever `HasQuadraticLowerBound Ω C`, `0 ≤ C'`, and
`0 < δ`. -/
theorem cgwFunctionalW_nonneg {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} {C C' : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (_hC' : 0 ≤ C')
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    0 ≤ cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁ := by
  have hlo_pt := (hasQuadraticLowerBound_iff.1 hlo).2
  rw [cgwFunctionalW_def]; split_ifs with h0
  · exact le_rfl
  · exact mul_nonneg (by positivity) (prodHellingerPairing_nonneg
      (fun _ ↦ sub_nonneg.2 (hlo_pt _ (div_nonneg (abs_nonneg _) (by positivity))))
      γ₀ γ₁ γ₀ γ₁)

private lemma measurable_cgwNormZ (δ : ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    Measurable (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)) :=
  (continuous_abs.measurable.comp ((NX.measurable_ω.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
    (NY.measurable_ω.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))))).div_const _

/-- Uniform upper bound `cgwFunctionalW ≤ M ^ 4 * μ_X(X) * μ_Y(Y)` independent of `δ` and
`(γ₀, γ₁)`. -/
theorem cgwFunctionalW_le {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) {C C' R M : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R) (_hM : 0 ≤ M)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hω : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ M)
    (hδR : M / (2 * δ) ≤ R) {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁ ≤
      M ^ 4 * NX.μ.real Set.univ * NY.μ.real Set.univ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  obtain ⟨_, hlo_pt⟩ := hasQuadraticLowerBound_iff.1 hlo
  obtain ⟨_, hC'nn, _, hhi_pt⟩ := hasQuarticUpperBound_iff.1 hhi
  rw [cgwFunctionalW_def]; split_ifs with h0
  · positivity
  · have hC'pos : 0 < C' := lt_of_le_of_ne hC'nn (Ne.symm h0)
    let z : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun q ↦
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)
    have hzm : Measurable z := measurable_cgwNormZ δ NX NY
    have hrem_m : Measurable fun q ↦ Ω (z q) - (1 - C * z q ^ 2) :=
      (hΩ.measurable.comp hzm).sub (measurable_const.sub (measurable_const.mul (hzm.pow_const 2)))
    have hpt : ∀ q, 0 ≤ Ω (z q) - (1 - C * z q ^ 2) ∧
        Ω (z q) - (1 - C * z q ^ 2) ≤ C' * (M / (2 * δ)) ^ 4 := fun q ↦ by
      have hz0 : 0 ≤ z q := div_nonneg (abs_nonneg _) (by positivity)
      have hzR : z q ≤ R := (div_le_div_of_nonneg_right (hω q) (by positivity)).trans hδR
      have hzM : z q ≤ M / (2 * δ) := div_le_div_of_nonneg_right (hω q) (by positivity)
      refine ⟨sub_nonneg.2 (hlo_pt _ hz0), ?_⟩
      calc Ω (z q) - (1 - C * z q ^ 2) ≤ C' * z q ^ 4 := by linarith [hhi_pt _ hz0 hzR]
        _ ≤ C' * (M / (2 * δ)) ^ 4 := by gcongr
    set B : ℝ := C' * (M / (2 * δ)) ^ 4; have hB : 0 ≤ B := by positivity
    have hmono : prodHellingerPairing (fun q ↦ Ω (z q) - (1 - C * z q ^ 2)) γ₀ γ₁ γ₀ γ₁ ≤
        prodHellingerPairing (fun _ ↦ B) γ₀ γ₁ γ₀ γ₁ :=
      prodHellingerPairing_mono hrem_m measurable_const
        (fun q ↦ by rw [abs_of_nonneg (hpt q).1]; exact (hpt q).2)
        (fun _ ↦ by rw [abs_of_nonneg hB]) (fun q ↦ (hpt q).2) γ₀ γ₁ γ₀ γ₁
    have hconst : prodHellingerPairing (fun _ ↦ B) γ₀ γ₁ γ₀ γ₁ =
        B * prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ := by
      rw [prodHellingerPairing_def, prodHellingerPairing_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); ring
    have hU := cgwFunctionalU_nonneg hγ; rw [cgwFunctionalU_def, sub_nonneg] at hU
    calc (16 * δ ^ 4 / C') * prodHellingerPairing (fun q ↦ Ω (z q) - (1 - C * z q ^ 2)) γ₀ γ₁ γ₀ γ₁
        ≤ (16 * δ ^ 4 / C') * (B * prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁) := by
          gcongr; exact hmono.trans_eq hconst
      _ = M ^ 4 * prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ := by
          dsimp only [B]; field_simp [hδ.ne', hC'pos.ne']; ring
      _ ≤ M ^ 4 * (NX.μ.real univ * NY.μ.real univ) := by gcongr
      _ = M ^ 4 * NX.μ.real univ * NY.μ.real univ := by ring

/-- Bilinear splitting of `prodHellingerPairing` for `1 - (C / (4 δ^2)) (ω_X - ω_Y)^2`. -/
theorem prodHellingerPairing_one_sub_sq {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {M : ℝ} (hω : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ M)
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    prodHellingerPairing (fun q ↦
      1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2) γ₀ γ₁ γ₀ γ₁ =
      prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ +
        (-C / (4 * δ ^ 2)) * cgwFunctionalV NX NY γ₀ γ₁ := by
  let Φ : ℕ → (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun i q ↦
    if i = 0 then 1 else (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2
  have hΦm : ∀ i ∈ ({0, 1} : Finset ℕ), Measurable (Φ i) := fun i hi ↦ by
    fin_cases hi
    · exact measurable_const
    · exact measurable_const.mul (measurable_cgwDiffSq NX NY)
  have hΦb : ∀ i ∈ ({0, 1} : Finset ℕ), ∃ B, ∀ q, |Φ i q| ≤ B := fun i hi ↦ by
    fin_cases hi
    · exact ⟨1, fun _ ↦ by simp [Φ]⟩
    · refine ⟨(C / (4 * δ ^ 2)) * M ^ 2, fun q ↦ ?_⟩
      dsimp only [Φ]; rw [ite_eq_right one_ne_zero, abs_mul, abs_div, abs_neg,
        abs_of_nonneg hC, abs_of_nonneg (by positivity : 0 ≤ 4 * δ ^ 2),
        abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω q) 2
  have hsum := prodHellingerPairing_finset_sum ({0, 1} : Finset ℕ) Φ hΦm hΦb γ₀ γ₁ γ₀ γ₁
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Finset.sum_singleton] at hsum
  have hpair₁ : prodHellingerPairing (Φ 0) γ₀ γ₁ γ₀ γ₁ =
      prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ := by
    congr 1
  have hpair₂ : prodHellingerPairing (Φ 1) γ₀ γ₁ γ₀ γ₁ =
      (-C / (4 * δ ^ 2)) * cgwFunctionalV NX NY γ₀ γ₁ := by
    rw [cgwFunctionalV_def, prodHellingerPairing_def, prodHellingerPairing_def,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only [Φ]
    rw [ite_eq_right one_ne_zero]; ring
  have hsum_fn : (fun p ↦ Φ 0 p + Φ 1 p) = fun q ↦
      1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 := by
    ext q; simp [Φ]
  rw [← hsum_fn, hsum, hpair₁, hpair₂]

/-- **Lemma 6**: Taylor decomposition of `augmentedCGWLoss`
into `8 * δ^2 * U + 2 * C * V - (C' / (2 * δ^2)) * W`. -/
theorem augmentedCGWLoss_eq_decomposition {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {C C' R M : ℝ} (hlo : HasQuadraticLowerBound Ω C) (hhi : HasQuarticUpperBound Ω C C' R)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (hω : ∀ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ M)
    (hδR : M / (2 * δ) ≤ R) {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    augmentedCGWLoss δ Ω NX NY γ₀ γ₁ =
      8 * δ ^ 2 * cgwFunctionalU NX NY γ₀ γ₁ + 2 * C * cgwFunctionalV NX NY γ₀ γ₁ -
        C' / (2 * δ ^ 2) * cgwFunctionalW δ C C' Ω NX NY γ₀ γ₁ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  obtain ⟨hCnn, hlo_pt⟩ := hasQuadraticLowerBound_iff.1 hlo
  obtain ⟨_, hC'nn, _, hhi_pt⟩ := hasQuarticUpperBound_iff.1 hhi
  let z : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun q ↦
    |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)
  have hzm : Measurable z := measurable_cgwNormZ δ NX NY
  let Φ : ℕ → (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun i q ↦
    if i = 0 then 1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2
    else Ω (z q) - (1 - C * z q ^ 2)
  have hΦm : ∀ i ∈ ({0, 1} : Finset ℕ), Measurable (Φ i) := fun i hi ↦ by
    fin_cases hi
    · exact measurable_const.add (measurable_const.mul (measurable_cgwDiffSq NX NY))
    · exact (hΩ.measurable.comp hzm).sub
        (measurable_const.sub (measurable_const.mul (hzm.pow_const 2)))
  have hΦb : ∀ i ∈ ({0, 1} : Finset ℕ), ∃ B, ∀ q, |Φ i q| ≤ B := fun i hi ↦ by
    fin_cases hi
    · refine ⟨1 + (C / (4 * δ ^ 2)) * M ^ 2, fun q ↦ ?_⟩
      dsimp only [Φ]; rw [ite_eq_left rfl]
      refine (abs_add_le _ _).trans ?_; rw [abs_one]
      have : |(-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2| ≤
          (C / (4 * δ ^ 2)) * M ^ 2 := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hCnn,
          abs_of_nonneg (by positivity : 0 ≤ 4 * δ ^ 2), abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω q) 2
      linarith
    · refine ⟨C' * (M / (2 * δ)) ^ 4, fun q ↦ ?_⟩
      dsimp only [Φ]; rw [ite_eq_right one_ne_zero]
      have hz0 : 0 ≤ z q := div_nonneg (abs_nonneg _) (by positivity)
      have hzR : z q ≤ R := (div_le_div_of_nonneg_right (hω q) (by positivity)).trans hδR
      have hzM : z q ≤ M / (2 * δ) := div_le_div_of_nonneg_right (hω q) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.2 (hlo_pt _ hz0))]
      calc Ω (z q) - (1 - C * z q ^ 2) ≤ C' * z q ^ 4 := by linarith [hhi_pt _ hz0 hzR]
        _ ≤ C' * (M / (2 * δ)) ^ 4 := by gcongr
  have hsum_fn : cgwDistortionKernel δ Ω NX NY = fun q ↦ Φ 0 q + Φ 1 q := by
    ext q; simp only [cgwDistortionKernel_apply, Φ, ite_eq_left rfl, ite_eq_right one_ne_zero, z]
    rw [div_pow, sq_abs]; field_simp [hδ.ne']; ring
  have hpair_sum := prodHellingerPairing_finset_sum ({0, 1} : Finset ℕ) Φ hΦm hΦb γ₀ γ₁ γ₀ γ₁
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Finset.sum_singleton] at hpair_sum
  rw [← hsum_fn] at hpair_sum
  have h01 := prodHellingerPairing_one_sub_sq hδ hCnn NX NY hω γ₀ γ₁
  rw [augmentedCGWLoss_eq δ hΩ hγ, hpair_sum, show Φ 0 = fun q ↦
      1 + (-C / (4 * δ ^ 2)) * (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 from rfl,
    h01, cgwFunctionalU_def, cgwFunctionalW_def]
  split_ifs with h0
  · have hΦ₁ : ∀ q, Φ 1 q = 0 := fun q ↦ by
      dsimp only [Φ]; rw [ite_eq_right one_ne_zero]
      have hz0 : 0 ≤ z q := div_nonneg (abs_nonneg _) (by positivity)
      have hzR : z q ≤ R := (div_le_div_of_nonneg_right (hω q) (by positivity)).trans hδR
      have h2 := hhi_pt _ hz0 hzR; rw [h0, zero_mul, add_zero] at h2
      exact sub_eq_zero.2 (le_antisymm h2 (hlo_pt _ hz0))
    have hp1 : prodHellingerPairing (Φ 1) γ₀ γ₁ γ₀ γ₁ = 0 := by
      simp only [prodHellingerPairing_def, hΦ₁, zero_mul, integral_zero]
    rw [hp1, h0]; field_simp [hδ.ne']; ring
  · have h1eq : Φ 1 = fun q ↦
        let z := |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)
        Ω z - (1 - C * z ^ 2) := rfl
    rw [h1eq]; field_simp [hδ.ne', h0]; ring

/-- Nonnegativity of `augmentedCGWLoss` on `Γ(NX.μ, NY.μ)`. -/
theorem augmentedCGWLoss_nonneg (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    0 ≤ augmentedCGWLoss δ Ω NX NY γ₀ γ₁ := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have hle : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ ≤
      prodHellingerPairing (fun _ ↦ 1) γ₀ γ₁ γ₀ γ₁ :=
    prodHellingerPairing_mono (measurable_cgwDistortionKernel δ NX NY hΩ) measurable_const
      (fun q ↦ by rw [cgwDistortionKernel_apply, abs_of_nonneg (hΩ.nonneg _)]; exact hΩ.le_one _)
      (fun _ ↦ by norm_num) (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.le_one _) γ₀ γ₁ γ₀ γ₁
  have hU := cgwFunctionalU_nonneg hγ; rw [cgwFunctionalU_def, sub_nonneg] at hU
  rw [augmentedCGWLoss_eq δ hΩ hγ]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (hle.trans hU))

end GammaDecomp

end Papers.arxiv_2508_10888
