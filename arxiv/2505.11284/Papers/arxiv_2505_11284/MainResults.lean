module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.Minimality
public import Papers.arxiv_2505_11284.ModelExtremals
public import Papers.arxiv_2505_11284.NonMinimality

/-!
# Strictly Abnormal Degenerate Geodesics and Metric Dependence (Example 1.3)

Combines **Theorem 1.1** (`\label{thm:esempio-dipendenza-metrica}`), **Corollary 2.5**
(`\label{thm:abnormal-normal}`), interior Lie-bracket degeneracy (`main.tex:89–93`), and
**Theorem 1.2** (`\label{thm:non-minimality}`) to formalize **Example 1.3** (`main.tex:133–137`)
and the negative answer to metric-independence of strictly abnormal geodesics (`main.tex:65–66`):

- `Papers.«arxiv-2505.11284».exists_eps_strictlyAbnormal_geodesic_degenerate_modelGamma`:
  uniform existence of a strictly abnormal sub-Riemannian geodesic neighborhood `[-ε, ε]` around
  the interior degeneracy point `t = 0` whenever `1 ≤ b`, `Even b`, `b ≤ 2 * a`, and `α 0 ≠ 0`.
- `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_geodesic_of_ge_five`: sharp `b = 10`
  strictly abnormal geodesic theorem for all `a ≥ 5` with `α ≡ 1`.
- `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_and_nonMinimality`: **Example 1.3**
  (`b = 10`, `α ≡ 1`), showing that `modelGamma|_{[-ε, ε]}` is a strictly abnormal geodesic with
  interior degeneracy at `t = 0` for every `a ≥ 20`, yet `modelGamma` is not locally geodesic for
  `a = 1`.
- `Papers.«arxiv-2505.11284».exists_metric_change_destroying_strictlyAbnormal_geodesic`: concrete
  pair of smooth vertically invariant horizontal metrics on `(M, 𝒟_{10})` exhibiting loss of local
  geodesicity under metric change.

## Main declarations

- `Papers.«arxiv-2505.11284».exists_eps_strictlyAbnormal_geodesic_degenerate_modelGamma`
- `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_geodesic_of_ge_five`
- `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_and_nonMinimality`
- `Papers.«arxiv-2505.11284».exists_metric_change_destroying_strictlyAbnormal_geodesic`

## Source correspondence

- `main.tex` Section 1:
  - Metric-dependence question (`main.tex:65–66`):
    `Papers.«arxiv-2505.11284».exists_metric_change_destroying_strictlyAbnormal_geodesic`.
  - Example 1.3 (`main.tex:133–137`):
    `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_and_nonMinimality`,
    `Papers.«arxiv-2505.11284».example_b_eq_ten_strictlyAbnormal_geodesic_of_ge_five`.
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace Papers.arxiv_2505_11284

private lemma isSmoothAlpha_const_one : IsSmoothAlpha (fun _ : ℝ ↦ (1 : ℝ)) :=
  isSmoothAlpha_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- Combined geodesic, strict-abnormality, and interior-degeneracy theorem for `modelGamma`:
whenever `1 ≤ b`, `Even b`, and `b ≤ 2 * a`, there exists `ε ∈ (0, 1)` (independent of `α`) such
that for every smooth admissible `α` with `α 0 ≠ 0`, `modelGamma|_{[-ε, ε]}` is a strictly
abnormal sub-Riemannian geodesic for `(modelBaseOpens, modelPsi b, modelMetric a α)` whose
cotangent lifts all violate length-three Lie-bracket non-degeneracy at the interior point `t = 0`.
-/
theorem exists_eps_strictlyAbnormal_geodesic_degenerate_modelGamma {a b : ℕ}
    (hb_pos : 1 ≤ b) (hb_le : b ≤ 2 * a) (hb_even : Even b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ α : ℝ → ℝ, IsSmoothAlpha α → α 0 ≠ 0 →
        IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi b) (modelMetric a α)
          modelGamma (Icc (-ε) ε) ∧
        IsStrictlyAbnormalCurveOn (modelPsi b) (modelMetric a α)
          (annihilatorOneForm modelBaseOpens (modelPsi b) (contDiff_modelPsi b).contDiffOn)
          modelGamma (Icc (-ε) ε) ∧
        (∀ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens,
          ¬ IsNonDegenerateAbnormalLiftAt (modelFrame b 0) (modelFrame b 1) modelGamma lam 0) := by
  obtain ⟨ε, hε0, hε1, hgeo⟩ := exists_eps_isSubRiemannianGeodesicOn_modelGamma hb_le hb_even
  refine ⟨ε, hε0, hε1, fun α hα hα0 ↦ ⟨hgeo α hα, ?_, ?_⟩⟩
  · exact (isStrictlyAbnormalCurveOn_modelGamma_Icc_iff a b hα (by linarith) (by linarith)
      hε1).mpr ⟨0, ⟨by linarith, hε0.le⟩, hα0⟩
  · exact not_isNonDegenerateAbnormalLiftAt_modelGamma_zero hb_pos

/-- Sharp `b = 10` strictly abnormal geodesic specialization: for every `a ≥ 5` and `α ≡ 1`, there
exists `ε ∈ (0, 1)` such that `modelGamma|_{[-ε, ε]}` is a strictly abnormal sub-Riemannian
geodesic for `(modelBaseOpens, modelPsi 10, modelMetric a (fun _ ↦ 1))` with interior Lie-bracket
degeneracy at `t = 0`. -/
theorem example_b_eq_ten_strictlyAbnormal_geodesic_of_ge_five {a : ℕ} (ha : 5 ≤ a) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi 10) (modelMetric a (fun _ ↦ 1))
        modelGamma (Icc (-ε) ε) ∧
      IsStrictlyAbnormalCurveOn (modelPsi 10) (modelMetric a (fun _ ↦ 1))
        (annihilatorOneForm modelBaseOpens (modelPsi 10) (contDiff_modelPsi 10).contDiffOn)
        modelGamma (Icc (-ε) ε) ∧
      (∀ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens,
        ¬ IsNonDegenerateAbnormalLiftAt (modelFrame 10 0) (modelFrame 10 1) modelGamma lam 0) := by
  obtain ⟨ε, hε0, hε1, hall⟩ :=
    exists_eps_strictlyAbnormal_geodesic_degenerate_modelGamma (a := a) (b := 10)
      (by norm_num) (by omega) ⟨5, rfl⟩
  exact ⟨ε, hε0, hε1, hall (fun _ ↦ 1) isSmoothAlpha_const_one one_ne_zero⟩

/-- Concrete `b = 10`, `α ≡ 1` dichotomy for `modelGamma`: for every `a ≥ 20`, there exists
`ε ∈ (0, 1)` such that `modelGamma|_{[-ε, ε]}` is a strictly abnormal sub-Riemannian geodesic for
`modelMetric a (fun _ ↦ 1)` with interior Lie-bracket degeneracy at `t = 0`, while for `a = 1`,
`modelGamma` is not locally a sub-Riemannian geodesic on `(-1, 1)` for
`modelMetric 1 (fun _ ↦ 1)`. -/
theorem example_b_eq_ten_strictlyAbnormal_and_nonMinimality :
    (∀ a : ℕ, 20 ≤ a →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi 10) (modelMetric a (fun _ ↦ 1))
          modelGamma (Icc (-ε) ε) ∧
        IsStrictlyAbnormalCurveOn (modelPsi 10) (modelMetric a (fun _ ↦ 1))
          (annihilatorOneForm modelBaseOpens (modelPsi 10) (contDiff_modelPsi 10).contDiffOn)
          modelGamma (Icc (-ε) ε) ∧
        (∀ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens,
          ¬ IsNonDegenerateAbnormalLiftAt (modelFrame 10 0) (modelFrame 10 1) modelGamma lam 0)) ∧
    ¬ IsLocallySubRiemannianGeodesicOn modelBaseOpens (modelPsi 10)
        (modelMetric 1 (fun _ ↦ 1)) modelGamma (Ioo (-1 : ℝ) 1) :=
  ⟨fun _ ha ↦ example_b_eq_ten_strictlyAbnormal_geodesic_of_ge_five (by omega),
    not_isLocallySubRiemannianGeodesicOn_modelGamma_ten_one⟩

/-- Metric dependence of strictly abnormal geodesics: on the fixed rank-`2` cylinder distribution
`(modelBaseOpens, modelPsi 10)`, there exist two smooth vertically invariant horizontal metrics
`g₁, g₂` and `ε ∈ (0, 1)` such that `modelGamma` is a strictly abnormal sub-Riemannian geodesic
on `[-ε, ε]` (with interior degeneracy at `t = 0`) for `g₁`, yet fails to be locally a
sub-Riemannian geodesic on `(-1, 1)` for `g₂`. -/
theorem exists_metric_change_destroying_strictlyAbnormal_geodesic :
    ∃ (g₁ g₂ : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (ε : ℝ),
      IsSmoothHorizMetricOn modelBaseOpens g₁ ∧ IsMetricVerticalInvariantOn modelBaseOpens g₁ ∧
      IsSmoothHorizMetricOn modelBaseOpens g₂ ∧ IsMetricVerticalInvariantOn modelBaseOpens g₂ ∧
      0 < ε ∧ ε < 1 ∧
      IsSubRiemannianGeodesicOn modelBaseOpens (modelPsi 10) g₁ modelGamma (Icc (-ε) ε) ∧
      IsStrictlyAbnormalCurveOn (modelPsi 10) g₁
        (annihilatorOneForm modelBaseOpens (modelPsi 10) (contDiff_modelPsi 10).contDiffOn)
        modelGamma (Icc (-ε) ε) ∧
      (∀ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) modelManifoldOpens,
        ¬ IsNonDegenerateAbnormalLiftAt (modelFrame 10 0) (modelFrame 10 1) modelGamma lam 0) ∧
      ¬ IsLocallySubRiemannianGeodesicOn modelBaseOpens (modelPsi 10) g₂
          modelGamma (Ioo (-1 : ℝ) 1) := by
  obtain ⟨hpos, hneg⟩ := example_b_eq_ten_strictlyAbnormal_and_nonMinimality
  obtain ⟨ε, hε0, hε1, hgeo, habn, hdeg⟩ := hpos 20 le_rfl
  exact ⟨modelMetric 20 (fun _ ↦ 1), modelMetric 1 (fun _ ↦ 1), ε,
    isSmoothHorizMetricOn_modelMetric 20 isSmoothAlpha_const_one,
    isMetricVerticalInvariantOn_modelMetric 20 (fun _ ↦ 1),
    isSmoothHorizMetricOn_modelMetric 1 isSmoothAlpha_const_one,
    isMetricVerticalInvariantOn_modelMetric 1 (fun _ ↦ 1),
    hε0, hε1, hgeo, habn, hdeg, hneg⟩

end Papers.arxiv_2505_11284
