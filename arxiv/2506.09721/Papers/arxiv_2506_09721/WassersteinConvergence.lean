module

/- Source paper attribution (adapted work):
   Title: Generative Models for Parameter Space Reduction applied to Reduced Order Modelling
   Creators: Guglielmo Padula, Gianluigi Rozza
   Source: arXiv:2506.09721 (v1, 2025-06-11), https://arxiv.org/abs/2506.09721
   Copyright: Copyright © 2025 Guglielmo Padula, Gianluigi Rozza
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied. -/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# 1-Wasserstein Distance, Convergence Criteria, and Disjoint-Support Stability

Formalization of Section 1.1 (part 2: 1-Wasserstein distance on `Prob(ℝⁿ)`, mean-difference lower
bound, convergence proposition, and the WGAN parallel-lines disjoint-support example) of Guglielmo
Padula and Gianluigi Rozza, *Generative Models for Parameter Space Reduction applied to Reduced
Order Modelling* (`arXiv:2506.09721v1`, `authorsample.tex`, lines
121–152), under standard Lean axioms.

## Main declarations

- **1-Wasserstein distance on Euclidean spaces**: `MeasureTheory.euclidWassersteinOne`,
  `MeasureTheory.euclidWassersteinOne_def`, `MeasureTheory.euclidWassersteinOne_nonneg`,
  `MeasureTheory.euclidWassersteinOne_comm`, `MeasureTheory.euclidWassersteinOne_self`,
  `MeasureTheory.wassersteinEDist_one_euclid_ne_top`, `MeasureTheory.euclidWassersteinOne_triangle`,
  `MeasureTheory.euclidWassersteinOne_eq_zero_iff`,
  `MeasureTheory.euclidWassersteinOne_eq_wassersteinSpace_dist`,
  `MeasureTheory.dist_wassersteinSpace_eq_euclidWassersteinOne`,
  `MeasureTheory.wassersteinEDist_one_euclid_eq_iInf`,
  `MeasureTheory.euclidWassersteinOne_eq_toReal_iInf`,
  `MeasureTheory.euclidWassersteinOne_eq_sInf`,
  `MeasureTheory.euclidWassersteinOne_eq_iInf_subtype`,
  `MeasureTheory.euclidWassersteinOne_le_integral_of_isCoupling`,
  `MeasureTheory.le_euclidWassersteinOne_of_isCoupling`.
- **Mean-difference lower bound**: `MeasureTheory.integrable_id_of_hasFiniteMoment_one`,
  `MeasureTheory.norm_integral_sub_le_euclidWassersteinOne`,
  `MeasureTheory.abs_integral_sub_le_wassersteinOne`,
  `MeasureTheory.abs_integral_sub_le_euclidWassersteinOne_fin_one`.
- **Convergence proposition, errata counterexample, and sharp repairs**:
  `MeasureTheory.tendsto_integral_bounded_or_lipschitz_iff_tendsto_euclidWassersteinOne`,
  `MeasureTheory.errata_tendsto_js_and_kl_not_tendsto_euclidWassersteinOne`,
  `MeasureTheory.euclidWassersteinOne_le_mul_etvDist_of_closedBall`,
  `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_jensenShannonDiv_of_boundedSupport`,
  `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_boundedSupport`,
  `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_hasTransportEntropy`,
  `MeasureTheory.hasTransportEntropy_multivariateGaussian_zero_one`.
- **WGAN parallel-lines disjoint-support example**: `MeasureTheory.wganParallelLineMeasure`,
  `MeasureTheory.wganParallelLineMeasure_def`,
  `MeasureTheory.instIsProbabilityMeasureWganParallelLineMeasure`,
  `MeasureTheory.hasFiniteMoment_wganParallelLineMeasure`,
  `MeasureTheory.wganParallelLineMeasure_not_absolutelyContinuous`,
  `MeasureTheory.klDiv_wganParallelLineMeasure_eq_top`,
  `MeasureTheory.euclidWassersteinOne_wganParallelLineMeasure`,
  `MeasureTheory.euclidWassersteinOne_wganParallelLineMeasure_zero`,
  `MeasureTheory.tendsto_euclidWassersteinOne_wganParallelLineMeasure_and_klDiv_eq_top`.

## Source correspondence

- `authorsample.tex`, lines 123–126 (Definition of Wasserstein Distance):
  `MeasureTheory.euclidWassersteinOne` and its divergence/metric/coupling API.
- `authorsample.tex`, line 132:
  `MeasureTheory.norm_integral_sub_le_euclidWassersteinOne`,
  `MeasureTheory.abs_integral_sub_le_wassersteinOne`,
  `MeasureTheory.abs_integral_sub_le_euclidWassersteinOne_fin_one`.
- `authorsample.tex`, lines 136–146 (Unnumbered Convergence Proposition):
  - Bullet 1:
    `MeasureTheory.tendsto_integral_bounded_or_lipschitz_iff_tendsto_euclidWassersteinOne`.
  - Bullets 2–3 counterexample:
    `MeasureTheory.errata_tendsto_js_and_kl_not_tendsto_euclidWassersteinOne`.
  - Bullets 2–3 repairs:
    `MeasureTheory.euclidWassersteinOne_le_mul_etvDist_of_closedBall`,
    `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_jensenShannonDiv_of_boundedSupport`,
    `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_boundedSupport`,
    `MeasureTheory.tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_hasTransportEntropy`.
- `authorsample.tex`, line 151 (WGAN parallel-lines example):
  `MeasureTheory.wganParallelLineMeasure`, `MeasureTheory.klDiv_wganParallelLineMeasure_eq_top`,
  `MeasureTheory.euclidWassersteinOne_wganParallelLineMeasure`,
  `MeasureTheory.tendsto_euclidWassersteinOne_wganParallelLineMeasure_and_klDiv_eq_top`.

## Formalization Notes

1. **Unbounded-domain discrepancy in Bullets 2 and 3 (`authorsample.tex`, lines 136–146,
   `arXiv:2506.09721v1`)**: The unnumbered proposition omits the compact-domain assumption from the
   cited WGAN Theorem 2. On all of `ℝⁿ` (`n ≥ 1`), even with finite first moments and mutual
   absolute continuity `P_m ≪ P₁` and `P₁ ≪ P_m`, convergence `D_JS(P_m, P₁) → 0` and
   `D_KL(P₁, P_m) → 0` does not imply `W₁(P_m, P₁) → 0`
   (`errata_tendsto_js_and_kl_not_tendsto_euclidWassersteinOne`). Under uniform bounded support on a
   closed ball of radius `R`, `W₁(P_m, P₁) ≤ R ‖P_m - P₁‖_TV`, repairing both bullets; on
   unbounded `ℝⁿ`, Marton's transportation–entropy inequality `HasTransportEntropy P₁ c` repairs
   convergence from `D_KL(P_m, P₁) → 0`.
2. **Absolute-continuity orientation and minor notation typos (`authorsample.tex`, lines 138–143,
   `arXiv:2506.09721v1`)**: Bullet 3 states `D_KL(P₁, P_m) → 0` under `P_m ≪ P₁`, whereas
   finiteness of `D_KL(P₁, P_m)` requires `P₁ ≪ P_m`. Line 138 also writes `∀ n ∈ ℕ` for `∀ m ∈ ℕ`,
   and lines 141–143 write `P` for `P₁`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_09721

/-! ### 1. 1-Wasserstein distance on Euclidean spaces -/

section EuclidWassersteinOne

/-- The 1-Wasserstein distance `W₁(P₁, P₂)` on `EuclideanSpace ℝ (Fin n)`, defined as the real
value of `TauCeti.wassersteinEDist 1 P₁ P₂`. -/
def euclidWassersteinOne {n : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (TauCeti.wassersteinEDist 1 P₁ P₂).toReal

/-- Definitional formula for `MeasureTheory.euclidWassersteinOne`. -/
theorem euclidWassersteinOne_def {n : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    euclidWassersteinOne P₁ P₂ = (TauCeti.wassersteinEDist 1 P₁ P₂).toReal := by
  rw [euclidWassersteinOne]

/-- The 1-Wasserstein distance on `EuclideanSpace ℝ (Fin n)` is nonnegative. -/
theorem euclidWassersteinOne_nonneg {n : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ euclidWassersteinOne P₁ P₂ :=
  ENNReal.toReal_nonneg

/-- Symmetry of the 1-Wasserstein distance on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclidWassersteinOne_comm {n : ℕ} (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    euclidWassersteinOne P₁ P₂ = euclidWassersteinOne P₂ P₁ := by
  rw [euclidWassersteinOne_def, euclidWassersteinOne_def,
    TauCeti.wassersteinEDist_comm measurable_edist]

/-- The 1-Wasserstein distance from any measure to itself vanishes. -/
@[simp]
theorem euclidWassersteinOne_self {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    euclidWassersteinOne P P = 0 := by
  rw [euclidWassersteinOne_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Probability measures on `EuclideanSpace ℝ (Fin n)` with finite first moments lie at finite
1-Wasserstein extended distance. -/
theorem wassersteinEDist_one_euclid_ne_top {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    hP₁).1 hP₂

/-- Triangle inequality for `euclidWassersteinOne` on probability measures with finite first
moments. -/
theorem euclidWassersteinOne_triangle {n : ℕ}
    (P₁ P₂ P₃ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂)
    (hP₃ : TauCeti.HasFiniteMoment 1 P₃) :
    euclidWassersteinOne P₁ P₃ ≤ euclidWassersteinOne P₁ P₂ + euclidWassersteinOne P₂ P₃ := by
  have h12 : TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
    wassersteinEDist_one_euclid_ne_top hP₁ hP₂
  have h23 : TauCeti.wassersteinEDist 1 P₂ P₃ ≠ ⊤ :=
    wassersteinEDist_one_euclid_ne_top hP₂ hP₃
  rw [euclidWassersteinOne_def, euclidWassersteinOne_def, euclidWassersteinOne_def,
    ← ENNReal.toReal_add h12 h23]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12, h23⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl P₁ P₂ P₃)

/-- Identity of indiscernibles: for probability measures on `EuclideanSpace ℝ (Fin n)` with finite
first moments, `euclidWassersteinOne P₁ P₂ = 0` if and only if `P₁ = P₂`. -/
theorem euclidWassersteinOne_eq_zero_iff {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    euclidWassersteinOne P₁ P₂ = 0 ↔ P₁ = P₂ := by
  have hne : TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
    wassersteinEDist_one_euclid_ne_top hP₁ hP₂
  rw [euclidWassersteinOne_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne]
  exact TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top P₁ P₂

/-- Bridge from `euclidWassersteinOne` to the metric distance on
`TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin n))`. -/
theorem euclidWassersteinOne_eq_wassersteinSpace_dist {n : ℕ}
    (P₁ P₂ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin n))) :
    euclidWassersteinOne ((P₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n)))
      ((P₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) = dist P₁ P₂ :=
  (TauCeti.WassersteinSpace.dist_def P₁ P₂).symm

/-- Bridge from `dist` on `TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin n))` to
`euclidWassersteinOne`. -/
theorem dist_wassersteinSpace_eq_euclidWassersteinOne {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    dist (TauCeti.WassersteinSpace.mk ⟨P₁, inferInstance⟩ hP₁)
      (TauCeti.WassersteinSpace.mk ⟨P₂, inferInstance⟩ hP₂) =
      euclidWassersteinOne P₁ P₂ := by
  have h1 : ((TauCeti.WassersteinSpace.mk ⟨P₁, inferInstance⟩ hP₁ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) = P₁ := by
    rw [show (TauCeti.WassersteinSpace.mk ⟨P₁, inferInstance⟩ hP₁ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) = ⟨P₁, inferInstance⟩ from
      TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  have h2 : ((TauCeti.WassersteinSpace.mk ⟨P₂, inferInstance⟩ hP₂ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) = P₂ := by
    rw [show (TauCeti.WassersteinSpace.mk ⟨P₂, inferInstance⟩ hP₂ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) = ⟨P₂, inferInstance⟩ from
      TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  rw [TauCeti.WassersteinSpace.dist_def, h1, h2, euclidWassersteinOne_def]

private lemma integrable_norm_sub_of_isCoupling {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ P₁ P₂) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖) γ := by
  have hfin : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.2 - z.1) 1 γ :=
    TauCeti.memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ hP₁) (hγ.snd_eq ▸ hP₂)
  simpa only [norm_sub_rev] using (memLp_one_iff_integrable.1 hmem).norm

private lemma lintegral_edist_eq_ofReal_integral_norm_sub {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ P₁ P₂) :
    ∫⁻ z, edist z.1 z.2 ∂γ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ) := by
  have hint := integrable_norm_sub_of_isCoupling hP₁ hP₂ hγ
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
  refine lintegral_congr fun z ↦ ?_
  rw [edist_dist, dist_eq_norm]

/-- Extended coupling infimum formula for `TauCeti.wassersteinEDist 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem wassersteinEDist_one_euclid_eq_iInf {n : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    TauCeti.wassersteinEDist 1 P₁ P₂ =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (_ : TauCeti.IsCoupling γ P₁ P₂), ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ) := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, TauCeti.transportCost_def]
  refine iInf_congr fun γ ↦ ?_
  by_cases hγ : TauCeti.IsCoupling γ P₁ P₂
  · simp [hγ, lintegral_edist_eq_ofReal_integral_norm_sub hP₁ hP₂ hγ]
  · simp [hγ]

/-- Coupling infimum formula for `euclidWassersteinOne` via `.toReal` of the extended coupling
infimum. -/
theorem euclidWassersteinOne_eq_toReal_iInf {n : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    euclidWassersteinOne P₁ P₂ =
      (⨅ (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (_ : TauCeti.IsCoupling γ P₁ P₂), ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ)).toReal := by
  rw [euclidWassersteinOne_def, wassersteinEDist_one_euclid_eq_iInf P₁ P₂ hP₁ hP₂]

/-- Every coupling `γ` of `P₁` and `P₂` bounds `euclidWassersteinOne P₁ P₂` from above by its
expected Euclidean displacement `∫ z, ‖z.1 - z.2‖ ∂γ`. -/
theorem euclidWassersteinOne_le_integral_of_isCoupling {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ P₁ P₂) :
    euclidWassersteinOne P₁ P₂ ≤ ∫ z, ‖z.1 - z.2‖ ∂γ := by
  have hle : TauCeti.wassersteinEDist 1 P₁ P₂ ≤ ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ) := by
    rw [wassersteinEDist_one_euclid_eq_iInf P₁ P₂ hP₁ hP₂]
    exact iInf₂_le γ hγ
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ norm_nonneg _) hle

/-- A real lower bound holding on every coupling `γ` of `P₁` and `P₂` bounds
`euclidWassersteinOne P₁ P₂` from below. -/
theorem le_euclidWassersteinOne_of_isCoupling {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) {c : ℝ}
    (hc : ∀ γ, TauCeti.IsCoupling γ P₁ P₂ → c ≤ ∫ z, ‖z.1 - z.2‖ ∂γ) :
    c ≤ euclidWassersteinOne P₁ P₂ := by
  have hle : ENNReal.ofReal c ≤ TauCeti.wassersteinEDist 1 P₁ P₂ := by
    rw [wassersteinEDist_one_euclid_eq_iInf P₁ P₂ hP₁ hP₂]
    exact le_iInf₂ fun γ hγ ↦ ENNReal.ofReal_le_ofReal (hc γ hγ)
  by_cases hc0 : 0 ≤ c
  · exact (ENNReal.ofReal_le_iff_le_toReal (wassersteinEDist_one_euclid_ne_top hP₁ hP₂)).1 hle
  · exact (le_of_lt (not_le.1 hc0)).trans (euclidWassersteinOne_nonneg P₁ P₂)

/-- Real `sInf` coupling characterization of `euclidWassersteinOne` matching the Kantorovich
formulation on `Prob(ℝⁿ)`. -/
theorem euclidWassersteinOne_eq_sInf {n : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    euclidWassersteinOne P₁ P₂ =
      sInf ((fun γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ∫ z, ‖z.1 - z.2‖ ∂γ) '' {γ | TauCeti.IsCoupling γ P₁ P₂}) := by
  have hne : ((fun γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      ∫ z, ‖z.1 - z.2‖ ∂γ) '' {γ | TauCeti.IsCoupling γ P₁ P₂}).Nonempty :=
    ⟨_, P₁.prod P₂, TauCeti.isCoupling_prod P₁ P₂, rfl⟩
  have hbdd : BddBelow ((fun γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      ∫ z, ‖z.1 - z.2‖ ∂γ) '' {γ | TauCeti.IsCoupling γ P₁ P₂}) :=
    ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact integral_nonneg fun _ ↦ norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact euclidWassersteinOne_le_integral_of_isCoupling hP₁ hP₂ hγ
  · exact le_euclidWassersteinOne_of_isCoupling hP₁ hP₂ fun γ hγ ↦
      csInf_le hbdd ⟨γ, hγ, rfl⟩

/-- Subtype-infimum coupling characterization of `euclidWassersteinOne`. -/
theorem euclidWassersteinOne_eq_iInf_subtype {n : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    euclidWassersteinOne P₁ P₂ =
      ⨅ γ : {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) //
        TauCeti.IsCoupling γ P₁ P₂}, ∫ z, ‖z.1 - z.2‖ ∂γ.1 := by
  rw [euclidWassersteinOne_eq_sInf P₁ P₂ hP₁ hP₂, iInf]
  congr 1
  ext r
  simp

end EuclidWassersteinOne

/-! ### 2. Mean-difference lower bound -/

section MeanLowerBound

/-- Any finite measure on `EuclideanSpace ℝ (Fin n)` with finite first moment makes the identity
map `a ↦ a` Bochner integrable. -/
theorem integrable_id_of_hasFiniteMoment_one {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment 1 P) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ a) P :=
  memLp_one_iff_integrable.1 hP.memLp_id

private lemma norm_integral_sub_le_wassersteinEDist_one_toReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {P₁ P₂ : Measure E} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    ‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖ ≤ (TauCeti.wassersteinEDist 1 P₁ P₂).toReal := by
  have hi₁ : Integrable (fun a : E ↦ a) P₁ := memLp_one_iff_integrable.1 hP₁.memLp_id
  have hi₂ : Integrable (fun a : E ↦ a) P₂ := memLp_one_iff_integrable.1 hP₂.memLp_id
  have hW_ne : TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hP₁).1 hP₂
  suffices hED : ENNReal.ofReal ‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖ ≤
      TauCeti.wassersteinEDist 1 P₁ P₂ by
    exact (ENNReal.ofReal_le_iff_le_toReal hW_ne).1 hED
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have hprob : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hi_fst : Integrable (fun z : E × E ↦ z.1) γ := hγ.integrable_comp_fst hi₁
  have hi_snd : Integrable (fun z : E × E ↦ z.2) γ := hγ.integrable_comp_snd hi₂
  have hfst_eq : ∫ z : E × E, z.1 ∂γ = ∫ a, a ∂P₁ :=
    hγ.integral_comp_fst aestronglyMeasurable_id
  have hsnd_eq : ∫ z : E × E, z.2 ∂γ = ∫ a, a ∂P₂ :=
    hγ.integral_comp_snd aestronglyMeasurable_id
  have hdiff : (∫ a, a ∂P₁) - (∫ a, a ∂P₂) = ∫ z : E × E, (z.1 - z.2) ∂γ := by
    rw [← hfst_eq, ← hsnd_eq, integral_sub hi_fst hi_snd]
  have hnorm : ‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖ ≤ ∫ z : E × E, ‖z.1 - z.2‖ ∂γ := by
    rw [hdiff]
    exact norm_integral_le_integral_norm _
  have hint_norm : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) γ := (hi_fst.sub hi_snd).norm
  calc ENNReal.ofReal ‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖
      ≤ ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ∂γ) := ENNReal.ofReal_le_ofReal hnorm
    _ = ∫⁻ z : E × E, ENNReal.ofReal ‖z.1 - z.2‖ ∂γ :=
        ofReal_integral_eq_lintegral_ofReal hint_norm (.of_forall fun _ ↦ norm_nonneg _)
    _ = ∫⁻ z : E × E, edist z.1 z.2 ∂γ := lintegral_congr fun z ↦ by rw [edist_dist, dist_eq_norm]

/-- **Mean-difference lower bound (`W₁` controls the distance between means)**: for probability
measures `P₁` and `P₂` on `EuclideanSpace ℝ (Fin n)` with finite first moments,
`‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖ ≤ euclidWassersteinOne P₁ P₂`. -/
theorem norm_integral_sub_le_euclidWassersteinOne {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    ‖(∫ a, a ∂P₁) - (∫ a, a ∂P₂)‖ ≤ euclidWassersteinOne P₁ P₂ :=
  norm_integral_sub_le_wassersteinEDist_one_toReal hP₁ hP₂

/-- One-dimensional specialization of the mean-difference lower bound on `ℝ`. -/
theorem abs_integral_sub_le_wassersteinOne {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    |(∫ a : ℝ, a ∂P₁) - (∫ a : ℝ, a ∂P₂)| ≤ (TauCeti.wassersteinEDist 1 P₁ P₂).toReal := by
  simpa only [Real.norm_eq_abs] using norm_integral_sub_le_wassersteinEDist_one_toReal hP₁ hP₂

/-- Coordinate specialization of the mean-difference lower bound on `EuclideanSpace ℝ (Fin 1)`. -/
theorem abs_integral_sub_le_euclidWassersteinOne_fin_one
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : TauCeti.HasFiniteMoment 1 P₁)
    (hP₂ : TauCeti.HasFiniteMoment 1 P₂) :
    |(∫ a : EuclideanSpace ℝ (Fin 1), a 0 ∂P₁) -
        (∫ a : EuclideanSpace ℝ (Fin 1), a 0 ∂P₂)| ≤
      euclidWassersteinOne P₁ P₂ := by
  have hi₁ : Integrable (fun a : EuclideanSpace ℝ (Fin 1) ↦ a) P₁ :=
    integrable_id_of_hasFiniteMoment_one hP₁
  have hi₂ : Integrable (fun a : EuclideanSpace ℝ (Fin 1) ↦ a) P₂ :=
    integrable_id_of_hasFiniteMoment_one hP₂
  have hc₁ : ∫ a : EuclideanSpace ℝ (Fin 1), a 0 ∂P₁ =
      (∫ a : EuclideanSpace ℝ (Fin 1), a ∂P₁) 0 := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hi₁)
  have hc₂ : ∫ a : EuclideanSpace ℝ (Fin 1), a 0 ∂P₂ =
      (∫ a : EuclideanSpace ℝ (Fin 1), a ∂P₂) 0 := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hi₂)
  rw [hc₁, hc₂, ← PiLp.sub_apply]
  exact (PiLp.norm_apply_le _ 0).trans (norm_integral_sub_le_euclidWassersteinOne hP₁ hP₂)

end MeanLowerBound

/-! ### 3. Convergence proposition, errata counterexamples, and sharp repairs -/

section ConvergenceProposition

private lemma isBounded_range_boundedContinuousFunction {E : Type*} [PseudoMetricSpace E]
    (g : BoundedContinuousFunction E ℝ) :
    Bornology.IsBounded (Set.range g) :=
  Metric.isBounded_iff.2 ⟨2 * ‖g‖, fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ by
    rw [← hx, ← hy, Real.dist_eq]
    calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm x) (g.norm_coe_le_norm y)
      _ = 2 * ‖g‖ := by ring⟩

/-- **Two-way convergence characterization (Bullet 1)**: for probability measures on
`EuclideanSpace ℝ (Fin n)` with finite first moments, convergence of expectations against all
continuous functions that are either bounded or Lipschitz is equivalent to `W₁(P m, P₁) → 0`. -/
theorem tendsto_integral_bounded_or_lipschitz_iff_tendsto_euclidWassersteinOne {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} {P : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P₁] [∀ m, IsProbabilityMeasure (P m)]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) (hP : ∀ m, TauCeti.HasFiniteMoment 1 (P m)) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        (Bornology.IsBounded (Set.range f) ∨ ∃ K : ℝ≥0, LipschitzWith K f) →
        Tendsto (fun m ↦ ∫ a, f a ∂P m) atTop (𝓝 (∫ a, f a ∂P₁))) ↔
      Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  constructor
  · intro hf
    let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ (P m).toProbabilityMeasure
    let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := P₁.toProbabilityMeasure
    have hweak : Tendsto μs atTop (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      exact hf g g.continuous (Or.inl (isBounded_range_boundedContinuousFunction g))
    have hdist_P : Tendsto (fun m ↦ ∫ a, dist a 0 ∂P m) atTop (𝓝 (∫ a, dist a 0 ∂P₁)) :=
      hf (fun a ↦ dist a 0) (continuous_id.dist continuous_const)
        (Or.inr ⟨1, LipschitzWith.dist_left 0⟩)
    have hcoe_m (m : ℕ) : (μs m : Measure (EuclideanSpace ℝ (Fin n))) = P m := rfl
    have hcoe : (μ : Measure (EuclideanSpace ℝ (Fin n))) = P₁ := rfl
    have hdist : Tendsto
        (fun m ↦ ∫ a, dist a 0 ^ (1 : ℝ≥0∞).toReal
          ∂(μs m : Measure (EuclideanSpace ℝ (Fin n))))
        atTop
        (𝓝 (∫ a, dist a 0 ^ (1 : ℝ≥0∞).toReal
          ∂(μ : Measure (EuclideanSpace ℝ (Fin n))))) := by
      simp_rw [hcoe_m, hcoe, ENNReal.toReal_one, Real.rpow_one]
      exact hdist_P
    have hW : Tendsto (fun m ↦ TauCeti.wassersteinEDist 1 (P m) P₁) atTop (𝓝 0) :=
      tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow one_ne_zero ENNReal.one_ne_top
        hweak 0 hP₁ (.of_forall hP) hdist
    have htoReal : Tendsto (fun m ↦ (TauCeti.wassersteinEDist 1 (P m) P₁).toReal) atTop
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW
    simpa only [euclidWassersteinOne_def, ENNReal.toReal_zero] using htoReal
  · intro hW f hfc hcond
    have hbound : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f y‖ ≤ C * (1 + dist y 0 ^ (1 : ℝ≥0∞).toReal) := by
      rcases hcond with hbdd | ⟨K, hK⟩
      · obtain ⟨C, hC⟩ := hbdd.exists_norm_le
        refine ⟨max C 0, fun y ↦ ?_⟩
        have h1 : 1 ≤ 1 + dist y 0 ^ (1 : ℝ≥0∞).toReal := by
          simp only [ENNReal.toReal_one, Real.rpow_one]
          linarith [dist_nonneg (x := y) (y := (0 : EuclideanSpace ℝ (Fin n)))]
        calc ‖f y‖ ≤ C := hC (f y) ⟨y, rfl⟩
          _ ≤ max C 0 := le_max_left C 0
          _ ≤ max C 0 * (1 + dist y 0 ^ (1 : ℝ≥0∞).toReal) :=
              le_mul_of_one_le_right (le_max_right C 0) h1
      · refine ⟨‖f 0‖ + (K : ℝ), fun y ↦ ?_⟩
        have hdist : ‖f y - f 0‖ ≤ (K : ℝ) * dist y 0 := by
          simpa only [dist_eq_norm] using hK.dist_le_mul y 0
        have h1 : ‖f y‖ ≤ ‖f 0‖ + (K : ℝ) * dist y 0 := by
          have := norm_add_le (f y - f 0) (f 0)
          rw [sub_add_cancel] at this
          linarith
        have hy0 : 0 ≤ dist y 0 := dist_nonneg
        simp only [ENNReal.toReal_one, Real.rpow_one]
        nlinarith [norm_nonneg (f 0), K.coe_nonneg]
    obtain ⟨C, hC⟩ := hbound
    exact tendsto_integral_of_tendsto_wassersteinEDist_toReal le_rfl ENNReal.one_ne_top
      (.of_forall fun m ↦ inferInstance) (.of_forall hP) hP₁ hW 0 zero_le_one le_rfl hfc hC

section Counterexample

private lemma hasFiniteMoment_one_multivariateGaussian {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.HasFiniteMoment 1 (multivariateGaussian m S) := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  have hid : MemLp id 1 (multivariateGaussian m S) := IsGaussian.memLp_id _ 1 ENNReal.one_ne_top
  exact (memLp_congr_eNorm hid.aestronglyMeasurable measurable_edist_right.aestronglyMeasurable
    (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).1 hid

private lemma rnDeriv_le_ofReal_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {c : ℝ} (hc : 0 ≤ c) (hle : μ ≤ ENNReal.ofReal c • ν) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c := by
  let A : Set α := {x | ENNReal.ofReal c < μ.rnDeriv ν x}
  let Ak : ℕ → Set α :=
    fun k ↦ {x | ENNReal.ofReal c + ENNReal.ofReal (((k : ℝ) + 1)⁻¹) ≤ μ.rnDeriv ν x}
  have hAk_meas (k : ℕ) : MeasurableSet (Ak k) :=
    measurableSet_le measurable_const (Measure.measurable_rnDeriv μ ν)
  have hA_eq : A = ⋃ k : ℕ, Ak k := by
    ext x
    simp only [A, Ak, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      by_cases htop : μ.rnDeriv ν x = ⊤
      · refine ⟨0, ?_⟩
        rw [htop]
        exact le_top
      · have hlt : c < (μ.rnDeriv ν x).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hc htop).1 hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        refine ⟨k, ?_⟩
        have hk' : c + ((k : ℝ) + 1)⁻¹ ≤ (μ.rnDeriv ν x).toReal := by
          rw [one_div] at hk
          linarith
        calc ENNReal.ofReal c + ENNReal.ofReal (((k : ℝ) + 1)⁻¹)
            = ENNReal.ofReal (c + ((k : ℝ) + 1)⁻¹) :=
              (ENNReal.ofReal_add hc (by positivity)).symm
          _ ≤ ENNReal.ofReal (μ.rnDeriv ν x).toReal := ENNReal.ofReal_le_ofReal hk'
          _ = μ.rnDeriv ν x := ENNReal.ofReal_toReal htop
    · rintro ⟨k, hk⟩
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) :=
        ENNReal.ofReal_pos.2 (by positivity)
      exact lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos.ne') hk
  have hνAk (k : ℕ) : ν (Ak k) = 0 := by
    by_contra hpos
    have hfin : ν (Ak k) ≠ ⊤ := measure_ne_top ν _
    have hlow : (ENNReal.ofReal c + ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) * ν (Ak k) ≤ μ (Ak k) := by
      rw [← Measure.setLIntegral_rnDeriv hμν (Ak k), ← setLIntegral_const (Ak k)]
      exact setLIntegral_mono' (hAk_meas k) fun _ hx ↦ hx
    have hup : μ (Ak k) ≤ ENNReal.ofReal c * ν (Ak k) := hle (Ak k)
    have hmul := (ENNReal.mul_le_mul_iff_left hpos hfin).1 (hlow.trans hup)
    have hlt := ENNReal.lt_add_right (a := ENNReal.ofReal c) (b := ENNReal.ofReal (((k : ℝ) + 1)⁻¹))
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact (not_le_of_gt hlt) hmul
  have hνA : ν A = 0 := by
    rw [hA_eq]
    exact measure_iUnion_null hνAk
  have hae : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal c := by
    rw [ae_iff]
    simpa only [A, not_le] using hνA
  filter_upwards [hae] with x hx
  exact ENNReal.toReal_le_of_le_ofReal hc hx

private lemma klDiv_le_ofReal_log_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) {c : ℝ} (hc1 : 1 ≤ c) (hle : μ ≤ ENNReal.ofReal c • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log c) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hae : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c := rnDeriv_le_ofReal_of_le_smul hμν hc0.le hle
  have hbound_ae : ∀ᵐ x ∂ν, klFun (μ.rnDeriv ν x).toReal ≤
      (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal := by
    filter_upwards [hae] with x hx
    rw [klFun_apply]
    rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · have hlog : Real.log (μ.rnDeriv ν x).toReal ≤ Real.log c := Real.log_le_log hpos hx
      linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  have htop_ae : ∀ᵐ x ∂ν, klFun (μ.rnDeriv ν x).toReal ≤ c * Real.log c + 1 := by
    filter_upwards [hae] with x hx
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
    have h1 : (μ.rnDeriv ν x).toReal * Real.log c ≤ c * Real.log c :=
      mul_le_mul_of_nonneg_right hx hlogc
    have h2 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    rcases h2.eq_or_lt with h0 | hpos
    · rw [klFun_apply, ← h0, zero_mul, zero_add, sub_zero]
      exact le_add_of_nonneg_left (mul_nonneg hc0.le hlogc)
    · have hlog : Real.log (μ.rnDeriv ν x).toReal ≤ Real.log c := Real.log_le_log hpos hx
      rw [klFun_apply]
      nlinarith
  have hint_kl : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
    have hmeas : Measurable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) :=
      measurable_klFun.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    refine (integrable_const (c * Real.log c + 1)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [htop_ae] with x hx
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact hx
  have hint_llr : Integrable (llr μ ν) μ := (integrable_klFun_rnDeriv_iff hμν).1 hint_kl
  have hint_rn : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hint_rhs : Integrable (fun x ↦
      (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ν :=
    ((hint_rn.mul_const (Real.log c)).add (integrable_const 1)).sub hint_rn
  have hmono : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν ≤
      ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ∂ν :=
    integral_mono_ae hint_kl hint_rhs hbound_ae
  have hrhs_eq : ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ∂ν =
      Real.log c := by
    rw [integral_sub (f := fun x ↦ (μ.rnDeriv ν x).toReal * Real.log c + 1)
        (g := fun x ↦ (μ.rnDeriv ν x).toReal)
        ((hint_rn.mul_const (Real.log c)).add (integrable_const 1)) hint_rn,
      integral_add (f := fun x ↦ (μ.rnDeriv ν x).toReal * Real.log c) (g := fun _ ↦ (1 : ℝ))
        (hint_rn.mul_const (Real.log c)) (integrable_const 1),
      integral_mul_const, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Measure.integral_toReal_rnDeriv hμν, probReal_univ]
    ring
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hμν, hint_llr⟩]
  exact ENNReal.ofReal_le_ofReal (hmono.trans_eq hrhs_eq)

/-- **Erratum counterexample for Bullets 2 and 3 of the unnumbered convergence proposition**:
in every positive dimension `n ≥ 1`, there exist a probability measure `P₁` and a sequence `P`
of probability measures on `EuclideanSpace ℝ (Fin n)` with finite first moments, mutual absolute
continuity (`P m ≪ P₁` and `P₁ ≪ P m`), `2 * D_JS(P m, P₁) → 0`, and `D_KL(P₁, P m) → 0`,
yet `1 ≤ W₁(P m, P₁)` for every `m` so `W₁(P m, P₁)` does not converge to `0`. -/
theorem errata_tendsto_js_and_kl_not_tendsto_euclidWassersteinOne (n : ℕ) [NeZero n] :
    ∃ (P₁ : Measure (EuclideanSpace ℝ (Fin n))) (P : ℕ → Measure (EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure P₁ ∧
      TauCeti.HasFiniteMoment 1 P₁ ∧
      (∀ m, IsProbabilityMeasure (P m) ∧ TauCeti.HasFiniteMoment 1 (P m)) ∧
      (∀ m, P m ≪ P₁) ∧
      (∀ m, P₁ ≪ P m) ∧
      Tendsto (fun m ↦ (2 * jensenShannonDiv (P m) P₁).toReal) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ 2 * jensenShannonDiv (P m) P₁) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ (klDiv P₁ (P m)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ klDiv P₁ (P m)) atTop (𝓝 0) ∧
      (∀ m, 1 ≤ euclidWassersteinOne (P m) P₁) ∧
      ¬ Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  let idx0 : Fin n := ⟨0, NeZero.pos n⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx0 (1 : ℝ)
  let P₁ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 1
  let Q : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ multivariateGaussian (((m : ℝ) + 2) • e₀) 1
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹
  let wε : ℕ → ℝ≥0 := fun m ↦ ⟨ε m, by positivity⟩
  let w₁ : ℕ → ℝ≥0 := fun m ↦ ⟨1 - ε m, by
    have hle : ε m ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith⟩
  let P : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun m ↦ w₁ m • P₁ + wε m • Q m
  have hw_sum (m : ℕ) : (w₁ m : ℝ≥0∞) + (wε m : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    congr 1
    ext
    change (1 - ε m) + ε m = 1
    ring
  have hP₁_prob : IsProbabilityMeasure P₁ := inferInstance
  have hP_prob (m : ℕ) : IsProbabilityMeasure (P m) := by
    simpa only [P, Measure.coe_nnreal_smul] using
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (hw_sum m) P₁ (Q m)
  have hP₁_mom : TauCeti.HasFiniteMoment 1 P₁ := hasFiniteMoment_one_multivariateGaussian 0 1
  have hP_mom (m : ℕ) : TauCeti.HasFiniteMoment 1 (P m) := by
    have hQ_mom : TauCeti.HasFiniteMoment 1 (Q m) :=
      hasFiniteMoment_one_multivariateGaussian _ 1
    have h1 : TauCeti.HasFiniteMoment 1 ((w₁ m : ℝ≥0∞) • P₁) :=
      hP₁_mom.smul_measure ENNReal.coe_ne_top
    have h2 : TauCeti.HasFiniteMoment 1 ((wε m : ℝ≥0∞) • Q m) :=
      hQ_mom.smul_measure ENNReal.coe_ne_top
    have hfin2 : IsFiniteMeasure ((wε m : ℝ≥0∞) • Q m) :=
      Measure.smul_finite _ ENNReal.coe_ne_top
    simpa only [P, Measure.coe_nnreal_smul] using h1.add_measure h2
  have hPm_ac (m : ℕ) : P m ≪ P₁ := by
    have hQ_ac : Q m ≪ P₁ :=
      multivariateGaussian_absolutelyContinuous_multivariateGaussian _ 0
        Matrix.PosDef.one Matrix.PosDef.one
    simpa only [P, Measure.coe_nnreal_smul] using
      ((Measure.AbsolutelyContinuous.rfl).smul_left _).add_left (hQ_ac.smul_left _)
  have hw₁_pos (m : ℕ) : (0 : ℝ) < w₁ m := by
    have h2 : ε m ≤ 2⁻¹ := inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
    change 0 < 1 - ε m
    linarith
  have hw₁_ne (m : ℕ) : (w₁ m : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 (hw₁_pos m).ne')
  have hP₁_le_smul (m : ℕ) : (w₁ m : ℝ≥0∞) • P₁ ≤ P m := by
    simpa only [P, Measure.coe_nnreal_smul] using Measure.le_add_right le_rfl
  have hP₁_ac (m : ℕ) : P₁ ≪ P m :=
    (Measure.absolutelyContinuous_smul (hw₁_ne m)).trans
      (Measure.absolutelyContinuous_of_le (hP₁_le_smul m))
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hjs_bound (m : ℕ) :
      2 * jensenShannonDiv (P m) P₁ ≤ ENNReal.ofReal (2 * Real.log 2 * ε m) := by
    have hetv : etvDist (P m) P₁ ≤ 2 * (wε m : ℝ≥0∞) := by
      refine (etvDist_le_two_mul_iff (by simp)).2 fun A _ ↦ ?_
      have hw₁_le : (w₁ m : ℝ≥0∞) ≤ 1 := by
        rw [← hw_sum m]
        exact le_self_add
      calc P m A = (w₁ m : ℝ≥0∞) * P₁ A + (wε m : ℝ≥0∞) * Q m A := by
            dsimp only [P]
            rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
              smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        _ ≤ 1 * P₁ A + (wε m : ℝ≥0∞) * 1 := by gcongr; exact prob_le_one
        _ = P₁ A + (wε m : ℝ≥0∞) := by rw [one_mul, mul_one]
    have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two
    have hwε_eq : (wε m : ℝ≥0∞) = ENNReal.ofReal (ε m) := ENNReal.ofReal_coe_nnreal.symm
    calc 2 * jensenShannonDiv (P m) P₁
        ≤ 2 * (ENNReal.ofReal (Real.log 2 / 2) * etvDist (P m) P₁) := by
          gcongr; exact jensenShannonDiv_le_mul_etvDist
      _ ≤ 2 * (ENNReal.ofReal (Real.log 2 / 2) * (2 * (wε m : ℝ≥0∞))) := by gcongr
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (Real.log 2 / 2) * ENNReal.ofReal (ε m) := by
          rw [hwε_eq, show (ENNReal.ofReal 4 : ℝ≥0∞) = 2 * 2 by norm_num]
          ring
      _ = ENNReal.ofReal (2 * Real.log 2 * ε m) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hjs_enn_tend : Tendsto (fun m ↦ 2 * jensenShannonDiv (P m) P₁) atTop (𝓝 0) := by
    have hlim_real : Tendsto (fun m ↦ 2 * Real.log 2 * ε m) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hε_tend
    have hlim : Tendsto (fun m ↦ ENNReal.ofReal (2 * Real.log 2 * ε m)) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) hjs_bound
  have hjs_real_tend : Tendsto (fun m ↦ (2 * jensenShannonDiv (P m) P₁).toReal) atTop (𝓝 0) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hjs_enn_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
  have hkl_bound (m : ℕ) : klDiv P₁ (P m) ≤ ENNReal.ofReal (Real.log (1 - ε m)⁻¹) := by
    have h1m_pos : 0 < 1 - ε m := hw₁_pos m
    have hle : P₁ ≤ ENNReal.ofReal (1 - ε m)⁻¹ • P m := by
      intro A
      calc P₁ A = 1 * P₁ A := (one_mul _).symm
        _ = ENNReal.ofReal ((1 - ε m)⁻¹ * (1 - ε m)) * P₁ A := by
            rw [inv_mul_cancel₀ h1m_pos.ne', ENNReal.ofReal_one]
        _ = ENNReal.ofReal (1 - ε m)⁻¹ * (ENNReal.ofReal (1 - ε m) * P₁ A) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.2 h1m_pos.le), mul_assoc]
        _ = ENNReal.ofReal (1 - ε m)⁻¹ * ((w₁ m : ℝ≥0∞) • P₁) A := by
            rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
            rfl
        _ ≤ ENNReal.ofReal (1 - ε m)⁻¹ * P m A := by
            exact mul_le_mul_right (hP₁_le_smul m A) _
    have h1c : 1 ≤ (1 - ε m)⁻¹ := by
      have hle1 : 1 - ε m ≤ 1 := by linarith [show 0 ≤ ε m by positivity]
      exact (one_le_inv₀ h1m_pos).2 hle1
    exact klDiv_le_ofReal_log_of_le_smul (hP₁_ac m) h1c hle
  have hkl_enn_tend : Tendsto (fun m ↦ klDiv P₁ (P m)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m ↦ 1 - ε m) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hε_tend
    have h1 : Tendsto (fun m ↦ (1 - ε m)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, inv_one] using hsub.inv₀ (by norm_num)
    have hlim_real : Tendsto (fun m ↦ Real.log (1 - ε m)⁻¹) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa only [Function.comp_def, Real.log_one] using hc
    have hlim : Tendsto (fun m ↦ ENNReal.ofReal (Real.log (1 - ε m)⁻¹)) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) hkl_bound
  have hkl_real_tend : Tendsto (fun m ↦ (klDiv P₁ (P m)).toReal) atTop (𝓝 0) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hkl_enn_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
  have hw_ge_one (m : ℕ) : 1 ≤ euclidWassersteinOne (P m) P₁ := by
    have hi₁ : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ a) P₁ :=
      integrable_id_of_hasFiniteMoment_one hP₁_mom
    have hiQ : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ a) (Q m) := IsGaussian.integrable_id
    have hmean₁ : ∫ a, a ∂P₁ = 0 := integral_id_multivariateGaussian
    have hmeanQ : ∫ a, a ∂Q m = ((m : ℝ) + 2) • e₀ := integral_id_multivariateGaussian
    have hmeanP : ∫ a, a ∂P m = e₀ := by
      rw [show P m = (w₁ m : ℝ≥0∞) • P₁ + (wε m : ℝ≥0∞) • Q m by
        simp only [P, Measure.coe_nnreal_smul]]
      rw [integral_add_measure (hi₁.smul_measure ENNReal.coe_ne_top)
        (hiQ.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure,
        hmean₁, hmeanQ, smul_zero, zero_add, smul_smul, ENNReal.coe_toReal]
      have hmul : (wε m : ℝ) * ((m : ℝ) + 2) = 1 :=
        inv_mul_cancel₀ (by positivity)
      rw [hmul, one_smul]
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖e₀ i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single idx0]
        · simp [e₀]
        · intro b _ hb
          have hb0 : e₀ b = 0 := by simp [e₀, hb]
          rw [hb0, norm_zero, sq, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
      rw [hsum, Real.sqrt_one]
    calc (1 : ℝ) = ‖e₀‖ := he₀.symm
      _ = ‖(∫ a, a ∂P m) - (∫ a, a ∂P₁)‖ := by rw [hmeanP, hmean₁, sub_zero]
      _ ≤ euclidWassersteinOne (P m) P₁ :=
          norm_integral_sub_le_euclidWassersteinOne (hP_mom m) hP₁_mom
  refine ⟨P₁, P, hP₁_prob, hP₁_mom, fun m ↦ ⟨hP_prob m, hP_mom m⟩, hPm_ac, hP₁_ac,
    hjs_real_tend, hjs_enn_tend, hkl_real_tend, hkl_enn_tend, hw_ge_one, fun htend ↦ ?_⟩
  exact absurd (ge_of_tendsto htend (.of_forall hw_ge_one)) (by norm_num)

end Counterexample

section Repairs

/-- **Bounded-support total-variation control of `W₁`**: if two probability measures `P₁, P₂`
on `EuclideanSpace ℝ (Fin n)` give zero mass to `(Metric.closedBall x₀ R)ᶜ` with `0 ≤ R`, then
`euclidWassersteinOne P₁ P₂ ≤ R * (etvDist P₁ P₂).toReal`. -/
theorem euclidWassersteinOne_le_mul_etvDist_of_closedBall {n : ℕ}
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (hP₁ : P₁ (Metric.closedBall x₀ R)ᶜ = 0) (hP₂ : P₂ (Metric.closedBall x₀ R)ᶜ = 0) :
    euclidWassersteinOne P₁ P₂ ≤ R * (etvDist P₁ P₂).toReal := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ R
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : S → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hS_meas
  let μ₁ : Measure S := P₁.comap Subtype.val
  let μ₂ : Measure S := P₂.comap Subtype.val
  have hcompl : {a | a ∉ Set.range (Subtype.val : S → EuclideanSpace ℝ (Fin n))} =
      (Metric.closedBall x₀ R)ᶜ := by
    ext a
    simp [S]
  have hmap₁ : μ₁.map Subtype.val = P₁ := by
    rw [hEmb.map_comap P₁]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hcompl ▸ hP₁))
  have hmap₂ : μ₂.map Subtype.val = P₂ := by
    rw [hEmb.map_comap P₂]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hcompl ▸ hP₂))
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : S → EuclideanSpace ℝ (Fin n))),
      ← Measure.map_apply hEmb.measurable .univ, hmap₁, measure_univ]⟩
  have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : S → EuclideanSpace ℝ (Fin n))),
      ← Measure.map_apply hEmb.measurable .univ, hmap₂, measure_univ]⟩
  have hdiam : ∀ a b : S, edist a b ≤ ENNReal.ofReal (2 * R) := fun a b ↦ by
    rw [edist_dist, Subtype.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha : dist (a : EuclideanSpace ℝ (Fin n)) x₀ ≤ R := Metric.mem_closedBall.1 a.2
    have hb : dist x₀ (b : EuclideanSpace ℝ (Fin n)) ≤ R := by
      rw [dist_comm]; exact Metric.mem_closedBall.1 b.2
    calc dist (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
        ≤ dist (a : EuclideanSpace ℝ (Fin n)) x₀ + dist x₀ (b : EuclideanSpace ℝ (Fin n)) :=
          dist_triangle _ _ _
      _ ≤ R + R := add_le_add ha hb
      _ = 2 * R := by ring
  have hW_sub := two_mul_wassersteinEDist_one_le_mul_etvDist (Y := S) measurable_edist hdiam
    ENNReal.ofReal_ne_top (μ := μ₁) (ν := μ₂) (by simp)
  have hW_eq : TauCeti.wassersteinEDist 1 P₁ P₂ = TauCeti.wassersteinEDist 1 μ₁ μ₂ := by
    rw [← hmap₁, ← hmap₂]
    exact TauCeti.wassersteinEDist_map_eq hEmb isometry_subtype_coe μ₁ μ₂
  have hetv_le : etvDist μ₁ μ₂ ≤ etvDist P₁ P₂ := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp), etvDist_eq_two_mul_iSup_sub (by simp)]
    gcongr
    refine iSup₂_le fun A hA ↦ ?_
    have hAm : MeasurableSet ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' A) :=
      hEmb.measurableSet_image.2 hA
    have h1 : μ₁ A = P₁ ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' A) := by
      rw [← hmap₁, Measure.map_apply hEmb.measurable hAm,
        Subtype.coe_injective.preimage_image]
    have h2 : μ₂ A = P₂ ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' A) := by
      rw [← hmap₂, Measure.map_apply hEmb.measurable hAm,
        Subtype.coe_injective.preimage_image]
    rw [h1, h2]
    exact le_iSup₂ (f := fun (B : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet B) ↦
      P₁ B - P₂ B) ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' A) hAm
  have hW_enn : TauCeti.wassersteinEDist 1 P₁ P₂ ≤ ENNReal.ofReal R * etvDist P₁ P₂ := by
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    calc 2 * TauCeti.wassersteinEDist 1 P₁ P₂
        = 2 * TauCeti.wassersteinEDist 1 μ₁ μ₂ := by rw [hW_eq]
      _ ≤ ENNReal.ofReal (2 * R) * etvDist μ₁ μ₂ := hW_sub
      _ ≤ ENNReal.ofReal (2 * R) * etvDist P₁ P₂ := by gcongr
      _ = 2 * (ENNReal.ofReal R * etvDist P₁ P₂) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  have hetv_ne : etvDist P₁ P₂ ≠ ⊤ := etvDist_ne_top P₁ P₂
  have hrhs_ne : ENNReal.ofReal R * etvDist P₁ P₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hetv_ne
  rw [euclidWassersteinOne_def]
  calc (TauCeti.wassersteinEDist 1 P₁ P₂).toReal
      ≤ (ENNReal.ofReal R * etvDist P₁ P₂).toReal := ENNReal.toReal_mono hrhs_ne hW_enn
    _ = R * (etvDist P₁ P₂).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR]

private lemma tendsto_etvDist_toReal_of_boundedSupport_of_etvDist_tendsto {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} {P : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P₁] [∀ m, IsProbabilityMeasure (P m)]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (hP₁ : P₁ (Metric.closedBall x₀ R)ᶜ = 0) (hP : ∀ m, P m (Metric.closedBall x₀ R)ᶜ = 0)
    (htv : Tendsto (fun m ↦ etvDist (P m) P₁) atTop (𝓝 0)) :
    Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  have htv_real : Tendsto (fun m ↦ (etvDist (P m) P₁).toReal) atTop (𝓝 0) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htv
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
  refine squeeze_zero (fun m ↦ euclidWassersteinOne_nonneg (P m) P₁)
    (fun m ↦ euclidWassersteinOne_le_mul_etvDist_of_closedBall x₀ hR (hP m) hP₁) ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul htv_real

private lemma ennreal_tendsto_zero_of_sq_tendsto {f : ℕ → ℝ≥0∞}
    (hsq : Tendsto (fun m ↦ f m ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hr := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0 |>.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  refine hr.congr' (.of_forall fun m ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

/-- **Bullet 2 repaired under uniform bounded support**: if `P₁` and all `P m` are supported on a
common closed ball `Metric.closedBall x₀ R`, then `jensenShannonDiv (P m) P₁ → 0` implies
`euclidWassersteinOne (P m) P₁ → 0`. -/
theorem tendsto_euclidWassersteinOne_of_tendsto_jensenShannonDiv_of_boundedSupport {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} {P : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P₁] [∀ m, IsProbabilityMeasure (P m)]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (hP₁ : P₁ (Metric.closedBall x₀ R)ᶜ = 0) (hP : ∀ m, P m (Metric.closedBall x₀ R)ᶜ = 0)
    (hJS : Tendsto (fun m ↦ jensenShannonDiv (P m) P₁) atTop (𝓝 0)) :
    Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  have hsq : Tendsto (fun m ↦ etvDist (P m) P₁ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun m ↦ 8 * jensenShannonDiv (P m) P₁) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hJS (Or.inr ENNReal.ofNat_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ bot_le) (fun m ↦ etvDist_sq_le_eight_mul_jensenShannonDiv)
  exact tendsto_etvDist_toReal_of_boundedSupport_of_etvDist_tendsto x₀ hR hP₁ hP
    (ennreal_tendsto_zero_of_sq_tendsto hsq)

/-- **Bullet 3 repaired under uniform bounded support**: if `P₁` and all `P m` are supported on a
common closed ball `Metric.closedBall x₀ R`, then convergence to `0` of either `klDiv P₁ (P m)` or
`klDiv (P m) P₁` implies `euclidWassersteinOne (P m) P₁ → 0`. -/
theorem tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_boundedSupport {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} {P : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P₁] [∀ m, IsProbabilityMeasure (P m)]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (hP₁ : P₁ (Metric.closedBall x₀ R)ᶜ = 0) (hP : ∀ m, P m (Metric.closedBall x₀ R)ᶜ = 0)
    (hkl : Tendsto (fun m ↦ klDiv P₁ (P m)) atTop (𝓝 0) ∨
      Tendsto (fun m ↦ klDiv (P m) P₁) atTop (𝓝 0)) :
    Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  have hsq : Tendsto (fun m ↦ etvDist (P m) P₁ ^ 2) atTop (𝓝 0) := by
    rcases hkl with hright | hleft
    · have hrhs : Tendsto (fun m ↦ 2 * klDiv P₁ (P m)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hright (Or.inr ENNReal.ofNat_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ bot_le) (fun m ↦ ?_)
      rw [etvDist_comm]
      exact TauCeti.etvDist_sq_le_two_mul_klDiv
    · have hrhs : Tendsto (fun m ↦ 2 * klDiv (P m) P₁) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hleft (Or.inr ENNReal.ofNat_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ bot_le) (fun m ↦ TauCeti.etvDist_sq_le_two_mul_klDiv)
  exact tendsto_etvDist_toReal_of_boundedSupport_of_etvDist_tendsto x₀ hR hP₁ hP
    (ennreal_tendsto_zero_of_sq_tendsto hsq)

/-- **Unbounded-space transport–entropy repair**: if `P₁` satisfies Marton's `L¹`
transportation–entropy inequality `HasTransportEntropy P₁ c`, then `klDiv (P m) P₁ → 0` implies
`euclidWassersteinOne (P m) P₁ → 0` on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_euclidWassersteinOne_of_tendsto_klDiv_of_hasTransportEntropy {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} {P : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    [∀ m, IsProbabilityMeasure (P m)]
    {c : ℝ≥0} (hT : HasTransportEntropy P₁ c)
    (hkl : Tendsto (fun m ↦ klDiv (P m) P₁) atTop (𝓝 0)) :
    Tendsto (fun m ↦ euclidWassersteinOne (P m) P₁) atTop (𝓝 0) := by
  have hfin : ∀ᶠ m in atTop, klDiv (P m) P₁ < ⊤ :=
    hkl.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hsq : Tendsto (fun m ↦ TauCeti.wassersteinEDist 1 (P m) P₁ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun m ↦ (2 * (c : ℝ≥0∞)) * klDiv (P m) P₁) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hkl
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (.of_forall fun _ ↦ bot_le)
      (hfin.mono fun m hm ↦ by
        simpa only [mul_assoc] using hT.wassersteinEDist_sq_le (P m) hm.ne)
  have hW : Tendsto (fun m ↦ TauCeti.wassersteinEDist 1 (P m) P₁) atTop (𝓝 0) :=
    ennreal_tendsto_zero_of_sq_tendsto hsq
  have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW
  simpa only [Function.comp_def, euclidWassersteinOne_def, ENNReal.toReal_zero] using hc

/-- The standard multivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin n)`
satisfies Marton's `L¹` transportation–entropy inequality `HasTransportEntropy · (π² / 4)`. -/
theorem hasTransportEntropy_multivariateGaussian_zero_one (n : ℕ) :
    HasTransportEntropy
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ))
      (NNReal.pi ^ 2 / 4) := by
  have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp [multivariateGaussian]
  rw [hstd]
  exact hasTransportEntropy_stdGaussian

end Repairs

end ConvergenceProposition

/-! ### 4. WGAN parallel-lines disjoint-support example -/

section WganParallelLines

/-- The WGAN parallel-line probability measure on `EuclideanSpace ℝ (Fin 2)` obtained as the
pushforward of Lebesgue measure on `[0, 1]` under `z ↦ (x₀, z)`. -/
def wganParallelLineMeasure (x₀ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun z : ℝ ↦ WithLp.toLp 2 ![x₀, z])

/-- Definitional formula for `MeasureTheory.wganParallelLineMeasure`. -/
theorem wganParallelLineMeasure_def (x₀ : ℝ) :
    wganParallelLineMeasure x₀ =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun z : ℝ ↦ WithLp.toLp 2 ![x₀, z]) := by
  rw [wganParallelLineMeasure]

private lemma continuous_wganParallelLineMap (x₀ : ℝ) :
    Continuous (fun z : ℝ ↦ (WithLp.toLp 2 ![x₀, z] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]

private lemma measurable_wganParallelLineMap (x₀ : ℝ) :
    Measurable (fun z : ℝ ↦ (WithLp.toLp 2 ![x₀, z] : EuclideanSpace ℝ (Fin 2))) :=
  (continuous_wganParallelLineMap x₀).measurable

private instance isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Each `wganParallelLineMeasure x₀` is a Borel probability measure on
`EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureWganParallelLineMeasure (x₀ : ℝ) :
    IsProbabilityMeasure (wganParallelLineMeasure x₀) := by
  rw [wganParallelLineMeasure_def]
  infer_instance

/-- Each `wganParallelLineMeasure x₀` has finite first moment. -/
theorem hasFiniteMoment_wganParallelLineMeasure (x₀ : ℝ) :
    TauCeti.HasFiniteMoment 1 (wganParallelLineMeasure x₀) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![x₀, z]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := φ '' Set.Icc (0 : ℝ) 1
  have hS_cpt : IsCompact S := isCompact_Icc.image (continuous_wganParallelLineMap x₀)
  have hae : ∀ᵐ y ∂wganParallelLineMeasure x₀, y ∈ S := by
    rw [wganParallelLineMeasure_def]
    exact (ae_map_iff (measurable_wganParallelLineMap x₀).aemeasurable
      hS_cpt.isClosed.measurableSet).2
      (ae_restrict_of_forall_mem measurableSet_Icc fun z hz ↦ Set.mem_image_of_mem φ hz)
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hS_cpt.isBounded hae

private lemma wganParallelLineMeasure_line_apply (x₀ x₁ : ℝ) :
    wganParallelLineMeasure x₀ {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₁} =
      if x₀ = x₁ then 1 else 0 := by
  have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₁} :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet
  rw [wganParallelLineMeasure_def, Measure.map_apply (measurable_wganParallelLineMap x₀) hmeas]
  split_ifs with h
  · subst h
    have hpre : (fun z : ℝ ↦ (WithLp.toLp 2 ![x₀, z] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀} = Set.univ := by
      ext z; simp
    rw [hpre, measure_univ]
  · have hpre : (fun z : ℝ ↦ (WithLp.toLp 2 ![x₀, z] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₁} = ∅ := by
      ext z; simp [h]
    rw [hpre, measure_empty]

/-- For distinct first coordinates `x₀ ≠ x₁`, `wganParallelLineMeasure x₀` is not absolutely
continuous with respect to `wganParallelLineMeasure x₁`. -/
theorem wganParallelLineMeasure_not_absolutelyContinuous {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) :
    ¬ wganParallelLineMeasure x₀ ≪ wganParallelLineMeasure x₁ := by
  intro hac
  have h1 : wganParallelLineMeasure x₁ {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀} = 0 := by
    rw [wganParallelLineMeasure_line_apply, ite_eq_right]
    intro heq
    exact h heq.symm
  have h2 : wganParallelLineMeasure x₀ {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀} = 1 := by
    rw [wganParallelLineMeasure_line_apply, ite_eq_left]
    rfl
  exact one_ne_zero (h2.symm.trans (hac h1))

/-- For distinct first coordinates `x₀ ≠ x₁`, the Kullback–Leibler divergence between
`wganParallelLineMeasure x₀` and `wganParallelLineMeasure x₁` equals `⊤`. -/
theorem klDiv_wganParallelLineMeasure_eq_top {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) :
    klDiv (wganParallelLineMeasure x₀) (wganParallelLineMeasure x₁) = ⊤ :=
  klDiv_of_not_ac (wganParallelLineMeasure_not_absolutelyContinuous h)

private lemma norm_sub_wganParallelLineMap (x₀ x₁ z : ℝ) :
    ‖(WithLp.toLp 2 ![x₀, z] : EuclideanSpace ℝ (Fin 2)) -
        (WithLp.toLp 2 ![x₁, z] : EuclideanSpace ℝ (Fin 2))‖ = |x₀ - x₁| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, Real.norm_eq_abs, abs_zero]
  norm_num
  exact Real.sqrt_sq_eq_abs (x₀ - x₁)

private lemma integral_proj_zero_wganParallelLineMeasure (x₀ : ℝ) :
    (∫ a : EuclideanSpace ℝ (Fin 2), a ∂wganParallelLineMeasure x₀) 0 = x₀ := by
  have hi : Integrable (fun a : EuclideanSpace ℝ (Fin 2) ↦ a) (wganParallelLineMeasure x₀) :=
    integrable_id_of_hasFiniteMoment_one (hasFiniteMoment_wganParallelLineMeasure x₀)
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hi
  simp only [EuclideanSpace.coe_proj] at hcomm
  rw [← hcomm, wganParallelLineMeasure_def, integral_map
    (measurable_wganParallelLineMap x₀).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0) _)]
  simp

/-- Exact 1-Wasserstein distance between parallel-line distributions:
`euclidWassersteinOne (wganParallelLineMeasure x₀) (wganParallelLineMeasure x₁) = |x₀ - x₁|`. -/
theorem euclidWassersteinOne_wganParallelLineMeasure (x₀ x₁ : ℝ) :
    euclidWassersteinOne (wganParallelLineMeasure x₀) (wganParallelLineMeasure x₁) =
      |x₀ - x₁| := by
  refine le_antisymm ?_ ?_
  · let f : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (WithLp.toLp 2 ![x₀, z], WithLp.toLp 2 ![x₁, z])
    have hf : Measurable f :=
      (measurable_wganParallelLineMap x₀).prodMk (measurable_wganParallelLineMap x₁)
    let γ := (volume.restrict (Set.Icc (0 : ℝ) 1)).map f
    have hγ : TauCeti.IsCoupling γ (wganParallelLineMeasure x₀) (wganParallelLineMeasure x₁) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hf]; rfl
      · rw [Measure.snd, Measure.map_map measurable_snd hf]; rfl
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖z.1 - z.2‖) :=
      (continuous_fst.sub continuous_snd).norm
    have hint_eq : ∫ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖z.1 - z.2‖ ∂γ =
        |x₀ - x₁| := by
      rw [integral_map hf.aemeasurable hcont.aestronglyMeasurable]
      simp only [f, norm_sub_wganParallelLineMap, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    exact (euclidWassersteinOne_le_integral_of_isCoupling
      (hasFiniteMoment_wganParallelLineMeasure x₀)
      (hasFiniteMoment_wganParallelLineMeasure x₁) hγ).trans_eq hint_eq
  · have hcoord : |x₀ - x₁| =
        |((∫ a, a ∂wganParallelLineMeasure x₀) - (∫ a, a ∂wganParallelLineMeasure x₁)) 0| := by
      rw [PiLp.sub_apply, integral_proj_zero_wganParallelLineMeasure x₀,
        integral_proj_zero_wganParallelLineMeasure x₁]
    rw [hcoord]
    exact (PiLp.norm_apply_le _ 0).trans
      (norm_integral_sub_le_euclidWassersteinOne
        (hasFiniteMoment_wganParallelLineMeasure x₀)
        (hasFiniteMoment_wganParallelLineMeasure x₁))

/-- Exact 1-Wasserstein distance from the origin line `x = 0` to `wganParallelLineMeasure x₀`. -/
theorem euclidWassersteinOne_wganParallelLineMeasure_zero (x₀ : ℝ) :
    euclidWassersteinOne (wganParallelLineMeasure 0) (wganParallelLineMeasure x₀) = |x₀| := by
  rw [euclidWassersteinOne_wganParallelLineMeasure, zero_sub, abs_neg]

/-- **WGAN parallel-lines convergence vs. KL divergence**: along `x₀ m = 1 / (m + 1 : ℝ)`,
`W₁(wganParallelLineMeasure 0, wganParallelLineMeasure (1 / (m + 1))) = 1 / (m + 1) → 0`
and the measures converge weakly in `ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))`, whereas
both `klDiv (wganParallelLineMeasure (1 / (m + 1 : ℝ))) (wganParallelLineMeasure 0)` and
`klDiv (wganParallelLineMeasure 0) (wganParallelLineMeasure (1 / (m + 1 : ℝ)))` equal `⊤` for
every `m`. -/
theorem tendsto_euclidWassersteinOne_wganParallelLineMeasure_and_klDiv_eq_top :
    (∀ m : ℕ, euclidWassersteinOne (wganParallelLineMeasure 0)
        (wganParallelLineMeasure (1 / (m + 1 : ℝ))) = 1 / (m + 1 : ℝ)) ∧
    Tendsto (fun m : ℕ ↦ euclidWassersteinOne (wganParallelLineMeasure 0)
        (wganParallelLineMeasure (1 / (m + 1 : ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦
        (wganParallelLineMeasure (1 / (m + 1 : ℝ))).toProbabilityMeasure)
        atTop (𝓝 (wganParallelLineMeasure 0).toProbabilityMeasure) ∧
    (∀ m : ℕ,
      klDiv (wganParallelLineMeasure (1 / (m + 1 : ℝ))) (wganParallelLineMeasure 0) = ⊤ ∧
      klDiv (wganParallelLineMeasure 0) (wganParallelLineMeasure (1 / (m + 1 : ℝ))) = ⊤) := by
  have hdist (m : ℕ) : euclidWassersteinOne (wganParallelLineMeasure 0)
      (wganParallelLineMeasure (1 / (m + 1 : ℝ))) = 1 / (m + 1 : ℝ) := by
    rw [euclidWassersteinOne_wganParallelLineMeasure_zero, abs_of_pos (by positivity)]
  have htend : Tendsto (fun m : ℕ ↦ euclidWassersteinOne (wganParallelLineMeasure 0)
      (wganParallelLineMeasure (1 / (m + 1 : ℝ)))) atTop (𝓝 0) := by
    simp_rw [hdist, one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hweak : Tendsto (fun m : ℕ ↦
      (wganParallelLineMeasure (1 / (m + 1 : ℝ))).toProbabilityMeasure)
      atTop (𝓝 (wganParallelLineMeasure 0).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hW_symm : Tendsto (fun m : ℕ ↦ euclidWassersteinOne
        (wganParallelLineMeasure (1 / (m + 1 : ℝ))) (wganParallelLineMeasure 0)) atTop (𝓝 0) := by
      simpa only [euclidWassersteinOne_comm] using htend
    exact (tendsto_integral_bounded_or_lipschitz_iff_tendsto_euclidWassersteinOne
      (hasFiniteMoment_wganParallelLineMeasure 0)
      (fun m ↦ hasFiniteMoment_wganParallelLineMeasure (1 / (m + 1 : ℝ)))).2 hW_symm g
      g.continuous (Or.inl (isBounded_range_boundedContinuousFunction g))
  refine ⟨hdist, htend, hweak, fun m ↦ ⟨?_, ?_⟩⟩
  · exact klDiv_wganParallelLineMeasure_eq_top (by positivity)
  · exact klDiv_wganParallelLineMeasure_eq_top (Ne.symm (by positivity))

end WganParallelLines

end Papers.arxiv_2506_09721
