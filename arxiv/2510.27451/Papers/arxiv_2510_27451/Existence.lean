module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.LowerSemicontinuity

import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Compactness of Sublevel Sets and Existence for `(M²OT)`

This module establishes compactness of weak sublevel sets (`prop:compactness`,
`\eqref{eq:compact_set}`) and existence of optimal bi-martingale pairs (`cor:existence`) for
admissible superlinear cost functions satisfying `(H1)`--`(H3)` in Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.m2otPairCost`, `Papers.arxiv_2510_27451.m2otInf`,
  `Papers.arxiv_2510_27451.m2otInf_eq_iInf_bimartingalePairs`: primal `(M²OT)` objective and
  infimal value.
* `Papers.arxiv_2510_27451.m2otSublevelSet`: sublevel sets `\eqref{eq:compact_set}` in
  `BimartingaleMeasurePair E`.
* `Papers.arxiv_2510_27451.isCompact_m2otSublevelSet`: Proposition `\ref{prop:compactness}`.
* `Papers.arxiv_2510_27451.exists_isMinOn_m2otFunctional`,
  `Papers.arxiv_2510_27451.exists_isMinOn_bimartingalePairs`: Corollary `\ref{cor:existence}`.

## Source correspondence

* Section `\label{ssec:existence}` (`prop:compactness`, `\eqref{eq:compact_set}`,
  `cor:existence`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_27451

section SublevelCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Product-support nullness for any coupling `γ ∈ Γ(μ, ν)` when `μ` and `ν` are supported on
closed sets `X` and `Y`. -/
lemma isCoupling_measure_prod_compl_eq_zero {γ : Measure (E × E)} {μ ν : Measure E}
    {X Y : Set E} (hcoup : TauCeti.IsCoupling γ μ ν) (hX : IsClosed X) (hY : IsClosed Y)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) :
    γ (X ×ˢ Y)ᶜ = 0 := by
  have hsub : (X ×ˢ Y)ᶜ ⊆ Prod.fst ⁻¹' Xᶜ ∪ Prod.snd ⁻¹' Yᶜ := by
    rintro ⟨x, y⟩ hxy
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hnot
    exact hxy hnot
  have h1 : γ (Prod.fst ⁻¹' Xᶜ) = 0 := by
    rw [← Measure.fst_apply hX.isOpen_compl.measurableSet, hcoup.fst_eq, hμX]
  have h2 : γ (Prod.snd ⁻¹' Yᶜ) = 0 := by
    rw [← Measure.snd_apply hY.isOpen_compl.measurableSet, hcoup.snd_eq, hνY]
  exact measure_mono_null hsub (measure_union_null h1 h2)

/-- Objective value of `(M²OT)` on a pair `(γ, q) ∈ ΓQ(μ, ν)`. -/
@[expose] noncomputable def m2otPairCost (c : E × E × E → EReal)
    (p : Measure (E × E) × VectorMeasure (E × E) E) : EReal :=
  erealIntegral p.1 (fun z : E × E ↦ c (z.1, z.2, vecRnDeriv p.2 p.1 z))

omit [BorelSpace E] in
/-- Definitional unfolding of `m2otPairCost`. -/
lemma m2otPairCost_def (c : E × E × E → EReal)
    (p : Measure (E × E) × VectorMeasure (E × E) E) :
    m2otPairCost c p = erealIntegral p.1 (fun z : E × E ↦ c (z.1, z.2, vecRnDeriv p.2 p.1 z)) :=
  rfl

omit [BorelSpace E] in
/-- Evaluation of `m2otPairCost` on `(γ, γ.withDensityᵥ ζ)`. -/
lemma m2otPairCost_withDensityᵥ (c : E × E × E → EReal) {γ : Measure (E × E)} [SigmaFinite γ]
    {ζ : E × E → E} (hζ : Integrable ζ γ) :
    m2otPairCost c (γ, γ.withDensityᵥ ζ) = erealIntegral γ (fun z : E × E ↦ c (z.1, z.2, ζ z)) := by
  rw [m2otPairCost_def]
  refine erealIntegral_congr_ae ?_
  filter_upwards [ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ rfl] with z hz
  rw [← hz]

/-- Infimal value `inf (M²OT)` over `BimartingaleMeasurePair E` restricted to `ΓQ(μ, ν)`. -/
@[expose] noncomputable def m2otInf (X Y : Set E) (c : E × E × E → EReal)
    (μ ν : Measure E) : EReal :=
  ⨅ (p : BimartingaleMeasurePair E) (_ : ∃ γ : FiniteMeasure (E × E),
    p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
      ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν),
    m2otFunctional X Y c p

omit [BorelSpace E] in
/-- Definitional unfolding of `m2otInf`. -/
lemma m2otInf_def (X Y : Set E) (c : E × E × E → EReal) (μ ν : Measure E) :
    m2otInf X Y c μ ν =
      ⨅ (p : BimartingaleMeasurePair E) (_ : ∃ γ : FiniteMeasure (E × E),
        p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
          ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν),
        m2otFunctional X Y c p :=
  rfl

/-- Agreement between `m2otInf` and the direct infimum of `m2otPairCost` over `ΓQ(μ, ν)`
whenever `μ` and `ν` are supported on closed sets `X` and `Y`. -/
theorem m2otInf_eq_iInf_bimartingalePairs {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    (c : E × E × E → EReal) :
    m2otInf X Y c μ ν =
      ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
        m2otPairCost c p := by
  rw [m2otInf_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨γ, q⟩ ↦ le_iInf fun hmem ↦ ?_
    have hmem' := hmem
    rw [mem_bimartingalePairs_iff] at hmem'
    have hcoup : TauCeti.IsCoupling γ μ ν := hmem'.1
    have hfin : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    let γf : FiniteMeasure (E × E) := ⟨γ, hfin⟩
    let p : BimartingaleMeasurePair E := ⟨γ.toSignedMeasure, q⟩
    have hp_feas : ∃ γ' : FiniteMeasure (E × E), p.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
        ((γ' : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν := ⟨γf, rfl, hmem⟩
    have hsupp : γ (X ×ˢ Y)ᶜ = 0 := isCoupling_measure_prod_compl_eq_zero hcoup hX hY hμX hνY
    have hcost : m2otFunctional X Y c p = m2otPairCost c (γ, q) :=
      m2otFunctional_eq_erealIntegral hsupp hmem'.2.2
    exact (iInf₂_le p hp_feas).trans_eq hcost
  · refine le_iInf fun p ↦ le_iInf fun ⟨γf, hγp, hmem⟩ ↦ ?_
    have hmem' := hmem
    rw [mem_bimartingalePairs_iff] at hmem'
    let γ : Measure (E × E) := γf
    have hsupp : γ (X ×ˢ Y)ᶜ = 0 := isCoupling_measure_prod_compl_eq_zero hmem'.1 hX hY hμX hνY
    have hcost : m2otFunctional X Y c p = m2otPairCost c (γ, p.q) := by
      have hp_eq : p = ⟨γ.toSignedMeasure, p.q⟩ := BimartingaleMeasurePair.ext hγp rfl
      rw [hp_eq]
      exact m2otFunctional_eq_erealIntegral hsupp hmem'.2.2
    exact (iInf₂_le (γ, p.q) hmem).trans_eq hcost.symm

/-- Each feasible pair in `bimartingalePairs μ ν` dominates `m2otInf X Y c μ ν`. -/
lemma m2otInf_le_m2otPairCost {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    (c : E × E × E → EReal)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    m2otInf X Y c μ ν ≤ m2otPairCost c p := by
  rw [m2otInf_eq_iInf_bimartingalePairs hX hY hμX hνY c]
  exact iInf₂_le p hp

/-- Lower bound on `m2otPairCost c p` by `C_bot` when `(C_bot : EReal) ≤ c` on `X ×ˢ Y`. -/
private lemma coe_le_m2otPairCost_of_bound {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal}
    {C_bot : ℝ} (hC : ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C_bot : EReal) ≤ c (x, y, z))
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    (C_bot : EReal) ≤ m2otPairCost c p := by
  rw [mem_bimartingalePairs_iff] at hp
  have hcoup := hp.1
  have hprob : IsProbabilityMeasure p.1 := hcoup.isProbabilityMeasure
  have hsupp : p.1 (X ×ˢ Y)ᶜ = 0 := isCoupling_measure_prod_compl_eq_zero hcoup hX hY hμX hνY
  have h_const : erealIntegral p.1 (fun _ : E × E ↦ (C_bot : EReal)) = (C_bot : EReal) := by
    rw [erealIntegral_coe_of_integrable (integrable_const C_bot), integral_const, probReal_univ,
      one_smul]
  have hneg : ∫⁻ _ : E × E, (-(C_bot : EReal)).toENNReal ∂p.1 ≠ ⊤ := by simp
  rw [← h_const, m2otPairCost_def]
  refine erealIntegral_mono_ae hneg ?_
  filter_upwards [ae_iff.mpr hsupp] with z hz
  exact hC z.1 hz.1 z.2 hz.2 (vecRnDeriv p.2 p.1 z)

/-- Lower bound on `m2otInf X Y c μ ν` by `C_bot` under `(H1)`. -/
lemma coe_le_m2otInf_of_hasCostH1 {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal}
    {C_bot : ℝ} (hC : ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C_bot : EReal) ≤ c (x, y, z)) :
    (C_bot : EReal) ≤ m2otInf X Y c μ ν := by
  rw [m2otInf_eq_iInf_bimartingalePairs hX hY hμX hνY c]
  refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
  exact coe_le_m2otPairCost_of_bound hX hY hμX hνY hC hp

/-- The `(M²OT)` sublevel set in `BimartingaleMeasurePair E`. -/
@[expose] noncomputable def m2otSublevelSet (X Y : Set E) (c : E × E × E → EReal)
    (μ ν : Measure E) (C₀ : ℝ) : Set (BimartingaleMeasurePair E) :=
  {p : BimartingaleMeasurePair E |
    (∃ γ : FiniteMeasure (E × E),
      p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
        ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν) ∧
      m2otFunctional X Y c p ≤ (C₀ : EReal)}

omit [BorelSpace E] in
/-- Definitional unfolding of `m2otSublevelSet`. -/
lemma m2otSublevelSet_def (X Y : Set E) (c : E × E × E → EReal)
    (μ ν : Measure E) (C₀ : ℝ) :
    m2otSublevelSet X Y c μ ν C₀ =
      {p : BimartingaleMeasurePair E |
        (∃ γ : FiniteMeasure (E × E),
          p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
            ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν) ∧
          m2otFunctional X Y c p ≤ (C₀ : EReal)} :=
  rfl

omit [BorelSpace E] in
/-- Rewriting `m2otSublevelSet` as the intersection of `Γ(μ, ν) × Q(μ, ν)` and the weak
sublevel `{p | m2otFunctional X Y c p ≤ C₀}`. -/
private lemma m2otSublevelSet_eq_inter (X Y : Set E) (μ ν : Measure E)
    (c : E × E × E → EReal) (C₀ : ℝ) :
    m2otSublevelSet X Y c μ ν C₀ =
      {p : BimartingaleMeasurePair E |
        ∃ γ : FiniteMeasure (E × E), p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
          TauCeti.IsCoupling (γ : Measure (E × E)) μ ν ∧ p.q ∈ couplingSpaceQ μ ν} ∩
        {p : BimartingaleMeasurePair E | m2otFunctional X Y c p ≤ (C₀ : EReal)} := by
  ext p
  constructor
  · rintro ⟨⟨γ, hγ, hmem⟩, hle⟩
    rw [mem_bimartingalePairs_iff] at hmem
    exact ⟨⟨γ, hγ, hmem.1, hmem.2.1⟩, hle⟩
  · rintro ⟨⟨γ, hγ, hcoup, hqQ⟩, hle⟩
    refine ⟨⟨γ, hγ, mem_bimartingalePairs_iff.mpr ⟨hcoup, hqQ, ?_⟩⟩, hle⟩
    by_contra hnot_ac
    let γm : Measure (E × E) := γ
    have hpos : p.gamma.toJordanDecomposition.posPart = γm := by
      rw [hγ]
      exact toSignedMeasure_toJordanDecomposition_posPart γm
    have htop : m2otFunctional X Y c p = ⊤ := by
      rw [m2otFunctional_def]
      split_ifs with hcond
      · exact absurd (by simpa only [γm, hpos] using hcond.2.2) hnot_ac
      · rfl
    change m2otFunctional X Y c p ≤ (C₀ : EReal) at hle
    rw [htop] at hle
    exact (EReal.coe_lt_top C₀).not_ge hle

/-- Closedness of `m2otSublevelSet` under `(H1)`--`(H3)` when `μ` and `ν` have finite first
moments. -/
theorem isClosed_m2otSublevelSet {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c) (C₀ : ℝ) :
    IsClosed (m2otSublevelSet X Y c μ ν C₀) := by
  rw [m2otSublevelSet_eq_inter]
  refine (isClosed_coupling_prod_couplingSpaceQ hμ hν).inter ?_
  exact (lowerSemicontinuous_m2otFunctional hX hY hc).isClosed_preimage (C₀ : EReal)

/-- Uniform tail estimate on `∫⁻ z in Mᶜ, ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖) ∂γ` over all
couplings `γ ∈ Γ(μ, ν)` for first-moment probability marginals. -/
private lemma exists_compact_compl_lintegral_one_add_norm_le {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Set (E × E), IsCompact M ∧ IsClosed M ∧
      ∀ γ : Measure (E × E), TauCeti.IsCoupling γ μ ν →
        ∫⁻ z in Mᶜ, ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖) ∂γ ≤ ENNReal.ofReal (δ / 2) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + 2 * ‖x‖)
  have hw_meas : Measurable w :=
    (measurable_const.add (measurable_const.mul continuous_norm.measurable)).ennreal_ofReal
  have hμw_int : Integrable (fun x : E ↦ 1 + 2 * ‖x‖) μ :=
    (integrable_const 1).add (hμ.integrable_id.norm.const_mul 2)
  have hνw_int : Integrable (fun y : E ↦ 1 + 2 * ‖y‖) ν :=
    (integrable_const 1).add (hν.integrable_id.norm.const_mul 2)
  let μ₁ : Measure E := μ.withDensity w
  let ν₁ : Measure E := ν.withDensity w
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hμw_int (ae_of_all μ fun x ↦ by positivity)]
      exact ENNReal.ofReal_lt_top⟩
  have hν₁_fin : IsFiniteMeasure ν₁ :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hνw_int (ae_of_all ν fun y ↦ by positivity)]
      exact ENNReal.ofReal_lt_top⟩
  have hη : 0 < ENNReal.ofReal (δ / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have hT₁ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ₁))) (ENNReal.ofReal (δ / 4)) hη
  have hT₂ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν₁))) (ENNReal.ofReal (δ / 4)) hη
  obtain ⟨K₁, hK₁, hK₁_bd⟩ := hT₁
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := hT₂
  obtain ⟨R, hKR⟩ := (hK₁.union hK₂).isBounded.subset_closedBall (0 : E)
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hK_cl : IsClosed K := Metric.isClosed_closedBall
  have hμ₁_K : μ₁ Kᶜ ≤ ENNReal.ofReal (δ / 4) := by
    have hsub : Kᶜ ⊆ K₁ᶜ := compl_subset_compl.mpr (subset_union_left.trans hKR)
    exact (measure_mono hsub).trans (hK₁_bd μ₁ rfl)
  have hν₁_K : ν₁ Kᶜ ≤ ENNReal.ofReal (δ / 4) := by
    have hsub : Kᶜ ⊆ K₂ᶜ := compl_subset_compl.mpr (subset_union_right.trans hKR)
    exact (measure_mono hsub).trans (hK₂_bd ν₁ rfl)
  refine ⟨K ×ˢ K, hK_comp.prod hK_comp, hK_cl.prod hK_cl, fun γ hcoup ↦ ?_⟩
  have hpt : ∀ z : E × E,
      (K ×ˢ K)ᶜ.indicator (fun z ↦ ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖)) z ≤
        Kᶜ.indicator w z.1 + Kᶜ.indicator w z.2 := by
    rintro ⟨x, y⟩
    by_cases hxy : (x, y) ∈ K ×ˢ K
    · simp only [mem_compl_iff, hxy, not_true_eq_false, indicator_of_notMem, not_false_eq_true,
        zero_le]
    · simp only [mem_compl_iff, hxy, not_false_eq_true, indicator_of_mem]
      rcases le_total ‖x‖ ‖y‖ with hle | hle
      · have hyK : y ∈ Kᶜ := by
          intro hy
          apply hxy
          refine ⟨?_, hy⟩
          have hxR : dist x 0 ≤ R := by
            rw [dist_zero_right]
            exact hle.trans (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy)
          simpa [K, Metric.mem_closedBall] using hxR
        calc ENNReal.ofReal (1 + ‖x‖ + ‖y‖)
            ≤ ENNReal.ofReal (1 + 2 * ‖y‖) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = Kᶜ.indicator w y := by simp [w, hyK]
          _ ≤ Kᶜ.indicator w x + Kᶜ.indicator w y := le_add_self
      · have hxK : x ∈ Kᶜ := by
          intro hx
          apply hxy
          refine ⟨hx, ?_⟩
          have hyR : dist y 0 ≤ R := by
            rw [dist_zero_right]
            exact hle.trans (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx)
          simpa [K, Metric.mem_closedBall] using hyR
        calc ENNReal.ofReal (1 + ‖x‖ + ‖y‖)
            ≤ ENNReal.ofReal (1 + 2 * ‖x‖) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = Kᶜ.indicator w x := by simp [w, hxK]
          _ ≤ Kᶜ.indicator w x + Kᶜ.indicator w y := le_self_add
  have hKc_meas : MeasurableSet Kᶜ := hK_cl.measurableSet.compl
  have hind1 : Measurable (fun z : E × E ↦ Kᶜ.indicator w z.1) :=
    (hw_meas.indicator hKc_meas).comp measurable_fst
  have hind2 : Measurable (fun z : E × E ↦ Kᶜ.indicator w z.2) :=
    (hw_meas.indicator hKc_meas).comp measurable_snd
  have hI1 : ∫⁻ z : E × E, Kᶜ.indicator w z.1 ∂γ = μ₁ Kᶜ := by
    rw [← lintegral_map (hw_meas.indicator hKc_meas) measurable_fst]
    change ∫⁻ x, Kᶜ.indicator w x ∂γ.fst = _
    rw [hcoup.fst_eq, lintegral_indicator hKc_meas, ← withDensity_apply w hKc_meas]
  have hI2 : ∫⁻ z : E × E, Kᶜ.indicator w z.2 ∂γ = ν₁ Kᶜ := by
    rw [← lintegral_map (hw_meas.indicator hKc_meas) measurable_snd]
    change ∫⁻ y, Kᶜ.indicator w y ∂γ.snd = _
    rw [hcoup.snd_eq, lintegral_indicator hKc_meas, ← withDensity_apply w hKc_meas]
  calc ∫⁻ z in (K ×ˢ K)ᶜ, ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖) ∂γ
      = ∫⁻ z, (K ×ˢ K)ᶜ.indicator (fun z ↦ ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖)) z ∂γ := by
        rw [lintegral_indicator (hK_cl.prod hK_cl).measurableSet.compl]
    _ ≤ ∫⁻ z, (Kᶜ.indicator w z.1 + Kᶜ.indicator w z.2) ∂γ := lintegral_mono hpt
    _ = (∫⁻ z, Kᶜ.indicator w z.1 ∂γ) + ∫⁻ z, Kᶜ.indicator w z.2 ∂γ :=
        lintegral_add_left hind1 _
    _ = μ₁ Kᶜ + ν₁ Kᶜ := by rw [hI1, hI2]
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := add_le_add hμ₁_K hν₁_K
    _ = ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Weak-* compactness of `(M²OT)` sublevel sets**: under `(H1)`--`(H3)` on closed sets `X`
and `Y` supporting `μ, ν ∈ \mathcal{P}_1^b(E)`, every weak sublevel set is compact in
`BimartingaleMeasurePair E`. -/
theorem isCompact_m2otSublevelSet {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c) (C₀ : ℝ) :
    IsCompact (m2otSublevelSet X Y c μ ν C₀) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let S : Set (BimartingaleMeasurePair E) := m2otSublevelSet X Y c μ ν C₀
  have hS_closed : IsClosed S := isClosed_m2otSublevelSet hX hY hμ hν hc C₀
  change IsCompact S
  rw [← hS_closed.closure_eq]
  rcases hc with ⟨hc1, hc2, hc3⟩
  obtain ⟨hc1_lsc, hc1_bot, C_bot, hC_bot⟩ := hc1
  obtain ⟨h, hh_conv, hh_sup, hhc⟩ := hc3
  obtain ⟨C₁, hC₁_nn, hC₁_bd⟩ := HasCostH3.exists_norm_le_mul_add ⟨h, hh_conv, hh_sup, hhc⟩
    zero_lt_one
  let K₀ : ℝ := max (C₀ - C_bot) 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let γOf : BimartingaleMeasurePair E → FiniteMeasure (E × E) := fun p ↦
    ⟨p.gamma.toJordanDecomposition.posPart, inferInstance⟩
  have hγ_spec : ∀ p ∈ S, p.gamma = (γOf p : Measure (E × E)).toSignedMeasure := fun p hp ↦ by
    rcases hp.1 with ⟨γ, hγ, _⟩
    have hpos : p.gamma.toJordanDecomposition.posPart = (γ : Measure (E × E)) := by
      rw [hγ]
      exact toSignedMeasure_toJordanDecomposition_posPart (γ : Measure (E × E))
    have hγOf_eq : γOf p = γ := Subtype.ext hpos
    change p.gamma = ((γOf p : FiniteMeasure (E × E)) : Measure (E × E)).toSignedMeasure
    rw [hγ]
    exact congrArg
      (fun m : FiniteMeasure (E × E) ↦ (m : Measure (E × E)).toSignedMeasure) hγOf_eq.symm
  have hγ_coup : ∀ p ∈ S, TauCeti.IsCoupling (γOf p : Measure (E × E)) μ ν := fun p hp ↦ by
    rcases hp.1 with ⟨γ, hγ, hmem⟩
    rw [mem_bimartingalePairs_iff] at hmem
    have hpos : p.gamma.toJordanDecomposition.posPart = (γ : Measure (E × E)) := by
      rw [hγ]
      exact toSignedMeasure_toJordanDecomposition_posPart (γ : Measure (E × E))
    change TauCeti.IsCoupling p.gamma.toJordanDecomposition.posPart μ ν
    rw [hpos]
    exact hmem.1
  have hγ_prob : ∀ p ∈ S, IsProbabilityMeasure (γOf p : Measure (E × E)) := fun p hp ↦
    (hγ_coup p hp).isProbabilityMeasure
  have hγ_mass : ∀ p ∈ S, (γOf p : Measure (E × E)) Set.univ ≤ ((1 : ℝ≥0) : ENNReal) :=
    fun p hp ↦ by
      have := hγ_prob p hp
      simp
  have hγ_tight : IsTightMeasureSet ((fun p ↦ (γOf p : Measure (E × E))) '' S) := by
    refine (TauCeti.isTightMeasureSet_setOfPred_isCoupling
      (isTightMeasureSet_singleton (μ := μ))
      (isTightMeasureSet_singleton (μ := ν))).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hγ_coup p hp
  have hSub_int : ∀ p ∈ S,
      let γ : Measure (E × E) := γOf p
      let ζ : E × E → E := vecRnDeriv p.q γ
      let f' : E × E → EReal := fun z ↦ max (C_bot : EReal) (c (z.1, z.2, ζ z))
      (∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ) ≤ ENNReal.ofReal K₀ := by
    intro p hp
    rcases hp with ⟨⟨γ₀, hγ₀, hmem₀⟩, hle₀⟩
    have hpos : p.gamma.toJordanDecomposition.posPart = (γ₀ : Measure (E × E)) := by
      rw [hγ₀]
      exact toSignedMeasure_toJordanDecomposition_posPart (γ₀ : Measure (E × E))
    have hγ_eq : (γOf p : Measure (E × E)) = (γ₀ : Measure (E × E)) := hpos
    let γ : Measure (E × E) := γOf p
    have hprob_γ := hγ_prob p ⟨⟨γ₀, hγ₀, hmem₀⟩, hle₀⟩
    let ζ : E × E → E := vecRnDeriv p.q γ
    let f' : E × E → EReal := fun z ↦ max (C_bot : EReal) (c (z.1, z.2, ζ z))
    have hmem : (γ, p.q) ∈ bimartingalePairs μ ν := by
      change ((γOf p : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν
      rwa [hγ_eq]
    have hmem' := hmem
    rw [mem_bimartingalePairs_iff] at hmem'
    have hsupp : γ (X ×ˢ Y)ᶜ = 0 :=
      isCoupling_measure_prod_compl_eq_zero hmem'.1 hX hY hμX hνY
    have hcost_eq : m2otFunctional X Y c p = erealIntegral γ f' := by
      have hγOf_eq : γOf p = γ₀ := Subtype.ext hpos
      have hp_eq : p = ⟨γ.toSignedMeasure, p.q⟩ :=
        BimartingaleMeasurePair.ext (by
          rw [hγ₀]
          exact congrArg
            (fun m : FiniteMeasure (E × E) ↦ (m : Measure (E × E)).toSignedMeasure)
            hγOf_eq.symm) rfl
      rw [hp_eq, m2otFunctional_eq_erealIntegral hsupp hmem'.2.2]
      refine erealIntegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hsupp] with z hz
      exact (max_eq_right (hC_bot z.1 hz.1 z.2 hz.2 (ζ z))).symm
    have hf'_aem : AEMeasurable f' γ := by
      refine (aemeasurable_cost_comp_of_lscOn hX hY hc1_lsc hsupp
        (measurable_vecRnDeriv p.q γ)).congr ?_
      filter_upwards [ae_iff.mpr hsupp] with z hz
      exact (max_eq_right (hC_bot z.1 hz.1 z.2 hz.2 (ζ z))).symm
    have hf'_bot : ∀ z, (C_bot : EReal) ≤ f' z := fun z ↦ le_max_left _ _
    have hI := erealIntegral_eq_add_lintegral_sub_const hf'_aem hf'_bot
    rw [probReal_univ, mul_one, ← hcost_eq] at hI
    have hsum_le : (C_bot : EReal) +
        ((∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ : ℝ≥0∞) : EReal) ≤ (C₀ : EReal) :=
      hI.symm.trans_le hle₀
    have hdiff_le : ((∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ : ℝ≥0∞) : EReal) ≤
        ((C₀ - C_bot : ℝ) : EReal) := by
      rw [← EReal.add_le_add_iff_coe_right C_bot, ← EReal.coe_add, sub_add_cancel,
        add_comm]
      exact hsum_le
    have hK₀_le : ((C₀ - C_bot : ℝ) : EReal) ≤ (K₀ : EReal) :=
      EReal.coe_le_coe_iff.mpr (le_max_left _ _)
    have hfin_int : ∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ ≤ ENNReal.ofReal K₀ := by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
        EReal.coe_ennreal_ofReal, max_eq_left hK₀_pos.le]
      exact hdiff_le.trans hK₀_le
    exact hfin_int
  have hvar_eq : ∀ p ∈ S,
      p.q.variation = (γOf p : Measure (E × E)).withDensity
        (fun z ↦ ‖vecRnDeriv p.q (γOf p : Measure (E × E)) z‖ₑ) := fun p hp ↦ by
    rcases hp.1 with ⟨γ₀, hγ₀, hmem₀⟩
    have hpos : p.gamma.toJordanDecomposition.posPart = (γ₀ : Measure (E × E)) := by
      rw [hγ₀]
      exact toSignedMeasure_toJordanDecomposition_posPart (γ₀ : Measure (E × E))
    have hγ_eq : (γOf p : Measure (E × E)) = (γ₀ : Measure (E × E)) := hpos
    have hmem : ((γOf p : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν := by
      rwa [hγ_eq]
    rw [mem_bimartingalePairs_iff] at hmem
    have hq_wd : (γOf p : Measure (E × E)).withDensityᵥ (vecRnDeriv p.q (γOf p : Measure (E × E)))
        = p.q :=
      (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.q _).mp hmem.2.2
    have hvar :=
      Measure.variation_withDensityᵥ (integrable_vecRnDeriv p.q (γOf p : Measure (E × E)))
    rwa [hq_wd] at hvar
  let Cq : ℝ≥0 := ⟨K₀ + max (C_bot + C₁) 0, by positivity⟩
  have hq_mass : ∀ p ∈ S, p.q.variation Set.univ ≤ (Cq : ENNReal) := fun p hp ↦ by
    have hprob := hγ_prob p hp
    have hcoup := hγ_coup p hp
    have hsupp : (γOf p : Measure (E × E)) (X ×ˢ Y)ᶜ = 0 :=
      isCoupling_measure_prod_compl_eq_zero hcoup hX hY hμX hνY
    let γ : Measure (E × E) := γOf p
    let ζ : E × E → E := vecRnDeriv p.q γ
    let f' : E × E → EReal := fun z ↦ max (C_bot : EReal) (c (z.1, z.2, ζ z))
    have hbound : ∀ᵐ z ∂γ, ‖ζ z‖ₑ ≤
        (f' z - (C_bot : EReal)).toENNReal + ENNReal.ofReal (max (C_bot + C₁) 0) := by
      filter_upwards [ae_iff.mpr hsupp] with z hz
      have hz_bd : ((‖ζ z‖ : ℝ) : EReal) ≤ f' z + (C₁ : EReal) := by
        have hf'_eq : f' z = c (z.1, z.2, ζ z) := max_eq_right (hC_bot z.1 hz.1 z.2 hz.2 (ζ z))
        rw [hf'_eq]
        simpa only [one_mul, EReal.coe_one] using hC₁_bd z.1 hz.1 z.2 hz.2 (ζ z)
      induction hf : f' z using EReal.rec with
      | bot =>
        have hbot : (C_bot : EReal) ≤ f' z := le_max_left _ _
        rw [hf] at hbot
        exact absurd hbot (not_le.mpr (EReal.bot_lt_coe _))
      | top => simp
      | coe r =>
        rw [hf] at hz_bd
        have hCb_le : C_bot ≤ r := by
          have h1 : (C_bot : EReal) ≤ f' z := le_max_left _ _
          rw [hf] at h1
          exact EReal.coe_le_coe_iff.mp h1
        have hn_le : ‖ζ z‖ ≤ r + C₁ :=
          EReal.coe_le_coe_iff.mp (by simpa [← EReal.coe_add] using hz_bd)
        have hn_le' : ‖ζ z‖ ≤ (r - C_bot) + max (C_bot + C₁) 0 := by
          linarith [le_max_left (C_bot + C₁) 0]
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ofReal_norm,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hCb_le) (le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal hn_le'
    rw [hvar_eq p hp, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ z, ‖ζ z‖ₑ ∂γ
        ≤ ∫⁻ z, ((f' z - (C_bot : EReal)).toENNReal + ENNReal.ofReal (max (C_bot + C₁) 0)) ∂γ :=
          lintegral_mono_ae hbound
      _ = (∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ) +
          ENNReal.ofReal (max (C_bot + C₁) 0) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal K₀ + ENNReal.ofReal (max (C_bot + C₁) 0) :=
          add_le_add (hSub_int p hp) le_rfl
      _ = (Cq : ENNReal) := by
          rw [← ENNReal.ofReal_add hK₀_pos.le (le_max_right _ _)]
          exact ENNReal.ofReal_coe_nnreal (p := Cq)
  have hq_tight : IsTightMeasureSet ((fun p : BimartingaleMeasurePair E ↦ p.q.variation) '' S) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let δ : ℝ := ε.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    have hε_eq : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal hε_top
    obtain ⟨M_δ, hM_comp, hM_cl, hM_bd⟩ :=
      exists_compact_compl_lintegral_one_add_norm_le hμ hν hδ
    let slope : ℝ := 2 * K₀ / δ + 1
    rw [isSuperlinearReal_def] at hh_sup
    obtain ⟨r, _, hr_tail⟩ := hh_sup slope
    let r' : ℝ := max r (|C_bot| + 1)
    let N_δ : Set (E × E) := Metric.closedBall (0 : E) r' ×ˢ Metric.closedBall (0 : E) r'
    have hN_comp : IsCompact N_δ := (isCompact_closedBall 0 r').prod (isCompact_closedBall 0 r')
    have hN_cl : IsClosed N_δ := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    refine ⟨M_δ ∪ N_δ, hM_comp.union hN_comp, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hcoup := hγ_coup p hp
    have hsupp : (γOf p : Measure (E × E)) (X ×ˢ Y)ᶜ = 0 :=
      isCoupling_measure_prod_compl_eq_zero hcoup hX hY hμX hνY
    let γ : Measure (E × E) := γOf p
    let ζ : E × E → E := vecRnDeriv p.q γ
    let f' : E × E → EReal := fun z ↦ max (C_bot : EReal) (c (z.1, z.2, ζ z))
    let Bζ : Set (E × E) := { z : E × E | ‖ζ z‖ ≤ 1 + ‖z.1‖ + ‖z.2‖ }
    have hBζ_meas : MeasurableSet Bζ :=
      measurableSet_le (measurable_vecRnDeriv p.q γ).norm
        (measurable_const.add (continuous_norm.measurable.comp measurable_fst) |>.add
          (continuous_norm.measurable.comp measurable_snd))
    have hsplit : (M_δ ∪ N_δ)ᶜ ⊆ (M_δᶜ ∩ Bζ) ∪ (N_δᶜ ∩ Bζᶜ) := fun z hz ↦ by
      simp only [compl_union, mem_inter_iff, mem_compl_iff] at hz ⊢
      by_cases hzB : z ∈ Bζ
      · exact Or.inl ⟨hz.1, hzB⟩
      · exact Or.inr ⟨hz.2, hzB⟩
    have hpart1 : ∫⁻ z in M_δᶜ ∩ Bζ, ‖ζ z‖ₑ ∂γ ≤ ENNReal.ofReal (δ / 2) := by
      calc ∫⁻ z in M_δᶜ ∩ Bζ, ‖ζ z‖ₑ ∂γ
          ≤ ∫⁻ z in M_δᶜ ∩ Bζ, ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖) ∂γ := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z hz ↦ ?_)
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hz.2
        _ ≤ ∫⁻ z in M_δᶜ, ENNReal.ofReal (1 + ‖z.1‖ + ‖z.2‖) ∂γ :=
            lintegral_mono_set inter_subset_left
        _ ≤ ENNReal.ofReal (δ / 2) := hM_bd γ hcoup
    have hpart2 : ∫⁻ z in N_δᶜ ∩ Bζᶜ, ‖ζ z‖ₑ ∂γ ≤ ENNReal.ofReal (δ / 2) := by
      have hα_pos : 0 < 2 * K₀ / δ := by positivity
      have h_mul_le : ∀ᵐ z ∂γ.restrict (N_δᶜ ∩ Bζᶜ),
          ENNReal.ofReal (2 * K₀ / δ) * ‖ζ z‖ₑ ≤ (f' z - (C_bot : EReal)).toENNReal := by
        rw [ae_restrict_iff' (hN_cl.measurableSet.compl.inter hBζ_meas.compl)]
        filter_upwards [ae_iff.mpr hsupp] with z hzXY ⟨hzN, hzB⟩
        have hr'_lt_sum : r' < 1 + ‖z.1‖ + ‖z.2‖ := by
          by_contra hle
          have h1 : ‖z.1‖ ≤ r' := by linarith [norm_nonneg z.2]
          have h2 : ‖z.2‖ ≤ r' := by linarith [norm_nonneg z.1]
          exact hzN ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1,
            by simpa [Metric.mem_closedBall, dist_zero_right] using h2⟩
        have hB_gt : 1 + ‖z.1‖ + ‖z.2‖ < ‖ζ z‖ := lt_of_not_ge hzB
        have hr'_lt : r' < ‖ζ z‖ := hr'_lt_sum.trans hB_gt
        have hr_le : r ≤ ‖ζ z‖ := (le_max_left r (|C_bot| + 1)).trans hr'_lt.le
        have hCb_le : |C_bot| + 1 ≤ ‖ζ z‖ := (le_max_right r (|C_bot| + 1)).trans hr'_lt.le
        have h_real : (2 * K₀ / δ) * ‖ζ z‖ ≤ h (ζ z) - C_bot := by
          have htail := hr_tail (ζ z) hr_le
          dsimp only [slope] at htail
          linarith [le_abs_self C_bot]
        have hf'_ge : ((h (ζ z) : ℝ) : EReal) ≤ f' z :=
          (hhc z.1 hzXY.1 z.2 hzXY.2 (ζ z)).trans (le_max_right _ _)
        have hsub_ge : ((h (ζ z) - C_bot : ℝ) : EReal) ≤ f' z - (C_bot : EReal) := by
          rw [EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg]
          exact add_le_add hf'_ge le_rfl
        have henn_ge : ENNReal.ofReal ((2 * K₀ / δ) * ‖ζ z‖) ≤ (f' z - (C_bot : EReal)).toENNReal :=
          (ENNReal.ofReal_le_ofReal h_real).trans (by
            simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hsub_ge)
        rw [ENNReal.ofReal_mul hα_pos.le, ofReal_norm] at henn_ge
        exact henn_ge
      have h_int_mul : ENNReal.ofReal (2 * K₀ / δ) * ∫⁻ z in N_δᶜ ∩ Bζᶜ, ‖ζ z‖ₑ ∂γ ≤
          ENNReal.ofReal K₀ := by
        calc ENNReal.ofReal (2 * K₀ / δ) * ∫⁻ z in N_δᶜ ∩ Bζᶜ, ‖ζ z‖ₑ ∂γ
            = ∫⁻ z in N_δᶜ ∩ Bζᶜ, ENNReal.ofReal (2 * K₀ / δ) * ‖ζ z‖ₑ ∂γ := by
              rw [lintegral_const_mul _ (measurable_vecRnDeriv p.q γ).eNorm]
          _ ≤ ∫⁻ z in N_δᶜ ∩ Bζᶜ, (f' z - (C_bot : EReal)).toENNReal ∂γ :=
              lintegral_mono_ae h_mul_le
          _ ≤ ∫⁻ z, (f' z - (C_bot : EReal)).toENNReal ∂γ :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal K₀ := hSub_int p hp
      have hα_ne0 : ENNReal.ofReal (2 * K₀ / δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
      have hα_ne_top : ENNReal.ofReal (2 * K₀ / δ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle_div : ∫⁻ z in N_δᶜ ∩ Bζᶜ, ‖ζ z‖ₑ ∂γ ≤
          ENNReal.ofReal K₀ / ENNReal.ofReal (2 * K₀ / δ) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hα_ne0) (Or.inl hα_ne_top)).mpr
          (by rwa [mul_comm])
      refine hle_div.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos hα_pos]
      congr 1
      field_simp [hK₀_pos.ne', hδ.ne']
    dsimp only
    rw [hvar_eq p hp, withDensity_apply _ (hM_cl.union hN_cl).measurableSet.compl]
    calc ∫⁻ z in (M_δ ∪ N_δ)ᶜ, ‖ζ z‖ₑ ∂γ
        ≤ ∫⁻ z in (M_δᶜ ∩ Bζ) ∪ (N_δᶜ ∩ Bζᶜ), ‖ζ z‖ₑ ∂γ := lintegral_mono_set hsplit
      _ ≤ (∫⁻ z in M_δᶜ ∩ Bζ, ‖ζ z‖ₑ ∂γ) + ∫⁻ z in N_δᶜ ∩ Bζᶜ, ‖ζ z‖ₑ ∂γ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hpart1 hpart2
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hε_eq]
  exact isCompact_closure_bimartingaleMeasurePair_of_tight hγ_spec hγ_mass hγ_tight hq_mass hq_tight

/-- **Existence of optimal bi-martingale plans** (sublevel / `m2otFunctional` form): under
`(H1)`--`(H3)` on closed sets `X, Y` supporting `μ, ν`, if `m2otInf X Y c μ ν < ⊤`, then
`m2otFunctional X Y c` attains its minimum over `BimartingaleMeasurePair E` restricted to `ΓQ(μ,
ν)`. -/
theorem exists_isMinOn_m2otFunctional {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    (hfin : m2otInf X Y c μ ν < ⊤) :
    ∃ (p : BimartingaleMeasurePair E) (γ : FiniteMeasure (E × E)),
      p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
        ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν ∧
        m2otFunctional X Y c p = m2otInf X Y c μ ν ∧
        IsMinOn (m2otFunctional X Y c)
          {q : BimartingaleMeasurePair E | ∃ γ' : FiniteMeasure (E × E),
            q.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
              ((γ' : Measure (E × E)), q.q) ∈ bimartingalePairs μ ν} p := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  obtain ⟨_, _, C_bot, hC_bot⟩ := hc.1
  have hinf_ge : (C_bot : EReal) ≤ m2otInf X Y c μ ν :=
    coe_le_m2otInf_of_hasCostH1 hX hY hμX hνY hC_bot
  have hinf_bot : m2otInf X Y c μ ν ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe C_bot) hinf_ge)
  let C₀ : ℝ := (m2otInf X Y c μ ν).toReal + 1
  have hinf_lt : m2otInf X Y c μ ν < (C₀ : EReal) := by
    rw [← EReal.coe_toReal hfin.ne hinf_bot]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  have hS_ne : (m2otSublevelSet X Y c μ ν C₀).Nonempty := by
    by_contra hne
    have h_all : ∀ (q : BimartingaleMeasurePair E),
        (∃ γ' : FiniteMeasure (E × E), q.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
          ((γ' : Measure (E × E)), q.q) ∈ bimartingalePairs μ ν) →
        (C₀ : EReal) ≤ m2otFunctional X Y c q := fun q hq ↦ by
      by_contra hlt
      exact hne ⟨q, hq, (lt_of_not_ge hlt).le⟩
    have h_le : (C₀ : EReal) ≤ m2otInf X Y c μ ν := by
      rw [m2otInf_def]
      exact le_iInf fun q ↦ le_iInf (h_all q)
    exact absurd hinf_lt (not_lt_of_ge h_le)
  have hS_comp : IsCompact (m2otSublevelSet X Y c μ ν C₀) :=
    isCompact_m2otSublevelSet hX hY hμ hν hμX hνY hc C₀
  have h_lsc : LowerSemicontinuousOn (m2otFunctional X Y c) (m2otSublevelSet X Y c μ ν C₀) :=
    (lowerSemicontinuous_m2otFunctional hX hY hc).lowerSemicontinuousOn _
  obtain ⟨p, hpS, hp_min⟩ := h_lsc.exists_isMinOn hS_ne hS_comp
  rcases hpS with ⟨⟨γ, hγ, hmem⟩, hp_le⟩
  let D : Set (BimartingaleMeasurePair E) :=
    {q : BimartingaleMeasurePair E | ∃ γ' : FiniteMeasure (E × E),
      q.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
        ((γ' : Measure (E × E)), q.q) ∈ bimartingalePairs μ ν}
  have hp_min_D : IsMinOn (m2otFunctional X Y c) D p := fun q hq ↦ by
    by_cases hq_le : m2otFunctional X Y c q ≤ (C₀ : EReal)
    · exact hp_min ⟨hq, hq_le⟩
    · exact hp_le.trans (lt_of_not_ge hq_le).le
  have hp_eq : m2otFunctional X Y c p = m2otInf X Y c μ ν := by
    refine le_antisymm ?_ ?_
    · rw [m2otInf_def]
      exact le_iInf fun q ↦ le_iInf fun hq ↦ hp_min_D hq
    · rw [m2otInf_def]
      exact iInf₂_le p ⟨γ, hγ, hmem⟩
  exact ⟨p, γ, hγ, hmem, hp_eq, hp_min_D⟩

/-- **Existence of optimal bi-martingale plans**: under `(H1)`--`(H3)` on closed sets `X, Y`
supporting `μ, ν`, if `m2otInf X Y c μ ν < ⊤`, then there exists `(γ, q) ∈ ΓQ(μ, ν)` attaining
`m2otInf X Y c μ ν`. -/
theorem exists_isMinOn_bimartingalePairs {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    (hfin : m2otInf X Y c μ ν < ⊤) :
    ∃ p ∈ bimartingalePairs μ ν,
      m2otPairCost c p = m2otInf X Y c μ ν ∧
        IsMinOn (m2otPairCost c) (bimartingalePairs μ ν) p := by
  have := hμ.isProbabilityMeasure
  obtain ⟨p₀, γ, hγ, hmem, hp₀_eq, hp₀_min⟩ :=
    exists_isMinOn_m2otFunctional hX hY hμ hν hμX hνY hc hfin
  have hmem' := hmem
  rw [mem_bimartingalePairs_iff] at hmem'
  let γm : Measure (E × E) := γ
  have hsupp : γm (X ×ˢ Y)ᶜ = 0 := isCoupling_measure_prod_compl_eq_zero hmem'.1 hX hY hμX hνY
  have hp₀_cost : m2otFunctional X Y c p₀ = m2otPairCost c (γm, p₀.q) := by
    have heq : p₀ = ⟨γm.toSignedMeasure, p₀.q⟩ := BimartingaleMeasurePair.ext hγ rfl
    rw [heq]
    exact m2otFunctional_eq_erealIntegral hsupp hmem'.2.2
  refine ⟨(γm, p₀.q), hmem, hp₀_cost.symm.trans hp₀_eq, fun q hq ↦ ?_⟩
  rw [← hp₀_cost, hp₀_eq]
  exact m2otInf_le_m2otPairCost hX hY hμX hνY c hq

end SublevelCompactness

end Papers.arxiv_2510_27451
