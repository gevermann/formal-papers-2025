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

public import Papers.arxiv_2510_27451.Existence

/-!
# Three-Plan Reformulation of Bi-Martingale Optimal Transport

This module formalizes the 3-plan linear programming reformulation (`\eqref{eq:3plans}`) of
`(M²OT)` and Proposition `\ref{prop:gammaq-omega}` from Section `\label{ssec:3-plans}` of Karol
Bołbotowski, *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`),
including the canonical lift `threePlanOfPair` (`\eqref{eq:omega-gamma}`), the conditional
barycenter projection `pairOfThreePlan`, equality of optimal values, transfer of minimizers, and
strict-convexity uniqueness of optimal 3-plans.

## Main declarations

* `Papers.arxiv_2510_27451.threePlanSet`: admissible 3-plans `\Sigma(\mu, \nu)` on
  `E × E × E`.
* `Papers.arxiv_2510_27451.threePlanCost`, `Papers.arxiv_2510_27451.threePlanInf`:
  3-plan transport cost objective and infimal value (`\eqref{eq:3plans}`).
* `Papers.arxiv_2510_27451.threePlanOfPair`,
  `Papers.arxiv_2510_27451.threePlanOfPair_mem_threePlanSet`,
  `Papers.arxiv_2510_27451.threePlanCost_threePlanOfPair_eq`: canonical lift
  `\eqref{eq:omega-gamma}` from bi-martingale pairs to admissible 3-plans.
* `Papers.arxiv_2510_27451.pairOfThreePlan`,
  `Papers.arxiv_2510_27451.pairOfThreePlan_mem_bimartingalePairs`,
  `Papers.arxiv_2510_27451.m2otPairCost_pairOfThreePlan_le`: conditional barycenter projection
  from 3-plans to bi-martingale pairs and Jensen cost contraction.
* `Papers.arxiv_2510_27451.m2otInf_eq_threePlanInf`,
  `Papers.arxiv_2510_27451.threePlanOfPair_isMinOn_of_isMinOn`,
  `Papers.arxiv_2510_27451.pairOfThreePlan_isMinOn_of_isMinOn`,
  `Papers.arxiv_2510_27451.eq_threePlanOfPair_of_isMinOn_strictConvexEReal`: Proposition
  `\ref{prop:gammaq-omega}`.

## Source correspondence

* Section `\label{ssec:3-plans}` (`prop:gammaq-omega`, `\eqref{eq:3plans}`,
  `\eqref{eq:omega-gamma}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section ThreePlans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Admissible 3-plans and transport cost -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The set of admissible 3-plans `\Sigma(\mu, \nu)`: probability measures
`\varpi` on `E × E × E` whose `(1, 2)`-marginal couples `\mu` and `\nu` and whose `(1, 3)`-
and `(2, 3)`-marginals are martingale couplings onto `\pi_3 # \varpi`. -/
@[expose] def threePlanSet (μ ν : Measure E) : Set (Measure (E × E × E)) :=
  { ϖ : Measure (E × E × E) | IsProbabilityMeasure ϖ ∧
    TauCeti.IsCoupling (ϖ.map fun r ↦ (r.1, r.2.1)) μ ν ∧
    IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.1, r.2.2)) μ (ϖ.map fun r ↦ r.2.2) ∧
    IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.2.1, r.2.2)) ν (ϖ.map fun r ↦ r.2.2) }

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `threePlanSet`. -/
lemma threePlanSet_def (μ ν : Measure E) :
    threePlanSet μ ν =
      { ϖ : Measure (E × E × E) | IsProbabilityMeasure ϖ ∧
        TauCeti.IsCoupling (ϖ.map fun r ↦ (r.1, r.2.1)) μ ν ∧
        IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.1, r.2.2)) μ (ϖ.map fun r ↦ r.2.2) ∧
        IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.2.1, r.2.2)) ν (ϖ.map fun r ↦ r.2.2) } :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
@[simp] lemma mem_threePlanSet_iff {μ ν : Measure E} {ϖ : Measure (E × E × E)} :
    ϖ ∈ threePlanSet μ ν ↔
      IsProbabilityMeasure ϖ ∧
        TauCeti.IsCoupling (ϖ.map fun r ↦ (r.1, r.2.1)) μ ν ∧
        IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.1, r.2.2)) μ (ϖ.map fun r ↦ r.2.2) ∧
        IsMartingaleCouplingMeasure (ϖ.map fun r ↦ (r.2.1, r.2.2)) ν (ϖ.map fun r ↦ r.2.2) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Support nullness on `(X ×ˢ (Y ×ˢ Set.univ))ᶜ` for any 3-plan `\varpi \in \Sigma(\mu, \nu)`
whenever `\mu Xᶜ = 0` and `\nu Yᶜ = 0`. -/
lemma threePlan_prod_compl_eq_zero {μ ν : Measure E} {X Y : Set E}
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) :
    ϖ (X ×ˢ (Y ×ˢ Set.univ))ᶜ = 0 := by
  rw [mem_threePlanSet_iff] at hϖ
  have hcoup : TauCeti.IsCoupling (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) μ ν := hϖ.2.1
  have hT_meas : Measurable (fun r : E × E × E ↦ (r.1, r.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  obtain ⟨A, hXA, hAm, hμA⟩ := exists_measurable_superset_of_null hμX
  obtain ⟨B, hYB, hBm, hνB⟩ := exists_measurable_superset_of_null hνY
  have hsub : (X ×ˢ (Y ×ˢ Set.univ))ᶜ ⊆
      (fun r : E × E × E ↦ r.1) ⁻¹' A ∪ (fun r : E × E × E ↦ r.2.1) ⁻¹' B := by
    intro r hr
    by_contra hnot
    simp only [mem_union, mem_preimage, not_or] at hnot
    apply hr
    refine ⟨?_, ?_, mem_univ _⟩
    · by_contra hx; exact hnot.1 (hXA hx)
    · by_contra hy; exact hnot.2 (hYB hy)
  have h1 : ϖ ((fun r : E × E × E ↦ r.1) ⁻¹' A) = 0 := by
    have hpre : (fun r : E × E × E ↦ r.1) ⁻¹' A =
        (fun r : E × E × E ↦ (r.1, r.2.1)) ⁻¹' (Prod.fst ⁻¹' A) := rfl
    rw [hpre, ← Measure.map_apply hT_meas (measurable_fst hAm),
      ← Measure.fst_apply hAm, hcoup.fst_eq, hμA]
  have h2 : ϖ ((fun r : E × E × E ↦ r.2.1) ⁻¹' B) = 0 := by
    have hpre : (fun r : E × E × E ↦ r.2.1) ⁻¹' B =
        (fun r : E × E × E ↦ (r.1, r.2.1)) ⁻¹' (Prod.snd ⁻¹' B) := rfl
    rw [hpre, ← Measure.map_apply hT_meas (measurable_snd hBm),
      ← Measure.snd_apply hBm, hcoup.snd_eq, hνB]
  exact measure_mono_null hsub (measure_union_null h1 h2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Transport cost objective of the 3-plan problem. -/
@[expose] noncomputable def threePlanCost (c : E × E × E → EReal)
    (ϖ : Measure (E × E × E)) : EReal :=
  erealIntegral ϖ c

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `threePlanCost`. -/
lemma threePlanCost_def (c : E × E × E → EReal) (ϖ : Measure (E × E × E)) :
    threePlanCost c ϖ = erealIntegral ϖ c :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Infimal value of the 3-plan linear programming problem. -/
@[expose] noncomputable def threePlanInf (c : E × E × E → EReal) (μ ν : Measure E) : EReal :=
  ⨅ (ϖ : Measure (E × E × E)) (_ : ϖ ∈ threePlanSet μ ν), threePlanCost c ϖ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `threePlanInf`. -/
lemma threePlanInf_def (c : E × E × E → EReal) (μ ν : Measure E) :
    threePlanInf c μ ν =
      ⨅ (ϖ : Measure (E × E × E)) (_ : ϖ ∈ threePlanSet μ ν), threePlanCost c ϖ :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each feasible 3-plan in `threePlanSet μ ν` bounds `threePlanInf c μ ν` from above. -/
lemma threePlanInf_le_threePlanCost {μ ν : Measure E} (c : E × E × E → EReal)
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν) :
    threePlanInf c μ ν ≤ threePlanCost c ϖ := by
  rw [threePlanInf_def]
  exact iInf₂_le ϖ hϖ

/-! ### Canonical lift `threePlanOfPair` from bi-martingale pairs to 3-plans -/

omit [BorelSpace E] in
/-- Canonical lift sending a measure pair `(\gamma, q)` to the 3-plan
`(\pi_1, \pi_2, \mathrm{d}q/\mathrm{d}\gamma) \# \gamma`. -/
@[expose] noncomputable def threePlanOfPair
    (p : Measure (E × E) × VectorMeasure (E × E) E) : Measure (E × E × E) :=
  p.1.map fun xy ↦ (xy.1, xy.2, vecRnDeriv p.2 p.1 xy)

omit [BorelSpace E] in
/-- Definitional unfolding of `threePlanOfPair`. -/
lemma threePlanOfPair_def (p : Measure (E × E) × VectorMeasure (E × E) E) :
    threePlanOfPair p = p.1.map fun xy ↦ (xy.1, xy.2, vecRnDeriv p.2 p.1 xy) :=
  rfl

/-- Any admissible bi-martingale pair `p ∈ ΓQ(μ, ν)` lifts via `threePlanOfPair` to an
admissible 3-plan in `threePlanSet μ ν`. -/
theorem threePlanOfPair_mem_threePlanSet {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    threePlanOfPair p ∈ threePlanSet μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hp' := hp
  rw [mem_bimartingalePairs_iff] at hp'
  have hcoup : TauCeti.IsCoupling p.1 μ ν := hp'.1
  have hprob : IsProbabilityMeasure p.1 := hcoup.isProbabilityMeasure
  let ζ : E × E → E := vecRnDeriv p.2 p.1
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  have hζ_int : Integrable ζ p.1 := integrable_vecRnDeriv p.2 p.1
  have hq_eq : p.1.withDensityᵥ ζ = p.2 :=
    (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.2 p.1).mp hp'.2.2
  have hbm : IsBimartingale p.1 ζ μ ν :=
    (isBimartingale_iff_mem_bimartingalePairs hμ hν hζ_meas hζ_int).mpr (by
      simpa only [hq_eq] using hp)
  rw [isBimartingale_def] at hbm
  let T : E × E → E × E × E := fun xy ↦ (xy.1, xy.2, ζ xy)
  have hT_meas : Measurable T := measurable_fst.prodMk (measurable_snd.prodMk hζ_meas)
  have hT_eq : (fun xy : E × E ↦ (xy.1, xy.2, vecRnDeriv p.2 p.1 xy)) = T := rfl
  rw [mem_threePlanSet_iff, threePlanOfPair_def, hT_eq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr hprob, ?_, ?_, ?_⟩
  · have hf1 : Measurable (fun r : E × E × E ↦ (r.1, r.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap : (p.1.map T).map (fun r : E × E × E ↦ (r.1, r.2.1)) = p.1 := by
      rw [Measure.map_map hf1 hT_meas]
      have hid : ((fun r : E × E × E ↦ (r.1, r.2.1)) ∘ T) = id := by
        ext ⟨x, y⟩ <;> rfl
      rw [hid, Measure.map_id]
    rw [hmap]
    exact hcoup
  · have hf2 : Measurable (fun r : E × E × E ↦ (r.1, r.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hf3 : Measurable (fun r : E × E × E ↦ r.2.2) :=
      measurable_snd.comp measurable_snd
    have hmap1 : (p.1.map T).map (fun r : E × E × E ↦ (r.1, r.2.2)) =
        p.1.map (fun xy : E × E ↦ (xy.1, ζ xy)) := by
      rw [Measure.map_map hf2 hT_meas]
      rfl
    have hmap2 : (p.1.map T).map (fun r : E × E × E ↦ r.2.2) = p.1.map ζ := by
      rw [Measure.map_map hf3 hT_meas]
      rfl
    rw [hmap1, hmap2]
    exact hbm.2.2.2.1
  · have hf4 : Measurable (fun r : E × E × E ↦ (r.2.1, r.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    have hf3 : Measurable (fun r : E × E × E ↦ r.2.2) :=
      measurable_snd.comp measurable_snd
    have hmap1 : (p.1.map T).map (fun r : E × E × E ↦ (r.2.1, r.2.2)) =
        p.1.map (fun xy : E × E ↦ (xy.2, ζ xy)) := by
      rw [Measure.map_map hf4 hT_meas]
      rfl
    have hmap2 : (p.1.map T).map (fun r : E × E × E ↦ r.2.2) = p.1.map ζ := by
      rw [Measure.map_map hf3 hT_meas]
      rfl
    rw [hmap1, hmap2]
    exact hbm.2.2.2.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The graph map `xy ↦ (xy.1, xy.2, ζ xy)` of a measurable function `ζ : E × E → E` into
`E × E × E` is a `MeasurableEmbedding` on a second-countable Borel space. -/
private lemma measurableEmbedding_graph [SecondCountableTopology E] {ζ : E × E → E}
    (hζ : Measurable ζ) :
    MeasurableEmbedding (fun xy : E × E ↦ (xy.1, xy.2, ζ xy)) := by
  let T : E × E → E × E × E := fun xy ↦ (xy.1, xy.2, ζ xy)
  refine ⟨?_, measurable_fst.prodMk (measurable_snd.prodMk hζ), fun {s} hs ↦ ?_⟩
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · have himg : T '' s =
        (fun r : E × E × E ↦ (r.1, r.2.1)) ⁻¹' s ∩
          { r : E × E × E | r.2.2 = ζ (r.1, r.2.1) } := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨xy, hxy, rfl⟩
        exact ⟨hxy, rfl⟩
      · rintro ⟨hr1, hr2⟩
        refine ⟨(r.1, r.2.1), hr1, ?_⟩
        exact Prod.ext rfl (Prod.ext rfl hr2.symm)
    rw [himg]
    have hproj : Measurable (fun r : E × E × E ↦ (r.1, r.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact (hproj hs).inter (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (hζ.comp hproj))

/-- The 3-plan cost of `threePlanOfPair p` agrees with `m2otPairCost c p`. -/
theorem threePlanCost_threePlanOfPair_eq (c : E × E × E → EReal)
    (p : Measure (E × E) × VectorMeasure (E × E) E) :
    threePlanCost c (threePlanOfPair p) = m2otPairCost c p := by
  have hT := measurableEmbedding_graph (measurable_vecRnDeriv p.2 p.1)
  rw [threePlanCost_def, threePlanOfPair_def, erealIntegral_def, m2otPairCost_def,
    erealIntegral_def, hT.lintegral_map, hT.lintegral_map]

/-! ### Conditional barycenter projection `pairOfThreePlan` and Jensen contraction -/

/-- Canonical map sending a 3-plan `\varpi` on `E × E × E` to
`(γ, γ.withDensityᵥ ζ)`, where `\gamma = \pi_{1,2} \# \varpi` and `\zeta(x, y) = \int z\,
\varpi_{x,y}(\mathrm{d}z)` is the conditional barycenter along the regular conditional kernel
of `\varpi` disintegrated over `E × E` (defaulting to `(\gamma, 0)` when `\varpi` is not a
finite measure). -/
@[expose] noncomputable def pairOfThreePlan (ϖ : Measure (E × E × E)) :
    Measure (E × E) × VectorMeasure (E × E) E :=
  let := Classical.propDecidable
  let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
  if _hfin : IsFiniteMeasure ϖ then
    let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
    have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
    (γ, γ.withDensityᵥ fun xy : E × E ↦ ∫ z : E, z ∂(ϖ'.condKernel xy))
  else
    (γ, 0)

/-- Evaluation of `pairOfThreePlan ϖ` for any finite measure `ϖ` on `E × E × E`. -/
lemma pairOfThreePlan_eq_of_isFiniteMeasure (ϖ : Measure (E × E × E))
    [IsFiniteMeasure ϖ] :
    pairOfThreePlan ϖ =
      let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
      let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
      have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
      (γ, γ.withDensityᵥ fun xy : E × E ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)) := by
  classical
  unfold pairOfThreePlan
  simp only [‹IsFiniteMeasure ϖ›, ↓reduceDIte]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma fst_map_prodAssoc_symm (ϖ : Measure (E × E × E)) :
    (ϖ.map MeasurableEquiv.prodAssoc.symm).fst = ϖ.map fun r : E × E × E ↦ (r.1, r.2.1) := by
  rw [Measure.fst, Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma snd_map_prodAssoc_symm (ϖ : Measure (E × E × E)) :
    (ϖ.map MeasurableEquiv.prodAssoc.symm).snd = ϖ.map fun r : E × E × E ↦ r.2.2 := by
  rw [Measure.snd, Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable]
  rfl

private lemma measurable_barycenter_condKernel (ϖ' : Measure ((E × E) × E))
    [IsFiniteMeasure ϖ'] :
    Measurable (fun xy : E × E ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)) :=
  (stronglyMeasurable_id.integral_kernel (κ := ϖ'.condKernel)).measurable

private lemma integrable_snd_threePlan {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν) :
    Integrable (fun r : E × E × E ↦ r.2.2) ϖ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hm1 := (mem_threePlanSet_iff.mp hϖ).2.2.1
  exact (integrable_map_measure continuous_id.aestronglyMeasurable
    (measurable_snd.comp measurable_snd).aemeasurable).mp hm1.integrable_id_right

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_snd_map_prodAssoc_symm {ϖ : Measure (E × E × E)}
    (hϖ_snd : Integrable (fun r : E × E × E ↦ r.2.2) ϖ) :
    Integrable (Prod.snd : (E × E) × E → E) (ϖ.map MeasurableEquiv.prodAssoc.symm) := by
  rw [integrable_map_equiv MeasurableEquiv.prodAssoc.symm]
  exact hϖ_snd

private lemma integral_inner_barycenter_eq {ϖ : Measure (E × E × E)} [IsFiniteMeasure ϖ]
    (hϖ_snd : Integrable (fun r : E × E × E ↦ r.2.2) ϖ)
    (proj : E × E → E) (hproj : Measurable proj)
    (hproj_int : Integrable proj (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)))
    {Φ : E → E} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, ‖Φ x‖ ≤ C) :
    ∫ xy : E × E,
        ⟪Φ (proj xy), (∫ z : E, z ∂((ϖ.map MeasurableEquiv.prodAssoc.symm).condKernel xy)) -
          proj xy⟫ ∂(ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) =
      ∫ r : E × E × E, ⟪Φ (proj (r.1, r.2.1)), r.2.2 - proj (r.1, r.2.1)⟫ ∂ϖ := by
  let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
  let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
  have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
  let ζ : E × E → E := fun xy ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)
  have hfst : ϖ'.fst = γ := fst_map_prodAssoc_symm ϖ
  have hϖ'_snd : Integrable (Prod.snd : (E × E) × E → E) ϖ' :=
    integrable_snd_map_prodAssoc_symm hϖ_snd
  have hϖ'_proj : Integrable (fun q : (E × E) × E ↦ proj q.1) ϖ' := by
    have h1 : Integrable (fun q : (E × E) × E ↦ proj q.1) (ϖ'.fst ⊗ₘ ϖ'.condKernel) := by
      rw [hfst]
      refine (integrable_map_measure hproj.aestronglyMeasurable
        measurable_fst.aemeasurable).mp ?_
      change Integrable proj (γ ⊗ₘ ϖ'.condKernel).fst
      rw [Measure.fst_compProd]
      exact hproj_int
    simpa only [Measure.disintegrate ϖ' ϖ'.condKernel] using h1
  have hdiff_int : Integrable (fun q : (E × E) × E ↦ q.2 - proj q.1) ϖ' :=
    hϖ'_snd.sub hϖ'_proj
  have hf_int : Integrable (fun q : (E × E) × E ↦ ⟪Φ (proj q.1), q.2 - proj q.1⟫) ϖ' := by
    refine (hdiff_int.norm.const_mul (max C 0)).mono'
      ((hΦ.comp (hproj.comp measurable_fst)).aestronglyMeasurable.inner
        hdiff_int.aestronglyMeasurable)
      (ae_of_all ϖ' fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (Φ (proj q.1)) (q.2 - proj q.1)).trans
      (mul_le_mul_of_nonneg_right ((hC (proj q.1)).trans (le_max_left C 0)) (norm_nonneg _))
  have hae_id : ∀ᵐ xy ∂γ, Integrable (id : E → E) (ϖ'.condKernel xy) := by
    rw [← hfst]
    exact hϖ'_snd.condKernel_ae
  have hLHS : ∫ xy : E × E, ⟪Φ (proj xy), ζ xy - proj xy⟫ ∂γ =
      ∫ xy : E × E, ∫ z : E, ⟪Φ (proj xy), z - proj xy⟫ ∂(ϖ'.condKernel xy) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_id] with xy hxy_int
    have hxy_id : Integrable (fun z : E ↦ z) (ϖ'.condKernel xy) := hxy_int
    have hsub : Integrable (fun z : E ↦ z - proj xy) (ϖ'.condKernel xy) :=
      hxy_id.sub (integrable_const _)
    have hcomm := (innerSL ℝ (Φ (proj xy))).integral_comp_comm hsub
    have hmean : ∫ z : E, (z - proj xy) ∂(ϖ'.condKernel xy) = ζ xy - proj xy := by
      rw [integral_sub hxy_id (integrable_const _), integral_const, probReal_univ, one_smul]
    simpa only [innerSL_apply_apply, hmean] using hcomm.symm
  rw [hLHS, ← hfst, Measure.integral_condKernel hf_int]
  dsimp only [ϖ']
  rw [integral_map_equiv MeasurableEquiv.prodAssoc.symm]
  rfl

/-- Any admissible 3-plan `ϖ ∈ threePlanSet μ ν` maps via `pairOfThreePlan` to a feasible
bi-martingale pair in `bimartingalePairs μ ν`. -/
theorem pairOfThreePlan_mem_bimartingalePairs {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν) :
    pairOfThreePlan ϖ ∈ bimartingalePairs μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hϖ' := hϖ
  rw [mem_threePlanSet_iff] at hϖ'
  have hprob : IsProbabilityMeasure ϖ := hϖ'.1
  have hcoup : TauCeti.IsCoupling (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) μ ν := hϖ'.2.1
  have hm1 := hϖ'.2.2.1
  have hm2 := hϖ'.2.2.2
  let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
  let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
  have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  let ζ : E × E → E := fun xy ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)
  have hζ_meas : Measurable ζ := measurable_barycenter_condKernel ϖ'
  let ρ : Measure E := ϖ.map fun r : E × E × E ↦ r.2.2
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp measurable_snd).aemeasurable).mpr
      hprob
  have hρ_int : Integrable (id : E → E) ρ := hm1.integrable_id_right
  have hρ : HasFiniteFirstMoment ρ := hasFiniteFirstMoment_iff.mpr ⟨hρ_prob, hρ_int⟩
  have hϖ_snd_int : Integrable (fun r : E × E × E ↦ r.2.2) ϖ := integrable_snd_threePlan hμ hϖ
  have hϖ'_snd_int := integrable_snd_map_prodAssoc_symm hϖ_snd_int
  have hζ_int : Integrable ζ γ := by
    dsimp only [γ]
    rw [← fst_map_prodAssoc_symm ϖ]
    exact hϖ'_snd_int.integral_condKernel
  rw [pairOfThreePlan_eq_of_isFiniteMeasure ϖ]
  dsimp only
  change (γ, γ.withDensityᵥ ζ) ∈ bimartingalePairs μ ν
  rw [bimartingalePairs_iff_moment_martingale hμ hν
    (withDensityᵥ_absolutelyContinuous_toENNReal γ ζ)]
  have hζ_rn : ζ =ᵐ[γ] vecRnDeriv (γ.withDensityᵥ ζ) γ :=
    ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_int rfl
  refine ⟨hcoup, fun Φ hΦ ⟨C, hC⟩ ↦ ?_, fun Ψ hΨ ⟨C, hC⟩ ↦ ?_⟩
  · have hcongr : ∫ p : E × E, ⟪Φ p.1, vecRnDeriv (γ.withDensityᵥ ζ) γ p - p.1⟫ ∂γ =
        ∫ p : E × E, ⟪Φ p.1, ζ p - p.1⟫ ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hζ_rn] with p hp
      rw [hp]
    have hπ1_meas : Measurable (fun r : E × E × E ↦ (r.1, r.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h1_int : AEStronglyMeasurable (fun q : E × E ↦ ⟪Φ q.1, q.2 - q.1⟫) (ϖ.map fun r ↦
        (r.1, r.2.2)) :=
      (hΦ.comp measurable_fst).aestronglyMeasurable.inner
        (measurable_snd.sub measurable_fst).aestronglyMeasurable
    have hm1_test := ((isMartingaleCouplingMeasure_iff_forall_bounded_inner hμ hρ).mp hm1).2
      Φ hΦ ⟨C, hC⟩
    rw [integral_map hπ1_meas.aemeasurable h1_int] at hm1_test
    rw [hcongr]
    exact (integral_inner_barycenter_eq hϖ_snd_int Prod.fst measurable_fst
      (hcoup.integrable_comp_fst hμ.integrable_id) hΦ hC).trans hm1_test
  · have hcongr : ∫ p : E × E, ⟪Ψ p.2, vecRnDeriv (γ.withDensityᵥ ζ) γ p - p.2⟫ ∂γ =
        ∫ p : E × E, ⟪Ψ p.2, ζ p - p.2⟫ ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hζ_rn] with p hp
      rw [hp]
    have hπ2_meas : Measurable (fun r : E × E × E ↦ (r.2.1, r.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    have h2_int : AEStronglyMeasurable (fun q : E × E ↦ ⟪Ψ q.1, q.2 - q.1⟫) (ϖ.map fun r ↦
        (r.2.1, r.2.2)) :=
      (hΨ.comp measurable_fst).aestronglyMeasurable.inner
        (measurable_snd.sub measurable_fst).aestronglyMeasurable
    have hm2_test := ((isMartingaleCouplingMeasure_iff_forall_bounded_inner hν hρ).mp hm2).2
      Ψ hΨ ⟨C, hC⟩
    rw [integral_map hπ2_meas.aemeasurable h2_int] at hm2_test
    rw [hcongr]
    exact (integral_inner_barycenter_eq hϖ_snd_int Prod.snd measurable_snd
      (hcoup.integrable_comp_snd hν.integrable_id) hΨ hC).trans hm2_test

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lowerSemicontinuous_third_of_lscOn {X Y : Set E} {c : E × E × E → EReal}
    (hc1_lsc : LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
      ((X ×ˢ Y) ×ˢ Set.univ)) {x y : E} (hx : x ∈ X) (hy : y ∈ Y) :
    LowerSemicontinuous (fun z : E ↦ c (x, y, z)) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact hc1_lsc.comp ((continuous_const (y := (x, y))).prodMk continuous_id).continuousOn
    fun z _ ↦ ⟨⟨hx, hy⟩, mem_univ z⟩

/-- Cutoff extension of `c` outside `(X ×ˢ Y) ×ˢ univ` to a constant `C_bot` so measurability
extends from `LowerSemicontinuousOn` on the closed support `(X ×ˢ Y) ×ˢ univ`. -/
private noncomputable def costCutoff (X Y : Set E) (c : E × E × E → EReal)
    (C_bot : ℝ) (q : (E × E) × E) : EReal :=
  let := Classical.propDecidable
  if q.1 ∈ X ×ˢ Y then c (q.1.1, q.1.2, q.2) else (C_bot : EReal)

private lemma measurable_cost_cutoff {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {c : E × E × E → EReal}
    (hc1_lsc : LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
      ((X ×ˢ Y) ×ˢ Set.univ)) (C_bot : ℝ) :
    Measurable (costCutoff X Y c C_bot) := by
  classical
  let S : Set ((E × E) × E) := (X ×ˢ Y) ×ˢ Set.univ
  have hS_closed : IsClosed S := (hX.prod hY).prod isClosed_univ
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  refine measurable_of_Ioi fun r ↦ ?_
  have hpre_split : costCutoff X Y c C_bot ⁻¹' Set.Ioi r =
      { q ∈ S | r < c (q.1.1, q.1.2, q.2) } ∪ { q ∈ Sᶜ | r < (C_bot : EReal) } := by
    ext q
    by_cases hq : q.1 ∈ X ×ˢ Y
    · have hqS : q ∈ S := ⟨hq, mem_univ _⟩
      simp [costCutoff, hq, hqS]
    · have hqS : q ∉ S := fun h ↦ hq h.1
      simp [costCutoff, hq, hqS]
  have h_lsc_meas : MeasurableSet { q ∈ S | r < c (q.1.1, q.1.2, q.2) } := by
    have hex : ∀ q ∈ { q ∈ S | r < c (q.1.1, q.1.2, q.2) },
        ∃ U : Set ((E × E) × E), IsOpen U ∧ q ∈ U ∧
          U ∩ S ⊆ { p | r < c (p.1.1, p.1.2, p.2) } := fun q hq ↦
      mem_nhdsWithin.mp (hc1_lsc q hq.1 r hq.2)
    let U : Set ((E × E) × E) :=
      ⋃ q : { q // q ∈ { q ∈ S | r < c (q.1.1, q.1.2, q.2) } }, (hex q.1 q.2).choose
    have hU_open : IsOpen U := isOpen_iUnion fun q ↦ (hex q.1 q.2).choose_spec.1
    have h_eq : { q ∈ S | r < c (q.1.1, q.1.2, q.2) } = S ∩ U := by
      ext q
      refine ⟨fun hq ↦ ⟨hq.1, mem_iUnion.mpr ⟨⟨q, hq⟩, (hex q hq).choose_spec.2.1⟩⟩, ?_⟩
      rintro ⟨hqS, hqU⟩
      obtain ⟨q₀, hq₀⟩ := mem_iUnion.mp hqU
      exact ⟨hqS, (hex q₀.1 q₀.2).choose_spec.2.2 ⟨hq₀, hqS⟩⟩
    rw [h_eq]
    exact hS_meas.inter hU_open.measurableSet
  have h_compl_meas : MeasurableSet { q ∈ Sᶜ | r < (C_bot : EReal) } := by
    by_cases hr : r < (C_bot : EReal)
    · have heq : { q ∈ Sᶜ | r < (C_bot : EReal) } = Sᶜ := by ext q; simp [hr]
      rw [heq]
      exact hS_meas.compl
    · have heq : { q ∈ Sᶜ | r < (C_bot : EReal) } = ∅ := by ext q; simp [hr]
      rw [heq]
      exact MeasurableSet.empty
  rw [hpre_split]
  exact h_lsc_meas.union h_compl_meas

/-- Shared nonnegative `lintegral` representation and fiberwise Jensen bound linking
`m2otPairCost c (pairOfThreePlan ϖ)` and `threePlanCost c ϖ` for `ϖ ∈ threePlanSet μ ν`. -/
private lemma threePlan_pairOfThreePlan_lintegral_bridge {X Y : Set E}
    (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal}
    (hc1_lsc : LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
      ((X ×ˢ Y) ×ˢ Set.univ))
    (hc_bot : ∀ q : E × E × E, c q ≠ ⊥)
    {C_bot : ℝ} (hC_bot : ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C_bot : EReal) ≤ c (x, y, z))
    (hc2 : HasCostH2 X Y c)
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν) :
    let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
    let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
    have : IsProbabilityMeasure ϖ := (mem_threePlanSet_iff.mp hϖ).1
    have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
    let ζ : E × E → E := fun xy ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)
    let c' : (E × E) × E → EReal := costCutoff X Y c C_bot
    let g : (E × E) × E → ℝ≥0∞ := fun q ↦ (c' q - (C_bot : EReal)).toENNReal
    m2otPairCost c (pairOfThreePlan ϖ) =
        ((C_bot : ℝ) : EReal) + ((∫⁻ xy, g (xy, ζ xy) ∂γ : ℝ≥0∞) : EReal) ∧
      threePlanCost c ϖ =
        ((C_bot : ℝ) : EReal) +
          ((∫⁻ xy, ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) ∂γ : ℝ≥0∞) : EReal) ∧
      (∀ᵐ xy ∂γ, g (xy, ζ xy) ≤ ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy)) ∧
      (∀ᵐ xy ∂γ, xy ∈ X ×ˢ Y ∧ ConvexOrder (Measure.dirac (ζ xy)) (ϖ'.condKernel xy) ∧
        erealIntegral (Measure.dirac (ζ xy)) (fun z ↦ c (xy.1, xy.2, z)) =
          ((C_bot : ℝ) : EReal) + ((g (xy, ζ xy) : ℝ≥0∞) : EReal) ∧
        erealIntegral (ϖ'.condKernel xy) (fun z ↦ c (xy.1, xy.2, z)) =
          ((C_bot : ℝ) : EReal) +
            ((∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) : ℝ≥0∞) : EReal)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hϖ_mem := hϖ
  rw [mem_threePlanSet_iff] at hϖ_mem
  have hprob : IsProbabilityMeasure ϖ := hϖ_mem.1
  have hcoup : TauCeti.IsCoupling (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) μ ν := hϖ_mem.2.1
  let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
  let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
  have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
  have : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  let ζ : E × E → E := fun xy ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)
  have hζ_meas : Measurable ζ := measurable_barycenter_condKernel ϖ'
  have hϖ'_snd_int := integrable_snd_map_prodAssoc_symm (integrable_snd_threePlan hμ hϖ)
  have hζ_int : Integrable ζ γ := by
    dsimp only [γ]
    rw [← fst_map_prodAssoc_symm ϖ]
    exact hϖ'_snd_int.integral_condKernel
  let c' : (E × E) × E → EReal := costCutoff X Y c C_bot
  let g : (E × E) × E → ℝ≥0∞ := fun q ↦ (c' q - (C_bot : EReal)).toENNReal
  have hc'_meas : Measurable c' := measurable_cost_cutoff hX hY hc1_lsc C_bot
  have hg_meas : Measurable g := (hc'_meas.sub measurable_const).ereal_toENNReal
  have hc'_bot : ∀ q : (E × E) × E, (C_bot : EReal) ≤ c' q := fun q ↦ by
    dsimp only [c', costCutoff]
    split_ifs with hq
    · exact hC_bot q.1.1 hq.1 q.1.2 hq.2 q.2
    · exact le_rfl
  have hsupp_γ : γ (X ×ˢ Y)ᶜ = 0 := isCoupling_measure_prod_compl_eq_zero hcoup hX hY hμX hνY
  have hsupp_ϖ : ϖ (X ×ˢ (Y ×ˢ Set.univ))ᶜ = 0 := threePlan_prod_compl_eq_zero hϖ hμX hνY
  have hm2ot_eq : m2otPairCost c (pairOfThreePlan ϖ) =
      ((C_bot : ℝ) : EReal) + ((∫⁻ xy, g (xy, ζ xy) ∂γ : ℝ≥0∞) : EReal) := by
    rw [pairOfThreePlan_eq_of_isFiniteMeasure ϖ]
    dsimp only
    rw [m2otPairCost_withDensityᵥ c hζ_int]
    have hcongr : erealIntegral γ (fun xy : E × E ↦ c (xy.1, xy.2, ζ xy)) =
        erealIntegral γ (fun xy : E × E ↦ c' (xy, ζ xy)) := by
      refine erealIntegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hsupp_γ] with xy hxy
      dsimp only [c', costCutoff]
      split_ifs
      rfl
    rw [hcongr]
    have hf_meas : Measurable (fun xy : E × E ↦ c' (xy, ζ xy)) :=
      hc'_meas.comp (measurable_id.prodMk hζ_meas)
    have hshift := erealIntegral_eq_add_lintegral_sub_const (μ := γ)
      hf_meas.aemeasurable fun xy ↦ hc'_bot (xy, ζ xy)
    simpa only [probReal_univ, mul_one, g] using hshift
  have h3plan_eq : threePlanCost c ϖ =
      ((C_bot : ℝ) : EReal) +
        ((∫⁻ xy, ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) ∂γ : ℝ≥0∞) : EReal) := by
    rw [threePlanCost_def]
    have hcongr : erealIntegral ϖ c =
        erealIntegral ϖ (fun r : E × E × E ↦ c' ((r.1, r.2.1), r.2.2)) := by
      refine erealIntegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hsupp_ϖ] with r hr
      have hr_mem : (r.1, r.2.1) ∈ X ×ˢ Y := ⟨hr.1, hr.2.1⟩
      dsimp only [c', costCutoff]
      split_ifs
      rfl
    rw [hcongr]
    have he_meas : Measurable (fun r : E × E × E ↦ ((r.1, r.2.1), r.2.2)) :=
      MeasurableEquiv.prodAssoc.symm.measurable
    have hcomp_meas : Measurable (fun r : E × E × E ↦ c' ((r.1, r.2.1), r.2.2)) :=
      hc'_meas.comp he_meas
    have hshift := erealIntegral_eq_add_lintegral_sub_const (μ := ϖ)
      hcomp_meas.aemeasurable fun r ↦ hc'_bot ((r.1, r.2.1), r.2.2)
    rw [probReal_univ, mul_one] at hshift
    have hlint : ∫⁻ r : E × E × E, (c' ((r.1, r.2.1), r.2.2) - (C_bot : EReal)).toENNReal ∂ϖ =
        ∫⁻ xy, ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) ∂γ := by
      change ∫⁻ r : E × E × E, g (MeasurableEquiv.prodAssoc.symm r) ∂ϖ = _
      rw [← lintegral_map_equiv g MeasurableEquiv.prodAssoc.symm]
      change ∫⁻ q : (E × E) × E, g q ∂ϖ' = _
      rw [← Measure.lintegral_condKernel hg_meas, fst_map_prodAssoc_symm ϖ]
    rwa [hlint] at hshift
  have hae_id : ∀ᵐ xy ∂γ, Integrable (id : E → E) (ϖ'.condKernel xy) := by
    dsimp only [γ]
    rw [← fst_map_prodAssoc_symm ϖ]
    exact hϖ'_snd_int.condKernel_ae
  have hae_fib : ∀ᵐ xy ∂γ, xy ∈ X ×ˢ Y ∧ ConvexOrder (Measure.dirac (ζ xy)) (ϖ'.condKernel xy) ∧
      erealIntegral (Measure.dirac (ζ xy)) (fun z ↦ c (xy.1, xy.2, z)) =
        ((C_bot : ℝ) : EReal) + ((g (xy, ζ xy) : ℝ≥0∞) : EReal) ∧
      erealIntegral (ϖ'.condKernel xy) (fun z ↦ c (xy.1, xy.2, z)) =
        ((C_bot : ℝ) : EReal) + ((∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) : ℝ≥0∞) : EReal) := by
    filter_upwards [ae_iff.mpr hsupp_γ, hae_id] with xy hxy hxy_id
    have hcx : ConvexOrder (Measure.dirac (ζ xy)) (ϖ'.condKernel xy) :=
      convexOrder_dirac_of_integral_id_eq
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hxy_id⟩) rfl
    have hf_lsc : LowerSemicontinuous (fun z : E ↦ c (xy.1, xy.2, z)) :=
      lowerSemicontinuous_third_of_lscOn hc1_lsc hxy.1 hxy.2
    have hbot : ∀ z : E, (C_bot : EReal) ≤ c (xy.1, xy.2, z) := fun z ↦
      hC_bot xy.1 hxy.1 xy.2 hxy.2 z
    have hmeas_g : Measurable (fun z : E ↦ (c (xy.1, xy.2, z) - (C_bot : EReal)).toENNReal) :=
      (hf_lsc.measurable.sub measurable_const).ereal_toENNReal
    have hdirac := erealIntegral_eq_add_lintegral_sub_const (μ := Measure.dirac (ζ xy))
      hf_lsc.measurable.aemeasurable hbot
    rw [probReal_univ, mul_one, lintegral_dirac' _ hmeas_g] at hdirac
    have hg_eq : ∀ z : E,
        g (xy, z) = (c (xy.1, xy.2, z) - (C_bot : EReal)).toENNReal := fun z ↦ by
      dsimp only [g, c', costCutoff]
      split_ifs
      rfl
    have hdirac' : erealIntegral (Measure.dirac (ζ xy)) (fun z ↦ c (xy.1, xy.2, z)) =
        ((C_bot : ℝ) : EReal) + ((g (xy, ζ xy) : ℝ≥0∞) : EReal) := by
      rw [hg_eq]
      exact hdirac
    have hkern := erealIntegral_eq_add_lintegral_sub_const (μ := ϖ'.condKernel xy)
      hf_lsc.measurable.aemeasurable hbot
    rw [probReal_univ, mul_one] at hkern
    have hkern' : erealIntegral (ϖ'.condKernel xy) (fun z ↦ c (xy.1, xy.2, z)) =
        ((C_bot : ℝ) : EReal) + ((∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) : ℝ≥0∞) : EReal) := by
      simp_rw [hg_eq]
      exact hkern
    exact ⟨hxy, hcx, hdirac', hkern'⟩
  have hae_le : ∀ᵐ xy ∂γ, g (xy, ζ xy) ≤ ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) := by
    filter_upwards [hae_fib] with xy ⟨hxy, hcx, hdirac', hkern'⟩
    have hf_conv : Convex ℝ { p : E × ℝ | c (xy.1, xy.2, p.1) ≤ (p.2 : EReal) } :=
      hc2 xy.1 hxy.1 xy.2 hxy.2
    have hf_lsc : LowerSemicontinuous (fun z : E ↦ c (xy.1, xy.2, z)) :=
      lowerSemicontinuous_third_of_lscOn hc1_lsc hxy.1 hxy.2
    have hjensen := erealIntegral_convexOrder_le hcx hf_conv hf_lsc fun z ↦ hc_bot (xy.1, xy.2, z)
    rw [hdirac', hkern', add_comm ((C_bot : ℝ) : EReal),
      add_comm ((C_bot : ℝ) : EReal), EReal.add_le_add_iff_coe_right,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hjensen
    exact hjensen
  exact ⟨hm2ot_eq, h3plan_eq, hae_le, hae_fib⟩

/-- Jensen cost contraction: under `(H1)`--`(H3)` on closed sets `X, Y` supporting `μ, ν`,
mapping a 3-plan `ϖ ∈ threePlanSet μ ν` to `pairOfThreePlan ϖ` never increases cost. -/
theorem m2otPairCost_pairOfThreePlan_le {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν) :
    m2otPairCost c (pairOfThreePlan ϖ) ≤ threePlanCost c ϖ := by
  obtain ⟨hc1_lsc, hc_bot, C_bot, hC_bot⟩ := hc.1
  obtain ⟨hm2ot_eq, h3plan_eq, hae_le, _⟩ :=
    threePlan_pairOfThreePlan_lintegral_bridge hX hY hμ hν hμX hνY hc1_lsc hc_bot hC_bot hc.2.1 hϖ
  rw [hm2ot_eq, h3plan_eq]
  exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae hae_le))

/-! ### Proposition `\ref{prop:gammaq-omega}`: equivalence of `(M²OT)` and 3-plan formulation -/

/-- **Equivalence between `(M²OT)` and 3-plan linear programming** (equality of infima): under
`(H1)`--`(H3)` on closed sets `X, Y` supporting `μ, ν`, the `(M²OT)` and 3-plan infimal values
agree. -/
theorem m2otInf_eq_threePlanInf {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c) :
    m2otInf X Y c μ ν = threePlanInf c μ ν := by
  have := hμ.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · rw [threePlanInf_def]
    refine le_iInf fun ϖ ↦ le_iInf fun hϖ ↦ ?_
    calc m2otInf X Y c μ ν
        ≤ m2otPairCost c (pairOfThreePlan ϖ) :=
          m2otInf_le_m2otPairCost hX hY hμX hνY c (pairOfThreePlan_mem_bimartingalePairs hμ hν hϖ)
      _ ≤ threePlanCost c ϖ :=
          m2otPairCost_pairOfThreePlan_le hX hY hμ hν hμX hνY hc hϖ
  · rw [m2otInf_eq_iInf_bimartingalePairs hX hY hμX hνY c]
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    calc threePlanInf c μ ν
        ≤ threePlanCost c (threePlanOfPair p) :=
          threePlanInf_le_threePlanCost c (threePlanOfPair_mem_threePlanSet hμ hν hp)
      _ = m2otPairCost c p := threePlanCost_threePlanOfPair_eq c p

/-- **Lift of `(M²OT)` minimizers to optimal 3-plans**: any minimizer `p ∈ ΓQ(μ, ν)` of
`m2otPairCost c` lifts via `threePlanOfPair` to an admissible minimizer of `threePlanCost c` on
`threePlanSet μ ν`. -/
theorem threePlanOfPair_isMinOn_of_isMinOn {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν)
    (hp_min : IsMinOn (m2otPairCost c) (bimartingalePairs μ ν) p) :
    threePlanOfPair p ∈ threePlanSet μ ν ∧
      IsMinOn (threePlanCost c) (threePlanSet μ ν) (threePlanOfPair p) := by
  refine ⟨threePlanOfPair_mem_threePlanSet hμ hν hp, fun ϖ hϖ ↦ ?_⟩
  calc threePlanCost c (threePlanOfPair p)
      = m2otPairCost c p := threePlanCost_threePlanOfPair_eq c p
    _ ≤ m2otPairCost c (pairOfThreePlan ϖ) :=
        hp_min (pairOfThreePlan_mem_bimartingalePairs hμ hν hϖ)
    _ ≤ threePlanCost c ϖ :=
        m2otPairCost_pairOfThreePlan_le hX hY hμ hν hμX hνY hc hϖ

/-- **Barycentric projection of optimal 3-plans to `(M²OT)` minimizers**: any minimizer `ϖ ∈
threePlanSet μ ν` of `threePlanCost c` projects via `pairOfThreePlan` to an admissible minimizer
of `m2otPairCost c` on `bimartingalePairs μ ν`. -/
theorem pairOfThreePlan_isMinOn_of_isMinOn {X Y : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν)
    (hϖ_min : IsMinOn (threePlanCost c) (threePlanSet μ ν) ϖ) :
    pairOfThreePlan ϖ ∈ bimartingalePairs μ ν ∧
      IsMinOn (m2otPairCost c) (bimartingalePairs μ ν) (pairOfThreePlan ϖ) := by
  refine ⟨pairOfThreePlan_mem_bimartingalePairs hμ hν hϖ, fun p hp ↦ ?_⟩
  calc m2otPairCost c (pairOfThreePlan ϖ)
      ≤ threePlanCost c ϖ :=
        m2otPairCost_pairOfThreePlan_le hX hY hμ hν hμX hνY hc hϖ
    _ ≤ threePlanCost c (threePlanOfPair p) :=
        hϖ_min (threePlanOfPair_mem_threePlanSet hμ hν hp)
    _ = m2otPairCost c p := threePlanCost_threePlanOfPair_eq c p

/-- **Graph-measure structure of optimal 3-plans under strict convexity**: if `c(x, y, ·)` is
strictly convex on its effective domain for every `(x, y) ∈ X × Y` and `ϖ ∈ threePlanSet μ ν`
minimizes `threePlanCost c` with finite value `threePlanCost c ϖ < ⊤`, then
`ϖ = threePlanOfPair (pairOfThreePlan ϖ)`. -/
theorem eq_threePlanOfPair_of_isMinOn_strictConvexEReal {X Y : Set E}
    (hX : IsClosed X) (hY : IsClosed Y)
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {c : E × E × E → EReal} (hc : IsAdmissibleCostOn X Y c)
    (hc_strict : ∀ x ∈ X, ∀ y ∈ Y, StrictConvexEReal (fun z ↦ c (x, y, z)))
    {ϖ : Measure (E × E × E)} (hϖ : ϖ ∈ threePlanSet μ ν)
    (hϖ_min : IsMinOn (threePlanCost c) (threePlanSet μ ν) ϖ)
    (hfin : threePlanCost c ϖ < ⊤) :
    ϖ = threePlanOfPair (pairOfThreePlan ϖ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hϖ_mem := hϖ
  rw [mem_threePlanSet_iff] at hϖ_mem
  have hprob : IsProbabilityMeasure ϖ := hϖ_mem.1
  have hcoup : TauCeti.IsCoupling (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) μ ν := hϖ_mem.2.1
  let γ : Measure (E × E) := ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)
  let ϖ' : Measure ((E × E) × E) := ϖ.map MeasurableEquiv.prodAssoc.symm
  have : IsFiniteMeasure ϖ' := Measure.isFiniteMeasure_map ϖ _
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  let ζ : E × E → E := fun xy ↦ ∫ z : E, z ∂(ϖ'.condKernel xy)
  have hζ_meas : Measurable ζ := measurable_barycenter_condKernel ϖ'
  have hϖ'_snd_int := integrable_snd_map_prodAssoc_symm (integrable_snd_threePlan hμ hϖ)
  have hζ_int : Integrable ζ γ := by
    dsimp only [γ]
    rw [← fst_map_prodAssoc_symm ϖ]
    exact hϖ'_snd_int.integral_condKernel
  obtain ⟨hc1_lsc, hc_bot, C_bot, hC_bot⟩ := hc.1
  obtain ⟨hm2ot_eq, h3plan_eq, _, hae_fib⟩ :=
    threePlan_pairOfThreePlan_lintegral_bridge hX hY hμ hν hμX hνY hc1_lsc hc_bot hC_bot hc.2.1 hϖ
  let c' : (E × E) × E → EReal := costCutoff X Y c C_bot
  let g : (E × E) × E → ℝ≥0∞ := fun q ↦ (c' q - (C_bot : EReal)).toENNReal
  have hc'_meas : Measurable c' := measurable_cost_cutoff hX hY hc1_lsc C_bot
  have hg_meas : Measurable g := (hc'_meas.sub measurable_const).ereal_toENNReal
  have hcost_eq : m2otPairCost c (pairOfThreePlan ϖ) = threePlanCost c ϖ := by
    refine le_antisymm (m2otPairCost_pairOfThreePlan_le hX hY hμ hν hμX hνY hc hϖ) ?_
    have hp_mem := pairOfThreePlan_mem_bimartingalePairs hμ hν hϖ
    have hlift_mem := threePlanOfPair_mem_threePlanSet hμ hν hp_mem
    calc threePlanCost c ϖ
        ≤ threePlanCost c (threePlanOfPair (pairOfThreePlan ϖ)) := hϖ_min hlift_mem
      _ = m2otPairCost c (pairOfThreePlan ϖ) := threePlanCost_threePlanOfPair_eq c _
  have hlint_eq : ∫⁻ xy, g (xy, ζ xy) ∂γ = ∫⁻ xy, ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) ∂γ := by
    have heq : ((C_bot : ℝ) : EReal) + ((∫⁻ xy, g (xy, ζ xy) ∂γ : ℝ≥0∞) : EReal) =
        ((C_bot : ℝ) : EReal) +
          ((∫⁻ xy, ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) ∂γ : ℝ≥0∞) : EReal) :=
      hm2ot_eq.symm.trans (hcost_eq.trans h3plan_eq)
    rw [add_comm ((C_bot : ℝ) : EReal), add_comm ((C_bot : ℝ) : EReal)] at heq
    exact le_antisymm
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp ((EReal.add_le_add_iff_coe_right _).mp heq.le))
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp ((EReal.add_le_add_iff_coe_right _).mp heq.ge))
  have hlint_fin : ∫⁻ xy, g (xy, ζ xy) ∂γ < ⊤ := by
    have hsum_fin : ((C_bot : ℝ) : EReal) + ((∫⁻ xy, g (xy, ζ xy) ∂γ : ℝ≥0∞) : EReal) < ⊤ := by
      rwa [← hm2ot_eq, hcost_eq]
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop)] at hsum_fin
    simp at hsum_fin
  have hg_ζ_meas : Measurable (fun xy : E × E ↦ g (xy, ζ xy)) :=
    hg_meas.comp (measurable_id.prodMk hζ_meas)
  have hae_le : ∀ᵐ xy ∂γ, g (xy, ζ xy) ≤ ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) := by
    filter_upwards [hae_fib] with xy ⟨hxy, hcx, hdirac', hkern'⟩
    have hf_conv : Convex ℝ { p : E × ℝ | c (xy.1, xy.2, p.1) ≤ (p.2 : EReal) } :=
      hc.2.1 xy.1 hxy.1 xy.2 hxy.2
    have hf_lsc : LowerSemicontinuous (fun z : E ↦ c (xy.1, xy.2, z)) :=
      lowerSemicontinuous_third_of_lscOn hc1_lsc hxy.1 hxy.2
    have hjensen := erealIntegral_convexOrder_le hcx hf_conv hf_lsc fun z ↦ hc_bot (xy.1, xy.2, z)
    rw [hdirac', hkern', add_comm ((C_bot : ℝ) : EReal),
      add_comm ((C_bot : ℝ) : EReal), EReal.add_le_add_iff_coe_right,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hjensen
    exact hjensen
  have hae_int_eq : ∀ᵐ xy ∂γ, g (xy, ζ xy) = ∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) := by
    have hdiff0 : ∫⁻ xy, ((∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy)) - g (xy, ζ xy)) ∂γ = 0 := by
      rw [lintegral_sub hg_ζ_meas hlint_fin.ne hae_le, ← hlint_eq, tsub_self]
    have h0 := (lintegral_eq_zero_iff
      (hg_meas.lintegral_kernel_prod_right'.sub hg_ζ_meas)).mp hdiff0
    filter_upwards [hae_le, h0] with xy hle hsub
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hsub)
  have hae_lt : ∀ᵐ xy ∂γ, g (xy, ζ xy) < ⊤ := ae_lt_top hg_ζ_meas hlint_fin.ne
  have hae_dirac : ∀ᵐ xy ∂γ, ϖ'.condKernel xy = Measure.dirac (ζ xy) := by
    filter_upwards [hae_fib, hae_int_eq, hae_lt] with xy ⟨hxy, hcx, hdirac', hkern'⟩ heq hlt
    have hf_lsc : LowerSemicontinuous (fun z : E ↦ c (xy.1, xy.2, z)) :=
      lowerSemicontinuous_third_of_lscOn hc1_lsc hxy.1 hxy.2
    have heq_ereal : erealIntegral (Measure.dirac (ζ xy)) (fun z ↦ c (xy.1, xy.2, z)) =
        erealIntegral (ϖ'.condKernel xy) (fun z ↦ c (xy.1, xy.2, z)) := by
      rw [hdirac', hkern']
      change ((C_bot : ℝ) : EReal) + ((g (xy, ζ xy) : ℝ≥0∞) : EReal) =
        ((C_bot : ℝ) : EReal) + ((∫⁻ z, g (xy, z) ∂(ϖ'.condKernel xy) : ℝ≥0∞) : EReal)
      rw [heq]
    have hfin_xy : erealIntegral (Measure.dirac (ζ xy)) (fun z ↦ c (xy.1, xy.2, z)) < ⊤ := by
      rw [hdirac']
      change ((C_bot : ℝ) : EReal) + ((g (xy, ζ xy) : ℝ≥0∞) : EReal) < ⊤
      exact EReal.add_lt_top (EReal.coe_ne_top C_bot)
        (EReal.coe_ennreal_eq_top_iff.not.mpr hlt.ne)
    exact ((strictConvexEReal_integral_eq_iff hcx (hc_strict xy.1 hxy.1 xy.2 hxy.2)
      hf_lsc hfin_xy).mp heq_ereal).symm
  let p := pairOfThreePlan ϖ
  have hp_fst : p.1 = γ := by
    dsimp only [p]
    rw [pairOfThreePlan_eq_of_isFiniteMeasure ϖ]
  have hp_snd : p.2 = γ.withDensityᵥ ζ := by
    dsimp only [p]
    rw [pairOfThreePlan_eq_of_isFiniteMeasure ϖ]
  have hζ_rn : ζ =ᵐ[γ] vecRnDeriv p.2 p.1 := by
    rw [hp_fst, hp_snd]
    exact ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_int rfl
  have hκ_eq : ϖ'.condKernel =ᵐ[γ]
      Kernel.deterministic (vecRnDeriv p.2 p.1) (measurable_vecRnDeriv p.2 p.1) := by
    filter_upwards [hae_dirac, hζ_rn] with xy hdir hrn
    rw [Kernel.deterministic_apply, hdir, hrn]
  have hϖ'_eq : ϖ' = γ.map (fun xy : E × E ↦ (xy, vecRnDeriv p.2 p.1 xy)) := by
    calc ϖ' = ϖ'.fst ⊗ₘ ϖ'.condKernel := (Measure.disintegrate ϖ' ϖ'.condKernel).symm
      _ = γ ⊗ₘ ϖ'.condKernel := by rw [fst_map_prodAssoc_symm ϖ]
      _ = γ ⊗ₘ Kernel.deterministic (vecRnDeriv p.2 p.1) (measurable_vecRnDeriv p.2 p.1) :=
          Measure.compProd_congr hκ_eq
      _ = γ.map (fun xy : E × E ↦ (xy, vecRnDeriv p.2 p.1 xy)) :=
          Measure.compProd_deterministic (measurable_vecRnDeriv p.2 p.1)
  have hϖ_eq : ϖ = ϖ'.map MeasurableEquiv.prodAssoc := by
    dsimp only [ϖ']
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
      MeasurableEquiv.prodAssoc.symm.measurable]
    exact (Measure.map_id).symm
  have hgraph_meas : Measurable (fun xy : E × E ↦ (xy, vecRnDeriv p.2 p.1 xy)) :=
    measurable_id.prodMk (measurable_vecRnDeriv p.2 p.1)
  conv_lhs =>
    rw [hϖ_eq, hϖ'_eq, Measure.map_map MeasurableEquiv.prodAssoc.measurable hgraph_meas]
  rw [threePlanOfPair_def, hp_fst]
  rfl

end ThreePlans

end Papers.arxiv_2510_27451
