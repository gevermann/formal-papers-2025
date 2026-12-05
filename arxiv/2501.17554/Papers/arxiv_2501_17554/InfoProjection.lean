module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.PoissonDivergence
public import Papers.arxiv_2501_17554.MinimaxCoding
public import Mathlib.Analysis.Convex.Basic

import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.MeasureTheory.Measure.PiWithDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-!
# Information Projection for Point Processes and Poisson Laws

Formalizes Section 4.2 ("Information projection") of Peter Harremoës, *Information Theory for
Expectation Measures* (`arXiv:2501.17554v1`):

* `setInfoDiv`, `IsInfoProjection`, `pointProcessLaws`: set information divergence `D(C ‖ ν)`,
  information projection predicate, and the class of laws of point processes whose expectation
  measures lie in `C`.
* `mem_pointProcessLaws_of_isPointProcess`, `sfinitePoissonLaw_mem_pointProcessLaws`,
  `convex_pointProcessLaws`: universe-polymorphic membership, Poisson membership, and convexity.
* `infoDiv_le_infoDiv_pointProcess_poisson`: unconditional lower bound
  `infoDiv (expectationMeasure P κ) ν ≤ infoDiv (P.map κ) (sfinitePoissonLaw ν)` requiring only
  `[SFinite ν]`.
* `lem12_infoDiv_pointProcess_poisson`, `lem12_infoDiv_isPoissonRandomMeasure`: Lemma 12
  splitting `D(P ‖ Po(ν)) = D(P ‖ Po(μ)) + D(Po(μ) ‖ Po(ν))`.
* `prop13_setInfoDiv_pointProcessLaws`: Proposition 13 (`D(C̃ ‖ Po(ν)) = D(C ‖ ν)`).
* `thm14_infoProjection_poisson`: Theorem 14 (preservation of information projections under `Po`).
* `exists_nontrivial_infoProjection_poisson`: concrete non-vacuity witness on `Bool`.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter Function
open TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

universe u v

/-! ### 1. Set information divergence, information projections, and point process laws -/

section DefinitionsAndPointProcessLaws

/-- Information divergence `D(C ‖ ν) = ⨅ μ ∈ C, infoDiv μ ν` of a measure `ν` from a set `C`. -/
noncomputable def setInfoDiv {α : Type*} [MeasurableSpace α]
    (C : Set (Measure α)) (ν : Measure α) : ℝ≥0∞ :=
  ⨅ μ ∈ C, infoDiv μ ν

/-- Defining equation for `setInfoDiv`. -/
theorem setInfoDiv_def {α : Type*} [MeasurableSpace α]
    (C : Set (Measure α)) (ν : Measure α) :
    setInfoDiv C ν = ⨅ μ ∈ C, infoDiv μ ν := by rw [setInfoDiv]

/-- Every member of `C` bounds `setInfoDiv C ν` from above. -/
theorem setInfoDiv_le_of_mem {α : Type*} [MeasurableSpace α]
    {C : Set (Measure α)} {ν μ : Measure α} (hμ : μ ∈ C) :
    setInfoDiv C ν ≤ infoDiv μ ν := by rw [setInfoDiv_def]; exact iInf₂_le μ hμ

/-- Lower bound characterization of `setInfoDiv C ν`. -/
theorem le_setInfoDiv_iff {α : Type*} [MeasurableSpace α]
    {C : Set (Measure α)} {ν : Measure α} {r : ℝ≥0∞} :
    r ≤ setInfoDiv C ν ↔ ∀ μ ∈ C, r ≤ infoDiv μ ν := by rw [setInfoDiv_def]; exact le_iInf₂_iff

/-- `νstar` is an information projection of `ν` onto `C` when
`infoDiv μ νstar + setInfoDiv C ν ≤ infoDiv μ ν` for every `μ ∈ C`. -/
def IsInfoProjection {α : Type*} [MeasurableSpace α]
    (C : Set (Measure α)) (ν νstar : Measure α) : Prop :=
  ∀ μ ∈ C, infoDiv μ νstar + setInfoDiv C ν ≤ infoDiv μ ν

/-- Defining characterization of `IsInfoProjection`. -/
theorem isInfoProjection_def {α : Type*} [MeasurableSpace α]
    (C : Set (Measure α)) (ν νstar : Measure α) :
    IsInfoProjection C ν νstar ↔
      ∀ μ ∈ C, infoDiv μ νstar + setInfoDiv C ν ≤ infoDiv μ ν :=
  Iff.rfl

/-- Laws of point processes whose expectation measure belongs to `C`. -/
def pointProcessLaws {α : Type u} [MeasurableSpace α]
    (C : Set (Measure α)) : Set (Measure (Measure α)) :=
  {Q | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → Measure α),
    IsPointProcess P κ ∧ expectationMeasure P κ ∈ C ∧ Q = P.map κ}

/-- Membership characterization for `pointProcessLaws`. -/
theorem pointProcessLaws_def {α : Type u} [MeasurableSpace α]
    (C : Set (Measure α)) (Q : Measure (Measure α)) :
    Q ∈ pointProcessLaws C ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → Measure α),
        IsPointProcess P κ ∧ expectationMeasure P κ ∈ C ∧ Q = P.map κ :=
  Iff.rfl

private lemma join_map_eq_expectationMeasure {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {κ : Ω → Measure α} (hκ : AEMeasurable κ P) :
    (P.map κ).join = expectationMeasure P κ := by
  ext s hs
  rw [Measure.join_apply hs, lintegral_map' (Measure.measurable_coe hs).aemeasurable hκ,
    expectationMeasure_apply hκ hs]

/-- A point process on any universe `Ω : Type v` induces a law in `pointProcessLaws C`. -/
theorem mem_pointProcessLaws_of_isPointProcess {α : Type u} [MeasurableSpace α]
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {κ : Ω → Measure α}
    {C : Set (Measure α)} (hP : IsPointProcess P κ) (hmem : expectationMeasure P κ ∈ C) :
    P.map κ ∈ pointProcessLaws C := by
  obtain ⟨_, hκm, hκe⟩ := (isPointProcess_def _ _).mp hP
  let Ω₀ : Type u := ↥({ξ : Measure α | IsEmpiricalMeasure ξ})
  let f : Ω → Ω₀ := Set.codRestrict κ {ξ | IsEmpiricalMeasure ξ} hκe
  have hf : AEMeasurable f P := hκm.subtype_mk
  let P₀ : Measure Ω₀ := P.map f
  let _ : IsProbabilityMeasure P₀ := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  have hmap : P₀.map Subtype.val = P.map κ := by
    dsimp only [P₀]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hf]; rfl
  refine ⟨Ω₀, inferInstance, P₀, Subtype.val, (isPointProcess_def _ _).mpr
    ⟨inferInstance, measurable_subtype_coe.aemeasurable, fun ξ ↦ ξ.2⟩, ?_, hmap.symm⟩
  rwa [← join_map_eq_expectationMeasure measurable_subtype_coe.aemeasurable, hmap,
    join_map_eq_expectationMeasure hκm]

/-- For every `s`-finite measure `μ ∈ C`, `sfinitePoissonLaw μ ∈ pointProcessLaws C`. -/
theorem sfinitePoissonLaw_mem_pointProcessLaws {α : Type u} [MeasurableSpace α]
    {C : Set (Measure α)} {μ : Measure α} [SFinite μ] (hμ : μ ∈ C) :
    sfinitePoissonLaw μ ∈ pointProcessLaws C := by
  classical
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hP : IsPointProcess (Measure.dirac ()) (fun _ : Unit ↦ (0 : Measure α)) :=
      (isPointProcess_def _ _).mpr ⟨inferInstance, measurable_const.aemeasurable,
        fun _ ↦ isEmpiricalMeasure_zero⟩
    have hexp : expectationMeasure (Measure.dirac ()) (fun _ : Unit ↦ (0 : Measure α)) ∈ C := by
      rwa [← join_map_eq_expectationMeasure measurable_const.aemeasurable,
        Measure.map_dirac' measurable_const, Measure.join_dirac]
    have hmap : (Measure.dirac ()).map (fun _ : Unit ↦ (0 : Measure α)) =
        sfinitePoissonLaw (0 : Measure α) := by
      rw [Measure.map_dirac' measurable_const, sfinitePoissonLaw_zero]
    exact hmap ▸ mem_pointProcessLaws_of_isPointProcess hP hexp
  · have hne : Nonempty α := by_contra fun hem ↦
      have _ : IsEmpty α := not_nonempty_iff.mp hem
      hμ0 (Measure.eq_zero_of_isEmpty μ)
    obtain ⟨a₀⟩ := hne
    let r : ℕ → ℝ≥0 := fun n ↦ (sfiniteSeq μ n Set.univ).toNNReal
    let Q : ℕ → Measure α := fun n ↦
      if sfiniteSeq μ n = 0 then Measure.dirac a₀
      else (sfiniteSeq μ n Set.univ)⁻¹ • sfiniteSeq μ n
    have hQprob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
      dsimp [Q]; split_ifs with h
      · infer_instance
      · refine ⟨?_⟩
        have hu0 : sfiniteSeq μ n Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr h
        simp [ENNReal.inv_mul_cancel hu0 (measure_ne_top _ _)]
    have hfin_eq : ∀ n, (sfiniteSeq μ n).finitePoissonLawOf = finitePoissonLaw (r n) (Q n) :=
      fun n ↦ by
        dsimp [Q, r]; split_ifs with h
        · rw [h, Measure.finitePoissonLawOf_zero,
            show ((0 : Measure α) Set.univ).toNNReal = 0 by simp, finitePoissonLaw_zero]
        · exact Measure.finitePoissonLawOf_def _
    let Ω : Type u := ℕ → ℕ × (ℕ → α)
    let R : ℕ → Measure (ℕ × (ℕ → α)) := fun n ↦
      (poissonMeasure (r n)).prod (Measure.infinitePi fun _ : ℕ ↦ Q n)
    let _ (n : ℕ) : IsProbabilityMeasure (R n) := by
      dsimp [R]; let _ := hQprob n; infer_instance
    let P : Measure Ω := Measure.infinitePi R
    let g : ℕ × (ℕ → α) → Measure α := fun p ↦
      ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hg_meas : Measurable g := measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
    let κ : Ω → Measure α := fun ω ↦ Measure.sum (fun n ↦ g (ω n))
    have hg_pi : Measurable (fun (ω : Ω) n ↦ g (ω n)) :=
      measurable_pi_iff.mpr fun n ↦ hg_meas.comp (measurable_pi_apply n)
    have hκ_meas : Measurable κ := Measure.measurable_sum.comp hg_pi
    have hP : IsPointProcess P κ :=
      (isPointProcess_def _ _).mpr ⟨inferInstance, hκ_meas.aemeasurable, fun ω ↦
        Measure.IsIntegerValued.sum fun n ↦
          isEmpiricalMeasure_sum _ fun i _ ↦ isEmpiricalMeasure_dirac _⟩
    have hmap : P.map κ = sfinitePoissonLaw μ := by
      have h1 : P.map (fun ω n ↦ g (ω n)) =
          Measure.infinitePi (fun n ↦ (sfiniteSeq μ n).finitePoissonLawOf) := by
        rw [Measure.infinitePi_map_pi R (fun _ ↦ hg_meas)]
        refine congrArg Measure.infinitePi (funext fun n ↦ ?_)
        let _ := hQprob n; rw [hfin_eq n, finitePoissonLaw_eq_map_prod_infinitePi]
      have hcomp : κ = Measure.sum ∘ fun ω n ↦ g (ω n) := rfl
      rw [hcomp, ← Measure.map_map Measure.measurable_sum hg_pi, h1, ← sfinitePoissonLaw_def]
    have hexp : expectationMeasure P κ ∈ C := by
      rwa [← join_map_eq_expectationMeasure hκ_meas.aemeasurable, hmap, join_sfinitePoissonLaw]
    exact hmap ▸ mem_pointProcessLaws_of_isPointProcess hP hexp

/-- `pointProcessLaws C` is `ℝ≥0`-convex whenever `C` is `ℝ≥0`-convex. -/
theorem convex_pointProcessLaws {α : Type u} [MeasurableSpace α]
    {C : Set (Measure α)} (hC : Convex ℝ≥0 C) :
    Convex ℝ≥0 (pointProcessLaws C) := by
  rw [convex_iff_add_mem]
  rintro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  obtain ⟨Ω₁, _, P₁, κ₁, hP₁, hmem₁, rfl⟩ := hQ₁
  obtain ⟨Ω₂, _, P₂, κ₂, hP₂, hmem₂, rfl⟩ := hQ₂
  obtain ⟨_, hκ₁m, hκ₁e⟩ := (isPointProcess_def _ _).mp hP₁
  obtain ⟨_, hκ₂m, hκ₂e⟩ := (isPointProcess_def _ _).mp hP₂
  let Ω₀ : Type u := ↥({ξ : Measure α | IsEmpiricalMeasure ξ})
  let f₁ : Ω₁ → Ω₀ := Set.codRestrict κ₁ {ξ | IsEmpiricalMeasure ξ} hκ₁e
  let f₂ : Ω₂ → Ω₀ := Set.codRestrict κ₂ {ξ | IsEmpiricalMeasure ξ} hκ₂e
  have hf₁ : AEMeasurable f₁ P₁ := hκ₁m.subtype_mk
  have hf₂ : AEMeasurable f₂ P₂ := hκ₂m.subtype_mk
  let R₁ : Measure Ω₀ := P₁.map f₁
  let R₂ : Measure Ω₀ := P₂.map f₂
  let _ : IsProbabilityMeasure R₁ := (Measure.isProbabilityMeasure_map_iff hf₁).mpr inferInstance
  let _ : IsProbabilityMeasure R₂ := (Measure.isProbabilityMeasure_map_iff hf₂).mpr inferInstance
  let P : Measure Ω₀ := a • R₁ + b • R₂
  have hPprob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]; norm_cast⟩
  have hmap_val₁ : R₁.map Subtype.val = P₁.map κ₁ := by
    dsimp only [R₁]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hf₁]; rfl
  have hmap_val₂ : R₂.map Subtype.val = P₂.map κ₂ := by
    dsimp only [R₂]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hf₂]; rfl
  have hPmap : P.map Subtype.val = a • P₁.map κ₁ + b • P₂.map κ₂ := by
    ext s hs
    simp only [P, Measure.map_apply measurable_subtype_coe hs, add_apply,
      Measure.coe_nnreal_smul_apply, ← hmap_val₁, ← hmap_val₂]
  have hexp : expectationMeasure P Subtype.val ∈ C := by
    rw [← join_map_eq_expectationMeasure measurable_subtype_coe.aemeasurable, hPmap]
    have hjoin_add : (a • P₁.map κ₁ + b • P₂.map κ₂).join =
        a • (P₁.map κ₁).join + b • (P₂.map κ₂).join := by
      ext s hs; simp [Measure.join_apply hs]
    rw [hjoin_add, join_map_eq_expectationMeasure hκ₁m, join_map_eq_expectationMeasure hκ₂m]
    exact convex_iff_add_mem.mp hC hmem₁ hmem₂ ha hb hab
  rw [← hPmap]
  exact ⟨Ω₀, inferInstance, P, Subtype.val, (isPointProcess_def _ _).mpr
    ⟨hPprob, measurable_subtype_coe.aemeasurable, fun ξ ↦ ξ.2⟩, hexp, rfl⟩

end DefinitionsAndPointProcessLaws

/-! ### 2. Unconditional lower bound without `[SFinite μ]` -/

section UnconditionalLowerBound

private lemma iSup_min_natCast (x : ℝ≥0∞) : (⨆ K : ℕ, min x (K : ℝ≥0∞)) = x := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
  by_cases hxt : x = ⊤
  · subst hxt
    exact le_of_eq (by simpa [min_eq_right le_top] using ENNReal.iSup_natCast.symm)
  · obtain ⟨K, hK⟩ := exists_nat_gt x.toReal
    have hxK : x ≤ K := by
      rw [← ENNReal.ofReal_toReal hxt, ← ENNReal.ofReal_natCast K]
      exact ENNReal.ofReal_le_ofReal hK.le
    exact (min_eq_left hxK).symm.trans_le (le_iSup (fun n : ℕ ↦ min x (n : ℝ≥0∞)) K)

private lemma ofReal_add_le_ofReal_add_ofReal (a b : ℝ) :
    ENNReal.ofReal (a + b) ≤ ENNReal.ofReal a + ENNReal.ofReal b := by
  refine (ENNReal.ofReal_le_ofReal (add_le_add (le_max_left a 0) (le_max_left b 0))).trans ?_
  rw [ENNReal.ofReal_add (le_max_right a 0) (le_max_right b 0)]; simp

/-- Unconditional lower bound: for any point process `(P, κ)` and any `s`-finite reference
measure `ν`, `infoDiv (expectationMeasure P κ) ν ≤ infoDiv (P.map κ) (sfinitePoissonLaw ν)`. -/
theorem infoDiv_le_infoDiv_pointProcess_poisson {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {κ : Ω → Measure α} {ν : Measure α} [SFinite ν]
    (hP : IsPointProcess P κ) :
    infoDiv (expectationMeasure P κ) ν ≤ infoDiv (P.map κ) (sfinitePoissonLaw ν) := by
  classical
  obtain ⟨_, hκm, _⟩ := (isPointProcess_def _ _).mp hP
  let μ : Measure α := expectationMeasure P κ
  let Q : Measure (Measure α) := P.map κ
  let Poν : Measure (Measure α) := sfinitePoissonLaw ν
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hκm).mpr inferInstance
  have hPo : IsPoissonRandomMeasure Poν id ν := isPoissonRandomMeasure_sfinitePoissonLaw ν
  have hμ_apply : ∀ {s : Set α}, MeasurableSet s → μ s = ∫⁻ ξ, ξ s ∂Q := fun {s} hs ↦ by
    dsimp [μ, Q]
    rw [expectationMeasure_apply hκm hs,
      lintegral_map' (Measure.measurable_coe hs).aemeasurable hκm]
  rw [infoDiv_eq_klDiv Q Poν, infoDiv_eq_iSup_partition μ ν]
  refine iSup₂_le fun k E ↦ iSup₂_le fun hEm hEd ↦ iSup_le fun _ ↦ ?_
  by_cases h1 : ∃ i₀ : Fin k, ν (E i₀) = 0 ∧ μ (E i₀) ≠ 0
  · obtain ⟨i₀, hν0, hμ0⟩ := h1
    have hnot_ac : ¬ (Q ≪ Poν) := fun hac ↦ by
      let A : Set (Measure α) := {ξ | ξ (E i₀) ≠ 0}
      have hAm : MeasurableSet A :=
        ((Measure.measurable_coe (hEm i₀)) (measurableSet_singleton 0)).compl
      have hAc : Poν Aᶜ = 1 := by
        have hlaw := hPo.hasLaw (hEm i₀) (by simp [hν0])
        have hpre : (fun ξ : Measure α ↦ ξ (E i₀)) ⁻¹' {(0 : ℝ≥0∞)} = Aᶜ := by ext ξ; simp [A]
        have hmap_law : Poν.map (fun ξ : Measure α ↦ ξ (E i₀)) =
            (poissonMeasure (ν (E i₀)).toNNReal).map Nat.cast := hlaw.map_eq
        rw [← hpre,
          ← Measure.map_apply (Measure.measurable_coe (hEm i₀)) (measurableSet_singleton 0),
          hmap_law, hν0, ENNReal.toNNReal_zero,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
        have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext n; simp
        rw [hpre0, poissonMeasure_singleton]; simp
      have hPoA : Poν A = 0 := by
        rw [← compl_compl A, measure_compl hAm.compl (measure_ne_top Poν _),
          hAc, measure_univ, tsub_self]
      have hae : ∀ᵐ ξ ∂Q, ξ (E i₀) = 0 := ae_iff.mpr (by simpa [A] using hac hPoA)
      exact hμ0 ((hμ_apply (hEm i₀)).trans (lintegral_eq_zero_of_ae_eq_zero hae))
    rw [klDiv_of_not_ac hnot_ac]; exact le_top
  · by_cases h2 : ∃ i₀ : Fin k, ν (E i₀) = ⊤ ∧ μ (E i₀) ≠ ⊤
    · obtain ⟨i₀, hνt, hμt⟩ := h2
      have hnot_ac : ¬ (Q ≪ Poν) := fun hac ↦ by
        let A : Set (Measure α) := {ξ | ξ (E i₀) ≠ ⊤}
        have hPoA : Poν A = 0 := by simpa [A, ae_iff] using hPo.ae_eq_top (hEm i₀) hνt
        have hae1 : ∀ᵐ ξ ∂Q, ξ (E i₀) = ⊤ := ae_iff.mpr (by simpa [A] using hac hPoA)
        have hae2 : ∀ᵐ ξ ∂Q, ξ (E i₀) < ⊤ :=
          ae_lt_top (Measure.measurable_coe (hEm i₀)) ((hμ_apply (hEm i₀)).symm ▸ hμt)
        have haeF : ∀ᵐ _ξ ∂Q, False := (hae1.and hae2).mono fun _ h ↦ h.2.ne h.1
        have hQ0 : Q Set.univ = 0 := by
          rw [ae_iff] at haeF; simp only [not_false_eq_true, Set.ofPred_true] at haeF; exact haeF
        exact one_ne_zero (measure_univ.symm.trans hQ0)
      rw [klDiv_of_not_ac hnot_ac]; exact le_top
    · by_cases h3 : ∃ i₀ : Fin k, μ (E i₀) = ⊤ ∧ ν (E i₀) ≠ ⊤
      · obtain ⟨i₀, hμt, hνt⟩ := h3
        let r : ℝ≥0 := (ν (E i₀)).toNNReal
        let C : ℝ := (Real.exp 1 - 1) * (r : ℝ)
        have htop_kl : klDiv Q Poν = ⊤ := by
          rw [← top_le_iff]
          have hbound : ∀ K : ℕ,
              ∫⁻ ξ, min (ξ (E i₀)) (K : ℝ≥0∞) ∂Q ≤ klDiv Q Poν + ENNReal.ofReal (max C 0) := by
            intro K
            let f : Measure α → ℝ := fun ξ ↦ (min (ξ (E i₀)) (K : ℝ≥0∞)).toReal
            have hf_meas : Measurable f :=
              (Measurable.min (Measure.measurable_coe (hEm i₀)) measurable_const).ennreal_toReal
            have hf_nn : ∀ ξ, 0 ≤ f ξ := fun _ ↦ ENNReal.toReal_nonneg
            have hf_le : ∀ ξ, f ξ ≤ K := fun ξ ↦ by
              simpa [f] using ENNReal.toReal_mono (ENNReal.natCast_ne_top K) (min_le_right _ _)
            have hf_intQ : Integrable f Q := Integrable.of_bound hf_meas.aestronglyMeasurable
              (K : ℝ) (Eventually.of_forall fun ξ ↦ by
                rw [Real.norm_of_nonneg (hf_nn ξ)]; exact hf_le ξ)
            have hexp_intPo : Integrable (fun ξ ↦ Real.exp (f ξ)) Poν :=
              Integrable.of_bound hf_meas.exp.aestronglyMeasurable (Real.exp K)
                (Eventually.of_forall fun ξ ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hf_le ξ))
            have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_intQ hexp_intPo
            have hexp_Po_pos : 0 < ∫ ξ, Real.exp (f ξ) ∂Poν := by
              have h1le : (1 : ℝ) ≤ ∫ ξ, Real.exp (f ξ) ∂Poν := by
                simpa using integral_mono (integrable_const (1 : ℝ)) hexp_intPo fun ξ ↦ by
                  simpa using Real.exp_le_exp.mpr (hf_nn ξ)
              linarith
            have hexp_Po_le : ∫ ξ, Real.exp (f ξ) ∂Poν ≤ Real.exp C := by
              have hae := hPo.ae_natCast_natFloor_eq (hEm i₀) hνt.lt_top
              have hlaw := hPo.hasLaw_natFloor (hEm i₀) hνt.lt_top
              have hle_ae : (fun ξ ↦ ENNReal.ofReal (Real.exp (f ξ))) ≤ᵐ[Poν]
                  fun ξ ↦ ENNReal.ofReal ((Real.exp 1) ^ ⌊(ξ (E i₀)).toNNReal⌋₊) :=
                hae.mono fun ξ hξ ↦ ENNReal.ofReal_le_ofReal <| by
                  dsimp only [id_eq] at hξ
                  have hmt : f ξ ≤ (⌊(ξ (E i₀)).toNNReal⌋₊ : ℝ) := by
                    calc f ξ ≤ (ξ (E i₀)).toReal :=
                          ENNReal.toReal_mono (by rw [← hξ]; exact ENNReal.natCast_ne_top _)
                            (min_le_left _ _)
                      _ = (⌊(ξ (E i₀)).toNNReal⌋₊ : ℝ) :=
                          (congrArg ENNReal.toReal hξ.symm).trans (ENNReal.toReal_natCast _)
                  calc Real.exp (f ξ) ≤ Real.exp (⌊(ξ (E i₀)).toNNReal⌋₊ : ℝ) :=
                        Real.exp_le_exp.mpr hmt
                    _ = (Real.exp 1) ^ ⌊(ξ (E i₀)).toNNReal⌋₊ := by
                        rw [← Real.exp_nat_mul, mul_one]
              have hlin : ∫⁻ ξ, ENNReal.ofReal (Real.exp (f ξ)) ∂Poν ≤
                  ENNReal.ofReal (Real.exp C) :=
                calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (f ξ)) ∂Poν
                    ≤ ∫⁻ ξ, ENNReal.ofReal ((Real.exp 1) ^ ⌊(ξ (E i₀)).toNNReal⌋₊) ∂Poν :=
                      lintegral_mono_ae hle_ae
                  _ = ∫⁻ n : ℕ, ENNReal.ofReal ((Real.exp 1) ^ n) ∂poissonMeasure r := by
                      have hmap_law : Poν.map (fun ξ : Measure α ↦ ⌊(ξ (E i₀)).toNNReal⌋₊) =
                          poissonMeasure r := hlaw.map_eq
                      have hmeas_floor : AEMeasurable
                          (fun ξ : Measure α ↦ ⌊(ξ (E i₀)).toNNReal⌋₊) Poν := hlaw.aemeasurable
                      rw [← hmap_law,
                        lintegral_map' (Measurable.of_discrete).aemeasurable hmeas_floor]
                  _ = ENNReal.ofReal (Real.exp C) := by
                      simpa [C] using lintegral_ofReal_poissonMeasure
                        (fun n ↦ (pow_pos (Real.exp_pos 1) n).le) r
                        (hasSum_pow_poissonMeasure r (Real.exp 1))
              rw [← ofReal_integral_eq_lintegral_ofReal hexp_intPo
                (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hlin
              exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlin
            have hlog_le : Real.log (∫ ξ, Real.exp (f ξ) ∂Poν) ≤ max C 0 :=
              ((Real.log_le_log hexp_Po_pos hexp_Po_le).trans_eq (Real.log_exp C)).trans
                (le_max_left C 0)
            have hlin_Q : ∫⁻ ξ, min (ξ (E i₀)) (K : ℝ≥0∞) ∂Q = ENNReal.ofReal (∫ ξ, f ξ ∂Q) := by
              rw [ofReal_integral_eq_lintegral_ofReal hf_intQ (Eventually.of_forall hf_nn)]
              exact lintegral_congr fun ξ ↦ (ENNReal.ofReal_toReal
                (ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) (min_le_right _ _))).symm
            rw [hlin_Q]
            calc ENNReal.ofReal (∫ ξ, f ξ ∂Q)
                ≤ ENNReal.ofReal ((∫ ξ, f ξ ∂Q - Real.log (∫ ξ, Real.exp (f ξ) ∂Poν)) +
                    max C 0) := ENNReal.ofReal_le_ofReal (by linarith)
              _ ≤ ENNReal.ofReal (∫ ξ, f ξ ∂Q - Real.log (∫ ξ, Real.exp (f ξ) ∂Poν)) +
                    ENNReal.ofReal (max C 0) := ofReal_add_le_ofReal_add_ofReal _ _
              _ ≤ klDiv Q Poν + ENNReal.ofReal (max C 0) := add_le_add hdv le_rfl
          have hsup_eq : ⊤ ≤ klDiv Q Poν + ENNReal.ofReal (max C 0) := by
            calc ⊤ = μ (E i₀) := hμt.symm
              _ = ∫⁻ ξ, ξ (E i₀) ∂Q := hμ_apply (hEm i₀)
              _ = ∫⁻ ξ, (⨆ K : ℕ, min (ξ (E i₀)) (K : ℝ≥0∞)) ∂Q :=
                  lintegral_congr fun ξ ↦ (iSup_min_natCast _).symm
              _ = ⨆ K : ℕ, ∫⁻ ξ, min (ξ (E i₀)) (K : ℝ≥0∞) ∂Q := lintegral_iSup
                  (fun K ↦ Measurable.min (Measure.measurable_coe (hEm i₀)) measurable_const)
                  (fun _ _ hmn ξ ↦ min_le_min le_rfl (Nat.cast_le.mpr hmn))
              _ ≤ klDiv Q Poν + ENNReal.ofReal (max C 0) := iSup_le hbound
          by_contra hne
          have hlt : klDiv Q Poν + ENNReal.ofReal (max C 0) < ⊤ :=
            ENNReal.add_lt_top.mpr ⟨not_le.mp hne, ENNReal.ofReal_lt_top⟩
          exact absurd (hsup_eq.trans_lt hlt) (lt_irrefl _)
        rw [htop_kl]; exact le_top
      · push Not at h1 h2 h3
        let I : Finset (Fin k) := Finset.univ.filter fun i ↦ μ (E i) ≠ ⊤
        have hI_mem : ∀ i ∈ I, μ (E i) ≠ ⊤ ∧ ν (E i) ≠ ⊤ ∧ (ν (E i) = 0 → μ (E i) = 0) :=
          fun i hi ↦ by
            have hμt : μ (E i) ≠ ⊤ := (Finset.mem_filter.mp hi).2
            exact ⟨hμt, fun hνt ↦ hμt (h2 i hνt), h1 i⟩
        have hsum_I : ∑ i : Fin k, pointKL (μ (E i)) (ν (E i)) =
            ∑ i ∈ I, pointKL (μ (E i)) (ν (E i)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ (E i) ≠ ⊤)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ μ (E i) ≠ ⊤),
              pointKL (μ (E i)) (ν (E i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hμt : μ (E i) = ⊤ := not_not.mp (Finset.mem_filter.mp hi).2
            rw [hμt, h3 i hμt, pointKL_top_top]
          rw [h0, add_zero]
        have hpk_fin : ∀ i ∈ I, pointKL (μ (E i)) (ν (E i)) ≠ ⊤ := fun i hi ↦ by
          obtain ⟨hμt, hνt, h0⟩ := hI_mem i hi
          rw [ne_eq, pointKL_eq_top_iff]
          rintro (⟨hν0, hμ0⟩ | ⟨hνt', _⟩ | ⟨_, hμt'⟩)
          · exact hμ0 (h0 hν0)
          · exact hνt hνt'
          · exact hμt hμt'
        have hint_eval : ∀ i ∈ I, Integrable (fun ξ : Measure α ↦ (ξ (E i)).toReal) Q :=
          fun i hi ↦ integrable_toReal_of_lintegral_ne_top
            (Measure.measurable_coe (hEm i)).aemeasurable
            ((hμ_apply (hEm i)).symm ▸ (hI_mem i hi).1)
        have hint_val : ∀ i ∈ I, ∫ ξ : Measure α, (ξ (E i)).toReal ∂Q = (μ (E i)).toReal :=
          fun i hi ↦ by
            have hlin : ∫⁻ ξ, ENNReal.ofReal (ξ (E i)).toReal ∂Q = μ (E i) := by
              rw [hμ_apply (hEm i)]
              refine lintegral_congr_ae ?_
              filter_upwards [ae_lt_top (Measure.measurable_coe (hEm i))
                ((hμ_apply (hEm i)).symm ▸ (hI_mem i hi).1)] with ξ hξ
              exact ENNReal.ofReal_toReal hξ.ne
            have hof := ofReal_integral_eq_lintegral_ofReal (hint_eval i hi)
              (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
            rw [hlin, ← ENNReal.ofReal_toReal (hI_mem i hi).1] at hof
            exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg).mp hof
        let y : ℕ → Fin k → ℝ := fun M i ↦
          if μ (E i) = 0 then -(M : ℝ) else Real.log ((μ (E i)).toReal / (ν (E i)).toReal)
        have hbound_M : ∀ M : ℕ, ENNReal.ofReal (∑ i ∈ I, (y M i * (μ (E i)).toReal -
            (Real.exp (y M i) - 1) * (ν (E i)).toReal)) ≤ klDiv Q Poν := fun M ↦ by
          let g : Measure α → ℝ := fun ξ ↦ ∑ i ∈ I, y M i * (ξ (E i)).toReal
          have hg_meas : Measurable g := Finset.measurable_sum I fun i _ ↦
            measurable_const.mul (Measure.measurable_coe (hEm i)).ennreal_toReal
          have hg_intQ : Integrable g Q :=
            integrable_finsetSum I fun i hi ↦ (hint_eval i hi).const_mul (y M i)
          have hg_valQ : ∫ ξ, g ξ ∂Q = ∑ i ∈ I, y M i * (μ (E i)).toReal := by
            rw [integral_finsetSum I fun i hi ↦ (hint_eval i hi).const_mul (y M i)]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [integral_const_mul, hint_val i hi]
          let X : Fin k → Measure α → ℝ≥0∞ :=
            fun i ξ ↦ ENNReal.ofReal (Real.exp (y M i * (ξ (E i)).toReal))
          have hX_meas : ∀ i, Measurable (X i) := fun i ↦
            (measurable_const.mul
              (Measure.measurable_coe (hEm i)).ennreal_toReal).exp.ennreal_ofReal
          have hind : iIndepFun X Poν := (hPo.iIndepFun_eval hEm hEd).comp
            (fun i (t : ℝ≥0∞) ↦ ENNReal.ofReal (Real.exp (y M i * t.toReal)))
            (fun i ↦ (measurable_const.mul measurable_id.ennreal_toReal).exp.ennreal_ofReal)
          have hXi_lin : ∀ i ∈ I, ∫⁻ ξ, X i ξ ∂Poν =
              ENNReal.ofReal (Real.exp ((Real.exp (y M i) - 1) * (ν (E i)).toReal)) :=
            fun i hi ↦ by
              have hνt : ν (E i) < ⊤ := (hI_mem i hi).2.1.lt_top
              let r : ℝ≥0 := (ν (E i)).toNNReal
              have hae := hPo.ae_natCast_natFloor_eq (hEm i) hνt
              have hlaw := hPo.hasLaw_natFloor (hEm i) hνt
              have hcon : X i =ᵐ[Poν] fun ξ ↦
                  ENNReal.ofReal ((Real.exp (y M i)) ^ ⌊(ξ (E i)).toNNReal⌋₊) :=
                hae.mono fun ξ hξ ↦ by
                  dsimp only [id_eq] at hξ
                  have hto : (ξ (E i)).toReal = (⌊(ξ (E i)).toNNReal⌋₊ : ℝ) :=
                    (congrArg ENNReal.toReal hξ.symm).trans (ENNReal.toReal_natCast _)
                  dsimp only [X]
                  rw [hto, mul_comm (y M i), Real.exp_nat_mul]
              calc ∫⁻ ξ, X i ξ ∂Poν
                  = ∫⁻ ξ, ENNReal.ofReal ((Real.exp (y M i)) ^ ⌊(ξ (E i)).toNNReal⌋₊) ∂Poν :=
                    lintegral_congr_ae hcon
                _ = ∫⁻ n : ℕ, ENNReal.ofReal ((Real.exp (y M i)) ^ n) ∂poissonMeasure r := by
                    have hmap_law : Poν.map (fun ξ : Measure α ↦ ⌊(ξ (E i)).toNNReal⌋₊) =
                        poissonMeasure r := hlaw.map_eq
                    have hmeas_floor : AEMeasurable
                        (fun ξ : Measure α ↦ ⌊(ξ (E i)).toNNReal⌋₊) Poν := hlaw.aemeasurable
                    rw [← hmap_law,
                      lintegral_map' (Measurable.of_discrete).aemeasurable hmeas_floor]
                _ = ENNReal.ofReal (Real.exp ((Real.exp (y M i) - 1) * (ν (E i)).toReal)) := by
                    simpa [r, ENNReal.coe_toNNReal_eq_toReal] using
                      lintegral_ofReal_poissonMeasure
                        (fun n ↦ (pow_pos (Real.exp_pos (y M i)) n).le) r
                        (hasSum_pow_poissonMeasure r (Real.exp (y M i)))
          have hexp_lin : ∫⁻ ξ, ENNReal.ofReal (Real.exp (g ξ)) ∂Poν =
              ENNReal.ofReal (Real.exp (∑ i ∈ I, (Real.exp (y M i) - 1) * (ν (E i)).toReal)) := by
            have hprod : (fun ξ ↦ ENNReal.ofReal (Real.exp (g ξ))) = fun ξ ↦ ∏ i ∈ I, X i ξ := by
              ext ξ; dsimp [g, X]
              rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
            rw [hprod, lintegral_prod_eq_prod_lintegral_of_indepFun I X hind hX_meas,
              Finset.prod_congr rfl hXi_lin,
              ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, Real.exp_sum]
          have hexp_intPo : Integrable (fun ξ ↦ Real.exp (g ξ)) Poν :=
            (lintegral_ofReal_ne_top_iff_integrable hg_meas.exp.aestronglyMeasurable
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
              (hexp_lin ▸ ENNReal.ofReal_ne_top)
          have hexp_valPo : ∫ ξ, Real.exp (g ξ) ∂Poν =
              Real.exp (∑ i ∈ I, (Real.exp (y M i) - 1) * (ν (E i)).toReal) := by
            have hof := ofReal_integral_eq_lintegral_ofReal hexp_intPo
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            rw [hexp_lin] at hof
            exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              (Real.exp_pos _).le).mp hof
          have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_intQ hexp_intPo
          rwa [hg_valQ, hexp_valPo, Real.log_exp, ← Finset.sum_sub_distrib] at hdv
        have htend_summand : ∀ i ∈ I,
            Tendsto (fun M ↦ y M i * (μ (E i)).toReal - (Real.exp (y M i) - 1) * (ν (E i)).toReal)
              atTop (𝓝 (pointKL (μ (E i)) (ν (E i))).toReal) := fun i hi ↦ by
          obtain ⟨hμt, hνt, h0⟩ := hI_mem i hi
          by_cases hμ0 : μ (E i) = 0
          · have heq : (fun M : ℕ ↦ y M i * (μ (E i)).toReal -
                (Real.exp (y M i) - 1) * (ν (E i)).toReal) =
                fun M : ℕ ↦ (1 - Real.exp (-(M : ℝ))) * (ν (E i)).toReal := funext fun M ↦ by
              simp only [y, hμ0, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_sub]; ring
            rw [heq, hμ0, pointKL_zero_left]
            have hhexp : Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hhexp).mul_const (ν (E i)).toReal
          · have hν0 : ν (E i) ≠ 0 := fun h ↦ hμ0 (h0 h)
            have hμpos : 0 < (μ (E i)).toReal := ENNReal.toReal_pos hμ0 hμt
            have hνpos : 0 < (ν (E i)).toReal := ENNReal.toReal_pos hν0 hνt
            have hpk_tr : (pointKL (μ (E i)) (ν (E i))).toReal =
                (ν (E i)).toReal * klFun ((μ (E i)).toReal / (ν (E i)).toReal) := by
              rw [pointKL_of_finite hν0 hνt hμt, ENNReal.toReal_ofReal
                (mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg (by positivity)))]
            have hconst : ∀ M : ℕ, y M i * (μ (E i)).toReal -
                (Real.exp (y M i) - 1) * (ν (E i)).toReal =
                (pointKL (μ (E i)) (ν (E i))).toReal := fun M ↦ by
              simp only [y, hμ0, ↓reduceIte, Real.exp_log (div_pos hμpos hνpos), hpk_tr,
                klFun_apply]
              field_simp [hνpos.ne']; ring
            simp_rw [hconst]; exact tendsto_const_nhds
        have htend_sum : Tendsto (fun M ↦ ENNReal.ofReal (∑ i ∈ I, (y M i * (μ (E i)).toReal -
            (Real.exp (y M i) - 1) * (ν (E i)).toReal))) atTop
            (𝓝 (ENNReal.ofReal (∑ i ∈ I, (pointKL (μ (E i)) (ν (E i))).toReal))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_finsetSum I htend_summand)
        have hle_sum : ENNReal.ofReal (∑ i ∈ I, (pointKL (μ (E i)) (ν (E i))).toReal) ≤
            klDiv Q Poν :=
          le_of_tendsto_of_tendsto htend_sum tendsto_const_nhds (Eventually.of_forall hbound_M)
        calc ∑ i : Fin k, pointKL (μ (E i)) (ν (E i))
            = ∑ i ∈ I, pointKL (μ (E i)) (ν (E i)) := hsum_I
          _ = ∑ i ∈ I, ENNReal.ofReal (pointKL (μ (E i)) (ν (E i))).toReal :=
              Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_toReal (hpk_fin i hi)).symm
          _ = ENNReal.ofReal (∑ i ∈ I, (pointKL (μ (E i)) (ν (E i))).toReal) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).symm
          _ ≤ klDiv Q Poν := hle_sum

end UnconditionalLowerBound

/-! ### 3. Lemma 12: splitting `infoDiv (P.map κ) (sfinitePoissonLaw ν)` -/

section Lemma12

private def mkS {α : Type*} (n : ℕ) (x : Fin n → α) : (k : ℕ) × (Fin k → α) := ⟨n, x⟩

private noncomputable def sigmaPoissonRep {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) : Measure ((n : ℕ) × (Fin n → α)) :=
  Measure.sum fun n : ℕ ↦
    (ENNReal.ofReal (Real.exp (-ρ.real Set.univ) / (Nat.factorial n : ℝ)) •
      Measure.pi (fun _ : Fin n ↦ ρ)).map (mkS n)

private noncomputable def sumDirac {α : Type*} [MeasurableSpace α]
    (p : (n : ℕ) × (Fin n → α)) : Measure α :=
  ∑ i : Fin p.1, Measure.dirac (p.2 i)

private noncomputable def poissonRN_of {α : Type*} [MeasurableSpace α]
    (ρ : α → ℝ≥0∞) (μ ν : Measure α) (p : (n : ℕ) × (Fin n → α)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) *
    ∏ i : Fin p.1, ρ (p.2 i)

private lemma measurable_mkS {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (mkS n : (Fin n → α) → (k : ℕ) × (Fin k → α)) :=
  fun s hs ↦ (iInf_le (fun k ↦ (inferInstance : MeasurableSpace (Fin k → α)).map (mkS k)) n) s hs

private lemma measurable_from_sigma {ι γ : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace γ] {f : (Σ i, β i) → γ}
    (hf : ∀ i, Measurable fun x ↦ f ⟨i, x⟩) : Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun i ↦ hf i hs

private lemma measurable_sumDirac {α : Type*} [MeasurableSpace α] :
    Measurable (sumDirac : ((n : ℕ) × (Fin n → α)) → Measure α) :=
  measurable_from_sigma fun _ ↦ Finset.measurable_sum Finset.univ
    fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma measurable_poissonRN_of {α : Type*} [MeasurableSpace α]
    {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) (μ ν : Measure α) :
    Measurable (poissonRN_of ρ μ ν) :=
  measurable_from_sigma fun _ ↦ measurable_const.mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ hρ.comp (measurable_pi_apply i))

private lemma pi_const_smul {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (Q : Measure α) [IsFiniteMeasure Q] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ c • Q) = c ^ n • Measure.pi (fun _ : Fin n ↦ Q) := by
  let _ : IsFiniteMeasure (c • Q) := Q.smul_finite hc
  let _ : IsFiniteMeasure (c ^ n • Measure.pi (fun _ : Fin n ↦ Q)) :=
    (Measure.pi _).smul_finite (ENNReal.pow_lt_top hc.lt_top).ne
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]

private lemma sigmaPoissonRep_map_sumDirac_of_finite {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] :
    (sigmaPoissonRep ρ).map sumDirac = ρ.finitePoissonLawOf := by
  classical
  by_cases hρ0 : ρ = 0
  · subst hρ0
    ext s hs
    rw [Measure.map_apply measurable_sumDirac hs, sigmaPoissonRep,
      Measure.sum_apply _ (measurable_sumDirac hs), Measure.finitePoissonLawOf_zero,
      Measure.dirac_apply' _ hs]
    let c0 : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal (Real.exp (-(0 : Measure α).real Set.univ) / (Nat.factorial n : ℝ))
    have hsum_eq : (∑' n : ℕ, ((c0 n • Measure.pi (fun _ : Fin n ↦ (0 : Measure α))).map
        (mkS n)) (sumDirac ⁻¹' s)) =
        ((c0 0 • Measure.pi (fun _ : Fin 0 ↦ (0 : Measure α))).map (mkS 0)) (sumDirac ⁻¹' s) := by
      rw [tsum_eq_single 0]; rintro (_ | k) hk
      · exact absurd rfl hk
      · have hpi0 : Measure.pi (fun _ : Fin (k + 1) ↦ (0 : Measure α)) = 0 := by
          rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]; simp
        simp [hpi0]
    rw [hsum_eq, Measure.map_apply (measurable_mkS 0) (measurable_sumDirac hs),
      smul_apply, smul_eq_mul]
    have hcoeff : c0 0 = 1 := by simp [c0]
    have hpi_univ : Measure.pi (fun _ : Fin 0 ↦ (0 : Measure α)) Set.univ = 1 := by
      rw [Measure.pi_univ]; simp
    have hpre : mkS 0 ⁻¹' (sumDirac ⁻¹' s) = if (0 : Measure α) ∈ s then Set.univ else ∅ := by
      ext x
      have hx0 : sumDirac (mkS 0 x) = 0 := by rw [sumDirac, mkS]; exact Fin.sum_univ_zero _
      by_cases hs0 : (0 : Measure α) ∈ s <;> simp [hx0, hs0]
    rw [hcoeff, one_mul, hpre]
    by_cases hs0 : (0 : Measure α) ∈ s <;> simp [hs0, hpi_univ]
  · let r : ℝ≥0 := (ρ Set.univ).toNNReal
    let Q : Measure α := (ρ Set.univ)⁻¹ • ρ
    have hρu0 : ρ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hρ0
    have hρut : ρ Set.univ ≠ ⊤ := measure_ne_top ρ Set.univ
    let _ : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hρu0 hρut]⟩
    have hρ_eq : (r : ℝ≥0∞) • Q = ρ := by
      simp [r, Q, ENNReal.coe_toNNReal hρut, smul_smul, ENNReal.mul_inv_cancel hρu0 hρut]
    ext s hs
    rw [Measure.map_apply measurable_sumDirac hs, sigmaPoissonRep,
      Measure.sum_apply _ (measurable_sumDirac hs), Measure.finitePoissonLawOf_def,
      finitePoissonLaw_apply r Q hs, lintegral_countable']
    refine tsum_congr fun n ↦ ?_
    rw [Measure.map_apply (measurable_mkS n) (measurable_sumDirac hs), smul_apply, smul_eq_mul]
    have hpi : Measure.pi (fun _ : Fin n ↦ ρ) =
        (r : ℝ≥0∞) ^ n • Measure.pi (fun _ : Fin n ↦ Q) := by
      conv_lhs => rw [← hρ_eq]
      exact pi_const_smul (r : ℝ≥0∞) ENNReal.coe_ne_top Q n
    have hcoeff : ENNReal.ofReal (Real.exp (-ρ.real Set.univ) / (Nat.factorial n : ℝ)) *
        (r : ℝ≥0∞) ^ n = poissonMeasure r {n} := by
      rw [poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow r.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity), show (r : ℝ) = ρ.real Set.univ from rfl]
      congr 1; ring
    rw [hpi, smul_apply, smul_eq_mul, ← mul_assoc, hcoeff, mul_comm (poissonMeasure r {n})]; congr 1
    let res : (ℕ → α) → (Fin n → α) := fun y i ↦ y i.1
    have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hmap_res : (Measure.infinitePi fun _ : ℕ ↦ Q).map res = Measure.pi fun _ : Fin n ↦ Q := by
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
    have hpre_s : res ⁻¹' (mkS n ⁻¹' (sumDirac ⁻¹' s)) =
        {x : ℕ → α | (∑ i ∈ Finset.range n, Measure.dirac (x i)) ∈ s} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, sumDirac, res, mkS]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (y i)) n]
    rw [← hmap_res, Measure.map_apply hres_meas (measurable_mkS n (measurable_sumDirac hs)), hpre_s]

private lemma sigmaPoissonRep_withDensity_of {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ρ : α → ℝ≥0∞}
    (hρ : Measurable ρ) (hwd : μ = ν.withDensity ρ) :
    sigmaPoissonRep μ = (sigmaPoissonRep ν).withDensity (poissonRN_of ρ μ ν) := by
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  dsimp only [sigmaPoissonRep]
  rw [lintegral_sum_measure, Measure.sum_apply _ hS]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_map ((measurable_poissonRN_of hρ μ ν).indicator hS) (measurable_mkS n),
    lintegral_smul_measure, Measure.map_apply (measurable_mkS n) hS,
    smul_apply, smul_eq_mul, smul_eq_mul]
  have hpre : (mkS n ⁻¹' S).indicator (fun x : Fin n → α ↦ poissonRN_of ρ μ ν ⟨n, x⟩) =
      fun x ↦ (S.indicator (poissonRN_of ρ μ ν)) (mkS n x) := by
    ext x; by_cases hx : (⟨n, x⟩ : (k : ℕ) × (Fin k → α)) ∈ S <;> simp [hx, mkS]
  rw [← hpre, lintegral_indicator (measurable_mkS n hS)]
  have hprod_meas : Measurable fun x : Fin n → α ↦ ∏ i : Fin n, ρ (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hρ.comp (measurable_pi_apply i)
  have hmul_int : ∫⁻ x in mkS n ⁻¹' S, poissonRN_of ρ μ ν ⟨n, x⟩
        ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) *
        (Measure.pi (fun _ : Fin n ↦ ν)).withDensity
          (fun x ↦ ∏ i : Fin n, ρ (x i)) (mkS n ⁻¹' S) := by
    rw [withDensity_apply _ (measurable_mkS n hS), ← lintegral_const_mul _ hprod_meas]; rfl
  have hcoeff : ENNReal.ofReal (Real.exp (-ν.real Set.univ) / (Nat.factorial n : ℝ)) *
      ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) =
      ENNReal.ofReal (Real.exp (-μ.real Set.univ) / (Nat.factorial n : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  have hpi_wd : (Measure.pi (fun _ : Fin n ↦ ν)).withDensity
      (fun x ↦ ∏ i : Fin n, ρ (x i)) = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hsf : SigmaFinite (ν.withDensity ρ) := by rw [← hwd]; infer_instance
    rw [← @TauCeti.pi_withDensity _ _ _ _ (fun _ : Fin n ↦ ν) inferInstance
      (fun _ ↦ ρ) (fun _ ↦ hρ) (fun _ ↦ hsf)]
    exact congrArg Measure.pi (funext fun _ ↦ hwd.symm)
  rw [hmul_int, ← mul_assoc, hcoeff, hpi_wd]

private lemma map_withDensity {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure β) {f : β → γ} (hf : Measurable f) {L : γ → ℝ≥0∞} (hL : Measurable L) :
    (P.map f).withDensity L = (P.withDensity (L ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    ← lintegral_indicator hs, ← lintegral_indicator (hf hs), lintegral_map (hL.indicator hs) hf]
  exact lintegral_congr fun x ↦ by by_cases hx : f x ∈ s <;> simp [hx]

private lemma klDiv_split_of_withDensity {β : Type*} [MeasurableSpace β]
    {Q P R : Measure β} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {g : β → ℝ≥0∞} (hg : Measurable g) (hPR : P = R.withDensity g)
    (hg_pos : ∀ᵐ ξ ∂Q, 0 < g ξ ∧ g ξ < ⊤)
    (hlog_int : Integrable (fun ξ ↦ Real.log (g ξ).toReal) Q) (hPR_fin : klDiv P R ≠ ⊤)
    (hlog_val : ∫ ξ, Real.log (g ξ).toReal ∂Q = (klDiv P R).toReal) :
    klDiv Q R = klDiv Q P + klDiv P R := by
  have hP_ac_R : P ≪ R := hPR ▸ withDensity_absolutelyContinuous R g
  by_cases hQP : Q ≪ P
  · have hQR : Q ≪ R := hQP.trans hP_ac_R
    have hrn_mul : Q.rnDeriv P * P.rnDeriv R =ᵐ[Q] Q.rnDeriv R :=
      hQR.ae_le (Measure.rnDeriv_mul_rnDeriv hQP)
    have hrn_PR : P.rnDeriv R =ᵐ[Q] g := hQR.ae_le (hPR ▸ Measure.rnDeriv_withDensity R hg)
    have hrn_QP_pos : ∀ᵐ ξ ∂Q, 0 < Q.rnDeriv P ξ ∧ Q.rnDeriv P ξ < ⊤ :=
      (Measure.rnDeriv_pos hQP).and (hQP.ae_le (Measure.rnDeriv_lt_top Q P))
    have hllr_eq : llr Q R =ᵐ[Q] fun ξ ↦ llr Q P ξ + Real.log (g ξ).toReal := by
      filter_upwards [hrn_mul, hrn_PR, hrn_QP_pos, hg_pos] with ξ hmul hPRξ hQPξ hgξ
      simp only [llr]
      have h1 : Q.rnDeriv R ξ = Q.rnDeriv P ξ * g ξ := by rw [← hmul, Pi.mul_apply, hPRξ]
      have ha : 0 < (Q.rnDeriv P ξ).toReal := ENNReal.toReal_pos hQPξ.1.ne' hQPξ.2.ne
      have hb : 0 < (g ξ).toReal := ENNReal.toReal_pos hgξ.1.ne' hgξ.2.ne
      rw [h1, ENNReal.toReal_mul, Real.log_mul ha.ne' hb.ne']
    have hint_iff : Integrable (llr Q R) Q ↔ Integrable (llr Q P) Q := by
      rw [integrable_congr hllr_eq]
      exact ⟨fun h ↦ (h.sub hlog_int).congr (Eventually.of_forall fun ξ ↦ by simp),
        fun h ↦ h.add hlog_int⟩
    by_cases hQPi : Integrable (llr Q P) Q
    · have hQRi : Integrable (llr Q R) Q := hint_iff.mpr hQPi
      rw [klDiv_of_ac_of_integrable hQR hQRi, klDiv_of_ac_of_integrable hQP hQPi]
      simp only [probReal_univ, add_sub_cancel_right]
      have hnonneg1 : 0 ≤ ∫ ξ, llr Q P ξ ∂Q := by
        simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hQP hQPi
      rw [integral_congr_ae hllr_eq, integral_add hQPi hlog_int, hlog_val,
        ENNReal.ofReal_add hnonneg1 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hPR_fin]
    · have hQRni : ¬ Integrable (llr Q R) Q := mt hint_iff.mp hQPi
      rw [klDiv_of_not_integrable hQRni, klDiv_of_not_integrable hQPi, top_add]
  · have hnotQR : ¬ (Q ≪ R) := fun hQR ↦ hQP <| Measure.AbsolutelyContinuous.mk fun A hAm hPA ↦ by
      rw [hPR, withDensity_apply _ hAm, setLIntegral_eq_zero_iff hAm hg] at hPA
      have hQ0 : ∀ᵐ ξ ∂Q, ξ ∈ A → g ξ = 0 := hQR.ae_le hPA
      have hQ0' : ∀ᵐ ξ ∂Q, ξ ∉ A :=
        (hQ0.and hg_pos).mono fun ξ ⟨h1, h2⟩ hξA ↦ h2.1.ne' (h1 hξA)
      rwa [ae_iff, show {a | ¬ a ∉ A} = A by ext; simp] at hQ0'
    rw [klDiv_of_not_ac hnotQR, klDiv_of_not_ac hQP, top_add]

private lemma ae_restrict_compl_eq_zero_of_finite {α : Type*} [MeasurableSpace α]
    {P : Measure (Measure α)} {μ : Measure α} {S : Set α} (hSm : MeasurableSet S)
    (hjoin : P.join = μ) (hμc : μ Sᶜ = 0) :
    ∀ᵐ ξ ∂P, ξ.restrict S = ξ := by
  have hlin : ∫⁻ ξ, ξ Sᶜ ∂P = 0 := by rw [← Measure.join_apply hSm.compl, hjoin, hμc]
  have hae : ∀ᵐ ξ ∂P, ξ Sᶜ = 0 := (lintegral_eq_zero_iff (Measure.measurable_coe hSm.compl)).mp hlin
  refine hae.mono fun ξ hξ ↦ Measure.ext fun s hs ↦ ?_
  have hdiff : ξ (s \ S) = 0 := measure_mono_null (Set.sdiff_subset_compl s S) hξ
  rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s hSm, hdiff, add_zero]

private lemma ae_restrict_eq_zero_of_join_zero {α : Type*} [MeasurableSpace α]
    {P : Measure (Measure α)} {μ : Measure α} {S : Set α} (hSm : MeasurableSet S)
    (hjoin : P.join = μ) (hμs : μ S = 0) :
    ∀ᵐ ξ ∂P, ξ.restrict S = 0 := by
  have hlin : ∫⁻ ξ, ξ S ∂P = 0 := by rw [← Measure.join_apply hSm, hjoin, hμs]
  have hae : ∀ᵐ ξ ∂P, ξ S = 0 := (lintegral_eq_zero_iff (Measure.measurable_coe hSm)).mp hlin
  exact hae.mono fun ξ hξ ↦ Measure.restrict_eq_zero.mpr hξ

private lemma restrict_add_measure {α : Type*} [MeasurableSpace α]
    (ξ₁ ξ₂ : Measure α) (S : Set α) :
    (ξ₁ + ξ₂).restrict S = ξ₁.restrict S + ξ₂.restrict S := by
  ext s hs; simp [Measure.restrict_apply hs]

private lemma lintegral_slice_toReal_eq {α : Type*} [MeasurableSpace α]
    {Qn : Measure (Measure α)} {μn : Measure α} {S : Set α}
    (hres_S_meas : Measurable (fun ξ : Measure α ↦ ξ.restrict S))
    (hQ_join : (Qn.map (fun ξ ↦ ξ.restrict S)).join = μn)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hf_lt : ∫⁻ x, f x ∂μn < ⊤) :
    (∀ᵐ ξ ∂Qn, ∫⁻ x, f x ∂(ξ.restrict S) < ⊤) ∧
      Integrable (fun ξ ↦ (∫⁻ x, f x ∂(ξ.restrict S)).toReal) Qn ∧
      Integrable (fun x ↦ (f x).toReal) μn ∧
      ∫ ξ, (∫⁻ x, f x ∂(ξ.restrict S)).toReal ∂Qn = ∫ x, (f x).toReal ∂μn := by
  have hlin : ∫⁻ ξ, ∫⁻ x, f x ∂(ξ.restrict S) ∂Qn = ∫⁻ x, f x ∂μn := by
    calc ∫⁻ ξ, ∫⁻ x, f x ∂(ξ.restrict S) ∂Qn
        = ∫⁻ η, ∫⁻ x, f x ∂η ∂(Qn.map (fun ξ ↦ ξ.restrict S)) :=
          (lintegral_map (Measure.measurable_lintegral hf) hres_S_meas).symm
      _ = ∫⁻ x, f x ∂(Qn.map (fun ξ ↦ ξ.restrict S)).join :=
          (Measure.lintegral_join hf.aemeasurable).symm
      _ = ∫⁻ x, f x ∂μn := by rw [hQ_join]
  have hQ_lt : ∀ᵐ ξ ∂Qn, ∫⁻ x, f x ∂(ξ.restrict S) < ⊤ :=
    ae_lt_top ((Measure.measurable_lintegral hf).comp hres_S_meas) (hlin ▸ hf_lt).ne
  have hintQ : Integrable (fun ξ ↦ (∫⁻ x, f x ∂(ξ.restrict S)).toReal) Qn :=
    integrable_toReal_of_lintegral_ne_top
      ((Measure.measurable_lintegral hf).comp hres_S_meas).aemeasurable (hlin ▸ hf_lt).ne
  have hintμ : Integrable (fun x ↦ (f x).toReal) μn :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf_lt.ne
  refine ⟨hQ_lt, hintQ, hintμ, ?_⟩
  have h1 : ENNReal.ofReal (∫ ξ, (∫⁻ x, f x ∂(ξ.restrict S)).toReal ∂Qn) = ∫⁻ x, f x ∂μn := by
    rw [ofReal_integral_eq_lintegral_ofReal hintQ
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), ← hlin]
    exact lintegral_congr_ae (hQ_lt.mono fun ξ hξ ↦ ENNReal.ofReal_toReal hξ.ne)
  have h2 : ENNReal.ofReal (∫ x, (f x).toReal ∂μn) = ∫⁻ x, f x ∂μn := by
    rw [ofReal_integral_eq_lintegral_ofReal hintμ
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae ((ae_lt_top hf hf_lt.ne).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp (h1.trans h2.symm)

private lemma lem12_finite_slice {α : Type*} [MeasurableSpace α]
    {Q : Measure (Measure α)} [IsProbabilityMeasure Q]
    {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (hQjoin : Q.join = μ) {B S : Set α} (hBm : MeasurableSet B) (hSm : MeasurableSet S)
    (hSB : S ⊆ B) (hBc : μ.restrict Bᶜ = ν.restrict Bᶜ)
    {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) (hwd : μ = ν.withDensity ρ)
    (hμS : μ S < ⊤) (hνS : ν S < ⊤) (hfin : infoDiv μ ν ≠ ⊤) :
    let T := S ∪ Bᶜ
    let Φ : Measure α → Measure α := fun ξ ↦ ξ.restrict T
    infoDiv (Q.map Φ) ((sfinitePoissonLaw ν).map Φ) =
      infoDiv (Q.map Φ) ((sfinitePoissonLaw μ).map Φ) +
        infoDiv ((sfinitePoissonLaw μ).map Φ) ((sfinitePoissonLaw ν).map Φ) := by
  intro T Φ
  classical
  have hTm : MeasurableSet T := hSm.union hBm.compl
  have hΦm : Measurable Φ := Measure.measurable_measure.mpr fun s hs ↦ by
    simpa [Φ, Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter hTm)
  let Qn := Q.map Φ
  let Pn := (sfinitePoissonLaw μ).map Φ
  let Rn := (sfinitePoissonLaw ν).map Φ
  let _ : IsProbabilityMeasure Qn := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).mpr
    inferInstance
  let _ : IsProbabilityMeasure Pn := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).mpr
    inferInstance
  let _ : IsProbabilityMeasure Rn := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).mpr
    inferInstance
  have hPn_eq : Pn = sfinitePoissonLaw (μ.restrict T) :=
    isPoissonRandomMeasure_map_eq_sfinitePoissonLaw
      ((isPoissonRandomMeasure_sfinitePoissonLaw μ).restrict hTm)
  have hRn_eq : Rn = sfinitePoissonLaw (ν.restrict T) :=
    isPoissonRandomMeasure_map_eq_sfinitePoissonLaw
      ((isPoissonRandomMeasure_sfinitePoissonLaw ν).restrict hTm)
  let μn := μ.restrict S
  let νn := ν.restrict S
  let lamc := ν.restrict Bᶜ
  let _ : IsFiniteMeasure μn := isFiniteMeasure_restrict.mpr hμS.ne
  let _ : IsFiniteMeasure νn := isFiniteMeasure_restrict.mpr hνS.ne
  have hdisj : Disjoint S Bᶜ := disjoint_compl_right.mono_left hSB
  have hμT : μ.restrict T = μn + lamc := by
    dsimp only [μn, lamc]; rw [← hBc]; exact Measure.restrict_union hdisj hBm.compl
  have hνT : ν.restrict T = νn + lamc := Measure.restrict_union hdisj hBm.compl
  let Plam := sfinitePoissonLaw lamc
  have hPn_add : Pn = (μn.finitePoissonLawOf.prod Plam).map (fun p ↦ p.1 + p.2) := by
    rw [hPn_eq, sfinitePoissonLaw_congr hμT, sfinitePoissonLaw_add,
      sfinitePoissonLaw_eq_finitePoissonLawOf]
  have hRn_add : Rn = (νn.finitePoissonLawOf.prod Plam).map (fun p ↦ p.1 + p.2) := by
    rw [hRn_eq, sfinitePoissonLaw_congr hνT, sfinitePoissonLaw_add,
      sfinitePoissonLaw_eq_finitePoissonLawOf]
  have hwd_n : μn = νn.withDensity ρ := by dsimp only [μn, νn]; rw [hwd, restrict_withDensity hSm]
  have hμn_ac : μn ≪ νn := hwd_n ▸ withDensity_absolutelyContinuous νn ρ
  have hdiv_n_fin : infoDiv μn νn ≠ ⊤ := ne_top_of_le_ne_top hfin (infoDiv_restrict_le μ ν hSm)
  have hdiv_T_eq : infoDiv (μ.restrict T) (ν.restrict T) = infoDiv μn νn := by
    rw [infoDiv_eq_add_of_disjoint μ ν hSm hBm.compl hdisj, hBc, infoDiv_self, add_zero]
  have hkl_PR_eq : klDiv Pn Rn = infoDiv μn νn := by
    rw [hPn_eq, hRn_eq, thm11_klDiv_sfinitePoissonLaw, hdiv_T_eq]
  have hkl_PR_fin : klDiv Pn Rn ≠ ⊤ := hkl_PR_eq ▸ hdiv_n_fin
  let Z0 : Set α := S ∩ {x | ρ x = 0}
  let Zt : Set α := S ∩ {x | ρ x = ⊤}
  let U : Set α := {x ∈ S | 0 < ρ x ∧ ρ x < ⊤}
  have hZ0m : MeasurableSet Z0 := hSm.inter (hρ (measurableSet_singleton 0))
  have hZtm : MeasurableSet Zt := hSm.inter (hρ (measurableSet_singleton ⊤))
  have hUm : MeasurableSet U := hSm.inter ((hρ measurableSet_Ioi).inter (hρ measurableSet_Iio))
  have hSmUm : MeasurableSet (S \ U) := hSm.diff hUm
  have hSU_eq : S \ U = Z0 ∪ Zt := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, U, Set.mem_union, Z0, Zt, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxS, hnot⟩
      by_cases h0 : ρ x = 0
      · exact Or.inl ⟨hxS, h0⟩
      · exact Or.inr ⟨hxS, by_contra fun ht ↦
          hnot ⟨hxS, pos_iff_ne_zero.mpr h0, lt_top_iff_ne_top.mpr ht⟩⟩
    · rintro (⟨hxS, h0⟩ | ⟨hxS, ht⟩)
      · exact ⟨hxS, fun h ↦ h.2.1.ne' h0⟩
      · exact ⟨hxS, fun h ↦ h.2.2.ne ht⟩
  have hνZt : νn Zt = 0 := by
    by_contra hnz
    have htop : μn Zt = ⊤ := by
      rw [hwd_n, withDensity_apply _ hZtm]
      calc ∫⁻ x in Zt, ρ x ∂νn
          = ∫⁻ _x in Zt, (⊤ : ℝ≥0∞) ∂νn := setLIntegral_congr_fun hZtm fun _ hx ↦ hx.2
        _ = ⊤ := by simp [hnz]
    exact (measure_ne_top μn Zt) htop
  have hμZ0 : μn Z0 = 0 := by
    rw [hwd_n, withDensity_apply _ hZ0m]
    exact (setLIntegral_eq_zero_iff hZ0m hρ).mpr (Eventually.of_forall fun _ hx ↦ hx.2)
  have hμSU : μn (S \ U) = 0 := by
    rw [hSU_eq]; exact measure_union_null hμZ0 (hμn_ac hνZt)
  let hp : α → ℝ≥0∞ := fun x ↦
    if x ∈ U then ENNReal.ofReal (max (Real.log (ρ x).toReal) 0) else 0
  let hm : α → ℝ≥0∞ := fun x ↦
    if x ∈ U then ENNReal.ofReal (max (-Real.log (ρ x).toReal) 0) else 0
  have hpm : Measurable hp := Measurable.ite hUm
    ((hρ.ennreal_toReal.log.max measurable_const).ennreal_ofReal) measurable_const
  have hmm : Measurable hm := Measurable.ite hUm
    ((hρ.ennreal_toReal.log.neg.max measurable_const).ennreal_ofReal) measurable_const
  let L : Measure α → ℝ≥0∞ := fun ξ ↦
    if ξ Z0 = 0 ∧ ξ (S \ U) = 0 ∧ ∫⁻ x, hp x ∂ξ < ⊤ ∧ ∫⁻ x, hm x ∂ξ < ⊤ then
      ENNReal.ofReal (Real.exp (νn.real Set.univ - μn.real Set.univ +
        ((∫⁻ x, hp x ∂ξ).toReal - (∫⁻ x, hm x ∂ξ).toReal)))
    else 0
  have hL_meas : Measurable L := by
    refine Measurable.ite (((Measure.measurable_coe hZ0m) (measurableSet_singleton 0)).inter
      (((Measure.measurable_coe hSmUm) (measurableSet_singleton 0)).inter
      (((Measure.measurable_lintegral hpm) measurableSet_Iio).inter
      ((Measure.measurable_lintegral hmm) measurableSet_Iio)))) ?_ measurable_const
    exact (measurable_const.add ((Measure.measurable_lintegral hpm).ennreal_toReal.sub
      (Measure.measurable_lintegral hmm).ennreal_toReal)).exp.ennreal_ofReal
  have hL_sumDirac : ∀ (k : ℕ) (x : Fin k → α), (∀ i, x i ∈ S ∧ x i ∉ Zt) →
      L (sumDirac ⟨k, x⟩) = poissonRN_of ρ μn νn ⟨k, x⟩ := fun k x hx ↦ by
    by_cases hhit : ∃ i : Fin k, x i ∈ Z0
    · obtain ⟨i₀, hi₀⟩ := hhit
      have hZ0ne : sumDirac ⟨k, x⟩ Z0 ≠ 0 := by
        simp only [sumDirac, FunLike.coe_sum, Finset.sum_apply, ne_eq,
          Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
        exact ⟨i₀, by simp [Measure.dirac_apply' _ hZ0m, hi₀]⟩
      have hxi0 : ρ (x i₀) = 0 := hi₀.2
      dsimp only [L, poissonRN_of]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hZ0ne,
        Finset.prod_eq_zero (Finset.mem_univ i₀) hxi0, mul_zero]
    · push Not at hhit
      have hxU : ∀ i : Fin k, x i ∈ U := fun i ↦ by
        by_contra hnot
        have hmem : x i ∈ S \ U := ⟨(hx i).1, hnot⟩
        rw [hSU_eq] at hmem
        rcases hmem with h0 | ht <;> [exact hhit i h0; exact (hx i).2 ht]
      have hZ0eq : sumDirac ⟨k, x⟩ Z0 = 0 := by
        simp only [sumDirac, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [Measure.dirac_apply' _ hZ0m]; simp [hhit i]
      have hSUeq : sumDirac ⟨k, x⟩ (S \ U) = 0 := by
        simp only [sumDirac, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Measure.dirac_apply' _ hSmUm]
          simp [show x i ∉ S \ U from fun h ↦ h.2 (hxU i)]
      have hlin_p : ∫⁻ y, hp y ∂sumDirac ⟨k, x⟩ = ∑ i : Fin k, hp (x i) := by
        rw [sumDirac, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_dirac' _ hpm
      have hlin_m : ∫⁻ y, hm y ∂sumDirac ⟨k, x⟩ = ∑ i : Fin k, hm (x i) := by
        rw [sumDirac, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_dirac' _ hmm
      have hp_fin : ∀ i, hp (x i) ≠ ⊤ := fun i ↦ by dsimp [hp]; split_ifs <;> simp
      have hm_fin : ∀ i, hm (x i) ≠ ⊤ := fun i ↦ by dsimp [hm]; split_ifs <;> simp
      have hlin_pt : ∫⁻ y, hp y ∂sumDirac ⟨k, x⟩ < ⊤ := by
        rw [hlin_p]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hp_fin i).lt_top
      have hlin_mt : ∫⁻ y, hm y ∂sumDirac ⟨k, x⟩ < ⊤ := by
        rw [hlin_m]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hm_fin i).lt_top
      have hdiff : (∫⁻ y, hp y ∂sumDirac ⟨k, x⟩).toReal -
          (∫⁻ y, hm y ∂sumDirac ⟨k, x⟩).toReal = ∑ i : Fin k, Real.log (ρ (x i)).toReal := by
        rw [hlin_p, hlin_m, ENNReal.toReal_sum fun i _ ↦ hp_fin i,
          ENNReal.toReal_sum fun i _ ↦ hm_fin i, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hp, hm, hxU i, ↓reduceIte, ENNReal.toReal_ofReal (le_max_right _ (0 : ℝ))]
        rcases le_total (Real.log (ρ (x i)).toReal) 0 with hlog | hlog
        · simp [hlog]
        · simp [hlog]
      have hLval : L (sumDirac ⟨k, x⟩) = ENNReal.ofReal (Real.exp
          (νn.real Set.univ - μn.real Set.univ + ∑ i : Fin k, Real.log (ρ (x i)).toReal)) := by
        dsimp only [L]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hZ0eq, hSUeq, hlin_pt, hlin_mt⟩ h, hdiff]
      rw [hLval, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
      dsimp only [poissonRN_of]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hρpos : 0 < (ρ (x i)).toReal := ENNReal.toReal_pos (hxU i).2.1.ne' (hxU i).2.2.ne
      rw [Real.exp_log hρpos, ENNReal.ofReal_toReal (hxU i).2.2.ne]
  have hL_ae_rep : (fun p ↦ L (sumDirac p)) =ᵐ[sigmaPoissonRep νn] poissonRN_of ρ μn νn := by
    change ∀ᵐ p ∂sigmaPoissonRep νn, L (sumDirac p) = poissonRN_of ρ μn νn p
    rw [sigmaPoissonRep, Measure.ae_sum_iff]
    intro k
    rw [ae_map_iff (measurable_mkS k).aemeasurable]
    · refine Measure.ae_smul_measure ?_ _
      have hνn_S : ∀ᵐ a ∂νn, a ∈ S := ae_iff.mpr (by
        change (ν.restrict S) {a | a ∉ S} = 0
        rw [show ({a | a ∉ S} : Set α) = Sᶜ from rfl,
          Measure.restrict_apply hSm.compl, Set.compl_inter_self, measure_empty])
      have hνn_Zt : ∀ᵐ a ∂νn, a ∉ Zt := ae_iff.mpr (by simpa using hνZt)
      have hae_νn : ∀ᵐ a ∂νn, a ∈ S ∧ a ∉ Zt := hνn_S.and hνn_Zt
      have hae_all : ∀ᵐ x : Fin k → α ∂Measure.pi (fun _ ↦ νn), ∀ i, x i ∈ S ∧ x i ∉ Zt :=
        ae_all_iff.mpr fun i ↦
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ νn) i).ae hae_νn
      exact hae_all.mono fun x hx ↦ hL_sumDirac k x hx
    · exact measurableSet_eq_fun (hL_meas.comp measurable_sumDirac)
        (measurable_poissonRN_of hρ μn νn)
  have hwd_fin : μn.finitePoissonLawOf = νn.finitePoissonLawOf.withDensity L := by
    have hL_ae_comp : (L ∘ sumDirac) =ᵐ[sigmaPoissonRep νn] poissonRN_of ρ μn νn := hL_ae_rep
    rw [← sigmaPoissonRep_map_sumDirac_of_finite μn, ← sigmaPoissonRep_map_sumDirac_of_finite νn,
      map_withDensity (sigmaPoissonRep νn) measurable_sumDirac hL_meas,
      withDensity_congr_ae hL_ae_comp, ← sigmaPoissonRep_withDensity_of μn νn hρ hwd_n]
  let g : Measure α → ℝ≥0∞ := fun ξ ↦ L (ξ.restrict S)
  have hres_S_meas : Measurable (fun ξ : Measure α ↦ ξ.restrict S) :=
    Measure.measurable_measure.mpr fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter hSm)
  have hg_meas : Measurable g := hL_meas.comp hres_S_meas
  have hPR_wd : Pn = Rn.withDensity g := by
    have hae1 : ∀ᵐ ξ₁ ∂νn.finitePoissonLawOf, ξ₁.restrict S = ξ₁ :=
      ae_restrict_compl_eq_zero_of_finite hSm (Measure.join_finitePoissonLawOf νn) (by
        dsimp only [νn]
        rw [Measure.restrict_apply hSm.compl, Set.compl_inter_self, measure_empty])
    have hae2 : ∀ᵐ ξ₂ ∂Plam, ξ₂.restrict S = 0 :=
      ae_restrict_eq_zero_of_join_zero hSm (join_sfinitePoissonLaw lamc) (by
        dsimp only [lamc]; rw [Measure.restrict_apply hSm, hdisj.inter_eq, measure_empty])
    have hae_prod : ∀ᵐ p : Measure α × Measure α ∂νn.finitePoissonLawOf.prod Plam,
        (p.1 + p.2).restrict S = p.1 :=
      ((measurePreserving_fst.quasiMeasurePreserving.ae hae1).and
        (measurePreserving_snd.quasiMeasurePreserving.ae hae2)).mono fun p ⟨hp1, hp2⟩ ↦ by
          rw [restrict_add_measure, hp1, hp2, add_zero]
    ext A hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA, hRn_add,
      lintegral_map (hg_meas.indicator hA) measurable_add]
    have hcon : (fun p : Measure α × Measure α ↦ A.indicator g (p.1 + p.2)) =ᵐ[
        νn.finitePoissonLawOf.prod Plam]
        fun p ↦ L p.1 * A.indicator (fun _ ↦ 1) (p.1 + p.2) :=
      hae_prod.mono fun p hp ↦ by by_cases hmem : p.1 + p.2 ∈ A <;> simp [hmem, g, hp]
    rw [lintegral_congr_ae hcon, lintegral_prod]
    · have h_ind_meas : Measurable fun ξ₁ : Measure α ↦
          ∫⁻ ξ₂, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ₁ + ξ₂) ∂Plam :=
        (measurable_one.indicator (hA.preimage measurable_add)).lintegral_prod_right'
      have hw : ∀ ξ₁, (∫⁻ ξ₂, L ξ₁ * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ₁ + ξ₂) ∂Plam) =
          L ξ₁ * ∫⁻ ξ₂, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ₁ + ξ₂) ∂Plam := fun ξ₁ ↦
        lintegral_const_mul _
          ((measurable_one.indicator hA).comp (measurable_const.add measurable_id))
      simp_rw [hw]
      change _ = ∫⁻ ξ₁,
        (L * fun ξ₁ ↦ ∫⁻ ξ₂, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ₁ + ξ₂) ∂Plam) ξ₁
        ∂νn.finitePoissonLawOf
      have h_rhs : Pn A = ∫⁻ ξ₁, ∫⁻ ξ₂, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ₁ + ξ₂) ∂Plam
          ∂μn.finitePoissonLawOf := by
        rw [← lintegral_indicator_one hA, hPn_add,
          lintegral_map (measurable_one.indicator hA) measurable_add]
        exact lintegral_prod (fun p : Measure α × Measure α ↦
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2))
          ((measurable_one.indicator hA).comp measurable_add).aemeasurable
      rw [← lintegral_withDensity_eq_lintegral_mul _ hL_meas h_ind_meas, ← hwd_fin, ← h_rhs]
    · exact ((hL_meas.comp measurable_fst).mul
        ((measurable_one.indicator hA).comp measurable_add)).aemeasurable
  have hQ_res_join : (Qn.map (fun ξ ↦ ξ.restrict S)).join = μn := by
    ext s hs
    rw [Measure.join_apply hs, lintegral_map (Measure.measurable_coe hs) hres_S_meas]
    dsimp only [Qn, Φ]
    simp_rw [Measure.restrict_apply hs]
    rw [lintegral_map (Measure.measurable_coe (hs.inter hSm)) hΦm]
    dsimp only [Φ, T]
    simp_rw [Measure.restrict_apply (hs.inter hSm),
      Set.inter_eq_left.mpr (Set.inter_subset_right.trans Set.subset_union_left)]
    rw [← Measure.join_apply (hs.inter hSm), hQjoin, ← Measure.restrict_apply hs]
  have hQ_Z0 : ∀ᵐ ξ ∂Qn, ξ.restrict S Z0 = 0 :=
    (lintegral_eq_zero_iff ((Measure.measurable_coe hZ0m).comp hres_S_meas)).mp (by
      have h1 := (lintegral_map (Measure.measurable_coe hZ0m) hres_S_meas (μ := Qn)).symm
      rwa [← Measure.join_apply hZ0m, hQ_res_join, hμZ0] at h1)
  have hQ_SU : ∀ᵐ ξ ∂Qn, ξ.restrict S (S \ U) = 0 :=
    (lintegral_eq_zero_iff ((Measure.measurable_coe hSmUm).comp hres_S_meas)).mp (by
      have h1 := (lintegral_map (Measure.measurable_coe hSmUm) hres_S_meas (μ := Qn)).symm
      rwa [← Measure.join_apply hSmUm, hQ_res_join, hμSU] at h1)
  have hp_μn_lt : ∫⁻ x, hp x ∂μn < ⊤ := by
    rw [hwd_n, lintegral_withDensity_eq_lintegral_mul _ hρ hpm]
    have hle : (fun x ↦ ρ x * hp x) ≤ fun x ↦ ENNReal.ofReal (klFun (ρ x).toReal) + ρ x :=
      fun x ↦ by
        by_cases hxU : x ∈ U
        · have hxpos : 0 < (ρ x).toReal := ENNReal.toReal_pos hxU.2.1.ne' hxU.2.2.ne
          have hreal : (ρ x).toReal * max (Real.log (ρ x).toReal) 0 ≤
              klFun (ρ x).toReal + (ρ x).toReal := by
            rcases le_or_gt (ρ x).toReal 1 with hr1 | hr1
            · rw [max_eq_right (Real.log_nonpos hxpos.le hr1), mul_zero]
              exact add_nonneg (klFun_nonneg hxpos.le) hxpos.le
            · rw [max_eq_left (Real.log_nonneg hr1.le), klFun_apply]; linarith
          simp only [hp, hxU, ↓reduceIte]
          have hρ_eq : ENNReal.ofReal (ρ x).toReal = ρ x := ENNReal.ofReal_toReal hxU.2.2.ne
          calc ρ x * ENNReal.ofReal (max (Real.log (ρ x).toReal) 0)
              = ENNReal.ofReal (ρ x).toReal * ENNReal.ofReal (max (Real.log (ρ x).toReal) 0) := by
                rw [hρ_eq]
            _ = ENNReal.ofReal ((ρ x).toReal * max (Real.log (ρ x).toReal) 0) :=
                (ENNReal.ofReal_mul hxpos.le).symm
            _ ≤ ENNReal.ofReal (klFun (ρ x).toReal + (ρ x).toReal) :=
                ENNReal.ofReal_le_ofReal hreal
            _ = ENNReal.ofReal (klFun (ρ x).toReal) + ρ x := by
                rw [ENNReal.ofReal_add (klFun_nonneg hxpos.le) hxpos.le, hρ_eq]
        · simp [hp, hxU]
    have hrn_eq : μn.rnDeriv νn =ᵐ[νn] ρ := hwd_n ▸ Measure.rnDeriv_withDensity νn hρ
    have hlin_kl : ∫⁻ x, ENNReal.ofReal (klFun (ρ x).toReal) ∂νn = infoDiv μn νn := by
      rw [infoDiv_eq_lintegral_klFun_of_ac hμn_ac]
      exact lintegral_congr_ae (hrn_eq.symm.mono fun x hx ↦ by dsimp; rw [hx])
    have hρ_int : ∫⁻ x, ρ x ∂νn = μn Set.univ := by
      rw [hwd_n, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hsum_lt : ∫⁻ x, (ENNReal.ofReal (klFun (ρ x).toReal) + ρ x) ∂νn < ⊤ := by
      have hkl_m : Measurable (fun x ↦ ENNReal.ofReal (klFun (ρ x).toReal)) :=
        (measurable_klFun.comp hρ.ennreal_toReal).ennreal_ofReal
      rw [lintegral_add_left hkl_m, hlin_kl, hρ_int]
      exact ENNReal.add_lt_top.mpr ⟨hdiv_n_fin.lt_top, measure_lt_top μn Set.univ⟩
    exact (lintegral_mono hle).trans_lt hsum_lt
  have hm_μn_lt : ∫⁻ x, hm x ∂μn < ⊤ := by
    rw [hwd_n, lintegral_withDensity_eq_lintegral_mul _ hρ hmm]
    have hle : (fun x ↦ ρ x * hm x) ≤ fun _ ↦ (1 : ℝ≥0∞) := fun x ↦ by
      by_cases hxU : x ∈ U
      · have hxpos : 0 < (ρ x).toReal := ENNReal.toReal_pos hxU.2.1.ne' hxU.2.2.ne
        have hreal : (ρ x).toReal * max (-Real.log (ρ x).toReal) 0 ≤ 1 := by
          rcases le_or_gt 1 (ρ x).toReal with hr1 | hr1
          · rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg hr1)), mul_zero]; exact zero_le_one
          · rw [max_eq_left (neg_nonneg.mpr (Real.log_nonpos hxpos.le hr1.le))]
            have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hxpos)
            rw [one_div, Real.log_inv] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
            rw [mul_sub, mul_inv_cancel₀ hxpos.ne'] at hmul; linarith
        simp only [hm, hxU, ↓reduceIte]
        have hρ_eq : ENNReal.ofReal (ρ x).toReal = ρ x := ENNReal.ofReal_toReal hxU.2.2.ne
        calc ρ x * ENNReal.ofReal (max (-Real.log (ρ x).toReal) 0)
            = ENNReal.ofReal (ρ x).toReal * ENNReal.ofReal (max (-Real.log (ρ x).toReal) 0) := by
              rw [hρ_eq]
          _ = ENNReal.ofReal ((ρ x).toReal * max (-Real.log (ρ x).toReal) 0) :=
              (ENNReal.ofReal_mul hxpos.le).symm
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hreal
          _ = 1 := ENNReal.ofReal_one
      · simp [hm, hxU]
    calc ∫⁻ x, ρ x * hm x ∂νn ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂νn := lintegral_mono hle
      _ = νn Set.univ := by simp
      _ < ⊤ := measure_lt_top νn Set.univ
  obtain ⟨hQ_hp_lt, hint_pQ, hint_pμ, hp_int_eq⟩ :=
    lintegral_slice_toReal_eq hres_S_meas hQ_res_join hpm hp_μn_lt
  obtain ⟨hQ_hm_lt, hint_mQ, hint_mμ, hm_int_eq⟩ :=
    lintegral_slice_toReal_eq hres_S_meas hQ_res_join hmm hm_μn_lt
  have hg_ae : ∀ᵐ ξ ∂Qn, g ξ = ENNReal.ofReal (Real.exp (νn.real Set.univ - μn.real Set.univ +
      ((∫⁻ x, hp x ∂(ξ.restrict S)).toReal - (∫⁻ x, hm x ∂(ξ.restrict S)).toReal))) := by
    filter_upwards [hQ_Z0, hQ_SU, hQ_hp_lt, hQ_hm_lt] with ξ h1 h2 h3 h4
    dsimp only [g, L]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2, h3, h4⟩ h]
  have hg_pos : ∀ᵐ ξ ∂Qn, 0 < g ξ ∧ g ξ < ⊤ := hg_ae.mono fun ξ hξ ↦ by
    rw [hξ]; exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have hlog_g_ae : (fun ξ ↦ Real.log (g ξ).toReal) =ᵐ[Qn] fun ξ ↦
      (νn.real Set.univ - μn.real Set.univ) +
        ((∫⁻ x, hp x ∂(ξ.restrict S)).toReal - (∫⁻ x, hm x ∂(ξ.restrict S)).toReal) :=
    hg_ae.mono fun ξ hξ ↦ by dsimp; rw [hξ, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hlog_int : Integrable (fun ξ ↦ Real.log (g ξ).toReal) Qn :=
    ((integrable_const _).add (hint_pQ.sub hint_mQ)).congr hlog_g_ae.symm
  have hμn_S : ∀ᵐ x ∂μn, x ∈ S := ae_iff.mpr (by
    change (μ.restrict S) {x | x ∉ S} = 0
    rw [show ({x | x ∉ S} : Set α) = Sᶜ from rfl,
      Measure.restrict_apply hSm.compl, Set.compl_inter_self, measure_empty])
  have hμn_SU : ∀ᵐ x ∂μn, x ∉ S \ U :=
    ae_iff.mpr (by rwa [show {x | ¬ x ∉ S \ U} = S \ U by ext; simp])
  have hμn_U : ∀ᵐ x ∂μn, x ∈ U :=
    (hμn_S.and hμn_SU).mono fun x ⟨hxS, hnot⟩ ↦ by_contra fun hnU ↦ hnot ⟨hxS, hnU⟩
  have hrn_ae_μn : μn.rnDeriv νn =ᵐ[μn] ρ :=
    hμn_ac.ae_le (hwd_n ▸ Measure.rnDeriv_withDensity νn hρ)
  have hpm_llr : (fun x ↦ (hp x).toReal - (hm x).toReal) =ᵐ[μn] llr μn νn := by
    filter_upwards [hμn_U, hrn_ae_μn] with x hxU hrnx
    simp only [llr, hrnx, hp, hm, hxU, ↓reduceIte, ENNReal.toReal_ofReal (le_max_right _ (0 : ℝ))]
    rcases le_total (Real.log (ρ x).toReal) 0 with hlog | hlog <;> simp [hlog]
  have hkl_μn_fin : klDiv μn νn ≠ ⊤ := (infoDiv_eq_klDiv μn νn) ▸ hdiv_n_fin
  obtain ⟨-, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_μn_fin
  have hsub_int : Integrable (fun ξ ↦
      (∫⁻ x, hp x ∂(ξ.restrict S)).toReal - (∫⁻ x, hm x ∂(ξ.restrict S)).toReal) Qn :=
    hint_pQ.sub hint_mQ
  have hlog_val : ∫ ξ, Real.log (g ξ).toReal ∂Qn = (klDiv Pn Rn).toReal := by
    calc ∫ ξ, Real.log (g ξ).toReal ∂Qn
        = ∫ ξ, ((νn.real Set.univ - μn.real Set.univ) +
            ((∫⁻ x, hp x ∂(ξ.restrict S)).toReal - (∫⁻ x, hm x ∂(ξ.restrict S)).toReal)) ∂Qn :=
          integral_congr_ae hlog_g_ae
      _ = (νn.real Set.univ - μn.real Set.univ) +
            (∫ ξ, (∫⁻ x, hp x ∂(ξ.restrict S)).toReal ∂Qn -
              ∫ ξ, (∫⁻ x, hm x ∂(ξ.restrict S)).toReal ∂Qn) := by
          rw [integral_add (integrable_const _) hsub_int, integral_const,
            probReal_univ, one_smul, integral_sub hint_pQ hint_mQ]
      _ = (νn.real Set.univ - μn.real Set.univ) +
            (∫ x, (hp x).toReal ∂μn - ∫ x, (hm x).toReal ∂μn) := by rw [hp_int_eq, hm_int_eq]
      _ = (νn.real Set.univ - μn.real Set.univ) + ∫ x, ((hp x).toReal - (hm x).toReal) ∂μn := by
          rw [integral_sub hint_pμ hint_mμ]
      _ = ∫ x, llr μn νn x ∂μn + νn.real Set.univ - μn.real Set.univ := by
          rw [integral_congr_ae hpm_llr]; ring
      _ = (klDiv μn νn).toReal := by
          rw [klDiv_of_ac_of_integrable hμn_ac hllr_int,
            ENNReal.toReal_ofReal (integral_llr_add_sub_measure_univ_nonneg hμn_ac hllr_int)]
      _ = (klDiv Pn Rn).toReal := by rw [hkl_PR_eq, infoDiv_eq_klDiv]
  rw [infoDiv_eq_klDiv Qn Rn, infoDiv_eq_klDiv Qn Pn, infoDiv_eq_klDiv Pn Rn]
  exact klDiv_split_of_withDensity hg_meas hPR_wd hg_pos hlog_int hkl_PR_fin hlog_val

/-- **Lemma 12:** For any point process `(P, κ)` with `s`-finite expectation measure `μ` and any
`s`-finite measure `ν`,
`infoDiv (P.map κ) (sfinitePoissonLaw ν) =`
`infoDiv (P.map κ) (sfinitePoissonLaw μ) + infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν)`. -/
theorem lem12_infoDiv_pointProcess_poisson {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {κ : Ω → Measure α} {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (hP : IsPointProcess P κ) (hμ : expectationMeasure P κ = μ) :
    infoDiv (P.map κ) (sfinitePoissonLaw ν) =
      infoDiv (P.map κ) (sfinitePoissonLaw μ) +
        infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) := by
  classical
  obtain ⟨_, hκm, _⟩ := (isPointProcess_def _ _).mp hP
  let Q := P.map κ
  let Poμ := sfinitePoissonLaw μ
  let Poν := sfinitePoissonLaw ν
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hκm).mpr inferInstance
  by_cases hfin : infoDiv μ ν ≠ ⊤
  · obtain ⟨B, hBm, hσμ, hσν, hBc, ρ, hρ, hwd, -⟩ := prop_decomp hfin
    let S : ℕ → Set α := fun n ↦
      (spanningSets (μ.restrict B) n ∩ spanningSets (ν.restrict B) n) ∩ B
    let T : ℕ → Set α := fun n ↦ S n ∪ Bᶜ
    let Φ : ℕ → Measure α → Measure α := fun n ξ ↦ ξ.restrict (T n)
    have hSm : ∀ n, MeasurableSet (S n) := fun n ↦
      ((measurableSet_spanningSets _ n).inter (measurableSet_spanningSets _ n)).inter hBm
    have hTm : ∀ n, MeasurableSet (T n) := fun n ↦ (hSm n).union hBm.compl
    have hS_mono : Monotone S := fun _ _ hnm ↦
      Set.inter_subset_inter (Set.inter_subset_inter (monotone_spanningSets _ hnm)
        (monotone_spanningSets _ hnm)) le_rfl
    have hT_mono : Monotone T := fun _ _ hnm ↦ Set.union_subset_union_left _ (hS_mono hnm)
    have hT_cov : ⋃ n, T n = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, T, S]
      by_cases hxB : x ∈ B
      · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets (μ.restrict B)).symm ▸
          Set.mem_univ x)
        obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets (ν.restrict B)).symm ▸
          Set.mem_univ x)
        exact ⟨max n₁ n₂, Or.inl ⟨⟨monotone_spanningSets _ (le_max_left n₁ n₂) hn₁,
          monotone_spanningSets _ (le_max_right n₁ n₂) hn₂⟩, hxB⟩⟩
      · exact ⟨0, Or.inr hxB⟩
    have hΦm : ∀ n, Measurable (Φ n) := fun n ↦ Measure.measurable_measure.mpr fun s hs ↦ by
      simpa [Φ, Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter (hTm n))
    have hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n := fun n m hnm ↦ by
      funext ξ; rw [Function.comp_apply]; dsimp only [Φ]
      rw [Measure.restrict_restrict (hTm n), Set.inter_eq_left.mpr (hT_mono hnm)]
    have hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) inferInstance =
        (inferInstance : MeasurableSpace (Measure α)) := by
      refine le_antisymm (iSup_le fun n ↦ (hΦm n).comap_le) ?_
      change @Measurable (Measure α) (Measure α)
        (⨆ n, MeasurableSpace.comap (Φ n) inferInstance) inferInstance id
      refine (@Measure.measurable_measure (Measure α) α
        (⨆ n, MeasurableSpace.comap (Φ n) inferInstance) _ id).mpr fun s hs ↦ ?_
      have hfun : (fun ξ : Measure α ↦ ξ s) = fun ξ ↦ ⨆ n : ℕ, (Φ n ξ) s := by
        ext ξ
        have ht : Tendsto (fun n ↦ ξ (s ∩ T n)) atTop (𝓝 (ξ s)) := by
          have := tendsto_measure_iUnion_atTop (μ := ξ) (s := fun n ↦ s ∩ T n)
            fun _ _ h ↦ Set.inter_subset_inter_right _ (hT_mono h)
          rwa [← Set.inter_iUnion, hT_cov, Set.inter_univ] at this
        have hsup : Tendsto (fun n ↦ ξ (s ∩ T n)) atTop (𝓝 (⨆ n, ξ (s ∩ T n))) :=
          tendsto_atTop_iSup fun _ _ h ↦ measure_mono (Set.inter_subset_inter_right _ (hT_mono h))
        simpa [Φ, Measure.restrict_apply hs] using tendsto_nhds_unique ht hsup
      change @Measurable (Measure α) ℝ≥0∞
        (⨆ n, MeasurableSpace.comap (Φ n) inferInstance) _ (fun ξ ↦ ξ s)
      rw [hfun]
      refine Measurable.iSup (mδ := ⨆ n, MeasurableSpace.comap (Φ n) inferInstance) fun n ↦ ?_
      have hm1 : @Measurable (Measure α) ℝ≥0∞
          (MeasurableSpace.comap (Φ n) inferInstance) _ (fun ξ ↦ (Φ n ξ) s) :=
        (Measure.measurable_coe hs).comp (measurable_iff_comap_le.mpr le_rfl)
      exact hm1.mono (le_iSup (fun m ↦ MeasurableSpace.comap (Φ m) inferInstance) n) le_rfl
    have hQjoin : Q.join = μ := (join_map_eq_expectationMeasure hκm).trans hμ
    have hμS : ∀ n, μ (S n) < ⊤ := fun n ↦ by
      have : μ (S n) = (μ.restrict B) (S n) := by
        rw [Measure.restrict_apply (hSm n), Set.inter_eq_left.mpr Set.inter_subset_right]
      rw [this]
      exact (measure_mono Set.inter_subset_left).trans_lt
        ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top _ n))
    have hνS : ∀ n, ν (S n) < ⊤ := fun n ↦ by
      have : ν (S n) = (ν.restrict B) (S n) := by
        rw [Measure.restrict_apply (hSm n), Set.inter_eq_left.mpr Set.inter_subset_right]
      rw [this]
      exact (measure_mono Set.inter_subset_left).trans_lt
        ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n))
    have hslice : ∀ n, infoDiv (Q.map (Φ n)) (Poν.map (Φ n)) =
        infoDiv (Q.map (Φ n)) (Poμ.map (Φ n)) +
          infoDiv (Poμ.map (Φ n)) (Poν.map (Φ n)) := fun n ↦
      lem12_finite_slice hQjoin hBm (hSm n) Set.inter_subset_right hBc hρ hwd (hμS n) (hνS n) hfin
    have hmono1 : Monotone fun n ↦ infoDiv (Q.map (Φ n)) (Poμ.map (Φ n)) := fun n m hnm ↦ by
      dsimp only
      rw [← hΦ_comp hnm, ← Measure.map_map (hΦm n) (hΦm m),
        ← Measure.map_map (hΦm n) (hΦm m)]
      exact infoDiv_map_le _ _ (hΦm n)
    have hmono2 : Monotone fun n ↦ infoDiv (Poμ.map (Φ n)) (Poν.map (Φ n)) := fun n m hnm ↦ by
      dsimp only
      rw [← hΦ_comp hnm, ← Measure.map_map (hΦm n) (hΦm m),
        ← Measure.map_map (hΦm n) (hΦm m)]
      exact infoDiv_map_le _ _ (hΦm n)
    have hsup_add : (⨆ n, (infoDiv (Q.map (Φ n)) (Poμ.map (Φ n)) +
        infoDiv (Poμ.map (Φ n)) (Poν.map (Φ n)))) =
        (⨆ n, infoDiv (Q.map (Φ n)) (Poμ.map (Φ n))) +
          ⨆ n, infoDiv (Poμ.map (Φ n)) (Poν.map (Φ n)) := by
      refine le_antisymm
        (iSup_le fun n ↦ add_le_add
          (le_iSup (fun m ↦ infoDiv (Q.map (Φ m)) (Poμ.map (Φ m))) n)
          (le_iSup (fun m ↦ infoDiv (Poμ.map (Φ m)) (Poν.map (Φ m))) n)) ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun n₁ ↦ ?_
      rw [ENNReal.add_iSup]; refine iSup_le fun n₂ ↦ ?_
      exact (add_le_add (hmono1 (le_max_left n₁ n₂)) (hmono2 (le_max_right n₁ n₂))).trans
        (le_iSup (fun n ↦ infoDiv (Q.map (Φ n)) (Poμ.map (Φ n)) +
          infoDiv (Poμ.map (Φ n)) (Poν.map (Φ n))) (max n₁ n₂))
    rw [infoDiv_eq_iSup_map_of_iSup_comap Q Poν hΦm hΦ_comp hΦ_gen,
      infoDiv_eq_iSup_map_of_iSup_comap Q Poμ hΦm hΦ_comp hΦ_gen,
      infoDiv_eq_iSup_map_of_iSup_comap Poμ Poν hΦm hΦ_comp hΦ_gen,
      ← hsup_add]
    exact iSup_congr hslice
  · push Not at hfin
    have htop1 : infoDiv Q Poν = ⊤ :=
      top_le_iff.mp (hfin ▸ hμ ▸ infoDiv_le_infoDiv_pointProcess_poisson hP)
    rw [htop1, thm11_infoDiv_sfinitePoissonLaw μ ν, hfin, add_top]

/-- **Lemma 12 (arbitrary Poisson random measures):**
`infoDiv (P₁.map κ) (P₃.map N₃) =`
`infoDiv (P₁.map κ) (P₂.map N₂) + infoDiv (P₂.map N₂) (P₃.map N₃)`. -/
theorem lem12_infoDiv_isPoissonRandomMeasure {Ω₁ Ω₂ Ω₃ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {κ : Ω₁ → Measure α}
    {P₂ : Measure Ω₂} {N₂ : Ω₂ → Measure α}
    {P₃ : Measure Ω₃} {N₃ : Ω₃ → Measure α}
    {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (hP : IsPointProcess P₁ κ) (hμ : expectationMeasure P₁ κ = μ)
    (hPoμ : IsPoissonRandomMeasure P₂ N₂ μ) (hPoν : IsPoissonRandomMeasure P₃ N₃ ν) :
    infoDiv (P₁.map κ) (P₃.map N₃) =
      infoDiv (P₁.map κ) (P₂.map N₂) + infoDiv (P₂.map N₂) (P₃.map N₃) := by
  rw [isPoissonRandomMeasure_map_eq_sfinitePoissonLaw hPoμ,
    isPoissonRandomMeasure_map_eq_sfinitePoissonLaw hPoν]
  exact lem12_infoDiv_pointProcess_poisson hP hμ

end Lemma12

/-! ### 4. Proposition 13, Theorem 14, and non-vacuity witness -/

section Prop13AndThm14

/-- **Proposition 13:** For any set `C` of measures and any `s`-finite measure `ν`,
`setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν) = setInfoDiv C ν`. -/
theorem prop13_setInfoDiv_pointProcessLaws {α : Type u} [MeasurableSpace α]
    (C : Set (Measure α)) (ν : Measure α) [SFinite ν] :
    setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν) = setInfoDiv C ν := by
  refine le_antisymm ?_ ?_
  · rw [le_setInfoDiv_iff]; intro μ hμ
    by_cases hfin : infoDiv μ ν ≠ ⊤
    · obtain ⟨B, hBm, _, _, hBc, -⟩ := prop_decomp hfin
      have : SFinite (μ.restrict Bᶜ) := by rw [hBc]; infer_instance
      have : SFinite μ := by rw [← Measure.restrict_add_restrict_compl hBm (μ := μ)]; infer_instance
      calc setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν)
          ≤ infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) :=
            setInfoDiv_le_of_mem (sfinitePoissonLaw_mem_pointProcessLaws hμ)
        _ = infoDiv μ ν := thm11_infoDiv_sfinitePoissonLaw μ ν
    · push Not at hfin; rw [hfin]; exact le_top
  · rw [le_setInfoDiv_iff]; intro Q hQ; obtain ⟨_, _, P, κ, hP, hmem, rfl⟩ := hQ
    exact (setInfoDiv_le_of_mem hmem).trans (infoDiv_le_infoDiv_pointProcess_poisson hP)

/-- **Theorem 14:** If `νstar` is an information projection of `ν` on `C` (and both are
`s`-finite), then `sfinitePoissonLaw νstar` is an information projection of `sfinitePoissonLaw ν` on
`pointProcessLaws C`. -/
theorem thm14_infoProjection_poisson {α : Type u} [MeasurableSpace α]
    {C : Set (Measure α)} {ν νstar : Measure α} [SFinite ν] [SFinite νstar]
    (hproj : IsInfoProjection C ν νstar) :
    IsInfoProjection (pointProcessLaws C) (sfinitePoissonLaw ν) (sfinitePoissonLaw νstar) := by
  intro Q hQ
  obtain ⟨_, _, P, κ, hP, hmem, rfl⟩ := hQ
  let μ := expectationMeasure P κ
  by_cases hfin : infoDiv μ ν ≠ ⊤
  · obtain ⟨B, hBm, _, _, hBc, -⟩ := prop_decomp hfin
    have : SFinite (μ.restrict Bᶜ) := by rw [hBc]; infer_instance
    have : SFinite μ := by rw [← Measure.restrict_add_restrict_compl hBm (μ := μ)]; infer_instance
    calc infoDiv (P.map κ) (sfinitePoissonLaw νstar) +
          setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν)
        = (infoDiv (P.map κ) (sfinitePoissonLaw μ) +
            infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw νstar)) + setInfoDiv C ν := by
          rw [lem12_infoDiv_pointProcess_poisson hP rfl, prop13_setInfoDiv_pointProcessLaws]
      _ = infoDiv (P.map κ) (sfinitePoissonLaw μ) + (infoDiv μ νstar + setInfoDiv C ν) := by
          rw [thm11_infoDiv_sfinitePoissonLaw μ νstar, add_assoc]
      _ ≤ infoDiv (P.map κ) (sfinitePoissonLaw μ) + infoDiv μ ν :=
          add_le_add le_rfl (hproj μ hmem)
      _ = infoDiv (P.map κ) (sfinitePoissonLaw ν) := by
          rw [← thm11_infoDiv_sfinitePoissonLaw μ ν, ← lem12_infoDiv_pointProcess_poisson hP rfl]
  · push Not at hfin
    have htop : infoDiv (P.map κ) (sfinitePoissonLaw ν) = ⊤ :=
      top_le_iff.mp (hfin ▸ infoDiv_le_infoDiv_pointProcess_poisson hP)
    rw [htop]; exact le_top

end Prop13AndThm14

section NonVacuity

/-- Concrete non-vacuity witness on `Bool`: there exist a convex set `C`, distinct `ν ≠ νstar`,
and a strictly positive divergence `0 < setInfoDiv C ν` such that `νstar` is an information
projection of `ν` on `C` and `sfinitePoissonLaw νstar` is a distinct information projection of
`sfinitePoissonLaw ν` on `pointProcessLaws C`. -/
theorem exists_nontrivial_infoProjection_poisson :
    ∃ (C : Set (Measure Bool)) (ν νstar : Measure Bool),
      Convex ℝ≥0 C ∧ ν ≠ νstar ∧ 0 < setInfoDiv C ν ∧
      IsInfoProjection C ν νstar ∧
      sfinitePoissonLaw ν ≠ sfinitePoissonLaw νstar ∧
      0 < setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν) ∧
      IsInfoProjection (pointProcessLaws C) (sfinitePoissonLaw ν) (sfinitePoissonLaw νstar) := by
  let C : Set (Measure Bool) := {μ | 2 ≤ μ {true}}
  let ν : Measure Bool := Measure.dirac false + Measure.dirac true
  let νstar : Measure Bool := Measure.dirac false + (2 : ℝ≥0∞) • Measure.dirac true
  have hC_conv : Convex ℝ≥0 C := convex_iff_add_mem.mpr fun μ₁ hμ₁ μ₂ hμ₂ a b _ _ hab ↦ by
    simp only [C, Set.mem_ofPred_eq, add_apply, Measure.coe_nnreal_smul_apply] at hμ₁ hμ₂ ⊢
    calc (2 : ℝ≥0∞) = ((a + b : ℝ≥0) : ℝ≥0∞) * 2 := by rw [hab, ENNReal.coe_one, one_mul]
      _ = (a : ℝ≥0∞) * 2 + (b : ℝ≥0∞) * 2 := by rw [ENNReal.coe_add, add_mul]
      _ ≤ (a : ℝ≥0∞) * μ₁ {true} + (b : ℝ≥0∞) * μ₂ {true} := by gcongr
  have hν_true : ν {true} = 1 := by simp [ν]
  have hν_false : ν {false} = 1 := by simp [ν]
  have hνstar_true : νstar {true} = 2 := by simp [νstar]
  have hνstar_false : νstar {false} = 1 := by simp [νstar]
  have hne : ν ≠ νstar := fun h ↦ by
    have h1 := congrArg (fun m : Measure Bool ↦ m {true}) h
    rw [hν_true, hνstar_true] at h1; norm_num at h1
  have hPo_ne : sfinitePoissonLaw ν ≠ sfinitePoissonLaw νstar := fun h ↦ hne <| by
    simpa [join_sfinitePoissonLaw] using congrArg Measure.join h
  have hdiv_bool : ∀ (μ ρ : Measure Bool), infoDiv μ ρ =
      pointKL (μ {false}) (ρ {false}) + pointKL (μ {true}) (ρ {true}) := fun μ ρ ↦ by
    rw [infoDiv_eq_discreteInfoDiv, discreteInfoDiv_def, tsum_fintype, Fintype.sum_bool, add_comm]
  have hpk_le : ∀ r : ℝ≥0∞, 2 ≤ r → pointKL r 2 + pointKL 2 1 ≤ pointKL r 1 := fun r hr ↦ by
    by_cases hrt : r = ⊤
    · subst hrt; simp [pointKL_top_left]
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos (by rintro rfl; simp at hr) hrt
      have h2le : (2 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
      have h1 : pointKL r 2 = ENNReal.ofReal (2 * klFun (r.toReal / 2)) := by
        rw [pointKL_of_finite (by norm_num) (by norm_num) hrt]; simp
      have h2 : pointKL 2 1 = ENNReal.ofReal (1 * klFun 2) := by
        rw [pointKL_of_finite one_ne_zero ENNReal.one_ne_top (by norm_num)]; simp
      have h3 : pointKL r 1 = ENNReal.ofReal (1 * klFun r.toReal) := by
        rw [pointKL_of_finite one_ne_zero ENNReal.one_ne_top hrt]; simp
      rw [h1, h2, h3, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (klFun_nonneg (by positivity)))
        (mul_nonneg zero_le_one (klFun_nonneg (by norm_num)))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [one_mul, klFun_apply]
      rw [Real.log_div hrpos.ne' (by norm_num)]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
  have hset_eq : setInfoDiv C ν = pointKL 2 1 := by
    refine le_antisymm ?_ ?_
    · have hmem : νstar ∈ C := by simp [C, hνstar_true]
      calc setInfoDiv C ν ≤ infoDiv νstar ν := setInfoDiv_le_of_mem hmem
        _ = pointKL 2 1 := by simp [hdiv_bool, hνstar_false, hν_false, hνstar_true, hν_true]
    · rw [le_setInfoDiv_iff]; intro μ hμ; rw [hdiv_bool, hν_false, hν_true]
      exact ((hpk_le (μ {true}) hμ).trans' le_add_self).trans le_add_self
  have hpos_set : 0 < setInfoDiv C ν := by
    rw [hset_eq, pointKL_of_finite one_ne_zero ENNReal.one_ne_top (by norm_num)]
    simp only [ENNReal.toReal_one, one_mul, ENNReal.toReal_ofNat, div_one, ENNReal.ofReal_pos,
      klFun_apply]
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0); linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg, ← one_div]
      exact (one_div_lt_one_div_of_lt (by norm_num) hhalf).trans_eq (by norm_num)
    have hexp1 : Real.exp 1 < 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog4 : 1 < 2 * Real.log 2 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp1
        _ = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hproj : IsInfoProjection C ν νstar := fun μ hμ ↦ by
    rw [hset_eq, hdiv_bool μ νstar, hdiv_bool μ ν, hνstar_false, hνstar_true, hν_false, hν_true,
      add_assoc]
    exact add_le_add le_rfl (hpk_le (μ {true}) hμ)
  have hproj_po : IsInfoProjection (pointProcessLaws C) (sfinitePoissonLaw ν)
      (sfinitePoissonLaw νstar) := thm14_infoProjection_poisson hproj
  have hpos_po : 0 < setInfoDiv (pointProcessLaws C) (sfinitePoissonLaw ν) :=
    (prop13_setInfoDiv_pointProcessLaws C ν).symm ▸ hpos_set
  exact ⟨C, ν, νstar, hC_conv, hne, hpos_set, hproj, hPo_ne, hpos_po, hproj_po⟩

end NonVacuity

end Papers.arxiv_2501_17554
