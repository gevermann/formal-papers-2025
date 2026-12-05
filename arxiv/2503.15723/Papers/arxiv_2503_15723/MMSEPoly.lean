module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.Nishimori
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.BooleanFunction.ParkPham
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# MMSE Polynomiality, Monotonicity, and Formula Erratum (`arxiv-2503.15723`)

Formalizes Lemma `lem:MMSE_poly` (`real_appendix_iz.tex:23-34`) for both the planted subgraph
and planted subset models:

1. **Data-processing monotonicity in `p`**: union coupling of `bernoulliFinsetMeasure` and
   `SimpleGraph.binomialRandom` proves `Monotone (plantedSubsetMMSE X k π)` and
   `Monotone (plantedSubgraphMMSE n H)` (via `ProbabilityTheory.integral_norm_sub_condExp_sq_le`
   and product-measure integration) without axiomatizing external references.
2. **Polynomiality and continuity**: explicit finite-sum expansion of `nishimori_plantedSubgraph`
   gives a polynomial `P : Polynomial ℝ` such that `plantedSubgraphMMSE n H p = P.eval (p : ℝ)` for
   all `p : unitInterval`, together with continuity on `unitInterval` and `plantedSubgraphMMSE n H 0
   = 0` when `0 < H.edgeSet.ncard`.
3. **Confirmed erratum (`eq:MMSE_formula`, `real_appendix_iz.tex:30`)**: `paperEqMMSEFormulaRHS`
   omits the `1 / Z_G` posterior normalizer inside the expectation and consequently disagrees with
   `plantedSubgraphMMSE` already on `Fin 3` (`K₂` at `p = 1/2`: `0 < 5/12`) and even violates
   nonnegativity on `Fin 4` (`K₃` at `p = 1/2`: `-1/4 < 0 ≤ MMSE`), alongside the exact repaired
   posterior-sum identity `plantedSubgraphMMSE_eq_posterior_sum`.

## Main declarations

- `Papers.«arxiv-2503.15723».plantedSubsetMMSE_mono`
- `Papers.«arxiv-2503.15723».plantedSubgraphMMSE_mono`, `plantedSubgraphMMSE_monotoneOn`
- `Papers.«arxiv-2503.15723».plantedSubgraphMMSE_eq_poly`, `continuous_plantedSubgraphMMSE`,
  `plantedSubgraphMMSE_zero_prob`
- `Papers.«arxiv-2503.15723».plantedSubgraphMMSE_eq_posterior_sum`
- `Papers.«arxiv-2503.15723».paperEqMMSEFormulaRHS`
- `Papers.«arxiv-2503.15723».paperEqMMSEFormulaRHS_k2_fin3_lt`,
  `paperEqMMSEFormulaRHS_k3_fin4_neg`

## Source correspondence

- `real_appendix_iz.tex:23-34` (`lem:MMSE_poly`, `eq:MMSE_formula`).
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Polynomial

/-! ### 1. Union Coupling & Data-Processing Monotonicity of MMSE -/

lemma unionProb_mem_unitInterval {p r : unitInterval} :
    (p : ℝ) + r - p * r ∈ Set.Icc (0 : ℝ) 1 := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_unionProb_complement {p₁ p₂ : unitInterval} (h : p₁ ≤ p₂) :
    ∃ r : unitInterval, (p₁ : ℝ) + r - p₁ * r = p₂ := by
  by_cases h1 : (p₁ : ℝ) = 1
  · refine ⟨0, ?_⟩
    have h2 : (p₂ : ℝ) = 1 := le_antisymm p₂.2.2 (h1 ▸ h)
    simp [h1, h2]
  · have hlt : (p₁ : ℝ) < 1 := lt_of_le_of_ne p₁.2.2 h1
    have hden : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr hlt
    have hr0 : 0 ≤ ((p₂ : ℝ) - p₁) / (1 - p₁) := div_nonneg (sub_nonneg.mpr h) hden.le
    have hr1 : ((p₂ : ℝ) - p₁) / (1 - p₁) ≤ 1 := (div_le_one hden).mpr (by linarith [p₂.2.2])
    refine ⟨⟨((p₂ : ℝ) - p₁) / (1 - p₁), hr0, hr1⟩, ?_⟩
    have hne : 1 - (p₁ : ℝ) ≠ 0 := hden.ne'
    field_simp [hne]
    ring

lemma map_union_bernoulliFinsetMeasure (X : Type*) [Fintype X] [DecidableEq X]
    (p r : unitInterval) :
    ((bernoulliFinsetMeasure X p).prod (bernoulliFinsetMeasure X r)).map (fun ω ↦ ω.1 ∪ ω.2) =
      bernoulliFinsetMeasure X ⟨(p : ℝ) + r - p * r, unionProb_mem_unitInterval⟩ := by
  let _ : MeasurableSingletonClass (Finset X) := ⟨measurableSet_singleton_finset⟩
  ext S _
  have hfin : S.Finite := Set.toFinite S
  rw [← hfin.coe_toFinset]
  have hsum : ∀ (μ : Measure (Finset X)) (s : Finset (Finset X)),
      μ (s : Set (Finset X)) = ∑ C ∈ s, μ {C} := by
    intro μ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert C s hC ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measure_union (Set.disjoint_singleton_left.mpr hC) s.measurableSet,
        Finset.sum_insert hC, ih]
  rw [hsum _ hfin.toFinset, hsum _ hfin.toFinset]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite_finset_prod _) (measurableSet_singleton_finset C)]
  have hpre : ((fun ω : Finset X × Finset X ↦ ω.1 ∪ ω.2) ⁻¹' {C}) =
      ((Finset.univ.filter (fun ω : Finset X × Finset X ↦ ω.1 ∪ ω.2 = C) :
        Finset (Finset X × Finset X)) : Set (Finset X × Finset X)) := by
    ext ω; simp
  have hpt : ∀ (ω : Finset X × Finset X),
      ((bernoulliFinsetMeasure X p).prod (bernoulliFinsetMeasure X r)) {ω} =
        ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) ω.1 *
          BooleanFunction.pBiasedWeight (r : ℝ) ω.2) := fun ω ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, bernoulliFinsetMeasure_singleton,
      bernoulliFinsetMeasure_singleton,
      ENNReal.ofReal_mul (BooleanFunction.pBiasedWeight_nonneg p.2 ω.1)]
  rw [hpre]
  let F : Finset (Finset X × Finset X) :=
    Finset.univ.filter (fun ω : Finset X × Finset X ↦ ω.1 ∪ ω.2 = C)
  have hpair : ((bernoulliFinsetMeasure X p).prod (bernoulliFinsetMeasure X r)) (F : Set _) =
      ∑ ω ∈ F, ((bernoulliFinsetMeasure X p).prod (bernoulliFinsetMeasure X r)) {ω} := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert ω s hω ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measure_union (Set.disjoint_singleton_left.mpr hω) MeasurableSet.of_discrete,
        Finset.sum_insert hω, ih]
  rw [hpair]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ mul_nonneg
    (BooleanFunction.pBiasedWeight_nonneg p.2 ω.1)
    (BooleanFunction.pBiasedWeight_nonneg r.2 ω.2)), bernoulliFinsetMeasure_singleton]
  congr 1
  have hcoupl :=
    BooleanFunction.pBiasedMeasure_union_coupling (p : ℝ) (r : ℝ) ({C} : Set (Finset X))
  rw [BooleanFunction.pBiasedMeasure_singleton] at hcoupl
  rw [hcoupl]
  have hr_eq : ∀ W : Finset X,
      BooleanFunction.pBiasedMeasure (r : ℝ) {A : Finset X | W ∪ A ∈ ({C} : Set (Finset X))} =
        ∑ A : Finset X, if W ∪ A = C then BooleanFunction.pBiasedWeight (r : ℝ) A else 0 :=
    fun W ↦ by simp [BooleanFunction.pBiasedMeasure_def]
  simp_rw [hr_eq, Finset.mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type', Finset.sum_filter]

lemma map_sup_binomialRandom (V : Type*) [Finite V] (p r : unitInterval) :
    ((G(V, p)).prod (G(V, r))).map (fun ω ↦ ω.1 ⊔ ω.2) =
      G(V, ⟨(p : ℝ) + r - p * r, unionProb_mem_unitInterval⟩) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e := graphEdgeEquiv V
  let q : unitInterval := ⟨(p : ℝ) + r - p * r, unionProb_mem_unitInterval⟩
  have hinj : Function.Injective e := e.injective
  have heq_map : (((G(V, p)).prod (G(V, r))).map (fun ω ↦ ω.1 ⊔ ω.2)).map e = (G(V, q)).map e := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      map_graphEdgeEquiv_binomialRandom]
    have hcomp : (⇑e ∘ fun ω : SimpleGraph V × SimpleGraph V ↦ ω.1 ⊔ ω.2) =
        (fun E : Finset (BooleanFunction.GraphEdge V) × Finset (BooleanFunction.GraphEdge V) ↦
          E.1 ∪ E.2) ∘ (Prod.map e e) := by
      ext ⟨G₁, G₂⟩ x
      simp [e, graphEdgeEquiv_apply]
    have hmap_prod : ((G(V, p)).prod (G(V, r))).map (Prod.map e e) =
        (bernoulliFinsetMeasure (BooleanFunction.GraphEdge V) p).prod
          (bernoulliFinsetMeasure (BooleanFunction.GraphEdge V) r) := by
      rw [← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
        map_graphEdgeEquiv_binomialRandom, map_graphEdgeEquiv_binomialRandom]
    rw [hcomp, ← Measure.map_map (measurable_of_finite_finset_prod _) (measurable_of_countable _),
      hmap_prod, map_union_bernoulliFinsetMeasure]
  ext S _
  have hpre : (fun x ↦ e x) ⁻¹' (e '' S) = S := Set.preimage_image_eq S hinj
  have h1 := congrArg (fun μ : Measure (Finset (BooleanFunction.GraphEdge V)) ↦ μ (e '' S)) heq_map
  rwa [Measure.map_apply (measurable_of_countable _) (measurableSet_of_finite_finset _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_of_finite_finset _),
    hpre] at h1

private lemma condExp_comap_snd_eq_fst {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (α × β)) (g : α × β → E) (a₀ : α) (ω : α × β) :
    μ[g | MeasurableSpace.comap Prod.snd inferInstance] (a₀, ω.2) =
      μ[g | MeasurableSpace.comap Prod.snd inferInstance] ω := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (μ[g | MeasurableSpace.comap Prod.snd inferInstance]) := stronglyMeasurable_condExp
  have happ : ∀ j : ℕ, hsm.approx j (a₀, ω.2) = hsm.approx j ω := fun j ↦ by
    obtain ⟨t, _, ht⟩ := @MeasureTheory.SimpleFunc.measurableSet_fiber (α × β) E
      (MeasurableSpace.comap Prod.snd inferInstance) (hsm.approx j) (hsm.approx j ω)
    have hmem : (a₀, ω.2) ∈ Prod.snd ⁻¹' t := by
      change ω ∈ Prod.snd ⁻¹' t
      rw [ht]
      rfl
    rw [ht] at hmem
    exact hmem
  have ht1 : Filter.Tendsto (fun j ↦ hsm.approx j ω) Filter.atTop
      (nhds (μ[g | MeasurableSpace.comap Prod.snd inferInstance] (a₀, ω.2))) := by
    simp only [← happ]
    exact hsm.tendsto_approx (a₀, ω.2)
  exact tendsto_nhds_unique ht1 (hsm.tendsto_approx ω)

theorem plantedSubsetMMSE_mono (X : Type*) [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] :
    Monotone (plantedSubsetMMSE X k π) := by
  classical
  intro p₁ p₂ hp
  obtain ⟨r, hr⟩ := exists_unionProb_complement hp
  let q : unitInterval := ⟨(p₁ : ℝ) + r - p₁ * r, unionProb_mem_unitInterval⟩
  have hq : q = p₂ := Subtype.ext hr
  rw [← hq]
  set μ₀ := plantedSubsetJoint X π p₁
  set ν := bernoulliFinsetMeasure X r
  set μ₂ := plantedSubsetJoint X π q
  let φ : (Finset X × Finset X) × Finset X → Finset X × Finset X := fun ω ↦ (ω.1.1, ω.1.2 ∪ ω.2)
  have hpush : (μ₀.prod ν).map φ = μ₂ := by
    dsimp only [μ₀, μ₂, ν]
    rw [plantedSubsetJoint_def, plantedSubsetJoint_def]
    have hm1 : Measurable (fun ω : Finset X × Finset X ↦ (ω.1, ω.1 ∪ ω.2)) :=
      measurable_of_finite_finset_prod _
    have hm2 : Measurable (fun ω : Finset X × Finset X ↦ ω.1 ∪ ω.2) :=
      measurable_of_finite_finset_prod _
    have hprod : ((π.prod (bernoulliFinsetMeasure X p₁)).map
        (fun ω ↦ (ω.1, ω.1 ∪ ω.2))).prod (bernoulliFinsetMeasure X r) =
        (π.prod ((bernoulliFinsetMeasure X p₁).prod (bernoulliFinsetMeasure X r))).map
          (fun ω : Finset X × (Finset X × Finset X) ↦ ((ω.1, ω.1 ∪ ω.2.1), ω.2.2)) := by
      calc
        ((π.prod (bernoulliFinsetMeasure X p₁)).map
            (fun ω ↦ (ω.1, ω.1 ∪ ω.2))).prod (bernoulliFinsetMeasure X r)
            = ((π.prod (bernoulliFinsetMeasure X p₁)).map
                (fun ω ↦ (ω.1, ω.1 ∪ ω.2))).prod (Measure.map id (bernoulliFinsetMeasure X r)) := by
              rw [Measure.map_id]
        _ = (((π.prod (bernoulliFinsetMeasure X p₁)).prod (bernoulliFinsetMeasure X r))).map
              (Prod.map (fun ω ↦ (ω.1, ω.1 ∪ ω.2)) id) :=
              Measure.map_prod_map _ _ hm1 measurable_id
        _ = ((π.prod ((bernoulliFinsetMeasure X p₁).prod (bernoulliFinsetMeasure X r))).map
              (MeasurableEquiv.prodAssoc.symm)).map
              (Prod.map (fun ω ↦ (ω.1, ω.1 ∪ ω.2)) id) := by
              rw [(MeasureTheory.measurePreserving_prodAssoc π
                (bernoulliFinsetMeasure X p₁) (bernoulliFinsetMeasure X r)).symm.map_eq]
        _ = (π.prod ((bernoulliFinsetMeasure X p₁).prod (bernoulliFinsetMeasure X r))).map
              (fun ω : Finset X × (Finset X × Finset X) ↦ ((ω.1, ω.1 ∪ ω.2.1), ω.2.2)) := by
              rw [Measure.map_map (measurable_of_countable _)
                (MeasurableEquiv.prodAssoc.symm.measurable)]
              rfl
    rw [hprod, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hcomp :
        φ ∘ (fun ω : Finset X × Finset X × Finset X ↦ ((ω.1, ω.1 ∪ ω.2.1), ω.2.2)) =
          (fun ω : Finset X × Finset X ↦ (ω.1, ω.1 ∪ ω.2)) ∘
            (Prod.map id (fun p : Finset X × Finset X ↦ p.1 ∪ p.2)) := by
      funext ⟨A, B, C⟩
      exact Prod.ext rfl (by simp [φ, Finset.union_assoc])
    rw [hcomp, ← Measure.map_map hm1 (measurable_of_countable _),
      ← Measure.map_prod_map π _ measurable_id hm2, Measure.map_id,
      map_union_bernoulliFinsetMeasure]
  let f : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X)) := fun Y ↦
    μ₂[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] (∅, Y)
  have hf_eq : ∀ ω : Finset X × Finset X,
      f ω.2 = μ₂[fun ω' ↦ indicatorVec X ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω := fun ω ↦
    condExp_comap_snd_eq_fst μ₂ (fun ω' ↦ indicatorVec X ω'.1) ∅ ω
  have hmY₀ : Measurable (Prod.snd : Finset X × Finset X → Finset X) :=
    measurable_of_finite_finset_prod _
  have hmem₀ : MemLp (fun ω : Finset X × Finset X ↦ indicatorVec X ω.1) 2 μ₀ := by
    refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (Fintype.card X : ℝ) (ae_of_all μ₀ fun ω ↦ ?_)
    have hsq : ‖indicatorVec X ω.1‖ ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 := by
      rw [norm_sq_indicatorVec]
      exact_mod_cast (Finset.card_le_univ ω.1).trans (Nat.le_self_pow (by decide) _)
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hint_prod : ∫ ω, ‖indicatorVec X ω.1 -
      μ₂[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ₂ =
      ∫ w, ∫ ω₀, ‖indicatorVec X ω₀.1 - f (ω₀.2 ∪ w)‖ ^ 2 ∂μ₀ ∂ν := by
    have hpush_int :
        ∫ ω, ‖indicatorVec X ω.1 - μ₂[fun ω' ↦ indicatorVec X ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂((μ₀.prod ν).map φ) =
        ∫ ω, ‖indicatorVec X ω.1 - μ₂[fun ω' ↦ indicatorVec X ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ₂ := by
      rw [hpush]
    rw [← hpush_int, integral_map (measurable_of_countable _).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
    have hpt : (fun ω : (Finset X × Finset X) × Finset X ↦
        ‖indicatorVec X (φ ω).1 - μ₂[fun ω' ↦ indicatorVec X ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] (φ ω)‖ ^ 2) =
        fun ω ↦ ‖indicatorVec X ω.1.1 - f (ω.1.2 ∪ ω.2)‖ ^ 2 := by
      funext ω
      dsimp only [φ]
      rw [← hf_eq (ω.1.1, ω.1.2 ∪ ω.2)]
    rw [hpt, integral_prod_symm _ Integrable.of_finite]
  have hstep : ∀ w : Finset X,
      ∫ ω₀, ‖indicatorVec X ω₀.1 -
          μ₀[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2
          ∂μ₀ ≤
        ∫ ω₀, ‖indicatorVec X ω₀.1 - f (ω₀.2 ∪ w)‖ ^ 2 ∂μ₀ := by
    intro w
    have hZm : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
        (fun ω₀ : Finset X × Finset X ↦ f (ω₀.2 ∪ w)) μ₀ := by
      have hm_union : Measurable[MeasurableSpace.comap Prod.snd inferInstance]
          (fun ω₀ : Finset X × Finset X ↦ ω₀.2 ∪ w) :=
        (measurable_of_finite_finset (· ∪ w)).comp (measurable_iff_comap_le.mpr le_rfl)
      exact ((StronglyMeasurable.of_discrete (f := f)).comp_measurable
        hm_union).aestronglyMeasurable
    have hZmem : MemLp (fun ω₀ : Finset X × Finset X ↦ f (ω₀.2 ∪ w)) 2 μ₀ := by
      obtain ⟨C, _, hC⟩ := (Finset.univ : Finset (Finset X)).exists_max_image (fun Y ↦ ‖f Y‖)
        ⟨∅, Finset.mem_univ _⟩
      exact MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖f C‖
        (ae_of_all μ₀ fun ω₀ ↦ hC (ω₀.2 ∪ w) (Finset.mem_univ _))
    exact ProbabilityTheory.integral_norm_sub_condExp_sq_le hmY₀.comap_le hmem₀ hZm hZmem
  rw [plantedSubsetMMSE_def, plantedSubsetMMSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hint_prod]
  calc
    ∫ ω₀, ‖indicatorVec X ω₀.1 -
          μ₀[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2
          ∂μ₀
        = ∫ _w, ∫ ω₀, ‖indicatorVec X ω₀.1 -
            μ₀[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2
            ∂μ₀ ∂ν := by
          rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ w, ∫ ω₀, ‖indicatorVec X ω₀.1 - f (ω₀.2 ∪ w)‖ ^ 2 ∂μ₀ ∂ν :=
          integral_mono_of_nonneg (ae_of_all ν fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            Integrable.of_finite (ae_of_all ν hstep)

theorem plantedSubgraphMMSE_mono (n : ℕ) (H : SimpleGraph (Fin n)) :
    Monotone (plantedSubgraphMMSE n H) := by
  classical
  intro p₁ p₂ hp
  obtain ⟨r, hr⟩ := exists_unionProb_complement hp
  let q : unitInterval := ⟨(p₁ : ℝ) + r - p₁ * r, unionProb_mem_unitInterval⟩
  have hq : q = p₂ := Subtype.ext hr
  rw [← hq]
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  set μ₀ := plantedSubgraphJoint n H p₁
  set ν := G(Fin n, r)
  set μ₂ := plantedSubgraphJoint n H q
  let φ : (SimpleGraph (Fin n) × SimpleGraph (Fin n)) × SimpleGraph (Fin n) →
      SimpleGraph (Fin n) × SimpleGraph (Fin n) := fun ω ↦ (ω.1.1, ω.1.2 ⊔ ω.2)
  have hpush : (μ₀.prod ν).map φ = μ₂ := by
    dsimp only [μ₀, μ₂, ν]
    rw [plantedSubgraphJoint_def, plantedSubgraphJoint_def]
    have hm1 : Measurable (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
        (ω.1, ω.1 ⊔ ω.2)) := measurable_of_countable _
    have hm2 : Measurable (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
        ω.1 ⊔ ω.2) := measurable_of_countable _
    have hprod : (((uniformOn (isoCopies H)).prod G(Fin n, p₁)).map
        (fun ω ↦ (ω.1, ω.1 ⊔ ω.2))).prod G(Fin n, r) =
        ((uniformOn (isoCopies H)).prod (G(Fin n, p₁).prod G(Fin n, r))).map
          (fun ω : SimpleGraph (Fin n) × (SimpleGraph (Fin n) × SimpleGraph (Fin n)) ↦
            ((ω.1, ω.1 ⊔ ω.2.1), ω.2.2)) := by
      calc
        (((uniformOn (isoCopies H)).prod G(Fin n, p₁)).map
            (fun ω ↦ (ω.1, ω.1 ⊔ ω.2))).prod G(Fin n, r)
            = (((uniformOn (isoCopies H)).prod G(Fin n, p₁)).map
                (fun ω ↦ (ω.1, ω.1 ⊔ ω.2))).prod (Measure.map id G(Fin n, r)) := by
              rw [Measure.map_id]
        _ = (((uniformOn (isoCopies H)).prod G(Fin n, p₁)).prod G(Fin n, r)).map
              (Prod.map (fun ω ↦ (ω.1, ω.1 ⊔ ω.2)) id) :=
              Measure.map_prod_map _ _ hm1 measurable_id
        _ = (((uniformOn (isoCopies H)).prod (G(Fin n, p₁).prod G(Fin n, r))).map
              (MeasurableEquiv.prodAssoc.symm)).map
              (Prod.map (fun ω ↦ (ω.1, ω.1 ⊔ ω.2)) id) := by
              rw [(MeasureTheory.measurePreserving_prodAssoc (uniformOn (isoCopies H))
                G(Fin n, p₁) G(Fin n, r)).symm.map_eq]
        _ = ((uniformOn (isoCopies H)).prod (G(Fin n, p₁).prod G(Fin n, r))).map
              (fun ω : SimpleGraph (Fin n) × (SimpleGraph (Fin n) × SimpleGraph (Fin n)) ↦
                ((ω.1, ω.1 ⊔ ω.2.1), ω.2.2)) := by
              rw [Measure.map_map (measurable_of_countable _)
                (MeasurableEquiv.prodAssoc.symm.measurable)]
              rfl
    rw [hprod, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hcomp : φ ∘ (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
          ((ω.1, ω.1 ⊔ ω.2.1), ω.2.2)) =
        (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ (ω.1, ω.1 ⊔ ω.2)) ∘
          (Prod.map id (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2)) := by
      funext ⟨A, B, C⟩
      exact Prod.ext rfl (by simp [φ, sup_assoc])
    rw [hcomp, ← Measure.map_map hm1 (measurable_of_countable _),
      ← Measure.map_prod_map (uniformOn (isoCopies H)) _ measurable_id hm2, Measure.map_id,
      map_sup_binomialRandom]
  let f : SimpleGraph (Fin n) →
      EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) := fun G ↦
    μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] (⊥, G)
  have hf_eq : ∀ ω : SimpleGraph (Fin n) × SimpleGraph (Fin n),
      f ω.2 = μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω := fun ω ↦
    condExp_comap_snd_eq_fst μ₂ (fun ω' ↦ graphIndicatorVec n ω'.1) ⊥ ω
  have hmY₀ : Measurable
      (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    measurable_snd
  have hmem₀ : MemLp (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
      graphIndicatorVec n ω.1) 2 μ₀ := by
    refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) (ae_of_all μ₀ fun ω ↦ ?_)
    have hsq : ‖graphIndicatorVec n ω.1‖ ^ 2 ≤
        (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) ^ 2 := by
      rw [graphIndicatorVec_def, norm_sq_indicatorVec]
      exact_mod_cast (Finset.card_le_univ (graphEdgeFinset ω.1)).trans
        (Nat.le_self_pow (by decide) _)
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hint_prod :
      ∫ ω, ‖graphIndicatorVec n ω.1 - μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ₂ =
        ∫ w, ∫ ω₀, ‖graphIndicatorVec n ω₀.1 - f (ω₀.2 ⊔ w)‖ ^ 2 ∂μ₀ ∂ν := by
    have hpush_int :
        ∫ ω, ‖graphIndicatorVec n ω.1 - μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂((μ₀.prod ν).map φ) =
        ∫ ω, ‖graphIndicatorVec n ω.1 - μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ₂ := by
      rw [hpush]
    rw [← hpush_int, integral_map (measurable_of_countable _).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
    have hpt : (fun ω : (SimpleGraph (Fin n) × SimpleGraph (Fin n)) × SimpleGraph (Fin n) ↦
        ‖graphIndicatorVec n (φ ω).1 -
          μ₂[fun ω' ↦ graphIndicatorVec n ω'.1 |
            MeasurableSpace.comap Prod.snd inferInstance] (φ ω)‖ ^ 2) =
        fun ω ↦ ‖graphIndicatorVec n ω.1.1 - f (ω.1.2 ⊔ ω.2)‖ ^ 2 := by
      funext ω
      dsimp only [φ]
      rw [← hf_eq (ω.1.1, ω.1.2 ⊔ ω.2)]
    rw [hpt, integral_prod_symm _ Integrable.of_finite]
  have hstep : ∀ w : SimpleGraph (Fin n),
      ∫ ω₀, ‖graphIndicatorVec n ω₀.1 - μ₀[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2 ∂μ₀ ≤
        ∫ ω₀, ‖graphIndicatorVec n ω₀.1 - f (ω₀.2 ⊔ w)‖ ^ 2 ∂μ₀ := by
    intro w
    have hZm : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
        (fun ω₀ : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ f (ω₀.2 ⊔ w)) μ₀ := by
      have hm_sup : Measurable[MeasurableSpace.comap Prod.snd inferInstance]
          (fun ω₀ : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ ω₀.2 ⊔ w) :=
        (measurable_of_countable (· ⊔ w)).comp (measurable_iff_comap_le.mpr le_rfl)
      exact ((StronglyMeasurable.of_discrete (f := f)).comp_measurable
        hm_sup).aestronglyMeasurable
    have hZmem : MemLp
        (fun ω₀ : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ f (ω₀.2 ⊔ w)) 2 μ₀ := by
      obtain ⟨C, _, hC⟩ := (Finset.univ : Finset (SimpleGraph (Fin n))).exists_max_image
        (fun G ↦ ‖f G‖) ⟨⊥, Finset.mem_univ _⟩
      exact MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖f C‖
        (ae_of_all μ₀ fun ω₀ ↦ hC (ω₀.2 ⊔ w) (Finset.mem_univ _))
    exact ProbabilityTheory.integral_norm_sub_condExp_sq_le hmY₀.comap_le hmem₀ hZm hZmem
  rw [plantedSubgraphMMSE_def, plantedSubgraphMMSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hint_prod]
  calc
    ∫ ω₀, ‖graphIndicatorVec n ω₀.1 - μ₀[fun ω' ↦ graphIndicatorVec n ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2 ∂μ₀
        = ∫ _w, ∫ ω₀, ‖graphIndicatorVec n ω₀.1 -
            μ₀[fun ω' ↦ graphIndicatorVec n ω'.1 |
              MeasurableSpace.comap Prod.snd inferInstance] ω₀‖ ^ 2 ∂μ₀ ∂ν := by
          rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ w, ∫ ω₀, ‖graphIndicatorVec n ω₀.1 - f (ω₀.2 ⊔ w)‖ ^ 2 ∂μ₀ ∂ν :=
          integral_mono_of_nonneg (ae_of_all ν fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            Integrable.of_finite (ae_of_all ν hstep)

lemma plantedSubgraphMMSE_monotoneOn (n : ℕ) (H : SimpleGraph (Fin n)) :
    MonotoneOn (fun p ↦ if hp : p ∈ Set.Icc (0 : ℝ) 1 then
      plantedSubgraphMMSE n H ⟨p, hp⟩ else 0) (Set.Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [hp₁, hp₂, ↓reduceDIte]
  exact plantedSubgraphMMSE_mono n H hp

/-! ### 2. Exact Posterior Sum Formula, Polynomiality, and Continuity (`lem:MMSE_poly`) -/

/-- Exact posterior polynomial expansion of `plantedSubgraphMMSE n H p` (`lem:MMSE_poly`, repairing
the omitted normalizer in `eq:MMSE_formula`): for `|H| > 0`, `MMSE_n(p)` equals
`1 - (|H| M_H)⁻¹ ∑_{G₀} ∑_{H₁, H₂ ∈ copies(G₀)} Z(G₀)⁻¹ |H₁ ∩ H₂| p^{|G₀|-|H|} (1-p)^{N-|G₀|}`.
-/
theorem plantedSubgraphMMSE_eq_posterior_sum {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) (p : unitInterval) :
    plantedSubgraphMMSE n H p =
      1 - ((H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ))⁻¹ *
        ∑ G₀ : SimpleGraph (Fin n),
          ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
            ∑ H₂ ∈ isoCopiesSubgraphs n H G₀,
              ((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ * ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
                (p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
                (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard) := by
  classical
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  rw [nishimori_plantedSubgraph hH p, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type]
  congr 1
  simp_rw [smul_eq_mul, plantedSubgraphJoint_real_singleton]
  have hswap :
      (∑ H₁ : SimpleGraph (Fin n), ∑ G₀ : SimpleGraph (Fin n),
          (if H₁ ∈ isoCopies H ∧ H₁ ≤ G₀ then
            ((isoCopies H).ncard : ℝ)⁻¹ * (p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard) else 0) *
          (((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ *
            ∑ H₂ ∈ isoCopiesSubgraphs n H G₀, ((H₁ ⊓ H₂).edgeSet.ncard : ℝ))) =
        ∑ G₀ : SimpleGraph (Fin n), ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
          ((isoCopies H).ncard : ℝ)⁻¹ *
            ((p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)) *
            (((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ *
              ∑ H₂ ∈ isoCopiesSubgraphs n H G₀, ((H₁ ⊓ H₂).edgeSet.ncard : ℝ)) := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G₀ _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext H₁; simp [mem_isoCopiesSubgraphs_iff]) fun H₁ _ ↦ ?_
    ring
  rw [hswap, one_div]
  calc
    (H.edgeSet.ncard : ℝ)⁻¹ *
        ∑ G₀ : SimpleGraph (Fin n), ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
          ((isoCopies H).ncard : ℝ)⁻¹ *
            ((p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)) *
            (((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ *
              ∑ H₂ ∈ isoCopiesSubgraphs n H G₀, ((H₁ ⊓ H₂).edgeSet.ncard : ℝ))
      = ((H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ))⁻¹ *
          ∑ G₀ : SimpleGraph (Fin n), ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
            ∑ H₂ ∈ isoCopiesSubgraphs n H G₀,
              ((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ * ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
                (p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
                (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard) := by
          rw [mul_inv, mul_assoc]
          congr 1
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun G₀ _ ↦
            Finset.sum_congr rfl fun H₁ _ ↦ Finset.sum_congr rfl fun H₂ _ ↦ ?_
          ring

/-- `lem:MMSE_poly` (`real_appendix_iz.tex:23-34`): for every graph `H` on `Fin n`,
`plantedSubgraphMMSE n H p` agrees on `p : unitInterval` with a polynomial in `(p : ℝ)`. -/
theorem plantedSubgraphMMSE_eq_poly (n : ℕ) (H : SimpleGraph (Fin n)) :
    ∃ P : ℝ[X], ∀ p : unitInterval, plantedSubgraphMMSE n H p = P.eval (p : ℝ) := by
  classical
  by_cases hH : H.edgeSet.ncard = 0
  · refine ⟨0, fun p ↦ ?_⟩
    simp [plantedSubgraphMMSE_def, hH]
  · have hHpos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hH
    let c : ℝ := ((H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ))⁻¹
    let P : ℝ[X] := 1 - Polynomial.C c *
      ∑ G₀ : SimpleGraph (Fin n),
        ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
          ∑ H₂ ∈ isoCopiesSubgraphs n H G₀,
            Polynomial.C (((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ *
                ((H₁ ⊓ H₂).edgeSet.ncard : ℝ)) *
              Polynomial.X ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - Polynomial.X) ^ (n.choose 2 - G₀.edgeSet.ncard)
    refine ⟨P, fun p ↦ ?_⟩
    rw [plantedSubgraphMMSE_eq_posterior_sum hHpos p]
    simp only [P, c, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]

lemma continuous_plantedSubgraphMMSE (n : ℕ) (H : SimpleGraph (Fin n)) :
    Continuous (plantedSubgraphMMSE n H) := by
  obtain ⟨P, hP⟩ := plantedSubgraphMMSE_eq_poly n H
  have hfun : plantedSubgraphMMSE n H = fun p : unitInterval ↦ P.eval (p : ℝ) := funext hP
  rw [hfun]
  exact P.continuous.comp continuous_subtype_val

lemma plantedSubgraphMMSE_zero_prob (n : ℕ) (H : SimpleGraph (Fin n)) :
    plantedSubgraphMMSE n H 0 = 0 := by
  classical
  by_cases hH : H.edgeSet.ncard = 0
  · simp [plantedSubgraphMMSE_def, hH]
  · have hHpos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hH
    rw [plantedSubgraphMMSE_eq_posterior_sum hHpos 0]
    have hsum :
        (∑ G₀ : SimpleGraph (Fin n), ∑ H₁ ∈ isoCopiesSubgraphs n H G₀,
          ∑ H₂ ∈ isoCopiesSubgraphs n H G₀,
            ((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ * ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
              ((0 : unitInterval) : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - ((0 : unitInterval) : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)) =
          (H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ) := by
      have hterm : ∀ G₀ : SimpleGraph (Fin n),
          (∑ H₁ ∈ isoCopiesSubgraphs n H G₀, ∑ H₂ ∈ isoCopiesSubgraphs n H G₀,
            ((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ * ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
              (0 : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
              (1 - (0 : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)) =
            if G₀ ∈ isoCopies H then (H.edgeSet.ncard : ℝ) else 0 := fun G₀ ↦ by
        simp only [sub_zero, one_pow, mul_one]
        by_cases hG₀ : G₀ ∈ isoCopies H
        · have hsub_eq : isoCopiesSubgraphs n H G₀ = {G₀} := by
            ext H'
            rw [mem_isoCopiesSubgraphs_iff, Finset.mem_singleton]
            refine ⟨fun ⟨hH', hle⟩ ↦ ?_, by rintro rfl; exact ⟨hG₀, le_rfl⟩⟩
            obtain ⟨iso⟩ := mem_isoCopies_iff.mp hH'
            obtain ⟨iso₀⟩ := mem_isoCopies_iff.mp hG₀
            have hcard : H'.edgeSet.ncard = G₀.edgeSet.ncard :=
              (iso_edgeSet_ncard_eq iso).symm.trans (iso_edgeSet_ncard_eq iso₀)
            rw [← graphEdgeFinset_le_iff] at hle
            have hfinset : graphEdgeFinset H' = graphEdgeFinset G₀ :=
              Finset.eq_of_subset_of_card_le hle (by simp [hcard])
            exact (graphEdgeEquiv (Fin n)).injective (by simpa [graphEdgeEquiv_apply] using hfinset)
          obtain ⟨iso₀⟩ := mem_isoCopies_iff.mp hG₀
          have hcard : G₀.edgeSet.ncard = H.edgeSet.ncard := (iso_edgeSet_ncard_eq iso₀).symm
          have hcnt : subgraphPosteriorCount n H G₀ = 1 := by
            rw [subgraphPosteriorCount_def, hsub_eq, Finset.card_singleton]
          simp [hG₀, hsub_eq, hcnt, hcard]
        · have hne0 : ∀ H' ∈ isoCopiesSubgraphs n H G₀, G₀.edgeSet.ncard - H.edgeSet.ncard ≠ 0 := by
            intro H' hH'
            rw [mem_isoCopiesSubgraphs_iff] at hH'
            obtain ⟨iso⟩ := mem_isoCopies_iff.mp hH'.1
            have hcard : H'.edgeSet.ncard = H.edgeSet.ncard := (iso_edgeSet_ncard_eq iso).symm
            have hlt : H' < G₀ := lt_of_le_of_ne hH'.2 fun heq ↦ hG₀ (heq ▸ hH'.1)
            have hssub : graphEdgeFinset H' ⊂ graphEdgeFinset G₀ := by
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨graphEdgeFinset_le_iff.mpr hH'.2, fun heq ↦ ?_⟩
              exact hlt.ne ((graphEdgeEquiv (Fin n)).injective
                (by simpa [graphEdgeEquiv_apply] using heq))
            have hclt := Finset.card_lt_card hssub
            simp only [card_graphEdgeFinset] at hclt
            omega
          simp only [hG₀, ↓reduceIte]
          refine Finset.sum_eq_zero fun H₁ hH₁ ↦ Finset.sum_eq_zero fun H₂ _ ↦ ?_
          simp [zero_pow (hne0 H₁ hH₁)]
      calc
        _ = ∑ G₀ : SimpleGraph (Fin n),
              if G₀ ∈ isoCopies H then (H.edgeSet.ncard : ℝ) else 0 :=
            Finset.sum_congr rfl fun G₀ _ ↦ by simpa using hterm G₀
        _ = ∑ G₀ : SimpleGraph (Fin n) with G₀ ∈ isoCopies H, (H.edgeSet.ncard : ℝ) := by
            rw [← Finset.sum_filter]
        _ = ((isoCopies H).ncard : ℝ) * (H.edgeSet.ncard : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfin : (isoCopies H).Finite := Set.toFinite _
            have htf : Finset.univ.filter (· ∈ isoCopies H) = hfin.toFinset := by ext G; simp
            rw [htf, ← Set.ncard_eq_toFinset_card _ hfin]
        _ = (H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ) := mul_comm _ _
    rw [hsum]
    have hH0 : (H.edgeSet.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH
    have hM0 : ((isoCopies H).ncard : ℝ) ≠ 0 := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _) |>.mpr (isoCopies_nonempty H)).ne'
    have hprod : (H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ) ≠ 0 := mul_ne_zero hH0 hM0
    rw [inv_mul_cancel₀ hprod, sub_self]

/-! ### 3. Confirmed Erratum Counterexamples for `eq:MMSE_formula` (`real_appendix_iz.tex:30`) -/

/-- Literal right-hand side of `eq:MMSE_formula` (`real_appendix_iz.tex:30`):
`1 - (M_H / |H|) ∑_ℓ ℓ P(|H'' ∩ H*| = ℓ) p^{|H| - ℓ}`, where `H*, H''` are i.i.d. uniform copies
of `H` in `K_n` and `M_H = |isoCopies H|`. -/
noncomputable def paperEqMMSEFormulaRHS (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) : ℝ :=
  by classical exact
    1 - ((isoCopies H).ncard : ℝ) / (H.edgeSet.ncard : ℝ) *
      ∑ ℓ ∈ Finset.range (H.edgeSet.ncard + 1), (ℓ : ℝ) *
        ((((isoCopies H).ncard : ℝ)⁻¹ * ((isoCopies H).ncard : ℝ)⁻¹) *
          ∑ H₁ : SimpleGraph (Fin n) with H₁ ∈ isoCopies H,
            ∑ H₂ : SimpleGraph (Fin n) with H₂ ∈ isoCopies H,
              if (H₁ ⊓ H₂).edgeSet.ncard = ℓ then (1 : ℝ) else 0) *
        (p : ℝ) ^ (H.edgeSet.ncard - ℓ)

lemma paperEqMMSEFormulaRHS_eq_sum (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    paperEqMMSEFormulaRHS n H p =
      by classical exact
        1 - ((H.edgeSet.ncard : ℝ) * ((isoCopies H).ncard : ℝ))⁻¹ *
          ∑ H₁ : SimpleGraph (Fin n) with H₁ ∈ isoCopies H,
            ∑ H₂ : SimpleGraph (Fin n) with H₂ ∈ isoCopies H,
              ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
                (p : ℝ) ^ (H.edgeSet.ncard - (H₁ ⊓ H₂).edgeSet.ncard) := by
  classical
  let s : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (· ∈ isoCopies H)
  let M : ℝ := ((isoCopies H).ncard : ℝ)
  have hsum :
      (∑ ℓ ∈ Finset.range (H.edgeSet.ncard + 1), (ℓ : ℝ) *
          ((M⁻¹ * M⁻¹) * ∑ H₁ ∈ s, ∑ H₂ ∈ s,
            if (H₁ ⊓ H₂).edgeSet.ncard = ℓ then (1 : ℝ) else 0) *
          (p : ℝ) ^ (H.edgeSet.ncard - ℓ)) =
        (M⁻¹ * M⁻¹) * ∑ H₁ ∈ s, ∑ H₂ ∈ s,
          ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
            (p : ℝ) ^ (H.edgeSet.ncard - (H₁ ⊓ H₂).edgeSet.ncard) := by
    have hre : ∀ ℓ : ℕ,
        (ℓ : ℝ) * ((M⁻¹ * M⁻¹) * ∑ H₁ ∈ s, ∑ H₂ ∈ s,
          if (H₁ ⊓ H₂).edgeSet.ncard = ℓ then (1 : ℝ) else 0) *
          (p : ℝ) ^ (H.edgeSet.ncard - ℓ) =
        (M⁻¹ * M⁻¹) * ∑ H₁ ∈ s, ∑ H₂ ∈ s,
          if (H₁ ⊓ H₂).edgeSet.ncard = ℓ then
            (ℓ : ℝ) * (p : ℝ) ^ (H.edgeSet.ncard - ℓ) else 0 := fun ℓ ↦ by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun H₁ _ ↦ Finset.sum_congr rfl fun H₂ _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hre]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun H₁ hH₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
    have hle : (H₁ ⊓ H₂).edgeSet.ncard ≤ H.edgeSet.ncard := by
      have hm := (Finset.mem_filter.mp hH₁).2
      obtain ⟨iso⟩ := mem_isoCopies_iff.mp hm
      have hc1 : H₁.edgeSet.ncard = H.edgeSet.ncard := (iso_edgeSet_ncard_eq iso).symm
      rw [← hc1]
      exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_left) (Set.toFinite _)
    rw [Finset.sum_eq_single ((H₁ ⊓ H₂).edgeSet.ncard)]
    · simp
    · intro ℓ _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    · intro hAbs; exfalso; apply hAbs; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  unfold paperEqMMSEFormulaRHS
  have hM0 : ((isoCopies H).ncard : ℝ) ≠ 0 := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _) |>.mpr (isoCopies_nonempty H)).ne'
  dsimp only [s, M] at hsum
  rw [show (∑ ℓ ∈ Finset.range (H.edgeSet.ncard + 1), (ℓ : ℝ) *
        ((((isoCopies H).ncard : ℝ)⁻¹ * ((isoCopies H).ncard : ℝ)⁻¹) *
          ∑ H₁ : SimpleGraph (Fin n) with H₁ ∈ isoCopies H,
            ∑ H₂ : SimpleGraph (Fin n) with H₂ ∈ isoCopies H,
              if (H₁ ⊓ H₂).edgeSet.ncard = ℓ then (1 : ℝ) else 0) *
        (p : ℝ) ^ (H.edgeSet.ncard - ℓ)) =
      (((isoCopies H).ncard : ℝ)⁻¹ * ((isoCopies H).ncard : ℝ)⁻¹) *
        ∑ H₁ : SimpleGraph (Fin n) with H₁ ∈ isoCopies H,
          ∑ H₂ : SimpleGraph (Fin n) with H₂ ∈ isoCopies H,
            ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
              (p : ℝ) ^ (H.edgeSet.ncard - (H₁ ⊓ H₂).edgeSet.ncard) from hsum]
  congr 1
  rw [← mul_assoc]
  congr 1
  by_cases hk0 : (H.edgeSet.ncard : ℝ) = 0
  · simp [hk0]
  · field_simp [hM0, hk0]

/-- Canonical single-edge `K₂` on `Fin 3`, used as a counterexample to `eq:MMSE_formula`. -/
def k2Fin3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}

/-- Canonical triangle `K₃` on `Fin 4`, used as a counterexample to `eq:MMSE_formula`. -/
def triangleFin4Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.1 < 3 ∧ v.1 < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma k2Fin3_edgeSet :
    k2Fin3Graph.edgeSet = {s((0 : Fin 3), 1)} := by
  ext e; induction e using Sym2.ind with | _ a b =>
  fin_cases a <;> fin_cases b <;> simp [k2Fin3Graph]

private lemma k2Fin3_edge_ncard : k2Fin3Graph.edgeSet.ncard = 1 := by
  rw [k2Fin3_edgeSet, Set.ncard_singleton]

private lemma isoCopies_k2Fin3_iff (G : SimpleGraph (Fin 3)) :
    G ∈ isoCopies k2Fin3Graph ↔
      G = SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ∨
        G = SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} ∨
        G = SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := by
  rw [mem_isoCopies_iff]
  constructor
  · rintro ⟨iso⟩
    have hcard : G.edgeSet.ncard = 1 := by
      rw [← iso_edgeSet_ncard_eq iso, k2Fin3_edge_ncard]
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (he ▸ Set.mem_singleton e)
    have hG : G = SimpleGraph.fromEdgeSet {e} := by rw [← G.fromEdgeSet_edgeSet, he]
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b
    · simp at hnd
    · simp [hG]
    · simp [hG]
    · rw [Sym2.eq_swap] at hG; simp [hG]
    · simp at hnd
    · simp [hG]
    · rw [Sym2.eq_swap] at hG; simp [hG]
    · rw [Sym2.eq_swap] at hG; simp [hG]
    · simp at hnd
  · rintro (rfl | rfl | rfl)
    · exact ⟨SimpleGraph.Iso.refl⟩
    · refine ⟨⟨Equiv.swap (1 : Fin 3) 2, fun {a b} ↦ ?_⟩⟩
      simp only [k2Fin3Graph, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        ne_eq]
      revert a b; decide
    · refine ⟨⟨Equiv.swap (0 : Fin 3) 2, fun {a b} ↦ ?_⟩⟩
      simp only [k2Fin3Graph, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        ne_eq]
      revert a b; decide

private lemma isoCopies_k2Fin3_card :
    (isoCopies k2Fin3Graph).ncard = 3 := by
  have heq : isoCopies k2Fin3Graph =
      ({SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)},
        SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)},
        SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}} : Set (SimpleGraph (Fin 3))) := by
    ext G; exact isoCopies_k2Fin3_iff G
  rw [heq]
  have h12 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 1) h; simp at this
  have h13 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 1) h; simp at this
  have h23 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} ≠
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 2) h; simp at this
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_insert_of_notMem (by simp [h23]),
    Set.ncard_singleton]

/-- Counterexample 1 to `eq:MMSE_formula` (`real_appendix_iz.tex:30`): for `K₂` on `Fin 3` and
`p = 1/2`, the literal RHS evaluates to `0`, whereas `plantedSubgraphMMSE 3 k2Fin3Graph (1/2) > 0`
since `G = K₃` occurs with positive probability and has `3` copies of `K₂`. -/
theorem paperEqMMSEFormulaRHS_k2_fin3_lt :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    paperEqMMSEFormulaRHS 3 k2Fin3Graph half < plantedSubgraphMMSE 3 k2Fin3Graph half := by
  classical
  intro half
  have h12 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 1) h; simp at this
  have h13 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ≠
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 1) h; simp at this
  have h23 : SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} ≠
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 0 2) h; simp at this
  have hdisj12 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ⊓
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp
  have hdisj13 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} ⊓
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp
  have hdisj23 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)} ⊓
      SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp
  have hrhs : paperEqMMSEFormulaRHS 3 k2Fin3Graph half = 0 := by
    rw [paperEqMMSEFormulaRHS_eq_sum]
    have hs : Finset.univ.filter (· ∈ isoCopies k2Fin3Graph) =
        {SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)},
         SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)},
         SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact isoCopies_k2Fin3_iff G
    have hc01 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}).edgeSet.ncard = 1 := by
      rw [show SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} = k2Fin3Graph from rfl,
        k2Fin3_edge_ncard]
    have hc02 : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).edgeSet.ncard = 1 := by
      have he : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).edgeSet = {s((0 : Fin 3), 2)} := by
        ext e; induction e using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp
      rw [he, Set.ncard_singleton]
    have hc12 : (SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}).edgeSet.ncard = 1 := by
      have he : (SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}).edgeSet = {s((1 : Fin 3), 2)} := by
        ext e; induction e using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp
      rw [he, Set.ncard_singleton]
    have heq : (∑ H₁ : SimpleGraph (Fin 3) with H₁ ∈ isoCopies k2Fin3Graph,
        ∑ H₂ : SimpleGraph (Fin 3) with H₂ ∈ isoCopies k2Fin3Graph,
          ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
            (half : ℝ) ^ (k2Fin3Graph.edgeSet.ncard - (H₁ ⊓ H₂).edgeSet.ncard)) = 3 := by
      rw [hs, k2Fin3_edge_ncard]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
        or_self, not_false_eq_true, Finset.sum_singleton, inf_idem]
      rw [hdisj12, hdisj13, hdisj23, inf_comm (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}),
        hdisj12, inf_comm (SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}), hdisj13,
        inf_comm (SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)})
          (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}), hdisj23,
        hc01, hc02, hc12]
      norm_num
    rw [heq, isoCopies_k2Fin3_card, k2Fin3_edge_ncard]
    norm_num
  have hpos : 0 < plantedSubgraphMMSE 3 k2Fin3Graph half := by
    let _ := isProbabilityMeasure_uniformOn_isoCopies k2Fin3Graph
    rw [plantedSubgraphMMSE_def, k2Fin3_edge_ncard]
    refine mul_pos (by norm_num) ?_
    have hcond := plantedSubgraphJoint_condExp_ae_eq 3 k2Fin3Graph half
    have hcongr :
        (fun ω : SimpleGraph (Fin 3) × SimpleGraph (Fin 3) ↦
            ‖graphIndicatorVec 3 ω.1 - (plantedSubgraphJoint 3 k2Fin3Graph half)[fun ω' ↦
              graphIndicatorVec 3 ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2) =ᵐ[
          plantedSubgraphJoint 3 k2Fin3Graph half]
          fun ω ↦ ‖graphIndicatorVec 3 ω.1 - subgraphPosteriorMeanVec 3 k2Fin3Graph ω.2‖ ^ 2 := by
      filter_upwards [hcond] with ω hω
      rw [← hω]
    rw [integral_congr_ae hcongr, integral_fintype Integrable.of_finite]
    have hnonneg : ∀ ω : SimpleGraph (Fin 3) × SimpleGraph (Fin 3),
        0 ≤ (plantedSubgraphJoint 3 k2Fin3Graph half).real {ω} •
          ‖graphIndicatorVec 3 ω.1 - subgraphPosteriorMeanVec 3 k2Fin3Graph ω.2‖ ^ 2 :=
      fun _ ↦ smul_nonneg measureReal_nonneg (sq_nonneg _)
    have hpt : 0 < (plantedSubgraphJoint 3 k2Fin3Graph half).real {(k2Fin3Graph, ⊤)} •
        ‖graphIndicatorVec 3 k2Fin3Graph - subgraphPosteriorMeanVec 3 k2Fin3Graph ⊤‖ ^ 2 := by
      have hmass : 0 < (plantedSubgraphJoint 3 k2Fin3Graph half).real {(k2Fin3Graph, ⊤)} := by
        rw [plantedSubgraphJoint_real_singleton, ite_eq_left ⟨self_mem_isoCopies _, le_top⟩,
          isoCopies_k2Fin3_card, k2Fin3_edge_ncard]
        norm_num [half]
      have hvec_ne :
          graphIndicatorVec 3 k2Fin3Graph ≠ subgraphPosteriorMeanVec 3 k2Fin3Graph ⊤ := by
        intro heq
        have hsub : isoCopiesSubgraphs 3 k2Fin3Graph (⊤ : SimpleGraph (Fin 3)) =
            {SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)},
             SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)},
             SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}} := by
          ext G
          rw [mem_isoCopiesSubgraphs_iff]
          simp only [le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
          exact isoCopies_k2Fin3_iff G
        have hcnt : subgraphPosteriorCount 3 k2Fin3Graph ⊤ = 3 := by
          rw [subgraphPosteriorCount_def, hsub]
          simp [Finset.card_insert_of_notMem, h12, h13, h23]
        have hinner := congrArg (inner ℝ (graphIndicatorVec 3 k2Fin3Graph)) heq
        rw [real_inner_self_eq_norm_sq, norm_sq_graphIndicatorVec, k2Fin3_edge_ncard,
          subgraphPosteriorMeanVec_def, hcnt, hsub, inner_smul_right, inner_sum] at hinner
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
          or_self, not_false_eq_true, Finset.sum_singleton, inner_graphIndicatorVec] at hinner
        change ((1 : ℕ) : ℝ) = ((3 : ℕ) : ℝ)⁻¹ * _ at hinner
        rw [show k2Fin3Graph = SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} from rfl] at hinner
        rw [inf_idem, hdisj12, hdisj13, Set.ncard_empty,
          show SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} = k2Fin3Graph from rfl,
          k2Fin3_edge_ncard] at hinner
        norm_num at hinner
      exact smul_pos hmass (sq_pos_of_pos (norm_sub_pos_iff.mpr hvec_ne))
    exact lt_of_lt_of_le hpt (Finset.single_le_sum (fun ω _ ↦ hnonneg ω) (Finset.mem_univ _))
  rw [hrhs]
  exact hpos

private lemma edgeSet_fromEdgeSet_of_not_isDiag {V : Type*} {S : Set (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) : (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact (Set.disjoint_left.mpr fun e heS hdiag ↦ hS e heS hdiag).sdiff_eq_left

private def tri1Fin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(0, 3), s(1, 3)}

private def tri2Fin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 2), s(0, 3), s(2, 3)}

private def tri3Fin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((1 : Fin 4), 2), s(1, 3), s(2, 3)}

private lemma triangleFin4_adj_iff (u v : Fin 4) :
    triangleFin4Graph.Adj u v ↔ u ≠ v ∧ u.1 < 3 ∧ v.1 < 3 := Iff.rfl

private lemma triangleFin4_edgeSet :
    triangleFin4Graph.edgeSet = {s((0 : Fin 4), 1), s(0, 2), s(1, 2)} := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, triangleFin4_adj_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.eq_iff]
  revert a b; decide

private lemma triangleFin4_edge_ncard : triangleFin4Graph.edgeSet.ncard = 3 := by
  rw [triangleFin4_edgeSet, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

private lemma tri1Fin4_edgeSet :
    tri1Fin4.edgeSet = {s((0 : Fin 4), 1), s(0, 3), s(1, 3)} :=
  edgeSet_fromEdgeSet_of_not_isDiag (by rintro e (rfl | rfl | rfl) <;> decide)

private lemma tri2Fin4_edgeSet :
    tri2Fin4.edgeSet = {s((0 : Fin 4), 2), s(0, 3), s(2, 3)} :=
  edgeSet_fromEdgeSet_of_not_isDiag (by rintro e (rfl | rfl | rfl) <;> decide)

private lemma tri3Fin4_edgeSet :
    tri3Fin4.edgeSet = {s((1 : Fin 4), 2), s(1, 3), s(2, 3)} :=
  edgeSet_fromEdgeSet_of_not_isDiag (by rintro e (rfl | rfl | rfl) <;> decide)

private lemma tri1Fin4_mem_isoCopies : tri1Fin4 ∈ isoCopies triangleFin4Graph := by
  refine ⟨⟨Equiv.swap 2 3, fun {a b} ↦ ?_⟩⟩
  rw [triangleFin4_adj_iff]
  simp only [tri1Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, ne_eq]
  revert a b; decide

private lemma tri2Fin4_mem_isoCopies : tri2Fin4 ∈ isoCopies triangleFin4Graph := by
  refine ⟨⟨Equiv.swap 1 3, fun {a b} ↦ ?_⟩⟩
  rw [triangleFin4_adj_iff]
  simp only [tri2Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, ne_eq]
  revert a b; decide

private lemma tri3Fin4_mem_isoCopies : tri3Fin4 ∈ isoCopies triangleFin4Graph := by
  refine ⟨⟨Equiv.swap 0 3, fun {a b} ↦ ?_⟩⟩
  rw [triangleFin4_adj_iff]
  simp only [tri3Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, ne_eq]
  revert a b; decide

private lemma isoCopies_triangleFin4_iff (G : SimpleGraph (Fin 4)) :
    G ∈ isoCopies triangleFin4Graph ↔
      G = triangleFin4Graph ∨ G = tri1Fin4 ∨ G = tri2Fin4 ∨ G = tri3Fin4 := by
  refine ⟨fun ⟨iso⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl
    · exact self_mem_isoCopies _
    · exact tri1Fin4_mem_isoCopies
    · exact tri2Fin4_mem_isoCopies
    · exact tri3Fin4_mem_isoCopies⟩
  have hnot : ∀ u v : Fin 4, G.Adj u v → (iso.symm u).1 < 3 ∧ (iso.symm v).1 < 3 :=
    fun u v huv ↦ by
      have h' := iso.symm.map_rel_iff.mpr huv
      exact ⟨h'.2.1, h'.2.2⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 4, iso 3 = x := ⟨iso 3, rfl⟩
  have hno : ∀ w : Fin 4, ¬ G.Adj x w := fun w hxw ↦ by
    have := (hnot x w hxw).1
    rw [← hx, iso.symm_apply_apply] at this
    omega
  have hadj_other : ∀ u v : Fin 4, u ≠ x → v ≠ x → u ≠ v → G.Adj u v := fun u v hu hv huv ↦ by
    rw [← iso.symm.map_rel_iff]
    refine ⟨iso.symm.injective.ne huv, ?_, ?_⟩
    · have hne : iso.symm u ≠ 3 := fun h ↦ hu (by rw [← hx, ← h, iso.apply_symm_apply])
      omega
    · have hne : iso.symm v ≠ 3 := fun h ↦ hv (by rw [← hx, ← h, iso.apply_symm_apply])
      omega
  have hG_iff : ∀ u v : Fin 4, G.Adj u v ↔ u ≠ v ∧ u ≠ x ∧ v ≠ x := fun u v ↦
    ⟨fun huv ↦ ⟨G.ne_of_adj huv, fun hu ↦ hno v (hu ▸ huv),
        fun hv ↦ hno u (hv ▸ huv.symm)⟩,
      fun ⟨huv, hu, hv⟩ ↦ hadj_other u v hu hv huv⟩
  fin_cases x
  · right; right; right
    ext u v
    rw [hG_iff]
    simp only [tri3Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, ne_eq]
    revert u v; decide
  · right; right; left
    ext u v
    rw [hG_iff]
    simp only [tri2Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, ne_eq]
    revert u v; decide
  · right; left
    ext u v
    rw [hG_iff]
    simp only [tri1Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, ne_eq]
    revert u v; decide
  · left
    ext u v
    rw [hG_iff, triangleFin4_adj_iff]
    revert u v; decide

private lemma inter_tri_ncard_eq_one {A B : SimpleGraph (Fin 4)}
    {SA SB : Set (Sym2 (Fin 4))} (hA : A.edgeSet = SA) (hB : B.edgeSet = SB)
    {e₀ : Sym2 (Fin 4)} (he : SA ∩ SB = {e₀}) : (A ⊓ B).edgeSet.ncard = 1 := by
  rw [SimpleGraph.edgeSet_inf, hA, hB, he, Set.ncard_singleton]

/-- Counterexample 2 to `eq:MMSE_formula` (`real_appendix_iz.tex:30`): for `K₃` on `Fin 4` and
`p = 1/2`, the literal RHS evaluates to `-1/4 < 0 ≤ plantedSubgraphMMSE 4 triangleFin4Graph (1/2)`.
-/
theorem paperEqMMSEFormulaRHS_k3_fin4_neg :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    paperEqMMSEFormulaRHS 4 triangleFin4Graph half < 0 ∧
      0 ≤ plantedSubgraphMMSE 4 triangleFin4Graph half := by
  classical
  intro half
  refine ⟨?_, plantedSubgraphMMSE_nonneg 4 triangleFin4Graph half⟩
  let T₀ := triangleFin4Graph
  let T₁ := tri1Fin4
  let T₂ := tri2Fin4
  let T₃ := tri3Fin4
  have h01 : T₀ ≠ T₁ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 2) h
    simp only [T₀, T₁, tri1Fin4, triangleFin4_adj_iff, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have h02 : T₀ ≠ T₂ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) h
    simp only [T₀, T₂, tri2Fin4, triangleFin4_adj_iff, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have h03 : T₀ ≠ T₃ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) h
    simp only [T₀, T₃, tri3Fin4, triangleFin4_adj_iff, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have h12 : T₁ ≠ T₂ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) h
    simp only [T₁, T₂, tri1Fin4, tri2Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have h13 : T₁ ≠ T₃ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) h
    simp only [T₁, T₃, tri1Fin4, tri3Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have h23 : T₂ ≠ T₃ := fun h ↦ by
    have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 2) h
    simp only [T₂, T₃, tri2Fin4, tri3Fin4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at this
    revert this; decide
  have hM : (isoCopies triangleFin4Graph).ncard = 4 := by
    have heq : isoCopies triangleFin4Graph = ({T₀, T₁, T₂, T₃} : Set _) := by
      ext G; exact isoCopies_triangleFin4_iff G
    rw [heq, Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
  have hs : Finset.univ.filter (· ∈ isoCopies triangleFin4Graph) = {T₀, T₁, T₂, T₃} := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact isoCopies_triangleFin4_iff G
  have h01e : (T₀ ⊓ T₁).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one triangleFin4_edgeSet tri1Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inl he, Or.inl he⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · rfl
      · exfalso; revert h; decide
      · exfalso; revert h; decide)
  have h02e : (T₀ ⊓ T₂).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one triangleFin4_edgeSet tri2Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inr (Or.inl he), Or.inl he⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · exfalso; revert h; decide
      · rfl
      · exfalso; revert h; decide)
  have h03e : (T₀ ⊓ T₃).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one triangleFin4_edgeSet tri3Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inr (Or.inr he), Or.inl he⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · rfl)
  have h12e : (T₁ ⊓ T₂).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one tri1Fin4_edgeSet tri2Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inr (Or.inl he), Or.inr (Or.inl he)⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · exfalso; revert h; decide
      · rfl
      · exfalso; revert h; decide)
  have h13e : (T₁ ⊓ T₃).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one tri1Fin4_edgeSet tri3Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inr (Or.inr he), Or.inr (Or.inl he)⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · rfl)
  have h23e : (T₂ ⊓ T₃).edgeSet.ncard = 1 :=
    inter_tri_ncard_eq_one tri2Fin4_edgeSet tri3Fin4_edgeSet (by
      ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun he ↦ ⟨Or.inr (Or.inr he), Or.inr (Or.inr he)⟩⟩
      rintro ⟨rfl | rfl | rfl, h⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · rfl)
  have he_pair : ∀ A B : SimpleGraph (Fin 4),
      A ∈ ({T₀, T₁, T₂, T₃} : Finset _) → B ∈ ({T₀, T₁, T₂, T₃} : Finset _) → A ≠ B →
        (A ⊓ B).edgeSet.ncard = 1 := fun A B hA hB hne ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h01e
    · exact h02e
    · exact h03e
    · rw [inf_comm]; exact h01e
    · exact absurd rfl hne
    · exact h12e
    · exact h13e
    · rw [inf_comm]; exact h02e
    · rw [inf_comm]; exact h12e
    · exact absurd rfl hne
    · exact h23e
    · rw [inf_comm]; exact h03e
    · rw [inf_comm]; exact h13e
    · rw [inf_comm]; exact h23e
    · exact absurd rfl hne
  have hcT : ∀ A ∈ ({T₀, T₁, T₂, T₃} : Finset _), A.edgeSet.ncard = 3 := fun A hA ↦ by
    obtain ⟨iso⟩ := mem_isoCopies_iff.mp ((isoCopies_triangleFin4_iff A).mpr (by simpa using hA))
    rw [← iso_edgeSet_ncard_eq iso, triangleFin4_edge_ncard]
  have hsum :
      (∑ H₁ : SimpleGraph (Fin 4) with H₁ ∈ isoCopies triangleFin4Graph,
        ∑ H₂ : SimpleGraph (Fin 4) with H₂ ∈ isoCopies triangleFin4Graph,
          ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) *
            (half : ℝ) ^ (triangleFin4Graph.edgeSet.ncard - (H₁ ⊓ H₂).edgeSet.ncard)) = 15 := by
    rw [hs, triangleFin4_edge_ncard]
    have hrow : ∀ H₁ ∈ ({T₀, T₁, T₂, T₃} : Finset _),
        (∑ H₂ ∈ ({T₀, T₁, T₂, T₃} : Finset _),
          ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) * (half : ℝ) ^ (3 - (H₁ ⊓ H₂).edgeSet.ncard)) =
          (3 : ℝ) + 3 * (1 * (half : ℝ) ^ 2) := fun H₁ hH₁ ↦ by
      rw [← Finset.add_sum_erase _ _ hH₁, inf_idem, hcT H₁ hH₁]
      congr 1
      · norm_num
      · have hconst : ∀ H₂ ∈ ({T₀, T₁, T₂, T₃} : Finset _).erase H₁,
            ((H₁ ⊓ H₂).edgeSet.ncard : ℝ) * (half : ℝ) ^ (3 - (H₁ ⊓ H₂).edgeSet.ncard) =
              1 * (half : ℝ) ^ 2 := fun H₂ hH₂ ↦ by
          rw [he_pair H₁ H₂ hH₁ (Finset.mem_of_mem_erase hH₂)
            (Finset.ne_of_mem_erase hH₂).symm]
          norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hH₁]
        have hcard4 : ({T₀, T₁, T₂, T₃} : Finset _).card = 4 := by
          simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
        rw [hcard4]
        norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const]
    have hcard4 : ({T₀, T₁, T₂, T₃} : Finset _).card = 4 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    rw [hcard4]
    norm_num [half]
  rw [paperEqMMSEFormulaRHS_eq_sum, hsum, hM, triangleFin4_edge_ncard]
  norm_num

end Papers.arxiv_2503_15723
