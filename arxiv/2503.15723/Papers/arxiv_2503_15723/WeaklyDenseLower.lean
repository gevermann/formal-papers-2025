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

public import Papers.arxiv_2503_15723.Onion
public import Papers.arxiv_2503_15723.MMSEPoly
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.SimpleGraph
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Weakly Dense Lower Bound: Planted Cut Model and Reduction (`arxiv-2503.15723`)

Formalizes the planted $S^c$-graph model (`defn:planted-graph-cut`) and the reduction lemma
(`lem:reduction`, `appendix_iz.tex:367-434`) for the impossibility-of-recovery half of Theorem
`thm:wek_dense` (with `lem:post-reduction-lower-bd` and `lem:difficulty` formalized in
`WeaklyDenseLowerPost`):

1. **Planted $S^c$-graph model (`defn:planted-graph-cut`)**: `cutNoiseProb`, `cutNoiseMeasure`,
   `graphCutCopies`, `plantedGraphCutJoint`, `cutPosteriorSubgraphs`, `cutPosteriorCount`,
   `cutPosteriorMeanVec`, `plantedGraphCutMMSE`, and `nishimori_plantedGraphCut`.
2. **Reduction lemma (`lem:reduction`)**: `lem_reduction`, showing via coupling with side
   information $S^*$ and `S_n`-equivariance that
   `plantedGraphCutMMSE n H S p * (1 - q) ≤ plantedSubgraphMMSE n H p` whenever `S ≤ H` and
   `|S| ≤ q * |H|`.

## Main declarations

- `Papers.«arxiv-2503.15723».cutNoiseProb`, `cutNoiseMeasure`, `graphCutCopies`,
  `plantedGraphCutJoint`, `cutPosteriorSubgraphs`, `cutPosteriorCount`,
  `cutPosteriorMeanVec`, `plantedGraphCutMMSE`, `nishimori_plantedGraphCut`
  (`defn:planted-graph-cut`)
- `Papers.«arxiv-2503.15723».lem_reduction` (`lem:reduction`)

## Source correspondence

- `appendix_iz.tex:367-406` (overview of lower bound reduction), `407-410`
  (`defn:planted-graph-cut`), `415-434` (`lem:reduction`).
- `appendix_iz.tex:438-496` (`lem:post-reduction-lower-bd`) and `225-231` (`lem:difficulty`)
  are formalized in `Papers.«arxiv-2503.15723».WeaklyDenseLowerPost`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory

/-! ### 0. Finite Graph, Permutation, and Cardinality Helpers -/

private lemma measure_eq_of_real_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  ext A _
  have hfin : A.Finite := Set.toFinite A
  rw [← hfin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top ν {x})]
  exact congrArg ENNReal.ofReal (h x)

private lemma uniformOn_singleton_real {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set α) (a : α) [Decidable (a ∈ S)] :
    (uniformOn S).real {a} = if a ∈ S then (S.ncard : ℝ)⁻¹ else 0 := by
  classical
  have hfinS : S.Finite := Set.toFinite S
  have hfinU : ({a} : Set α).Finite := Set.finite_singleton a
  have hfinSU : (S ∩ {a}).Finite := hfinS.inter_of_left _
  rw [measureReal_def]
  conv_lhs => rw [← hfinS.coe_toFinset, ← hfinU.coe_toFinset]
  rw [ProbabilityTheory.uniformOn_apply_finset,
    show #(hfinS.toFinset ∩ hfinU.toFinset) = (S ∩ {a}).ncard by
      rw [(Set.Finite.toFinset_inter hfinS hfinU (h := hfinSU)).symm,
        ← Set.ncard_eq_toFinset_card _ hfinSU],
    Set.ncard_eq_toFinset_card _ hfinS]
  by_cases ha : a ∈ S
  · rw [show S ∩ {a} = {a} by ext x; simp [ha], Set.ncard_singleton, Nat.cast_one,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]; simp [ha]
  · rw [show S ∩ {a} = ∅ by ext x; simp [ha], Set.ncard_empty]; simp [ha]

private lemma simpleGraph_map_one {V : Type*} (G : SimpleGraph V) :
    G.map (1 : Equiv.Perm V).toEmbedding = G := by
  ext u v; simp

private lemma simpleGraph_map_perm_mul {V : Type*} (G : SimpleGraph V) (σ τ : Equiv.Perm V) :
    (G.map σ.toEmbedding).map τ.toEmbedding = G.map (τ * σ).toEmbedding := by
  rw [SimpleGraph.map_map]; rfl

private lemma simpleGraph_map_perm_inv_mul {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    (G.map σ.toEmbedding).map σ⁻¹.toEmbedding = G := by
  rw [simpleGraph_map_perm_mul, inv_mul_cancel, simpleGraph_map_one]

private lemma simpleGraph_map_perm_mul_inv {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    (G.map σ⁻¹.toEmbedding).map σ.toEmbedding = G := by
  rw [simpleGraph_map_perm_mul, mul_inv_cancel, simpleGraph_map_one]

private lemma simpleGraph_map_perm_sup {V : Type*} (A B : SimpleGraph V) (σ : Equiv.Perm V) :
    (A ⊔ B).map σ.toEmbedding = A.map σ.toEmbedding ⊔ B.map σ.toEmbedding := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj, Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨a, b, h | h, rfl, rfl⟩; exacts [Or.inl ⟨a, b, h, rfl, rfl⟩,
      Or.inr ⟨a, b, h, rfl, rfl⟩],
    by rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
       exacts [⟨a, b, Or.inl h, rfl, rfl⟩, ⟨a, b, Or.inr h, rfl, rfl⟩]⟩

private lemma simpleGraph_map_perm_sdiff {V : Type*} (A B : SimpleGraph V) (σ : Equiv.Perm V) :
    (A \ B).map σ.toEmbedding = A.map σ.toEmbedding \ B.map σ.toEmbedding := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sdiff_adj, Equiv.toEmbedding_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ⟨hA, hB⟩, rfl, rfl⟩
    exact ⟨⟨a, b, hA, rfl, rfl⟩, fun ⟨a', b', hB', ha, hb⟩ ↦
      hB ((σ.injective ha) ▸ (σ.injective hb) ▸ hB')⟩
  · rintro ⟨⟨a, b, hA, rfl, rfl⟩, hnB⟩
    exact ⟨a, b, ⟨hA, fun hB ↦ hnB ⟨a, b, hB, rfl, rfl⟩⟩, rfl, rfl⟩

private lemma simpleGraph_map_perm_edgeSet_ncard {V : Type*} (G : SimpleGraph V)
    (σ : Equiv.Perm V) : (G.map σ.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective G.edgeSet σ.toEmbedding.sym2Map.injective

private lemma simpleGraph_map_perm_disjoint {V : Type*} {A B : SimpleGraph V}
    (h : Disjoint A.edgeSet B.edgeSet) (σ : Equiv.Perm V) :
    Disjoint (A.map σ.toEmbedding).edgeSet (B.map σ.toEmbedding).edgeSet := by
  rw [SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_map]
  exact Set.disjoint_image_of_injective (Sym2.map.injective σ.injective) h

private lemma simpleGraph_edgeSet_disjoint_sdiff {V : Type*} (A B : SimpleGraph V) :
    Disjoint (A \ B).edgeSet B.edgeSet := by
  rw [edgeSet_sdiff_eq]; exact disjoint_sdiff_self_left

private lemma simpleGraph_sup_sdiff_of_le {V : Type*} {S H : SimpleGraph V} (hSH : S ≤ H) :
    S ⊔ (H \ S) = H := by
  ext u v; simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
  exact ⟨fun h ↦ h.elim (fun hs ↦ hSH hs) (fun hs ↦ hs.1),
    fun h ↦ by by_cases hs : S.Adj u v <;> [exact Or.inl hs; exact Or.inr ⟨h, hs⟩]⟩

private lemma simpleGraph_sup_sdiff_eq_sup {V : Type*} {K S G₀ : SimpleGraph V}
    (hdisj : Disjoint K.edgeSet S.edgeSet) : (S ⊔ K ⊔ G₀) \ S = K ⊔ (G₀ \ S) := by
  ext u v; simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
  refine ⟨fun ⟨h, hns⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (hs | hk) | hg
    exacts [absurd hs hns, Or.inl hk, Or.inr ⟨hg, hns⟩]
  · rcases h with hk | ⟨hg, hns⟩
    · exact ⟨Or.inl (Or.inr hk), fun hs ↦ Set.disjoint_left.mp hdisj
        ((SimpleGraph.mem_edgeSet K).mpr hk) ((SimpleGraph.mem_edgeSet S).mpr hs)⟩
    · exact ⟨Or.inr hg, hns⟩

private lemma simpleGraph_sdiff_edgeSet_ncard {V : Type*} [Finite V] {A B : SimpleGraph V}
    (hAB : A ≤ B) : (B \ A).edgeSet.ncard = B.edgeSet.ncard - A.edgeSet.ncard := by
  rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hAB) (Set.toFinite _)]

private lemma uniformOn_perm_pair_orbit_card {V : Type*} (A B A₀ B₀ : SimpleGraph V)
    (hex : ∃ σ₀ : Equiv.Perm V, A.map σ₀.toEmbedding = A₀ ∧ B.map σ₀.toEmbedding = B₀) :
    Nat.card {σ : Equiv.Perm V | A.map σ.toEmbedding = A₀ ∧ B.map σ.toEmbedding = B₀} =
      Nat.card {α : Equiv.Perm V | A.map α.toEmbedding = A ∧ B.map α.toEmbedding = B} := by
  obtain ⟨σ₀, hA₀, hB₀⟩ := hex
  refine Nat.card_congr
    { toFun := fun σ ↦ ⟨σ₀⁻¹ * σ.1, ?_⟩
      invFun := fun α ↦ ⟨σ₀ * α.1, ?_⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  · exact ⟨by rw [← simpleGraph_map_perm_mul, σ.2.1, ← hA₀, simpleGraph_map_perm_inv_mul],
      by rw [← simpleGraph_map_perm_mul, σ.2.2, ← hB₀, simpleGraph_map_perm_inv_mul]⟩
  · exact ⟨by rw [← simpleGraph_map_perm_mul, α.2.1, hA₀],
      by rw [← simpleGraph_map_perm_mul, α.2.2, hB₀]⟩

private lemma uniformOn_univ_map_const_fiber {α β : Type*} [Fintype α] [Nonempty α] [Finite β]
    [DecidableEq β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (T : Set β) (hTne : T.Nonempty) (f : α → β)
    (himg : Set.range f = T) (c : ℕ) (hc : 0 < c)
    (hfib : ∀ b ∈ T, #{a : α | f a = b} = c) :
    (uniformOn (Set.univ : Set α)).map f = uniformOn T := by
  classical
  have hfinT : T.Finite := Set.toFinite T
  let _ := ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ
    ⟨Classical.arbitrary α, trivial⟩
  let _ := ProbabilityTheory.isProbabilityMeasure_uniformOn hfinT hTne
  have hcard : Fintype.card α = T.ncard * c := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := hfinT.toFinset) fun x _ ↦ (Set.Finite.mem_toFinset _).mpr (himg ▸ Set.mem_range_self x)
    rwa [Finset.card_univ,
      Finset.sum_congr rfl fun b hb ↦ hfib b ((Set.Finite.mem_toFinset _).mp hb),
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinT] at hsum
  refine measure_eq_of_real_singleton_eq fun b ↦ ?_
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    ← measureReal_def, uniformOn_singleton_real]
  have hpre : (uniformOn (Set.univ : Set α)).real (f ⁻¹' {b}) =
      ((Finset.univ.filter fun a : α ↦ f a = b).card : ℝ) / (Fintype.card α : ℝ) := by
    have hfinP : (f ⁻¹' {b}).Finite := Set.toFinite _
    have htf : (Finset.univ.filter fun a : α ↦ f a = b) = hfinP.toFinset := by ext a; simp
    rw [measureReal_def, ← hfinP.coe_toFinset, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp_rw [← measureReal_def, uniformOn_singleton_real]
    simp only [Set.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Set.ncard_univ,
      Nat.card_eq_fintype_card, div_eq_mul_inv, htf]
  rw [hpre]
  by_cases hb : b ∈ T
  · have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    simp only [hb, ↓reduceIte, hfib b hb, hcard, Nat.cast_mul]; field_simp [hcR]
  · have hemp : (Finset.univ.filter fun a : α ↦ f a = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a _ hfa
      exact hb (hfa ▸ himg ▸ Set.mem_range_self a)
    simp [hb, hemp]

/-! ### 1. Planted $S^c$-Graph Model (`defn:planted-graph-cut`) -/

/-- Cut noise edge probabilities on `Sym2 (Fin n)`: `0` on edges of `S` and `p` elsewhere. -/
noncomputable def cutNoiseProb {n : ℕ} (S : SimpleGraph (Fin n)) (p : unitInterval) :
    Sym2 (Fin n) → unitInterval :=
  fun e ↦ by classical exact if e ∈ S.edgeSet then 0 else p

lemma cutNoiseProb_def {n : ℕ} (S : SimpleGraph (Fin n)) (p : unitInterval) (e : Sym2 (Fin n))
    [Decidable (e ∈ S.edgeSet)] :
    cutNoiseProb S p e = if e ∈ S.edgeSet then 0 else p := by
  classical
  dsimp only [cutNoiseProb]; split_ifs <;> simp

lemma cutNoiseProb_of_mem {n : ℕ} {S : SimpleGraph (Fin n)} (p : unitInterval)
    {e : Sym2 (Fin n)} (he : e ∈ S.edgeSet) : cutNoiseProb S p e = 0 := by
  classical
  simp [cutNoiseProb_def, he]

lemma cutNoiseProb_of_notMem {n : ℕ} {S : SimpleGraph (Fin n)} (p : unitInterval)
    {e : Sym2 (Fin n)} (he : e ∉ S.edgeSet) : cutNoiseProb S p e = p := by
  classical
  simp [cutNoiseProb_def, he]

/-- Independent Bernoulli(`p`) edge noise measure on `K_n \ S` (`defn:planted-graph-cut`). -/
noncomputable def cutNoiseMeasure (n : ℕ) (S : SimpleGraph (Fin n)) (p : unitInterval) :
    Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Fin n) (cutNoiseProb S p)

lemma cutNoiseMeasure_def (n : ℕ) (S : SimpleGraph (Fin n)) (p : unitInterval) :
    cutNoiseMeasure n S p = SimpleGraph.inhomogeneousRandomMeasure (Fin n) (cutNoiseProb S p) :=
  rfl

instance instIsProbabilityMeasureCutNoiseMeasure (n : ℕ) (S : SimpleGraph (Fin n))
    (p : unitInterval) : IsProbabilityMeasure (cutNoiseMeasure n S p) := by
  rw [cutNoiseMeasure_def]; infer_instance

private lemma cutNoiseMeasure_real_union_eq (n : ℕ) (S₀ : SimpleGraph (Fin n)) (p : unitInterval)
    {K' G : SimpleGraph (Fin n)} (hdisjK : Disjoint K'.edgeSet S₀.edgeSet) :
    (cutNoiseMeasure n S₀ p).real {B : SimpleGraph (Fin n) | K' ⊔ B = G} =
      by classical exact
        if K' ≤ G ∧ Disjoint G.edgeSet S₀.edgeSet then
          (p : ℝ) ^ (G.edgeSet.ncard - K'.edgeSet.ncard) *
            (1 - (p : ℝ)) ^ (n.choose 2 - S₀.edgeSet.ncard - G.edgeSet.ncard)
        else 0 := by
  classical
  by_cases hcond : K' ≤ G ∧ Disjoint G.edgeSet S₀.edgeSet
  · simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨hKG, hdisjG⟩ := hcond
    let U := SimpleGraph.nonDiagSym2Finset (Fin n)
    have hset : {B : SimpleGraph (Fin n) | K' ⊔ B = G} =
        {B : SimpleGraph (Fin n) |
          (∀ e ∈ G.edgeFinset \ K'.edgeFinset, e ∈ B.edgeSet) ∧
            (∀ e ∈ U \ G.edgeFinset, e ∉ B.edgeSet)} := by
      ext B
      simp only [Set.mem_ofPred_eq, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_nonDiagSym2Finset_iff, U]
      rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_sup, Set.ext_iff]
      refine ⟨fun h ↦ ⟨fun e ⟨heG, heK⟩ ↦ ((h e).mpr heG).resolve_left heK,
          fun e ⟨_, heG⟩ heB ↦ heG ((h e).mp (Or.inr heB))⟩, fun ⟨h1, h2⟩ e ↦
        ⟨fun h ↦ h.elim (fun heK ↦ SimpleGraph.edgeSet_mono hKG heK) fun heB ↦ by
            by_contra heG; exact h2 e ⟨B.not_isDiag_of_mem_edgeSet heB, heG⟩ heB,
          fun heG ↦ if heK : e ∈ K'.edgeSet then Or.inl heK else Or.inr (h1 e ⟨heG, heK⟩)⟩⟩
    rw [measureReal_def, cutNoiseMeasure_def, hset, SimpleGraph.inhomogeneousRandomMeasure_cylinder
      (cutNoiseProb S₀ p)
      (fun e he ↦
        G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1))
      (fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp he).1)
      (Finset.disjoint_left.mpr fun e he1 he2 ↦
        (Finset.mem_sdiff.mp he2).2 (Finset.mem_sdiff.mp he1).1)]
    have hKsub : K'.edgeFinset ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hKG (SimpleGraph.mem_edgeFinset.mp he))
    have hSsub : S₀.edgeFinset ⊆ U \ G.edgeFinset := fun e he ↦
      Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (S₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)), fun heG ↦
        Set.disjoint_left.mp hdisjG (SimpleGraph.mem_edgeFinset.mp heG)
          (SimpleGraph.mem_edgeFinset.mp he)⟩
    have hGsub : G.edgeFinset ⊆ U := fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
      (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    have hprod1 : (∏ e ∈ G.edgeFinset \ K'.edgeFinset, (cutNoiseProb S₀ p e : ℝ)) =
        (p : ℝ) ^ (G.edgeSet.ncard - K'.edgeSet.ncard) := by
      rw [Finset.prod_congr rfl fun e he ↦ congrArg Subtype.val (cutNoiseProb_of_notMem p
          fun heS ↦ Set.disjoint_left.mp hdisjG
            (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1) heS),
        Finset.prod_const, Finset.card_sdiff_of_subset hKsub, ← Set.ncard_coe_finset,
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset]
    have hprodS : (∏ e ∈ S₀.edgeFinset, (1 - (cutNoiseProb S₀ p e : ℝ))) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        simp [cutNoiseProb_of_mem p (SimpleGraph.mem_edgeFinset.mp he)]
    have hprodC : (∏ e ∈ (U \ G.edgeFinset) \ S₀.edgeFinset,
        (1 - (cutNoiseProb S₀ p e : ℝ))) =
        (1 - (p : ℝ)) ^ (n.choose 2 - S₀.edgeSet.ncard - G.edgeSet.ncard) := by
      rw [Finset.prod_congr rfl fun e he ↦ by
          rw [cutNoiseProb_of_notMem p fun h ↦
            (Finset.mem_sdiff.mp he).2 (SimpleGraph.mem_edgeFinset.mpr h)],
        Finset.prod_const, Finset.card_sdiff_of_subset hSsub, Finset.card_sdiff_of_subset hGsub,
        SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin, ← Set.ncard_coe_finset,
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset]
      congr 1; omega
    have hprod2 : (∏ e ∈ U \ G.edgeFinset, (1 - (cutNoiseProb S₀ p e : ℝ))) =
        (1 - (p : ℝ)) ^ (n.choose 2 - S₀.edgeSet.ncard - G.edgeSet.ncard) := by
      rw [← Finset.prod_sdiff hSsub, hprodC, hprodS, mul_one]
    rw [hprod1, hprod2, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 _)
      (pow_nonneg (sub_nonneg.mpr p.2.2) _))]
  · simp only [hcond, ↓reduceIte]
    have hfin : {B : SimpleGraph (Fin n) | K' ⊔ B = G}.Finite := Set.toFinite _
    rw [← hfin.coe_toFinset, measureReal_def, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hBG : K' ⊔ B = G := (Set.Finite.mem_toFinset hfin).mp hB
    have hnot : ¬ B.edgeSet ⊆ (S₀.edgeSet)ᶜ := by
      rw [Set.subset_compl_iff_disjoint_right]
      intro hdisjB; apply hcond; refine ⟨hBG ▸ le_sup_left, ?_⟩
      rw [← hBG, SimpleGraph.edgeSet_sup]; exact Disjoint.union_left hdisjK hdisjB
    rw [← measureReal_def, cutNoiseMeasure_def,
      SimpleGraph.inhomogeneousRandomMeasure_real_singleton,
      SimpleGraph.inhomogeneousWeight_eq_zero_of_not_subset (allowed := (S₀.edgeSet)ᶜ)
        (fun e _ he ↦ cutNoiseProb_of_mem p (by simpa using he)) hnot]

lemma cutNoiseMeasure_real_singleton (n : ℕ) (S : SimpleGraph (Fin n)) (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    (cutNoiseMeasure n S p).real {G} =
      by classical exact
        if Disjoint G.edgeSet S.edgeSet then
          (p : ℝ) ^ G.edgeSet.ncard *
            (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G.edgeSet.ncard)
        else 0 := by
  have hset : ({G} : Set (SimpleGraph (Fin n))) = {B : SimpleGraph (Fin n) | (⊥ : _) ⊔ B = G} := by
    ext B; simp [eq_comm]
  rw [hset, cutNoiseMeasure_real_union_eq n S p (by simp)]
  by_cases h : Disjoint G.edgeSet S.edgeSet <;> simp [h, bot_le, SimpleGraph.edgeSet_bot]

lemma cutNoiseMeasure_cylinder_ge (n : ℕ) {S K : SimpleGraph (Fin n)} (p : unitInterval)
    (hdisj : Disjoint K.edgeSet S.edgeSet) :
    (cutNoiseMeasure n S p).real {G : SimpleGraph (Fin n) | K ≤ G} =
      (p : ℝ) ^ K.edgeSet.ncard := by
  classical
  have hset : {G : SimpleGraph (Fin n) | K ≤ G} =
      {G : SimpleGraph (Fin n) | (∀ e ∈ K.edgeFinset, e ∈ G.edgeSet) ∧
        (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∉ G.edgeSet)} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      and_true, SimpleGraph.mem_edgeFinset]
    exact ⟨fun hKG e heK ↦ SimpleGraph.edgeSet_mono hKG heK,
      fun h ↦ SimpleGraph.edgeSet_subset_edgeSet.mp fun e he ↦ h e he⟩
  rw [measureReal_def, cutNoiseMeasure_def, hset, SimpleGraph.inhomogeneousRandomMeasure_cylinder
    (cutNoiseProb S p) (fun e he ↦ K.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    (fun e he ↦ (Finset.notMem_empty e he).elim) (Finset.disjoint_empty_right _)]
  have hprod : (∏ e ∈ K.edgeFinset, (cutNoiseProb S p e : ℝ)) = (p : ℝ) ^ K.edgeSet.ncard := by
    rw [Finset.prod_congr rfl fun e he ↦ congrArg Subtype.val (cutNoiseProb_of_notMem p
        fun h ↦ Set.disjoint_left.mp hdisj (SimpleGraph.mem_edgeFinset.mp he) h),
      Finset.prod_const, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [Finset.prod_empty, mul_one, hprod, ENNReal.toReal_ofReal (pow_nonneg p.2.1 _)]

lemma map_sdiff_binomialRandom_eq_cutNoiseMeasure (n : ℕ) (S : SimpleGraph (Fin n))
    (p : unitInterval) :
    (G(Fin n, p)).map (fun G ↦ G \ S) = cutNoiseMeasure n S p := by
  classical
  refine measure_eq_of_real_singleton_eq fun G ↦ ?_
  rw [cutNoiseMeasure_real_singleton, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton G)]
  by_cases hdisj : Disjoint G.edgeSet S.edgeSet
  · simp only [hdisj, ↓reduceIte]
    let U := SimpleGraph.nonDiagSym2Finset (Fin n)
    have hpre : (fun B : SimpleGraph (Fin n) ↦ B \ S) ⁻¹' {G} =
        {B : SimpleGraph (Fin n) | (∀ e ∈ G.edgeFinset, e ∈ B.edgeSet) ∧
          (∀ e ∈ U \ (G.edgeFinset ∪ S.edgeFinset), e ∉ B.edgeSet)} := by
      ext B
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_nonDiagSym2Finset_iff, U]
      rw [← SimpleGraph.edgeSet_inj, edgeSet_sdiff_eq, Set.ext_iff]
      exact ⟨fun h ↦ ⟨fun e heG ↦ ((h e).mpr heG).1, fun e ⟨_, hnot⟩ heB ↦
          hnot (Or.inl ((h e).mp ⟨heB, fun hs ↦ hnot (Or.inr hs)⟩))⟩,
        fun ⟨hG, hB⟩ e ↦ ⟨fun ⟨heB, heS⟩ ↦ by
            by_contra heG; exact hB e ⟨B.not_isDiag_of_mem_edgeSet heB, fun h ↦ h.elim heG heS⟩ heB,
          fun heG ↦ ⟨hG e heG, fun heS ↦ Set.disjoint_left.mp hdisj heG heS⟩⟩⟩
    rw [hpre, ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom,
      SimpleGraph.inhomogeneousRandomMeasure_cylinder (fun _ ↦ p)
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
        (fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp he).1)
        (Finset.disjoint_left.mpr fun e heG he2 ↦
          (Finset.mem_sdiff.mp he2).2 (Finset.mem_union_left _ heG))]
    have hGsub : G.edgeFinset ⊆ U := fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
      (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    have hSsub : S.edgeFinset ⊆ U := fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
      (S.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    have hdisjFin : Disjoint G.edgeFinset S.edgeFinset := Finset.disjoint_left.mpr fun e heG heS ↦
      Set.disjoint_left.mp hdisj (SimpleGraph.mem_edgeFinset.mp heG)
        (SimpleGraph.mem_edgeFinset.mp heS)
    rw [Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.union_subset hGsub hSsub),
      Finset.card_union_of_disjoint hdisjFin, SimpleGraph.card_nonDiagSym2Finset,
      Fintype.card_fin, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 _)
        (pow_nonneg (sub_nonneg.mpr p.2.2) _))]
    congr 2; omega
  · simp only [hdisj, ↓reduceIte]
    rw [show (fun B : SimpleGraph (Fin n) ↦ B \ S) ⁻¹' {G} = ∅ by
      ext B; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hdisj (h ▸ simpleGraph_edgeSet_disjoint_sdiff B S)]
    simp

/-- Isomorphic copies of `H \ S` fixing a copy `S₀` of `S` (`defn:planted-graph-cut`). -/
def graphCutCopies {n : ℕ} (H S S₀ : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {K' : SimpleGraph (Fin n) |
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = S₀ ∧ (H \ S).map σ.toEmbedding = K'}

lemma graphCutCopies_def {n : ℕ} (H S S₀ : SimpleGraph (Fin n)) :
    graphCutCopies H S S₀ =
      {K' : SimpleGraph (Fin n) |
        ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = S₀ ∧ (H \ S).map σ.toEmbedding = K'} :=
  rfl

@[simp]
lemma mem_graphCutCopies_iff {n : ℕ} {H S S₀ K' : SimpleGraph (Fin n)} :
    K' ∈ graphCutCopies H S S₀ ↔
      ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = S₀ ∧ (H \ S).map σ.toEmbedding = K' :=
  Iff.rfl

lemma perm_of_mem_isoCopies {n : ℕ} {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) :
    ∃ π : Equiv.Perm (Fin n), S.map π.toEmbedding = S₀ := by
  obtain ⟨iso⟩ := mem_isoCopies_iff.mp hS₀
  refine ⟨iso.toEquiv, ?_⟩
  ext u v; simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact iso.map_rel_iff.mpr hab,
    fun huv ↦ ⟨iso.symm u, iso.symm v, iso.symm.map_rel_iff.mpr huv,
      iso.apply_symm_apply u, iso.apply_symm_apply v⟩⟩

lemma graphCutCopies_nonempty_of_mem_isoCopies {n : ℕ} (H : SimpleGraph (Fin n))
    {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) :
    (graphCutCopies H S S₀).Nonempty := by
  obtain ⟨π, hπ⟩ := perm_of_mem_isoCopies hS₀
  exact ⟨(H \ S).map π.toEmbedding, π, hπ, rfl⟩

lemma sdiff_mem_graphCutCopies {n : ℕ} (H S : SimpleGraph (Fin n)) :
    H \ S ∈ graphCutCopies H S S := by
  rw [mem_graphCutCopies_iff]
  exact ⟨1, simpleGraph_map_one S, simpleGraph_map_one (H \ S)⟩

lemma disjoint_of_mem_graphCutCopies {n : ℕ} {H S S₀ K' : SimpleGraph (Fin n)}
    (hK' : K' ∈ graphCutCopies H S S₀) : Disjoint K'.edgeSet S₀.edgeSet := by
  obtain ⟨π, rfl, rfl⟩ := mem_graphCutCopies_iff.mp hK'
  exact simpleGraph_map_perm_disjoint (simpleGraph_edgeSet_disjoint_sdiff H S) π

lemma ncard_of_mem_graphCutCopies {n : ℕ} {H S S₀ K' : SimpleGraph (Fin n)}
    (hK' : K' ∈ graphCutCopies H S S₀) : K'.edgeSet.ncard = (H \ S).edgeSet.ncard := by
  obtain ⟨π, _, rfl⟩ := mem_graphCutCopies_iff.mp hK'
  exact simpleGraph_map_perm_edgeSet_ncard (H \ S) π

/-- Joint distribution `(K*, K* ⊔ G₀')` of the planted `S₀^c`-graph model
(`defn:planted-graph-cut`, `appendix_iz.tex:407-410`). -/
noncomputable def plantedGraphCutJoint (n : ℕ) (H S S₀ : SimpleGraph (Fin n))
    (p : unitInterval) : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
  ((uniformOn (graphCutCopies H S S₀)).prod (cutNoiseMeasure n S₀ p)).map (fun ω ↦ (ω.1, ω.1 ⊔ ω.2))

lemma plantedGraphCutJoint_def (n : ℕ) (H S S₀ : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedGraphCutJoint n H S S₀ p =
      ((uniformOn (graphCutCopies H S S₀)).prod (cutNoiseMeasure n S₀ p)).map
        (fun ω ↦ (ω.1, ω.1 ⊔ ω.2)) :=
  rfl

lemma isProbabilityMeasure_plantedGraphCutJoint (n : ℕ) (H : SimpleGraph (Fin n))
    {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) (p : unitInterval) :
    IsProbabilityMeasure (plantedGraphCutJoint n H S S₀ p) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    (graphCutCopies_nonempty_of_mem_isoCopies H hS₀)
  rw [plantedGraphCutJoint_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

@[simp]
lemma plantedGraphCutJoint_real_singleton (n : ℕ) (H : SimpleGraph (Fin n))
    {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) (p : unitInterval)
    (K' G : SimpleGraph (Fin n))
    [Decidable (K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G ∧ Disjoint G.edgeSet S₀.edgeSet)] :
    (plantedGraphCutJoint n H S S₀ p).real {(K', G)} =
      if K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G ∧ Disjoint G.edgeSet S₀.edgeSet then
        ((graphCutCopies H S S₀).ncard : ℝ)⁻¹ *
          (p : ℝ) ^ (G.edgeSet.ncard - (H \ S).edgeSet.ncard) *
          (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G.edgeSet.ncard)
      else 0 := by
  classical
  let _ := ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    (graphCutCopies_nonempty_of_mem_isoCopies H hS₀)
  have hpre : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ (ω.1, ω.1 ⊔ ω.2)) ⁻¹'
      {(K', G)} = ({K'} : Set _) ×ˢ {B : SimpleGraph (Fin n) | K' ⊔ B = G} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
  rw [plantedGraphCutJoint_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    uniformOn_singleton_real]
  obtain ⟨iso⟩ := mem_isoCopies_iff.mp hS₀
  have hScard : S₀.edgeSet.ncard = S.edgeSet.ncard := (iso_edgeSet_ncard_eq iso).symm
  by_cases hcond : K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G ∧ Disjoint G.edgeSet S₀.edgeSet
  · rw [cutNoiseMeasure_real_union_eq n S₀ p (disjoint_of_mem_graphCutCopies hcond.1)]
    simp only [hcond, and_self, ↓reduceIte, ncard_of_mem_graphCutCopies hcond.1, hScard, mul_assoc]
  · simp only [hcond, ↓reduceIte]
    by_cases hK' : K' ∈ graphCutCopies H S S₀
    · rw [cutNoiseMeasure_real_union_eq n S₀ p (disjoint_of_mem_graphCutCopies hK')]
      simp only [hK', ↓reduceIte]
      split_ifs with h1
      · exact absurd ⟨hK', h1⟩ hcond
      · rw [mul_zero]
    · simp only [hK', ↓reduceIte, zero_mul]

/-- Finite set of isomorphic copies of `H \ S` compatible with `S₀` inside `G`. -/
noncomputable def cutPosteriorSubgraphs (n : ℕ) (H S S₀ G : SimpleGraph (Fin n)) :
    Finset (SimpleGraph (Fin n)) :=
  by classical exact Finset.univ.filter (fun K' ↦ K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G)

lemma cutPosteriorSubgraphs_def (n : ℕ) (H S S₀ G : SimpleGraph (Fin n))
    [DecidablePred (fun K' : SimpleGraph (Fin n) ↦ K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G)] :
    cutPosteriorSubgraphs n H S S₀ G =
      Finset.univ.filter (fun K' ↦ K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G) := by
  classical
  dsimp only [cutPosteriorSubgraphs]; congr 1

@[simp]
lemma mem_cutPosteriorSubgraphs_iff {n : ℕ} {H S S₀ G K' : SimpleGraph (Fin n)} :
    K' ∈ cutPosteriorSubgraphs n H S S₀ G ↔ K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G := by
  classical
  simp [cutPosteriorSubgraphs_def]

/-- Number of compatible copies of `H \ S` inside `G`. -/
noncomputable def cutPosteriorCount (n : ℕ) (H S S₀ G : SimpleGraph (Fin n)) : ℕ :=
  (cutPosteriorSubgraphs n H S S₀ G).card

lemma cutPosteriorCount_def (n : ℕ) (H S S₀ G : SimpleGraph (Fin n)) :
    cutPosteriorCount n H S S₀ G = (cutPosteriorSubgraphs n H S S₀ G).card := rfl

/-- Posterior mean vector `E[1_{K*} | G]` in the planted `S₀^c`-graph model. -/
noncomputable def cutPosteriorMeanVec (n : ℕ) (H S S₀ G : SimpleGraph (Fin n)) :
    EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) :=
  ((cutPosteriorCount n H S S₀ G : ℝ))⁻¹ •
    ∑ K' ∈ cutPosteriorSubgraphs n H S S₀ G, graphIndicatorVec n K'

lemma cutPosteriorMeanVec_def (n : ℕ) (H S S₀ G : SimpleGraph (Fin n)) :
    cutPosteriorMeanVec n H S S₀ G =
      ((cutPosteriorCount n H S S₀ G : ℝ))⁻¹ •
        ∑ K' ∈ cutPosteriorSubgraphs n H S S₀ G, graphIndicatorVec n K' := rfl

/-- Normalized MMSE of the planted `S^c`-graph problem (`defn:planted-graph-cut`,
`appendix_iz.tex:409`). -/
noncomputable def plantedGraphCutMMSE (n : ℕ) (H S : SimpleGraph (Fin n)) (p : unitInterval) :
    ℝ :=
  (1 / ((H \ S).edgeSet.ncard : ℝ)) * ∫ ω,
    ‖graphIndicatorVec n ω.1 - (plantedGraphCutJoint n H S S p)[fun ω' ↦
      graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2
    ∂(plantedGraphCutJoint n H S S p)

lemma plantedGraphCutMMSE_def (n : ℕ) (H S : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedGraphCutMMSE n H S p =
      (1 / ((H \ S).edgeSet.ncard : ℝ)) * ∫ ω,
        ‖graphIndicatorVec n ω.1 - (plantedGraphCutJoint n H S S p)[fun ω' ↦
          graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2
        ∂(plantedGraphCutJoint n H S S p) := rfl

lemma plantedGraphCutMMSE_nonneg (n : ℕ) (H S : SimpleGraph (Fin n)) (p : unitInterval) :
    0 ≤ plantedGraphCutMMSE n H S p :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

lemma plantedGraphCutJoint_condExp_ae_eq (n : ℕ) (H : SimpleGraph (Fin n))
    {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) (p : unitInterval) :
    (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ cutPosteriorMeanVec n H S S₀ ω.2) =ᵐ[
        plantedGraphCutJoint n H S S₀ p]
      (plantedGraphCutJoint n H S S₀ p)[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  classical
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H hS₀ p
  have hmY : Measurable
      (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    measurable_snd
  let _ : SigmaFinite ((plantedGraphCutJoint n H S S₀ p).trim hmY.comap_le) := inferInstance
  refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hmY
    Integrable.of_finite Integrable.of_finite ?_ fun G₀ ↦ ?_
  · exact ((StronglyMeasurable.of_discrete (f := cutPosteriorMeanVec n H S S₀)).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        Measurable[MeasurableSpace.comap Prod.snd inferInstance] Prod.snd)).aestronglyMeasurable
  · by_cases hdisj : Disjoint G₀.edgeSet S₀.edgeSet
    · let c : ℝ := ((graphCutCopies H S S₀).ncard : ℝ)⁻¹ *
        (p : ℝ) ^ (G₀.edgeSet.ncard - (H \ S).edgeSet.ncard) *
        (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G₀.edgeSet.ncard)
      have hfib : ∀ (g : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
            EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n))))),
          ∫ ω in Prod.snd ⁻¹' {G₀}, g ω ∂(plantedGraphCutJoint n H S S₀ p) =
            ∑ K' ∈ cutPosteriorSubgraphs n H S S₀ G₀, c • g (K', G₀) := fun g ↦ by
        rw [← integral_indicator ((measurableSet_singleton G₀).preimage hmY),
          integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
        have hterm : ∀ K' : SimpleGraph (Fin n),
            (∑ B : SimpleGraph (Fin n), (plantedGraphCutJoint n H S S₀ p).real {(K', B)} •
              (Prod.snd ⁻¹' ({G₀} : Set (SimpleGraph (Fin n)))).indicator g (K', B)) =
              if K' ∈ cutPosteriorSubgraphs n H S S₀ G₀ then c • g (K', G₀) else 0 := fun K' ↦ by
          rw [Finset.sum_eq_single G₀ (fun B _ hne ↦ by simp [Set.indicator_of_notMem
            (show (K', B) ∉ Prod.snd ⁻¹' ({G₀} : Set _) from fun h ↦ hne h)])
            (fun h ↦ absurd (Finset.mem_univ G₀) h)]
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
          rw [plantedGraphCutJoint_real_singleton n H hS₀]
          by_cases hK' : K' ∈ graphCutCopies H S S₀ ∧ K' ≤ G₀
          · simp [hK', hdisj, c]
          · simp only [mem_cutPosteriorSubgraphs_iff, hK', ↓reduceIte]
            split_ifs with h1
            · exact absurd ⟨h1.1, h1.2.1⟩ hK'
            · simp
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hfib, hfib]
      simp only [cutPosteriorMeanVec_def, ← Finset.sum_smul]
      by_cases hcnt : cutPosteriorCount n H S S₀ G₀ = 0
      · simp [Finset.card_eq_zero.mp hcnt]
      · have hsum_c : (∑ _K' ∈ cutPosteriorSubgraphs n H S S₀ G₀, c) =
            (cutPosteriorCount n H S S₀ G₀ : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul, cutPosteriorCount_def]
        have hcntR : (cutPosteriorCount n H S S₀ G₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcnt
        rw [hsum_c, smul_smul, show (cutPosteriorCount n H S S₀ G₀ : ℝ) * c *
            ((cutPosteriorCount n H S S₀ G₀ : ℝ))⁻¹ = c from by field_simp [hcntR],
          Finset.smul_sum]
    · have hzero : ∀ (g : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
            EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n))))),
          ∫ ω in Prod.snd ⁻¹' {G₀}, g ω ∂(plantedGraphCutJoint n H S S₀ p) = 0 := fun g ↦ by
        rw [← integral_indicator ((measurableSet_singleton G₀).preimage hmY),
          integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun K' _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
        by_cases hB : B = G₀
        · subst hB
          rw [plantedGraphCutJoint_real_singleton n H hS₀]
          split_ifs with h1
          · exact absurd h1.2.2 hdisj
          · simp
        · simp [Set.indicator_of_notMem (show (K', B) ∉ Prod.snd ⁻¹' ({G₀} : Set _) from
            fun h ↦ hB (Set.mem_singleton_iff.mp h))]
      rw [hzero, hzero]

private lemma memLp_graphIndicatorVec {α : Type*} {n : ℕ} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → SimpleGraph (Fin n)) :
    MemLp (fun ω ↦ graphIndicatorVec n (f ω)) 2 μ := by
  classical
  refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
    (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) (ae_of_all μ fun ω ↦ ?_)
  have hsq : ‖graphIndicatorVec n (f ω)‖ ^ 2 ≤
      (Fintype.card (BooleanFunction.GraphEdge (Fin n)) : ℝ) ^ 2 := by
    rw [graphIndicatorVec_def, norm_sq_indicatorVec]
    exact_mod_cast (Finset.card_le_univ (graphEdgeFinset (f ω))).trans
      (Nat.le_self_pow (by decide) _)
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

lemma plantedGraphCutJoint_ae_mem (n : ℕ) (H : SimpleGraph (Fin n))
    {S S₀ : SimpleGraph (Fin n)} (hS₀ : S₀ ∈ isoCopies S) (p : unitInterval) :
    ∀ᵐ ω ∂(plantedGraphCutJoint n H S S₀ p),
      ω.1 ∈ graphCutCopies H S S₀ ∧ ω.1 ≤ ω.2 ∧ Disjoint ω.2.edgeSet S₀.edgeSet := by
  classical
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H hS₀ p
  rw [ae_iff]
  have hfin : {ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
      ¬ (ω.1 ∈ graphCutCopies H S S₀ ∧ ω.1 ≤ ω.2 ∧ Disjoint ω.2.edgeSet S₀.edgeSet)}.Finite :=
    Set.toFinite _
  rw [← hfin.coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  have hnot : ¬ (ω.1 ∈ graphCutCopies H S S₀ ∧ ω.1 ≤ ω.2 ∧ Disjoint ω.2.edgeSet S₀.edgeSet) :=
    (Set.Finite.mem_toFinset hfin).mp hω
  have hr : (plantedGraphCutJoint n H S S₀ p).real {ω} = 0 := by
    change (plantedGraphCutJoint n H S S₀ p).real {(ω.1, ω.2)} = 0
    rw [plantedGraphCutJoint_real_singleton n H hS₀]
    split_ifs; rfl
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
  exact hr.elim id fun htop ↦ absurd htop (measure_ne_top _ _)

private lemma plantedGraphCutJoint_norm_sq_integral {n : ℕ} {H S S₀ : SimpleGraph (Fin n)}
    (hS₀ : S₀ ∈ isoCopies S) (p : unitInterval) :
    ∫ ω, ‖graphIndicatorVec n ω.1‖ ^ 2 ∂(plantedGraphCutJoint n H S S₀ p) =
      ((H \ S).edgeSet.ncard : ℝ) := by
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H hS₀ p
  have hcongr : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
      ‖graphIndicatorVec n ω.1‖ ^ 2) =ᵐ[plantedGraphCutJoint n H S S₀ p]
      fun _ ↦ ((H \ S).edgeSet.ncard : ℝ) := by
    filter_upwards [plantedGraphCutJoint_ae_mem n H hS₀ p] with ω hω
    rw [norm_sq_graphIndicatorVec, ncard_of_mem_graphCutCopies hω.1]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]

lemma plantedGraphCutMMSE_le_one (n : ℕ) (H S : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedGraphCutMMSE n H S p ≤ 1 := by
  classical
  by_cases hk : (H \ S).edgeSet.ncard = 0
  · rw [plantedGraphCutMMSE_def, hk]; simp
  · have hkpos : (0 : ℝ) < (H \ S).edgeSet.ncard := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    set μ := plantedGraphCutJoint n H S S p
    let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
    have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq
      (measurable_snd : Measurable (Prod.snd :
        SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n))).comap_le
      (memLp_graphIndicatorVec μ Prod.fst)
    rw [plantedGraphCutMMSE_def, one_div, inv_mul_le_one₀ hkpos, hpyth,
      plantedGraphCutJoint_norm_sq_integral (self_mem_isoCopies S) p]
    linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
      ‖μ[fun ω' ↦ graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖]

/-- Nishimori identity for the planted `S^c`-graph model (`appendix_iz.tex:427, 454`):
for `|H \ S| > 0`, `MMSE_{n,S}(p) = 1 - (1 / |H \ S|) E[ |K* ∩ K'| ]`. -/
theorem nishimori_plantedGraphCut {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hHS : 0 < (H \ S).edgeSet.ncard) (p : unitInterval) :
    plantedGraphCutMMSE n H S p =
      1 - (1 / ((H \ S).edgeSet.ncard : ℝ)) * ∫ ω,
        ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
          ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ)
        ∂(plantedGraphCutJoint n H S S p) := by
  classical
  set μ := plantedGraphCutJoint n H S S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  have hmY : Measurable
      (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    measurable_snd
  have hmem := memLp_graphIndicatorVec μ (Prod.fst : SimpleGraph (Fin n) × _ → _)
  have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq hmY.comap_le hmem
  have hnish := ProbabilityTheory.integral_inner_condExp_self_eq_norm_sq hmY.comap_le hmem
  have hint_eq : ∫ ω, inner ℝ (graphIndicatorVec n ω.1)
      (μ[fun ω' ↦ graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω) ∂μ =
      ∫ ω, ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
        ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [plantedGraphCutJoint_condExp_ae_eq n H (self_mem_isoCopies S) p] with ω hω
    rw [← hω, cutPosteriorMeanVec_def, inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun K' _ ↦ inner_graphIndicatorVec n ω.1 K'
  rw [plantedGraphCutMMSE_def, hpyth, ← hnish,
    plantedGraphCutJoint_norm_sq_integral (self_mem_isoCopies S) p, hint_eq]
  rw [mul_sub, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hHS.ne')]

/-! ### 2. Reduction Lemma (`lem:reduction`) -/

private lemma graphIndicatorVec_add_of_disjoint {n : ℕ} {A B : SimpleGraph (Fin n)}
    (hdisj : Disjoint A.edgeSet B.edgeSet) :
    graphIndicatorVec n (A ⊔ B) = graphIndicatorVec n A + graphIndicatorVec n B := by
  classical
  ext i
  simp only [graphIndicatorVec_def, indicatorVec_def, PiLp.add_apply, finsetIndicatorVec_def,
    graphEdgeFinset_sup, Finset.mem_union]
  set e := (Fintype.equivFin (BooleanFunction.GraphEdge (Fin n))).symm i
  by_cases hA : e ∈ graphEdgeFinset A <;> by_cases hB : e ∈ graphEdgeFinset B
  · exact absurd ((mem_graphEdgeFinset_iff B e).mp hB)
      (Set.disjoint_left.mp hdisj ((mem_graphEdgeFinset_iff A e).mp hA))
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private lemma stronglyMeasurable_comap_eq {α β E : Type*}
    [MeasurableSpace β] [TopologicalSpace E] [T2Space E] {φ : α → β} {f : α → E}
    (hf : StronglyMeasurable[MeasurableSpace.comap φ inferInstance] f)
    {a₁ a₂ : α} (h : φ a₁ = φ a₂) : f a₁ = f a₂ := by
  have happ : ∀ j : ℕ, hf.approx j a₁ = hf.approx j a₂ := fun j ↦ by
    obtain ⟨t, _, ht⟩ := @MeasureTheory.SimpleFunc.measurableSet_fiber α E
      (MeasurableSpace.comap φ inferInstance) (hf.approx j) (hf.approx j a₂)
    have hmem : a₁ ∈ φ ⁻¹' t := by
      have ha₂ : a₂ ∈ φ ⁻¹' t := by rw [ht]; rfl
      rwa [Set.mem_preimage, h]
    rw [ht] at hmem; exact hmem
  exact tendsto_nhds_unique (by simpa only [← happ] using hf.tendsto_approx a₁)
    (hf.tendsto_approx a₂)

private def edgePerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (BooleanFunction.GraphEdge (Fin n)) where
  toFun e := ⟨Sym2.map π e.1, by
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
    simpa [π.injective.eq_iff] using he'⟩
  invFun e := ⟨Sym2.map (⇑(π⁻¹)) e.1, by
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
    simpa [π⁻¹.injective.eq_iff] using he'⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

private noncomputable def permGraphVec {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n))))) :
    EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) :=
  let e := Fintype.equivFin (BooleanFunction.GraphEdge (Fin n))
  WithLp.toLp 2 (fun i ↦ v (e (edgePerm π (e.symm i))))

private lemma norm_sq_graphIndicatorVec_sub_perm {n : ℕ} (G : SimpleGraph (Fin n))
    (w : EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))))
    (π : Equiv.Perm (Fin n)) :
    ‖graphIndicatorVec n G - w‖ ^ 2 =
      ‖graphIndicatorVec n (G.map π⁻¹.toEmbedding) - permGraphVec π w‖ ^ 2 := by
  classical
  let e := Fintype.equivFin (BooleanFunction.GraphEdge (Fin n))
  have himg : ∀ x : BooleanFunction.GraphEdge (Fin n),
      x ∈ graphEdgeFinset (G.map π⁻¹.toEmbedding) ↔ edgePerm π x ∈ graphEdgeFinset G := by
    intro ⟨x', hx'⟩; induction x' using Sym2.ind with | _ a b =>
    simp only [mem_graphEdgeFinset_iff, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj,
      Equiv.toEmbedding_apply, edgePerm, Equiv.coe_fn_mk, Sym2.map_mk]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      simpa using huv
    · intro h
      exact ⟨π a, π b, h, by simp, by simp⟩
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, eq_comm]
  refine Fintype.sum_equiv (e.symm.trans ((edgePerm π).trans e)) _ _ fun i ↦ ?_
  have hc : (graphIndicatorVec n (G.map π⁻¹.toEmbedding) - permGraphVec π w) i =
      (graphIndicatorVec n G - w) (e (edgePerm π (e.symm i))) := by
    simp only [PiLp.sub_apply, graphIndicatorVec_def, indicatorVec_def, finsetIndicatorVec_def,
      permGraphVec, e, Equiv.symm_apply_apply, himg]
  change _ = _; rw [hc]; rfl

private def stabSet {n : ℕ} (S : SimpleGraph (Fin n)) : Set (Equiv.Perm (Fin n)) :=
  {σ : Equiv.Perm (Fin n) | S.map σ.toEmbedding = S}

private lemma card_perm_eq_isoCopies_mul_stab {n : ℕ} (S : SimpleGraph (Fin n)) :
    Fintype.card (Equiv.Perm (Fin n)) = (isoCopies S).ncard * (stabSet S).ncard := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding) (s := Finset.univ)
    (t := (Set.toFinite (isoCopies S)).toFinset) fun σ _ ↦
      (Set.Finite.mem_toFinset _).mpr ⟨SimpleGraph.Iso.map σ S⟩
  have hconst : ∀ T₀ ∈ (Set.toFinite (isoCopies S)).toFinset,
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T₀) =
        (stabSet S).ncard := fun T₀ hT₀ ↦ by
    obtain ⟨σ₀, hσ₀⟩ := perm_of_mem_isoCopies ((Set.Finite.mem_toFinset _).mp hT₀)
    have h1 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S.map σ.toEmbedding = T₀) =
        Nat.card {σ : Equiv.Perm (Fin n) | S.map σ.toEmbedding = T₀} := by
      rw [← Set.ncard_coe_finset, Set.ncard_def]; congr 2; ext σ; simp
    rw [h1, Set.ncard_def]
    change Nat.card {σ : Equiv.Perm (Fin n) | S.map σ.toEmbedding = T₀} =
      Nat.card {α : Equiv.Perm (Fin n) | S.map α.toEmbedding = S}
    simpa [and_self] using uniformOn_perm_pair_orbit_card S S T₀ T₀ ⟨σ₀, hσ₀, hσ₀⟩
  rwa [Finset.card_univ, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hsum

private lemma card_stab_eq_graphCutCopies_mul {n : ℕ} (H S : SimpleGraph (Fin n)) :
    (stabSet S).ncard =
      (graphCutCopies H S S).ncard *
        Nat.card {α : Equiv.Perm (Fin n) |
          S.map α.toEmbedding = S ∧ (H \ S).map α.toEmbedding = H \ S} := by
  classical
  let A₀ := (Set.toFinite (stabSet S)).toFinset
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : A₀ ↦ (H \ S).map σ.1.toEmbedding) (s := Finset.univ)
    (t := (Set.toFinite (graphCutCopies H S S)).toFinset) fun σ _ ↦
      (Set.Finite.mem_toFinset _).mpr ⟨σ.1, (Set.Finite.mem_toFinset _).mp σ.2, rfl⟩
  have hconst : ∀ L' ∈ (Set.toFinite (graphCutCopies H S S)).toFinset,
      #(Finset.univ.filter fun σ : A₀ ↦ (H \ S).map σ.1.toEmbedding = L') =
        Nat.card {α : Equiv.Perm (Fin n) |
          S.map α.toEmbedding = S ∧ (H \ S).map α.toEmbedding = H \ S} := fun L' hL' ↦ by
    obtain ⟨σ₀, hσ₀S, hσ₀K⟩ := mem_graphCutCopies_iff.mp ((Set.Finite.mem_toFinset _).mp hL')
    rw [← uniformOn_perm_pair_orbit_card S (H \ S) S L' ⟨σ₀, hσ₀S, hσ₀K⟩,
      Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun σ _ ↦ σ.1)
      (fun σ hσ ↦ ⟨(Set.Finite.mem_toFinset _).mp σ.2, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun σ ⟨h1, h2⟩ ↦ ⟨⟨σ, (Set.Finite.mem_toFinset _).mpr h1⟩, by simpa using h2, rfl⟩)
  rwa [Finset.card_univ, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hsum

private lemma uniformOn_perm_sdiff_self_real {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (H S K' : SimpleGraph (Fin n)) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
        {σ : Equiv.Perm (Fin n) | S.map σ.toEmbedding = S ∧ (H \ S).map σ.toEmbedding = K'} =
      by classical exact
        if K' ∈ graphCutCopies H S S then
          ((isoCopies S).ncard : ℝ)⁻¹ * ((graphCutCopies H S S).ncard : ℝ)⁻¹
        else 0 := by
  classical
  have hfin : {σ : Equiv.Perm (Fin n) |
      S.map σ.toEmbedding = S ∧ (H \ S).map σ.toEmbedding = K'}.Finite := Set.toFinite _
  rw [measureReal_def, ← hfin.coe_toFinset, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [← measureReal_def, uniformOn_singleton_real]
  simp only [Set.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    ← Set.ncard_eq_toFinset_card _ hfin]
  by_cases hK' : K' ∈ graphCutCopies H S S
  · simp only [hK', ↓reduceIte]
    let c₀ := Nat.card {α : Equiv.Perm (Fin n) |
      S.map α.toEmbedding = S ∧ (H \ S).map α.toEmbedding = H \ S}
    have hfib : {σ : Equiv.Perm (Fin n) |
        S.map σ.toEmbedding = S ∧ (H \ S).map σ.toEmbedding = K'}.ncard = c₀ := by
      rw [Set.ncard_def]
      exact uniformOn_perm_pair_orbit_card S (H \ S) S K' (mem_graphCutCopies_iff.mp hK')
    have hc0 : (c₀ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos_iff.mpr
        ⟨⟨(⟨1, simpleGraph_map_one S, simpleGraph_map_one (H \ S)⟩ :
          {α : Equiv.Perm (Fin n) |
            S.map α.toEmbedding = S ∧ (H \ S).map α.toEmbedding = H \ S})⟩,
          Finite.of_fintype _⟩).ne'
    have hcardR : (n.factorial : ℝ) =
        ((isoCopies S).ncard : ℝ) * ((graphCutCopies H S S).ncard : ℝ) * (c₀ : ℝ) := by
      have hcard := (card_perm_eq_isoCopies_mul_stab S).trans
        (by rw [card_stab_eq_graphCutCopies_mul H S])
      rw [Fintype.card_perm, Fintype.card_fin, ← mul_assoc] at hcard; exact_mod_cast hcard
    rw [hfib, hcardR]; field_simp [hc0]
  · simp only [hK', ↓reduceIte]
    have hemp : {σ : Equiv.Perm (Fin n) |
        S.map σ.toEmbedding = S ∧ (H \ S).map σ.toEmbedding = K'}.ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hK' ⟨σ, h⟩
    rw [hemp]; simp

private lemma map_perm_binomialRandom {n : ℕ} (π : Equiv.Perm (Fin n)) (p : unitInterval) :
    (G(Fin n, p)).map (fun B ↦ B.map π.toEmbedding) = G(Fin n, p) := by
  refine measure_eq_of_real_singleton_eq fun G ↦ ?_
  have hpre : (fun B : SimpleGraph (Fin n) ↦ B.map π.toEmbedding) ⁻¹' {G} =
      {G.map π⁻¹.toEmbedding} := by
    ext B; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, simpleGraph_map_perm_inv_mul],
      fun h ↦ by rw [h, simpleGraph_map_perm_mul_inv]⟩
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton G),
    hpre, SimpleGraph.binomialRandom_singleton, SimpleGraph.binomialRandom_singleton,
    simpleGraph_map_perm_edgeSet_ncard]

private lemma lem_reduction_aux (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {H S : SimpleGraph (Fin n)} (hSH : S ≤ H)
    {q : ℝ} (hq : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)) (p : unitInterval) :
    plantedGraphCutMMSE n H S p * (1 - q) ≤ plantedSubgraphMMSE n H p := by
  classical
  by_cases hq1 : 1 ≤ q
  · exact (mul_nonpos_of_nonneg_of_nonpos (plantedGraphCutMMSE_nonneg n H S p)
      (sub_nonpos.mpr hq1)).trans (plantedSubgraphMMSE_nonneg n H p)
  have hqlt : q < 1 := lt_of_not_ge hq1
  by_cases hH0 : H.edgeSet.ncard = 0
  · have hS0 : (H \ S).edgeSet.ncard = 0 := by
      rw [simpleGraph_sdiff_edgeSet_ncard hSH, hH0]; simp
    rw [plantedGraphCutMMSE_def, plantedSubgraphMMSE_def, hS0, hH0]; simp
  have hHpos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hH0
  have hS_lt_H : S.edgeSet.ncard < H.edgeSet.ncard := by
    have hHR : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr hHpos
    exact_mod_cast (by nlinarith : (S.edgeSet.ncard : ℝ) < H.edgeSet.ncard)
  have hHSpos : 0 < (H \ S).edgeSet.ncard := by
    rw [simpleGraph_sdiff_edgeSet_ncard hSH]; omega
  let μperm : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
  let _ := ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ
    ⟨(1 : Equiv.Perm (Fin n)), Set.mem_univ _⟩
  let ν : Measure (Equiv.Perm (Fin n) × SimpleGraph (Fin n)) := μperm.prod G(Fin n, p)
  let Hstar : Equiv.Perm (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) :=
    fun ω ↦ H.map ω.1.toEmbedding
  let Sstar : Equiv.Perm (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) :=
    fun ω ↦ S.map ω.1.toEmbedding
  let Kstar : Equiv.Perm (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) :=
    fun ω ↦ (H \ S).map ω.1.toEmbedding
  let Gobs : Equiv.Perm (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) :=
    fun ω ↦ Hstar ω ⊔ ω.2
  have hHsplit : ∀ ω, Hstar ω = Sstar ω ⊔ Kstar ω := fun ω ↦ by
    dsimp only [Hstar, Sstar, Kstar]
    rw [← simpleGraph_map_perm_sup, simpleGraph_sup_sdiff_of_le hSH]
  have hmap_H : μperm.map (fun σ : Equiv.Perm (Fin n) ↦ H.map σ.toEmbedding) =
      uniformOn (isoCopies H) := by
    refine uniformOn_univ_map_const_fiber (isoCopies H) (isoCopies_nonempty H) _ ?_
      (Nat.card {α : Equiv.Perm (Fin n) | H.map α.toEmbedding = H})
      (Nat.card_pos_iff.mpr ⟨⟨⟨1, simpleGraph_map_one H⟩⟩, Finite.of_fintype _⟩) ?_
    · ext H'; simp only [Set.mem_range, mem_isoCopies_iff]
      exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨SimpleGraph.Iso.map σ H⟩, fun hH' ↦ perm_of_mem_isoCopies hH'⟩
    · intro H' hH'
      obtain ⟨σ₀, hσ₀⟩ := perm_of_mem_isoCopies hH'
      have h1 : #(Finset.univ.filter fun a : Equiv.Perm (Fin n) ↦ H.map a.toEmbedding = H') =
          Nat.card {a : Equiv.Perm (Fin n) | H.map a.toEmbedding = H'} := by
        rw [← Set.ncard_coe_finset, Set.ncard_def]; congr 2; ext a; simp
      rw [h1]
      simpa [and_self] using uniformOn_perm_pair_orbit_card H H H' H' ⟨σ₀, hσ₀, hσ₀⟩
  have hmap_pair : ν.map (fun ω ↦ (Hstar ω, Gobs ω)) = plantedSubgraphJoint n H p := by
    let Φ₁ : Equiv.Perm (Fin n) × SimpleGraph (Fin n) →
        SimpleGraph (Fin n) × SimpleGraph (Fin n) := fun ω ↦ (Hstar ω, ω.2)
    let Φ₂ : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
        SimpleGraph (Fin n) × SimpleGraph (Fin n) := fun ω ↦ (ω.1, ω.1 ⊔ ω.2)
    have hΦ₁ : ν.map Φ₁ = (uniformOn (isoCopies H)).prod G(Fin n, p) := by
      let _ := isProbabilityMeasure_uniformOn_isoCopies H
      refine measure_eq_of_real_singleton_eq fun ⟨H', B⟩ ↦ ?_
      have h1 : Φ₁ ⁻¹' {(H', B)} =
          {σ : Equiv.Perm (Fin n) | H.map σ.toEmbedding = H'} ×ˢ ({B} : Set _) := by
        ext ⟨σ, G⟩; simp [Φ₁, Hstar]
      have hH' : (uniformOn (isoCopies H)).real {H'} =
          μperm.real {σ : Equiv.Perm (Fin n) | H.map σ.toEmbedding = H'} := by
        rw [← hmap_H, measureReal_def, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton H'), ← measureReal_def]; rfl
      rw [measureReal_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        h1, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hH']
      conv_rhs =>
        rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact (Measure.map_map (measurable_of_countable Φ₂) (measurable_of_countable Φ₁)).symm.trans
      (by rw [hΦ₁, plantedSubgraphJoint_def])
  let fGS : Equiv.Perm (Fin n) × SimpleGraph (Fin n) →
      SimpleGraph (Fin n) × SimpleGraph (Fin n) := fun ω ↦ (Gobs ω, Sstar ω)
  have hmG_le_mGS : MeasurableSpace.comap Gobs inferInstance ≤
      MeasurableSpace.comap fGS inferInstance := by
    change MeasurableSpace.comap (Prod.fst ∘ fGS) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmGS_le : MeasurableSpace.comap fGS inferInstance ≤
      (inferInstance : MeasurableSpace (Equiv.Perm (Fin n) × SimpleGraph (Fin n))) :=
    (measurable_of_countable _).comap_le
  let gSub := (plantedSubgraphJoint n H p)[fun ω' ↦ graphIndicatorVec n ω'.1 |
    MeasurableSpace.comap Prod.snd inferInstance]
  have hcond_mG : (fun ω ↦ gSub (Hstar ω, Gobs ω)) =ᵐ[ν]
      ν[fun ω' ↦ graphIndicatorVec n (Hstar ω') | MeasurableSpace.comap Gobs inferInstance] := by
    have hmG_le : MeasurableSpace.comap Gobs inferInstance ≤
        (inferInstance : MeasurableSpace (Equiv.Perm (Fin n) × SimpleGraph (Fin n))) :=
      hmG_le_mGS.trans hmGS_le
    let _ : SigmaFinite (ν.trim hmG_le) := inferInstance
    refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
      (measurable_of_countable _) Integrable.of_finite Integrable.of_finite ?_ fun G₀ ↦ ?_
    · have hΨm : @Measurable _ _ (MeasurableSpace.comap Gobs inferInstance)
          (MeasurableSpace.comap Prod.snd inferInstance) (fun ω ↦ (Hstar ω, Gobs ω)) := by
        rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]; exact le_rfl
      exact (stronglyMeasurable_condExp.comp_measurable hΨm).aestronglyMeasurable
    · rw [← integral_indicator ((measurableSet_singleton G₀).preimage (measurable_of_countable _)),
        ← integral_indicator ((measurableSet_singleton G₀).preimage (measurable_of_countable _))]
      have hind1 : (Gobs ⁻¹' {G₀}).indicator (fun ω ↦ gSub (Hstar ω, Gobs ω)) =
          fun ω ↦ (Prod.snd ⁻¹' {G₀}).indicator gSub (Hstar ω, Gobs ω) := by
        ext ω; by_cases h : Gobs ω = G₀ <;> simp [Set.indicator, h]
      have hind2 : (Gobs ⁻¹' {G₀}).indicator (fun ω ↦ graphIndicatorVec n (Hstar ω)) =
          fun ω ↦ (Prod.snd ⁻¹' {G₀}).indicator (fun y ↦ graphIndicatorVec n y.1)
            (Hstar ω, Gobs ω) := by
        ext ω; by_cases h : Gobs ω = G₀ <;> simp [Set.indicator, h]
      have hmap1 : ∫ ω, ((Prod.snd ⁻¹' {G₀}).indicator gSub) (Hstar ω, Gobs ω) ∂ν =
          ∫ y, (Prod.snd ⁻¹' {G₀}).indicator gSub y ∂(plantedSubgraphJoint n H p) := by
        rw [← hmap_pair, integral_map (measurable_of_countable _).aemeasurable
          StronglyMeasurable.of_discrete.aestronglyMeasurable]
      have hmap2 : ∫ ω, ((Prod.snd ⁻¹' {G₀}).indicator (fun y ↦ graphIndicatorVec n y.1))
            (Hstar ω, Gobs ω) ∂ν =
          ∫ y, (Prod.snd ⁻¹' {G₀}).indicator (fun y ↦ graphIndicatorVec n y.1) y
            ∂(plantedSubgraphJoint n H p) := by
        rw [← hmap_pair, integral_map (measurable_of_countable _).aemeasurable
          StronglyMeasurable.of_discrete.aestronglyMeasurable]
      rw [hind1, hind2, hmap1, hmap2,
        integral_indicator ((measurableSet_singleton G₀).preimage measurable_snd),
        integral_indicator ((measurableSet_singleton G₀).preimage measurable_snd)]
      exact setIntegral_condExp (measurable_snd.comap_le) Integrable.of_finite
        ⟨{G₀}, measurableSet_singleton _, rfl⟩
  have hsub_mmse : (H.edgeSet.ncard : ℝ) * plantedSubgraphMMSE n H p =
      ∫ ω, ‖graphIndicatorVec n (Hstar ω) -
        ν[fun ω' ↦ graphIndicatorVec n (Hstar ω') |
          MeasurableSpace.comap Gobs inferInstance] ω‖ ^ 2 ∂ν := by
    have hmap3 : ∫ ω, (fun y ↦ ‖graphIndicatorVec n y.1 - gSub y‖ ^ 2) (Hstar ω, Gobs ω) ∂ν =
        ∫ y, ‖graphIndicatorVec n y.1 - gSub y‖ ^ 2 ∂(plantedSubgraphJoint n H p) := by
      rw [← hmap_pair, integral_map (measurable_of_countable _).aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
    rw [plantedSubgraphMMSE_def, ← mul_assoc, one_div,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hHpos.ne'), one_mul, ← hmap3]
    refine integral_congr_ae ?_
    filter_upwards [hcond_mG] with ω hω
    rw [hω]
  have hmemH : MemLp (fun ω ↦ graphIndicatorVec n (Hstar ω)) 2 ν :=
    memLp_graphIndicatorVec ν Hstar
  have hle_mGS : ∫ ω, ‖graphIndicatorVec n (Hstar ω) -
        ν[fun ω' ↦ graphIndicatorVec n (Hstar ω') |
          MeasurableSpace.comap fGS inferInstance] ω‖ ^ 2 ∂ν ≤
      (H.edgeSet.ncard : ℝ) * plantedSubgraphMMSE n H p := by
    rw [hsub_mmse]
    exact ProbabilityTheory.integral_norm_sub_condExp_sq_le hmGS_le hmemH
      (stronglyMeasurable_condExp.mono hmG_le_mGS).aestronglyMeasurable (hmemH.condExp one_le_two)
  have hsplit_cond : (fun ω ↦ graphIndicatorVec n (Hstar ω) -
      ν[fun ω' ↦ graphIndicatorVec n (Hstar ω') |
        MeasurableSpace.comap fGS inferInstance] ω) =ᵐ[ν]
      (fun ω ↦ graphIndicatorVec n (Kstar ω) -
        ν[fun ω' ↦ graphIndicatorVec n (Kstar ω') |
          MeasurableSpace.comap fGS inferInstance] ω) := by
    have hX : (fun ω ↦ graphIndicatorVec n (Hstar ω)) =
        (fun ω ↦ graphIndicatorVec n (Sstar ω)) + (fun ω ↦ graphIndicatorVec n (Kstar ω)) := by
      ext1 ω; rw [hHsplit ω]
      exact graphIndicatorVec_add_of_disjoint
        (simpleGraph_map_perm_disjoint (simpleGraph_edgeSet_disjoint_sdiff H S).symm ω.1)
    have hSmGS : StronglyMeasurable[MeasurableSpace.comap fGS inferInstance]
        (fun ω ↦ graphIndicatorVec n (Sstar ω)) := by
      have hmS : @Measurable _ _ (MeasurableSpace.comap fGS inferInstance) inferInstance Sstar := by
        change Measurable[MeasurableSpace.comap fGS inferInstance] (Prod.snd ∘ fGS)
        rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le
      exact (StronglyMeasurable.of_discrete (f := fun S₀ ↦ graphIndicatorVec n S₀)).comp_measurable
        hmS
    have hS_cond :
        ν[fun ω' ↦ graphIndicatorVec n (Sstar ω') | MeasurableSpace.comap fGS inferInstance] =ᵐ[ν]
          fun ω ↦ graphIndicatorVec n (Sstar ω) :=
      Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hmGS_le hSmGS (μ := ν) Integrable.of_finite)
    have hadd : ν[fun ω' ↦ graphIndicatorVec n (Hstar ω') |
          MeasurableSpace.comap fGS inferInstance] =ᵐ[ν]
        ν[fun ω' ↦ graphIndicatorVec n (Sstar ω') | MeasurableSpace.comap fGS inferInstance] +
          ν[fun ω' ↦ graphIndicatorVec n (Kstar ω') |
            MeasurableSpace.comap fGS inferInstance] := by
      rw [hX]; exact condExp_add Integrable.of_finite Integrable.of_finite _
    filter_upwards [hadd, hS_cond] with ω h1 h2
    have hXω := congrFun hX ω
    simp only [Pi.add_apply] at h1 hXω
    rw [hXω, h1, h2]; abel
  let Z := ν[fun ω' ↦ graphIndicatorVec n (Kstar ω') | MeasurableSpace.comap fGS inferInstance]
  have hnorm_Z_le : ∫ ω, ‖graphIndicatorVec n (Kstar ω) - Z ω‖ ^ 2 ∂ν ≤
      (H.edgeSet.ncard : ℝ) * plantedSubgraphMMSE n H p := by
    refine (le_of_eq (integral_congr_ae ?_).symm).trans hle_mGS
    filter_upwards [hsplit_cond] with ω hω
    exact congrArg (fun v ↦ ‖v‖ ^ 2) hω
  let permOf : SimpleGraph (Fin n) → Equiv.Perm (Fin n) := fun S₀ ↦
    if h : S₀ ∈ isoCopies S then (perm_of_mem_isoCopies h).choose else 1
  have hpermOf : ∀ S₀ ∈ isoCopies S, S.map (permOf S₀).toEmbedding = S₀ := fun S₀ hS₀ ↦ by
    dsimp only [permOf]
    rw [dite_eq_left hS₀]
    exact (perm_of_mem_isoCopies hS₀).choose_spec
  let Φ : Equiv.Perm (Fin n) × SimpleGraph (Fin n) →
      SimpleGraph (Fin n) × (SimpleGraph (Fin n) × SimpleGraph (Fin n)) := fun ω ↦
    (Sstar ω, ((Kstar ω).map (permOf (Sstar ω))⁻¹.toEmbedding,
      (Gobs ω \ Sstar ω).map (permOf (Sstar ω))⁻¹.toEmbedding))
  have hmap_Φ : ν.map Φ =
      (uniformOn (isoCopies S)).prod (plantedGraphCutJoint n H S S p) := by
    let _ := isProbabilityMeasure_uniformOn_isoCopies S
    let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
    refine measure_eq_of_real_singleton_eq fun ⟨S₀, K', G'⟩ ↦ ?_
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ← measureReal_def]
    conv_rhs =>
      rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, uniformOn_singleton_real]
    by_cases hS₀ : S₀ ∈ isoCopies S
    · simp only [hS₀, ↓reduceIte]
      set τ := permOf S₀
      have hτ : S.map τ.toEmbedding = S₀ := hpermOf S₀ hS₀
      have hpre : Φ ⁻¹' {(S₀, (K', G'))} =
          {σ : Equiv.Perm (Fin n) |
            S.map (τ⁻¹ * σ).toEmbedding = S ∧ (H \ S).map (τ⁻¹ * σ).toEmbedding = K'} ×ˢ
          {B : SimpleGraph (Fin n) | K' ⊔ (B.map τ⁻¹.toEmbedding \ S) = G'} := by
        ext ⟨σ, B⟩
        have hGeq : Gobs (σ, B) \ Sstar (σ, B) = Kstar (σ, B) ⊔ (B \ Sstar (σ, B)) := by
          dsimp only [Gobs]; rw [hHsplit (σ, B)]
          exact simpleGraph_sup_sdiff_eq_sup
            (simpleGraph_map_perm_disjoint (simpleGraph_edgeSet_disjoint_sdiff H S) σ)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq, Φ]
        constructor
        · rintro ⟨rfl, hK, hG⟩
          have hSτ : S.map (τ⁻¹ * σ).toEmbedding = S := by
            rw [← simpleGraph_map_perm_mul]
            change (Sstar (σ, B)).map τ⁻¹.toEmbedding = S
            rw [← hτ, simpleGraph_map_perm_inv_mul]
          have hKτ : (H \ S).map (τ⁻¹ * σ).toEmbedding = K' := by
            rw [← simpleGraph_map_perm_mul]; exact hK
          refine ⟨⟨hSτ, hKτ⟩, ?_⟩
          rw [hGeq, simpleGraph_map_perm_sup, simpleGraph_map_perm_sdiff] at hG
          have hSmap : (Sstar (σ, B)).map τ⁻¹.toEmbedding = S := by
            dsimp only [Sstar]; rw [simpleGraph_map_perm_mul]; exact hSτ
          rw [hSmap, hK] at hG; exact hG
        · rintro ⟨⟨hSτ, hKτ⟩, hG⟩
          have hSσ : Sstar (σ, B) = S₀ := by
            dsimp only [Sstar]; rw [← hτ]
            conv_rhs => rw [← hSτ, simpleGraph_map_perm_mul, mul_inv_cancel_left]
          have hK : (Kstar (σ, B)).map τ⁻¹.toEmbedding = K' := by
            dsimp only [Kstar]; rw [simpleGraph_map_perm_mul]; exact hKτ
          refine ⟨hSσ, hSσ ▸ hK, ?_⟩
          rw [hGeq, hSσ, simpleGraph_map_perm_sup, simpleGraph_map_perm_sdiff]
          change (Kstar (σ, B)).map τ⁻¹.toEmbedding ⊔
            (B.map τ⁻¹.toEmbedding \ S₀.map τ⁻¹.toEmbedding) = G'
          rw [← hτ, simpleGraph_map_perm_inv_mul, hK]
          exact hG
      have hmul_perm : μperm.real {σ : Equiv.Perm (Fin n) |
          S.map (τ⁻¹ * σ).toEmbedding = S ∧ (H \ S).map (τ⁻¹ * σ).toEmbedding = K'} =
          μperm.real {α : Equiv.Perm (Fin n) |
            S.map α.toEmbedding = S ∧ (H \ S).map α.toEmbedding = K'} := by
        have hmapL : μperm.map (fun σ : Equiv.Perm (Fin n) ↦ τ⁻¹ * σ) = μperm := by
          refine uniformOn_univ_map_const_fiber Set.univ Set.univ_nonempty _
            (by ext α; simp only [Set.mem_range, Set.mem_univ, iff_true]; exact ⟨τ * α, by simp⟩)
            1 one_pos fun α _ ↦ ?_
          rw [Finset.card_eq_one]; refine ⟨τ * α, ?_⟩
          ext σ; simp [eq_comm, eq_inv_mul_iff_mul_eq]
        rw [measureReal_def, measureReal_def]
        conv_rhs => rw [← hmapL, Measure.map_apply (measurable_of_countable _)
          (Set.toFinite _).measurableSet]
        rfl
      have hnoise : (G(Fin n, p)).real {B : SimpleGraph (Fin n) |
          K' ⊔ (B.map τ⁻¹.toEmbedding \ S) = G'} =
          (cutNoiseMeasure n S p).real {C : SimpleGraph (Fin n) | K' ⊔ C = G'} := by
        have hmapC : (G(Fin n, p)).map (fun B ↦ B.map τ⁻¹.toEmbedding \ S) =
            cutNoiseMeasure n S p := by
          rw [← map_sdiff_binomialRandom_eq_cutNoiseMeasure n S p]
          change (G(Fin n, p)).map ((fun G ↦ G \ S) ∘ fun B ↦ B.map τ⁻¹.toEmbedding) = _
          rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
            map_perm_binomialRandom]
        rw [measureReal_def, measureReal_def]
        conv_rhs => rw [← hmapC, Measure.map_apply (measurable_of_countable _)
          (Set.toFinite _).measurableSet]
        rfl
      rw [hpre, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hmul_perm, uniformOn_perm_sdiff_self_real, hnoise,
        plantedGraphCutJoint_real_singleton n H (self_mem_isoCopies S)]
      by_cases hK' : K' ∈ graphCutCopies H S S
      · rw [cutNoiseMeasure_real_union_eq n S p (disjoint_of_mem_graphCutCopies hK')]
        by_cases hcond : K' ≤ G' ∧ Disjoint G'.edgeSet S.edgeSet
        · simp only [hK', hcond, and_self, ↓reduceIte, ncard_of_mem_graphCutCopies hK', mul_assoc]
        · simp only [hK', hcond, and_false, ↓reduceIte, mul_zero]
      · simp [hK']
    · simp only [hS₀, ↓reduceIte, zero_mul]
      have hemp : Φ ⁻¹' {(S₀, (K', G'))} = ∅ := by
        ext ⟨σ, B⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, Φ]
        rintro ⟨rfl, _⟩; exact hS₀ ⟨SimpleGraph.Iso.map σ S⟩
      simp [hemp]
  let F₀ : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
      EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) := fun y ↦
    if h : ∃ ω, (Gobs ω, Sstar ω) = y then Z h.choose else 0
  have hZF : ∀ ω, Z ω = F₀ (Gobs ω, Sstar ω) := fun ω ↦ by
    dsimp only [F₀]; split_ifs with h
    · exact stronglyMeasurable_comap_eq stronglyMeasurable_condExp h.choose_spec.symm
    · exact absurd ⟨ω, rfl⟩ h
  let g_rec : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
      SimpleGraph (Fin n) × SimpleGraph (Fin n) := fun (S₀, G') ↦
    (S₀ ⊔ G'.map (permOf S₀).toEmbedding, S₀)
  have hg_rec : ∀ ω, g_rec ((Φ ω).1, (Φ ω).2.2) = (Gobs ω, Sstar ω) := fun ω ↦ by
    dsimp only [g_rec, Φ]
    have hSleG : Sstar ω ≤ Gobs ω := le_trans (SimpleGraph.map_monotone _ hSH) le_sup_left
    rw [simpleGraph_map_perm_mul_inv, simpleGraph_sup_sdiff_of_le hSleG]
  let μcut := plantedGraphCutJoint n H S S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  let _ := isProbabilityMeasure_uniformOn_isoCopies S
  have hint_eq : ∫ ω, ‖graphIndicatorVec n (Kstar ω) - Z ω‖ ^ 2 ∂ν =
      ∫ S₀, ∫ z, ‖graphIndicatorVec n z.1 -
        permGraphVec (permOf S₀) (F₀ (g_rec (S₀, z.2)))‖ ^ 2
        ∂μcut ∂(uniformOn (isoCopies S)) := by
    let ψ_int : SimpleGraph (Fin n) × SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℝ := fun y ↦
      ‖graphIndicatorVec n y.2.1 - permGraphVec (permOf y.1) (F₀ (g_rec (y.1, y.2.2)))‖ ^ 2
    have hpt : ∀ ω, ‖graphIndicatorVec n (Kstar ω) - Z ω‖ ^ 2 = ψ_int (Φ ω) := fun ω ↦ by
      dsimp only [ψ_int]
      rw [hZF ω, ← hg_rec ω, norm_sq_graphIndicatorVec_sub_perm _ _ (permOf (Φ ω).1)]
    simp_rw [hpt]
    rw [← integral_map (measurable_of_countable Φ).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable, hmap_Φ,
      integral_prod _ Integrable.of_finite]
  have hS₀_le : ∀ S₀ : SimpleGraph (Fin n),
      ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p ≤
        ∫ z, ‖graphIndicatorVec n z.1 -
          permGraphVec (permOf S₀) (F₀ (g_rec (S₀, z.2)))‖ ^ 2 ∂μcut := fun S₀ ↦ by
    have hLHS : ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p =
        ∫ z, ‖graphIndicatorVec n z.1 - μcut[fun ω' ↦ graphIndicatorVec n ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] z‖ ^ 2 ∂μcut := by
      rw [plantedGraphCutMMSE_def, ← mul_assoc, one_div,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hHSpos.ne'), one_mul]
    rw [hLHS]
    let ψ : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
        EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) := fun z ↦
      permGraphVec (permOf S₀) (F₀ (g_rec (S₀, z.2)))
    have hψm : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] ψ μcut :=
      ((StronglyMeasurable.of_discrete (f := fun G ↦ permGraphVec (permOf S₀)
        (F₀ (g_rec (S₀, G))))).comp_measurable (measurable_iff_comap_le.mpr le_rfl :
        Measurable[MeasurableSpace.comap Prod.snd inferInstance] Prod.snd)).aestronglyMeasurable
    have hψmem : MemLp ψ 2 μcut := by
      obtain ⟨C, _, hC⟩ := (Finset.univ : Finset (SimpleGraph (Fin n))).exists_max_image
        (fun G ↦ ‖permGraphVec (permOf S₀) (F₀ (g_rec (S₀, G)))‖) ⟨⊥, Finset.mem_univ _⟩
      exact MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
        ‖permGraphVec (permOf S₀) (F₀ (g_rec (S₀, C)))‖
        (ae_of_all μcut fun z ↦ hC z.2 (Finset.mem_univ _))
    exact ProbabilityTheory.integral_norm_sub_condExp_sq_le measurable_snd.comap_le
      (memLp_graphIndicatorVec μcut Prod.fst) hψm hψmem
  have hcut_le_Z : ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p ≤
      ∫ ω, ‖graphIndicatorVec n (Kstar ω) - Z ω‖ ^ 2 ∂ν := by
    rw [hint_eq]
    calc ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p
        = ∫ _S₀, ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p
            ∂(uniformOn (isoCopies S)) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦
          mul_nonneg (Nat.cast_nonneg _) (plantedGraphCutMMSE_nonneg n H S p))
          Integrable.of_finite (ae_of_all _ hS₀_le)
  have hHS_ge : (1 - q) * (H.edgeSet.ncard : ℝ) ≤ ((H \ S).edgeSet.ncard : ℝ) := by
    rw [simpleGraph_sdiff_edgeSet_ncard hSH, Nat.cast_sub (le_of_lt hS_lt_H)]; linarith
  have hHposR : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr hHpos
  have hmul_le : (plantedGraphCutMMSE n H S p * (1 - q)) * (H.edgeSet.ncard : ℝ) ≤
      plantedSubgraphMMSE n H p * (H.edgeSet.ncard : ℝ) := by
    calc (plantedGraphCutMMSE n H S p * (1 - q)) * (H.edgeSet.ncard : ℝ)
        = plantedGraphCutMMSE n H S p * ((1 - q) * (H.edgeSet.ncard : ℝ)) := by ring
      _ ≤ plantedGraphCutMMSE n H S p * ((H \ S).edgeSet.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hHS_ge (plantedGraphCutMMSE_nonneg n H S p)
      _ = ((H \ S).edgeSet.ncard : ℝ) * plantedGraphCutMMSE n H S p := mul_comm _ _
      _ ≤ (H.edgeSet.ncard : ℝ) * plantedSubgraphMMSE n H p := hcut_le_Z.trans hnorm_Z_le
      _ = plantedSubgraphMMSE n H p * (H.edgeSet.ncard : ℝ) := mul_comm _ _
  exact le_of_mul_le_mul_right hmul_le hHposR

/-- Reduction from the planted subgraph problem to the planted `S^c`-graph problem (`lem:reduction`,
`appendix_iz.tex:415-434`): if `S ≤ H` and `|S| ≤ q |H|`, then
`MMSE_{n, S}(p) (1 - q) ≤ MMSE_n(p)`. -/
theorem lem_reduction (n : ℕ) {H S : SimpleGraph (Fin n)} (hSH : S ≤ H)
    {q : ℝ} (hq : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)) (p : unitInterval) :
    plantedGraphCutMMSE n H S p * (1 - q) ≤ plantedSubgraphMMSE n H p :=
  @lem_reduction_aux n ⊤ (@MeasurableSingletonClass.mk (Equiv.Perm (Fin n)) ⊤ fun _ ↦ trivial)
    H S hSH q hq p

end Papers.arxiv_2503_15723
