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

public import Papers.arxiv_2503_15723.WeaklyDenseLower
public import Papers.arxiv_2503_15723.WeaklyDenseUpper

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Weakly Dense Lower Bound: Post-Reduction Planting Trick and Impossibility (`arxiv-2503.15723`)

Formalizes the post-reduction planted `$S^c$`-graph lower bound (`lem:post-reduction-lower-bd`,
`appendix_iz.tex:438-496`) and the impossibility-of-recovery lemma (`lem:difficulty`,
`appendix_iz.tex:225-231, 367-389`) under standard Lean axioms:

1. **Planting trick & second-moment overlap identity (`appendix_iz.tex:450-475`)**: establishes
   the exact singleton likelihood-ratio identity between `plantedGraphCutJoint n H S S p` and the
   null measure `cutNoiseMeasure n S p`, deduces the lower-tail bound
   `P_{G̃}(Z(G̃) ≤ η E_{G'}[Z(G')]) ≤ η` and the planted-to-null overlap expectation identity, and
   combines them with `nishimori_plantedGraphCut`.
2. **Relative permutation overlap tail bound (`appendix_iz.tex:477-484`)**: defines
   `minCutOverlapVertices H S ℓ`, decomposes the graph stabilizer of `S` into graph automorphisms
   on `S.support` times all permutations of `(Fin n) \ S.support`, and applies
   `perm_inter_card_ge_prob_le` on the complement vertex set.
3. **Impossibility of recovery (`lem:post-reduction-lower-bd`, `lem:difficulty`)**: automatically
   deduces `2 * v(H_n) ≤ n` from `(1 + ε) * φ_q ≤ p_n ≤ 1` and weak density, proves
   `lem_post_reduction_lower_bd`, the uniform-in-`q_n` bound `thm_lem_difficulty_seq`, and the
   constant-`q` bounds `lem_difficulty_of_eventually_ge`, `lem_difficulty`, and
   `lem_difficulty_real`.

## Main declarations

- `Papers.«arxiv-2503.15723».minCutOverlapVertices`, `minCutOverlapVertices_def`
- `Papers.«arxiv-2503.15723».lem_post_reduction_lower_bd` (`lem:post-reduction-lower-bd`)
- `Papers.«arxiv-2503.15723».thm_lem_difficulty_seq`, `lem_difficulty_of_eventually_ge`,
  `lem_difficulty`, `lem_difficulty_real` (`lem:difficulty`)

## Source correspondence

- `appendix_iz.tex:438-496` (`lem:post-reduction-lower-bd`): `minCutOverlapVertices`,
  `lem_post_reduction_lower_bd`.
- `appendix_iz.tex:225-231`, `367-389` (`lem:difficulty`): `thm_lem_difficulty_seq`,
  `lem_difficulty_of_eventually_ge`, `lem_difficulty`, `lem_difficulty_real`.
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Planting Trick and Second-Moment Ratio on `$S^c$`-Graphs -/

section PlantingTrick

private lemma map_perm_one {V : Type*} (G : SimpleGraph V) :
    G.map (1 : Equiv.Perm V).toEmbedding = G := by
  ext u v; simp

private lemma map_perm_mul {V : Type*} (G : SimpleGraph V) (σ τ : Equiv.Perm V) :
    (G.map σ.toEmbedding).map τ.toEmbedding = G.map (τ * σ).toEmbedding := by
  rw [SimpleGraph.map_map]; rfl

private lemma map_perm_inv_mul {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    (G.map σ.toEmbedding).map σ⁻¹.toEmbedding = G := by
  rw [map_perm_mul, inv_mul_cancel, map_perm_one]

private lemma map_perm_mul_inv {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    (G.map σ⁻¹.toEmbedding).map σ.toEmbedding = G := by
  rw [map_perm_mul, mul_inv_cancel, map_perm_one]

private lemma map_perm_inf {V : Type*} (A B : SimpleGraph V) (σ : Equiv.Perm V) :
    (A ⊓ B).map σ.toEmbedding = A.map σ.toEmbedding ⊓ B.map σ.toEmbedding := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.inf_adj, Equiv.toEmbedding_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ⟨hA, hB⟩, rfl, rfl⟩
    exact ⟨⟨a, b, hA, rfl, rfl⟩, ⟨a, b, hB, rfl, rfl⟩⟩
  · rintro ⟨⟨a₁, b₁, hA, rfl, rfl⟩, ⟨a₂, b₂, hB, ha, hb⟩⟩
    exact ⟨a₁, b₁, ⟨hA, σ.injective ha.symm ▸ σ.injective hb.symm ▸ hB⟩, rfl, rfl⟩

private lemma map_perm_edgeSet_ncard {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    (G.map σ.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective G.edgeSet σ.toEmbedding.sym2Map.injective

private lemma graphCutCopies_self_pos {n : ℕ} (H S : SimpleGraph (Fin n)) :
    0 < (graphCutCopies H S S).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨H \ S, sdiff_mem_graphCutCopies H S⟩

private lemma plantedGraphCutJoint_mul_real_singleton {n : ℕ} (H S : SimpleGraph (Fin n))
    (p : unitInterval) (K' G : SimpleGraph (Fin n))
    [Decidable (K' ∈ cutPosteriorSubgraphs n H S S G)] :
    ((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard *
        (plantedGraphCutJoint n H S S p).real {(K', G)} =
      if K' ∈ cutPosteriorSubgraphs n H S S G then (cutNoiseMeasure n S p).real {G} else 0 := by
  classical
  have hMpos : (0 : ℝ) < (graphCutCopies H S S).ncard :=
    Nat.cast_pos.mpr (graphCutCopies_self_pos H S)
  rw [plantedGraphCutJoint_real_singleton n H (self_mem_isoCopies S) p K' G,
    cutNoiseMeasure_real_singleton n S p G]
  by_cases hdisj : Disjoint G.edgeSet S.edgeSet
  · by_cases hmem : K' ∈ graphCutCopies H S S ∧ K' ≤ G
    · have hk_le : (H \ S).edgeSet.ncard ≤ G.edgeSet.ncard := by
        rw [← ncard_of_mem_graphCutCopies hmem.1]
        exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hmem.2) (Set.toFinite _)
      have hcond : K' ∈ graphCutCopies H S S ∧ K' ≤ G ∧ Disjoint G.edgeSet S.edgeSet :=
        ⟨hmem.1, hmem.2, hdisj⟩
      have hsub : K' ∈ cutPosteriorSubgraphs n H S S G := mem_cutPosteriorSubgraphs_iff.mpr hmem
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        ite_eq_left_iff.mpr fun h ↦ absurd hsub h,
        ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
      calc ((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard *
            (((graphCutCopies H S S).ncard : ℝ)⁻¹ *
              (p : ℝ) ^ (G.edgeSet.ncard - (H \ S).edgeSet.ncard) *
              (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G.edgeSet.ncard))
          = (((graphCutCopies H S S).ncard : ℝ) * ((graphCutCopies H S S).ncard : ℝ)⁻¹) *
              ((p : ℝ) ^ (H \ S).edgeSet.ncard *
                (p : ℝ) ^ (G.edgeSet.ncard - (H \ S).edgeSet.ncard)) *
              (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G.edgeSet.ncard) := by ring
        _ = (p : ℝ) ^ G.edgeSet.ncard *
              (1 - (p : ℝ)) ^ (n.choose 2 - S.edgeSet.ncard - G.edgeSet.ncard) := by
            rw [mul_inv_cancel₀ hMpos.ne', one_mul, ← pow_add, Nat.add_sub_of_le hk_le]
    · have hcond : ¬ (K' ∈ graphCutCopies H S S ∧ K' ≤ G ∧ Disjoint G.edgeSet S.edgeSet) :=
        fun h ↦ hmem ⟨h.1, h.2.1⟩
      have hsub : K' ∉ cutPosteriorSubgraphs n H S S G := by
        rwa [mem_cutPosteriorSubgraphs_iff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsub, mul_zero]
  · have hcond : ¬ (K' ∈ graphCutCopies H S S ∧ K' ≤ G ∧ Disjoint G.edgeSet S.edgeSet) :=
      fun h ↦ hdisj h.2.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
      ite_eq_right_iff.mpr fun h ↦ absurd h hdisj, mul_zero, ite_self]

private lemma plantedGraphCutJoint_snd_mul_real {n : ℕ} (H S : SimpleGraph (Fin n))
    (p : unitInterval) (G : SimpleGraph (Fin n)) :
    ((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard *
        (plantedGraphCutJoint n H S S p).real (Prod.snd ⁻¹' {G}) =
      (cutPosteriorCount n H S S G : ℝ) * (cutNoiseMeasure n S p).real {G} := by
  classical
  set μ := plantedGraphCutJoint n H S S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  have hpre : (Prod.snd ⁻¹' ({G} : Set (SimpleGraph (Fin n))) :
      Set (SimpleGraph (Fin n) × SimpleGraph (Fin n))) =
      ((Finset.univ.map ⟨fun K' ↦ (K', G), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :
        Finset (SimpleGraph (Fin n) × SimpleGraph (Fin n))) : Set _) := by
    ext ⟨K', B⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨K', h ▸ rfl⟩, fun ⟨_, h⟩ ↦ (Prod.mk.inj h).2.symm⟩
  have hsum_μ : μ.real (Prod.snd ⁻¹' {G}) = ∑ K' : SimpleGraph (Fin n), μ.real {(K', G)} := by
    rw [hpre, measureReal_def, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_map]
    rfl
  rw [hsum_μ, Finset.mul_sum,
    Finset.sum_congr rfl fun K' _ ↦ plantedGraphCutJoint_mul_real_singleton H S p K' G,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, cutPosteriorCount_def]

private lemma plantedGraphCutJoint_count_le_prob_le {n : ℕ} (H S : SimpleGraph (Fin n))
    {p : unitInterval} (hp : 0 < (p : ℝ)) {η : ℝ} (hη : 0 ≤ η) :
    (plantedGraphCutJoint n H S S p).real
        {ω | (cutPosteriorCount n H S S ω.2 : ℝ) ≤
          η * (((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard)} ≤ η := by
  classical
  set μ := plantedGraphCutJoint n H S S p
  set ν := cutNoiseMeasure n S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  set EZ : ℝ := ((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard
  have hEZ : 0 < EZ := mul_pos (Nat.cast_pos.mpr (graphCutCopies_self_pos H S)) (pow_pos hp _)
  let F : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ (cutPosteriorCount n H S S G : ℝ) ≤ η * EZ
  have hdecomp : {ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
      (cutPosteriorCount n H S S ω.2 : ℝ) ≤ η * EZ} =
      ⋃ G ∈ F, Prod.snd ⁻¹' ({G} : Set (SimpleGraph (Fin n))) := by
    ext ⟨K', G⟩; simp [F]
  have hdisj : (F : Set (SimpleGraph (Fin n))).PairwiseDisjoint
      (fun G ↦ (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) ⁻¹'
        ({G} : Set (SimpleGraph (Fin n)))) :=
    fun G₁ _ G₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_sum : μ.real {ω | (cutPosteriorCount n H S S ω.2 : ℝ) ≤ η * EZ} =
      ∑ G ∈ F, μ.real (Prod.snd ⁻¹' {G}) := by
    rw [hdecomp, measureReal_biUnion_finset hdisj
      (fun G _ ↦ (measurableSet_singleton G).preimage measurable_snd)]
  have hmul_le : EZ * μ.real {ω | (cutPosteriorCount n H S S ω.2 : ℝ) ≤ η * EZ} ≤ η * EZ := by
    rw [hmeas_sum, Finset.mul_sum]
    calc ∑ G ∈ F, EZ * μ.real (Prod.snd ⁻¹' {G})
        = ∑ G ∈ F, (cutPosteriorCount n H S S G : ℝ) * ν.real {G} :=
          Finset.sum_congr rfl fun G _ ↦ plantedGraphCutJoint_snd_mul_real H S p G
      _ ≤ ∑ G ∈ F, (η * EZ) * ν.real {G} :=
          Finset.sum_le_sum fun G hG ↦
            mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hG).2 measureReal_nonneg
      _ ≤ ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), (η * EZ) * ν.real {G} :=
          Finset.sum_le_univ_sum_of_nonneg fun G ↦
            mul_nonneg (mul_nonneg hη hEZ.le) measureReal_nonneg
      _ = (η * EZ) * ∑ G : SimpleGraph (Fin n), ν.real {G} := (Finset.mul_sum _ _ _).symm
      _ = η * EZ := by
          have hν1 : (∑ G : SimpleGraph (Fin n), ν.real {G}) = 1 := by
            have huniv : (Set.univ : Set (SimpleGraph (Fin n))) =
                ((Finset.univ : Finset (SimpleGraph (Fin n))) : Set (SimpleGraph (Fin n))) := by
              ext G; simp
            rw [← probReal_univ (μ := ν), measureReal_def, huniv,
              ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
            rfl
          rw [hν1, mul_one]
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hmul_le) hEZ

private lemma uniformOn_graphCutCopies_apply_real {n : ℕ} (H S : SimpleGraph (Fin n))
    (E : Set (SimpleGraph (Fin n))) [DecidablePred (· ∈ E)] :
    (uniformOn (graphCutCopies H S S)).real E =
      (((Set.toFinite (graphCutCopies H S S)).toFinset.filter (· ∈ E)).card : ℝ) /
        ((graphCutCopies H S S).ncard : ℝ) := by
  classical
  let hfinC := Set.toFinite (graphCutCopies H S S)
  let hfinE := Set.toFinite E
  rw [measureReal_def]
  conv_lhs => rw [← hfinC.coe_toFinset, ← hfinE.coe_toFinset]
  rw [ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← Set.ncard_eq_toFinset_card _ hfinC]
  have hfeq : hfinC.toFinset ∩ hfinE.toFinset = hfinC.toFinset.filter (· ∈ E) := by
    ext K'; simp
  rw [hfeq]

private lemma graphCutCopies_inter_card_eq_of_mem {n : ℕ} {H S Kstar : SimpleGraph (Fin n)}
    (hKstar : Kstar ∈ graphCutCopies H S S) (ℓ : ℕ) [DecidablePred (· ∈ graphCutCopies H S S)] :
    (((Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun K' ↦ K' ∈ graphCutCopies H S S ∧ (K' ⊓ Kstar).edgeSet.ncard = ℓ)).card : ℝ) =
      ((graphCutCopies H S S).ncard : ℝ) *
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} := by
  classical
  obtain ⟨σ₀, hσ₀S, hσ₀K⟩ := mem_graphCutCopies_iff.mp hKstar
  have hσ₀invS : S.map σ₀⁻¹.toEmbedding = S := by
    conv_lhs => rw [← hσ₀S]; rw [map_perm_inv_mul]
  have hbij : ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun K' ↦ K' ∈ graphCutCopies H S S ∧ (K' ⊓ Kstar).edgeSet.ncard = ℓ)).card =
      ((Set.toFinite (graphCutCopies H S S)).toFinset.filter
        (fun K'' ↦ (K'' ⊓ (H \ S)).edgeSet.ncard = ℓ)).card := by
    refine Finset.card_bij (fun K' _ ↦ K'.map σ₀⁻¹.toEmbedding)
      (fun K' hK' ↦ ?_) (fun K₁ _ K₂ _ hEq ↦ ?_) (fun K'' hK'' ↦ ?_)
    · rcases Finset.mem_filter.mp hK' with ⟨_, ⟨τ, hτS, rfl⟩, hcard⟩
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, ?_⟩
      · rw [mem_graphCutCopies_iff]
        refine ⟨σ₀⁻¹ * τ, ?_, (map_perm_mul (H \ S) τ σ₀⁻¹).symm⟩
        rw [← map_perm_mul, hτS, hσ₀invS]
      · have himg : (((H \ S).map τ.toEmbedding).map σ₀⁻¹.toEmbedding ⊓ (H \ S)).map
            σ₀.toEmbedding = (H \ S).map τ.toEmbedding ⊓ Kstar := by
          rw [map_perm_inf, map_perm_mul_inv, hσ₀K]
        rw [← map_perm_edgeSet_ncard _ σ₀, himg, hcard]
    · calc K₁ = (K₁.map σ₀⁻¹.toEmbedding).map σ₀.toEmbedding := (map_perm_mul_inv K₁ σ₀).symm
        _ = (K₂.map σ₀⁻¹.toEmbedding).map σ₀.toEmbedding := by rw [hEq]
        _ = K₂ := map_perm_mul_inv K₂ σ₀
    · rcases Finset.mem_filter.mp hK'' with ⟨hmem, hcard⟩
      obtain ⟨τ, hτS, rfl⟩ := mem_graphCutCopies_iff.mp ((Set.Finite.mem_toFinset _).mp hmem)
      refine ⟨((H \ S).map τ.toEmbedding).map σ₀.toEmbedding, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, map_perm_inv_mul _ σ₀⟩
      · rw [mem_graphCutCopies_iff]
        refine ⟨σ₀ * τ, ?_, (map_perm_mul (H \ S) τ σ₀).symm⟩
        rw [← map_perm_mul, hτS, hσ₀S]
      · rw [← hσ₀K, ← map_perm_inf, map_perm_edgeSet_ncard, hcard]
  have hMpos : (0 : ℝ) < (graphCutCopies H S S).ncard :=
    Nat.cast_pos.mpr (graphCutCopies_self_pos H S)
  rw [uniformOn_graphCutCopies_apply_real, mul_div_cancel₀ _ hMpos.ne']
  exact_mod_cast hbij

private lemma integral_cutPosteriorOverlap_div_eq {n : ℕ} (H S : SimpleGraph (Fin n))
    {p : unitInterval} (hp : 0 < (p : ℝ)) {ℓ : ℕ} (hℓ : ℓ ≤ (H \ S).edgeSet.ncard) :
    (((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ (H \ S).edgeSet.ncard)⁻¹ *
      ∫ ω, (((cutPosteriorSubgraphs n H S S ω.2).filter
          (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ)
        ∂(plantedGraphCutJoint n H S S p) =
      (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
        (p : ℝ) ^ ℓ := by
  classical
  set μ := plantedGraphCutJoint n H S S p
  set ν := cutNoiseMeasure n S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  let k := (H \ S).edgeSet.ncard
  let M := (graphCutCopies H S S).ncard
  let EZ : ℝ := (M : ℝ) * (p : ℝ) ^ k
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (graphCutCopies_self_pos H S)
  have hEZ : 0 < EZ := mul_pos hMpos (pow_pos hp k)
  let Cfin : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (· ∈ graphCutCopies H S S)
  have hCcard : Cfin.card = M := by
    rw [← Set.ncard_coe_finset]; congr 1; ext K'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Cfin]
  have hint_mul : EZ * ∫ ω, (((cutPosteriorSubgraphs n H S S ω.2).filter
        (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ) ∂μ =
      ∑ Kstar ∈ Cfin, ∑ K' ∈ Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ),
        ν.real {G : SimpleGraph (Fin n) | Kstar ⊔ K' ≤ G} := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.mul_sum]
    dsimp only [EZ, M, k, μ, ν]
    simp_rw [Finset.mul_sum, smul_eq_mul, ← mul_assoc,
      plantedGraphCutJoint_mul_real_singleton H S p]
    have hstep1 : ∀ Kstar : SimpleGraph (Fin n),
        (∑ G : SimpleGraph (Fin n),
          (if Kstar ∈ cutPosteriorSubgraphs n H S S G then ν.real {G} else 0) *
            (((cutPosteriorSubgraphs n H S S G).filter
              (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ)).card : ℝ)) =
        if Kstar ∈ Cfin then
          ∑ K' ∈ Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ),
            ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ Kstar ⊔ K' ≤ G), ν.real {G}
        else 0 := fun Kstar ↦ by
      by_cases hKs : Kstar ∈ graphCutCopies H S S
      · have hKsC : Kstar ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKs⟩
        simp only [hKsC, ↓reduceIte]
        have hGterm : ∀ G : SimpleGraph (Fin n),
            (if Kstar ∈ cutPosteriorSubgraphs n H S S G then ν.real {G} else 0) *
              (((cutPosteriorSubgraphs n H S S G).filter
                (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ)).card : ℝ) =
            ∑ K' ∈ Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ),
              if Kstar ⊔ K' ≤ G then ν.real {G} else 0 := fun G ↦ by
          by_cases hKsG : Kstar ≤ G
          · have hmemKs : Kstar ∈ cutPosteriorSubgraphs n H S S G :=
              mem_cutPosteriorSubgraphs_iff.mpr ⟨hKs, hKsG⟩
            simp only [hmemKs, ↓reduceIte]
            have hfilt_eq : (cutPosteriorSubgraphs n H S S G).filter
                (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ) =
                (Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ)).filter
                  (fun K' ↦ Kstar ⊔ K' ≤ G) := by
              ext K'
              simp only [Finset.mem_filter, mem_cutPosteriorSubgraphs_iff, Finset.mem_univ,
                true_and, Cfin, sup_le_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, hKsG, h2⟩,
                fun ⟨⟨h1, h3⟩, _, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
            rw [hfilt_eq, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K' _ ↦ ?_
            split_ifs <;> simp
          · have hnotKs : Kstar ∉ cutPosteriorSubgraphs n H S S G := fun h ↦
              hKsG (mem_cutPosteriorSubgraphs_iff.mp h).2
            simp only [hnotKs, ↓reduceIte, zero_mul]
            exact (Finset.sum_eq_zero fun K' _ ↦
              ite_eq_right_iff.mpr fun hsup ↦ absurd (le_sup_left.trans hsup) hKsG).symm
        simp_rw [hGterm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun K' _ ↦ (Finset.sum_filter _ _).symm
      · have hKsC : Kstar ∉ Cfin := fun h ↦ hKs (Finset.mem_filter.mp h).2
        simp only [hKsC, ↓reduceIte]
        refine Finset.sum_eq_zero fun G _ ↦ ?_
        have hnot : Kstar ∉ cutPosteriorSubgraphs n H S S G := fun h ↦
          hKs (mem_cutPosteriorSubgraphs_iff.mp h).1
        simp [hnot]
    rw [Finset.sum_congr rfl fun Kstar _ ↦ hstep1 Kstar, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun Kstar _ ↦ Finset.sum_congr rfl fun K' _ ↦ ?_
    have hset_eq : ({G : SimpleGraph (Fin n) | Kstar ⊔ K' ≤ G} : Set _) =
        ↑(Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ Kstar ⊔ K' ≤ G)) := by ext G; simp
    rw [hset_eq, measureReal_def, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hcyl : ∀ Kstar ∈ Cfin, ∀ K' ∈ Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ),
      ν.real {G : SimpleGraph (Fin n) | Kstar ⊔ K' ≤ G} = (p : ℝ) ^ (2 * k - ℓ) := by
    intro Kstar hKs K' hK'
    have hKsM : Kstar ∈ graphCutCopies H S S := (Finset.mem_filter.mp hKs).2
    rcases Finset.mem_filter.mp hK' with ⟨hK'C, hK'inter⟩
    have hK'M : K' ∈ graphCutCopies H S S := (Finset.mem_filter.mp hK'C).2
    have hdisj : Disjoint (Kstar ⊔ K').edgeSet S.edgeSet := by
      rw [SimpleGraph.edgeSet_sup]
      exact Disjoint.union_left (disjoint_of_mem_graphCutCopies hKsM)
        (disjoint_of_mem_graphCutCopies hK'M)
    rw [cutNoiseMeasure_cylinder_ge n p hdisj]
    have hnc := Set.ncard_union_add_ncard_inter Kstar.edgeSet K'.edgeSet
      (Set.toFinite _) (Set.toFinite _)
    rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf, inf_comm Kstar K', hK'inter,
      ncard_of_mem_graphCutCopies hKsM, ncard_of_mem_graphCutCopies hK'M] at hnc
    congr 1; omega
  have heval : EZ * ∫ ω, (((cutPosteriorSubgraphs n H S S ω.2).filter
        (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ) ∂μ =
      (M : ℝ) ^ 2 * (p : ℝ) ^ (2 * k - ℓ) *
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} := by
    rw [hint_mul]
    have hinner : ∀ Kstar ∈ Cfin,
        (∑ K' ∈ Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ),
          ν.real {G : SimpleGraph (Fin n) | Kstar ⊔ K' ≤ G}) =
        ((M : ℝ) * (uniformOn (graphCutCopies H S S)).real
          {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ}) * (p : ℝ) ^ (2 * k - ℓ) := by
      intro Kstar hKs
      rw [Finset.sum_congr rfl (hcyl Kstar hKs), Finset.sum_const, nsmul_eq_mul]
      have hfilt : Cfin.filter (fun K' ↦ (K' ⊓ Kstar).edgeSet.ncard = ℓ) =
          Finset.univ.filter (fun K' ↦ K' ∈ graphCutCopies H S S ∧
            (K' ⊓ Kstar).edgeSet.ncard = ℓ) := by
        ext K'; simp [Cfin]
      rw [hfilt, graphCutCopies_inter_card_eq_of_mem (Finset.mem_filter.mp hKs).2 ℓ]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hCcard]; ring
  have hpℓ : (p : ℝ) ^ ℓ ≠ 0 := (pow_pos hp ℓ).ne'
  have hpow : (p : ℝ) ^ (2 * k - ℓ) * (p : ℝ) ^ ℓ = (p : ℝ) ^ k * (p : ℝ) ^ k := by
    rw [← pow_add, ← pow_add, show 2 * k - ℓ + ℓ = k + k by omega]
  rw [eq_div_iff hpℓ]
  apply mul_left_cancel₀ (pow_ne_zero 2 hEZ.ne')
  let X := ∫ ω, (((cutPosteriorSubgraphs n H S S ω.2).filter
    (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ) ∂μ
  have hlhs : EZ ^ 2 * ((EZ⁻¹ * X) * (p : ℝ) ^ ℓ) = (EZ * X) * (p : ℝ) ^ ℓ := by
    calc EZ ^ 2 * ((EZ⁻¹ * X) * (p : ℝ) ^ ℓ)
        = (EZ * EZ⁻¹) * (EZ * X) * (p : ℝ) ^ ℓ := by ring
      _ = (EZ * X) * (p : ℝ) ^ ℓ := by rw [mul_inv_cancel₀ hEZ.ne', one_mul]
  rw [hlhs, heval]
  dsimp only [EZ]
  calc (M : ℝ) ^ 2 * (p : ℝ) ^ (2 * k - ℓ) *
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} *
        (p : ℝ) ^ ℓ
      = (M : ℝ) ^ 2 * ((p : ℝ) ^ (2 * k - ℓ) * (p : ℝ) ^ ℓ) *
          (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} := by
          ring
    _ = ((M : ℝ) * (p : ℝ) ^ k) ^ 2 *
          (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} := by
          rw [hpow]; ring

private lemma one_sub_plantedGraphCutMMSE_le {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hHS : 0 < (H \ S).edgeSet.ncard) {p : unitInterval} (hp : 0 < (p : ℝ))
    {δ' η : ℝ} (hδ' : 0 < δ') (hη : 0 < η) :
    1 - plantedGraphCutMMSE n H S p ≤
      δ' + η + η⁻¹ * ∑ ℓ ∈ Finset.Icc ⌈δ' * ((H \ S).edgeSet.ncard : ℝ)⌉₊ (H \ S).edgeSet.ncard,
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
          (p : ℝ) ^ ℓ := by
  classical
  set μ := plantedGraphCutJoint n H S S p
  let _ := isProbabilityMeasure_plantedGraphCutJoint n H (self_mem_isoCopies S) p
  let k := (H \ S).edgeSet.ncard
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hHS
  let EZ : ℝ := ((graphCutCopies H S S).ncard : ℝ) * (p : ℝ) ^ k
  have hEZ : 0 < EZ := mul_pos (Nat.cast_pos.mpr (graphCutCopies_self_pos H S)) (pow_pos hp k)
  let A : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {ω | (cutPosteriorCount n H S S ω.2 : ℝ) ≤ η * EZ}
  let Zge : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℝ := fun ω ↦
    (((cutPosteriorSubgraphs n H S S ω.2).filter
      (fun K' ↦ δ' * (k : ℝ) ≤ ((K' ⊓ ω.1).edgeSet.ncard : ℝ))).card : ℝ)
  have hpt : ∀ᵐ ω ∂μ,
      (1 / (k : ℝ)) * (((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
        ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ)) ≤
      δ' + A.indicator (fun _ ↦ (1 : ℝ)) ω + (η * EZ)⁻¹ * Zge ω := by
    filter_upwards [plantedGraphCutJoint_ae_mem n H (self_mem_isoCopies S) p] with ω hω
    have hZpos : (0 : ℝ) < cutPosteriorCount n H S S ω.2 := by
      rw [cutPosteriorCount_def]
      exact_mod_cast Finset.card_pos.mpr ⟨ω.1, mem_cutPosteriorSubgraphs_iff.mpr ⟨hω.1, hω.2.1⟩⟩
    have hterm_le : ∀ K' ∈ cutPosteriorSubgraphs n H S S ω.2,
        ((ω.1 ⊓ K').edgeSet.ncard : ℝ) ≤
          δ' * (k : ℝ) +
            if δ' * (k : ℝ) ≤ ((K' ⊓ ω.1).edgeSet.ncard : ℝ) then (k : ℝ) else 0 := by
      intro K' hK'
      rw [inf_comm ω.1 K']
      by_cases hge : δ' * (k : ℝ) ≤ ((K' ⊓ ω.1).edgeSet.ncard : ℝ)
      · simp only [hge, ↓reduceIte]
        have hKle : (K' ⊓ ω.1).edgeSet.ncard ≤ k := by
          dsimp only [k]
          rw [← ncard_of_mem_graphCutCopies (mem_cutPosteriorSubgraphs_iff.mp hK').1]
          exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_left) (Set.toFinite _)
        have hKleR : ((K' ⊓ ω.1).edgeSet.ncard : ℝ) ≤ k := Nat.cast_le.mpr hKle
        linarith [mul_pos hδ' hkpos]
      · simp only [hge, ↓reduceIte, add_zero]
        exact le_of_not_ge hge
    have hsum_le : (∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ)) ≤
        (cutPosteriorCount n H S S ω.2 : ℝ) * (δ' * (k : ℝ)) + (k : ℝ) * Zge ω := by
      calc (∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ))
          ≤ ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2,
              (δ' * (k : ℝ) +
                if δ' * (k : ℝ) ≤ ((K' ⊓ ω.1).edgeSet.ncard : ℝ) then (k : ℝ) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = (cutPosteriorCount n H S S ω.2 : ℝ) * (δ' * (k : ℝ)) + (k : ℝ) * Zge ω := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← cutPosteriorCount_def,
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            dsimp only [Zge]; ring
    have hdiv_le : (1 / (k : ℝ)) * (((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
        ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ)) ≤
        δ' + ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ * Zge ω := by
      calc (1 / (k : ℝ)) * (((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
            ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ))
          ≤ (1 / (k : ℝ)) * (((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
              ((cutPosteriorCount n H S S ω.2 : ℝ) * (δ' * (k : ℝ)) + (k : ℝ) * Zge ω)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (by positivity)
        _ = δ' + ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ * Zge ω := by
            field_simp [hkpos.ne', hZpos.ne']
    refine hdiv_le.trans ?_
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have hZge_le : Zge ω ≤ cutPosteriorCount n H S S ω.2 := by
        dsimp only [Zge]; rw [cutPosteriorCount_def]
        exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hratio1 : ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ * Zge ω ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hZpos]; exact hZge_le
      have hnn : 0 ≤ (η * EZ)⁻¹ * Zge ω := mul_nonneg (by positivity) (Nat.cast_nonneg _)
      linarith
    · rw [Set.indicator_of_notMem hA, add_zero]
      have hgt : η * EZ < cutPosteriorCount n H S S ω.2 := lt_of_not_ge hA
      have hinv_le : ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ ≤ (η * EZ)⁻¹ :=
        inv_anti₀ (mul_pos hη hEZ) hgt.le
      linarith [mul_le_mul_of_nonneg_right hinv_le (show 0 ≤ Zge ω from Nat.cast_nonneg _)]
  have hZge_sum : ∀ ω : SimpleGraph (Fin n) × SimpleGraph (Fin n),
      Zge ω = ∑ ℓ ∈ Finset.Icc ⌈δ' * (k : ℝ)⌉₊ k,
        (((cutPosteriorSubgraphs n H S S ω.2).filter
          (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ) := fun ω ↦ by
    have hbiU : (cutPosteriorSubgraphs n H S S ω.2).filter
        (fun K' ↦ δ' * (k : ℝ) ≤ ((K' ⊓ ω.1).edgeSet.ncard : ℝ)) =
        (Finset.Icc ⌈δ' * (k : ℝ)⌉₊ k).biUnion (fun ℓ ↦
          (cutPosteriorSubgraphs n H S S ω.2).filter (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)) := by
      ext K'
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Nat.ceil_le]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(K' ⊓ ω.1).edgeSet.ncard, ⟨h2, ?_⟩, h1, rfl⟩,
        fun ⟨ℓ, ⟨hlo, _⟩, h1, hEq⟩ ↦ ⟨h1, hEq ▸ hlo⟩⟩
      dsimp only [k]
      rw [← ncard_of_mem_graphCutCopies (mem_cutPosteriorSubgraphs_iff.mp h1).1]
      exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_left) (Set.toFinite _)
    have hdisj : ((Finset.Icc ⌈δ' * (k : ℝ)⌉₊ k : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun ℓ ↦ (cutPosteriorSubgraphs n H S S ω.2).filter
          (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)) :=
      fun ℓ₁ _ ℓ₂ _ hne ↦ Finset.disjoint_left.mpr fun K' h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [Zge]
    rw [hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hint_le : (1 / (k : ℝ)) * ∫ ω, ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
        ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ) ∂μ ≤
      ∫ ω, (δ' + A.indicator (fun _ ↦ (1 : ℝ)) ω + (η * EZ)⁻¹ * Zge ω) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite hpt
  have hint_Zge : ∫ ω, Zge ω ∂μ = ∑ ℓ ∈ Finset.Icc ⌈δ' * (k : ℝ)⌉₊ k,
      ∫ ω, (((cutPosteriorSubgraphs n H S S ω.2).filter
        (fun K' ↦ (K' ⊓ ω.1).edgeSet.ncard = ℓ)).card : ℝ) ∂μ := by
    simp_rw [hZge_sum, integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs_eq : ∫ ω, (δ' + A.indicator (fun _ ↦ (1 : ℝ)) ω + (η * EZ)⁻¹ * Zge ω) ∂μ =
      δ' + μ.real A + η⁻¹ * ∑ ℓ ∈ Finset.Icc ⌈δ' * (k : ℝ)⌉₊ k,
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
          (p : ℝ) ^ ℓ := by
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_indicator (Set.toFinite A).measurableSet, setIntegral_const,
      smul_eq_mul, mul_one, integral_const_mul, hint_Zge, mul_inv, mul_assoc, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun ℓ hℓ ↦
      integral_cutPosteriorOverlap_div_eq H S hp (Finset.mem_Icc.mp hℓ).2
  have h1 : 1 - plantedGraphCutMMSE n H S p =
      (1 / (k : ℝ)) * ∫ ω, ((cutPosteriorCount n H S S ω.2 : ℝ))⁻¹ *
        ∑ K' ∈ cutPosteriorSubgraphs n H S S ω.2, ((ω.1 ⊓ K').edgeSet.ncard : ℝ) ∂μ := by
    rw [nishimori_plantedGraphCut hHS p]; ring
  have htail := plantedGraphCutJoint_count_le_prob_le H S hp hη.le
  linarith

end PlantingTrick

/-! ### 2. Relative Permutation Overlap Bound on `$S^c$`-Graphs -/

section CutPermutationOverlap

/-- Minimum number of non-base vertices `|V(T) \ V(S)|` among subgraphs `S ≤ T ≤ H` whose cut
`T \ S` has exactly `ℓ` edges. -/
noncomputable def minCutOverlapVertices {n : ℕ} (H S : SimpleGraph (Fin n)) (ℓ : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ T ≤ H, S ≤ T ∧ (T \ S).edgeSet.ncard = ℓ ∧ (T.support \ S.support).ncard = w}

/-- Definitional unfolding of `minCutOverlapVertices`. -/
lemma minCutOverlapVertices_def {n : ℕ} (H S : SimpleGraph (Fin n)) (ℓ : ℕ) :
    minCutOverlapVertices H S ℓ =
      sInf {w : ℕ | ∃ T ≤ H, S ≤ T ∧ (T \ S).edgeSet.ncard = ℓ ∧
        (T.support \ S.support).ncard = w} := by
  unfold minCutOverlapVertices; rfl

private lemma exists_subgraph_minCutOverlapVertices {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hSH : S ≤ H) {ℓ : ℕ} (hℓ : ℓ ≤ (H \ S).edgeSet.ncard) :
    ∃ T ≤ H, S ≤ T ∧ (T \ S).edgeSet.ncard = ℓ ∧
      (T.support \ S.support).ncard = minCutOverlapVertices H S ℓ := by
  obtain ⟨T₁, hT₁, hT₁card, _⟩ := exists_subgraph_minOverlapVertices hℓ
  have hT₁S : (T₁ ⊔ S) \ S = T₁ := by
    ext u v
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
    exact ⟨fun ⟨h, hnS⟩ ↦ h.elim id fun hS ↦ absurd hS hnS,
      fun h ↦ ⟨Or.inl h, (hT₁ h).2⟩⟩
  have hne : {w : ℕ | ∃ T ≤ H, S ≤ T ∧ (T \ S).edgeSet.ncard = ℓ ∧
      (T.support \ S.support).ncard = w}.Nonempty :=
    ⟨((T₁ ⊔ S).support \ S.support).ncard, T₁ ⊔ S, sup_le (hT₁.trans sdiff_le) hSH, le_sup_right,
      hT₁S.symm ▸ hT₁card, rfl⟩
  rw [minCutOverlapVertices_def]
  exact Nat.sInf_mem hne

private lemma minCutOverlapVertices_le {n : ℕ} {H S T : SimpleGraph (Fin n)}
    (hTH : T ≤ H) (hST : S ≤ T) :
    minCutOverlapVertices H S (T \ S).edgeSet.ncard ≤ (T.support \ S.support).ncard := by
  rw [minCutOverlapVertices_def]; exact Nat.sInf_le ⟨T, hTH, hST, rfl, rfl⟩

private lemma minCutOverlapVertices_le_sdiff_support {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hSH : S ≤ H) {ℓ : ℕ} (hℓ : ℓ ≤ (H \ S).edgeSet.ncard) :
    minCutOverlapVertices H S ℓ ≤ (H.support \ S.support).ncard := by
  obtain ⟨T, hTH, _, _, hTsupp⟩ := exists_subgraph_minCutOverlapVertices hSH hℓ
  rw [← hTsupp]
  exact Set.ncard_le_ncard (Set.sdiff_subset_sdiff (SimpleGraph.support_mono hTH) Set.Subset.rfl)
    (Set.toFinite _)

private abbrev cutStab {n : ℕ} (S : SimpleGraph (Fin n)) :=
  {σ : Equiv.Perm (Fin n) // S.map σ.toEmbedding = S}

private abbrev cutAutSupp {n : ℕ} (S : SimpleGraph (Fin n)) :=
  {α : Equiv.Perm {x : Fin n // x ∈ S.support} //
    ∀ u v : {x : Fin n // x ∈ S.support}, S.Adj (α u).1 (α v).1 ↔ S.Adj u.1 v.1}

private lemma mem_support_iff_of_map_eq {n : ℕ} {S : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hS : S.map σ.toEmbedding = S) (x : Fin n) :
    σ x ∈ S.support ↔ x ∈ S.support := by
  have himg : (σ : Fin n → Fin n) '' S.support = S.support := by
    have h1 := SimpleGraph.support_map σ.toEmbedding S
    rwa [hS, Equiv.coe_toEmbedding, eq_comm] at h1
  conv_lhs => rw [← himg]
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ σ.injective hEq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma adj_iff_of_map_eq {n : ℕ} {S : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hS : S.map σ.toEmbedding = S) (u v : Fin n) :
    S.Adj (σ u) (σ v) ↔ S.Adj u v := by
  conv_lhs => rw [← hS]
  simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ σ.injective ha ▸ σ.injective hb ▸ hab,
    fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩

private noncomputable def cutStabDecompEquiv {n : ℕ} (S : SimpleGraph (Fin n)) :
    cutStab S ≃ cutAutSupp S × Equiv.Perm {x : Fin n // x ∉ S.support} := by
  classical
  have hinv_map : ∀ σ : cutStab S, S.map σ.1⁻¹.toEmbedding = S := fun σ ↦ by
    have h := congrArg (SimpleGraph.map σ.1⁻¹.toEmbedding) σ.2
    rwa [map_perm_inv_mul, eq_comm] at h
  let toAut : cutStab S → cutAutSupp S := fun σ ↦
    ⟨{ toFun := fun x ↦ ⟨σ.1 x.1, (mem_support_iff_of_map_eq σ.2 x.1).mpr x.2⟩
       invFun := fun x ↦ ⟨σ.1⁻¹ x.1, (mem_support_iff_of_map_eq (hinv_map σ) x.1).mpr x.2⟩
       left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
       right_inv := fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1) },
     fun u v ↦ adj_iff_of_map_eq σ.2 u.1 v.1⟩
  let toCompl : cutStab S → Equiv.Perm {x : Fin n // x ∉ S.support} := fun σ ↦
    { toFun := fun x ↦ ⟨σ.1 x.1, mt (mem_support_iff_of_map_eq σ.2 x.1).mp x.2⟩
      invFun := fun x ↦ ⟨σ.1⁻¹ x.1, mt (mem_support_iff_of_map_eq (hinv_map σ) x.1).mp x.2⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1) }
  let esum := Equiv.sumCompl (fun x : Fin n ↦ x ∈ S.support)
  refine
    { toFun := fun σ ↦ (toAut σ, toCompl σ)
      invFun := fun ⟨α, τ⟩ ↦
        ⟨esum.symm.trans ((Equiv.sumCongr α.1 τ).trans esum), by
          have hadj : ∀ a b : Fin n,
              S.Adj (esum (Equiv.sumCongr α.1 τ (esum.symm a)))
                (esum (Equiv.sumCongr α.1 τ (esum.symm b))) ↔ S.Adj a b := fun a b ↦ by
            by_cases ha : a ∈ S.support <;> by_cases hb : b ∈ S.support
            · simp only [esum, Equiv.sumCompl_symm_apply_of_pos ha,
                Equiv.sumCompl_symm_apply_of_pos hb, Equiv.sumCongr_apply, Sum.map_inl,
                Equiv.sumCompl_apply_inl]
              exact α.2 ⟨a, ha⟩ ⟨b, hb⟩
            · simp only [esum, Equiv.sumCompl_symm_apply_of_pos ha,
                Equiv.sumCompl_symm_apply_of_neg hb, Equiv.sumCongr_apply, Sum.map_inl,
                Sum.map_inr, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
              exact ⟨fun h ↦ absurd ⟨_, h.symm⟩ (τ ⟨b, hb⟩).2, fun h ↦ absurd ⟨_, h.symm⟩ hb⟩
            · simp only [esum, Equiv.sumCompl_symm_apply_of_neg ha,
                Equiv.sumCompl_symm_apply_of_pos hb, Equiv.sumCongr_apply, Sum.map_inl,
                Sum.map_inr, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
              exact ⟨fun h ↦ absurd ⟨_, h⟩ (τ ⟨a, ha⟩).2, fun h ↦ absurd ⟨_, h⟩ ha⟩
            · simp only [esum, Equiv.sumCompl_symm_apply_of_neg ha,
                Equiv.sumCompl_symm_apply_of_neg hb, Equiv.sumCongr_apply, Sum.map_inr,
                Equiv.sumCompl_apply_inr]
              exact ⟨fun h ↦ absurd ⟨_, h⟩ (τ ⟨a, ha⟩).2, fun h ↦ absurd ⟨_, h⟩ ha⟩
          ext u v
          simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, Equiv.trans_apply]
          refine ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact (hadj a b).mpr hab, fun huv ↦ ?_⟩
          let σ₀ := esum.symm.trans ((Equiv.sumCongr α.1 τ).trans esum)
          refine ⟨σ₀.symm u, σ₀.symm v, ?_, σ₀.apply_symm_apply u, σ₀.apply_symm_apply v⟩
          exact (hadj (σ₀.symm u) (σ₀.symm v)).mp
            (by simpa [σ₀, Equiv.apply_symm_apply] using huv)⟩
      left_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ S.support <;> simp [esum, hx, toAut, toCompl]
      right_inv := fun ⟨α, τ⟩ ↦ Prod.ext
        (Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <| by simp [esum, toAut])
        (Equiv.ext fun x ↦ Subtype.ext <| by simp [esum, toCompl]) }

private lemma uniformOn_graphCutCopies_real_eq_stab {n : ℕ} (H S : SimpleGraph (Fin n))
    (E : Set (SimpleGraph (Fin n))) :
    (uniformOn (graphCutCopies H S S)).real E =
      ({σ : cutStab S | (H \ S).map σ.1.toEmbedding ∈ E}.ncard : ℝ) /
        (Nat.card (cutStab S) : ℝ) := by
  classical
  let φ : cutStab S → SimpleGraph (Fin n) := fun σ ↦ (H \ S).map σ.1.toEmbedding
  let stab₀ : Finset (cutStab S) := Finset.univ.filter (fun σ ↦ φ σ = H \ S)
  have hstab₀_pos : 0 < stab₀.card := Finset.card_pos.mpr
    ⟨⟨1, map_perm_one S⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_perm_one (H \ S)⟩⟩
  have hfib : ∀ K' ∈ graphCutCopies H S S,
      (Finset.univ.filter (fun σ : cutStab S ↦ φ σ = K')).card = stab₀.card := by
    intro K' hK'
    obtain ⟨σ₀, hσ₀S, rfl⟩ := mem_graphCutCopies_iff.mp hK'
    have hσ₀inv : S.map σ₀⁻¹.toEmbedding = S := by
      have h := congrArg (SimpleGraph.map σ₀⁻¹.toEmbedding) hσ₀S
      rwa [map_perm_inv_mul, eq_comm] at h
    refine Finset.card_bij (fun σ _ ↦ ⟨σ₀⁻¹ * σ.1, by rw [← map_perm_mul, σ.2, hσ₀inv]⟩)
      (fun σ hσ ↦ ?_) (fun a _ b _ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
      (fun α hα ↦ ⟨⟨σ₀ * α.1, by rw [← map_perm_mul, α.2, hσ₀S]⟩, ?_,
        Subtype.ext (inv_mul_cancel_left σ₀ α.1)⟩)
    · rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [φ] at hσ ⊢
      rw [← map_perm_mul, hσ.2, map_perm_inv_mul]
    · rw [Finset.mem_filter] at hα ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [φ] at hα ⊢
      rw [← map_perm_mul, hα.2]
  let hfinC := Set.toFinite (graphCutCopies H S S)
  have htot : Nat.card (cutStab S) = (graphCutCopies H S S).ncard * stab₀.card := by
    rw [Nat.card_eq_fintype_card]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
      (t := hfinC.toFinset) fun σ _ ↦ (Set.Finite.mem_toFinset hfinC).mpr ⟨σ.1, σ.2, rfl⟩
    rwa [Finset.card_univ, Finset.sum_congr rfl fun K' hK' ↦
      hfib K' ((Set.Finite.mem_toFinset hfinC).mp hK'), Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfinC] at hpart
  have hpre : {σ : cutStab S | φ σ ∈ E}.ncard =
      (hfinC.toFinset.filter (· ∈ E)).card * stab₀.card := by
    have hcard_eq : {σ : cutStab S | φ σ ∈ E}.ncard =
        (Finset.univ.filter (fun σ : cutStab S ↦ φ σ ∈ E)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext σ; simp
    have hbiU : Finset.univ.filter (fun σ : cutStab S ↦ φ σ ∈ E) =
        (hfinC.toFinset.filter (· ∈ E)).biUnion
          (fun K' ↦ Finset.univ.filter (fun σ : cutStab S ↦ φ σ = K')) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Set.Finite.mem_toFinset]
      exact ⟨fun hE ↦ ⟨φ σ, ⟨⟨σ.1, σ.2, rfl⟩, hE⟩, rfl⟩, fun ⟨K', hK', hEq⟩ ↦ hEq ▸ hK'.2⟩
    have hdisj : ((hfinC.toFinset.filter (· ∈ E) : Finset _) : Set _).PairwiseDisjoint
        (fun K' ↦ Finset.univ.filter (fun σ : cutStab S ↦ φ σ = K')) :=
      fun K₁ _ K₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hcard_eq, hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun K' hK' ↦
      hfib K' ((Set.Finite.mem_toFinset hfinC).mp (Finset.mem_filter.mp hK').1),
      Finset.sum_const, smul_eq_mul]
  have hc0 : (stab₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hstab₀_pos.ne'
  rw [uniformOn_graphCutCopies_apply_real, hpre, htot, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hc0]

private lemma prob_inter_graphCutCopies_eq_le {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hSH : S ≤ H) (h2u : 2 * H.support.ncard ≤ n) {ℓ : ℕ} (hℓ : ℓ ≤ (H \ S).edgeSet.ncard) :
    (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} ≤
      (8 * (H.support.ncard : ℝ)) ^ H.support.ncard *
        (n : ℝ) ^ (-(minCutOverlapVertices H S ℓ : ℝ)) := by
  classical
  let w₀ := minCutOverlapVertices H S ℓ
  let v := (H.support \ S.support).ncard
  let uH := H.support.ncard
  have hSsubH : S.support ⊆ H.support := SimpleGraph.support_mono hSH
  have hSleH : S.support.ncard ≤ uH := Set.ncard_le_ncard hSsubH (Set.toFinite _)
  have hv_eq : v = uH - S.support.ncard := Set.ncard_sdiff hSsubH (Set.toFinite _)
  have hwv : w₀ ≤ v := minCutOverlapVertices_le_sdiff_support hSH hℓ
  have hwuH : w₀ ≤ uH := hwv.trans (by omega)
  let Compl := {x : Fin n // x ∉ S.support}
  let m := Fintype.card Compl
  have hm_eq : m = n - S.support.ncard := by
    have hfinS := Set.toFinite S.support
    have hc1 : Fintype.card Compl = n - hfinS.toFinset.card := by
      simpa [Compl, Set.Finite.mem_toFinset] using
        Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ hfinS.toFinset)
    rwa [← Set.ncard_eq_toFinset_card _ hfinS] at hc1
  let eCompl : Compl ≃ Fin m := Fintype.equivFin Compl
  let conjPerm : Equiv.Perm Compl ≃ Equiv.Perm (Fin m) :=
    { toFun := fun τ ↦ eCompl.symm.trans (τ.trans eCompl)
      invFun := fun π ↦ eCompl.trans (π.trans eCompl.symm)
      left_inv := fun τ ↦ Equiv.ext fun x ↦ by simp
      right_inv := fun π ↦ Equiv.ext fun x ↦ by simp }
  let stabEquiv : cutStab S ≃ cutAutSupp S × Equiv.Perm (Fin m) :=
    (cutStabDecompEquiv S).trans (Equiv.prodCongr (Equiv.refl _) conjPerm)
  let A : Finset (Fin m) :=
    (Finset.univ.filter (fun x : Compl ↦ x.1 ∈ H.support)).map eCompl.toEmbedding
  have hAcard : A.card = v := by
    rw [Finset.card_map, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ ↦ x.1)
      (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, hy.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩, rfl⟩)
  let backEmb : Fin m ↪ Fin n := eCompl.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsub_stab : {σ : cutStab S |
      ((H \ S).map σ.1.toEmbedding ⊓ (H \ S)).edgeSet.ncard = ℓ} ⊆
      {σ : cutStab S | w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card} := by
    intro σ hσ
    change ((H \ S).map σ.1.toEmbedding ⊓ (H \ S)).edgeSet.ncard = ℓ at hσ
    change w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card
    let K' := (H \ S).map σ.1.toEmbedding
    let T₁ : SimpleGraph (Fin n) := (K' ⊓ (H \ S)).comap σ.1.toEmbedding
    have hT₁HS : T₁ ≤ H \ S := fun a b hab ↦ by
      have hK'adj : K'.Adj (σ.1 a) (σ.1 b) :=
        ((SimpleGraph.comap_adj (G := K' ⊓ (H \ S)) (f := σ.1.toEmbedding)).mp hab).1
      rcases (SimpleGraph.map_adj σ.1.toEmbedding (H \ S) (σ.1 a) (σ.1 b)).mp hK'adj with
        ⟨c, d, hcd, ha, hb⟩
      exact σ.1.injective ha ▸ σ.1.injective hb ▸ hcd
    have hiso : T₁ ≃g (K' ⊓ (H \ S)) := ⟨σ.1, fun {a b} ↦ by simp [T₁]⟩
    have hT₁S : (T₁ ⊔ S) \ S = T₁ := by
      ext u w; simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
      exact ⟨fun ⟨h, hnS⟩ ↦ h.elim id fun hS ↦ absurd hS hnS,
        fun h ↦ ⟨Or.inl h, (hT₁HS h).2⟩⟩
    have hw_le : w₀ ≤ (T₁.support \ S.support).ncard := by
      have hmin := minCutOverlapVertices_le (sup_le (hT₁HS.trans sdiff_le) hSH)
        (le_sup_right : S ≤ T₁ ⊔ S)
      rwa [hT₁S, iso_edgeSet_ncard_eq hiso, hσ, support_sup_eq, Set.union_sdiff_right] at hmin
    have himg_mem : ∀ x ∈ T₁.support \ S.support,
        σ.1 x ∈ (((A.image (stabEquiv σ).2 ∩ A).map backEmb : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx
      have hxH : x ∈ H.support := SimpleGraph.support_mono (hT₁HS.trans sdiff_le) hx.1
      obtain ⟨z, hxz⟩ := (SimpleGraph.mem_support T₁).mp hx.1
      have hHS_adj : (H \ S).Adj (σ.1 x) (σ.1 z) :=
        ((SimpleGraph.comap_adj (G := K' ⊓ (H \ S)) (f := σ.1.toEmbedding)).mp hxz).2
      have hσxH : σ.1 x ∈ H.support := SimpleGraph.support_mono sdiff_le ⟨σ.1 z, hHS_adj⟩
      have hσx_notS : σ.1 x ∉ S.support := mt (mem_support_iff_of_map_eq σ.2 x).mp hx.2
      let j : Fin m := eCompl ⟨σ.1 x, hσx_notS⟩
      have hxA : eCompl ⟨x, hx.2⟩ ∈ A := Finset.mem_map.mpr
        ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH⟩, rfl⟩
      have hjA : j ∈ A := Finset.mem_map.mpr
        ⟨⟨σ.1 x, hσx_notS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσxH⟩, rfl⟩
      have himg_eq : (stabEquiv σ).2 (eCompl ⟨x, hx.2⟩) = j := by
        simp [stabEquiv, cutStabDecompEquiv, conjPerm, j]
      have hj_inter : j ∈ A.image (stabEquiv σ).2 ∩ A :=
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hxA, himg_eq⟩, hjA⟩
      have hback : backEmb j = σ.1 x := by
        simp [backEmb, j]; rfl
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨j, hj_inter, hback⟩)
    refine hw_le.trans ?_
    have hcard_map : (((A.image (stabEquiv σ).2 ∩ A).map backEmb : Finset (Fin n)) :
        Set (Fin n)).ncard = (A.image (stabEquiv σ).2 ∩ A).card := by
      rw [Set.ncard_coe_finset, Finset.card_map]
    rw [← hcard_map]
    exact Set.ncard_le_ncard_of_injOn (σ.1 : Fin n → Fin n) himg_mem σ.1.injective.injOn
  have hprod_ratio :
      ({σ : cutStab S | w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card}.ncard : ℝ) /
        (Nat.card (cutStab S) : ℝ) =
      ({π : Equiv.Perm (Fin m) | w₀ ≤ (A.image π ∩ A).card}.ncard : ℝ) / (m.factorial : ℝ) := by
    let E_m : Set (Equiv.Perm (Fin m)) := {π | w₀ ≤ (A.image π ∩ A).card}
    have hAut_pos : 0 < Fintype.card (cutAutSupp S) := Fintype.card_pos_iff.mpr
      ⟨⟨1, fun u w ↦ Iff.rfl⟩⟩
    have htot_eq : Nat.card (cutStab S) = Fintype.card (cutAutSupp S) * m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr stabEquiv, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin]
    have hnum_eq : {σ : cutStab S | w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card}.ncard =
        Fintype.card (cutAutSupp S) * E_m.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have heqv : {σ : cutStab S | w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card} ≃
          cutAutSupp S × E_m :=
        { toFun := fun ⟨σ, h⟩ ↦ ((stabEquiv σ).1, ⟨(stabEquiv σ).2, h⟩)
          invFun := fun ⟨α, ⟨π, h⟩⟩ ↦ ⟨stabEquiv.symm (α, π),
            Set.mem_ofPred.mpr (by simpa only [Equiv.apply_symm_apply] using Set.mem_ofPred.mp h)⟩
          left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨α, ⟨π, _⟩⟩ ↦ Prod.ext (by simp) (Subtype.ext (by simp)) }
      rw [Fintype.card_congr heqv, Fintype.card_prod]
    have hAut_ne : (Fintype.card (cutAutSupp S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAut_pos.ne'
    change _ = (E_m.ncard : ℝ) / (m.factorial : ℝ)
    rw [htot_eq, hnum_eq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hAut_ne]
  have hprob_le : (uniformOn (graphCutCopies H S S)).real
      {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} ≤
      (4 * (v : ℝ)) ^ v * (m : ℝ) ^ (-(w₀ : ℝ)) := by
    rw [uniformOn_graphCutCopies_real_eq_stab]
    have hmono : ({σ : cutStab S |
        ((H \ S).map σ.1.toEmbedding ⊓ (H \ S)).edgeSet.ncard = ℓ}.ncard : ℝ) /
        (Nat.card (cutStab S) : ℝ) ≤
        ({σ : cutStab S | w₀ ≤ (A.image (stabEquiv σ).2 ∩ A).card}.ncard : ℝ) /
          (Nat.card (cutStab S) : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Set.ncard_le_ncard hsub_stab (Set.toFinite _))) (Nat.cast_nonneg _)
    have hperm := perm_inter_card_ge_prob_le A A hAcard hAcard hwv hwv (by omega : 2 * w₀ ≤ m)
    rw [max_self] at hperm
    exact (hmono.trans_eq hprod_ratio).trans hperm
  rcases Nat.eq_zero_or_pos uH with hu0 | hu_pos
  · have hv0 : v = 0 := by omega
    have hw0 : w₀ = 0 := by omega
    refine hprob_le.trans_eq ?_
    change (4 * (v : ℝ)) ^ v * (m : ℝ) ^ (-(w₀ : ℝ)) =
      (8 * (uH : ℝ)) ^ uH * (n : ℝ) ^ (-(w₀ : ℝ))
    rw [hv0, hw0, hu0]; simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : n ≤ 2 * m := by omega
      have hR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hm_rpow : (m : ℝ) ^ (-(w₀ : ℝ)) ≤ (2 : ℝ) ^ w₀ * (n : ℝ) ^ (-(w₀ : ℝ)) := by
      have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      calc (m : ℝ) ^ (-(w₀ : ℝ))
          ≤ ((n : ℝ) / 2) ^ (-(w₀ : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hhalf_pos hm_ge (neg_nonpos.mpr (Nat.cast_nonneg _))
        _ = (2 : ℝ) ^ w₀ * (n : ℝ) ^ (-(w₀ : ℝ)) := by
            rw [Real.rpow_neg hhalf_pos.le, Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv,
              Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    have hv_pow : (4 * (v : ℝ)) ^ v ≤ (4 * (uH : ℝ)) ^ uH := by
      rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
      · rw [hv0, pow_zero]
        exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * uH))
      · have hle1 : (4 * (v : ℝ)) ^ v ≤ (4 * (uH : ℝ)) ^ v :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 4 * v ≤ 4 * uH)) v
        exact hle1.trans (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 4 * uH)) (by omega))
    have h2_pow : (2 : ℝ) ^ w₀ ≤ (2 : ℝ) ^ uH := pow_le_pow_right₀ one_le_two hwuH
    refine hprob_le.trans ?_
    calc (4 * (v : ℝ)) ^ v * (m : ℝ) ^ (-(w₀ : ℝ))
        ≤ (4 * (uH : ℝ)) ^ uH * ((2 : ℝ) ^ uH * (n : ℝ) ^ (-(w₀ : ℝ))) :=
          mul_le_mul hv_pow
            (hm_rpow.trans (mul_le_mul_of_nonneg_right h2_pow (by positivity)))
            (by positivity) (by positivity)
      _ = (8 * (uH : ℝ)) ^ uH * (n : ℝ) ^ (-(w₀ : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, show 4 * (uH : ℝ) * 2 = 8 * (uH : ℝ) by ring]

end CutPermutationOverlap

/-! ### 3. Automatic `2 * v(H_n) ≤ n`, `lem:post-reduction-lower-bd`, and `lem:difficulty` -/

section PostReductionAndDifficulty

private noncomputable def cutErrorTerm {n : ℕ} (H : SimpleGraph (Fin n)) (ε δ : ℝ) : ℝ :=
  (((H.edgeSet.ncard + 1 : ℕ) : ℝ) * (8 * (H.support.ncard : ℝ)) ^ H.support.ncard *
    (1 + ε) ^ (-(δ * (H.edgeSet.ncard : ℝ))))

private lemma le_cutSup_of_le {n : ℕ} {H S T₀ : SimpleGraph (Fin n)} {c : ℝ}
    (hT₀ : T₀ ≤ H) (hc : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)) :
    (n : ℝ) ^ (-((((T₀.support \ S.support).ncard : ℝ)) / (((T₀ \ S).edgeSet.ncard : ℝ)))) ≤
      ⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H) (_ : c ≤ ((T \ S).edgeSet.ncard : ℝ)),
        (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) / (((T \ S).edgeSet.ncard : ℝ)))) := by
  let g : SimpleGraph (Fin n) → ℝ := fun T ↦
    (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) / (((T \ S).edgeSet.ncard : ℝ))))
  have h1 : g T₀ ≤ ⨆ (_ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)), g T₀ :=
    le_ciSup (f := fun _ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ) ↦ g T₀)
      (Set.toFinite _).bddAbove hc
  have h2 : (⨆ (_ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)), g T₀) ≤
      ⨆ (_ : T₀ ≤ H) (_ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)), g T₀ :=
    le_ciSup (f := fun _ : T₀ ≤ H ↦ ⨆ (_ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)), g T₀)
      (Set.toFinite _).bddAbove hT₀
  have h3 : (⨆ (_ : T₀ ≤ H) (_ : c ≤ ((T₀ \ S).edgeSet.ncard : ℝ)), g T₀) ≤
      ⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H) (_ : c ≤ ((T \ S).edgeSet.ncard : ℝ)), g T :=
    le_ciSup (f := fun T : SimpleGraph (Fin n) ↦
      ⨆ (_ : T ≤ H) (_ : c ≤ ((T \ S).edgeSet.ncard : ℝ)), g T) (Set.toFinite _).bddAbove T₀
  exact h1.trans (h2.trans h3)

/-- Automatic deduction of `2 * v(H) ≤ n` from weak density and `(1 + ε) * n^{-w/e} ≤ p ≤ 1`. -/
private lemma two_mul_support_le_of_thresh_le {n : ℕ} {H S T : SimpleGraph (Fin n)}
    (hv2 : 2 ≤ H.support.ncard) (hk : 0 < H.edgeSet.ncard)
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀)
    (hmul : (4 / (δ₀ * Real.log (1 + ε))) * (H.support.ncard : ℝ) *
      Real.log (H.support.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ))
    (hTH : T ≤ H) (hTe : δ₀ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ))
    {p : unitInterval}
    (hp : (1 + ε) * (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) /
      (((T \ S).edgeSet.ncard : ℝ)))) ≤ (p : ℝ)) :
    2 * H.support.ncard ≤ n := by
  let v := H.support.ncard
  let k := H.edgeSet.ncard
  let w := (T.support \ S.support).ncard
  let e := (T \ S).edgeSet.ncard
  have hvn : v ≤ n := by
    simpa using Set.ncard_le_ncard (Set.subset_univ H.support) (Set.toFinite _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he_pos : (0 : ℝ) < e := lt_of_lt_of_le (mul_pos hδ₀ hk_pos) hTe
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hw_le_v : (w : ℝ) ≤ v := Nat.cast_le.mpr <|
    Set.ncard_le_ncard (Set.sdiff_subset.trans (SimpleGraph.support_mono hTH)) (Set.toFinite _)
  have hp1 : (1 + ε) * (n : ℝ) ^ (-((w : ℝ) / (e : ℝ))) ≤ 1 := hp.trans p.2.2
  have hlog_le0 : Real.log ((1 + ε) * (n : ℝ) ^ (-((w : ℝ) / (e : ℝ)))) ≤ 0 :=
    (Real.log_le_log (mul_pos h1ε_pos (Real.rpow_pos_of_pos hn_pos _)) hp1).trans_eq Real.log_one
  rw [Real.log_mul h1ε_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
    Real.log_rpow hn_pos] at hlog_le0
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hratio_le : (w : ℝ) / (e : ℝ) ≤ (v : ℝ) / (δ₀ * (k : ℝ)) :=
    (div_le_div_of_nonneg_right hw_le_v he_pos.le).trans
      (div_le_div_of_nonneg_left hv_pos.le (mul_pos hδ₀ hk_pos) hTe)
  have hlog_ineq : Real.log (1 + ε) ≤ ((v : ℝ) / (δ₀ * (k : ℝ))) * Real.log (n : ℝ) := by
    have h1 : Real.log (1 + ε) ≤ ((w : ℝ) / (e : ℝ)) * Real.log (n : ℝ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hratio_le hlogn_nn)
  have hk_mul : δ₀ * Real.log (1 + ε) * (k : ℝ) ≤ (v : ℝ) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ineq (mul_pos hδ₀ hk_pos).le
    have hdk_ne : δ₀ * (k : ℝ) ≠ 0 := (mul_pos hδ₀ hk_pos).ne'
    calc δ₀ * Real.log (1 + ε) * (k : ℝ)
        = (δ₀ * (k : ℝ)) * Real.log (1 + ε) := by ring
      _ ≤ (δ₀ * (k : ℝ)) * (((v : ℝ) / (δ₀ * (k : ℝ))) * Real.log (n : ℝ)) := h1
      _ = (v : ℝ) * Real.log (n : ℝ) := by field_simp [hdk_ne]
  have h4v : 4 * (v : ℝ) * Real.log (v : ℝ) ≤ (v : ℝ) * Real.log (n : ℝ) := by
    have hdl_ne : δ₀ * Real.log (1 + ε) ≠ 0 := (mul_pos hδ₀ hlog1ε).ne'
    calc 4 * (v : ℝ) * Real.log (v : ℝ)
        = (δ₀ * Real.log (1 + ε)) *
            ((4 / (δ₀ * Real.log (1 + ε))) * (v : ℝ) * Real.log (v : ℝ)) := by
              field_simp [hdl_ne]
      _ ≤ (δ₀ * Real.log (1 + ε)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hmul (mul_pos hδ₀ hlog1ε).le
      _ ≤ (v : ℝ) * Real.log (n : ℝ) := hk_mul
  have hlog_pow : Real.log ((v : ℝ) ^ 4) ≤ Real.log (n : ℝ) := by
    rw [Real.log_pow]; norm_num; nlinarith
  have hv4_R : (v : ℝ) ^ 4 ≤ (n : ℝ) :=
    (Real.log_le_log_iff (pow_pos hv_pos 4) hn_pos).mp hlog_pow
  have hv4 : v ^ 4 ≤ n := by exact_mod_cast hv4_R
  have h2v_le_v4 : 2 * v ≤ v ^ 4 := by
    calc 2 * v ≤ 2 * 2 * 2 * v := by omega
      _ ≤ v * v * v * v := Nat.mul_le_mul_right v
          (Nat.mul_le_mul (Nat.mul_le_mul hv2 hv2) hv2)
      _ = v ^ 4 := by ring
  exact h2v_le_v4.trans hv4

/-- Non-asymptotic post-reduction MMSE lower bound for a fixed `n`. -/
private lemma plantedGraphCutMMSE_ge_nonasymptotic {n : ℕ} {H S : SimpleGraph (Fin n)}
    (hv2 : 2 ≤ H.support.ncard) (h2v : 2 * H.support.ncard ≤ n)
    (hSH : S ≤ H) {q : ℝ} (hq0 : 0 ≤ q)
    (hScard : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδq : δ < 1 - q) {p : unitInterval}
    (hp : (1 + ε) * (⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H)
        (_ : δ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ)),
        (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) /
          (((T \ S).edgeSet.ncard : ℝ))))) ≤ (p : ℝ)) :
    1 - δ / (1 - q) - 2 * Real.sqrt (cutErrorTerm H ε δ) ≤ plantedGraphCutMMSE n H S p := by
  by_cases hk0 : H.edgeSet.ncard = 0
  · exfalso
    have hbot : H = ⊥ := by
      rw [← SimpleGraph.edgeSet_eq_empty, ← Set.ncard_eq_zero (Set.toFinite _)]; exact hk0
    subst hbot; simp at hv2
  have hk_pos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hk0
  have hk_posR : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr hk_pos
  have h1q_pos : 0 < 1 - q := by linarith
  have hSleH_edge : S.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hSH) (Set.toFinite _)
  have hHS_ge : (1 - q) * (H.edgeSet.ncard : ℝ) ≤ ((H \ S).edgeSet.ncard : ℝ) := by
    rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hSH) (Set.toFinite _),
      Nat.cast_sub hSleH_edge]
    linarith
  have hHS_posR : 0 < ((H \ S).edgeSet.ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos h1q_pos hk_posR) hHS_ge
  have hHS_pos : 0 < (H \ S).edgeSet.ncard := Nat.cast_pos.mp hHS_posR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hp_pos : 0 < (p : ℝ) := by
    have hH_elig : δ * (H.edgeSet.ncard : ℝ) ≤ ((H \ S).edgeSet.ncard : ℝ) :=
      (mul_le_mul_of_nonneg_right hδq.le hk_posR.le).trans hHS_ge
    have hle := le_cutSup_of_le (le_rfl : H ≤ H) hH_elig
    exact lt_of_lt_of_le (mul_pos h1ε_pos (Real.rpow_pos_of_pos hn_pos _))
      ((mul_le_mul_of_nonneg_left hle h1ε_pos.le).trans hp)
  set δ' : ℝ := δ / (1 - q)
  have hδ'_pos : 0 < δ' := div_pos hδ h1q_pos
  let k_cut := (H \ S).edgeSet.ncard
  have hterm_le : ∀ ℓ ∈ Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut,
      (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
        (p : ℝ) ^ ℓ ≤
      (8 * (H.support.ncard : ℝ)) ^ H.support.ncard *
        (1 + ε) ^ (-(δ * (H.edgeSet.ncard : ℝ))) := by
    intro ℓ hℓ_mem
    rcases Finset.mem_Icc.mp hℓ_mem with ⟨hℓ_lo, hℓ_hi⟩
    rw [Nat.ceil_le] at hℓ_lo
    have hℓ_ge_δk : δ * (H.edgeSet.ncard : ℝ) ≤ (ℓ : ℝ) := by
      have h1 : δ * (H.edgeSet.ncard : ℝ) ≤ δ' * (k_cut : ℝ) := by
        dsimp only [δ', k_cut]
        calc δ * (H.edgeSet.ncard : ℝ)
            = (δ / (1 - q)) * ((1 - q) * (H.edgeSet.ncard : ℝ)) := by
                field_simp [h1q_pos.ne']
          _ ≤ (δ / (1 - q)) * ((H \ S).edgeSet.ncard : ℝ) :=
                mul_le_mul_of_nonneg_left hHS_ge hδ'_pos.le
      exact h1.trans hℓ_lo
    have hℓ_pos : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos hδ hk_posR) hℓ_ge_δk
    obtain ⟨T, hTH, _, hTedge, hTsupp⟩ := exists_subgraph_minCutOverlapVertices hSH hℓ_hi
    let w₀ := minCutOverlapVertices H S ℓ
    have hT_elig : δ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ) := by
      rwa [hTedge]
    have hp_ge_T : (1 + ε) * (n : ℝ) ^ (-((w₀ : ℝ) / (ℓ : ℝ))) ≤ (p : ℝ) := by
      have hle := le_cutSup_of_le hTH hT_elig
      rw [hTedge, hTsupp] at hle
      exact (mul_le_mul_of_nonneg_left hle h1ε_pos.le).trans hp
    have hp_pow_ge : (1 + ε) ^ ℓ * (n : ℝ) ^ (-(w₀ : ℝ)) ≤ (p : ℝ) ^ ℓ := by
      have h1 := pow_le_pow_left₀ (by positivity) hp_ge_T ℓ
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        show -((w₀ : ℝ) / (ℓ : ℝ)) * (ℓ : ℝ) = -(w₀ : ℝ) from by field_simp [hℓ_pos.ne']] at h1
      exact h1
    have hn_div_p : (n : ℝ) ^ (-(w₀ : ℝ)) / (p : ℝ) ^ ℓ ≤
        (1 + ε) ^ (-(δ * (H.edgeSet.ncard : ℝ))) := by
      have h1 : (n : ℝ) ^ (-(w₀ : ℝ)) / (p : ℝ) ^ ℓ ≤ ((1 + ε) ^ ℓ)⁻¹ := by
        rw [div_le_iff₀ (pow_pos hp_pos ℓ), inv_mul_eq_div, le_div_iff₀ (pow_pos h1ε_pos ℓ),
          mul_comm]
        exact hp_pow_ge
      have h2 : ((1 + ε) ^ ℓ)⁻¹ ≤ (1 + ε) ^ (-(δ * (H.edgeSet.ncard : ℝ))) := by
        rw [← Real.rpow_natCast (1 + ε) ℓ, ← Real.rpow_neg h1ε_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hℓ_ge_δk)
      exact h1.trans h2
    have hprob := prob_inter_graphCutCopies_eq_le hSH h2v hℓ_hi
    calc (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
          (p : ℝ) ^ ℓ
        ≤ ((8 * (H.support.ncard : ℝ)) ^ H.support.ncard * (n : ℝ) ^ (-(w₀ : ℝ))) /
            (p : ℝ) ^ ℓ := div_le_div_of_nonneg_right hprob (pow_pos hp_pos ℓ).le
      _ = (8 * (H.support.ncard : ℝ)) ^ H.support.ncard *
            ((n : ℝ) ^ (-(w₀ : ℝ)) / (p : ℝ) ^ ℓ) := mul_div_assoc _ _ _
      _ ≤ (8 * (H.support.ncard : ℝ)) ^ H.support.ncard *
            (1 + ε) ^ (-(δ * (H.edgeSet.ncard : ℝ))) :=
          mul_le_mul_of_nonneg_left hn_div_p (by positivity)
  have hsum_le : (∑ ℓ ∈ Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut,
      (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
        (p : ℝ) ^ ℓ) ≤ cutErrorTerm H ε δ := by
    have hcard_le : ((Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut).card : ℝ) ≤
        ((H.edgeSet.ncard + 1 : ℕ) : ℝ) := by
      have hsub : Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut ⊆ Finset.range (H.edgeSet.ncard + 1) := by
        intro ℓ hℓ
        have hk_le : k_cut ≤ H.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono sdiff_le) (Set.toFinite _)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hℓ).2.trans hk_le))
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, cutErrorTerm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      (Real.rpow_nonneg h1ε_pos.le _)
  have herr_pos : 0 < cutErrorTerm H ε δ := by
    dsimp only [cutErrorTerm]
    have hv_pos : (0 : ℝ) < H.support.ncard := by exact_mod_cast (by omega : 0 < H.support.ncard)
    exact mul_pos (mul_pos (by positivity) (pow_pos (by positivity) _))
      (Real.rpow_pos_of_pos h1ε_pos _)
  let η : ℝ := Real.sqrt (cutErrorTerm H ε δ)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr herr_pos
  have hmain := one_sub_plantedGraphCutMMSE_le hHS_pos hp_pos hδ'_pos hη_pos
  have hopt : η + η⁻¹ * (∑ ℓ ∈ Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut,
      (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
        (p : ℝ) ^ ℓ) ≤ 2 * η := by
    have h1 : η⁻¹ * (∑ ℓ ∈ Finset.Icc ⌈δ' * (k_cut : ℝ)⌉₊ k_cut,
        (uniformOn (graphCutCopies H S S)).real {K' | (K' ⊓ (H \ S)).edgeSet.ncard = ℓ} /
          (p : ℝ) ^ ℓ) ≤ η⁻¹ * cutErrorTerm H ε δ :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2 : η⁻¹ * cutErrorTerm H ε δ = η := by
      have hsq : η * η = cutErrorTerm H ε δ := Real.mul_self_sqrt herr_pos.le
      rw [← hsq, inv_mul_cancel_left₀ hη_pos.ne']
    linarith
  linarith

private lemma IsWeaklyDense.tendsto_sqrt_cutErrorTerm_zero {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun n ↦ 2 * Real.sqrt (cutErrorTerm (H n) ε δ)) Filter.atTop (nhds 0) := by
  have h1ε_pos : 0 < 1 + ε := by linarith
  let c : ℝ := Real.log (1 + ε)
  have hc_pos : 0 < c := Real.log_pos (by linarith)
  have hdc_pos : 0 < δ * c := mul_pos hδ hc_pos
  have hk_top := hH.tendsto_edgeSet_ncard
  let a : ℝ := (δ * c) / 4; have ha_pos : 0 < a := by positivity
  have hexp_bound : ∀ᶠ n in Filter.atTop,
      cutErrorTerm (H n) ε δ ≤ Real.exp (-(δ * c / 4) * ((H n).edgeSet.ncard : ℝ)) := by
    have hk_large : ∀ᶠ n in Filter.atTop, (a - Real.log a) ≤ a * ((H n).edgeSet.ncard : ℝ) :=
      (hk_top.eventually_ge_atTop ((a - Real.log a) / a)).mono fun n hn ↦ by
        rwa [div_le_iff₀ ha_pos, mul_comm] at hn
    filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos,
      hH.eventually_mul_log_le (16 / (δ * c)), hk_large] with n hv _ hmul _
    let v := (H n).support.ncard; let k := (H n).edgeSet.ncard
    have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have h8v_pos : (0 : ℝ) < 8 * v := by positivity
    dsimp only [cutErrorTerm]
    rw [← Real.exp_log (by positivity : 0 < (((k + 1 : ℕ) : ℝ) * (8 * (v : ℝ)) ^ v *
      (1 + ε) ^ (-(δ * (k : ℝ)))))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos h1ε_pos _).ne',
      Real.log_mul (by positivity) (pow_pos h8v_pos _).ne', Real.log_pow, Real.log_rpow h1ε_pos]
    have hlog_k : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * a * (k : ℝ) := by
      have hkp1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos (mul_pos ha_pos hkp1)
      rw [Real.log_mul ha_pos.ne' hkp1.ne'] at hlog_le; push_cast at hlog_le ⊢; linarith
    have hlog_8v : (v : ℝ) * Real.log (8 * (v : ℝ)) ≤ (δ * c / 4) * (k : ℝ) := by
      have hv2R : (2 : ℝ) ≤ v := by exact_mod_cast hv
      have h8le : 8 * (v : ℝ) ≤ (v : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((v : ℝ) - 2), sq_nonneg (v : ℝ)]
      have hlog_le : Real.log (8 * (v : ℝ)) ≤ 4 * Real.log (v : ℝ) :=
        (Real.log_le_log h8v_pos h8le).trans_eq (by rw [Real.log_pow]; norm_num)
      calc (v : ℝ) * Real.log (8 * (v : ℝ))
          ≤ (v : ℝ) * (4 * Real.log (v : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hvpos.le
        _ = (δ * c / 4) * ((16 / (δ * c)) * ((v : ℝ) * Real.log (v : ℝ))) := by
            field_simp [hdc_pos.ne']; ring
        _ ≤ (δ * c / 4) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hmul) (by positivity)
    have hlast : -(δ * (k : ℝ)) * Real.log (1 + ε) = -(δ * c) * (k : ℝ) := by dsimp only [c]; ring
    rw [hlast]; dsimp only [a] at hlog_k; linarith
  have htend_neg : Filter.Tendsto (fun n ↦ -(δ * c / 4) * ((H n).edgeSet.ncard : ℝ))
      Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (hk_top.const_mul_atTop ha_pos)).congr
      fun n ↦ by dsimp only [Function.comp_apply, a]; ring
  have herr_zero : Filter.Tendsto (fun n ↦ cutErrorTerm (H n) ε δ) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp htend_neg)
      (Filter.Eventually.of_forall fun n ↦ by dsimp only [cutErrorTerm]; positivity)
      hexp_bound
  simpa using ((Real.continuous_sqrt.tendsto 0).comp herr_zero).const_mul 2

private lemma le_liminf_of_eventually_sub_le {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1)
    {c : ℝ} (hseq : ∀ γ > 0, ∀ᶠ n in Filter.atTop, c - γ ≤ u n) :
    c ≤ Filter.liminf u Filter.atTop := by
  rw [Filter.le_liminf_iff'
    (Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (Filter.Eventually.of_forall h1))
    (Filter.isBoundedUnder_of ⟨0, h0⟩)]
  exact fun y hy ↦ (hseq (c - y) (sub_pos.mpr hy)).mono fun n hn ↦ by linarith

/-- Post-reduction impossibility lower bound for the planted `S^c`-graph problem: if `H_n` is
weakly dense, `q ∈ [0, 1)`, `S_n ≤ H_n` satisfies `|S_n| ≤ q |H_n|` eventually, and `p_n` exceeds
`(1 + ε)` times the maximum relative threshold `n^{-|V(T) \ V(S_n)| / |T \ S_n|}` over subgraphs
`T ≤ H_n` with `|T \ S_n| ≥ δ |H_n|`, then `1 - δ / (1 - q) ≤ liminf_n MMSE_{n, S_n}(p_n)`. -/
theorem lem_post_reduction_lower_bd {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {S : (n : ℕ) → SimpleGraph (Fin n)}
    (hS : ∀ᶠ n in Filter.atTop,
      S n ≤ H n ∧ ((S n).edgeSet.ncard : ℝ) ≤ q * ((H n).edgeSet.ncard : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in Filter.atTop,
      (1 + ε) * (⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H n)
        (_ : δ * ((H n).edgeSet.ncard : ℝ) ≤ ((T \ S n).edgeSet.ncard : ℝ)),
        (n : ℝ) ^ (-((((T.support \ (S n).support).ncard : ℝ)) /
          (((T \ S n).edgeSet.ncard : ℝ))))) ≤ (p n : ℝ)) :
    1 - δ / (1 - q) ≤
      Filter.liminf (fun n ↦ plantedGraphCutMMSE n (H n) (S n) (p n)) Filter.atTop := by
  refine le_liminf_of_eventually_sub_le
    (fun n ↦ plantedGraphCutMMSE_nonneg n (H n) (S n) (p n))
    (fun n ↦ plantedGraphCutMMSE_le_one n (H n) (S n) (p n)) fun γ hγ ↦ ?_
  by_cases hδq : 1 - q ≤ δ
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have h1 : 1 ≤ δ / (1 - q) := (one_le_div (sub_pos.mpr hq.2)).mpr hδq
    linarith [plantedGraphCutMMSE_nonneg n (H n) (S n) (p n)]
  · push Not at hδq
    have herr := (hH.tendsto_sqrt_cutErrorTerm_zero hε hδ).eventually_le_const hγ
    filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos,
      hH.eventually_mul_log_le (4 / (δ * Real.log (1 + ε))), hS, hp, herr] with
      n hv2 hk hmul hSn hpn herr_n
    have hSleH : (S n).edgeSet.ncard ≤ (H n).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hSn.1) (Set.toFinite _)
    have hH_elig : δ * ((H n).edgeSet.ncard : ℝ) ≤ ((H n \ S n).edgeSet.ncard : ℝ) := by
      rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hSn.1) (Set.toFinite _),
        Nat.cast_sub hSleH]
      have hkR : (0 : ℝ) < (H n).edgeSet.ncard := Nat.cast_pos.mpr hk
      nlinarith [hSn.2]
    have hp_Hn : (1 + ε) * (n : ℝ) ^ (-((((H n).support \ (S n).support).ncard : ℝ) /
        (((H n \ S n).edgeSet.ncard : ℝ)))) ≤ (p n : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_cutSup_of_le le_rfl hH_elig) (by linarith)).trans hpn
    have h2v := two_mul_support_le_of_thresh_le hv2 hk hε hδ hmul le_rfl hH_elig hp_Hn
    have hbd := plantedGraphCutMMSE_ge_nonasymptotic hv2 h2v hSn.1 hq.1 hSn.2 hε hδ hδq hpn
    linarith

private lemma exists_cutSup_le_phiThresh {n : ℕ} (hn1 : 1 ≤ n) {H : SimpleGraph (Fin n)}
    (hk : 0 < H.edgeSet.ncard) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ S ≤ H, (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) ∧
      (⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H)
        (_ : δ₀ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ)),
        (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) /
          (((T \ S).edgeSet.ncard : ℝ))))) ≤ phiThresh n H q := by
  classical
  let f : SimpleGraph (Fin n) → ℝ≥0∞ := fun S ↦
    ⨆ (J : SimpleGraph (Fin n)) (_ : S < J) (_ : J ≤ H), rhoCut J S
  let candS := (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun S ↦
    S ≤ H ∧ (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)
  obtain ⟨S, hSmem, hSmin⟩ := candS.exists_min_image f
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, by
      simp [mul_nonneg hq0 (Nat.cast_nonneg _)]⟩⟩
  rcases (Finset.mem_filter.mp hSmem).2 with ⟨hSH, hScard⟩
  have hrho_eq : rhoThresh H q = f S := by
    rw [rhoThresh_def]
    exact le_antisymm ((iInf₂_le S hSH).trans (iInf_le _ hScard))
      (le_iInf₂ fun S' hS'H ↦ le_iInf fun hS'c ↦
        hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'H, hS'c⟩))
  refine ⟨S, hSH, hScard, ?_⟩
  rw [phiThresh_of_lt_one H hq1, hrho_eq]
  have hphi_nn : 0 ≤ edgeThresh n (f S) := edgeThresh_nonneg n _
  refine ciSup_le fun T ↦ ?_
  by_cases hTH : T ≤ H
  · let _ : Nonempty (T ≤ H) := ⟨hTH⟩
    refine ciSup_le fun _ ↦ ?_
    by_cases hTe : δ₀ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ)
    · let _ : Nonempty (δ₀ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ)) := ⟨hTe⟩
      refine ciSup_le fun _ ↦ ?_
      have he_posR : 0 < ((T \ S).edgeSet.ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos hδ₀ (Nat.cast_pos.mpr hk)) hTe
      have he_pos : 0 < (T \ S).edgeSet.ncard := Nat.cast_pos.mp he_posR
      let J := T ⊔ S
      have hJH : J ≤ H := sup_le hTH hSH
      have hJsdiff_edge : (J \ S).edgeSet = (T \ S).edgeSet := by
        ext e; simp [J]
      have hJsdiff_supp : J.support \ S.support = T.support \ S.support := by
        rw [support_sup_eq, Set.union_sdiff_right]
      have hSJ : S < J := lt_of_le_of_ne le_sup_right fun hEq ↦ by
        have : (J \ S).edgeSet.ncard = 0 := by rw [← hEq, sdiff_self]; simp
        rw [hJsdiff_edge] at this; exact he_pos.ne' this
      have hrho_le : rhoCut T S ≤ f S := by
        have hEq : rhoCut T S = rhoCut J S := by
          rw [rhoCut_def, rhoCut_def, hJsdiff_edge, hJsdiff_supp]
        rw [hEq]
        exact le_iSup₂_of_le J hSJ (le_iSup_of_le hJH le_rfl)
      have hval_eq : (n : ℝ) ^ (-((((T.support \ S.support).ncard : ℝ)) /
          (((T \ S).edgeSet.ncard : ℝ)))) = edgeThresh n (rhoCut T S) := by
        let e := (T \ S).edgeSet.ncard
        let w := (T.support \ S.support).ncard
        rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
        · have htop : rhoCut T S = ⊤ := by
            rw [rhoCut_def, show (T.support \ S.support).ncard = 0 from hw0, Nat.cast_zero,
              ENNReal.div_zero (by exact_mod_cast he_pos.ne')]
          simp [w, hw0, htop]
        · have hne0 : rhoCut T S ≠ 0 := by
            rw [rhoCut_def]
            exact (ENNReal.div_pos (by exact_mod_cast he_pos.ne') (ENNReal.natCast_ne_top _)).ne'
          have hw_ne0 : (w : ℝ≥0∞) ≠ 0 := by exact_mod_cast hw_pos.ne'
          rw [edgeThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne0, rhoCut_def,
            ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl hw_ne0),
            ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      rw [hval_eq]
      exact edgeThresh_mono hn1 hrho_le
    · let _ : IsEmpty (δ₀ * (H.edgeSet.ncard : ℝ) ≤ ((T \ S).edgeSet.ncard : ℝ)) := ⟨hTe⟩
      rw [Real.iSup_of_isEmpty]
      exact hphi_nn
  · let _ : IsEmpty (T ≤ H) := ⟨hTH⟩
    rw [Real.iSup_of_isEmpty]
    exact hphi_nn

/-- Uniform-in-`q_n` sequential impossibility lower bound: for any weakly dense graph sequence
`H_n`, sequence `q_n ∈ [0, 1)`, margin `ε > 0`, and noise levels satisfying
`(1 + ε) * φ_{q_n}(H_n) ≤ p_n` eventually, every `δ > 0` satisfies
`1 - q_n - δ ≤ MMSE_n(p_n)` eventually. -/
theorem thm_lem_difficulty_seq {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℕ → ℝ} (hq : ∀ᶠ n in Filter.atTop, q n ∈ Set.Ico (0 : ℝ) 1)
    {p : ℕ → unitInterval} {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n in Filter.atTop, (1 + ε) * phiThresh n (H n) (q n) ≤ (p n : ℝ)) :
    ∀ δ > 0, ∀ᶠ n in Filter.atTop, 1 - q n - δ ≤ plantedSubgraphMMSE n (H n) (p n) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have herr := (hH.tendsto_sqrt_cutErrorTerm_zero hε hδ2).eventually_le_const hδ2
  filter_upwards [hH.eventually_two_le_support, hH.eventually_edgeSet_ncard_pos,
    hH.eventually_mul_log_le (4 / ((δ / 2) * Real.log (1 + ε))), hq, hp, herr] with
    n hv2 hk hmul hqn hpn herr_n
  by_cases hqδ : 1 - q n ≤ δ
  · linarith [plantedSubgraphMMSE_nonneg n (H n) (p n)]
  · push Not at hqδ
    have hδ2_lt : δ / 2 < 1 - q n := by linarith
    have hvn : (H n).support.ncard ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (H n).support) (Set.toFinite _)
    have hn1 : 1 ≤ n := by omega
    obtain ⟨Sn, hSnH, hSnCard, hsup_le⟩ :=
      exists_cutSup_le_phiThresh hn1 hk hqn.1 hqn.2 hδ2
    have hpn_sup : (1 + ε) * (⨆ (T : SimpleGraph (Fin n)) (_ : T ≤ H n)
        (_ : (δ / 2) * ((H n).edgeSet.ncard : ℝ) ≤ ((T \ Sn).edgeSet.ncard : ℝ)),
        (n : ℝ) ^ (-((((T.support \ Sn.support).ncard : ℝ)) /
          (((T \ Sn).edgeSet.ncard : ℝ))))) ≤ (p n : ℝ) :=
      (mul_le_mul_of_nonneg_left hsup_le (by linarith)).trans hpn
    have hSleH : Sn.edgeSet.ncard ≤ (H n).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hSnH) (Set.toFinite _)
    have hH_elig : (δ / 2) * ((H n).edgeSet.ncard : ℝ) ≤ ((H n \ Sn).edgeSet.ncard : ℝ) := by
      rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hSnH) (Set.toFinite _),
        Nat.cast_sub hSleH]
      have hkR : (0 : ℝ) < (H n).edgeSet.ncard := Nat.cast_pos.mpr hk
      nlinarith [hSnCard]
    have hp_Hn : (1 + ε) * (n : ℝ) ^ (-((((H n).support \ Sn.support).ncard : ℝ) /
        (((H n \ Sn).edgeSet.ncard : ℝ)))) ≤ (p n : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_cutSup_of_le le_rfl hH_elig) (by linarith)).trans hpn_sup
    have h2v := two_mul_support_le_of_thresh_le hv2 hk hε hδ2 hmul le_rfl hH_elig hp_Hn
    have hcut :=
      plantedGraphCutMMSE_ge_nonasymptotic hv2 h2v hSnH hqn.1 hSnCard hε hδ2 hδ2_lt hpn_sup
    have hcut' : 1 - (δ / 2) / (1 - q n) - δ / 2 ≤ plantedGraphCutMMSE n (H n) Sn (p n) := by
      linarith
    have hred := lem_reduction n hSnH hSnCard (p n)
    have h1q_pos : 0 < 1 - q n := sub_pos.mpr hqn.2
    have h1q_le1 : 1 - q n ≤ 1 := by linarith [hqn.1]
    have hmul_lb : 1 - q n - δ ≤
        (1 - (δ / 2) / (1 - q n) - δ / 2) * (1 - q n) := by
      have hEq : (1 - (δ / 2) / (1 - q n) - δ / 2) * (1 - q n) =
          1 - q n - δ / 2 - (δ / 2) * (1 - q n) := by
        field_simp [h1q_pos.ne']
      rw [hEq]; nlinarith
    exact hmul_lb.trans ((mul_le_mul_of_nonneg_right hcut' h1q_pos.le).trans hred)

/-- Constant-`q` impossibility lower bound in explicit `(1 + ε)` margin form: if `H_n` is weakly
dense, `q ∈ [0, 1)`, `ε > 0`, and `(1 + ε) * φ_q(H_n) ≤ p_n` eventually, then
`1 - q ≤ liminf_n MMSE_n(p_n)`. -/
theorem lem_difficulty_of_eventually_ge {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval} {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n in Filter.atTop, (1 + ε) * phiThresh n (H n) q ≤ (p n : ℝ)) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop :=
  le_liminf_of_eventually_sub_le
    (fun n ↦ plantedSubgraphMMSE_nonneg n (H n) (p n))
    (fun n ↦ plantedSubgraphMMSE_le_one n (H n) (p n))
    (thm_lem_difficulty_seq hH (Filter.Eventually.of_forall fun _ ↦ hq) hε hp)

/-- Constant-`q` impossibility lower bound in `EReal`: if `H_n` is weakly dense, `q ∈ [0, 1)`,
and `1 < liminf_n (p_n / φ_q(H_n))` in `EReal`, then `1 - q ≤ liminf_n MMSE_n(p_n)`. -/
theorem lem_difficulty {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : 1 < Filter.liminf (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
      Filter.atTop) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop := by
  let u : ℕ → EReal := fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal)
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ (((1 + ε : ℝ) : EReal)) < Filter.liminf u Filter.atTop := by
    by_cases htop : Filter.liminf u Filter.atTop = ⊤
    · exact ⟨1, one_pos, htop ▸ EReal.coe_lt_top _⟩
    · have hbot : Filter.liminf u Filter.atTop ≠ ⊥ :=
        (lt_trans (EReal.bot_lt_coe 1) hp).ne'
      let L : ℝ := (Filter.liminf u Filter.atTop).toReal
      have hL_coe : (L : EReal) = Filter.liminf u Filter.atTop := EReal.coe_toReal htop hbot
      have h1L : 1 < L := by rw [← EReal.coe_lt_coe_iff, hL_coe]; exact hp
      refine ⟨(L - 1) / 2, by linarith, ?_⟩
      rw [← hL_coe, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨ε, hε, hlt⟩ := hex_ε
  refine lem_difficulty_of_eventually_ge hH hq hε ?_
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt, hH.eventually_edgeSet_ncard_pos] with
    n hn hk
  have hphi_pos : 0 < phiThresh n (H n) q :=
    phiTildeThresh_eq_phiThresh (H n) hq.1 ▸ phiTildeThresh_pos hk hq.1 hq.2
  exact ((lt_div_iff₀ hphi_pos).mp (EReal.coe_lt_coe_iff.mp hn)).le

/-- Constant-`q` impossibility lower bound in `ℝ`: if `H_n` is weakly dense, `q ∈ [0, 1)`, and
`1 < liminf_n (p_n / φ_q(H_n))` in `ℝ`, then `1 - q ≤ liminf_n MMSE_n(p_n)`. -/
theorem lem_difficulty_real {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : 1 < Filter.liminf (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) Filter.atTop) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop := by
  let u : ℕ → ℝ := fun n ↦ (p n : ℝ) / phiThresh n (H n) q
  let ε : ℝ := (Filter.liminf u Filter.atTop - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ div_nonneg (p n).2.1 (phiThresh_nonneg n (H n) q)⟩
  have hev := Filter.eventually_lt_of_lt_liminf (b := 1 + ε) (by dsimp only [ε]; linarith) hbdd
  refine lem_difficulty_of_eventually_ge hH hq hε ?_
  filter_upwards [hev, hH.eventually_edgeSet_ncard_pos] with n hn hk
  have hphi_pos : 0 < phiThresh n (H n) q :=
    phiTildeThresh_eq_phiThresh (H n) hq.1 ▸ phiTildeThresh_pos hk hq.1 hq.2
  exact ((lt_div_iff₀ hphi_pos).mp hn).le

end PostReductionAndDifficulty

end Papers.arxiv_2503_15723
