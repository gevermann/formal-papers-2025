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

public import Papers.arxiv_2503_15723.MonotoneDuality

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Worst-Case Uniform Prior for Subgraph-Isomorphism Properties (`arxiv-2503.15723`)

Formalizes permutation symmetry of `plantedSubsetMMSE` and `lem:unif-is-worst-case`
(`real_appendix_iz.tex:44-66`): for planted subgraph recovery (`isoCopies H`), the uniform prior
is least favorable among all priors supported on `graphEdgeFinset '' isoCopies H`, so the
minimax rate equals `plantedSubgraphMMSE n H p`.

## Main declarations

- `Papers.«arxiv-2503.15723».finsetPermEquiv`, `plantedSubsetMMSE_map_perm`
- `Papers.«arxiv-2503.15723».lem_unif_is_worst_case`

## Source correspondence

- `real_appendix_iz.tex:44-66` (`lem:unif-is-worst-case`).
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

section UniformWorstCase

/-- Equivalence on `Finset X` induced by a ground permutation `τp : Equiv.Perm X`. -/
def finsetPermEquiv {X : Type*} (τp : Equiv.Perm X) : Finset X ≃ Finset X where
  toFun A := A.map τp.toEmbedding; invFun A := A.map τp.symm.toEmbedding
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

lemma finsetPermEquiv_apply {X : Type*} (τp : Equiv.Perm X) (A : Finset X) :
    finsetPermEquiv τp A = A.map τp.toEmbedding := rfl

private lemma finsetPermEquiv_comp {X : Type*} (τ₁ τ₂ : Equiv.Perm X) (A : Finset X) :
    finsetPermEquiv τ₁ (finsetPermEquiv τ₂ A) = finsetPermEquiv (τ₁ * τ₂) A := by
  ext x; simp only [finsetPermEquiv_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨z, hz, hy⟩, hx⟩ ↦ ⟨z, hz, hx ▸ hy ▸ rfl⟩,
    fun ⟨z, hz, hx⟩ ↦ ⟨τ₂ z, ⟨z, hz, rfl⟩, hx⟩⟩

private lemma finsetPermEquiv_one {X : Type*} (A : Finset X) :
    finsetPermEquiv (1 : Equiv.Perm X) A = A := by
  ext x; simp [finsetPermEquiv_apply, show (1 : Equiv.Perm X).symm x = x from rfl]

private lemma bernoulliFinsetMeasure_map_perm {X : Type*} [Fintype X] (τp : Equiv.Perm X)
    (p : unitInterval) :
    (bernoulliFinsetMeasure X p).map (finsetPermEquiv τp) = bernoulliFinsetMeasure X p := by
  classical
  let _ := measFinset X; refine measure_eq_of_real_singleton_eq' fun A ↦ ?_
  rw [measureReal_def, Measure.map_apply (measurable_of_finite_finset _)
      (measurableSet_singleton_finset A), show (finsetPermEquiv τp) ⁻¹' {A} =
      {(finsetPermEquiv τp).symm A} by ext B; simp [Equiv.eq_symm_apply], ← measureReal_def,
    bernoulliFinsetMeasure_real_singleton, bernoulliFinsetMeasure_real_singleton,
    BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def]
  simp [finsetPermEquiv]

private noncomputable def permEuclideanVec {X : Type*} [Fintype X] (τp : Equiv.Perm X)
    (v : EuclideanSpace ℝ (Fin (Fintype.card X))) : EuclideanSpace ℝ (Fin (Fintype.card X)) :=
  WithLp.toLp 2 fun i ↦ v ((Fintype.equivFin X) (τp.symm ((Fintype.equivFin X).symm i)))

private lemma permEuclideanVec_indicatorVec {X : Type*} [Fintype X] (τp : Equiv.Perm X)
    (A : Finset X) :
    permEuclideanVec τp (indicatorVec X A) = indicatorVec X (finsetPermEquiv τp A) := by
  classical
  ext i; simp only [permEuclideanVec, PiLp.toLp_apply, indicatorVec_def, finsetIndicatorVec_def,
    Equiv.symm_apply_apply, finsetPermEquiv]
  simp [show τp.symm ((Fintype.equivFin X).symm i) ∈ A ↔
    ∃ a ∈ A, τp a = (Fintype.equivFin X).symm i from
    ⟨fun h ↦ ⟨_, h, by simp⟩, fun ⟨_, ha, h⟩ ↦ h ▸ by simpa using ha⟩]

private lemma norm_sq_permEuclideanVec_sub {X : Type*} [Fintype X] (τp : Equiv.Perm X)
    (u v : EuclideanSpace ℝ (Fin (Fintype.card X))) :
    ‖permEuclideanVec τp u - permEuclideanVec τp v‖ ^ 2 = ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv ((Fintype.equivFin X).symm.trans (τp.symm.trans (Fintype.equivFin X)))
    _ _ fun i ↦ ?_; simp [permEuclideanVec]

private lemma subsetBayesRisk_map_perm_le {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (τp : Equiv.Perm X) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    plantedSubsetMMSE X k π p ≤ subsetBayesRisk X k (π.map (finsetPermEquiv τp)) p Ahat := by
  classical
  let φ := finsetPermEquiv τp; have hmφ : Measurable φ := measurable_of_finite_finset _
  have hjoint : plantedSubsetJoint X (π.map φ) p =
      (plantedSubsetJoint X π p).map (Prod.map φ φ) := by
    have h1 := (congrArg (Measure.prod (π.map φ)) (bernoulliFinsetMeasure_map_perm τp p).symm).trans
      (Measure.map_prod_map π (bernoulliFinsetMeasure X p) hmφ hmφ)
    rw [plantedSubsetJoint_def, plantedSubsetJoint_def, h1,
      Measure.map_map (measurable_of_finite_finset_prod _) (measurable_of_finite_finset_prod _),
      Measure.map_map (measurable_of_finite_finset_prod _) (measurable_of_finite_finset_prod _)]
    congr 1; funext ⟨A, B⟩; exact Prod.ext rfl (by ext x; simp [φ, finsetPermEquiv_apply])
  refine (plantedSubsetMMSE_le_subsetBayesRisk k π p fun Y ↦
    permEuclideanVec τp⁻¹ (Ahat (φ Y))).trans_eq ?_
  rw [subsetBayesRisk_def, subsetBayesRisk_def, hjoint,
    integral_map (measurable_of_finite_finset_prod _).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  have h2 : permEuclideanVec τp⁻¹ (indicatorVec X (φ ω.1)) = indicatorVec X ω.1 := by
    rw [permEuclideanVec_indicatorVec, finsetPermEquiv_comp, inv_mul_cancel, finsetPermEquiv_one]
  rw [← h2]; exact norm_sq_permEuclideanVec_sub τp⁻¹ (Ahat (φ ω.2)) (indicatorVec X (φ ω.1))

/-- Permutation symmetry of `plantedSubsetMMSE`: relabeling coordinates preserves MMSE. -/
theorem plantedSubsetMMSE_map_perm {X : Type*} [Fintype X] (k : ℕ) (π : Measure (Finset X))
    [IsProbabilityMeasure π] (τp : Equiv.Perm X) (p : unitInterval) :
    plantedSubsetMMSE X k (π.map (finsetPermEquiv τp)) p = plantedSubsetMMSE X k π p := by
  have h1 : plantedSubsetMMSE X k π p ≤ plantedSubsetMMSE X k (π.map (finsetPermEquiv τp)) p :=
    (plantedSubsetMMSE_eq_iInf_subsetBayesRisk k (π.map (finsetPermEquiv τp)) p).symm ▸
      le_ciInf fun Ahat ↦ subsetBayesRisk_map_perm_le k π τp p Ahat
  have hid : (π.map (finsetPermEquiv τp)).map (finsetPermEquiv τp⁻¹) = π := by
    rw [Measure.map_map (measurable_of_finite_finset _) (measurable_of_finite_finset _),
      show (finsetPermEquiv τp⁻¹ : Finset X → Finset X) ∘ finsetPermEquiv τp = id from
        funext fun A ↦ by rw [Function.comp_apply, finsetPermEquiv_comp, inv_mul_cancel,
          finsetPermEquiv_one, id_eq], Measure.map_id]
  refine le_antisymm ?_ h1
  conv_rhs => rw [← hid, plantedSubsetMMSE_eq_iInf_subsetBayesRisk]
  exact le_ciInf fun Ahat ↦ subsetBayesRisk_map_perm_le k _ τp⁻¹ p Ahat

private def edgePerm {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Equiv.Perm (BooleanFunction.GraphEdge (Fin n)) where
  toFun e := ⟨Sym2.map g e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    simpa using g.injective.ne (by simpa using he)⟩
  invFun e := ⟨Sym2.map g.symm e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v => simpa using g.symm.injective.ne (by simpa using he)⟩
  left_inv _ := by ext; simp [Sym2.map_map]
  right_inv _ := by ext; simp [Sym2.map_map]

private lemma edgePerm_mul {n : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) :
    edgePerm (g₁ * g₂) = edgePerm g₁ * edgePerm g₂ := by ext; simp [edgePerm, Sym2.map_map]

private lemma edgePerm_one (n : ℕ) : edgePerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext; simp [edgePerm]

private def permGraph {n : ℕ} (g : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj (g.symm u) (g.symm v)
  symm := ⟨fun _ _ h ↦ h.symm⟩; loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private def isoPermGraph {n : ℕ} (g : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    G ≃g permGraph g G where toEquiv := g; map_rel_iff' := by simp [permGraph]

private lemma graphEdgeFinset_permGraph {n : ℕ} (g : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    graphEdgeFinset (permGraph g G) = finsetPermEquiv (edgePerm g) (graphEdgeFinset G) := by
  classical
  ext e; rw [mem_graphEdgeFinset_iff, finsetPermEquiv_apply, Finset.mem_map]
  simp only [Equiv.coe_toEmbedding, mem_graphEdgeFinset_iff]
  refine ⟨fun he ↦ ⟨(edgePerm g).symm e, ?_, by simp⟩, fun ⟨e₀, he₀, h⟩ ↦ h ▸ ?_⟩
  · rcases e with ⟨e', _⟩; induction e' using Sym2.ind; simpa [edgePerm, permGraph] using he
  · rcases e₀ with ⟨e', _⟩; induction e' using Sym2.ind; simpa [edgePerm, permGraph] using he₀

private lemma perm_of_mem_isoCopies' {n : ℕ} {H : SimpleGraph (Fin n)} {A₀ A₁ : Finset _}
    (h0 : A₀ ∈ graphEdgeFinset '' isoCopies H) (h1 : A₁ ∈ graphEdgeFinset '' isoCopies H) :
    ∃ g : Equiv.Perm (Fin n), A₁ = finsetPermEquiv (edgePerm g) A₀ := by
  obtain ⟨G₀, hG₀, rfl⟩ := h0; obtain ⟨G₁, hG₁, rfl⟩ := h1
  obtain ⟨iso₀⟩ := mem_isoCopies_iff.mp hG₀; obtain ⟨iso₁⟩ := mem_isoCopies_iff.mp hG₁
  let iso : G₀ ≃g G₁ := iso₀.symm.trans iso₁
  have hG : G₁ = permGraph iso.toEquiv G₀ := by
    ext u v; change G₁.Adj u v ↔ G₀.Adj (iso.symm u) (iso.symm v); exact iso.symm.map_rel_iff.symm
  exact ⟨iso.toEquiv, (congrArg graphEdgeFinset hG).trans (graphEdgeFinset_permGraph _ _)⟩

private lemma plantedSubsetMMSE_uniformOn_isoCopies {n : ℕ} (H : SimpleGraph (Fin n))
    (p : unitInterval) :
    plantedSubsetMMSE (BooleanFunction.GraphEdge (Fin n)) H.edgeSet.ncard
        (uniformOn (graphEdgeFinset '' isoCopies H)) p = plantedSubgraphMMSE n H p := by
  classical
  by_cases hk : H.edgeSet.ncard = 0
  · simp [plantedSubsetMMSE_def, plantedSubgraphMMSE_def, hk]
  · have hH : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hk
    let X := BooleanFunction.GraphEdge (Fin n); let e := graphEdgeEquiv (Fin n)
    let 𝒜 : Set (Finset X) := graphEdgeFinset '' isoCopies H
    let _ := isProbabilityMeasure_uniformOn_isoCopies H
    let _ : IsProbabilityMeasure (uniformOn 𝒜) := ProbabilityTheory.isProbabilityMeasure_uniformOn
      (Set.toFinite _) ⟨_, H, self_mem_isoCopies H, rfl⟩
    have hunifA : ∀ᵐ A ∂(uniformOn 𝒜), A.card = H.edgeSet.ncard :=
      ae_card_of_uniform_prior (𝒜 := 𝒜) (fun A ⟨G, hG, hGA⟩ ↦ by
        obtain ⟨iso⟩ := mem_isoCopies_iff.mp hG
        rw [← hGA, card_graphEdgeFinset, ← iso_edgeSet_ncard_eq iso]) (uniformOn_ae_mem' 𝒜)
    have h𝒜card : 𝒜.ncard = (isoCopies H).ncard :=
      Set.ncard_image_of_injective _ fun _ _ h ↦ e.injective h
    have hmap_unif : (uniformOn (isoCopies H)).map e = uniformOn 𝒜 := by
      let _ := measFinset X; refine measure_eq_of_real_singleton_eq' fun A ↦ ?_
      rw [measureReal_def, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton_finset A), show e ⁻¹' {A} = {e.symm A} by
          ext; simp [Equiv.eq_symm_apply],
        ← measureReal_def, uniformOn_singleton_real', uniformOn_singleton_real']
      have hmem : e.symm A ∈ isoCopies H ↔ A ∈ 𝒜 := ⟨fun h ↦ ⟨e.symm A, h, e.apply_symm_apply A⟩,
        fun ⟨G, hG, hGA⟩ ↦ by rwa [show e.symm A = G from e.symm_apply_eq.mpr hGA.symm]⟩
      by_cases hA : A ∈ 𝒜 <;> simp [hA, hmem.mpr, hmem.not.mpr, h𝒜card]
    have hjoint : (plantedSubgraphJoint n H p).map (Prod.map e e) =
        plantedSubsetJoint X (uniformOn 𝒜) p := by
      rw [plantedSubgraphJoint_def, plantedSubsetJoint_def,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        show Prod.map ⇑e ⇑e ∘ (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
            (ω.1, ω.1 ⊔ ω.2)) = (fun ω : Finset X × Finset X ↦ (ω.1, ω.1 ∪ ω.2)) ∘
            Prod.map ⇑e ⇑e from by funext ⟨_, _⟩; exact Prod.ext rfl (by simp [e,
              graphEdgeEquiv_apply]),
        ← Measure.map_map (measurable_of_finite_finset_prod _) (measurable_of_countable _),
        ← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
        hmap_unif, map_graphEdgeEquiv_binomialRandom]
    rw [nishimori_plantedSubset hH (uniformOn 𝒜) hunifA p, nishimori_plantedSubgraph hH p,
      ← hjoint, integral_map (measurable_of_countable _).aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
    congr 2; refine integral_congr_ae (ae_of_all _ fun ⟨H₁, G⟩ ↦ ?_); dsimp only [Prod.map]
    have hM0 : ((isoCopies H).ncard : ℝ) ≠ 0 := by
      exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr (isoCopies_nonempty H)).ne'
    have hsum_eq : ∀ f : Finset X → ℝ,
        (∑ A' : Finset X with A' ⊆ e G, (uniformOn 𝒜).real {A'} * f A') =
          ((isoCopies H).ncard : ℝ)⁻¹ * ∑ H' ∈ isoCopiesSubgraphs n H G, f (e H') := fun f ↦ by
      rw [← Finset.sum_image (f := f) (g := e) (fun _ _ _ _ h ↦ e.injective h), Finset.mul_sum]
      have himg : (isoCopiesSubgraphs n H G).image e =
          (Finset.univ.filter (· ⊆ e G)).filter (· ∈ 𝒜) := by
        ext A'; simp only [Finset.mem_image, mem_isoCopiesSubgraphs_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨H', ⟨hH', hle⟩, hEq⟩ ↦ ⟨hEq ▸ by simpa [e, graphEdgeEquiv_apply] using hle,
          ⟨H', hH', hEq⟩⟩, fun ⟨hle, H', hH', hEq⟩ ↦ ⟨H', ⟨hH', by
          rw [← graphEdgeFinset_le_iff]; simpa [e, graphEdgeEquiv_apply, hEq] using hle⟩, hEq⟩⟩
      rw [Finset.sum_filter, himg, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A' _ ↦ ?_; rw [uniformOn_singleton_real', h𝒜card]
      by_cases hsub : A' ⊆ e G <;> by_cases hA' : A' ∈ 𝒜 <;> simp [hsub, hA']
    have hZ := hsum_eq (fun _ ↦ 1); simp_rw [mul_one] at hZ; rw [← subsetPosteriorNorm_def] at hZ
    have hnum := hsum_eq (fun A' ↦ ((e H₁ ∩ A').card : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, e, graphEdgeEquiv_apply,
      ← graphEdgeFinset_inf, card_graphEdgeFinset] at hZ hnum
    dsimp only [e]; simp only [graphEdgeEquiv_apply]; rw [hZ, hnum, subgraphPosteriorCount_def]
    by_cases hcnt : ((isoCopiesSubgraphs n H G).card : ℝ) = 0; · simp [hcnt]
    simp only [mul_inv_rev, inv_inv]
    rw [mul_assoc, ← mul_assoc ((isoCopies H).ncard : ℝ), mul_inv_cancel₀ hM0, one_mul]

private lemma plantedSubsetMMSE_le_plantedSubgraphMMSE {n : ℕ} (H : SimpleGraph (Fin n))
    (p : unitInterval) (π : Measure (Finset (BooleanFunction.GraphEdge (Fin n))))
    [IsProbabilityMeasure π] (hsupp : ∀ᵐ A ∂π, A ∈ graphEdgeFinset '' isoCopies H) :
    plantedSubsetMMSE (BooleanFunction.GraphEdge (Fin n)) H.edgeSet.ncard π p ≤
      plantedSubgraphMMSE n H p := by
  classical
  let X := BooleanFunction.GraphEdge (Fin n); let 𝒜 := graphEdgeFinset '' isoCopies H
  let S_n := Equiv.Perm (Fin n); let c : S_n → ℝ := fun _ ↦ (Fintype.card S_n : ℝ)⁻¹
  let w : S_n → Finset X → ℝ := fun g A ↦ π.real {finsetPermEquiv (edgePerm g⁻¹) A}
  have hc0 : ∀ g ∈ Finset.univ, 0 ≤ c g := fun _ _ ↦ by positivity
  have hc1 : ∑ g ∈ Finset.univ, c g = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hw0 : ∀ g ∈ Finset.univ, ∀ A, 0 ≤ w g A := fun _ _ _ ↦ measureReal_nonneg
  have hw1 : ∀ g ∈ Finset.univ, ∑ A : Finset X, w g A = 1 := fun g _ ↦ by
    let _ := measFinset X
    rw [Fintype.sum_equiv (finsetPermEquiv (edgePerm g⁻¹)) _ (fun B ↦ π.real {B}) (fun _ ↦ rfl),
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hprior : ∀ g : S_n, priorOfWeight (w g) = π.map (finsetPermEquiv (edgePerm g)) := fun g ↦ by
    let _ := measFinset X
    let _ := isProbabilityMeasure_priorOfWeight (hw0 g (Finset.mem_univ _))
      (hw1 g (Finset.mem_univ _))
    refine measure_eq_of_real_singleton_eq' fun A ↦ ?_
    rw [priorOfWeight_singleton_real (hw0 g (Finset.mem_univ _)), measureReal_def,
      Measure.map_apply (measurable_of_finite_finset _) (measurableSet_singleton_finset A),
      show finsetPermEquiv (edgePerm g) ⁻¹' {A} = {finsetPermEquiv (edgePerm g⁻¹) A} by
        ext B; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, finsetPermEquiv_comp, ← edgePerm_mul, inv_mul_cancel,
            edgePerm_one, finsetPermEquiv_one], fun h ↦ by rw [h, finsetPermEquiv_comp,
            ← edgePerm_mul, mul_inv_cancel, edgePerm_one, finsetPermEquiv_one]⟩, ← measureReal_def]
  have hconc := plantedSubsetMMSE_concave_sum H.edgeSet.ncard p Finset.univ hc0 hc1 hw0 hw1
  rw [Finset.sum_congr rfl fun g _ ↦ by rw [hprior g, plantedSubsetMMSE_map_perm],
    ← Finset.sum_mul, hc1, one_mul] at hconc
  let wavg : Finset X → ℝ := ∑ g : S_n, c g • w g
  have hwavg_zero : ∀ A ∉ 𝒜, wavg A = 0 := fun A hA ↦ by
    dsimp only [wavg]; rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hnot : finsetPermEquiv (edgePerm g⁻¹) A ∉ 𝒜 := fun ⟨G, hG, hGA⟩ ↦ hA <| by
      obtain ⟨iso⟩ := mem_isoCopies_iff.mp hG
      refine ⟨permGraph g G, mem_isoCopies_iff.mpr ⟨iso.trans (isoPermGraph g G)⟩, ?_⟩
      rw [graphEdgeFinset_permGraph, hGA, finsetPermEquiv_comp, ← edgePerm_mul, mul_inv_cancel,
        edgePerm_one, finsetPermEquiv_one]
    simp [w, by_contra fun hne ↦ hnot (ae_mem_of_prior_support hsupp hne)]
  have hwavg_const : ∀ A₀ ∈ 𝒜, ∀ A₁ ∈ 𝒜, wavg A₁ = wavg A₀ := fun A₀ hA₀ A₁ hA₁ ↦ by
    obtain ⟨g₀, rfl⟩ := perm_of_mem_isoCopies' hA₀ hA₁
    simp only [wavg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, ← Finset.mul_sum]
    congr 1; refine Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun g ↦ ?_
    dsimp only [w, Equiv.coe_mulLeft]
    rw [finsetPermEquiv_comp, ← edgePerm_mul, mul_inv_rev, inv_inv]
  have hwavg1 : ∑ A : Finset X, wavg A = 1 := by
    simp_rw [wavg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [hw1 g hg, mul_one], hc1]
  have hwavg_eq : ∀ A : Finset X, wavg A = (uniformOn 𝒜).real {A} := fun A ↦ by
    rw [uniformOn_singleton_real']
    by_cases hA : A ∈ 𝒜
    · simp only [hA, ↓reduceIte]; have hfin := Set.toFinite 𝒜
      have horbit : 1 = (𝒜.ncard : ℝ) * wavg A := by
        rw [← hwavg1, ← Finset.sum_subset (Finset.subset_univ hfin.toFinset) fun B _ hB ↦
            hwavg_zero B fun h ↦ hB (hfin.mem_toFinset.mpr h),
          Finset.sum_congr rfl fun B hB ↦ hwavg_const A hA B (hfin.mem_toFinset.mp hB),
          Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
      have h𝒜0 : (𝒜.ncard : ℝ) ≠ 0 := by exact_mod_cast ((Set.ncard_pos hfin).mpr ⟨_, hA⟩).ne'
      exact ((eq_inv_mul_iff_mul_eq₀ h𝒜0).mpr horbit.symm).trans (mul_one _)
    · simp [hA, hwavg_zero A hA]
  have hprior_unif : priorOfWeight wavg = uniformOn 𝒜 := by
    let _ := measFinset X
    let _ : IsProbabilityMeasure (uniformOn 𝒜) := ProbabilityTheory.isProbabilityMeasure_uniformOn
      (Set.toFinite _) ⟨_, H, self_mem_isoCopies H, rfl⟩
    have hwavg0 : ∀ A, 0 ≤ wavg A := fun A ↦ by
      dsimp only [wavg]; rw [Finset.sum_apply]; exact Finset.sum_nonneg fun g _ ↦
        mul_nonneg (hc0 g (Finset.mem_univ _)) (hw0 g (Finset.mem_univ _) A)
    let _ := isProbabilityMeasure_priorOfWeight hwavg0 hwavg1
    exact measure_eq_of_real_singleton_eq' fun A ↦ (priorOfWeight_singleton_real hwavg0 A).trans
      (hwavg_eq A)
  rwa [hprior_unif, plantedSubsetMMSE_uniformOn_isoCopies H p] at hconc

/-- **`lem:unif-is-worst-case`** (`real_appendix_iz.tex:44-66`): for subgraph-inclusion
properties, the minimax rate equals the planted subgraph MMSE under the uniform prior. -/
theorem lem_unif_is_worst_case (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    minimaxRate H.edgeSet.ncard (graphEdgeFinset '' isoCopies H) p = plantedSubgraphMMSE n H p := by
  let 𝒜 : Set (Finset (BooleanFunction.GraphEdge (Fin n))) := graphEdgeFinset '' isoCopies H
  let _ : IsProbabilityMeasure (uniformOn 𝒜) := ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Set.toFinite _) ⟨graphEdgeFinset H, H, self_mem_isoCopies H, rfl⟩
  refine le_antisymm (minimaxRate_def H.edgeSet.ncard 𝒜 p ▸ Real.sSup_le
    (fun _ ⟨π, _, hπ, h⟩ ↦ h ▸ plantedSubsetMMSE_le_plantedSubgraphMMSE H p π hπ)
    (plantedSubgraphMMSE_nonneg n H p)) ?_
  rw [← plantedSubsetMMSE_uniformOn_isoCopies H p, minimaxRate_def]
  exact le_csSup ⟨1, fun _ ⟨π, _, hπ, h⟩ ↦ h ▸ plantedSubsetMMSE_le_one _
      (ae_card_of_uniform_prior (𝒜 := 𝒜) (fun A ⟨G, hG, hGA⟩ ↦ by
        obtain ⟨iso⟩ := mem_isoCopies_iff.mp hG
        rw [← hGA, card_graphEdgeFinset, ← iso_edgeSet_ncard_eq iso]) hπ) p⟩
    ⟨uniformOn 𝒜, inferInstance, uniformOn_ae_mem' 𝒜, rfl⟩

end UniformWorstCase

end Papers.arxiv_2503_15723
