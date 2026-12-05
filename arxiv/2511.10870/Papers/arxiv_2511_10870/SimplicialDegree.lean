module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Apolonskaya, Oleg R. Musin, "Minimal
   simplicial spherical mappings with a given degree", arXiv:2511.10870,
   https://arxiv.org/abs/2511.10870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10870.SimplicialNaturality
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Simplicial Mapping Degree, Sphere Colorings, and Minimal Vertex Numbers

This module formalizes under standard Lean axioms the simplicial degree formula, coloring-induced
spherical maps, and minimal vertex-count definitions from Section 1 of Ksenia Apolonskaya and
Oleg R. Musin, *Minimal simplicial spherical mappings with a given degree* (`arXiv:2511.10870`):

- Vertex-coloring simplicial maps (`coloringSimplicialMap`) and induced continuous sphere maps
  (`inducedSphereMap`) from combinatorial $n$-spheres to $\partial \Delta^{n+1}$.
- Preimage cells (`preimageCells`), local orientation signs (`preimageCellSign`), facet
  independence (`sum_preimageCellSign_eq_of_isFundamentalChain`), and Eq. (2) equating topological
  `ContinuousMap.sphereDegree` with the signed preimage $n$-simplex sum and chain pushforward
  (`existsUnique_isFundamentalChain_sphereDegree`, `exists_inducedSphereMap_sphereDegree_eq_iff`).
- Minimal vertex number $\lambda(n, d)$ (`lambda`), facet/surjectivity bounds
  (`mul_natAbs_le_natCard_cells`, `surjective_of_sphereDegree_ne_zero`), and exact identities
  $\lambda(n, -d) = \lambda(n, d)$, $\lambda(n, 1) = n + 2$, and $\lambda(n, 0) = n + 2$.

## Main declarations

- `Papers.arxiv_2511_10870.coloringSimplicialMap`,
  `Papers.arxiv_2511_10870.inducedSphereMap`,
  `Papers.arxiv_2511_10870.preimageCells`,
  `Papers.arxiv_2511_10870.preimageCellSign`,
  `Papers.arxiv_2511_10870.map_coloringSimplicialMap_eq_finsum_smul`,
  `Papers.arxiv_2511_10870.sum_preimageCellSign_eq_of_isFundamentalChain`,
  `Papers.arxiv_2511_10870.existsUnique_isFundamentalChain_sphereDegree`,
  `Papers.arxiv_2511_10870.exists_homeomorph_sphereDegree_of_isFundamentalChain`,
  `Papers.arxiv_2511_10870.exists_inducedSphereMap_sphereDegree_eq_iff`.
- `Papers.arxiv_2511_10870.AdmitsDegreeColoring`,
  `Papers.arxiv_2511_10870.AchievableVertexCounts`,
  `Papers.arxiv_2511_10870.lambda`,
  `Papers.arxiv_2511_10870.mul_natAbs_le_natCard_cells`,
  `Papers.arxiv_2511_10870.surjective_of_sphereDegree_ne_zero`,
  `Papers.arxiv_2511_10870.lambda_neg`,
  `Papers.arxiv_2511_10870.lambda_one`,
  `Papers.arxiv_2511_10870.lambda_zero`.

## Source correspondence

- `Lambda_nd4.tex`, Section 1 (Introduction, lines 80--113):
  Eq. (2) simplicial degree formula, facet-independence, vertex colorings $L$, induced map $f_L$,
  $\lambda(n, d)$, $\lambda(n, -d) = \lambda(n, d)$, $\lambda(n, 1) = n + 2$, and
  $\lambda(n, 0) = n + 2$.
-/

public section

noncomputable section

open CategoryTheory Topology Metric AbstractSimplicialComplex TauCeti
open PreAbstractSimplicialComplex (SimplicialMap)

namespace Papers.arxiv_2511_10870

/-! ### 3. Vertex colorings, induced sphere maps, and the simplicial degree formula -/

section SimplicialDegreeFormula

/-- The simplicial map from a combinatorial `n`-sphere `K` to `standardSuccSimplexBoundary n`
induced by an arbitrary vertex coloring `L : V → Fin (n + 2)`. -/
def coloringSimplicialMap {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K) (L : V → Fin (n + 2)) :
    SimplicialMap K.toPreAbstractSimplicialComplex
      (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex where
  toFun := L
  map_face' σ hσ := by
    classical
    rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_simplexBoundary]
    refine ⟨Finset.image_nonempty.mpr (K.isRelLowerSet_faces hσ).1,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
    have h1 : (σ.image L).card ≤ σ.card := Finset.card_image_le
    have h1' := h1.trans ((isPure_of_isSphereTriangulation hK).card_le hσ)
    have h2 : (σ.image L).card = n + 2 := by
      rw [heq]; exact (Finset.card_univ (α := Fin (n + 2))).trans (Fintype.card_fin (n + 2))
    omega
/-- Definitional equation for `coloringSimplicialMap`. -/
theorem coloringSimplicialMap_def {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K) (L : V → Fin (n + 2)) :
    ⇑(coloringSimplicialMap hK L) = L := by rfl
/-- Evaluation of `coloringSimplicialMap` on a vertex returns its color under `L`. -/
@[simp, grind =]
theorem coloringSimplicialMap_apply {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K) (L : V → Fin (n + 2)) (v : V) :
    coloringSimplicialMap hK L v = L v := by rfl
/-- The continuous self-map of `S^n` induced by `e : S^n ≃ₜ K.Realization` and coloring `L`. -/
noncomputable def inducedSphereMap {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (ContinuousMap.mk (realizationStandardSuccSimplexBoundaryHomeomorphSphere n)
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere n).continuous).comp
    ((coloringSimplicialMap hK L).realizationMap.comp ⟨e, e.continuous⟩)
/-- Definitional equation for `inducedSphereMap`. -/
theorem inducedSphereMap_def {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)) :
    inducedSphereMap hK e L =
      (ContinuousMap.mk (realizationStandardSuccSimplexBoundaryHomeomorphSphere n)
        (realizationStandardSuccSimplexBoundaryHomeomorphSphere n).continuous).comp
        ((coloringSimplicialMap hK L).realizationMap.comp ⟨e, e.continuous⟩) := by rfl
/-- Pointwise evaluation of `inducedSphereMap`. -/
@[simp, grind =]
theorem inducedSphereMap_apply {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization)
    (L : V → Fin (n + 2)) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    inducedSphereMap hK e L x = realizationStandardSuccSimplexBoundaryHomeomorphSphere n
      ((coloringSimplicialMap hK L).realizationMap (e x)) := by rfl
/-- The set of `n`-cells of `K` mapping onto the `j`-th facet `Finset.univ.erase j` under `L`. -/
def preimageCells {n : ℕ} {V : Type} (K : AbstractSimplicialComplex V)
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) : Set (K.RealizationCell n) :=
  {t : K.RealizationCell n | t.1.1.image L = Finset.univ.erase j}
/-- Definitional equation for `preimageCells`. -/
theorem preimageCells_def {n : ℕ} {V : Type} (K : AbstractSimplicialComplex V)
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) :
    preimageCells K L j = {t : K.RealizationCell n | t.1.1.image L = Finset.univ.erase j} := by rfl
/-- Membership in `preimageCells K L j`. -/
@[simp, grind =]
theorem mem_preimageCells_iff {n : ℕ} {V : Type} {K : AbstractSimplicialComplex V}
    {L : V → Fin (n + 2)} {j : Fin (n + 2)} {t : K.RealizationCell n} :
    t ∈ preimageCells K L j ↔ t.1.1.image L = Finset.univ.erase j := by rfl
/-- Local orientation sign in `ℤ` of an `n`-cell `t` relative to `c`, `L`, and facet `j`. -/
noncomputable def preimageCellSign {n : ℕ} {V : Type} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (c : OrderedSimplicialChain K ℤ n)
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) (t : K.RealizationCell n) : ℤ :=
  (-1 : ℤ) ^ (j : ℕ) * c t *
    (OrderedSimplicialChain.tupleChain (K := standardSuccSimplexBoundary n) ℤ
      (L ∘ t.vertexEmbedding)) (standardSuccSimplexBoundaryFacet n j)
/-- Definitional equation for `preimageCellSign`. -/
theorem preimageCellSign_def {n : ℕ} {V : Type} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (c : OrderedSimplicialChain K ℤ n)
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) (t : K.RealizationCell n) :
    preimageCellSign c L j t = (-1 : ℤ) ^ (j : ℕ) * c t *
      (OrderedSimplicialChain.tupleChain (K := standardSuccSimplexBoundary n) ℤ
        (L ∘ t.vertexEmbedding)) (standardSuccSimplexBoundaryFacet n j) := by rfl
private lemma standardSuccSimplexBoundaryFacet_injective (n : ℕ) :
    Function.Injective (standardSuccSimplexBoundaryFacet n) := fun i₁ i₂ h ↦ by
  have hval := congrArg (fun c ↦ c.1.1) h; simp only [standardSuccSimplexBoundaryFacet_val] at hval
  exact (Finset.erase_inj Finset.univ (Finset.mem_univ i₁)).mp hval
private lemma standardSuccSimplexBoundaryFundamentalChain_apply (n : ℕ) (j : Fin (n + 2)) :
    standardSuccSimplexBoundaryFundamentalChain n (standardSuccSimplexBoundaryFacet n j) =
      (-1 : ℤ) ^ (j : ℕ) := by
  rw [standardSuccSimplexBoundaryFundamentalChain_def, Finsupp.finsetSum_apply,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [(standardSuccSimplexBoundaryFacet_injective n).ne hij]
  · simp
private lemma tupleChain_apply_facet_eq_zero_of_notMem_preimageCells
    {n : ℕ} {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) {t : K.RealizationCell n}
    (ht : t ∉ preimageCells K L j) :
    (OrderedSimplicialChain.tupleChain (K := standardSuccSimplexBoundary n) ℤ
      (L ∘ t.vertexEmbedding)) (standardSuccSimplexBoundaryFacet n j) = 0 := by
  by_cases hinj : Function.Injective (L ∘ t.vertexEmbedding)
  · have himg_eq : Finset.univ.image (L ∘ t.vertexEmbedding) = t.1.1.image L := by
      rw [Finset.image_comp, t.image_vertexEmbedding]
    have himg_card : (Finset.univ.image (L ∘ t.vertexEmbedding)).card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have himg_mem : Finset.univ.image (L ∘ t.vertexEmbedding) ∈ standardSuccSimplexBoundary n := by
      rw [mem_standardSuccSimplexBoundary_iff]
      refine ⟨Finset.card_pos.mp (by omega), Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun h ↦ by have hc := congrArg Finset.card h; simp [himg_card] at hc⟩⟩
    obtain ⟨s', σ, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj himg_mem
    have hs'_ne : s' ≠ standardSuccSimplexBoundaryFacet n j := fun hs ↦ ht <| by
      rw [mem_preimageCells_iff, ← himg_eq, heq, Finset.image_comp, Finset.image_univ_equiv σ,
        s'.image_vertexEmbedding, hs, standardSuccSimplexBoundaryFacet_val]
    rw [heq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne hs'_ne.symm, smul_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply]
/-- For every preimage `n`-cell `t ∈ preimageCells K L j` of a fundamental `n`-chain `c`, the local
orientation sign `preimageCellSign c L j t` is `1` or `-1`. -/
theorem preimageCellSign_eq_one_or_neg_one {n : ℕ} {V : Type} [LinearOrder V]
    {K : AbstractSimplicialComplex V} {c : OrderedSimplicialChain K ℤ n}
    (hc : K.IsFundamentalChain n c) (L : V → Fin (n + 2)) (j : Fin (n + 2))
    {t : K.RealizationCell n} (ht : t ∈ preimageCells K L j) :
    preimageCellSign c L j t = 1 ∨ preimageCellSign c L j t = -1 := by
  have himg_eq : Finset.univ.image (L ∘ t.vertexEmbedding) = Finset.univ.erase j := by
    rw [Finset.image_comp, t.image_vertexEmbedding, mem_preimageCells_iff.mp ht]
  have himg_card : (Finset.univ.image (L ∘ t.vertexEmbedding)).card = n + 1 := by
    rw [himg_eq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hinj : Function.Injective (L ∘ t.vertexEmbedding) := fun a b hab ↦ by
    by_contra hne
    have hsub : Finset.univ.image (L ∘ t.vertexEmbedding) ⊆
        (Finset.univ.erase a).image (L ∘ t.vertexEmbedding) := fun y hy ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hka : k = a
      · refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩, ?_⟩
        exact (hka ▸ hab).symm
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [himg_card, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin] at hle; omega
  have himg_mem : Finset.univ.image (L ∘ t.vertexEmbedding) ∈ standardSuccSimplexBoundary n := by
    rw [himg_eq, ← standardSuccSimplexBoundaryFacet_val]
    exact (standardSuccSimplexBoundaryFacet n j).1.2
  obtain ⟨s', σ, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj himg_mem
  have hs' : s' = standardSuccSimplexBoundaryFacet n j := RealizationCell.ext <| by
    rw [← s'.image_vertexEmbedding, ← Finset.image_univ_equiv σ, ← Finset.image_comp, ← heq,
      himg_eq, standardSuccSimplexBoundaryFacet_val]
  subst hs'
  have hdet : ((OrderedSimplicialChain.tupleChain (K := standardSuccSimplexBoundary n) ℤ
      (L ∘ t.vertexEmbedding)) (standardSuccSimplexBoundaryFacet n j)).natAbs = 1 := by
    rw [heq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      Finsupp.smul_apply, Finsupp.single_eq_same, Units.smul_def, smul_eq_mul, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hct : (c t).natAbs = 1 := by
    rcases (isFundamentalChain_iff.mp hc).1 t with h | h <;> simp [h]
  apply Int.natAbs_eq_iff.mp
  rw [preimageCellSign_def, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    show (-1 : ℤ).natAbs = 1 by rfl, one_pow, one_mul, hct, one_mul, hdet]
private lemma eval_map_coloringSimplicialMap_eq_finsum {n : ℕ} {V : Type} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    (c : OrderedSimplicialChain K ℤ n) (L : V → Fin (n + 2)) (j : Fin (n + 2)) :
    (-1 : ℤ) ^ (j : ℕ) * (OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c)
      (standardSuccSimplexBoundaryFacet n j) =
      ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t := by
  have : Finite V := finite_of_isSphereTriangulation hK
  let := Fintype.ofFinite (K.RealizationCell n); classical
  conv_lhs => rw [show c = ∑ t : K.RealizationCell n, c t • Finsupp.single t 1 by ext t; simp]
  rw [map_sum, Finsupp.finsetSum_apply, Finset.mul_sum,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    ← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_zsmul, OrderedSimplicialChain.map_single, one_smul, Finsupp.smul_apply,
      smul_eq_mul, ← mul_assoc, preimageCellSign_def]; rfl
  · intro t _ ht
    have hz := tupleChain_apply_facet_eq_zero_of_notMem_preimageCells L j (by simpa using ht)
    rw [map_zsmul, OrderedSimplicialChain.map_single, one_smul, Finsupp.smul_apply, smul_eq_mul]
    change (-1 : ℤ) ^ (j : ℕ) * (c t * (OrderedSimplicialChain.tupleChain ℤ
      (L ∘ t.vertexEmbedding) (standardSuccSimplexBoundaryFacet n j))) = 0
    rw [hz, mul_zero, mul_zero]
/-- For `1 ≤ n` and any fundamental `n`-chain `c` of `K`, pushing `c` forward along
`coloringSimplicialMap hK L` yields `(∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t)` times
`standardSuccSimplexBoundaryFundamentalChain n`. -/
theorem map_coloringSimplicialMap_eq_finsum_smul {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    (L : V → Fin (n + 2)) (j : Fin (n + 2)) :
    OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c =
      (∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t) •
        standardSuccSimplexBoundaryFundamentalChain n := by
  have hc_bdry := ((isFundamentalChain_iff_outBoundary_eq_zero hn
    (isClosedWeakPseudomanifold_of_isSphereTriangulation hK)).mp hc).2
  obtain ⟨d, hd, -⟩ := existsUnique_zsmul_standardSuccSimplexBoundaryFundamentalChain hn
    (outBoundary_map_eq_zero (coloringSimplicialMap hK L) hc_bdry)
  suffices hd_eq : d = ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t by rwa [← hd_eq]
  rw [← eval_map_coloringSimplicialMap_eq_finsum hK c L j, hd, Finsupp.smul_apply,
    standardSuccSimplexBoundaryFundamentalChain_apply, smul_eq_mul, ← mul_assoc, mul_comm _ d,
    mul_assoc, ← pow_add, ← two_mul]; simp
/-- Facet independence: for `1 ≤ n` and any fundamental `n`-chain `c` of `K`, the signed sum of
local orientations over `preimageCells K L j` is independent of `j : Fin (n + 2)`. -/
theorem sum_preimageCellSign_eq_of_isFundamentalChain {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    (L : V → Fin (n + 2)) (i j : Fin (n + 2)) :
    (∑ᶠ t ∈ preimageCells K L i, preimageCellSign c L i t) =
      ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t := by
  have heq := (map_coloringSimplicialMap_eq_finsum_smul hn hK hc L i).symm.trans
    (map_coloringSimplicialMap_eq_finsum_smul hn hK hc L j)
  simpa [Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply] using
    congrArg (fun z ↦ z (standardSuccSimplexBoundaryFacet n 0)) heq
private noncomputable def sphereReflectionHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  let ρ := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.reflection
  { toFun := ρ.toLinearIsometry.unitSphereMap, invFun := ρ.symm.toLinearIsometry.unitSphereMap
    left_inv := fun x ↦ Subtype.ext <| by
      rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometry.coe_unitSphereMap_apply]
      exact ρ.symm_apply_apply x.1
    right_inv := fun x ↦ Subtype.ext <| by
      rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometry.coe_unitSphereMap_apply]
      exact ρ.apply_symm_apply x.1
    continuous_toFun := ρ.toLinearIsometry.continuous_unitSphereMap
    continuous_invFun := ρ.symm.toLinearIsometry.continuous_unitSphereMap }
private lemma sphereDegree_sphereReflectionHomeomorph (n : ℕ) :
    (⟨sphereReflectionHomeomorph n, (sphereReflectionHomeomorph n).continuous⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).sphereDegree = -1 := by
  refine ContinuousMap.sphereDegree_reflection fun h ↦ ?_
  have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 := by rw [h]; rfl
  simp at h0
/-- For `1 ≤ n`, every homeomorphism `e : S^n ≃ₜ K.Realization` onto a combinatorial `n`-sphere `K`
determines a unique integral fundamental `n`-chain `c` of `K` realizing the simplicial degree
formula and fundamental-cycle pushforward for all colorings `L : V → Fin (n + 2)`. -/
theorem existsUnique_isFundamentalChain_sphereDegree {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) :
    ∃! c : OrderedSimplicialChain K ℤ n, K.IsFundamentalChain n c ∧
      (∀ (L : V → Fin (n + 2)) (j : Fin (n + 2)), (inducedSphereMap hK e L).sphereDegree =
        ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t) ∧
      (∀ L : V → Fin (n + 2), OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c =
        (inducedSphereMap hK e L).sphereDegree •
          standardSuccSimplexBoundaryFundamentalChain n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let F := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (m + 1)).obj
    (ModuleCat.of ℤ ℤ)
  let hStd := realizationStandardSuccSimplexBoundaryHomeomorphSphere (m + 1)
  let zStd := standardSuccSimplexBoundaryFundamentalChain (m + 1)
  have hzStd := isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain (m + 1)
  let zStdSub : LinearMap.ker ((standardSuccSimplexBoundary (m + 1)).outBoundary ℤ (m + 1)) :=
    ⟨zStd, LinearMap.mem_ker.mpr hzStd.2⟩
  let eH_Std := cycleHomologyLinearEquiv
    (isPure_of_isSphereTriangulation (isSphereTriangulation_standardSuccSimplexBoundary (m + 1)))
  let eH_K := cycleHomologyLinearEquiv (isPure_of_isSphereTriangulation hK)
  let isoStd := orderedSimplicialHomologyIsoSingularHomology
    (standardSuccSimplexBoundary (m + 1)) ℤ (m + 1)
  let isoK := orderedSimplicialHomologyIsoSingularHomology K ℤ (m + 1)
  let isoTopStd : TopCat.of (standardSuccSimplexBoundary (m + 1)).Realization ≅
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    TopCat.isoOfHomeo (X := TopCat.of (standardSuccSimplexBoundary (m + 1)).Realization)
      (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) hStd
  let ψStd := eH_Std.trans ((isoStd ≪≫ F.mapIso isoTopStd).toLinearEquiv)
  let isoTopK : TopCat.of K.Realization ≅
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    TopCat.isoOfHomeo (X := TopCat.of K.Realization)
      (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) e.symm
  let ψK := eH_K.trans ((isoK ≪≫ F.mapIso isoTopK).toLinearEquiv)
  let uStd := ψStd zStdSub; let cSub := ψK.symm uStd; let c := cSub.1
  have hc_bdry : K.outBoundary ℤ (m + 1) c = 0 := LinearMap.mem_ker.mp cSub.2
  have hc_fund : K.IsFundamentalChain (m + 1) c := by
    obtain ⟨c₀, hc₀⟩ := exists_isFundamentalChain_of_isSphereTriangulation hn hK
    have hc₀_bdry := ((isFundamentalChain_iff_outBoundary_eq_zero hn
      (isClosedWeakPseudomanifold_of_isSphereTriangulation hK)).mp hc₀).2
    let c₀Sub : LinearMap.ker (K.outBoundary ℤ (m + 1)) := ⟨c₀, LinearMap.mem_ker.mpr hc₀_bdry⟩
    let E := ψStd.trans ψK.symm
    obtain ⟨k₁, hk₁, -⟩ := existsUnique_zsmul_of_outBoundary_eq_zero hn hK hc₀ hc_bdry
    obtain ⟨k₂, hk₂, -⟩ := existsUnique_zsmul_standardSuccSimplexBoundaryFundamentalChain hn
      (LinearMap.mem_ker.mp (E.symm c₀Sub).2)
    have hmul : zStdSub = (k₁ * k₂) • zStdSub := by
      have hcSub_eq : cSub = k₁ • c₀Sub := Subtype.ext hk₁
      have hEc₀ : E.symm c₀Sub = k₂ • zStdSub := Subtype.ext hk₂
      calc zStdSub = E.symm cSub := (E.symm_apply_apply zStdSub).symm
        _ = k₁ • E.symm c₀Sub := by rw [hcSub_eq, map_zsmul]
        _ = (k₁ * k₂) • zStdSub := by rw [hEc₀, mul_smul]
    obtain ⟨_, _, huniqStd⟩ :=
      existsUnique_zsmul_standardSuccSimplexBoundaryFundamentalChain hn hzStd.2
    have h1 : 1 = k₁ * k₂ :=
      (huniqStd 1 (one_smul _ _).symm).trans (huniqStd (k₁ * k₂) (congrArg Subtype.val hmul)).symm
    have hk₁_unit : k₁ = 1 ∨ k₁ = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one k₂ h1.symm)
    refine (isFundamentalChain_iff_outBoundary_eq_zero hn
      (isClosedWeakPseudomanifold_of_isSphereTriangulation hK)).mpr ⟨fun σ ↦ ?_, hc_bdry⟩
    rw [hk₁, Finsupp.smul_apply, smul_eq_mul]
    rcases hk₁_unit with rfl | rfl <;>
      rcases (isFundamentalChain_iff.mp hc₀).1 σ with h | h <;> simp [h]
  have hdeg_formula : ∀ (L : V → Fin (m + 3)) (j : Fin (m + 3)),
      (inducedSphereMap hK e L).sphereDegree =
        ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t := fun L j ↦ by
    set d := ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t
    have hmap_c := map_coloringSimplicialMap_eq_finsum_smul hn hK hc_fund L j
    have hdeg_smul' : ((inducedSphereMap hK e L).singularHomologyMap ℤ (m + 1)) uStd =
        (inducedSphereMap hK e L).sphereDegree • uStd :=
      LinearMap.congr_fun
        ((inducedSphereMap hK e L).singularHomologyMap_eq_sphereDegree_smul
          finrank_euclideanSpace_fin) uStd
    have hisoK_c : isoK.hom (K.cycleHomologyClass (m + 1) c hc_bdry) =
        (F.map isoTopK.inv).hom uStd := by
      have hψ' : (F.map isoTopK.hom).hom
          (isoK.hom (K.cycleHomologyClass (m + 1) c hc_bdry)) = uStd := by
        rw [← cycleHomologyLinearEquiv_apply (isPure_of_isSphereTriangulation hK) c hc_bdry]
        exact ψK.apply_symm_apply uStd
      calc isoK.hom (K.cycleHomologyClass (m + 1) c hc_bdry)
          = (F.map isoTopK.hom ≫ F.map isoTopK.inv).hom
              (isoK.hom (K.cycleHomologyClass (m + 1) c hc_bdry)) := by
            rw [← Functor.map_comp, isoTopK.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
        _ = (F.map isoTopK.inv).hom uStd := by
            rw [ModuleCat.hom_comp, LinearMap.comp_apply, hψ']
    have hcomp_u : ((inducedSphereMap hK e L).singularHomologyMap ℤ (m + 1)) uStd = d • uStd := by
      have htop_fac : TopCat.ofHom (inducedSphereMap hK e L) = isoTopK.inv ≫
          TopCat.ofHom (coloringSimplicialMap hK L).realizationMap ≫ isoTopStd.hom := by
        ext x; rfl
      change (F.map (TopCat.ofHom (inducedSphereMap hK e L))).hom uStd = d • uStd
      rw [htop_fac, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← hisoK_c]
      have hnat := congrArg (fun ψ ↦ ψ.hom (K.cycleHomologyClass (m + 1) c hc_bdry))
        (orderedSimplicialHomologyIsoSingularHomology_hom_naturality_any
          (coloringSimplicialMap hK L) (m + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      rw [← hnat, homologyMap_orderedSimplicialChainComplexMap_cycleHomologyClass]
      have hcl_d : (standardSuccSimplexBoundary (m + 1)).cycleHomologyClass (m + 1)
          (OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) (m + 1) c)
          (outBoundary_map_eq_zero (coloringSimplicialMap hK L) hc_bdry) = d • eH_Std zStdSub := by
        rw [← cycleHomologyLinearEquiv_apply
          (isPure_of_isSphereTriangulation
            (isSphereTriangulation_standardSuccSimplexBoundary (m + 1)))]
        have heq_sub : (⟨OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) (m + 1) c,
            LinearMap.mem_ker.mpr (outBoundary_map_eq_zero (coloringSimplicialMap hK L) hc_bdry)⟩ :
            LinearMap.ker ((standardSuccSimplexBoundary (m + 1)).outBoundary ℤ (m + 1))) =
            d • zStdSub := Subtype.ext hmap_c
        exact (congrArg eH_Std heq_sub).trans (map_zsmul eH_Std d zStdSub)
      rw [hcl_d, map_zsmul, map_zsmul]; rfl
    have hsmul_eq : (inducedSphereMap hK e L).sphereDegree • zStdSub = d • zStdSub :=
      ψStd.injective (by rw [map_zsmul, map_zsmul]; exact hdeg_smul'.symm.trans hcomp_u)
    have hmem_ker : (standardSuccSimplexBoundary (m + 1)).outBoundary ℤ (m + 1)
        ((inducedSphereMap hK e L).sphereDegree • zStd) = 0 :=
      LinearMap.mem_ker.mp ((inducedSphereMap hK e L).sphereDegree • zStdSub).2
    obtain ⟨_, _, huniqStd⟩ :=
      existsUnique_zsmul_standardSuccSimplexBoundaryFundamentalChain hn hmem_ker
    exact (huniqStd _ rfl).trans (huniqStd d (congrArg Subtype.val hsmul_eq)).symm
  refine ⟨c, ⟨hc_fund, hdeg_formula, ?_⟩, ?_⟩
  · intro L; rw [hdeg_formula L 0]
    exact map_coloringSimplicialMap_eq_finsum_smul hn hK hc_fund L 0
  · rintro c' ⟨-, hc'_deg, -⟩
    ext t₀; classical
    let L₀ : V → Fin (m + 3) :=
      Function.extend t₀.vertexEmbedding Fin.castSucc fun _ ↦ Fin.last (m + 2)
    have hL₀_emb : L₀ ∘ t₀.vertexEmbedding = Fin.castSucc := funext fun i ↦ by
      dsimp only [Function.comp_apply, L₀]
      exact t₀.vertexEmbedding.injective.extend_apply Fin.castSucc _ i
    have hL₀_out : ∀ v ∉ t₀.1.1, L₀ v = Fin.last (m + 2) := fun v hv ↦
      Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hv (hi ▸ t₀.vertexEmbedding_mem i)
    have hpre_eq : preimageCells K L₀ (Fin.last (m + 2)) = {t₀} := Set.ext fun t ↦ by
      rw [mem_preimageCells_iff, Set.mem_singleton_iff]
      refine ⟨fun ht ↦ RealizationCell.ext <| Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
        (by rw [t.2, t₀.2]), fun h ↦ ?_⟩
      · by_contra hnot
        have hmem := Finset.mem_image_of_mem L₀ hv
        rw [ht, hL₀_out v hnot] at hmem; exact (Finset.notMem_erase _ _) hmem
      · rw [h, ← RealizationCell.image_vertexEmbedding t₀, ← Finset.image_comp, hL₀_emb]
        ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.castSucc_ne_last i, fun hk ↦ by
          induction k using Fin.lastCases with
          | last => exact absurd rfl hk
          | cast i => exact ⟨i, rfl⟩⟩
    have hfacet_emb :
        ⇑(standardSuccSimplexBoundaryFacet (m + 1) (Fin.last (m + 2))).vertexEmbedding =
        Fin.castSucc := by
      let f := standardSuccSimplexBoundaryFacet (m + 1) (Fin.last (m + 2))
      have himg : Finset.univ.image f.vertexEmbedding = Finset.univ.image Fin.castSucc := by
        rw [RealizationCell.image_vertexEmbedding f, standardSuccSimplexBoundaryFacet_val]
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun hk ↦ by
            induction k using Fin.lastCases with
            | last => exact absurd rfl hk
            | cast i => exact ⟨i, rfl⟩,
          fun ⟨i, hi⟩ ↦ hi ▸ Fin.castSucc_ne_last i⟩
      have hfg : ∀ i, ∃ j, f.vertexEmbedding i = Fin.castSucc j := fun i ↦ by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
          (himg ▸ Finset.mem_image_of_mem f.vertexEmbedding (Finset.mem_univ i))
        exact ⟨j, hj.symm⟩
      let eFun : Fin (m + 2) → Fin (m + 2) := fun i ↦ (hfg i).choose
      have he : ∀ i, Fin.castSucc (eFun i) = f.vertexEmbedding i :=
        fun i ↦ (hfg i).choose_spec.symm
      have hem : StrictMono eFun := fun i j hij ↦ by
        by_contra hnot
        have hgle : Fin.castSucc (eFun j) ≤ Fin.castSucc (eFun i) :=
          Fin.strictMono_castSucc.monotone (le_of_not_gt hnot)
        rw [he, he] at hgle; exact not_lt_of_ge hgle (f.strictMono_vertexEmbedding hij)
      funext i; rw [← he i, hem.eq_id, id]
    have htuple1 : (OrderedSimplicialChain.tupleChain
        (K := standardSuccSimplexBoundary (m + 1)) ℤ (L₀ ∘ t₀.vertexEmbedding))
        (standardSuccSimplexBoundaryFacet (m + 1) (Fin.last (m + 2))) = 1 := by
      rw [hL₀_emb, ← hfacet_emb, OrderedSimplicialChain.tupleChain_vertexEmbedding,
        Finsupp.single_eq_same]
    have hsum_eq := (hc'_deg L₀ (Fin.last (m + 2))).symm.trans (hdeg_formula L₀ (Fin.last (m + 2)))
    rw [hpre_eq, finsum_mem_singleton, finsum_mem_singleton, preimageCellSign_def,
      preimageCellSign_def, htuple1, mul_one, mul_one] at hsum_eq
    exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) hsum_eq
/-- Conversely, for `1 ≤ n` and any fundamental `n`-chain `c` of `K`, there exists a homeomorphism
`e : S^n ≃ₜ K.Realization` compatible with `c`. -/
theorem exists_homeomorph_sphereDegree_of_isFundamentalChain {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization,
      (∀ (L : V → Fin (n + 2)) (j : Fin (n + 2)), (inducedSphereMap hK e L).sphereDegree =
        ∑ᶠ t ∈ preimageCells K L j, preimageCellSign c L j t) ∧
      (∀ L : V → Fin (n + 2), OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c =
        (inducedSphereMap hK e L).sphereDegree •
          standardSuccSimplexBoundaryFundamentalChain n) := by
  have : Finite V := finite_of_isSphereTriangulation hK
  let := Fintype.ofFinite (K.RealizationCell n)
  obtain ⟨e₀⟩ := nonempty_homeomorph_sphere_of_isSphereTriangulation hK
  obtain ⟨c₀, ⟨hc₀_fund, hc₀_deg, hc₀_map⟩, -⟩ :=
    existsUnique_isFundamentalChain_sphereDegree hn hK e₀
  obtain ⟨k, hk, -⟩ := existsUnique_zsmul_of_outBoundary_eq_zero hn hK hc₀_fund
    ((isFundamentalChain_iff_outBoundary_eq_zero hn
      (isClosedWeakPseudomanifold_of_isSphereTriangulation hK)).mp hc).2
  obtain ⟨σ₀⟩ := nonempty_realizationCell_of_isSphereTriangulation hK
  have hk_unit : k = 1 ∨ k = -1 := by
    have hval := congrArg (fun u : OrderedSimplicialChain K ℤ n ↦ (u σ₀).natAbs) hk
    simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul] at hval
    have hc1 : (c σ₀).natAbs = 1 := by
      rcases (isFundamentalChain_iff.mp hc).1 σ₀ with h | h <;> simp [h]
    have hc01 : (c₀ σ₀).natAbs = 1 := by
      rcases (isFundamentalChain_iff.mp hc₀_fund).1 σ₀ with h | h <;> simp [h]
    rw [hc1, hc01, mul_one] at hval; exact Int.natAbs_eq_iff.mp hval.symm
  rcases hk_unit with rfl | rfl
  · rw [one_smul] at hk; subst hk; exact ⟨e₀, hc₀_deg, hc₀_map⟩
  · rw [neg_one_smul] at hk; subst hk
    let ρ := sphereReflectionHomeomorph n
    have hind : ∀ L, inducedSphereMap hK (ρ.trans e₀) L =
        (inducedSphereMap hK e₀ L).comp ⟨ρ, ρ.continuous⟩ := fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
    refine ⟨ρ.trans e₀, fun L j ↦ ?_, fun L ↦ ?_⟩
    · classical
      rw [hind L, ContinuousMap.sphereDegree_comp, sphereDegree_sphereReflectionHomeomorph,
        mul_neg_one, hc₀_deg L j, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [preimageCellSign_def]
    · rw [map_neg, hc₀_map L, hind L, ContinuousMap.sphereDegree_comp,
        sphereDegree_sphereReflectionHomeomorph, mul_neg_one, neg_smul]
/-- Equivalence between existence of a degree-`d` induced sphere map on `K` (`1 ≤ n`) and existence
of a fundamental `n`-chain `c` and coloring `L` pushing `c` forward to
`d • standardSuccSimplexBoundaryFundamentalChain n`. -/
theorem exists_inducedSphereMap_sphereDegree_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
    (hK : IsSphereTriangulation n K) (d : ℤ) :
    (∃ (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)),
      (inducedSphereMap hK e L).sphereDegree = d) ↔
    ∃ (c : OrderedSimplicialChain K ℤ n) (L : V → Fin (n + 2)), K.IsFundamentalChain n c ∧
      OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c =
        d • standardSuccSimplexBoundaryFundamentalChain n := by
  refine ⟨fun ⟨e, L, hdeg⟩ ↦ ?_, fun ⟨c, L, hc_fund, hc_map⟩ ↦ ?_⟩
  · obtain ⟨c, ⟨hc_fund, -, hc_map⟩, -⟩ := existsUnique_isFundamentalChain_sphereDegree hn hK e
    exact ⟨c, L, hc_fund, hdeg ▸ hc_map L⟩
  · obtain ⟨e, -, he_map⟩ := exists_homeomorph_sphereDegree_of_isFundamentalChain hn hK hc_fund
    refine ⟨e, L, ?_⟩
    simpa [Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply] using
      congrArg (fun z ↦ z (standardSuccSimplexBoundaryFacet n 0)) ((he_map L).symm.trans hc_map)
end SimplicialDegreeFormula

/-! ### 4. Minimal vertex number `lambda` and introductory identities -/

section MinimalVertexNumber
/-- `K` admits a degree-`d` coloring in dimension `n` if `K` is a combinatorial `n`-sphere with a
homeomorphism `e : S^n ≃ₜ K.Realization` and coloring `L` of degree `d`. -/
def AdmitsDegreeColoring (n : ℕ) (d : ℤ) {V : Type} (K : AbstractSimplicialComplex V) : Prop :=
  ∃ (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)),
    (inducedSphereMap hK e L).sphereDegree = d
/-- Definitional characterization of `AdmitsDegreeColoring`. -/
theorem admitsDegreeColoring_def (n : ℕ) (d : ℤ) {V : Type} (K : AbstractSimplicialComplex V) :
    AdmitsDegreeColoring n d K ↔ ∃ (hK : IsSphereTriangulation n K)
      (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)),
      (inducedSphereMap hK e L).sphereDegree = d := by rfl
/-- Characterization of `AdmitsDegreeColoring`. -/
@[simp, grind =]
theorem admitsDegreeColoring_iff {n : ℕ} {d : ℤ} {V : Type} {K : AbstractSimplicialComplex V} :
    AdmitsDegreeColoring n d K ↔ ∃ (hK : IsSphereTriangulation n K)
      (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization) (L : V → Fin (n + 2)),
      (inducedSphereMap hK e L).sphereDegree = d := by rfl
/-- Combinatorial characterization of `AdmitsDegreeColoring` in dimensions `1 ≤ n`. -/
theorem admitsDegreeColoring_iff_exists_isFundamentalChain {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} :
    AdmitsDegreeColoring n d K ↔
      ∃ (hK : IsSphereTriangulation n K) (c : OrderedSimplicialChain K ℤ n) (L : V → Fin (n + 2)),
        K.IsFundamentalChain n c ∧ OrderedSimplicialChain.map ℤ (coloringSimplicialMap hK L) n c =
          d • standardSuccSimplexBoundaryFundamentalChain n :=
  admitsDegreeColoring_iff.trans (exists_congr fun hK ↦
    exists_inducedSphereMap_sphereDegree_eq_iff hn hK d)
/-- Vertex cardinalities `k : ℕ` realized by degree-`d` colored triangulations of `S^n`. -/
def AchievableVertexCounts (n : ℕ) (d : ℤ) : Set ℕ :=
  {k : ℕ | ∃ (V : Type) (K : AbstractSimplicialComplex V),
    AdmitsDegreeColoring n d K ∧ Nat.card V = k}
/-- Definitional equation for `AchievableVertexCounts`. -/
theorem achievableVertexCounts_def (n : ℕ) (d : ℤ) : AchievableVertexCounts n d =
    {k : ℕ | ∃ (V : Type) (K : AbstractSimplicialComplex V),
      AdmitsDegreeColoring n d K ∧ Nat.card V = k} := by rfl
/-- Membership in `AchievableVertexCounts n d`. -/
@[simp, grind =]
theorem mem_achievableVertexCounts_iff {n : ℕ} {d : ℤ} {k : ℕ} :
    k ∈ AchievableVertexCounts n d ↔ ∃ (V : Type) (K : AbstractSimplicialComplex V),
      AdmitsDegreeColoring n d K ∧ Nat.card V = k := by rfl
private def relabelComplex {V W : Type} (φ : V ≃ W) (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex W where
  faces := {τ : Finset W | τ.map φ.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := fun {_} hτ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hτ).1,
      fun _ hωτ hω ↦ (K.isRelLowerSet_faces hτ).2 (Finset.map_subset_map.mpr hωτ) hω.map⟩
  singleton_mem w := by
    change ({w} : Finset W).map φ.symm.toEmbedding ∈ K.faces; simpa using K.singleton_mem (φ.symm w)
private lemma toPreAbstractSimplicialComplex_relabelComplex {V W : Type} [DecidableEq W]
    (φ : V ≃ W) (K : AbstractSimplicialComplex V) :
    (relabelComplex φ K).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map φ := SetLike.ext fun τ ↦ by
  classical
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  change τ.map φ.symm.toEmbedding ∈ K ↔ ∃ σ ∈ K, σ.image φ = τ
  refine ⟨fun hτ ↦ ⟨τ.map φ.symm.toEmbedding, hτ, Finset.ext fun w ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ h ▸ by simpa using hb,
      fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact show (σ.image φ).map φ.symm.toEmbedding ∈ K by
      rwa [show (σ.image φ).map φ.symm.toEmbedding = σ by ext v; simp]
private lemma admitsDegreeColoring_relabelComplex {n : ℕ} {d : ℤ} {V W : Type}
    (φ : V ≃ W) {K : AbstractSimplicialComplex V} (h : AdmitsDegreeColoring n d K) :
    AdmitsDegreeColoring n d (relabelComplex φ K) := by
  obtain ⟨hK, e, L, hdeg⟩ := admitsDegreeColoring_iff.mp h
  let := Classical.typeDecidableEq V; let := Classical.typeDecidableEq W
  have hK' : IsSphereTriangulation n (relabelComplex φ K) := by
    rw [isSphereTriangulation_iff_isCombinatorialSphere,
      toPreAbstractSimplicialComplex_relabelComplex]
    exact (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff φ.injective).mpr
      (isSphereTriangulation_iff_isCombinatorialSphere.mp hK)
  let fSimp : SimplicialMap K.toPreAbstractSimplicialComplex
      (relabelComplex φ K).toPreAbstractSimplicialComplex :=
    ⟨φ, fun σ hσ ↦ by
      rw [toPreAbstractSimplicialComplex_relabelComplex]
      exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσ, rfl⟩⟩
  let gSimp : SimplicialMap (relabelComplex φ K).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    ⟨φ.symm, fun τ hτ ↦ by
      rw [mem_toPreAbstractSimplicialComplex,
        show τ.image φ.symm = τ.map φ.symm.toEmbedding by ext v; simp [Equiv.symm_apply_eq]]
      exact hτ⟩
  have hgf : gSimp.comp fSimp = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.coe_injective (by ext v; simp [gSimp, fSimp])
  have hfg : fSimp.comp gSimp = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.coe_injective (by ext w; simp [fSimp, gSimp])
  let hRel := fSimp.realizationHomeomorph gSimp hgf hfg
  refine admitsDegreeColoring_iff.mpr ⟨hK', e.trans hRel, L ∘ φ.symm, ?_⟩
  have hind : inducedSphereMap hK' (e.trans hRel) (L ∘ φ.symm) = inducedSphereMap hK e L :=
    ContinuousMap.ext fun x ↦ by
      simp only [inducedSphereMap_apply, Homeomorph.trans_apply]; congr 1; apply Subtype.ext
      rw [SimplicialMap.realizationHomeomorph_apply, SimplicialMap.realizationMap_val,
        SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
        ← Finsupp.mapDomain_comp]
      congr 1; exact funext fun v ↦ congrArg L (φ.symm_apply_apply v)
  rw [hind, hdeg]
/-- `k ∈ AchievableVertexCounts n d` iff there is a degree-`d` colored `n`-sphere on `Fin k`. -/
theorem mem_achievableVertexCounts_iff_fin {n : ℕ} {d : ℤ} {k : ℕ} :
    k ∈ AchievableVertexCounts n d ↔
      ∃ K : AbstractSimplicialComplex (Fin k), AdmitsDegreeColoring n d K := by
  rw [mem_achievableVertexCounts_iff]
  refine ⟨?_, fun ⟨K, hAdm⟩ ↦ ⟨Fin k, K, hAdm, Nat.card_fin k⟩⟩
  rintro ⟨V, K, hAdm, hcard⟩; obtain ⟨hK, -, -, -⟩ := admitsDegreeColoring_iff.mp hAdm
  have : Finite V := finite_of_isSphereTriangulation hK; let := Fintype.ofFinite V
  let φ : V ≃ Fin k := (Fintype.equivFin V).trans (finCongr (by rwa [← Nat.card_eq_fintype_card]))
  exact ⟨relabelComplex φ K, admitsDegreeColoring_relabelComplex φ hAdm⟩
/-- Minimal vertex number $\lambda(n, d)$ of a degree-`d` colored triangulation of `S^n`. -/
noncomputable def lambda (n : ℕ) (d : ℤ) : ℕ := sInf (AchievableVertexCounts n d)
/-- Definitional equation for `lambda`. -/
theorem lambda_def (n : ℕ) (d : ℤ) : lambda n d = sInf (AchievableVertexCounts n d) := by rfl
/-- Upper bound `lambda n d ≤ Nat.card V` from any degree-`d` colored `n`-sphere on `V`. -/
theorem lambda_le_of_admitsDegreeColoring {n : ℕ} {d : ℤ} {V : Type}
    {K : AbstractSimplicialComplex V} (h : AdmitsDegreeColoring n d K) : lambda n d ≤ Nat.card V :=
  Nat.sInf_le (mem_achievableVertexCounts_iff.mpr ⟨V, K, h, rfl⟩)
/-- `lambda n d` belongs to `AchievableVertexCounts n d` whenever the latter is nonempty. -/
theorem achievableVertexCounts_mem_lambda {n : ℕ} {d : ℤ}
    (hne : (AchievableVertexCounts n d).Nonempty) : lambda n d ∈ AchievableVertexCounts n d :=
  Nat.sInf_mem hne
/-- Characterization of lower bounds `m ≤ lambda n d` when `AchievableVertexCounts n d` is
nonempty. -/
theorem le_lambda_iff {n : ℕ} {d : ℤ} {m : ℕ} (hne : (AchievableVertexCounts n d).Nonempty) :
    m ≤ lambda n d ↔ ∀ k ∈ AchievableVertexCounts n d, m ≤ k :=
  ⟨fun hm _ hk ↦ hm.trans (Nat.sInf_le hk),
   fun h ↦ h (lambda n d) (achievableVertexCounts_mem_lambda hne)⟩
/-- Every degree-`d` colored triangulation of `S^n` has at least `n + 2` vertices. -/
theorem add_two_le_natCard_of_admitsDegreeColoring {n : ℕ} {d : ℤ} {V : Type}
    {K : AbstractSimplicialComplex V} (h : AdmitsDegreeColoring n d K) : n + 2 ≤ Nat.card V := by
  obtain ⟨hK, -, -, -⟩ := admitsDegreeColoring_iff.mp h
  exact add_two_le_natCard_of_isSphereTriangulation hK
/-- Lower bound `n + 2 ≤ lambda n d` whenever `AchievableVertexCounts n d` is nonempty. -/
theorem add_two_le_lambda {n : ℕ} {d : ℤ} (hne : (AchievableVertexCounts n d).Nonempty) :
    n + 2 ≤ lambda n d := by
  rw [le_lambda_iff hne]; intro k hk
  obtain ⟨_, _, hAdm, rfl⟩ := mem_achievableVertexCounts_iff.mp hk
  exact add_two_le_natCard_of_admitsDegreeColoring hAdm
/-- Facet-count lower bound (`1 ≤ n`): any coloring `L` of degree `d` on a combinatorial `n`-sphere
`K` forces `K` to have at least `(n + 2) * d.natAbs` `n`-cells. -/
theorem mul_natAbs_le_natCard_cells {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    {V : Type} {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization)
    (L : V → Fin (n + 2)) (hdeg : (inducedSphereMap hK e L).sphereDegree = d) :
    (n + 2) * d.natAbs ≤ Nat.card (K.RealizationCell n) := by
  have : Finite V := finite_of_isSphereTriangulation hK
  let _ : LinearOrder V := LinearOrder.lift' (Finite.equivFin V) (Finite.equivFin V).injective
  let _ := Fintype.ofFinite (K.RealizationCell n); classical
  obtain ⟨c, ⟨hc_fund, hc_deg, -⟩, -⟩ := existsUnique_isFundamentalChain_sphereDegree hn hK e
  let P : Fin (n + 2) → Finset (K.RealizationCell n) :=
    fun j ↦ (Set.toFinite (preimageCells K L j)).toFinset
  have hcard_bound : ∀ j : Fin (n + 2), d.natAbs ≤ (P j).card := fun j ↦ by
    rw [show d = ∑ t ∈ P j, preimageCellSign c L j t by
      rw [← hdeg, hc_deg L j, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]]
    refine (Int.natAbs_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun t ht ↦ ?_, Finset.sum_const, smul_eq_mul, mul_one]
    rcases preimageCellSign_eq_one_or_neg_one hc_fund L j
      ((Set.Finite.mem_toFinset _).mp ht) with h | h <;> simp [h]
  have hdisj : ∀ j₁ j₂ : Fin (n + 2), j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := fun j₁ j₂ hj ↦
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hj <|
      (Finset.erase_inj Finset.univ (Finset.mem_univ j₁)).mp
        ((mem_preimageCells_iff.mp ((Set.Finite.mem_toFinset _).mp ht₁)).symm.trans
          (mem_preimageCells_iff.mp ((Set.Finite.mem_toFinset _).mp ht₂)))
  rw [Nat.card_eq_fintype_card]
  calc (n + 2) * d.natAbs = ∑ _j : Fin (n + 2), d.natAbs := by simp
    _ ≤ ∑ j : Fin (n + 2), (P j).card := Finset.sum_le_sum fun j _ ↦ hcard_bound j
    _ = (Finset.univ.biUnion P).card :=
        (Finset.card_biUnion fun j₁ _ j₂ _ hj ↦ hdisj j₁ j₂ hj).symm
    _ ≤ Fintype.card (K.RealizationCell n) := Finset.card_le_univ _
/-- Any coloring `L : V → Fin (n + 2)` on a combinatorial `n`-sphere `K` whose induced sphere map
has nonzero degree `d ≠ 0` is surjective onto `Fin (n + 2)`. -/
theorem surjective_of_sphereDegree_ne_zero {n : ℕ} {d : ℤ}
    {V : Type} {K : AbstractSimplicialComplex V} (hK : IsSphereTriangulation n K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ K.Realization)
    (L : V → Fin (n + 2)) (hdeg : (inducedSphereMap hK e L).sphereDegree = d) (hd : d ≠ 0) :
    Function.Surjective L := fun i ↦ by
  let hStd := realizationStandardSuccSimplexBoundaryHomeomorphSphere n
  let y₀ := vertex (standardSuccSimplexBoundary n) i
  obtain ⟨s, hs⟩ := ContinuousMap.surjective_of_sphereDegree_ne_zero (hdeg ▸ hd) (hStd y₀)
  have hval := congrArg (fun p ↦ (p.1 : Fin (n + 2) →₀ ℝ) i) (hStd.injective hs)
  change ((coloringSimplicialMap hK L).realizationMap (e s) : Fin (n + 2) →₀ ℝ) i =
    (y₀ : Fin (n + 2) →₀ ℝ) i at hval
  rw [SimplicialMap.realizationMap_val, coloringSimplicialMap_def, vertex_val,
    Finsupp.single_eq_same] at hval
  by_contra hnot
  have hnot' : i ∉ Set.range L := fun ⟨a, ha⟩ ↦ hnot ⟨a, ha⟩
  rw [Finsupp.mapDomain_of_notMem_range _ _ hnot'] at hval; exact zero_ne_one hval
/-- Negating the target degree preserves `AdmitsDegreeColoring`. -/
theorem admitsDegreeColoring_neg_iff {n : ℕ} {d : ℤ} {V : Type} {K : AbstractSimplicialComplex V} :
    AdmitsDegreeColoring n (-d) K ↔ AdmitsDegreeColoring n d K := by
  have haux : ∀ a : ℤ, AdmitsDegreeColoring n a K → AdmitsDegreeColoring n (-a) K := fun a ha ↦ by
    obtain ⟨hK, e, L, hdeg⟩ := admitsDegreeColoring_iff.mp ha
    let ρ := sphereReflectionHomeomorph n
    refine admitsDegreeColoring_iff.mpr ⟨hK, ρ.trans e, L, ?_⟩
    rw [show inducedSphereMap hK (ρ.trans e) L = (inducedSphereMap hK e L).comp ⟨ρ, ρ.continuous⟩
      from ContinuousMap.ext fun _ ↦ rfl, ContinuousMap.sphereDegree_comp,
      sphereDegree_sphereReflectionHomeomorph, hdeg, mul_neg_one]
  exact ⟨fun h ↦ neg_neg d ▸ haux (-d) h, haux d⟩
/-- Negating the target degree leaves `AchievableVertexCounts` unchanged. -/
@[simp]
theorem achievableVertexCounts_neg (n : ℕ) (d : ℤ) :
    AchievableVertexCounts n (-d) = AchievableVertexCounts n d := by
  ext k; rw [mem_achievableVertexCounts_iff, mem_achievableVertexCounts_iff]
  simp_rw [admitsDegreeColoring_neg_iff]
/-- Symmetry of the minimal vertex count under degree negation: $\lambda(n, -d) = \lambda(n, d)$. -/
@[simp]
theorem lambda_neg (n : ℕ) (d : ℤ) : lambda n (-d) = lambda n d := by
  rw [lambda_def, lambda_def, achievableVertexCounts_neg]
/-- For every `n : ℕ`, `lambda n 1 = n + 2`, realized by `id` on `standardSuccSimplexBoundary n`. -/
@[simp]
theorem lambda_one (n : ℕ) : lambda n 1 = n + 2 := by
  have hK := isSphereTriangulation_standardSuccSimplexBoundary n
  let hStd := realizationStandardSuccSimplexBoundaryHomeomorphSphere n
  have hAdm : AdmitsDegreeColoring n 1 (standardSuccSimplexBoundary n) := by
    refine admitsDegreeColoring_iff.mpr ⟨hK, hStd.symm, id, ?_⟩
    have hmap_id : coloringSimplicialMap hK id =
        PreAbstractSimplicialComplex.SimplicialMap.id _ :=
      DFunLike.coe_injective (by simp [coloringSimplicialMap_def])
    have hind : inducedSphereMap hK hStd.symm id = ContinuousMap.id _ :=
      ContinuousMap.ext fun x ↦ by
        rw [inducedSphereMap_apply, hmap_id, SimplicialMap.realizationMap_id,
          ContinuousMap.id_apply, ContinuousMap.id_apply]
        exact hStd.apply_symm_apply x
    rw [hind, ContinuousMap.sphereDegree_id]
  exact le_antisymm (by simpa [Nat.card_fin] using lambda_le_of_admitsDegreeColoring hAdm)
    (add_two_le_lambda ⟨n + 2, mem_achievableVertexCounts_iff.mpr ⟨_, _, hAdm, Nat.card_fin _⟩⟩)
/-- For every `n : ℕ`, `lambda n 0 = n + 2`, realized by a constant coloring on
`standardSuccSimplexBoundary n`. -/
@[simp]
theorem lambda_zero (n : ℕ) : lambda n 0 = n + 2 := by
  have hK := isSphereTriangulation_standardSuccSimplexBoundary n
  let hStd := realizationStandardSuccSimplexBoundaryHomeomorphSphere n
  let L₀ : Fin (n + 2) → Fin (n + 2) := fun _ ↦ 0
  let v₀ := vertex (standardSuccSimplexBoundary n) 0
  have hAdm : AdmitsDegreeColoring n 0 (standardSuccSimplexBoundary n) := by
    refine admitsDegreeColoring_iff.mpr ⟨hK, hStd.symm, L₀, ?_⟩
    have hconst_real : ∀ x : (standardSuccSimplexBoundary n).Realization,
        (coloringSimplicialMap hK L₀).realizationMap x = v₀ := fun x ↦ Subtype.ext <| by
      rw [SimplicialMap.realizationMap_val, coloringSimplicialMap_def, vertex_val]
      let y : StandardSimplex (carrier (standardSuccSimplexBoundary n) x).1 :=
        ⟨x.1, mem_convexHull_carrier _ x⟩
      ext i; rw [Finsupp.mapDomain, Finsupp.sum_apply]
      by_cases hi0 : i = 0
      · subst hi0; simp only [L₀, Finsupp.single_eq_same]; exact StandardSimplex.sum_eq_one y
      · simp [L₀, Ne.symm hi0]
    have hind : inducedSphereMap hK hStd.symm L₀ = ContinuousMap.const _ (hStd v₀) :=
      ContinuousMap.ext fun s ↦ by
        rw [inducedSphereMap_apply, hconst_real, ContinuousMap.const_apply]
    rw [hind, ContinuousMap.sphereDegree_const]
  exact le_antisymm (by simpa [Nat.card_fin] using lambda_le_of_admitsDegreeColoring hAdm)
    (add_two_le_lambda ⟨n + 2, mem_achievableVertexCounts_iff.mpr ⟨_, _, hAdm, Nat.card_fin _⟩⟩)
end MinimalVertexNumber
end Papers.arxiv_2511_10870
