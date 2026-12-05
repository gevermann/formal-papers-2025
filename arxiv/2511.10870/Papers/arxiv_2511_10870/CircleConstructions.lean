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

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Papers.arxiv_2511_10870.StellarConstructions

import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Facet-Count Lower Bounds and One-Dimensional Spherical Constructions

This module establishes the general facet-count lower bound and surjectivity property for
vertex-colored combinatorial $n$-spheres realizing a given chain degree, together with the sharp
vertex-count bound $\lambda(1, d) = 3|d|$ and explicit $3|d|$-vertex combinatorial $1$-sphere
constructions under standard Lean axioms, following Ksenia Apolonskaya and Oleg R. Musin,
*Minimal simplicial spherical mappings with a given degree* (`arXiv:2511.10870`).

For any combinatorial $n$-sphere `K` on `Fin m` with fundamental $n$-chain `c` mapped by a vertex
coloring `L : Fin m → Fin (n + 2)` to `d • standardSuccSimplexBoundaryFundamentalChain n`, each of
the $n + 2$ facets of $\partial \Delta^{n + 1}$ requires at least $|d|$ preimage $n$-cells of `K`,
yielding `(n + 2) * d.natAbs ≤ Nat.card (K.RealizationCell n)` and surjectivity of `L` whenever
`d ≠ 0`. In dimension $n = 1$, combining this facet bound with $\chi(K) = 0$ gives
`3 * d.natAbs ≤ m`, matched by iterating the $1$-dimensional stellar degree-boosting step to build
$3d$-vertex combinatorial $1$-spheres of chain degree $d$ for every $d \ge 1$.

## Main declarations

- `Papers.arxiv_2511_10870.mul_natAbs_le_card_cells_of_chainDegree`,
  `Papers.arxiv_2511_10870.mul_natAbs_le_faceCount_of_chainDegree`: general facet-count lower
  bound `(n + 2) * d.natAbs ≤ Nat.card (K.RealizationCell n)` for chain degree `d`.
- `Papers.arxiv_2511_10870.surjective_of_chainDegree_ne_zero`: any coloring `L` realizing
  nonzero chain degree `d ≠ 0` is surjective onto `Fin (n + 2)`.
- `Papers.arxiv_2511_10870.three_mul_natAbs_le_of_one_dim_chainDegree`: sharp dimension $n = 1$
  vertex lower bound `3 * d.natAbs ≤ m`.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_one_dim_chainDegree`,
  `Papers.arxiv_2511_10870.exists_combinatorialSphere_one_dim_int_chainDegree`: matching
  $3|d|$-vertex combinatorial $1$-sphere constructions for every nonzero degree.

## Source correspondence

- Section 1, equation (2) and $n = 1$ cyclic triangulation bound $\lambda(1, d) = 3d$
  (`Lambda_nd4.tex`, lines 86–89, 114–115, 317):
  `mul_natAbs_le_card_cells_of_chainDegree`, `mul_natAbs_le_faceCount_of_chainDegree`,
  `surjective_of_chainDegree_ne_zero`, `three_mul_natAbs_le_of_one_dim_chainDegree`,
  `exists_combinatorialSphere_one_dim_chainDegree`,
  `exists_combinatorialSphere_one_dim_int_chainDegree`.
-/

public section

namespace Papers.arxiv_2511_10870

open TauCeti

/-! ### 1. General facet-count lower bound and surjectivity of nonzero-degree colorings -/

private theorem natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Distinct missing-vertex indices yield distinct facets of $\partial \Delta^{n + 1}$. -/
theorem standardFacet_injective (n : ℕ) :
    Function.Injective (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n) := by
  intro j₁ j₂ h
  have hval := congrArg (fun σ ↦ σ.1.1) h
  simp only [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hval
  exact (Finset.erase_inj Finset.univ (Finset.mem_univ j₁)).mp hval

/-- Coefficient of the canonical fundamental chain of $\partial \Delta^{n + 1}$ on its $j$-th
standard facet. -/
theorem standardFundamentalChain_apply (n : ℕ) (j : Fin (n + 2)) :
    AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j) = (-1 : ℤ) ^ (j : ℕ) := by
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain_def,
    Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [(standardFacet_injective n).ne hij]) (by simp)]
  simp

private theorem tupleChain_apply_standardFacet_eq_zero_of_image_ne {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)} (t : K.RealizationCell n) (L : Fin m → Fin (n + 2))
    (j : Fin (n + 2)) (hne : t.1.1.image L ≠ Finset.univ.erase j) :
    OrderedSimplicialChain.tupleChain (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n)
        ℤ (L ∘ t.vertexEmbedding)
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j) = 0 := by
  by_cases hinj : Function.Injective (L ∘ t.vertexEmbedding)
  · have himg_eq : Finset.univ.image (L ∘ t.vertexEmbedding) = t.1.1.image L := by
      rw [← Finset.image_image, t.image_vertexEmbedding]
    have hmem : Finset.univ.image (L ∘ t.vertexEmbedding) ∈
        AbstractSimplicialComplex.standardSuccSimplexBoundary n := by
      rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
      refine ⟨Finset.univ_nonempty.image _, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun hall ↦ ?_⟩⟩
      have hc := congrArg Finset.card hall
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨σ, π, hπ⟩ :=
      AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
    have hσ_ne : σ ≠ AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j := fun hσ_eq ↦
      hne <| by
        have hperm : Finset.univ.image (⇑π) = Finset.univ := Finset.eq_univ_of_forall fun x ↦
          Finset.mem_image.mpr ⟨π.symm x, Finset.mem_univ _, π.apply_symm_apply x⟩
        rw [← himg_eq, hπ, ← Finset.image_image, hperm, σ.image_vertexEmbedding, hσ_eq,
          AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]
    rw [hπ, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hσ_ne), smul_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply]

private theorem natAbs_tupleChain_apply_standardFacet_le_one {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)} (t : K.RealizationCell n) (L : Fin m → Fin (n + 2))
    (j : Fin (n + 2)) :
    (OrderedSimplicialChain.tupleChain
        (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ
        (L ∘ t.vertexEmbedding)
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j)).natAbs ≤ 1 := by
  by_cases hinj : Function.Injective (L ∘ t.vertexEmbedding)
  · by_cases hmem : Finset.univ.image (L ∘ t.vertexEmbedding) ∈
        AbstractSimplicialComplex.standardSuccSimplexBoundary n
    · obtain ⟨σ, π, hπ⟩ :=
        AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
      rw [hπ, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
        Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs
      · rw [smul_eq_mul, mul_one, Int.natAbs_of_isUnit (Equiv.Perm.sign π).isUnit]
      · simp
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hmem, Finsupp.zero_apply]; simp
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply]; simp

private theorem natAbs_le_ncard_facetPreimages {n m : ℕ} {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n)
    (j : Fin (n + 2)) :
    d.natAbs ≤ Set.ncard {t : K.RealizationCell n | t.1.1.image L = Finset.univ.erase j} := by
  classical
  have hfin : Finite (K.RealizationCell n) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite K.faces)
  let _ : Fintype (K.RealizationCell n) := Fintype.ofFinite (K.RealizationCell n)
  let F_j := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j
  let S : Finset (K.RealizationCell n) :=
    Finset.univ.filter fun t ↦ t.1.1.image L = Finset.univ.erase j
  have hc_sum : (∑ t : K.RealizationCell n, c t • Finsupp.single t (1 : ℤ)) = c := by
    ext s
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts]) (by simp)]
    simp
  have hmap_eval : (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c) F_j =
      ∑ t ∈ S, c t * OrderedSimplicialChain.tupleChain ℤ (L ∘ t.vertexEmbedding) F_j := by
    conv_lhs => rw [← hc_sum]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_zsmul, OrderedSimplicialChain.map_single, one_smul, coe_stellarColoringMap,
      Finsupp.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro t _ htS
    rw [tupleChain_apply_standardFacet_eq_zero_of_image_ne t L j
      (fun h ↦ htS (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)), mul_zero]
  have heq : d * (-1 : ℤ) ^ (j : ℕ) =
      ∑ t ∈ S, c t * OrderedSimplicialChain.tupleChain ℤ (L ∘ t.vertexEmbedding) F_j := by
    rw [← hmap_eval, hdeg, Finsupp.smul_apply, standardFundamentalChain_apply, smul_eq_mul]
  have hd_abs : (d * (-1 : ℤ) ^ (j : ℕ)).natAbs = d.natAbs := by
    rcases neg_one_pow_eq_or ℤ (j : ℕ) with h1 | h1 <;> rw [h1] <;> simp
  have hc_abs : ∀ t : K.RealizationCell n, (c t).natAbs = 1 := fun t ↦ by
    rcases (AbstractSimplicialComplex.isFundamentalChain_def K n c |>.mp hc).1 t with h1 | h1 <;>
      rw [h1] <;> rfl
  have hle_card : d.natAbs ≤ S.card := by
    rw [← hd_abs, heq]
    refine (natAbs_sum_le S _).trans ?_
    calc
      ∑ t ∈ S, (c t * OrderedSimplicialChain.tupleChain ℤ (L ∘ t.vertexEmbedding) F_j).natAbs
        = ∑ t ∈ S, (OrderedSimplicialChain.tupleChain ℤ (L ∘ t.vertexEmbedding) F_j).natAbs :=
          Finset.sum_congr rfl fun t _ ↦ by rw [Int.natAbs_mul, hc_abs t, one_mul]
      _ ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum fun t _ ↦
          natAbs_tupleChain_apply_standardFacet_le_one t L j
      _ = S.card := by simp
  have hS_set : {t : K.RealizationCell n | t.1.1.image L = Finset.univ.erase j} = (S : Set _) := by
    ext t; simp [S]
  rwa [hS_set, Set.ncard_coe_finset]

/-- **Facet-count lower bound**: if a vertex coloring `L : Fin m → Fin (n + 2)` on a combinatorial
$n$-sphere `K` pushes a fundamental $n$-chain `c` forward to
`d • standardSuccSimplexBoundaryFundamentalChain n`, then `K` has at least `(n + 2) * d.natAbs`
$n$-cells. -/
theorem mul_natAbs_le_card_cells_of_chainDegree {n m : ℕ} {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    (n + 2) * d.natAbs ≤ Nat.card (K.RealizationCell n) := by
  classical
  have hfin : Finite (K.RealizationCell n) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite K.faces)
  let _ : Fintype (K.RealizationCell n) := Fintype.ofFinite (K.RealizationCell n)
  rw [Nat.card_eq_fintype_card]
  let S : Fin (n + 2) → Finset (K.RealizationCell n) :=
    fun j ↦ Finset.univ.filter fun t ↦ t.1.1.image L = Finset.univ.erase j
  have hS_card : ∀ j : Fin (n + 2), d.natAbs ≤ (S j).card := fun j ↦ by
    have hset : {t : K.RealizationCell n | t.1.1.image L = Finset.univ.erase j} = (S j : Set _) :=
      by ext t; simp [S]
    have hle := natAbs_le_ncard_facetPreimages hK hc hdeg j
    rwa [hset, Set.ncard_coe_finset] at hle
  have hdisj : ((Finset.univ : Finset (Fin (n + 2))) : Set (Fin (n + 2))).PairwiseDisjoint S :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun t hti htj ↦ hij <|
      (Finset.erase_inj Finset.univ (Finset.mem_univ i)).mp
        ((Finset.mem_filter.mp hti).2.symm.trans (Finset.mem_filter.mp htj).2)
  calc
    (n + 2) * d.natAbs = ∑ _j : Fin (n + 2), d.natAbs := by simp
    _ ≤ ∑ j : Fin (n + 2), (S j).card := Finset.sum_le_sum fun j _ ↦ hS_card j
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (K.RealizationCell n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (K.RealizationCell n) := Finset.card_univ

/-- Face-count formulation of `mul_natAbs_le_card_cells_of_chainDegree`. -/
theorem mul_natAbs_le_faceCount_of_chainDegree {n m : ℕ} {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    (n + 2) * d.natAbs ≤ K.faceCount n := by
  rw [← AbstractSimplicialComplex.natCard_realizationCell_eq_faceCount]
  exact mul_natAbs_le_card_cells_of_chainDegree hK hc hdeg

/-- Any vertex coloring `L : Fin m → Fin (n + 2)` realizing a nonzero chain degree `d ≠ 0` on a
combinatorial $n$-sphere is surjective. -/
theorem surjective_of_chainDegree_ne_zero {n m : ℕ} {d : ℤ} (hd : d ≠ 0)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    Function.Surjective L := fun j ↦ by
  let z₀ : Fin (n + 2) := ⟨0, by omega⟩
  let z₁ : Fin (n + 2) := ⟨1, by omega⟩
  let i : Fin (n + 2) := if j = z₀ then z₁ else z₀
  have hij : j ≠ i := by
    by_cases hj : j = z₀
    · simp only [i, hj, ↓reduceIte]; exact Fin.ne_of_val_ne (by simp [z₀, z₁])
    · simp only [i, hj, ↓reduceIte]; exact hj
  have hpos : 1 ≤ d.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd)
  obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt (hpos.trans (natAbs_le_ncard_facetPreimages hK hc hdeg i)))
  have hj_mem : j ∈ t.1.1.image L := ht ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hj_mem
  exact ⟨v, hv⟩

/-! ### 2. Face-count helpers and dimension `n = 1` exact chain-degree characterization -/

/-- Every abstract simplicial complex on `Fin m` has exactly `m` $0$-dimensional faces. -/
theorem faceCount_zero_eq_card {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    K.faceCount 0 = m := by
  have hset : {σ : Finset (Fin m) | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 1} =
      ((Finset.univ.image fun v : Fin m ↦ ({v} : Finset (Fin m))) : Set (Finset (Fin m))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ ⟨K.singleton_mem v, Finset.card_singleton v⟩⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, rfl⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, hset,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Negating a fundamental $n$-chain of a combinatorial $n$-sphere ($n \ge 1$) yields another
fundamental $n$-chain. -/
theorem isFundamentalChain_neg {V : Type*} [LinearOrder V] {n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) :
    K.IsFundamentalChain n (-c) := by
  have hKclosed :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  obtain ⟨hcoeff, hbdry⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn hKclosed).mp hc
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn hKclosed]
  refine ⟨fun σ ↦ ?_, by rw [map_neg, hbdry, neg_zero]⟩
  rcases hcoeff σ with h1 | h1 <;> simp [h1]

/-- **Dimension $n = 1$ vertex lower bound**: every combinatorial $1$-sphere on `Fin m` admitting
a vertex coloring `L : Fin m → Fin 3` of chain degree `d` satisfies `3 * d.natAbs ≤ m`. -/
theorem three_mul_natAbs_le_of_one_dim_chainDegree {m : ℕ} {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1)
    {c : OrderedSimplicialChain K ℤ 1} (hc : K.IsFundamentalChain 1 c) {L : Fin m → Fin 3}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 1 c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1) :
    3 * d.natAbs ≤ m := by
  have hpure := (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold).1.isPure
  have heuler₁ : K.eulerChar = 0 := by
    have : Finite (TauCeti.SetLike.Face K) := Subtype.finite
    have he := K.eulerChar_eq_sum_bettiNumber (ZMod 2) (fun σ hσ ↦ hpure.card_le hσ)
    have hhom := PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp
      (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere hK)
    rw [Finset.sum_range_succ, Finset.sum_range_one, hhom 0, hhom 1] at he
    simp only [show (0 : ℕ) = 1 ↔ False by decide, show (1 : ℕ) = 0 ↔ False by decide,
      ↓reduceIte] at he
    norm_num at he; exact he
  have heuler₂ : K.eulerChar = (K.faceCount 0 : ℤ) - (K.faceCount 1 : ℤ) := by
    rw [AbstractSimplicialComplex.eulerChar_eq_sum_faceCount (Set.toFinite K.faces) (d := 2)
      (fun σ hσ ↦ hpure.card_le hσ), Finset.sum_range_succ, Finset.sum_range_one]
    ring
  rw [faceCount_zero_eq_card K, heuler₁] at heuler₂
  have hbound := mul_natAbs_le_faceCount_of_chainDegree hK hc hdeg
  omega

/-- **Dimension $n = 1$ upper-bound construction**: for every $d \ge 1$, there exists a
combinatorial $1$-sphere on `Fin (3 * d)` with a fundamental $1$-chain `c` and vertex coloring
`L : Fin (3 * d) → Fin 3` of chain degree `d`. -/
theorem exists_combinatorialSphere_one_dim_chainDegree {d : ℕ} (hd : 1 ≤ d) :
    ∃ (K : AbstractSimplicialComplex (Fin (3 * d)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1)
      (c : OrderedSimplicialChain K ℤ 1) (L : Fin (3 * d) → Fin 3),
      K.IsFundamentalChain 1 c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 1 c =
        (d : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_add_of_le' hd
  have hK₀ : (AbstractSimplicialComplex.standardSuccSimplexBoundary 1
      ).toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 := by
    rw [AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (by simp)
  have hc₀ :=
    (AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain 1).1
  have hid : stellarColoringMap hK₀ id = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun v ↦ by
      rw [stellarColoringMap_apply, id, PreAbstractSimplicialComplex.SimplicialMap.id_apply]
  have hdeg₀ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₀ id) 1
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1) =
      (1 : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1 := by
    rw [hid, OrderedSimplicialChain.map_id, LinearMap.id_apply, one_smul]
  have hu₀ : IsPosLastFacetPreimage
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1) id
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet 1 (Fin.last 2)) :=
    isPosLastFacetPreimage_iff.mpr ⟨by simp, by
      rw [Function.id_comp, OrderedSimplicialChain.tupleChain_vertexEmbedding,
        standardFundamentalChain_apply, Fin.val_last]⟩
  obtain ⟨K', hK', c', L', -, hc', hdeg', -⟩ :=
    exists_combinatorialSphere_step_two_iter (by omega : 1 ≤ 1) 1 hK₀ hc₀ hdeg₀ hu₀ k
  have hM : 3 + k * (1 + 2) = 3 * (k + 1) := by ring
  have hD : (1 : ℤ) + (k : ℤ) * ((1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  exact hM ▸ ⟨K', hK', c', L', hc', hD ▸ hdeg'⟩

/-- Signed integer version of `exists_combinatorialSphere_one_dim_chainDegree`: for every nonzero
integer `d ≠ 0`, there exists a combinatorial $1$-sphere on `Fin (3 * d.natAbs)` realizing chain
degree `d`. -/
theorem exists_combinatorialSphere_one_dim_int_chainDegree {d : ℤ} (hd : d ≠ 0) :
    ∃ (K : AbstractSimplicialComplex (Fin (3 * d.natAbs)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1)
      (c : OrderedSimplicialChain K ℤ 1) (L : Fin (3 * d.natAbs) → Fin 3),
      K.IsFundamentalChain 1 c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 1 c =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 1 := by
  obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_combinatorialSphere_one_dim_chainDegree
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd))
  rcases Int.natAbs_eq d with hd_eq | hd_eq
  · exact ⟨K, hK, c, L, hc, by rw [hdeg, ← hd_eq]⟩
  · refine ⟨K, hK, -c, L, isFundamentalChain_neg (by omega) hK hc, ?_⟩
    have hd_neg : -((d.natAbs : ℤ)) = d := by omega
    rw [map_neg, hdeg, ← neg_smul, hd_neg]

end Papers.arxiv_2511_10870
