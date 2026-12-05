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
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Stellar Subdivision Constructions on Oriented Combinatorial Spheres

This module develops the facet stellar subdivision calculus on oriented combinatorial $n$-spheres
(`1 ≤ n`) under standard Lean axioms, together with the explicit spherical triangulation and
vertex-coloring constructions from Ksenia Apolonskaya and Oleg R. Musin, *Minimal simplicial
spherical mappings with a given degree* (`arXiv:2511.10870`).

Given a combinatorial $n$-sphere `K : AbstractSimplicialComplex (Fin m)` with fundamental $n$-chain
`c` and an $n$-cell `u`, subdividing `u` at a fresh top vertex `Fin.last m` produces a combinatorial
$n$-sphere `facetSubdivide hn K u` on `Fin (m + 1)` with an induced fundamental $n$-chain
`facetSubdivideChain hn K u c` and an explicit chain-pushforward update formula under vertex
colorings into `standardSuccSimplexBoundary n`. Iterating this operation yields the low-degree
seed spheres, the degree-boosting step adding $n + 2$ vertices and increasing degree by $n$, and
the all-facet Kleetope subdivision on $2n + 4$ vertices of degree $n + 1$.

## Main declarations

- `Papers.arxiv_2511_10870.stellarColoringMap`: simplicial map from a combinatorial $n$-sphere
  to `standardSuccSimplexBoundary n` induced by any vertex coloring `V → Fin (n + 2)`.
- `Papers.arxiv_2511_10870.IsPosLastFacetPreimage`: predicate that an $n$-cell maps onto the last
  facet of `standardSuccSimplexBoundary n` with positive local degree contribution.
- `Papers.arxiv_2511_10870.facetSubdivide`, `Papers.arxiv_2511_10870.facetSubdivideOldCell`,
  `Papers.arxiv_2511_10870.facetSubdivideNewCell`,
  `Papers.arxiv_2511_10870.facetSubdivideChain`: facet stellar subdivision of an abstract
  simplicial complex on `Fin m` at an $n$-cell and its oriented fundamental $n$-chain.
- `Papers.arxiv_2511_10870.isCombinatorialSphere_facetSubdivide`,
  `Papers.arxiv_2511_10870.isFundamentalChain_facetSubdivideChain`,
  `Papers.arxiv_2511_10870.map_facetSubdivideChain`: sphere preservation, fundamental-chain
  preservation, and the chain pushforward change formula under facet stellar subdivision.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_step_one`: combinatorial $n$-sphere on
  `n + 3 + l` vertices (`l ≤ n + 1`) of degree `l`.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_step_two`,
  `Papers.arxiv_2511_10870.exists_combinatorialSphere_step_two_iter`: degree-boosting operation
  increasing vertex count by `n + 2` and degree by `n`, and its `k`-fold iterate.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_kleetope`: all-facet Kleetope subdivision
  on `2 * n + 4` vertices realizing degree `n + 1`.

## Source correspondence

- Section 1, vertex-coloring simplicial map $f_L : S^n \to S^n_{n+2}$ (`Lambda_nd4.tex`,
  lines 91–94): `stellarColoringMap`, `IsPosLastFacetPreimage`.
- Section 2.1, Lemma 4 upper-bound Kleetope construction (`Lambda_nd4.tex`, lines 216–220):
  `exists_combinatorialSphere_kleetope`.
- Section 2.2, Proof of Theorem 1, Step i (`Lambda_nd4.tex`, lines 120, 236–241):
  `exists_combinatorialSphere_step_one`.
- Section 2.2, Proof of Theorem 1, Steps ii–iii (`Lambda_nd4.tex`, lines 251–295):
  `exists_combinatorialSphere_step_two`, `exists_combinatorialSphere_step_two_iter`.
-/

public section

namespace Papers.arxiv_2511_10870

/-! ### Vertex colorings into `standardSuccSimplexBoundary n` and cycle rigidity -/

open TauCeti

private theorem vertexEmbedding_eq_of_mem_of_strictMono {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (c : K.RealizationCell n)
    (g : Fin (n + 1) → ι) (hmem : ∀ i, g i ∈ c.1.1) (hmono : StrictMono g) :
    ⇑c.vertexEmbedding = g := by
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image g := by
    rw [c.image_vertexEmbedding]
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
      (by rw [c.2, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin])).symm
  have hfg : ∀ i, ∃ j, c.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem c.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin (n + 1) → Fin (n + 1) := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = c.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle
    exact not_lt_of_ge hgle (c.strictMono_vertexEmbedding hij)
  funext i; rw [← he i, hem.eq_id, id]

private theorem isPure_of_isCombinatorialSphere {V : Type*} [DecidableEq V] {n : ℕ}
    {K : PreAbstractSimplicialComplex V} (hK : K.IsCombinatorialSphere n) : K.IsPure n :=
  (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold).1.isPure

private theorem chain_eq_sum_erase_add_single {α : Type*} [DecidableEq α] (c : α →₀ ℤ) (u : α) :
    c = (∑ t ∈ (c.support.erase u).attach, c t.1 • Finsupp.single t.1 (1 : ℤ)) +
      c u • Finsupp.single u (1 : ℤ) := by
  ext t; rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  by_cases htu : t = u
  · subst htu
    rw [Finset.sum_eq_zero (fun s _ ↦ by simp [Finset.ne_of_mem_erase s.2]),
      zero_add, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne htu, smul_zero, add_zero]
    by_cases hm : t ∈ c.support
    · have hte : t ∈ c.support.erase u := Finset.mem_erase.mpr ⟨htu, hm⟩
      rw [Finset.sum_eq_single ⟨t, hte⟩
        (fun s _ hs ↦ by have hne : s.1 ≠ t := fun e ↦ hs (Subtype.ext e); simp [hne])
        (fun hnot ↦ (hnot (Finset.mem_attach _ ⟨t, hte⟩)).elim)]
      simp
    · rw [Finset.sum_eq_zero (fun s _ ↦ by
        have hne : s.1 ≠ t := fun e ↦ hm (e ▸ Finset.mem_of_mem_erase s.2); simp [hne])]
      exact Finsupp.notMem_support_iff.mp hm

/-- The simplicial map from a combinatorial $n$-sphere `K` to `standardSuccSimplexBoundary n`
induced by a vertex coloring `L : V → Fin (n + 2)`. Since `K` is pure of dimension $n$, every face
has at most $n + 1$ vertices and its color image is a nonempty proper subset of `Fin (n + 2)`. -/
def stellarColoringMap {V : Type*} [DecidableEq V] {n : ℕ} {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) (L : V → Fin (n + 2)) :
    PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex where
  toFun := L
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_simplexBoundary]
    refine ⟨(K.isRelLowerSet_faces hσ).1.image L, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
    have hle : (σ.image L).card ≤ n + 1 :=
      Finset.card_image_le.trans ((isPure_of_isCombinatorialSphere hK).card_le hσ)
    have hcard : (σ.image L).card = n + 2 := by rw [heq, Finset.card_univ, Fintype.card_fin]
    omega

/-- Definitional equation for the underlying vertex map of `stellarColoringMap`. -/
theorem stellarColoringMap_def {V : Type*} [DecidableEq V] {n : ℕ}
    {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) (L : V → Fin (n + 2)) :
    (stellarColoringMap hK L).toFun = L := by rfl

/-- Applying `stellarColoringMap hK L` to a vertex evaluates the coloring `L`. -/
@[simp, grind =]
theorem stellarColoringMap_apply {V : Type*} [DecidableEq V] {n : ℕ}
    {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) (L : V → Fin (n + 2))
    (v : V) : stellarColoringMap hK L v = L v := by rfl

/-- Coercing `stellarColoringMap hK L` to a function recovers `L`. -/
@[simp]
theorem coe_stellarColoringMap {V : Type*} [DecidableEq V] {n : ℕ}
    {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) (L : V → Fin (n + 2)) :
    ⇑(stellarColoringMap hK L) = L := by rfl

/-- An $n$-cell `u` of `K` is a positively oriented preimage of the last facet
$\mathrm{univ} \setminus \{\mathrm{last}(n + 1)\}$ of `standardSuccSimplexBoundary n` under `c`
and `L` if its vertex colors span that facet and its signed image chain equals the facet's term
$(-1)^{n + 1} [\partial_{n + 1} \Delta^{n + 1}]$ in
`standardSuccSimplexBoundaryFundamentalChain n`. -/
def IsPosLastFacetPreimage {V : Type*} [LinearOrder V] {n : ℕ}
    {K : AbstractSimplicialComplex V} (c : OrderedSimplicialChain K ℤ n)
    (L : V → Fin (n + 2)) (u : K.RealizationCell n) : Prop :=
  u.1.1.image L = Finset.univ.erase (Fin.last (n + 1)) ∧
    c u • OrderedSimplicialChain.tupleChain
        (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ
        (L ∘ u.vertexEmbedding) =
      (-1 : ℤ) ^ (n + 1) • Finsupp.single
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))) 1

/-- Definitional equation for `IsPosLastFacetPreimage`. -/
theorem isPosLastFacetPreimage_def {V : Type*} [LinearOrder V] {n : ℕ}
    {K : AbstractSimplicialComplex V} (c : OrderedSimplicialChain K ℤ n)
    (L : V → Fin (n + 2)) (u : K.RealizationCell n) :
    IsPosLastFacetPreimage c L u ↔
      u.1.1.image L = Finset.univ.erase (Fin.last (n + 1)) ∧
        c u • OrderedSimplicialChain.tupleChain
            (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ
            (L ∘ u.vertexEmbedding) =
          (-1 : ℤ) ^ (n + 1) • Finsupp.single
            (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))) 1 :=
  by rfl

/-- Characterization of `IsPosLastFacetPreimage`. -/
@[simp, grind =]
theorem isPosLastFacetPreimage_iff {V : Type*} [LinearOrder V] {n : ℕ}
    {K : AbstractSimplicialComplex V} {c : OrderedSimplicialChain K ℤ n}
    {L : V → Fin (n + 2)} {u : K.RealizationCell n} :
    IsPosLastFacetPreimage c L u ↔
      u.1.1.image L = Finset.univ.erase (Fin.last (n + 1)) ∧
        c u • OrderedSimplicialChain.tupleChain
            (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ
            (L ∘ u.vertexEmbedding) =
          (-1 : ℤ) ^ (n + 1) • Finsupp.single
            (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))) 1 :=
  by rfl

private theorem standardSuccSimplexBoundaryFacet_injective (n : ℕ) :
    Function.Injective (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n) := by
  intro j₁ j₂ h
  have hval := congrArg (fun σ ↦ σ.1.1) h
  simp only [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hval
  exact (Finset.erase_inj Finset.univ (Finset.mem_univ j₁)).mp hval

private theorem standardSuccSimplexBoundaryFacet_surjective (n : ℕ) :
    Function.Surjective (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n) := by
  intro σ
  have hcard : (Finset.univ \ σ.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, σ.2]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]; ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun hx ↦ by_contra fun hnx ↦ hx <| Finset.mem_singleton.mp <| hj ▸
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩,
    fun hx hxj ↦ (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton.mpr hxj)).2 hx⟩

private theorem vertexEmbedding_standardSuccSimplexBoundaryFacet (n : ℕ) (j : Fin (n + 2)) :
    ⇑(AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j).vertexEmbedding =
      j.succAbove :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun i ↦ by
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.mem_erase]
      exact ⟨j.succAbove_ne i, Finset.mem_univ _⟩)
    (Fin.strictMono_succAbove j)

private theorem standardSuccSimplexBoundaryFundamentalChain_apply (n : ℕ) (j : Fin (n + 2)) :
    AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j) = (-1 : ℤ) ^ (j : ℕ) := by
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain_def,
    Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [(standardSuccSimplexBoundaryFacet_injective n).ne hij]) (by simp)]
  simp

private theorem eq_smul_standardSuccSimplexBoundaryFundamentalChain {n : ℕ} (hn : 1 ≤ n)
    (z : OrderedSimplicialChain (AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ n)
    (hz : (AbstractSimplicialComplex.standardSuccSimplexBoundary n).outBoundary ℤ n z = 0) :
    z = ((-1 : ℤ) ^ (n + 1) *
        z (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1)))) •
      AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
  let F := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (r + 1)
  let c₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain (r + 1)
  let d : ℤ := (-1 : ℤ) ^ (r + 2) * z (F (Fin.last (r + 2)))
  let w := z - d • c₀
  have hc₀_bdry :=
    (AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain
      (r + 1)).2
  have hw_bdry : OrderedSimplicialChain.boundary ℤ r w = 0 := by
    have h1 : (AbstractSimplicialComplex.standardSuccSimplexBoundary (r + 1)).outBoundary
        ℤ (r + 1) w = 0 := by
      simp only [w, c₀, map_sub, map_zsmul, hz, hc₀_bdry, smul_zero, sub_self]
    rwa [AbstractSimplicialComplex.outBoundary_succ] at h1
  have hw_last : w (F (Fin.last (r + 2))) = 0 := by
    simp only [w, d, F, c₀, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      standardSuccSimplexBoundaryFundamentalChain_apply, Fin.val_last, smul_eq_mul]
    have hsq : (-1 : ℤ) ^ (r + 2) * (-1 : ℤ) ^ (r + 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination -z (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (r + 1)
      (Fin.last (r + 2))) * hsq
  have hw_cast : ∀ i : Fin (r + 2), w (F i.castSucc) = 0 := fun i ↦ by
    let ρ := (F (Fin.last (r + 2))).face i
    have hρ_val : ρ.1.1 = (Finset.univ.erase (Fin.last (r + 2))).erase i.castSucc := by
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        congrFun (vertexEmbedding_standardSuccSimplexBoundaryFacet (r + 1) (Fin.last (r + 2))) i,
        Fin.succAbove_last]
      dsimp only [F]; rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]
    have hρ_face : (F i.castSucc).face (Fin.last (r + 1)) = ρ := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        congrFun (vertexEmbedding_standardSuccSimplexBoundaryFacet (r + 1) i.castSucc)
          (Fin.last (r + 1)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_last i), Fin.succ_last, hρ_val]
      dsimp only [F]
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.erase_right_comm]
    have hw_sum : (∑ j : Fin (r + 3), w (F j) • Finsupp.single (F j) (1 : ℤ)) = w := by
      ext σ; obtain ⟨j, rfl⟩ := standardSuccSimplexBoundaryFacet_surjective (r + 1) σ
      change (∑ k : Fin (r + 3), w (F k) • Finsupp.single (F k) (1 : ℤ)) (F j) = w (F j)
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
        have hFne : F k ≠ F j := (standardSuccSimplexBoundaryFacet_injective (r + 1)).ne hkj
        simp [hFne]) (by simp)]
      simp
    have happ := congrArg (fun x ↦ OrderedSimplicialChain.boundary ℤ r x ρ) hw_sum.symm
    rw [hw_bdry, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply,
      Fin.sum_univ_castSucc] at happ
    have hlast_zero : OrderedSimplicialChain.boundary ℤ r
        (w (F (Fin.last (r + 2))) • Finsupp.single (F (Fin.last (r + 2))) (1 : ℤ)) ρ = 0 := by
      rw [hw_last, zero_smul, map_zero, Finsupp.zero_apply]
    rw [hlast_zero, add_zero, Finset.sum_eq_single i] at happ
    · rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
        ← hρ_face, OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_last,
        zsmul_eq_mul, Int.cast_id] at happ
      rcases neg_one_pow_eq_or ℤ (r + 1) with h1 | h1 <;> rw [h1] at happ <;> linarith
    · intro k _ hki
      rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
        OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ (F k.castSucc) ρ ?_,
        smul_zero]
      intro hsub
      have hk_in := hsub (by
        rw [hρ_val, Finset.mem_erase, Finset.mem_erase]
        exact ⟨(Fin.castSucc_injective (r + 2)).ne hki, (Fin.castSucc_lt_last k).ne,
          Finset.mem_univ _⟩)
      dsimp only [F] at hk_in
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hk_in
      exact Finset.notMem_erase k.castSucc Finset.univ hk_in
    · simp
  have hw_eq_zero : w = 0 := by
    ext σ; obtain ⟨j, rfl⟩ := standardSuccSimplexBoundaryFacet_surjective (r + 1) σ
    induction j using Fin.lastCases with
    | last => exact hw_last
    | cast i => exact hw_cast i
  exact sub_eq_zero.mp hw_eq_zero

private theorem map_eq_smul_standardSuccSimplexBoundaryFundamentalChain
    {V : Type*} [LinearOrder V] {n : ℕ} (hn : 1 ≤ n) {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) (L : V → Fin (n + 2)) :
    OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      ((-1 : ℤ) ^ (n + 1) * (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c)
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1)))) •
      AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  apply eq_smul_standardSuccSimplexBoundaryFundamentalChain hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
  have hKclosed : K.IsClosedWeakPseudomanifold (r + 1) :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  have hc_bdry := ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega)
    hKclosed).mp hc).2
  rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry ⊢
  have hcomm := LinearMap.congr_fun
    (OrderedSimplicialChain.boundary_comp_map (R := ℤ) (stellarColoringMap hK L) r) c
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hc_bdry, map_zero]

/-! ### Facet stellar subdivision on `Fin m` -/

/-- Stellar subdivision of `K : AbstractSimplicialComplex (Fin m)` at an $n$-cell `u` (`1 ≤ n`),
realized on `Fin (m + 1)` by embedding old vertices via `Fin.castSucc` and inserting the fresh
stellar apex at `Fin.last m`. -/
def facetSubdivide {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) : AbstractSimplicialComplex (Fin (m + 1)) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin (m + 1))
    (PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
      (u.1.1.image Fin.castSucc) (Fin.last m))
    (fun v ↦ by
      change ({v} : Finset (Fin (m + 1))) ∈
        PreAbstractSimplicialComplex.stellarSubdivision
          (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
          (u.1.1.image Fin.castSucc) (Fin.last m)
      induction v using Fin.lastCases with
      | last =>
        rw [PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff]
        exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u.1.1, u.1.2, rfl⟩
      | cast x =>
        have hnot : Fin.last m ∉ ({x.castSucc} : Finset (Fin (m + 1))) := by
          rw [Finset.mem_singleton]
          exact (Fin.castSucc_lt_last x).ne'
        rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hnot]
        refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{x}, K.singleton_mem x, by simp⟩,
          fun hsub ↦ ?_⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), u.2,
          Finset.card_singleton] at hcard
        omega)

/-- Definitional equation for the face set of `facetSubdivide`. -/
theorem facetSubdivide_def {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) :
    (facetSubdivide hn K u).faces =
      (PreAbstractSimplicialComplex.stellarSubdivision
        (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
        (u.1.1.image Fin.castSucc) (Fin.last m)).faces := by
  rfl

/-- The underlying precomplex of `facetSubdivide hn K u` is the stellar subdivision of
`K.toPreAbstractSimplicialComplex.map Fin.castSucc` at `u.1.1.image Fin.castSucc` with fresh
vertex `Fin.last m`. -/
@[simp]
theorem facetSubdivide_toPreAbstractSimplicialComplex {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u : K.RealizationCell n) :
    (facetSubdivide hn K u).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.stellarSubdivision
        (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
        (u.1.1.image Fin.castSucc) (Fin.last m) := by
  rfl

private theorem singleton_last_notMem_map_castSucc {m : ℕ}
    (K : PreAbstractSimplicialComplex (Fin m)) :
    ({Fin.last m} : Finset (Fin (m + 1))) ∉ K.map Fin.castSucc := by
  intro hmem
  obtain ⟨σ, -, hσ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
  have hl : Fin.last m ∈ σ.image Fin.castSucc := hσ.symm ▸ Finset.mem_singleton_self (Fin.last m)
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hl
  exact (Fin.castSucc_lt_last x).ne hx

/-- Stellarly subdividing an $n$-cell of a combinatorial $n$-sphere (`1 ≤ n`) produces a
combinatorial $n$-sphere on `Fin (m + 1)`. -/
theorem isCombinatorialSphere_facetSubdivide {m n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    (u : K.RealizationCell n) :
    (facetSubdivide hn K u).toPreAbstractSimplicialComplex.IsCombinatorialSphere n := by
  rw [facetSubdivide_toPreAbstractSimplicialComplex]
  exact ((PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff
    (Fin.castSucc_injective m)).mpr hK).stellarSubdivision
    (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u.1.1, u.1.2, rfl⟩)
    (singleton_last_notMem_map_castSucc K.toPreAbstractSimplicialComplex)

/-- Every $n$-cell `t ≠ u` of `K` embeds via `Fin.castSucc` as an $n$-cell of
`facetSubdivide hn K u`. -/
def facetSubdivideOldCell {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u t : K.RealizationCell n) (ht : t ≠ u) : (facetSubdivide hn K u).RealizationCell n :=
  ⟨⟨t.1.1.image Fin.castSucc, by
      have hnot : Fin.last m ∉ t.1.1.image Fin.castSucc := fun h ↦ by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
        exact (Fin.castSucc_lt_last x).ne hx
      rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        facetSubdivide_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hnot]
      refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t.1.1, t.1.2, rfl⟩, fun hsub ↦ ht ?_⟩
      have hsub' : u.1.1 ⊆ t.1.1 :=
        (Finset.image_subset_image_iff (Fin.castSucc_injective m)).mp hsub
      exact AbstractSimplicialComplex.RealizationCell.ext
        (Finset.eq_of_subset_of_card_le hsub' (by rw [t.2, u.2])).symm⟩,
    by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), t.2]⟩

/-- Definitional equation for the vertex set of `facetSubdivideOldCell`. -/
@[simp, grind =]
theorem facetSubdivideOldCell_val {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u t : K.RealizationCell n) (ht : t ≠ u) :
    (facetSubdivideOldCell hn K u t ht).1.1 = t.1.1.image Fin.castSucc := by
  rfl

/-- Increasing vertex enumeration of `facetSubdivideOldCell`. -/
theorem vertexEmbedding_facetSubdivideOldCell {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u t : K.RealizationCell n) (ht : t ≠ u) :
    ⇑(facetSubdivideOldCell hn K u t ht).vertexEmbedding = Fin.castSucc ∘ t.vertexEmbedding :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun i ↦ by
      rw [facetSubdivideOldCell_val]
      exact Finset.mem_image_of_mem Fin.castSucc (t.vertexEmbedding_mem i))
    (Fin.strictMono_castSucc.comp t.strictMono_vertexEmbedding)

/-- The $i$-th new $n$-cell of `facetSubdivide hn K u`, obtained from `u` by replacing its $i$-th
ordered vertex `u.vertexEmbedding i` with the new top vertex `Fin.last m`. -/
def facetSubdivideNewCell {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) (i : Fin (n + 1)) : (facetSubdivide hn K u).RealizationCell n :=
  let ρ := (u.1.1.erase (u.vertexEmbedding i)).image Fin.castSucc
  have hnot : Fin.last m ∉ ρ := fun h ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
    exact (Fin.castSucc_lt_last x).ne hx
  have hcard_ρ : ρ.card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m),
      Finset.card_erase_of_mem (u.vertexEmbedding_mem i), u.2]
    omega
  ⟨⟨insert (Fin.last m) ρ, by
      rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        facetSubdivide_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hnot]
      refine ⟨fun hsub ↦ ?_, ?_⟩
      · have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), u.2, hcard_ρ] at hc
        omega
      · rw [← Finset.image_union, Finset.erase_union_of_mem (u.vertexEmbedding_mem i),
          Finset.union_self]
        exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u.1.1, u.1.2, rfl⟩⟩,
    by rw [Finset.card_insert_of_notMem hnot, hcard_ρ]⟩

/-- Definitional equation for the vertex set of `facetSubdivideNewCell`. -/
@[simp, grind =]
theorem facetSubdivideNewCell_val {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) (i : Fin (n + 1)) :
    (facetSubdivideNewCell hn K u i).1.1 =
      insert (Fin.last m) ((u.1.1.erase (u.vertexEmbedding i)).image Fin.castSucc) := by
  rfl

/-- Increasing vertex enumeration of `facetSubdivideNewCell`: the remaining $n$ vertices of `u`
precede the new top vertex `Fin.last m`. -/
theorem vertexEmbedding_facetSubdivideNewCell {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u : K.RealizationCell n) (i : Fin (n + 1)) :
    ⇑(facetSubdivideNewCell hn K u i).vertexEmbedding =
      Fin.lastCases (Fin.last m) (Fin.castSucc ∘ u.vertexEmbedding ∘ i.succAbove) :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun k ↦ by
      rw [facetSubdivideNewCell_val]
      induction k using Fin.lastCases with
      | last => simp
      | cast k =>
        rw [Fin.lastCases_castSucc, Finset.mem_insert]
        exact Or.inr <| Finset.mem_image_of_mem Fin.castSucc <| Finset.mem_erase.mpr
          ⟨fun h ↦ i.succAbove_ne k (u.vertexEmbedding.injective h),
            u.vertexEmbedding_mem (i.succAbove k)⟩)
    (fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_last]
          exact Fin.castSucc_lt_last _
        | cast b =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact Fin.strictMono_castSucc (u.strictMono_vertexEmbedding
            (Fin.strictMono_succAbove i (Fin.castSucc_lt_castSucc_iff.mp hab))))

/-- The $n + 1$ subfacets `facetSubdivideNewCell hn K u i` are pairwise distinct. -/
theorem facetSubdivideNewCell_injective {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u : K.RealizationCell n) :
    Function.Injective (facetSubdivideNewCell hn K u) := by
  intro i₁ i₂ h
  have hval := congrArg (fun σ ↦ σ.1.1.erase (Fin.last m)) h
  have hnot : ∀ j : Fin (n + 1),
      Fin.last m ∉ (u.1.1.erase (u.vertexEmbedding j)).image Fin.castSucc := fun _ hm ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    exact (Fin.castSucc_lt_last x).ne hx
  simp only [facetSubdivideNewCell_val, Finset.erase_insert (hnot _)] at hval
  have herase : u.1.1.erase (u.vertexEmbedding i₁) = u.1.1.erase (u.vertexEmbedding i₂) :=
    (Finset.image_inj (Fin.castSucc_injective m)).mp hval
  exact u.vertexEmbedding.injective
    ((Finset.erase_inj u.1.1 (u.vertexEmbedding_mem i₁)).mp herase)

private theorem oldCell_injective {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) {t₁ t₂ : K.RealizationCell n} (ht₁ : t₁ ≠ u) (ht₂ : t₂ ≠ u)
    (h : facetSubdivideOldCell hn K u t₁ ht₁ = facetSubdivideOldCell hn K u t₂ ht₂) :
    t₁ = t₂ := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  exact (Finset.image_inj (Fin.castSucc_injective m)).mp (congrArg (fun σ ↦ σ.1.1) h)

private theorem oldCell_ne_newCell {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u t : K.RealizationCell n) (ht : t ≠ u) (i : Fin (n + 1)) :
    facetSubdivideOldCell hn K u t ht ≠ facetSubdivideNewCell hn K u i := by
  intro h
  have hmem : Fin.last m ∈ (facetSubdivideOldCell hn K u t ht).1.1 := by
    rw [h, facetSubdivideNewCell_val]
    exact Finset.mem_insert_self _ _
  rw [facetSubdivideOldCell_val] at hmem
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
  exact (Fin.castSucc_lt_last x).ne hx

private theorem realizationCell_facetSubdivide_cases {m n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex (Fin m)} (hK : K.toPreAbstractSimplicialComplex.IsPure n)
    (u : K.RealizationCell n) (τ : (facetSubdivide hn K u).RealizationCell n) :
    (∃ (t : K.RealizationCell n) (ht : t ≠ u), τ = facetSubdivideOldCell hn K u t ht) ∨
      ∃ i : Fin (n + 1), τ = facetSubdivideNewCell hn K u i := by
  have hτ : τ.1.1 ∈ PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
      (u.1.1.image Fin.castSucc) (Fin.last m) := τ.1.2
  rcases PreAbstractSimplicialComplex.mem_stellarSubdivision_iff.mp hτ with
      ⟨_, hmap, hnotsub⟩ | ⟨hmem, _, hunion⟩
  · left
    obtain ⟨t₀, ht₀K, ht₀_eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmap
    have ht₀_card : t₀.card = n + 1 := by
      have hc := congrArg Finset.card ht₀_eq
      rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective m), τ.2] at hc
    let t : K.RealizationCell n := ⟨⟨t₀, ht₀K⟩, ht₀_card⟩
    exact ⟨t, fun heq ↦ hnotsub (by rw [← ht₀_eq, ← heq]),
      AbstractSimplicialComplex.RealizationCell.ext ht₀_eq.symm⟩
  · right
    obtain ⟨η, hηK, hη_eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hunion
    have hu_η : u.1.1 = η := Finset.eq_of_subset_of_card_le
      ((Finset.image_subset_image_iff (Fin.castSucc_injective m)).mp
        (hη_eq ▸ Finset.subset_union_right))
      (by rw [u.2]; exact hK.card_le hηK)
    have herase_sub : τ.1.1.erase (Fin.last m) ⊆ u.1.1.image Fin.castSucc := by
      rw [hu_η, hη_eq]; exact Finset.subset_union_left
    have herase_card : (τ.1.1.erase (Fin.last m)).card = n := by
      rw [Finset.card_erase_of_mem hmem, τ.2]; omega
    have hsdiff_card : ((u.1.1.image Fin.castSucc) \ (τ.1.1.erase (Fin.last m))).card = 1 := by
      rw [Finset.card_sdiff_of_subset herase_sub,
        Finset.card_image_of_injective _ (Fin.castSucc_injective m), u.2, herase_card]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff_card
    obtain ⟨hy_mem, hy_not⟩ := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
    have herase_eq : τ.1.1.erase (Fin.last m) = (u.1.1.image Fin.castSucc).erase y :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.mpr ⟨fun e ↦ hy_not (e ▸ hz), herase_sub hz⟩)
        (by rw [Finset.card_erase_of_mem hy_mem,
          Finset.card_image_of_injective _ (Fin.castSucc_injective m), u.2, herase_card]; omega)
    rw [← u.image_vertexEmbedding, Finset.image_image] at hy_mem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy_mem
    refine ⟨i, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
    rw [facetSubdivideNewCell_val, ← Finset.insert_erase hmem, herase_eq,
      Finset.image_erase (Fin.castSucc_injective m)]
    rfl

/-- The subdivided ordered $n$-chain on `facetSubdivide hn K u` induced by an $n$-chain `c` on `K`:
unchanged $n$-cells `t ≠ u` retain coefficient `c t`, while the $i$-th subfacet of `u` receives
coefficient `(-1) ^ (n - i) * c u`. -/
noncomputable def facetSubdivideChain {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u : K.RealizationCell n)
    (c : OrderedSimplicialChain K ℤ n) : OrderedSimplicialChain (facetSubdivide hn K u) ℤ n :=
  (∑ t ∈ (c.support.erase u).attach, c t.1 • Finsupp.single
      (facetSubdivideOldCell hn K u t.1 (Finset.ne_of_mem_erase t.2)) 1) +
    ∑ i : Fin (n + 1),
      ((-1 : ℤ) ^ (n - (i : ℕ)) * c u) • Finsupp.single (facetSubdivideNewCell hn K u i) 1

/-- Definitional equation for `facetSubdivideChain`. -/
theorem facetSubdivideChain_def {m n : ℕ} (hn : 1 ≤ n) (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) (c : OrderedSimplicialChain K ℤ n) :
    facetSubdivideChain hn K u c =
      (∑ t ∈ (c.support.erase u).attach,
          c t.1 • Finsupp.single
            (facetSubdivideOldCell hn K u t.1 (Finset.ne_of_mem_erase t.2)) 1) +
        ∑ i : Fin (n + 1),
          ((-1 : ℤ) ^ (n - (i : ℕ)) * c u) • Finsupp.single (facetSubdivideNewCell hn K u i) 1 :=
  by rfl

/-- Coefficient of `facetSubdivideChain` on an unchanged $n$-cell `t ≠ u`. -/
@[simp, grind =]
theorem facetSubdivideChain_apply_old {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u t : K.RealizationCell n) (ht : t ≠ u)
    (c : OrderedSimplicialChain K ℤ n) :
    facetSubdivideChain hn K u c (facetSubdivideOldCell hn K u t ht) = c t := by
  rw [facetSubdivideChain_def, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hnew : (∑ i : Fin (n + 1), (((-1 : ℤ) ^ (n - (i : ℕ)) * c u) •
      Finsupp.single (facetSubdivideNewCell hn K u i) (1 : ℤ))
      (facetSubdivideOldCell hn K u t ht)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [(oldCell_ne_newCell hn K u t ht i).symm]
  rw [hnew, add_zero]
  by_cases hmem : t ∈ c.support
  · have hte : t ∈ c.support.erase u := Finset.mem_erase.mpr ⟨ht, hmem⟩
    rw [Finset.sum_eq_single ⟨t, hte⟩ (fun s _ hst ↦ by
        have hne : facetSubdivideOldCell hn K u s.1 (Finset.ne_of_mem_erase s.2) ≠
            facetSubdivideOldCell hn K u t ht :=
          fun heq ↦ hst (Subtype.ext (oldCell_injective hn K u _ _ heq))
        simp [hne])
      (fun hnot ↦ (hnot (Finset.mem_attach _ ⟨t, hte⟩)).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun s _ ↦ by
      have hst : s.1 ≠ t := fun heq ↦ hmem (heq ▸ Finset.mem_of_mem_erase s.2)
      have hne : facetSubdivideOldCell hn K u s.1 (Finset.ne_of_mem_erase s.2) ≠
          facetSubdivideOldCell hn K u t ht := fun heq ↦ hst (oldCell_injective hn K u _ _ heq)
      simp [hne])]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Coefficient of `facetSubdivideChain` on the $i$-th new subfacet of `u`. -/
@[simp, grind =]
theorem facetSubdivideChain_apply_new {m n : ℕ} (hn : 1 ≤ n)
    (K : AbstractSimplicialComplex (Fin m)) (u : K.RealizationCell n) (i : Fin (n + 1))
    (c : OrderedSimplicialChain K ℤ n) :
    facetSubdivideChain hn K u c (facetSubdivideNewCell hn K u i) =
      (-1 : ℤ) ^ (n - (i : ℕ)) * c u := by
  rw [facetSubdivideChain_def, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hold : (∑ t ∈ (c.support.erase u).attach, (c t.1 • Finsupp.single
      (facetSubdivideOldCell hn K u t.1 (Finset.ne_of_mem_erase t.2)) (1 : ℤ))
      (facetSubdivideNewCell hn K u i)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [oldCell_ne_newCell hn K u t.1 _ i]
  rw [hold, zero_add, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [(facetSubdivideNewCell_injective hn K u).ne hji]) (by simp)]
  simp

private def facetConeAux {m n : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (u : K.RealizationCell n) : AbstractSimplicialComplex (Fin (m + 1)) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Fin (m + 1))
    ((K.toPreAbstractSimplicialComplex.map Fin.castSucc) ⊔
      PreAbstractSimplicialComplex.simplex (insert (Fin.last m) (u.1.1.image Fin.castSucc)))
    (fun v ↦ by
      induction v using Fin.lastCases with
      | last =>
        exact Or.inr <| PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.singleton_nonempty _,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
      | cast x =>
        exact Or.inl <| PreAbstractSimplicialComplex.mem_map_iff.mpr
          ⟨{x}, K.singleton_mem x, by simp⟩)

private theorem facetSubdivide_le_facetConeAux {m n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex (Fin m)} (hK : K.toPreAbstractSimplicialComplex.IsPure n)
    (u : K.RealizationCell n) :
    (facetSubdivide hn K u).toPreAbstractSimplicialComplex ≤
      (facetConeAux K u).toPreAbstractSimplicialComplex := by
  intro τ hτ
  have hτ' : τ ∈ PreAbstractSimplicialComplex.stellarSubdivision
      (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
      (u.1.1.image Fin.castSucc) (Fin.last m) := hτ
  rcases PreAbstractSimplicialComplex.mem_stellarSubdivision_iff.mp hτ' with
      ⟨-, hmap, -⟩ | ⟨hmem, -, hunion⟩
  · exact Or.inl hmap
  · right
    obtain ⟨η, hηK, hη_eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hunion
    have hu_eq : u.1.1 = η := Finset.eq_of_subset_of_card_le
      ((Finset.image_subset_image_iff (Fin.castSucc_injective m)).mp
        (hη_eq ▸ Finset.subset_union_right))
      (by rw [u.2]; exact hK.card_le hηK)
    refine PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨Fin.last m, hmem⟩, ?_⟩
    rw [← Finset.insert_erase hmem]
    refine Finset.insert_subset_insert _ ?_
    rw [hu_eq, hη_eq]; exact Finset.subset_union_left

private theorem map_inclusion_injective {ι : Type*} [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι}
    (hle : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (k : ℕ) :
    Function.Injective (OrderedSimplicialChain.map ℤ
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hle) k) := by
  intro x y hxy; ext σ
  let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
  have hmono : ∀ τ : K.RealizationCell k, StrictMonoOn f (↑τ.1.1 : Set ι) := fun _ _ _ _ _ hlt ↦ by
    simpa only [f, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
  have happ : ∀ z : OrderedSimplicialChain K ℤ k,
      OrderedSimplicialChain.map ℤ f k z (σ.map f (hmono σ).injOn) = z σ := fun z ↦ by
    have hz_sum : (∑ τ ∈ insert σ z.support, z τ • Finsupp.single τ (1 : ℤ)) = z := by
      ext ρ; rw [Finsupp.finsetSum_apply]
      by_cases hρ : ρ ∈ insert σ z.support
      · rw [Finset.sum_eq_single ρ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h hρ).elim)]; simp
      · rw [Finset.sum_eq_zero fun τ hτ ↦ by
          have hne : τ ≠ ρ := fun e ↦ hρ (e ▸ hτ); simp [hne]]
        exact (Finsupp.notMem_support_iff.mp fun hm ↦ hρ (Finset.mem_insert_of_mem hm)).symm
    conv_lhs => rw [← hz_sum]
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
    · rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ σ (hmono σ),
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro τ _ hτσ
      rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ τ (hmono τ),
        Finsupp.smul_apply]
      have hne : τ.map f (hmono τ).injOn ≠ σ.map f (hmono σ).injOn := fun heq ↦ hτσ <|
        AbstractSimplicialComplex.RealizationCell.ext (by
          simpa [f] using congrArg (fun c ↦ c.1.1) heq)
      simp [hne]
    · simp
  rw [← happ x, ← happ y, hxy]

/-- If `K` is a combinatorial $n$-sphere (`1 ≤ n`) and `c` is a fundamental $n$-chain of `K`, then
`facetSubdivideChain hn K u c` is a fundamental $n$-chain of `facetSubdivide hn K u`. -/
theorem isFundamentalChain_facetSubdivideChain {m n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    (u : K.RealizationCell n) {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) :
    (facetSubdivide hn K u).IsFundamentalChain n (facetSubdivideChain hn K u c) := by
  have hK' := isCombinatorialSphere_facetSubdivide hn hK u
  have hpure := isPure_of_isCombinatorialSphere hK
  have hKclosed : K.IsClosedWeakPseudomanifold n :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  have hK'closed : (facetSubdivide hn K u).IsClosedWeakPseudomanifold n :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK'.isClosedWeakPseudomanifold
  obtain ⟨hc_coeff, hc_bdry⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn hKclosed).mp hc
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn hK'closed]
  refine ⟨fun τ ↦ ?_, ?_⟩
  · rcases realizationCell_facetSubdivide_cases hn hpure u τ with ⟨t, ht, rfl⟩ | ⟨i, rfl⟩
    · rw [facetSubdivideChain_apply_old]; exact hc_coeff t
    · rw [facetSubdivideChain_apply_new]
      rcases neg_one_pow_eq_or ℤ (n - (i : ℕ)) with h1 | h1 <;>
        rcases hc_coeff u with hu1 | hu1 <;> rw [h1, hu1] <;> simp
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
    rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry ⊢
    let M := facetConeAux K u
    have hle := facetSubdivide_le_facetConeAux hn hpure u
    let ιSub := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
    let ιOld : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        M.toPreAbstractSimplicialComplex :=
      ⟨Fin.castSucc, fun _ hσ ↦ Or.inl (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_, hσ, rfl⟩)⟩
    have hmonoOld : ∀ t : K.RealizationCell (r + 1), StrictMonoOn ιOld (↑t.1.1 : Set (Fin m)) :=
      fun _ _ _ _ _ hlt ↦ Fin.strictMono_castSucc hlt
    have hmonoSub : ∀ τ : (facetSubdivide hn K u).RealizationCell (r + 1),
        StrictMonoOn ιSub (↑τ.1.1 : Set (Fin (m + 1))) := fun _ _ _ _ _ hlt ↦ by
      simpa only [ιSub, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
    let uM : M.RealizationCell (r + 1) := u.map ιOld (hmonoOld u).injOn
    have huM_val : uM.1.1 = u.1.1.image Fin.castSucc := by simp [uM, ιOld]; rfl
    have hltM : ∀ w ∈ uM.1.1, w < Fin.last m := fun w hw ↦ by
      rw [huM_val] at hw; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw; exact Fin.castSucc_lt_last x
    have hmemM : insert (Fin.last m) uM.1.1 ∈ M := by
      change insert (Fin.last m) uM.1.1 ∈ (K.toPreAbstractSimplicialComplex.map Fin.castSucc) ⊔
        PreAbstractSimplicialComplex.simplex (insert (Fin.last m) (u.1.1.image Fin.castSucc))
      rw [huM_val]
      exact Or.inr (PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩)
    let Ucell : M.RealizationCell (r + 2) := uM.cone (Fin.last m) hltM hmemM
    have hface_cast : ∀ i : Fin (r + 2), Ucell.face i.castSucc =
        (facetSubdivideNewCell hn K u i).map ιSub (hmonoSub _).injOn := fun i ↦ by
      apply AbstractSimplicialComplex.RealizationCell.ext
      have hemb : Ucell.vertexEmbedding i.castSucc = (u.vertexEmbedding i).castSucc := by
        rw [congrFun (AbstractSimplicialComplex.RealizationCell.vertexEmbedding_cone uM
            (Fin.last m) hltM hmemM) i.castSucc, Fin.lastCases_castSucc,
          congrFun (AbstractSimplicialComplex.RealizationCell.vertexEmbedding_map u ιOld
            (hmonoOld u)) i]
        rfl
      have hsub_val : ((facetSubdivideNewCell hn K u i).map ιSub (hmonoSub _).injOn).1.1 =
          (facetSubdivideNewCell hn K u i).1.1 := by simp [ιSub]
      rw [AbstractSimplicialComplex.RealizationCell.face_val, hemb,
        AbstractSimplicialComplex.RealizationCell.cone_val, huM_val, hsub_val,
        facetSubdivideNewCell_val, Finset.erase_insert_of_ne (Fin.castSucc_lt_last _).ne',
        Finset.image_erase (Fin.castSucc_injective m)]
    have hmap_eq : OrderedSimplicialChain.map ℤ ιSub (r + 1) (facetSubdivideChain hn K u c) =
        OrderedSimplicialChain.map ℤ ιOld (r + 1) c + OrderedSimplicialChain.boundary ℤ (r + 1)
          (((-1 : ℤ) ^ (r + 1) * c u) • Finsupp.single Ucell 1) := by
      have hold_eq : OrderedSimplicialChain.map ℤ ιSub (r + 1)
          (∑ t ∈ (c.support.erase u).attach, c t.1 • Finsupp.single
            (facetSubdivideOldCell hn K u t.1 (Finset.ne_of_mem_erase t.2)) 1) =
          OrderedSimplicialChain.map ℤ ιOld (r + 1)
            (∑ t ∈ (c.support.erase u).attach, c t.1 • Finsupp.single t.1 1) := by
        simp only [map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t.1 • ·) ?_
        rw [OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (hmonoSub _),
          OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (hmonoOld _)]
        congr 1; apply AbstractSimplicialComplex.RealizationCell.ext; simp [ιSub, ιOld]; rfl
      have hU_bdry : OrderedSimplicialChain.boundary ℤ (r + 1)
          (((-1 : ℤ) ^ (r + 1) * c u) • Finsupp.single Ucell 1) =
          (∑ i : Fin (r + 2), ((-1 : ℤ) ^ (r + 1 - (i : ℕ)) * c u) •
            Finsupp.single ((facetSubdivideNewCell hn K u i).map ιSub (hmonoSub _).injOn) 1) -
          c u • Finsupp.single uM 1 := by
        rw [map_zsmul, OrderedSimplicialChain.boundary_single, Finset.smul_sum,
          Fin.sum_univ_castSucc]
        have hlast_term : ((-1 : ℤ) ^ (r + 1) * c u) • (-1 : ℤ) ^ (Fin.last (r + 2) : ℕ) •
            Finsupp.single (Ucell.face (Fin.last (r + 2))) (1 : ℤ) =
            -(c u • Finsupp.single uM 1) := by
          rw [AbstractSimplicialComplex.RealizationCell.face_cone_last, Fin.val_last, smul_smul]
          have hpow : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (r + 2) = -1 := by
            rw [← pow_add, show r + 1 + (r + 2) = 2 * (r + 1) + 1 by omega, pow_succ,
              pow_mul, neg_one_sq, one_pow, one_mul]
          have hsign : ((-1 : ℤ) ^ (r + 1) * c u) * (-1 : ℤ) ^ (r + 2) = -c u := by
            linear_combination c u * hpow
          rw [hsign, neg_smul]
        rw [hlast_term, ← sub_eq_add_neg]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_castSucc, hface_cast i, smul_smul]; congr 1
        have hi : (i : ℕ) ≤ r + 1 := Nat.lt_succ_iff.mp i.2
        have hpow : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (i : ℕ) = (-1 : ℤ) ^ (r + 1 - (i : ℕ)) := by
          conv_lhs => rw [show r + 1 = (r + 1 - (i : ℕ)) + (i : ℕ) by omega]
          rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        linear_combination c u * hpow
      have hmap_c := congrArg (OrderedSimplicialChain.map ℤ ιOld (r + 1))
        (chain_eq_sum_erase_add_single c u)
      rw [map_add, map_zsmul,
        OrderedSimplicialChain.map_single_of_strictMonoOn _ u (hmonoOld u)] at hmap_c
      rw [facetSubdivideChain_def, map_add, hold_eq, hU_bdry, hmap_c]
      simp only [map_sum, map_zsmul]
      have hnew_eq : (∑ i : Fin (r + 2), ((-1 : ℤ) ^ (r + 1 - (i : ℕ)) * c u) •
          OrderedSimplicialChain.map ℤ ιSub (r + 1)
            (Finsupp.single (facetSubdivideNewCell hn K u i) 1)) =
          ∑ i : Fin (r + 2), ((-1 : ℤ) ^ (r + 1 - (i : ℕ)) * c u) •
            Finsupp.single ((facetSubdivideNewCell hn K u i).map ιSub (hmonoSub _).injOn) 1 :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·)
          (OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (hmonoSub _) 1)
      rw [hnew_eq]; abel
    apply map_inclusion_injective hle r; rw [map_zero]
    have hcommSub := LinearMap.congr_fun
      (OrderedSimplicialChain.boundary_comp_map (R := ℤ) ιSub r) (facetSubdivideChain hn K u c)
    have hcommOld := LinearMap.congr_fun
      (OrderedSimplicialChain.boundary_comp_map (R := ℤ) ιOld r) c
    have hbb := LinearMap.congr_fun (OrderedSimplicialChain.boundary_boundary (K := M) ℤ r)
      (((-1 : ℤ) ^ (r + 1) * c u) • Finsupp.single Ucell 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcommSub hcommOld hbb
    rw [← hcommSub, hmap_eq, map_add, hcommOld, hc_bdry, map_zero, hbb, add_zero]

private theorem cycleIcc_last_castSucc {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    Fin.cycleIcc i (Fin.last n) k.castSucc = i.succAbove k := by
  rcases lt_or_ge k.castSucc i with hlt | hge
  · rw [Fin.cycleIcc_of_lt hlt, Fin.succAbove_of_castSucc_lt _ _ hlt]
  · rw [Fin.cycleIcc_of_ge_of_lt hge (Fin.castSucc_lt_last k),
      Fin.succAbove_of_le_castSucc _ _ hge, Fin.coeSucc_eq_succ]

private theorem lastCases_comp_succAbove_eq_update_comp_cycleIcc {α : Type*} {n : ℕ}
    (g : Fin (n + 1) → α) (i : Fin (n + 1)) (a : α) :
    Fin.lastCases a (g ∘ i.succAbove) =
      Function.update g i a ∘ Fin.cycleIcc i (Fin.last n) := by
  funext k; induction k using Fin.lastCases with
  | last => simp [Fin.cycleIcc_of_last (Fin.le_last i)]
  | cast k =>
    simp only [Fin.lastCases_castSucc, Function.comp_apply, cycleIcc_last_castSucc]
    rw [Function.update_of_ne (i.succAbove_ne k)]

/-- **Chain pushforward change formula** under facet stellar subdivision: extending a coloring
`L : Fin m → Fin (n + 2)` along `Fin.castSucc` to `L' : Fin (m + 1) → Fin (n + 2)` replaces the
term of `u` by the sum of `n + 1` updated tuples substituting `L' (Fin.last m)` into each slot of
`L ∘ u.vertexEmbedding`. -/
theorem map_facetSubdivideChain {m n : ℕ} (hn : 1 ≤ n)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    (u : K.RealizationCell n) (c : OrderedSimplicialChain K ℤ n)
    {L : Fin m → Fin (n + 2)} {L' : Fin (m + 1) → Fin (n + 2)}
    (hL' : ∀ x : Fin m, L' x.castSucc = L x) :
    OrderedSimplicialChain.map ℤ
        (stellarColoringMap (isCombinatorialSphere_facetSubdivide hn hK u) L') n
        (facetSubdivideChain hn K u c) =
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c -
        c u • OrderedSimplicialChain.tupleChain ℤ (L ∘ u.vertexEmbedding) +
        ∑ i : Fin (n + 1), c u • OrderedSimplicialChain.tupleChain ℤ
          (Function.update (L ∘ u.vertexEmbedding) i (L' (Fin.last m))) := by
  have hold_map : OrderedSimplicialChain.map ℤ
      (stellarColoringMap (isCombinatorialSphere_facetSubdivide hn hK u) L') n
      (∑ t ∈ (c.support.erase u).attach, c t.1 • Finsupp.single
        (facetSubdivideOldCell hn K u t.1 (Finset.ne_of_mem_erase t.2)) 1) =
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c -
        c u • OrderedSimplicialChain.tupleChain ℤ (L ∘ u.vertexEmbedding) := by
    have hmap_c := congrArg (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n)
      (chain_eq_sum_erase_add_single c u)
    rw [map_add, map_zsmul, OrderedSimplicialChain.map_single, one_smul,
      coe_stellarColoringMap] at hmap_c
    rw [hmap_c, add_sub_cancel_right]
    simp only [map_sum, map_zsmul, OrderedSimplicialChain.map_single, one_smul,
      coe_stellarColoringMap]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t.1 • ·) ?_
    congr 1; rw [vertexEmbedding_facetSubdivideOldCell]; funext k; exact hL' (t.1.vertexEmbedding k)
  rw [facetSubdivideChain_def, map_add, hold_map]; congr 1
  simp only [map_sum, map_zsmul, OrderedSimplicialChain.map_single, one_smul,
    coe_stellarColoringMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htuple : L' ∘ (facetSubdivideNewCell hn K u i).vertexEmbedding =
      Function.update (L ∘ u.vertexEmbedding) i (L' (Fin.last m)) ∘
        Fin.cycleIcc i (Fin.last n) := by
    rw [vertexEmbedding_facetSubdivideNewCell, ← lastCases_comp_succAbove_eq_update_comp_cycleIcc]
    funext k; induction k using Fin.lastCases with
    | last => simp
    | cast k => simp only [Function.comp_apply, Fin.lastCases_castSucc]; exact hL' _
  rw [htuple, OrderedSimplicialChain.tupleChain_comp_perm,
    Fin.sign_cycleIcc_of_le (Fin.le_last i), Fin.val_last, Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_smul]
  congr 1
  have hpow : (-1 : ℤ) ^ (n - (i : ℕ)) * (-1 : ℤ) ^ (n - (i : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination c u * hpow

/-! ### Multi-subdivision of positive preimages, Step i, and Step ii -/

private def finSnoc {α : Type*} {m : ℕ} (g : Fin m → α) (a : α) (i : Fin (m + 1)) : α :=
  Fin.lastCases a g i

@[simp]
private theorem finSnoc_last {α : Type*} {m : ℕ} (g : Fin m → α) (a : α) :
    finSnoc g a (Fin.last m) = a := Fin.lastCases_last

@[simp]
private theorem finSnoc_castSucc {α : Type*} {m : ℕ} (g : Fin m → α) (a : α) (x : Fin m) :
    finSnoc g a x.castSucc = g x := Fin.lastCases_castSucc x

private theorem isCombinatorialSphere_standardSuccSimplexBoundary (n : ℕ) :
    (AbstractSimplicialComplex.standardSuccSimplexBoundary n
      ).toPreAbstractSimplicialComplex.IsCombinatorialSphere n := by
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (by simp)

private theorem isPosLastFacetPreimage_standardSuccSimplexBoundary (n : ℕ) :
    IsPosLastFacetPreimage
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) id
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))) :=
  ⟨by simp, by
    rw [Function.id_comp, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
      standardSuccSimplexBoundaryFundamentalChain_apply, Fin.val_last]⟩

private theorem tupleChain_apply_lastFacet_eq_zero_of_exists_last {n : ℕ}
    {g : Fin (n + 1) → Fin (n + 2)} (hg : ∃ k : Fin (n + 1), g k = Fin.last (n + 1)) :
    OrderedSimplicialChain.tupleChain
      (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ g
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))) = 0 := by
  by_cases hinj : Function.Injective g
  · by_cases hmem : Finset.univ.image g ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary n
    · obtain ⟨σ, π, rfl⟩ :=
        AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
      obtain ⟨k, hk⟩ := hg
      have hne : σ ≠
          AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1)) := by
        intro heq
        have hlast_mem : Fin.last (n + 1) ∈ σ.1.1 := hk ▸ σ.vertexEmbedding_mem (π k)
        rw [heq, AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hlast_mem
        exact Finset.notMem_erase _ _ hlast_mem
      rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hmem, Finsupp.zero_apply]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply]

private theorem exists_subdivide_posLastFacetPreimage {m n : ℕ} (hn : 1 ≤ n) (d : ℤ)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n)
    {u : K.RealizationCell n} (hu : IsPosLastFacetPreimage c L u)
    {l : ℕ} (hl : l ≤ n + 1) {M : ℕ} (hM : M = m + 1 + l) :
    ∃ (K' : AbstractSimplicialComplex (Fin M))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c' : OrderedSimplicialChain K' ℤ n) (L' : Fin M → Fin (n + 2)),
      K'.IsFundamentalChain n c' ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') n c' =
        (d - 1 + (l : ℤ)) •
          AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n ∧
      (1 ≤ l → ∃ u' : K'.RealizationCell n, IsPosLastFacetPreimage c' L' u') := by
  subst hM
  let F_last := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))
  let c₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n
  have hsq_n1 : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let K₁ := facetSubdivide hn K u
  have hK₁ := isCombinatorialSphere_facetSubdivide hn hK u
  let c₁ := facetSubdivideChain hn K u c
  have hc₁ := isFundamentalChain_facetSubdivideChain hn hK u hc
  let L₁ : Fin (m + 1) → Fin (n + 2) := finSnoc L (Fin.last (n + 1))
  have hdeg₁ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₁ L₁) n c₁ = (d - 1) • c₀ := by
    rw [map_eq_smul_standardSuccSimplexBoundaryFundamentalChain hn hK₁ hc₁ L₁]; congr 1
    have hchg := congrArg (fun x ↦ x F_last)
      (map_facetSubdivideChain hn hK u c (L := L) (L' := L₁) (finSnoc_castSucc L _))
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply] at hchg
    have hL₁_last : L₁ (Fin.last m) = Fin.last (n + 1) := finSnoc_last L _
    rw [hdeg, hu.2, hL₁_last] at hchg
    have hsum_zero : (∑ i : Fin (n + 1), (c u • OrderedSimplicialChain.tupleChain ℤ
        (Function.update (L ∘ u.vertexEmbedding) i (Fin.last (n + 1)))) F_last) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Finsupp.smul_apply, tupleChain_apply_lastFacet_eq_zero_of_exists_last ⟨i, by simp⟩,
          smul_zero]
    rw [hsum_zero, add_zero, Finsupp.smul_apply, Finsupp.smul_apply,
      standardSuccSimplexBoundaryFundamentalChain_apply, Fin.val_last,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one] at hchg
    rw [hchg]; linear_combination (d - 1) * hsq_n1
  suffices hind : ∀ j : ℕ, j ≤ n + 1 →
      ∃ (Kj : AbstractSimplicialComplex (Fin (m + 1 + j)))
        (hKj : Kj.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
        (cj : OrderedSimplicialChain Kj ℤ n) (Lj : Fin (m + 1 + j) → Fin (n + 2))
        (bj : {i : Fin (n + 1) // j ≤ (i : ℕ)} → Kj.RealizationCell n),
        Kj.IsFundamentalChain n cj ∧
        OrderedSimplicialChain.map ℤ (stellarColoringMap hKj Lj) n cj = (d - 1 + (j : ℤ)) • c₀ ∧
        Function.Injective bj ∧
        (∀ i : {i : Fin (n + 1) // j ≤ (i : ℕ)},
          cj (bj i) = (-1 : ℤ) ^ (n - (i.1 : ℕ)) * c u ∧
            Lj ∘ (bj i).vertexEmbedding =
              finSnoc ((L ∘ u.vertexEmbedding) ∘ i.1.succAbove) (Fin.last (n + 1))) ∧
        (1 ≤ j → ∃ u' : Kj.RealizationCell n, IsPosLastFacetPreimage cj Lj u') by
    obtain ⟨Kl, hKl, cl, Ll, _, hcl, hdegl, -, -, hul⟩ := hind l hl
    exact ⟨Kl, hKl, cl, Ll, hcl, hdegl, hul⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨K₁, hK₁, c₁, L₁, fun i ↦ facetSubdivideNewCell hn K u i.1, hc₁,
      by simpa using hdeg₁, fun _ _ h ↦ Subtype.ext (facetSubdivideNewCell_injective hn K u h),
      fun i ↦ ⟨facetSubdivideChain_apply_new hn K u i.1 c, ?_⟩, fun h0 ↦ absurd h0 (by omega)⟩
    rw [vertexEmbedding_facetSubdivideNewCell]; funext k
    induction k using Fin.lastCases <;> simp [L₁]
  | succ j ih =>
    intro hj
    obtain ⟨Kj, hKj, cj, Lj, bj, hcj, hdegj, hbj_inj, hbj_prop, -⟩ := ih (Nat.le_of_succ_le hj)
    let i₀ : Fin (n + 1) := ⟨j, hj⟩
    let b₀ := bj ⟨i₀, le_rfl⟩
    obtain ⟨hb₀_coeff, hb₀_emb⟩ := hbj_prop ⟨i₀, le_rfl⟩
    let col₀ := L (u.vertexEmbedding i₀)
    let Knext := facetSubdivide hn Kj b₀
    have hKnext := isCombinatorialSphere_facetSubdivide hn hKj b₀
    let cnext := facetSubdivideChain hn Kj b₀ cj
    have hcnext := isFundamentalChain_facetSubdivideChain hn hKj b₀ hcj
    let Lnext : Fin (m + 1 + j + 1) → Fin (n + 2) := finSnoc Lj col₀
    let unew := facetSubdivideNewCell hn Kj b₀ (Fin.last n)
    have hunew_emb : Lnext ∘ unew.vertexEmbedding =
        (L ∘ u.vertexEmbedding) ∘ Fin.cycleIcc i₀ (Fin.last n) := by
      have hupd : Function.update (L ∘ u.vertexEmbedding) i₀ col₀ = L ∘ u.vertexEmbedding :=
        Function.update_eq_self i₀ (L ∘ u.vertexEmbedding)
      rw [← hupd, ← lastCases_comp_succAbove_eq_update_comp_cycleIcc,
        vertexEmbedding_facetSubdivideNewCell]
      funext k; induction k using Fin.lastCases with
      | last => simp [Lnext]
      | cast k => simpa [Lnext, Fin.succAbove_last] using congrFun hb₀_emb k.castSucc
    have hunew_pos : IsPosLastFacetPreimage cnext Lnext unew := by
      refine ⟨?_, ?_⟩
      · have hπ : Finset.univ.image (Fin.cycleIcc i₀ (Fin.last n)) = Finset.univ :=
          Finset.eq_univ_of_forall fun x ↦ Finset.mem_image.mpr
            ⟨(Fin.cycleIcc i₀ (Fin.last n)).symm x, Finset.mem_univ _, Equiv.apply_symm_apply _ _⟩
        rw [← unew.image_vertexEmbedding, Finset.image_image, hunew_emb, ← Finset.image_image,
          hπ, ← Finset.image_image, u.image_vertexEmbedding, hu.1]
      · rw [facetSubdivideChain_apply_new, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
          hb₀_coeff, hunew_emb, OrderedSimplicialChain.tupleChain_comp_perm,
          Fin.sign_cycleIcc_of_le (Fin.le_last i₀), Fin.val_last, Units.smul_def,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_smul]
        have hpow : (-1 : ℤ) ^ (n - (i₀ : ℕ)) * (-1 : ℤ) ^ (n - (i₀ : ℕ)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hmul : ((-1 : ℤ) ^ (n - (i₀ : ℕ)) * c u) * (-1 : ℤ) ^ (n - (i₀ : ℕ)) = c u := by
          linear_combination c u * hpow
        rw [hmul]; exact hu.2
    have hdeg_next : OrderedSimplicialChain.map ℤ (stellarColoringMap hKnext Lnext) n cnext =
        (d - 1 + ((j + 1 : ℕ) : ℤ)) • c₀ := by
      rw [map_eq_smul_standardSuccSimplexBoundaryFundamentalChain hn hKnext hcnext Lnext]; congr 1
      have hchg := congrArg (fun x ↦ x F_last)
        (map_facetSubdivideChain hn hKj b₀ cj (L := Lj) (L' := Lnext) (finSnoc_castSucc Lj _))
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply] at hchg
      have hb₀_zero : OrderedSimplicialChain.tupleChain ℤ (Lj ∘ b₀.vertexEmbedding) F_last = 0 :=
        tupleChain_apply_lastFacet_eq_zero_of_exists_last
          ⟨Fin.last n, by rw [hb₀_emb, finSnoc_last]⟩
      have hsum_eval : (∑ r : Fin (n + 1), (cj b₀ • OrderedSimplicialChain.tupleChain ℤ
          (Function.update (Lj ∘ b₀.vertexEmbedding) r (Lnext (Fin.last _)))) F_last) =
          (-1 : ℤ) ^ (n + 1) := by
        rw [Finset.sum_eq_single (Fin.last n)]
        · have hupd_eq : Function.update (Lj ∘ b₀.vertexEmbedding) (Fin.last n)
              (Lnext (Fin.last _)) = Lnext ∘ unew.vertexEmbedding := by
            have hLnext_last : Lnext (Fin.last (m + 1 + j)) = col₀ := finSnoc_last Lj col₀
            rw [hb₀_emb, hLnext_last, hunew_emb]
            funext k; induction k using Fin.lastCases with
            | last => simp [col₀, Fin.cycleIcc_of_last (Fin.le_last i₀)]
            | cast k =>
              rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne, finSnoc_castSucc]
              simp only [Function.comp_apply, cycleIcc_last_castSucc]
          have hc_eq : cj b₀ = cnext unew := by
            rw [facetSubdivideChain_apply_new, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
          rw [hupd_eq, hc_eq, hunew_pos.2, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro r _ hr
          rw [Finsupp.smul_apply, tupleChain_apply_lastFacet_eq_zero_of_exists_last
            ⟨Fin.last n, by rw [Function.update_of_ne hr.symm, hb₀_emb, finSnoc_last]⟩, smul_zero]
        · simp
      rw [hdegj, Finsupp.smul_apply, Finsupp.smul_apply, hb₀_zero, smul_zero, sub_zero,
        hsum_eval, standardSuccSimplexBoundaryFundamentalChain_apply, Fin.val_last,
        smul_eq_mul] at hchg
      rw [hchg]; push_cast; linear_combination (d - 1 + (j : ℤ) + 1) * hsq_n1
    let bnext : {i : Fin (n + 1) // j + 1 ≤ (i : ℕ)} → Knext.RealizationCell n := fun i ↦
      facetSubdivideOldCell hn Kj b₀ (bj ⟨i.1, Nat.le_of_succ_le i.2⟩)
        (fun heq ↦ absurd i.2 (by
          have hval : (i.1 : ℕ) = j := congrArg (fun s ↦ (s.1 : ℕ)) (hbj_inj heq); omega))
    refine ⟨Knext, hKnext, cnext, Lnext, bnext, hcnext, hdeg_next, ?_, ?_,
      fun _ ↦ ⟨unew, hunew_pos⟩⟩
    · intro i₁ i₂ h
      have h2 := hbj_inj (oldCell_injective hn Kj b₀ _ _ h)
      exact Subtype.ext (congrArg (fun s : {i : Fin (n + 1) // j ≤ (i : ℕ)} ↦ s.1) h2)
    · intro i
      refine ⟨(facetSubdivideChain_apply_old hn Kj b₀ _ _ cj).trans
        (hbj_prop ⟨i.1, Nat.le_of_succ_le i.2⟩).1, ?_⟩
      rw [vertexEmbedding_facetSubdivideOldCell]
      have hcomp : Lnext ∘ Fin.castSucc = Lj := funext fun x ↦ finSnoc_castSucc Lj col₀ x
      rw [← Function.comp_assoc, hcomp]; exact (hbj_prop ⟨i.1, Nat.le_of_succ_le i.2⟩).2

/-- **Step i spherical construction**: for every dimension $n \ge 1$ and $l \le n + 1$, there
exists a combinatorial $n$-sphere on `n + 3 + l` vertices with a fundamental $n$-chain `c` and
coloring `L` pushing `c` forward to `l • standardSuccSimplexBoundaryFundamentalChain n`, together
with a positively oriented preimage cell of the last facet whenever $1 \le l$. -/
theorem exists_combinatorialSphere_step_one {n l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n + 1) :
    ∃ (K : AbstractSimplicialComplex (Fin (n + 3 + l)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c : OrderedSimplicialChain K ℤ n) (L : Fin (n + 3 + l) → Fin (n + 2)),
      K.IsFundamentalChain n c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
        (l : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n ∧
      (1 ≤ l → ∃ u : K.RealizationCell n, IsPosLastFacetPreimage c L u) := by
  have hK₀ := isCombinatorialSphere_standardSuccSimplexBoundary n
  have hc₀ :=
    (AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain n).1
  have hid : stellarColoringMap hK₀ id = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun v ↦ (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
  have hdeg₀ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₀ id) n
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) =
      (1 : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
    rw [hid, OrderedSimplicialChain.map_id, LinearMap.id_apply, one_smul]
  obtain ⟨K', hK', c', L', hc', hdeg', hu'⟩ :=
    exists_subdivide_posLastFacetPreimage hn 1 hK₀ hc₀ hdeg₀
      (isPosLastFacetPreimage_standardSuccSimplexBoundary n) hl (M := n + 3 + l) (by omega)
  rw [sub_self, zero_add] at hdeg'
  exact ⟨K', hK', c', L', hc', hdeg', hu'⟩

/-- **Step ii degree-boosting operation**: given a combinatorial $n$-sphere (`1 ≤ n`) on `Fin m`
with pushforward chain `d • standardSuccSimplexBoundaryFundamentalChain n` and a positively
oriented preimage cell `u` of the last facet, subdividing `u` and its $n + 1$ subfacets yields a
combinatorial $n$-sphere on `Fin (m + (n + 2))` of degree `d + n` retaining a positively oriented
preimage cell of the last facet. -/
theorem exists_combinatorialSphere_step_two {n m : ℕ} (hn : 1 ≤ n) (d : ℤ)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n)
    {u : K.RealizationCell n} (hu : IsPosLastFacetPreimage c L u) :
    ∃ (K' : AbstractSimplicialComplex (Fin (m + (n + 2))))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c' : OrderedSimplicialChain K' ℤ n) (L' : Fin (m + (n + 2)) → Fin (n + 2))
      (u' : K'.RealizationCell n),
      K'.IsFundamentalChain n c' ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') n c' =
        (d + (n : ℤ)) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n ∧
      IsPosLastFacetPreimage c' L' u' := by
  obtain ⟨K', hK', c', L', hc', hdeg', hu'⟩ :=
    exists_subdivide_posLastFacetPreimage hn d hK hc hdeg hu (le_refl (n + 1))
      (M := m + (n + 2)) (by omega)
  obtain ⟨u', hu'pos⟩ := hu' (by omega)
  have hd_eq : d - 1 + ((n + 1 : ℕ) : ℤ) = d + (n : ℤ) := by push_cast; ring
  rw [hd_eq] at hdeg'
  exact ⟨K', hK', c', L', u', hc', hdeg', hu'pos⟩

/-- **$k$-fold iterated Step ii degree-boosting operation**: adds `k * (n + 2)` vertices and
increases the degree by `k * n` while preserving a positively oriented preimage cell of the last
facet. -/
theorem exists_combinatorialSphere_step_two_iter {n m : ℕ} (hn : 1 ≤ n) (d : ℤ)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c)
    {L : Fin m → Fin (n + 2)}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n)
    {u : K.RealizationCell n} (hu : IsPosLastFacetPreimage c L u) (k : ℕ) :
    ∃ (K' : AbstractSimplicialComplex (Fin (m + k * (n + 2))))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c' : OrderedSimplicialChain K' ℤ n) (L' : Fin (m + k * (n + 2)) → Fin (n + 2))
      (u' : K'.RealizationCell n),
      K'.IsFundamentalChain n c' ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') n c' =
        (d + (k : ℤ) * (n : ℤ)) •
          AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n ∧
      IsPosLastFacetPreimage c' L' u' := by
  suffices hgen : ∀ M : ℕ, M = m + k * (n + 2) →
      ∃ (K' : AbstractSimplicialComplex (Fin M))
        (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
        (c' : OrderedSimplicialChain K' ℤ n) (L' : Fin M → Fin (n + 2))
        (u' : K'.RealizationCell n),
        K'.IsFundamentalChain n c' ∧
        OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') n c' =
          (d + (k : ℤ) * (n : ℤ)) •
            AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n ∧
        IsPosLastFacetPreimage c' L' u' from hgen _ rfl
  induction k with
  | zero =>
    intro M hM; simp only [Nat.zero_mul, add_zero] at hM; subst hM
    exact ⟨K, hK, c, L, u, hc, by simpa using hdeg, hu⟩
  | succ k ih =>
    intro M hM
    obtain ⟨Kk, hKk, ck, Lk, uk, hck, hdegk, huk⟩ := ih _ rfl
    obtain ⟨K', hK', c', L', u', hc', hdeg', hu'⟩ :=
      exists_combinatorialSphere_step_two hn (d + (k : ℤ) * (n : ℤ)) hKk hck hdegk huk
    have hM' : M = m + k * (n + 2) + (n + 2) := by rw [hM]; ring
    subst hM'
    have hD : d + (k : ℤ) * (n : ℤ) + (n : ℤ) = d + ((k + 1 : ℕ) : ℤ) * (n : ℤ) := by
      push_cast; ring
    rw [hD] at hdeg'
    exact ⟨K', hK', c', L', u', hc', hdeg', hu'⟩

/-! ### Kleetope all-facet subdivision -/

private theorem castSucc_succAbove_castSucc {n : ℕ} (k : Fin (n + 1)) (m : Fin n) :
    k.castSucc.succAbove m.castSucc = (k.succAbove m).castSucc := by
  rcases lt_or_ge m.castSucc k with hlt | hge
  · have hlt' : m.castSucc.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
  · have hge' : k.castSucc ≤ m.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hge
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge',
      Fin.succ_castSucc]

/-- **Kleetope all-facet subdivision**: for every dimension $n \ge 1$, subdividing all $n + 2$
facets of the oppositely oriented boundary of the $(n + 1)$-simplex with fresh vertices colored by
their opposite vertices yields a combinatorial $n$-sphere on `2 * n + 4` vertices with degree
`n + 1`. -/
theorem exists_combinatorialSphere_kleetope {n : ℕ} (hn : 1 ≤ n) :
    ∃ (K : AbstractSimplicialComplex (Fin (2 * n + 4)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
      (c : OrderedSimplicialChain K ℤ n) (L : Fin (2 * n + 4) → Fin (n + 2)),
      K.IsFundamentalChain n c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
        ((n + 1 : ℕ) : ℤ) •
          AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  let F := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n
  let F_last := F (Fin.last (n + 1))
  let c₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n
  have hsq_n1 : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hK₀ := isCombinatorialSphere_standardSuccSimplexBoundary n
  obtain ⟨hc₀_fund, hc₀_bdry⟩ :=
    AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain n
  have hneg_c₀ : (AbstractSimplicialComplex.standardSuccSimplexBoundary n).IsFundamentalChain n
      (-c₀) := by
    rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_standardSuccSimplexBoundary n)]
    refine ⟨fun σ ↦ ?_, by rw [map_neg, hc₀_bdry, neg_zero]⟩
    rcases (AbstractSimplicialComplex.isFundamentalChain_def _ _ _ |>.mp hc₀_fund).1 σ with
      h1 | h1 <;> simp [c₀, h1]
  suffices hind : ∀ j : ℕ, j ≤ n + 2 →
      ∃ (Kj : AbstractSimplicialComplex (Fin (n + 2 + j)))
        (hKj : Kj.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
        (cj : OrderedSimplicialChain Kj ℤ n) (Lj : Fin (n + 2 + j) → Fin (n + 2))
        (fj : {i : Fin (n + 2) // j ≤ (i : ℕ)} → Kj.RealizationCell n),
        Kj.IsFundamentalChain n cj ∧
        OrderedSimplicialChain.map ℤ (stellarColoringMap hKj Lj) n cj = (-1 + (j : ℤ)) • c₀ ∧
        Function.Injective fj ∧
        (∀ i : {i : Fin (n + 2) // j ≤ (i : ℕ)},
          cj (fj i) = -((-1 : ℤ) ^ (i.1 : ℕ)) ∧ Lj ∘ (fj i).vertexEmbedding = i.1.succAbove) by
    obtain ⟨K', hK', c', L', _, hc', hdeg', -, -⟩ := hind (n + 2) (le_refl _)
    have hM : n + 2 + (n + 2) = 2 * n + 4 := by omega
    have hD : (-1 : ℤ) + ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hD] at hdeg'
    exact hM ▸ ⟨K', hK', c', L', hc', hdeg'⟩
  intro j
  induction j with
  | zero =>
    intro _
    have hid : stellarColoringMap hK₀ id = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
      DFunLike.ext _ _ fun v ↦ (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
    have hdeg₀ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₀ id) n (-c₀) =
        (-1 : ℤ) • c₀ := by
      rw [hid, OrderedSimplicialChain.map_id, LinearMap.id_apply, neg_one_smul]
    refine ⟨AbstractSimplicialComplex.standardSuccSimplexBoundary n, hK₀, -c₀, id,
      fun i ↦ F i.1, hneg_c₀, by simpa using hdeg₀,
      fun _ _ h ↦ Subtype.ext (standardSuccSimplexBoundaryFacet_injective n h), fun i ↦
      ⟨by simp [c₀, F, standardSuccSimplexBoundaryFundamentalChain_apply], ?_⟩⟩
    rw [Function.id_comp]; exact vertexEmbedding_standardSuccSimplexBoundaryFacet n i.1
  | succ j ih =>
    intro hj
    obtain ⟨Kj, hKj, cj, Lj, fj, hcj, hdegj, hfj_inj, hfj_prop⟩ := ih (Nat.le_of_succ_le hj)
    let j₀ : Fin (n + 2) := ⟨j, hj⟩
    let f₀ := fj ⟨j₀, le_rfl⟩
    have hf₀_coeff : cj f₀ = -((-1 : ℤ) ^ (j₀ : ℕ)) := (hfj_prop ⟨j₀, le_rfl⟩).1
    have hf₀_emb : Lj ∘ f₀.vertexEmbedding = j₀.succAbove := (hfj_prop ⟨j₀, le_rfl⟩).2
    let Knext := facetSubdivide hn Kj f₀
    have hKnext := isCombinatorialSphere_facetSubdivide hn hKj f₀
    let cnext := facetSubdivideChain hn Kj f₀ cj
    have hcnext := isFundamentalChain_facetSubdivideChain hn hKj f₀ hcj
    let Lnext : Fin (n + 2 + j + 1) → Fin (n + 2) := finSnoc Lj j₀
    have hdeg_next : OrderedSimplicialChain.map ℤ (stellarColoringMap hKnext Lnext) n cnext =
        (-1 + ((j + 1 : ℕ) : ℤ)) • c₀ := by
      rw [map_eq_smul_standardSuccSimplexBoundaryFundamentalChain hn hKnext hcnext Lnext]; congr 1
      have hchg := congrArg (fun x ↦ x F_last)
        (map_facetSubdivideChain hn hKj f₀ cj (L := Lj) (L' := Lnext) (finSnoc_castSucc Lj _))
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply] at hchg
      have hdelta :
          -(cj f₀ • OrderedSimplicialChain.tupleChain ℤ (Lj ∘ f₀.vertexEmbedding)) F_last +
            (∑ r : Fin (n + 1), (cj f₀ • OrderedSimplicialChain.tupleChain ℤ
              (Function.update (Lj ∘ f₀.vertexEmbedding) r (Lnext (Fin.last _)))) F_last) =
          (-1 : ℤ) ^ (n + 1) := by
        have hLnext_last : Lnext (Fin.last (n + 2 + j)) = j₀ := finSnoc_last Lj j₀
        rw [hLnext_last]
        revert hf₀_coeff hf₀_emb
        generalize (j₀ : Fin (n + 2)) = x
        intro hf₀_coeff hf₀_emb
        induction x using Fin.lastCases with
        | last =>
          have hsum_zero : (∑ r : Fin (n + 1), (cj f₀ • OrderedSimplicialChain.tupleChain ℤ
              (Function.update (Lj ∘ f₀.vertexEmbedding) r (Fin.last (n + 1)))) F_last) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [Finsupp.smul_apply,
                tupleChain_apply_lastFacet_eq_zero_of_exists_last ⟨r, by simp⟩, smul_zero]
          have hf₀_flast : Lj ∘ f₀.vertexEmbedding = F_last.vertexEmbedding := by
            rw [hf₀_emb]
            exact (vertexEmbedding_standardSuccSimplexBoundaryFacet n (Fin.last (n + 1))).symm
          rw [hsum_zero, add_zero, hf₀_flast, OrderedSimplicialChain.tupleChain_vertexEmbedding,
            Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, hf₀_coeff,
            Fin.val_last, neg_neg]
        | cast k =>
          have hf₀_zero :
              OrderedSimplicialChain.tupleChain ℤ (Lj ∘ f₀.vertexEmbedding) F_last = 0 :=
            tupleChain_apply_lastFacet_eq_zero_of_exists_last ⟨Fin.last n, by
              rw [hf₀_emb, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr
                (Fin.le_last k)), Fin.succ_last]⟩
          rw [Finsupp.smul_apply, hf₀_zero, smul_zero, neg_zero, zero_add,
            Finset.sum_eq_single (Fin.last n)]
          · have hupd_perm : Function.update (Lj ∘ f₀.vertexEmbedding) (Fin.last n) k.castSucc =
                F_last.vertexEmbedding ∘ Fin.cycleIcc k (Fin.last n) := by
              rw [hf₀_emb, vertexEmbedding_standardSuccSimplexBoundaryFacet]
              funext r; induction r using Fin.lastCases with
              | last => simp [Fin.cycleIcc_of_last (Fin.le_last k)]
              | cast m =>
                rw [Function.update_of_ne (Fin.castSucc_lt_last m).ne, Function.comp_apply,
                  cycleIcc_last_castSucc, Fin.succAbove_last, castSucc_succAbove_castSucc]
            rw [hupd_perm, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
              Fin.sign_cycleIcc_of_le (Fin.le_last k), Fin.val_last, Units.smul_def,
              Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_smul,
              Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, hf₀_coeff,
              Fin.val_castSucc]
            have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
            have hpow : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (n - (k : ℕ)) = (-1 : ℤ) ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hk]
            calc
              -((-1 : ℤ) ^ (k : ℕ)) * (-1 : ℤ) ^ (n - (k : ℕ)) =
                  -((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (n - (k : ℕ))) := by ring
              _ = -((-1 : ℤ) ^ n) := by rw [hpow]
              _ = (-1 : ℤ) ^ (n + 1) := by rw [pow_succ]; ring
          · intro r _ hr
            rw [Finsupp.smul_apply, tupleChain_apply_lastFacet_eq_zero_of_exists_last
              ⟨Fin.last n, by
                rw [Function.update_of_ne hr.symm, hf₀_emb,
                  Fin.succAbove_of_le_castSucc _ _
                    (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k)), Fin.succ_last]⟩,
              smul_zero]
          · simp
      rw [hdegj, Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply,
        Fin.val_last, smul_eq_mul] at hchg
      have hchg' :
          (OrderedSimplicialChain.map ℤ (stellarColoringMap hKnext Lnext) n cnext) F_last =
            ((-1 + (j : ℤ)) + 1) * (-1 : ℤ) ^ (n + 1) := by linear_combination hchg + hdelta
      rw [hchg']; push_cast; linear_combination (-1 + (j : ℤ) + 1) * hsq_n1
    let fnext : {i : Fin (n + 2) // j + 1 ≤ (i : ℕ)} → Knext.RealizationCell n := fun i ↦
      facetSubdivideOldCell hn Kj f₀ (fj ⟨i.1, Nat.le_of_succ_le i.2⟩)
        (fun heq ↦ absurd i.2 (by
          have hval : (i.1 : ℕ) = j := congrArg (fun s ↦ (s.1 : ℕ)) (hfj_inj heq); omega))
    refine ⟨Knext, hKnext, cnext, Lnext, fnext, hcnext, hdeg_next, ?_, ?_⟩
    · intro i₁ i₂ h
      have h2 := hfj_inj (oldCell_injective hn Kj f₀ _ _ h)
      exact Subtype.ext (congrArg (fun s : {i : Fin (n + 2) // j ≤ (i : ℕ)} ↦ s.1) h2)
    · intro i
      refine ⟨(facetSubdivideChain_apply_old hn Kj f₀ _ _ cj).trans
        (hfj_prop ⟨i.1, Nat.le_of_succ_le i.2⟩).1, ?_⟩
      rw [vertexEmbedding_facetSubdivideOldCell]
      have hcomp : Lnext ∘ Fin.castSucc = Lj := funext fun x ↦ finSnoc_castSucc Lj j₀ x
      rw [← Function.comp_assoc, hcomp]; exact (hfj_prop ⟨i.1, Nat.le_of_succ_le i.2⟩).2

end Papers.arxiv_2511_10870
