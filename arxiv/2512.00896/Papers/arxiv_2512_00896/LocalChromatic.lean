module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.CollatzWielandt
public import Papers.arxiv_2512_00896.Defs

/-!
# Local Chromatic Number and Local Vector Chromatic Number (`arXiv:2512.00896v1`)

Section 5 results for Jiang Zhou and Changjiang Bu, *Spectral characterizations of local structures
of graphs and hypergraphs* (`arXiv:2512.00896v1`), formalized on canonical `Mathlib` and
`PaperLib` graph, tensor, and theta-hierarchy carriers under standard Lean axioms:

- **Homomorphism monotonicity**: `vectorChromaticNumber_le_of_hom`.
- **Repaired Eq. (403) chain**: `cliqueNum_le_localVectorChromaticNumber` ($\omega(G) \le \phi(G)$),
  `localVectorChromaticNumber_le_one_add_max_chromaticNumber_of_not_cliqueFree_three` (repaired
  inequality $\phi(G) \le 1 + \max_u \chi(G_u)$ under `¬ G.CliqueFree 3`),
  `one_add_max_chromaticNumber_le_localChromaticNumber` ($1 + \max_u \chi(G_u) \le \psi(G)$),
  `localChromaticNumber_le_chromaticNumber` ($\psi(G) \le \chi(G)$), and `eq_403_repaired`.
- **Repaired Theorem 5.1**: `thm_5_1_repaired_phi`
  ($2 + \mu_f(G) / \rho_2(H) \le \phi(G)$) and `thm_5_1_repaired_psi`
  ($2 + \lceil \mu_f(G) / \rho_2(H) \rceil_+ \le \psi(G)$).

## Main declarations

- `Papers.arxiv_2512_00896.vectorChromaticNumber_le_of_hom`
- `Papers.arxiv_2512_00896.cliqueNum_le_localVectorChromaticNumber`
- `Papers.arxiv_2512_00896.one_add_max_chromaticNumber_le_localChromaticNumber`
- `Papers.arxiv_2512_00896.localChromaticNumber_le_chromaticNumber`
- `localVectorChromaticNumber_le_one_add_max_chromaticNumber_of_not_cliqueFree_three`
- `Papers.arxiv_2512_00896.eq_403_repaired`
- `Papers.arxiv_2512_00896.thm_5_1_repaired_phi`
- `Papers.arxiv_2512_00896.thm_5_1_repaired_psi`
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2512_00896

/-! ### Homomorphism monotonicity and repaired local chromatic chain -/

/-- Graph homomorphisms into a finite graph do not increase the vector chromatic number. -/
theorem vectorChromaticNumber_le_of_hom {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (φ : H →g G) :
    H.vectorChromaticNumber ≤ G.vectorChromaticNumber := by
  let _ := Fintype.ofFinite W
  obtain ⟨x, hx⟩ := G.exists_isVectorColoring_vectorChromaticNumber
  have hx' : H.IsVectorColoring G.vectorChromaticNumber (x ∘ φ) := by
    rw [SimpleGraph.isVectorColoring_iff] at hx ⊢
    exact ⟨fun v ↦ hx.1 (φ v), fun u v huv ↦ hx.2 (φ u) (φ v) (φ.map_adj huv)⟩
  exact SimpleGraph.vectorChromaticNumber_le_of_isVectorColoring
    G.two_le_vectorChromaticNumber hx'

/-- Any graph containing a triangle has nonempty `Finset.univ`. -/
theorem univ_nonempty_of_not_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (htri : ¬ G.CliqueFree 3) : (Finset.univ : Finset V).Nonempty :=
  ⟨SimpleGraph.topEmbeddingOfNotCliqueFree htri 0, Finset.mem_univ _⟩

/-- Clique number lower bound $\omega(G) \le \phi(G)$ for nonempty finite graphs. -/
theorem cliqueNum_le_localVectorChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : (G.cliqueNum : ℝ) ≤ localVectorChromaticNumber G := by
  classical
  by_cases hle2 : G.cliqueNum ≤ 2
  · have h2 : (G.cliqueNum : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith [three_le_localVectorChromaticNumber G]
  · have hge3 : 3 ≤ G.cliqueNum := by omega
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hs_pos : 0 < #s := by rw [hs.card_eq]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hs_pos
    let s' : Finset ↥(G.neighborSet u) := (s.erase u).subtype (· ∈ G.neighborSet u)
    have hs'_card : #s' = G.cliqueNum - 1 := by
      rw [← hs.card_eq, ← Finset.card_erase_of_mem hu]
      refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ?_
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvs : v ∈ s := (Finset.mem_erase.mp hv).2
      have huv : G.Adj u v := hs.isClique hu hvs hvu.symm
      exact ⟨⟨v, huv⟩, Finset.mem_subtype.mpr hv, rfl⟩
    have hs'_clq : (localInducedGraph G u).IsClique (s' : Set ↥(G.neighborSet u)) := by
      intro a ha b hb hab
      rw [localInducedGraph_adj]
      have ha' : a.1 ∈ s := Finset.mem_of_mem_erase (Finset.mem_subtype.mp (Finset.mem_coe.mp ha))
      have hb' : b.1 ∈ s := Finset.mem_of_mem_erase (Finset.mem_subtype.mp (Finset.mem_coe.mp hb))
      exact hs.isClique ha' hb' fun h ↦ hab (Subtype.ext h)
    have hle_clq : G.cliqueNum - 1 ≤ (localInducedGraph G u).cliqueNum :=
      hs'_card ▸ hs'_clq.card_le_cliqueNum
    have hs'_pos : 0 < #s' := by omega
    obtain ⟨w₀, _⟩ := Finset.card_pos.mp hs'_pos
    have _ : Nonempty ↥(G.neighborSet u) := ⟨w₀⟩
    have hchain : ((localInducedGraph G u).cliqueNum : ℝ) ≤
        (localInducedGraph G u).vectorChromaticNumber := by
      rw [← SimpleGraph.indepNum_compl]
      exact (SimpleGraph.indepNum_le_schrijverTheta (localInducedGraph G u)ᶜ).trans
        (SimpleGraph.schrijverTheta_compl_le_vectorChromaticNumber (localInducedGraph G u))
    have hsub_le : ((G.cliqueNum - 1 : ℕ) : ℝ) ≤
        (localInducedGraph G u).vectorChromaticNumber :=
      (Nat.cast_le.mpr hle_clq).trans hchain
    have hcast : (G.cliqueNum : ℝ) = 1 + ((G.cliqueNum - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ G.cliqueNum := by omega
      exact_mod_cast (Nat.add_sub_cancel' h1).symm
    rw [hcast]
    linarith [add_vectorChromaticNumber_le_localVectorChromaticNumber G u]

/-- Neighborhood chromatic lower bound $1 + \max_u \chi(G_u) \le \psi(G)$. -/
theorem one_add_max_chromaticNumber_le_localChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    1 + Finset.univ.sup' Finset.univ_nonempty
      (fun u : V ↦ (localInducedGraph G u).chromaticNumber.toNat) ≤ localChromaticNumber G := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring_localChromaticNumber G
  rw [hc]
  refine Nat.add_le_add_left (Finset.sup'_le _ _ fun u _ ↦ ?_) 1
  let S := (G.neighborFinset u).image c
  let e : ↥S ≃ Fin #S := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let cu : (localInducedGraph G u).Coloring (Fin #S) :=
    SimpleGraph.Coloring.mk
      (fun v ↦ e ⟨c v.1, Finset.mem_image_of_mem c
        ((SimpleGraph.mem_neighborFinset G u v.1).mpr v.2)⟩)
      fun {a b} hab h ↦ c.valid ((localInducedGraph_adj a b).mp hab)
        (congrArg Subtype.val (e.injective h))
  have hcol : (localInducedGraph G u).Colorable #S := ⟨cu⟩
  exact (ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le).trans
    (card_image_neighbor_le_localColorMax c u)

/-- Chromatic upper bound $\psi(G) \le \chi(G)$ for nonempty finite graphs. -/
theorem localChromaticNumber_le_chromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : localChromaticNumber G ≤ G.chromaticNumber.toNat := by
  classical
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 1 ≤ G.chromaticNumber.toNat := Fin.pos (c v₀)
  refine (localChromaticNumber_le_add_localColorMax c).trans ?_
  have hmax : localColorMax c ≤ G.chromaticNumber.toNat - 1 := by
    rw [localColorMax_def c]
    refine Finset.sup_le fun v _ ↦ ?_
    have hnot : c v ∉ (G.neighborFinset v).image c := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
      exact c.valid ((SimpleGraph.mem_neighborFinset G v u).mp hu) heq.symm
    have hsub : (G.neighborFinset v).image c ⊆ Finset.univ.erase (c v) := fun a ha ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ ha), Finset.mem_univ a⟩
    calc #((G.neighborFinset v).image c) ≤ #(Finset.univ.erase (c v)) :=
          Finset.card_le_card hsub
      _ = G.chromaticNumber.toNat - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Repaired upper bound $\phi(G) \le 1 + \max_u \chi(G_u)$ for graphs containing a triangle. -/
theorem localVectorChromaticNumber_le_one_add_max_chromaticNumber_of_not_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (htri : ¬ G.CliqueFree 3) :
    localVectorChromaticNumber G ≤
      1 + ((Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri) fun u : V ↦
        (localInducedGraph G u).chromaticNumber.toNat : ℕ) : ℝ) := by
  classical
  let φ := SimpleGraph.topEmbeddingOfNotCliqueFree htri
  have h01 : G.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr (by decide)
  have h02 : G.Adj (φ 0) (φ 2) := φ.map_rel_iff.mpr (by decide)
  have h12 : G.Adj (φ 1) (φ 2) := φ.map_rel_iff.mpr (by decide)
  have _ : Nonempty V := ⟨φ 0⟩
  obtain ⟨c⟩ := (localInducedGraph G (φ 0)).colorable_chromaticNumber_of_fintype
  have hcne : c ⟨φ 1, h01⟩ ≠ c ⟨φ 2, h02⟩ :=
    c.valid ((localInducedGraph_adj _ _).mpr h12)
  have h2 : 2 ≤ (localInducedGraph G (φ 0)).chromaticNumber.toNat := by
    by_contra! hlt
    have ha := (c ⟨φ 1, h01⟩).isLt
    have hb := (c ⟨φ 2, h02⟩).isLt
    exact hcne (Fin.ext (by omega))
  have h2_sup : 2 ≤ Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri)
      (fun u : V ↦ (localInducedGraph G u).chromaticNumber.toNat) :=
    h2.trans (Finset.le_sup' (fun u : V ↦ (localInducedGraph G u).chromaticNumber.toNat)
      (Finset.mem_univ (φ 0)))
  rw [localVectorChromaticNumber_eq_one_add_sup']
  refine add_le_add le_rfl (Finset.sup'_le _ _ fun u _ ↦ ?_)
  rcases isEmpty_or_nonempty ↥(G.neighborSet u) with hemp | hne
  · have hbot : localInducedGraph G u = ⊥ :=
      SimpleGraph.ext (funext fun x ↦ isEmptyElim x)
    rw [hbot, SimpleGraph.vectorChromaticNumber_bot]
    exact_mod_cast h2_sup
  · rw [SimpleGraph.vectorChromaticNumber_eq_max_schrijverTheta_compl]
    refine max_le (by exact_mod_cast h2_sup) ?_
    have h1 := SimpleGraph.schrijverTheta_le_lovaszTheta (localInducedGraph G u)ᶜ
    have h2' := SimpleGraph.lovaszTheta_compl_le_chromaticNumber (localInducedGraph G u)
    have h3 : ((localInducedGraph G u).chromaticNumber.toNat : ℝ) ≤
        ((Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri) fun v : V ↦
          (localInducedGraph G v).chromaticNumber.toNat : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup'
        (fun v : V ↦ (localInducedGraph G v).chromaticNumber.toNat) (Finset.mem_univ u)
    exact h1.trans (h2'.trans h3)

/-- Repaired local chromatic inequality chain
$\omega(G) \le \phi(G) \le 1 + \max_u \chi(G_u) \le \psi(G) \le \chi(G)$ for finite graphs
containing a triangle. -/
theorem eq_403_repaired {V : Type*} [Fintype V] (G : SimpleGraph V) (htri : ¬ G.CliqueFree 3) :
    (G.cliqueNum : ℝ) ≤ localVectorChromaticNumber G ∧
    localVectorChromaticNumber G ≤
      1 + ((Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri) fun u : V ↦
        (localInducedGraph G u).chromaticNumber.toNat : ℕ) : ℝ) ∧
    1 + Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri)
      (fun u : V ↦ (localInducedGraph G u).chromaticNumber.toNat) ≤ localChromaticNumber G ∧
    localChromaticNumber G ≤ G.chromaticNumber.toNat := by
  have _ : Nonempty V := ⟨SimpleGraph.topEmbeddingOfNotCliqueFree htri 0⟩
  exact ⟨cliqueNum_le_localVectorChromaticNumber G,
    localVectorChromaticNumber_le_one_add_max_chromaticNumber_of_not_cliqueFree_three G htri,
    one_add_max_chromaticNumber_le_localChromaticNumber G,
    localChromaticNumber_le_chromaticNumber G⟩

/-! ### Repaired Theorem 5.1: $2$-distance spectral lower bounds -/

private lemma contract_adjTensor_cliqueHypergraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (z : V → ℝ) (u : V) :
    ((cliqueHypergraph 2 H).toHypergraph.adjTensor 2).contract z u =
      ∑ j ∈ H.neighborFinset u, z j := by
  rw [Hypergraph.contract_adjTensor_apply (by omega : 1 ≤ 2)
    (cliqueHypergraph 2 H).isUniform_toHypergraph z u]
  refine (Finset.sum_bij (fun j _ ↦ ({u, j} : Finset V)) ?_ ?_ ?_ ?_).symm
  · intro j hj
    have hadj : H.Adj u j := (H.mem_neighborFinset u j).mp hj
    have hne : u ≠ j := H.ne_of_adj hadj
    rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      mem_cliqueHypergraph_edges_iff]
    refine ⟨⟨?_, Finset.card_pair hne⟩, Finset.mem_insert_self u {j}⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  · intro j₁ hj₁ j₂ hj₂ heq
    have hne1 : j₁ ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u j₁).mp hj₁)).symm
    have hne2 : j₂ ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u j₂).mp hj₂)).symm
    have h := congrArg (fun s : Finset V ↦ s.erase u) heq
    have hu1 : u ∉ ({j₁} : Finset V) := by simp [hne1.symm]
    have hu2 : u ∉ ({j₂} : Finset V) := by simp [hne2.symm]
    rw [Finset.erase_insert hu1, Finset.erase_insert hu2] at h
    exact Finset.singleton_injective h
  · intro s hs
    rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      mem_cliqueHypergraph_edges_iff] at hs
    have hcard : #(s.erase u) = 1 := by
      rw [Finset.card_erase_of_mem hs.2, hs.1.card_eq]
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard
    have hju : j ∈ s.erase u := by rw [hj_eq]; exact Finset.mem_singleton_self j
    have hne : j ≠ u := (Finset.mem_erase.mp hju).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hju).2
    refine ⟨j, (H.mem_neighborFinset u j).mpr (hs.1.isClique hs.2 hjs hne.symm), ?_⟩
    rw [← Finset.insert_erase hs.2, hj_eq]
  · intro j hj
    have hne : j ≠ u := (H.ne_of_adj ((H.mem_neighborFinset u j).mp hj)).symm
    symm
    refine Finset.prod_eq_single j (fun v hv hvj ↦ False.elim ?_)
      (fun hjnot ↦ False.elim ?_)
    · have hv' := (@Finset.mem_erase V (Classical.decEq V) _ _ _).mp hv
      rcases Finset.mem_insert.mp hv'.2 with rfl | hvj'
      · exact hv'.1 rfl
      · exact hvj (Finset.mem_singleton.mp hvj')
    · apply hjnot
      exact (@Finset.mem_erase V (Classical.decEq V) _ _ _).mpr
        ⟨hne, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩

/-- Repaired real lower bound $2 + \mu_f(G) / \rho_2(H) \le \phi(G)$ for a finite graph
containing a triangle and any $2$-distance representation `f`. -/
theorem thm_5_1_repaired_phi {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj] {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} (hf : IsTwoDistanceRep G f) :
    2 + muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius ≤ localVectorChromaticNumber G := by
  let H := cliqueEdgeSubgraph 3 G
  let φ := SimpleGraph.topEmbeddingOfNotCliqueFree htri
  have _ : Nonempty V := ⟨φ 0⟩
  have hclq3 : G.IsNClique 3 {φ 0, φ 1, φ 2} :=
    SimpleGraph.is3Clique_iff.mpr ⟨φ 0, φ 1, φ 2,
      φ.map_rel_iff.mpr (by decide), φ.map_rel_iff.mpr (by decide),
      φ.map_rel_iff.mpr (by decide), rfl⟩
  have hE_ne : (cliqueHypergraph 3 G).edges.Nonempty :=
    ⟨{φ 0, φ 1, φ 2}, mem_cliqueHypergraph_edges_iff.mpr hclq3⟩
  have hρ_pos : 0 < H.adjSpectralRadius := by
    let _ : DecidableRel (cliqueHypergraph 3 G).primalGraph.Adj :=
      Classical.decRel (cliqueHypergraph 3 G).primalGraph.Adj
    have hpos := primalGraph_adjSpectralRadius_pos_of_edges_nonempty
      (H := cliqueHypergraph 3 G) (by omega : 2 ≤ 3) hE_ne
    have hiso : (cliqueHypergraph 3 G).primalGraph ≃g H :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by
          intro a b
          simp [H, cliqueEdgeSubgraph_eq_primalGraph] }
    simpa [SimpleGraph.Iso.adjSpectralRadius_eq hiso] using hpos
  obtain ⟨x, hx_sph, hx_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg
      (by omega : 2 ≤ 3) (isNonneg_weightedThreeCliqueTensor hf)
  rw [Hypermatrix.mem_unitSphereNonneg] at hx_sph
  have hcoord : ∀ i : V,
      muF G f * x i ^ 2 ≤
        ((localInducedGraph G i).vectorChromaticNumber - 1) *
          ∑ j ∈ H.neighborFinset i, x j ^ 2 := fun i ↦ by
    have heig_i : (weightedThreeCliqueTensor G f).contract x i = muF G f * x i ^ 2 := by
      have hcon := congrFun hx_eig.2 i
      rw [← muF_def G f] at hcon
      simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using hcon
    let u : ↥(H.neighborSet i) → EuclideanSpace ℝ (Fin d) := fun v ↦ f v.1
    let y : ↥(H.neighborSet i) → ℝ := fun v ↦ x v.1
    have hcon := contract_weightedThreeCliqueTensor_eq_dotProduct_repGramMatrix hf x i
    dsimp only at hcon
    rw [← heig_i, hcon]
    rcases isEmpty_or_nonempty ↥(H.neighborSet i) with hemp | hne
    · have hdot0 : y ⬝ᵥ ((SimpleGraph.repGramMatrix u - 1) *ᵥ y) = 0 :=
        Fintype.sum_eq_zero _ fun v ↦ isEmptyElim v
      have hsum0 : ∑ j ∈ H.neighborFinset i, x j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact isEmptyElim (⟨j, (H.mem_neighborFinset i j).mp hj⟩ : ↥(H.neighborSet i))
      rw [hdot0, hsum0, mul_zero]
    · have hy_sq : y ⬝ᵥ y = ∑ j ∈ H.neighborFinset i, x j ^ 2 := by
        rw [dotProduct, ← Finset.sum_coe_sort (H.neighborFinset i)]
        refine Fintype.sum_equiv
          { toFun := fun v ↦ ⟨v.1, (H.mem_neighborFinset i v.1).mpr v.2⟩
            invFun := fun v ↦ ⟨v.1, (H.mem_neighborFinset i v.1).mp v.2⟩
            left_inv := fun v ↦ by ext; rfl
            right_inv := fun v ↦ by ext; rfl } _ _ fun v ↦ by simp [y, sq]
      have hy_nn : 0 ≤ y ⬝ᵥ y := by rw [hy_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have horth := isOrthonormalRep_localInducedGraph_cliqueEdgeSubgraph_three hf i
      have hlam_theta :
          (SimpleGraph.isSymm_repGramMatrix u).maxEigenvalue ≤
            (localInducedGraph H i)ᶜ.schrijverTheta :=
        SimpleGraph.maxEigenvalue_repGramMatrix_le_schrijverTheta (localInducedGraph H i)ᶜ
          (by simpa [compl_compl] using horth.1) horth.2
      have htheta_vec :
          (localInducedGraph H i)ᶜ.schrijverTheta ≤
            (localInducedGraph H i).vectorChromaticNumber :=
        SimpleGraph.schrijverTheta_compl_le_vectorChromaticNumber (localInducedGraph H i)
      let incl : localInducedGraph H i →g localInducedGraph G i :=
        { toFun := fun v ↦ ⟨v.1, cliqueEdgeSubgraph_le 3 G v.2⟩
          map_rel' := fun {a b} huv ↦ (localInducedGraph_adj _ _).mpr
            (cliqueEdgeSubgraph_le 3 G ((localInducedGraph_adj a b).mp huv)) }
      have hvec_mono :
          (localInducedGraph H i).vectorChromaticNumber ≤
            (localInducedGraph G i).vectorChromaticNumber :=
        vectorChromaticNumber_le_of_hom incl
      have hlam_le :
          (SimpleGraph.isSymm_repGramMatrix u).maxEigenvalue ≤
            (localInducedGraph G i).vectorChromaticNumber :=
        hlam_theta.trans (htheta_vec.trans hvec_mono)
      have hdot_le :=
        (SimpleGraph.isSymm_repGramMatrix u).dotProduct_mulVec_le_maxEigenvalue_mul y
      calc y ⬝ᵥ ((SimpleGraph.repGramMatrix u - 1) *ᵥ y)
          = y ⬝ᵥ (SimpleGraph.repGramMatrix u *ᵥ y) - y ⬝ᵥ y := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ ≤ (SimpleGraph.isSymm_repGramMatrix u).maxEigenvalue * (y ⬝ᵥ y) - y ⬝ᵥ y := by
            linarith
        _ = ((SimpleGraph.isSymm_repGramMatrix u).maxEigenvalue - 1) * (y ⬝ᵥ y) := by ring
        _ ≤ ((localInducedGraph G i).vectorChromaticNumber - 1) * (y ⬝ᵥ y) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hlam_le 1) hy_nn
        _ = ((localInducedGraph G i).vectorChromaticNumber - 1) *
              ∑ j ∈ H.neighborFinset i, x j ^ 2 := by rw [hy_sq]
  let A := (cliqueHypergraph 2 H).toHypergraph.adjTensor 2
  let z : V → ℝ := fun j ↦ x j ^ 2
  have hz_nn : z ∈ Hypermatrix.nonnegOrthant V := fun j ↦ sq_nonneg (x j)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hx0 : ∀ j : V, x j = 0 := fun j ↦ sq_eq_zero_iff.mp (congrFun hz0 j)
    have hsum0 : (∑ j : V, x j ^ 3) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx0 j]; norm_num
    linarith [hx_sph.2]
  obtain ⟨u, hzu_pos, hzu_le⟩ :=
    Hypermatrix.exists_contract_le_spectralRadius_mul_pow (by omega : 2 ≤ 2)
      (Hypergraph.isNonneg_adjTensor 2 (cliqueHypergraph 2 H).toHypergraph) hz_nn hz_ne
  have hArho : A.spectralRadius = H.adjSpectralRadius := by
    rw [show A = (cliqueHypergraph 2 H).toHypergraph.adjTensor 2 from rfl,
      ← Hypergraph.spectralRadius_def, ← cliqueSpectralRadius_def,
      cliqueSpectralRadius_two_eq_adjSpectralRadius]
  have hAcon : A.contract z u = ∑ j ∈ H.neighborFinset u, x j ^ 2 :=
    contract_adjTensor_cliqueHypergraph_two H z u
  have hnbr_le : ∑ j ∈ H.neighborFinset u, x j ^ 2 ≤ H.adjSpectralRadius * x u ^ 2 := by
    have hzu_le' : A.contract z u ≤ A.spectralRadius * z u := by
      rwa [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hzu_le
    rw [hArho, hAcon] at hzu_le'
    exact hzu_le'
  have hchi_nonneg : 0 ≤ (localInducedGraph G u).vectorChromaticNumber - 1 := by
    linarith [(localInducedGraph G u).two_le_vectorChromaticNumber]
  have hmul : muF G f * x u ^ 2 ≤
      ((localInducedGraph G u).vectorChromaticNumber - 1) * H.adjSpectralRadius * x u ^ 2 := by
    calc muF G f * x u ^ 2
        ≤ ((localInducedGraph G u).vectorChromaticNumber - 1) *
            ∑ j ∈ H.neighborFinset u, x j ^ 2 := hcoord u
      _ ≤ ((localInducedGraph G u).vectorChromaticNumber - 1) *
            (H.adjSpectralRadius * x u ^ 2) :=
          mul_le_mul_of_nonneg_left hnbr_le hchi_nonneg
      _ = ((localInducedGraph G u).vectorChromaticNumber - 1) *
            H.adjSpectralRadius * x u ^ 2 := by ring
  have hxu_pos : 0 < x u ^ 2 := hzu_pos
  have hmu_le : muF G f ≤
      ((localInducedGraph G u).vectorChromaticNumber - 1) * H.adjSpectralRadius :=
    le_of_mul_le_mul_right hmul hxu_pos
  have hdiv_le :
      muF G f / H.adjSpectralRadius ≤ (localInducedGraph G u).vectorChromaticNumber - 1 :=
    (div_le_iff₀ hρ_pos).mpr hmu_le
  linarith [add_vectorChromaticNumber_le_localVectorChromaticNumber G u]

/-- Repaired ceiling lower bound $2 + \lceil \mu_f(G) / \rho_2(H) \rceil_+ \le \psi(G)$ for a
finite graph containing a triangle and any $2$-distance representation `f`. -/
theorem thm_5_1_repaired_psi {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj] {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d)} (hf : IsTwoDistanceRep G f) :
    2 + Nat.ceil (muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius) ≤
      localChromaticNumber G := by
  have hphi := thm_5_1_repaired_phi G htri hf
  obtain ⟨_, h2, h3, _⟩ := eq_403_repaired G htri
  have h3' : ((1 + Finset.univ.sup' (univ_nonempty_of_not_cliqueFree_three htri)
      (fun u : V ↦ (localInducedGraph G u).chromaticNumber.toNat) : ℕ) : ℝ) ≤
      (localChromaticNumber G : ℝ) := by exact_mod_cast h3
  have hle_real : 2 + muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius ≤
      (localChromaticNumber G : ℝ) := by
    push_cast at h3'
    linarith
  have hdiv_nonneg : 0 ≤ muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius :=
    div_nonneg (muF_nonneg G f) (cliqueEdgeSubgraph 3 G).adjSpectralRadius_nonneg
  have h2_nat : 2 ≤ localChromaticNumber G := by
    exact_mod_cast show (2 : ℝ) ≤ (localChromaticNumber G : ℝ) by linarith
  have hceil : Nat.ceil (muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius) ≤
      localChromaticNumber G - 2 := by
    rw [Nat.ceil_le, Nat.cast_sub h2_nat]
    push_cast
    linarith
  omega

end Papers.arxiv_2512_00896
