module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.BelowGuaranteeAlgorithms
public import Papers.arxiv_2509_12347.GraphGuarantees
public import Papers.arxiv_2509_12347.GreedyPacking
public import Papers.arxiv_2509_12347.Hardness
public import Papers.arxiv_2509_12347.ModulatorAlgorithm
public import Papers.arxiv_2509_12347.ModulatorBitStream
public import Papers.arxiv_2509_12347.ModulatorEval
public import Papers.arxiv_2509_12347.ModulatorMatrixTime
public import Papers.arxiv_2509_12347.ModulatorPoly
public import Papers.arxiv_2509_12347.ModulatorTables
public import Papers.arxiv_2509_12347.ModulatorVerifier
public import Papers.arxiv_2509_12347.ModulatorVerifierTime
public import Papers.arxiv_2509_12347.Pfaffian
public import Papers.arxiv_2509_12347.PfaffianCircuit
public import Papers.arxiv_2509_12347.PfaffianClows
public import Papers.arxiv_2509_12347.PfaffianDP
public import Papers.arxiv_2509_12347.PfaffianSimple
public import Papers.arxiv_2509_12347.PolynomialIdentity
public import Papers.arxiv_2509_12347.SquarefreeRing
public import Papers.arxiv_2509_12347.SquarefreeRingStream
public import Papers.arxiv_2509_12347.SquarefreeRingTime

/-!
# Graph Coloring Below Guarantees via Co-Triangle Packing (`arXiv:2509.12347`)

Umbrella module for the complete Lean 4 formalization of Shyan Akmal and Tomohiro Koana,
*Graph Coloring Below Guarantees via Co-Triangle Packing* (`arXiv:2509.12347`), unconditionally
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Theorem 1 (`thm:dualcolor`)**: `thm_dualcolor`, `thm_dualcolor_ptm` — `(n - k)`-Coloring in
  one-sided `RP` randomized time `O*(2 ^ (3k / 2))`.
* **Observation 1 (`obs:structure-guarantee`)**: `colorable_cliqueNum_add_compl_matchingNum`,
  `isCliqueCoverable_indepNum_add_matchingNum`, `cliqueNum_add_compl_matchingNum_le_card` —
  structural guarantee `χ(G) ≤ ω(G) + μ(Gᶜ) ≤ n`.
* **Theorem 2 (`thm:guarantee`)**: `thm_guarantee`, `thm_guarantee_below`, `thm_guarantee_ptm` —
  `(ω(G) + μ(Gᶜ) - k)`-Coloring in one-sided `RP` randomized time `O*(2 ^ (6k))`.
* **Theorem 3 (`thm:hardness`)**: `halfDualColoring_wHard`, `halfDualCliqueCover_wHard` —
  `W[1]`-hardness of `(n / 2 - k)`-Coloring on graphs whose complement has a perfect matching.
* **Proposition 1 (`prop:modulator`)**: `prop_modulator`, `prop_modulator_ptm` — `k`-Coloring
  given a `K₂ᶜ`-free (clique) modulator of size `p` in `O*(2^p)` randomized time.
* **Lemma 1 (`lemma:main`)**: `lemma_main`, `lemma_main_cliqueCover`, `lemma_main_ptm` —
  `k`-Coloring given a `K₃ᶜ`-free (co-triangle) modulator of size `p` in `O*(2^p)` randomized time.
* **Observation 2 (`obs:clique-cover`)**: `isCliqueCoverable_iff_compl_colorable`,
  `colorable_iff_compl_isCliqueCoverable`, `polyTimeReducible_ChromaticNumber_CliqueCover`.
* **Proposition 2 (`prop:Pfaffian`)**: `prop_Pfaffian`, `prop_Pfaffian_polyTime` — polynomial-size
  polynomial-time-uniform division-free arithmetic circuit for the Pfaffian.
* **Proposition 3 (`prop:PIT`)**: `prop_PIT`, `prop_PIT_pmf`, `modPowTwo_schwartz_zippel` —
  Schwartz–Zippel polynomial identity testing.
* **Proposition 4 (`prop:convolution`)**: `prop_convolution` — `O*(2^p)` arithmetic in the
  squarefree polynomial ring via fast subset convolution.
* **Claims (`claim:poly-char`, `claim:ineq`, `claim:reduction`)**: `claim_poly_char`,
  `claim_ineq`, `claim_reduction`.

## References

* Shyan Akmal and Tomohiro Koana, *Graph Coloring Below Guarantees via Co-Triangle Packing*,
  `arXiv:2509.12347`, https://arxiv.org/abs/2509.12347.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity SimpleGraph

/-! ### Unconditional Non-Degenerate Witnesses -/

private def witnessC4 : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

private def witnessC6 : Graph :=
  ⟨[0, 1, 2, 3, 4, 5], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]⟩

private lemma witnessC4_colorable_two : witnessC4.induced.Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if v.1 = 0 ∨ v.1 = 2 then (0 : Fin 2) else 1) ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  simp only [witnessC4, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [Graph.induced, Graph.toSimpleGraph, witnessC4] at huv ⊢

private lemma witnessC4_not_colorable_one : ¬witnessC4.induced.Colorable 1 := by
  rintro ⟨c⟩
  have hadj : witnessC4.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [Graph.induced, Graph.toSimpleGraph, witnessC4]
  exact c.valid hadj (Subsingleton.elim _ _)

private lemma witnessC4_isCoK2FreeModulator (c : ℕ) :
    IsCoK2FreeModulator witnessC4.induced (modSet ⟨witnessC4, c, [0, 1]⟩) := by
  intro s hs
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hs.card_eq
  have hadj := hs.isClique (hpair ▸ Finset.mem_insert_self u {v})
    (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  rcases u with ⟨⟨u, hu⟩, huS⟩
  rcases v with ⟨⟨v, hv⟩, hvS⟩
  have hu' : u = 2 ∨ u = 3 := by
    have huS' : u ∉ ([0, 1] : List ℕ) :=
      fun h => huS ((mem_modSet_iff (x := ⟨witnessC4, c, [0, 1]⟩) (v := ⟨u, hu⟩)).mpr h)
    simp only [witnessC4, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at huS'
    omega
  have hv' : v = 2 ∨ v = 3 := by
    have hvS' : v ∉ ([0, 1] : List ℕ) :=
      fun h => hvS ((mem_modSet_iff (x := ⟨witnessC4, c, [0, 1]⟩) (v := ⟨v, hv⟩)).mpr h)
    simp only [witnessC4, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hvS'
    omega
  have h23 : witnessC4.induced.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    simp [Graph.induced, Graph.toSimpleGraph, witnessC4]
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact huv (Subtype.ext (Subtype.ext rfl))
  · exact hadj.2 h23
  · exact hadj.2 h23.symm
  · exact huv (Subtype.ext (Subtype.ext rfl))

private lemma witnessC4_cliqueNum : witnessC4.induced.cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := witnessC4.induced.exists_isNClique_cliqueNum
    by_contra hgt
    push Not at hgt
    have hsub_all : ∀ a b : {v // v ∈ witnessC4.vertices},
        a ≠ b → (∀ c ∈ s, c = a ∨ c = b) → s.card ≤ 2 := by
      intro a b _ hsub
      have hle : s.card ≤ ({a, b} : Finset _).card :=
        Finset.card_le_card fun c hc => by
          rcases hsub c hc with rfl | rfl <;> simp
      exact hle.trans Finset.card_le_two
    have hnot02 : ¬(⟨0, by decide⟩ ∈ s ∧ ⟨2, by decide⟩ ∈ s) := by
      rintro ⟨h0, h2⟩
      have hadj := hs.isClique h0 h2 (by decide)
      simp [Graph.induced, Graph.toSimpleGraph, witnessC4] at hadj
    have hnot13 : ¬(⟨1, by decide⟩ ∈ s ∧ ⟨3, by decide⟩ ∈ s) := by
      rintro ⟨h1, h3⟩
      have hadj := hs.isClique h1 h3 (by decide)
      simp [Graph.induced, Graph.toSimpleGraph, witnessC4] at hadj
    have hle2 : s.card ≤ 2 := by
      have hmem4 : ∀ c : {v // v ∈ witnessC4.vertices},
          c = ⟨0, by decide⟩ ∨ c = ⟨1, by decide⟩ ∨ c = ⟨2, by decide⟩ ∨ c = ⟨3, by decide⟩ := by
        rintro ⟨v, hv⟩
        simp only [witnessC4, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp
      have h02 : ⟨0, by decide⟩ ∉ s ∨ ⟨2, by decide⟩ ∉ s := not_and_or.mp hnot02
      have h13 : ⟨1, by decide⟩ ∉ s ∨ ⟨3, by decide⟩ ∉ s := not_and_or.mp hnot13
      rcases h02 with h0 | h2 <;> rcases h13 with h1 | h3
      · refine hsub_all ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) fun c hc => ?_
        rcases hmem4 c with rfl | rfl | rfl | rfl
        · exact (h0 hc).elim
        · exact (h1 hc).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine hsub_all ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) fun c hc => ?_
        rcases hmem4 c with rfl | rfl | rfl | rfl
        · exact (h0 hc).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact (h3 hc).elim
      · refine hsub_all ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) fun c hc => ?_
        rcases hmem4 c with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (h1 hc).elim
        · exact (h2 hc).elim
        · exact Or.inr rfl
      · refine hsub_all ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) fun c hc => ?_
        rcases hmem4 c with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h2 hc).elim
        · exact (h3 hc).elim
    rw [hs.card_eq] at hle2
    omega
  · rw [← SimpleGraph.indepNum_compl]
    let pair01 : Finset {v // v ∈ witnessC4.vertices} := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have hindep : witnessC4.inducedᶜ.IsIndepSet (pair01 : Set {v // v ∈ witnessC4.vertices}) := by
      intro a ha b hb hab
      simp only [pair01, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · intro h; exact h.2 (by simp [Graph.induced, Graph.toSimpleGraph, witnessC4])
      · intro h; exact h.2 (by simp [Graph.induced, Graph.toSimpleGraph, witnessC4])
      · exact absurd rfl hab
    have hcard : pair01.card = 2 := Finset.card_pair (by decide)
    exact hcard ▸ hindep.card_le_indepNum

private lemma witnessC4_compl_matchingNum : matchingNum witnessC4.inducedᶜ = 2 := by
  apply le_antisymm
  · obtain ⟨f, g, hf, hg, hfg, -⟩ := exists_max_matching_pairs witnessC4.inducedᶜ
    have hcard := card_matching_verts hf hg hfg
    have hle : (Finset.univ.image f ∪ Finset.univ.image g).card ≤
        (Finset.univ : Finset {v // v ∈ witnessC4.vertices}).card := Finset.card_le_univ _
    have huniv : (Finset.univ : Finset {v // v ∈ witnessC4.vertices}).card = 4 := by
      have hbij : (Finset.univ : Finset {v // v ∈ witnessC4.vertices}).card =
          witnessC4.distinctVertices.toFinset.card := by
        refine Finset.card_bij (fun v _ => v.1)
          (fun v _ => List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr v.2))
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx =>
            ⟨⟨x, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hx)⟩,
              Finset.mem_univ _, rfl⟩)
      rw [hbij, List.toFinset_card_of_nodup witnessC4.nodup_distinctVertices]
      decide
    omega
  · refine le_matchingNum_iff_exists_pairs.mpr
      ⟨fun i : Fin 2 => if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
       fun i : Fin 2 => if i = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;>
        refine ⟨by decide, ?_⟩ <;> simp [Graph.induced, Graph.toSimpleGraph, witnessC4]

private lemma witnessC6_hasComplPerfectMatching : HasComplPerfectMatching witnessC6 := by
  let mate : {v // v ∈ witnessC6.compl.vertices} → {v // v ∈ witnessC6.compl.vertices} :=
    fun ⟨v, hv⟩ =>
      ⟨(v + 3) % 6, by
        simp only [Graph.compl, witnessC6, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  let M : witnessC6.compl.induced.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => v = mate u
      adj_sub := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
        have hval := congrArg Subtype.val heq
        dsimp only [mate] at hval
        have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by
          simpa [Graph.compl, witnessC6] using hu
        have hcomp : (witnessC6.compl.induced : SimpleGraph {x // x ∈ witnessC6.vertices}) =
            witnessC6.inducedᶜ := Graph.induced_compl witnessC6
        change witnessC6.compl.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [hcomp]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have huv : u = v := congrArg Subtype.val h
          rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have h' : witnessC6.toSimpleGraph.Adj u ((u + 3) % 6) := by
          have : witnessC6.toSimpleGraph.Adj u v := h
          rwa [hval] at this
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Graph.toSimpleGraph, witnessC6] at h'
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
        apply Subtype.ext
        have hval := congrArg Subtype.val heq
        dsimp only [mate] at hval ⊢
        simp only [Graph.compl, witnessC6, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩ }
  exact ⟨M, fun u _ => ⟨mate u, rfl, fun _ h => h⟩, fun _ => Set.mem_univ _⟩

/-- Non-degenerate YES and NO witnesses for `CoK2FreeModulatorColoring` and
`CoK3FreeModulatorColoring` (`prop:modulator`, `lemma:main`) on a 4-vertex graph (`C₄`) with a
2-vertex modulator. -/
theorem modulatorColoring_nonvacuous :
    ∃ (G : Graph) (S : List ℕ),
      G.distinctVertices.length = 4 ∧ S.length = 2 ∧
      (⟨G, 2, S⟩ : ModulatorInstance) ∈ CoK2FreeModulatorColoring.yes ∧
      (⟨G, 1, S⟩ : ModulatorInstance) ∈ CoK2FreeModulatorColoring.no ∧
      (⟨G, 2, S⟩ : ModulatorInstance) ∈ CoK3FreeModulatorColoring.yes ∧
      (⟨G, 1, S⟩ : ModulatorInstance) ∈ CoK3FreeModulatorColoring.no :=
  ⟨witnessC4, [0, 1], by decide, rfl,
    ⟨witnessC4_isCoK2FreeModulator 2, witnessC4_colorable_two⟩,
    ⟨witnessC4_isCoK2FreeModulator 1, witnessC4_not_colorable_one⟩,
    ⟨(witnessC4_isCoK2FreeModulator 2).isCoK3FreeModulator, witnessC4_colorable_two⟩,
    ⟨(witnessC4_isCoK2FreeModulator 1).isCoK3FreeModulator, witnessC4_not_colorable_one⟩⟩

/-- Non-degenerate YES (`k = 2`) and NO (`k = 3`) witnesses for `DualColoring` (`thm:dualcolor`)
on a 4-vertex graph (`C₄`). -/
theorem dualColoring_nonvacuous :
    ∃ G : Graph,
      G.distinctVertices.length = 4 ∧
      (⟨G, 2⟩ : DualParamInstance) ∈ DualColoring ∧
      (⟨G, 3⟩ : DualParamInstance) ∉ DualColoring := by
  refine ⟨witnessC4, by decide, ?_, ?_⟩
  · have h : witnessC4.distinctVertices.length - 2 = 2 := by decide
    simpa only [mem_DualColoring_iff, h] using witnessC4_colorable_two
  · have h : witnessC4.distinctVertices.length - 3 = 1 := by decide
    simpa only [mem_DualColoring_iff, h] using witnessC4_not_colorable_one

/-- Non-degenerate YES (`k = 2`) and NO (`k = 3`) witnesses for `BelowGuaranteeColoring`
(`thm:guarantee`) on a 4-vertex graph (`C₄`) with `ω(G) = 2` and `μ(Gᶜ) = 2`. -/
theorem belowGuaranteeColoring_nonvacuous :
    ∃ G : Graph,
      G.distinctVertices.length = 4 ∧
      G.induced.cliqueNum = 2 ∧
      matchingNum G.inducedᶜ = 2 ∧
      (⟨G, 2, 2⟩ : BelowGuaranteeInstance) ∈ BelowGuaranteeColoring.yes ∧
      (⟨G, 1, 3⟩ : BelowGuaranteeInstance) ∈ BelowGuaranteeColoring.no := by
  refine ⟨witnessC4, by decide, witnessC4_cliqueNum, witnessC4_compl_matchingNum,
    ⟨by decide, ?_, witnessC4_colorable_two⟩,
    ⟨by decide, ?_, witnessC4_not_colorable_one⟩⟩ <;>
    simp [witnessC4_cliqueNum, witnessC4_compl_matchingNum]

/-- Non-degenerate YES (`k = 1`) and NO (`k = 2`) witnesses for `HalfDualColoring`
(`thm:hardness`) on a 6-vertex graph (`C₆`) whose complement has a perfect matching. -/
theorem halfDualColoring_nonvacuous :
    ∃ G : Graph,
      G.distinctVertices.length = 6 ∧
      HasComplPerfectMatching G ∧
      (⟨G, 1⟩ : DualParamInstance) ∈ HalfDualColoring ∧
      (⟨G, 2⟩ : DualParamInstance) ∉ HalfDualColoring := by
  refine ⟨witnessC6, by decide, witnessC6_hasComplPerfectMatching,
    ⟨witnessC6_hasComplPerfectMatching, ?_⟩, ?_⟩
  · have hlen : witnessC6.distinctVertices.length / 2 - 1 = 2 := by decide
    rw [hlen]
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 % 2 = 0 then (0 : Fin 2) else 1) ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    simp only [witnessC6, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Graph.induced, Graph.toSimpleGraph, witnessC6] at huv ⊢
  · intro ⟨_, hcol⟩
    have hlen : witnessC6.distinctVertices.length / 2 - 2 = 1 := by decide
    rw [hlen] at hcol
    obtain ⟨c⟩ := hcol
    have hadj : witnessC6.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      simp [Graph.induced, Graph.toSimpleGraph, witnessC6]
    exact c.valid hadj (Subsingleton.elim _ _)

/-- Non-degenerate joint-hypothesis witness for `claim_ineq` on `Fin 8` with `k = 1`
(two vertex-disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` and residual matching edge `6-7`). -/
theorem claim_ineq_nonvacuous :
    ∃ (G : SimpleGraph (Fin 8)) (T : Finset (Finset (Fin 8))),
      IsTrianglePacking G T ∧ T.card = 2 * 1 ∧
      IsCliqueCoverable G (G.indepNum + matchingNum G - 1) := by
  let G : SimpleGraph (Fin 8) :=
    SimpleGraph.fromRel fun a b =>
      (a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ a.val < 6 ∧ 3 ≤ b.val ∧ b.val < 6) ∨
        (6 ≤ a.val ∧ 6 ≤ b.val)
  let t₁ : Finset (Fin 8) := {0, 1, 2}
  let t₂ : Finset (Fin 8) := {3, 4, 5}
  let T : Finset (Finset (Fin 8)) := {t₁, t₂}
  have ht12 : t₁ ≠ t₂ := by decide
  have hT : IsTrianglePacking G T := by
    refine ⟨?_, ?_⟩
    · intro C hC
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · refine ⟨?_, by decide⟩
        intro a ha b hb hab
        simp only [t₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | exact ⟨hab, Or.inl (Or.inl (by decide))⟩
      · refine ⟨?_, by decide⟩
        intro a ha b hb hab
        simp only [t₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | exact ⟨hab, Or.inl (Or.inr (Or.inl (by decide)))⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      have h1 : C₁ = t₁ ∨ C₁ = t₂ := by simpa [T] using hC₁
      have h2 : C₂ = t₁ ∨ C₂ = t₂ := by simpa [T] using hC₂
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
  have hcard : T.card = 2 * 1 := by
    change ({t₁, t₂} : Finset (Finset (Fin 8))).card = 2
    exact Finset.card_pair ht12
  exact ⟨G, T, hT, hcard, isCliqueCoverable_of_trianglePacking_ge_two_mul hT (le_of_eq hcard.symm)⟩

/-- Non-degenerate joint-hypothesis witness for `claim_poly_char` on `Fin 4` with nonempty
modulator `S = {0, 1}`, nonempty `Sᶜ = {2, 3}`, type `(t₀, t₁) = (1, 0)`, over `ℤ`. -/
theorem claim_poly_char_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (S : Finset (Fin 4))
      (eSc : Fin 2 ≃ {v : Fin 4 // v ∉ S}),
      S.Nonempty ∧ 0 ≤ 2 ∧ 2 ∣ (2 - 0) ∧
      (modulatorPoly G S eSc 1 0 ℤ).toFun Finset.univ ≠ 0 := by
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromRel fun a b => (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val)
  let S : Finset (Fin 4) := {0, 1}
  let eSc : Fin 2 ≃ {v : Fin 4 // v ∉ S} :=
    { toFun := fun i => ⟨⟨i.val + 2, by omega⟩, by fin_cases i <;> decide⟩
      invFun := fun v => ⟨v.1.val - 2, by
        rcases v with ⟨v, hv⟩
        fin_cases v <;> simp [S] at hv <;> omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨v, hv⟩ => Subtype.ext (Fin.ext (by
        fin_cases v <;> simp [S] at hv <;> rfl)) }
  refine ⟨G, S, eSc, ⟨0, by decide⟩, Nat.zero_le 2, ⟨1, rfl⟩, ?_⟩
  rw [claim_poly_char G S eSc 1 0 ℤ (Nat.zero_le 2) ⟨1, rfl⟩]
  refine ⟨1, by decide, by decide, fun _ => {0, 1}, Fin.elim0, fun _ => {2, 3},
    ?_, ?_, ?_, ?_, fun j => Fin.elim0 j, ?_⟩
  · rintro (i | j | ℓ)
    · intro a ha b hb hab
      simp only [Sum.elim_inl, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact ⟨hab, Or.inl (Or.inl (by decide))⟩
    · exact Fin.elim0 j
    · intro a ha b hb hab
      simp only [Sum.elim_inr, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact ⟨hab, Or.inl (Or.inr (by decide))⟩
  · rintro (i | j | ℓ) (i' | j' | ℓ') hne
    · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hne
    · exact Fin.elim0 j'
    · simp only [Sum.elim_inl, Sum.elim_inr]; decide
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · simp only [Sum.elim_inl, Sum.elim_inr]; decide
    · exact Fin.elim0 j'
    · exact absurd (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))) hne
  · intro v
    fin_cases v
    · exact ⟨Sum.inl 0, by decide⟩
    · exact ⟨Sum.inl 0, by decide⟩
    · exact ⟨Sum.inr (Sum.inr 0), by decide⟩
    · exact ⟨Sum.inr (Sum.inr 0), by decide⟩
  · intro _; dsimp only; decide
  · intro _; dsimp only; decide

/-- Non-degenerate joint-hypothesis witness for `claim_reduction` (`k = 2`, `n = 2`, complete
bipartite graph `K₂,₂` on `Fin 2 × Fin 2`). -/
theorem claim_reduction_nonvacuous :
    ∃ (G : SimpleGraph (Fin 2 × Fin 2)),
      (∀ i : Fin 2, ∀ j₁ j₂ : Fin 2, ¬G.Adj (i, j₁) (i, j₂)) ∧
      (∃ M : (reductionGraph G).Subgraph, M.IsPerfectMatching) ∧
      IsCliqueCoverable (reductionGraph G) (2 * (2 - 1) + 2) := by
  let G : SimpleGraph (Fin 2 × Fin 2) :=
    { Adj := fun x y => x.1 ≠ y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hpart : ∀ i : Fin 2, ∀ j₁ j₂ : Fin 2, ¬G.Adj (i, j₁) (i, j₂) :=
    fun _ _ _ h => h rfl
  have hcl : ∃ S : Finset (Fin 2 × Fin 2), G.IsNClique 2 S := by
    refine ⟨{(0, 0), (1, 0)}, ?_, by decide⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact by decide
  exact ⟨G, hpart, reductionGraph_hasPerfectMatching (by decide) G,
    (claim_reduction (by decide) (by decide) hpart).mp hcl⟩

end Papers.arxiv_2509_12347
