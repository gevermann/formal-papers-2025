module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00598.SchreierApplicationsCore

import Papers.arxiv_2502_00598.StrongMarkerShift

/-!
# Applications of Strong Marker Sets

Formalizes Section 5 of `main.tex`: continuous proper
$(2n + 1)$-edge-colorings of the standard Schreier graph on $F(2^{\mathbb{Z}^n})$ ($n \ge 1$)
and clopen complete and co-complete tree sections in the standard Schreier graph on
$F(2^{\mathbb{Z}^n})$ ($n \ge 2$), together with concrete non-vacuity witnesses on
$F(2^{\mathbb{Z}^2})$.

## Main declarations

- `Arxiv250200598.thm_coloring`: continuous proper $(2n + 1)$-edge-coloring of
  `Descriptive.stdSchreierGraph Bool n` for $n \ge 1$.
- `Arxiv250200598.thm_tree`: clopen complete and co-complete tree section in
  `Descriptive.stdSchreierGraph Bool n` for $n \ge 2$.
- `Arxiv250200598.exists_witness_thm_coloring`, `Arxiv250200598.exists_witness_thm_tree`:
  concrete non-vacuity witnesses on $F(2^{\mathbb{Z}^2})$.

## Source correspondence

- `main.tex` (Section 5, `\label{thm:coloring}`, lines 476–492):
  `Arxiv250200598.thm_coloring`, `Arxiv250200598.exists_witness_thm_coloring`.
- `main.tex` (Section 5, `\label{thm:tree}`, lines 502–550):
  `Arxiv250200598.thm_tree`, `Arxiv250200598.exists_witness_thm_tree`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive

section Applications

/-- For every integer $n \ge 1$, the standard Schreier graph on $F(2^{\mathbb{Z}^n})$ admits a
continuous proper edge $(2n + 1)$-coloring. -/
theorem thm_coloring {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : (stdSchreierGraph Bool n).EdgeLabeling (Fin (2 * n + 1)),
      IsContinuousProperEdgeColoring (stdSchreierGraph Bool n) c := by
  obtain ⟨D, _, M, hM_clopen, hM_sep, hM_cov⟩ := thm_main hn (by decide : 1 ≤ 100)
  exact exists_continuous_proper_edgeColoring_stdSchreier_of_strongMarker
    hM_clopen hM_sep hM_cov

/-- For every integer $n \ge 2$, the standard Schreier graph on $F(2^{\mathbb{Z}^n})$ admits a
clopen tree section that is both complete and co-complete. -/
theorem thm_tree {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : (stdSchreierGraph Bool n).Subgraph,
      IsClopenSubgraph T ∧ IsTreeSection T ∧
      IsCompleteSection T.verts ∧ IsCoCompleteSection T.verts := by
  obtain ⟨D, _, M, hM_clopen, hM_sep, hM_cov⟩ :=
    thm_main (by omega : 1 ≤ n) (by decide : 1 ≤ 10)
  exact exists_clopen_treeSection_of_strongMarker hn hM_clopen hM_sep hM_cov

end Applications

section Witnesses

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_coloring`: on $F(2^{\mathbb{Z}^2})$,
there exist a continuous proper $5$-edge-coloring $c$ of `Descriptive.stdSchreierGraph Bool 2`
and a vertex $x \in F(2^{\mathbb{Z}^2})$ whose two incident coordinate edges
$\{x, \mathbf{e}_0 \cdot x\}$ and $\{x, \mathbf{e}_1 \cdot x\}$ receive distinct colors. -/
theorem exists_witness_thm_coloring :
    ∃ c : (stdSchreierGraph Bool 2).EdgeLabeling (Fin 5),
      IsContinuousProperEdgeColoring (stdSchreierGraph Bool 2) c ∧
      ∃ x : addFreePart Bool (Fin 2 → ℤ),
        ∃ h₀ : (stdSchreierGraph Bool 2).Adj x (freeShift (stdBasisVec 2 0) x),
        ∃ h₁ : (stdSchreierGraph Bool 2).Adj x (freeShift (stdBasisVec 2 1) x),
          c ⟨s(x, freeShift (stdBasisVec 2 0) x), h₀⟩ ≠
            c ⟨s(x, freeShift (stdBasisVec 2 1) x), h₁⟩ := by
  obtain ⟨c, hc⟩ := thm_coloring (n := 2) (by decide)
  have : Nontrivial (addFreePart Bool (Fin 2 → ℤ)) := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  have h₀ : (stdSchreierGraph Bool 2).Adj x (freeShift (stdBasisVec 2 0) x) :=
    stdSchreierGraph_adj_iff.mpr ⟨0, Or.inl rfl⟩
  have h₁ : (stdSchreierGraph Bool 2).Adj x (freeShift (stdBasisVec 2 1) x) :=
    stdSchreierGraph_adj_iff.mpr ⟨1, Or.inl rfl⟩
  refine ⟨c, hc, x, h₀, h₁, fun hcol ↦ ?_⟩
  have hshift := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc.1) x _ _ h₀ h₁ hcol
  have hvec : stdBasisVec 2 0 = stdBasisVec 2 1 := freeShift_eq_iff_eq.mp hshift
  have h01 : (0 : Fin 2) = 1 := stdBasisVec_injective 2 hvec
  exact absurd h01 (by decide)

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_tree`: on $F(2^{\mathbb{Z}^2})$, there
exists a clopen complete and co-complete tree section $T$ of
`Descriptive.stdSchreierGraph Bool 2` such that both $T.\mathrm{verts}$ and
$(T.\mathrm{verts})^c$ are nonempty. -/
theorem exists_witness_thm_tree :
    ∃ T : (stdSchreierGraph Bool 2).Subgraph,
      IsClopenSubgraph T ∧ IsTreeSection T ∧
      IsCompleteSection T.verts ∧ IsCoCompleteSection T.verts ∧
      T.verts.Nonempty ∧ T.vertsᶜ.Nonempty := by
  obtain ⟨T, hclopen, htree, hcomp, hcocomp⟩ := thm_tree (n := 2) (by decide)
  have : Nontrivial (addFreePart Bool (Fin 2 → ℤ)) := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨y, hyT, _⟩ := hcomp x₀
  obtain ⟨z, hzT, _⟩ := hcocomp x₀
  exact ⟨T, hclopen, htree, hcomp, hcocomp, ⟨y, hyT⟩, ⟨z, hzT⟩⟩

end Witnesses

end Papers.arxiv_2502_00598
