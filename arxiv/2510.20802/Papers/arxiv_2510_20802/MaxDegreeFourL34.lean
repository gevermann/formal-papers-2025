module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.MaxDegreeFourExceptional
public import Papers.arxiv_2510_20802.MaxDegreeFourDL
public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14
public import Papers.arxiv_2510_20802.MaxDegreeFourL34B

/-!
# Section 5 Aggregator: Lemma 5.15 and Full Max-Degree-`≤ 4` Classification (`MaxDegreeFourL34`)

This module finishes **Lemma 5.15** (`StandardEndData.lem_l34`, `main.tex:1491-1576`) and
assembles the complete Section 5 classification of long-refinement graphs of maximum degree at
most `4` (`classify_validLRTemplate_maxDeg_le_four` and `classify_maxDeg_le_four`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section MaxDegreeFourFinal

/-- **Lemma 5.15** (`main.tex:1491-1576`): Complete classification for `d ∈ {ℓ + 3, ℓ + 4}`. -/
theorem StandardEndData.lem_l34 {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (hmax : ∀ v, T.toGraph.degree v ≤ 4)
    (hd34 : E.d = T.ell + 3 ∨ E.d = T.ell + 4) :
    IsClassifiedMax4 T.toGraph := by
  by_cases hK : E.lp + E.t = 0
  · exact E.lem_l34_lp0_t0 hmax hd34 (by omega) (by omega)
  · rcases hd34 with hd3 | hd4
    · exact E.lem_l34_d3_pos hmax hd3 (by omega)
    · exact E.lem_l34_d4_pos hmax hd4 (by omega)

/-- Complete classification of every `ValidLRTemplate` of maximum degree at most `4`. -/
theorem classify_validLRTemplate_maxDeg_le_four {T : LRTemplate} (hT : ValidLRTemplate T)
    (hmax : ∀ v, T.toGraph.degree v ≤ 4) :
    IsClassifiedMax4 T.toGraph := by
  rcases hT.first_symmetry_end.2.2 with hE | hex
  · obtain ⟨E⟩ := hE
    obtain ⟨hd_lo, hd_b1, hd_b2⟩ := E.value_of_d
    have hd_hi : E.d ≤ T.ell + 4 := by
      rcases hT.hb_dist with hb1 | hb2
      · exact hd_b1 hb1
      · exact (hd_b2 hb2).trans (by omega)
    have hcases : E.d = T.ell ∨ (E.d = T.ell + 1 ∨ E.d = T.ell + 2) ∨
        (E.d = T.ell + 3 ∨ E.d = T.ell + 4) := by omega
    rcases hcases with hd0 | hd12 | hd34
    · exact E.classify_d_eq_ell hmax hd0
    · exact E.classify_d_eq_ell_add_12 hmax hd12
    · exact E.lem_l34 hmax hd34
  · exact classify_exceptional_max4 hT hmax hex

/-- **Section 5 Master Classification (`sec:max4`, `main.tex:887-1578`)**: Every finite
long-refinement graph `G` with `1 < |V(G)|` and `max deg(G) ≤ 4` is isomorphic to a graph in the
complete `{1, 3}`, `{2, 3}`, `{2, 4}`, `{3, 4}` catalog (`IsClassifiedMax4 G`). -/
theorem classify_maxDeg_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    (hmax : ∀ v : V, G.degree v ≤ 4) :
    IsClassifiedMax4 G := by
  let := Classical.decEq V
  obtain ⟨T, hT, e, _⟩ := exists_validLRTemplate hG hcard
  have hmaxT : ∀ v : LRVertex T, T.toGraph.degree v ≤ 4 := fun v ↦ by
    rw [← e.degree_eq v]; exact hmax (e v)
  exact (classify_validLRTemplate_maxDeg_le_four hT hmaxT).of_iso e.symm

end MaxDegreeFourFinal

end Papers.arxiv_2510_20802
