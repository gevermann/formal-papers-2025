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

public import Papers.arxiv_2510_20802.MaxDegreeFourDLSingleton
public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout1
public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout3Mid
public import Papers.arxiv_2510_20802.MaxDegreeFourDLLayout4

/-!
# Section 5 Case `d = ℓ` Classification Aggregator (`MaxDegreeFourDL`)

This module aggregates Lemmas 5.6–5.8 (`main.tex:996-1264`) into
`StandardEndData.classify_d_eq_ell`: under `max deg ≤ 4`, every standard-end `LRTemplate` with
`E.d = T.ell` satisfies `IsClassifiedMax4 T.toGraph`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DLMain

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Complete classification of the `d = ℓ` branch of Section 5 (Lemmas 5.6–5.8,
`main.tex:996-1264`) under `max deg ≤ 4`. -/
theorem StandardEndData.classify_d_eq_ell (hd : E.d = T.ell) :
    IsClassifiedMax4 T.toGraph := by
  obtain ⟨B₀, hsp_B₀, hdiff, hB₀_cases⟩ := E.lem_d_eq_l_AB hmax hd
  rcases hB₀_cases with hB₀_sing | rfl
  · exact E.lem_d_eq_l_singleton hmax hd hB₀_sing hsp_B₀ hdiff
  · rcases E.d_eq_l_triple_layouts hmax hd hsp_B₀ hdiff with
      ⟨hl1, ht0, ha2, hk1n, hi0, hi1, hin, hspc0, hspc1, hspcn, hdeg4⟩ |
      ⟨hl1, ht1, ha3, hk2n, hi0, hi2, hin, ⟨sq, hsq, hsp_sq2⟩, hdeg4⟩ |
      ⟨hK_pos, ha3, hk_ab, hi0, hia1, hib1, hspc0, hspca1, hsp_b1, hsp_sq2_f, hdeg4⟩ |
      ⟨hK_pos, ha3, hk_ab, hi0, hia1, hib1, hspc0, hspca1, hsp_b1, hsp_sq2_f, hdeg3⟩
    · exact E.lem_d_eq_l_layout1 hmax hd hsp_B₀ hl1 ht0 ha2 hk1n hi0 hi1 hin
        hspc0 hspc1 hspcn hdeg4
    · exact False.elim (E.lem_d_eq_l_layout2 hmax hd hsp_B₀ hl1 ht1 ha3 hk2n hi0 hi2 hin
        hsq hsp_sq2 hdeg4)
    · rcases hT.hb_dist with hb1 | hb2
      · exact E.lem_d_eq_l_layout3_consec hmax hd hb1 hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1
          hspc0 hspca1 hsp_b1 hsp_sq2_f hdeg4
      · exact E.lem_d_eq_l_layout3_mid hmax hd hb2 hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1
          hspc0 hspca1 hsp_b1 hsp_sq2_f hdeg4
    · exact E.lem_d_eq_l_layout4 hmax hd hsp_B₀ hK_pos ha3 hk_ab hi0 hia1 hib1
        hspc0 hspca1 hsp_b1 hsp_sq2_f hdeg3

end DLMain

end Papers.arxiv_2510_20802
