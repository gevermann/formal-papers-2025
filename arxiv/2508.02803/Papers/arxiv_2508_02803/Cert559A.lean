module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Jaech, Alan Joseph, "Further
   Improvements to the Lower Bound for an Autoconvolution Inequality", arXiv:2508.02803 (v2),
   https://arxiv.org/abs/2508.02803v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02803.Witness559Data

/-!
# Certificate Evaluation for the 559-Interval Witness (Indices `0 .. 383`)

This module evaluates the balanced binary-tree quadrature statistics of the 559-interval
discrete autoconvolution on indices `0 .. 383` (`arXiv:2508.02803v2`, Appendix A).
-/

public section

namespace Papers.arxiv_2508_02803

/-- Quadrature statistics on indices `0 .. 127`. -/
theorem certStats_559_c0 :
    certStats (discreteConvEntry 559 heights559Fast) 7 0 =
      (487098671777344, 0, 23981297650465917969,
        431346130282812500, 25612944438199138897876639815378393560) := by
  decide

/-- Quadrature statistics on indices `128 .. 255`. -/
theorem certStats_559_c1 :
    certStats (discreteConvEntry 559 heights559Fast) 7 128 =
      (0, 428790512212500000, 18817475219188085938,
        431121368698828126, 21865099410072364131849547908775390652) := by
  decide

/-- Quadrature statistics on indices `256 .. 383`. -/
theorem certStats_559_c2 :
    certStats (discreteConvEntry 559 heights559Fast) 7 256 =
      (427613754317968750, 429905090340625000, 54563174523851708988,
        431285705524804688, 69232253882699013588084712752042974944) := by
  decide

end Papers.arxiv_2508_02803
