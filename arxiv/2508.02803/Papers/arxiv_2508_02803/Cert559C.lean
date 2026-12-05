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
# Certificate Evaluation for the 559-Interval Witness (Indices `768 .. 1119`)

This module evaluates the balanced binary-tree quadrature statistics of the 559-interval
discrete autoconvolution on indices `768 .. 1119` (`arXiv:2508.02803v2`, Appendix A).
-/

public section

namespace Papers.arxiv_2508_02803

/-- Quadrature statistics on indices `768 .. 895`. -/
theorem certStats_559_c6 :
    certStats (discreteConvEntry 559 heights559Fast) 7 768 =
      (426511993253906250, 411260070888281250, 28801247727082763673,
        431328048782226562, 27449062932015700011077814351576989750) := by
  decide

/-- Quadrature statistics on indices `896 .. 1023`. -/
theorem certStats_559_c7 :
    certStats (discreteConvEntry 559 heights559Fast) 7 896 =
      (421088256901562500, 0, 7884805753209375000,
        421088256901562500, 5768381223307058717870172119140625000) := by
  decide

/-- Quadrature statistics on indices `1024 .. 1119`. -/
theorem certStats_559_c8 :
    mergeStats (certStats (discreteConvEntry 559 heights559Fast) 6 1024)
        (certStats (discreteConvEntry 559 heights559Fast) 5 1088) =
      (0, 0, 720466918945312500,
        171281738281250000, 168239425308257341384887695312500000) := by
  decide

end Papers.arxiv_2508_02803
