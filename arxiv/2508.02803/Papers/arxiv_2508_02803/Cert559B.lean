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
# Certificate Evaluation for the 559-Interval Witness (Indices `384 .. 767`)

This module evaluates the balanced binary-tree quadrature statistics of the 559-interval
discrete autoconvolution on indices `384 .. 767` (`arXiv:2508.02803v2`, Appendix A).
-/

public section

namespace Papers.arxiv_2508_02803

/-- Quadrature statistics on indices `384 .. 511`. -/
theorem certStats_559_c3 :
    certStats (discreteConvEntry 559 heights559Fast) 7 384 =
      (430135726767773438, 428560982014355470, 54277478607937011725,
        431311417062695312, 68525155157599620216272791877787759602) := by
  decide

private theorem certStats_559_512 :
    certStats (discreteConvEntry 559 heights559Fast) 6 512 =
      (426182461201220704, 430991154063818360, 27333096139277172855,
        431307230421948241, 34471437248118090691486578505758067482) := by
  decide

private theorem certStats_559_576 :
    certStats (discreteConvEntry 559 heights559Fast) 5 576 =
      (423646450459619142, 420620098364306640, 13350621746634521477,
        431225910602099610, 16184598356726441363168338612037930398) := by
  decide

private theorem certStats_559_608 :
    certStats (discreteConvEntry 559 heights559Fast) 4 608 =
      (421285381488330079, 388934936581933594, 6495337613606616217,
        422866669039648438, 7425458839479480656200430814931126439) := by
  decide

private theorem certStats_559_624 :
    certStats (discreteConvEntry 559 heights559Fast) 4 624 =
      (409485664987402346, 431155815701855470, 6752954506947802737,
        431155815701855470, 8023144086122569426176844723631140164) := by
  decide

/-- Quadrature statistics on indices `512 .. 639`. -/
theorem certStats_559_c4 :
    certStats (discreteConvEntry 559 heights559Fast) 7 512 =
      (426182461201220704, 431155815701855470, 53932010006466113286,
        431307230421948241, 67662272007185596890319087011930749844) := by
  have hstep4 :
      certStats (discreteConvEntry 559 heights559Fast) 5 608 =
        mergeStats (certStats (discreteConvEntry 559 heights559Fast) 4 608)
          (certStats (discreteConvEntry 559 heights559Fast) 4 624) := by
    rw [certStats_succ_depth]
    rfl
  have hstep5 :
      certStats (discreteConvEntry 559 heights559Fast) 6 576 =
        mergeStats (certStats (discreteConvEntry 559 heights559Fast) 5 576)
          (certStats (discreteConvEntry 559 heights559Fast) 5 608) := by
    rw [certStats_succ_depth]
    rfl
  have hstep :
      certStats (discreteConvEntry 559 heights559Fast) 7 512 =
        mergeStats (certStats (discreteConvEntry 559 heights559Fast) 6 512)
          (certStats (discreteConvEntry 559 heights559Fast) 6 576) := by
    rw [certStats_succ_depth]
    rfl
  rw [hstep, hstep5, hstep4,
    certStats_559_512, certStats_559_576, certStats_559_608, certStats_559_624]
  decide

/-- Quadrature statistics on indices `640 .. 767`. -/
theorem certStats_559_c5 :
    certStats (discreteConvEntry 559 heights559Fast) 7 640 =
      (431005039594091797, 425568314052148438, 52162028596409466546,
        431343498204101562, 64304439405740340811396095057452101777) := by
  have h640 :
      certStats (discreteConvEntry 559 heights559Fast) 6 640 =
        (431005039594091797, 427140427212695312, 27407239392666204828,
          431343498204101562, 34662464361738372903907785394383229691) := by
    decide
  have h704 :
      certStats (discreteConvEntry 559 heights559Fast) 6 704 =
        (429158592579785156, 425568314052148438, 24754789203743261718,
          431307373412695312, 29092038017280933535058502487555761734) := by
    decide
  have hstep :
      certStats (discreteConvEntry 559 heights559Fast) 7 640 =
        mergeStats (certStats (discreteConvEntry 559 heights559Fast) 6 640)
          (certStats (discreteConvEntry 559 heights559Fast) 6 704) := by
    rw [certStats_succ_depth]
    rfl
  rw [hstep, h640, h704]
  decide

end Papers.arxiv_2508_02803
