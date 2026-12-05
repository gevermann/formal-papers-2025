module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.EvenPeriod.CircleModel
public import Papers.arxiv_2509_12943.EvenPeriod.LineBundleMonodromy
public import Papers.arxiv_2509_12943.EvenPeriod.SmoothCounterexample
public import Papers.arxiv_2509_12943.EvenPeriod.SmoothDiffeo

/-!
# Even-Period Cycles Under Loop Doubling and Line-Bundle Monodromy

Umbrella module re-exporting the Section 3.3 even-period parity analysis, smooth 3D diffeomorphism
counterexample, and repaired pre-bifurcation line-bundle monodromy obstruction from Sayanho Biswas,
Soumitro Banerjee, Viktor Avrutin, and Iryna Sushko, *Doubling bifurcations of invariant closed
curves in 3D maps* (`arXiv:2509.12943v1`).

## Submodules

* `Papers.arxiv_2509_12943.EvenPeriod.CircleModel`: loop-doubling iterate parity law
  (`isLoopDoubledPair_iterate_parity`), the printed Section 3.3 claim (`PrintedEvenPeriodClaim`),
  and the abstract circle-pair counterexample (`evenCycleCircleModel`,
  `evenCycleCircleModel_minimalPeriod`, `evenCycleCircleModel_iterate_two_minimalPeriod`,
  `evenCycleCircleModel_iterate_p_ne_self`, `evenCycleCircleModel_swaps_sheets`).
* `Papers.arxiv_2509_12943.EvenPeriod.SmoothDiffeo`: smooth radial-phase twist construction
  (`twistBeta`, `twistAlpha`, `rotPi4FlipZ`, `radialTwistPhaseMap`, `loopDoubledEvenCycleMap`) and
  global $C^\infty$ diffeomorphism proof (`contDiff_loopDoubledEvenCycleMap`,
  `bijective_loopDoubledEvenCycleMap`, `exists_smooth_inverse_loopDoubledEvenCycleMap`).
* `Papers.arxiv_2509_12943.EvenPeriod.SmoothCounterexample`: loop-doubled horizontal unit circles
  (`loopDoubledEvenCycleMap_isLoopDoubledPair`), period-`8` / period-`4` cycle structure, diagonal
  `8`-step Jacobian (`jacobianMatrix_loopDoubledEvenCycleMap_iterate_eight`), discrete attraction
  (`isDiscreteAttractingPt_loopDoubledEvenCycleMap_iterate_eight`), and refutation of the printed
  claim (`not_printedEvenPeriodClaim`).
* `Papers.arxiv_2509_12943.EvenPeriod.LineBundleMonodromy`: intrinsic `p`-step fiber monodromy
  multiplier (`IsLineBundleMap`, `lineBundleIterateMult`) on the shared `DoublingLineBundle`
  carrier, cylindrical monodromy positivity (`even_period_cylindrical_pos_monodromy`,
  `even_period_cylindrical_monodromy_ne_neg_one`), and Möbius `-1` monodromy sharpness
  (`circleRatShift`, `mobiusShiftBundleMap`, `even_period_mobius_neg_monodromy`).

## Source correspondence & errata

- Specification file: `main.tex`, Section 3.3 (`lines 372–385`).
- `PrintedEvenPeriodClaim` is refuted (`not_printedEvenPeriodClaim`): at even `p`, `(f^[p])`
  preserves each component of a loop-doubled pair (`isLoopDoubledPair_iterate_parity`) without
  forcing `(f^[p]) x₀ = x₀`. The sharp pre-bifurcation obstruction is positivity of the `p`-step
  fiber monodromy multiplier over a cylindrical doubling line bundle
  (`even_period_cylindrical_pos_monodromy`), contrasted with `-1` monodromy over the Möbius bundle
  (`even_period_mobius_neg_monodromy`).
-/
