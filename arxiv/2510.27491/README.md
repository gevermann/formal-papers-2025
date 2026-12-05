# Coresets for Farthest Point Problems in Hyperbolic Space (`arXiv:2510.27491`)

Lean 4 (`v4.36.0`) formalization of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, zero `admit`, and zero custom axioms.

## Source & Attribution

- **Title**: *Coresets for Farthest Point Problems in Hyperbolic Space*
- **Author(s)**: Eunku Park, Antoine Vigneron
- **Copyright**: Copyright © 2025 Eunku Park, Antoine Vigneron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27491 (`arXiv:2510.27491`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2510_27491` and are exported via the root
module `Papers.arxiv_2510_27491` (`Papers/arxiv_2510_27491.lean`). The formalization reuses
canonical upstream carriers from `Mathlib` (`EuclideanSpace ℝ (Fin D)`, `Metric.gromovProduct`,
`InnerProductGeometry.angle`, `Real.arcosh`, `Real.artanh`), `TauCeti` (`TauCeti.IsGeodesicSegment`,
`TauCeti.IsGeodesicSpace`), and `Cslib` (`Cslib.Algorithms.Lean.TimeM`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_27491/PoincareBall.lean` | `D`-dimensional Poincaré ball `(𝔹^D, d_H)` (`PoincareBall D`), hyperboloid equivalence (`toHyperboloid` / `ofHyperboloid`), distance formulas Eqs. (1)–(3), Möbius translations `μ_h` (Proposition 1), explicit hyperbolic geodesics and uniqueness. |
| `Papers/arxiv_2510_27491/SmallDiameter.lean` | Farthest points `f_P(q)`, finite point-set diameter `diam(P)`, `Δ₁`, Lemma 2 (`lem:half`), Lemma 3 (`lem:smalldiameter1`), Proposition 4 (`prop:grid`), and Lemma 5 (`lem:small`, `O_D(n)`-time small-diameter coreset). |
| `Papers/arxiv_2510_27491/PoincareGeometry.lean` | Elementary inequalities Lemma 6 (`lem:Taylor`), angle-distance deficit Lemma 7 (`lem:theta`), bi-infinite ideal geodesic normal form and Lemma 8 (`lem:anglegeodesic`), and finite geodesic-segment angle bound Lemma 9 (`lem:anglegeodesic2`). |
| `Papers/arxiv_2510_27491/GromovHyperbolic.lean` | Gromov `δ`-hyperbolicity (`IsDeltaHyperbolic`, Eq. (4)) and thin triangles (`IsThinTriangle`, `AllTrianglesThin`), Propositions 10 & 14 (`(log 3)`-hyperbolicity and sharp `arcosh(3/2)`-thinness of `𝔹^D`), Lemma 11 & Corollary 12 (Chepoi et al.), Proposition 13 sharp `4δ` repair and `2δ` counterexample `TightSpanC5`, and midpoint proximity Lemmas 15 & 16. |
| `Papers/arxiv_2510_27491/LargeDiameter.lean` | Ball grid `ballNet`, circumscribed-box radially projected sphere net `sphereNet`, cone partition, Lemma 17 (`lem:far`, `O_D(n / ε^D)`-time large-diameter coreset), Theorem 18 (`th:faralgo`, unified additive and multiplicative coreset), and concrete non-degenerate witnesses in `𝔹^2`. |

## Result Index

Every compiled theorem, proposition, lemma, and corollary in `main.tex`
(18 numbered items) is formalized 1-to-1:

| Source item (`main.tex`) | Label | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Proposition 1 (L255–260) | `prop:translation` | `proposition_translation` | `PoincareBall` |
| Lemma 2 (L273–275) | `lem:half` | `lemma_half`, `farthest_dist_ge_half_delta1` | `SmallDiameter` |
| Lemma 3 (L288–293) | `lem:smalldiameter1` | `lemma_smalldiameter1`, `lemma_smalldiameter1_le`, `lemma_smalldiameter1_strict_lt_counterexample` | `SmallDiameter` |
| Proposition 4 (L314–317) | `prop:grid` | `proposition_grid` | `SmallDiameter` |
| Lemma 5 (L337–347) | `lem:small` | `lemma_small`, `smallDiameterCoreset`, `smallDiameterCoresetAlgo` | `SmallDiameter` |
| Lemma 6 (L357–362) | `lem:Taylor` | `lemma_taylor_a`, `lemma_taylor_b`, `lemma_taylor_c`, `lemma_taylor_d` | `PoincareGeometry` |
| Lemma 7 (L372–375) | `lem:theta` | `lemma_theta` | `PoincareGeometry` |
| Lemma 8 (L438–443) | `lem:anglegeodesic` | `lemma_anglegeodesic` | `PoincareGeometry` |
| Lemma 9 (L469–475) | `lem:anglegeodesic2` | `lemma_anglegeodesic2`, `lemma_anglegeodesic2_le`, `lemma_anglegeodesic2_sharp`, `lemma_anglegeodesic2_strict_lt_counterexample` | `PoincareGeometry` |
| Proposition 10 (L508–510) | `prop:HDhyperbolicity` | `proposition_HDhyperbolicity` | `GromovHyperbolic` |
| Lemma 11 (L520–523) | `lem:Chepoi` | `lemma_chepoi` | `GromovHyperbolic` |
| Corollary 12 (L542–545) | `cor:Chepoi` | `corollary_chepoi` | `GromovHyperbolic` |
| Proposition 13 (L576–579) | `prop:thintriangles` | `proposition_thintriangles_four_delta`, `proposition_thintriangles_two_delta_counterexample` | `GromovHyperbolic` |
| Proposition 14 (L583–585) | `prop:HDthin` | `proposition_HDthin`, `poincareBall_triangles_arcosh_three_halves_thin` | `GromovHyperbolic` |
| Lemma 15 (L593–599) | `lem:farthest:main` | `lemma_farthest_main`, `exists_param_diam_half_sub_delta` | `GromovHyperbolic` |
| Lemma 16 (L642–650) | `lem:farthest2` | `lemma_farthest2`, `lemma_farthest2_poincareBall` | `GromovHyperbolic` |
| Lemma 17 (L743–754) | `lem:far` | `lemma_far`, `largeDiameterCoreset`, `largeDiameterCoresetAlgo` | `LargeDiameter` |
| Theorem 18 (L763–774) | `th:faralgo` | `theorem_faralgo`, `coresetAlgo` | `LargeDiameter` |

## Formalization Notes

Three minor statement-level discrepancies in the source preprint (`arXiv:2510.27491`) were
identified during formalization and resolved with compiling witnesses and sharp repairs; none
affect the validity of the main coreset theorems (Lemmas 5 and 17, Theorem 18):

1. **Proposition 13 (`prop:thintriangles`, `main.tex:576–579`, `arXiv:2510.27491`) — thinness
   constant `2δ` vs. sharp `4δ`**:
   Under Equation (4) (`(u | w)_t ≥ min{(u | v)_t, (v | w)_t} - δ`), the preprint states that every
   geodesic triangle in a geodesic `δ`-hyperbolic metric space is `2δ`-thin. As noted by Gromov
   (1987, Prop. 6.3C) and Bridson–Haefliger (Ch. III.H, Prop. 1.22), the sharp general bound is
   `4δ`-thin rather than `2δ`-thin. We formalize both:
   - The sharp repair `Papers.arxiv_2510_27491.proposition_thintriangles_four_delta` proving
     `AllTrianglesThin X (4 * δ)` for every `δ`-hyperbolic metric space.
   - A compiling counterexample `Papers.arxiv_2510_27491.proposition_thintriangles_two_delta_counterexample`
     realizing the tight span (injective hull) `TightSpanC5` of the 5-cycle `C_5` as a geodesic
     `(1/2)`-hyperbolic metric space containing a geodesic triangle `[v₀, v₂, v₃]` with
     tripod-equivalent points `v₁ ∈ [v₀, v₂]` and `v₄ ∈ [v₀, v₃]` at distance `2 = 4δ > 1 = 2δ`.
   No downstream results in the paper depend on Proposition 13: Proposition 14 proves
   `(log 3)`-thinness (in fact sharp `arcosh(3/2)`-thinness) of `𝔹^D` directly, and Lemmas 15–16
   accept `δ` and `δ'` as independent parameters.

2. **Lemma 3 (`lem:smalldiameter1`, `main.tex:288–293`, `arXiv:2510.27491`) — strict upper bound
   at `u = v`**:
   The strict inequality `d_H(u, v) < 76 ‖u - v‖` holds for all distinct `u ≠ v` in `B_H(O, Δ₁)`
   (`Papers.arxiv_2510_27491.lemma_smalldiameter1`), whereas at `u = v` both sides vanish
   (`Papers.arxiv_2510_27491.lemma_smalldiameter1_strict_lt_counterexample`). The non-strict
   inequality `d_H(u, v) ≤ 76 ‖u - v‖` holds unconditionally for all `u, v ∈ B_H(O, Δ₁)`
   (`Papers.arxiv_2510_27491.lemma_smalldiameter1_le`) and suffices for Proposition 4 and Lemma 5.

3. **Lemma 9 (`lem:anglegeodesic2`, `main.tex:469–475`, `arXiv:2510.27491`) — strict bound at
   `β = 0` and notation typo**:
   When the geodesic segment `[u, v]` passes directly through the origin `O` (`β = 0`), the angle
   deficit is `ψ = π - ∠ u O v = 0`, so strict `ψ < 4πβ` fails (`0 < 0`), witnessed by
   `Papers.arxiv_2510_27491.lemma_anglegeodesic2_strict_lt_counterexample`. The strict inequality
   holds for all `0 < β < log 3` (`Papers.arxiv_2510_27491.lemma_anglegeodesic2`), while the
   non-strict form `ψ ≤ 4πβ` (`Papers.arxiv_2510_27491.lemma_anglegeodesic2_le`, derived from
   the sharper bound `ψ ≤ (5π / 4) β` in `lemma_anglegeodesic2_sharp`) holds for all `0 ≤ β < log 3`
   and is what Section 6 invokes. Line 472 also prints `ψ = π - ∠ p O q` where `u, v` are intended.

### Algorithmic Time Bounds

Time complexities for Proposition 1 (`mobiusToOriginAlgo`), Lemma 5 (`smallDiameterCoresetAlgo`),
Lemma 17 (`largeDiameterCoresetAlgo`), and Theorem 18 (`coresetAlgo`) are modeled using
`Cslib.Algorithms.Lean.TimeM ℕ`, tracking explicit real-RAM operation counts (`O_D(1)`, `O_D(n)`,
and `O_D(n / ε^D)` respectively). In particular, the Section 6 coreset achieves `O_D(n / ε^D)`
time unconditionally without assuming `O(1)`-time hashing.
