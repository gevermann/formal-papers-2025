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

public import Papers.arxiv_2509_12943.KamiyamaMobius.Map
public import Papers.arxiv_2509_12943.KamiyamaMobius.Engine
public import Papers.arxiv_2509_12943.KamiyamaMobius.Certifiers
public import Papers.arxiv_2509_12943.KamiyamaMobius.ChainCertifiers
public import Papers.arxiv_2509_12943.KamiyamaMobius.Orbits
public import Papers.arxiv_2509_12943.KamiyamaMobius.TransitionOrbits
public import Papers.arxiv_2509_12943.KamiyamaMobius.PostDoublingOrbits
public import Papers.arxiv_2509_12943.KamiyamaMobius.QuasiperiodicOrbits

/-!
# Möbius Length Doubling in the 3D Kamiyama Map

Umbrella module re-exporting the definitions, spectral analysis, O(1)-depth checkpointed interval
certifiers, Erratum 3 obstruction results, and certified Section 5.3 / 5.4 numerical proofs for the
3D Möbius Kamiyama map (`kamiyamaMobiusMap`, matching Kamiyama et al. 2014) and its verbatim
printed variant (`kamiyamaMobiusMapPrinted`, Eq. (3) of Section 4.2).

## Submodules

* `Papers.arxiv_2509_12943.KamiyamaMobius.Map`: `kamiyamaMobiusMap`, `kamiyamaMobiusMapPrinted`,
  $C^\infty$ smoothness, coordinate Jacobians, determinants, origin linearizations
  (Neimark–Sacker vs. printed trace-zero reflection obstruction), `cofactorVec01`, and
  `interleavedOrbit10`.
* `Papers.arxiv_2509_12943.KamiyamaMobius.Engine`: `KamiyamaMobIvCoeffs` parameter verification
  (via `ivCosSinDegFast`) and stepwise map/Jacobian propagators on `ScaledInterval`,
  `ScaledVec3`, and `ScaledMat3` (`CertifiedOrbits.Basic`).
* `Papers.arxiv_2509_12943.KamiyamaMobius.Certifiers`: 6-node spectral/Krawczyk certifiers and
  O(1)-depth stepwise periodic-orbit certifiers (`certify_kamiyamaMob5_stepChain`,
  `certify_kamiyamaMob10_stepChain`).
* `Papers.arxiv_2509_12943.KamiyamaMobius.ChainCertifiers`: 10-point resonant and $N$-point
  quasiperiodic Möbius doubling-chain holonomy certifiers and MVT fixed-point exclusion on
  `kamiyamaMobiusMapPrinted`.
* `Papers.arxiv_2509_12943.KamiyamaMobius.Orbits`: Point A certified periodic orbits
  (`kamiyamaMobA_P5`, `kamiyamaMobA_Q5`), Gardini–Sushko counterexample
  (`kamiyamaMobA_gardiniSushko_counterexample`), and Erratum 3 nonlinear period-5 exclusion
  (`kamiyamaMobiusMapPrinted_no_P5_near_kamiyamaMobA_P5`).
* `Papers.arxiv_2509_12943.KamiyamaMobius.TransitionOrbits`: Point B intermediate
  saddle-doubles-first transition orbits (`kamiyamaMobB_P5`, `kamiyamaMobB_Q5`,
  `kamiyamaMobB_Q10`).
* `Papers.arxiv_2509_12943.KamiyamaMobius.PostDoublingOrbits`: Point C post-doubling regime
  (`kamiyamaMobC_P5`, `kamiyamaMobC_Q5`, `kamiyamaMobC_P10`, `kamiyamaMobC_Q10`).
* `Papers.arxiv_2509_12943.KamiyamaMobius.QuasiperiodicOrbits`: Section 5.4 quasiperiodic Möbius
  sample chain (`kamiyamaMobQ_chainX0`, `kamiyamaMobQ_mobiusSampleChain`).

## Source correspondence

* Specification file: `main.tex`.
* Section 4.2 (Eq. (3)): `KamiyamaMobius.Map`,
  `kamiyamaMobiusMapPrinted_no_P5_near_kamiyamaMobA_P5`.
* Section 5.3 (Fig. 11(a)–(d), resonant Möbius length doubling): `KamiyamaMobius.Orbits`,
  `KamiyamaMobius.TransitionOrbits`, `KamiyamaMobius.PostDoublingOrbits`.
* Section 5.4 (Fig. 12(a),(b), quasiperiodic Möbius length doubling):
  `KamiyamaMobius.QuasiperiodicOrbits`.

## Formalization Notes

* Erratum 3: `main.tex` Eq. (3) prints
  `- R \cos\theta \cdot y_n` instead of `+ R \cos\theta \cdot y_n`. `KamiyamaMobius.Map`
  proves that the printed planar block at `0` has trace `0`, determinant `-R^2 \cos(2\theta)`,
  and only real or purely imaginary eigenvalues at `E = 0`; `KamiyamaMobius.Orbits` further
  excludes any period-5 fixed point in the radius-`10⁻²` ball around `kamiyamaMobA_P5X0`.
-/
