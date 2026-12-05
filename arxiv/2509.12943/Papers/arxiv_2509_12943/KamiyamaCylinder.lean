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

public import Papers.arxiv_2509_12943.KamiyamaCylinder.Map
public import Papers.arxiv_2509_12943.KamiyamaCylinder.IntervalFunctions
public import Papers.arxiv_2509_12943.KamiyamaCylinder.Certifiers
public import Papers.arxiv_2509_12943.KamiyamaCylinder.ResonantOrbits
public import Papers.arxiv_2509_12943.KamiyamaCylinder.SaddleFocusOrbits

/-!
# Cylindrical Loop Doubling in the 3D Kamiyama Map

Umbrella module re-exporting the cylindrical Kamiyama map (`kamiyamaCylinderMap`, Eq. (4) of
Section 4.2), fast scaled interval arithmetic, O(1)-depth checkpointed interval certifiers, and
rigorous Section 5.1 & Section 5.5 orbit certifications under standard Lean axioms.

## Submodules

* `Papers.arxiv_2509_12943.KamiyamaCylinder.Map`: `kamiyamaCylinderMap`, $C^\infty$ smoothness,
  coordinate Jacobians, invariant plane `{p | p 2 = 0}` at `D = 0`, odd-period rigidity, half-space
  swapping and `f^[2]`-invariance for `C < 0`, and exact $2 \times 2$ Cramer doubling eigenvectors.
* `Papers.arxiv_2509_12943.KamiyamaCylinder.IntervalFunctions`: shallow balanced-tree
  `ScaledInterval` arithmetic (`kcExpFast`, `kcTanhFast`) at scale `10 ^ 22`.
* `Papers.arxiv_2509_12943.KamiyamaCylinder.Certifiers`: kernel-decidable Krawczyk,
  non-periodicity, 6-node charpoly, focus-node/focus-saddle, 5-cycle orbit holonomy, and 10-point
  cylindrical doubling-chain certifiers and soundness proofs.
* `Papers.arxiv_2509_12943.KamiyamaCylinder.ResonantOrbits`: Section 5.1 (Fig. 8) certified
  resonant periodic orbits (`kamiyamaCylA_P5`, `kamiyamaCylA_Q5`), Gardini–Sushko counterexample
  (`kamiyamaCylA_gardiniSushko_counterexample`), and post-bifurcation off-plane period-10 orbits
  (`kamiyamaCylC_P5`, `kamiyamaCylC_Q5`, `kamiyamaCylC_P10`, `kamiyamaCylC_Q10`).
* `Papers.arxiv_2509_12943.KamiyamaCylinder.SaddleFocusOrbits`: Section 5.5 (Fig. 14) certified
  saddle-focus orbits (`kamiyamaCylSF_A_P5`, `kamiyamaCylSF_A_Q5`), smooth invariant curve
  obstruction (`kamiyamaCylSF_A_P5_no_smooth_invariant_curve`), 5-cycle and 10-point cylindrical
  eigenvector holonomy (`kamiyamaCylSF_A_orbitChain5`, `kamiyamaCylSF_A_eigChain10`), and
  post-bifurcation orbits (`kamiyamaCylSF_C_P5`, `kamiyamaCylSF_C_Q5`, `kamiyamaCylSF_C_P10`,
  `kamiyamaCylSF_C_Q10`).

## Source correspondence

* Specification file: `main.tex`.
* Section 4.2, Eq. (4): `KamiyamaCylinder.Map`.
* Section 5.1 (Fig. 8): `KamiyamaCylinder.ResonantOrbits`.
* Section 5.5 (Fig. 14): `KamiyamaCylinder.SaddleFocusOrbits`.

## Formalization Notes

None.
-/
