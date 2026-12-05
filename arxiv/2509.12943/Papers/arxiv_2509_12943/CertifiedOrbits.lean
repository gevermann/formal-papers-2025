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

public import Papers.arxiv_2509_12943.CertifiedOrbits.Basic
public import Papers.arxiv_2509_12943.CertifiedOrbits.Spectral

/-!
# Certified Interval Arithmetic and Spectral Certifiers for 3D Maps

Umbrella module re-exporting `CertifiedOrbits.Basic` (fixed-scale $10^{-22}$ arithmetic on
`PaperLib.Data.Rat.Interval.ScaledInterval`, degree-8 trigonometric enclosures, `ScaledVec3`,
`ScaledMat3`, Krawczyk existence/uniqueness, MVT exclusion, and shared `Fin`/period/chain
helpers) and `CertifiedOrbits.Spectral` (cubic `charpoly`, Cayley–Routh–Hurwitz 3D attraction,
4- and 6-node real multiplier isolation, and block-focus certifiers) under standard Lean axioms.

## Submodules

* `Papers.arxiv_2509_12943.CertifiedOrbits.Basic`
* `Papers.arxiv_2509_12943.CertifiedOrbits.Spectral`

## Source correspondence

* Rigorous numerical verification supporting Sections 4 and 5 of S. Biswas, S. Banerjee,
  V. Avrutin, I. Sushko, *Doubling bifurcations of invariant closed curves in 3D maps*,
  `arXiv:2509.12943v1`.

## Formalization Notes

None.
-/
