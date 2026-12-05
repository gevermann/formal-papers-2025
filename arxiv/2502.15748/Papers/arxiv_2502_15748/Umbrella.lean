module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.Preliminaries
public import Papers.arxiv_2502_15748.ZariskiTopology
public import Papers.arxiv_2502_15748.DimensionNoetherian
public import Papers.arxiv_2502_15748.LocalizationQuotients
public import Papers.arxiv_2502_15748.FundamentalRelations
public import Papers.arxiv_2502_15748.Functoriality
public import Papers.arxiv_2502_15748.Errata

/-!
# Zariski Topology of (Krasner) Hyperrings (`arXiv:2502.15748v1`)

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Reza Ameri and Behnam Afshar, *Zariski topology of (Krasner) hyperrings*
(`arXiv:2502.15748v1`).

## Module structure

- `Papers.«arxiv-2502.15748».Preliminaries`: Section 2 hyperring, hyperideal, and topological
  preliminaries (`def2_1_*`–`thm2_13_*`).
- `Papers.«arxiv-2502.15748».ZariskiTopology`: Section 3 Zariski topology on `Spec(R)` and
  `mSpec(R)`, basic opens `W(x)`, irreducibility, and connectedness (`rem3_2_*`–`rem3_20_*`).
- `Papers.«arxiv-2502.15748».DimensionNoetherian`: Section 3 height, Krull dimension, `T₁`/`T₂`
  characterizations, compactness, Artinian/Noetherian equivalence, irreducible components, and
  local hyperrings (`def3_21_*`–`thm3_30_*`).
- `Papers.«arxiv-2502.15748».LocalizationQuotients`: Section 3 localization `S⁻¹R` and quotient
  hyperrings `R / G` (`rem3_32_*`–`ex3_38_*`).
- `Papers.«arxiv-2502.15748».FundamentalRelations`: Section 4 fundamental equivalence `γ*`,
  lattice isomorphism `𝒮ℛ(R) ≃o {I // γ*(0) ≤ I}`, prime/primitive relations, and the 8-element
  example (`def4_1_*`–`ex8_summary`).
- `Papers.«arxiv-2502.15748».Functoriality`: Section 4 functoriality of `Spec(-)` and `γ*`
  (`thm4_3_*`–`thm4_8_*`) and Section 5 topology and functoriality on prime strongly regular
  relations `V_R` (`sec5_*`).
- `Papers.«arxiv-2502.15748».Errata`: Machine-checked counterexamples and sharp repairs for
  Remark `\ref{iii-6}`, Corollary `\ref{iii-14}`, Theorem `\ref{iii-16}`,
  Proposition `\ref{iii-33}`, Proposition `\ref{iii-34}`, and Theorem `\ref{iv-6}`(ii).
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

end Papers.arxiv_2502_15748
