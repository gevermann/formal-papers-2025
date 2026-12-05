module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDefs
public import Papers.arxiv_2512_09374.OracleCatalyticZPP
public import Papers.arxiv_2512_09374.OracleCatalyticZPPNP
public import Papers.arxiv_2512_09374.OracleCatalyticDerandCore
public import Papers.arxiv_2512_09374.OracleCatalyticSAT
public import Papers.arxiv_2512_09374.OracleCatalyticDerand
public import Papers.arxiv_2512_09374.OracleCatalyticDerandZPP1

/-!
# Catalytic Logspace with Non-Adaptive Oracle Access (`oracle.tex`)

Public aggregator exporting the formalization of `oracle.tex`
under standard Lean axioms:

* `OracleCatalyticDefs`: `ZPPWithOracle`, `ZPPWithNP`, `ZPPWithNP1`, `ZPPWithNPLog`, `coMA`,
  `CLNonAdaptiveRounds`, `CLNonAdaptiveRoundsNP`, `CLNonAdaptiveRoundsStrong`, and complement
  closure (`compl_mem_CLNonAdaptiveRounds`).
* `OracleCatalyticZPP`: `CL^A_{k-round} ⊆ ZPP^A` (`thm:upper`) and
  `CL^{NP}_{k-round} ⊆ ZPP^{NP[O(k · log n)]}` (`cor:upper`), plus the stronger `inplaceFL`
  variant (Remark 1).
* `OracleCatalyticZPPNP`: `ZPP^{NP} ⊆ CL^{NP}_{poly-round}` / `CL^{NP}` baseline bounds.
* `OracleCatalyticSAT`: Unique-SAT reduction in `CL^{NP}_{2-round}` and
  `FSAT ∈ CL^{NP}_{2-round}` (`thm:fsat`), together with `oracle_uniqueSAT_q3_typo_witness`.
* `OracleCatalyticDerand` & `OracleCatalyticDerandZPP1`: `MA`, `BPP`, `coMA`, and
  `ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` (`oracle.tex:293-312`).
-/
