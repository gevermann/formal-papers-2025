module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.BranchingPrograms
public import Papers.lipics_itcs_2025_54.Subfunctions
public import Papers.lipics_itcs_2025_54.SubfunctionStructure
public import Papers.lipics_itcs_2025_54.SubfunctionStructureClauses
public import Papers.lipics_itcs_2025_54.TopOrder
public import Papers.lipics_itcs_2025_54.NeighborStructure
public import Papers.lipics_itcs_2025_54.TripletStructure
public import Papers.lipics_itcs_2025_54.LastTripletSetup
public import Papers.lipics_itcs_2025_54.LastTriplet
public import Papers.lipics_itcs_2025_54.Theorem11
public import Papers.lipics_itcs_2025_54.ETHLowerBounds
public import Papers.lipics_itcs_2025_54.OneNBPReductions
public import Papers.lipics_itcs_2025_54.OneNBPLowerBound
public import Papers.lipics_itcs_2025_54.BPEncodings
public import Papers.lipics_itcs_2025_54.Partial2BPReduction
public import Papers.lipics_itcs_2025_54.Partial2BPPolyTime
public import Papers.lipics_itcs_2025_54.PartialCompressionNP
public import Papers.lipics_itcs_2025_54.CompressionHardness

/-!
# Partial Minimum Branching Program Size Problem Is ETH-Hard (`lipics-itcs-2025-54`)

Root umbrella module exporting the Lean 4 formalization of *Partial Minimum Branching Program
Size Problem Is ETH-Hard* by Ludmila Glinskih □ © (LIPIcs ITCS 2025,
`doi:10.4230/LIPIcs.ITCS.2025.54`):

* **Branching-program models & preliminary separations** (`BranchingPrograms`): `nonSinkSize`,
  once-appearance (`IsOnceAppearance`, oaBP), read-`k` (`IsReadK`), `ExistsOBDD`, collapse to
  oaBP, **Proposition 6** (`proposition6_readOnceFormula_to_oaBP`), **Proposition 7**
  (`proposition7_oaBP_not_readOnceFormula`), and partial BPs (`PartialBP`).
* **Structural equivalence of `(n × n)`-BPIS and `3n`-node oaBPs** (`Subfunctions` through
  `Theorem11`): **Lemmas 12–20**, **Claims 21–25**, and **Theorem 11**
  (`theorem11_bpis_iff_oaBP`, `theorem11_bpis_iff_bp_le`).
* **ETH hardness** (`ETHLowerBounds`): **Theorem 8** (`theorem8_bpis_eth`), **Theorem 9 /
  Theorem 1** (`theorem1_partialMBPSP_eth`, `theorem9_partialMBPSP_eth_encBinary`,
  `theorem1_partialMBPSP_eth_tableSize`), and **Corollaries 3 & 26**
  (`corollary26_collapsesToOaBP_eth`, `corollary3_bp_eth`, `corollary3_obdd_eth`,
  `corollary3_readK_eth`).
* **Unconditional `1-NBP` lower bounds** (`OneNBPReductions`, `OneNBPLowerBound`):
  **Corollaries 4 & 27** (`corollary27_collapsesToOaBP_oneNBP`, `corollary4_mbpsp_oneNBP`,
  `corollary4_obdd_oneNBP`, `corollary4_readK_oneNBP`).
* **`NP`-hardness and `coNP`-hardness of BP compression** (`BPEncodings` through
  `CompressionHardness`): **Corollary 28** (`partialRead2BPToOaBP_npHard`,
  `partialBPToOaBP_npHard`), **Proposition 29** (`ThreeSATFour_npComplete`), **Corollary 30**
  (`read4BPConstantCompression_coNPHard`, `bpCompression_coNPHard`), and **Corollary 5**
  (`partialBPCompression_npHard`, `partialBPCompression_coNPHard`,
  `corollary5_partialBPCompression_np_and_coNP_hard`).
-/

namespace Papers.lipics_itcs_2025_54

end Papers.lipics_itcs_2025_54
