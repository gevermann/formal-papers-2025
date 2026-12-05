module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Basic
public import Papers.lipics_mfcs_2025_17.QuantumBase
public import Papers.lipics_mfcs_2025_17.QuantumCombinators
public import Papers.lipics_mfcs_2025_17.Sensitivity
public import Papers.lipics_mfcs_2025_17.BallAndTribes
public import Papers.lipics_mfcs_2025_17.Monotone
public import Papers.lipics_mfcs_2025_17.Mux
public import Papers.lipics_mfcs_2025_17.MuxQuantum
public import Papers.lipics_mfcs_2025_17.TreeSize
public import Papers.lipics_mfcs_2025_17.LimitedUncertainty

/-!
# Sensitivity and Query Complexity Under Uncertainty (`lipics-mfcs-2025-17`)

Root re-export module for the Lean 4 formalization of *Sensitivity and Query Complexity Under
Uncertainty* (Deepu Benson $$ へ술, MFCS 2025, LIPIcs 2025).

## Module Structure

- `Basic`: Kleene 3-valued inputs (`Value`), hazard-free extensions (`hfExt`), ternary decision
  trees (`TernaryTree`), deterministic / limited-uncertainty / randomized query complexities
  (`complexityU`, `complexityUOn`, `randomizedComplexityU`), tree sizes (`treeSize`, `treeSizeU`),
  and uncertainty complexity measures (`sensitivityU`, `blockSensitivityU`,
  `certificateComplexityU`).
- `QuantumBase` & `QuantumCombinators`: Quantum value-query model over `ZMod 3`
  (`ComputesQuantumU`, `quantumComplexityU`), phase-oracle simulation, sequential composition,
  finite-workspace amplification, and classical-register controlled value-query algorithms.
- `Sensitivity`: Table 1, Theorem 1, Theorem 19, Observations 21–22, Lemma 23, Algorithm 1 /
  Theorem 24, Lemma 25 (Yao minimax), Theorem 26 (Ambainis adversary), Lemma 27, and Theorems 7/28.
- `BallAndTribes`: Theorem 11 (Hamming-ball uniqueness at radius `4 s` and sharper `2 s`),
  repaired Theorem 3, and the `tribesFun` counterexample (`theorem_3_linear_du_counterexample`).
- `Monotone`: Lemma 4 (`D_u`, `R_u`, `Q_u` equivalence for monotone functions) and Theorem 5
  (`mMUX` / `flippedMMUX` non-monotone separation).
- `Mux` & `MuxQuantum`: Multiplexer `MUX_n`, Theorem 29 (`D_{u, ≤ k}(MUX_n)`), and Theorem 6
  (`D`, `D_u`, `R_u`, `Q_u` bounds for `MUX_n`).
- `TreeSize` & `LimitedUncertainty`: Theorem 9 (`AND_n` tree size), Theorem 8 (`MUX_n` tree size),
  Theorem 10 (`2 size - 1 ≤ size_u ≤ 2^size - 1` + `PARITY_n` / `AND_n` tightness), Line-160
  threshold witness (`thresholdTwoK`), and Theorem 12 (limited-uncertainty bounds + `idBit1` `k = 0`
  witness).
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness instantiating main theorems on concrete non-degenerate Boolean
functions (`andFun 2`, `muxFun 1`, `parityFun 2`, `thresholdTwoK 1`, `idBit1`). -/
example :
    treeSize (andFun 2) = 3 ∧
      treeSizeU (andFun 2) = 7 ∧
      DecisionTree.complexity (muxFun 1) = 2 ∧
      complexityU (muxFun 1) = 3 ∧
      complexityUOn 0 (muxFun 1) = 2 ∧
      2 * 4 ^ 1 ≤ treeSizeU (muxFun 1) ∧
      treeSizeU (muxFun 1) ≤ 4 ^ 2 - 3 ^ 1 ∧
      treeSizeU (parityFun 2) = 2 * treeSize (parityFun 2) - 1 ∧
      6 ≤ treeSizeU (thresholdTwoK 1) ∧
      treeSize idBit1 = 2 ∧
      treeSizeUOn 0 idBit1 = 3 := by
  refine ⟨(theorem_9_treeSizeU_andFun 2).1, (theorem_9_treeSizeU_andFun 2).2,
    complexity_muxFun 1, complexityU_muxFun 1, ?_,
    (theorem_8_treeSizeU_muxFun 1).1, (theorem_8_treeSizeU_muxFun 1).2,
    (theorem_10_tightness 2).1, ?_, theorem_12_k0_counterexample.1,
    theorem_12_k0_counterexample.2.1⟩
  · simpa using theorem_29_muxFun_limited 1 0
  · simpa using line_160_witness (k := 1) (by decide)

/-- Non-vacuity witness for Theorem 3 counterexample (`tribesFun`) and Theorem 5 (`flippedMMUX`). -/
example :
    (∃ k, 2 * sensitivityU (tribesFun k) < complexityU (tribesFun k)) ∧
      (¬Monotone (flippedMMUX 1 (by decide)) ∧
        complexityU (flippedMMUX 1 (by decide)) ≤ 10) := by
  refine ⟨?_, ?_⟩
  · exact ⟨6, (theorem_3_linear_du_counterexample 2).2.2.2⟩
  · have h := flippedMMUX_not_monotone_and_complexityU_le 1 (by decide)
    exact ⟨h.1, by omega⟩

end Papers.lipics_mfcs_2025_17
