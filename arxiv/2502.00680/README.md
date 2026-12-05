# Formalization of *Some structural complexity results for $\exists\mathbb R$* (`arXiv:2502.00680`)

This directory contains a complete Lean 4 (`v4.36.0`) formalization of Klaus Meer and Adrian Wurm,
*Some structural complexity results for $\exists\mathbb R$* (`arXiv:2502.00680`, CiE 2025, LNCS
15764, pp. 305–320), covering all compiled definitions, theorems, lemmas, propositions, examples,
and remarks in Sections 1–4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero new axioms.

## Source & Attribution

- **Title**: *Some structural complexity results for $\exists\mathbb R$*
- **Author(s)**: Klaus Meer, Adrian Wurm
- **Copyright**: Copyright © 2025 Klaus Meer, Adrian Wurm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00680 (`arXiv:2502.00680`); DOI: https://doi.org/10.1007/978-3-031-95908-0_22; CiE 2025, Lecture Notes in Computer Science 15764 (2025) 305-320
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Results

All 21 compiled items of `2025-CiE-structural-results-existsR.tex` (10 Definitions, 6 Theorems, 2
Lemmas, 1 Proposition, 1 Example, 1 Remark) are formalized in `namespace Papers.arxiv_2502_00680`
and exported by `Papers/arxiv_2502_00680.lean`:

| Source Item (`2025-CiE-structural-results-existsR.tex`) | Lean Declaration(s) (`Papers.arxiv_2502_00680.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`definition:qps-und-existr`, L143–154): `QPS⁰`, `∃ℝ`, `∃ℝ`-completeness | `QuadPoly`, `QPSInstance`, `QPS0`, `ExistsR`, `ExistsRComplete`, `QPS0_existsRComplete`, `ExistsR_subset_PSPACE` | `QPS.lean` |
| Definition 2 (L177–184): Constant-free BSS machines and Boolean parts `BP(P_R^0)`, `BP(NP_R^0)` | `BSSMachine`, `RationalBSSMachine`, `RealBSSMachine`, `PR0`, `NPR0`, `BP_PR0`, `BP_NPR0` | `BSS.lean` |
| Theorem 1 (`satz:npr0=existsR`, L194–196): `BP(NP_R^0) = ∃ℝ` | `BP_NPR0_eq_ExistsR`, `ExistsR_subset_BP_NPR0`, `NP_subset_ExistsR` | `BSSTheorem1.lean` |
| Definition 3 (L229–237): Relativized classes `∃ℝ^A`, `P_R^A`, `NP_R^A`, `PSPACE^A` | `PRWithOracle`, `NPRWithOracle`, `ExistsRWithOracle`, `PSPACEWithOracle` | `BSS.lean`, `PSPACEOracle.lean` |
| Theorem 2(a) (L248–257): `P^QBF = NP^QBF = ∃ℝ^QBF = PSPACE^QBF = PSPACE` | `PSPACEWithOracle_eq_PSPACE`, `ExistsRWithOracle_oracleQBF_eq_PSPACE`, `theorem2a` | `PSPACEOracle.lean` |
| Theorem 2(b) (L248–257): `∃ℝ^ℤ ≠ NP^ℤ` (`Hilbert10 ∈ ∃ℝ^ℤ`, `ℤ ∈ P`) | `oracleZ`, `oracleZ_TM_mem_P`, `Hilbert10_mem_ExistsRWithOracle_oracleZ`, `theorem2b` | `Relativization.lean`, `Hilbert10.lean` |
| Theorem 2(c) (L248–257): `P_R^ℤ ≠ NP_R^ℤ` (`ℚ · 2π ∈ NP_R^ℤ \ P_R^ℤ`) | `A_rat2pi`, `A_rat2pi_mem_NPRWithOracle_oracleZ`, `A_rat2pi_notMem_PRWithOracle_oracleZ`, `theorem2c` | `Relativization.lean` |
| Definition 4 (`R-structure`, L357–396): `ℝ`-structures | `RSignature`, `RStructure` | `DescriptiveComplexityDefs.lean` |
| Definition 5 (`definition:discrete-R-structure`, L413–420): Discrete `ℝ`-structures | `discreteSig`, `DiscreteRStructure` | `DescriptiveComplexityDefs.lean` |
| Definition 6 (L437–472): First-order logic `FO^0` | `FO0IdxTerm`, `FO0NumTerm`, `FO0Formula`, `FO0Formula.eval` | `DescriptiveComplexityDefs.lean` |
| Remark (L474–480): Linear-order definability of min, max, succ, and `k`-tuple order | `foIsMin`, `foIsMax`, `foIsSucc`, `foTupleLt`, `foTupleSucc`, `evalFO0_foTupleSucc` | `DescriptiveComplexityDefs.lean` |
| Definition 7 (L496–503): Second-order and existential second-order logic `SO^0`, `ESO^0` | `SO0Formula`, `ESO0Formula`, `DiscreteESO0` | `DescriptiveComplexityDefs.lean` |
| Example (L505–579): `QPS⁰` definable in `ESO^0` | `QPSIntSystem`, `qpsDiscreteStructure`, `qpsExampleESO0`, `qpsExampleESO0_iff` | `DescriptiveComplexityExample.lean` |
| Theorem 3 (`satz:dkt-fuer-exr`, L582–587): `∃ℝ = ESO^0` on discrete `ℝ`-structures | `ExistsR_eq_DiscreteESO0`, `theorem3_structures` | `DescriptiveComplexityESO.lean` |
| Definitions 8–9 (L650–674): Fixed-point operator `Z^∞` and logic `FFP^0` / `FP^0` | `fpIter`, `fpFixpoint`, `FFP0Term`, `FFP0`, `FFP0Total`, `FP0`, `PolyTimeBSSPartialFunc`, `PolyTimeBSSFunc` | `DescriptiveComplexityFPDefs.lean` |
| Theorem 4 (`satz:dkt-fuer-prn`, L677–682): `FFP^0 = PolyTimeBSSPartialFunc` and `FP^0 = BP(P_R^0)` | `FFP0_eq_PolyTimeBSSPartialFunc`, `FFP0Total_eq_PolyTimeBSSFunc`, `FP0_eq_BP_PR0` | `DescriptiveComplexityFP.lean`, `DescriptiveComplexityFPBSS.lean` |
| Theorem 5 (`Satz:Ladner`, L702–704): Ladner-type intermediate problem in `∃ℝ \ NP` | `theorem5_ladner` | `Ladner.lean` |
| Definition 10 (`definition:L(a)`, L728–748): Exponential-gap sequences and `L(a)` | `HasExpGap`, `HasTimeGap`, `langOfSeq`, `PolyTimeMaxIndex` | `Ladner.lean` |
| Lemma 1 (`lemma:L(a)notcomplete`, L754–769): Non-completeness of `L(a), L(b)` (see notes) | `verbatim_lemma1_rule_counterexample`, `langOfSeq_right_mem_P_of_reducible`, `langOfSeq_left_mem_P_of_reducible`, `not_ExistsRComplete_of_hasTimeGap` | `Ladner.lean` |
| Lemma 2 (`lemma:L(a)-in-exr`, L795–805): `L(a), L(b) ∈ ∃ℝ` under condition (ii) | `langOfSeq_mem_ExistsR` | `Ladner.lean` |
| Proposition 1 (L817–848): Uniform existential real formulas for `QPS⁰` and `NP` | `ExistentialRealFormula`, `bssToExistentialRealFormula`, `proposition1a`, `proposition1b`, `proposition1b_of_ntm` | `LadnerProp1.lean` |
| Theorem 6 (L899–911): Incomparable intermediate problems `L(a), L(b) ∈ ∃ℝ \ NP` (see notes) | `verbatim_step42_excludes_witness`, `theorem6_repaired` | `Ladner.lean` |

## Upstream Libraries Reused

This formalization builds directly on `Mathlib` and `CslibFrontier` (`Cslib`):
- **Real arithmetic & quantifier elimination (`∃ℝ ⊆ PSPACE`)**: `Cslib.Logic.RealArithmetic.Term`,
  `Formula`, `encTerm`, `encFormula`, `termTokensDecoder`, `formulaTokensDecoder`, and
  `Cslib.Complexity.mem_PSPACE_existentialRealFormula`.
- **Complexity classes, oracle collapse & Ladner's theorem**: `Cslib.Complexity.P`, `NP`, `PSPACE`,
  `EXP`, `DTIME`, `PWithOracle`, `NPWithOracle`, `PWithOracle_image_TQBF_eq_NPWithOracle`,
  `NPWithOracle_image_TQBF_eq_PSPACE`, `exists_mem_P_ite_notMem` (Ladner's theorem),
  `recursivelyPresentable_NP`, and `closedUnderFiniteVariation_P`/`NP`.
- **Multi-tape Turing machines & polynomial-time computability**: `Turing.MultiTapeTM`,
  `MultiTapeNTM`, `MultiTapePTM`, `ComputableInPolyTime`, `ComputableInO.iterate`, and
  `encBits`, `encUnary`, `encNat`, `encIntBin`, `encRat`, `encPair`, `encList`.

## Module Organization

- **Section 1 (`QPS⁰`, BSS machines, Theorem 1)**: `QPS.lean`, `BSS.lean`, `BSSArithLayout.lean`,
  `BSSArithDefs.lean`, `BSSArithSound.lean`, `BSSArith.lean`, `BSSArithPolyTime.lean`,
  `BSSTMSimCore.lean`, `BSSTMSimOps.lean`, `BSSTMSim.lean`, `BSSBytecodeDefs.lean`,
  `BSSBytecodeOps.lean`, `BSSBytecode.lean`, `BSSTheorem1.lean`.
- **Section 2 (Relativization & Theorem 2)**: `DiophantineBits.lean`, `DiophantineTMDefs.lean`,
  `DiophantineTMSound.lean`, `DiophantineTM.lean`, `Hilbert10.lean`, `PSPACEOracle.lean`,
  `Relativization.lean`.
- **Section 3 (Descriptive Complexity, Example, Theorems 3 & 4)**: `DescriptiveComplexityDefs.lean`,
  `DescriptiveComplexityExample.lean`, `DescriptiveComplexityESOToQPSCore.lean`,
  `DescriptiveComplexityESOToQPSSound.lean`, `DescriptiveComplexityESOToQPS.lean`,
  `DescriptiveComplexityESOSimDefs.lean`, `DescriptiveComplexityESOSimSound.lean`,
  `DescriptiveComplexityESO.lean`, `DescriptiveComplexityFPDefs.lean`,
  `DescriptiveComplexityFPBSSDefs.lean`, `DescriptiveComplexityFPBSS.lean`, `OptBytecodeDefs.lean`,
  `OptBytecodeOps.lean`, `OptBytecodeBodies.lean`, `OptBytecode.lean`,
  `DescriptiveComplexityFPCompile.lean`, `DescriptiveComplexityFP.lean`.
- **Section 4 (Ladner-type Theorems, Proposition 1, Lemmas 1–2, Theorems 5 & 6)**:
  `LadnerProp1.lean`, `Ladner.lean`.
- **Root export & non-vacuity witnesses**: `Papers/arxiv_2502_00680.lean`.

## Formalization Notes

Three minor technical details arise in Section 4 of `arXiv:2502.00680`
(`2025-CiE-structural-results-existsR.tex`) when formalized at full precision; each has a
compiling witness and a sharp repaired theorem in `Papers/arxiv_2502_00680/Ladner.lean` under
standard Lean axioms:

1. **Lemma 1 (`lemma:L(a)notcomplete`, `2025-CiE-structural-results-existsR.tex:754–769`) —
   decision rule and gap rate**:
   - In the proof (`L761–767`), a polynomial-time reduction `f` from `L(b)` to `L(a)` is combined
     with the literal rule "accept `x` iff `|f(x)| ≤ log |x|` and `f(x) ∈ QPS⁰`". Because `f` may
     map an inactive-band input `x ∉ L(b)` to a short solvable instance `f(x) ∈ QPS⁰ \ L(a)`
     (outside the active bands of `a`), that literal rule can produce false positives. This is
     witnessed by `Papers.arxiv_2502_00680.verbatim_lemma1_rule_counterexample`. Conditioning on
     both `x` lying in an active band of `b` and `f(x)` lying in a strictly earlier (or same-index)
     active band of `a` (checked via `PolyTimeMaxIndex`) eliminates false positives.
   - In addition, `QPS0 ∈ PSPACE ⊆ EXP = ⋃ k, DTIME(2^{m^k})`, so running a deterministic `PSPACE`
     decision procedure on an input of length `m ≤ log n` takes `2^{(log n)^k}` time (which is
     quasipolynomial rather than polynomial for `k > 1`). Strengthening the gap condition from
     `2^{a_{2i+1}} ≤ b_{2i}` to `HasTimeGap T a b` (`T(a_{2i+1}) ≤ b_{2i}` and
     `T(b_{2i+1}) ≤ a_{2i+2}` for a monotone deterministic time bound `T` with `QPS0 ∈ DTIME(T)`
     and `2^m ≤ T(m)`, which implies `HasExpGap a b`), together with `PolyTimeMaxIndex a` and
     `PolyTimeMaxIndex b`, yields a faithful polynomial-time decision procedure in
     `langOfSeq_right_mem_P_of_reducible`, `langOfSeq_left_mem_P_of_reducible`, and
     `not_ExistsRComplete_of_hasTimeGap`.
2. **Lemma 2 (`lemma:L(a)-in-exr`, `2025-CiE-structural-results-existsR.tex:795–805`) — parity slip
   in prose proof**:
   - Under the paper's 1-indexed Definition 10(b), `L(a)` restricts `QPS⁰` to intervals
     `[a_{2i-1}, a_{2i})`, where the maximal index `j` with `a_j ≤ |x|` is *odd*, whereas the prose
     proof at `L800–803` writes "even (`j = 2j'`)" for acceptance and "odd" for rejection. The
     statement of Lemma 2 itself is valid and proved directly (using 0-indexed active bands
     `[a(2i), a(2i+1))`, where the maximal index is even) in `langOfSeq_mem_ExistsR`.
3. **Theorem 6 (`2025-CiE-structural-results-existsR.tex:877, 894`) — half-open endpoint boundary
   in Steps (2.2)/(4.2)**:
   - When the construction discovers a disagreeing witness `x` of length `k = n` at step `n` and
     sets the closing endpoint `a_{2i+2} := n`, the half-open active band `[a_{2i+1}, a_{2i+2})`
     excludes length `n` itself (`verbatim_step42_excludes_witness`). Searching over words `word j`
     with `j < n` (whose length satisfies `(word j).length < j + 1 ≤ n`) ensures the witness
     strictly precedes the closing endpoint `n`, yielding the complete 4-phase delayed
     diagonalization proof in `Papers.arxiv_2502_00680.theorem6_repaired`.
