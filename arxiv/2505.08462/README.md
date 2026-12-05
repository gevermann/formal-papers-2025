# Short and Useful Quantum Proofs for Sublogarithmic-Space Verifiers

Lean 4 formalization of A. C. Cem Say, *Short and useful quantum proofs for sublogarithmic-space verifiers* (`arXiv:2505.08462`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Short and useful quantum proofs for sublogarithmic-space verifiers*
- **Author(s)**: A. C. Cem Say
- **Copyright**: Copyright © 2025 A. C. Cem Say (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08462 (`arXiv:2505.08462`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture / cited-theorem hypotheses (not kernel axioms):**
  - `Papers.arxiv_2505_08462.ETH_QMA` — the Exponential Time Hypothesis for `QMA`-complete problems (`main.tex:1056–1060`), taken explicitly as a hypothesis in `Papers.arxiv_2505_08462.thm_main` and `Papers.arxiv_2505_08462.thm_main_ceil`.
  - `InQMASPACEWithProofLen A (fun n => Nat.log 2 n + 1) (fun n => p.eval n)` — the existence of a logarithmic-space polynomial-time streaming quantum verifier for `A` (cited as Theorem 3 / `thm:sqma` from Kitaev–Shen–Vyalyi 2002 and Gharibian–Rudolph 2023, `main.tex:1034–1037`), taken explicitly as a hypothesis in `Papers.arxiv_2505_08462.padded_mem_QMASPACE_sublog` and `Papers.arxiv_2505_08462.padded_mem_QMASPACE_sublog_space`.

## Main Results Formalized

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def:qtm`, L989–1004): Quantum verifier 11-tuple with algebraic selective quantum operations | `Papers.arxiv_2505_08462.SelectiveQuantumOp`, `Papers.arxiv_2505_08462.QuantumVerifier`, `Papers.arxiv_2505_08462.QuantumVerifier.stepQState` |
| Definition 2 (`def:QMA`, L1021–1028): `QMASPACE(s(n))` | `Papers.arxiv_2505_08462.InQMASPACE`, `Papers.arxiv_2505_08462.InQMASPACEWithProofLen`, `Papers.arxiv_2505_08462.InQMASPACE.mono_of_le_mul_add` |
| Section 2 inclusions (`eq:qma`, L1041–1052): `MA ⊆ QMA`, `BQP ⊆ QMA`, `QMA ⊆ PP ⊆ PSPACE ⊆ EXP` | `Papers.arxiv_2505_08462.ma_subset_qma`, `bqp_subset_qma`, `qma_subset_pp`, `pp_subset_pspace`, `pspace_subset_exp`, `qma_subset_exp` (referencing `Cslib.Complexity`) |
| Section 2 ETH-QMA (L1056–1061) | `Papers.arxiv_2505_08462.IsSubexponential`, `PromiseBQTIME`, `PromiseMATIME`, `IsQMAComplete`, `ETH_QMA` |
| Section 2 Stearns–Hartmanis–Lewis (1965) (`L_S ∈ SPACE(log log n)`, L1065–1071) | `Papers.arxiv_2505_08462.shlLang`, `shlMachine`, `shlLang_decidable_loglog_space` |
| Section 3.1 (`eq:Lu`, `eq:lowtrack`, `def:F`, L1082–1124): `L_u`, padding predicates, and problem family `ℱ` | `Papers.arxiv_2505_08462.uWord`, `uLang`, `uLang_ssubset_shlLang`, `IsPadding`, `IsCeilPadding`, `padPromise`, `padPromiseCeil`, `FamilyF`, `FamilyFCeil` |
| Section 3.2 (`sec:V`, `eq:obs`, L1133–1150): `O(log n / log log n)`-space polynomial-time quantum verifier using `o(n)`-qubit proofs | `Papers.arxiv_2505_08462.padCheckMachine_spec`, `two_rpow_logb_div_logb_logb`, `sublogSpace_isLittleO_log`, `loglog_isLittleO_sublogSpace`, `padded_mem_QMASPACE_sublog`, `padded_mem_QMASPACE_sublog_space` |
| Section 3.3 (`fig:reduction`, `eq:ll`–`eq:son`, L1166–1208): Deterministic padding reduction and subexponential runtime | `Papers.arxiv_2505_08462.stage1`, `stage2`, `stage2_spec`, `stage2_minimal`, `footnote_ineq`, `padReduce`, `padReduce_isPadding`, `poly_padReduceLen_isSubexponential`, `padReduce_computableInO_subexp` |
| Theorem 5 (`thm:main`, L1157–1208): Under `ETH-QMA`, neither `BQP` nor `MA` contains any member of `ℱ` | `Papers.arxiv_2505_08462.padPromise_mem_PromiseBQP_imp_subexp_BQTIME`, `padPromise_mem_PromiseMA_imp_subexp_MATIME`, `thm_main`, `thm_main_ceil` |
| Concrete non-vacuity witnesses | `Papers.arxiv_2505_08462.firstBitPromise_inQMASPACE`, `padded_firstBitPromise_mem_QMASPACE_sublog`, `exists_timeUniformCircuitFamily_of_uniform` |

## Module Structure

- [`Papers/arxiv_2505_08462.lean`](Papers/arxiv_2505_08462/): Umbrella export module.
- [`Papers/arxiv_2505_08462/BinaryPadding.lean`](Papers/arxiv_2505_08462/BinaryPadding.lean): Binary counter words `shlWord` / `uWord`, padding predicates `IsPadding` / `IsCeilPadding`, Figure 1 reduction `padReduce`, and asymptotic bounds.
- [`Papers/arxiv_2505_08462/CounterMachine.lean`](Papers/arxiv_2505_08462/CounterMachine.lean) and [`CounterMachineCompiler.lean`](Papers/arxiv_2505_08462/CounterMachineCompiler.lean): Four-counter machine model and verified compilation to a two-way single-work-tape deterministic Turing machine.
- [`Papers/arxiv_2505_08462/QuantumVerifier.lean`](Papers/arxiv_2505_08462/QuantumVerifier.lean) and [`QuantumVerifierCompose.lean`](Papers/arxiv_2505_08462/QuantumVerifierCompose.lean): Definition 1 quantum verifier model, exact density-matrix semantics, Definition 2 `QMASPACE`, and sequential classical-quantum machine composition.
- [`Papers/arxiv_2505_08462/ShlCore.lean`](Papers/arxiv_2505_08462/ShlCore.lean) and [`ShlMachine.lean`](Papers/arxiv_2505_08462/ShlMachine.lean): Stearns–Hartmanis–Lewis (1965) `O(log log n)`-space deterministic verifier for `L_S`.
- [`Papers/arxiv_2505_08462/PaddingMachine.lean`](Papers/arxiv_2505_08462/PaddingMachine.lean): Section 3.2 `O(log n / log log n)`-space padding checker and composed quantum verifier for `padPromiseCeil A`.
- [`Papers/arxiv_2505_08462/ReductionComputability.lean`](Papers/arxiv_2505_08462/ReductionComputability.lean): Subexponential Turing-machine computability of `padReduce` and explicit `{NOT, CNOT}` preparation circuit `prepGates`.
- [`Papers/arxiv_2505_08462/ComplexityClasses.lean`](Papers/arxiv_2505_08462/ComplexityClasses.lean): Section 2 inclusions, `PromiseBQP`, `PromiseBQTIME`, `PromiseMA`, `PromiseMATIME`, `ETH_QMA`, Theorem 5 (`thm_main`, `thm_main_ceil`), and concrete non-vacuity witnesses.

## Formalization Notes

1. **Real exponent in Expression (1) vs. integer ceiling in Section 3.2 (`arXiv:2505.08462`, `main.tex:1105–1110` vs. `main.tex:1138–1142`)**: Expression (1) (`eq:lowtrack`) specifies the lower-track payload bound as $j \le 2^{m / |\mathrm{bin}(m)|}$ with a real fractional exponent, whereas the verifier constructed in Section 3.2 (`sec:V`, L1138–1142) computes the integer ceiling $i = \lceil m / (\lfloor \log_2 m \rfloor + 1) \rceil$ and tests $j \le 2^i$. When $|\mathrm{bin}(m)| \nmid m$, the two bounds can differ by an integer payload length. The public theorem `Papers.arxiv_2505_08462.ceil_vs_exact_padding_discrepancy` exhibits a concrete witness at $m = 5$ ($|\mathrm{bin}(5)| = 3$, $\lceil 5 / 3 \rceil = 2$) and $w = 0000$ ($|w| = 4$): `makePadding 5 [false, false, false, false]` satisfies the Section 3.2 ceiling condition `IsCeilPadding` ($4 \le 2^2 = 4$) while violating the literal Expression (1) bound `IsPadding` ($4^3 = 64 > 32 = 2^5$). To maintain exact fidelity to both parts of the paper, we formalize both predicates (`IsPadding` / `padPromise` / `FamilyF` and `IsCeilPadding` / `padPromiseCeil` / `FamilyFCeil`): the Section 3.2 verifier (`padded_mem_QMASPACE_sublog`) is proved for `padPromiseCeil` (matching the exact algorithm described in `sec:V`), and Theorem 5 is proved for both `FamilyF` (`thm_main`) and `FamilyFCeil` (`thm_main_ceil`), since `padReduce` outputs an integer multiple $m = i \cdot |\mathrm{bin}(m)|$ where the two conditions coincide.
2. **Cited external Theorem 3 (`thm:sqma`, `main.tex:1034–1037`)**: The equality $\mathsf{QMA} = \mathsf{QMASPACE}(n^{O(1)}) = \mathsf{QMASPACE}(O(\log n))$ is cited from Kitaev–Shen–Vyalyi (2002) and Gharibian–Rudolph (2023). In this formalization, space monotonicity (`InQMASPACE.mono_of_le_mul_add`) is proved unconditionally, while the existence of a logarithmic-space streaming quantum verifier for the base problem $A$ is taken as an explicit hypothesis of `padded_mem_QMASPACE_sublog` (with no kernel axiom added, and verified non-vacuously on a concrete verifier via `padded_firstBitPromise_mem_QMASPACE_sublog`).
3. **Complement notation in Definition 4 (`def:F`, `main.tex:1120`)**: The source writes $\Sigma \setminus \mathrm{pad}(\{0,1\}^*)$ for the set of malformed strings over $\Sigma$; as intended by the surrounding prose, our formalization takes the complement inside $\Sigma^*$ (`(padLang Set.univ)ᶜ`).
