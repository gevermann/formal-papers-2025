# Prime Factorization Equation from a Tensor Network Perspective

Lean 4 formalization (under standard Lean axioms) of Alejandro Mata Ali, Jorge Martínez Martín,
Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, and Ángel Miguel García-Vico,
*Prime Factorization Equation from a Tensor Network Perspective* (`arXiv:2508.00907`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
*Prime Factorization Equation from a Tensor Network Perspective* (`arXiv:2508.00907`, originally
posted August 2025; formalized source revision dated `2026-04-30`, updated `2026-05-01`; exact
`vN` revision tag not recorded in the source TeX). All source references below are to the main
document body of `templateArxiv.tex`.

Each entry has a compiling Lean disproof on genuine domain inputs satisfying the paper's standing
assumptions, together with the amended formulation verified in
`Papers/arxiv_2508_00907/AppendixTensorsGrid.lean` and
`Papers/arxiv_2508_00907/AppendixTensors.lean`.

---

### 1. Ceiling Instead of Floor in Appendix A Boundary Tensors (Eqs. (A.7)–(A.9))

- **Source location**: `templateArxiv.tex`, Appendix A ("Tensor network definition"),
  Eqs. (A.7)–(A.9), lines 578–617 (`arXiv:2508.00907`, revision dated `2026-04-30`).
- **Note**: The saturation tensor $S^{n-1}$ (Eq. (A.7)), post-saturation tensor $R^{n-1}$
  (Eq. (A.8)), and final tensor $F^{n-1}$ (Eq. (A.9)) each write the carry-suppression constraint
  using a ceiling instead of a floor:
  $$\left\lceil \frac{y_i + c(\dots)}{2} \right\rceil = 0$$
  (whereas Eqs. (A.5)–(A.6) for $S^k$ and $K^k$ use $\lfloor \cdot / 2 \rfloor$). Because the
  numerator is a nonnegative integer, $\lceil a / 2 \rceil = 0$ forces $a = 0$, rather than $a \le 1$
  (zero carry-out).
  - In $F^{n-1}$ (Eq. (A.9)), $\lceil (y_i + c(l + y))/2 \rceil = 0$ forces $y_i = 0$ and
    $c(l + y) = 0$, contradicting the simultaneous constraint $y_i \oplus c(l \oplus y) = 1$. Hence
    every entry of $F^{n-1}$ vanishes identically and the literal Appendix A network evaluates to
    $0$ for every input (including all valid odd factorizations such as $n = 5, N = 21 = 7 \cdot 3$).
  - In $S^{n-1}$ (Eq. (A.7)) and $R^{n-1}$ (Eq. (A.8)), the ceiling condition forces
    $y_i + c(y_l + y) = 0$ and $y_i + c(l + y) = 0$ respectively, forcing the output sum bit
    $N_k = \mu \bmod 2$ to $0$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2508_00907.tensorFFinalPaper_eq_zero` (`AppendixTensorsGrid.lean`): proves
    `tensorFFinalPaper i j l = 0` identically for all `i, j, l`.
  - `Papers.arxiv_2508_00907.appendixPaperNetwork_eq_zero` (`AppendixTensorsGrid.lean`): proves
    `contractAppendixPaper n N p q = 0` for all `n ≥ 5`, `N`, `p`, and `q`.
  - `Papers.arxiv_2508_00907.tensorSSatPaper_sum_zero` and
    `Papers.arxiv_2508_00907.tensorRPostPaper_sum_zero` (`AppendixTensorsGrid.lean`): prove that
    the output sum bits of `tensorSSatPaper` and `tensorRPostPaper` are forced to `0`.
- **Formalization**: Replace $\lceil \cdot / 2 \rceil = 0$ by $\lfloor \cdot / 2 \rfloor = 0$ in
  `tensorSSat`, `tensorRPost`, and `tensorFFinal`.

---

### 2. Incomplete Overflow Guard and Dropped `y_s` Flag in $R^{n-1}$ (Eq. (A.8))

- **Source location**: `templateArxiv.tex`, Appendix A ("Tensor network definition"), Eq. (A.8),
  lines 594–601 (`arXiv:2508.00907`, revision dated `2026-04-30`).
- **Note**: Even after replacing ceiling with floor in Eqs. (A.7)–(A.9) (forming
  `contractAppendixFloorOnlyR` using `tensorSSat`, `tensorRPostFloorOnly`, and repaired
  `tensorFFinal`), Eq. (A.8) exhibits two issues on $R^{n-1}$:
  1. The overflow condition $c \, y_s \, (l + y) = 0$ is satisfied whenever $l = y = 0$, even when
     $c = 1$ and $y_s = 1$. Physically, $y_s = 1$ means some higher bit $q_{r'}$ ($r' > r$) above
     the $2^n$ boundary was already $1$, so if $p_k = 1$ ($c = 1$), the product term $2^k p_k \cdot
     2^{r'} q_{r'} \ge 2^n$ overflows regardless of whether the current diagonal bit $l = q_r$ and
     carry $y$ happen to be $0$.
  2. The horizontal output wire $\mu = 2 l + y_i \oplus c(l \oplus y)$ drops the incoming $y_s$
     flag instead of taking the cumulative flag $\max(y_s, l)$, so setting $l = 0$ erases a prior
     $y_s = 1$ signal for subsequent columns.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2508_00907.appendixFloorOnlyR_spurious_93` (`AppendixTensors.lean`): for the
    odd $7$-bit semiprime $N = 93 = 3 \cdot 31$ ($2^6 \le 93 < 2^7$) and odd inputs
    $p = 53 < 2^6$, $q = 9 < 2^4$, where $p q = 477 \ne 93$, the floor-only $R^{n-1}$ network
    nevertheless evaluates to `contractAppendixFloorOnlyR 7 93 ⟨53, _⟩ ⟨9, _⟩ = 1`.
- **Formalization**: Strengthen the guard to `c * y_s = 0` (i.e., $y_s = 1 \Rightarrow c = 0$) and update
  the output to $\mu = 2 \max(y_s, l) + y_i \oplus c(l \oplus y)$ (`tensorRPost`).

---

### 3. Incomplete Overflow Guard in $F^{n-1}$ (Eq. (A.9))

- **Source location**: `templateArxiv.tex`, Appendix A ("Tensor network definition"), Eq. (A.9),
  lines 609–617 (`arXiv:2508.00907`, revision dated `2026-04-30`).
- **Note**: Even when both $S^{n-1}$ and $R^{n-1}$ are repaired (`tensorSSat` and
  `tensorRPost`, forming `contractAppendixFloorOnlyF`), the final tensor $F^{n-1}$ in Eq. (A.9)
  writes $\text{if } y_s = 1 \Rightarrow c(l + y) = 0$. When $y_s = 1$ and $l = y = 0$, this
  guard is vacuously satisfied even for $c = p_{n-2} = 1$, allowing a high bit of $q$ ($y_s = 1$)
  to multiply $2^{n-2} p_{n-2}$ and overflow $2^n$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2508_00907.appendixFloorOnlyF_spurious_123` (`AppendixTensors.lean`): for the
    odd $7$-bit semiprime $N = 123 = 3 \cdot 41$ ($2^6 \le 123 < 2^7$) and odd inputs
    $p = 39 < 2^6$, $q = 13 < 2^4$, where $p q = 507 \ne 123$, the floor-only $F^{n-1}$ network
    evaluates to `contractAppendixFloorOnlyF 7 123 ⟨39, _⟩ ⟨13, _⟩ = 1`.
- **Formalization**: Strengthen the guard in $F^{n-1}$ to `y_s = 1 → c = 0` (`tensorFFinal`). With all
  boundary repairs in place, `contractAppendixRepaired_eq_indicator` (`AppendixTensors.lean`)
  proves that `contractAppendixRepaired n N p q = 1` iff `p * q = N` for every `n ≥ 5`, odd
  `n`-bit `N`, `p < 2 ^ (n - 1)`, and odd `q < 2 ^ ⌈n / 2⌉` (and `contractAppendixRepaired_93`
  verifies that both `(53, 9)` on `N = 93` and `(39, 13)` on `N = 123` evaluate to `0`).

---

### 4. Initial-Layer Concatenation Remark vs. Bit Product in Eqs. (A.2)–(A.3)

- **Source location**: `templateArxiv.tex`, Appendix A ("Tensor network definition"), line 515 and
  Eqs. (A.2)–(A.3), lines 527–540 (`arXiv:2508.00907`, revision dated `2026-04-30`).
- **Note**: Line 515 states: *"Throughout this appendix, expressions such as $\mu = jl$
  denote binary concatenation of index values rather than ordinary multiplication"*. However, in
  Eq. (A.2) ($Z^k_{2 \times 2 \times 2 \times 2}$) and Eq. (A.3) ($Z^{\lceil n/2 \rceil}_{2 \times 2
  \times 4}$), $\mu$ is a dimension-$2$ binary wire ($\mu \in \{0, 1\}$) carrying the partial-product
  bit $p_0 q_r = j \cdot l$. If $\mu = jl$ is evaluated literally as binary concatenation $2j + l$,
  then for every odd target $N$ ($N_0 = 1$), Eq. (A.1) ($Z^0$) forces $j = p_0 = 1$, giving
  $2j + l \ge 2 \notin \{0, 1\}$ and forcing $Z^k$ and $Z^{\lceil n/2 \rceil}$ to vanish on every
  assignment.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2508_00907.tensorZkConcat_one_left`,
    `Papers.arxiv_2508_00907.tensorZTopConcat_one_left`, and
    `Papers.arxiv_2508_00907.col0WeightConcat_odd_eq_zero` (`AppendixTensorsGrid.lean`): prove
    that the initial column with literal concatenation `μ = 2 * j + l` evaluates to `0` for every
    `n ≥ 5`, every odd `N`, every `p`, `q`, and every internal wire assignment `w`.
- **Formalization**: Interpret $\mu = jl$ in Eqs. (A.2)–(A.3) as the ordinary binary product `j * l` (with
  `l < 2` encoding `(0, q_{m-1})` in `Z^{\lceil n/2 \rceil}`, i.e., `tensorZk` and `tensorZTop`).

## Source & Attribution

- **Title**: *Prime Factorization Equation from a Tensor Network Perspective*
- **Author(s)**: Alejandro Mata Ali, Jorge Martínez Martín, Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico
- **Copyright**: Copyright © 2026 Alejandro Mata Ali, Jorge Martínez Martín, Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00907 (`arXiv:2508.00907`, originally posted August 2025; formalized source revision dated `2026-04-30`, updated `2026-05-01`); arXiv math.OC (2025; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, circuit constructions, tensor-network
theorems, complexity bounds, evaluation-metric identities, and Appendix A tensor-network proofs from
`templateArxiv.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 & Section 4.2 (`Background.lean`)**: Fermat difference-of-squares identities
  (Eqs. (1)–(2)), parity reduction for even composites, reduced `⌈n / 2⌉`-bit nontrivial divisor
  existence (`exists_divisor_lt_two_pow_ceil_half`), and Section 4.2 metric definitions and
  identities (`exactBondDimBottomUp`, `exactBondDimLeftRight`, `compressionFactor`,
  `zeroBitProportion`, `bitFlipError`; Eqs. (24)–(27)).
- **Section 3.1 (`BinaryCircuit.lean`)**: Little-endian fixed-width binary vectors (`bitsToNat`,
  `natToBits`), ripple-carry addition (Sec. 3.1.1, with the `7 + 6` example), iterative modular
  multiplication (Sec. 3.1.2, Eq. (3)), partial-product accumulator (Sec. 3.1.3, Eq. (4)), general
  topologically ordered deterministic finite-alphabet circuits (`DetGate`, `DetCircuit`), and the
  shift-and-add binary multiplication circuit `mulCircuit` (`mulCircuit_eval_eq_mul`,
  `mulCircuit_example_3_5`).
- **Section 3.2 (`TensorNetwork.lean`)**: General and multiplication-circuit tensorization
  (`circuit_tensorization_eq_mul`, `mulNetworkTensor_eq_indicator`, Eq. (5)), target output
  projection `targetOutputTensor` (Eq. (6)), exposed marginal `exposedMarginal` and reduced
  `q`-register support theorems (Eqs. (7)–(8)), singleton and adaptive Half Partial Trace
  reconstruction (Eqs. (9)–(14)), recursive factorization `factorizeList`, and concrete witnesses
  (`N = 15, 33`).
- **Section 3.3 (`Complexity.lean`)**: Invertibility of odd residues mod `2^r`, unique `p ≡ N q⁻¹
  (mod 2^r)` (Eqs. (16)–(17)), exact and upper sparse frontier cardinalities (`≤ 2^min(r, m) ≤ 2^m`,
  Eqs. (18)–(19)), dense baselines (`denseBottomUpCost`, `denseLTRCost`), sparse left-to-right and
  adaptive projected operation sums (`O(n^2 2^⌈n/2⌉)` and `O(n^3 2^⌈n/2⌉)`, Eqs. (20)–(23)), strict
  `IsLittleO` dominance over dense baselines, and singleton marginal sign preservation under
  `|\widetilde{\Omega}_k - \Omega_k| < 1/2`.
- **Appendix A (`AppendixTensorsGrid.lean`, `AppendixTensorsArith.lean`, `AppendixTensors.lean`)**:
  Explicit local tensors (`Z^0, Z^k, Z^{⌈n/2⌉}, T^k, S^k, K^k, S^{n-1}, R^{n-1}, F^{n-1}`,
  Eqs. (A.1)–(A.9)), 2D grid contraction `contractAppendixGrid`, compiling disproofs of four
  discrepancies in the literal Appendix A equations (see `## Formalization Notes`), and the repaired
  exact equivalence theorem `contractAppendixRepaired_eq_indicator` together with `N = 21, 93, 123`
  benchmarks.

### Boundary of Formalization

- **Section 4 empirical benchmarks**: The Python/`Tensorkrowch` runtime and tensor-train compression
  experiments reported in Section 4 (laptop execution times, empirical minimal bond dimensions, and
  empirical plots) are experimental rather than mathematical theorems and are not modeled beyond the
  exact metric definitions in `Background.lean`.
- **Appendix A bit-width assumption (`n ≥ 5`)**: The four-regime boundary grid architecture of
  Appendix A (`K^k` for `k < kSat`, `S^{n-1}` at `k = kSat`, `R^{n-1}` for `kSat < k < n - 2`, and
  `F^{n-1}` at `k = n - 2`) separates the saturation column from the final column when `n ≥ 5`;
  smaller composite instances such as `N = 15` (`n = 4`) are handled directly by the general
  circuit tensor network in `TensorNetwork.lean` (`witness_15_reduced_adaptiveHPT`).

## Section-to-Module Map

| Paper section | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Sec. 2 (Background, Eqs. (1)–(2)) & Sec. 4.2 (Eqs. (24)–(27)) | `Papers/arxiv_2508_00907/Background.lean` | `fermat_semiprime_identity`, `even_nontrivial_divisor`, `exists_divisor_lt_two_pow_ceil_half`, `exactBondDimBottomUp`, `exactBondDimLeftRight`, `compressionFactor`, `zeroBitProportion`, `bitFlipError` |
| Sec. 3.1 (Logical Circuit, Eqs. (3)–(4)) | `Papers/arxiv_2508_00907/BinaryCircuit.lean` | `rippleAdder_exact`, `modMulFold_eq_mul_mod`, `partialProductSum_eq_mul`, `DetGate`, `DetCircuit`, `mulCircuit`, `mulCircuit_eval_eq_mul` |
| Sec. 3.2 (Tensor Network Equation, Thms. 3.1–3.2, Eqs. (5)–(14)) | `Papers/arxiv_2508_00907/TensorNetwork.lean` | `circuit_tensorization_eq_mul`, `mulNetworkTensor_eq_indicator`, `targetOutputTensor_eq_indicator`, `reduced_q_register_support_nonempty`, `isNontrivialDivisor_of_mem_support_exposedMarginal`, `singleton_recovery`, `adaptiveHPT_nontrivial_divisor`, `adaptiveHPT_semiprime_factors`, `factorizeList`, `prod_factorizeList`, `forall_prime_factorizeList` |
| Sec. 3.3 (Complexity Analysis, Eqs. (16)–(23)) | `Papers/arxiv_2508_00907/Complexity.lean` | `existsUnique_p_mod_two_pow`, `card_compatibleFrontierPairs_eq_of_pos`, `card_compatibleQOfPPrefix_le`, `isBigO_sparseLTRSum`, `isBigO_naiveIterativeSparseLTR`, `isBigO_sparseIterativeProjectedSum`, `isLittleO_sparseLTRSum_denseLTRCost`, `isLittleO_denseLTRCost_denseBottomUpCost`, `approx_sign_preserved_of_abs_sub_lt_half` |
| Appendix A (Tensor Grid Definitions, Eqs. (A.1)–(A.9)) | `Papers/arxiv_2508_00907/AppendixTensorsGrid.lean`, `Papers/arxiv_2508_00907/AppendixTensorsArith.lean`, `Papers/arxiv_2508_00907/AppendixTensors.lean` | `tensorZ0`, `tensorZk`, `tensorZTop`, `tensorT`, `tensorS`, `tensorK`, `tensorSSat`, `tensorRPost`, `tensorFFinal`, `contractAppendixGrid`, `appendixPaperNetwork_eq_zero`, `appendixFloorOnlyR_spurious_93`, `appendixFloorOnlyF_spurious_123`, `col0WeightConcat_odd_eq_zero`, `contractAppendixRepaired_eq_indicator` |
| Umbrella export | `Papers/arxiv_2508_00907.lean` | Public re-export of all paper modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_00907
lake exe axioms --module Papers.arxiv_2508_00907
```
