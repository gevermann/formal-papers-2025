# Formalization of `arXiv:2505.03101`

## Formalization Notes

Four compiled lemmas in `main.tex` (Lemmas 2.4, 3.1, 3.2, and 4.1)
contain repairable typographical discrepancies (truncated upper index bound $2^{l - 1}$ in place
of $2^{2^{l - 1}}$, and $f(\varpi_i) f(\varpi_i)$ in place of $f(\varpi_i) g(\varpi_i)$). Each
compiled statement is shown not to hold as stated via counterexample in `Errata.lean`, while the intended
amended statement is proved and used in `EvalRem.lean` and `InterpMul.lean`. See `## Formalization Notes` for
full details.

This document records compiled mathematical statements in Chunlei Liu, *Multiplication of
polynomials over the binary field* (`arXiv:2505.03101`, `main.tex`)
that are false as printed due to repairable typographical discrepancies. Each discrepancy is
witnessed by a genuine-carrier counterexample in `Papers/arxiv-2505.03101/Errata.lean` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the intended statement is
proved and used in the downstream formalization.

### 1. Lemma 2.4 (Remaindering Mechanism) — `main.tex:141–149`

- **Compiled statement**: Defines $r_{ij} = \hat{f}_i(b + \varpi_j)$ only for
  $0 \le i < 2^{l - 1}$ (`main.tex:144`), while assembling
  $r_j(x) = \sum_{i = 0}^{2^{2^{l - 1}} - 1} r_{ij} x^i$ (`main.tex:146`), leaving the
  coefficients $r_{ij}$ for $2^{l - 1} \le i < 2^{2^{l - 1}}$ unconstrained.
- **Counterexample**: `Papers.arxiv_2505_03101.remainderingMechanism_counterexample` and
  `Papers.arxiv_2505_03101.not_compiledRemainderingMechanism` (`Errata.lean`), with
  $L = 1$, $m = 2$, $l = 1$, $b = \beta_2 \in W_2 \setminus W_1$, $f(x) = x$, and $r_{ij} = 0$,
  yielding $r_0(x) = 0 \ne x = f(x) \bmod (x^2 - x - b)$.
- **Formalization**: Extend the specification range of $i$ to $0 \le i < 2^{2^{l - 1}}$, matching the
  proof (`main.tex:155–158`) and algorithm `RA` (`main.tex:191`). Formalized in
  `Papers.arxiv_2505_03101.remainder_mechanism` (`EvalRem.lean`).

### 2. Lemma 3.1 (Interpolation Mechanism) — `main.tex:309–318`

- **Compiled statement**: Assumes $r_j(a_j + \varpi_i) = v_{i + j 2^{2^{l - 1}}}$ only for
  $0 \le i < 2^{l - 1}$ (`main.tex:312`), leaving the remaining evaluation points
  $2^{l - 1} \le i < 2^{2^{l - 1}}$ unconstrained.
- **Counterexample**: `Papers.arxiv_2505_03101.interpolationMechanism_counterexample` and
  `Papers.arxiv_2505_03101.not_compiledInterpolationMechanism` (`Errata.lean`), with
  $L = 2$, $m = 2$, $l = 1$, $a = \beta_3 \in W_4 \setminus W_2$, $v_u = [u = 1]$, $r_j = 0$,
  and $f = 0$, yielding $f(a + \varpi_1) = 0 \ne 1 = v_1$.
- **Formalization**: Extend the evaluation hypothesis to all $0 \le i < 2^{2^{l - 1}}$, matching
  algorithm `IA` (`main.tex:348`). Formalized in `Papers.arxiv_2505_03101.interp_mechanism`
  (`InterpMul.lean`).

### 3. Lemma 3.2 (Dividend Reconstruction Mechanism) — `main.tex:323–332`

- **Compiled statement**: Specifies the interpolants $t_i(b + \varpi_j) = r_{ij}$ only for
  $0 \le i < 2^{l - 1}$ (`main.tex:327`), leaving $t_i$ unconstrained for
  $2^{l - 1} \le i < 2^{2^{l - 1}}$ (and prints $\deg t_i < 2^{2^{l - 1}}$ in place of
  $\deg t_i < 2^{m - 2^{l - 1}}$).
- **Counterexample**: `Papers.arxiv_2505_03101.dividendReconstructionMechanism_counterexample`
  and `Papers.arxiv_2505_03101.not_compiledDividendReconstructionMechanism` (`Errata.lean`),
  with $L = 1$, $m = 2$, $l = 1$, $b = \beta_2 \in W_2 \setminus W_1$, $r_j = 0$, $t_0 = 0$,
  $t_1 = 1$, and $f(x) = x$, yielding $f(x) \bmod (x^2 - x - b) = x \ne 0 = r_0(x)$.
- **Formalization**: Extend the range of $i$ to $0 \le i < 2^{2^{l - 1}}$ (matching `DRA`,
  `main.tex:367`) and use $\deg t_i < 2^{m - 2^{l - 1}}$ for the degree bound $\deg f < 2^m$.
  Formalized in `Papers.arxiv_2505_03101.dividend_reconstruction_mechanism` and
  `Papers.arxiv_2505_03101.dividend_reconstruction_degree_lt` (`InterpMul.lean`).

### 4. Lemma 4.1 (Multiplication Mechanism) — `main.tex:401–406`

- **Compiled statement**: Writes $h(\varpi_i) = f(\varpi_i) f(\varpi_i)$ for
  $0 \le i < 2^{m + 1}$ (`main.tex:404`) instead of $h(\varpi_i) = f(\varpi_i) g(\varpi_i)$.
- **Counterexample**: `Papers.arxiv_2505_03101.multiplicationMechanism_counterexample` and
  `Papers.arxiv_2505_03101.not_compiledMultiplicationMechanism` (`Errata.lean`), with
  $L = 1$, $m = 1$, $f = 1$, $g = 0$, and $h = 1$, yielding $h = 1 \ne 0 = f g$.
- **Formalization**: Replace $f(\varpi_i) f(\varpi_i)$ by $f(\varpi_i) g(\varpi_i)$, matching `MA`
  (`main.tex:419`). Formalized in `Papers.arxiv_2505_03101.mul_mechanism` (`InterpMul.lean`).

### Additional Notes

- **Lemma 2.2 (Evaluation Mechanism)**: In `main.tex`, the upper index bound for $i$ is written
  $0 \le i < 2^{l - 1}$, whereas `EA` line 9 uses the full range $0 \le i < 2^{2^{l - 1}}$.
  `eval_mechanism` (`EvalRem.lean`) establishes the full range $0 \le i < 2^{2^{l - 1}}$, and
  `eval_mechanism_source` specializes to $0 \le i < 2^{l - 1}$.
- **Section 5 (`SMA`)**: In the proof of Lemma 5.1, the convolution index is printed as $j - i$
  (and $F_i G_{j - i}$) where $i - j$ (and $F_j G_{i - j}$) is intended;
  `special_mul_mechanism` (`SpecialMul.lean`) proves the intended convolution identity. In `SMA`
  pseudocode line 13, the coefficient list is written $(C_0, \dots, C_{2^{m - L + 2}})$ instead of
  $(C_0, \dots, C_{2^{m - L + 2} - 1})$, matching line 14's loop range. In the proof of
  Lemma 5.2, line 17 is stated to cost $2^{m + 2}$ additions in $\mathrm{GF}(2^{2^L})$; it
  actually uses at most $2^{m + 1}$ bit additions ($\le 2^{m - L + 2}$ additions of width $2^L$),
  matching the stated total bound.

## Source & Attribution

- **Title**: *Multiplication of polynomials over the binary field*
- **Author(s)**: Chunlei Liu
- **Copyright**: Copyright © 2025 Chunlei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03101v1 (`arXiv:2505.03101v1`); arXiv math.NT (2025-05-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Chunlei Liu,
*Multiplication of polynomials over the binary field* (`arXiv:2505.03101`, dated 2025-05-14),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2505_03101` and are re-exported by
`Papers/arxiv-2505.03101.lean`.

### Mathematical Model & Canonical Carriers

- **Binary tower fields**: `GF2Pow L := GaloisField 2 (2 ^ L)` over `ZMod 2` ($\mathrm{GF}(2)$),
  using Mathlib's `GaloisField` and `Polynomial`.
- **Arithmetic and bit complexity model**: explicit straight-line arithmetic circuits
  `ArithCircuit R α β` with binary `{add, sub, mul}` gates (`mulCount`, `addCount`,
  `totalCount = size`). Over `ZMod 2`, each gate is a single elementary bit operation
  ($\mathrm{XOR}$ or $\mathrm{AND}$), and `lowerToBitCircuit` lowers any circuit over
  $\mathrm{GF}(2^{2^L})$ to a bit-level circuit over `ZMod 2` using a power basis
  $1, \beta_{2^L}, \dots, \beta_{2^L}^{2^L - 1}$ and a modular multiplication gadget
  (schoolbook for Lemma 5.3; Barrett reduction around `coarseSMACircuit` for Theorem 5.4).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `CantorBasis.lean` | §2, Def. 2.1, subspaces $W_i$ | `GF2Pow`, `IsCantorBasis`, `exists_cantorBasis`, `W`, `W_eq_of_isCantorBasis` |
| `CantorOrder.lean` | §2, ordering $\varpi_i$, power basis | `varpi`, `cantorLT`, `varpiRelIso`, `eval_mechanism_shift_eq`, `IsCantorBasis.powerBasis` |
| `Circuit.lean` | Complexity model | `ArithWire`, `ArithGate`, `ArithCircuit`, `eval`, `mulCount`, `addCount`, `totalCount` |
| `CircuitCombinators.lean` | Circuit combinators | `compose`, `appendSubst`, `pair`, `sumFin`, `pointwiseAdd`, `pointwiseMul` |
| `BitLowering.lean` | Bit-level lowering | `lowerToBitCircuit`, `lowerToBitCircuit_eval`, `lowerToBitCircuit_totalCount` |
| `ModularGadgets.lean` | Polynomial & modular gadgets | `polyOfVec`, `schoolbookModMulGadget`, `barrettModMulGadget`, `mulGadget_of_modMulGadget` |
| `GaoMateer.lean` | §2, Def. 2.3 (Gao–Mateer expansion) | `IsGaoMateerExpansion`, `gaoMateerExpandCircuit`, `gaoMateerRecombineCircuit` |
| `EvalRem.lean` | §2, Lemmas 2.2, 2.4, 2.6; Cor. 2.7; Thms. 2.5, 2.8 | `eval_mechanism`, `remainder_mechanism`, `evalCircuit`, `remCircuit`, `evalCircuit_mulCount_le`, `evalCircuit_addCount_div_le`, `evalCircuit_addCount_two_pow_le`, `evalCircuit_addCount_le` |
| `InterpMul.lean` | §3–4, Lemmas 3.1, 3.2, 4.1; Thms. 3.3, 4.2 | `interp_mechanism`, `dividend_reconstruction_mechanism`, `interpCircuit`, `draCircuit`, `interpCircuit_mulCount_le`, `interpCircuit_addCount_le`, `mul_mechanism`, `mulCircuit`, `mulCircuit_mulCount_le`, `mulCircuit_addCount_le` |
| `SpecialMul.lean` | §5, Lemmas 5.1, 5.2, 5.3 | `smaL`, `special_mul_mechanism`, `smaBitCircuitWith`, `sma_gf2Pow_mulCount_le`, `sma_gf2Pow_addCount_le`, `coarseSMACircuit`, `coarseSMACircuit_totalCount_le` |
| `MainTheorem.lean` | §5 Thm. 5.4 & §1 Thm. 1.1 | `fastSMACircuit`, `fastSMACircuit_eval_poly`, `fastSMACircuit_totalCount_isBigO`, `polyMulBitCircuit`, `polyMulBitCircuit_eval_poly`, `polyMulBitCircuit_totalCount_isBigO`, `exists_fast_gf2_polyMul_circuit` |
| `Errata.lean` | Formalization notes counterexamples | `remainderingMechanism_counterexample`, `interpolationMechanism_counterexample`, `dividendReconstructionMechanism_counterexample`, `multiplicationMechanism_counterexample` |
