# Simultaneous Novelty from First-Appearance Times in the Calkin–Wilf Enumeration (`arXiv:2509.10485v1`)

This formalization covers Paul Alexander Bilokon, *"Simultaneous Novelty from First-Appearance Times in the Calkin--Wilf Enumeration"* (`arXiv:2509.10485v1`, `main.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Formalization outcome (with formally refuted key claims):** All well-posed definitions and sound structural identities (`eq:Ua`, `eq:i0`, `def:pi`, `eq:LR`, `def:locking`, `eq:Fpm`, `eq:mirror`, Calkin–Wilf bijection, and free-monoid realization in `SL_2(ℤ)`) are proved, together with a joint non-vacuity witness (`Papers.arxiv_2509_10485.standing_hypotheses_nonvacuous`) and explicit disproofs under standard Lean axioms of the paper's key compiled claims (`lem:coherence`, `thm:pairing`, the locking equivalence claim, and the `sec:monoid` restatement). Section 5 (`Proof of thm:pairing`, `main.tex:131-134`) is omitted because it relies directly on the refuted `lem:coherence` to deduce the refuted `thm:pairing`. See `## Formalization Notes` for details.

## Formalization Notes

All file and line references below refer to `main.tex` (`arXiv:2509.10485v1`). Every counterexample and disproof theorem is formalized in `Papers/arxiv_2509_10485/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Matrix Entry Formula for the Calkin–Wilf Rational (`eq:pi-def`, `main.tex:92-95`)

Section 2 states that a word $w \in \{L, R\}^*$ with matrix $\begin{psmallmatrix} a & b \\ c & d \end{psmallmatrix}$ yields the reduced fraction $a / c$ of denominator $c$, and writes
$$\pi(d) = \min\{\beta(w) : w \in \{L, R\}^*,\ (w)_{21} = d\}.$$

- **Discrepancy:** For $L = \begin{psmallmatrix} 1 & 0 \\ 1 & 1 \end{psmallmatrix}$ and $R = \begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix}$, the words $[]$ ($I$) and $[R]$ have $(w)_{21} = 0$ (giving $1/0$; proved in `cwWordSL2_nil_10` and `cwWordSL2_true_10`), while $[L]$ and $[LR]$ have identical first columns $(1, 1)^{\mathsf{T}}$ (`cwWordSL2_one_one_collision`). The true breadth-first Calkin–Wilf rational of $w$ is obtained from the column sums $(M)_{11} + (M)_{12}$ and $(M)_{21} + (M)_{22}$ for $M = \Phi(w^{\mathrm{rev}})$ acting on $(1, 1)^{\mathsf{T}}$ (`cwWordSL2Rev_calkinWilfEnum`, via `Matrix.SpecialLinearGroup.mulVec_one_one_cwWordHom_reverse`).
- **Irreparability under literal `(w)_{21}`:** Even under the literal `(w)_{21}` definitions `firstAppMat21` and `firstAppMat21Rev`, we obtain $\pi_{(21)}(2) = 3 \neq 0 = i_0(2)$ and $\pi_{(21)}(6) = 63 > 33 \ge \pi_{(21)}(7)$, giving a counterexample to both `thm:pairing` (`not_thm_pairing_mat21`, `not_thm_pairing_mat21Rev`) and `lem:coherence(i)` (`not_lem_coherence_i_mat21`, `not_lem_coherence_i_mat21Rev`).

### 2. First Appearance vs. `1/a` and Odd-Index Parity (`main.tex:69`, `def:locking`)

The informal remark at `main.tex:69` describes $\pi(a) = i_0(a)$ as saying that "the first appearance of $1/a$ in Calkin--Wilf aligns with the start of row $U(a)$ in $D$."

- **Observation:** In 0-based breadth-first Calkin–Wilf indexing, $1/a$ occurs at index $2^{a-1} - 1$ (`Rat.calkinWilfEnum_two_pow_sub_one`), whereas the earliest reduced fraction with denominator $a$ can have numerator $> 1$: for $a = 5$, $\pi(5) = 9$ and $\mathrm{CW}(9) = 3/5 \neq 1/5$ (`calkinWilfEnum_firstApp_5`). Moreover, `firstApp d` is always odd for every $d \ge 2$ (`odd_firstApp`), so no level $a \equiv 1, 2 \pmod{4}$ can lock (`not_levelLocks_of_mod_four`).

### 3. Refutation of `lem:coherence` (`main.tex:116-123`)

All three parts of Lemma `lem:coherence` fail under all standing and local hypotheses:

- **Part (i) Monotonicity (`main.tex:119`):** Fails for both $F_+$ and $F_-$ because $\pi(6) = 31 > 17 = \pi(7)$. At $n = 6, i = 0$ ($0 + 1 \le 4$), $F_+(6, 1) = 6 < 21 = F_+(6, 0)$ (`lem_coherence_i_FPlus_counterexample`, `not_lem_coherence_i_FPlus`); at $n = 7, i = 0$ ($0 + 1 \le 5$), $F_-(7, 1) = -17 < -2 = F_-(7, 0)$ (`lem_coherence_i_FMinus_counterexample`, `not_lem_coherence_i_FMinus`).
- **Part (ii) Bounded step (`main.tex:120`):** Fails unconditionally for both $F_+$ and $F_-$ (even in absolute value). For every $k \ge 2$, setting $f = F_{k+2}$ (Fibonacci), $\pi(f) \le 3 \cdot 2^{k-1} - 2$ while every entry at depth $\le k$ has denominator $\le F_{k+2}$, forcing $\pi(f + 1) \ge 2^{k+1} - 1$ and hence $F_+(f, 1) - F_+(f, 0) \ge 2^{k-1}$ and $F_-(f+1, 1) - F_-(f+1, 0) \ge 2^{k-1}$ (`FPlus_fib_step_ge`, `FMinus_fib_step_ge`, `not_lem_coherence_ii_FPlus`, `not_lem_coherence_ii_FPlus_abs`, `not_lem_coherence_ii_FMinus`, `not_lem_coherence_ii_FMinus_abs`).
- **Part (iii) Two-sided hits (`main.tex:121`):** All four inequalities fail:
  - $F_+(n, 0) \le 0$ fails at $n = 2$ ($F_+(2, 0) = 1 > 0$) and $n = 6$ ($F_+(6, 0) = 21 > 0$) (`not_lem_coherence_iii_FPlus_zero`).
  - $0 \le F_+(n, n-2)$ fails at $n = 39$: $\mathrm{fusc}(597) = 76$ gives $\pi(76) \le 595 < 740 = i_0(39) + 37$, so $F_+(39, 37) < 0$ (`firstApp_76_le`, `not_lem_coherence_iii_FPlus_end`).
  - $F_-(n, 0) \le 0$ fails at $n = 8$: $\pi(8) = 19 < 21 = i_0(8)$, so $F_-(8, 0) = 2 > 0$ (`not_lem_coherence_iii_FMinus_zero`).
  - $0 \le F_-(n, n-2)$ fails at $n = 2$ ($F_-(2, 0) = -1 < 0$) and $n = 3$ ($F_-(3, 1) = -1 < 0$) (`not_lem_coherence_iii_FMinus_end`).

### 4. Refutation of `thm:pairing`, Locking Equivalence, and `sec:monoid` (`main.tex:71-79, 131-137`)

- **Main pairing theorem (`thm:pairing`, `main.tex:71-79`, `eq:pair`):** Fails at $n = 2$ (where $i = 0$ is forced and $\pi(2) = 1 \neq 0 = i_0(2)$; `not_thm_pairing_at_2`, `not_thm_pairing`) and in fact for every $n \in \{2, \dots, 19\}$ (`thm_pairing_false_for_le_19`). Note that at $n = 18, i = 11$, $i_0(18) - 11 = 125$ satisfies $\mathrm{fusc}(127) = 7 = 18 - 11$ (`fusc_127_eq_seven`), but index $125$ is not the first appearance of denominator $7$ ($\pi(7) = 17$).
- **Locking equivalence (`main.tex:78`):** The claim that $\pi(n \pm i) = i_0(n) \pm i$ is equivalent to both $n - i$ and $n + i$ locking fails pointwise (`not_pairing_iff_locking_pointwise`: $\pi(2) = 1 = i_0(4) - 2$ while $\neg\mathrm{levelLocks}(2)$, and $\pi(14) = 67 = i_0(13) + 1$ while $\neg\mathrm{levelLocks}(14)$) and algebraically for every $n \ge 3, i \ge 1$ since $i_0(n) + i < i_0(n + i)$ (`denomFirstStart_shift_add`, `not_pair_and_locks_of_pos`).
- **Group-theoretic restatement & Section 5 (`main.tex:131-137`):** The `sec:monoid` restatement has a counterexample formalized in `not_sec_monoid_pairing` (and `not_thm_pairing_mat21`, `not_thm_pairing_mat21Rev`). Section 5 (`Proof of thm:pairing`, `main.tex:131-134`) relies on `lem:coherence` to deduce `thm:pairing` and is omitted.

## Source & Attribution

- **Title**: *Simultaneous Novelty from First-Appearance Times in the Calkin-Wilf Enumeration*
- **Author(s)**: Paul Alexander Bilokon
- **Copyright**: Copyright © 2025 Paul Alexander Bilokon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10485 (`arXiv:2509.10485v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2509.10485v1`, the following compiled claims are refuted under standard Lean axioms (see `## Formalization Notes`):

- **`lem:coherence(i)` (`main.tex:119`, `arXiv:2509.10485v1`)** — Monotonicity of `F_+` and `F_-` fails on valid interior steps (`FPlus 6 1 = 6 < 21 = FPlus 6 0` and `FMinus 7 1 = -17 < -2 = FMinus 7 0`, since `\pi(6) = 31 > 17 = \pi(7)`): disproved by `Papers.arxiv_2509_10485.not_lem_coherence_i_FPlus` (`Papers.arxiv_2509_10485.lem_coherence_i_FPlus_counterexample`) and `Papers.arxiv_2509_10485.not_lem_coherence_i_FMinus` (`Papers.arxiv_2509_10485.lem_coherence_i_FMinus_counterexample`).
- **`lem:coherence(ii)` (`main.tex:120`, `arXiv:2509.10485v1`)** — Bounded step fails unconditionally for both `F_+` and `F_-` (even in absolute value), since Fibonacci depths produce forward steps `≥ 2 ^ (k - 1)` for all `k ≥ 2` (`Papers.arxiv_2509_10485.FPlus_fib_step_ge`, `Papers.arxiv_2509_10485.FMinus_fib_step_ge`): disproved by `Papers.arxiv_2509_10485.not_lem_coherence_ii_FPlus`, `Papers.arxiv_2509_10485.not_lem_coherence_ii_FPlus_abs`, `Papers.arxiv_2509_10485.not_lem_coherence_ii_FMinus`, and `Papers.arxiv_2509_10485.not_lem_coherence_ii_FMinus_abs`.
- **`lem:coherence(iii)` (`main.tex:121`, `arXiv:2509.10485v1`)** — All four two-sided endpoint inequalities fail on valid `n ≥ 2` (`FPlus 2 0 = 1 > 0`, `FPlus 39 37 < 0`, `FMinus 8 0 = 2 > 0`, `FMinus 3 1 = -1 < 0`): disproved by `Papers.arxiv_2509_10485.not_lem_coherence_iii_FPlus_zero`, `Papers.arxiv_2509_10485.not_lem_coherence_iii_FPlus_end`, `Papers.arxiv_2509_10485.not_lem_coherence_iii_FMinus_zero`, and `Papers.arxiv_2509_10485.not_lem_coherence_iii_FMinus_end`.
- **`thm:pairing` & `eq:pair` (`main.tex:71-79`, `arXiv:2509.10485v1`)** — Pairing fails at `n = 2` and for every `2 ≤ n ≤ 19` (`Papers.arxiv_2509_10485.not_thm_pairing`, `Papers.arxiv_2509_10485.not_thm_pairing_at_2`, `Papers.arxiv_2509_10485.thm_pairing_false_for_le_19`); the claimed equivalence with `levelLocks (n - i) ∧ levelLocks (n + i)` fails pointwise (`(4, 2)`, `(13, 1)`) and algebraically for all `n ≥ 3`, `i ≥ 1` (`Papers.arxiv_2509_10485.not_pair_and_locks_of_pos`, `Papers.arxiv_2509_10485.not_pairing_iff_locking_pointwise`).
- **`sec:monoid` & `eq:pi-def` (`main.tex:92-95, 136-137`, `arXiv:2509.10485v1`)** — The free-monoid restatement fails under both the faithful Calkin–Wilf rank encoding (`Papers.arxiv_2509_10485.not_sec_monoid_pairing`) and the literal `(w)_{21}` matrix-entry definitions (`Papers.arxiv_2509_10485.not_thm_pairing_mat21`, `Papers.arxiv_2509_10485.not_thm_pairing_mat21Rev`, `Papers.arxiv_2509_10485.not_lem_coherence_i_mat21`, `Papers.arxiv_2509_10485.not_lem_coherence_i_mat21Rev`).

Downstream results not formalized (depend on refuted `lem:coherence` and `thm:pairing`): Section 5 (`Proof of thm:pairing`, `main.tex:131-134`), whose discrete intermediate-value argument assumes `lem:coherence` to deduce `thm:pairing`.

## Module Map

- [PaperLib/NumberTheory/SternBrocot/CalkinWilf.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ContinuedFractions/SternBrocot/CalkinWilf.lean) — Length-lex word bijection `Nat.lengthLexEquiv`, breadth-first Calkin–Wilf bijection `Rat.calkinWilfEnum` / `Rat.calkinWilfVal`, Fibonacci depth bounds (`Rat.den_calkinWilfEnum_le_fib`, `Rat.exists_calkinWilfEnum_den_eq_fib_lt`), and the free-monoid realization `Matrix.SpecialLinearGroup.cwWordHom` (`cwWordHom_injective`).
- [Papers/arxiv_2509_10485.lean](Papers/arxiv_2509_10485/) — Public root umbrella importing `Defs`, `SmallValues`, and `Disproofs`.
- [Defs.lean](Papers/arxiv_2509_10485/Defs.lean) — Denominator-first array `denomFirstRow`, row-start index `denomFirstStart` (`eq:i0`), first-appearance map `firstApp` (`def:pi`), oddness `odd_firstApp`, mod-4 locking obstruction `not_levelLocks_of_mod_four`, `FPlus`, `FMinus`, `mirrorWindow`, and `SL_2(ℤ)` shear-product maps `cwWordSL2`, `cwWordSL2Rev`, `firstAppMat21`, `firstAppMat21Rev`.
- [SmallValues.lean](Papers/arxiv_2509_10485/SmallValues.lean) — Exact values `firstApp_2`–`firstApp_19`, `firstApp_76_le`, `calkinWilfEnum_firstApp_5`, `fusc_127_eq_seven`, Fibonacci step lower bounds `FPlus_fib_step_ge` / `FMinus_fib_step_ge`, and Section 2 matrix computations.
- [Disproofs.lean](Papers/arxiv_2509_10485/Disproofs.lean) — `standing_hypotheses_nonvacuous` and all standard-Lean-axioms disproof theorems listed above.
- `## Formalization Notes` — Statement discrepancies and counterexample inventory against `arXiv:2509.10485v1`.
