module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import Papers.arxiv_2507_20167.DegenerateBernoulliEuler
public import Papers.arxiv_2507_20167.HigherOrderDegenerate
public import Papers.arxiv_2507_20167.DegenerateShefferType
public import Papers.arxiv_2507_20167.DegenerateShefferRV
public import Papers.arxiv_2507_20167.DegenerateShefferIdentities

/-!
# Degenerate Sheffer-Type and Degenerate Sheffer Polynomials Associated with a Random Variable

Lean 4 formalization of Taekyun Kim and Dae San Kim, *Degenerate Sheffer-type polynomials and
degenerate Sheffer polynomials associated with a random variable* (`arXiv:2507.20167v1`,
`TK_Kim_136.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module structure

- `Papers.«arxiv-2507.20167».DegenerateBernoulliEuler`: Section 1 and Section 2 first-order
  degenerate Bernoulli and Euler polynomials $\beta_{n,\lambda}(x)$, $\mathcal{E}_{n,\lambda}(x)$
  and numbers, classical limits as $\lambda \to 0$, and convergent generating functions.
- `Papers.«arxiv-2507.20167».HigherOrderDegenerate`: Section 2 higher-order degenerate Bernoulli
  and Euler polynomials $\beta_{n,\lambda}^{(a)}(x)$, $\mathcal{E}_{n,\lambda}^{(a)}(x)$
  (Eqs. (11)–(17), Proposition 2.1, Corollary 2.2, Theorems 2.3–2.4).
- `Papers.«arxiv-2507.20167».DegenerateShefferType`: Section 2 degenerate Sheffer-type polynomials
  $T_{n,\lambda}^{(a,b)}(x)$ (Eqs. (18)–(23), Proposition 2.5, Theorems 2.6–2.8).
- `Papers.«arxiv-2507.20167».DegenerateShefferRV`: Section 3 degenerate Sheffer polynomials
  $S_{n,\lambda}^Y(x)$ associated with a random variable $Y$ whose MGF exists near $0$
  (Eqs. (24)–(32), Theorems 3.1–3.4).
- `Papers.«arxiv-2507.20167».DegenerateShefferIdentities`: Section 3 i.i.d. partial sums
  $Y^{(m)}$, Theorems 3.5–3.11 (Eqs. (33)–(50)), Section 4 Volkenborn-integral
  specialization (Eq. (51)) and $\lambda \to 0$ limit, probability-space witnesses, and
  counterexamples for the three typographical index discrepancies documented in
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2507_20167

end Papers.arxiv_2507_20167
