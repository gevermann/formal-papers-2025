# A Linear Representation for Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence

Lean 4 formalization of Nadav Kohen, *"A Linear Representation for Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence"* (`arXiv:2503.21988v1`).

## Formalization Notes

The following four statement adjustments were identified while formalizing Nadav Kohen, *"A Linear Representation for Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence"* (`arXiv:2503.21988v1`, `LinRepForConstantTerms.tex`). Each entry includes a compiling Lean 4 counterexample on canonical carriers and the corresponding amended statement.

### 1. Identically zero sequences in the uniform/linear recurrence equivalence (Sections 4–5)

- **Source location**: `LinRepForConstantTerms.tex` (`arXiv:2503.21988v1`), Section 4, Theorem 7 (lines 213–215), Theorem 9 (lines 231–233), and Corollary 10 (lines 243–245), together with their prime-power counterparts in Section 5, Theorem 20 (lines 358–360) and Corollary 21 (lines 373–375).
- **Note**: When $\mathrm{ct}[P^n Q] \bmod p^a$ is identically $0$ (or more generally when a sliding-window combination $b_n = F(\mathrm{ct}[P^{n+k_1}Q_1] \bmod p^a, \dots, \mathrm{ct}[P^{n+k_\ell}Q_\ell] \bmod p^a)$ is identically $F(0, \dots, 0)$), the sequence is constant and therefore both uniformly recurrent and linearly recurrent even if $p \mid \mathrm{ct}[P^{n_0}]$ for some $n_0 \in \mathbb{N}$.
- **Lean counterexample**: `Papers.arxiv_2503_21988.ConstantTermSeq.erratum_symm_antisymm_constTerm_zero` (`Papers/arxiv_2503_21988/PrimeDichotomy.lean`), instantiated at $r = 1$, arbitrary $p \in \mathbb{N}$, $P(x) = x + x^{-1}$, and $Q(x) = x - x^{-1}$, proving $p \mid \mathrm{ct}[P^1] = 0$ and $\mathrm{ct}[P^n Q] = 0$ for all $n \in \mathbb{N}$, so the mod-$p$ sequence is identically $0$ and therefore both uniformly and linearly recurrent.
- **Formalized statement**: `ConstantTermSeq.not_isUniformlyRecurrentOneSided_constantTerm_mod_prime`, `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff`, `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_iff` (`Papers/arxiv_2503_21988/PrimeDichotomy.lean`), `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff`, and `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_iff` (`Papers/arxiv_2503_21988/PrimePowerDichotomy.lean`) explicitly assume that the sequence does not identically equal its density-$1$ value.

### 2. Negation in the finite check-bound equivalence for Lie tensor powers (Section 6, Theorem 23, line 388)

- **Source location**: `LinRepForConstantTerms.tex` (`arXiv:2503.21988v1`), Section 6, Theorem 23 (line 388).
- **Note**: The final sentence of Theorem 23 in Section 6 states that the multiplicity sequences $(a_{i,n} \bmod p^a)_{n \in \mathbb{N}}$ are linearly recurrent if and only if *there exists* $n_0 < B_{P,p}$ such that $p \mid \mathrm{ct}[P^{n_0}]$. Consistent with Theorems 9 and 20, linear recurrence holds if and only if *no* such $n_0 < B_{P,p}$ exists (i.e., $\forall n < B_{P,p},\; p \nmid \mathrm{ct}[P^n]$), assuming not all multiplicity sequences vanish identically modulo $p^a$.
- **Lean counterexample**: `Papers.arxiv_2503_21988.ConstantTermSeq.slTwo_erratum_checkBound_sign_discrepancy` (`Papers/arxiv_2503_21988/LieMultiplicityRecurrence.lean`), instantiated on $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ ($|W| = 2$), $p = 3$, and the standard representation $V = L(1)$ ($P(z) = z + z^{-1}$), proving $1 < B_{P,3}$ and $3 \mid \mathrm{ct}[P^1] = 0$, while $([V^{\otimes n} : L(0)] \bmod 3)_{n \in \mathbb{N}}$ is not linearly recurrent.
- **Formalized statement**: `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff` (`Papers/arxiv_2503_21988/LieMultiplicityRecurrence.lean`).

### 3. Coprimality $p \nmid |W|$ with the Weyl-group order (Section 6, Theorem 23, lines 386–388)

- **Source location**: `LinRepForConstantTerms.tex` (`arXiv:2503.21988v1`), Section 6, Theorem 23 (lines 386–388).
- **Note**: Deducing mod-$p^a$ recurrence or density properties of $a_{i,n} = [V^{\otimes n} : W_i]$ from the Weyl-group constant-term identity $|W| \cdot a_{i,n} = \mathrm{ct}[P^n Q_i]$ requires $p \nmid |W|$ so that $|W|$ is a unit in $\mathbb{Z}/p^a\mathbb{Z}$. When $p \mid |W|$, $\mathrm{ct}[P^n Q_i] = |W| \cdot a_{i,n}$ is divisible by $p$ identically regardless of the behavior of $a_{i,n} \bmod p^a$.
- **Lean counterexample**: `Papers.arxiv_2503_21988.ConstantTermSeq.slTwo_erratum_weylGroup_divisibility_discrepancy` (`Papers/arxiv_2503_21988/LieMultiplicityRecurrence.lean`), instantiated on $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ ($|W| = 2$), $p = 2$, and $V = L(0) \oplus L(1)$ ($P(z) = 1 + z + z^{-1}$), proving $2 \mid |W|$, $2 \nmid \mathrm{ct}[P^n]$ for all $n \in \mathbb{N}$, and $\mathrm{ct}[P^n Q_0] \equiv 0 \pmod 2$ for all $n \in \mathbb{N}$, while $[V^{\otimes 0} : L(0)] = 1$ and $[V^{\otimes 2} : L(0)] = 2 \equiv 0 \pmod 2$.
- **Formalized statement**: `ConstantTermSeq.isotypicMultiplicity_tensorPower_mod_prime_pow_eq`, `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_dichotomy`, and `ConstantTermSeq.lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff` (`Papers/arxiv_2503_21988/LieMultiplicityRecurrence.lean`) include the explicit hypothesis `¬ p ∣ Nat.card (IsKilling.rootSystem H).weylGroup`.

### 4. Nonconstancy hypothesis $\deg(P) > 0$ in the single-variable check-bound conjecture (Section 4, Conjecture 1)

- **Source location**: `LinRepForConstantTerms.tex` (`arXiv:2503.21988v1`), Section 4, Conjecture 1.
- **Note**: Conjecture 1 proposes that Proposition 6 holds with $B_{P,p} = p^{\deg(P)}$ when $P$ has one variable ($r = 1$). When $\deg(P) = 0$, the bound $n_0 < p^0 = 1$ forces $n_0 = 0$, where $\mathrm{ct}[P^0] = 1$ is never divisible by $p$, even when $P$ is a constant multiple of $p$ so that $p \mid \mathrm{ct}[P^1]$.
- **Lean counterexample**: `Papers.arxiv_2503_21988.ConstantTermSeq.not_singleVarCheckBound_deg_zero` (`Papers/arxiv_2503_21988/PrimeDichotomy.lean`), instantiated at the constant polynomial $P = p$ ($\deg(P) = 0$), proving $p \mid \mathrm{ct}[P^1]$ while no $n_0 < p^0 = 1$ satisfies $p \mid \mathrm{ct}[P^{n_0}]$.
- **Formalized statement**: `ConstantTermSeq.singleVarCheckBoundConjecture` (`Papers/arxiv_2503_21988/PrimeDichotomy.lean`) is defined as a named `Prop` predicate (not an axiom) with the explicit nonconstancy hypothesis `0 < laurentDeg P`.

## Source & Attribution

- **Title**: *A Linear Representation for Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence*
- **Author(s)**: Nadav Kohen
- **Copyright**: Copyright © 2025 Nadav Kohen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21988 (`arXiv:2503.21988`, version `arXiv:2503.21988v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries across Sections 1–6 of `arXiv:2503.21988v1` (`LinRepForConstantTerms.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Multivariate Laurent polynomial carriers**: formalized directly on Mathlib's `AddMonoidAlgebra R (Fin r → ℤ)` (`LaurentDecimate.lean`).
- **Automatic sequences, uniform morphisms, and linear recurrence**: formalized using `TauCeti.IsAutomatic`, `InfiniteWord.LinearRep`, and `InfiniteWord.IsLinearlyRecurrentOneSided` / `InfiniteWord.IsUniformlyRecurrentOneSided` / `InfiniteWord.IsRecurrentOneSided` from `PaperLib.Computability.AutomaticSequence.LinearRecurrence` (`PrimeDichotomy.lean`, `PrimePowerDichotomy.lean`).
- **Semisimple Lie algebra tensor-power multiplicities**: formalized using `LieModule.TensorPower`, `LieAlgebra.formalCharacterToLaurent`, and `LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm` from `PaperLib.RepresentationTheory.Lie.WeylMultiplicity` (`LieMultiplicityRecurrence.lean`).
- **Open question in Section 4**: Conjecture 1 ($B_{P,p} = p^{\deg(P)}$ for $r = 1$) is defined as a named `Prop` predicate `singleVarCheckBoundConjecture` (not an axiom) in `PrimeDichotomy.lean`; see `## Formalization Notes` for the nonconstancy hypothesis $\deg(P) > 0$.
- **Statement adjustments**: four statement adjustments across Sections 4–6 of `arXiv:2503.21988v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Preliminaries: Laurent polynomials, $\Lambda_k$, Frobenius) | `Papers/arxiv_2503_21988/LaurentDecimate.lean` | `constantTerm`, `laurentDeg`, `laurentLambda`, `expandVars`, `pow_prime_eq_expandVars_zmod`, `constantTerm_pow_mul_add_of_pow_eq_expandVars`, `laurentDeg_foldl_laurentLambda_le_max` |
| Section 3 (Rowland–Zeilberger linear representation & morphism) | `Papers/arxiv_2503_21988/LinearRep.lean` | `LaurentBoxIdx`, `laurentVec`, `rzMatrix`, `rzLinearRep`, `rzStateVec`, `rzMorphism`, `rzFixedPoint`, `rzMatrix_zero_pow_eq_single` |
| Section 4 (Prime-modulus dichotomy, check bound $B_{P,p}$, corollaries) | `Papers/arxiv_2503_21988/PrimeDichotomy.lean` | `rzCheckBound`, `hasAsymptoticDensity_one_constantTerm_mod_prime`, `constantTerm_mod_prime_dichotomy`, `isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff`, `isRecurrentOneSided_constantTerm_mod_prime`, `question_pow_sub_one_add_neg_one_not_recurrent` |
| Section 5 (Prime-power reduction $\tilde{P}$ & zero conversion) | `Papers/arxiv_2503_21988/PrimePowerReduction.lean` | `pow_prime_pow_eq_expandVars_zmod`, `maxPrimeExp`, `tildeLaurent`, `tildeLaurentZMod`, `tildeLaurent_pow_prime_eq_expandVars`, `tildeLaurent_idempotent`, `exists_dvd_constantTerm_pow_iff_tildeLaurent`, `tildeLaurentDegBound` |
| Section 5 (Prime-power dichotomy & block substitution) | `Papers/arxiv_2503_21988/PrimePowerDichotomy.lean` | `blockSubst`, `blockSubst_isLinearlyRecurrentOneSided`, `hasAsymptoticDensity_one_tildeLaurent_mod_prime_pow`, `constantTerm_mod_prime_pow_dichotomy`, `isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff`, `isRecurrentOneSided_constantTerm_mod_prime_pow` |
| Section 6 (Sequential tensor powers of Lie algebra representations) | `Papers/arxiv_2503_21988/LieMultiplicityRecurrence.lean` | `weylMultiplicityKernelLaurent`, `isotypicMultiplicity_tensorPower_mod_prime_pow_eq`, `lieTensorPower_multiplicity_mod_prime_pow_dichotomy`, `lieTensorPower_multiplicity_mod_prime_pow_linearlyRecurrent_iff`, `slTwo_erratum_checkBound_sign_discrepancy`, `slTwo_erratum_weylGroup_divisibility_discrepancy` |
| Root umbrella | `Papers/arxiv_2503_21988.lean` | Imports and re-exports all six modules above |
