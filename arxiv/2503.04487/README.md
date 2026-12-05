# Positionality of Dumont–Thomas Numeration Systems for Integers

Lean 4 formalization of Savinien Kreczman, Sébastien Labbé, and Manon Stipulanti,
*"Positionality of Dumont--Thomas numeration systems for integers"* (`arXiv:2503.04487`).

## Formalization Notes

Source: Savinien Kreczman, Sébastien Labbé, and Manon Stipulanti,
*"Positionality of Dumont--Thomas numeration systems for integers"*, `arXiv:2503.04487`
(`paper-long.tex`).

### 1. Proposition `\label{pro: conjugate substitutions}` (`paper-long.tex`, lines 1614–1631)

- **Compiled statement**: Prior to Proposition `\label{pro: conjugate substitutions}` (Section 3.3,
  lines 1615–1616), for substitutions $\mu \colon A^* \to A^*$ and $\nu \colon B^* \to B^*$ with
  seeds $a \in A$ and $b \in B$, the relation $\mu \to \nu$ is defined by the existence of a
  morphism $h \colon A^* \to B^*$ satisfying $h(a) = b$ and $h(\mu(c)) = \nu(h(c))$ for every
  $c \in A$, and $(\mu, a)$ and $(\nu, b)$ are called *conjugate* if $\tau \to \mu$ and
  $\tau \to \nu$ for some substitution $\tau$. Proposition `\label{pro: conjugate substitutions}`
  (lines 1618–1621) states that $(\mu, a)$ and $(\nu, b)$ are conjugate if and only if the trees
  $\mathcal{T}_{\mu, a}$ and $\mathcal{T}_{\nu, b}$ are equal up to relabeling.
- **Note**: In the forward argument (lines 1626–1629), $h$ is applied node-by-node to the
  labels of $\mathcal{T}_{\tau, c_0}$ while preserving node out-degrees and tree shape, which
  requires $h$ to be a letter-to-letter coding ($|h(c)| = 1$ for every $c \in A$, matching
  Fabre 1995, Section 3.1). When $h \colon A^* \to B^*$ is allowed to map non-seed letters to words
  of length at least $2$, $\tau \to \mu$ can hold even when $\mathcal{T}_{\tau, c_0}$ and
  $\mathcal{T}_{\mu, a}$ have different shapes.
- **Counterexample under standing assumptions**: In
  `Papers/arxiv_2503_04487/Simplification.lean`, on `Fin 2`, `conjCounterTau`
  ($0 \mapsto 01$, $1 \mapsto 010$) and `conjCounterMu` ($0 \mapsto 001$, $1 \mapsto 0$) are both
  primitive substitutions (`isPrimitiveMorph_conjCounterTau`, `isPrimitiveMorph_conjCounterMu`) on
  minimal alphabets (`isMinimalAlphabetNat_conjCounterTau`, `isMinimalAlphabetNat_conjCounterMu`)
  with prolongable growing seed $0$ (`isProlongable_conjCounterTau_zero`,
  `isProlongable_conjCounterMu_zero`), with `conjCounterMu` Fabre-like (`isFabreLike_conjCounterMu`).
  Setting $\tau = \mathrm{conjCounterTau}$, $h_1 = \mathrm{id}$, and
  $h_2(0) = 0,\, h_2(1) = 01$ establishes unrestricted morphism-conjugacy
  (`areMorphismConjugateSubst_conjCounterTau_conjCounterMu`), whereas
  $\mathcal{T}_{\tau, 0}$ has root out-degree $2$ and $\mathcal{T}_{\mu, 0}$ has root out-degree $3$
  (`not_treeSameShape_conjCounterTau_conjCounterMu`).
- **Formalized statement**: `IntertwinesByCoding` and `AreConjugateSubst` formulate $\mu \to \nu$
  via letter-to-letter codings $h \colon A \to B$, and `areConjugateSubst_iff_treeSameShape` and
  `areConjugateSubst_iff_treeSameShape_of_minimal` establish the equivalence with
  `TreeSameShape μ a ν b` under Section 3.3's minimal-alphabet convention (which implies that the
  seed $a$ is growing via `IsSubstitution.isGrowingLetter_of_isMinimalAlphabetNat`).

## Source & Attribution

- **Title**: *Positionality of Dumont--Thomas numeration systems for integers*
- **Author(s)**: Savinien Kreczman, Sébastien Labbé, Manon Stipulanti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.04487 (`arXiv:2503.04487`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, construction, lemma, proposition, theorem, corollary, and concrete benchmark
example in `arXiv:2503.04487` (`paper-long.tex`) — together with all
cited background results from Dumont–Thomas (1989), Labbé–Lepšová (2024), Parry (1960), Fabre
(1995), and Charlier–Cisternino–Stipulanti (2022) — is formalized in
`namespace Papers.arxiv_2503_04487` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture
hypotheses.

Word morphisms, iterations, prolongability, and infinite fixed points are built on the shared
carrier `WordMorphism` (`PaperLib.Combinatorics.Words.Morphic`), and Rényi `β`-expansions and
Parry numbers are bridged to `Dynamics.betaMap`, `Dynamics.upperBetaOrbit`, and
`Dynamics.IsBetaNumber` (`PaperLib.Dynamics.IntervalMap.BetaTransformation`) via
`isParryNumber_iff_isBetaNumber`.

## Headline Results

- **Dumont–Thomas numeration systems over `ℕ` and `ℤ` (Section 2)**:
  - `existsUnique_letterAdmissible_fixedPoint_prefix` and `dtRepNat` / `dtRepNat_injective`.
  - `existsUnique_letterAdmissible_rightPeriodic_modEq`,
    `existsUnique_letterAdmissible_leftPeriodic_modEq`, `dtRepInt`, and `dtRepInt_injective`.
- **Main positionality characterization over `ℤ` (Sections 3.1–3.2)**:
  - `exists_cropped_left_baseLetterSetE` and `exists_cropped_right_baseLetterSetE`.
  - `forward_weights_of_evalPosInt`, `evalPosInt_mainWeight_dtRepInt`, and
    `isPositionalInt_dtRepInt_iff`, characterizing positionality via
    length constancy on the column-`-2`-augmented sets `letterSetE μ b a p j` together with
    `SatisfiesConditionC μ b a p r`.
- **Particular cases, Fabre-like substitutions, and Bertrand numeration systems (Section 3.3)**:
  - `IsMinimalAlphabetNat.isPositionalNat_dtRepNat_iff` and
    `IsPrimitiveMorph.isPositionalInt_dtRepInt_iff`.
  - `treeSameShape_of_const_length_on_nonFinalLetters` and
    `exists_single_nonFinalLetter_twoSidedTreeSameShape`.
  - `IsFabreLike.dtRepNat_eq_of_same_weights` and the
    7-letter period-3 non-uniqueness benchmark `exists_same_weights_dtRepNatPeriodic_nonUniqueDecomp`.
  - `areConjugateSubst_iff_treeSameShape` and `areConjugateSubst_iff_treeSameShape_of_minimal`
    (`\label{pro: conjugate substitutions}`; see `## Formalization Notes`).
  - `exists_isFabreLike_dtRepNat_eq_of_isParryBertrandSystem`,
    `not_isBertrandSystem_dtRepNat_dmnsNotBertrand`, and
    `IsFabreLike.isBertrandSystem_dtRepNat_iff_satisfiesWeakParry`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_04487/Preliminaries.lean` | Substitutions, primitivity, one- and two-sided substitution trees, periodic points, growing seeds, admissible sequences, Dumont–Thomas prefix decomposition, Tribonacci substitution |
| `Papers/arxiv_2503_04487/NumerationSystems.lean` | Positional numeration over `ℕ` and `ℤ`, `1* 2*`, two's complement, `dtRepNat`, `dtRepIntZero`, `dtRepInt` (`r mod p`), silver-mean and `abc` tables |
| `Papers/arxiv_2503_04487/Simplification.lean` | Non-final letters, minimal alphabets, single-non-final-letter tree simplification, Thue–Morse, `fabreLikeSubst` / `IsFabreLike`, coding conjugacy and morphism counterexample |
| `Papers/arxiv_2503_04487/MainResult.lean` | `baseLetterSetE`, `ColMinusTwoSameParent`, `letterSetE`, `SatisfiesConditionC`, cropping lemmas, `mainWeightU` / `mainWeightV`, and `isPositionalInt_dtRepInt_iff` |
| `Papers/arxiv_2503_04487/PrimitiveBenchmarks.lean` | Primitive specialization (`IsPrimitiveMorph.isPositionalInt_dtRepInt_iff`, `isPositionalInt_silverMeanPos`) and Section 3.1–3.2 benchmarks (`remarkEmptyESubst`, `phiPhiSqSubst`, `bcaSubst`, `bcdColTwoSubst`, `cursedSubst`, `cursedModifiedSubst`) |
| `Papers/arxiv_2503_04487/ParticularCases.lean` | Fixed-point positionality over `ℕ`, non-positivity of `abcSubst` and `silverMeanNonPosSubst`, unique Fabre-like weight decomposition, 7-letter period-3 non-uniqueness benchmark, zero-extension and lex-greatest prefix properties |
| `Papers/arxiv_2503_04487/RenyiParry.lean` | Rényi and quasi-greedy `β`-expansions of `1`, Parry's lexicographic characterization, `isParryNumber_iff_isBetaNumber`, weak-Parry ultimately periodic sequences |
| `Papers/arxiv_2503_04487/Bertrand.lean` | `bertrandWeights`, `greedyRep`, canonical, non-canonical, and trivial Bertrand systems, `IsParryBertrandSystem`, `IsBertrandSystem`, and Bertrand structural properties |
| `Papers/arxiv_2503_04487/BertrandFabre.lean` | Fabre's theorem, Parry–Bertrand realization via Fabre-like substitutions, non-Bertrand Fabre-like benchmark, and weak-Parry equivalence |
| `Papers/arxiv_2503_04487.lean` | Top-level umbrella re-exporting all modules |
