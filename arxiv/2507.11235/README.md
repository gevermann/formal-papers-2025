# SET! From Groups to Games (`arXiv:2507.11235v1`)

Lean 4 formalization of the mathematical definitions, constructions, worked examples, and
theorems in Andrey Boris Khesin and Tanya Khovanova, *SET! From Groups to Games*
(`arXiv:2507.11235v1`).

## Formalization Notes

None. All compiled mathematical definitions, worked examples, and statements in Andrey Boris Khesin
and Tanya Khovanova, *SET! From Groups to Games* (`arXiv:2507.11235v1`), hold as stated and are
formalized in `Papers/arxiv_2507_11235/`.

## Source & Attribution

- **Title**: *SET! From Groups to Games*
- **Author(s)**: Andrey Boris Khesin, Tanya Khovanova
- **Copyright**: Copyright © 2025 Andrey Boris Khesin, Tanya Khovanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11235 (`arXiv:2507.11235v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, worked examples, and propositions in Sections 2–5 of
`arXiv:2507.11235v1` are formalized inside `namespace Papers.arxiv_2507_11235` and verified
with zero `sorry`s. Qualitative gameplay commentary in Section 5 (subjective aesthetic appeal,
ease of shuffling, and visual design preferences) is expository prose rather than formal
mathematical claims.

## Module Structure

- **`Papers/arxiv_2507_11235.lean`**: Root umbrella module re-exporting all submodules.
- **`Papers/arxiv_2507_11235/Defs.lean`**: Core card decks (`ClassicSetCard`, `ProSetDeck`,
  `EvenQuadCard`, `C53TCard`), set predicates (`IsClassicSet`, `IsProdIdentityTriple`,
  `IsProdIdentityList`, `IsAddIdentityList`, `IsEvenQuad`, `HasReflectionSymm`, `IsC53TSet`,
  `IsAPTriple`, `IsAddAPTriple`, `IsTorsorAPTriple`, `IsAddTorsorAPTriple`), and the three group
  models of the order-48 octahedral group (`WreathC2S3:= TauCeti.WreathProduct (Multiplicative
  (ZMod 2)) (Fin 3)`, `OctaDirectProduct`, `CubeOctaOrthogonalGroup`).
- **`Papers/arxiv_2507_11235/ProductIdentity.lean`** (Sections 2, 3 & 5):
  - Classical 81-card SET over $(\mathbb{Z}/3\mathbb{Z})^4$, characterization via $a + b + c = 0$,
    unique third-card completion, attribute-wise $S_3^4$ torsor invariance, and the Figure 1
    worked example (`classicSet_figure_example`).
  - General group product-to-identity games ($a b c = 1$ and arbitrary-length products), unique
    completion $c = (ab)^{-1}$, repetition conditions, identity removal ($|G| - 1$ cards), and
    even-parity of odd permutations in symmetric-group sets.
  - ProSet / Socks on $(\mathbb{Z}/2\mathbb{Z})^6 \setminus \{0\}$ (63 cards), the Figure 3
    worked example (`socks_figure_example`), the 7-card guaranteed-set pigeonhole theorem (in both
    `Finset.sum` and `IsAddIdentityList` forms), EvenQuads on $((\mathbb{Z}/2\mathbb{Z})^2)^3$
    (64 cards), attribute-wise $S_4^3$ torsor invariance, and the additive equivalence between
    ProSet and EvenQuads.
  - Full-group sum $\sum_{x \in \mathbb{Z}/n\mathbb{Z}} x = 0 \iff \mathrm{Odd}(n)$, failure of
    4-card torsor symmetry over $\mathbb{Z}/4\mathbb{Z}$, pentagon dihedral reflection symmetry
    characterizing zero-sum 5-multisets in $\mathbb{Z}/5\mathbb{Z}$, reflection symmetry for
    zero-sum 4-multisets in $\mathbb{Z}/4\mathbb{Z}$ alongside counterexamples for $n = 4$ and
    $n = 7$, and the 125-card C53T deck and worked Figure 6 example.
- **`Papers/arxiv_2507_11235/ArithmeticProgression.lean`** (Sections 4 & 5):
  - Three-term arithmetic-progression sets $b a^{-1} = c b^{-1} \iff c = b a^{-1} b$ in groups,
    equivalence with zero-sum sets in $(\mathbb{Z}/3\mathbb{Z})^\iota$, unique completion,
    two-sided bitorsor translation invariance, and abstract Mathlib `Torsor` / `AddTorsor`
    formulations (`IsTorsorAPTriple`, `IsAddTorsorAPTriple`, completion, symmetry, and left
    action invariance).
  - Self-collision criterion $b a^{-1} b = a \iff (b a^{-1})^2 = 1$, showing total degeneracy on
    ProSet, mixed behavior on $(\mathbb{Z}/4\mathbb{Z})^3$, and collision-free play on C53T
    $(\mathbb{Z}/5\mathbb{Z})^3$ alongside its Figure 7 worked example.
  - Full $S_3$-permutation invariance of arithmetic-progression triples when $(b a^{-1})^3 = 1$,
    and the single-card addition cap-set property.
- **`Papers/arxiv_2507_11235/OctahedralGames.lean`** (Section 4):
  - Four-card Figure 2 product-to-identity example (`beadedFourCards_isProdIdentityList`) and
    explicit beaded-wire arithmetic-progression calculation $c = b a b$ in
    $C_2 \wr S_3$ (`TauCeti.WreathProduct`).
  - Explicit group isomorphisms $C_2 \wr S_3 \simeq^* C_2 \times S_4 \simeq^* O_3(\mathbb{Z})$ of
    order 48, and verification of the dual octahedron/cube OCTA Set Figure 10 worked example.
  - Complete element order count in the octahedral group ($1$ of order $1$, $19$ of order $2$, $8$
    of order $3$, $12$ of order $4$, $8$ of order $6$) and exact pair collision probabilities
    $19/48$ (order-2 step) and $5/12$ ($c = a$).
  - Order 60 and non-commutativity of arithmetic-progression sets in A5SET over $A_5$.
