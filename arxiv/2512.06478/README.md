# Algebra in Algorithmic Coding Theory (`arXiv:2512.06478v1`)

Lean 4 formalization of Madhu Sudan, *Algebra in Algorithmic Coding Theory* (`arXiv:2512.06478v1`).

## Source & Attribution

- **Title**: *Algebra in Algorithmic Coding Theory*
- **Author(s)**: Madhu Sudan
- **Copyright**: Copyright © 2025 Madhu Sudan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06478 (`arXiv:2512.06478v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems in this formalization are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers Sections 1–7 of `arXiv:2512.06478v1` (`arxiv-v2.tex`):

- **Section 1 (Problem Definition and Key Parameters)**: Normalized Hamming distance $\delta(x, y)$,
  $p$-bounded adversarial channels, $(p, L)$-list decoders, $p$-error-correction schemes ($L = 1$),
  $(R, p, q, L)$-coding schemes of blocklength $n$ (Definition 1.1), code minimum distance via the
  canonical `Set.hammingMinDist` carrier, normalized minimum distance $\delta(C)$, rate
  $R(C) = (\log_q |C|) / n$, rate preservation under injective encoding, and unique decoding up to
  error fraction $\delta(C) / 2 - 1 / (2n)$.
- **Section 2 (Upper Bounds on the Rate)**: The finite-blocklength and asymptotic Singleton bounds
  $\delta(C) \le 1 - R(C) + 1/n$ and $\delta \le 1 - R$, and the list-decoding capacity upper bound
  $p \le 1 - R$ for infinite families of coding schemes with polynomially bounded list size
  (Theorem 2.1).
- **Section 3 (The Reed–Solomon Codes)**: Reed–Solomon evaluation encoding and codes over finite
  fields (Definition 3.1, bridged to `TauCeti.reedSolomonCode`), exact minimum Hamming distance
  $n - k + 1$ and normalized distance $\delta(C^{\mathrm{RS}}) = 1 - k/n + 1/n$ (Theorem 3.2), and
  unique decoding up to $(n - k) / 2$ symbol errors.
- **Section 4 (Basic Reed–Solomon List Decoding)**: Bivariate polynomial interpolation of bidegree
  at most $(\lfloor\sqrt{n}\rfloor, \lfloor\sqrt{n}\rfloor)$ vanishing on $\{(a, r(a)) \mid a \in S\}$
  (Lemma 4.1), the plane Bézout divisibility criterion for
  $Y - p(X) \mid Q(X, Y)$ (Lemma 4.2), and the basic Reed–Solomon
  list-decoding theorem for agreement $t > k \sqrt{n}$ with list size at most $\lfloor\sqrt{n}\rfloor$
  (Theorem 4.3).
- **Section 5 (Optimizing List Decoding: Weighted Degrees and Multiplicities)**: The combinatorial
  inclusion–exclusion list-size bound $L \le 2n / k$ for $t \ge \sqrt{2kn}$ (Footnote 4),
  unbalanced bidegree interpolation, $(d_x, d_y)$-weighted degrees (Definition 5.1),
  $(1, k - 1)$-weighted degree interpolation and Bézout divisibility (Lemma 5.2
  and Lemma 5.3), weighted-degree
  Reed–Solomon list decoding for $t > \sqrt{2kn}$ with explicit list-size bound
  $\lfloor\sqrt{2kn}\rfloor$ (Theorem 5.4), the degree-$1$ Berlekamp–Welch unique decoder
  correcting $(n - k) / 2$ errors (agreement $t \ge (n + k) / 2$), univariate and bivariate root
  multiplicities via Taylor shifts $Q(X + a, Y + b)$ (Definitions 5.5 and 5.6), multiplicity
  interpolation and Bézout divisibility (Lemma 5.7 and Lemma 5.8), and the Guruswami–Sudan list-decoding theorem achieving the
  Johnson bound $t > \sqrt{kn}$ with explicit polynomial list-size bound
  $L \le \lfloor\sqrt{(kn + 1)(kn + 2)kn}\rfloor$ (Theorem 5.9).
- **Section 6 (Achieving Capacity: Folded Reed–Solomon Codes)**: Combinatorial list-decoding
  capacity achievability via the finite probabilistic counting method and the converse rate bound
  $k \le (1 - p + \epsilon) n$ (Theorem 6.1), overlapping and
  non-overlapping Folded Reed–Solomon (FRS) codes (Definition 6.2), the linear-algebraic
  list-decoding algorithm for overlapping FRS codes with triangular linear-system solution-space
  cardinality at most $q^{s-1} \le q^s$ for agreement $t \ge (n - k) / (s + 1) + k$ (Lemma 6.3), the rate-improving dilution map $\phi^{(s, s')}$ and its
  injectivity, code-transformation, rate-transformation, and relative-distance preservation
  properties (Proposition 6.4), and the capacity-achieving theorem for
  infinite families of Folded Reed–Solomon codes over prime fields $\mathbb{F}_q$ with
  $|S| = \Omega_s(q)$ decoding from error fraction $1 - R - \epsilon$ with polynomial list size
  $q^{s'}$ (Theorem 6.5).
- **Section 7 (Subsequent Developments)**: Constant-alphabet list-decoding capacity over alphabets
  of size $q = 2^{O(\epsilon^{-2})}$ (Theorem 7.1), the
  ideal-theoretic polynomial remainder encoding $P(X) \bmod E_i(X)$ of
  Bhandari–Harsha–Kumar–Sudan recovering Reed–Solomon and Folded Reed–Solomon bundles, and the
  tensor product code $C_1 \otimes C_2$ (typed on `TauCeti.LinearCode`) of Elias and
  Hemenway–Ron-Zewi–Wootters with product minimum weight $d_1 d_2$.

Algorithmic results are formalized via their mathematical input-output guarantees — existence of
nonzero interpolating polynomials, exact divisibility and linear solution-space cardinality bounds,
explicit polynomial list-size bounds, and channel list-decoding predicates (`IsListDecoder` and
`HasCodingScheme`) — rather than a formal Turing-machine or circuit running-time complexity model.
Accordingly, for Theorem 7.1, the non-complexity-bounded existential
statement is proved directly from the probabilistic counting construction of Theorem 6.1 (which
already yields alphabet size $q = 2^{O(\epsilon^{-1})} \le 2^{O(\epsilon^{-2})}$) rather than via
explicit graph-theoretic code concatenation.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1: Problem Definition and Key Parameters (Definition 1.1) | `Papers/arxiv-2512.06478/Defs.lean`, `Papers/arxiv-2512.06478/CodingBounds.lean` | `normHammingDist`, `IsBoundedChannel`, `IsListDecoder`, `IsErrorCorrectionScheme`, `CodingScheme`, `HasCodingScheme`, `codeNormMinDist`, `codeRate`, `codeRate_image_of_injective`, `exists_isListDecoder_one_of_le_half_codeNormMinDist_sub`, `not_isListDecoder_one_of_half_codeNormMinDist_le` |
| Section 2: Upper Bounds on the Rate (Theorem 2.1) | `Papers/arxiv-2512.06478/CodingBounds.lean` | `wordProj`, `hammingMinDist_le_sub_of_pow_lt_card`, `singleton_bound_finite`, `singleton_bound_asymptotic`, `not_isListDecoder_of_mul_pow_lt_pow`, `IsPolyBounded`, `listDecoding_error_fraction_le_one_sub_rate` |
| Section 3: The Reed–Solomon Codes (Definition 3.1, Theorem 3.2) | `Papers/arxiv-2512.06478/CodingBounds.lean` | `rsMsgPoly`, `rsEncode`, `rsCode`, `mem_coe_rsCode_iff_mem_reedSolomonCode`, `codeRate_rsCode`, `hammingMinDist_rsCode`, `codeNormMinDist_rsCode`, `rs_unique_poly_of_disagree_le_half`, `rs_exists_unique_decoder`, `hasCodingScheme_rs_zmod_five` |
| Section 4: Basic Reed–Solomon List Decoding (Lemma 4.1, Lemma 4.2) | `Papers/arxiv-2512.06478/ReedSolomonListDecoding.lean`, `Papers/arxiv-2512.06478/ListDecodingCapacity.lean` | `bivCoeff`, `bivEval`, `bivSubst`, `HasBidegreeLE`, `rsAgreementSet`, `rsAgreementCount`, `rsDecodedList`, `exists_biv_interp`, `biv_bezout`, `basic_rs_list_decoding`, `exists_basic_rs_isListDecoder` |
| Section 5.1: Inclusion–Exclusion, Weighted Degrees, and Berlekamp–Welch (Lemma 5.2, Lemma 5.3) | `Papers/arxiv-2512.06478/ReedSolomonListDecoding.lean`, `Papers/arxiv-2512.06478/ListDecodingCapacity.lean` | `rs_inclusion_exclusion_quad_bound`, `rs_inclusion_exclusion_list_size_le`, `HasWeightedDegLE`, `exists_weighted_biv_interp`, `weighted_biv_bezout`, `weighted_rs_list_decoding`, `berlekamp_welch_unique_decoding`, `berlekamp_welch_zmod_five_one_error`, `exists_weighted_rs_isListDecoder` |
| Section 5.2: Multiplicities and Guruswami–Sudan (Lemma 5.7, Lemma 5.8, Theorem 5.9) | `Papers/arxiv-2512.06478/GuruswamiSudan.lean`, `Papers/arxiv-2512.06478/ListDecodingCapacity.lean` | `univShift`, `HasUnivRootMultiplicity`, `bivShift`, `HasBivRootMultiplicity`, `exists_mult_biv_interp`, `mult_biv_bezout`, `mult_biv_bezout_div_lt`, `guruswami_sudan_rs_list_decoding`, `exists_guruswami_sudan_rs_isListDecoder` |
| Section 6.1–6.2: Combinatorial Capacity and Overlapping FRS Decoder (Theorem 6.1, Lemma 6.3) | `Papers/arxiv-2512.06478/Defs.lean`, `Papers/arxiv-2512.06478/FoldedReedSolomon.lean`, `Papers/arxiv-2512.06478/ListDecodingCapacity.lean` | `combinatorial_list_decoding_capacity`, `frsShiftPoly`, `frsBundleEval`, `frsEncode`, `frsCode`, `IsNonOverlappingFRS`, `FRSInterpPoly`, `HasFRSInterpDegBound`, `exists_overlap_frs_interp`, `overlap_frs_bezout`, `overlap_frs_solutions_card_le`, `overlap_frs_list_decoder` |
| Section 6.3: Dilution Map and FRS Capacity (Proposition 6.4, Theorem 6.5) | `Papers/arxiv-2512.06478/FoldedReedSolomonCapacity.lean` | `dilutionSymbol`, `dilutionSymbol_injective`, `dilutionWord`, `normHammingDist_dilutionWord_le`, `dilutionWord_frsEncode_eq`, `frsEncode_diluted_injective`, `codeRate_diluted_frsCode`, `frs_achieves_list_decoding_capacity`, `exists_infinite_frs_achieves_list_decoding_capacity`, `isNonOverlappingFRS_zmod_seven`, `codeRate_frsCode_zmod_seven` |
| Section 7: Subsequent Developments (Theorem 7.1) | `Papers/arxiv-2512.06478/ListDecodingCapacity.lean` | `constant_alphabet_list_decoding_capacity`, `polyRemainderEncode`, `polyRemainderEncode_X_sub_C`, `eval_polyRemainderEncode_foldedBundle`, `tensorCode`, `mul_le_hammingNorm_of_mem_tensorCode`, `mul_le_hammingDist_of_mem_tensorCode`, `hammingNorm_tensorOuterProd` |
