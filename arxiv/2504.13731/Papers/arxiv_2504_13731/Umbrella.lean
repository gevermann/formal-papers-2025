module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13731.Assortativity
public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BPCCoding
public import Papers.arxiv_2504_13731.BlockDecoding
public import Papers.arxiv_2504_13731.CodingTheorems
public import Papers.arxiv_2504_13731.FiniteLengthBounds
public import Papers.arxiv_2504_13731.PartialErrorExponent
public import Papers.arxiv_2504_13731.TwoChannelCoding

/-!
# Systematic Bernoulli Generator Matrix Codes (`arXiv:2504.13731v1`)

Lean 4 formalization of Yixin Wang, Fanhui Meng, and Xiao Ma, *"Systematic Bernoulli Generator
Matrix Codes"* (`arXiv:2504.13731v1`), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Submodules

- `Papers.arxiv_2504_13731.BIOSChannel`: Measure-theoretic BIOS memoryless channels
  (`BIOSChannel`), partial mutual informations `I_0(p), I_1(p)`, channel capacity `C`, and
  Lemma 1.
- `Papers.arxiv_2504_13731.BlockDecoding`: Memoryless `n`-fold and two-channel product measures,
  frame and bit error rates (`frameErrorRate`, `bitErrorRate`), constructive measurable maximum
  likelihood decoding (`densityMLDecoder`), and Bayes optimality.
- `Papers.arxiv_2504_13731.PartialErrorExponent`: Matrix density (Definition 1) with Chebyshev
  concentration, parity-check success probability (`lemma_for_rho`), partial error exponent
  (Theorem 6), and list coset decoding algorithms (Theorem 7).
- `CodingTheorems`: Ensemble IOWEF/BPC weight enumerators and Theorem 1 for systematic binary
  linear codes.
- `Papers.arxiv_2504_13731.TwoChannelCoding`: Constructive two-step decoder (`twoStepDecoder`),
  the two-channel coding theorem (`twoChannel_SBGMC_coding_theorem`), and Theorem 2 for
  systematic BGM codes.
- `BPCCoding`: Noiseless parity-check reduction, Theorem 3, BPC linear codes (`bpcCode`) and
  Corollary 1, regular `(3, 6)` LDPC
  threshold check (`regular_3_6_ldpc_threshold_witness`), and intended-domain joint witness.
- `FiniteLengthBounds`: Systematic IOWEF, BPSK-AWGN channel, Theorem 4, Theorem 5, and greedy
  orthogonal
  row selection (`greedyOrthogonalRows`).
- `Papers.arxiv_2504_13731.Assortativity`: Tanner bipartite graphs (`bgmBipartiteGraph`),
  Newman's dart-normalized assortativity coefficient (`assortativityCoeff`, `r ∈ [-1, 1]`),
  biregular and `k = m` witnesses, and configuration-model probability kernels.
-/

namespace Papers.arxiv_2504_13731

end Papers.arxiv_2504_13731
