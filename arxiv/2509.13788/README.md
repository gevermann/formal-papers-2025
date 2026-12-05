# Formalization of *Homomorphic encryption schemes based on coding theory and polynomials* (`arXiv:2509.13788`)

A `sorry`-free Lean 4 (`v4.36.0`) formalization of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`),
covering every section (Sections 1–4.4, `main.tex`, lines 85–780)
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2509_13788`.

## Source & Attribution

- **Title**: *Homomorphic encryption schemes based on coding theory and polynomials*
- **Author(s)**: Giovanni Giuseppe Grimaldi
- **Copyright**: Copyright © 2025 Giovanni Giuseppe Grimaldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13788 (`arXiv:2509.13788`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier`:

- `TauCeti.InformationTheory.Coding.{Basic,Matrix,GeneratorParityCheck,MinimumDistance.Basic,EuclideanDual}`
  (`TauCeti.LinearCode`, `Matrix.generatedBy`, `Matrix.checkedBy`, `Set.hammingMinDist`,
  `Submodule.euclideanDual`, `Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one`).
- `TauCeti.RingTheory.MvPolynomial.Finrank` (`TauCeti.finrank_restrictTotalDegree`).
- `CslibFrontier.Crypto.Computational.Homomorphic.Basic` (`Cslib.Crypto.Homomorphic.Scheme`).
- `CslibFrontier.Crypto.Computational.Encryption.Basic` (`Cslib.Crypto.Encryption.game`,
  `Cslib.Crypto.Encryption.advantage`, `Cslib.Crypto.Encryption.WordAdversary`).
- `CslibFrontier.Foundations.Data.Code.ReedMuller` (`Cslib.Code.reedMuller`,
  `Cslib.Code.mem_reedMuller`).
- `Mathlib.RingTheory.AdjoinRoot`, `Mathlib.LinearAlgebra.Vandermonde`,
  `Mathlib.RingTheory.RootsOfUnity.Complex`, `Mathlib.InformationTheory.Hamming`.

## Modules and Main Results

All declarations live under `namespace Papers.arxiv_2509_13788` and are re-exported by
`Papers/arxiv_2509_13788.lean`.

| Module | Paper Section (`main.tex`) | Key Definitions & Theorems |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_13788/Preliminaries.lean` | Sections 1–2 (`85–189`) | `IsBinaryHomomorphism`, `CslibHomomorphicScheme`, `AlgebraicHomomorphicScheme`, `vectorSupport`, `hadamardProd`, `linearCode_exists_generator_and_parityCheck`, `coordMatrix`, `rankWeight`, `rank_coordMatrix_eq_rankWeight`, `rank_coordMatrix_indep_of_basis`, `polyMap`, `polyProd`, `idealMatrix`, `vecMul_idealMatrix_eq_polyProd`, `idealMatrix_mul`, `sIdealGenMatrix`, `sIdealParityCheckMatrix`, `generatedBy_sIdealGenMatrix_eq_checkedBy`, `preliminaries_sIdeal_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/Armknecht.lean` | Section 3.1 (`195–297`) | `EvaluationCode`, `IsTwoMultiplicative`, `IsMuMultiplicative`, `SpecialEvaluationCode`, `AdmitsSpecialZeroEncoding`, `mulPowerSpan`, `armknecht_decrypt_unique`, `armknecht_evalAdd_correct`, `armknecht_evalMult_correct`, `finrank_mvPoly_restrictTotalDegree_eq_choose`, `reedMullerEvalCode`, `reedMuller_isMuMultiplicative`, `reedMuller_admitsSpecialZeroEncoding`, `armknecht_nmin_le_bound`, `armknecht_reedMuller_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/ChallaGunta.lean` | Section 3.2 (`299–428`) | `binaryReedMuller`, `finrank_binaryReedMuller_eq_sum_choose`, `hammingMinDist_binaryReedMuller`, `cg1EncodeWord`, `cg1Embed`, `cg1Extract`, `cg1Decrypt`, `cg1EvalAdd`, `cg1EvalMult`, `cg1_decrypt_encrypt`, `cg1_evalAdd_correct`, `cg1_evalMult_correct`, `rowScaledMatrix`, `matrixHadamard`, `matrixPermOp`, `cg2Encrypt`, `cg2_decrypt_unique`, `cg2_evalAdd_correct`, `cg2_evalMult_correct`, `challaGunta_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/BogdanovLee.lean` | Section 3.3 (`429–477`) | `bogdanovLeeM`, `bogdanovLee_public_code_eq`, `bogdanovLeeEncrypt`, `bogdanovLeeDecrypt`, `IsBogdanovLeeDecryptVec`, `IsVandermondeDecryptVec`, `bogdanovLee_exists_decrypt_vec`, `bogdanovLee_decrypt_encrypt`, `bogdanovLee_evalAdd_correct`, `bogdanovLee_evalMult_correct`, `bogdanovLee_attack_system_equiv`, `bogdanovLee_attack_system_nonunique`, `BogdanovLeeSecurityConjecture`, `bogdanovLee_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/AguilarMelchor.lean` | Section 3.4 (`478–512`) | `extPolyProd`, `amErrorSpace`, `amProductErrorSpace`, `finrank_amProductErrorSpace_le`, `amDualCol`, `dualCol_vecMul_coordMatrix_eq_repr`, `amEncrypt`, `amDecrypt`, `amEvalAdd`, `amEvalPtMult`, `amEvalMult`, `amDecryptMult`, `am_decrypt_encrypt`, `am_evalAdd_correct`, `am_evalPtMult_correct`, `am_evalMult_correct`, `amAdditive_decrypt_encrypt`, `am_ciphertexts_irsd_syndrome`, `aguilarMelchor_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/DasguptaPal.lean` | Section 4.1 (`517–554`) | `IsBitPoly`, `dpModPoly`, `dpEncrypt`, `IsDPEncryption`, `dpDecrypt`, `dpRefresh`, `dpEvalAdd`, `dpEvalMult`, `dp_decrypt_encrypt`, `dp_evalAdd_correct`, `dp_evalMult_correct`, `dp_decrypt_refresh_eq`, `dasguptaPal_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/DowerahKrishnaswamy.lean` | Section 4.2 (`556–625`) | `centeredMod`, `roundInt`, `abs_roundInt_sub_le`, `roundInt_div_eq`, `DKMonomialIdx`, `finrank_dkPolySpace_eq_choose`, `dkEvalMatrix`, `dkEvalMatrix_mulVec_eq_eval`, `dkIdealEvalSubspace`, `dkEncrypt`, `dkDecryptRound`, `dkDecryptFloor`, `dk_dotProduct_encrypt`, `dk_decrypt_round_encrypt`, `dk_decrypt_floor_encrypt_of_nonneg`, `dk_evalAdd_correct`, `dk_hadamard_expansion`, `dowerahKrishnaswamy_nonvacuity_witness` |
| `Papers/arxiv_2509_13788/BFV.lean` | Section 4.3 (`627–698`) | `cyclotomicPoly`, `BFVRing`, `BFVRingMod`, `ringModMap`, `ringBasis`, `ringCoeffs`, `ringLiftCentered`, `ringLiftNonneg`, `ringRoundDiv`, `bfvDelta`, `bfvPublicKey`, `bfvEncrypt`, `bfvDecrypt`, `bfvDecryptNonneg`, `bfv_ct_eval_eq`, `bfv_decrypt_encrypt_of_dvd`, `bfv_decryptNonneg_encrypt_of_dvd`, `bfv_decrypt_encrypt_centered`, `bfv_evalAdd_encrypt_eq`, `bfv_evalAdd_correct_of_dvd`, `bfv_ct_mul_poly_eq`, `bfvRlk`, `bfv_rlk_eval_eq`, `bfvEvalMult`, `bfv_relinearize_scaled_error`, `bfv_evalMult_scaled_invariant_of_dvd`, `bfv_evalMult_correct_of_dvd`, `bfvLindnerPeikertCondition`, `bfv_nonvacuity_witness`, `bfv_lindnerPeikert_witness` |
| `Papers/arxiv_2509_13788/CKKS.lean` | Section 4.4 (`700–780`) | `ckksXi`, `ckksRoot`, `ckksRoot_pow_n`, `ckksRoot_injective`, `ckksSigma`, `ckksVandermonde`, `ckksVandermonde_conjTranspose_mul`, `ckksSigma_bijective`, `ckksSigmaEquiv`, `ckksH`, `ckksPi`, `ckksPiInv`, `ckksEncode`, `ckksDecode`, `ckks_decode_encode_error_le`, `ckksModulus`, `ringModReduce`, `ckksHWT`, `ckksPublicKey`, `ckksEncrypt`, `ckksDecrypt`, `ckks_decrypt_encrypt_eq`, `ckksEvalAdd`, `ckksEvk`, `ckks_evk_eval_eq`, `ckksEvalMult`, `ckks_evk_relinearize_scaled_error`, `ckksRescale`, `ckks_rescale_scaled_error`, `ckks_nonvacuity_witness` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2509.13788`), several
small indexing, sign, rounding, and matrix-dimension discrepancies were identified in the source
preprint. For each item below, we provide a compiling counterexample theorem under standard Lean
axioms alongside the repaired formalization:

1. **Polynomial isomorphism indexing (`main.tex:159`).**
   The source writes $\mathrm{poly}((v_1, \dots, v_m)) = \sum_{i=1}^m v_i x^i$, whose image omits
   nonzero constant terms whenever $x \mid f(x)$. This is witnessed by
   `Papers.arxiv_2509_13788.oneIndexedPolyMap_not_surjective_counterexample`; the formalization
   uses the standard $0$-indexed isomorphism `polyMap` ($\sum_{i=0}^{n-1} v_i x^i$).
2. **`s`-ideal parity-check matrix block ordering and sign (`main.tex:182–186`).**
   Pairing $G = (I_n \mid \mathrm{IM}_f(g_1) \mid \dots \mid \mathrm{IM}_f(g_{s-1}))$ with
   $H = (I_{n(s-1)} \mid [\mathrm{IM}_f(h_i)^T])$ swaps the identity and ideal-matrix blocks (and
   omits a minus sign in odd characteristic), so $G H^T \ne 0$ in general
   (`Papers.arxiv_2509_13788.sIdeal_swapped_parityCheck_counterexample`). The repaired
   `sIdealParityCheckMatrix` places $-\mathrm{IM}_f(g_i)^T$ in the left block and $I_{n(s-1)}$ in
   the right block, giving `generatedBy_sIdealGenMatrix_eq_checkedBy`.
3. **Reed–Muller degree inequality (`main.tex:258` vs. `main.tex:274`).**
   Section 3.1 defines $\mathcal{F}$ via $\deg(f) < \rho$ (`main.tex:258`) while stating dimension
   $\binom{t + \rho}{t}$ (`main.tex:274`); strict inequality instead has dimension
   $\binom{t + \rho - 1}{t}$ (`Papers.arxiv_2509_13788.reedMuller_strict_lt_dim_counterexample`).
   We formalize the standard inclusive bound $\deg(f) \le \rho$
   (`finrank_mvPoly_restrictTotalDegree_eq_choose`).
4. **Challa–Gunta Scheme 1 decryption indices and multiplication anchor (`main.tex:345, 360, 362`).**
   For orders $r \ge 2$ (`main.tex:345`), the index $2^{i-1}$ exceeds the block length $n = 2^m$
   once $i > m + 1$ (`Papers.arxiv_2509_13788.cg1_higher_order_index_out_of_bounds`). In
   addition, the product formula at `main.tex:360` requires the secret anchor coordinate `K 0`
   rather than ciphertext index `0` (`Papers.arxiv_2509_13788.cg1_anchor_mismatch_counterexample`),
   and `main.tex:362` prints $\mathrm{Encrypt}(c_3)$ in place of $\mathrm{Decrypt}(c_3)$. The
   repaired definitions `cg1Decrypt` and `cg1EvalMult` prove `cg1_decrypt_encrypt`,
   `cg1_evalAdd_correct`, and `cg1_evalMult_correct`.
5. **Bogdanov–Lee multiplicative degree doubling (`main.tex:446–456`).**
   Hadamard-multiplying two ciphertexts produces masking polynomials of degree up to $2(s/3)$ on
   the good coordinate set $S$, so a decryption vector $y$ annihilating only degrees $< s/3$ does
   not in general decrypt $c_1 \odot c_2$
   (`Papers.arxiv_2509_13788.bogdanovLee_evalMult_degree_t_counterexample`). Solving the
   corresponding degree-$2(s/3)$ Vandermonde dual system (which always exists when
   $2(s/3) + 1 \le |S|$) yields exact multiplicative decryption (`bogdanovLee_evalMult_correct`).
6. **Dasgupta–Pal refresh invariance (`main.tex:543–544`).**
   Reducing $c(x)$ modulo $R_k = z \cdot S_k$ leaves $c(x) \bmod S_k$ unchanged
   (`dp_decrypt_refresh_eq`), so refresh controls ciphertext bit-length growth without being able
   to reverse an overflow error once coefficients exceed $S_k$
   (`Papers.arxiv_2509_13788.dp_refresh_does_not_eliminate_mod_error`).
7. **Dowerah–Krishnaswamy floor decryption and multiplicative noise indices (`main.tex:605, 620`).**
   Under negative noise (`e = -1`), literal floor decryption `dkDecryptFloor` rounds down to the
   wrong parity bit (`Papers.arxiv_2509_13788.dk_decrypt_floor_counterexample`); we formalize
   both the repaired nearest-integer decryption (`dkDecryptRound`, `dk_decrypt_round_encrypt`) and
   literal floor decryption for nonnegative noise (`dk_decrypt_floor_encrypt_of_nonneg`). In the
   product expansion at `main.tex:620`, the cross-noise term is $p(m_1 e_2 + m_2 e_1)$ rather than
   $p(m_1 e_1 + m_2 e_2)$ (`dk_hadamard_expansion`,
   `Papers.arxiv_2509_13788.dk_mult_noise_index_swap_counterexample`).
8. **BFV literal nonnegative reduction modulo $q$ when $p \nmid q$ (`main.tex:650`).**
   When $p \mid q$, both centered (`bfvDecrypt`) and nonnegative (`bfvDecryptNonneg`) reduction
   modulo $q$ decrypt exact messages whenever $2|v_i| < \Delta$
   (`bfv_decrypt_encrypt_of_dvd`, `bfv_decryptNonneg_encrypt_of_dvd`). When $p \nmid q$,
   nonnegative reduction into $[0, q)$ can fail even under small negative noise
   (`Papers.arxiv_2509_13788.bfv_decrypt_nonneg_mod_counterexample` for $q = 19, p = 4, \Delta = 4$),
   whereas centered reduction succeeds under centered no-wrap bounds
   (`bfv_decrypt_encrypt_centered`).
9. **CKKS conjugate-mirror ordering, Vandermonde dimensions, and encoding (`main.tex:713, 721–731`).**
   In `main.tex:713`, $\pi(\mathbf{z})$ ends in $\overline{z_n}$ rather than $\overline{z_1}$; in
   `main.tex:721–727`, the displayed Vandermonde matrix has $n + 1$ columns ($0 \dots n$) instead
   of the square $n \times n$ matrix (`0 \dots n - 1`); and `main.tex:730–731` applies $A^{-1}$ a
   second time to the rounded integer vector $\tilde{\mathbf{a}} \in \mathbb{Z}^n$, which need not
   remain in $\mathbb{Z}^n$ (`Papers.arxiv_2509_13788.ckks_sigma_inv_not_int_counterexample`).
   Using the square Vandermonde matrix `ckksVandermonde` and taking $\tilde{\mathbf{a}}$ directly
   as the integer coefficients in $\mathbb{Z}[x]/(x^{2k}+1)$ yields the exact decoding bound
   `ckks_decode_encode_error_le` ($\|\mathrm{Decode}(\mathrm{Encode}(\mathbf{z})) - \mathbf{z}\|_\infty \le k/\Delta$).
10. **Minor notation typos.**
    `main.tex:154` prints $S_m^n$ in place of $S_w^n$ for the rank-weight sphere of radius $w$, and
    `main.tex:486` prints $f_i f_j$ in place of $x_i x_j$ in the product error subspace
    $\overline{\mathcal{X}}$.
