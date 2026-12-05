# Adaptive Chosen-Ciphertext Security of Distributed Broadcast Encryption

## Source & Attribution

- **Title**: *Adaptive Chosen-Ciphertext Security of Distributed Broadcast Encryption*
- **Author(s)**: Kwangsu Lee
- **Copyright**: Copyright © 2025 Kwangsu Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10338 (`arXiv:2506.10338`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Kwangsu Lee's paper *Adaptive Chosen-Ciphertext Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

The formalization covers all definitions, constructions, correctness proofs, and concrete security reductions of the paper:

1. **Cryptographic primitives (Section 2)**: asymmetric prime-order bilinear groups (`ZMod p`-modules), the asymmetric $\ell$-BDHE assumption (Assumption 1), collision-resistant hash functions (CRHF) and key-derivation functions (KDF), symmetric key encryption (SKE) and one-message indistinguishability (OMI, built directly on `Cslib.Crypto.Cipher`), and one-time signatures (OTS) and strong unforgeability (SUF, built directly on `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.forgeExperiment`, `Cslib.Crypto.Signer.oneTime`, and `Cslib.Crypto.freshPair`).
2. **DBE syntax and security models (Section 3)**: distributed broadcast encryption (`DBEScheme`), key validity (`IsAlwaysValid`), correctness, SS-CCA / AD-CCA / AA-CCA security games, and the exact reduction from AA-CCA to AD-CCA (Lemma 3.1).
3. **Constructions and correctness (Section 4)**: the pairing-based semi-static CCA-secure scheme `DBE_SS` with CHP batch-verification soundness ($\le 1 / 2^{\ell_b}$) and correctness (Theorem 4.1), and the generic adaptive CCA-secure transformation `DBE_AD` from `(DBE_SS, SKE, OTS)` and its correctness (Theorem 4.2).
4. **Concrete security proofs (Section 5)**: the semi-static CCA security reduction of `DBE_SS` to $(L+1)$-BDHE, CRHF, and KDF (Theorem 5.1), the adaptive CCA hybrid proof for `DBE_AD` through games $G_0$–$G_4$ via OTS strong unforgeability, Gentry–Waters lazy coupling (`DBE_SS` SS-CCA), and SKE OMI (Lemmas 5.3–5.6 and Theorem 5.2), and end-to-end AD-CCA and AA-CCA bounds for `DBE_AD` instantiated with `DBE_SS`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_10338.*`) | Module |
| :--- | :--- | :--- |
| Assumption 1 ($\ell$-BDHE, L288) | `BilinearGroup`, `BDHEInstance`, `bdheAdvantage` | `Primitives` |
| Definitions 2.1–2.2 (SKE & OMI, L313, L333) | `SKEScheme`, `SKEScheme.Correct`, `SKEScheme.omiAdvantage` | `Primitives` |
| Definitions 2.3–2.4 (OTS & SUF, L365, L386) | `OTSScheme`, `OTSScheme.Correct`, `otsSufAdvantage` | `Primitives` |
| Definition 3.1 & Remark 1 (DBE, L433, L473) | `DBEScheme`, `DBEScheme.IsAlwaysValid`, `DBEScheme.Correct` | `DBE` |
| Definition 3.2 (SS-CCA, L499) | `ssCcaWorld`, `ssCcaExperiment`, `ssCcaAdvantage` | `DBE` |
| Definition 3.3 (AD-CCA, L563) | `adCcaWorld`, `adCcaExperiment`, `adCcaAdvantage` | `DBE` |
| Definition 3.4 (AA-CCA, L629) | `aaCcaWorld`, `aaCcaExperiment`, `aaCcaAdvantage` | `DBE` |
| Lemma 3.1 (`lem:conv-ad-to-aa`, L686) | `aaCcaAdvantage_eq_adCcaAdvantage` | `DBE` |
| Section 4.1 (`DBE_SS`, L696) & Theorem 4.1 (`thm:dbe-sscca-correct`, L912) | `dbeSSScheme`, `dbeSS_isValid_soundness_le`, `dbeSS_correct` | `SSConstruction` |
| Section 4.2 (`DBE_AD`, L823) & Theorem 4.2 (`thm:dbe-adcca-correct`, L958) | `dbeADScheme`, `dbeAD_correct` | `ADConstruction` |
| Theorem 5.1 (`thm:dbe-sscca-sec`, L992) | `dbeSS_ssCcaAdvantage_le`, `dbeSS_ssCcaAdvantage_le_of_uniform_hash2` | `SSSecurity` |
| Lemma 5.3 (`lem:dbe-adcca-g0-g1`, L1218) | `adCca_g0'_g1'_eq`, `adCca_g0_g1_le` | `ADSecurity` |
| Lemma 5.4 (`lem:dbe-adcca-g1-g2`, L1366) | `adCca_g1'_g2'_eq`, `adCca_g1_g2_le` | `ADSecurity` |
| Lemma 5.5 (`lem:dbe-adcca-g2-g3`, L1421) | `adCca_g2_g3_eq` | `ADHybrids` |
| Lemma 5.6 (`lem:dbe-adcca-g3-g4`, L1477) | `adCca_g3_g4_eq` | `ADHybrids` |
| Theorem 5.2 (Adaptive CCA Security, L1163) | `dbeAD_adCcaAdvantage_le`, `dbeAD_of_dbeSS_adCcaAdvantage_le`, `dbeAD_of_dbeSS_aaCcaAdvantage_le` | `ADSecurity` |
| Joint non-vacuity witness (`p = 5`, `L = 2`, $\ell_b = 2$) | `concrete_joint_nonvacuity_witness` | `Witnesses` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2506.10338`), six places required minor clarifications or explicit hypotheses so that the statements and reductions hold formally:

1. **Asymmetric $(L+1)$-BDHE challenge tuple (Assumption 1, `main.tex:293–295` vs. Theorem 5.1, `main.tex:1000–1003`)**: Assumption 1 (`main.tex:293–295`) displays $g^a,\dots,g^{a^\ell}, g^c$ in $\mathbb{G}_1$ and $\hat{g}^a,\dots,\hat{g}^{a^\ell}, \hat{g}^{a^{\ell+2}},\dots,\hat{g}^{a^{2\ell}}$ in $\mathbb{G}_2$ (without $\hat{g}^c$ or upper powers in $\mathbb{G}_1$), whereas the simulator $\mathcal{B}_1$ in the proof of Theorem 5.1 (`main.tex:1000–1003`, `1027`, `1061`, `1072`) uses upper powers $g^{a^{\ell+2}},\dots,g^{a^{2\ell}}$ in $\mathbb{G}_1$ as well as both $g^b \in \mathbb{G}_1$ and $\hat{g}^b \in \mathbb{G}_2$ (corresponding to $g^c$ and $\hat{g}^c$). `BDHEInstance` encodes this full asymmetric $\ell$-BDHE tuple used by the proof.
2. **Index bounds in `DBE_SS.GenKey` / `DBE_SS.IsValid` (`main.tex:766`, `774–782`) and $D_2$ hat (`main.tex:1049`, `1053`, `1089–1091`)**: In `DBE_SS.GenKey` (`main.tex:766`), the list of cross-terms omits $k = 1$ (writing $2 \le k \ne L+2-i \le L+1$), whereas the simulator $\mathcal{B}_1$ in Theorem 5.1 (`main.tex:1047`) needs $V_{j,1}$ to compute $D_1$. Meanwhile, `DBE_SS.IsValid` (`main.tex:774–782`) writes $UPK_j \in \mathbb{G} \times \hat{\mathbb{G}} \times \mathbb{G}^{2L}$ and $2 \le k \ne L+2-j \le 2L+2$ (with $k$ up to $2L+2$ rather than $L+1$). Similarly, the simulator's $D_2$ term in `main.tex:1049` omits the hat on $\hat{g}$. The formalization uses the uniform range $1 \le k \ne L+2-i \le L+1$ (`Fin (L + 1) → Option G₁` with `none` at `ssMissingIdx i`) and places $D_2 \in \mathbb{G}_2$ so that `DBE_SS.IsValid`, `DBE_SS.Decaps`, Theorem 4.1, and Theorem 5.1 are algebraically consistent.
3. **KDF / uniformity requirement on $H_2$ in Theorem 5.1 (`main.tex:992–995`, `1065`)**: The theorem statement assumes only $(L+1)$-BDHE and collision resistance of $H_1$, while the proof step at `main.tex:1065` treats $H_2(Z)$ for uniform $Z \in \mathbb{G}_T$ as a uniform session key in $\mathcal{K}$. Without a key-derivation / uniformity assumption on $H_2$, the theorem statement does not hold: `Papers.arxiv_2506_10338.dbeSS_ssCca_insecure_of_const_hash2` proves under standard Lean axioms that if $H_2$ is constant (`fun _ _ ↦ k₀`), the explicit 0-query adversary `constHash2Adversary` achieves exact SS-CCA guessing advantage $1/2 - 1/(2|\mathcal{K}|)$ regardless of BDHE or CRHF. `dbeSS_ssCcaAdvantage_le` adds the exact $+\frac{1}{2}\mathrm{Adv}^{\mathrm{KDF}}$ term, and `dbeSS_ssCcaAdvantage_le_of_uniform_hash2` recovers the exact bound without the KDF term whenever $H_2(\mathrm{hk}_2, \cdot)$ maps uniform $\mathbb{G}_T$ to uniform $\mathcal{K}$.
4. **SS-CCA experiment alignment (`main.tex:499–546` vs. `main.tex:1034–1144` and `1237–1305`)**: To align Definition 3.2 with both the proof of Theorem 5.1 and its invocation in Lemmas 5.3–5.4:
   - the challenge auxiliary input $AU^*$ is committed at `Init` (`main.tex:1007`, `1240`);
   - decryption queries for $i \in S \cap \tilde{S}$ may include adversary-supplied keys on $S \setminus \tilde{S}$ provided they satisfy `IsAlwaysValid` (`main.tex:1299`);
   - the CRHF reduction $\mathcal{B}_2$ checks the ciphertext pairing equation before checking $\omega = \omega^*$ (`main.tex:1118–1120`);
   - Phase-2 admissibility requires $(C_1, AU) \neq (C_1^*, AU^*)$ (`hallow` in `dbeSS_ssCcaAdvantage_le`), which weakens standalone Theorem 5.1 relative to Definition 3.2's $CH \neq CH^*$ condition, while remaining sufficient (since it is implied automatically by $AU \neq AU^*$, `ssAllowNeAux`, in Lemmas 5.3–5.4) to yield full $CH \neq CH^*$ AD-CCA security in Theorem 5.2;
   - the Phase-1 guessing probability for hitting $C_1^*$ prior to the challenge is tracked explicitly as $+q_1 / p$ in Theorem 5.1.
5. **SKE OMI hypothesis in Theorem 5.2 (`main.tex:1163–1166` vs. `main.tex:1213`, `1421`, `1477`)**: The statement of Theorem 5.2 omits the OMI security assumption on `SKE` even though the proof directly invokes SKE OMI in Lemmas 5.5 and 5.6 (`main.tex:1213`). Without OMI security of `SKE`, the statement does not hold: `Papers.arxiv_2506_10338.dbeAD_adCca_insecure_of_trivial_ske` proves under standard Lean axioms that if `ske.cipher.encrypt _ m = pure m`, the explicit 0-query adversary `trivialSkeAdversary` achieves exact AD-CCA guessing advantage $1/2 - 1/(2|\mathcal{CK}|)$ regardless of the security of `DBE_SS` and `OTS`. `dbeAD_adCcaAdvantage_le` includes the explicit `hskeKey`, `hskeLen`, and `2 * ske.omiAdvantage` terms (noting also the standard factor of $2$ converting between two-world distinguishing advantage and bit-guessing advantage `Adv = |Pr[μ = μ'] - 1/2|`).
6. **Tracking `DQ` in AA-CCA (Definition 3.4, `main.tex:636`, `648`, `656` and Lemma 3.1, `main.tex:686`)**: Line 636 initializes `DQ = ∅`, while the Corrupt and Decaps clauses at lines 648 and 656 omit the `i ∉ DQ` check and `DQ` update. Including the matching `DQ` tracking in `aaPhase1Oracle` and `aaPhase2Oracle` aligns Definition 3.4 with Definition 3.3 and yields exact advantage equality in Lemma 3.1 (`aaCcaAdvantage_eq_adCcaAdvantage`).

## Modules

- `Papers/arxiv_2506_10338.lean`: top-level module exporting the full formalization.
- `Papers/arxiv_2506_10338/Primitives.lean`: Section 2 primitives (`BilinearGroup`, `BDHEInstance`, CRHF, KDF, `SKEScheme` via `Cslib.Crypto.Cipher`, `OTSScheme` via `Cslib.Crypto.Signature.Scheme`).
- `Papers/arxiv_2506_10338/DBE.lean`: Section 3 syntax, correctness, SS-CCA / AD-CCA / AA-CCA models, and Lemma 3.1.
- `Papers/arxiv_2506_10338/SSConstruction.lean`: Section 4.1 `DBE_SS`, CHP batch-verification soundness, and Theorem 4.1.
- `Papers/arxiv_2506_10338/ADConstruction.lean`: Section 4.2 `DBE_AD` and Theorem 4.2.
- `Papers/arxiv_2506_10338/SSReductions.lean`: Section 5.1 oracle detection and explicit reductions `bdheSim`, `crhfFinder`, and `kdfDistinguisher`.
- `Papers/arxiv_2506_10338/SSSecurity.lean`: Section 5.1 Theorem 5.1 (`dbeSS_ssCcaAdvantage_le`, `dbeSS_ssCcaAdvantage_le_of_uniform_hash2`) and KDF counterexample (`dbeSS_ssCca_insecure_of_const_hash2`).
- `Papers/arxiv_2506_10338/ADHybrids.lean`: Section 5.2 hybrid games $G_0$–$G_4$ / $G_0'$–$G_4'$, OTS forgery hop, and Lemmas 5.5 and 5.6.
- `Papers/arxiv_2506_10338/ADReductions.lean`: Sampling lemmas, nested oracle interpreter `runADInSS`, SS-CCA simulator `adSSSimExp`, and fixed-key eager definitions.
- `Papers/arxiv_2506_10338/ADSimEager.lean`: Eager key-sampling equivalence for `adSSSimExp` (Lemma B).
- `Papers/arxiv_2506_10338/ADSecurity.lean`: Eager equivalence for $G_j'$ (Lemma A), Gentry–Waters lazy-coupling equivalence (Lemma C), Lemmas 5.3–5.4, Theorem 5.2, and end-to-end AD-CCA and AA-CCA instantiations.
- `Papers/arxiv_2506_10338/Witnesses.lean`: SKE OMI counterexample (`dbeAD_adCca_insecure_of_trivial_ske`) and concrete non-degenerate joint non-vacuity witness (`concrete_joint_nonvacuity_witness`).
