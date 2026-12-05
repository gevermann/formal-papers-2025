# Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol

Lean 4 formalization of *Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol* by Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz, and Syed Rafiul Hussain (`arXiv:2502.04915`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol*
- **Author(s)**: Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz, Syed Rafiul Hussain
- **Copyright**: Copyright © 2025 Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz, Syed Rafiul Hussain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04915 (`arXiv:2502.04915`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, cryptographic algorithms, security theorems, corollaries, and 5G protocol claims in `main.tex`:

- **Definitions 1–3 (`main.tex:197-221`)**: Identity-based signature syntax and ROM correctness (`IBSScheme`, `IBSScheme.Correct`), two-random-oracle EU-CMA security experiment (`ibsEufCmaGame`), and the Elliptic Curve Discrete Logarithm game (`ecdlGame`, wrapping `Cslib.Crypto.Protocols.SigmaProtocol.oneWayGame` and `schnorrKeyGen`).
- **Algorithm 1 (`alg:IBS`, `main.tex:356-402`)**: Combinatorial parameters `E2IBSParams` (`2^κ ≤ C(t, k)`), PRF-instantiated `e2ibsScheme` (`Setup`, `Extract`, `Sign`, `Verify`), completeness (`e2ibsScheme_correct`), ideal-PRF EU-CMA game (`e2ibsIdealEufCmaGame`), and the compromised-PKG single-point-of-failure attack (`alg1_single_point_of_failure`).
- **Algorithm 2 (`alg:IBS_lawful`, `main.tex:404-448`)**: Two-party key generation (`userKeyGen`, `lawfulExtract`, `lawfulExtractWithSeq`, `arisPartialKeyVerify`, `cmpKey`), completeness (`lawfulKeyGen_e2ibs_verify`), ARIS partial-key verification (`lawfulExtract_arisPartialKeyVerify`), sequence-number domain separation (`lawfulExtractWithSeq_input_ne`), and the adaptive compromised-PKG security game (`compromisedPkgGame`).
- **Theorem 1 (`main.tex:451-480`)**: Concrete EU-CMA security of Algorithm 1 in the Random Oracle Model via an exact `(Qs + 1)` slot-guessing and pre-drawing hybrid (`SlotHybrid.lean`), reduction to `Cslib.Crypto.Protocols.ROMSignature.schnorrROMScheme` (`Security.lean`), Bellare–Neven forking to ECDL (`e2ibs_eufCma_security`, `e2ibs_eufCma_negligible`), and an explicit finite-PRF hybrid bridge (`PrfBridge.lean`, `e2ibs_prf_eufCma_security`) bounding the full PRF-instantiated `ibsEufCmaGame (e2ibsScheme P ι F) A` by `PRF.advantage F (e2ibsPrfDistinguisher ...)` plus the Bellare–Neven ECDL bound. Also formalizes the paper's `Z_{j*}`-embedding single- and double-fork algebraic extraction lemmas (`e2ibs_zStar_singleFork_extract`, `e2ibs_zStar_doubleFork_extract`) and the combinatorial collision bound `k! / t^k ≤ 1 / 2^κ` (`factorial_div_pow_le_inv_two_pow_kappa`).
- **Corollary 1 (`main.tex:482-488`)**: Concrete and asymptotic robust security of Algorithm 2 against an adaptive compromised PKG (`alg2_robust_security_compromised_pkg`, `alg2_robust_security_negligible`), contrasting with the exact forgery probability `1` achieved against Algorithm 1 (`alg1_single_point_of_failure`).
- **Section 5 5G Instantiation (`main.tex:514-601`)**: `BSIdentity` (`36`-bit `NRCell_ID` + `32`-bit expiry timestamp ≤ `9` bytes), `TimeBoundParams` (`Δt = Δt_conf + Δt_sign`), `verify5GBroadcast`, unconditional rejection of expired keys (`verify5GBroadcast_rejects_expired`) and delayed/relayed broadcasts (`verify5GBroadcast_rejects_relayed`), honest broadcast completeness (`verify5GBroadcast_accepts_honest`), and SIB1 communication overhead accounting (`111 < 150` bytes and `111 ≤ 372` bytes, `e2ibs_5g_communication_overhead`).
- **Genuine Elliptic-Curve Instantiation & Joint Non-Vacuity (`EllipticCurveInstance.lean`)**: Instantiates the prime-order group carrier on Mathlib's affine Weierstrass elliptic curve $E(\mathbb{F}_5) : y^2 = x^3 + 2x + 1$ (`curveF5`, discriminant `Δ = 1 ≠ 0`, prime order `7`, generator `P = (0, 1)`) and proves unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems.

*Out of formal proof scope*: Section 6 (`main.tex:603-702`) reports empirical hardware/testbed runtime and latency benchmarks (OpenAirInterface and USRP B210 SDR boards on Intel Core i9-14900K), which are experimental measurements rather than mathematical claims.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2502_04915` | Root export umbrella re-exporting all seven submodules |
| `Papers.arxiv_2502_04915.Defs` | Definitions 1–3, Algorithm 1 (`E2IBS`), Algorithm 2 (`alg:IBS_lawful`), and security games |
| `Papers.arxiv_2502_04915.Correctness` | Completeness of Algorithms 1 & 2, ARIS verification, Algorithm 1 PKG forgery, `Z_{j*}`-forking algebra, and combinatorial bound |
| `Papers.arxiv_2502_04915.LawfulInterception` | Corollary 1 (concrete & asymptotic compromised-PKG security) and Section 5 5G broadcast protocol |
| `Papers.arxiv_2502_04915.SlotHybrid` | Exact `(Qs + 1)` slot-guessing and pre-drawing hybrid for `e2ibsIdealEufCmaGame` |
| `Papers.arxiv_2502_04915.Security` | Theorem 1 concrete Bellare–Neven ECDL reduction (`e2ibs_eufCma_security`) and asymptotic `Negligible` corollary |
| `Papers.arxiv_2502_04915.PrfBridge` | Finite-PRF distinguisher (`e2ibsPrfDistinguisher`), real/ideal PRF identities, and full PRF-instantiated Theorem 1 (`e2ibs_prf_eufCma_security`) |
| `Papers.arxiv_2502_04915.EllipticCurveInstance` | Mathlib elliptic curve $E(\mathbb{F}_5) : y^2 = x^3 + 2x + 1$ (`|E(𝔽_5)| = 7`) and unconditional joint non-vacuity witnesses |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2502_04915.*`) |
| :--- | :--- |
| Definition 1 (`def:ibs`, lines 197–208) | `IBSScheme`, `IBSScheme.Correct`, `TwoOracleSpec`, `twoOracle` |
| Definition 2 (`def:eucma`, lines 210–217) | `IBSOracleQuery`, `IBSOracleSpec`, `IBSForger`, `IBSForger.CallBounded`, `ibsEufCmaGame` |
| Definition 3 (`def:ecdl`, lines 219–221) | `ecdlGame` (wrapping `Cslib.Crypto.Protocols.SigmaProtocol.oneWayGame` and `schnorrKeyGen`) |
| Parameter selection `C(t, k) ≥ 2^κ` (lines 351, 362) | `E2IBSParams`, `card_same_indexMult_le_factorial`, `factorial_div_pow_le_inv_two_pow_kappa` |
| Algorithm 1 (`alg:IBS`, lines 356–402) | `e2ibsPubKeySum`, `e2ibsSecKeySum`, `e2ibsEffectivePK`, `e2ibsExtract`, `e2ibsSign`, `e2ibsVerify`, `e2ibsScheme`, `e2ibsScheme_correct` |
| Algorithm 2 (`alg:IBS_lawful`, lines 404–448) | `userKeyGen`, `LawfulExtractOutput`, `lawfulExtract`, `lawfulExtractWithSeq`, `arisPartialKeyVerify`, `cmpKey`, `lawfulExtract_arisPartialKeyVerify`, `lawfulKeyGen_e2ibs_verify`, `lawfulExtractWithSeq_input_ne` |
| Theorem 1 (lines 451–480) — ideal-PRF ROM reduction & asymptotic corollary | `e2ibsIdealEufCmaGame`, `e2ibsIdealEufCmaGame_eq_mul_targetFull`, `e2ibsToSchnorrForger`, `e2ibsEcdlSolver`, `succProbability_e2ibsIdealEufCmaGame_le_mul_schnorr`, `e2ibs_eufCma_security`, `e2ibs_eufCma_negligible` |
| Theorem 1 (lines 451–480) — full PRF-instantiated bound | `e2ibsPrfDistinguisher`, `eval_realExperiment_e2ibsPrfDistinguisher`, `eval_idealExperiment_e2ibsPrfDistinguisher`, `e2ibs_prf_eufCma_security` |
| Theorem 1 proof (`Z_{j*}`-embedding forking algebra, lines 466–478) | `indexMult`, `e2ibsPubKeySum_split`, `e2ibs_zStar_singleFork_extract`, `e2ibs_zStar_doubleFork_extract` |
| Corollary 1 (lines 482–488) — Algorithm 1 single point of failure & Algorithm 2 robust security | `alg1CompromisedPKGForger`, `alg1_single_point_of_failure`, `CompromisedPKGForger`, `compromisedPkgGame`, `compromisedPkgEcdlSolver`, `alg2_robust_security_compromised_pkg`, `alg2_robust_security_negligible` |
| Section 5 — 5G identity encoding, relay time-bounding, verification & overhead (lines 514, 531, 537, 555–601) | `BSIdentity`, `bsIdentity_bitLength_le_nine_bytes`, `TimeBoundParams`, `TimeBoundParams.validityWindow`, `verify5GBroadcast`, `verify5GBroadcast_rejects_expired`, `verify5GBroadcast_rejects_relayed`, `verify5GBroadcast_accepts_honest`, `e2ibs_5g_communication_overhead` |
| Concrete elliptic-curve instantiation & joint non-vacuity | `EllipticCurveSubgroupPoint`, `curveF5`, `curveF5_Δ_ne_zero`, `curveF5Gen`, `curveF5Gen_order`, `CurveF5Subgroup`, `e2ibsParamsExample`, `nonvacuity_e2ibsScheme_correct`, `nonvacuity_e2ibs_eufCma_security`, `nonvacuity_e2ibs_prf_eufCma_security`, `nonvacuity_alg2_and_alg1_pkg`, `nonvacuity_zStar_forking_and_params`, `nonvacuity_5g_broadcast` |

## Upstream Libraries Reused

- **Mathlib**: `WeierstrassCurve.Affine.Point` (nonsingular affine Weierstrass curve group law), `AddCommGroup.zmodModule`, `PMF` probability mass functions, `ZMod`, `Finset`, and `Nat.choose` combinatorics.
- **Cslib & CslibFrontier**: `Cslib.OracleComp`, `Cslib.Crypto.Game`, `Cslib.Crypto.Negligible`, `Cslib.Crypto.PRF` (finite-domain PRF real/ideal experiments and advantage), `Cslib.Crypto.Protocols.ROMSignature` (`ROMSignature.Scheme`, `Forger`, `eufCmaGame`, lazy ROM `oracle`, `IsCostBounded`), `Cslib.Crypto.Protocols.SigmaProtocol.SchnorrSignature` (`schnorrKeyGen`, `oneWayGame`, `schnorrROMScheme`, `schnorr_succProbability_eufCmaGame_le_ideal`, `FiatShamir.reduction`), and `CslibFrontier.Languages.Probabilistic.Oracle` (`ProbComp`, `ProbOracleComp`, `memoize`).
