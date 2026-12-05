# All Proof of Work But No Proof of Play (`arXiv:2506.23435`)

This package formalizes the definitions, game execution oracles, security games, and thin-client
security theorem of Hayder Tirmazi, *All Proof of Work But No Proof of Play* (`arXiv:2506.23435`),
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
the computational cryptography library in `Cslib` and `CslibFrontier`.

Theorem 1 (`main.tex:188-198`) is formalized in its sharp repaired form
(`Papers.arxiv_2506_23435.thinClientSecurity_of_oneWay`), with the required clarifications
documented in `## Formalization Notes` below and supported by compiling counterexamples under
standard Lean axioms.

## Source & Attribution

- **Title**: *All Proof of Work But No Proof of Play*
- **Author(s)**: Hayder Tirmazi
- **Copyright**: Copyright © 2025 Hayder Tirmazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23435 (`arXiv:2506.23435`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Source Correspondence

All declarations live in `namespace Papers.arxiv_2506_23435` and are re-exported by
`Papers/arxiv_2506_23435.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Notation: pixels $P = \{0,1\}^{n_p}$, screenshots $P^{wh}$, speedruns (`main.tex:115`) | `Pixel`, `Screenshot`, `screenshotBitLength`, `modifiedPixelCount`, `Speedrun`, `ScreenGeometry`, `ScreenGeometry.HasTagCapacity` | `Defs.lean` |
| Definition 1: PPT video game $G$ and transition $T(t_s, t, \sigma_t, k_t)$ (`main.tex:117-122`) | `VideoGame`, `VideoGame.run`, `VideoGame.runTrace`, `KeyedVideoGame` | `Defs.lean` |
| Game execution oracles $\mathcal{O}_1, \mathcal{O}_2$ (`main.tex:155`) | `thinClientOracle`, `thickClientOracle` | `Defs.lean` |
| Security games `ThinClientGame`, `ThickClientGame` (`main.tex:157-173`) | `thinClientGame`, `thickClientGame` | `Defs.lean` |
| Definition 2: Speedrun construction $C = (G, V, f)$ and $(t, \varepsilon)$-security (`main.tex:177-181`) | `SpeedrunConstruction`, `SpeedrunConstruction.IsThinClientSecure`, `SpeedrunConstruction.IsThickClientSecure`, `SpeedrunConstruction.IsThinClientNegligiblySecure`, `SpeedrunConstruction.IsThickClientNegligiblySecure`, `SpeedrunConstruction.IsComplete` | `Defs.lean` |
| Theorem 1 (construction, completeness, pixel bound, `main.tex:188-198`) | `payloadBlocks`, `blockCount`, `padPayload`, `authMsg`, `authMsg_injective`, `authenticatedGame`, `authenticatedConstruction`, `authenticatedConstruction_isComplete`, `authenticatedConstruction_trace_modifiedPixelCount_le_ceil` | `Construction.lean` |
| Theorem 1 (security reduction & main theorem, `main.tex:188-198`, repaired) | `thinClientToMacForger`, `isOraclePPT_thinClientToMacForger`, `succProbability_thinClientGame_le_macSufCmaGameOn`, `authenticatedConstruction_isThinClientNegligiblySecure`, `thinClientSecurity_of_oneWay` | `ThinClientSecurity.lean` |
| Running example & witnesses (`main.tex:113, 115`) | `lilypondGeometry`, `lilypondGame`, `lilypondConstruction`, `nonvacuity_screenGeometry_hasTagCapacity`, `nonvacuity_speedrunConstruction`, `nonvacuity_authenticatedConstruction_witness` | `FormalizationNotes.lean` |
| Statement clarifications & thick-client separation (`main.tex:166-213`) | `inverted_pixel_bound_forces_zero`, `counterexample_zero_pixel_modification_insecure`, `counterexample_tag_only_verifier_malleable`, `counterexample_timestamp_blind_replay`, `counterexample_trivial_rejecting_verifier_secure`, `counterexample_thickClient_authenticatedConstruction_insecure` | `FormalizationNotes.lean` |

### Upstream Cryptographic Foundations Used

- `Cslib.Crypto.Negligible` (`Cslib.Crypto.Negligible`): negligible functions and closure lemmas.
- `Cslib.Crypto.OneWay` (`CslibFrontier.Crypto.Computational.OneWay`): uniform strong one-way
  functions.
- `Cslib.Crypto.OneWay.exists_pseudorandomFunction`
  (`CslibFrontier.Crypto.Computational.OneWayToPRF`): Goldreich–Goldwasser–Micali PRF from any
  uniform one-way function.
- `Cslib.Crypto.lengthPrependedCbcMacFamily`, `Cslib.Crypto.macSufCmaGameOn`,
  `Cslib.Crypto.PseudorandomFunction.prfOver_lengthPrependedCbcMac`, and
  `Cslib.Crypto.succProbability_macSufCmaGameOn_le`
  (`CslibFrontier.Crypto.Computational.CBCMAC`): deterministic SUF-CMA length-prepended CBC-MAC
  with $\lambda$-bit keys and $\lambda$-bit tags on fixed polynomial block counts.
- `Cslib.Probability.IsPPTOn`, `Cslib.Probability.IsOraclePPT`, and
  `Cslib.Crypto.Game.succProbability` (`CslibFrontier`): uniform strict PPT and oracle-PPT
  execution semantics.

## Formalization Notes

During formalization of `arXiv:2506.23435` (`main.tex`), several
statement clarifications were needed for Theorem 1 (`main.tex:188-198`) and Definition 2
(`main.tex:177-181`). Each discrepancy is witnessed by a compiling theorem under standard Lean
axioms in `Papers/arxiv_2506_23435/FormalizationNotes.lean`:

1. **Pixel modification bound $\frac{n_p}{\lambda}$ vs. $\lceil \lambda / n_p \rceil$ and screen
   bit capacity (`main.tex:188, 191, 196`)**: The source writes that embedding a $\lambda$-bit
   authentication tag into a screenshot with pixel depth $n_p$ bits per pixel modifies
   $\frac{n_p}{\lambda}$ pixels. Since each pixel carries $n_p$ bits, encoding $\lambda$ bits
   requires $\lceil \lambda / n_p \rceil$ pixels (assuming $n_p(\lambda) > 0$ and total screen bit
   capacity $\lambda \le w(\lambda) h(\lambda) n_p(\lambda)$, captured by
   `ScreenGeometry.HasTagCapacity`). For any fixed pixel depth such as $n_p = 24$ and any
   $\lambda \ge 25$ (for example $\lambda = 128$), the literal ratio $n_p / \lambda < 1$ forces
   modifying $0$ pixels (`inverted_pixel_bound_forces_zero`), under which no complete construction
   preserving a nontrivial two-state game can be $(1, \mathrm{negl})$-secure
   (`counterexample_zero_pixel_modification_insecure`). In `thinClientSecurity_of_oneWay`, the
   modified construction modifies at most $\lceil \lambda / n_p(\lambda) \rceil$ pixels per
   screenshot (e.g., $\lceil 128 / 24 \rceil = 6$ pixels at $\lambda = 128, n_p = 24$).
2. **Binding non-tag screenshot bits against pixel-overwrite malleability (`main.tex:196`)**: The
   source proof signs $y = t_s \| t \| \sigma_t \| k_t$, writes the tag into reserved pixel
   indices, and modifies the verifier $V$ to accept a screenshot whenever the chosen pixel indices
   equal the signature value. If the verifier checks only the tag bits without authenticating the
   remaining $w h n_p - \lambda$ screenshot bits, a uniform oracle-PPT adversary can obtain an
   honest frame-$t$ screenshot $s_t$, flip a single bit outside the tag region, and win
   `ThinClientGame` with probability $1$ whenever $\lambda < w(\lambda) h(\lambda) n_p(\lambda)$
   (`counterexample_tag_only_verifier_malleable`). Our repaired construction authenticates all
   non-tag screenshot bits (`s.toBits.drop lam`) alongside the logical frame index $t$, leaving no
   unauthenticated leftover bits even when $n_p \nmid \lambda$.
3. **Frame-timestamp binding against intra-run replay (`main.tex:159-164, 196`)**: In
   `ThinClientGame`, the adversary receives every earlier authenticated screenshot
   $s_0, \dots, s_{t-1}$ during the run up to frame $t$. If a complete verifier ignores the target
   frame index $t$, a uniform oracle-PPT adversary simply replays $s_0$ at $t = 1$ and wins with
   probability $1$ whenever $s_0 \neq s_1$ (`counterexample_timestamp_blind_replay`). Binding the
   logical frame number $t$ into `authMsg` ensures every earlier frame query has timestamp
   $\tau < t$, preventing replay.
4. **Completeness and symmetric $\lambda$-bit MAC instantiation (`main.tex:177-181, 196`)**:
   Definition 2 does not state a completeness condition; without completeness, a verifier that
   rejects all screenshots achieves winning probability $0$ with $0$ modified pixels and without
   assuming one-way functions (`counterexample_trivial_rejecting_verifier_secure`). We include
   honest-playthrough completeness (`SpeedrunConstruction.IsComplete`) and prove it holds with
   probability $1$ for `authenticatedConstruction`. Furthermore, `main.tex:196` calls the
   primitive a digital signature scheme outputting a $\lambda$-bit tag from an $O(\lambda)$-bit
   private key $\mathrm{sk}$ with deterministic equality verification and without a public key;
   generic public-key signatures from arbitrary one-way functions (Rompel) require
   $\mathrm{poly}(\lambda)$-bit signatures and need not have unique tags. We instantiate the
   construction using a deterministic SUF-CMA message authentication code
   (`lengthPrependedCbcMacFamily` over a GGM PRF derived from `OneWay`, proved secure via
   `macSufCmaGameOn` and `PseudorandomFunction.prfOver_lengthPrependedCbcMac`), which realizes
   exact $\lambda$-bit keys, exact $\lambda$-bit tags, deterministic equality verification, and
   unique valid tags in the designated-verifier thin-client model.
5. **Thick-client separation (`main.tex:166-173, 213`, Problem 3)**: As discussed in Section 3,
   thin-client security does not extend to `ThickClientGame`, where the adversary controls all
   inputs to $\mathcal{O}_2$; `counterexample_thickClient_authenticatedConstruction_insecure`
   exhibits a uniform oracle-PPT adversary breaking `authenticatedConstruction` under
   `ThickClientGame` at $t = 1$ with probability $1$.
6. **Non-mathematical prose sections**: Section 3 (Problems 1–4, `main.tex:202-218`) states open
   problems and empirical observations without formal theorem claims, and Appendix A
   (`main.tex:224-268`) lists C source snippets of the Lilypond prototype; these carry no
   additional formal theorem statements beyond the running-example model in
   `FormalizationNotes.lean`.
