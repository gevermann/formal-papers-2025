# Martingale Projections and Quantum Decoherence (`arXiv:2509.19491v1`)

Lean 4 formalization of Lane P. Hughston and Levent A. Mengütürk, *Martingale Projections and
Quantum Decoherence* (`arXiv:2509.19491v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Martingale Projections and Quantum Decoherence*
- **Author(s)**: Lane P. Hughston, Levent A. Mengütürk
- **Copyright**: Copyright © 2026 Lane P. Hughston, Levent A. Mengütürk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19491 (`arXiv:2509.19491v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, propositions, corollaries, and examples in
Sections 2–4 and Appendix A of `arXiv:2509.19491v1` (`Martingale_Projections_arxiv_revised_3_Feb_2026.tex`),
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Path Transformations)**: compact time horizons $\mathbb{T} \subset \mathbb{R}_+$,
  sub-windows $\mathbb{T}_{[r,t]} = [r,t] \cap \mathbb{T}$, Polish product spaces
  $\mathbb{M} \times \mathbb{T}_{[r,t]}$, the double-union path space
  $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$, deterministic and random path transformations
  $\boldsymbol{\Gamma}^{(p,r)\mapsto(s,t)}$, projection path transformations, finite chain
  composition (Proposition 2.4), and law-consistent generating families (Remark 2.5).
- **Section 3 (Martingale Projections)**: window filtrations
  $\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{G}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{F}$,
  existence of regular conditional distribution Markov kernels on Polish state-time spaces
  (Remark 3.1), boundedness-preserving transformations $\mathbb{B}_{\nu,\mathcal{G}}$
  (Definition 3.2), supermartingale, submartingale, and martingale projections
  ($\mathbb{H}^{(-)}_{\nu,\mathcal{G}}$, $\mathbb{H}^{(+)}_{\nu,\mathcal{G}}$,
  $\mathbb{H}_{\nu,\mathcal{G}}$; Definitions 3.3–3.4), the intersection identity
  $\mathbb{H}_{\nu,\mathcal{G}} = \mathbb{H}^{(-)}_{\nu,\mathcal{G}} \cap \mathbb{H}^{(+)}_{\nu,\mathcal{G}}$,
  equivalence with classical $(\nu, \mathcal{G})$-martingales, and Example 3.5.
- **Section 4 (Quantum States, Decoherence, Information Gain & Stochastic Schrödinger Evolutions)**:
  phase-homogeneous pure states and rank-one density operators
  $\Psi_{t_k} = |\psi_{t_k}\rangle\langle\psi_{t_k}|$ on a complex separable Hilbert space
  $\mathbb{H}$, equivalence of state- and probability-generated window $\sigma$-algebras,
  expected density matrix coordinates $\mathbb{E}^{\nu^{[t_0,t_{k-1}]}}[\Psi_{t_k}^{(i,j)}]$,
  Shannon–Wiener information
  $\mathcal{S}_{t_k} = \sum_{q \in \mathcal{Q}} \pi^{(q)}_{t_k} \log \pi^{(q)}_{t_k}$,
  off-diagonal quantum decoherence under supermartingale projections (Proposition 4.2), expected
  information gain under submartingale projections (Proposition 4.3), simultaneous decoherence
  and information gain under martingale projections (Proposition 4.5 and Corollary 4.6), and the
  Doléans–Dade exponential martingale projection and continuous-time stochastic Schrödinger
  evolution $\{\bar{\pi}^{(q)}_t\}_{t \in [0,T]}$ (Remark 4.7, Equations (84)–(87)), proved for
  general independent increments and instantiated for Gaussian increments.
  - *Scope notes*: As detailed in `## Formalization Notes` below, in Propositions 4.2, 4.3, 4.5,
    and Corollary 4.6, the non-strict inequalities ($\le$) hold unconditionally for all transitions
    $t_{k-1} \mapsto t_k$ ($k \ge 1$) and all dimensions $Q \ge 1$, whereas the strict inequalities
    ($<$) hold at $k = 1$ under unconditional linear independence over $\mathbb{R}$ (and $Q \ge 2$
    for Shannon–Wiener information) and for general $k \ge 1$ under conditional linear
    independence / conditional non-measurability given $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$.
    In Remark 4.7, the continuous-time Itô-formula differential $\mathrm{d}\bar{S}_t$ explicitly
    noted by the authors as beyond the scope of the preprint (line 620) is left out of scope,
    while Equations (86)–(87) are proved directly via conditional Jensen's inequality.
- **Appendix A (Examples)**: Example 2.3 and Appendix Examples A.1–A.8 (identity, reducible,
  invertible, Dupire vertical bump and horizontal stretch non-commutativity, interior vertical
  bump commutativity, metric/Hölder/Lipschitz continuity, jump-discontinuity removal, and
  monotonic projections).

## Formalization Notes

All source citations below refer to
`Martingale_Projections_arxiv_revised_3_Feb_2026.tex` of
`arXiv:2509.19491v1`.

1. **Conditional non-degeneracy for Section 4 strict inequalities at $k \ge 2$**
   (Section 4 standing linear-independence assumption, lines 401–405; Proposition 4.2,
   line 427; Proposition 4.3, line 501; Proposition 4.5, lines 563–567; Corollary 4.6,
   lines 584–588):
   - In the preprint, the standing assumption states that at each fixed $t_k \in \mathbb{T}$, the
     measurement probabilities $\{\pi_{t_k}^{(q)}\}_{q \in \mathcal{Q}}$ are linearly independent
     over $\mathbb{R}$ (no nontrivial deterministic constants $\alpha^{(q)} \in \mathbb{R}$ satisfy
     $\sum_{q \in \mathcal{Q}} \alpha^{(q)} \pi_{t_k}^{(q)} = 0$), and applies this to obtain
     strict conditional Cauchy–Schwarz (line 458) and strict conditional Jensen
     (line 525) given $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$ for every
     $t_k \in \mathbb{T} \setminus \{t_0\}$.
   - At $k = 1$, the initial probabilities $\pi_{t_0}^{(q)} \in \mathbb{R}_+$ are deterministic,
     so $\mathcal{G}_{\mathbb{T}_{[t_0, t_0]}}$ is trivial and unconditional linear independence over
     $\mathbb{R}$ implies strict conditional Cauchy–Schwarz (and strict conditional Jensen when
     $Q \ge 2$). For $k \ge 2$, however, $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$ contains the
     non-trivial random variables $\{\pi_{t_1}^{(q)}\}_{q \in \mathcal{Q}}$, so
     $\{\pi_{t_k}^{(q)}\}_{q \in \mathcal{Q}}$ can be linearly independent over $\mathbb{R}$
     unconditionally while being $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$-measurable (for
     instance, when $\pi_{t_k}^{(q)} = \pi_{t_{k-1}}^{(q)}$ for all $q \in \mathcal{Q}$), making
     both conditional Cauchy–Schwarz and conditional Jensen hold with equality everywhere.
   - **Witnesses (`Papers/arxiv_2509_19491/ErrataCounterexamples.lean`)**: constructs a two-state
     system ($Q = 2$, $M = 2$) on $\mathbb{H} = \mathbb{C}^2$ over the fair coin space `Bool` with
     $\pi_{t_0} = (1/2, 1/2)$, $\pi_{t_1}(\mathrm{true}) = (3/4, 1/4)$,
     $\pi_{t_1}(\mathrm{false}) = (1/4, 3/4)$, and $\pi_{t_2} = \pi_{t_1}$. Theorems
     `counterexampleProb_linearIndependent`, `counterexampleProb_isWindowMartingale`, and
     `counterexampleProb_in_martingaleProjectionSet` verify unconditional linear independence over
     $\mathbb{R}$ at both $t_1$ and $t_2$ together with the martingale and martingale-projection
     properties, while `counterexample_offDiag_eq_at_second_step`,
     `counterexample_shannonInfo_eq_at_second_step`, `prop4_2_unrepaired_false`,
     `prop4_3_unrepaired_false`, `prop4_5_unrepaired_false`, and `cor4_6_unrepaired_false` prove
     equality at $k = 2$ and refute the un-repaired universal strict inequalities. In addition,
     `strict_decoherence_and_infoGain_witness` provides a positive joint-hypothesis non-vacuity
     witness on `Bool × Bool` where strict decoherence and strict information gain both hold at
     every step.
   - **Formalized results (`Papers/arxiv_2509_19491/QuantumDecoherence.lean`)**: proves (a) the
     unconditional non-strict bounds ($\le$) for all $k \ge 1$ (`offDiag_decoherence_nonStrict`,
     `shannonInfo_gain_nonStrict`, `martingaleProjection_decoherence_and_infoGain`, and
     `process_*`), (b) the strict bounds ($<$) at $k = 1$ under unconditional linear independence
     (`offDiag_decoherence_strict_firstStep`, `shannonInfo_gain_strict_firstStep`,
     `martingaleProjection_decoherence_and_infoGain_firstStep`), and (c) the strict bounds ($<$)
     for general $k \ge 1$ under conditional linear independence / conditional non-measurability
     given $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$
     (`offDiag_decoherence_strict_of_not_condProp`,
     `offDiag_decoherence_strict_ae_of_not_condProp`, `shannonInfo_gain_strict_of_not_measurable`,
     `shannonInfo_gain_strict_ae_of_not_measurable`,
     `martingaleProjection_decoherence_and_infoGain_strict`,
     `process_martingale_decoherence_and_infoGain_strict`).

2. **Dimension condition $Q \ge 2$ for strict Shannon–Wiener information gain**
   (Section 4, line 331, $Q \in \mathbb{N}_+$; Proposition 4.3, line 501):
   - When $Q = 1$ ($\mathcal{Q} = \{1\}$), normalization $\sum_{q \in \mathcal{Q}} \pi_{t_k}^{(q)} = 1$
     (Remark 4.1) forces $\pi_{t_k}^{(0)} = 1$ identically. A single nonzero constant random
     variable is linearly independent over $\mathbb{R}$ ($\alpha^{(0)} \cdot 1 = 0 \implies
     \alpha^{(0)} = 0$), yet $\mathcal{S}_{t_{k-1}} = 0 = \mathbb{E}^{\nu^{[t_0, t_{k-1}]}}[\mathcal{S}_{t_k}]$,
     so strict inequality requires $Q \ge 2$ even at $k = 1$.
   - **Witnesses (`Papers/arxiv_2509_19491/ErrataCounterexamples.lean`)**: `singleStateProb`,
     `singleState_linearIndependent`, `singleState_shannonInfo_eq`, and
     `prop4_3_oneState_unrepaired_false`.
   - **Formalized result (`Papers/arxiv_2509_19491/QuantumDecoherence.lean`)**:
     `shannonInfo_gain_strict_firstStep` includes `hQ : 2 ≤ Q`.

3. **Composition order in Proposition 2.4 (Equation (7), lines 203–209)**:
   - Equation (7) inside Proposition 2.4 of the preprint writes the finite chain of path
     transformations in diagrammatic left-to-right order
     $\boldsymbol{\Gamma}^{(\alpha^{(1)},\beta^{(1)})\mapsto(\alpha^{(2)},\beta^{(2)})} \circ \cdots \circ \boldsymbol{\Gamma}^{(\alpha^{(K-1)},\beta^{(K-1)})\mapsto(\alpha^{(K)},\beta^{(K)})}$.
     In `pathTransformation_chain_comp` (`Papers/arxiv_2509_19491/PathSpace.lean`), standard Lean
     function composition `(g ∘ f) x = g (f x)` is used, applying `Γ 0` first through `Γ (K - 2)`
     last via `Fin.foldl (K - 1) (fun acc i ↦ Γ i ∘ acc) id`.

4. **Measurability and integrability hypotheses in Definitions 3.2–3.3** (lines 275–315):
   - `IsBoundednessPreserving` (Definition 3.2, Equation (14)) explicitly requires input processes on
     $\mathbb{T}_{[p,r]}$ to be measurable (`∀ u : TimeWindow T p r, Measurable (X u.toHorizon)`),
     and `IsSupermartingaleProjection` / `IsSubmartingaleProjection` / `IsMartingaleProjection`
     (Definition 3.3, Equations (15)–(16)) explicitly include `Integrable (evalProjection Γ X hpr) ν`
     so that conditional expectations `ν[· | G.sigma p r hpr]` are well-defined without relying on
     totalized zero defaults.

5. **Continuous-time Itô-formula scope in Remark 4.7** (Equations (84)–(87), lines 599–625):
   - At line 620, the preprint explicitly notes that the detailed proof of the continuous-time Itô
     differential $\mathrm{d}\bar{S}_t = \bar{\mu}_t\,\mathrm{d}t + \bar{\gamma}_t\,\mathrm{d}\bar{W}_t$
     is beyond the scope of the paper, and it is accordingly left out of scope in the
     formalization. Meanwhile, `Papers/arxiv_2509_19491/StochasticSchrodinger.lean` formalizes
     Equation (84) (`exponentialMartingaleProcess`), Equation (85) (the cocycle identity and
     `exponentialMartingaleProjection`), Equation (86) (boundedness preservation and the martingale
     projection property in both general independent-increment and Gaussian settings), and Equation
     (87) (integrability, conditional monotonicity `continuousShannonInfo_condExp_ge`, expected
     monotonicity `continuousShannonInfo_integral_le`, and strictness under non-measurability for
     $\bar{S}_t$) directly via conditional Jensen's inequality.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_19491.lean` | Umbrella | Public root module importing all formalization components |
| `Papers/arxiv_2509_19491/PathSpace.lean` | Section 2 | Time windows, Polish path spaces, $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$, Proposition 2.4, Remark 2.5 |
| `Papers/arxiv_2509_19491/ConditionalInequalities.lean` | Section 4 (lemmas) | Conditional Cauchy–Schwarz and conditional strict Jensen for $x \mapsto x \log x$ |
| `Papers/arxiv_2509_19491/MartingaleProjection.lean` | Section 3 | Window filtrations, Remark 3.1, Definitions 3.2–3.4, classical martingale equivalence, Example 3.5 |
| `Papers/arxiv_2509_19491/QuantumStates.lean` | Section 4 | Pure states, rank-one density matrices, discrete horizon, window $\sigma$-algebra equivalence, $\mathcal{S}_{t_k}$ |
| `Papers/arxiv_2509_19491/QuantumDecoherence.lean` | Section 4 | System filtration (Eq. (42)), Propositions 4.2, 4.3, 4.5, Corollary 4.6 |
| `Papers/arxiv_2509_19491/StochasticSchrodinger.lean` | Section 4 (Remark 4.7) | Exponential martingale projections, continuous-time Schrödinger process (Eqs. (84)–(87)), $\bar{S}_t$ monotonicity |
| `Papers/arxiv_2509_19491/AppendixExamples.lean` | Example 2.3 & Appendix A | Examples 2.3 and A.1–A.8, Dupire non-commutativity and interior commutativity |
| `Papers/arxiv_2509_19491/ErrataCounterexamples.lean` | Section 4 (`## Formalization Notes`) | Compiling counterexamples on genuine carriers for Section 4 strict inequalities |
