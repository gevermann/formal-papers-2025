# Authenticated Sublinear Quantum Private Information Retrieval

Lean 4 formalization of Fengxia Liu, Zhiyong Zheng, Oleksiy Zhedanov, Yi Zhang, Heng Guo, Kun Tian,
Zixian Gong, Zhiming Zheng, and Zhe Hu, *Authenticated Sublinear Quantum Private Information Retrieval*
(`arXiv:2504.04041v1`).

All definitions, positive theorems, repaired bounds, and source-claim refutations in this package
are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry` and zero megatheorem or conjecture axioms, reusing canonical upstream
declarations from `Mathlib`, `Cslib`, and `CslibFrontier`. Every compiled definition, lemma,
algorithm, remark, and sound theorem in `main.tex` is formalized,
while two literal claims whose statements fail under the paper's own standing assumptions
(Theorem 1's literal formula and Section 6's `t`-collusion privacy claim for `t ≥ 2`) are formally
refuted below and paired with verified repairs or sharp positive companions.

## Source & Attribution

- **Title**: *Authenticated Sublinear Quantum Private Information Retrieval*
- **Author(s)**: Fengxia Liu, Zhiyong Zheng, Oleksiy Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu
- **Copyright**: Copyright © 2025 Fengxia Liu, Zhiyong Zheng, Oleksiy Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04041v1 (`arXiv:2504.04041v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2504_04041` and are re-exported by
`Papers/arxiv_2504_04041.lean`:

- `Papers/arxiv-2504.04041/Channels.lean`: Finite-dimensional CPTP quantum channels in Kraus form
  (`QuantumChannel`), data-processing inequalities for trace distance, relative entropy, and Holevo
  information, channel constructors (`id`, `ofIsometry`, `ofUnitary`, `ofEquiv`, `comp`, `tensor`,
  `tensorId`, `idTensor`, `partialTraceLeftChannel`, `partialTraceRightChannel`, `constState`), and
  base-2 quantum relative entropy `relativeEntropyBase2`.
- `Papers/arxiv-2504.04041/Defs.lean`: Section 2 definitions — single-server QPIR
  (`SingleServerQPIR`), multi-server QPIR (`MultiServerQPIR`), computational indistinguishability
  (`CompIndistinguishable`), specious and quantum-specious adversaries (`ServerAdversary`,
  `IsSpecious`, `IsQuantumSpecious`, `IsPrivateAgainstSpecious`, `IsCorrectQPIR`), and
  non-degenerate joint witnesses (`fullDownloadQPIR`, `bellTwoServerWitness`,
  `singleServerQPIR_nonvacuous`, `multiServerQPIR_nonvacuous`).
- `Papers/arxiv-2504.04041/PinskerUhlmann.lean`: Section 3 lemmas — Lemma 1 (classical and quantum
  Pinsker's inequalities in nats and bits, plus the `ln 2` discrepancy witnesses), Lemma 2
  (Generalized Uhlmann Theorem), Nayak's QRAC Holevo lower bound, and the interactive Holevo bound
  for `SingleServerQPIR`.
- `Papers/arxiv-2504.04041/CommunicationBound.lean`: Theorem 1 — formal refutation of the literal
  inequality `C ≥ (1 - S₂(ρ_adv ‖ ρ_prior)) · n` via an explicit 1-round `2 ↦ 1` QRAC wired
  directly to `SingleServerQPIR.finalState`, counterexamples to two intermediate steps in the
  source proof, and the repaired relative-entropy and Uhlmann communication lower bounds.
- `Papers/arxiv-2504.04041/AuthenticatedQPIR.lean`: Section 4 — Definition 5 (CHSH game recalled
  from `Cslib.PCP.TwoProverGame.chsh`), trapdoor claw-free pairs (`TrapdoorClawFreePair`,
  `xorShiftTCF`), Definition 6 (`AuthenticatedPIRScheme`, `digestAuthPIR`), Algorithm 1 (AQPIR)
  Hilbert-space evolution (`aqpirPhiA`, `aqpirAfterZ`, `aqpirAfterUncompute`, `aqpirAfterCNOT`,
  `aqpirFinalState`), Bell-pair and rotated-basis verification, Theorem 2 (`O(√n)` qubit
  communication), and purified-server distinguishability analysis.
- `Papers/arxiv-2504.04041/QHEQPIR.lean`: Section 5 — Definition 7 (`ClassicalHEScheme`,
  `parityMaskHEScheme`, bridge to `Cslib.Crypto.Homomorphic.Scheme`), Definition 8
  (`QuantumHEScheme`, QOTP witness built from `Cslib.Crypto.Protocols.Quantum.OneTimePad`), and
  Algorithm 2 (HEQPIR) projection and homomorphic retrieval correctness.
- `Papers/arxiv-2504.04041/MultiServerQPIR.lean`: Section 6 — query toggle (`toggleQuery`,
  `paritySum`), Algorithm 3 (two-server QFT QPIR using `Cslib.Quantum.qft`, `twoServerPsi1`,
  `twoServerPsi2`, `twoServerPsi3`, `twoServerPsi5`, ancilla check, generalized `QFT⁻¹`,
  reduced-state privacy), Remark 1 counterexample and bitwise `H^{⊗ m}` repair, Remark 2
  (`Z`-gate extraction using `Cslib.Quantum.pauliZ`), Algorithm 4 (`2^d`-server cube PIR
  recalling `Cslib.Crypto.Protocols.PIR.cube` and explicit subcube parity), and formal refutation
  of multi-server `t`-collusion privacy for `t ≥ 2`.

## Refuted Key Results

Two literal claims in `arXiv:2504.04041` do not hold under the paper's standing hypotheses and
are formally disproved under standard Lean axioms:

1. **Theorem 1 (literal bound)** (`main.tex:258-277`, `arXiv:2504.04041`): The literal claim
   `C ≥ (1 - S(ρ_adv ‖ ρ_prior)) · n` is refuted by
   `Papers.arxiv_2504_04041.theorem1_literal_refuted`. The explicit 1-round `2 ↦ 1` QRAC
   protocol `Papers.arxiv_2504_04041.qracTwoToOneQPIR` on `n = 2` bits (whose end-to-end
   execution is verified in `Papers.arxiv_2504_04041.finalState_qracTwoToOneQPIR`) communicates
   `C = 1` qubit, keeps the server's final reduced state completely independent of the query index
   `i` (`S₂(ρ_adv(x, i) ‖ ρ_prior(x)) = 0`), and recovers every bit `x i` with worst-case
   probability `1/2 + √2/4 > 0.85`, violating `C ≥ (1 - 0) · 2 = 2`. A repaired bound accounting
   for both correctness error `δ` and privacy divergence `ε` via Nayak's binary-entropy factor is
   proved in `Papers.arxiv_2504_04041.qpir_comm_lower_bound_relativeEntropy`,
   `Papers.arxiv_2504_04041.qpir_comm_lower_bound_uhlmann`, and
   `Papers.arxiv_2504_04041.qpir_comm_lower_bound_exact`.
   - Downstream results not formalized (depend on refuted Theorem 1 literal bound): None — no
     subsequent theorem in Sections 4–6 invokes the literal formula of Theorem 1.

2. **Section 6 Multi-Server `t`-Collusion Privacy Claim** (`main.tex:714-719`, `arXiv:2504.04041`):
   The claim that the `k = 2^d`-server protocol of Algorithm 4 (`cube (Fin d) (Fin ℓ)`) protects
   client query privacy against any `t < k` colluding servers is refuted for all `d ≥ 1`, `ℓ ≥ 2`,
   and `t ≥ 2` by `Papers.arxiv_2504_04041.kServer_not_two_private` and
   `Papers.arxiv_2504_04041.kServer_not_tPrivate_of_two_le` (with joint non-vacuity witness
   `Papers.arxiv_2504_04041.kServer_cube_nonvacuous_and_refuted`). As shown in
   `Papers.arxiv_2504_04041.kServer_two_colluding_servers_recover_index`, the two complementary
   servers indexed by `0^d` and `1^d` have coordinatewise query XOR equal to `Pi.single (i t) true`
   for every `t : Fin d`, deterministically recovering the entire target index `i`. Single-server
   (`t = 1`) privacy holds and is verified in
   `Papers.arxiv_2504_04041.kServer_single_server_private`.
   - Downstream results not formalized (depend on refuted Section 6 `t`-collusion claim): None —
     Algorithm 4 correctness (`kServer_correct`, `subcube_xor_recovery`), single-server privacy
     (`kServer_single_server_private`), and communication complexity (`kServer_communication`)
     are independent of `t ≥ 2` collusion and are fully formalized.

## Formalization Notes

Every source discrepancy recorded below applies to compiled LaTeX in `main.tex`
(`arXiv:2504.04041`) and is accompanied by a public, `0`-`sorry` Lean theorem proved strictly
under standard Lean axioms:

1. **Lemma 1 (Pinsker's inequality constant, `main.tex:238-242`)**: The source writes
   `D_KL(D₁ ‖ D₂) ≥ (1 / (2 ln 2)) ‖D₁ - D₂‖₁² = 2 ‖D₁ - D₂‖_TV²` using `‖D₁ - D₂‖₁ = 2 ‖D₁ - D₂‖_TV`.
   Because `(1 / (2 ln 2)) · (2 d)² = (2 / ln 2) d² ≠ 2 d²`, the two right-hand expressions differ
   by a factor of `1 / ln 2` (`Papers.arxiv_2504_04041.pinsker_rhs_discrepancy`). Under natural
   logarithms (`D_nat`), the literal bound `2 ‖p - q‖_TV²` holds (`pinsker_nat`,
   `quantum_pinsker_nat`) while `(1 / (2 ln 2)) ‖p - q‖₁²` fails
   (`pinsker_nat_literal_counterexample`); under base-2 logarithms (`D_2`), the sharper bound
   `(1 / (2 ln 2)) ‖p - q‖₁² = (2 / ln 2) ‖p - q‖_TV²` holds (`pinsker_base2`,
   `quantum_pinsker_base2`).

2. **Theorem 1 (literal bound and two intermediate proof steps, `main.tex:258-277`)**:
   - The literal statement `C ≥ (1 - S(ρ_adv ‖ ρ_prior)) · n` omits the correctness parameter `δ`
     and the binary-entropy penalty `H₂(·)` and is refuted by `theorem1_literal_refuted` on the
     1-round `2 ↦ 1` QRAC `qracTwoToOneQPIR`.
   - In the source proof, `main.tex:264-265` applies Pinsker's inequality in the reverse direction
     to upper-bound `S(ρ_adv ‖ ρ_prior)` from trace distance; `reverse_pinsker_step_refuted`
     exhibits qubit density matrices `ρ₀ = diag(9/10, 1/10)` and `ρ₁ = diag(1, 0)` with
     `‖ρ₀ - ρ₁‖₁ ≤ 1/5` yet `S₂(ρ₀ ‖ ρ₁) = ⊤`.
   - In `main.tex:269`, the proof splits mutual information `H(Q:X, E|K)` into
     `H(Q:X|K) + H(Q:E|K)` without conditioning on `X`; `mutual_info_chain_rule_refuted` exhibits
     `Q = X = E` a uniform bit where the left-hand side is `1` and the right-hand side is `2`.
   - The sharp relative-entropy communication lower bound combining Generalized Uhlmann (Lemma 2)
     with Nayak's QRAC Holevo bound is formalized in `qpir_holevo_lower_bound_relativeEntropy`,
     `qpir_comm_lower_bound_relativeEntropy`, `qpir_comm_lower_bound_uhlmann`, and
     `qpir_comm_lower_bound_exact`.

3. **Algorithm 1 / AQPIR privacy scope (`main.tex:322, 425-428, 440`)**: Honest-server final
   privacy holds exactly (`aqpir_honest_server_private`: after uncomputation the server's query
   registers are reset to `|0⟩⟨0|`). However, as noted by `aqpir_purified_server_distinguishes`,
   if a server retains a coherent purification of the pre-uncomputation state after Client's
   `Z_{Q_i}` gate, the resulting states `|Φ_A^{(i)}⟩` and `|Φ_A^{(j)}⟩` are strictly orthogonal
   (`⟨Φ_A^{(i)} | Φ_A^{(j)}⟩ = 0`) whenever `A i ≠ A j`, matching the known distinction between
   honest-server privacy and specious-server privacy in Le Gall's protocol.

4. **Algorithm 2 / HEQPIR physical channel model (`main.tex:497-543, 561`)**: The informal
   notation writes `⟨k|` as a ciphertext input state and computes `⟨k|Ψ_DB⟩ = D_k`; in standard
   quantum mechanics a physical input state is a density matrix `|k⟩⟨k|`. We formalize both the
   exact inner-product projection (`heqpir_bra_ket_projection`) and a genuine CPTP retrieval
   channel (`dbRetrievalChannel`, `apply_dbRetrievalChannel_ket`, `heqpir_correct`). Note also
   that sublinear-communication HEQPIR inherits computational privacy from the underlying QHE
   scheme rather than unconditional information-theoretic privacy (cf. `qpir_comm_lower_bound_exact`).

5. **Remark 1 (multi-bit records `m > 1` in Algorithm 3, `main.tex:652`)**: For multi-bit
   database entries (`m ≥ 2`, `N = 2^m`), cyclic `QFT_{2^m}` computes modular addition in
   `ZMod (2^m)` rather than bitwise XOR (`remark1_cyclic_qft_fails_m2`: for `m = 2`,
   `(1 + 1) mod 4 = 2 ≠ 0 = 1 ⊕ 1`). Replacing cyclic `QFT_{2^m}` with the `(ℤ/2ℤ)^m` Fourier
   transform `H^{⊗ m}` recovers the exact bitwise XOR `|x_Q ⊕ x_{Q'}⟩` for every word length
   `m : ℕ` (`remark1_hadamard_xor_repair`).

6. **Algorithm 4 `t`-collusion privacy (`main.tex:714-719`)**: As detailed under
   *Refuted Key Results*, `kServer_two_colluding_servers_recover_index`, `kServer_not_two_private`,
   `kServer_not_tPrivate_of_two_le`, and the joint non-vacuity witness
   `kServer_cube_nonvacuous_and_refuted` prove that `cube (Fin d) (Fin ℓ)` is `1`-private
   (`kServer_single_server_private`) but never `t`-private for any `t ≥ 2` when `d ≥ 1` and
   `ℓ ≥ 2`.

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:135-171`) | `SingleServerQPIR`, `evenStepState`, `oddStepState`, `finalState`, `totalCommQubits`, `IsCorrectQPIR`, `singleServerQPIR_nonvacuous` | Source defines a `k`-round interactive protocol `(𝒜, ℬ, k)` on finite-dimensional registers `A_r, B_r, X_r, Y_r` with CPTP round channels and trivial `Y_0, Y_k`; Lean captures exact finite index types, `Fintype`/`DecidableEq`, `Y_zero_equiv`/`Y_last_equiv`, and Kraus-form `QuantumChannel`s. | Defines interactive state evolution `ρ_{2r}`, `ρ_{2r+1}`, final joint state `(𝒜 * ℬ)(ρ_in)`, communication `totalCommQubits`, and `δ`-correctness. | `QuantumChannel`, `Cslib.Quantum.IsDensityMatrix`, `POVM.densityProb` | Non-vacuous via `fullDownloadQPIR` (`singleServerQPIR_nonvacuous`); CPTP preservation proved (`isDensityMatrix_finalState`). | `FAITHFUL` |
| Definition 1' (`main.tex:173-189`) | `MultiServerQPIR`, `receivedState`, `isDensityMatrix_receivedState`, `multiServerQPIR_nonvacuous` | Source specifies `ℓ` servers, `n`-bit database, `m`-bit records, shared entangled state `ρ_ent`, queries `Q_t`, and server encoding channels `Enc_t`; Lean uses exact finite types, `IsDensityMatrix ρ_ent`, and Kraus-form `QuantumChannel`s. | Defines product Kraus tensor action `receivedState` and proves it preserves density matrices. | `QuantumChannel`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.bell` | Non-vacuous via 2-server Bell-entangled witness `bellTwoServerWitness` (`multiServerQPIR_nonvacuous`). | `FAITHFUL` |
| Definition 2 (`main.tex:191-198`) | `CompIndistinguishable`, `compIndistinguishable_refl`, `compIndistinguishable_symm`, `compIndistinguishable_trans` | Source defines computational indistinguishability of two distribution ensembles `D₀(λ), D₁(λ)` against admissible distinguishers with negligible gap; Lean parameterizes by `PMF` ensembles, distinguisher family `Admissible`, and `Cslib.Crypto.Negligible`. | Equivalence relation properties (`refl`, `symm`, `trans` hybrid lemma) proved directly. | `PMF`, `Cslib.Crypto.Negligible` | Uses canonical Mathlib `PMF` and `Cslib.Crypto.Negligible`; non-degenerate for any concrete `PMF` family. | `FAITHFUL` |
| Definition 3 (`main.tex:200-208`) | `ServerAdversary`, `IsSpecious`, `IsSpecious.mono`, `IsPrivateAgainstSpecious` | Source defines `ε`-specious adversaries `𝒜̃` whose intermediate states match honest execution up to trace distance `ε` after a local channel `𝒯_r`, and `ε`-privacy against specious servers; Lean matches all quantifiers over rounds `r`, inputs, and local CPTP `QuantumChannel`s. | Captures `ε`-speciousness, monotonicity (`IsSpecious.mono`), and privacy against specious adversaries. | `SingleServerQPIR`, `QuantumChannel`, `Cslib.Quantum.traceDistance` | Jointly inhabited by `honestAdversary` on `fullDownloadQPIR` (`singleServerQPIR_nonvacuous`). | `FAITHFUL` |
| Definition 4 (`main.tex:210-229`) | `IsQuantumSpecious`, `isQuantumSpecious_honest`, `IsPrivateAgainstSpecious.toQuantumSpecious` | Source defines quantum-specious as `0`-specious; Lean defines `IsQuantumSpecious P A := IsSpecious P A 0`. | Proves honest server is quantum-specious (`isQuantumSpecious_honest`) and `ε`-privacy against specious servers restricts to quantum-specious servers. | `IsSpecious`, `honestAdversary` | Direct specialization `ε = 0`; non-vacuous on every `SingleServerQPIR`. | `FAITHFUL` |
| Lemma 1 (`main.tex:238-242`) | `pinsker_base2`, `pinsker_nat`, `quantum_pinsker_base2`, `quantum_pinsker_nat`, `pinsker_rhs_discrepancy`, `pinsker_nat_literal_counterexample` | Source takes two finite distributions `D₁, D₂` (extended in §3 to density matrices `ρ, σ`) and equates `(1/(2 ln 2)) ‖D₁ - D₂‖₁² = 2 ‖D₁ - D₂‖_TV²`; Lean takes `PMF` / `IsDensityMatrix` with support guards (`SupportLE`). | Proves sharp base-2 bound `(1/(2 ln 2)) ‖p - q‖₁² = (2 / ln 2) ‖p - q‖_TV²` and nat bound `2 ‖p - q‖_TV²` (classical and quantum), plus exact discrepancy witnesses. | `PMF`, `Cslib.Quantum.relativeEntropyReal`, `relativeEntropyBase2`, `Matrix.traceNorm` | Counterexamples `pinsker_rhs_discrepancy` and `pinsker_nat_literal_counterexample` compiled under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 2 (`main.tex:244-256`) | `generalized_uhlmann`, `generalized_uhlmann_exp`, `one_sub_le_exp_neg_two_sq` | Source assumes density matrices `ρ, σ` with `S₂(ρ ‖ σ) ≤ ε` (`ε ≥ 0`) and purifications `\lvert ψ⟩, \lvert φ⟩`; Lean requires `ρ = partialTraceRight (pureState ψ)`, `σ = partialTraceRight (pureState φ)`, `‖ψ‖ = 1`, `‖φ‖ = 1`, `0 ≤ ε`, `relativeEntropyBase2 ρ σ ≤ ε`. | Proves existence of unitary `U ∈ Matrix.unitaryGroup κ ℂ` with `\lvert ⟨ψ \mid (I ⊗ U) \mid φ⟩ \rvert² ≥ exp (-ε ln 2) ≥ 1 - √(ln 2 · ε / 2)`. | `relativeEntropyBase2`, `Cslib.Quantum.rootFidelity`, `exists_localUnitary_inner_eq_rootFidelity` | Uses canonical Uhlmann theorem and spectral fidelity inequality from `CslibFrontier`; zero extra hypotheses. | `FAITHFUL` |
| Theorem 1 (`main.tex:258-277`) | `theorem1_literal_refuted`, `finalState_qracTwoToOneQPIR`, `qrac_recovery_prob`, `reverse_pinsker_step_refuted`, `mutual_info_chain_rule_refuted`, `qpir_comm_lower_bound_relativeEntropy`, `qpir_comm_lower_bound_uhlmann`, `qpir_comm_lower_bound_exact` | Source asserts `C ≥ (1 - S(ρ_adv ‖ ρ_prior)) · n` for any single-server QPIR protocol without `δ` or `H₂(·)`; refutation constructs genuine 1-round `qracTwoToOneQPIR` with `n = 2`, `C = 1`, `S₂ = 0`, worst-case recovery `1/2 + √2/4 > 0.85`; repaired theorems assume `0 < n`, `0 ≤ δ`, `δ + η ≤ 1/2`, average accuracy `≥ 1 - δ`, and `S₂(ρ_adv(i) ‖ ρ_adv(0)) ≤ ε`. | Disproves literal Theorem 1 (`1 < 2`) and two proof steps (`main.tex:264-265`, `main.tex:269`), and proves repaired bound `(1 - H₂(δ + √(1 - 2^{-ε}))) · n ≤ χ ≤ log₂ \lvert B \rvert` (specializing to `log₂ \lvert B \rvert ≥ n` at `δ = ε = 0`). | `SingleServerQPIR`, `SingleServerQPIR.finalState`, `relativeEntropyBase2`, `Real.binEntropy`, `Cslib.Quantum.holevoInformation` | Refutation wired directly to `qracTwoToOneQPIR.finalState`; repaired bound connects Lemma 2 to Nayak's bound (`nayak_holevo_lower_bound`). | `SOURCE_REFUTED (disproved by Papers.arxiv_2504_04041.theorem1_literal_refuted; logged in README.md ## Formalization Notes)` |
| Definition 5 (`main.tex:292-304`) | `chsh_classical_value`, `chsh_classical_winProb_le`, `chsh_quantum_value`, `chsh_quantum_beats_classical` | Source defines the CHSH game with classical bound `3/4` and quantum value `cos²(π/8) = 1/2 + √2/4`; Lean directly recalls `Cslib.PCP.TwoProverGame.chsh`. | Proves `chsh.value = 3 / 4`, `chsh.quantumValue = 1 / 2 + √2 / 4`, and `3 / 4 < 1 / 2 + √2 / 4`. | `Cslib.PCP.TwoProverGame.chsh`, `TwoProverGame.value`, `TwoProverGame.quantumValue` | Direct 1:1 recall of canonical upstream `CslibFrontier` CHSH/Tsirelson results. | `FAITHFUL` |
| Section 4.2 (`main.tex:306-307`) | `TrapdoorClawFreePair`, `claw_unique`, `invert_recovers_claw`, `xorShiftTCF`, `xorShiftTCF_claw_ne` | Source defines trapdoor claw-free injective pairs `(f₀, f₁)` with trapdoor inversion; Lean captures injective maps with shared range and trapdoor inverses `invert₀, invert₁`. | Proves unique claw recovery (`claw_unique`, `invert_recovers_claw`) and non-degenerate witness `xorShiftTCF` with distinct claws (`xorShiftTCF_claw_ne`). | `Function.Injective`, `Fin n → Bool` | Concrete non-degenerate witness on `Fin n → Bool` for every `s ≠ 0`. | `FAITHFUL` |
| Definition 6 (`main.tex:313-320`) | `AuthenticatedPIRScheme`, `IsCorrect`, `IsAuthentic`, `digestAuthPIR`, `digestAuthPIR_correct_and_authentic` | Source defines a single-server authenticated PIR scheme `(Digest, Query, Answer, Verify)` with correctness and authenticity; Lean models all 4 algorithms with `Option Bool` verification output. | Proves correctness and authenticity on non-degenerate witness `digestAuthPIR`. | `AuthenticatedPIRScheme`, `Fin N → Bool` | Concrete non-degenerate witness `digestAuthPIR` verified for all `N`. | `FAITHFUL` |
| Theorem 2 & Algorithm 1 (`main.tex:324-447`) | `aqpirPhiA`, `norm_aqpirPhiA`, `aqpirAfterZ`, `aqpirAfterUncompute`, `aqpirAfterCNOT`, `aqpirFinalState`, `aqpir_final_state_eq`, `aqpir_correct`, `aqpir_honest_server_private`, `bell_detection_pass_prob`, `aqpir_stage4_rotated_prob`, `theorem2_sublinear_qpir_sqrt`, `aqpirCommQubits_isBigO_sqrt`, `aqpir_purified_server_distinguishes` | Source partitions an `n`-bit database into `ℓ × r` blocks (`ℓ = r = ⌊√n⌋ + 1`) and runs the 4-stage AQPIR quantum circuit with Bell-pair and rotated-basis checks; Lean takes arbitrary `n : ℕ`, `D : Fin n → Bool`, `ℓ, r : ℕ`, `A : Fin ℓ → Fin r → Bool`. | Proves unit norm of `\lvert Φ_A⟩`, exact final state `\lvert a^i⟩_R \lvert 0⟩_{R'} \lvert 0⟩_Q`, probability-1 recovery, honest-server final state `\lvert 0⟩⟨0\rvert`, Bell and rotated-basis probabilities (`1` and `1/2 + √2/4`), `O(√n)` communication (`theorem2_sublinear_qpir_sqrt`, `aqpirCommQubits_isBigO_sqrt`), plus purified-server orthogonality note (`aqpir_purified_server_distinguishes`). | `EuclideanSpace ℂ`, `Cslib.Quantum.pureState`, `POVM.basis`, `Cslib.Quantum.bell`, `Asymptotics.IsBigO` | Full Hilbert-space evolution verified without toy proxies; honest vs purified-server privacy scope documented in Formalization Notes. | `FAITHFUL` |
| Definition 7 (`main.tex:460-474`) | `ClassicalHEScheme`, `ClassicalHEScheme.IsCorrect`, `parityMaskHEScheme`, `parityMaskHEScheme_correct`, `cslibHomomorphic_decrypt_encrypt` | Source defines classical homomorphic encryption `(KeyGen, Enc, Eval, Dec)` with decryption and homomorphic evaluation correctness; Lean models all 4 components and links directly to `Cslib.Crypto.Homomorphic.Scheme`. | Proves correctness on non-degenerate witness `parityMaskHEScheme` and recalls `Cslib.Crypto.Homomorphic.Scheme.Correct`. | `ClassicalHEScheme`, `Cslib.Crypto.Homomorphic.Scheme` | Concrete non-degenerate witness plus direct upstream `Cslib` bridge. | `FAITHFUL` |
| Definition 8 (`main.tex:476-494`) | `QuantumHEScheme`, `QuantumHEScheme.IsCorrectOn`, `qotpEncChannel`, `qotpDecChannel`, `qotp_perfect_hiding`, `qotpQHEWitness`, `qotpQHEWitness_correct_on_commuting` | Source defines QHE `(KeyGen, Enc, Eval, Dec)` with quantum evaluation key `ρ_evk` and CPTP channels; Lean captures density-matrix `ρ_evk` and `QuantumChannel`s. | Proves QOTP channel invertibility, perfect hiding (recalled from `Cslib.Crypto.Protocols.Quantum.OneTimePad`), and non-degenerate witness `qotpQHEWitness`. | `QuantumChannel`, `Cslib.Crypto.Protocols.Quantum.OneTimePad` | Genuine density-matrix and CPTP carriers; direct upstream QOTP reuse. | `FAITHFUL` |
| Algorithm 2 (`main.tex:497-543, 561`) | `dbSuperposition`, `heqpir_bra_ket_projection`, `dbRetrievalChannel`, `apply_dbRetrievalChannel_ket`, `heqpir_correct` | Source evaluates database retrieval homomorphically under a QHE scheme; Lean takes any `QuantumHEScheme` correct on a family `𝒞` containing the CPTP retrieval channel `dbRetrievalChannel D`. | Proves both the bra-ket projection `⟨k \mid Ψ_DB⟩ = D k` and end-to-end HEQPIR decryption to `pureState (ket (Sum.inr (D k)))` with basis-measurement probability `1`. | `QuantumHEScheme`, `QuantumChannel`, `POVM.basis` | Physical CPTP channel formalization; bra-vs-density-matrix and computational-privacy notes logged in Formalization Notes. | `FAITHFUL` |
| Algorithm 3 (`main.tex:586-649, 706, 722`) | `toggleQuery`, `paritySum_add_toggleQuery`, `twoServerPsi1`, `twoServerPsi2`, `twoServerPsi3`, `twoServerPsi5`, `twoServerPsi1_apply_eq_exp`, `twoServer_ancilla_zero_prob`, `qftInv_phase_sum`, `twoServer_m1_exact_recovery`, `twoServer_server2_reduced_state`, `twoServer_psi3_local_reduced_states` | Source uses query sets `Q, Q' = Q ⊕ i`, `QFT_N` (`N = 2^m`), CNOT onto ancilla `t`, controlled phase gates, and `QFT_N⁻¹`; Lean takes arbitrary `[NeZero N]`, `xQ, xQ' : ZMod N`, and `Cslib.Quantum.qft N`. | Proves `x_Q + x_{Q⊕i} = x_i` in `ZMod 2`, exact exponential amplitude of `\lvert ψ₁⟩`, ancilla check probability `1`, generalized `QFT_N⁻¹` recovery, `m = 1` exact bit recovery, and maximally mixed local reduced states `(1 / N) I_N` for `\lvert ψ₂⟩` and `\lvert ψ₃⟩`. | `Cslib.Quantum.qft`, `ZMod.stdAddChar`, `partialTraceLeft`, `partialTraceRight`, `POVM.basis` | Directly reuses upstream `Cslib.Quantum.qft`; exact reduced-state privacy proved for all `[NeZero N]`. | `FAITHFUL` |
| Remark 1 (`main.tex:652`) | `remark1_cyclic_qft_fails_m2`, `remark1_hadamard_xor_repair` | Source states `x_1 + x_2` works componentwise via `QFT_{2^m}` for `m`-bit records; Lean tests `m = 2` (`N = 4`) on cyclic `QFT_4` and generalizes to arbitrary `m : ℕ` on `(ℤ/2ℤ)^m` using `H^{⊗ m}`. | Proves cyclic `QFT_4` yields `2 ≠ 0` on `1 + 1`, and proves `H^{⊗ m}` recovers exact bitwise XOR `\lvert x_Q ⊕ x_{Q'}⟩` for all `m`. | `Cslib.Quantum.qft`, `gf2Sign`, `sum_gf2Sign` | Counterexample and repair both verified unconditionally under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Remark 2 (`main.tex:655-656`) | `pauliZ_ket`, `remark2_z_gate_extraction` | Source notes `Z \lvert x⟩ = (-1)^x \lvert x⟩` enables `Z`-gate extraction of `x_Q ⊕ x_{Q'}`; Lean takes `x, xQ, xQ' : Bool` and `Cslib.Quantum.pauliZ`. | Proves `pauliZ \lvert x⟩ = (-1)^x \lvert x⟩` and `H · Z^{x_{Q'}} · Z^{x_Q} · H \lvert 0⟩ = \lvert x_Q ⊕ x_{Q'}⟩`. | `Cslib.Quantum.pauliZ`, `ket` | Directly reuses upstream `Cslib.Quantum.pauliZ`. | `FAITHFUL` |
| Algorithm 4 (`main.tex:662-713`) | `kServer_correct`, `kServer_single_server_private`, `kServer_communication`, `kServer_hasScheme`, `kServerSubcube`, `subcube_target_in_unique`, `subcube_nontarget_even`, `subcube_xor_recovery` | Source runs `k = 2^d`-server cube PIR on `n = ℓ^d` records; Lean directly recalls `Cslib.Crypto.Protocols.PIR.cube (Fin d) (Fin ℓ)` and proves explicit subcube parity over `Fin d → Fin ℓ`. | Proves perfect correctness, single-server privacy (`t = 1`), communication bound `2^d · (d · ℓ + 1)`, and exact subcube XOR recovery `∑_σ paritySum x (kServerSubcube Q₀ i σ) = x i`. | `Cslib.Crypto.Protocols.PIR.cube`, `isCorrect_cube`, `isPrivate_cube`, `communication_cube` | Direct recall of canonical `CslibFrontier` cube PIR plus explicit combinatorics for `main.tex:701-703`. | `FAITHFUL` |
| Section 6 `t`-Collusion Claim (`main.tex:714-719`) | `kServer_two_colluding_servers_recover_index`, `kServer_not_two_private`, `kServer_not_tPrivate_of_two_le`, `kServer_cube_nonvacuous_and_refuted` | Source claims Algorithm 4 hides the target index from any `t < k` colluding servers; Lean assumes `1 ≤ d`, `2 ≤ ℓ`, `2 ≤ t` on `cube (Fin d) (Fin ℓ)` with `Scheme.IsTPrivate`. | Proves complementary servers `0^d` and `1^d` deterministically recover `i` with probability `1`, hence `¬ (cube (Fin d) (Fin ℓ)).IsTPrivate t` for all `t ≥ 2`; non-vacuity witness at `d = 2, ℓ = 2`. | `Cslib.Crypto.Protocols.PIR.cube`, `Scheme.IsTPrivate`, `query_update_cube` | Verified directly on canonical `CslibFrontier` collusion privacy definition under standard Lean axioms. | `SOURCE_REFUTED (disproved by Papers.arxiv_2504_04041.kServer_not_two_private; logged in README.md ## Formalization Notes)` |
