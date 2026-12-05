# Quantum Resource Complementarity in Finite-Dimensional Systems (`arXiv:2506.11741v1`)

Lean 4 formalization of Justin K. Edmondson, *Quantum Resource Complementarity in
Finite-Dimensional Systems* (`arXiv:2506.11741v1`, June 2025).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Justin K.
Edmondson, *Quantum Resource Complementarity in Finite-Dimensional Systems*, `arXiv:2506.11741v1`
(`QRC_Finite_Dimensional_Case.tex`) in Lean 4 under standard Lean
axioms. Each entry cites the compiled location in `arXiv:2506.11741v1`, explains the mathematical
mechanism concisely, points to a compiling finite-dimensional counterexample in
[`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean) or [`ErrataDynamics.lean`](Papers/arxiv_2506_11741/ErrataDynamics.lean) satisfying all standing
assumptions of the paper, and identifies the sharp amended theorem proved in the main modules.

---

### 1. Dimension-Specific Teleportation Normalization and Single-Subsystem Cloning Formula

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 2 (Eq. (1), lines 131–135; Eq. (2), lines 137–140),
  Section 4 (Corollary 1, item 2, lines 253–256), and Appendix A.1.3
  (Eqs. (10)–(11), lines 631–645) of
  `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  1. Eq. (1) defines `q₁(ρ_{AB}) = 3 F_tele(ρ_{AB}) - 2` using the qubit classical
     threshold `F_classical = 2/3` (which the paper notes in Section 6, line 425, is qubit-specific).
     In general local dimension `d ≥ 3`, the optimal classical teleportation threshold is `2/(d + 1)`
     and Horodecki's relation is `F_tele = (d f_max + 1)/(d + 1)`, so for any product state (`f_max =
     1/d`, `F_tele = 2/(d + 1)`) the unclipped qubit expression `3 F_tele - 2 = (4 - 2d)/(d + 1)` is
     strictly negative rather than lying in `[0, 1]`.
  2. Eq. (11) (line 640) and Corollary 1 (line 254) write
     `F_clone(A → C; ρ_{ABC}) = sup_{C_{A→C}} ∫ dψ ⟨ψ| C_{A→C}(ρ_A) |ψ⟩` where `C_{A→C}` acts on the
     fixed reduced state `ρ_A` rather than on the unknown input ket `|ψ⟩⟨ψ|` or joint state `ρ_{AC}`.
     By Schur's lemma (`Papers.arxiv_2506_11741.haarPureStateAverage_eq_inv_card`),
     `∫ dψ |ψ⟩⟨ψ| = I / d_A`, so for every trace-preserving map `C_{A→C}` and unit-trace `ρ_A`, the
     integral equals `Tr(C_{A→C}(ρ_A) (I / d_A)) = 1 / d_A` identically (independent of `C_{A→C}`,
     `ρ_{AC}`, and any correlations with `B` or `C`, tending to `0` rather than `1` as `d_A → ∞`).
     Moreover, normalizing `1 → 2` universal symmetric qubit cloning (`F_clone^opt = 5/6`) onto
     `[0, 1]` requires rescaling relative to the classical measure-and-prepare threshold `2/(d + 1)`.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_11741.erratum_cor1_three_mul_teleFidelity_sub_two_neg_fin3`
    ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)): on `d = Fin 3`, a pure product state `ρ_{AB}` has
    `3 * teleFidelity ρ_{AB} - 2 = -1/2 < 0`.
  - `Papers.arxiv_2506_11741.haarCloneFidelity_eq_inv_card`,
    `Papers.arxiv_2506_11741.erratum_haarCloneFidelity_qubit_exceeds_one`, and
    `Papers.arxiv_2506_11741.erratum_haarCloneFidelity_tendsto_zero`
    ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)): for every CPTP channel `Φ` and density matrix `ρ_A`,
    `haarCloneFidelity Φ ρ_A = (Fintype.card d)⁻¹`, which tends to `0` as `d → ∞` rather than `1`.
- **Amended statements**:
  `TeleportationCloning.lean` defines `teleFidelity` for arbitrary finite dimension `d` via
  `(d * maxSingletFraction ρ + 1) / (d + 1)` and `q1TeleAdvantage` via the clipped `d`-dimensional
  advantage `max 0 (((d + 1) * teleFidelity ρ - 2) / (d - 1))` (proving in
  `q1TeleAdvantage_eq_three_mul_teleFidelity_sub_two` that on `Fin 2` with `f_max ≥ 1/2` this agrees
  identically with `3 * teleFidelity ρ - 2`), models correlation-assisted `A → C` state transfer via
  `cloningTransferFidelity` / `q2CloneAdvantage` on `ρ_{AC}`, and separately formalizes universal
  `1 → N` / `1 → 2` symmetric cloning `universalCloningFidelity d = (d + 3) / (2 * (d + 1))` (`5/6`
  at `d = 2`) and `tendsto_asymptoticCloningAdvantage` (`→ 1` as `M → ∞`).

---

### 2. `q₁² + q₂² + q₃² ≤ 1` in Local Dimension `d ≥ 4`

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 3 (Theorem 1, Eq. (5), lines 161–167) and
  Section 5 (Principle 1, item 1, lines 397–398) of `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Theorem 1 states `q₁² + q₂² + q₃² ≤ 1` for arbitrary finite-dimensional Hilbert spaces
  `H_A ⊗ H_B ⊗ H_C`. In local dimension `d ≥ 4`, subsystem `A` can split into orthogonal two-dimensional
  sectors (or carry Schmidt rank `2` with `B`), attaining nonzero entanglement advantage with `B` while
  retaining full coherence between eigenstates of `H` inside the support of `ρ_A`. Specifically, on
  `d = Fin 4` with `|ψ⟩_{ABC} = ((|0, 0⟩ + |1, 1⟩)/√2) ⊗ |0⟩_C`, the marginal `ρ_{AB}` has maximal
  singlet fraction `f_max = 1/2`, so `q₁ = (4 · (1/2) - 1) / 3 = 1/3`, while `ρ_A = (|0⟩⟨0| + |1⟩⟨1|)/2`
  achieves `q₃ = 1` for a Hermitian block observable swapping `|0⟩ ↔ |2⟩` and `|1⟩ ↔ |3⟩`, yielding
  `q₁² + q₂² + q₃² = 1/9 + 0 + 1 = 10/9 > 1`. A small perturbation of the eigenvalues shows the same
  violation occurs for Hermitian observables `H` with strictly simple (non-degenerate) spectrum.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_11741.erratum_thm1_fin4_exceeds_one` ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)):
    constructs a pure density matrix `fin4Bell0State` on `(Fin 4 × Fin 4) × Fin 4` and Hermitian
    observable `fin4BlockSwapObs` with `resourceNorm fin4BlockSwapObs fin4Bell0State = 10 / 9 > 1`.
  - `Papers.arxiv_2506_11741.erratum_thm1_fin4_simple_spectrum_exceeds_one`
    ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)): constructs `fin4SimpleSpecObs` with pairwise distinct eigenvalues
    (`Function.Injective`) on `Fin 4` and proves
    `resourceNorm fin4SimpleSpecObs fin4Bell0State = 5852089 / 5760000 > 1`.
- **Amended statements**:
  - Two-qubit (`d = 2`) universal QIRC bound: `Papers.arxiv_2506_11741.qirc_inequality` and
    stronger `qirc_strong_inequality` (`q₁² + q₂² + q₃ ≤ 1`) on `Fin 2`
    ([`Tradeoff.lean`](Papers/arxiv_2506_11741/Tradeoff.lean)), three-qubit linear monogamy
    `q1TeleAdvantage_add_q2CloneAdvantage_le_one` (`q₁ + q₂ ≤ 1` on `Fin 2`,
    [`Geometry.lean`](Papers/arxiv_2506_11741/Geometry.lean)), and basis-independent `resourceNorm_le_one_of_card_two` for
    any finite type `d` with `Fintype.card d = 2` ([`Dynamics.lean`](Papers/arxiv_2506_11741/Dynamics.lean)).
  - General finite-dimensional bounds for arbitrary `d`: componentwise unit-cube bound
    `resourceProfile_mem_unitCube` (`2 ≤ Fintype.card d`) and squared-norm bound
    `resourceNorm_le_three` (`resourceNorm H ρ ≤ 3` for all finite types `d`,
    [`Geometry.lean`](Papers/arxiv_2506_11741/Geometry.lean)).

---

### 3. Non-Convexity of the Achievable Image Set `Q` vs. Convexity of the Bounding Region

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 4 (Corollary 2, lines 269–291, together with the typo `q_2(ρ_{BC})`
  for `q_2(ρ_{AC})` on line 282) of `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Corollary 2 defines `Q = {(q₁, q₂, q₃) ∈ ℝ³ | ∃ ρ_{ABC} achieving (q₁, q₂, q₃)}` as the
  image of the density-matrix space under the resource map `Φ` and asserts that `Q` is compact and
  convex. Compactness holds because `D(H)` is compact and `Φ` is continuous. However, the proof of
  convexity in lines 286–290 shows that for `τ = λ ρ + (1 - λ) σ`, the convex functional
  `‖Φ(τ)‖₂² ≤ λ ‖Φ(ρ)‖₂² + (1 - λ) ‖Φ(σ)‖₂² ≤ 1` stays inside the bounding octant-ball
  `B³ ∩ [0, 1]³`; this proves that `Φ` maps convex combinations into the convex bounding set
  `B³ ∩ [0, 1]³`, not that every midpoint `λ Φ(ρ) + (1 - λ) Φ(σ)` in `ℝ³` is achieved by some state.
  Indeed, on three qubits `(1, 0, 0)` and `(0, 1, 0)` both belong to `achievableResourceSet H`,
  whereas their convex combination `(5/6, 1/6, 0) = (5/6) • (1, 0, 0) + (1/6) • (0, 1, 0)` would
  force `f_max(ρ_{AB}) = 11/12` and `f_max(ρ_{AC}) = 7/12`, contradicting asymmetric singlet-fraction
  monogamy (`two_mul_maxSingletFraction_add_le`). Likewise, `(1/2, 0, √3/2)` lies on the unit sphere
  in `[0, 1]³` (`q₁² + q₂² + q₃² = 1`) yet satisfies `q₁² + q₂² + q₃ = 1/4 + √3/2 > 1`, so it is
  excluded from `achievableResourceSet H` by `qirc_strong_inequality`.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)):
  - `Papers.arxiv_2506_11741.erratum_cor2_not_convex_achievableResourceSet`: proves for every
    Hermitian qubit observable `H` (with non-zero spread) that `(1, 0, 0)` and `(0, 1, 0)` lie in
    `achievableResourceSet H`, `(5/6, 1/6, 0) ∉ achievableResourceSet H`, and
    `¬ Convex ℝ (achievableResourceSet H)`.
  - `Papers.arxiv_2506_11741.erratum_cor2_strict_subset_unitBall`: proves that
    `q = (1/2, 0, √3/2) ∈ [0, 1]³` satisfies `q₁² + q₂² + q₃² = 1` yet `q ∉ achievableResourceSet H`
    for every Hermitian qubit observable `H`.
  - `Papers.arxiv_2506_11741.erratum_cor2_resourceMap_not_affine`: proves that the map
    `ρ ↦ resourceProfile H ρ` is not affine on convex combinations of density matrices.
- **Amended statements** ([`Geometry.lean`](Papers/arxiv_2506_11741/Geometry.lean)):
  - `Papers.arxiv_2506_11741.isCompact_achievableResourceSet`: `achievableResourceSet H` is compact
    in every finite dimension `d`.
  - `Papers.arxiv_2506_11741.qircBoundingRegion`, `convex_qircBoundingRegion`,
    `achievableResourceSet_subset_qircBoundingRegion`, and `convexOn_resourceNorm`: the bounding
    octant-ball `qircBoundingRegion = B³ ∩ [0, 1]³` is convex in `ℝ³` (and contains
    `achievableResourceSet H` on `Fin 2`), while the squared resource functional `resourceNorm H` is
    convex on `{ρ | ρ.IsDensityMatrix}` for every Hermitian `H` in every finite dimension `d` (with
    `q₃` convex on `{ρ | ρ.PosSemidef}`).

---

### 4. Local CPTP Resource Creation and Activation on Subsystem `A`

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 4 (Corollary 3, lines 297–321) and Section 5 (Principle 1,
  item 3, lines 403–407) of `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Corollary 3 states that for *any* local CPTP map `E_A` acting on subsystem `A`, each
  coordinate `q₁, q₂, q₃` and the squared norm `I = q₁² + q₂² + q₃²` are non-increasing under
  `E_A ⊗ I_{BC}`. Two standard quantum-channel phenomena show that monotonicity requires covariance
  and unitality/mixed-unitary structure on `E_A`:
  1. **Local state preparation creates coherence (`q₃`)**: a CPTP reset channel `E_A(σ) = Tr(σ) |+⟩⟨+|`
     maps the incoherent state `|000⟩⟨000|` (`I = 0` relative to `H = σ_z`) to `|+00⟩⟨+00|` (`I = 1`),
     because `H`-coherence monotonicity requires `[E_A, H]`-covariance (phase-translation covariance).
  2. **Covariant non-unital local damping activates hidden teleportation fidelity (`q₁`)**: even when
     `E_A` is `σ_z`-covariant (so `q₃` cannot increase), local amplitude damping on `A` is non-unital
     and can increase the maximal singlet fraction `f_max` of a mixed two-qubit state from `≤ 1/2`
     (`q₁ = 0`) to `> 1/2` (`q₁ > 0`), the standard "hidden teleportation fidelity activation" effect
     of Badziąg, Horodecki, Horodecki, and Horodecki (*Phys. Rev. A* 62, 012311, 2000).
- **Lean counterexamples** ([`ErrataDynamics.lean`](Papers/arxiv_2506_11741/ErrataDynamics.lean)):
  - `Papers.arxiv_2506_11741.erratum_cor3_reset_creates_coherence`: `resetPlusSuperop` satisfies
    `Matrix.IsCPTP` and maps `basis000State` from `resourceNorm σ_z = 0` to `resourceNorm σ_z = 1`.
  - `Papers.arxiv_2506_11741.erratum_cor3_amplitudeDamping_activates_q1`: `ampDampSuperop` satisfies
    both `Matrix.IsCPTP` and `IsGeneratorCovariant ampDampSuperop σ_z`, yet maps the genuine density
    matrix `hiddenEntState` from `resourceNorm σ_z = 0` to `resourceNorm σ_z ≥ 9 / 60025 > 0`
    (`q₁ ≥ 3 / 245 > 0`).
- **Amended statements** ([`Channels.lean`](Papers/arxiv_2506_11741/Channels.lean)):
  - `Papers.arxiv_2506_11741.quantumFisherInfo_apply_le_of_isCPTP` and
    `Papers.arxiv_2506_11741.q3Coherence_apply_le_of_isCPTP`: prove Petz–Braunstein–Caves Fisher
    information monotonicity (`F_Q(E(ρ), H) ≤ F_Q(ρ, H)` and `q₃(E(ρ), H) ≤ q₃(ρ, H)`) for *every*
    `H`-covariant CPTP map `E` (via the Kadison–Schwarz inequality on Kraus operators and the SLD
    variational formula).
  - `Papers.arxiv_2506_11741.resourceNorm_localSuperopA_mixedUnitary_le` and
    `Papers.arxiv_2506_11741.exists_mixedUnitarySuperop_strict_resourceNorm_contraction`: prove
    componentwise and `ℓ²`-norm contraction `resourceNorm H ((E_A ⊗ I_{BC})(ρ)) ≤ resourceNorm H ρ`
    for every `H`-covariant local mixed-unitary CPTP channel on subsystem `A`, together with strict
    contraction under non-trivial phase decoherence.

---

### 5. Entangling `BC` Unitaries in `G` and Partial Trace of Global Unitaries

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 5 (Theorem 2, Eq. (7), lines 343–358; and Eq. (8), lines 376–380) of
  `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Theorem 2 and Eq. (8) assert that `I(U ρ_{ABC} U†) = I(ρ_{ABC})` (and
  `dI/dt = 0`) for every global unitary `U ∈ G = {U_{ABC} ∈ U(H) | [U_{ABC}, O ⊗ I_{BC}] = 0}`, with
  proof lines 353–357 stating that global unitaries preserve the spectra of `ρ_{AB}` and `ρ_{AC}` and
  writing `U_A(t) = Tr_{BC}(U_{ABC}(t))`.
  1. Any unitary of the form `I_A ⊗ V_{BC}` commutes identically with `O ⊗ I_{BC}` for *every*
     observable `O` on `A`, hence belongs to `G`. However, an entangling unitary `V_{BC}` between `B`
     and `C` changes the bipartite marginals `ρ_{AB}` and `ρ_{AC}`: for example, `CNOT_{B→C}` on
     `(|Φ⁺⟩⟨Φ⁺|)_{AB} ⊗ |0⟩⟨0|_C` (`I = 1`) produces the tripartite GHZ state `|GHZ⟩⟨GHZ|` whose
     bipartite marginals `ρ_{AB} = ρ_{AC} = (|00⟩⟨00| + |11⟩⟨11|)/2` are separable and whose single-qubit
     marginal `ρ_A = I/2` is maximally mixed, giving `I = 0`. Interpolating `U(t) = exp(i t (I - CNOT_{BC})/2)`
     gives a smooth curve in `G` with `dI/dt|_{t = π/2} = -1/2 ≠ 0`.
  2. For the identity unitary `U_{ABC} = I_{ABC}`, the partial trace `Tr_{BC}(I_{ABC}) = (d_B d_C) I_A`
     has operator norm `d_B d_C > 1` when `d_B d_C ≥ 2`, so `Tr_{BC}(U_{ABC})` is not unitary.
- **Lean counterexamples** ([`ErrataDynamics.lean`](Papers/arxiv_2506_11741/ErrataDynamics.lean)):
  - `Papers.arxiv_2506_11741.erratum_thm2_cnotBC_breaks_qiri`: `cnotBCUnitary ∈ coherenceSymmetryGroup`
    for every `H`, maps `bellState ⊗ₖ basis00Matrix` (`resourceNorm H = 1`) to `ghzState`
    (`resourceNorm H = 0`).
  - `Papers.arxiv_2506_11741.erratum_thm2_smooth_trajectory_deriv_ne_zero`: `cnotBCTrajectory t ∈
    coherenceSymmetryGroup` for all `t`, with `deriv (fun t ↦ resourceNorm σ_z (U(t) ρ₀ U(t)†)) (π/2) =
    -1/2 ≠ 0`.
  - `Papers.arxiv_2506_11741.erratum_thm2_partialTrace_unitary_not_unitary`: on three qubits,
    `marginalA 1 = 4 • 1 ∉ Matrix.unitaryGroup (Fin 2) ℂ`.
- **Amended statements** ([`Dynamics.lean`](Papers/arxiv_2506_11741/Dynamics.lean)):
  - `Papers.arxiv_2506_11741.qiri_invariance` and `deriv_qiri_invariance`: prove exact conservation
    `resourceNorm H (U ρ U†) = resourceNorm H ρ` and `deriv (...) t = 0` for all trajectories in the
    local coherence symmetry subgroup `localSymmetryGroup d d d H` (`U = U_A ⊗ U_B ⊗ U_C` with
    `[U_A, H] = 0`).
  - `Papers.arxiv_2506_11741.swapBCUnitary_mem_coherenceSymmetryGroup`,
    `resourceProfile_conj_swapBCUnitary`, and `resourceNorm_conj_swapBCUnitary`: prove that the
    non-identity global permutation `swapBCUnitary d ∈ coherenceSymmetryGroup d d d H` exchanges
    `q₁ ↔ q₂` while conserving `resourceNorm H ρ` identically.

---

### 6. Equality Characterization in Principle 1, Item 3

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Section 5 (Principle 1, item 3, lines 403–407) of
  `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Principle 1, item 3 states that `I((E_A ⊗ I_{BC})[ρ_{ABC}]) ≤ I(ρ_{ABC})` holds *"with
  equality if and only if `E_A` is a `G`-preserving unitary operation."* Both directions of this
  equality characterization fail as an equivalence on channels (whether quantified pointwise at a
  state `ρ_{ABC}` with `I(ρ_{ABC}) > 0` or universally over all states `ρ_{ABC}`):
  1. **Non-unitary covariant CPTP channels can preserve strictly positive `I(ρ) = 1`**: on `d = Fin 3`
     with `H₃ = diag(1, 0, -1)`, the non-unital `H₃`-covariant channel `E_A` that resets the `|1⟩`
     level into `|0⟩` while acting as the identity on `span{|0⟩, |2⟩}` is not unitary, yet fixes
     `|ψ⟩_A = (|0⟩ + |2⟩)/√2` and therefore preserves `resourceNorm H₃ (|ψ⟩⟨ψ| ⊗ |00⟩⟨00|) = 1`
     (and on `Fin 2`, dephasing in the `σ_z` basis is non-unitary yet preserves `I = 0` on all
     incoherent product states).
  2. **Unitary channels outside `G` can preserve `I(ρ)` universally for *all* states `ρ`**: on
     `d = Fin 2` with `H = σ_z`, conjugation by `U_A = σ_x` satisfies `σ_x σ_z = -σ_z σ_x ≠ σ_z σ_x`
     (so `σ_x ⊗ I_{BC} ∉ G`), yet because `F_Q(σ_x ρ_A σ_x, σ_z) = F_Q(ρ_A, -σ_z) = F_Q(ρ_A, σ_z)` and
     local unitaries on `A` preserve `q₁` and `q₂`, the channel `E_A(σ) = σ_x σ σ_x` preserves
     `resourceNorm σ_z` identically for *every* positive semidefinite tripartite state `ρ_{ABC}`.
- **Lean counterexamples** ([`ErrataDynamics.lean`](Papers/arxiv_2506_11741/ErrataDynamics.lean)):
  - `Papers.arxiv_2506_11741.erratum_p1_nonunitary_preserves_positive_norm_fin3`: constructs a
    `Matrix.IsCPTP`, `H₃`-covariant, non-unitary qutrit channel preserving boundary-saturating
    `resourceNorm H₃ ρ₃ = 1 > 0`.
  - `Papers.arxiv_2506_11741.erratum_p1_dephasing_preserves_norm_not_unitary`: constructs qubit
    `σ_z`-dephasing (`Matrix.IsCPTP`, `σ_z`-covariant, distinct from every unitary channel) preserving
    `resourceNorm σ_z basis000State = 0`.
  - `Papers.arxiv_2506_11741.erratum_p1_pauliX_preserves_all_norms_not_in_symmetryGroup`: proves
    that `pauliXConjSuperop` is `Matrix.IsCPTP`, its unitary lift lies outside
    `coherenceSymmetryGroup (Fin 2) (Fin 2) (Fin 2) σ_z`, yet it preserves `resourceNorm σ_z` for
    *every* positive semidefinite tripartite state `ρ`.
- **Amended statements**:
  Sufficiency of `localSymmetryGroup` unitaries for exact conservation is proved in
  `qiri_invariance` ([`Dynamics.lean`](Papers/arxiv_2506_11741/Dynamics.lean)), and strict contraction for explicit
  non-trivial `H`-covariant mixed-unitary noise is proved in
  `exists_mixedUnitarySuperop_strict_resourceNorm_contraction` ([`Channels.lean`](Papers/arxiv_2506_11741/Channels.lean)).

---

### 7. Heuristic Entropy Bounds in Appendix A.2

- **Compiled source location (`arXiv:2506.11741v1`)**:
  Appendix A.2 (lines 671–682) of `QRC_Finite_Dimensional_Case.tex`.
- **Note**:
  Appendix A.2 sketches an entropic motivation for Theorem 1 via two displayed inequalities
  (employing natural logarithms matching Appendix A.1.2):
  1. Line 672: `q₁ + q₂ ≤ 2 S(ρ_A) / log d_A` for pure tripartite states `ρ_{ABC}`. For a partially
     entangled two-qubit state `(|00⟩ + ε |11⟩)/√(1 + ε²)` tensored with `|0⟩_C`, as `ε → 0⁺` one has
     `q₁ = 2ε / (1 + ε²)` (linear in `ε`) whereas the binary von Neumann entropy `S(ρ_A)` scales as
     `ε² log(1/ε²)` (quadratic up to a logarithm); concretely at Pythagorean amplitudes
     `(399/401, 40/401)`, `q₁ ≥ 31920 / 160801 ≈ 0.1985` exceeds `2 S(ρ_A) / log 2 ≈ 0.160`.
  2. Line 680: `F_Q(ρ_A, H) ≤ 4 Var_max(H) (1 - S(ρ_A) / log d_A)`. Near purity (`p₁ → 1`),
     `1 - S(ρ_A) / log 2` decreases faster than `(2 p₁ - 1)²` because `-x log x` has infinite
     right-hand slope at `x = 0`: concretely, for the qubit mixture `(3/4) |+⟩⟨+| + (1/4) |-⟩⟨-|` with
     `H = σ_z`, `F_Q(ρ_A, σ_z) = 1` (`F_Q / 4 = 1/4 = 0.25`) exceeds
     `4 (1 - S(ρ_A) / log 2) = 4 (1 - log(4 / 3^(3/4)) / log 2) < 1`.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean)):
  - `Papers.arxiv_2506_11741.erratum_appendixA2_pure_q1_add_q2_entropy_bound`: constructs the
    unit-norm pure three-qubit state `ψ` with amplitudes `(399/401, 40/401)` (`(ketVec ψ).IsDensityMatrix`)
    satisfying
    `2 * (marginalA (ketVec ψ)).vonNeumannEntropy / Real.log 2 <
      q1TeleAdvantage (marginalAB (ketVec ψ)) + q2CloneAdvantage (marginalAC (ketVec ψ))`.
  - `Papers.arxiv_2506_11741.erratum_appendixA2_qfi_entropy_bound`: constructs the qubit density
    matrix `ρ = (3/4) • ketPlusState + (1/4) • ketMinusState` with `H = σ_z` satisfying
    `maxQuantumFisherInfo H * (1 - ρ.vonNeumannEntropy / Real.log 2) < quantumFisherInfo ρ H`.
- **Amended statements** ([`EntropicTradeoff.lean`](Papers/arxiv_2506_11741/EntropicTradeoff.lean) and
  [`Geometry.lean`](Papers/arxiv_2506_11741/Geometry.lean)):
  - Exact pure-state entropic tradeoff from Section 3 (lines 183 and 215):
    `vonNeumannEntropy_marginalA_eq_marginalBC` (`S(ρ_A) = S(ρ_{BC})`),
    `quantumMutualInfo_marginalAB_add_marginalAC_ketVec` (`I(A : B) + I(A : C) = 2 S(ρ_A)`), and
    `quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le` (`I(A : B) + I(A : C) ≤ 2 S(ρ_A)`).
  - Exact operational three-qubit linear sum bound `q1TeleAdvantage_add_q2CloneAdvantage_le_one`
    (`q₁ + q₂ ≤ 1` on `Fin 2`) and pure-state / mixed-state quadratic-linear tradeoff
    `qirc_strong_inequality` (`q₁² + q₂² + q₃ ≤ 1` on `Fin 2`).

## Source & Attribution

- **Title**: *Quantum Resource Complementarity in Finite-Dimensional Systems*
- **Author(s)**: Justin K. Edmondson
- **Copyright**: Copyright © 2025 Justin K. Edmondson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11741 (`arXiv:2506.11741v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2506_11741` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorem axioms, and zero unproven conjecture hypotheses.

The formalization covers Sections 2–5 and Appendices A.1–A.2 of `QRC_Finite_Dimensional_Case.tex`
(`arXiv:2506.11741v1`; Sections 1, 6, and 7 are interpretive and experimental commentary without
additional theorem statements). Where compiled statements in `arXiv:2506.11741v1` require domain or
channel hypotheses beyond those written verbatim in the preprint — notably restricting the unit-ball
bound `q₁² + q₂² + q₃² ≤ 1` to two-level subsystems (`Fintype.card d = 2`), distinguishing
convexity of the bounding region `Q_bound = B³ ∩ [0, 1]³` and convexity of the functional
`resourceNorm H` from the non-convex image `achievableResourceSet H`, scoping dynamical conservation
to `localSymmetryGroup` (plus subsystem `B ↔ C` swap) rather than entangling unitaries on `BC`, and
scoping local channel contraction to generator-covariant mixed-unitary CPTP maps — this repository
formalizes both the sharp amended theorems and explicit finite-dimensional counterexamples on
genuine density matrices, observables, unitaries, and CPTP channels (catalogued in
`## Formalization Notes`).

## Shared Mathematical Carriers

All states, observables, entropies, Haar integrals, and quantum channels are stated directly on
shared upstream types:

- Finite-dimensional quantum states and entropies via `Matrix.PosSemidef`, `Matrix.IsHermitian`,
  `Matrix.IsDensityMatrix`, `Matrix.gibbsDensity`, `Matrix.vonNeumannEntropy`, and
  `Matrix.relativeEntropy` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`).
- Partial traces and Kronecker products via `Matrix.partialTraceLeft`, `Matrix.partialTraceRight`,
  and `⊗ₖ` (`TauCeti.LinearAlgebra.Matrix.Trace.Partial`,
  `PaperLib.InformationTheory.QuantumEntropy.Multipartite`).
- Unitary groups, Pauli operators, and Haar twirling via `Matrix.unitaryGroup`, `TauCeti.pauli`,
  `TauCeti.haarProb`, and `Matrix.haarTwirl` (`TauCeti.LinearAlgebra.Matrix.Pauli`,
  `PaperLib.InformationTheory.UnitaryDesign.HaarTwirl`).
- Quantum channels via `Matrix.IsCompletelyPositive`, `Matrix.IsTracePreserving`, and
  `Matrix.IsCPTP` on `Module.End ℂ (Matrix d d ℂ)`
  (`PaperLib.Analysis.OperatorSpace.LindbladGenerator`).

## Section-to-Module Mapping

| Source section (`QRC_Finite_Dimensional_Case.tex`) | Module | Principal formalized contents |
|:--- |:--- |:--- |
| Appendix A.1.1–A.1.2 | [`States.lean`](Papers/arxiv_2506_11741/States.lean) | Tripartite marginals `marginalAB`, `marginalAC`, `marginalBC`, `marginalA`, `marginalB`, `marginalC`; canonical `bellState`, `wernerState`, `ghzState`, `wState`, `thermalGibbsState`; `measurementEntropy`, `quantumMutualInfo`, `relativeEntropyOfCoherence`, and nonnegativity `quantumMutualInfo_nonneg`. |
| Section 3 (lines 183, 215) & Appendix A.2 | [`EntropicTradeoff.lean`](Papers/arxiv_2506_11741/EntropicTradeoff.lean) | Bipartite pure-state Schmidt entropy equality `vonNeumannEntropy_partialTraceLeft_ketVec`; tripartite pure-state purification identities `vonNeumannEntropy_marginalA_eq_marginalBC`, `vonNeumannEntropy_marginalAB_eq_marginalC`, `vonNeumannEntropy_marginalAC_eq_marginalB`; pure-state mutual information identity `quantumMutualInfo_marginalAB_add_marginalAC_ketVec` (`I(A:B) + I(A:C) = 2 S(ρ_A)`) and inequality `quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le`; canonical purification and Araki–Lieb inequality `abs_vonNeumannEntropy_partialTraceRight_sub_partialTraceLeft_le`. |
| Section 2 (Eqs. (1)–(2)) & Appendix A.1.3 | [`TeleportationCloning.lean`](Papers/arxiv_2506_11741/TeleportationCloning.lean) | Maximally entangled state `maxEntangledState`, `singletOverlap`, `maxSingletFraction` (attained on `Matrix.unitaryGroup d ℂ`), Horodecki teleportation fidelity `teleFidelity`, advantage `q1TeleAdvantage` (with qubit identity `3 * teleFidelity ρ - 2`), Haar pure-state second moment `haarPureStateAverage`, optimal `1 → 2` universal symmetric cloning fidelity `universalCloningFidelity` (`5/6` for qubits), asymptotic cloning advantage `asymptoticCloningAdvantage`, correlation-assisted `q2CloneAdvantage`, and convexity/continuity on density matrices. |
| Section 2 (Eq. (3)) & Appendix A.1.3 | [`FisherCoherence.lean`](Papers/arxiv_2506_11741/FisherCoherence.lean) | Spectral quantum Fisher information `quantumFisherInfo`, symmetric logarithmic derivative `sldOperator` and variational characterization (`sld_variational_le`, `sld_variational_eq`), pure-state reduction `quantumFisherInfo_pure` (`4 Var_ψ(H)`), maximal Fisher information `maxQuantumFisherInfo` (`(λ_max - λ_min)²`), and normalized coherence coordinate `q3Coherence` with convexity, continuity, and unitary covariance. |
| Section 3 (Theorem 1, Eq. (5)) | [`Tradeoff.lean`](Papers/arxiv_2506_11741/Tradeoff.lean) | Two-qubit spin-flip concurrence bounds (`q1TeleAdvantage_sq_le_re_trace_mul_spinFlip`, `q2CloneAdvantage_sq_le_re_trace_mul_spinFlip`), three-qubit pure-state Coffman–Kundu–Wootters / determinant identity (`re_trace_mul_spinFlip_add_eq_four_mul_re_det`), pure-state and mixed-state strong inequality `qirc_strong_inequality` (`q₁² + q₂² + q₃ ≤ 1`), and `Fin 2` QIRC bound `qirc_inequality` (`q₁² + q₂² + q₃² ≤ 1`). |
| Section 3 (Fig. 1) & Section 4 (Corollaries 1, 2) | [`Geometry.lean`](Papers/arxiv_2506_11741/Geometry.lean) | Resource map `resourceProfile`, squared norm `resourceNorm`, feasible image `achievableResourceSet`, bounding octant-ball `qircBoundingRegion` (`achievableResourceSet_subset_qircBoundingRegion`), compactness `isCompact_achievableResourceSet`, functional convexity `convexOn_resourceNorm`, bounding-set convexity `convex_qircBoundingRegion`, corner tightness (`qirc_tight_tele`, `qirc_tight_clone`, `qirc_tight_werner_clone`, `qirc_tight_coherence`), three-qubit linear monogamy `q1TeleAdvantage_add_q2CloneAdvantage_le_one` (`Fin 2`), and exact three-qubit boundary characterization `resourceNorm_eq_one_iff_axis_corner` (resolving the boundary question posed in Section 4). |
| Section 4 (Corollary 3) | [`Channels.lean`](Papers/arxiv_2506_11741/Channels.lean) | Kraus representation and Hilbert–Schmidt adjoint `superopAdjoint` for `Matrix.IsCPTP`, Kadison–Schwarz operator inequality `kadison_schwarz_of_isCPTP`, generator covariance `IsGeneratorCovariant`, Petz–Braunstein–Caves Fisher information monotonicity `quantumFisherInfo_apply_le_of_isCPTP` and `q3Coherence_apply_le_of_isCPTP`, local channel lifting `localSuperopA`, and contraction `resourceNorm_localSuperopA_mixedUnitary_le` (plus strict noisy contraction `exists_mixedUnitarySuperop_strict_resourceNorm_contraction`). |
| Section 3 & Section 5 (Theorem 2, Principle 1) | [`Dynamics.lean`](Papers/arxiv_2506_11741/Dynamics.lean) | Basis-independent two-qubit bound `resourceNorm_le_one_of_card_two` (`Fintype.card d = 2`), global `coherenceSymmetryGroup`, local `localSymmetryGroup`, subsystem swap `swapBCUnitary` (`resourceProfile_conj_swapBCUnitary`, `resourceNorm_conj_swapBCUnitary`), QIRI conservation `qiri_invariance` and time-derivative vanishing `deriv_qiri_invariance`, and the unified `QuantumResourceComplementarity` predicate (`quantumResourceComplementarity_of_isHermitian`, `quantumResourceComplementarity_fin2_saturation`). |
| Discrepancies 1, 2, 3, and 7 (`## Formalization Notes`) | [`Errata.lean`](Papers/arxiv_2506_11741/Errata.lean) | Literal single-subsystem Haar cloning functional `haarCloneFidelity = 1/d`; `Fin 4` counterexamples to `q₁² + q₂² + q₃² ≤ 1` (`erratum_thm1_fin4_exceeds_one` with `10/9 > 1` and simple-spectrum `erratum_thm1_fin4_simple_spectrum_exceeds_one`); non-convexity and non-affinity of `achievableResourceSet` / `resourceProfile`; and qubit counterexamples to the heuristic entropy inequalities of Appendix A.2. |
| Discrepancies 4, 5, and 6 (`## Formalization Notes`) | [`ErrataDynamics.lean`](Papers/arxiv_2506_11741/ErrataDynamics.lean) | Local CPTP coherence creation (`erratum_cor3_reset_creates_coherence`) and covariant amplitude-damping activation of hidden teleportation advantage (`erratum_cor3_amplitudeDamping_activates_q1`); entangling `BC`-CNOT unitary and smooth trajectory in `coherenceSymmetryGroup` violating QIRI (`erratum_thm2_cnotBC_breaks_qiri`, `erratum_thm2_smooth_trajectory_deriv_ne_zero`) plus non-unitarity of `Tr_{BC}(I)` (`erratum_thm2_partialTrace_unitary_not_unitary`); and equality-case counterexamples to Principle 1, Item 3 (`erratum_p1_dephasing_preserves_norm_not_unitary`, `erratum_p1_nonunitary_preserves_positive_norm_fin3`, `erratum_p1_pauliX_preserves_all_norms_not_in_symmetryGroup`). |
