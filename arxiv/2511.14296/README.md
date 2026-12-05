# Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary Designs (`arXiv:2511.14296v1`)

Lean 4 formalization of *Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary Designs* (`arXiv:2511.14296v1`). All formalized definitions, lemmas, propositions, theorems, and corollaries live inside `namespace Papers.arxiv_2511_14296` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

## Formalization Notes

The notes below record verified statement and proof discrepancies in the compiled source of
*Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary Designs*
(`arXiv:2511.14296v1`, `{main-ce-qaoa.tex,app_ceqaoa.tex}`),
together with compiling Lean 4 counterexamples on intended-domain objects and the repaired
theorems proved under standard Lean axioms.

---

### 1. Block-XY Mixer Factor-of-Two Normalization and Sequential Gate Product (Algorithm 3, Definition 1(c), Proposition 7, Appendix A.4)

- **Source location (`arXiv:2511.14296v1`)**:
  - `main-ce-qaoa.tex:320–326` (Definition 1(c))
  - `main-ce-qaoa.tex:639–682` (Eq. (4) and Algorithm 3)
  - `main-ce-qaoa.tex:690–725` (Proposition 7)
  - `app_ceqaoa.tex:273–318` (Appendix A.4)
- **Note**:
  1. In Appendix A.4 (`app_ceqaoa.tex:275–278, 315–317`),
     $X_i X_j + Y_i Y_j = 2(\sigma_i^+ \sigma_j^- + \sigma_i^- \sigma_j^+)$, so the unnormalized
     block Hamiltonian $H_M^{(b)} = \sum_{0 \le i < j \le n-1} (X_i^{(b)} X_j^{(b)} +
     Y_i^{(b)} Y_j^{(b)})$ acts on $\mathcal{H}_1$ as $2 A(K_n)$, rather than $A(K_n)$ as
     written in Eq. (4) (`main-ce-qaoa.tex:643–644`) and Proposition 7
     (`main-ce-qaoa.tex:690–724`). Consequently,
     $H_M^{(b)}|_{\mathcal{H}_1}$ has eigenvalues $\{2(n-1), -2, \dots, -2\}$ and spectral gap
     $2n$ rather than $n$, and dividing by $n - 1$ (`main-ce-qaoa.tex:322`) gives eigenvalue $+2$
     rather than $+1$ on $|W_n\rangle$.
  2. In Algorithm 3 (`main-ce-qaoa.tex:666, 677`), the loop range is printed as
     $0 \le i < j < n - 1$ (omitting index $j = n - 1$), and applying sequential pair gates
     $\mathrm{RXX}_{bn+i, bn+j}(2\beta)\,\mathrm{RYY}_{bn+i, bn+j}(2\beta)$ across pairs $(i,j)$
     in one block does not equal $\exp(-i\beta H_M^{(b)})$ for $n \ge 3$ because overlapping XY
     pair Hamiltonians fail to commute.
- **Lean counterexamples**:
  - `XYMixer.lean`: `quditEncodingIsometry_conj_blockXYMixerOp_two_ne_adjMatrix` (on $n = 2$,
    $V^\dagger H_M^{(b)} V \ne A(K_2)$ and $H_M^{(b)} |W_2\rangle = 2 |W_2\rangle \ne |W_2\rangle$),
    `degNormalizedXYMixerOp_wState` (for $n \ge 2$, $(n - 1)^{-1} H_M^{(b)} |W_n\rangle =
    2 |W_n\rangle \ne |W_n\rangle$), `commutatorOp_xyPairOp_fin_three_ne_zero`
    ($[H_{01}, H_{12}] \ne 0$ on `QubitSpace 3`), and `sequential_xyPair_exp_fin_three_ne`
    (disproving equality of the sequential pair-gate product and $\exp(-i(\pi/4) H_M^{(b)})$ on
    $n = 3$).
- **Formalized statement**:
  - Summing over all $0 \le i < j \le n - 1$, `hoppingXYMixerOp n = (1/2) H_M^{(b)}` intertwines
    exact $A(K_n)$ (`quditEncodingIsometry_conj_hoppingXYMixerOp`,
    `qubitHamiltonianExp_hoppingXYMixerOp_oneHotSubspace`), `((2 : ℂ)⁻¹ • degNormalizedXYMixerOp n)`
    fixes `wState n` (`degNormalizedXYMixerOp_wState`), and `n⁻¹ • A(K_n)` has spectral gap $1$
    (`rescaled_completeGraph_spectral_gap`).

---

### 2. Rotation-Angle Factor of Two in Algorithm 1 (`main-ce-qaoa.tex:498–510`)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:498–510` (Algorithm 1),
  contrasted with `main-ce-qaoa.tex:475–483` (Remark 5).
- **Note**:
  Algorithm 1 defines $\mathrm{U}^{(k,k+1)}(\theta):=
  \exp[-i \frac{\theta}{2} (X_k X_{k+1} + Y_k Y_{k+1})]$ and passes $\theta_k =
  2 \arccos(1 / \sqrt{n - k})$. Because $X_k X_{k+1} + Y_k Y_{k+1}$ has eigenvalues $\pm 2$ on
  $\mathrm{span}\{|10\rangle, |01\rangle\}$, the generator $\frac{1}{2}(X_k X_{k+1} + Y_k Y_{k+1})$
  acts as the Pauli-$X$ swap on $\{|10\rangle, |01\rangle\}$, so
  $\mathrm{U}^{(k,k+1)}(\theta)|10\rangle = \cos(\theta)|10\rangle - i\sin(\theta)|01\rangle$
  (rotation angle $\theta$, rather than $\theta / 2$ as in the hardware primitive
  $\tilde{U}(\theta) = \mathrm{CX}_{k+1\to k}\cdot\mathrm{CRY}_{k\to k+1}(\theta)$ of Remark 5).
  Consequently, passing $\theta_k = 2 \arccos(1 / \sqrt{n - k})$ rotates by twice
  the intended angle and does not prepare $|W_n\rangle$ up to any scalar factor for $n \ge 3$.
- **Lean counterexamples**:
  - `StatePrep.lean`: `xyPairRotOp_cascade_three_ne_smul_wState`,
    `oneHotBlockPrepareLiteral_three_ne_smul_wState`, and
    `oneHotBlockPrepareLiteral_three_ne_wState` ($n = 3$).
- **Formalized statement**:
  - Passing $\phi_k = \arccos(1/\sqrt{n-k})$ prepares `phasedWState n` with uniform one-hot Born
    probabilities $1/n$ (`oneHotBlockPrepareXY_eq_phasedWState`,
    `bornProb_oneHotBlockPrepareXY_oneHotBitstring`); composing with local $S^k$ phase gates
    recovers exact `wState n` (`oneHotBlockPrepareXYPhased_eq_wState`); and the hardware
    $\mathrm{CX} \cdot \mathrm{CRY}(\theta_k)$ cascade prepares exact `wState n` directly
    (`oneHotBlockPrepareHW_eq_wState`).

---

### 3. Fixed-$[0, 2\pi]$ Averaging Window Under Arbitrary Rescaling (Proposition 8)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:737–757, 785`
  (Proposition 8).
- **Note**:
  Proposition 8 defines $P_{ij}:= \int_0^{2\pi} \frac{d\beta}{2\pi}
  |\langle e_j | e^{-i\beta H_M^{(b)}} | e_i \rangle|^2$ with $H_M^{(b)}|_{\mathcal{H}_1} =
  A(K_n)$ (`main-ce-qaoa.tex:736`) and states (line 756) that the closed form $P_{ii} =
  1 - 2/n + 2/n^2$, $P_{ij} = 2/n^2$ ($j \ne i$) is invariant under any nonzero rescaling
  $H_M^{(b)} \mapsto c H_M^{(b)}$, $c \in \mathbb{R} \setminus \{0\}$. Over the fixed interval
  $[0, 2\pi]$, the off-diagonal Fourier cross terms $\cos(c n \beta)$ under $A(K_n)$ integrate to
  zero iff $2 c n \in \mathbb{Z} \setminus \{0\}$ (so e.g. $n = 2, c = 1/4$ yields $c n = 1/2
  \notin \mathbb{Z}$ yet $2 c n = 1 \in \mathbb{Z} \setminus \{0\}$ and still satisfies the closed
  form, whereas under $H_M^{(b)}|_{\mathcal{H}_1} = 2 A(K_n)$ from Item 1 the condition is
  $4 c n \in \mathbb{Z} \setminus \{0\}$). For non-half-integer multiples such as $n = 2, c = 1/3$,
  the fixed $[0, 2\pi]$ average retains a nonzero $\sin(\cdot)$ remainder.
- **Lean counterexample**:
  - `XYMixer.lean`: `xyTransitionMatrix_two_one_third_ne` (for $n = 2, c = 1/3$,
    `xyTransitionMatrix 2 (1 / 3) 0 1 ≠ 2 / 2 ^ 2`).
- **Formalized statement**:
  - Under $A(K_n)$, the closed form holds over $[0, 2\pi]$ whenever $2 c n \in \mathbb{Z}
    \setminus \{0\}$ (`xyTransitionMatrix_eq_closed_of_two_mul_int`, including unrescaled $c = 1$
    and gap-normalized $c = 1/n$), and holds for *every* $c \ne 0$ when averaged over the rescaled
    full period $[0, 2\pi / (|c| n)]$ (`xyPeriodTransitionMatrix_eq_closed`).

---

### 4. Traceless Diagonal Condition for Exact $\mathfrak{su}(n)$ Closure (Proposition 12, Appendix A.5)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:954–966`
  (Proposition 12), `app_ceqaoa.tex:332–373` (Appendix A.5).
- **Note**:
  1. Proposition 12 states that for *any* diagonal
     excitation-preserving operator $H_Z^{(1)}$ whose restriction $D := H_Z^{(1)}|_{\mathcal{H}_1}$
     is not proportional to $I$, the generated dynamical Lie algebra $\mathrm{Lie}(i\mathcal{G})
     |_{\mathcal{H}_1}$ equals $\mathfrak{su}(n)$. However, $i D$ itself lies in
     $\mathrm{Lie}(i\mathcal{G})|_{\mathcal{H}_1}$; whenever $\mathrm{tr}(D) = \sum_{k=0}^{n-1}
     d_k \ne 0$, $\mathrm{Lie}(i\mathcal{G})|_{\mathcal{H}_1}$ contains non-traceless elements and
     equals $\mathfrak{u}(n)$ rather than $\mathfrak{su}(n)$. For example, the single-qubit term
     $Z_0$ on $n = 3$ qubits restricts to $\mathrm{diag}(-1, 1, 1) \not\propto I$ with trace $1$,
     generating $\mathfrak{u}(3)$.
  2. In Step 5 (`app_ceqaoa.tex:366`), the second spanning element is written $i(E_{k\ell} -
     E_{\ell k})$, which is Hermitian (not skew-Hermitian in $\mathfrak{su}(n)$); the
     skew-Hermitian generator is $E_{k\ell} - E_{\ell k}$.
- **Lean counterexamples**:
  - `Controllability.lean`: `pauliZOp_zero_conj_quditEncodingIsometry_three` ($n = 3$, $Z_0$
    commutes with excitation number, preserves $\mathcal{H}_1$, restricts to
    $\mathrm{diag}(-1, 1, 1)$, and generates `unitaryLieAlgebra 3 ≠ specialUnitaryLieAlgebra 3`)
    and `I_xySkewMatrix_not_mem_specialUnitaryLieAlgebra` (`Complex.I • xySkewMatrix 0 1 ∉
    specialUnitaryLieAlgebra 2`).
- **Formalized statement**:
  - Whenever $D$ is non-scalar, $\mathfrak{su}(n) \subseteq \mathrm{Lie}(i\mathcal{G})
    |_{\mathcal{H}_1}$ (`specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra`), with exact
    equality $\mathrm{Lie}(i\mathcal{G})|_{\mathcal{H}_1} = \mathfrak{su}(n)$ iff
    $\sum_k d_k = 0$ (`blockDynamicalLieAlgebra_eq_specialUnitaryLieAlgebra_iff`) and equality
    with $\mathfrak{u}(n)$ whenever $\sum_k d_k \ne 0$
    (`blockDynamicalLieAlgebra_eq_unitaryLieAlgebra_of_sum_ne_zero`).

---

### 5. Non-Resonance Condition for Fixed-Angle Case (ii) in Theorem 20 (`main-ce-qaoa.tex:1570–1580`)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:1570–1580` (Theorem 20
  Case (ii)).
- **Note**:
  Case (ii) of Theorem 20 assumes only that the block-interaction graph
  induced by $H_{\mathrm{pen}}$ is connected and that coupled block pairs (edge terms) are chosen
  i.i.d. each layer from a distribution with full support on the graph edges, without constraining
  the fixed penalty angle $\gamma$ against integer-spectrum resonance. By Definition 1(a),
  $H_{\mathrm{pen}}$ takes integer values; for instance, on
  `K := permConstraintKernel 2 obj` ($m = n = 2$, connected $K_2$ interaction graph), $H_{\mathrm{pen}}$
  takes values in $\{0, 2\}$, so at $\gamma = \pi$ (which even belongs to `coarseAngleGrid 2`),
  $\exp(-i \pi H_{\mathrm{pen}}) = I_4$. Every layer then acts strictly by product unitaries in
  $U(2)^{\otimes 2}$, and the resulting ensemble fails to be an $\varepsilon_{\mathrm{glob}}$-approximate
  unitary $2$-design on $U(4)$ at any depth $L$.
- **Lean counterexamples**:
  - `DiagonalEntangler.lean`: `encodedCostMatrix_permConstraintKernel_two_pi` and
    `not_isApproxUnitaryDesign_of_resonant_permConstraintKernel_two` (for all $L \in \mathbb{N}$
    and all $\varepsilon_{\mathrm{glob}} < 3/5$).
- **Formalized statement**:
  - `GlobalTwoDesign.lean`: `momentOperatorGap_pos_ceqaoaCaseII`,
    `isApproxUnitaryDesign_ceqaoaCaseIILayerMeasure`, and `exists_depth_isApproxUnitaryDesign_case_ii`
    explicitly require each edge $(b, b')$ of `blockInteractionGraph pen` to carry a localized
    edge term `penEdge e` in the support of $\mu_{\mathrm{edge}}$ whose two-qudit diagonal gate
    at angle $\gamma$ has `1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ)` (i.e.,
    is non-resonant and genuinely entangling at $\gamma$), demonstrated on `permConstraintKernel` at
    $\gamma = 1$ in `permConstraintKernel_caseII_isApproxUnitaryDesign_witness`.

---

### 6. Pairwise/Two-Body Structure in Theorem 20 Case (i) (`main-ce-qaoa.tex:1570–1605`)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:1570–1592` (Theorem 20
  Case (i)).
- **Note**:
  Case (i) of Theorem 20 assumes only that the block-interaction graph
  induced by $H_{\mathrm{pen}}$ is connected and that $\gamma_\ell$ are i.i.d. from a continuous
  density, without assuming pairwise/two-body penalty structure (or restricting $H_{\mathrm{pen}}$
  to squared affine constraints as in Definition 1(a)). On $m = 3$
  qubit blocks ($n = 2$), the $3$-body parity penalty $H_{\mathrm{pen}}(z) = (z_0 + z_1 + z_2)
  \bmod 2$ (`parityPen32`) has complete (hence connected) block-interaction graph `⊤`, yet
  satisfies $H_{\mathrm{pen}}(u) + H_{\mathrm{pen}}(v) = 1$ whenever $u_b \ne v_b$ for all
  $b \in \{0, 1, 2\}$. Consequently, the nonzero traceless witness `parityWitness32` in
  $\ker(\Phi_{\mathrm{Haar}}^{(2)})$ commutes with both `blockProductUnitary R` and
  `encodedCostMatrix parityPen32 γ` for *every* $\gamma \in \mathbb{R}$, so the moment-operator gap
  vanishes (`Δ₂ = 0`) for every continuous or discrete $\mu_\gamma$ and every product of local
  laws $\nu$, preventing approximate $2$-design formation at all depths.
- **Lean counterexamples**:
  - `GlobalTwoDesignCounterexamples.lean`: `blockInteractionGraph_parityPen32_eq_top`,
    `connected_blockInteractionGraph_parityPen32`, `not_isPairwisePenalty_parityPen32`,
    `momentOperatorGap_ceqaoaCaseILayerMeasure_parityPen32_eq_zero`, and
    `not_isApproxUnitaryDesign_ceqaoaCaseILayerMeasure_parityPen32` (for all $L \in \mathbb{N}$
    and all $\varepsilon < 1$).
- **Formalized statement**:
  - Restrict Case (i) to pairwise penalties `IsPairwisePenalty pen` (`DiagonalEntangler.lean`),
    which holds automatically for all Definition 1(a) weighted sums of
    squared affine block constraints plus linear terms
    (`isPairwisePenalty_sum_sq_affine_add_linear` and `isPairwisePenalty_permConstraintKernel`).
    Under `IsPairwisePenalty pen`, `GlobalTwoDesign.lean` proves $\Delta_2 > 0$ and finite-depth
    global $2$-design convergence (`momentOperatorGap_pos_ceqaoaCaseI`,
    `isApproxUnitaryDesign_ceqaoaCaseILayerMeasure`, `exists_depth_isApproxUnitaryDesign_case_i`).

---

### 7. Uniform Polynomial Mixing Under Unbounded-Scale Continuous Densities and Unbounded Edge Weights (Proposition 18, Theorem 20)

- **Source location (`arXiv:2511.14296v1`)**: `main-ce-qaoa.tex:1515–1519` (Proposition 18)
  and `main-ce-qaoa.tex:1570–1580` (Theorem 20).
- **Note**:
  1. Both Proposition 18 (claiming $L = \mathrm{poly}(n)\cdot
     \mathrm{polylog}(1/\varepsilon)$) and Theorem 20 Case (i) (claiming
     $L = \mathrm{poly}(m, n, \log(1/\varepsilon_{\mathrm{glob}}))$) require only "bounded
     continuous densities" for the random pulse or penalty angles without any density-width or
     scale lower bound preventing concentration around $0$. Taking the continuous compactly
     supported triangular ("tent") probability density $\rho_\delta$ on $[0, \delta]$ (which is
     continuous and bounded by $2/\delta$) collapses the moment-operator gap to $\Delta_2 =
     O(\delta)$ independently of $m, n$, falsifying any uniform $\mathrm{poly}(n)$ or
     $\mathrm{poly}(m, n)$ depth bound across arbitrary bounded continuous densities.
  2. Theorem 20 Case (ii) requires only "full support on the edges of the
     graph" without a positive lower bound on the edge probabilities. On $m = 3, n = 2$, placing
     probability $1 - \delta$ on $(0, 1)$ and $\delta / 2$ each on $(0, 2)$ and $(1, 2)$ gives full
     support on $K_3$ with strictly positive spectral gap $\Delta_2 > 0$, yet collapses
     $\Delta_2 \le 4\delta$ and prevents $\varepsilon$-approximate $2$-design formation whenever
     $2\varepsilon + 4 L \delta < 1$.
- **Lean counterexamples**:
  - `BlockTwoDesign.lean`: `momentOperatorGap_pauliZ_tent_le` ($\Delta_2 \le 8\delta$),
    `not_isApproxUnitaryDesign_pauliZ_tent`, `momentOperatorGap_blockRandomPulse_tent_le`, and
    `not_isApproxUnitaryDesign_blockRandomPulse_tent`.
  - `GlobalTwoDesignCounterexamples.lean`: `momentOperatorGap_ceqaoaCaseI_tent_le`
    ($\Delta_2 \le 8 M \delta$), `not_isApproxUnitaryDesign_ceqaoaCaseI_tent`, and
    `not_isApproxUnitaryDesign_threeBlockEdge_bottleneck` ($0 < \Delta_2 \le 4\delta$ and
    $2\varepsilon + 4 L \delta < 1 \implies \neg \text{2-design}$).
- **Formalized statement**:
  - Formalize qualitative fixed-$(m, n)$ convergence for both Proposition 18
    (`isApproxUnitaryDesign_blockRandomPulseMeasure`, `isApproxUnitaryDesign_pauliZ_withDensity`
    in `BlockTwoDesign.lean`) and Theorem 20
    (`momentOperatorGap_pos_ceqaoaCaseI/II`, `isApproxUnitaryDesign_ceqaoaCaseILayerMeasure/II`,
    `exists_depth_isApproxUnitaryDesign_case_i/ii` in `GlobalTwoDesign.lean`), establishing
    strictly positive gap $\Delta_2 > 0$ and exponential convergence in depth
    $\lceil \Delta_2^{-1} \log(\cdot) \rceil$ without uniform $\mathrm{poly}(n)$ or
    $\mathrm{poly}(m, n)$ gap lower bounds.

## Source & Attribution

- **Title**: *Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary Designs*
- **Author(s)**: Chinonso Onah, Roman Firt, Kristel Michielsen
- **Copyright**: Copyright © 2025 Chinonso Onah, Roman Firt, Kristel Michielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14296 (`arXiv:2511.14296v1`); arXiv cs.ET (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2511.14296v1` (`main-ce-qaoa.tex` and `app_ceqaoa.tex`).
- **Mathematical scope notes**:
  1. For **Proposition 18** (`BlockTwoDesign.lean`) and **Theorem 20** (`GlobalTwoDesign.lean`), the formalization proves a strictly positive moment-operator spectral gap $\Delta_2 > 0$ (`momentOperatorGap_pos_blockRandomPulseMeasure`, `momentOperatorGap_pos_ceqaoaCaseI`, `momentOperatorGap_pos_ceqaoaCaseII`) and qualitative finite-depth convergence $\lceil \Delta_2^{-1} \log(n / \varepsilon) \rceil$ / $2 \lceil \Delta_2^{-1} \log(2 n^m / \varepsilon_{\mathrm{glob}}) \rceil$ (`isApproxUnitaryDesign_blockRandomPulseMeasure`, `isApproxUnitaryDesign_pauliZ_withDensity`, `isApproxUnitaryDesign_ceqaoaCaseILayerMeasure`, `isApproxUnitaryDesign_ceqaoaCaseIILayerMeasure`, `exists_depth_isApproxUnitaryDesign_case_i`, `exists_depth_isApproxUnitaryDesign_case_ii`). Quantitative lower bounds $\Delta_2 = \Omega(1 / \mathrm{poly}(n))$ and $\Delta_2 = \Omega(1 / \mathrm{poly}(m, n))$ do not hold uniformly across arbitrary bounded continuous densities or non-uniform edge weights without width/weight lower bounds (counterexamples in `BlockTwoDesign.lean` and `GlobalTwoDesignCounterexamples.lean`) and are outside the scope of this formalization. Theorem 20 Case (i) additionally incorporates the repaired pairwise penalty condition `IsPairwisePenalty pen` (proved automatically for squared affine constraints in `isPairwisePenalty_sum_sq_affine_add_linear`) and Case (ii) incorporates the non-resonance edge condition (`## Formalization Notes` Items 5–7).
  2. **Theorem 25** (`phqc_sample_complexity` in `OneDesignSolver.lean`) formalizes the probabilistic sample-complexity and global-optimality guarantee of the PHQC protocol (Algorithm 4); the classical $O(S n^2)$ RAM runtime complexity model is outside scope.
  3. The hardware-numerics subsection, empirical Qiskit `Aer` matrix-product-state simulations in the Discussion section, and the empirical tables and figures are empirical simulator benchmarks and are out of scope; the analytical shot-advantage ratio (Section 4.3) and analytical TSP benchmarks (`3`-city and anchored `4`-city instances) are formalized in full.
  4. Seven verified statement discrepancies in `arXiv:2511.14296v1` (with compiling counterexample proofs on intended-domain objects and amended theorem statements) are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Appendix | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. 2.1 (Definition 1, Definition 2), Sec. 2.3 (Definition 9), App. A (block encoding and permutation symmetries; Proposition 26) | [Kernel.lean](Papers/arxiv_2511_14296/Kernel.lean) | `CEQAOAKernel`, `oneHotSubspace`, `encodedOneHotSubspace`, `quditEncodingIsometry`, `blockEncodingIsometry`, `dickeState`, `ceQaoaInitState`, `encodedCEQAOAMatrix`, `permConstraintKernel`, `IsBinaryPermMatrix.matrixRowColPerm` |
| Sec. 2.2 (Remark 5, Algorithm 1, Algorithm 2, Proposition 6) | [StatePrep.lean](Papers/arxiv_2511_14296/StatePrep.lean) | `xyPairRotOp`, `hwPairRotOp`, `oneHotBlockPrepareXYPhased_eq_wState`, `oneHotBlockPrepareHW_eq_wState`, `oneHotMultiBlockPrepare_eq_ceQaoaInitState`, `wState_not_isStabilizerState`, `ceQaoaInitState_not_isCliffordPreparable` |
| Sec. 2.2 (Theorem 4), Sec. 2.4 (Corollary 11), App. B.3 | [EncoderOptimality.lean](Papers/arxiv_2511_14296/EncoderOptimality.lean) | `exists_linearCircuit_prepares_wState_and_min_twoQubitGates`, `multiBlockPrepLayeredCircuit_fixed_depth`, `multiBlockXYMixerLayeredCircuit_fixed_depth` |
| Sec. 2.3 (Algorithm 3, Proposition 7, Proposition 8, Proposition 10), App. A.4 | [XYMixer.lean](Papers/arxiv_2511_14296/XYMixer.lean) | `hoppingXYMixerOp_quditEncodingIsometry`, `qubitHamiltonianExp_hoppingXYMixerOp_oneHotSubspace`, `completeGraph_spectral_gap`, `rescaled_completeGraph_spectral_gap`, `xyPeriodTransitionMatrix_eq_closed`, `xyClosedTransitionMatrix_mem_doublyStochastic`, `tendsto_xyClosedTransitionMatrix_pow_apply` |
| Sec. 2.4 (Proposition 12 Steps 1–5), App. A.5 | [Controllability.lean](Papers/arxiv_2511_14296/Controllability.lean) | `specialUnitaryLieAlgebra_le_blockDynamicalLieAlgebra`, `blockDynamicalLieAlgebra_eq_specialUnitaryLieAlgebra_iff`, `blockDynamicalLieAlgebra_eq_unitaryLieAlgebra_of_sum_ne_zero` |
| Sec. 2.4 (Proposition 12 Step 6), App. A.5 | [Synthesis.lean](Papers/arxiv_2511_14296/Synthesis.lean) | `exists_exact_pulse_specialUnitary`, `exists_approx_pulse_specialUnitary`, `exists_exact_qubitPulse_specialUnitary_oneHotSubspace`, `exists_approx_qubitPulse_specialUnitary_oneHotSubspace` |
| Sec. 3.1 (Theorem 13, Lemma 14, Lemma 15, Corollary 16, Corollary 17), Sec. 3.3–3.4 (Proposition 22, Proposition 23, Lemma 24, Theorem 25, Algorithm 4), Sec. 4.3 (shot-advantage ratio) | [OneDesignSolver.lean](Papers/arxiv_2511_14296/OneDesignSolver.lean) | `exists_le_re_trace_mul_of_isDensityMatrix`, `blockwisePermMatrix_twirl_diagonal_eq_haarTwirl`, `exists_le_twirledCEQAOAOverlap`, `forall_coarseAngleGrid_exists_le_twirledCEQAOAOverlap`, `nativeCEQAOA_shot_bound_of_inv_pow_le`, `modelA_uniform_and_twirled_baseline`, `modelB_raw_bitstring_expected_queries`, `chernoff_shot_bound`, `phqcChecker`, `phqc_sample_complexity`, `block_locking_shot_advantage_ratio` |
| Appendix (moment-operator gap framework) | [MomentGap.lean](Papers/arxiv_2511_14296/MomentGap.lean) | `iteratedCircuitMeasure`, `momentOperatorGap`, `momentOperatorGap_pos_of_strict_contraction`, `isApproxUnitaryDesign_iteratedCircuitMeasure_of_log_depth`, `isApproxUnitaryDesign_iteratedCircuitMeasure_of_two_step_gap` |
| Sec. 3.2 (Proposition 19, diagonal additivity and Case (ii) layer construction) | [DiagonalEntangler.lean](Papers/arxiv_2511_14296/DiagonalEntangler.lean) | `operatorSchmidtRank_twoQuditDiagGate`, `one_lt_operatorSchmidtRank_twoQuditDiagGate_iff`, `forall_exists_piKronecker_encodedCostMatrix_iff_additive`, `isPairwisePenalty_sum_sq_affine_add_linear`, `blockInteractionGraph`, `blockSwapBasis`, `ceqaoaCaseILayerMeasure`, `ceqaoaCaseIILayerMeasure` |
| Sec. 3.2 (Theorem 20 step 1) | [BlockProductTwirl.lean](Papers/arxiv_2511_14296/BlockProductTwirl.lean) | `norm_measureTensorTwirl_productBlockMeasure_sub_le`, `frobeniusNorm_sq_eq_haarProductBlockMeasure_add_sub`, `twoCopyAd`, `twoCopyAd_diag` |
| Sec. 3.2 (Proposition 18) | [BlockTwoDesign.lean](Papers/arxiv_2511_14296/BlockTwoDesign.lean) | `isApproxUnitaryDesign_blockRandomPulseMeasure`, `isApproxUnitaryDesign_pauliZ_withDensity`, `momentOperatorGap_pauliZ_tent_le`, `not_isApproxUnitaryDesign_pauliZ_tent` |
| Sec. 3.2 (Theorem 20) | [GlobalTwoDesign.lean](Papers/arxiv_2511_14296/GlobalTwoDesign.lean) | `momentOperatorGap_pos_ceqaoaCaseI`, `isApproxUnitaryDesign_ceqaoaCaseILayerMeasure`, `exists_depth_isApproxUnitaryDesign_case_i`, `momentOperatorGap_pos_ceqaoaCaseII`, `isApproxUnitaryDesign_ceqaoaCaseIILayerMeasure`, `exists_depth_isApproxUnitaryDesign_case_ii`, `permConstraintKernel_caseI_isApproxUnitaryDesign_witness`, `permConstraintKernel_caseII_isApproxUnitaryDesign_witness` |
| Sec. 3.2 (Theorem 20 counterexamples) | [GlobalTwoDesignCounterexamples.lean](Papers/arxiv_2511_14296/GlobalTwoDesignCounterexamples.lean) | `parityPen32`, `momentOperatorGap_ceqaoaCaseILayerMeasure_parityPen32_eq_zero`, `not_isApproxUnitaryDesign_ceqaoaCaseILayerMeasure_parityPen32`, `momentOperatorGap_ceqaoaCaseI_tent_le`, `not_isApproxUnitaryDesign_ceqaoaCaseI_tent`, `not_isApproxUnitaryDesign_threeBlockEdge_bottleneck` |
| Sec. 4.1 (TSP encoding) | [TSPApplication.lean](Papers/arxiv_2511_14296/TSPApplication.lean) | `tspKernel`, `card_tspKernel_feasibleSet`, `anchoredFeasibleSet`, `anchoredTspKernel`, `isFeasibleOptimum_anchoredTspKernel_iff`, `threeCityDist_optimal_tour`, `fourCity_anchored_optimal_tour`, `tsp_end_to_end_ce_qaoa_guarantee` |
| Sec. 3.2 (Corollary 21, rank-$S$ feasible-projector overlap bound), Appendix (single-target and rank-$S$ second-moment derivations) | [EncodedAnticoncentration.lean](Papers/arxiv_2511_14296/EncodedAnticoncentration.lean) | `encoded_pz_anticoncentration_of_approxTwoDesign`, `encoded_pz_constant_lower_of_approxTwoDesign`, `encoded_pz_anticoncentration_case_i`, `encoded_pz_anticoncentration_case_ii`, `feasibleProjector`, `feasibleProjector_secondMoment_of_twoDesign`, `feasibleProjector_pz_of_approxTwoDesign`, `anchoredTsp_fourCity_caseI_pz_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2511_14296
lake exe axioms --module Papers.arxiv_2511_14296
```
