# Tikhonov Regularized Exterior Penalty Methods for Hierarchical Variational Inequalities

Lean 4 (`v4.36.0`) formalization of:

> **Meggie Marschner** and **Mathias Staudigl**,
> *Tikhonov regularized exterior penalty methods for hierarchical variational inequalities*,
> `arXiv:2508.20872v1` (2025), https://arxiv.org/abs/2508.20872.

## Formalization Notes

The notes below record statement discrepancies, missing hypotheses, and algebraic typos identified while formalizing Meggie Marschner and Mathias Staudigl, *"Tikhonov regularized exterior penalty methods for hierarchical variational inequalities"* (`arXiv:2508.20872v1`, compiled manuscript `root.tex`). Every substantive discrepancy is accompanied by a compiling Lean 4 counterexample in [`ExamplesAndErrata.lean`](Papers/arxiv_2508_20872/ExamplesAndErrata.lean) and an amended theorem in the corresponding formalization module.

---

### 1. Normal-Cone Variational Inequality Lemma (Lemma 2, Section 2)

- **Source location**: `root.tex` (`arXiv:2508.20872v1`), Section 2, Lemma 2 (lines 233–239).
- **Note**: Lemma 2 states that if $\mathbb{G} : \mathcal{H} \to \mathcal{H}$ is monotone, $\mathcal{K} \subseteq \mathcal{H}$ is convex, $u^* \in \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$, and $v \in \mathcal{K}$ satisfies $\langle \mathbb{G}(v), u^* - v \rangle \ge 0$, then $v \in \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$. Without paramonotonicity of $\mathbb{G}$ (namely, $\langle \mathbb{G}(u) - \mathbb{G}(v), u - v \rangle = 0 \implies \mathbb{G}(u) = \mathbb{G}(v)$), this implication does not hold for general monotone Lipschitz operators.
- **Counterexample (`erratum_lem_solution_counterexample`)**: Take $\mathcal{H} = \mathbb{R}^2$, $\mathcal{K} = \overline{B}(0, 1)$ (nonempty compact convex), and $\mathbb{G}(x_1, x_2) = (-x_2, x_1)$ (monotone and $1$-Lipschitz, skew-symmetric). Then $u^* = (0, 0) \in \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$ and $v = (1, 0) \in \mathcal{K}$ satisfies $\langle \mathbb{G}(v), u^* - v \rangle = \langle (0, 1), (-1, 0) \rangle = 0 \ge 0$, yet $v \notin \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$ since $(0, -1) \in \mathcal{K}$ gives $\langle \mathbb{G}(v), (0, -1) - v \rangle = \langle (0, 1), (-1, -1) \rangle = -1 < 0$.
- **Amended declaration**: `Papers.arxiv_2508_20872.mem_zeroSet_add_convexNormalCone_of_isParamonotone` in [`Preliminaries.lean`](Papers/arxiv_2508_20872/Preliminaries.lean), which adds `MonotoneOperator.IsParamonotone (MonotoneOperator.ofFun G)`.

---

### 2. Squared-Norm Identity (Lemma 3, Section 2)

- **Source location**: `root.tex` (`arXiv:2508.20872v1`), Section 2, Lemma 3 (lines 242–247).
- **Note**: The displayed identity reads
  $$\|u + \xi v\|^2 = (1 + \xi)\|u\|^2 + \xi(1 + \xi)\|v\|^2 - \xi\|u - v\|,$$
  omitting the exponent $2$ on $\|u - v\|$ in the final term $-\xi\|u - v\|^2$.
- **Counterexample (`erratum_lem1_counterexample`)**: On $\mathcal{H} = \mathbb{R}$ with $u = 2, v = 0, \xi = 1$, $\|u + \xi v\|^2 = 4$ whereas $(1 + \xi)\|u\|^2 + \xi(1 + \xi)\|v\|^2 - \xi\|u - v\| = 8 - 2 = 6 \ne 4$.
- **Amended declaration**: `Papers.arxiv_2508_20872.norm_add_smul_sq` in [`Preliminaries.lean`](Papers/arxiv_2508_20872/Preliminaries.lean), establishing
  $$\|u + \xi \cdot v\|^2 = (1 + \xi)\|u\|^2 + \xi(1 + \xi)\|v\|^2 - \xi\|u - v\|^2.$$

---

### 3. Outer-Loop Stopping Error Bound (Equation (10), Section 3.3)

- **Source location**: `root.tex` (`arXiv:2508.20872v1`), Section 3.3, Equation (10) (lines 415–428; also line 416 writes $w^{t+1} = v^{K_t}_t$ whereas Algorithm 1 line (4) at line 442 defines $w^{t+1} = v^{K_{\alpha,\beta_t}(\varepsilon_t, w^t) + 1}$).
- **Note**: In lines 418–422, the intermediate inequality correctly derives
  $$\|z^k - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \frac{1 + \gamma_t L_{\alpha,\beta_t}}{\alpha \theta_k \gamma_t}\left(\|v^{k+1} - z^k\| + \theta_k \|\delta_k\|\right),$$
  but in lines 425–428 the denominator factor $\gamma_t$ is dropped, and the resulting $z^{K_t}$-estimate is written directly for $\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\|$ without adding $\|w^{t+1} - z^{K_t}\| = \|v^{K_t + 1} - z^{K_t}\| \le \varepsilon_t$. Both omissions make the displayed bound
  $$\frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}{\alpha \underline{\theta}} \varepsilon_t$$
  smaller than the true error even when $\gamma_t < 1$ and $\delta_k = 0$.
- **Counterexample (`erratum_eq_finalouter_counterexample`)**: On $\mathcal{H} = \mathbb{R}$ with $A = \mathrm{N}_{[-1, 1]}$, $F \equiv 1$, $G \equiv 0$, $\alpha = 1$, $\beta_t = 1$, $\gamma_t = \frac{1}{4}$, $\theta \equiv 1$, $\tau \equiv 0$, $\delta \equiv 0$, $w^t = 0$, and $\varepsilon_t = \frac{1}{4}$, all standing assumptions hold, $\bar{u}_{1, 1}(0) = -1$, and $K_t = 1$. Both $\|w^{t+1} - \bar{u}_{1, 1}(0)\| = \frac{3}{4}$ and $\|z^{K_t} - \bar{u}_{1, 1}(0)\| = 1$ exceed the formula $\frac{5}{16}$ in Equation (10).
- **Amended declarations**: `Papers.arxiv_2508_20872.norm_ikmZ_stopping_le`, `Papers.arxiv_2508_20872.norm_ikmV_succ_stopping_le`, and `Papers.arxiv_2508_20872.norm_ikmOuterW_succ_sub_auxSol_le` in [`Algorithm.lean`](Papers/arxiv_2508_20872/Algorithm.lean), proving
  $$\|z^{K_t} - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}{\alpha \underline{\theta} \gamma_t} \varepsilon_t,$$
  $$\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \left(1 + \frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}{\alpha \underline{\theta} \gamma_t}\right) \varepsilon_t.$$

---

### 4. Inner-Loop Convergence Hypotheses (Assumption 3 and Theorem 8, Sections 3.1 & 4.1)

- **Source location**: `root.tex` (`arXiv:2508.20872v1`), Assumption 3 (lines 390–392) and Theorem 8 (lines 463–465 and proof line 549).
- **Note**:
  1. *Degenerate lower relaxation bound ($\underline{\theta} = 0$)*: Assumption 3 states $\theta_k \in [0, 1]$ with $\bar{\theta} \ge \theta_k \ge \underline{\theta}$ without requiring $\underline{\theta} > 0$. If $\theta_k \to 0$ fast enough that $\sum_k \theta_k < \infty$, the inner iterates can stall strictly away from $\bar{u}_{\alpha,\beta}(w)$ while satisfying Assumptions 3 and 4.
  2. *Missing uniform contraction condition $2q_k^2 \le \bar{q} < 1$ (and $\bar{\tau} < 1$)*: Line 549 of the proof invokes Lemma 5 using $Q_k = 1 - \theta_k + 2\theta_k q_k^2 < 1$ uniformly away from $1$. Because $q_k^2 = 1 - \gamma_k(2\alpha - \gamma_k L_{\alpha,\beta}^2) \ge 1 - \alpha^2 / L_{\alpha,\beta}^2$, whenever $L_{\alpha,\beta} \ge \sqrt{2}\alpha$ we have $2q_k^2 \ge 1$ and therefore $Q_k \ge 1$ for every step size $\gamma_k \in \mathbb{R}$ and every $\theta_k > 0$. Similarly, passing from $\sum_k [V_k]_+ < \infty$ to $\sum_k \|v^k - \bar{u}\|^2 < \infty$ via Lemma 5 requires $\bar{\tau} < 1$.
- **Counterexamples**:
  - `erratum_th_MainInexact_degenerate_theta_counterexample`: On $\mathcal{H} = \mathbb{R}$ with $A = \mathrm{N}_{[-2, 2]}$ ($\mathrm{dom}(A) = [-2, 2]$ bounded, $\mathcal{S}_0 = [-2, 2] \ne \emptyset$), $F = 0, G = 0, \alpha = 1, \beta = 0, w = 0, \gamma_k \equiv 1, \tau_k \equiv 0, \theta_k = \frac{1}{(k + 2)^2}, \delta_k \equiv 0$, and $v^0 = v^1 = 1$, all standing assumptions and hypotheses of Theorem 8 hold, yet $\bar{u} = 0$ and $v^k \ge \frac{1}{2}$ for all $k$, so $\sum_{k=0}^\infty \|v^k - \bar{u}\|^2 = \infty$ and $v^k \not\to \bar{u}$.
  - `erratum_ikmQ_ge_one_counterexample`: For $\alpha = 1, L_F = 1, L_G = 0, \beta = 0$ (so $L_{\alpha,\beta} = 2 \ge \sqrt{2}\alpha$), $1 \le 1 - \theta_k + 2\theta_k q(\alpha, L_{\alpha,\beta}, \gamma)^2$ for every $\gamma \in \mathbb{R}$ and $\theta_k > 0$.
- **Amended declarations**: `Papers.arxiv_2508_20872.tendsto_ikmV_and_ikmZ_of_inexact` and `Papers.arxiv_2508_20872.tendsto_ikmV_and_ikmZ_of_exact` in [`InnerConvergence.lean`](Papers/arxiv_2508_20872/InnerConvergence.lean), which assume $0 < \underline{\theta}$, $\bar{\tau} < 1$, and a uniform contraction bound $2q_k^2 \le \bar{q} < 1$.

---

### 5. Outer-Loop Slow Control and Infinite-Dimensional Weak-Limit Step (Assumption 2 and Theorem 9, Sections 3.1 & 4.2)

- **Source location**: `root.tex` (`arXiv:2508.20872v1`), Assumption 2 (lines 387–389) and Theorem 9 (lines 653–655, proof lines 776, 785–802, 847–866).
- **Note**:
  1. *Missing $\lim_{t \to \infty} \beta_t = 0$ in Assumption 2*: Assumption 2 only states $(\beta_t)_{t \in \mathbb{N}} \notin \ell^1_+(\mathbb{N})$ and $\lim_{t \to \infty} \frac{\mathtt{e}_t}{\beta_t} = 0$, whereas $\beta_t \to 0$ is required for the Tikhonov penalty to vanish and is used explicitly in lines 776 and 866 of the proof.
  2. *Additional hypotheses needed in the proof of Theorem 9*: Lines 802 and 858 apply Lemma 2, which requires paramonotonicity of $\mathbb{G}$ (Item 1 above). Moreover, in lines 785–802 (Case 1), from $w^m \rightharpoonup \tilde{w} \in \mathcal{S}_0$ and $\Pi_{\mathcal{S}_1}(w^m) \rightharpoonup \hat{w}$ together with convergence of $h_m = \frac{1}{2}\|\Pi_{\mathcal{S}_1}(w^m) - w^m\|^2 \to L_h$, the proof deduces strong convergence $\Pi_{\mathcal{S}_1}(w^m) - w^m \to \hat{w} - \tilde{w}$ and concludes $\tilde{w} \in \mathcal{S}_1$ via $\langle \mathbb{G}(\tilde{w}), \hat{w} - \tilde{w} \rangle = 0$. In an infinite-dimensional Hilbert space, convergence of $h_m \to L_h$ only establishes convergence of the real sequence of norms $\|\Pi_{\mathcal{S}_1}(w^m) - w^m\| \to \sqrt{2L_h}$ rather than $\|\Pi_{\mathcal{S}_1}(w^m) - w^m\| \to \|\hat{w} - \tilde{w}\|$, so Radon–Riesz strong convergence $\Pi_{\mathcal{S}_1}(w^m) - w^m \to \hat{w} - \tilde{w}$ does not hold in general infinite-dimensional Hilbert spaces. Furthermore, even when strong convergence holds (so $\hat{w} = \Pi_{\mathcal{S}_1}(\tilde{w}) \in \mathcal{S}_1$), when $\mathbb{G}$ is merely monotone (not paramonotone or strictly/strongly monotone), $\mathcal{S}_1$ need not be a singleton and $\langle \mathbb{G}(\tilde{w}), \hat{w} - \tilde{w} \rangle = 0$ with $\hat{w} \in \mathcal{S}_1$ does not force $\tilde{w} \in \mathcal{S}_1$: in finite dimensions under Case 1, $h_m \to 0$ is not known a priori, so paramonotonicity of $\mathbb{G}$ (via Lemma 2, in addition to strong convergence $w^m \to \tilde{w}$ and continuity of $\Pi_{\mathcal{S}_1}$) is still needed to deduce $\tilde{w} \in \mathcal{S}_1$ before concluding $h_m \to 0$; in arbitrary (possibly infinite-dimensional) Hilbert spaces, strong monotonicity of $\mathbb{G}$ directly yields $\mathcal{S}_1 = \{u^*\}$ as a singleton and forces strong convergence $w^t \to u^*$.
  3. *Minor typographical notes in `root.tex`*: Line 434 (`Algorithm 1` step (1)) initializes $t = 1$ and $v^0 = v^1 = w^1$ while the convergence analysis indexes $t \in \mathbb{N}$ from $t = 0$; line 776 writes $\beta_{t'} \langle \mathbb{G}(w^{n+1}), v - w^{n+1} \rangle$ where $t'$ is a typo for $n$; and lines 847 and 852 omit the positive constant $\alpha$ in the denominator between $\beta_\tau \Gamma_{\tau + 1} + R_\tau \mathtt{e}_\tau > \frac{\alpha}{2}\|w^{\tau+1} - w^\tau\|^2$ and $\Gamma_{\tau + 1} + \frac{R_\tau \mathtt{e}_\tau}{\beta_\tau} \ge \frac{1}{2\beta_\tau}\|w^{\tau+1} - w^\tau\|^2$.
- **Counterexample (`erratum_outer_slowcontrol_counterexample`)**: On $\mathcal{H} = \mathbb{R}^2$ with $A = \mathrm{N}_{[-1, 1]^2}$, $F(x_1, x_2) = (x_1, 0)$, $G(x_1, x_2) = (x_1 + 1, x_2)$, $\alpha = 1$, $\beta_t \equiv 1$, $\varepsilon_t \equiv 0$, $\gamma_t \equiv \frac{1}{3}$, $\theta \equiv 1$, $\tau \equiv 0$, $\delta \equiv 0$, and $w^0 = (0, 0)$, all of Standing Assumption 1 (including $1$-strong monotonicity of $G$) and the literal slow-control conditions $(\beta_t) \notin \ell^1_+(\mathbb{N})$ and $\frac{\mathtt{e}_t}{\beta_t} \to 0$ hold, yet $\mathcal{S}_1 = \{(0, 0)\}$ while $w^t = \left(-\frac{1}{2} + \frac{1}{2} \cdot 3^{-t}, 0\right) \to \left(-\frac{1}{2}, 0\right) \notin \mathcal{S}_1$.
- **Amended declarations**:
  - Finite-dimensional paramonotone regime: `Papers.arxiv_2508_20872.tendsto_outerAnchorDistSq_zero_of_finiteDimensional`, `Papers.arxiv_2508_20872.tendsto_of_approx_auxSol_of_finiteDimensional`, and `Papers.arxiv_2508_20872.tendsto_ikmOuterW_of_finiteDimensional` in [`OuterConvergence.lean`](Papers/arxiv_2508_20872/OuterConvergence.lean).
  - Infinite-dimensional strongly monotone regime: `Papers.arxiv_2508_20872.tendsto_of_approx_auxSol_of_isStronglyMonotone` and `Papers.arxiv_2508_20872.tendsto_ikmOuterW_of_isStronglyMonotone` in [`OuterConvergence.lean`](Papers/arxiv_2508_20872/OuterConvergence.lean).

## Source & Attribution

- **Title**: *Tikhonov regularized exterior penalty methods for hierarchical variational inequalities*
- **Author(s)**: Meggie Marschner, Mathias Staudigl
- **Copyright**: Copyright © 2025 Meggie Marschner, Mathias Staudigl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20872 (`arXiv:2508.20872v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2508.20872v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Formalization Scope

Let $\mathcal{H}$ be a real Hilbert space, $\mathbb{A} : \mathcal{H} \to \mathcal{P}(\mathcal{H})$ be a maximally monotone operator with bounded effective domain $\mathrm{dom}(\mathbb{A})$, and $\mathbb{F}, \mathbb{G} : \mathcal{H} \to \mathcal{H}$ be monotone and Lipschitz continuous operators with Lipschitz constants $L_F, L_G \ge 0$ such that the lower-level solution set $\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$ is nonempty. The hierarchical variational inequality problem $\mathrm{VI}(\mathbb{G}, \mathcal{S}_0)$ seeks $\bar{u} \in \mathcal{S}_0$ satisfying
$$\langle \mathbb{G}(\bar{u}), u - \bar{u} \rangle \ge 0 \qquad \forall u \in \mathcal{S}_0.$$

The `IKM` double-loop proximal-Tikhonov exterior penalty method solves, at each outer step $t$ with anchor $w^t$, proximal parameter $\alpha > 0$, and Tikhonov parameter $\beta_t > 0$, the strongly monotone auxiliary monotone inclusion $\mathrm{zer}(\mathbb{A} + \Phi_{\alpha,\beta_t}(\cdot, w^t))$ where
$$\Phi_{\alpha,\beta}(v, w) := \mathbb{F}(v) + \beta \mathbb{G}(v) + \alpha(v - w),$$
via an inner relaxed-inertial inexact forward-backward iteration $(v^k, z^k)$ terminated at the first index $K_t = \mathbb{K}_{\alpha,\beta_t}(\varepsilon_t, w^t) \ge 1$ where $\|v^{K_t + 1} - z^{K_t}\| \le \varepsilon_t$, updating $w^{t+1} = v^{K_t + 1}$.

### Verification Status & Scope

- **Axioms**: Every theorem in `Papers.arxiv_2508_20872` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms.
- **Covered sections (`arXiv:2508.20872v1`, `root.tex`)**:
  - **Section 1 (Introduction, Applications & Regularization Setup)**: Problem formulation (Problem (P), Assumption 1, Equations (1) and (3)), simple and composite Fenchel–Rockafellar bilevel optimization (Example 1, Equation (2)), and $N$-player Nash equilibrium selection (Example 2).
  - **Section 2 (Preliminaries)**: Maximal monotonicity graph characterization (Lemma 1), paramonotonicity-repaired normal-cone variational inequality lemma (Lemma 2), squared-norm algebraic identities (Lemmas 3 and 4), Alvarez–Attouch nonnegative sequence lemmas (Lemma 5), strong monotonicity and Lipschitz continuity of $\Phi_{\alpha,\beta}(\cdot, w)$ (Lemma 6), and forward-backward gradient merit bounds (Lemma 7).
  - **Section 3 (Double-Loop `IKM` Algorithm & Stopping Bounds)**: Inner-loop sequence (Equations (7) and (8)), stopping time $\mathbb{K}_{\alpha,\beta}(\varepsilon, w)$ (Equation (9)), exact contraction error bound, and inexact merit stopping error bound (Equations (6) and (10), repaired with the step-size denominator $\alpha \underline{\theta} \gamma_t$ and the $v^{K_t + 1}$ triangle-inequality term).
  - **Section 4.1 (Inner-Loop Convergence — Theorem 8)**: Lyapunov energy functional $V_k$, one-step descent $V_{k+1} \le Q_k V_k + E(\delta_k)$, square-summability $\sum_{k=0}^\infty \|v^k - \bar{u}_{\alpha,\beta}(w)\|^2 < \infty$, and strong convergence $(z^k, v^k) \to (\bar{u}_{\alpha,\beta}(w), \bar{u}_{\alpha,\beta}(w))$ under positive lower relaxation bound $\underline{\theta} > 0$, $\bar{\tau} < 1$, and uniform contraction $2 q_k^2 \le \bar{q} < 1$.
  - **Section 4.2 (Outer-Loop Convergence — Theorem 9)**: Fundamental one-step inequalities (Equations (13), (15), and (16)), boundedness of $(w^t)$, distance convergence $\mathrm{dist}(w^t, \mathcal{S}_1) \to 0$ and limit-point membership in $\mathcal{S}_1$ in finite-dimensional Hilbert spaces when $\mathbb{G}$ is paramonotone and $\beta_t \to 0$, and strong convergence $w^t \to u^* \in \mathcal{S}_1$ in arbitrary (possibly infinite-dimensional) real Hilbert spaces when $\mathbb{G}$ is strongly monotone and $\beta_t \to 0$. (As noted in `## Formalization Notes`, the infinite-dimensional weak-subsequence step in Theorem 9 without strong monotonicity of $\mathbb{G}$ deduces strong convergence of $\Pi_{\mathcal{S}_1}(w^m) - w^m \to \hat{w} - \tilde{w}$ from convergence of $h_m \to L_h$, which only yields convergence of the norm sequence $\|\Pi_{\mathcal{S}_1}(w^m) - w^m\| \to \sqrt{2L_h}$ rather than $\|\Pi_{\mathcal{S}_1}(w^m) - w^m\| \to \|\hat{w} - \tilde{w}\|$, and even under strong convergence does not yield $\tilde{w} \in \mathcal{S}_1$ without further structure such as paramonotonicity of $\mathbb{G}$ in finite dimensions or strong monotonicity of $\mathbb{G}$ in arbitrary Hilbert spaces.)
  - **Section 5 (Numerical Experiments)**: Complete analytical verification of the two-player zero-sum game on $[11, 60] \times [10, 50]$, lower-level saddle-point characterization $\mathcal{S}_0 = [11, 60] \times \{10\}$, unique hierarchical solution $\mathcal{S}_1 = \{(11, 10)\}$, polynomial slow-control schedules $\beta_t = (t + 1)^{-0.55}$ and $\varepsilon_t = \bar{\varepsilon}(t + 1)^{-2}$, and joint instantiation of inner and outer convergence. (Uncompiled `%`-commented draft blocks in `root.tex` are excluded.)

---

## Module Architecture

| Module | Source Scope | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2508_20872.Preliminaries`](Papers/arxiv_2508_20872/Preliminaries.lean) | Sections 1 & 2 | `lowerSolSet`, `upperSolSet`, `exists_vi_of_isBounded_of_isClosed_of_convex`, `nonempty_upperSolSet`, `mem_zeroSet_add_convexNormalCone_of_isParamonotone`, `norm_add_smul_sq`, `norm_add_sq_bounds`, `norm_sub_sq_bounds`, `summable_posPart_of_le_mul_add`, `tendsto_of_sub_smul_le`, `tikhonovOp`, `auxSol`, `fbMerit`, `norm_sub_auxSol_le_mul_fbMerit` |
| [`Papers.arxiv_2508_20872.Algorithm`](Papers/arxiv_2508_20872/Algorithm.lean) | Section 3 | `ikmInnerPair`, `ikmV`, `ikmZ`, `ikmStoppingTime`, `norm_ikmZ_sub_auxSol_le_of_exact`, `norm_ikmV_succ_sub_auxSol_le_of_exact`, `norm_ikmZ_sub_auxSol_le_of_inexact`, `norm_ikmV_succ_sub_auxSol_le_of_inexact`, `ikmOuterW`, `norm_ikmOuterW_succ_sub_auxSol_le` |
| [`Papers.arxiv_2508_20872.InnerConvergence`](Papers/arxiv_2508_20872/InnerConvergence.lean) | Section 4.1 | `ikmQ`, `ikmPerturbEnergy`, `ikmLambda`, `ikmParamIneq`, `ikmLyapunov`, `ikmLyapunov_succ_le`, `summable_ikmV_sub_auxSol_sq`, `tendsto_ikmV_and_ikmZ_of_inexact`, `tendsto_ikmV_and_ikmZ_of_exact` |
| [`Papers.arxiv_2508_20872.OuterConvergence`](Papers/arxiv_2508_20872/OuterConvergence.lean) | Section 4.2 | `outerAnchorDistSq`, `outerGap`, `outerResidual`, `inner_outerW_sub_le`, `outerAnchorDistSq_succ_sub_le`, `tendsto_outerAnchorDistSq_zero_of_finiteDimensional`, `tendsto_ikmOuterW_of_finiteDimensional`, `tendsto_of_approx_auxSol_of_isStronglyMonotone`, `tendsto_ikmOuterW_of_isStronglyMonotone` |
| [`Papers.arxiv_2508_20872.Applications`](Papers/arxiv_2508_20872/Applications.lean) | Section 1 (`Example 1`, `Example 2`) | `exists_ikmStoppingTime_of_tendsto`, `exists_ikmStoppingTime_of_inexact`, `simpleBilevel_lower_iff`, `simpleBilevel_upper_iff`, `compositeBilevel_primal_eq_iSup_lagrangian`, `fenchelRockafellar_saddle_and_min_of_mem`, `not_isCocoercive_fenchelRockafellarF`, `nashEquilibria_eq_lowerSolSet`, `nashEquilibriumSelection_eq_upperSolSet` |
| [`Papers.arxiv_2508_20872.ExamplesAndErrata`](Papers/arxiv_2508_20872/ExamplesAndErrata.lean) | Section 5 & Formalization notes | `gameSet`, `gamePayoff`, `mem_lowerSolSet_game_iff_saddlePoint`, `mem_upperSolSet_game_iff`, `tendsto_gameErr_div_beta`, `game_inner_tendsto`, `game_outer_tendsto`, and `erratum_*_counterexample` |
| [`Papers.arxiv_2508_20872`](Papers/arxiv_2508_20872/) | Umbrella export | Public re-export of all six submodules |
