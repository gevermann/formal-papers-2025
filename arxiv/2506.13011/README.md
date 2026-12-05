# Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier Functions

Lean 4 formalization of the mathematical definitions, safety guarantees, branch-and-bound
verification soundness theorems, neural-network parameterization and zero-loss training theorem,
and numerical case studies from *Counterexample-Guided Synthesis of Robust Discrete-Time Control
Barrier Functions* (`arXiv:2506.13011v1`, IEEE Control Systems Letters).

## Formalization Notes

### 1. Lipschitz Domain in Lemma 1 (`Sections/Definition-DTCBFs.tex:47-73`, `lemma:sufficient-RDTCBF`)

- **Compiled source statement (`arXiv:2506.13011v1`)**:
  In `Sections/Definition-DTCBFs.tex:47-73` (`lemma:sufficient-RDTCBF`, `eq:DTCBF-proof-1`), $h : \mathbb{R}^n \to \mathbb{R}$ is assumed to be Lipschitz continuous solely on its zero-superlevel set $\mathcal{C} := \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$ with Lipschitz constant $L_h \in \mathbb{R}_{\ge 0}$, and the proof applies
  $$L_h w_{\max} \ge L_h \|w\| \ge h(f(x,u)) - h(f(x,u) + w)$$
  for all $x \in \mathcal{C}$, $u \in \mathbb{U}$, and $w \in \mathbb{W}$.
- **Note**:
  While $\mathcal{H}(x, u) \ge L_h w_{\max} \ge 0$ and $\gamma \in \mathcal{K}_\infty^{\le \mathrm{id}}$ guarantee $h(f(x, u)) \ge h(x) - \gamma(h(x)) \ge 0$ (so $f(x, u) \in \mathcal{C}$), the perturbed state $f(x, u) + w$ can lie outside $\mathcal{C}$ when $w_{\max} > 0$. If $h$ is only Lipschitz continuous on $\mathcal{C}$, its variation outside $\mathcal{C}$ is unconstrained and $h(f(x, u) + w)$ can be arbitrarily negative even when $L_h = 0$.
- **Compiling counterexample (`Papers.arxiv_2506_13011.lemma1_unrepaired_counterexample`)**:
  In `Papers/arxiv_2506_13011/CaseStudies.lean`, we construct a 1-dimensional system ($n = m = 1$) with nominal dynamics $f(x, u) = 0$, control box $\mathbb{U} = [-1, 1]$, disturbance set $\mathbb{W} = [-1, 1]$ ($w_{\max} = 1$), safe set $\mathcal{S} = [-2, 2]$ defined by $s_0(x) = 2 - x_0$ and $s_1(x) = 2 + x_0$, linear class-$\mathcal{K}_\infty^{\le \mathrm{id}}$ function $\gamma(r) = r$, and candidate barrier
  $$h(x) = \begin{cases} 1, & x_0 \ge 0, \\ -10, & x_0 < 0. \end{cases}$$
  All standing assumptions hold, $\mathcal{C} = \{x \in \mathbb{R}^1 \mid x_0 \ge 0\}$, $h$ is $0$-Lipschitz on $\mathcal{C}$ ($L_h = 0$), and $\mathcal{H}(x, u) = 1 \ge 0 = L_h w_{\max}$ on $\mathcal{C}$. However, at $x = 0 \in \mathcal{C}$ and $w = -1 \in \mathbb{W}$, $f(0, u) + w = -1 \notin \mathcal{C}$ with $h(-1) = -10 < 0$, so $(h, \gamma)$ fails to be an R-DTCBF pair and $\mathcal{C}$ is not robust controlled invariant.
- **Formal repair (`Papers.arxiv_2506_13011.rdtcbf_of_lipschitzOn_fattening`)**:
  In `Papers/arxiv_2506_13011/BarrierSafety.lean`, we require $h$ to be $L_h$-Lipschitz on the closed $w_{\max}$-fattening
  $$\mathcal{C}^{(w_{\max})} := \{y \in \mathbb{R}^n \mid \exists z \in \mathcal{C},\; \|y - z\| \le w_{\max}\}$$
  (which matches the verification algorithm's Lipschitz check on covering hyperrectangles in `Sections/Verification-DCBF.tex:59` and the training loss's neighborhood check on $\{x \mid h(x) > -\eta\}$ in `Sections/Train-RDCBFs.tex:47`). Since $f(x, u) \in \mathcal{C}$ and $\|(f(x, u) + w) - f(x, u)\| = \|w\| \le w_{\max}$, both $f(x, u)$ and $f(x, u) + w$ belong to $\mathcal{C}^{(w_{\max})}$, making the proof completely rigorous (`rdtcbf_of_lipschitzOn_fattening`, `sufficient_rdtcbf_safety`, and the global Lipschitz corollary `rdtcbf_of_lipschitzWith`). Note that the $w_{\max}$-fattening domain is sharp without assuming continuity of $h$ outside $\mathcal{C}$, whereas for continuous $h$ with $L_h w_{\max} > 0$, Lipschitz continuity on $\mathcal{C}$ alone already suffices via an intermediate-value argument.

## Source & Attribution

- **Title**: *Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier Functions*
- **Author(s)**: Erfan Shakhesi, Alexander Katriniok, W. P. M. H. Heemels
- **Copyright**: Copyright © 2025 Erfan Shakhesi, Alexander Katriniok, W. P. M. H. Heemels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13011 (`arXiv:2506.13011v1`); DOI: https://doi.org/10.1109/LCSYS.2025.3578971; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Core definitions (`Defs.lean`)**: class-$\mathcal{K}_\infty$ (`IsClassKInfty`) and
  sub-identity class-$\mathcal{K}_\infty^{\le \mathrm{id}}$ (`IsClassKInftyLeId`) comparison
  functions, zero-superlevel sets (`zeroSuperlevelSet`), inequality-defined safe sets
  (`safeSet`), closed metric $r$-fattenings (`fattening`), coordinate boxes (`boxSet`),
  closed-loop trajectories (`closedLoopTraj`), robust controlled invariance
  (`IsRobustControlledInvariant`), $(\mathcal{S}, X_0)$-robust safety (`IsRobustlySafe`),
  R-DTCBFs (`IsRDTCBFFor`, `IsRDTCBF`), friend policies (`IsFriend`), the nominal R-DTCBF
  operator (`rdtcbfOperator`), the online safe controller optimization problem
  (`IsSafeOnlineControl`), the R-DTCBF synthesis problem (`IsValidSynthesisSolution`), and the
  three standing assumptions (`SafeSetBounded`, `DynamicsAndSafeContinuous`,
  `ControlAdmissibleBox`).
- **Sufficient R-DTCBF & online controller safety (`BarrierSafety.lean`)**: repaired
  sufficient condition (`rdtcbf_of_lipschitzOn_fattening`, `sufficient_rdtcbf_safety`, using the
  $w_{\max}$-fattening domain, which is sharp without continuity outside $\mathcal{C}$, whereas
  for continuous $h$ with $L_h w_{\max} > 0$ Lipschitzness on $\mathcal{C}$ alone suffices via
  an intermediate-value argument) and global Lipschitz corollary (`rdtcbf_of_lipschitzWith`),
  feasibility (`safeOnlineControl_feasible_nonempty`), existence (`safeOnlineControl_exists`),
  single-step invariance (`safeOnlineControl_guarantees_invariance`), and closed-loop safety
  (`onlineControl_policy_robustlySafe`) of the online safe controller optimization problem, as
  well as safety soundness of the synthesis problem (`validSynthesisSolution_isRDTCBF`,
  `validSynthesisSolution_isRobustlySafe`).
- **Branch-and-bound verification soundness (`Verification.lean`)**: hyperrectangle subdomains
  (`Hyperrect`), midpoint counterexample soundness (`step2_counterexample_sound`), $\alpha$BB
  convex underestimators (`alphaBBPerturbation_nonpos`, `alphaBBUnderestimator_le`), local
  soundness of Cases (A) and (B) (`caseA_subdomain_verified`, `caseB_subdomain_disjoint`),
  bisection diameter shrinkage and finite termination under the $\varepsilon$-tolerance
  stopping criterion (`Hyperrect.diamSq_bisect_longest`, `Hyperrect.exists_iter_bisect_diamSq_le`),
  and global verification soundness (`verifyOverall_sound`).
- **Neural-network parameterization & zero-loss training theorem (`Training.lean`)**:
  $\mathrm{ReLU}$ / $\mathrm{Hardtanh}$ feedforward neural network control policies and universal
  input-box admissibility (`nnPolicy_mem_boxSet`), exact sign characterization of the offset
  sigmoid $\Gamma(z)$ (`sigmoidNegOffset_lt_zero_iff`), nonnegativity of loss terms
  $\mathcal{L}_1$–$\mathcal{L}_5$, Theorem 1 (`theorem_zero_loss_valid_on_samples` and
  `theorem_zero_lossInit_valid_on_samples`), and counterexample-guided sample updates
  (`cegis_safety_counterexample_eliminated`, `cegis_rdtcbf_counterexample_eliminated`).
- **Counterexample witness & numerical case studies (`CaseStudies.lean`)**: compiling
  counterexample to the unmodified Lipschitz domain in Lemma 1
  (`lemma1_unrepaired_counterexample`, documented in `## Formalization Notes`) and formal verification of the
  standing assumptions, comparison function properties, and safe-set containment
  $\mathcal{C} \subseteq \mathcal{S}$ for the 2D polynomial system (`polyCBF_superlevel_subset_safeSet`)
  and 4D discretized cart-pole system (`cartpoleCBF_superlevel_subset_safeSet`).

*Scope note*: Empirical runtime benchmarks in Section V (`lcsys.tex:55`, Python/PyTorch solver
timings) are computational measurements rather than mathematical theorems and are not part of the
formal proof development.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_13011.lean` | Root umbrella | Re-exports all modules in `Papers.arxiv_2506_13011` |
| `Papers/arxiv_2506_13011/Defs.lean` | `Sections/Introduction.tex:36-39`, `Sections/Definition-DTCBFs.tex:4-32,52-54,75-110` | `IsClassKInftyLeId`, `IsRobustControlledInvariant`, `IsRobustlySafe`, `IsRDTCBFFor`, `IsSafeOnlineControl`, `IsValidSynthesisSolution` |
| `Papers/arxiv_2506_13011/BarrierSafety.lean` | `Sections/Definition-DTCBFs.tex:47-94` (`lemma:sufficient-RDTCBF`, `eq:online-optimization`, `problem:synthesis`) | `rdtcbf_of_lipschitzOn_fattening`, `sufficient_rdtcbf_safety`, `safeOnlineControl_exists`, `onlineControl_policy_robustlySafe`, `validSynthesisSolution_isRobustlySafe` |
| `Papers/arxiv_2506_13011/Verification.lean` | `Sections/Section-Verification-Algorithm.tex`, `Sections/Verification-DCBF.tex`, `Sections/Algorithm-Verification.tex`, `Sections/Algorithm-Verification-Overall.tex` | `Hyperrect`, `alphaBBUnderestimator_le`, `caseA_subdomain_verified`, `caseB_subdomain_disjoint`, `Hyperrect.exists_iter_bisect_diamSq_le`, `verifyOverall_sound` |
| `Papers/arxiv_2506_13011/Training.lean` | `Sections/Train-RDCBFs.tex`, `Sections/Algorithm-Learning.tex`, `Sections/Algorithm-Overall.tex` | `nnPolicy_mem_boxSet`, `sigmoidNegOffset_lt_zero_iff`, `theorem_zero_loss_valid_on_samples`, `cegis_safety_counterexample_eliminated` |
| `Papers/arxiv_2506_13011/CaseStudies.lean` | `Sections/Definition-DTCBFs.tex:47-73`, `Sections/Example-Cartpole.tex:2-90` | `lemma1_unrepaired_counterexample`, `polyCBF_superlevel_subset_safeSet`, `cartpoleCBF_superlevel_subset_safeSet` |
