# Formalization of *A solution to Bezdek’s conjecture*

## Formalization Notes

All references below refer to the compiled text of `BezdekConjecture.tex` (`arXiv:2511.11901`, DOI `https://doi.org/10.1090/proc/17860`).

### 1. Section 5.1 & 5.2: Proof Gap in Lemma 5.2 and Equation (5.5), and Theorem C Scope

#### Compiled source location
- `BezdekConjecture.tex`, Section 1 (Theorem C, lines 256–265).
- `BezdekConjecture.tex`, Section 5.1 (Definition 5.1, lines 532–535; Standing Assumptions and Equation (5.1), lines 543–552; Lemma 5.2 and Equations (5.2)–(5.3), lines 558–567).
- `BezdekConjecture.tex`, Section 5.2 (Equation (5.5), lines 636–642).

#### Note
In Section 5.1–5.2, an origin-centered $1$-convex lens $L$ is chosen sharing the inscribed ball of a $1$-convex polytope $K$ satisfying `HasInballSymmetries K` (Definition 5.1) and Equation (5.1), and oriented (line 619/632) so one facet of $L$ touches the inscribed ball at a pole $p_0 \in T$. Under those Standing Assumptions (even with pole alignment):

1. **Lemma 5.2 (Equation (5.3)) fails for $s = 2$ even when $L$ is aligned at a touching pole of $K$**: In $\mathbb{R}^2$ at inradius $r = 1 / 25$, taking $K = \bigcap_{i=0}^2 \overline{B}(-(24 / 25) u_i, 1)$ where $u_0 = (1, 0)$ and $u_{1,2} = (-1/2, \pm \sqrt{3}/2)$ (`equilateralCounterexamplePolytope`) and $L$ the origin-centered lens of inradius $1 / 25$ **aligned along the touching pole $u_0 \in T$** (`equilateralCounterexampleLens`), every rotation $U \in \mathscr{O}(K)$ preserves $K$, `HasInballSymmetries K` holds, and $\lvert T \rvert = 3 \le n + 1$, yet
   $$V(L, L) \le \frac{77}{2400} < \frac{161}{5000} \le V(K, L)$$
   (see `equilateral_claim_one_counterexample_finTwo` in [MixedVolumeTelescoping.lean](Papers/arxiv_2511_11901/MixedVolumeTelescoping.lean)). Alignment of $L$ to $u_0 \in T$ alone fails when $-u_0 \notin T$ and $K \not\subseteq L$.
2. **Equation (5.5) (lines 636–642) fails**: Rotating $\mathcal{C} = (\mathscr{L}_{s-1}, \mathscr{B}_{n-s})$ by $\sigma_i \in \mathscr{O}(K)$ (mapping $p_0$ to $p_i$) satisfies $\sigma_i(K) = K$, so
   $$\int_{\mathcal{N}_{F_i}} h_K(u)\, dS(\sigma_i \mathcal{C})(u) = \int_{\mathcal{N}_{F_i}} h_K(u)\, dS(\mathcal{C})(u)$$
   would require $\sigma_i^{-1}(\mathcal{N}_{F_i}) = \mathcal{N}_{F_i}$, whereas in general $\sigma_i^{-1}(\mathcal{N}_{F_i}) = \mathcal{N}_{\sigma_i^{-1}(F_i)} \neq \mathcal{N}_{F_i}$ (Equation (5.5) inadvertently writes $\mathcal{N}_{\sigma_i(F_i)} = \mathcal{N}_{F_i}$). On `(equilateralCounterexamplePolytope, equilateralCounterexampleLens)` at $r = 1 / 25$, $s = 2$, $i = 1$, letting $\mu_0 = S(L)$, $\mu_1 = S(\sigma_1 L)$, and $N_{F_1}$ be the Voronoi cell of $u_1$, reflection symmetry gives
   $$\mu_1(N_{F_1}) = \mu_0(N_{F_0}) = 2\,\mu_0(N_{F_1}) > 0$$
   (see `hasInballSymmetries_equilateralCounterexamplePolytope` and `eq_B_counterexample_finTwo` in [EqBDisproof.lean](Papers/arxiv_2511_11901/EqBDisproof.lean)). Moreover, Equation (5.5) does not hold merely from central symmetry of $i(K)$ (`IsInballTouchCentral K`) either: for example, on the $4$-ball square cross $T = \{\pm e_0, \pm e_1\}$ in $\mathbb{R}^2$ at $r = 1 / 25$ with $\sigma_1 = \mathrm{rot}_{90^\circ}$, `IsInballTouchCentral K` holds while a lens $L_0$ along $e_0$ is invariant only under $\pm I$ and reflections (not $90^\circ$ rotation), so $\mu_0(N_{F_1}) \neq \mu_0(N_{F_0}) = \mu_1(N_{F_1})$.
3. **Theorem C under `HasInballSymmetries K` vs. `IsInballTouchCentral K`**: The counterexamples above refute the Section 5 proof steps Lemma 5.2 and Equation (5.5), **not** Theorem C itself (which is indeed conjectured in Bezdek's Conjecture 5 without any symmetry hypothesis). Because the proof gap leaves Theorem C under `HasInballSymmetries K` alone unestablished for $n \ge 3$ and $2 \le j \le n - 1$, the formalization proves unconditional cases for $j \in \{1, n\}$ and all of $\mathbb{R}^2$ (`reverse_inradius_intrinsicVolume_one_or_dim`, `reverse_inradius_intrinsicVolume_finTwo`), and proves `claim_one_repaired` and `reverse_inradius_intrinsicVolume_sym` for all $n \ge 2$ and $1 \le j \le n$ under the strengthened hypothesis `IsInballTouchCentral K` (where antipodal touching $p, -p \in i(K)$ yields $K \subseteq L_p$ directly for a touching lens $L_p$ via `central_sub_lens_of_pole`, bypassing Equation (5.5)).

#### Compiling counterexamples, unconditional endpoint cases, and repairs
- **Counterexamples**:
  - `equilateral_claim_one_counterexample_finTwo` ([MixedVolumeTelescoping.lean](Papers/arxiv_2511_11901/MixedVolumeTelescoping.lean)): proves `IsLambdaPolytope 1 K`, `¬ IsLambdaLens 1 K`, `IsLambdaLens 1 L`, `inradius K = inradius L`, `HasInballSymmetries K` (via `EqBDisproof.lean`), and `mixedVolume (mixedBlockTuple K L 0 2) < mixedVolume (mixedBlockTuple K L 1 1)`.
  - `eq_B_counterexample_finTwo` ([EqBDisproof.lean](Papers/arxiv_2511_11901/EqBDisproof.lean)): verifies `hasInballSymmetries_equilateralCounterexamplePolytope` and proves $\mu_1.\mathrm{real}(N_{F_1}) = 2 \cdot \mu_0.\mathrm{real}(N_{F_1}) > 0$.
- **Unconditional cases & repairs** (under standard Lean axioms):
  - `claim_one_s_eq_one_and_eq_iff` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)): unconditional $s = 1$ case of Lemma 5.2 via Theorem A.
  - `reverse_inradius_intrinsicVolume_finTwo` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)): unconditional Theorem C in $\mathbb{R}^2$ ($1 \le j \le 2$).
  - `reverse_inradius_intrinsicVolume_one_or_dim` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)): unconditional Theorem C for $j \in \{1, n\}$ across all $n \ge 2$.
  - `claim_one_repaired` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)): Lemma 5.2 with full biconditional equality for all $n \ge 2$, $1 \le s \le n$, $0 \le t < s$ under `IsInballTouchCentral K` and alignment of `L` to a touching pole of `K`.
  - `reverse_inradius_intrinsicVolume_sym` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)): Theorem C for all $n \ge 2$ and $1 \le j \le n$ under `IsInballTouchCentral K`, with non-vacuity witnesses `symmetricCross_finTwo_central_witness` ($\mathbb{R}^2$) and `symmetricOctahedron_finThree_central_witness` ($\mathbb{R}^3$) in [TheoremCWitnesses.lean](Papers/arxiv_2511_11901/TheoremCWitnesses.lean).

### 2. Section 2: Intrinsic-Volume Normalization Note ($V_0(K) = 1 \neq \kappa_n$)

#### Compiled source location
- `BezdekConjecture.tex`, Section 1 (line 210) and Section 2.1 (lines 297–300, Equation (2.3)).

#### Note
In Equation (2.3), intrinsic volumes are defined by $V_j(K) = \frac{\binom{n}{j}}{\kappa_{n-j}} V(\mathscr{K}_j, \mathscr{B}_{n-j})$, which at $j = 0$ evaluates to $V_0(K) = \frac{\binom{n}{0}}{\kappa_n} V(\mathscr{B}_n) = \frac{1}{\kappa_n} \cdot \kappa_n = 1$, matching Steiner's formula (Equation (1.1)) at $j = 0$ ($\kappa_n V_0(K) \varepsilon^n = \kappa_n \varepsilon^n$). However, lines 210 and 300 write $V_0(K) = \kappa_n$.

#### Compiling witness
- `intrinsicVolume_zero_ne_unitBallVol_finTwo` ([TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean)) proves `(ConvexBody.unitBall 2).intrinsicVolume 0 = 1`, `ConvexBody.unitBallVol 2 = Real.pi`, and `(ConvexBody.unitBall 2).intrinsicVolume 0 ≠ ConvexBody.unitBallVol 2`.

### 3. Section 2.2: Interior Nonemptiness Boundary for $\lambda$-Convexity of $K^\lambda$ ($R(K) < 1 / \lambda$)

#### Compiled source location
- `BezdekConjecture.tex`, Section 2.2 (lines 365–370).

#### Note
Line 369 states unconditionally that for every $\lambda$-convex body $K$, its $\lambda$-convex dual $K^\lambda = \bigcap_{x \in K} \overline{B}(x, 1 / \lambda)$ is also a $\lambda$-convex body. When $R(K) = 1 / \lambda$ (which occurs for $K = \overline{B}(o, 1 / \lambda)$), $K^\lambda = \{o\}$ is a singleton with empty interior and therefore fails the nonempty-interior condition of a convex body / $\lambda$-convex body; the sharp condition is $R(K) < 1 / \lambda$ (equivalently $r(K) < 1 / \lambda$).

#### Compiling boundary theorems and witness
- `isLambdaConvexBody_lambdaDual_of_circumradius_lt`, `circumradius_lt_one_div_iff_inradius_lt_one_div`, `eq_singleton_circumcenter_lambdaDual_of_circumradius_eq`, `not_isLambdaConvexBody_lambdaDual_of_circumradius_eq`, and `lambdaDual_unitBall_finTwo_witness` ([LambdaDuality.lean](Papers/arxiv_2511_11901/LambdaDuality.lean)).

## Source & Attribution

- **Title**: *A solution to Bezdek’s conjecture*
- **Author(s)**: Kostiantyn Drach, Kateryna Tatarko
- **Copyright**: Copyright © 2026 Kostiantyn Drach, Kateryna Tatarko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11901v2 (`arXiv:2511.11901v2`, 2025-11-18); DOI: https://doi.org/10.1090/proc/17860; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the definitions, intermediate lemmas, main theorems, and supporting statements from `BezdekConjecture.tex` (`arXiv:2511.11901`, published at `https://doi.org/10.1090/proc/17860`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`.

- **Unconditional results ($n \ge 2$, $\lambda > 0$)**: $\lambda$-convex duality (`LambdaDuality.lean` and `SpindleDuality.lean`, noting the $R(K) < 1 / \lambda$ interior boundary in Section 2.2), Lemma 3.1 (`VoronoiMeanWidth.lean`), **Theorem A** (`reverse_inradius_meanWidth`, `meanWidth_le_of_isLambdaLens`), **Theorem B** (`reverse_circumradius_meanWidth`, `meanWidth_ge_of_isLambdaSpindle`) including Linhart's inequality with segment rigidity and the $\lambda \to 0^+$ asymptotic limit (`tendsto_intrinsicVolume_one_spindleBody_nhdsWithin_zero`), the volume inequality $V_n$ (`reverse_inradius_volume`), **Lemma 5.3** (`MixedAreaVoronoi.lean`), the Alexandrov–Fenchel telescoping reduction (`MixedVolumeTelescoping.lean`), the $s = 1$ case of Lemma 5.2 (`claim_one_s_eq_one_and_eq_iff`), and **Theorem C** in the endpoint cases $j \in \{1, n\}$ across all $n \ge 2$ (`reverse_inradius_intrinsicVolume_one_or_dim`) and all $1 \le j \le 2$ in $\mathbb{R}^2$ (`reverse_inradius_intrinsicVolume_finTwo`).
- **Theorem C proof gap and `IsInballTouchCentral` scope**: The paper's Section 5 proof of Theorem C for $2 \le j \le n - 1$ relies on Lemma 5.2 and Equation (5.5), both of which have counterexamples formalized in $\mathbb{R}^2$ under all Standing Assumptions (`HasInballSymmetries K`, Equation (5.1), $\lvert T \rvert \le n + 1$) even with $L$ aligned to a touching pole of $K$ (`equilateral_claim_one_counterexample_finTwo`, `eq_B_counterexample_finTwo`). Theorem C itself under `HasInballSymmetries K` is not refuted, so for $n \ge 3$ and $2 \le j \le n - 1$ it remains unestablished under `HasInballSymmetries K` alone; `claim_one_repaired` and `reverse_inradius_intrinsicVolume_sym` establish the amended statements for all $n \ge 2$ and $1 \le j \le n$ under the strengthened central touching hypothesis `IsInballTouchCentral K` (which yields $K \subseteq L_p$ directly via `central_sub_lens_of_pole`). See `## Formalization Notes` for full details and the Section 2 normalization and Section 2.2 boundary notes.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2511.11901.lean](Papers/arxiv_2511_11901/) | Root export importing all modules in the paper namespace |
| [Defs.lean](Papers/arxiv_2511_11901/Defs.lean) | `IsLambdaConvexBody`, `IsLambdaPolytope`, `IsLambdaLens`, `IsLambdaSpindle`, `lensBody`, `spindleBody`, `inradius`, `circumradius`, `meanWidth`, Blaschke rolling & similitude invariances |
| [Basic.lean](Papers/arxiv_2511_11901/Basic.lean) | Unique inscribed ball, circumradius properties, canonical `lensBody` representation, strict monotonicity of intrinsic volumes |
| [LensSupport.lean](Papers/arxiv_2511_11901/LensSupport.lean) | Lens support profile monotonicity (`strictMonoOn_lensSupportProfile`) and tangent-ball domination |
| [LambdaDuality.lean](Papers/arxiv_2511_11901/LambdaDuality.lean) | $\lambda$-duality `lambdaDual`, involution, support-function & Minkowski-sum identities, inradius/circumradius & $V_1$ duality, and $R(K) = 1 / \lambda$ boundary sharpness witness |
| [SpindleDuality.lean](Papers/arxiv_2511_11901/SpindleDuality.lean) | Exact $\lambda$-duality between $\lambda$-convex lenses and spindles, spindle circumradius |
| [VoronoiMeanWidth.lean](Papers/arxiv_2511_11901/VoronoiMeanWidth.lean) | Spherical Voronoi-cell polar integration, monotone radial-average comparison, and equality rigidity (Lemma 3.1) |
| [TheoremA.lean](Papers/arxiv_2511_11901/TheoremA.lean) | Reverse inradius inequality for $V_1$ / mean width (Theorem A) and equilateral triangle strictness witness |
| [TheoremB.lean](Papers/arxiv_2511_11901/TheoremB.lean) | Reverse circumradius inequality for $V_1$ / mean width (Theorem B) and Linhart's inequality with segment rigidity |
| [SpindleAsymptotics.lean](Papers/arxiv_2511_11901/SpindleAsymptotics.lean) | Quantitative two-sided $V_1$ spindle bounds and $\lambda \to 0^+$ Linhart limit |
| [InballSymmetry.lean](Papers/arxiv_2511_11901/InballSymmetry.lean) | Inball center, touching set `inballTouchSet`, rotation group `inballRotationSubgroup`, `HasInballSymmetries` (Definition 5.1), `IsInballTouchCentral`, and unconditional volume reverse inequality (`V_n`) |
| [MixedVolumeTelescoping.lean](Papers/arxiv_2511_11901/MixedVolumeTelescoping.lean) | Block mixed-volume tuples, Alexandrov–Fenchel telescoping reduction, and equilateral counterexample to Lemma 5.2 (`equilateral_claim_one_counterexample_finTwo`) |
| [MixedAreaVoronoi.lean](Papers/arxiv_2511_11901/MixedAreaVoronoi.lean) | Mixed-area Voronoi-cell inequality and strict cap-gap rigidity (Lemma 5.3) |
| [EqBDisproof.lean](Papers/arxiv_2511_11901/EqBDisproof.lean) | Verification of Standing Assumptions and planar disproof of Equation (5.5) (`eq_B_counterexample_finTwo`) |
| [TheoremC.lean](Papers/arxiv_2511_11901/TheoremC.lean) | Unconditional $s = 1$ Lemma 5.2, central-symmetry repair (`claim_one_repaired`), unconditional $\mathbb{R}^2$ & $j \in \{1, n\}$ Theorem C (`reverse_inradius_intrinsicVolume_finTwo`, `reverse_inradius_intrinsicVolume_one_or_dim`), `IsInballTouchCentral` Theorem C (`reverse_inradius_intrinsicVolume_sym`), and $V_0(K) = 1 \neq \kappa_n$ witness |
| [TheoremCWitnesses.lean](Papers/arxiv_2511_11901/TheoremCWitnesses.lean) | Non-vacuity central-symmetry witnesses in $\mathbb{R}^2$ (`symmetricCross_finTwo_central_witness`) and $\mathbb{R}^3$ (`symmetricOctahedron_finThree_central_witness`) |
