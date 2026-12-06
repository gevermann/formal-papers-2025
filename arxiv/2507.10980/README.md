# A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism

Lean 4 formalization of Shawn Ong and Dexter Kozen, *"A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism"* (`arXiv:2507.10980v1`), built on Mathlib and TauCeti under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

All sound definitions, algebraic and measure-theoretic constructions, behavioral equations, marginalization identities, and the main behavioral-equivalence characterization (Theorem 1, `thm:necandsuf`) are proved in full. Two statement discrepancies in Sections 3 and 4 (Lemma 4 `lem:cdprops` (ii) and Lemma 5 `lem:contractive` / completeness of signed multiset measures) are documented with compiling counterexamples and proved in sharp repaired form with all downstream results intact. Three key claims in Section 6 (Lemma 12 `lem:cc2`, Lemma 14 `lem:halting`, and soundness of the Section 6 decision procedure) are refuted for alphabets of size $|\Sigma| \ge 2$ by an explicit 4-state, 2-letter counterexample automaton, while their sharp positive counterparts are proved for alphabets of size $|\Sigma| \le 1$.

## Source & Attribution

- **Title**: *A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism*
- **Author(s)**: Shawn Ong, Dexter Kozen
- **Copyright**: Copyright © 2025 Shawn Ong, Dexter Kozen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10980 (`arXiv:2507.10980v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2507.10980v1`, the following three Section 6 claims fail whenever $|\Sigma| \ge 2$ and are disproved unconditionally under standard Lean axioms using the 4-state, 2-letter probabilistic Kleene automaton `Papers.arxiv_2507_10980.refutationAutomaton` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2507_10980.refutationAutomaton_nonvacuous`):

- **Lemma 12 (`lem:cc2`, `main.tex:875-878`, `arXiv:2507.10980v1`)** — Refuted by `Papers.arxiv_2507_10980.lem_cc2_refuted`. In `refutationAutomaton`, the ideal $I = \langle s_1 - s_2 \rangle \subseteq \mathbb{R}[S]$ is preserved by every single-step marginalization $d_{\varepsilon, c}^{\varepsilon^n}$ (`Papers.arxiv_2507_10980.refutation_dStep_eq_zero`), yet for the finite tree $T_a = \{\varepsilon, a\}$ and boundary word $b \in \partial T_a$, $d_{T_a, b}^{a \cdot \varepsilon}(s_1 - s_2) = \frac{1}{2}(t_1 - t_2) \notin I$.
- **Lemma 14 (`lem:halting`, `main.tex:905-908`, `arXiv:2507.10980v1`)** — Refuted by `Papers.arxiv_2507_10980.lem_halting_refuted`. For $B = \{s_1 - s_2\}$ and $I = \langle B \rangle$, we have $s_1 - s_2 \in I$ and $d_{\varepsilon, c}^{\varepsilon^n}(b) = 0 \in I$ for all $c \in \Sigma$, $n \ge 0$, and $b \in B$, yet $J_{s_1 - s_2} \not\subseteq I$.
- **Section 6 Algorithm Soundness (`main.tex:914-938`, `arXiv:2507.10980v1`)** — Refuted by `Papers.arxiv_2507_10980.algorithm_soundness_refuted`. For every monomial order on the state space, the stage-0 basis $B_0 = \{s_1 - s_2\}$ for $\mu = \delta_{s_1}$ and $\nu = \delta_{s_2}$ satisfies all four algorithm invariants (including being a Gröbner basis of $\langle B_0 \rangle$) and the halting condition $\forall c, n, \forall b \in B_0,\ d_{\varepsilon, c}^{\varepsilon^n}(b) \in \langle B_0 \rangle$, so the procedure halts at stage 0 and declares $\llbracket \mu \rrbracket = \llbracket \nu \rrbracket$; however, $\llbracket \delta_{s_1} \rrbracket \ne \llbracket \delta_{s_2} \rrbracket$ (`Papers.arxiv_2507_10980.refutation_semMeasure_ne`), witnessed on the cylinder set $[\{a, b\}]_{T_{ab}}$ where the two measures differ by $1/2$.

Downstream results not formalized (depend on refuted Lemma 12 `lem:cc2` and Lemma 14 `lem:halting`, disproved by `Papers.arxiv_2507_10980.lem_cc2_refuted`, `Papers.arxiv_2507_10980.lem_halting_refuted`, and `Papers.arxiv_2507_10980.algorithm_soundness_refuted`): the correctness/soundness theorem claiming that the Section 6 Gröbner-basis algorithm decides behavioral equivalence $\llbracket \mu \rrbracket = \llbracket \nu \rrbracket$ for arbitrary finite alphabets $\Sigma$ (`main.tex:933`).

Sharpness for unary alphabets ($|\Sigma| \le 1$): both Lemma 12 (`lem:cc2`) and Lemma 14 (`lem:halting`) hold whenever `Subsingleton Γ`, as proved in `Papers.arxiv_2507_10980.lem_cc2_of_subsingleton` and `Papers.arxiv_2507_10980.lem_halting_of_subsingleton`.

## Formalization Notes

The following statement discrepancies and implicit hypotheses were identified in `main.tex` (`arXiv:2507.10980v1`) and resolved with compiling witnesses under standard Lean axioms:

1. **Lemma 4 (`lem:cdprops`) (ii) (`main.tex:384`, `arXiv:2507.10980v1`) — additional equivariance hypothesis on `FS →ₐ[ℝ] V` vs. unconditional `V`-fixing endomorphisms of `V[Σ* · S]`:**
   `main.tex:361-389` defines partial evaluation `B • h` on $\mathbb{R}$-algebra homomorphisms $h : FS \to V$ and states $(x \cdot g) \circ (x \cdot f) = x \cdot (g \circ f)$ for arbitrary $\mathbb{R}$-algebra homomorphisms $f : FS \to FS$ (fixing $\mathbb{R}[\Sigma^* \cdot \varepsilon]$ pointwise) and $g : FS \to V$. For general $\mathbb{R}$-algebra homomorphisms $g$ that do not satisfy $g(x \cdot (w \cdot \varepsilon)) = x \cdot g(w \cdot \varepsilon)$ on $\Sigma^* \cdot \varepsilon$, this identity fails; `Papers.arxiv_2507_10980.lem_cdprops_ii_counterexample` exhibits a concrete counterexample with $V = \mathbb{R}$ and $x = a$ over a 1-letter alphabet. Under the sharp hypothesis `∀ w, g (MvPolynomial.X (Sum.inl (x * w))) = MRAlgebra.act (R := ℝ) x (g (MvPolynomial.X (Sum.inl w)))` (which holds automatically whenever $g$ is a $(\Sigma^*, \mathbb{R})$-algebra homomorphism or fixes $\Sigma^* \cdot \varepsilon$ pointwise), the identity holds (`Papers.arxiv_2507_10980.lem_cdprops_ii` and `Papers.arxiv_2507_10980.partialEvalFS_comp_singleton`). Additionally, when partial evaluation is formulated directly on $V$-fixing endomorphisms `V[Σ* · S] →ₐ[V] V[Σ* · S]` (`Papers.arxiv_2507_10980.partialEvalEndo`, bridged via `liftVAlgHom` and `partialEvalEndo_liftVAlgHom`), all four parts of Lemma 4 (`lem_cdprops_endo_i`, `lem_cdprops_endo_ii`, `lem_cdprops_endo_iii`, `lem_cdprops_endo_iv`, `lem_cdprops_endo_iv_union`) hold cleanly, with `(ii)` and `(iv)` holding unconditionally for arbitrary $V$-fixing endomorphisms; all downstream uses in Sections 4–6 go through verbatim.

2. **Ultrametric exponent (`main.tex:474`), Lemma 5 (`lem:contractive`, `main.tex:501-504`), and completeness of $\mathcal{S}(\mathbb{N}^{\Sigma^*})$ (`main.tex:551`, `arXiv:2507.10980v1`):**
   - `main.tex:474` prints $2^n$ in the definition of $\|\mu\|$, whereas the intended ultrametric norm is $2^{-n}$ (used in `main.tex:549`).
   - Literal Lemma 5 (`lem:contractive`) claims that $\tau : (S \to \mathcal{S}(\mathbb{N}^{\Sigma^*})) \to (S \to \mathcal{S}(\mathbb{N}^{\Sigma^*}))$ is a $1/2$-contraction on all signed-measure assignments. Because $\tau(\sigma)$ can evaluate polynomials of degree $\ge 2$ on $\sigma$, two signed-measure assignments with unequal total masses (such as $0$ and $2 \delta_0$) can satisfy $\|\tau(\sigma) - \tau(\sigma')\| = 1 = \|\sigma - \sigma'\|$; this is proved in `Papers.arxiv_2507_10980.lem_contractive_counterexample`.
   - Likewise, the full signed-measure space $\mathcal{S}(\mathbb{N}^{\Sigma^*})$ is not complete under the ultrametric $d(\mu, \nu) = \|\mu - \nu\|$ (`Papers.arxiv_2507_10980.signedMultisetMeasure_not_completeSpace`), since a Cauchy sequence matching at depth $n$ can accumulate unbounded total variation (preventing any finite signed measure limit).
   - **Sharp repair:** `Papers.arxiv_2507_10980.tau_dist_le_half_of_eq_totalMass` proves the $1/2$-contraction bound whenever $\sigma$ and $\sigma'$ agree in total mass at every state; `Papers.arxiv_2507_10980.instCompleteSpaceProbMultisetMeasure` proves completeness of the probability-measure space $\mathcal{D}(\mathbb{N}^{\Sigma^*})$ via Kolmogorov's extension theorem (`MeasureTheory.projectiveLimit`); and `Papers.arxiv_2507_10980.PKAAutomaton.tauProb_contractingWith` yields the unique fixed-point semantics `PKAAutomaton.sem` on $S \to \mathcal{D}(\mathbb{N}^{\Sigma^*})$ via Banach's fixed-point theorem (`ContractingWith.fixedPoint`), from which every subsequent result in Sections 4–6 follows unchanged.

3. **Theorem 1 (`thm:necandsuf`, `main.tex:845-852`, `arXiv:2507.10980v1`) — implicit nonempty alphabet hypothesis:**
   The formalization (`Papers.arxiv_2507_10980.PKAAutomaton.thm_necandsuf` and `Papers.arxiv_2507_10980.PKAAutomaton.semMeasure_eq_iff_forwardIdeal_le_ker`) makes explicit the standing hypothesis `[Nonempty Γ]` (i.e., $\Sigma \ne \emptyset$). If $\Sigma$ were empty, then $T = \{\varepsilon\}$ has empty boundary $\partial\{\varepsilon\} = \emptyset$ (making the quantification over $x \in \partial T$ vacuous on $\{\varepsilon\}$) while $T = \emptyset$ only inspects $\mathbf{1}(p) = 0$; `Papers.arxiv_2507_10980.thm_necandsuf_empty_counterexample` constructs an explicit counterexample over `Empty` and `Bool` with $\theta(\mathrm{false}) = 1$, $\theta(\mathrm{true}) = \varepsilon$, $\mu = \delta_{\mathrm{false}}$, and $\nu = \delta_{\mathrm{true}}$ satisfying the `dTreeAt` condition on every finite tree yet having `A.semMeasure μ ≠ A.semMeasure ν`.

4. **Section 6 (Lemma 12 `lem:cc2` at `main.tex:875-878`, Lemma 14 `lem:halting` at `main.tex:905-908`, and algorithm soundness at `main.tex:914-938`, `arXiv:2507.10980v1`):**
   In the proof of Lemma 12 (`lem:cc2`, `main.tex:880`), the factorization $d_{A \cup \{x\}, x a}^m = d_{\varepsilon, a}^{\varepsilon^k} \circ d_{A, x}^\ell$ from Lemma 10 (`lem:cc`) only recovers operators whose final leaf $x a$ extends the *same* branch $x$ that was just expanded. When $|\Sigma| \ge 2$, a general tree $T$ has multiple distinct branches (e.g. $a$ and $b$), and expanding $a$ while keeping the boundary variable at $b$ unmarginalized can extract cross-branch correlations that vanish under every single-step marginalization $d_{\varepsilon, c}^{\varepsilon^n}$ (which sets all other branches to $1$ immediately). In `Papers.arxiv_2507_10980.refutationAutomaton` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2507_10980.refutationAutomaton_nonvacuous`) over $\Sigma = \{a, b\}$ and $S = \{s_1, s_2, t_1, t_2\}$,
   $$\theta(s_1) = \tfrac{1}{2}(a t_1)(b t_1) + \tfrac{1}{2}(a t_2)(b t_2), \quad \theta(s_2) = \tfrac{1}{2}(a t_1)(b t_2) + \tfrac{1}{2}(a t_2)(b t_1), \quad \theta(t_1) = \varepsilon, \quad \theta(t_2) = 1,$$
   we have $\theta(s_1 - s_2) = \frac{1}{2}(a t_1 - a t_2)(b t_1 - b t_2)$. Setting either branch to $1$ annihilates the product, so $d_{\varepsilon, c}^{\varepsilon^n}(s_1 - s_2) = 0$ for all $c, n$ (`Papers.arxiv_2507_10980.refutation_dStep_eq_zero`), whereas expanding $a$ first gives $d_{\{\varepsilon, a\}, b}^{a \cdot \varepsilon}(s_1 - s_2) = \frac{1}{2}(t_1 - t_2) \notin \langle s_1 - s_2 \rangle$ and expanding both $a$ and $b$ separates $\llbracket \delta_{s_1} \rrbracket$ from $\llbracket \delta_{s_2} \rrbracket$ by $1/2$ on the cylinder set $[\{a, b\}]_{\{\varepsilon, a, b\}}$ (`Papers.arxiv_2507_10980.refutation_semMeasure_ne`). This yields the three disproofs `Papers.arxiv_2507_10980.lem_cc2_refuted`, `Papers.arxiv_2507_10980.lem_halting_refuted`, and `Papers.arxiv_2507_10980.algorithm_soundness_refuted`, complemented by the positive unary-alphabet theorems `Papers.arxiv_2507_10980.lem_cc2_of_subsingleton` and `Papers.arxiv_2507_10980.lem_halting_of_subsingleton`.

## Module Overview

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2507_10980.FiniteTrees` | Prefix order, finite trees `FiniteTree Γ`, boundaries, insertion, grafting, cylinder sets, $\pi$-system generation, signed-measure extensionality |
| `Papers.arxiv_2507_10980.SignedMeasureAlgebra` | Convolution $\mathbb{R}$-algebras `SignedMultisetMeasure Γ` (Lemma 1 `lem:RAlgSigma`), `ProbMultisetMeasure Γ`, `FiniteSupportSignedMeasure S` (Lemma 2 `lem:RAlgS`), natural isomorphism `phiEquiv` |
| `Papers.arxiv_2507_10980.MonoidActionAlgebra` | `MRAlgebra`, `MRAlgHom`, word-shift actions, `evalUniv` (Lemma 8 `lem:eval`), `FreeSRAlgebra`, Lemma 3 (`lem:prodf`), partial evaluation (`partialEval`, `partialEvalFS`, `partialEvalEndo`), Lemma 4 (`lem:cdprops` & `lem_cdprops_endo_*`) + counterexample |
| `Papers.arxiv_2507_10980.Ultrametric` | Depth-agreement ideals, ultrametric `MetricSpace` instances, `CompleteSpace (ProbMultisetMeasure Γ)` via Kolmogorov extension, incompleteness of `SignedMultisetMeasure Γ` |
| `Papers.arxiv_2507_10980.BehavioralEquations` | `PKAAutomaton`, Lemma 5 (`lem:contractive`) counterexample and sharp repair, unique fixed-point semantics `sem`, `structTree`, Lemma 6 (`lem:transcomp`), Lemma 7 (`lem:iteratestruct`) |
| `Papers.arxiv_2507_10980.Marginalization` | Marginalization operators `dTree` / `dTreeAt`, Lemma 9 (`lem:dna`), Lemma 10 (`lem:cc`), Lemma 11 (`lem:Adetermined`), and Theorem 1 (`thm:necandsuf` + `thm_necandsuf_empty_counterexample`) |
| `Papers.arxiv_2507_10980.Algorithm` | Forward ideal, Lemma 13 (`lem:preservebasis`), Hilbert Noetherianity, TauCeti Gröbner basis hooks, unary-alphabet sharpness, and counterexample refutations (Lemma 12 `lem:cc2`, Lemma 14 `lem:halting`, algorithm soundness) |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (in `namespace Papers.arxiv_2507_10980`) | Status |
| :--- | :--- | :--- |
| Lemma 1 (`lem:RAlgSigma`, `main.tex:201-204`) | `SignedMultisetMeasure.instCommRing`, `SignedMultisetMeasure.instAlgebra` | Proved |
| Lemma 2 (`lem:RAlgS`, `main.tex:210-213`) | `FiniteSupportSignedMeasure.instCommRing`, `FiniteSupportSignedMeasure.instAlgebra`, `FiniteSupportSignedMeasure.phiEquiv`, `FiniteSupportSignedMeasure.phiEquiv_naturality` | Proved |
| Lemma 3 (`lem:prodf`, `main.tex:324-327`) | `lem_prodf` | Proved |
| Lemma 4 (`lem:cdprops`) (i) (`main.tex:378-381`) | `lem_cdprops_i`, `lem_cdprops_endo_i` | Proved |
| Lemma 4 (`lem:cdprops`) (ii) (`main.tex:382-385`) | `lem_cdprops_ii`, `lem_cdprops_endo_ii`, `lem_cdprops_ii_counterexample` | Repaired + unconditional endomorphism + counterexample |
| Lemma 4 (`lem:cdprops`) (iii) (`main.tex:386-387`) | `lem_cdprops_iii`, `lem_cdprops_endo_iii` | Proved |
| Lemma 4 (`lem:cdprops`) (iv) (`main.tex:388-389`) | `lem_cdprops_iv`, `lem_cdprops_iv_union`, `lem_cdprops_endo_iv`, `lem_cdprops_endo_iv_union` | Proved |
| Lemma 5 (`lem:contractive`, `main.tex:501-504`) & completeness (`main.tex:551`) | `tau_dist_le_half_of_eq_totalMass`, `PKAAutomaton.tauProb_contractingWith`, `instCompleteSpaceProbMultisetMeasure`, `lem_contractive_counterexample`, `signedMultisetMeasure_not_completeSpace` | Repaired + counterexamples |
| Behavioral semantics (Eq. (5) `eq:semantics`, `main.tex:551-585`) | `PKAAutomaton.sem`, `PKAAutomaton.sem_isFixedPt`, `PKAAutomaton.sem_unique`, `PKAAutomaton.semHom_comp_structMR`, `PKAAutomaton.evalUniv_comp_semHom` | Proved |
| Lemma 6 (`lem:transcomp`, `main.tex:598-602`) | `PKAAutomaton.lem_transcomp` | Proved |
| Lemma 7 (`lem:iteratestruct`, `main.tex:617-620`) | `PKAAutomaton.lem_iteratestruct` | Proved |
| Lemma 8 (`lem:eval`, `main.tex:644-647`) | `evalUniv` | Proved |
| Lemma 9 (`lem:dna`, `main.tex:688-699`) | `PKAAutomaton.lem_dna_dTree_{linear,mul,C_zero,C_ne_zero}`, `PKAAutomaton.lem_dna_dTreeAt_{linear,mul,C_zero,C_ne_zero}` | Proved |
| Lemma 10 (`lem:cc`, `main.tex:741-747`) | `PKAAutomaton.lem_cc` | Proved |
| Lemma 11 (`lem:Adetermined`, `main.tex:816-819`) | `PKAAutomaton.lem_Adetermined`, `PKAAutomaton.lem_Adetermined_poly` | Proved |
| Theorem 1 (`thm:necandsuf`, `main.tex:845-852`) | `PKAAutomaton.thm_necandsuf`, `PKAAutomaton.semMeasure_eq_iff_forwardIdeal_le_ker`, `thm_necandsuf_empty_counterexample` | Proved (`[Nonempty Γ]` + necessity witness) |
| Lemma 12 (`lem:cc2`, `main.tex:875-878`) | `lem_cc2_refuted`, `lem_cc2_of_subsingleton` | Refuted (`\|Σ\| ≥ 2`); proved (`\|Σ\| ≤ 1`) |
| Lemma 13 (`lem:preservebasis`, `main.tex:883-887`) | `PKAAutomaton.lem_preservebasis`, `PKAAutomaton.dStep_mem_forwardIdeal` | Proved |
| Lemma 14 (`lem:halting`, `main.tex:905-908`) | `lem_halting_refuted`, `lem_halting_of_subsingleton` | Refuted (`\|Σ\| ≥ 2`); proved (`\|Σ\| ≤ 1`) |
| Section 6 Noetherianity & Gröbner hooks (`main.tex:919-937`) | `no_strictMono_ideal_chain`, `groebner_completion_and_membership`, `singleton_isGroebnerBasis` | Proved |
| Section 6 Algorithm soundness (`main.tex:914-938`) | `algorithm_soundness_refuted`, `refutationAutomaton_nonvacuous`, `refutation_dStep_eq_zero`, `refutation_semMeasure_ne` | Refuted (`\|Σ\| ≥ 2`) |

## Upstream Libraries Used

- **Mathlib**: `MeasureTheory.SignedMeasure`, `MeasureTheory.VectorMeasure.prod`, `MeasureTheory.VectorMeasure.ext_of_generateFrom`, `MeasureTheory.projectiveLimit` (Kolmogorov extension), `ContractingWith.fixedPoint` (Banach fixed-point theorem), `MvPolynomial.sumAlgEquiv`, `MvPolynomial.isNoetherianRing`, `Finsupp.Antidiagonal`.
- **TauCeti**: `TauCeti.RingTheory.MvPolynomial.Groebner.{Basic,NormalForm,Buchberger,SPolynomialCompletion}` (`MonomialOrder.IsGroebnerBasis`, `isGroebnerBasis_span_of_isRemainder_sPolynomial_zero`, `exists_sPolynomialStep_completion`, `normalForm_eq_zero_iff`).
