# The Norms for Symmetric and Antisymmetric Tensor Products of the Weighted Shift Operators

Lean 4 formalization of `arXiv:2507.17181v2` inside `namespace Papers.arxiv_2507_17181`.

## Formalization Notes

The notes below record statement clarifications and intermediate proof-step notes observed while
formalizing Xiance Tian, Penghui Wang, and Zeyou Zhu, *"The norms for symmetric and antisymmetric
tensor products of the weighted shift operators"*, `arXiv:2507.17181v2` (`Canadian Journal of
Mathematics`, DOI: `https://doi.org/10.4153/S0008414X26101990`, staged in
`Norms_of_symmetric_tensor_of_operators0115.tex`). None of these items alters the truth of the
paper's main theorems (Theorem 1.3, Proposition 4.3, Proposition 4.4); each item below cites the
compiled TeX location, explains the mathematical detail, points to a compiling witness in
`Papers/arxiv_2507_17181/Counterexamples.lean` satisfying all standing assumptions, and identifies
the unconditional proof or amended lemma verified under standard Lean axioms.

---

### 1. Equal-Exponent Subclaim in the Proof of `(2) ⇒ (1)` (Section 3.1, Eq. (3.13))

- **Source location**:
  `Norms_of_symmetric_tensor_of_operators0115.tex`,
  Section 3.1, proof of `(2) ⇒ (1)` in Theorem 1.3 (specifically Eq. (3.13), and the parallel
  reference in Section 3.2).
- **Printed claim**:
  After normalizing a convergent non-regular weight $\alpha$ to $\sup_{i \ge 0} |\alpha_i| = 1$,
  the proof asserts that there exists $K \ge 2$ such that $|\beta_{j_1 - K, K}\beta_{j_2 - K, K}|
  < \delta < 1$ for all $0 \le j_1 \le j_2$ and hence
  $$\|S_\alpha^K \odot S_\alpha^K\| < \|S_\alpha^K\| \, \|S_\alpha^K\| = 1.$$
- **Note**:
  For **every** bounded linear operator $T \in \mathcal{B}(\mathcal{H})$ and every $n \ge 1$,
  evaluating $T \odot \cdots \odot T$ on symmetric powers $x \odot \cdots \odot x$ ($\|x \odot
  \cdots \odot x\| = \|x\|^n$) gives $(T \odot \cdots \odot T)(x \odot \cdots \odot x) = (Tx) \odot
  \cdots \odot (Tx)$ of norm $\|Tx\|^n$, so $\|T \odot \cdots \odot T\| = \|T\|^n$ holds identically
  (`Papers.arxiv_2507_17181.norm_symTensorOp_const`, specialized to $n = 2$ in
  `Papers.arxiv_2507_17181.norm_symTensorOp_pair_self`). Consequently, equal powers $S_\alpha^K
  \odot S_\alpha^K$ can never witness a strict norm drop below $\|S_\alpha^K\|^2$; in the normalized
  setting $\sup_{i \ge 0} |\alpha_i| = 1$ with $|\alpha_0| = 1$ and $|\alpha_i| < \delta < 1$ for
  $i \ge 1$, the bound $|\beta_{j_1 - K, K}\beta_{j_2 - K, K}| < \delta$ reflects the fact that
  $\|S_\alpha^K\|$ itself drops strictly below $1$ for $K \ge 2$ (and similarly in Section 3.2,
  $S_\alpha^K \wedge S_\alpha^K = 0$ identically). Instead, the mixed unequal-exponent pair
  $(l_1, l_2) = (1, 0)$ ($S_\alpha \odot I$ and $S_\alpha \wedge I$) witnesses strict contraction
  whenever $\alpha$ is convergent and non-regular.
- **Lean counterexamples**:
  `Papers.arxiv_2507_17181.norm_symTensorOp_pair_self` and
  `Papers.arxiv_2507_17181.spikeHalf_equal_powers_counterexample`
  (`Papers/arxiv_2507_17181/Counterexamples.lean`), using $\alpha_0 = 1$ and $\alpha_k = 1/2$ for
  $k \ge 1$ on $\ell^2(\mathbb{N})$, where $\lim_{k \to \infty} \alpha_k = 1/2$, $\|S_\alpha\| = 1$,
  $|\alpha_k| < 3/4$ for all $k \ge 1$, and for every $K \ge 2$,
  $\|S_\alpha^K \odot S_\alpha^K\| = \|S_\alpha^K\|^2$ and $\|S_\alpha^K\| = 2^{-(K-1)} \ne 1$.
- **Unconditional proofs of `(2) ⇒ (1)` and `(3) ⇒ (1)`**:
  `Papers.arxiv_2507_17181.opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight` and
  `Papers.arxiv_2507_17181.isRegularWeight_of_symTensorOp_eq_prod`
  (`Papers/arxiv_2507_17181/SymmetricShift.lean`),
  `Papers.arxiv_2507_17181.opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight` and
  `Papers.arxiv_2507_17181.isRegularWeight_of_altTensorOp_eq_prod`
  (`Papers/arxiv_2507_17181/AntisymmetricShift.lean`),
  and `Papers.arxiv_2507_17181.weightedShift_regularity_tfae`
  (`Papers/arxiv_2507_17181/MainTheorem.lean`).

---

### 2. Ordered-Tuple Coordinate Orthogonality Step in the Proof of Proposition 4.3 (Section 4)

- **Source location**:
  `Norms_of_symmetric_tensor_of_operators0115.tex`,
  Section 4, proof of Proposition 4.3.
- **Printed display**:
  $$\left\| \sum_{i_1=0}^\infty \cdots \sum_{i_n=0}^\infty a_{1,i_1}\cdots a_{n,i_n}\, e_{i_1}\odot\cdots\odot e_{i_n} \right\|^2 = \sum_{i_1,\dots,i_n \ge 0} |a_{1,i_1}\cdots a_{n,i_n}|^2 \|e_{i_1}\odot\cdots\odot e_{i_n}\|^2.$$
- **Note**:
  Symmetric basis tensors $e_{i_1} \odot \cdots \odot e_{i_n}$ are invariant under permutations of
  $(i_1, \dots, i_n)$, so distinct ordered tuples in the same $\Sigma_n$-orbit represent the **same**
  vector rather than orthogonal vectors. Grouping by unordered multisets replaces $|a_{1,i_1}\cdots
  a_{n,i_n}|^2$ on each orbit by $|\sum_\sigma \dots|^2$ (the squared modulus of a sub-permanent),
  which can strictly differ from the ordered sum of squares when coordinates have mixed phases or
  signs. Proposition 4.3 and Proposition 4.4 themselves hold without modification.
- **Lean counterexample**:
  `Papers.arxiv_2507_17181.symTprod_coord_orthogonality_counterexample`
  (`Papers/arxiv_2507_17181/Counterexamples.lean`): on $\ell^2(\mathbb{N})$ with $x_1 = e_0 + e_1$
  and $x_2 = e_0 - e_1$, one has $x_1 \odot x_2 = e_0 \odot e_0 - e_1 \odot e_1$ of squared norm
  $\|x_1 \odot x_2\|^2 = 2$, whereas $\sum_{p \in \mathbb{N}^2} |a_{1,p_1} a_{2,p_2}|^2 \|e_{p_1}
  \odot e_{p_2}\|^2 = 1 + \frac{1}{2} + \frac{1}{2} + 1 = 3 \ne 2$.
- **Unconditional proofs of Propositions 4.3 and 4.4**:
  `InnerProductSpace.factorial_mul_norm_symTprod_sq_succ` and
  `InnerProductSpace.div_sqrt_factorial_mul_prod_norm_le_norm_symTprod` (`Symmetry.lean`), together
  with `Papers.arxiv_2507_17181.norm_symTprod_ge_div_sqrt_factorial_mul_prod`,
  `Papers.arxiv_2507_17181.norm_symTprod_eq_div_sqrt_factorial_mul_prod_of_pairwise_ortho`, and
  `Papers.arxiv_2507_17181.div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp`
  (`Papers/arxiv_2507_17181/MainTheorem.lean`, with `[Nontrivial H]` ensuring nonemptiness of the
  unit sphere).

---

### 3. Classical Dirichlet Shift and Remark 1.4(2) (Section 1)

- **Source location**:
  `Norms_of_symmetric_tensor_of_operators0115.tex`,
  Section 1, Remark 1.4(2).
- **Printed remark**:
  States that *"the shift operators on nearly every classical function space, including the Hardy
  shift and weighted Bergman shift, are regular"* (Definition 1.1).
- **Note**:
  While the Hardy shift ($\alpha_k = 1$) and weighted Bergman shifts ($\alpha_k =
  \sqrt{(k+1)/(k+1+\gamma)}$ for $\gamma \ge 0$) satisfy $|\alpha_k| \le 1 = \lim_{i \to \infty}
  |\alpha_i|$, it is worth noting as a boundary example among classical function spaces that
  multiplication by $z$ on the classical Dirichlet space $\mathcal{D}(\mathbb{D})$ with orthonormal
  basis $e_k(z) = z^k / \sqrt{k+1}$ has weights $\alpha_k = \sqrt{(k+2)/(k+1)} \to 1$, for which
  $|\alpha_0| = \sqrt{2} > 1 = \lim_{i \to \infty} |\alpha_i|$. Hence the Dirichlet shift does not
  satisfy Definition 1.1 and exhibits strict norm contraction on $S_{\mathcal{D}} \odot I$ and
  $S_{\mathcal{D}} \wedge I$ by Theorem 1.3.
- **Lean witness & positive counterparts**:
  `Papers.arxiv_2507_17181.dirichletShift_not_isRegularWeight_counterexample`
  (`Papers/arxiv_2507_17181/Counterexamples.lean`) proves non-regularity and strict tensor-norm
  contraction for `dirichletShiftWeight`, while
  `Papers.arxiv_2507_17181.isRegularWeight_bergmanShiftWeight`,
  `Papers.arxiv_2507_17181.norm_symTensorOp_bergmanShift_eq_one`, and
  `Papers.arxiv_2507_17181.norm_altTensorOp_bergmanShift_eq_one`
  (`Papers/arxiv_2507_17181/MainTheorem.lean`) verify regularity and unit mixed tensor norms for
  the Hardy and weighted Bergman shifts (`γ ≥ 0`).

---

### 4. Minor Section 2 / Section 3.2 Combinatorial Display and Hypothesis Notes

- **Compiled source locations** (`Norms_of_symmetric_tensor_of_operators0115.tex`):
  1. Section 2 (display immediately following Eq. (2.22)): writes
     $A_r = \bigcup_{m=1}^{\mathscr{M}-1} E_{r,m}$, omitting $m = 0$, whereas Eq. (2.12) defines
     $A_r$ by $\# R_{\mathfrak{i}} < \mathscr{M}$ (including $E_{r,0}$) and the proof of Lemma 2.7
     uses $E_{k+S_{\mathfrak{l}}, j} \subseteq A_{k+S_{\mathfrak{l}}}$ for all $0 \le j \le
     \mathscr{M} - 1$.
  2. Section 2, Lemma 2.8, and Section 3.2, Lemma 3.7: display strict inequality
     $|\beta_{i_a, l_{\pi(a)}}| > (1 - \varepsilon)^{|l_{\pi(a)}|}$ for all $1 \le a \le n$; when
     $l_{\pi(a)} = 0$, both sides equal $1$ (`1 = 1`), so non-strict $\ge$ holds for all
     $l_{\pi(a)} \in \mathbb{Z}$ and strict $>$ holds whenever $l_{\pi(a)} \ne 0$ (which suffices
     identically for Eq. (3.7)).
  3. Section 2, Lemma 2.7: omits restating the standing hypotheses
     $\lim_{k \to \infty} |\alpha_k| = 1$ (and $n \ge 1$) from the immediately preceding Lemmas 2.5
     and 2.6, which its proof invokes.
- **Lean counterexamples**:
  - `Papers.arxiv_2507_17181.defect_union_missing_zero_fiber_counterexample`
    (`Papers/arxiv_2507_17181/Counterexamples.lean`) exhibits $\mathfrak{l} = (2, 1)$, $r = 1$,
    $\langle 0, 1 \rangle \in E_{1,0} \subseteq A_1$ with
    $A_1 \ne \bigcup_{m=1}^{\mathscr{M}-1} E_{1,m}$ and
    $A_1 = \bigcup_{m=0}^{\mathscr{M}-1} E_{1,m}$.
  - `Papers.arxiv_2507_17181.shiftBeta_zero_shift_not_strict_counterexample` and
    `Papers.arxiv_2507_17181.antisym_shiftBeta_zero_shift_not_strict_counterexample`
    (`Papers/arxiv_2507_17181/Counterexamples.lean`) exhibit $\mathfrak{l} = (1, 0)$ with
    $\alpha \equiv 1$ and $\varepsilon = 1/2$, where equality $|\beta_{i_2, 0}| = 1 = (1 -
    \varepsilon)^0$ holds on `symGood` and `antisymGoodGap`.
  - `Papers.arxiv_2507_17181.symGood_ratio_zero_weight_counterexample`
    (`Papers/arxiv_2507_17181/Counterexamples.lean`) shows that for the convergent regular weight
    $\alpha \equiv 0$ ($\lim_{k \to \infty} |\alpha_k| = 0 \ne 1$) with $\mathfrak{l} = (1, 0)$ and
    $\varepsilon = 1/2$, $\tilde{A}_{k+1, 2, 1/2} = \emptyset$ for all $k \in \mathbb{N}$.
- **Amended statements**:
  `Papers.arxiv_2507_17181.symFiber_subset_symDefect`,
  `Papers.arxiv_2507_17181.one_sub_pow_le_norm_shiftBeta_of_mem_symGood`, and
  `Papers.arxiv_2507_17181.tendsto_card_symGood_div_boundedPartCount`
  (`Papers/arxiv_2507_17181/SymCombinatorics.lean`);
  `Papers.arxiv_2507_17181.pow_lt_norm_shiftBeta_of_shiftGamma_neg`
  (`Papers/arxiv_2507_17181/Defs.lean`, strict `<` for $l \ne 0$); and
  `Papers.arxiv_2507_17181.one_sub_pow_le_norm_shiftBeta_of_mem_antisymGood` and
  `Papers.arxiv_2507_17181.tendsto_card_antisymGoodGap_div_antisymStrictLayer`
  (`Papers/arxiv_2507_17181/AntisymCombinatorics.lean`).

## Source & Attribution

- **Title**: *The norms for symmetric and antisymmetric tensor products of the weighted shift operators*
- **Author(s)**: Xiance Tian, Penghui Wang, Zeyou Zhu
- **Copyright**: Copyright © 2026 Xiance Tian, Penghui Wang, Zeyou Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17181 (`arXiv:2507.17181v2`, staged in `Norms_of_symmetric_tensor_of_operators0115.tex`, submitted `2026-01-18`, updated `2026-01-28`); DOI: https://doi.org/10.4153/S0008414X26101990; Canadian Journal of Mathematics.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, and remark in Sections 1–4 of `arXiv:2507.17181v2` (`Norms_of_symmetric_tensor_of_operators0115.tex`) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

Problems 1.1 and 1.2 in Section 1 (quoting open problems from Garcia, O'Loughlin, and Yu, *Canad. J. Math.* 77 (2025), 324–346) and the recalled question statements in Section 4 (Problems 4.1 and 4.2) are motivating problem statements rather than proved claims: Section 3 resolves the operator-norm characterization in Problems 1.1–1.2 for convergent weighted shifts via Theorem 1.3 and Remark 1.4(1) (leaving the spectral questions open as in the source paper), and Section 4 resolves Problems 4.1–4.2 affirmatively via Propositions 4.3 and 4.4.

Completed finite Hilbert tensor products, permutation actions, closed symmetric and antisymmetric tensor subspaces (`SymTensorHilbert`, `AltTensorHilbert`), induced bounded symmetric and antisymmetric tensor operators (`symTensorOp`, `altTensorOp`), and bounded-part integer partition ratio asymptotics (`boundedPartCount`) are developed paper-independently in `PaperLib.Analysis.InnerProductSpace.PiTensorHilbert.{Basic,Operators,Symmetry}` and `PaperLib.Combinatorics.Enumerative.BoundedPartitionRatio`.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1, Sec. 2, Sec. 3.1 | Weight regularity (`IsRegularWeight`, Definition 1.1), zero-extended weights and bases (`extWeight`, `extBasis`), shift weight products and window minima (`shiftBeta`, `shiftGamma`, Eqs. (2.3)–(2.4)), forward and signed-power weighted shifts (`weightedShift`, `weightedShiftPow`), unilateral shifts (`unilateralShift`, `unilateralShiftPow`), tail subspaces/projections (`tailSubspace`, `tailProj`), and tail operator-norm convergence |
| `SymCombinatorics.lean` | Sec. 2 | Unordered tuples in `Sym ℕ n` and `Sym ℤ n`, canonical monotone representatives (`symRep`), consecutive partition-layer ratio limit (`tendsto_card_symNatLayer_div_succ`, Lemma 2.5), shift-orbit and stabilizer counts, preimage sets, maximal-orbit fibers, defect bounds (Lemma 2.2), quotient-image & stabilizer estimates (`card_image_mkSymZ_sub_le_sub_one_of_eq`, Lemmas 2.3–2.4), good/bad fiber asymptotics (Lemmas 2.6–2.8), and valid permutation decompositions |
| `AntisymCombinatorics.lean` | Sec. 3.2 | Even-permutation equivalence (`EvenPermEq`), strictly increasing tail layers (`antisymStrictLayer`), shifted neighborhood and gap layers (`antisymNbhdLayer`, `antisymGapLayer`), separation and polynomial layer-difference bounds (Lemmas 3.2–3.3, Eqs. (3.18)–(3.19)), antisymmetric defect bounds (Lemma 3.4), stabilizer estimates (Eq. (3.32)), good/bad gap-fiber asymptotics (Lemmas 3.5–3.7), and valid antisymmetric permutation splits |
| `SymmetricShift.lean` | Sec. 2, Sec. 3.1 | Symmetric basis-tensor action (`symTensorOp_weightedShiftPow_basis`, Lemma 2.1), forward regularity-to-multiplicativity proof (`symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight`, `symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`), and unconditional converse contraction `‖S_α ⊙ I‖ < ‖S_α‖` (`opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight`, `isRegularWeight_of_symTensorOp_eq_prod`) |
| `AntisymmetricShift.lean` | Sec. 3.2 | Antisymmetric basis-tensor action (`altTensorOp_weightedShiftPow_basis`, Lemma 3.1), gap-layer orthogonality (`inner_altBasisVec_antisymGapLayer_ne`, Lemma 3.2), forward regularity-to-multiplicativity proof (`altTensorOp_weightedShiftPow_opNorm_eq_pow`, `altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`), and unconditional converse contraction `‖S_α ∧ I‖ < ‖S_α‖` (`opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight`, `isRegularWeight_iff_altTensorOp_eq_prod`) |
| `MainTheorem.lean` | Sec. 1, Sec. 3, Sec. 4 | Split forward/adjoint shift power families (`mixedShiftFamily`), three-way regularity equivalence and exact `λ^(∑ l_i)` norm formula (`isRegularWeight_iff_symTensorOp_mixedShift_eq_prod`, `isRegularWeight_iff_altTensorOp_mixedShift_eq_prod`, `weightedShift_regularity_tfae`, `symTensorOp_eq_altTensorOp_mixedShift_opNorm_of_isRegularWeight`, Theorem 1.3), unilateral and weighted Bergman shift corollaries (Remark 1.4), factorial norm lower bounds and orthogonal sharpness (`norm_symTprod_ge_div_sqrt_factorial_mul_prod`, `div_sqrt_factorial_mul_sSup_unitSphere_le_norm_symTensorOp`, Propositions 4.3–4.4), and joint witness on `lp (fun _ : ℕ ↦ ℂ) 2` |
| `Counterexamples.lean` | Sec. 1–4 | Equal-operator symmetric power norm identity `‖T ⊙ ⋯ ⊙ T‖ = ‖T‖^n` and counterexample to Eq. (3.13), symmetric pure-tensor coordinate-sum counterexample for the intermediate display in Proposition 4.3, classical Dirichlet shift non-regularity (boundary example alongside Remark 1.4(2)), and combinatorial counterexamples for `m = 0` fiber unions (after Eq. (2.22)), zero-shift equality in Lemmas 2.8 and 3.7, and the unit-limit hypothesis in Lemma 2.7 |
