# Moduli Space of Spin Connections on Three-Dimensional Homogeneous Spaces (`arXiv:2507.06104`)

Lean 4 formalization of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections on
three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four statement discrepancies identified during line-by-line formalization of
`arXiv:2507.06104v1` (`paper.tex`) are documented in full below, each accompanied by public
standard-Lean-axiom counterexample theorems and sharp amended theorems:

1. **Sign of $\mathrm{min}(A)$ in the rank-1 stratum equation (`paper.tex:296, 303`)**:
   Counterexamples `Papers.arxiv_2507_06104.paperMinCoeff_stratum_one_eq_zero_iff` and
   `Papers.arxiv_2507_06104.exists_rank_one_posSemidef_not_paperMinCoeff_eq`; sharp repair
   `Papers.arxiv_2507_06104.charPolySecondCoeff`,
   `Papers.arxiv_2507_06104.charPolySecondCoeff_eq_coeff_charpoly`,
   `Papers.arxiv_2507_06104.symStratum`, and
   `Papers.arxiv_2507_06104.bianchiModuliHomeomorph_image_stratum`, preserving the global
   homeomorphism `Papers.arxiv_2507_06104.bianchiModuliHomeomorphFin6`.
2. **$SO(3)$-conjugacy of $\lambda_+$ and $\lambda_-$ (`paper.tex:367–377`)**: Counterexamples
   `Papers.arxiv_2507_06104.axialIsoPos_not_conj_axialIsoNeg_in_axialSO2` and
   `Papers.arxiv_2507_06104.axialIsoPos_conj_coordinateHalfTurn`; sharp classification
   `Papers.arxiv_2507_06104.exists_conj_eq_axialIsoPos_of_injective`.
3. **Weyl-group identification in $\mathrm{Hom}(U(1), SU(2)) / SU(2)$ and the $n = 0$ component in
   Proposition 4.3 (`paper.tex:433, 435–471`)**: Counterexamples
   `Papers.arxiv_2507_06104.not_injective_axialSU2Lift_quotient` and
   `Papers.arxiv_2507_06104.not_forall_connectedComponent_axialSU2Moduli_homeomorph_real`; sharp
   repairs `Papers.arxiv_2507_06104.axialSU2ConjugacyEquivNat`,
   `Papers.arxiv_2507_06104.axialContinuousSU2ModuliHomeomorph`, and
   `Papers.arxiv_2507_06104.connectedComponent_axialSU2Moduli_homeomorph_real_of_pos`.
4. **Global gauge-fixing section obstruction on $M(3, \mathbb{R}) / SO(3)$ (`paper.tex:517`)**:
   Counterexamples `Papers.arxiv_2507_06104.not_exists_continuous_section_matrixQuotientSO3` and
   `Papers.arxiv_2507_06104.not_exists_global_trivialization_matrixQuotientSO3`; adjusted
   formulations `Papers.arxiv_2507_06104.exists_continuous_section_isotropic`,
   `Papers.arxiv_2507_06104.exists_continuous_section_axial`,
   `Papers.arxiv_2507_06104.exists_continuous_section_posChamber`, and
   `Papers.arxiv_2507_06104.exists_continuous_section_negChamber`.

- **Paper**: Matteo Bruno, Gabriele Peluso, *"Moduli space of spin connections on three-dimensional
  homogeneous spaces"*, `arXiv:2507.06104v1` (`paper.tex`)
- **Axiom Scope**: All counterexample, non-vacuity, and amended theorems below are proved in
  `namespace Papers.arxiv_2507_06104` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

During formalization of `arXiv:2507.06104v1`, four statement discrepancies were identified in the
compiled source text. In all four cases, the underlying geometric classification of the paper holds
after natural algebraic/boundary/group-action refinements, and both the counterexamples to the
literal wording and the sharp amended statements are formalized.

---

### 1. Sign of $\mathrm{min}(A)$ in the Rank-1 Stratum Equation (`paper.tex:296, 303`)

- **Source location**: Section 3 (`paper.tex`, lines 295–303, `arXiv:2507.06104v1`).
- **Source statement**: In defining the rank-$\le 1$ algebraic stratum $S_1 \subset
  \mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R}$, line 296 writes
  $27(\det(A))^2 = -4(\mathrm{min}(A))^3$ (with $\lambda = 0$ and $\det(A) \ge 0$), and line 303
  defines $\mathrm{min}(A)$ ("the second coefficient of the characteristic polynomial") as
  $\mathrm{min}(A) = \frac{1}{2}(\mathrm{tr}(A^2) - (\mathrm{tr} A)^2)$.
- **Note**: For $A \in M(3, \mathbb{R})$, the linear coefficient of the characteristic polynomial
  $\det(X I_3 - A)$ (equivalently the sum of the $2 \times 2$ principal minors
  $\mu_1 \mu_2 + \mu_2 \mu_3 + \mu_3 \mu_1$, which the proof itself uses at lines 347 and 350) is
  $c_2(A) = \frac{1}{2}((\mathrm{tr} A)^2 - \mathrm{tr}(A^2))$, with the **opposite sign** to the
  formula printed on line 303. For a traceless symmetric matrix $A \in \mathrm{Sym}_0(\mathbb{R}^3)$,
  the literal expression $\mathrm{paperMinCoeff}(A) = \frac{1}{2}\mathrm{tr}(A^2) \ge 0$ is
  non-negative, so $27(\det A)^2 = -4(\mathrm{paperMinCoeff}(A))^3$ has non-negative left-hand side
  and non-positive right-hand side and therefore collapses to $A = 0$ alone. In particular, the
  rank-$1$ positive semidefinite matrix $P = \mathrm{diag}(3, 0, 0)$ has traceless projection
  $A = \mathrm{diag}(2, -1, -1) \in \mathrm{Sym}_0(\mathbb{R}^3)$ with $\det(A) = 2$ and
  $27(\det A)^2 = 108$, whereas $-4(\mathrm{paperMinCoeff}(A))^3 = -108 \ne 108$ and
  $-4(c_2(A))^3 = -4(-3)^3 = 108$. Replacing the printed formula at line 303 by the true second
  characteristic-polynomial coefficient $c_2(A) = \frac{1}{2}((\mathrm{tr} A)^2 - \mathrm{tr}(A^2))$
  matches lines 347–359 verbatim and restores $\phi(M_1) = S_1$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2507_06104.paperMinCoeff_stratum_one_eq_zero_iff` (`BianchiModuli.lean`):
    proves that for $A \in \mathrm{Sym}_0(\mathbb{R}^3)$,
    `27 * A.1.det ^ 2 = -4 * (paperMinCoeff A.1) ^ 3 ↔ A = 0`.
  - `Papers.arxiv_2507_06104.exists_rank_one_posSemidef_not_paperMinCoeff_eq`
    (`BianchiModuli.lean`): exhibits $P = \mathrm{diag}(3, 0, 0) \in \mathcal{C}_+$ of rank $1$
    whose traceless part $A = P - \frac{1}{3}\mathrm{tr}(P) I_3$ violates
    $27(\det A)^2 = -4(\mathrm{paperMinCoeff}(A))^3$ while satisfying
    $27(\det A)^2 = -4(\mathrm{charPolySecondCoeff}(A))^3$.
- **Sharp amended theorems**:
  - `Papers.arxiv_2507_06104.charPolySecondCoeff_eq_coeff_charpoly` and
    `Papers.arxiv_2507_06104.charPolySecondCoeff_eq_esymm2_eigenvalues` (`BianchiModuli.lean`):
    verify that `charPolySecondCoeff A = (A.trace ^ 2 - (A ^ 2).trace) / 2` equals the degree-$1$
    coefficient of `A.charpoly` and the second elementary symmetric polynomial of the eigenvalues.
  - `Papers.arxiv_2507_06104.bianchiModuliHomeomorph_image_stratum` (`BianchiModuli.lean`):
    using `charPolySecondCoeff` in `symStratum 1`, the global homeomorphism
    `bianchiModuliHomeomorph` maps each rank stratum $M_i$ onto $S_i$ for all $i \in \{0, 1, 2, 3\}$.
  - Downstream headline result preserved:
    `Papers.arxiv_2507_06104.bianchiModuliHomeomorphFin6` (`M(3, ℝ) / SO(3) ≃ₜ ℝ⁶`).

---

### 2. $SO(3)$-Conjugacy of the Axial Isotropy Embeddings $\lambda_+$ and $\lambda_-$ (`paper.tex:367–377`)

- **Source location**: Section 4 (`paper.tex`, lines 367–377, `arXiv:2507.06104v1`).
- **Source statement**: Lines 367–377 state that for $H = U(1)$ there are "two possible
  inequivalent choices for the isotropy homomorphism" in $\mathrm{Hom}(U(1), SO(3)) / SO(3)$,
  represented by the two injective embeddings $\lambda_{\pm} : U(1) \to SO(3)$ mapping
  $e^{\pm i\theta} \mapsto \mathrm{diag}(1, R(\theta))$ into the canonical $SO(2)$ maximal torus.
- **Note**: While $\lambda_+$ and $\lambda_-$ are indeed the two distinct injective continuous
  homomorphisms $U(1) \to SO(2)$ into the fixed abelian maximal torus `axialSO2Subgroup` (and are
  not conjugate inside that maximal torus), they **are** conjugate in the ambient group $SO(3)$:
  the proper $\pi$-rotation $U = \mathrm{diag}(-1, -1, 1) \in SO(3)$ (`coordinateHalfTurn 0 1`)
  satisfies $U \lambda_+(z) U^{-1} = \lambda_-(z)$ for every $z \in U(1)$. Consequently,
  $\lambda_+$ and $\lambda_-$ lie in the **same** $SO(3)$-conjugacy class, and
  $\mathrm{Hom}_{\mathrm{inj}}^{\mathrm{cts}}(U(1), SO(3)) / SO(3)$ has a single conjugacy class
  rather than two.
- **Formalized counterexamples**:
  - `Papers.arxiv_2507_06104.axialIsoPos_not_conj_axialIsoNeg_in_axialSO2` (`AxialIsotropy.lean`):
    $\lambda_+$ and $\lambda_-$ are not conjugate inside `axialSO2Subgroup` (which in particular
    implies $\lambda_+ \ne \lambda_-$).
  - `Papers.arxiv_2507_06104.axialIsoPos_conj_coordinateHalfTurn` (`AxialIsotropy.lean`):
    the proper rotation `TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn 0 1`
    ($\mathrm{diag}(-1, -1, 1) \in SO(3)$) conjugates $\lambda_+(z)$ to $\lambda_-(z)$ for all
    $z \in U(1)$.
- **Sharp amended theorem**:
  - `Papers.arxiv_2507_06104.exists_conj_eq_axialIsoPos_of_injective` (`AxialIsotropy.lean`):
    every injective continuous homomorphism $\varphi : U(1) \to SO(3)$ is $SO(3)$-conjugate to the
    single canonical representative $\lambda_+$ (`axialIsoPos`), with non-vacuity witness
    `axialIsoPos_injective`.

---

### 3. Weyl-Group Conjugacy in $\mathrm{Hom}(U(1), SU(2)) / SU(2)$ and the $n = 0$ Component in Proposition 4.3 (`paper.tex:433, 435–471`)

- **Source location**: Section 4, Eq. (4.2) and Proposition 4.3
  (`paper.tex`, lines 424–471, `arXiv:2507.06104v1`).
- **Source statement**:
  1. Line 433 states that the maximal-torus homomorphisms $\mu_n(e^{i\theta}) =
     \mathrm{diag}(e^{-in\theta}, e^{in\theta})$ with $n \in \mathbb{Z}$ represent countable
     distinguishable $SU(2)$-conjugacy classes in $\mathrm{Hom}(U(1), SU(2)) / SU(2)$.
  2. Proposition 4.3 (line 436) states that the axial homogeneous $SU(2)$ moduli space
     $\mathcal{M}^{\mathrm{ax}}$ has countable connected components, **each** diffeomorphic to
     $\mathbb{R}$.
- **Note**:
  1. The Weyl element $w = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr) \in
     SU(2)$ satisfies $w \mu_n(z) w^{-1} = \mu_{-n}(z)$ for all $z \in U(1)$, so $[\mu_n] =
     [\mu_{-n}]$ in $\mathrm{Hom}(U(1), SU(2)) / SU(2)$ and the conjugacy classes are indexed by
     $\mathbb{N}$ ($n \ge 0$), not $\mathbb{Z}$.
  2. On pairs $(\mu_n, \Lambda)$, conjugation by $w$ acts simultaneously on the torus weight and on
     the Cartan axis via $(n, c) \mapsto (-n, -c)$. For **every $n \ge 1$**, this identifies the
     $+n$ and $-n$ branches, leaving a single connected component homeomorphic (and smoothly
     diffeomorphic) to $\mathbb{R}$ (`c ∈ ℝ` is $SU(2)$-invariant because the stabilizer of $\mu_n$
     in $SU(2)$ for $n \ge 1$ is the maximal torus $T \cong U(1)$, which fixes the Cartan axis with
     $+1$ orientation). At the **trivial spin lift $n = 0$** ($\mu_0 = 1$), however,
     $\mathrm{Ad}_{\mu_0(z)} = I_3$ for all $z \in U(1)$, so equivariant maps $\Lambda$ form a
     $3$-dimensional space (arbitrary first column $v \in \mathbb{R}^3$ and zero second/third
     columns) and the $SU(2)$-stabilizer of $\mu_0 = 1$ is all of $SU(2)$, acting on $v \in
     \mathbb{R}^3$ as $SO(3)$. The $n = 0$ connected component is therefore
     $\mathbb{R}^3 / SO(3) \simeq_{\mathrm{top}} \mathbb{R}_{\ge 0} = [0, \infty)$, which has a
     boundary point at $0$ and is **not** homeomorphic to $\mathbb{R}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2507_06104.axialSU2Lift_conj_weylElement` and
    `Papers.arxiv_2507_06104.not_injective_axialSU2Lift_quotient` (`AxialSpinModuli.lean`):
    refutes injectivity of $\mathbb{Z} \to \mathrm{Hom}_{\mathrm{cts}}(U(1), SU(2)) / SU(2)$.
  - `Papers.arxiv_2507_06104.connectedComponentZeroHomeomorphNonneg`,
    `Papers.arxiv_2507_06104.not_nonempty_nonneg_homeomorph_real`, and
    `Papers.arxiv_2507_06104.not_forall_connectedComponent_axialSU2Moduli_homeomorph_real`
    (`AxialSpinModuli.lean`): proves that the $n = 0$ connected component is homeomorphic to
    $\mathbb{R}_{\ge 0}$ and refutes universal homeomorphism of every connected component to
    $\mathbb{R}$.
- **Sharp amended theorems**:
  - `Papers.arxiv_2507_06104.axialSU2ConjugacyEquivNat` (`AxialSpinModuli.lean`):
    $\mathrm{Hom}_{\mathrm{cts}}(U(1), SU(2)) / SU(2) \simeq \mathbb{N}$.
  - `Papers.arxiv_2507_06104.axialContinuousSU2ModuliHomeomorph` and
    `Papers.arxiv_2507_06104.axialPosNegSU2ModuliHomeomorph` (`AxialSpinModuli.lean`):
    $\mathcal{M}^{\mathrm{ax}}_- \simeq_{\mathrm{top}} \mathcal{M}^{\mathrm{ax}}_+
    \simeq_{\mathrm{top}} \mathbb{R}_{\ge 0} \oplus (\mathbb{N}_{\ge 1} \times \mathbb{R})$.
  - `Papers.arxiv_2507_06104.axialSU2ModuliConnectedComponentsEquivNat` (`AxialSpinModuli.lean`):
    $\pi_0(\mathcal{M}^{\mathrm{ax}}_+) \simeq \mathbb{N}$.
  - `Papers.arxiv_2507_06104.connectedComponent_axialSU2Moduli_homeomorph_real_of_pos` and
    `Papers.arxiv_2507_06104.axialPosSectorHomeomorph` (`AxialSpinModuli.lean`): for every
    $q \in \mathcal{M}^{\mathrm{ax}}_+$ with nontrivial spin lift ($1 \le \mathrm{axialModuliDegree}(q)$,
    non-vacuity witness `axialModuliDegree_std_pos`), $\mathrm{connectedComponent}(q)
    \simeq_{\mathrm{top}} \mathbb{R}$.

---

### 4. Bianchi Singular-Stratum Obstruction to a Global Gauge-Fixing Section (`paper.tex:517`)

- **Source location**: Section 6, Conclusion (`paper.tex`, line 517,
  `arXiv:2507.06104v1`).
- **Source statement**: Summarizing all three symmetry classes, the Conclusion states that
  contractibility of $\mathcal{A}^G / \mathcal{G}^G$ implies that the projection
  $\mathcal{A}^G \to \mathcal{A}^G / \mathcal{G}^G$ is a trivial fiber bundle and therefore admits
  a global gauge-fixing section without topological obstructions.
- **Note**: Contractibility of the base implies bundle triviality only for genuine
  locally-trivial principal/fiber bundles (where stabilizers are constant). In the isotropic
  ($\mathcal{G}^{\mathrm{iso}} = \{1\}$) and axial ($\mathbb{R} \times \mathbb{C} \to \mathbb{R}
  \times \mathbb{R}_{\ge 0}$) cases, explicit global continuous gauge-fixing sections do exist even
  across the axial boundary. In the Bianchi case, however, $\mathcal{G}^G \cong SO(3)$ acts on
  $\mathcal{A}^G \cong M(3, \mathbb{R})$ by left multiplication: the stabilizer is $\{I_3\}$ on the
  dense open chambers $\{\det \ne 0\}$, jumps to $O(1)$-type half-turns/circles on rank $\le 1$,
  and is all of $SO(3)$ at $0$. Moreover, if a global continuous section $s: M(3, \mathbb{R}) /
  SO(3) \to M(3, \mathbb{R})$ existed, comparing $s([\Lambda])$ with $+\sqrt{\Lambda^{\mathsf{T}}
  \Lambda}$ on $\{\det > 0\}$ and with $-\sqrt{\Lambda^{\mathsf{T}} \Lambda}$ on $\{\det < 0\}$
  along a family degenerating through a rank-$2$ matrix $\mathrm{diag}(1, 0, 1)$ produces a
  null-homotopic loop in $SO(3)$ lifting to a path from $+I_2$ to $-I_2$ in $SU(2)$ along a single
  quarter-turn circle, contradicting $\pi_1(SO(3)) \cong \mathbb{Z}/2\mathbb{Z}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2507_06104.not_exists_continuous_section_matrixQuotientSO3`
    (`SectionObstruction.lean`): proves `¬ ∃ s : MatrixQuotientSO3 → Matrix (Fin 3) (Fin 3) ℝ, Continuous s ∧ ∀ q, ⟦s q⟧ = q`.
  - `Papers.arxiv_2507_06104.not_exists_global_trivialization_matrixQuotientSO3`
    (`SectionObstruction.lean`): proves there is no fiber-preserving homeomorphism between
    $M(3, \mathbb{R})$ and $\mathrm{MatrixQuotientSO3} \times F$ over $\mathrm{MatrixQuotientSO3}$
    for any nonempty space $F$.
- **Sharp amended theorems**:
  - `Papers.arxiv_2507_06104.exists_continuous_section_isotropic` and
    `Papers.arxiv_2507_06104.exists_continuous_section_axial` (`SectionObstruction.lean`):
    global continuous gauge-fixing sections exist on the full isotropic and axial moduli spaces.
  - `Papers.arxiv_2507_06104.exists_continuous_section_posChamber` and
    `Papers.arxiv_2507_06104.exists_continuous_section_negChamber` (`SectionObstruction.lean`):
    on each open maximal-rank chamber $\{q \mid \det(q) > 0\}$ and $\{q \mid \det(q) < 0\}$ (where
    the $SO(3)$-action is free, non-vacuity witnesses $\llbracket I_3 \rrbracket$ and
    $\llbracket -I_3 \rrbracket$), explicit global continuous gauge-fixing sections (`posSqrtQuotient`
    and `-posSqrtQuotient`) exist.

## Source & Attribution

- **Title**: Moduli space of spin connections on three-dimensional homogeneous spaces
- **Authors**: Matteo Bruno, Gabriele Peluso
- **Copyright**: Copyright © 2025 Matteo Bruno, Gabriele Peluso (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2507.06104 (`arXiv:2507.06104v1`, `paper.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties or conditions of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_06104.lean` and
  `Papers/arxiv_2507_06104/*.lean`) and accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2507.06104v1`, translating the mathematical
  definitions, propositions, and proofs into Lean 4 and incorporating formalization repairs for
  statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

The paper studies the moduli space $\mathcal{A}^G / \mathcal{G}^G$ of homogeneous
metric-compatible principal $SO(3)$-connections (and, when a homogeneous spin structure exists,
homogeneous spin connections) alongside the moduli space $\mathcal{M}$ of homogeneous $SU(2)$
connections on connected oriented $3$-dimensional Riemannian homogeneous spaces $M \cong G / H$
across the three symmetry classes classified by isotropy dimension:

1. **Simply transitive / Bianchi spaces ($\dim H = 0$, Section 3)**: On any $3$-dimensional Lie
   group $G$ with left-invariant metric and orientation, a homogeneous spin structure exists and is
   unique up to equivariant bundle isomorphism; $\mathcal{G}^G \cong SO(3)$ (and
   $\mathcal{G}^G_{\mathrm{spin}} \cong SU(2)$), and both $\mathcal{A}^G / \mathcal{G}^G$ and
   $\mathcal{M}$ identify with $M(3, \mathbb{R}) / SO(3) \simeq_{\mathrm{top}} \mathbb{R}^6$.
2. **Axially symmetric spaces ($H \cong U(1)$, Section 4)**: For the model axial space
   $(U(1) \ltimes \mathbb{R}^3) / U(1)$, $\mathcal{G}^{\mathrm{ax}} \cong U(1)$ and
   $\mathcal{A}^{\mathrm{ax}} / \mathcal{G}^{\mathrm{ax}} \simeq_{C^\infty}
   \mathbb{R} \times \mathbb{R}_{\ge 0} \simeq_{C^\infty} \mathbb{H}^2$ is a contractible smooth
   $2$-manifold with boundary admitting an explicit global gauge-fixing section. By contrast,
   $\mathcal{M}^{\mathrm{ax}}_{\pm} \simeq_{\mathrm{top}} \mathbb{R}_{\ge 0} \amalg
   (\mathbb{N}_{\ge 1} \times \mathbb{R})$ has countably infinitely many connected components: one
   closed half-line $\mathbb{R}_{\ge 0}$ at the trivial spin lift ($n = 0$) and one real line
   $\mathbb{R}$ for each nontrivial spin degree $n \ge 1$.
3. **Isotropic spaces ($H \cong SO(3)$, Section 5)**: Every nontrivial continuous endomorphism of
   $SO(3)$ is an inner automorphism, every continuous homomorphism $SO(3) \to SU(2)$ is trivial,
   $\mathcal{G}^{\mathrm{iso}} \cong \{1\}$, $\mathcal{A}^{\mathrm{iso}} / \mathcal{G}^{\mathrm{iso}}
   \simeq_{C^\infty} \mathbb{R}$, and $\mathcal{M}^{\mathrm{iso}}$ is a single point.
4. **Gauge-fixing sections and obstructions (Section 6)**: Global continuous gauge-fixing sections
   exist in the isotropic and axial cases and on each open maximal-rank chamber $\{\det > 0\}$ and
   $\{\det < 0\}$ of the Bianchi moduli space, whereas jumping stabilizers across $\{\det = 0\}$
   obstruct any global continuous section $M(3, \mathbb{R}) / SO(3) \to M(3, \mathbb{R})$.

All results, counterexamples, and amended statements are proved under standard Lean axioms.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2507_06104.lean` | Top-level umbrella module exporting all 14 submodules |
| `Papers/arxiv_2507_06104/HomogeneousPrincipal.lean` | Principal $K$-connections, equivariant $G$-actions, isotropy homomorphisms, and Wang's bijection (`wangEquiv`) on reductive homogeneous spaces |
| `Papers/arxiv_2507_06104/InvariantGauge.lean` | $G$-invariant gauge group $\mathcal{G}^G$, centralizer isomorphism (`invariantGaugeGroupMulEquivCentralizer`), and orbit quotient reduction (`wangOrbitQuotientCentralizerEquiv`) |
| `Papers/arxiv_2507_06104/SpinStructures.lean` | Principal $2$-sheeted spin structures (`SpinStructure`), homogeneous spin structures (`HomogeneousSpinStructure`), and connection pullback (`spinConnectionPullback`) |
| `Papers/arxiv_2507_06104/SpinModuli.lean` | Double cover $SU(2) \to SO(3)$, equivariant Lie algebra isomorphisms $\mathfrak{su}(2) \cong \mathfrak{so}(3) \cong \mathbb{R}^3$, and homogeneous $SU(2)$ moduli spaces (`HomogeneousSU2Moduli`, `ContinuousHomogeneousSU2Moduli`) |
| `Papers/arxiv_2507_06104/PolarConeQuotient.lean` | Polar decomposition, rank-by-rank $SO(3)$-orbit/stabilizer analysis, and signed semidefinite cone quotient $(\mathcal{C}_+ \cup \mathcal{C}_-)/{\sim} \simeq M(3, \mathbb{R})/SO(3)$ (`polarConeQuotientEquiv`) |
| `Papers/arxiv_2507_06104/BianchiModuli.lean` | Polar-determinant coordinates, rank/algebraic filtration isomorphism (`bianchiModuliHomeomorph_image_stratum`), $\mathrm{min}(A)$ sign counterexample and repair (`paperMinCoeff_stratum_one_eq_zero_iff`, `charPolySecondCoeff`), and homeomorphism $M(3, \mathbb{R}) / SO(3) \simeq_{\mathrm{top}} \mathbb{R}^6$ (`bianchiModuliHomeomorphFin6`) |
| `Papers/arxiv_2507_06104/BianchiReduction.lean` | Bianchi Lie groups, left-invariant metrics and orientations, oriented frame bundle trivialization, and existence/uniqueness of homogeneous spin structures |
| `Papers/arxiv_2507_06104/BianchiSpinModuli.lean` | Fiber conjugation law, Bianchi invariant gauge group $\mathcal{G}^G \cong SO(3)$, spin lifting bijection, and $\mathcal{A}^G / \mathcal{G}^G \simeq \mathcal{M} \simeq_{\mathrm{top}} \mathbb{R}^6$ |
| `Papers/arxiv_2507_06104/AxialIsotropy.lean` | Axial isotropy embeddings $\lambda_{\pm} : U(1) \to SO(3)$, coordinate half-turn conjugacy in $SO(3)$, classification of faithful $U(1) \to SO(3)$ homomorphisms, and $3$-dimensional axial Wang subspace |
| `Papers/arxiv_2507_06104/AxialConnections.lean` | Axial Euclidean space $U(1) \ltimes \mathbb{R}^3$, $\mathcal{G}^{\mathrm{ax}} \cong U(1)$, $\mathcal{A}^{\mathrm{ax}} / \mathcal{G}^{\mathrm{ax}} \simeq_{C^\infty} \mathbb{R} \times \mathbb{R}_{\ge 0} \simeq_{C^\infty} \mathbb{H}^2$, contractibility, and global section |
| `Papers/arxiv_2507_06104/AxialSpinModuli.lean` | Weyl conjugacy $\mathrm{Hom}_{\mathrm{cts}}(U(1), SU(2)) / SU(2) \simeq \mathbb{N}$, $\mathcal{M}^{\mathrm{ax}}_+ \simeq_{\mathrm{top}} \mathbb{R}_{\ge 0} \amalg (\mathbb{N}_{\ge 1} \times \mathbb{R})$, $n = 0$ counterexample, sharp $n \ge 1$ Proposition 4.3, and $\mathcal{A}^{\mathrm{ax}} / \mathcal{G}^{\mathrm{ax}} \not\simeq_{\mathrm{top}} \mathcal{M}^{\mathrm{ax}}_+$ |
| `Papers/arxiv_2507_06104/IsotropicGroup.lean` | Simplicity of $SO(3)$, triviality of $\mathrm{Hom}(SO(3), SU(2))$, and $\mathrm{Aut}_{\mathrm{cts}}(SO(3)) = \mathrm{Inn}(SO(3))$ |
| `Papers/arxiv_2507_06104/IsotropicModuli.lean` | Isotropic Euclidean space $SO(3) \ltimes \mathbb{R}^3$, $\mathcal{G}^{\mathrm{iso}} \cong \{1\}$, $\mathcal{A}^{\mathrm{iso}} / \mathcal{G}^{\mathrm{iso}} \simeq_{C^\infty} \mathbb{R}$, and uniqueness of $\mathcal{M}^{\mathrm{iso}}$ |
| `Papers/arxiv_2507_06104/SectionObstruction.lean` | Global sections in isotropic, axial, and open Bianchi chambers $\{\det > 0\}$ / $\{\det < 0\}$, isotropic comparison $\mathbb{R} \not\simeq_{\mathrm{top}} \mathcal{M}^{\mathrm{iso}}$, and Bianchi global-section obstruction |

## Paper-to-Lean Correspondence

| Paper Reference (`paper.tex`) | Mathematical Content | Primary Lean Declarations (`namespace Papers.arxiv_2507_06104`) |
|:--- |:--- |:--- |
| Section 2, Theorem 2.1 (`lines 120–142`) | Wang's classification of $G$-invariant connections on reductive homogeneous spaces | `wangEquiv`, `wangSubmodule` |
| Section 2, Eq. (2.2) (`lines 159–163`) | Invariant gauge group $\mathcal{G}^G \cong Z_K(\lambda(H))$ and moduli quotient | `invariantGaugeGroupMulEquivCentralizer`, `wangOrbitQuotientCentralizerEquiv` |
| Section 2 (`lines 146–157`) | Spin structures, homogeneous spin structures, and spin connection pullback | `SpinStructure`, `HomogeneousSpinStructure`, `SpinStructure.spinConnectionPullback` |
| Section 2 & Subsection 2.1 (`lines 166–195`) | Double cover $SU(2) \to SO(3)$, $\mathfrak{su}(2) \cong \mathfrak{so}(3) \cong \mathbb{R}^3$, and homogeneous $SU(2)$ moduli space $\mathcal{M}$ | `isDoubleCover_su2ToSO3`, `su2ToSo3LieEquiv`, `soThreeLieAlgebraEquiv`, `HomogeneousSU2Moduli`, `ContinuousHomogeneousSU2Moduli` |
| Section 3, Remark (`lines 197–206`) | Bianchi frame bundle trivialization and existence/uniqueness of homogeneous spin structure | `bianchiOrientedFrameBundleHomeomorph`, `bianchiHomogeneousSpinStructure`, `bianchi_homogeneousSpinStructure_lift_unique`, `bianchi_homogeneousSpinStructure_equiv` |
| Section 3, Prop. 3.1 (`lines 209–223`) | Bianchi invariant gauge group $\mathcal{G}^G \cong SO(3)$ (and spin $\mathcal{G}^G \cong SU(2)$) | `invariantGauge_basepoint_conjugation`, `bianchiInvariantGaugeMulEquivSO3`, `bianchiSpinInvariantGaugeMulEquivSU2` |
| Section 3, Prop. 3.2 (`lines 229–265`) | Bijection of invariant metric/spin connections and $\mathcal{A}^G / \mathcal{G}^G \simeq \mathcal{M} \simeq M(3, \mathbb{R})/SO(3)$ | `bianchiSpinPullbackEquiv`, `bianchiConnectionsOrbitEquivMatrixQuotientSO3`, `bianchiModuliEquivHomogeneousSU2Moduli`, `bianchiContinuousSU2ModuliHomeomorphMatrixQuotientSO3` |
| Section 3, Lemma 3.3 (`lines 269–289`) | Polar decomposition, rank-by-rank stabilizer analysis, and cone quotient $(\mathcal{C}_+ \cup \mathcal{C}_-)/{\sim} \simeq M(3, \mathbb{R})/SO(3)$ | `polarConeQuotientEquiv`, `posSqrtMulSelf_ne_neg_and_same_orbit_of_rank_eq_two`, `stabilizer_mulEquiv_specialOrthogonal_fin_two_of_rank_eq_one` |
| Section 3, Prop. 3.4 & Cor. 3.5 (`lines 291–364`) | Stratified isomorphism $M(3, \mathbb{R}) / SO(3) \simeq_{\mathrm{top}} \mathrm{Sym}_0(\mathbb{R}^3) \times \mathbb{R} \simeq_{\mathrm{top}} \mathbb{R}^6$, $\mathrm{min}(A)$ sign note, and contractibility | `bianchiModuliHomeomorph`, `bianchiModuliHomeomorph_image_stratum`, `paperMinCoeff_stratum_one_eq_zero_iff`, `bianchiModuliHomeomorphFin6`, `bianchiContinuousSU2ModuliHomeomorphFin6`, `contractibleSpace_matrixQuotientSO3`, `subsingleton_homotopyGroup_matrixQuotientSO3` |
| Section 4 (`lines 366–388`) | Axial isotropy embeddings $\lambda_{\pm} : U(1) \to SO(3)$, $SO(3)$-conjugacy classification, and axial Wang subspace $\mathcal{A}^{\mathrm{ax}}$ | `axialIsoPos`, `axialIsoNeg`, `axialIsoPos_conj_coordinateHalfTurn`, `exists_conj_eq_axialIsoPos_of_injective`, `axialWangSubmodule` |
| Section 4, Prop. 4.1 (`lines 390–400`) | Axial invariant gauge group $\mathcal{G}^{\mathrm{ax}} \cong U(1)$ | `axialInvariantGaugeMulEquivCircle` |
| Section 4, Prop. 4.2 (`lines 402–418`) | $\mathcal{A}^{\mathrm{ax}} / \mathcal{G}^{\mathrm{ax}} \simeq_{C^\infty} \mathbb{R} \times \mathbb{R}_{\ge 0} \simeq_{C^\infty} \mathbb{H}^2$, contractibility, and global section | `axialModuliHomeomorph`, `axialModuliDiffeomorphHalfSpace2`, `axialModuliDiffeomorphRealProdNonneg`, `isManifold_axialModuli`, `contractibleSpace_axialModuli`, `axialModuliSection` |
| Section 4, Eq. (4.2) & Prop. 4.3 (`lines 423–473`) | Axial spin lifts $\mathrm{Hom}_{\mathrm{cts}}(U(1), SU(2)) / SU(2) \simeq \mathbb{N}$, global decomposition of $\mathcal{M}^{\mathrm{ax}}_{\pm}$, and $\mathcal{A}^{\mathrm{ax}} / \mathcal{G}^{\mathrm{ax}} \not\simeq_{\mathrm{top}} \mathcal{M}^{\mathrm{ax}}_+$ | `axialSU2ConjugacyEquivNat`, `axialContinuousSU2ModuliHomeomorph`, `axialPosNegSU2ModuliHomeomorph`, `axialSU2ModuliConnectedComponentsEquivNat`, `connectedComponent_axialSU2Moduli_homeomorph_real_of_pos`, `not_nonempty_axialModuli_homeomorph_su2Moduli` |
| Section 5, Lemma 5.1 (`lines 475–491`) | Simplicity/automorphisms of $SO(3)$ and $\mathcal{G}^{\mathrm{iso}} \cong \{1\}$ | `isSimpleGroup_so3`, `exists_conj_eq_id_of_continuousMonoidHom_so3_ne_one`, `exists_basepoint_isotropyHom_eq`, `isotropicInvariantGaugeMulEquivUnit` |
| Section 5, Prop. 5.2 (`lines 492–497`) | $\mathcal{A}^{\mathrm{iso}} / \mathcal{G}^{\mathrm{iso}} \simeq_{C^\infty} \mathbb{R}$ and contractibility | `isotropicModuliHomeomorphReal`, `isotropicModuliDiffeomorphReal`, `isManifold_isotropicModuli`, `contractibleSpace_isotropicModuli` |
| Section 5, Prop. 5.3 (`lines 498–508`) | $\mathrm{Hom}(SO(3), SU(2)) = \{1\}$, uniqueness of $\mathcal{M}^{\mathrm{iso}}$, and $\mathcal{A}^{\mathrm{iso}} / \mathcal{G}^{\mathrm{iso}} \not\simeq_{\mathrm{top}} \mathcal{M}^{\mathrm{iso}}$ | `isotropic_su2_hom_eq_one`, `uniqueContinuousHomogeneousSU2ModuliOfNeOne`, `not_nonempty_isotropicModuli_homeomorph_su2Moduli` |
| Section 6 (`lines 510–517`) | Global gauge-fixing sections vs. Bianchi singular-stratum obstruction | `exists_continuous_section_isotropic`, `exists_continuous_section_axial`, `exists_continuous_section_posChamber`, `exists_continuous_section_negChamber`, `not_exists_continuous_section_matrixQuotientSO3`, `not_exists_global_trivialization_matrixQuotientSO3` |
