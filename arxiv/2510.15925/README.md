# Formalization of `arXiv:2510.15925v1` (*Continuous Group of Transformations*)

## Formalization Notes

Source: Aleks Kleyn, *Continuous Group of Transformations*, `arXiv:2510.15925v1` (compiled English text `Lie2025.English.tex`).

All seven discrepancies below occur in compiled statements of `arXiv:2510.15925v1`, are locally repairable while preserving all downstream chapters, and have both compiling counterexamples in `Papers/arxiv-2510.15925/ErrataCounterexamples.lean` and sharp amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Tensor product vs. categorical product of modules (Chapter 3, §3.3)

- **Source location**: `Stmt.Module.English.tex:6629-6637` (`\DefTheorem{Tensor Product of Modules}`), invoked at `Linear.2025.Eq.tex:7` (`\ShowTheorem{Tensor Product of Modules}`).
- **Source claim**: In the category $\mathcal{M}$ of modules over a commutative ring $D$ with $D$-linear maps as morphisms, the categorical product exists and is called the tensor product.
- **Note**: In $\mathrm{Mod}_D$ with $D$-linear morphisms, the categorical product of $V_1, V_2$ is the Cartesian product $V_1 \times V_2$, whereas the tensor product $V_1 \otimes_D V_2$ is the universal object for $D$-bilinear maps. Over $D = \mathbb{R}$ with $V_1 = V_2 = \mathbb{R}$, $\dim_{\mathbb{R}}(\mathbb{R} \otimes_{\mathbb{R}} \mathbb{R}) = 1 \neq 2 = \dim_{\mathbb{R}}(\mathbb{R} \times \mathbb{R})$, so $\mathbb{R} \otimes_{\mathbb{R}} \mathbb{R}$ is neither isomorphic to $\mathbb{R} \times \mathbb{R}$ nor a categorical product of $\mathbb{R}$ and $\mathbb{R}$ in $\mathrm{Mod}_{\mathbb{R}}$.
- **Counterexamples**: `Papers.arxiv_2510_15925.tensorProduct_not_linearEquiv_prod_real` and `Papers.arxiv_2510_15925.tensorProduct_not_categorical_product_real` (`ErrataCounterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2510_15925.prod_universal` (categorical product universal property of $V_1 \times V_2$ for linear maps) and `Papers.arxiv_2510_15925.tensorProduct_universal` (universal property of $V_1 \otimes_D V_2$ for bilinear maps), in `LinearAlgebra.lean`.

### 2. Existence of a unit in nonassociative division algebras (Chapter 3, §3.4)

- **Source location**: `Vector.Space.2020.Stmt.English.tex:1723-1734` (`\DefTheorem{division algebra has unit}`), invoked at `Linear.2025.Eq.tex:39` (`\ProveTheorem{division algebra has unit}`).
- **Source claim**: Every division $D$-algebra $A$ has a unit, arguing that $a x = a$ has a solution for each $a \in A$.
- **Note**: Without associativity, the solution $x$ to $a x = a$ can depend on $a$, so a nonassociative division algebra need not possess a left or right unit. On $\mathbb{C}$ viewed as a 2-dimensional $\mathbb{R}$-vector space with conjugate multiplication $x \star y = \overline{x}\,\overline{y}$, every equation $a \star x = b$ and $y \star a = b$ ($a \neq 0$) has a unique solution, yet no $e \in \mathbb{C}$ satisfies $e \star a = a$ (or $a \star e = a$) for all $a \in \mathbb{C}$.
- **Counterexamples**: `Papers.arxiv_2510_15925.conjComplex_isDivisionAlgebra`, `Papers.arxiv_2510_15925.conjComplex_no_left_unit`, and `Papers.arxiv_2510_15925.conjComplex_no_right_unit` (`ErrataCounterexamples.lean`).
- **Formalized statement**: Under associativity and nontriviality, a unique two-sided unit exists: `Papers.arxiv_2510_15925.existsUnique_one_of_isDivisionAlgebra` (`LinearAlgebra.lean`).

### 3. Base ring of a division $D$-algebra need not be a field (Chapter 3, §3.4)

- **Source location**: `Vector.Space.2020.Stmt.English.tex:1736-1750` (`\DefTheorem{division D algebra, ring D is the field}`), invoked at `Linear.2025.Eq.tex:41` (`\ProveTheorem{division D algebra, ring D is the field}`).
- **Source claim**: If a $D$-algebra $A$ is a division algebra, then the base ring $D$ is a field and embeds into the center of $A$.
- **Note**: The base ring $D$ need not be a field: $A = \mathbb{Q}$ is a commutative, associative, unital division $\mathbb{Z}$-algebra, while $D = \mathbb{Z}$ is not a field.
- **Counterexamples**: `Papers.arxiv_2510_15925.rat_isDivisionAlgebra_over_int`, `Papers.arxiv_2510_15925.int_not_isField`, `Papers.arxiv_2510_15925.divisionAlgebra_baseRing_need_not_be_field`, and `Papers.arxiv_2510_15925.rat_over_int_divisionAlgebra_center_witness` (`ErrataCounterexamples.lean`).
- **Amended statements**: Over any commutative ring $D$ (`[CommRing D]`) with effective scalar action (`IsEffectiveModule D A`, Kleyn's standing hypothesis from §3.1), $d \mapsto d \cdot 1_A$ injects $D$ into the center of $A$ (`Papers.arxiv_2510_15925.scalarCenterHom_injective`), and when $A$ is a unital division $D$-algebra, $D$ is an integral domain (`Papers.arxiv_2510_15925.noZeroDivisors_of_isDivisionAlgebra`, in `LinearAlgebra.lean`).

### 4. Unit-multiplication norm rescaling when $\|\ast\|_1 = 0$ (Chapter 4, §4.1)

- **Source location**: `Stmt.Derivative.English.tex:439-448` (`\DefTheorem{there exists equivalent norm |*|=1}`), invoked at `Preliminary.Calculus.Eq.tex:27` (`\ShowTheorem{there exists equivalent norm |*|=1}`).
- **Source claim**: If a normed $D$-algebra $A$ has norm $\|\cdot\|_1$ whose multiplication operator norm satisfies $\|\ast\|_1 \neq 1$, then $\|x\|_2 = \|\ast\|_1 \|x\|_1$ is an equivalent norm with $\|\ast\|_2 = 1$.
- **Note**: When the bilinear multiplication is identically zero (for example, $\mathbb{R}$ with zero multiplication), $\|\ast\|_1 = 0 \neq 1$, so $\|x\|_2 = 0$ fails positivity and is not a norm; moreover, no equivalent norm can yield operator norm $1$ for the zero bilinear map.
- **Counterexamples**: `Papers.arxiv_2510_15925.zeroMul_opNorm_ne_one`, `Papers.arxiv_2510_15925.rescaledNorm_zeroMul_eq_zero`, `Papers.arxiv_2510_15925.rescaledNorm_zeroMul_not_norm`, and `Papers.arxiv_2510_15925.no_equivalent_norm_unit_zeroMul` (`ErrataCounterexamples.lean`).
- **Amended statements**: Under the sharp hypothesis $0 < \|\ast\|_1$ (automatic for every nontrivial unital normed algebra by `Papers.arxiv_2510_15925.normedAlgebra_mul_opNorm_pos`), rescaling gives an equivalent norm with $\|\ast\|_2 = 1$: `Papers.arxiv_2510_15925.rescaledNorm_mul_opNorm_eq_one` and `Papers.arxiv_2510_15925.exists_equivalent_unit_mul_norm` (`BanachCalculus.lean`).

### 5. Pointwise directional vs. Fréchet differentiability (Chapter 4, §4.2)

- **Source location**: `Stmt.Derivative.English.tex:825-831` (`\DefTheorem{derivative, representation in algebra}`), invoked at `Preliminary.Calculus.Eq.tex:78` (`\ShowTheorem{derivative, representation in algebra}`).
- **Source claim**: The Fréchet derivative definition is equivalent to the pointwise directional limit $\lim_{t \to 0} t^{-1}(f(x + t a) - f(x)) = L(a)$ for each direction $a$.
- **Note**: Pointwise directional convergence along every line through $x$ does not even imply continuity at $x$, hence does not imply Fréchet differentiability. On the real Banach algebra $\mathbb{R}^2$, the parabola indicator $f(x, y) = 1$ if $y = x^2$ and $x \neq 0$, and $0$ otherwise, has directional derivative $0$ along every line through $(0, 0)$, yet is discontinuous and not Fréchet differentiable at $(0, 0)$.
- **Counterexamples**: `Papers.arxiv_2510_15925.parabolaIndicator_directional_tendsto_zero`, `Papers.arxiv_2510_15925.parabolaIndicator_not_continuousAt_zero`, and `Papers.arxiv_2510_15925.parabolaIndicator_not_hasFDerivAt_zero` (`ErrataCounterexamples.lean`).
- **Amended statements**: Fréchet differentiability implies pointwise directional convergence (`Papers.arxiv_2510_15925.tendsto_directional_of_hasFDerivAt`), and equivalence holds when directional convergence is uniform on the unit ball (`Papers.arxiv_2510_15925.hasFDerivAt_iff_uniform_directional`), in `BanachCalculus.lean`.

### 6. Primal-frame vs. dual-coframe anholonomity condition (Chapter 5, §5.2)

- **Source location**: `Stmt.Fiber.English.tex:472-485` (`\DefDefinition{anholonomity object of manifold}`) and `Stmt.Fiber.Eq.tex:655-672` (`\AddEquation{anholonomity object}`, `anholonomity object=0 1`), invoked at `Stmt.Fiber.Eq.tex:216`.
- **Source claim**: Defining $\omega^i{}_{kl} = \partial e^i_k / \partial x^l - \partial e^i_l / \partial x^k$ from the primal frame coefficients $e^i_k$, if $\omega^i{}_{kl} = 0$ then there exists a chart in which the reference frame is a coordinate reference frame.
- **Note**: Vanishing curl of the primal frame matrix $e^i_k$ does not imply that the frame vector fields commute or that the dual coframe $e_i{}^k = (e^{-1})_i{}^k$ is closed. On the open half-plane $U = \{(x, y) \in \mathbb{R}^2 \mid 1 + y > 0\}$, the smooth reference frame $e_0 = (1 + y)\partial_x$, $e_1 = x\partial_x + \partial_y$ satisfies $\omega^i{}_{kl} \equiv 0$ identically on $U$, yet its dual-coframe exterior derivative is nonzero at $(0, 1) \in U$, so it is not a coordinate frame on any open neighborhood of $(0, 1)$.
- **Counterexamples**: `Papers.arxiv_2510_15925.anholonomityCounterexFrame_anholonomity_eq_zero`, `Papers.arxiv_2510_15925.anholonomityCounterexFrame_coframeAnholonomity_ne_zero`, and `Papers.arxiv_2510_15925.anholonomityCounterexFrame_not_isCoordinateFrame` (`ErrataCounterexamples.lean`).
- **Amended statements**: Vanishing of the dual-coframe anholonomity tensor (equivalently, pairwise commutation of the frame vector fields) is necessary and locally sufficient for a coordinate frame: `Papers.arxiv_2510_15925.coframeAnholonomity_eq_zero_of_isCoordinateFrame`, `Papers.arxiv_2510_15925.isCoordinateFrame_of_coframeAnholonomity_zero`, and `Papers.arxiv_2510_15925.isCoordinateFrame_of_lieBracket_zero` (`TangentFrames.lean`).

### 7. $c$-dependence of the unsymmetrized structure term $R^c{}_{tq}$ (Chapter 6, §§6.2–6.3)

- **Source location**: `Stmt.Lie.English.tex:189-194` (`\DefText[1]{intro shift 2025 09}`) and `Stmt.Lie.Eq.tex:995-1002` (`\AddEq[1]{Lie Diff Eq 01 9}`), invoked at `Lie.Group.25.English.tex:18, 26`.
- **Source claim**: Because the right-hand side of equation `Lie Diff Eq 01 8` does not depend on $c$, the unsymmetrized expression $R^c{}_{tq}(c) = \lambda^c_k(c) \circ (\partial \psi^k_t(c) / \partial c^p) \circ \psi^p_q(c)$ (`Lie Diff Eq 01 9`) is independent of $c$.
- **Note**: Only the antisymmetrized structure bracket $C^c{}_{tq}(c) = R^c{}_{tq}(c) - R^c{}_{qt}(c)$ is independent of $c$; the unsymmetrized term $R^c{}_{tq}(c)$ depends on $c$ even on a 1-dimensional commutative smooth real Lie group. Pulling back $(\mathbb{R}, +)$ along $x \mapsto \sinh x$ gives a global $C^\infty$ coordinate Lie group on $\mathbb{R}$ (`a * b = \mathrm{arsinh}(\sinh a + \sinh b)`) with $R_R(0) = 0 \neq -\sinh(1)/\cosh^2(1) = R_R(1)$ (and likewise $R_L(0) \neq R_L(1)$).
- **Counterexamples**: `Papers.arxiv_2510_15925.sinhCoordLieGroup_structureTermR_zero`, `Papers.arxiv_2510_15925.sinhCoordLieGroup_structureTermR_one`, `Papers.arxiv_2510_15925.sinhCoordLieGroup_structureTermR_ne`, and `Papers.arxiv_2510_15925.sinhCoordLieGroup_structureTermL_ne` (`ErrataCounterexamples.lean`).
- **Amended statements**: The antisymmetrized structure brackets `structureBracketR` and `structureBracketL` are constant across the Lie group domain and govern both the Lie derivative closure of invariant vector fields and the Lie algebras $\mathfrak{g}_R, \mathfrak{g}_L$: `Papers.arxiv_2510_15925.structureBracketR_const`, `Papers.arxiv_2510_15925.structureBracketL_const`, and `Papers.arxiv_2510_15925.lieAlgebraLEquivGroupLieAlgebra` (`InvariantVectorFields.lean`).

## Source & Attribution

- **Title**: *Continuous Group of Transformations*
- **Author(s)**: Aleks Kleyn
- **Copyright**: Copyright © 2025 Aleks Kleyn
- **Source**: https://arxiv.org/abs/2510.15925 (`arXiv:2510.15925v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of the compiled English text (`Lie2025.English.tex`; the source archive also ships a parallel Russian edition `Lie2025.Russian.tex`) of Aleks Kleyn, *Continuous Group of Transformations* (`arXiv:2510.15925v1`). All declarations live inside `namespace Papers.arxiv_2510_15925`, are exported by `Papers/arxiv-2510.15925.lean`, and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Seven locally repairable discrepancies found in compiled statements of `arXiv:2510.15925v1` are documented with compiling intended-domain counterexamples in `ErrataCounterexamples.lean` and sharp amended theorems proved in the corresponding chapter modules; see `## Formalization Notes` for full details and exact source line citations.

## Module Architecture

| Module | Paper Scope | Key Formalized Content |
|:--- |:--- |:--- |
| `UniversalAlgebra.lean` | Ch. 1, §§1.1–1.3 (pt. 1) | Kernel equivalences, `FirstOrder.Language` $\Omega$-algebras (`OperatorLang`), Cartesian powers, homomorphisms, endomorphisms, representations, effective/free/transitive actions, morphisms, subrepresentations, and complete lattice closure |
| `UniversalAlgebraWords.lean` | Ch. 1, §1.3 (pt. 2) | Inductive layers $X_k$, $\Omega_2$-words (`RepWord`), word evaluation and substitution, quasibases, word congruences, bases, unique endomorphism/automorphism extension, and the `ZMod 6` inequivalent-bases example |
| `RepDiagrams.lean` | Ch. 1, §1.4 | Diagrams of representations (`RepDiagram`), paths, depth levels and level induction, commutative diagrams, diagram morphisms, and coordinated composition $f_{ijk}$ |
| `GroupsAndRings.lean` | Ch. 2, §§2.1–2.5 | Multiplicative/additive monoids and groups, cosets, normal subgroups, quotient groups, rings and fields, homomorphisms and kernels, $\mathbb{Z}$-actions, generating sets, quasibases, bases, and `FreeAbelianGroup` universal properties |
| `LinearAlgebra.lean` | Ch. 3, §§3.1–3.6 | Effective $D$-modules, spans/quasibases/bases, column and row coordinate types, semilinear and linear maps, categorical products (`V₁ × V₂`) vs. tensor products (`V₁ ⊗[D] V₂`), nonassociative and division algebras (with repaired unit and center-embedding theorems), and left/right vector spaces over associative division algebras |
| `LinearMatrices.lean` | Ch. 3, §§3.7–3.10 | `rc` and `cr` matrix products over noncommutative rings, the four vector-space types (`Left`/`Right` $\times$ `Col`/`Row`), matrices of linear maps (`RCcirc`/`CRcirc`), $A$-linear diagram morphisms, and finite direct-sum decompositions |
| `BanachCalculus.lean` | Ch. 4, §§4.1–4.2 | Normed rings/modules/algebras, Banach spaces, equivalent norms, repaired unit-multiplication norm rescaling ($0 < \|\ast\|$), bounded linear/multilinear operator norms, Fréchet differentiation, uniform directional characterization, chain rule, and noncommutative bilinear/sandwich derivatives |
| `PartialDerivatives.lean` | Ch. 4, §4.3 | Finite direct sums of Banach modules under the max norm, partial Fréchet derivatives, Jacobian matrices and chain rule, Kleyn's noncommutative $2 \times 3$ quadratic example, and second-order mixed partial symmetry |
| `AlgebraManifolds.lean` | Ch. 5, §5.1 | Banach-algebra charts (`AlgebraChart`, `PartialAlgebraChart`), $C^k$ diffeomorphisms, simple and differential $B$-manifolds, Mathlib `ChartedSpace`/`IsManifold` bridges, and the stereographic 2-sphere $S^2$ |
| `TangentFrames.lean` | Ch. 5, §§5.2–5.4 | Coordinate basis vectors, derivation equivalence, noncommutative Leibniz obstruction ($2 \times 2$ matrix witness), reference frames, primal and repaired dual-coframe anholonomity (Poincaré + IFT coordinate-frame equivalence), infinitesimal shifts, Lie derivatives, and vector-field commutators |
| `LieGroupShifts.lean` | Ch. 6, §6.1 | $C^2$ Lie groups over Banach algebras (intrinsic Mathlib `LieGroup` and coordinate chart carrier `CoordLieGroup`), left/right shift differentials $A_L, A_R$, basic maps $\psi_L, \psi_R$ and inverses $\lambda_L, \lambda_R$, inversion differentials, all 10 left/right theorem pairs, and Jacobian matrix Lie differential equations |
| `InvariantVectorFields.lean` | Ch. 6, §§6.2–6.3 | Integrability equations (`Lie Diff Eq 01`, `01 1/2/8`), structure terms $R_R, R_L$, repaired $c$-independent antisymmetrized structure brackets $C_R, C_L$, right/left invariant vector fields, Lie derivative closure, Lie algebras $\mathfrak{g}_R, \mathfrak{g}_L$ with anti-isomorphism, and the Mathlib `GroupLieAlgebra` Lie-algebra equivalence |
| `ErrataCounterexamples.lean` | Formalization notes (Ch. 3–6) | Compiling counterexamples on genuine intended-domain carriers for all seven discrepancies listed in `## Formalization Notes` |

## Upstream Carriers Reused

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `FirstOrder.Language` (`Structure`, `Hom`, `Equiv`, `Substructure`), `PaperLib.ModelTheory.UniversalAlgebra.{Product,Congruence}`, `FreeAbelianGroup`, `TensorProduct`, `PaperLib.Algebra.NonAssoc.LeftSymmetric`, `PaperLib.Algebra.NonAssociative.Division`, `ContinuousLinearMap`, `ContinuousMultilinearMap`, `HasFDerivAt`, `TauCeti.Analysis.Calculus.SecondDerivative`, `ChartedSpace`, `IsManifold`, `VectorField.lieBracket`, `TauCeti.Geometry.Manifold.VectorField.Derivation`, `LieGroup`, and `GroupLieAlgebra`.
