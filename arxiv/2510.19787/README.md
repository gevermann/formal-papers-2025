# Exploring the Meta Flip Graph for Matrix Multiplication (`arXiv:2510.19787`)

## Source & Attribution

- **Title**: *Exploring the Meta Flip Graph for Matrix Multiplication*
- **Author(s)**: Manuel Kauers, Isaac Wood
- **Copyright**: Copyright © 2025 Manuel Kauers, Isaac Wood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19787 (`arXiv:2510.19787v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

The source paper (`main.tex`) contains no numbered theorem environments; instead, Sections 1–5 develop the algebraic and graph-theoretic framework of matrix multiplication schemes, fixed-format flip graphs, cross-format extensions/projections, the meta flip graph, coefficient-domain base change and Hensel lifting modulo $2^\ell$, and scheme patching with combination dummy vertices, while Section 6 reports 28 computer-discovered rank upper bounds (Figure 4, "Summary of results").

This formalization proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the mathematical theory of Sections 1–5 together with explicit kernel-verified certificates for the concrete baseline schemes and paths discussed in Sections 1–2:

- **Schemes, Brent equations, and tensor rank (§1)**: `Scheme`, `ExactScheme`, `tensorRank`, equivalence with the Brent trilinear equations and exact bilinear evaluation, and bridges to `Cslib.Tensor.mm`, `Cslib.Tensor.Rank`, and `Matrix.BilinearMulScheme.strassen`.
- **$S_3$ symmetry and trivial base cases (§2)**: full $S_3$ invariance of `tensorRank R n m p`, and sharp exact rank `tensorRank R n m p = n * m * p` whenever `min(n, m, p) = 1` over any nontrivial commutative ring `R`.
- **Fixed-format flip graph and connectivity (§1–2)**: flips, reductions, and plus moves (including Arai et al.'s three-term plus transformation), `ZMod 2` scalar uniqueness, walk rank-balance identities, and unconditional connectivity of the fixed-format flip graph over every commutative ring `R` (recovering Kauers–Moosbauer Theorem 9 that minimal-rank schemes are reachable from any starting scheme).
- **Cross-format patching, extension, projection, and the meta flip graph (§1, §5)**: block patching in all three dimensions (`combineP`, `combineM`, `combineN`), subadditivity of tensor rank, all Section 5 `(3, 4, 6)`, `(3, 3, 8)`, and `(3, 6, 8)` patching inequalities, extensions and projections, rectangular tensor restriction monotonicity, the `(2, 2, p)` family bound `7 * (p / 2) + 4 * (p % 2)`, global connectivity of the meta flip graph, and the refined meta flip graph with combination dummy vertices.
- **Coefficient domains, mod-2 obstructions, and Hensel lifting (§4, §6)**: specialization from `Localization.Away (d : ℤ)` (`ℤ[1/d]`) to any commutative ring where `d` is invertible, finite-denominator descent from `ℚ` to `Localization.Away (d : ℤ)`, non-existence of ring homomorphisms `ℤ[1/2] →+* ZMod 2` and `ℚ →+* ZMod 2`, specialization homomorphisms to `ZMod 3` and `ZMod 5` (including `ℤ[1/2, i] →+* ZMod 5` and non-existence of `ℤ[i] →+* ZMod 3`), exact equivalence of a `2^ℓ → 2^(ℓ+1)` Hensel lifting step (`ℓ ≥ 1`) with solving an inhomogeneous `ZMod 2`-linear system via the Brent Jacobian `linearizedBrentMap`, plus explicit positive (`ZMod 2 → ZMod 4`) and unsolvable (`ZMod 4 → ZMod 8`) lifting witnesses.
- **Explicit schemes and flip walks (§1–2)**: base-change functoriality of `FlipWalk`, an explicit 7-flip + 1-reduction walk from `ExactScheme.standard R 2 2 2` (rank 8) to rank 7 over every commutative ring `R` (and extension to `(2, 2, 3)` rank 11), and Laderman's rank-23 `(3, 3, 3)` multiplication scheme over every commutative ring `R`.

**Experimental Table 1 / Figure 4 scope note:** The 28 computer-search witness schemes reported in the summary table in Section 6 (Figure 4, `main.tex:593-736`) are not included in the paper's LaTeX source (`main.tex`); the paper states at `main.tex:757-758` that they are hosted externally at `https://github.com/mkauers/matrix-multiplication`, and many require $10^{10}$–$10^{12}$ randomized flip steps or external starting schemes from Moosbauer–Poole. Those external data files are outside the paper source and are not formalized here.

## Modules

- `Papers/arxiv_2510_19787.lean`: package entrypoint re-exporting all seven submodules.
- `Papers/arxiv_2510_19787/Defs.lean`: `Scheme`, `ExactScheme`, `tensorRank`, Brent characterization, `Cslib.Tensor` and `PaperLib` bridges, `Scheme.standard`, and `Scheme.strassen`.
- `Papers/arxiv_2510_19787/SymmetryAndBase.lean`: `Scheme.transpose`, `Scheme.cyclicShift`, $S_3$ rank invariance, and sharp `min(n, m, p) = 1` lower/exact rank bounds.
- `Papers/arxiv_2510_19787/FlipGraph.lean`: `Scheme.flipLeft`/`Right`/`Out`, `Scheme.deleteTerm`, `Scheme.mergeOut`/`Right`/`Left`, `Scheme.splitLeft`/`Right`/`Out`, `Scheme.plusArai`, `FlipStep`, `ReductionStep`, `PlusStep`, `FlipEdge`, `FlipReachable`, `FlipWalk`, and rank-balance lemmas.
- `Papers/arxiv_2510_19787/FlipGraphConnectivity.lean`: `flipReachable_reindex`, `FlipReachable.symm`, `flipGraph_connected`, and `exists_flipReachable_tensorRank`.
- `Papers/arxiv_2510_19787/MetaFlipGraph.lean`: `Scheme.combineP`/`M`/`N`, `Scheme.extendP`/`M`/`N`, `Scheme.projectP`/`M`/`N`, rectangular restriction monotonicity, `(2, 2, p)` family bound, Section 5 patching inequalities, `MetaVertex`/`MetaFlipEdge`/`MetaFlipReachable`, `metaFlipGraph_connected`, and `RefinedNode`/`RefinedEdge`/`RefinedDerivable`.
- `Papers/arxiv_2510_19787/CoefficientDomains.lean`: `ringHom_localizationAway`, `exists_localizationAway_of_rat_scheme`, `no_ringHom_localizationTwo_to_zmod2`, `ZMod 3`/`ZMod 5` specialization homomorphisms (`GaussianInt` / `Localization.Away`), `linearizedBrentMap`, `hensel_lift_step_iff`, `hensel_lift_iterated`, `exists_positive_hensel_lift_step`, and `exists_unliftable_mod4_scheme`.
- `Papers/arxiv_2510_19787/ConcreteSchemes.lean`: `FlipWalk.map`, `exists_seven_flip_one_red_walk_standard_222`, `metaFlipReachable_standard222_to_rank11_223`, `Scheme.laderman`, `rank_mm_three_three_three`, and non-degenerate ground-domain witnesses.

## Main Declarations & Fidelity Map

| Paper Reference (`main.tex`) | Mathematical Statement / Concept | Lean Declaration (`Papers.arxiv_2510_19787`) |
| --- | --- | --- |
| §1 (`50-51`) | Strassen's rank-7 `(2, 2, 2)` scheme over any commutative ring | `Scheme.strassen`, `rank_mm_two_two_two`, `tensorRank_two_two_two_le` |
| §1 (`55-56`) | Laderman's rank-23 `(3, 3, 3)` scheme over any commutative ring | `Scheme.laderman`, `rank_mm_three_three_three`, `tensorRank_three_three_three_le` |
| §1 (`57-58`) | Hopcroft–Kerr `(2, 2, p)` rank upper bound `7*(p/2) + 4*(p%2)` | `rank_mm_two_two_p`, `tensorRank_two_two_p_le` |
| §1 (`60-65`) | Matrix multiplication schemes, Brent equations, tensor rank | `Scheme`, `Scheme.isValid_iff_brent`, `rank_mm_iff_exists_valid_scheme`, `tensorRank`, `tensorRank_le_of_valid` |
| §1 (`84-94`) | Fixed-format flip graph (`flip`, `reduction`, `plus`, Arai plus) | `FlipStep`, `ReductionStep`, `PlusStep`, `FlipEdge`, `FlipReachable`, `FlipWalk` |
| §1 (`108-109`) | Flip-graph connectivity & minimal-rank reachability (Kauers–Moosbauer Thm. 9) | `flipGraph_connected`, `exists_flipReachable_tensorRank` |
| §1–2 (`123-126`, `193-195`) | Explicit `(2, 2, 2)[8] → (2, 2, 2)[7] → (2, 2, 3)[11]` path | `exists_seven_flip_one_red_walk_standard_222`, `metaFlipReachable_standard222_to_rank11_223`, `Scheme.eval_combineP` |
| §1 (`138-169`) | Extension, projection, rectangular monotonicity, and meta flip graph | `Scheme.extendP`/`M`/`N`, `Scheme.projectP`/`M`/`N`, `isRestriction_mm_of_le_triple`, `MetaFlipEdge`, `metaFlipGraph_connected` |
| §2 (`180-182`) | Rank decrease iff reductions exceed plus steps | `FlipWalk.rank_balance`, `FlipWalk.rank_lt_iff` |
| §2 (`196-199`, `508-509`) | $S_3$ symmetry & exact rank when `min(n, m, p) = 1` | `tensorRank_swap_np`, `tensorRank_cyclic`, `tensorRank_swap_mp`, `tensorRank_swap_nm`, `tensorRank_of_min_eq_one` |
| §2 (`193-212`) | Reachability of optimal schemes from `standard 2 2 2` | `metaFlipGraph_reaches_optimal_from_standard_222` |
| §4 (`391-394`) | Unique nonzero flip scalar in `ZMod 2` | `flip_scalar_unique_zmod2` |
| §4 (`397-399`, `749-754`) | Base change, `ℤ[1/d]` localization, and rational finite-denominator descent | `rank_mm_of_localizationAway`, `exists_localizationAway_of_rat_scheme`, `rank_mm_zmod2_of_odd_localizationAway` |
| §4 (`401-410`) | Hensel lifting `2^ℓ → 2^(ℓ+1)` via `ZMod 2`-linear Brent Jacobian & obstruction | `linearizedBrentMap`, `hensel_lift_step_iff`, `hensel_lift_iterated`, `exists_positive_hensel_lift_step`, `exists_unliftable_mod4_scheme` |
| §4 (`412-425`) | Mod-2 denominator obstruction & `ZMod 3`/`ZMod 5` (`ℤ[1/2, i] →+* ZMod 5`) | `no_ringHom_localizationTwo_to_zmod2`, `ringHom_localizationTwo_to_zmod3`, `ringHom_localizationTwo_gaussianInt_to_zmod5`, `no_ringHom_gaussianInt_to_zmod3` |
| §5 (`429-475`) | Patching/combination & Section 5 `(3, 4, 6)` and `(3, 6, 8)` bounds | `Scheme.combineP`/`M`/`N`, `tensorRank_add_right_le`, `section5_346_patching_bounds`, `section5_368_genealogy_bounds` |
| §5 (`491-512`) | Refined meta flip graph with combination dummy vertices & Fig. 3 genealogy | `RefinedNode`, `RefinedEdge`, `RefinedDerivable`, `refinedEdge_combineP_gadget`, `refinedDerivable_forall_iff_nonempty`, `genealogy_368_step` |

## Upstream Reuse

- **`CslibFrontier`**: `Cslib.Tensor`, `Cslib.Tensor.mm`, `Cslib.Tensor.unit`, `Cslib.Tensor.restrict`, `Cslib.Tensor.IsRestriction`, `Cslib.Tensor.Rank`, `Cslib.Tensor.rank_mm`, `Cslib.Tensor.bil_mm`, `Cslib.Tensor.ext_of_bil`, `Cslib.Tensor.restrict_unit` (`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`).
- **`PaperLib`**: `Matrix.BilinearMulScheme`, `Matrix.BilinearMulScheme.finProdEquiv`, `Matrix.BilinearMulScheme.strassen`, `Matrix.BilinearMulScheme.satisfiesBrent_strassen` (`PaperLib.LinearAlgebra.Matrix.BilinearScheme`).
- **`Mathlib`**: `Matrix`, `Localization.Away`, `IsLocalization.Away.lift`, `GaussianInt`, `Zsqrtd.lift`, `ZMod`, `LinearMap`, `Relation.ReflTransGen`, and `commRing_strongRankCondition` / `card_le_of_injective`.
