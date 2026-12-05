# Formalization of *A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`)

## Source & Attribution

- **Title**: *A Note About Models of Synthetic Algebraic Geometry*
- **Author(s)**: Thierry Coquand, Jonas Hofer, Christian Sattler
- **Copyright**: Copyright © 2025 Thierry Coquand, Jonas Hofer, Christian Sattler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06025 (`arXiv:2512.06025`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of *A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`) by Thierry Coquand, Jonas Höfer, and Christian Sattler. Every definition, obstruction, lemma, corollary, model construction, and example in `note.tex` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

The paper analyzes two subtle homotopy-coherence issues in lifting set-level presheaf models of Synthetic Algebraic Geometry over the affine site $\mathcal{C} = \mathrm{Alg}_{\mathrm{fp}}(k)^{\mathrm{op}}$ to cubical presheaves:
1. **Levelwise quotient obstruction (Section 1.1)**: Over a Kan homotopy-set cubical ring $A(L)$ whose ring laws hold only up to path equality, syntactic polynomial evaluation $E \to A(L)$ need not factor strictly through the set quotient $\Delta(L[X])$, though decidable equality on $L$ restores a canonical degree-normal-form factorization up to path.
2. **Strict restriction coherence obstruction (Section 1.2)**: Even when equality is decidable (for instance over a field or $\mathbb{Z}$), levelwise normal-form maps commute with restriction $f : L \to M$ only up to path equality; in the unrelativized cubical presheaf model, $P(L) = \Delta(L[X])$ fails the universal property of $\mathsf{R}[X]$ over every nontrivial base ring $k$.
3. **Cobar-modal resolution and Gröbner normal forms (Section 2)**: Relativizing cubical presheaves by the cobar modality $D$ (`Lemma 2.1`) and combining normal-form initiality for equational theories in cubical sets (`Lemma 2.2`) with principal-ideal Gröbner normal forms (`Corollary 2.3`) yields a genuine model of Synthetic Algebraic Geometry whenever $k$ is a finitely presented algebra over $\mathbb{Z}$ or over a discrete field (and more generally over any commutative principal ideal ring).
4. **Finitely presented distributive lattices (Section 3)**: Applying `Lemma 2.2` via disjunctive normal forms together with the cobar modality yields the analogous model over finitely presented bounded distributive lattices.

## Module Architecture

- **Umbrella**: `Papers/arxiv_2512_06025.lean` (`Papers.arxiv_2512_06025`)
- **Core definitions**: `Papers/arxiv_2512_06025/Defs.lean` — `FpCommAlgCat`, `FpAlgSite`, `fpAlgSiteEquiv`, `CubicalPresheaf`, `ringPresheaf`, `CubicalRingObj`, `CubicalPresheafRing`, `RingExpr`, and the Kan homotopy-set term-nerve ring `termNervePresheafRing`.
- **Section 1 obstructions**: `Papers/arxiv_2512_06025/Section1Obstruction.lean` — strict vs. weak ring factorization, decidable levelwise factorization and homotopy coherence, strict coherence counterexample, and impossibility of $P(L) = \Delta(L[X])$ as $\mathsf{R}[X]$.
- **Section 2.1 cobar modality**: `Papers/arxiv_2512_06025/CobarModality.lean` — specialization of the site-indexed cobar endofunctor $D$ and unit $\eta$ to `FpAlgSite k ⥤ FpCommAlgCat k`, `Lemma 2.1(1)–(2)`, and strictification of homotopy-coherent cubical presheaf ring morphisms.
- **Section 2.2 equational term models**: `Papers/arxiv_2512_06025/TermModels.lean` — first-order algebraic equational theories in cubical sets, `NormalFormData`, and `Lemma 2.2`.
- **Section 2.2 quotient algebras**: `Papers/arxiv_2512_06025/QuotientAlgebras.lean` — equational theory of $L[X_1,\dots,X_n]/(q_1,\dots,q_m)$, principal-ideal Gröbner `NormalFormData`, and `Corollary 2.3`.
- **Section 2.2 Synthetic Algebraic Geometry model**: `Papers/arxiv_2512_06025/SAGModel.lean` — cobar-modal presheaf of finite presentations $\mathsf{FP}$, modal presented algebras $A(\xi)$, strictified universal property into cobar-modal Kan homotopy-set presheaf rings, and verification of Synthetic Algebraic Geometry axioms 1–4.
- **Section 3 distributive lattices**: `Papers/arxiv_2512_06025/DistributiveLattices.lean` — equational theory and disjunctive-normal-form `NormalFormData` for finitely presented bounded distributive lattices, initiality in cubical homotopy sets, and cobar-modal strictification.
- **Supporting `PaperLib` infrastructure**:
  - `PaperLib.AlgebraicTopology.CubeCategory.Defs`: standard Cartesian cube category `Cube` (elementary faces, degeneracies, projections, connections, symmetries, monoidal sum).
  - `PaperLib.AlgebraicTopology.CubeCategory.Kan`: cubical sets `CubeSet`, path object `pathSpace`, `Homotopy`, Kan fibrancy `IsKan`, homotopy sets `IsHSet`, and setoid nerves `setoidNerve`.
  - `PaperLib.AlgebraicTopology.CubeCategory.Reedy`: Reedy Eilenberg–Zilber decomposition of cubical sets and natural sections of Reedy trivial fibrations (`CubeSet.exists_section_of_reedyLift`).
  - `PaperLib.AlgebraicTopology.CubeCategory.PathGroupoid`: Kan connection squares, path inversion/concatenation, and groupoid laws up to filled `2`-cubes.
  - `PaperLib.AlgebraicTopology.CubeCategory.Cobar`: site-indexed cobar endofunctor `CubeSet.cobar`, unit `CubeSet.cobarUnit`, evaluation `CubeSet.cobarEval`, `PresheafHomotopy`, and `IsCobarModal`.
  - `PaperLib.AlgebraicTopology.CubeCategory.CobarStrictify`: preservation of `IsKan` and `IsHSet` by `cobar` and homotopy-coherent map strictification `CubeSet.cobarStrictifyMap`.
  - `PaperLib.AlgebraicTopology.CubeCategory.CobarModality`: modality of constant presheaves `CubeSet.constPresheafCobarIso`, idempotence `CubeSet.isCobarModal_cobar`, and modal strictification `CubeSet.strictify_into_modal`.
  - `PaperLib.RingTheory.Groebner.PrincipalNormalForm`: canonical monomial-order reduction and normal-form equivalence `MonomialOrder.quotEquivPrincipalNormalForm` over commutative principal ideal rings, agreeing with finite monic Gröbner basis normal forms over fields.

## Paper-to-Lean Correspondence

| Paper Location (`note.tex`) | Mathematical Content | Lean Declaration(s) (`Papers.arxiv_2512_06025`) |
| --- | --- | --- |
| §1 (`lines 159–179`) | Affine site $\mathcal{C} = \mathrm{Alg}_{\mathrm{fp}}(k)^{\mathrm{op}}$, cubical presheaves, constant presheaf $\Delta \circ F$, affine line ring $\mathsf{R}(L) = \Delta(L)$, naive polynomial presheaf $P(L) = \Delta(L[X])$ | `FpCommAlgCat`, `FpAlgSite`, `fpAlgSiteEquiv`, `CubicalPresheaf`, `constPresheaf`, `ringPresheaf`, `ringPresheafRing`, `naivePolyPresheaf`, `naivePolyRing` |
| §1 & §1.2 (`lines 180–191`, `223–225`) | Failure of $P(L) = \Delta(L[X])$ to satisfy the homotopical universal property of $\mathsf{R}[X]$ in the unrelativized cubical presheaf model (over any nontrivial ring $k$, any field, or $\mathbb{Z}$) | `naivePoly_not_initial_presheafRing`, `naivePoly_not_initial_over_field`, `naivePoly_not_initial_over_int` |
| §1.1 (`lines 200–206`) | Strict cubical ring factorization $E \to \Delta(L[X]) \to A(L)$ vs. non-strictness and failure of strict factorization into a weak Kan homotopy-set ring | `strict_cubicalRing_factorization`, `not_isStrictCubicalRing_termNerve`, `no_strict_eval_factorization_termNerve` |
| §1.1 & §1.2 (`lines 213–225`) | Canonical degree-normal-form factorization $\Delta(L[X]) \to A(L)$ when $L$ has decidable equality, homotopy commutation with $f : L \to M$, and counterexample to strict commutation | `polyCanonicalExpr`, `decidablePolyRingHom`, `levelwise_kan_hset_factorization`, `strict_coherence_counterexample` |
| §2.1, Lemma 2.1(1) (`lines 235–238`) | Cobar modality $D$, unit $\eta_F : F \to DF$, and strictification of path-commuting families $v_L : F(L) \to G(L)$ into $w : F \to DG$ when each $G(L)$ is a homotopy set | `cobarModality`, `cobarModalityUnit`, `IsModalPresheaf`, `lemma_2_1_1_cobar_strictify`, `strictify_into_modal_presheaf`, `strictify_cubicalPresheafRingHom` |
| §2.1, Lemma 2.1(2) (`lines 239–240`) | Constant cubical presheaves $\Delta \circ F$ (in particular $\mathsf{R}$) are cobar modal | `constPresheafModalityIso`, `lemma_2_1_2_constPresheaf_is_modal`, `isModalPresheaf_ringPresheaf` |
| §2.2, Lemma 2.2 (`\label{norm}`, `lines 257–278`) | First-order equational theory $T$, derivations $\mathrm{Der}(t, u)$, normal form $\mathrm{nf} : E \to E$ with section $\prod_{t : E} \mathrm{Der}(t, \mathrm{nf}(t))$, and initiality of $\Delta(E / {\sim})$ among cubical homotopy-set models | `AlgEqTheory`, `EqDer`, `SetInitialModel`, `CubicalEqModel`, `NormalFormData`, `normalFormsEquivSetInitialModel`, `lemma_2_2_initial_hset_model`, `initial_hset_model_of_equiv` |
| §2.2, Corollary 2.3 (`\label{quot}`, `lines 286–298`) | Over a discrete field or $\mathbb{Z}$ (and any commutative PID $R$), $\Delta(L[X_1,\dots,X_n]/(q_1,\dots,q_m))$ is the cubical homotopy-set quotient of $(\Delta L)[X_1,\dots,X_n]$ by $(q_1,\dots,q_m)$ via Gröbner / principal-ideal normal forms | `fpAlgEqTheory`, `setInitialAlgEquivQuotAlg`, `fpAlgNormalFormData`, `fpAlg_groebnerBasis_normalForm`, `corollary_2_3_quot`, `corollary_2_3_quot_field`, `corollary_2_3_quot_int`, `corollary_2_3_cubicalRingHom_universal` |
| §2.2 (`lines 303–319`) | Cobar-modal presheaf of finite presentations $\mathsf{FP}(L) = \Sigma_{n,m}\Delta(L[X_1,\dots,X_n]^m)$, presented algebras $A(L,\xi) = \Delta(L[X_1,\dots,X_n]/(q_1,\dots,q_m))$, and strictified modal universal property | `FpDatum`, `fpPresheaf`, `fpPresheafLevelEquiv`, `isModalPresheaf_fpPresheaf`, `fiberPresentedAlg`, `presentedAlgPresheaf`, `presentedAlgPresheafRing`, `isModalPresheaf_presentedAlgPresheaf`, `presentedAlgPresheaf_modal_universal`, `presentedAlgPresheaf_modal_universal_field`, `presentedAlgPresheaf_modal_universal_int` |
| §2.2 (`lines 248, 319`) | Verification of Synthetic Algebraic Geometry axioms 1–4 in the cobar-modal presheaf model (nontriviality, synthetic quasi-coherence $A(\xi) \simeq (\mathrm{Spec}(A(\xi)) \to \mathsf{R})$, internal projectivity of $\mathrm{Spec}(A(\xi))$, and standard Zariski open covers) | `sag_axiom1_nontriviality`, `specPresheaf`, `isModalPresheaf_specPresheaf`, `specPresheafIsoCoyoneda`, `sag_axiom2_synthetic_quasi_coherence`, `sag_axiom3_spec_internal_choice`, `sag_axiom4_zariski_local_epimorphism` |
| §3 (`lines 321–327`) | Application of Lemma 2.2 and the cobar modality to finitely presented bounded distributive lattices via disjunctive normal forms | `fpDistribLatticeEqTheory`, `FpDistribLatticeQuot`, `dlNormalFormData`, `distribLattice_initial_hset_quotient`, `FpDistribLatticeSite`, `dlCobarModality`, `distribLattice_cobar_modal_strictify` |

## Formalization Notes

- **Source**: Thierry Coquand, Jonas Hofer, Christian Sattler, *A Note About Models of Synthetic Algebraic Geometry*, `arXiv:2512.06025` (https://arxiv.org/abs/2512.06025), copyright © 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties). Adapted mathematical formalization notes; no endorsement by the original authors is implied.
