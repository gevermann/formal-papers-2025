# Characterisation of Geodesic-Preserving Functions (`arXiv:2509.17814`)

Lean 4 formalization of Marcin Tombiński's preprint *Characterisation of geodesic-preserving functions* (`arXiv:2509.17814`).

## Formalization Notes

The notes below record two statement-level discrepancies identified when formalizing Marcin Tombiński, *Characterisation of geodesic-preserving functions* (`arXiv:2509.17814`, `main__3_.tex`).

### 1. Missing Nonconstancy Hypothesis in Theorems 2 and 8 (Unit Disc Boundary Case)

- **Source location**: Introduction, Theorem 2 (`main__3_.tex:80-82`), and Section 2, Theorem 8 (`main__3_.tex:156-158`).
- **Note**: Both theorems state that for boundary points $a, b \in \partial\mathbb{D}$, every geodesic-preserving holomorphic function $f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ has the form $f(z) = \sigma \circ T_a(z)$, where $T_a$ is a fractional-linear self-map of $\mathbb{D}$ fixing $a$ and $\sigma$ is a rotation mapping $a$ to $b$. As noted in the introduction (`main__3_.tex:52`), any constant map sending $\mathbb{D}$ to a point on a geodesic in $\mathfrak{G}^{\mathbb{D}}_b$ (for example, $f(z) \equiv 0$, since $0$ lies on the Euclidean diameter terminating at $b$) belongs to $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$, yet no fractional-linear map $\sigma \circ T_a$ fixing $a$ is identically zero on $\mathbb{D}$. In the proof of Theorem 8 (`main__3_.tex:162`), the author explicitly restricts to nonconstant $f$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2509_17814.counterexample_thm2_thm8_constant` (`Papers/arxiv_2509_17814/UnitDiscBoundary.lean`) proves that `fun _ ↦ (0 : ℂ)` belongs to $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ for any $a \in \mathbb{C}$ (in particular $a \in \partial\mathbb{D}$) and $b \in \partial\mathbb{D}$.
  - `Papers.arxiv_2509_17814.not_exists_moebius_fixing_boundary_eq_zero` (`Papers/arxiv_2509_17814/UnitDiscBoundary.lean`) proves that no fractional-linear map $(p z + q) / (r z + s)$ fixing $a \in \partial\mathbb{D}$ vanishes identically on $\mathbb{D}$.
  - `Papers.arxiv_2509_17814.mem_gp_disc_boundary_self_nonconst_iff` and `Papers.arxiv_2509_17814.mem_gp_disc_boundary_nonconst_iff` establish the sharp equivalence under the explicit hypothesis that $f$ is nonconstant on $\mathbb{D}$.

### 2. Missing Nonconstancy Hypothesis in Theorems 3 and 19 (Unit Ball Boundary Case)

- **Source location**: Introduction, Theorem 3 (`main__3_.tex:84-94`), and Section 3, Theorem 19 (`main__3_.tex:386-388`).
- **Note**: Theorem 18 (`main__3_.tex:323-328`) explicitly restricts to nonconstant geodesic-preserving maps $f : \mathbb{B}^n \to \mathbb{B}^n$ and requires $m > 0$ in the Siegel-domain representation $F(z_1, z') = (m z_1 + b(z'), \tilde{F}(z'))$. Theorems 3 and 19 omit the nonconstancy hypothesis when claiming this representation with $m > 0$ for arbitrary $f \in GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta, \mathfrak{G}^{\mathbb{B}^n}_\xi)$ ($\zeta, \xi \in \partial\mathbb{B}^n$). However, for $e_1 = (1, 0) \in \partial\mathbb{B}^n$, the origin $(0, 0) = C_{e_1}^{-1}(i, 0)$ lies on the vertical Siegel geodesic $\{(i t, 0) \mid t > 0\}$, so the constant map $f(z) \equiv 0$ belongs to $GP(\mathfrak{G}^{\mathbb{B}^n}_{e_1})$ (and, after unitary conjugation, to $GP(\mathfrak{G}^{\mathbb{B}^n}_\zeta, \mathfrak{G}^{\mathbb{B}^n}_\xi)$), whereas any map of the form $C_{e_1}^{-1} \circ F \circ C_{e_1}$ with $m > 0$ is nonconstant.
- **Formalization & counterexample**:
  - `Papers.arxiv_2509_17814.counterexample_thm3_thm19_constant` (`Papers/arxiv_2509_17814/UnitBallSiegel.lean`) proves that `fun _ ↦ (0 : ℂ × E)` belongs to $GP(\mathfrak{G}^{\mathbb{B}^n}_{e_1})$.
  - `Papers.arxiv_2509_17814.not_exists_siegel_affine_pos_eqOn_zero` (`Papers/arxiv_2509_17814/UnitBallSiegel.lean`) proves that no map of the form $C_{e_1}^{-1} \circ (z_1, z') \mapsto (m z_1 + b(z'), \tilde{F}(z')) \circ C_{e_1}$ with $m > 0$ vanishes identically on $\mathbb{B}^n$.
  - `Papers.arxiv_2509_17814.mem_gp_ball_e1_nonconst_iff`, `Papers.arxiv_2509_17814.mem_gp_lpBall_e1_nonconst_iff`, `Papers.arxiv_2509_17814.mem_gp_ball_boundary_nonconst_iff`, and `Papers.arxiv_2509_17814.mem_gp_ball_boundary_exists_unitary_nonconst_iff` establish the sharp equivalence under the explicit nonconstancy hypothesis.

## Source & Attribution

- **Title**: *Characterisation of geodesic-preserving functions*
- **Author(s)**: Marcin Tombinski
- **Copyright**: Copyright © 2026 Marcin Tombinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17814 (`arXiv:2509.17814`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

A holomorphic map $f : \Omega_1 \to \Omega_2$ between complex domains is *geodesic-preserving* between families $\mathfrak{F}_1$ and $\mathfrak{F}_2$ ($f \in GP(\mathfrak{F}_1, \mathfrak{F}_2)$) if for every $\gamma_1 \in \mathfrak{F}_1$ there exists $\gamma_2 \in \mathfrak{F}_2$ such that $f(\gamma_1) \subseteq \gamma_2$.

- **Axioms and unconditional scope**: Every theorem, lemma, and corollary in the unit disc $\mathbb{D}$, simply connected and Jordan planar domains, and the open Euclidean unit ball $\mathbb{B}^n$ (both interior and boundary intersection points, together with the unit-ball case of Lemma 16) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Conditional general strongly linearly convex statement**: The general strongly linearly convex version of Lemma 16 (`stronglyLinearlyConvex_complexGeodesic_preserved_of_gp`) is formalized conditionally on `HasLempertComplexGeodesics`, which expresses the Lempert–Kosiński–Warszawski property that every geodesic in the target family is contained in a complex geodesic analytic locus. For the Euclidean unit ball $\mathbb{B}^n$, this property is proved unconditionally in `ball_complexGeodesic_preserved_of_gp` and used unconditionally in Theorem 17 (`gp_ball_e1_preserves_complexGeodesics`, `gp_ball_boundary_preserves_complexGeodesics`).
- **Source statement notes**: Theorems 2, 3, 8, and 19 require the map $f$ to be nonconstant (just as assumed in the proof of Theorem 8 and in the statement of Theorem 18); see `## Formalization Notes` for details and formal counterexamples.

## Module Structure & Source Correspondence

| Module | Source Reference (`main__3_.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2509_17814.Defs` | Introduction (`\begin{df*}`, lines 48–63); Section 2 (lines 164–231); Section 3 (lines 269–304) | `IsGeodesicPreserving`, `isGeodesicPreserving_const`, `IsGeodesicPreserving.comp`, `isGeodesicPreserving_conj_iff`, `discGeodesicLines`, `discGeodesicsThrough`, `discMoebius`, `discCayley`, `ballGeodesicsThroughZero`, `ballMobius`, `ballGeodesicsThroughInterior`, `siegelDomainBall`, `ballCayley`, `ballGeodesicsThroughE1`, `IsComplexGeodesic`, `IsStronglyLinearlyConvex`, `HasLempertComplexGeodesics` |
| `Papers.arxiv_2509_17814.UnitDiscInterior` | Section 2: Theorem 4 (`\label{1.1}`, lines 104–123), Corollaries 5–6 (lines 127–133), Theorem 7 (`\label{4}`, lines 139–146), Theorems 10–11 (lines 221–231) | `eqOn_monomial_of_mapsTo_realLine`, `eqOn_monomial_of_gp_disc_zero`, `mem_gp_disc_zero_iff`, `surjective_gp_disc_zero_iff`, `aut_gp_disc_zero_is_rotation`, `mem_gp_disc_interior_iff`, `eqOn_moebius_monomial_of_gp_disc_interior`, `mem_gp_disc_interior_monomial_iff`, `mem_gp_simplyConnected_iff`, `exists_riemannMap_of_simplyConnected`, `mem_gp_jordanDomain_boundary_iff` |
| `Papers.arxiv_2509_17814.UnitDiscBoundary` | Introduction Theorem 2 (lines 80–82); Section 2: Theorem 8 (lines 156–186), mixed collapse (lines 189–190), Theorem 9 (lines 208–213) | `mem_gp_disc_one_nonconst_iff`, `discCayleyInv_linear_cayley_eq`, `mem_gp_disc_boundary_self_nonconst_iff`, `mem_gp_disc_boundary_iff`, `mem_gp_disc_boundary_nonconst_iff`, `const_of_gp_disc_interior_to_boundary`, `mem_gp_disc_one_to_zero_nonconst_iff`, `counterexample_thm2_thm8_constant`, `not_exists_moebius_fixing_boundary_eq_zero` |
| `Papers.arxiv_2509_17814.UnitBallInterior` | Introduction Theorem 1 (lines 69–74); Section 3: Lemma 12 (lines 237–250), Theorem 13 (`\label{2.1}`, lines 253–255), Corollary 14 (lines 257–259), Theorem 15 (lines 261–266) | `IsHomogeneousPolynomialMap`, `homogeneous_of_mapsTo_realLine`, `mem_gp_ball_zero_iff`, `eqOn_homogeneous_of_gp_ball_zero`, `aut_gp_ball_zero_is_unitary`, `mem_gp_ball_interior_iff`, `eqOn_mobius_homogeneous_of_gp_ball_interior`, `mem_gp_ball_interior_homogeneous_iff` |
| `Papers.arxiv_2509_17814.UnitBallBoundary` | Section 3: Lemma 16 (lines 275–284), Cayley transform (lines 292–304), Theorem 17 (lines 309–322) | `ballGeodesicsThroughBoundary`, `ballGeodesicsThroughBoundary_eq_imageFamily`, `ball_complexGeodesic_preserved_of_gp`, `stronglyLinearlyConvex_complexGeodesic_preserved_of_gp`, `mapsTo_ballCayley`, `leftInvOn_ballCayley`, `gp_ball_e1_preserves_complexGeodesics`, `gp_ball_boundary_preserves_complexGeodesics` |
| `Papers.arxiv_2509_17814.UnitBallSiegel` | Introduction Theorem 3 (lines 84–94); Section 3: Theorem 18 (`\label{ball}`, lines 323–382), Theorem 19 (lines 386–388) | `mem_gp_ball_e1_nonconst_iff`, `mem_gp_lpBall_e1_nonconst_iff`, `exists_unitary_map_e1`, `mem_gp_ball_boundary_nonconst_iff`, `mem_gp_ball_boundary_exists_unitary_nonconst_iff`, `counterexample_thm3_thm19_constant`, `not_exists_siegel_affine_pos_eqOn_zero` |
