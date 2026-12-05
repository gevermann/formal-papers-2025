module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11103.CosseratModel
public import Papers.arxiv_2505_11103.PlaneWaves
public import Papers.arxiv_2505_11103.LoveWaveSetup
public import Papers.arxiv_2505_11103.LimitingSpeed
public import Papers.arxiv_2505_11103.RiccatiAnalysis
public import Papers.arxiv_2505_11103.DecoupledImpedance
public import Papers.arxiv_2505_11103.DecoupledSecularLimit
public import Papers.arxiv_2505_11103.ClassicalLimit
public import Papers.arxiv_2505_11103.LoveWaveExistence

/-!
# Propagation of Love Waves in Linear Elastic Isotropic Cosserat Materials

Formalization in Lean 4 of the mathematical theory and analytical results in Marius Apetrii,
Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, and Patrizio Neff, *"Propagation of Love
waves in linear elastic isotropic Cosserat materials"* (`arXiv:2505.11103v1`,
DOI `10.1098/rspa.2025.0433`, *Proceedings of the Royal Society A*, 2025), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the general algebraic Riccati and
surface-impedance foundations in `PaperLib.Analysis.Matrix`.

## Scope and Verification Summary

- **Formalized scope**: All compiled analytical definitions, reductions, lemmas, propositions, and
  main theorems of `arXiv:2505.11103v1` (Sections 2, 3, 4, 6, and Appendix A, together with the
  constitutive parameter specialization and exact static impedance positivity of Section 5
  `Foam@0.18mm` in `foamCosseratMaterial_loveImpedanceMatrix_zero_posDef`). Numerical root-finding
  plots, interpolated matrices (`\boldsymbol{\mathcal{M}}_{v_0}`, `\boldsymbol{\mathcal{E}}_{v_0}`),
  Rayleigh-wave numerical comparison tables (Tables 1–2, Subsection 5.2), and symbolic/ODE solver
  runs in Section 5 are not part of the analytical proof chain.
- **Axioms**: Strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`); zero
  `megatheorem` axioms and zero `sorry`s.
- **Discrepancies identified**: Several printed claims and formulas in `arXiv:2505.11103v1`
  require sharpened conditions or errata repairs (e.g., sufficiency vs. necessity in Prop. 2.1,
  static positivity vs. subsonic non-positiveness at/past the secular root and existence vs.
  uniqueness in Theorem 4.4, and algebraic/analytical claims in Section 6 including `\eqref{notz}`,
  `(6.20)`, unconditional decoupled root existence, vanishing `u₃` at `μ_c = 0`, and the `c → ∞`
  limit). Each mathematical discrepancy is backed by a compiling Lean counterexample and proved
  sharp repair; see `README.md#formalization-notes`.

## Module Map

- `Papers.arxiv_2505_11103.CosseratModel` — Appendix A (`gl(3)` Cartan decomposition via
  `Elasticity.deviatoric` and `Matrix.Norms.Frobenius`, `axl`/`TauCeti.crossProductMatrix`, and
  `Matrix.leviCivita3`) and Section 2.1 (linear isotropic Cosserat parameters, energy positive
  definiteness, stress Fréchet derivatives, and 3D Cosserat PDEs).
- `Papers.arxiv_2505_11103.PlaneWaves` — Section 2.2: antiplane/planar-microrotation plane-wave
  dispersion, Proposition 2.1 forward proof, sharp repaired `iff`, and zero-curvature witness.
- `Papers.arxiv_2505_11103.LoveWaveSetup` — Section 3: half-space domain, traction-free boundary
  conditions, asymptotic decay, Love ansatz, stress/couple-stress balance, and 3D equivalence.
- `Papers.arxiv_2505_11103.LimitingSpeed` — Section 4.1: depth ODE systems, Lemma 4.1,
  Definition 4.2, and Proposition 4.3 (existence, uniqueness, directional positivity below
  `limitingSpeed`).
- `Papers.arxiv_2505_11103.RiccatiAnalysis` — Section 4.2 & Section 5: Theorem 4.4(1)–(3)(c),
  static Schur positivity (`HasPlanarStaticPositivity`, `Foam@0.18mm`), sharp secular uniqueness &
  sign-change existence criterion, no-Love-wave witness, and depth-decay solution reconstruction.
- `Papers.arxiv_2505_11103.DecoupledImpedance` — Section 6: decoupled limiting speed, `1 ⊕ 2`
  impedance and decay-generator factorization, closed-form `(1,1)` and `2 × 2` blocks,
  `\eqref{notz}` witness, macro-amplitude vanishing at `μ_c = 0`, and decoupled secular `iff`.
- `Papers.arxiv_2505_11103.DecoupledSecularLimit` — Section 6: exact decoupled determinant,
  Barnett–Lothe `H`, `(6.20)` non-Hermiticity witness, negative-determinant `μ_c = 0` anchor,
  decoupled no-Love-wave counterexample, and `L_c → ∞` limit analysis.
- `Papers.arxiv_2505_11103.ClassicalLimit` — Section 6: energy/PDE decoupling (`μ_c = 0`,
  `L_c → ∞`, `τ_c → 0`), Achenbach SH non-existence, and Proposition 6.1 exact equivalence.
- `Papers.arxiv_2505_11103.LoveWaveExistence` — Full 3D PDE/BC/decay Love-wave reconstruction,
  coupled (`μ_c > 0`, `HasPositiveEnergy`) Love-wave existence and Part 3(d) witness, and
  decoupled (`μ_c = 0`) vanishing of macroscopic displacement `u₃`.
-/

public section

namespace Papers.arxiv_2505_11103

end Papers.arxiv_2505_11103
