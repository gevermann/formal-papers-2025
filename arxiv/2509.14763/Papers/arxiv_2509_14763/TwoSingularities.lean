module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesConvergence
public import Papers.arxiv_2509_14763.TwoSingularitiesMatched
public import Papers.arxiv_2509_14763.TwoSingularitiesOuterODE

/-!
# Example 4: Divergence Driven by Two Singularities (`arXiv:2509.14763`, Section 5)

Top-level Section 5 module re-exporting the inner polynomial perturbation hierarchy, outer eikonal,
amplitude transport, and logarithmic particular ODEs, conjugate complex Stokes multipliers, complex
boundary-layer matching, and the unconditional oscillatory large-order eigenvalue asymptotic theorem
`twoSingularityEigenvalueAsymptotic` (`\eqref{ex5:ans}`).

## Main declarations

- `tsCoeff`, `tsEigenvalue`, `tsPoly` (`TwoSingularitiesRecurrence.lean`): inner-region series
  coefficients `a_{n, i}`, eigenvalue perturbation coefficients `ω_n`, polynomial eigenfunctions
  `g_n(x)`, sign counterexample `tsPoly_one_sign_counterexample`, and polynomial ODE `tsPoly_ode`.
- `tsOuterLeading`, `tsSingulant₁`, `tsSingulant₂`, `tsInnerCoeff`, `tsStokesMultiplier₁`,
  `tsStokesMultiplier₂`, `tsSingulant₀`, `tsOscillatoryAsymptoticTerm`
  (`TwoSingularitiesMatched.lean`): outer square-root solution, complex singulants `χ_1, χ_2`,
  inner Pochhammer closed form near `X = -c + i b`, conjugate complex Stokes multipliers `Λ_1, Λ_2`,
  and boundary-layer Stokes matching (`tsStokesMatching_alpha₂`,
  `tsOscillatoryAsymptoticTerm_eq_matched`).
- `tsOuterAmplitude`, `tsOuterParticularZero`, `tsOuterParticularOne`, `tsBoundaryLayerHomogeneous`
  (`TwoSingularitiesOuterODE.lean`): outer amplitude transport ODE (`tsOuterAmplitude_ode`),
  logarithmic particular ODEs (`tsOuterParticularZero_ode`, `tsOuterParticularOne_ode`), and
  homogeneous boundary-layer solution `Ei(-ξ / χ_0)` ODE and large-`|ξ|` asymptotic
  (`tsBoundaryLayerHomogeneous_ode`, `tendsto_tsBoundaryLayerHomogeneous_asymptotic`).
- `twoSingularityEigenvalueAsymptotic` (`TwoSingularitiesConvergence.lean`): unconditional theorem
  proving `((tsEigenvalue b c n : ℂ) - tsOscillatoryAsymptoticTerm b c n) / (Γ(n) / |χ_0|^n) → 0`
  as `n → ∞` for all `b ≠ 0` and `0 < c`.
-/
