module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changchi Huang, Jigen Peng, Yuchao Tang,
   "Hölder property of the resolvent of a monotone operator in Banach spaces",
   arXiv:2510.03774v1, https://arxiv.org/abs/2510.03774. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.GeneralizedProjection.UniformConvexNorm
public import PaperLib.Analysis.NormedSpace.UniformModulus
public import PaperLib.Optimization.MonotoneOperator.BanachResolvent

import PaperLib.Analysis.NormedSpace.DualityMap

/-!
# Preliminaries for Banach-Space Resolvent Hölder Regularity (`arxiv-2510.03774` §2)

Formalizes Section 2 ("Preliminaries") of Changchi Huang, Jigen Peng, and Yuchao Tang,
*"Hölder property of the resolvent of a monotone operator in Banach spaces"* (`arXiv:2510.03774v1`).

## Main declarations

* `Papers.arxiv_2510_03774.lyapunov_add_symm_eq` (Lemma 2.1): symmetry identity
  $\phi(x, y) + \phi(y, x) = 2 \langle x - y, Jx - Jy \rangle$.
* `Papers.arxiv_2510_03774.exists_mul_norm_sub_sq_le_lyapunov` (Lemma 2.2):
  quadratic lower bound $\frac{1}{\mu} \|x - y\|^2 \le \phi(x, y)$ in smooth $2$-uniformly convex
  normed spaces (`μ ≥ 1`).
* `Papers.arxiv_2510_03774.exists_mul_norm_sub_sq_le_dualityMap` (Lemma 2.3):
  strong monotonicity $\frac{1}{2\mu} \|x - y\|^2 \le \langle x - y, Jx - Jy \rangle$
  (`μ ≥ 1`), together with the `μ ≥ 2` form (Eq. (1.2))
  `exists_two_le_mul_norm_sub_sq_le_dualityMap`.
* `Papers.arxiv_2510_03774.dualResolvent_isFirmlyNonexpansiveType_of_monotone` (Lemma 2.4):
  Kohsaka–Takahashi resolvent theorem on smooth real normed spaces, plus uniqueness
  characterization `dualResolvent_eq_iff_of_strictConvex` under strict convexity.

## Source correspondence

* Compiled TeX file `Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex`:
  - Eq. (2.2) (lines 127–130): `NormedSpace.lyapunovFunctional`.
  - Lemma 2.1 (lines 132–138): `Papers.arxiv_2510_03774.lyapunov_add_symm_eq`.
  - Lemma 2.2 (lines 140–144):
    `Papers.arxiv_2510_03774.exists_mul_norm_sub_sq_le_lyapunov`.
  - Lemma 2.3 (lines 146–161) and Eq. (1.2) (lines 83–86):
    `Papers.arxiv_2510_03774.exists_mul_norm_sub_sq_le_dualityMap`,
    `Papers.arxiv_2510_03774.exists_two_le_mul_norm_sub_sq_le_dualityMap`.
  - Lemma 2.4 (lines 164–169):
    `Papers.arxiv_2510_03774.dualResolvent_isFirmlyNonexpansiveType_of_monotone`,
    `Papers.arxiv_2510_03774.dualResolvent_eq_iff_of_strictConvex`.
-/

public section

namespace Papers.arxiv_2510_03774

open MonotoneOperator NormedSpace PaperLib.NormedSpace Set

section Preliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- On a real smooth normed space, the Bregman--Lyapunov functional
$\phi(x, y) = \|x\|^2 - 2\langle x, Jy \rangle + \|y\|^2$ satisfies the symmetry identity
$\phi(x, y) + \phi(y, x) = 2 \langle x - y, Jx - Jy \rangle$. -/
theorem lyapunov_add_symm_eq (x y : E) :
    lyapunovFunctional x y + lyapunovFunctional y x =
      2 * (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
  rw [lyapunovFunctional_eq_two_mul_bregmanDist, lyapunovFunctional_eq_two_mul_bregmanDist]
  have hpair : (dualityMap ℝ x - dualityMap ℝ y) (x - y) =
      bregmanDist 2 x y + bregmanDist 2 y x := by
    simpa [dualityMapP_two] using dualityMapP_sub_apply_sub (E := E) 2 x y
  rw [hpair]
  ring

/-- If `E` is a smooth $2$-uniformly convex real normed space, then there exists `μ ≥ 1` such that
`(1 / μ) * ‖x - y‖ ^ 2 ≤ lyapunovFunctional x y` for all `x, y : E`. -/
theorem exists_mul_norm_sub_sq_le_lyapunov (huc : IsQUniformlyConvex E 2) :
    ∃ μ : ℝ, 1 ≤ μ ∧ ∀ x y : E, (1 / μ) * ‖x - y‖ ^ 2 ≤ lyapunovFunctional x y := by
  obtain ⟨μ, hμ1, hbg⟩ := huc.exists_two_mul_bregmanDist_two_ge
  refine ⟨μ, hμ1, fun x y ↦ ?_⟩
  rw [lyapunovFunctional_eq_two_mul_bregmanDist]
  exact hbg x y

/-- If `E` is a smooth and $2$-uniformly convex real normed space, then there exists `μ ≥ 1` such
that `(1 / (2 * μ)) * ‖x - y‖ ^ 2 ≤ (dualityMap ℝ x - dualityMap ℝ y) (x - y)` for all
`x, y : E`. -/
theorem exists_mul_norm_sub_sq_le_dualityMap (huc : IsQUniformlyConvex E 2) :
    ∃ μ : ℝ, 1 ≤ μ ∧
      ∀ x y : E, 1 / (2 * μ) * ‖x - y‖ ^ 2 ≤ (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
  obtain ⟨μ, hμ1, hphi⟩ := exists_mul_norm_sub_sq_le_lyapunov huc
  refine ⟨μ, hμ1, fun x y ↦ ?_⟩
  have hid := lyapunov_add_symm_eq x y
  have h1 := hphi x y
  have h2 := lyapunovFunctional_nonneg y x
  have hsum : (1 / μ) * ‖x - y‖ ^ 2 ≤ 2 * (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
    linarith
  have hdiv : 1 / (2 * μ) * ‖x - y‖ ^ 2 = (1 / 2 : ℝ) * ((1 / μ) * ‖x - y‖ ^ 2) := by ring
  rw [hdiv]
  linarith

/-- Rescaling `μ ↦ 2 * μ` in `exists_mul_norm_sub_sq_le_dualityMap` yields `μ ≥ 2` such that
`(1 / μ) * ‖x - y‖ ^ 2 ≤ (dualityMap ℝ x - dualityMap ℝ y) (x - y)` for all `x, y : E`. -/
theorem exists_two_le_mul_norm_sub_sq_le_dualityMap (huc : IsQUniformlyConvex E 2) :
    ∃ μ : ℝ, 2 ≤ μ ∧
      ∀ x y : E, (1 / μ) * ‖x - y‖ ^ 2 ≤ (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
  obtain ⟨μ, hμ1, hbound⟩ := exists_mul_norm_sub_sq_le_dualityMap huc
  exact ⟨2 * μ, by linarith, hbound⟩

/-- On a smooth real normed space, for a subset `C : Set E`, a dual monotone operator `A`
satisfying
`effectiveDomain A ⊆ C ⊆ dualityMap ℝ ⁻¹' operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul r A))`
for all `r > 0`, and `r > 0`, the resolvent `dualResolvent A r` maps `C` into `effectiveDomain A`
and is of firmly nonexpansive type on `C`. -/
theorem dualResolvent_isFirmlyNonexpansiveType_of_monotone
    {C : Set E} {A : E → Set (StrongDual ℝ E)} (hA : IsDualMonotone A)
    (hC_ran : ∀ r : ℝ, 0 < r →
      effectiveDomain A ⊆ C ∧
        C ⊆ dualityMap ℝ ⁻¹'
          operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul r A)))
    {r : ℝ} (hr : 0 < r) :
    Set.MapsTo (dualResolvent A r) C (effectiveDomain A) ∧
      IsFirmlyNonexpansiveType C (dualResolvent A r) :=
  ⟨fun _ hx ↦ dualResolvent_mem_effectiveDomain ((hC_ran r hr).2 hx),
    hA.isFirmlyNonexpansiveType_dualResolvent hr (hC_ran r hr).2⟩

/-- Under strict convexity on a smooth real normed space, for `r > 0` and `x ∈ C` with
`C ⊆ J⁻¹ ran(J + rA)`, `u = dualResolvent A r x` is uniquely characterized by
`∃ u' ∈ A u, dualityMap ℝ u + r • u' = dualityMap ℝ x`. -/
theorem dualResolvent_eq_iff_of_strictConvex [StrictConvexSpace ℝ E]
    {C : Set E} {A : E → Set (StrongDual ℝ E)} (hA : IsDualMonotone A)
    (hC_ran : ∀ r : ℝ, 0 < r →
      effectiveDomain A ⊆ C ∧
        C ⊆ dualityMap ℝ ⁻¹'
          operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul r A)))
    {r : ℝ} (hr : 0 < r) {x u : E} (hx : x ∈ C) :
    u = dualResolvent A r x ↔
      ∃ u' ∈ A u, dualityMap ℝ u + r • u' = dualityMap ℝ x :=
  hA.eq_dualResolvent_iff hr ((hC_ran r hr).2 hx)

end Preliminaries

end Papers.arxiv_2510_03774
