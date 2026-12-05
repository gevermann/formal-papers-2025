module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Rani, Rattan Lal, "Some Analytical
   Properties of Multivariate Fractal Functions in Lebesgue Spaces", arXiv:2504.06117 (v1),
   https://arxiv.org/abs/2504.06117v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2504_06117.InvariantMeasureLp
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Read–Bajraktarević Fixed Points, the $\alpha$-Fractal Operator, and Analytical Properties in $L^q$

This module formalizes Theorem `FIFinLp` (Section 3.1) and Section 3.2 (the Read–Bajraktarević
operator $T^\alpha$, the fractal operator $\mathcal{F}_{\Delta, L}^\alpha$, all eight parts of
Theorem `thm3`, convexity of $\mathcal{T}(\alpha) = \|T^\alpha(0)\|_q$, and relative Lipschitz
continuity with respect to $L$) of Kiran Rani and Rattan Lal, *"Some Analytical Properties of
Multivariate Fractal Functions in Lebesgue Spaces"*, `arXiv:2504.06117v1` (in Lean with standard
axioms):
1. **Existence and Uniqueness of $L^q$ Fractal Interpolation Functions (`FIFinLp`)**:
   Piecewise subrectangle Read–Bajraktarević operator
   $T_{\mathrm{FIF}}(g) = M_\alpha(\mathrm{subrectPullback}\,g) +
   \mathrm{subrectPiecewiseLp}(q_{\mathbf{j}})$ on $L^q(G.\mathrm{Domain}, \mu_p)$
   ($1 \le q \le \infty$), strict contraction for $\|\alpha\|_\infty < 1$, and unique fixed point
   `GridIFS.lpFIF` satisfying the self-referential $\mu_p$-a.e. equation.
2. **$\alpha$-Fractal Operator $\mathcal{F}_{\Delta, L}^\alpha$**:
   The affine Read–Bajraktarević operator
   $T_f^\alpha(g) = f + M_\alpha(\mathrm{subrectPullback}(g - Lf))$, its unique fixed point
   `GridIFS.fractalFn`, linearity and operator-norm continuity yielding
   `GridIFS.fractalOp : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)`, and the
   self-referential equation `\eqref{D4}`.
3. **Eight Analytical Properties (`thm3` parts (1)–(8))**:
   perturbation error and $\alpha = 0$ identity; operator norm bound; boundedness below and
   injectivity under $\|\alpha\|_\infty \|L\| < 1$; bounded invertibility, inverse norm bound, and
   topological automorphism under $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$; fixed-point
   correspondence (with a.e. nonvanishing guard for the converse direction); lower norm bound $1 \le
   \|\mathcal{F}_{\Delta, L}^\alpha\|$ when $1$ is an eigenvalue of $L$; non-compactness when
   $p_{\mathbf{j}} < 1$ and $\|\alpha\|_\infty \|L\| < 1$; Fredholmness with index zero under
   $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$.
4. **Convexity and Relative Lipschitz Continuity**:
   Convexity of $\alpha \mapsto \|T_f^\alpha(0)\|_q$ on the unit ball of $L^\infty(\mu_p)$ and
   relative Lipschitz continuity of $\mathcal{F}_{\Delta, L}^\alpha$ for arbitrary (possibly
   nonlinear) $L : L^q \to L^q$.

## Main declarations

- `GridIFS.lpRBOp`, `GridIFS.contractingWith_lpRBOp`, `GridIFS.lpFIF`, `GridIFS.lpFIF_isFixedPt`,
  `GridIFS.existsUnique_lpFIF`, `GridIFS.lpFIF_ae_eq`.
- `GridIFS.rbOp`, `GridIFS.contractingWith_rbOp`, `GridIFS.fractalFn`,
  `GridIFS.fractalFn_ae_eq`, `GridIFS.fractalOp`, `GridIFS.fractalOp_apply`,
  `GridIFS.fractalOpEquiv`.
- `GridIFS.norm_fractalFn_sub_le`, `GridIFS.norm_fractalFn_sub_le_of_lt`,
  `GridIFS.fractalOp_zero`, `GridIFS.opNorm_fractalOp_le`, `GridIFS.norm_le_fractalOp_mul`,
  `GridIFS.injective_fractalOp`, `GridIFS.isUnit_fractalOp`, `GridIFS.opNorm_fractalOp_inv_le`,
  `GridIFS.isFixedPt_fractalOp_of_isFixedPt`, `GridIFS.isFixedPt_of_isFixedPt_fractalFn`,
  `GridIFS.isFixedPt_fractalOp_iff`,
  `GridIFS.one_le_opNorm_fractalOp_of_hasEigenvalue`, `GridIFS.not_isCompactOperator_fractalOp`,
  `GridIFS.isFredholm_fractalOp`, `GridIFS.index_fractalOp_eq_zero`.
- `GridIFS.convexOn_rbZeroNorm`, `GridIFS.relLipschitz_fractalFn`.

## Source correspondence

- `SAPMFFLS.tex`:
  - Section 3.1 Theorem `\label{FIFinLp}` (lines 239–276): `GridIFS.existsUnique_lpFIF`,
    `GridIFS.lpFIF_ae_eq`.
  - Section 3.2 eqs. `\eqref{D3}`–`\eqref{D4}` (lines 281–304): `GridIFS.rbOp`,
    `GridIFS.fractalFn`, `GridIFS.fractalOp`, `GridIFS.fractalFn_ae_eq`.
  - Theorem `\label{thm3}` parts (1)–(8) (lines 306–388): `GridIFS.norm_fractalFn_sub_le_of_lt`
    and `GridIFS.fractalOp_zero` (1), `GridIFS.fractalOp` and `GridIFS.opNorm_fractalOp_le` (2),
    `GridIFS.norm_le_fractalOp_mul` and `GridIFS.injective_fractalOp` (3),
    `GridIFS.isUnit_fractalOp`, `GridIFS.fractalOpEquiv`, and `GridIFS.opNorm_fractalOp_inv_le`
    (4), `GridIFS.isFixedPt_fractalOp_of_isFixedPt` and
    `GridIFS.isFixedPt_of_isFixedPt_fractalFn` / `GridIFS.isFixedPt_fractalOp_iff`
    (5), `GridIFS.one_le_opNorm_fractalOp_of_hasEigenvalue` (6),
    `GridIFS.not_isCompactOperator_fractalOp` (7), `GridIFS.isFredholm_fractalOp` and
    `GridIFS.index_fractalOp_eq_zero` (8).
  - Theorem (lines 393–407): `GridIFS.convexOn_rbZeroNorm`.
  - Theorem (lines 409–444): `GridIFS.relLipschitz_fractalFn`.

## Formalization Notes

- In `\label{FIFinLp}` (lines 244–273), the proof defines $L^q_0$ with a boundary condition on
  $\partial\mathcal{I}^n$ and writes a minus sign before $q_{\mathbf{j}}$ in eq. (3) while
  concluding with $+ q_{\mathbf{j}}$; the contraction and fixed-point argument holds directly on
  $L^q(\mathcal{I}^n, \mu_p)$ ($1 \le q \le \infty$).
- In Theorem `\label{thm3}` parts (3) and (7), we write the proof's natural hypothesis
  $\|\alpha\|_\infty \|L\| < 1$ (agreeing with $\|\alpha\|_\infty < \|L\|^{-1}$ for $L \ne 0$ and
  remaining valid at $L = 0$); part (7) additionally requires non-degenerate branch weights
  ($p_{\mathbf{j}} < 1$) so that $L^q(\mathcal{I}^n, \mu_p)$ is infinite-dimensional (for a Dirac
  weight $p_{\mathbf{j}_0} = 1$, $\mathcal{F}_{\Delta, L}^\alpha$ is compact; see
  `erratum_thm3_part7_dirac_compact` in `BasisAndExamples.lean`).
- In Theorem `\label{thm3}` part (5), $Lf = f \implies f^\alpha = f$ holds unconditionally, while
  the converse $f^\alpha = f \implies Lf = f$ requires $\alpha \ne 0$ $\mu_p$-almost everywhere
  rather than $\|\alpha\|_\infty \ne 0$ alone (see `erratum_thm3_part5_ae_counterexample` in
  `BasisAndExamples.lean`).
- In Theorem `\label{thm3}` part (8), the paper's proof invokes Hilbert adjoints, whereas
  Fredholmness and index zero follow for all $1 \le q \le \infty$ from
  `ContinuousLinearEquiv.isFredholm` and `ContinuousLinearEquiv.index_eq_zero`.
- In the convexity theorem proof (line 396), the paper writes $v_{k, j_k}(y_k)$ instead of
  $v_{k, j_k}^{-1}(y_k)$; `GridIFS.convexOn_rbZeroNorm` formalizes the pullback operator
  $T^\alpha(0)$ of eq. `\eqref{D3}`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06117

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GridIFS

/-! ### 1. $L^q$ Fractal Interpolation Functions (`FIFinLp`) -/

section LpFIF

variable (G : GridIFS) (p : G.SubrectIndex → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Read–Bajraktarević operator $T_{\mathrm{FIF}}(g) = M_\alpha(P_{\mathrm{sub}}(g)) +
\mathrm{subrectPiecewiseLp}(q_{\mathbf{j}})$ on $L^q(G.\mathrm{Domain}, \mu_p)$. -/
noncomputable def lpRBOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p))
    (g : Lp ℝ q (G.invMeasure p)) : Lp ℝ q (G.invMeasure p) :=
  G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q g) +
    G.subrectPiecewiseLp p hp0 hp1 q qBranches

/-- Definitional equality for `GridIFS.lpRBOp`. -/
lemma lpRBOp_def (α : Lp ℝ ⊤ (G.invMeasure p))
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p))
    (g : Lp ℝ q (G.invMeasure p)) :
    G.lpRBOp p hp0 hp1 q α qBranches g =
      G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q g) +
        G.subrectPiecewiseLp p hp0 hp1 q qBranches := rfl

lemma dist_lpRBOp_le (α : Lp ℝ ⊤ (G.invMeasure p))
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p))
    (g₁ g₂ : Lp ℝ q (G.invMeasure p)) :
    dist (G.lpRBOp p hp0 hp1 q α qBranches g₁) (G.lpRBOp p hp0 hp1 q α qBranches g₂) ≤
      ‖α‖₊ * dist g₁ g₂ := by
  have hsub : G.lpRBOp p hp0 hp1 q α qBranches g₁ - G.lpRBOp p hp0 hp1 q α qBranches g₂ =
      G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g₁ - g₂)) := by
    simp only [lpRBOp_def, add_sub_add_right_eq_sub, map_sub]
  rw [dist_eq_norm, hsub, dist_eq_norm]
  calc ‖G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g₁ - g₂))‖
      ≤ ‖α‖ * ‖G.subrectPullback p hp0 hp1 q (g₁ - g₂)‖ := G.norm_mulLInfLp_le p q α _
    _ = ‖α‖ * ‖g₁ - g₂‖ := by rw [G.norm_subrectPullback]

/-- `GridIFS.lpRBOp` is `‖α‖₊`-Lipschitz on $L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem lipschitzWith_lpRBOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    LipschitzWith ‖α‖₊ (G.lpRBOp p hp0 hp1 q α qBranches) :=
  LipschitzWith.of_dist_le_mul (G.dist_lpRBOp_le p hp0 hp1 q α qBranches)

/-- Under $\|\alpha\|_{L^\infty(\mu_p)} < 1$, `GridIFS.lpRBOp` is a strict contraction on the
complete space $L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem contractingWith_lpRBOp (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    ContractingWith ‖α‖₊ (G.lpRBOp p hp0 hp1 q α qBranches) :=
  ⟨hα, G.lipschitzWith_lpRBOp p hp0 hp1 q α qBranches⟩

/-- Unique $L^q(G.\mathrm{Domain}, \mu_p)$ fractal interpolation function associated with
scaling `α` ($\|\alpha\|_\infty < 1$) and branch data `qBranches`. -/
noncomputable def lpFIF (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) : Lp ℝ q (G.invMeasure p) :=
  (G.contractingWith_lpRBOp p hp0 hp1 q α hα qBranches).fixedPoint
    (G.lpRBOp p hp0 hp1 q α qBranches)

/-- Definitional equality for `GridIFS.lpFIF`. -/
lemma lpFIF_def (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    G.lpFIF p hp0 hp1 q α hα qBranches =
      (G.contractingWith_lpRBOp p hp0 hp1 q α hα qBranches).fixedPoint
        (G.lpRBOp p hp0 hp1 q α qBranches) := rfl

/-- Fixed-point property $T_{\mathrm{FIF}}(h^*) = h^*$ for `GridIFS.lpFIF`. -/
theorem lpFIF_isFixedPt (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    Function.IsFixedPt (G.lpRBOp p hp0 hp1 q α qBranches)
      (G.lpFIF p hp0 hp1 q α hα qBranches) :=
  ContractingWith.fixedPoint_isFixedPt (G.contractingWith_lpRBOp p hp0 hp1 q α hα qBranches)

/-- Existence and uniqueness of the $L^q(G.\mathrm{Domain}, \mu_p)$ Read–Bajraktarević fixed
point when $\alpha \in L^\infty(\mu_p)$ satisfies $\|\alpha\|_\infty < 1$ and $q_{\mathbf{j}}
\in L^q(\mu_p)$ for all $\mathbf{j}$. -/
theorem existsUnique_lpFIF (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    ∃! h : Lp ℝ q (G.invMeasure p), G.lpRBOp p hp0 hp1 q α qBranches h = h :=
  ⟨G.lpFIF p hp0 hp1 q α hα qBranches, G.lpFIF_isFixedPt p hp0 hp1 q α hα qBranches,
    fun _ hh ↦ (ContractingWith.fixedPoint_unique
      (G.contractingWith_lpRBOp p hp0 hp1 q α hα qBranches) hh)⟩

/-- Almost-everywhere self-referential equation on each subrectangle $R_{\mathbf{j}}$:
$h^*(y) = \alpha(y)\, h^*(\Theta_{\mathbf{j}}^{-1}(y)) +
q_{\mathbf{j}}(\Theta_{\mathbf{j}}^{-1}(y))$ for $\mu_p$-almost every $y \in R_{\mathbf{j}}$. -/
theorem lpFIF_ae_eq (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (qBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      (G.lpFIF p hp0 hp1 q α hα qBranches : G.Domain → ℝ) y =
        (α : G.Domain → ℝ) y *
          (G.lpFIF p hp0 hp1 q α hα qBranches : G.Domain → ℝ) (G.branchInv j y) +
          (qBranches j : G.Domain → ℝ) (G.branchInv j y) := by
  let h := G.lpFIF p hp0 hp1 q α hα qBranches
  have hfix : G.lpRBOp p hp0 hp1 q α qBranches h = h :=
    G.lpFIF_isFixedPt p hp0 hp1 q α hα qBranches
  have hadd := Lp.coeFn_add (G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q h))
    (G.subrectPiecewiseLp p hp0 hp1 q qBranches)
  have hmul := G.mulLInfLp_ae_eq p q α (G.subrectPullback p hp0 hp1 q h)
  have hpull := G.subrectPullback_ae_eq p hp0 hp1 q h j
  have hq := G.subrectPiecewiseLp_ae_eq p hp0 hp1 q qBranches j
  have hEq : (⇑h : G.Domain → ℝ) =ᵐ[G.invMeasure p]
      ⇑(G.lpRBOp p hp0 hp1 q α qBranches h) := by rw [hfix]
  filter_upwards [hEq, hadd, hmul, hpull, hq] with y hy0 hy1 hy2 hy3 hy4 hyj
  rw [hy0, lpRBOp_def, hy1, Pi.add_apply, hy2, hy3 hyj, hy4 hyj]

end LpFIF

/-! ### 2. The Read–Bajraktarević Operator $T^\alpha$ and $\alpha$-Fractal Operator -/

section FractalOperatorDef

variable (G : GridIFS) (p : G.SubrectIndex → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Affine Read–Bajraktarević operator
$T_f^\alpha(g) = f + M_\alpha(P_{\mathrm{sub}}(g - Lf))$ on $L^q(G.\mathrm{Domain}, \mu_p)$ for
a general (possibly nonlinear) base map $L : L^q \to L^q$. -/
noncomputable def rbOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f g : Lp ℝ q (G.invMeasure p)) : Lp ℝ q (G.invMeasure p) :=
  f + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f))

/-- Definitional equality for `GridIFS.rbOp`. -/
lemma rbOp_def (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f g : Lp ℝ q (G.invMeasure p)) :
    G.rbOp p hp0 hp1 q α L f g =
      f + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f)) := rfl

/-- Almost-everywhere branch formula for `GridIFS.rbOp` on each subrectangle $R_{\mathbf{j}}$:
$T_f^\alpha(g)(y) = f(y) + \alpha(y)\bigl(g(\Theta_{\mathbf{j}}^{-1}(y)) -
(Lf)(\Theta_{\mathbf{j}}^{-1}(y))\bigr)$ for $\mu_p$-a.e. $y \in R_{\mathbf{j}}$. -/
theorem rbOp_ae_eq (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f g : Lp ℝ q (G.invMeasure p)) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      (G.rbOp p hp0 hp1 q α L f g : G.Domain → ℝ) y =
        (f : G.Domain → ℝ) y + (α : G.Domain → ℝ) y *
          ((g : G.Domain → ℝ) (G.branchInv j y) -
            (L f : G.Domain → ℝ) (G.branchInv j y)) := by
  have hadd := Lp.coeFn_add f (G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f)))
  have hmul := G.mulLInfLp_ae_eq p q α (G.subrectPullback p hp0 hp1 q (g - L f))
  have hpull := G.subrectPullback_ae_eq p hp0 hp1 q (g - L f) j
  have hsub := G.ae_restrict_comp_branchInv hp0 hp1 j (Lp.coeFn_sub g (L f))
  rw [ae_restrict_iff' (G.isClosed_subrect j).measurableSet] at hsub
  filter_upwards [hadd, hmul, hpull, hsub] with y hy1 hy2 hy3 hy4 hyj
  rw [rbOp_def, hy1, Pi.add_apply, hy2, hy3 hyj, hy4 hyj, Pi.sub_apply]

lemma dist_rbOp_le (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f g₁ g₂ : Lp ℝ q (G.invMeasure p)) :
    dist (G.rbOp p hp0 hp1 q α L f g₁) (G.rbOp p hp0 hp1 q α L f g₂) ≤ ‖α‖₊ * dist g₁ g₂ := by
  have hsub : G.rbOp p hp0 hp1 q α L f g₁ - G.rbOp p hp0 hp1 q α L f g₂ =
      G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g₁ - g₂)) := by
    have hmap : G.subrectPullback p hp0 hp1 q (g₁ - L f) -
        G.subrectPullback p hp0 hp1 q (g₂ - L f) =
        G.subrectPullback p hp0 hp1 q (g₁ - g₂) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [rbOp_def, rbOp_def, add_sub_add_left_eq_sub, ← map_sub, hmap]
  rw [dist_eq_norm, hsub, dist_eq_norm]
  calc ‖G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g₁ - g₂))‖
      ≤ ‖α‖ * ‖G.subrectPullback p hp0 hp1 q (g₁ - g₂)‖ := G.norm_mulLInfLp_le p q α _
    _ = ‖α‖ * ‖g₁ - g₂‖ := by rw [G.norm_subrectPullback]

/-- `GridIFS.rbOp` is `‖α‖₊`-Lipschitz in its second argument. -/
theorem lipschitzWith_rbOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    LipschitzWith ‖α‖₊ (G.rbOp p hp0 hp1 q α L f) :=
  LipschitzWith.of_dist_le_mul (G.dist_rbOp_le p hp0 hp1 q α L f)

/-- Under $\|\alpha\|_{L^\infty(\mu_p)} < 1$, `GridIFS.rbOp` is a strict contraction on
$L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem contractingWith_rbOp (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ContractingWith ‖α‖₊ (G.rbOp p hp0 hp1 q α L f) :=
  ⟨hα, G.lipschitzWith_rbOp p hp0 hp1 q α L f⟩

/-- The $\alpha$-fractal function $f^\alpha \in L^q(G.\mathrm{Domain}, \mu_p)$ associated with a
germ function $f \in L^q(\mu_p)$, base operator $L$, and scaling function $\alpha$ with
$\|\alpha\|_\infty < 1$. -/
noncomputable def fractalFn (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) : Lp ℝ q (G.invMeasure p) :=
  (G.contractingWith_rbOp p hp0 hp1 q α hα L f).fixedPoint (G.rbOp p hp0 hp1 q α L f)

/-- Definitional equality for `GridIFS.fractalFn`. -/
lemma fractalFn_def (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    G.fractalFn p hp0 hp1 q α hα L f =
      (G.contractingWith_rbOp p hp0 hp1 q α hα L f).fixedPoint (G.rbOp p hp0 hp1 q α L f) := rfl

/-- Fixed-point identity $T_f^\alpha(f^\alpha) = f^\alpha$ in $L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem fractalFn_isFixedPt (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    Function.IsFixedPt (G.rbOp p hp0 hp1 q α L f) (G.fractalFn p hp0 hp1 q α hα L f) :=
  ContractingWith.fixedPoint_isFixedPt (G.contractingWith_rbOp p hp0 hp1 q α hα L f)

/-- Uniqueness of the fixed point of `GridIFS.rbOp`. -/
theorem fractalFn_unique (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    {f g : Lp ℝ q (G.invMeasure p)} (hg : G.rbOp p hp0 hp1 q α L f g = g) :
    g = G.fractalFn p hp0 hp1 q α hα L f :=
  ContractingWith.fixedPoint_unique (G.contractingWith_rbOp p hp0 hp1 q α hα L f) hg

/-- Operator fixed-point equation:
$f^\alpha = f + M_\alpha(P_{\mathrm{sub}}(f^\alpha - Lf))$. -/
theorem fractalFn_eq (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    G.fractalFn p hp0 hp1 q α hα L f =
      f + G.mulLInfLp p q α
        (G.subrectPullback p hp0 hp1 q (G.fractalFn p hp0 hp1 q α hα L f - L f)) :=
  (G.fractalFn_isFixedPt p hp0 hp1 q α hα L f).symm

/-- Almost-everywhere self-referential equation on each subrectangle $R_{\mathbf{j}}$:
$f^\alpha(y) = f(y) + \alpha(y)\bigl(f^\alpha(\Theta_{\mathbf{j}}^{-1}(y)) -
(Lf)(\Theta_{\mathbf{j}}^{-1}(y))\bigr)$ for $\mu_p$-a.e. $y \in R_{\mathbf{j}}$. -/
theorem fractalFn_ae_eq (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      (G.fractalFn p hp0 hp1 q α hα L f : G.Domain → ℝ) y =
        (f : G.Domain → ℝ) y + (α : G.Domain → ℝ) y *
          ((G.fractalFn p hp0 hp1 q α hα L f : G.Domain → ℝ) (G.branchInv j y) -
            (L f : G.Domain → ℝ) (G.branchInv j y)) := by
  have hfix : G.rbOp p hp0 hp1 q α L f (G.fractalFn p hp0 hp1 q α hα L f) =
      G.fractalFn p hp0 hp1 q α hα L f := G.fractalFn_isFixedPt p hp0 hp1 q α hα L f
  have hrb := G.rbOp_ae_eq p hp0 hp1 q α L f (G.fractalFn p hp0 hp1 q α hα L f) j
  have hEq : (⇑(G.fractalFn p hp0 hp1 q α hα L f) : G.Domain → ℝ) =ᵐ[G.invMeasure p]
      ⇑(G.rbOp p hp0 hp1 q α L f (G.fractalFn p hp0 hp1 q α hα L f)) := by rw [hfix]
  filter_upwards [hEq, hrb] with y hy0 hyrb hyj
  exact hy0.trans (hyrb hyj)

lemma fractalFn_add (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (f g : Lp ℝ q (G.invMeasure p)) :
    G.fractalFn p hp0 hp1 q α hα L (f + g) =
      G.fractalFn p hp0 hp1 q α hα L f + G.fractalFn p hp0 hp1 q α hα L g := by
  symm; refine G.fractalFn_unique p hp0 hp1 q α hα L ?_
  have h₁ := G.fractalFn_isFixedPt p hp0 hp1 q α hα L f
  have h₂ := G.fractalFn_isFixedPt p hp0 hp1 q α hα L g
  rw [rbOp_def, map_add, show G.fractalFn p hp0 hp1 q α hα L f +
    G.fractalFn p hp0 hp1 q α hα L g - (L f + L g) =
    (G.fractalFn p hp0 hp1 q α hα L f - L f) +
    (G.fractalFn p hp0 hp1 q α hα L g - L g) by abel, map_add, map_add]
  calc f + g + (G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
        (G.fractalFn p hp0 hp1 q α hα L f - L f)) +
        G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
        (G.fractalFn p hp0 hp1 q α hα L g - L g)))
      = (f + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
          (G.fractalFn p hp0 hp1 q α hα L f - L f))) +
        (g + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
          (G.fractalFn p hp0 hp1 q α hα L g - L g))) := by abel
    _ = G.fractalFn p hp0 hp1 q α hα L f + G.fractalFn p hp0 hp1 q α hα L g := by
        rw [← rbOp_def, ← rbOp_def, h₁, h₂]

lemma fractalFn_smul (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (c : ℝ) (f : Lp ℝ q (G.invMeasure p)) :
    G.fractalFn p hp0 hp1 q α hα L (c • f) = c • G.fractalFn p hp0 hp1 q α hα L f := by
  symm; refine G.fractalFn_unique p hp0 hp1 q α hα L ?_
  have hf := G.fractalFn_isFixedPt p hp0 hp1 q α hα L f
  rw [rbOp_def, map_smul, ← smul_sub, map_smul, map_smul, ← smul_add]
  rw [← rbOp_def, hf]

/-- Intermediate perturbation norm bound $\|f^\alpha - f\|_q \le \|\alpha\|_\infty \|f^\alpha -
L(f)\|_q$ (valid for arbitrary $L : L^q \to L^q$). -/
theorem norm_fractalFn_sub_le (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.fractalFn p hp0 hp1 q α hα L f - f‖ ≤
      ‖α‖ * ‖G.fractalFn p hp0 hp1 q α hα L f - L f‖ := by
  have hsub : G.fractalFn p hp0 hp1 q α hα L f - f =
      G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
        (G.fractalFn p hp0 hp1 q α hα L f - L f)) := by
    rw [sub_eq_iff_eq_add', ← G.fractalFn_eq p hp0 hp1 q α hα L f]
  rw [hsub]
  calc ‖G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q
        (G.fractalFn p hp0 hp1 q α hα L f - L f))‖
      ≤ ‖α‖ * ‖G.subrectPullback p hp0 hp1 q
        (G.fractalFn p hp0 hp1 q α hα L f - L f)‖ := G.norm_mulLInfLp_le p q α _
    _ = ‖α‖ * ‖G.fractalFn p hp0 hp1 q α hα L f - L f‖ := by rw [G.norm_subrectPullback]

/-- Perturbation bound:
$\|f^\alpha - f\|_q \le \frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty} \|f - L(f)\|_q$. -/
theorem norm_fractalFn_sub_le_of_lt (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.fractalFn p hp0 hp1 q α hα L f - f‖ ≤
      (‖α‖ / (1 - ‖α‖)) * ‖f - L f‖ := by
  have h1 : ‖G.fractalFn p hp0 hp1 q α hα L f - f‖ ≤
      ‖α‖ * (‖G.fractalFn p hp0 hp1 q α hα L f - f‖ + ‖f - L f‖) := by
    refine (G.norm_fractalFn_sub_le p hp0 hp1 q α hα L f).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg α)
    simpa [sub_eq_add_neg, add_assoc] using norm_add_le
      (G.fractalFn p hp0 hp1 q α hα L f - f) (f - L f)
  have hgap : 0 < 1 - ‖α‖ := sub_pos.mpr hα
  rw [mul_add] at h1
  have h2 : (1 - ‖α‖) * ‖G.fractalFn p hp0 hp1 q α hα L f - f‖ ≤ ‖α‖ * ‖f - L f‖ := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap, mul_comm]
  exact h2

/-- The bounded linear $\alpha$-fractal operator
$\mathcal{F}_{\Delta, L}^\alpha : L^q(G.\mathrm{Domain}, \mu_p) \toL[\mathbb{R}]
L^q(G.\mathrm{Domain}, \mu_p)$ sending $f \mapsto f^\alpha$ for bounded linear
$L : L^q \toL[\mathbb{R}] L^q$ and $\|\alpha\|_\infty < 1$. -/
noncomputable def fractalOp (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) :
    Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p) :=
  LinearMap.mkContinuous
    { toFun := G.fractalFn p hp0 hp1 q α hα L
      map_add' := G.fractalFn_add p hp0 hp1 q α hα L
      map_smul' := G.fractalFn_smul p hp0 hp1 q α hα L }
    (1 + (‖α‖ / (1 - ‖α‖)) * ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)
    fun f ↦ by
      have htri : ‖G.fractalFn p hp0 hp1 q α hα L f‖ ≤
          ‖G.fractalFn p hp0 hp1 q α hα L f - f‖ + ‖f‖ := by
        simpa using norm_add_le (G.fractalFn p hp0 hp1 q α hα L f - f) f
      have hpert := G.norm_fractalFn_sub_le_of_lt p hp0 hp1 q α hα L f
      have hLf : ‖f - L f‖ ≤
          ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖ := by
        simpa using (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L).le_opNorm f
      have hc : 0 ≤ ‖α‖ / (1 - ‖α‖) := div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le
      calc ‖G.fractalFn p hp0 hp1 q α hα L f‖
          ≤ (‖α‖ / (1 - ‖α‖)) *
              (‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖) + ‖f‖ := by
            linarith [mul_le_mul_of_nonneg_left hLf hc]
        _ = (1 + (‖α‖ / (1 - ‖α‖)) *
              ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖) * ‖f‖ := by ring

/-- Pointwise evaluation `G.fractalOp p hp0 hp1 q α hα L f = G.fractalFn p hp0 hp1 q α hα L f`. -/
@[simp, grind =]
lemma fractalOp_apply (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    G.fractalOp p hp0 hp1 q α hα L f = G.fractalFn p hp0 hp1 q α hα L f := rfl

end FractalOperatorDef

/-! ### 3. Analytical Properties of $\mathcal{F}_{\Delta, L}^\alpha$ (`thm3` parts (1)–(8)) -/

section FractalOperatorProperties

variable (G : GridIFS) (p : G.SubrectIndex → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Perturbation bound for the bounded linear operator $\mathcal{F}_{\Delta, L}^\alpha$:
$\|\mathcal{F}_{\Delta, L}^\alpha(f) - f\|_q \le
\frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty} \|f - L(f)\|_q$. -/
theorem norm_fractalOp_sub_le (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.fractalOp p hp0 hp1 q α hα L f - f‖ ≤ (‖α‖ / (1 - ‖α‖)) * ‖f - L f‖ :=
  G.norm_fractalFn_sub_le_of_lt p hp0 hp1 q α hα L f

/-- When $\alpha = 0$, the fractal operator reduces to the identity:
$\mathcal{F}_{\Delta, L}^0 = \mathrm{Id}$. -/
theorem fractalOp_zero (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) :
    G.fractalOp p hp0 hp1 q 0 (by simp) L = ContinuousLinearMap.id ℝ _ := by
  ext1 f; rw [fractalOp_apply, ContinuousLinearMap.id_apply]
  symm; refine G.fractalFn_unique p hp0 hp1 q 0 (by simp) L ?_
  rw [rbOp_def, map_zero, zero_apply, add_zero]

/-- Operator norm estimate for $\mathcal{F}_{\Delta, L}^\alpha$:
$\|\mathcal{F}_{\Delta, L}^\alpha\| \le 1 +
\frac{\|\alpha\|_\infty \|\mathrm{Id} - L\|}{1 - \|\alpha\|_\infty}$. -/
theorem opNorm_fractalOp_le (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) :
    ‖G.fractalOp p hp0 hp1 q α hα L‖ ≤
      1 + (‖α‖ / (1 - ‖α‖)) *
        ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun f ↦ ?_
  · have hc : 0 ≤ ‖α‖ / (1 - ‖α‖) := div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le
    positivity
  · have h1 := G.norm_fractalOp_sub_le p hp0 hp1 q α hα L f
    have h2 : ‖f - L f‖ ≤
        ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖ := by
      simpa using (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L).le_opNorm f
    have htri : ‖G.fractalOp p hp0 hp1 q α hα L f‖ ≤
        ‖G.fractalOp p hp0 hp1 q α hα L f - f‖ + ‖f‖ := by
      simpa using norm_add_le (G.fractalOp p hp0 hp1 q α hα L f - f) f
    have hc : 0 ≤ ‖α‖ / (1 - ‖α‖) := div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le
    calc ‖G.fractalOp p hp0 hp1 q α hα L f‖
        ≤ (‖α‖ / (1 - ‖α‖)) *
            (‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖) + ‖f‖ := by
          linarith [mul_le_mul_of_nonneg_left h2 hc]
      _ = (1 + (‖α‖ / (1 - ‖α‖)) *
            ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖) * ‖f‖ := by ring

/-- Boundedness below estimate for $\mathcal{F}_{\Delta, L}^\alpha$:
$\frac{1 - \|\alpha\|_\infty \|L\|}{1 + \|\alpha\|_\infty} \|f\|_q \le
\|\mathcal{F}_{\Delta, L}^\alpha(f)\|_q$ whenever $\|\alpha\|_\infty \|L\| < 1$. -/
theorem norm_le_fractalOp_mul (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hαL : ‖α‖ * ‖L‖ < 1) (f : Lp ℝ q (G.invMeasure p)) :
    ‖f‖ ≤ ((1 + ‖α‖) / (1 - ‖α‖ * ‖L‖)) * ‖G.fractalOp p hp0 hp1 q α hα L f‖ := by
  have hgap : 0 < 1 - ‖α‖ * ‖L‖ := sub_pos.mpr hαL
  have h1 : ‖f‖ - ‖G.fractalOp p hp0 hp1 q α hα L f‖ ≤
      ‖G.fractalOp p hp0 hp1 q α hα L f - f‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 := G.norm_fractalFn_sub_le p hp0 hp1 q α hα L f
  have h3 : ‖G.fractalFn p hp0 hp1 q α hα L f - L f‖ ≤
      ‖G.fractalOp p hp0 hp1 q α hα L f‖ + ‖L‖ * ‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (L.le_opNorm f))
  have h4 : ‖f‖ - ‖G.fractalOp p hp0 hp1 q α hα L f‖ ≤
      ‖α‖ * (‖G.fractalOp p hp0 hp1 q α hα L f‖ + ‖L‖ * ‖f‖) := by
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg α)))
  have h5 : (1 - ‖α‖ * ‖L‖) * ‖f‖ ≤ (1 + ‖α‖) * ‖G.fractalOp p hp0 hp1 q α hα L f‖ := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap, mul_comm]
  exact h5

/-- When $\|\alpha\|_\infty \|L\| < 1$, $\mathcal{F}_{\Delta, L}^\alpha$ is bounded below:
$(1 - \|\alpha\|_\infty \|L\|)/(1 + \|\alpha\|_\infty) \|f\|_q \le
\|\mathcal{F}_{\Delta, L}^\alpha(f)\|_q$ with positive constant. -/
theorem fractalOp_bounded_below (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hαL : ‖α‖ * ‖L‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Lp ℝ q (G.invMeasure p),
      c * ‖f‖ ≤ ‖G.fractalOp p hp0 hp1 q α hα L f‖ := by
  refine ⟨(1 - ‖α‖ * ‖L‖) / (1 + ‖α‖),
    div_pos (sub_pos.mpr hαL) (add_pos_of_pos_of_nonneg one_pos (norm_nonneg α)), fun f ↦ ?_⟩
  have h := G.norm_le_fractalOp_mul p hp0 hp1 q α hα L hαL f
  have hpos1 : 0 < 1 - ‖α‖ * ‖L‖ := sub_pos.mpr hαL
  have hpos2 : 0 < 1 + ‖α‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg α)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos2]
  have h' : (1 - ‖α‖ * ‖L‖) * ‖f‖ ≤ (1 + ‖α‖) * ‖G.fractalOp p hp0 hp1 q α hα L f‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos1, mul_comm] at h; exact h
  linarith

/-- When $\|\alpha\|_\infty \|L\| < 1$, $\mathcal{F}_{\Delta, L}^\alpha$ is antilipschitz. -/
theorem antilipschitzWith_fractalOp (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hαL : ‖α‖ * ‖L‖ < 1) :
    AntilipschitzWith
      ⟨(1 + ‖α‖) / (1 - ‖α‖ * ‖L‖),
        div_nonneg (by linarith [norm_nonneg α]) (sub_pos.mpr hαL).le⟩
      (G.fractalOp p hp0 hp1 q α hα L) := by
  refine AntilipschitzWith.of_le_mul_dist fun f₁ f₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact G.norm_le_fractalOp_mul p hp0 hp1 q α hα L hαL (f₁ - f₂)

/-- When $\|\alpha\|_\infty \|L\| < 1$, $\mathcal{F}_{\Delta, L}^\alpha$ is injective. -/
theorem injective_fractalOp (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hαL : ‖α‖ * ‖L‖ < 1) :
    Function.Injective (G.fractalOp p hp0 hp1 q α hα L) :=
  (G.antilipschitzWith_fractalOp p hp0 hp1 q α hα L hαL).injective

lemma opNorm_id_sub_fractalOp_le (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) :
    ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - G.fractalOp p hp0 hp1 q α hα L‖ ≤
      (‖α‖ / (1 - ‖α‖)) * ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
  have hc : 0 ≤ (‖α‖ / (1 - ‖α‖)) *
      ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ :=
    mul_nonneg (div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f ↦ ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, norm_sub_rev]
  have h1 := G.norm_fractalOp_sub_le p hp0 hp1 q α hα L f
  have h2 : ‖f - L f‖ ≤
      ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖ := by
    simpa using (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L).le_opNorm f
  calc ‖G.fractalOp p hp0 hp1 q α hα L f - f‖
      ≤ (‖α‖ / (1 - ‖α‖)) * ‖f - L f‖ := h1
    _ ≤ (‖α‖ / (1 - ‖α‖)) *
        (‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le)
    _ = (‖α‖ / (1 - ‖α‖)) *
        ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ * ‖f‖ := by ring

lemma mul_opNorm_lt_one_of_lt_inv_one_add_opNorm_sub
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    ‖α‖ * ‖L‖ < 1 := by
  have hnormL : ‖L‖ ≤ 1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
    calc ‖L‖ = ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) -
          (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L)‖ := by simp
      _ ≤ ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p))‖ +
          ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := norm_sub_le _ _
      _ ≤ 1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ :=
          add_le_add ContinuousLinearMap.norm_id_le le_rfl
  have hpos : 0 < 1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
    linarith [norm_nonneg (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L)]
  calc ‖α‖ * ‖L‖
      ≤ ‖α‖ * (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖) :=
        mul_le_mul_of_nonneg_left hnormL (norm_nonneg α)
    _ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹ *
        (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖) :=
        mul_lt_mul_of_pos_right hcond hpos
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Under $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$, we automatically have
$\|\alpha\|_\infty < 1$. -/
lemma norm_lt_one_of_lt_inv_one_add_opNorm_sub (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    ‖α‖ < 1 := by
  have hle : 1 ≤ 1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
    linarith [norm_nonneg (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L)]
  exact hcond.trans_le (inv_le_one_of_one_le₀ hle)

/-- Under $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$, $\mathcal{F}_{\Delta, L}^\alpha$
is a unit (boundedly invertible) in the Banach algebra of bounded operators on
$L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem isUnit_fractalOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    IsUnit (G.fractalOp p hp0 hp1 q α
      (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L) := by
  have hα : ‖α‖ < 1 := norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond
  have hpos : 0 < 1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ := by
    linarith [norm_nonneg (ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L)]
  have hgap : 0 < 1 - ‖α‖ := sub_pos.mpr hα
  have hmul : ‖α‖ * ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖ < 1 - ‖α‖ := by
    have h1 : ‖α‖ * (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖) < 1 := by
      have hlt := mul_lt_mul_of_pos_right hcond hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at hlt
    linarith
  have hpert : ‖G.fractalOp p hp0 hp1 q α hα L - ContinuousLinearMap.id ℝ _‖ < 1 := by
    rw [norm_sub_rev]
    refine (G.opNorm_id_sub_fractalOp_le p hp0 hp1 q α hα L).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_one hgap]; exact hmul
  have hu : IsUnit ((1 : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) +
      (G.fractalOp p hp0 hp1 q α hα L - ContinuousLinearMap.id ℝ _)) :=
    NormedRing.isUnit_one_add_of_norm_lt_one hpert
  simpa [ContinuousLinearMap.one_def] using hu

/-- Topological automorphism (continuous linear equivalence) induced by
$\mathcal{F}_{\Delta, L}^\alpha$ when $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$. -/
noncomputable def fractalOpEquiv (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    Lp ℝ q (G.invMeasure p) ≃L[ℝ] Lp ℝ q (G.invMeasure p) :=
  let hα := norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    (G.isUnit_fractalOp p hp0 hp1 q α L hcond)
  ContinuousLinearEquiv.ofBijective (G.fractalOp p hp0 hp1 q α hα L)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp, grind =]
lemma coe_fractalOpEquiv (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    (G.fractalOpEquiv p hp0 hp1 q α L hcond :
        Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)) =
      G.fractalOp p hp0 hp1 q α
        (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L := by
  ext1 f; simp [fractalOpEquiv]

@[simp, grind =]
lemma fractalOpEquiv_apply (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹)
    (f : Lp ℝ q (G.invMeasure p)) :
    G.fractalOpEquiv p hp0 hp1 q α L hcond f =
      G.fractalOp p hp0 hp1 q α
        (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L f := by
  simp [fractalOpEquiv]

/-- Operator norm bound for the bounded inverse $(\mathcal{F}_{\Delta, L}^\alpha)^{-1}$:
$\|(\mathcal{F}_{\Delta, L}^\alpha)^{-1}\| \le \frac{1 + \|\alpha\|_\infty}{1 -
\|\alpha\|_\infty \|L\|}$ whenever $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$. -/
theorem opNorm_fractalOp_inv_le (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    ‖((G.fractalOpEquiv p hp0 hp1 q α L hcond).symm :
        Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))‖ ≤
      (1 + ‖α‖) / (1 - ‖α‖ * ‖L‖) := by
  have hα := norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond
  have hαL := mul_opNorm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (by linarith [norm_nonneg α]) (sub_pos.mpr hαL).le) fun g ↦ ?_
  let e := G.fractalOpEquiv p hp0 hp1 q α L hcond
  have hbound := G.norm_le_fractalOp_mul p hp0 hp1 q α hα L hαL (e.symm g)
  simpa [e, ← G.fractalOpEquiv_apply p hp0 hp1 q α L hcond] using hbound

/-- Fixed-point preservation (forward direction, unconditional): every fixed point $f$ of $L$
is a fixed point of $\mathcal{F}_{\Delta, L}^\alpha$. -/
theorem isFixedPt_fractalOp_of_isFixedPt (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    {f : Lp ℝ q (G.invMeasure p)} (hf : L f = f) :
    G.fractalFn p hp0 hp1 q α hα L f = f := by
  have h := G.norm_fractalFn_sub_le_of_lt p hp0 hp1 q α hα L f
  rw [hf, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Fixed-point characterization (converse direction): if $\alpha \ne 0$ $\mu_p$-almost
everywhere and $f^\alpha = f$, then $Lf = f$. -/
theorem isFixedPt_of_isFixedPt_fractalFn (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (hα_ae : ∀ᵐ y ∂(G.invMeasure p), (α : G.Domain → ℝ) y ≠ 0)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    {f : Lp ℝ q (G.invMeasure p)} (hf : G.fractalFn p hp0 hp1 q α hα L f = f) :
    L f = f := by
  have hzero : G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (f - L f)) = 0 := by
    have heq := G.fractalFn_eq p hp0 hp1 q α hα L f
    rw [hf] at heq
    exact (add_eq_left.mp heq.symm)
  have hmul : (G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (f - L f)) : G.Domain → ℝ) =ᵐ[
      G.invMeasure p] 0 := by rw [hzero]; exact Lp.coeFn_zero ℝ q (G.invMeasure p)
  have hpull_zero : G.subrectPullback p hp0 hp1 q (f - L f) = 0 := by
    refine Lp.ext ?_
    filter_upwards [G.mulLInfLp_ae_eq p q α (G.subrectPullback p hp0 hp1 q (f - L f)),
      hmul, hα_ae, Lp.coeFn_zero ℝ q (G.invMeasure p)] with y hy1 hy2 hyα hy0
    have hprod : (α : G.Domain → ℝ) y *
        (G.subrectPullback p hp0 hp1 q (f - L f) : G.Domain → ℝ) y = 0 := by
      simpa [Pi.zero_apply] using hy1.symm.trans hy2
    have hpull0 : (G.subrectPullback p hp0 hp1 q (f - L f) : G.Domain → ℝ) y = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hyα
    exact hpull0.trans hy0.symm
  have hnorm : ‖f - L f‖ = 0 := by
    rw [← G.norm_subrectPullback p hp0 hp1 q (f - L f), hpull_zero, norm_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- Equivalence of fixed-point sets of $L$ and $\mathcal{F}_{\Delta, L}^\alpha$ when $\alpha \ne
0$ $\mu_p$-almost everywhere. -/
theorem isFixedPt_fractalOp_iff (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (hα_ae : ∀ᵐ y ∂(G.invMeasure p), (α : G.Domain → ℝ) y ≠ 0)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    Function.IsFixedPt (G.fractalOp p hp0 hp1 q α hα L) f ↔ Function.IsFixedPt L f :=
  ⟨fun hf ↦ G.isFixedPt_of_isFixedPt_fractalFn p hp0 hp1 q α hα hα_ae L hf,
   fun hf ↦ G.isFixedPt_fractalOp_of_isFixedPt p hp0 hp1 q α hα L hf⟩

/-- Whenever $1$ belongs to the point spectrum (`Module.End.HasEigenvalue`) of $L$, the fractal
operator norm satisfies $1 \le \|\mathcal{F}_{\Delta, L}^\alpha\|$. -/
theorem one_le_opNorm_fractalOp_of_hasEigenvalue (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (heig : Module.End.HasEigenvalue (L : Module.End ℝ (Lp ℝ q (G.invMeasure p))) (1 : ℝ)) :
    1 ≤ ‖G.fractalOp p hp0 hp1 q α hα L‖ := by
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  obtain ⟨hv_eig, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
  have hLv : L v = v := by
    simpa [Module.End.mem_eigenspace_iff, one_smul] using hv_eig
  have hfix : G.fractalOp p hp0 hp1 q α hα L v = v :=
    G.isFixedPt_fractalOp_of_isFixedPt p hp0 hp1 q α hα L hLv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hle : ‖v‖ ≤ ‖G.fractalOp p hp0 hp1 q α hα L‖ * ‖v‖ := by
    calc ‖v‖ = ‖G.fractalOp p hp0 hp1 q α hα L v‖ := by rw [hfix]
      _ ≤ ‖G.fractalOp p hp0 hp1 q α hα L‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
  exact (mul_le_mul_iff_left₀ hv_pos).mp (by simpa [one_mul] using hle)

/-- Under $\|\alpha\|_\infty \|L\| < 1$ and non-degenerate branch weights ($p_{\mathbf{j}} < 1$),
$\mathcal{F}_{\Delta, L}^\alpha$ is not a compact operator on $L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem not_isCompactOperator_fractalOp (hplt : ∀ j, p j < 1)
    (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hαL : ‖α‖ * ‖L‖ < 1) :
    ¬ IsCompactOperator (G.fractalOp p hp0 hp1 q α hα L) := by
  intro hcomp
  have hanti := G.antilipschitzWith_fractalOp p hp0 hp1 q α hα L hαL
  let T := G.fractalOp p hp0 hp1 q α hα L
  have hclosed : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  let e : Lp ℝ q (G.invMeasure p) ≃L[ℝ] T.range := T.equivRange hanti.injective hclosed
  have hid_comp : IsCompactOperator (_root_.id : Lp ℝ q (G.invMeasure p) →
      Lp ℝ q (G.invMeasure p)) := by
    have hcod : IsCompactOperator (Set.codRestrict T T.range (fun x ↦ T.mem_range_self x)) :=
      hcomp.codRestrict (fun x ↦ T.mem_range_self x) hclosed
    have he_eq : (_root_.id : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p)) =
        (e.symm : T.range →L[ℝ] Lp ℝ q (G.invMeasure p)) ∘
          Set.codRestrict T T.range (fun x ↦ T.mem_range_self x) := by
      refine funext fun x ↦ ?_
      change x = e.symm ⟨T x, T.mem_range_self x⟩
      exact (e.symm_apply_apply x).symm
    rw [he_eq]
    exact hcod.clm_comp (e.symm : T.range →L[ℝ] Lp ℝ q (G.invMeasure p))
  exact G.not_finiteDimensional_Lp hp0 hp1 hplt q
    (FiniteDimensional.of_isCompactOperator_id hid_comp)

/-- Under $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$, $\mathcal{F}_{\Delta, L}^\alpha$
is a Fredholm operator on $L^q(G.\mathrm{Domain}, \mu_p)$. -/
theorem isFredholm_fractalOp (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    (G.fractalOp p hp0 hp1 q α
      (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L).IsFredholm := by
  have h := (G.fractalOpEquiv p hp0 hp1 q α L hcond).isFredholm
  rwa [G.coe_fractalOpEquiv] at h

/-- Under $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$, the Fredholm index of
$\mathcal{F}_{\Delta, L}^\alpha$ is zero. -/
theorem index_fractalOp_eq_zero (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    (G.fractalOp p hp0 hp1 q α
      (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L).index = 0 := by
  have h := (G.fractalOpEquiv p hp0 hp1 q α L hcond).index_eq_zero
  rwa [G.coe_fractalOpEquiv] at h

end FractalOperatorProperties

/-! ### 4. Convexity of $\|T^\alpha(0)\|_q$ and Relative Lipschitz Continuity -/

section ConvexityAndRelLipschitz

variable (G : GridIFS) (p : G.SubrectIndex → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The function $\mathcal{T}(\alpha) = \|T_f^\alpha(0)\|_q$ is convex on the open unit ball
$\{\alpha \in L^\infty(\mu_p) : \|\alpha\|_\infty < 1\}$. -/
theorem convexOn_rbZeroNorm
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ConvexOn ℝ {α : Lp ℝ ⊤ (G.invMeasure p) | ‖α‖ < 1}
      (fun α ↦ ‖G.rbOp p hp0 hp1 q α L f 0‖) := by
  have hconv : Convex ℝ {α : Lp ℝ ⊤ (G.invMeasure p) | ‖α‖ < 1} := by
    simpa [Metric.ball, dist_eq_norm] using
      (convex_ball (0 : Lp ℝ ⊤ (G.invMeasure p)) 1)
  refine ⟨hconv, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  let u : Lp ℝ q (G.invMeasure p) := G.subrectPullback p hp0 hp1 q (0 - L f)
  have hlin : G.rbOp p hp0 hp1 q (a • α₁ + b • α₂) L f 0 =
      a • G.rbOp p hp0 hp1 q α₁ L f 0 + b • G.rbOp p hp0 hp1 q α₂ L f 0 := by
    rw [rbOp_def, rbOp_def, rbOp_def]
    change f + G.mulLInfLp p q (a • α₁ + b • α₂) u =
      a • (f + G.mulLInfLp p q α₁ u) + b • (f + G.mulLInfLp p q α₂ u)
    have hmap : G.mulLInfLp p q (a • α₁ + b • α₂) u =
        a • G.mulLInfLp p q α₁ u + b • G.mulLInfLp p q α₂ u := by
      simp only [map_add, map_smul, add_apply, smul_apply]
    have hconst : (a + b) • f = f := by rw [hab, one_smul]
    calc f + G.mulLInfLp p q (a • α₁ + b • α₂) u
        = (a + b) • f + (a • G.mulLInfLp p q α₁ u + b • G.mulLInfLp p q α₂ u) := by
          rw [hconst, hmap]
      _ = a • (f + G.mulLInfLp p q α₁ u) + b • (f + G.mulLInfLp p q α₂ u) := by
          rw [add_smul, smul_add, smul_add]; abel
  dsimp only
  rw [hlin, smul_eq_mul, smul_eq_mul]
  calc ‖a • G.rbOp p hp0 hp1 q α₁ L f 0 + b • G.rbOp p hp0 hp1 q α₂ L f 0‖
      ≤ ‖a • G.rbOp p hp0 hp1 q α₁ L f 0‖ + ‖b • G.rbOp p hp0 hp1 q α₂ L f 0‖ := norm_add_le _ _
    _ = a * ‖G.rbOp p hp0 hp1 q α₁ L f 0‖ + b * ‖G.rbOp p hp0 hp1 q α₂ L f 0‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Difference bound for the Read–Bajraktarević operator in the germ variable $f$:
$\|T_{f_1}^\alpha(g) - T_{f_2}^\alpha(g)\|_q \le \|f_1 - f_2\|_q +
\|\alpha\|_\infty \|L(f_1) - L(f_2)\|_q$. -/
theorem norm_rbOp_sub_le (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f₁ f₂ g : Lp ℝ q (G.invMeasure p)) :
    ‖G.rbOp p hp0 hp1 q α L f₁ g - G.rbOp p hp0 hp1 q α L f₂ g‖ ≤
      ‖f₁ - f₂‖ + ‖α‖ * ‖L f₁ - L f₂‖ := by
  have hsub : G.rbOp p hp0 hp1 q α L f₁ g - G.rbOp p hp0 hp1 q α L f₂ g =
      (f₁ - f₂) - G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (L f₁ - L f₂)) := by
    rw [rbOp_def, rbOp_def]
    have hmap : G.subrectPullback p hp0 hp1 q (g - L f₁) -
        G.subrectPullback p hp0 hp1 q (g - L f₂) =
        -(G.subrectPullback p hp0 hp1 q (L f₁ - L f₂)) := by
      rw [← map_sub, ← map_neg]; congr 1; abel
    calc (f₁ + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f₁))) -
          (f₂ + G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f₂)))
        = (f₁ - f₂) + (G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f₁)) -
            G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (g - L f₂))) := by abel
      _ = (f₁ - f₂) + G.mulLInfLp p q α
            (-(G.subrectPullback p hp0 hp1 q (L f₁ - L f₂))) := by rw [← map_sub, hmap]
      _ = (f₁ - f₂) - G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (L f₁ - L f₂)) := by
            rw [map_neg, ← sub_eq_add_neg]
  rw [hsub]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  calc ‖G.mulLInfLp p q α (G.subrectPullback p hp0 hp1 q (L f₁ - L f₂))‖
      ≤ ‖α‖ * ‖G.subrectPullback p hp0 hp1 q (L f₁ - L f₂)‖ := G.norm_mulLInfLp_le p q α _
    _ = ‖α‖ * ‖L f₁ - L f₂‖ := by rw [G.norm_subrectPullback]

/-- Relative Lipschitz continuity of the (nonlinear) fractal operator $f \mapsto f^\alpha$ with
respect to an arbitrary map $L : L^q \to L^q$:
$\|f_1^\alpha - f_2^\alpha\|_q \le \frac{1}{1 - \|\alpha\|_\infty} \|f_1 - f_2\|_q +
\frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty} \|L(f_1) - L(f_2)\|_q$. -/
theorem relLipschitz_fractalFn (α : Lp ℝ ⊤ (G.invMeasure p)) (hα : ‖α‖ < 1)
    (L : Lp ℝ q (G.invMeasure p) → Lp ℝ q (G.invMeasure p))
    (f₁ f₂ : Lp ℝ q (G.invMeasure p)) :
    ‖G.fractalFn p hp0 hp1 q α hα L f₁ - G.fractalFn p hp0 hp1 q α hα L f₂‖ ≤
      (1 / (1 - ‖α‖)) * ‖f₁ - f₂‖ + (‖α‖ / (1 - ‖α‖)) * ‖L f₁ - L f₂‖ := by
  let h₁ := G.fractalFn p hp0 hp1 q α hα L f₁
  let h₂ := G.fractalFn p hp0 hp1 q α hα L f₂
  have hf₁ : G.rbOp p hp0 hp1 q α L f₁ h₁ = h₁ := G.fractalFn_isFixedPt p hp0 hp1 q α hα L f₁
  have hf₂ : G.rbOp p hp0 hp1 q α L f₂ h₂ = h₂ := G.fractalFn_isFixedPt p hp0 hp1 q α hα L f₂
  have hdiff : ‖h₁ - h₂‖ ≤
      ‖G.rbOp p hp0 hp1 q α L f₁ h₁ - G.rbOp p hp0 hp1 q α L f₂ h₁‖ +
      ‖G.rbOp p hp0 hp1 q α L f₂ h₁ - G.rbOp p hp0 hp1 q α L f₂ h₂‖ := by
    calc ‖h₁ - h₂‖ = ‖G.rbOp p hp0 hp1 q α L f₁ h₁ - G.rbOp p hp0 hp1 q α L f₂ h₂‖ := by
          rw [hf₁, hf₂]
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (G.rbOp p hp0 hp1 q α L f₂ h₁) _
  have hrb₁ := G.norm_rbOp_sub_le p hp0 hp1 q α L f₁ f₂ h₁
  have hrb₂ : ‖G.rbOp p hp0 hp1 q α L f₂ h₁ - G.rbOp p hp0 hp1 q α L f₂ h₂‖ ≤
      ‖α‖ * ‖h₁ - h₂‖ := by
    simpa [dist_eq_norm, coe_nnNorm] using
      G.dist_rbOp_le p hp0 hp1 q α L f₂ h₁ h₂
  have hcombined : (1 - ‖α‖) * ‖h₁ - h₂‖ ≤ ‖f₁ - f₂‖ + ‖α‖ * ‖L f₁ - L f₂‖ := by linarith
  have hgap : 0 < 1 - ‖α‖ := sub_pos.mpr hα
  have hdiv : ‖h₁ - h₂‖ ≤ (‖f₁ - f₂‖ + ‖α‖ * ‖L f₁ - L f₂‖) / (1 - ‖α‖) :=
    (le_div_iff₀ hgap).mpr (by linarith)
  refine hdiv.trans_eq ?_
  ring

end ConvexityAndRelLipschitz

end GridIFS

end Papers.arxiv_2504_06117
