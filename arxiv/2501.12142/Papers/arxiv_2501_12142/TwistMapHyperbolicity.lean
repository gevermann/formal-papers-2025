module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import Papers.arxiv_2501_12142.AubryCriterion
public import Papers.arxiv_2501_12142.Hyperbolicity
public import Papers.arxiv_2501_12142.MainTheorem
public import Papers.arxiv_2501_12142.Examples
public import PaperLib.Dynamics.Hyperbolic.DiscreteConeSplitting
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 & Section 1 Application: Twist-Map Orbit Hyperbolicity

This module formalizes the twist-map hyperbolicity theorem (`\label{thm:DefofHyperbolic}`,
Section 5) and the main short-range almost-periodic Frenkel–Kontorova theorem (Section 1) of
Jianxing Du and Xifeng Su, "Anti-integrable limits for generalized Frenkel-Kontorova models on
almost-periodic media" (`arXiv:2501.12142v1`), under standard Lean axioms.

We develop:
1. **Discrete Legendre transform and global $C^1$ twist map (`Section 5`)**: `discreteLegendre`,
   `negGradDeriv`, `negGradHomeo`, `twistMap`, and `twistMapEquiv`, proving that when
   $I, V \in C^2(\mathbb{R}^d; \mathbb{R})$ and
   $0 < \varepsilon \le \sigma_{\min}(\nabla^2 I(x)) \le \sigma_{\max}(\nabla^2 I(x)) \le
   \mathcal{E}$, $F_\lambda$ is a global $C^1$-diffeomorphism on $\mathbb{R}^d \times \mathbb{R}^d$
   whose orbits coincide with equilibria of $S_\lambda$ via
   $p_i = -\nabla I(u_i - u_{i+1}) - \lambda \nabla V(u_i)$, and every hyperbolic equilibrium $u$
   induces a hyperbolic orbit $\{(u_i, p_i)\}_{i \in \mathbb{Z}}$ (`twistMap_orbit_isHyperbolic`).
2. **Short-range almost-periodic Frenkel–Kontorova theorem (`Section 1`)**:
   `IsC2AlmostPeriodicReal`, `standardMap`, and `shortRange_almostPeriodic_fk_theorem`, showing
   that for any $C^2$ almost-periodic potential $V : \mathbb{R} \to \mathbb{R}$ with at least one
   non-degenerate critical point, there exists $\lambda_0 > 0$ such that for all
   $\lambda > \lambda_0$ and $\rho \in \mathbb{R}$, the equilibrium equation
   $u_{n+1} + u_{n-1} - 2 u_n - \lambda V'(u_n) = 0$ admits a solution with rotation number
   $\lim_{n \to \infty} (u_n - u_0)/n = \rho$ whose lifted sequence
   $\{(u_n, u_n - u_{n-1})\}_{n \in \mathbb{Z}}$ is a hyperbolic orbit of the standard map.
3. **Concrete non-degenerate and sharpness witnesses**: `fk_antiIntegrable_orbit_witness`,
   `not_isHyperbolicEquilibrium_zero_potential`, and `cos_shortRange_fk_witness`.

## Main declarations

- `Papers.arxiv_2501_12142.discreteLegendre`, `Papers.arxiv_2501_12142.negGradDeriv`,
  `Papers.arxiv_2501_12142.coe_negGradDeriv`,
  `Papers.arxiv_2501_12142.norm_negGradDeriv_symm_le`,
  `Papers.arxiv_2501_12142.negGradHomeo`, `Papers.arxiv_2501_12142.twistMap`,
  `Papers.arxiv_2501_12142.twistMapEquiv`, `Papers.arxiv_2501_12142.IsHyperbolicOrbit`,
  `Papers.arxiv_2501_12142.twistMap_orbit_isHyperbolic`: discrete Legendre transform, global
  $C^1$ twist map, hyperbolic splitting along orbits, and hyperbolicity of twist-map orbits.
- `Papers.arxiv_2501_12142.IsC2AlmostPeriodicReal`,
  `Papers.arxiv_2501_12142.standardMap`,
  `Papers.arxiv_2501_12142.shortRange_almostPeriodic_fk_theorem`: Section 1 short-range
  almost-periodic Frenkel–Kontorova theorem.
- `Papers.arxiv_2501_12142.fk_antiIntegrable_orbit_witness`,
  `Papers.arxiv_2501_12142.not_isHyperbolicEquilibrium_zero_potential`,
  `Papers.arxiv_2501_12142.cos_shortRange_fk_witness`: positive intended-domain and sharpness
  witnesses.

## Source correspondence

- Section 5 (`Hyperbolicity`, `anti_integrable_limit5Su.tex`):
  - `\label{thm:DefofHyperbolic}`: `discreteLegendre`, `twistMap`, `IsHyperbolicOrbit`,
    `twistMap_orbit_isHyperbolic`.
- Section 1 (`Introduction`, `anti_integrable_limit5Su.tex`):
  - Unlabelled main application theorem for \eqref{short}--\eqref{equilibrium}:
    `IsC2AlmostPeriodicReal`, `standardMap`, `shortRange_almostPeriodic_fk_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section TwistMapHyperbolicity

/-- Discrete Legendre transform $L(x, y) = (y, -\nabla I(x - y))$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def discreteLegendre {d : ℕ} (I : StateVec d → ℝ) :
    StateVec d × StateVec d → StateVec d × StateVec d :=
  fun p ↦ (p.2, -gradient I (p.1 - p.2))

/-- Definitional unfolding of `discreteLegendre`. -/
theorem discreteLegendre_def {d : ℕ} (I : StateVec d → ℝ) :
    discreteLegendre I = fun p ↦ (p.2, -gradient I (p.1 - p.2)) := rfl

/-- Pointwise evaluation of `discreteLegendre`. -/
@[simp, grind =]
theorem discreteLegendre_apply {d : ℕ} (I : StateVec d → ℝ) (x y : StateVec d) :
    discreteLegendre I (x, y) = (y, -gradient I (x - y)) := rfl

/-- Continuous linear automorphism $D(-\nabla I)(x) : \mathbb{R}^d \simeq_L \mathbb{R}^d$ under the
uniform lower singular-value bound $\sigma_{\min}(\nabla^2 I(x)) \ge \varepsilon > 0$. -/
noncomputable def negGradDeriv {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} {eps : ℝ}
    (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (x : StateVec d) : StateVec d ≃L[ℝ] StateVec d :=
  let T : StateVec d →L[ℝ] StateVec d := -fderiv ℝ (gradient I) x
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro v hv0
    have hle : eps * ‖v‖ ≤ ‖T v‖ := by
      dsimp only [T]; rw [neg_apply, norm_neg]
      exact (mul_le_mul_of_nonneg_right (hI_min x) (norm_nonneg v)).trans
        (minSingularValue_mul_norm_le hd _ v)
    have hv0' : T v = 0 := hv0
    rw [hv0', norm_zero] at hle
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle heps)
  (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv

/-- Underlying continuous linear map of `negGradDeriv` equals `-fderiv ℝ (gradient I) x`. -/
theorem coe_negGradDeriv {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} {eps : ℝ}
    (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (x : StateVec d) :
    (negGradDeriv hd heps hI_min x : StateVec d →L[ℝ] StateVec d) = -fderiv ℝ (gradient I) x :=
  rfl

/-- Operator norm bound `‖(negGradDeriv hd heps hI_min x).symm‖ ≤ eps⁻¹`. -/
theorem norm_negGradDeriv_symm_le {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} {eps : ℝ}
    (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (x : StateVec d) :
    ‖((negGradDeriv hd heps hI_min x).symm : StateVec d →L[ℝ] StateVec d)‖ ≤ eps⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr heps.le) fun w ↦ ?_
  let e := negGradDeriv hd heps hI_min x
  have hew : -fderiv ℝ (gradient I) x (e.symm w) = w := by
    have h1 : (e : StateVec d →L[ℝ] StateVec d) (e.symm w) = w := e.apply_symm_apply w
    rwa [coe_negGradDeriv] at h1
  have hle : eps * ‖e.symm w‖ ≤ ‖w‖ :=
    ((mul_le_mul_of_nonneg_right (hI_min x) (norm_nonneg _)).trans
      (minSingularValue_mul_norm_le hd _ _)).trans_eq (by rw [← norm_neg, hew])
  exact (inv_mul_cancel_left₀ heps.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr heps.le))

/-- Global homeomorphism $x \mapsto -\nabla I(x)$ on $\mathbb{R}^d$ under
$\sigma_{\min}(\nabla^2 I(x)) \ge \varepsilon > 0$. -/
noncomputable def negGradHomeo {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x)) :
    StateVec d ≃ₜ StateVec d :=
  PaperLib.Analysis.hadamardHomeomorph (le_rfl : (1 : WithTop ℕ∞) ≤ 1) (contDiff_gradient hI).neg
    (fun x ↦ coe_negGradDeriv hd heps hI_min x ▸
      ((differentiable_gradient hI x).hasFDerivAt.neg).fderiv.symm)
    (inv_pos.mpr heps) (norm_negGradDeriv_symm_le hd heps hI_min)

/-- Forward evaluation of `negGradHomeo`. -/
@[simp, grind =]
theorem negGradHomeo_apply {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (x : StateVec d) : negGradHomeo hd hI heps hI_min x = -gradient I x :=
  PaperLib.Analysis.hadamardHomeomorph_apply _ _ _ _ _ x

/-- Right-inverse identity for `negGradHomeo`. -/
theorem apply_negGradHomeo_symm {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (y : StateVec d) : -gradient I ((negGradHomeo hd hI heps hI_min).symm y) = y := by
  rw [← negGradHomeo_apply hd hI heps hI_min]
  exact (negGradHomeo hd hI heps hI_min).apply_symm_apply y

/-- Left-inverse identity for `negGradHomeo`. -/
@[simp]
theorem negGradHomeo_symm_apply {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (x : StateVec d) : (negGradHomeo hd hI heps hI_min).symm (-gradient I x) = x := by
  rw [← negGradHomeo_apply hd hI heps hI_min]
  exact (negGradHomeo hd hI heps hI_min).symm_apply_apply x

/-- $C^1$-regularity of `(negGradHomeo hd hI heps hI_min).symm`. -/
theorem contDiff_negGradHomeo_symm {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x)) :
    ContDiff ℝ 1 (negGradHomeo hd hI heps hI_min).symm :=
  PaperLib.Analysis.contDiff_hadamardHomeomorph_symm _ _ _ _ _

/-- Fréchet derivative of `(negGradHomeo hd hI heps hI_min).symm`. -/
theorem hasFDerivAt_negGradHomeo_symm {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) {eps : ℝ} (heps : 0 < eps)
    (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x)) (y : StateVec d) :
    HasFDerivAt (negGradHomeo hd hI heps hI_min).symm
      ((negGradDeriv hd heps hI_min
        ((negGradHomeo hd hI heps hI_min).symm y)).symm : StateVec d →L[ℝ] StateVec d) y :=
  PaperLib.Analysis.hasFDerivAt_hadamardHomeomorph_symm _ _ _ _ _ y

/-- Twist map $F_\lambda : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d \times \mathbb{R}^d$
associated with $S_\lambda(x, y) = I(x - y) + \lambda V(x)$. -/
noncomputable def twistMap {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (lam : ℝ) : StateVec d × StateVec d → StateVec d × StateVec d :=
  fun xp ↦ (xp.1 - (negGradHomeo hd hI heps hI_min).symm (xp.2 + lam • gradient V xp.1),
    xp.2 + lam • gradient V xp.1)

/-- Definitional unfolding of `twistMap`. -/
theorem twistMap_def {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (lam : ℝ) :
    twistMap hd hI heps hI_min V lam = fun xp ↦
      (xp.1 - (negGradHomeo hd hI heps hI_min).symm (xp.2 + lam • gradient V xp.1),
        xp.2 + lam • gradient V xp.1) := rfl

/-- Pointwise evaluation of `twistMap`. -/
@[simp, grind =]
theorem twistMap_apply {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (lam : ℝ) (x p : StateVec d) :
    twistMap hd hI heps hI_min V lam (x, p) =
      (x - (negGradHomeo hd hI heps hI_min).symm (p + lam • gradient V x),
        p + lam • gradient V x) := rfl

/-- Defining implicit equations $F_\lambda(x, p) = (y, p') \iff
p = -\nabla I(x - y) - \lambda \nabla V(x) \land p' = -\nabla I(x - y)$. -/
theorem twistMap_eq_iff {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (lam : ℝ) (x p y p' : StateVec d) :
    twistMap hd hI heps hI_min V lam (x, p) = (y, p') ↔
      p = -gradient I (x - y) - lam • gradient V x ∧ p' = -gradient I (x - y) := by
  rw [twistMap_apply, Prod.mk.injEq]; refine ⟨fun ⟨hy, hp'⟩ ↦ ?_, fun ⟨hp, hp'⟩ ↦ ?_⟩
  · have hgrad : -gradient I (x - y) = p' :=
      (by rw [← hy, ← hp']; abel : x - y = (negGradHomeo hd hI heps hI_min).symm p') ▸
        apply_negGradHomeo_symm hd hI heps hI_min p'
    exact ⟨by rw [hgrad, ← hp']; abel, hgrad.symm⟩
  · have hsum : p + lam • gradient V x = p' := by rw [hp, hp']; abel
    have hneg : (negGradHomeo hd hI heps hI_min).symm p' = x - y := by
      rw [hp']; exact negGradHomeo_symm_apply hd hI heps hI_min (x - y)
    exact ⟨by rw [hsum, hneg]; abel, hsum⟩

/-- Bundled global homeomorphism `(StateVec d × StateVec d) ≃ₜ (StateVec d × StateVec d)`
realizing `twistMap`. -/
noncomputable def twistMapEquiv {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) :
    (StateVec d × StateVec d) ≃ₜ (StateVec d × StateVec d) where
  toFun := twistMap hd hI heps hI_min V lam
  invFun yp := (yp.1 + (negGradHomeo hd hI heps hI_min).symm yp.2,
    yp.2 - lam • gradient V (yp.1 + (negGradHomeo hd hI heps hI_min).symm yp.2))
  left_inv xp := by rcases xp with ⟨x, p⟩; simp [twistMap_apply]
  right_inv yp := by rcases yp with ⟨y, p'⟩; simp [twistMap_apply]
  continuous_toFun :=
    (continuous_fst.sub ((contDiff_negGradHomeo_symm hd hI heps hI_min).continuous.comp
      (continuous_snd.add ((continuous_const (y := lam)).smul
        ((contDiff_gradient hV).continuous.comp continuous_fst))))).prodMk
      (continuous_snd.add ((continuous_const (y := lam)).smul
        ((contDiff_gradient hV).continuous.comp continuous_fst)))
  continuous_invFun :=
    (continuous_fst.add
      ((contDiff_negGradHomeo_symm hd hI heps hI_min).continuous.comp continuous_snd)).prodMk
      (continuous_snd.sub ((continuous_const (y := lam)).smul
        ((contDiff_gradient hV).continuous.comp (continuous_fst.add
          ((contDiff_negGradHomeo_symm hd hI heps hI_min).continuous.comp continuous_snd)))))

/-- Coercion of `twistMapEquiv` to a function recovers `twistMap`. -/
theorem coe_twistMapEquiv {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) :
    (twistMapEquiv hd hI heps hI_min V hV lam :
      StateVec d × StateVec d → StateVec d × StateVec d) = twistMap hd hI heps hI_min V lam := rfl

/-- Evaluation of `(twistMapEquiv ...).symm`. -/
@[simp, grind =]
theorem twistMapEquiv_symm_apply {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) (y p' : StateVec d) :
    (twistMapEquiv hd hI heps hI_min V hV lam).symm (y, p') =
      (y + (negGradHomeo hd hI heps hI_min).symm p',
        p' - lam • gradient V (y + (negGradHomeo hd hI heps hI_min).symm p')) := rfl

/-- $C^1$-regularity of `twistMap`. -/
theorem contDiff_twistMap {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) :
    ContDiff ℝ 1 (twistMap hd hI heps hI_min V lam) := by
  have hsum : ContDiff ℝ 1 (fun xp : StateVec d × StateVec d ↦ xp.2 + lam • gradient V xp.1) :=
    contDiff_snd.add (((contDiff_gradient hV).comp contDiff_fst).const_smul lam)
  exact (contDiff_fst.sub ((contDiff_negGradHomeo_symm hd hI heps hI_min).comp hsum)).prodMk hsum

/-- $C^1$-regularity of the inverse of `twistMapEquiv`. -/
theorem contDiff_twistMapEquiv_symm {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I)
    {eps : ℝ} (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) :
    ContDiff ℝ 1 (twistMapEquiv hd hI heps hI_min V hV lam).symm := by
  have hx : ContDiff ℝ 1 (fun yp : StateVec d × StateVec d ↦
      yp.1 + (negGradHomeo hd hI heps hI_min).symm yp.2) :=
    contDiff_fst.add ((contDiff_negGradHomeo_symm hd hI heps hI_min).comp contDiff_snd)
  exact hx.prodMk (contDiff_snd.sub (((contDiff_gradient hV).comp hx).const_smul lam))

/-- Hyperbolic splitting along a bi-infinite sequence $\{(u_i, p_i)\}_{i \in \mathbb{Z}}$ under
the linearized map $DF(u_i, p_i)$ on `WithLp 2 (E × E)`: there exist $DF$-invariant complementary
subspaces $E^u_i \oplus E^s_i$ with uniform contraction constants $C > 0$, $\mu > 1$ and uniform
angular separation $\delta > 0$. -/
def IsHyperbolicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → E × E) (u p : ℤ → E) : Prop :=
  let W := WithLp 2 (E × E)
  let Φ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  ∃ (DF : ℤ → (W ≃L[ℝ] W)) (Eu Es : ℤ → Submodule ℝ W) (C μ δ : ℝ),
    (∀ i, (DF i : W →L[ℝ] W) =
      Φ.symm.toContinuousLinearMap.comp ((fderiv ℝ F (u i, p i)).comp Φ.toContinuousLinearMap)) ∧
    0 < C ∧ 1 < μ ∧ 0 < δ ∧ (∀ i, IsCompl (Eu i) (Es i)) ∧
    (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Eu i) = Eu (i + 1)) ∧
    (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Es i) = Es (i + 1)) ∧
    (∀ i (n : ℕ) v, v ∈ Eu i →
      ‖(Dynamics.cocycleFwd DF (i - n) n).symm v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
    (∀ i (n : ℕ) v, v ∈ Es i → ‖Dynamics.cocycleFwd DF i n v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
    (∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖) ∧
    (∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖)

/-- Definitional unfolding of `IsHyperbolicOrbit`. -/
theorem isHyperbolicOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → E × E) (u p : ℤ → E) :
    IsHyperbolicOrbit F u p ↔
      let W := WithLp 2 (E × E)
      let Φ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
      ∃ (DF : ℤ → (W ≃L[ℝ] W)) (Eu Es : ℤ → Submodule ℝ W) (C μ δ : ℝ),
        (∀ i, (DF i : W →L[ℝ] W) = Φ.symm.toContinuousLinearMap.comp
          ((fderiv ℝ F (u i, p i)).comp Φ.toContinuousLinearMap)) ∧
        0 < C ∧ 1 < μ ∧ 0 < δ ∧ (∀ i, IsCompl (Eu i) (Es i)) ∧
        (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Eu i) = Eu (i + 1)) ∧
        (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Es i) = Es (i + 1)) ∧
        (∀ i (n : ℕ) v, v ∈ Eu i →
          ‖(Dynamics.cocycleFwd DF (i - n) n).symm v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
        (∀ i (n : ℕ) v, v ∈ Es i → ‖Dynamics.cocycleFwd DF i n v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
        (∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖) ∧
        (∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖) :=
  Iff.rfl

/-- Characterization of `IsHyperbolicOrbit`. -/
@[simp, grind =]
theorem isHyperbolicOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → E × E) (u p : ℤ → E) :
    IsHyperbolicOrbit F u p ↔
      let W := WithLp 2 (E × E)
      let Φ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
      ∃ (DF : ℤ → (W ≃L[ℝ] W)) (Eu Es : ℤ → Submodule ℝ W) (C μ δ : ℝ),
        (∀ i, (DF i : W →L[ℝ] W) = Φ.symm.toContinuousLinearMap.comp
          ((fderiv ℝ F (u i, p i)).comp Φ.toContinuousLinearMap)) ∧
        0 < C ∧ 1 < μ ∧ 0 < δ ∧ (∀ i, IsCompl (Eu i) (Es i)) ∧
        (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Eu i) = Eu (i + 1)) ∧
        (∀ i, Submodule.map (DF i : W →ₗ[ℝ] W) (Es i) = Es (i + 1)) ∧
        (∀ i (n : ℕ) v, v ∈ Eu i →
          ‖(Dynamics.cocycleFwd DF (i - n) n).symm v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
        (∀ i (n : ℕ) v, v ∈ Es i → ‖Dynamics.cocycleFwd DF i n v‖ ≤ C * μ ^ (-(n : ℤ)) * ‖v‖) ∧
        (∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖) ∧
        (∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖) :=
  Iff.rfl

private noncomputable def fderivEquivOfHomeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₜ E) (hG : Differentiable ℝ G) (hGinv : Differentiable ℝ G.symm) (z : E) :
    E ≃L[ℝ] E :=
  let A : E →L[ℝ] E := fderiv ℝ G z; let B : E →L[ℝ] E := fderiv ℝ G.symm (G z)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E := by
    have hcomp := (hGinv (G z)).hasFDerivAt.comp z (hG z).hasFDerivAt
    have hid : (G.symm ∘ G) = id := funext G.symm_apply_apply
    rw [hid] at hcomp; exact hcomp.unique (hasFDerivAt_id z)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt G A (G.symm (G z)) := by rw [G.symm_apply_apply]; exact (hG z).hasFDerivAt
    have hcomp := h1.comp (G z) (hGinv (G z)).hasFDerivAt
    have hid : (G ∘ G.symm) = id := funext G.apply_symm_apply
    rw [hid] at hcomp; exact hcomp.unique (hasFDerivAt_id (G z))
  ContinuousLinearEquiv.equivOfInverse A B (DFunLike.congr_fun hBA) (DFunLike.congr_fun hAB)

private lemma coe_fderivEquivOfHomeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₜ E) (hG : Differentiable ℝ G) (hGinv : Differentiable ℝ G.symm) (z : E) :
    (fderivEquivOfHomeo G hG hGinv z : E →L[ℝ] E) = fderiv ℝ G z := rfl

private lemma coe_fderivEquivOfHomeo_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₜ E) (hG : Differentiable ℝ G) (hGinv : Differentiable ℝ G.symm) (z : E) :
    ((fderivEquivOfHomeo G hG hGinv z).symm : E →L[ℝ] E) = fderiv ℝ G.symm (G z) := rfl

private lemma fderivEquivOfHomeo_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₜ E) (hG : Differentiable ℝ G) (hGinv : Differentiable ℝ G.symm) (z x : E) :
    fderivEquivOfHomeo G hG hGinv z x = fderiv ℝ G z x := rfl

private lemma fderivEquivOfHomeo_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₜ E) (hG : Differentiable ℝ G) (hGinv : Differentiable ℝ G.symm) (z y : E) :
    (fderivEquivOfHomeo G hG hGinv z).symm y = fderiv ℝ G.symm (G z) y := rfl

private noncomputable def toLp2CLE {d : ℕ}
    (T : (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d)) :
    WithLp 2 (StateVec d × StateVec d) ≃L[ℝ] WithLp 2 (StateVec d × StateVec d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)).trans
    (T.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)).symm)

private lemma toLp2CLE_toLp {d : ℕ} (T : (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d))
    (x y : StateVec d) : toLp2CLE T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (T (x, y)) := rfl

private noncomputable def discreteLegendreEquiv {d : ℕ} (hd : 0 < d)
    {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I) {eps : ℝ} (heps : 0 < eps)
    (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x)) :
    (StateVec d × StateVec d) ≃ₜ (StateVec d × StateVec d) where
  toFun := discreteLegendre I
  invFun q := (q.1 + (negGradHomeo hd hI heps hI_min).symm q.2, q.1)
  left_inv p := by rcases p with ⟨x, y⟩; simp [discreteLegendre_apply]
  right_inv q := by rcases q with ⟨u, v⟩; simp [discreteLegendre_apply, apply_negGradHomeo_symm]
  continuous_toFun := continuous_snd.prodMk
    ((contDiff_gradient hI).continuous.neg.comp (continuous_fst.sub continuous_snd))
  continuous_invFun := (continuous_fst.add
    ((contDiff_negGradHomeo_symm hd hI heps hI_min).continuous.comp continuous_snd)).prodMk
    continuous_fst

private noncomputable def sigmaEquiv {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) {eps : ℝ} (heps : 0 < eps)
    (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) :
    (StateVec d × StateVec d) ≃ₜ (StateVec d × StateVec d) :=
  (discreteLegendreEquiv hd hI heps hI_min).trans
    ((twistMapEquiv hd hI heps hI_min V hV lam).trans
      (discreteLegendreEquiv hd hI heps hI_min).symm)

private lemma sigmaEquiv_apply {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) {eps : ℝ} (heps : 0 < eps)
    (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (V : StateVec d → ℝ) (hV : ContDiff ℝ 2 V) (lam : ℝ) (x y : StateVec d) :
    sigmaEquiv hd hI heps hI_min V hV lam (x, y) =
      (y, y - (negGradHomeo hd hI heps hI_min).symm
        (-gradient I (x - y) + lam • gradient V y)) := by
  change (discreteLegendreEquiv hd hI heps hI_min).symm
    (twistMap hd hI heps hI_min V lam (discreteLegendre I (x, y))) = _
  rw [discreteLegendre_apply, twistMap_apply]
  change (_ + _, _) = _
  simp [sub_add_cancel]

private lemma fderiv_discreteLegendre_apply {d : ℕ} {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) (x y ξ₁ ξ₂ : StateVec d) :
    fderiv ℝ (discreteLegendre I) (x, y) (ξ₁, ξ₂) =
      (ξ₂, -fderiv ℝ (gradient I) (x - y) (ξ₁ - ξ₂)) := by
  let diffCLM := ContinuousLinearMap.fst ℝ (StateVec d) (StateVec d) -
    ContinuousLinearMap.snd ℝ (StateVec d) (StateVec d)
  have hsub : HasFDerivAt (fun q : StateVec d × StateVec d ↦ q.1 - q.2) diffCLM (x, y) :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hgradI := (differentiable_gradient hI (x - y)).hasFDerivAt.comp (x, y) hsub
  rw [discreteLegendre_def, (hasFDerivAt_snd.prodMk hgradI.neg : HasFDerivAt
    (fun p : StateVec d × StateVec d ↦ (p.2, -gradient I (p.1 - p.2)))
    ((ContinuousLinearMap.snd ℝ (StateVec d) (StateVec d)).prod
      (-((fderiv ℝ (gradient I) (x - y)).comp diffCLM))) (x, y)).fderiv]; rfl

private lemma hasFDerivAt_sigma_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E → E) (g : E × E → E) (e' : E →L[ℝ] E) (g' : (E × E) →L[ℝ] E)
    (z : E × E) (he : HasFDerivAt e e' (g z)) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun q : E × E ↦ (q.2, q.2 - e (g q)))
      ((ContinuousLinearMap.snd ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E - e'.comp g')) z :=
  hasFDerivAt_snd.prodMk (hasFDerivAt_snd.sub (he.comp z hg))

private lemma fderiv_sigmaEquiv_apply_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × E → E × E) (e : E → E) (g : E × E → E)
    (E_inv : E →L[ℝ] E) (Dg : (E × E) →L[ℝ] E)
    (hS_fun : S = fun q ↦ (q.2, q.2 - e (g q)))
    (z : E × E) (he_fderiv : HasFDerivAt e E_inv (g z)) (hg_fderiv : HasFDerivAt g Dg z)
    (ξ : E × E) :
    fderiv ℝ S z ξ = (ξ.2, ξ.2 - E_inv (Dg ξ)) := by
  have hS_fderiv : HasFDerivAt S
      ((ContinuousLinearMap.snd ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E - E_inv.comp Dg)) z :=
    hS_fun ▸ hasFDerivAt_sigma_aux e g E_inv Dg z he_fderiv hg_fderiv
  rw [hS_fderiv.fderiv]; rfl

private lemma hasFDerivAt_comb_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₁ f₂ : E → E) (lam : ℝ) (x y : E)
    (hf₁ : DifferentiableAt ℝ f₁ (x - y)) (hf₂ : DifferentiableAt ℝ f₂ y) :
    HasFDerivAt (fun q : E × E ↦ -f₁ (q.1 - q.2) + lam • f₂ q.2)
      (-((fderiv ℝ f₁ (x - y)).comp
        (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) +
        lam • ((fderiv ℝ f₂ y).comp (ContinuousLinearMap.snd ℝ E E))) (x, y) :=
  ((hf₁.hasFDerivAt.comp (x, y) (hasFDerivAt_fst.sub hasFDerivAt_snd)).neg).add
    ((hf₂.hasFDerivAt.comp (x, y) hasFDerivAt_snd).const_smul lam)

private lemma fderiv_sigmaEquiv_apply {d : ℕ} (hd : 0 < d) {I V : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) (hV : ContDiff ℝ 2 V) {eps : ℝ} (heps : 0 < eps)
    (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (lam : ℝ) {x y z : StateVec d}
    (hval : -gradient I (x - y) + lam • gradient V y = -gradient I (y - z))
    (ξ_prev ξ_curr : StateVec d) :
    fderiv ℝ (sigmaEquiv hd hI heps hI_min V hV lam) (x, y) (ξ_prev, ξ_curr) =
      (ξ_curr, ξ_curr - (negGradDeriv hd heps hI_min (y - z)).symm
        (-fderiv ℝ (gradient I) (x - y) (ξ_prev - ξ_curr) +
          lam • fderiv ℝ (gradient V) y ξ_curr)) := by
  let g : StateVec d × StateVec d → StateVec d :=
    fun q ↦ -gradient I (q.1 - q.2) + lam • gradient V q.2
  have hg_fderiv := hasFDerivAt_comb_gen (gradient I) (gradient V) lam x y
    (differentiable_gradient hI (x - y)) (differentiable_gradient hV y)
  have he_fderiv : HasFDerivAt (negGradHomeo hd hI heps hI_min).symm
      ((negGradDeriv hd heps hI_min (y - z)).symm : StateVec d →L[ℝ] StateVec d)
      (g (x, y)) := by
    have h := hasFDerivAt_negGradHomeo_symm hd hI heps hI_min (-gradient I (y - z))
    have hE : ((negGradDeriv hd heps hI_min
        ((negGradHomeo hd hI heps hI_min).symm (-gradient I (y - z)))).symm :
        StateVec d →L[ℝ] StateVec d) =
        ((negGradDeriv hd heps hI_min (y - z)).symm : StateVec d →L[ℝ] StateVec d) :=
      congrArg (fun w ↦ ((negGradDeriv hd heps hI_min w).symm : StateVec d →L[ℝ] StateVec d))
        (negGradHomeo_symm_apply hd hI heps hI_min (y - z))
    rw [hE] at h
    have hg_eq : g (x, y) = -gradient I (y - z) := hval
    rwa [hg_eq]
  have hgen := fderiv_sigmaEquiv_apply_gen
    ⇑(sigmaEquiv hd hI heps hI_min V hV lam) ⇑(negGradHomeo hd hI heps hI_min).symm g
    ((negGradDeriv hd heps hI_min (y - z)).symm : StateVec d →L[ℝ] StateVec d) _
    (funext fun ⟨a, b⟩ ↦ sigmaEquiv_apply hd hI heps hI_min V hV lam a b)
    (x, y) he_fderiv hg_fderiv (ξ_prev, ξ_curr)
  have hE_apply : ∀ w,
      ((negGradDeriv hd heps hI_min (y - z)).symm : StateVec d →L[ℝ] StateVec d) w =
        (negGradDeriv hd heps hI_min (y - z)).symm w := fun _ ↦ rfl
  rw [hE_apply] at hgen
  exact hgen

private lemma fderiv_invLegendre_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E → E) (e' : E →L[ℝ] E) (z : E × E) (he : HasFDerivAt e e' z.2) (η : E × E) :
    fderiv ℝ (fun q : E × E ↦ (q.1 + e q.2, q.1)) z η = (η.1 + e' η.2, η.1) := by
  have h1 : HasFDerivAt (fun q : E × E ↦ q.1 + e q.2)
      (ContinuousLinearMap.fst ℝ E E + e'.comp (ContinuousLinearMap.snd ℝ E E)) z :=
    hasFDerivAt_fst.add (he.comp z hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun q : E × E ↦ (q.1 + e q.2, q.1))
      ((ContinuousLinearMap.fst ℝ E E + e'.comp (ContinuousLinearMap.snd ℝ E E)).prod
        (ContinuousLinearMap.fst ℝ E E)) z :=
    h1.prodMk hasFDerivAt_fst
  rw [h2.fderiv]; rfl

private lemma isLinearizedAt_of_DS_eq {d : ℕ} (hd : 0 < d) {I V : StateVec d → ℝ} {eps : ℝ}
    (heps : 0 < eps) (hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x))
    (lam : ℝ) (u : ℤ → StateVec d) (i : ℤ)
    (DS : (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d))
    (hDS_apply : ∀ a b, DS (a, b) = (b, b - (negGradDeriv hd heps hI_min (u i - u (i + 1))).symm
      (-fderiv ℝ (gradient I) (u (i - 1) - u i) (a - b) + lam • fderiv ℝ (gradient V) (u i) b)))
    {ξ_prev ξ_curr ξ_next : StateVec d} (hD : DS (ξ_prev, ξ_curr) = (ξ_curr, ξ_next)) :
    IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next := by
  rw [hDS_apply, Prod.mk.injEq] at hD
  have happly := congrArg (negGradDeriv hd heps hI_min (u i - u (i + 1)))
    (show (negGradDeriv hd heps hI_min (u i - u (i + 1))).symm
      (-fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_prev - ξ_curr) +
        lam • fderiv ℝ (gradient V) (u i) ξ_curr) = ξ_curr - ξ_next by rw [← hD.2]; abel)
  rw [ContinuousLinearEquiv.apply_symm_apply] at happly
  change _ = (negGradDeriv hd heps hI_min (u i - u (i + 1)) : StateVec d →L[ℝ] StateVec d)
    (ξ_curr - ξ_next) at happly
  rw [coe_negGradDeriv, neg_apply] at happly; rw [isLinearizedAt_iff]
  rw [← add_neg_eq_zero.mpr happly]; abel

private lemma opNorm_toLp2CLE_le_of_sq {d : ℕ}
    (M : (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d)) {C : ℝ} (hC : 0 < C)
    (hM : ∀ x y : StateVec d,
      ‖(M (x, y)).1‖ ^ 2 + ‖(M (x, y)).2‖ ^ 2 ≤ C ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    ‖(toLp2CLE M : WithLp 2 (StateVec d × StateVec d) →L[ℝ]
      WithLp 2 (StateVec d × StateVec d))‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC.le fun v ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg v)) two_ne_zero).mp <| by
      change ‖toLp2CLE M (WithLp.toLp 2 (v.fst, v.snd))‖ ^ 2 ≤ (C * ‖v‖) ^ 2
      rw [toLp2CLE_toLp, WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 v]; exact hM v.fst v.snd

private lemma sigma_hasDiscreteConeField {d : ℕ}
    (Φ : (StateVec d × StateVec d) ≃L[ℝ] WithLp 2 (StateVec d × StateVec d))
    (hΦ : Φ = (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)).symm)
    (DS : ℤ → (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d))
    (hDS_fst : ∀ (i : ℤ) (a b : StateVec d), (DS i (a, b)).1 = b)
    {I V : StateVec d → ℝ} {lam : ℝ} {u : ℤ → StateVec d}
    (hDS_lin : ∀ (i : ℤ) (ξ_prev ξ_curr ξ_next : StateVec d),
      DS i (ξ_prev, ξ_curr) = (ξ_curr, ξ_next) →
        IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next)
    {μ α β : ℝ} (hμ : 1 < μ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcone_eq : ∀ i ξ_prev ξ_curr ξ_next, IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next →
      (‖ξ_prev‖ ≤ α * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ α * ‖ξ_next‖ ∧
        μ * √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2) ≤ √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2)) ∧
      (‖ξ_next‖ ≤ β * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ β * ‖ξ_prev‖ ∧
        μ * √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2) ≤ √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2))) :
    Dynamics.HasDiscreteConeField Φ (fun i : ℤ ↦ toLp2CLE (DS i)) α β μ := by
  subst hΦ
  let TS := fun i : ℤ ↦ toLp2CLE (DS i)
  have hfwd_step : ∀ (i : ℤ) (v : WithLp 2 (StateVec d × StateVec d)),
      ∃ ξ_next, (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)) (TS i v) =
        (v.snd, ξ_next) ∧ TS i v = WithLp.toLp 2 (v.snd, ξ_next) ∧
        IsLinearizedAt I V lam u i v.fst v.snd ξ_next := fun i v ↦ by
    have hDS_eq : DS i (v.fst, v.snd) = (v.snd, (DS i (v.fst, v.snd)).2) :=
      Prod.ext (hDS_fst i v.fst v.snd) rfl
    have hT : TS i v = WithLp.toLp 2 (v.snd, (DS i (v.fst, v.snd)).2) :=
      (toLp2CLE_toLp (DS i) v.fst v.snd).trans (congrArg (WithLp.toLp 2) hDS_eq)
    exact ⟨(DS i (v.fst, v.snd)).2, by rw [hT]; rfl, hT, hDS_lin i v.fst v.snd _ hDS_eq⟩
  have hbwd_step : ∀ (i : ℤ) (v : WithLp 2 (StateVec d × StateVec d)),
      ∃ ξ_prev, (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)) ((TS i).symm v) =
        (ξ_prev, v.fst) ∧ (TS i).symm v = WithLp.toLp 2 (ξ_prev, v.fst) ∧
        IsLinearizedAt I V lam u i ξ_prev v.fst v.snd := fun i v ↦
    let ξ_prev := ((DS i).symm (v.fst, v.snd)).1
    have hDS_inv_eq : (DS i).symm (v.fst, v.snd) = (ξ_prev, v.fst) := Prod.ext rfl
      (by have hfst := congrArg Prod.fst ((DS i).apply_symm_apply (v.fst, v.snd))
          rwa [hDS_fst] at hfst)
    have hTinv : (TS i).symm v = WithLp.toLp 2 (ξ_prev, v.fst) :=
      congrArg (WithLp.toLp 2) hDS_inv_eq
    have hPhi : (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)) ((TS i).symm v) =
        (ξ_prev, v.fst) := by rw [hTinv]; rfl
    ⟨ξ_prev, hPhi, hTinv,
      hDS_lin i ξ_prev v.fst v.snd (hDS_inv_eq ▸ (DS i).apply_symm_apply (v.fst, v.snd))⟩
  refine ⟨hα0, hα1, hβ0, hβ1, hμ, fun i v hv ↦ ?_, fun i v hv ↦ ?_, fun i v hv ↦ ?_,
    fun i v hv ↦ ?_⟩
  · obtain ⟨ξ_next, hΦ, -, hlin⟩ := hfwd_step i v
    rw [ContinuousLinearEquiv.symm_symm, hΦ]
    exact (hcone_eq i _ _ ξ_next hlin).1 hv |>.1
  · obtain ⟨ξ_prev, hΦ, -, hlin⟩ := hbwd_step i v
    rw [ContinuousLinearEquiv.symm_symm, hΦ]
    exact (hcone_eq i ξ_prev _ _ hlin).2 hv |>.1
  · obtain ⟨ξ_next, -, hT, hlin⟩ := hfwd_step i v
    rw [hT, WithLp.prod_norm_eq_of_L2 v, WithLp.prod_norm_eq_of_L2]
    exact (hcone_eq i v.fst v.snd ξ_next hlin).1 hv |>.2
  · obtain ⟨ξ_prev, -, hT, hlin⟩ := hbwd_step i v
    rw [hT, WithLp.prod_norm_eq_of_L2 v, WithLp.prod_norm_eq_of_L2]
    exact (hcone_eq i ξ_prev v.fst v.snd hlin).2 hv |>.2

private lemma legendre_lp_bounds {d : ℕ} (hd : 0 < d) {I : StateVec d → ℝ}
    {eps Ecap : ℝ} (heps : 0 < eps) (hEcap : 0 < Ecap)
    (hI_sv : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x) ∧
      maxSingularValue (fderiv ℝ (gradient I) x) ≤ Ecap)
    (u : ℤ → StateVec d) (DL : ℤ → (StateVec d × StateVec d) ≃L[ℝ] (StateVec d × StateVec d))
    (hDL_apply : ∀ (i : ℤ) (ξ₁ ξ₂ : StateVec d),
      DL i (ξ₁, ξ₂) = (ξ₂, -fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ₁ - ξ₂)))
    (hDL_symm_apply : ∀ (i : ℤ) (η₁ η₂ : StateVec d), (DL i).symm (η₁, η₂) =
      (η₁ + (negGradDeriv hd heps (fun x ↦ (hI_sv x).1) (u (i - 1) - u i)).symm η₂, η₁)) :
    let W := WithLp 2 (StateVec d × StateVec d)
    let C₁ : ℝ := √(1 + 2 * Ecap ^ 2)
    let C₂ : ℝ := √(3 + 2 * eps⁻¹ ^ 2)
    (0 < C₁ ∧ ∀ i : ℤ, ‖(toLp2CLE (DL i) : W →L[ℝ] W)‖ ≤ C₁) ∧
    (0 < C₂ ∧ ∀ i : ℤ, ‖((toLp2CLE (DL i)).symm : W →L[ℝ] W)‖ ≤ C₂) := by
  set C₁ : ℝ := √(1 + 2 * Ecap ^ 2); have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  set C₂ : ℝ := √(3 + 2 * eps⁻¹ ^ 2); have hC₂_pos : 0 < C₂ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨⟨hC₁_pos, fun i ↦ opNorm_toLp2CLE_le_of_sq (DL i) hC₁_pos fun x y ↦ ?_⟩,
    ⟨hC₂_pos, fun i ↦ opNorm_toLp2CLE_le_of_sq (DL i).symm hC₂_pos fun x y ↦ ?_⟩⟩
  · rw [hDL_apply, norm_neg, Real.sq_sqrt (by positivity)]; dsimp only
    have ha : ‖fderiv ℝ (gradient I) (u (i - 1) - u i) (x - y)‖ ^ 2 ≤
        Ecap ^ 2 * (‖x‖ + ‖y‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (((norm_apply_le_maxSingularValue _ _).trans
        (mul_le_mul_of_nonneg_right (hI_sv _).2 (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le x y) hEcap.le)) 2).trans_eq
        (mul_pow Ecap (‖x‖ + ‖y‖) 2)
    have hxy : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have ha2 : ‖fderiv ℝ (gradient I) (u (i - 1) - u i) (x - y)‖ ^ 2 ≤
        Ecap ^ 2 * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
      ha.trans (mul_le_mul_of_nonneg_left hxy (sq_nonneg Ecap))
    linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  · rw [hDL_symm_apply, Real.sq_sqrt (by positivity)]; dsimp only
    have hinv_le := ((negGradDeriv hd heps (fun x ↦ (hI_sv x).1) (u (i - 1) - u i)).symm :
      StateVec d →L[ℝ] StateVec d).le_opNorm y |>.trans
      (mul_le_mul_of_nonneg_right
        (norm_negGradDeriv_symm_le hd heps (fun x ↦ (hI_sv x).1) _) (norm_nonneg y))
    have ha : ‖x + (negGradDeriv hd heps (fun x ↦ (hI_sv x).1) (u (i - 1) - u i)).symm y‖ ^ 2 ≤
        (‖x‖ + eps⁻¹ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le x _).trans (add_le_add le_rfl hinv_le)) 2
    have hxy : (‖x‖ + eps⁻¹ * ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * eps⁻¹ ^ 2 * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - eps⁻¹ * ‖y‖)]
    have hx_nonneg : 0 ≤ eps⁻¹ ^ 2 * ‖x‖ ^ 2 := mul_nonneg (sq_nonneg eps⁻¹) (sq_nonneg ‖x‖)
    linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- **Twist-map orbit hyperbolicity theorem**: under the uniform Hessian singular-value bounds
$0 < \varepsilon \le \sigma_{\min}(\nabla^2 I(x)) \le \sigma_{\max}(\nabla^2 I(x)) \le \mathcal{E}$
for all $x \in \mathbb{R}^d$, if $u$ is a hyperbolic equilibrium configuration of $S_\lambda$, then:
1. $F_\lambda$ is a global $C^1$-diffeomorphism on $\mathbb{R}^d \times \mathbb{R}^d$,
2. $F_\lambda(u_i, p_i) = (u_{i+1}, p_{i+1})$ for all $i \in \mathbb{Z}$, where
   $p_i = -\nabla I(u_i - u_{i+1}) - \lambda \nabla V(u_i)$, and
3. the orbit $\{(u_i, p_i)\}_{i \in \mathbb{Z}}$ is hyperbolic for $F_\lambda$. -/
theorem twistMap_orbit_isHyperbolic {d : ℕ} (hd : 0 < d) {lam : ℝ}
    {I V : StateVec d → ℝ} (hI : ContDiff ℝ 2 I) (hV : ContDiff ℝ 2 V)
    {eps Ecap : ℝ} (heps : 0 < eps) (hEcap : 0 < Ecap)
    (hI_sv : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x) ∧
      maxSingularValue (fderiv ℝ (gradient I) x) ≤ Ecap)
    {u : ℤ → StateVec d} (hu : IsHyperbolicEquilibrium I V lam u) :
    let hI_min : ∀ x, eps ≤ minSingularValue (fderiv ℝ (gradient I) x) := fun x ↦ (hI_sv x).1
    let F_lam := twistMap hd hI heps hI_min V lam
    let p : ℤ → StateVec d := fun i ↦ -gradient I (u i - u (i + 1)) - lam • gradient V (u i)
    (∃ F_equiv : (StateVec d × StateVec d) ≃ₜ (StateVec d × StateVec d),
      (⇑F_equiv = F_lam) ∧ ContDiff ℝ 1 F_lam ∧ ContDiff ℝ 1 F_equiv.symm) ∧
    (∀ i : ℤ, F_lam (u i, p i) = (u (i + 1), p (i + 1))) ∧
    IsHyperbolicOrbit F_lam u p := by
  intro hI_min F_lam p
  let F_equiv := twistMapEquiv hd hI heps hI_min V hV lam
  have hF_coe := coe_twistMapEquiv hd hI heps hI_min V hV lam
  have hp_prev : ∀ i : ℤ, -gradient I (u (i - 1) - u i) = p i := fun i ↦ by
    have heq := hu.1 i; dsimp only [p]; rw [← sub_zero (-gradient I _), ← heq]; abel
  have horbit : ∀ i : ℤ, F_lam (u i, p i) = (u (i + 1), p (i + 1)) := fun i ↦
    (twistMap_eq_iff hd hI heps hI_min V lam _ _ _ _).mpr
      ⟨rfl, by simpa only [add_sub_cancel_right] using (hp_prev (i + 1)).symm⟩
  refine ⟨⟨F_equiv, hF_coe, contDiff_twistMap hd hI heps hI_min V hV lam,
    contDiff_twistMapEquiv_symm hd hI heps hI_min V hV lam⟩, horbit, ?_⟩
  let L_equiv := discreteLegendreEquiv hd hI heps hI_min
  let S_equiv := sigmaEquiv hd hI heps hI_min V hV lam
  have hL_diff : Differentiable ℝ ⇑L_equiv :=
    (contDiff_snd.prodMk ((contDiff_gradient hI).comp
      (contDiff_fst.sub contDiff_snd)).neg).differentiable one_ne_zero
  have hLinv_diff : Differentiable ℝ ⇑L_equiv.symm :=
    ((contDiff_fst.add ((contDiff_negGradHomeo_symm hd hI heps hI_min).comp contDiff_snd)).prodMk
      contDiff_fst).differentiable one_ne_zero
  have hF_diff : Differentiable ℝ ⇑F_equiv :=
    hF_coe ▸ (contDiff_twistMap hd hI heps hI_min V hV lam).differentiable one_ne_zero
  have hFinv_diff : Differentiable ℝ ⇑F_equiv.symm :=
    (contDiff_twistMapEquiv_symm hd hI heps hI_min V hV lam).differentiable one_ne_zero
  have hS_diff : Differentiable ℝ ⇑S_equiv := hLinv_diff.comp (hF_diff.comp hL_diff)
  have hSinv_diff : Differentiable ℝ ⇑S_equiv.symm := hLinv_diff.comp (hFinv_diff.comp hL_diff)
  let DL := fun i : ℤ ↦ fderivEquivOfHomeo L_equiv hL_diff hLinv_diff (u (i - 1), u i)
  let DS := fun i : ℤ ↦ fderivEquivOfHomeo S_equiv hS_diff hSinv_diff (u (i - 1), u i)
  let DF := fun i : ℤ ↦ fderivEquivOfHomeo F_equiv hF_diff hFinv_diff (u i, p i)
  have hL_orbit : ∀ i : ℤ, L_equiv (u (i - 1), u i) = (u i, p i) := fun i ↦ by
    change discreteLegendre I (u (i - 1), u i) = (u i, p i); rw [discreteLegendre_apply, hp_prev i]
  have hLinv_orbit : ∀ i : ℤ, L_equiv.symm (u i, p i) = (u (i - 1), u i) :=
    fun i ↦ hL_orbit i ▸ L_equiv.symm_apply_apply (u (i - 1), u i)
  have hS_orbit : ∀ i : ℤ, S_equiv (u (i - 1), u i) = (u i, u (i + 1)) := fun i ↦ by
    change L_equiv.symm (F_equiv (L_equiv (u (i - 1), u i))) = (u i, u (i + 1))
    rw [hL_orbit i, show F_equiv (u i, p i) = (u (i + 1), p (i + 1)) from hF_coe ▸ horbit i]
    simpa only [add_sub_cancel_right] using hLinv_orbit (i + 1)
  have hDL_apply : ∀ (i : ℤ) (ξ₁ ξ₂ : StateVec d),
      DL i (ξ₁, ξ₂) = (ξ₂, -fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ₁ - ξ₂)) := fun i ξ₁ ξ₂ ↦
    (fderivEquivOfHomeo_apply L_equiv hL_diff hLinv_diff (u (i - 1), u i) (ξ₁, ξ₂)).trans
      (fderiv_discreteLegendre_apply hI (u (i - 1)) (u i) ξ₁ ξ₂)
  have hDL_symm_apply : ∀ (i : ℤ) (η₁ η₂ : StateVec d), (DL i).symm (η₁, η₂) =
      (η₁ + (negGradDeriv hd heps hI_min (u (i - 1) - u i)).symm η₂, η₁) := fun i η₁ η₂ ↦ by
    have he_fderiv := (show (negGradHomeo hd hI heps hI_min).symm (p i) = u (i - 1) - u i by
      rw [← hp_prev i, negGradHomeo_symm_apply]) ▸
      hasFDerivAt_negGradHomeo_symm hd hI heps hI_min (p i)
    rw [fderivEquivOfHomeo_symm_apply, hL_orbit i]
    change fderiv ℝ (fun q : StateVec d × StateVec d ↦
      (q.1 + (negGradHomeo hd hI heps hI_min).symm q.2, q.1)) (u i, p i) (η₁, η₂) = _
    exact fderiv_invLegendre_gen ⇑(negGradHomeo hd hI heps hI_min).symm _
      (u i, p i) he_fderiv (η₁, η₂)
  have hDS_apply : ∀ (i : ℤ) (ξ_prev ξ_curr : StateVec d), DS i (ξ_prev, ξ_curr) =
      (ξ_curr, ξ_curr - (negGradDeriv hd heps hI_min (u i - u (i + 1))).symm
        (-fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_prev - ξ_curr) +
          lam • fderiv ℝ (gradient V) (u i) ξ_curr)) := fun i ξ_prev ξ_curr ↦ by
    have hval : -gradient I (u (i - 1) - u i) + lam • gradient V (u i) =
        -gradient I (u i - u (i + 1)) := by rw [hp_prev i]; dsimp only [p]; abel
    exact (fderivEquivOfHomeo_apply S_equiv hS_diff hSinv_diff (u (i - 1), u i) _).trans
      (fderiv_sigmaEquiv_apply hd hI hV heps hI_min lam hval ξ_prev ξ_curr)
  obtain ⟨μ, α, β, hμ, hα0, hα1, hβ0, hβ1, hcone_eq⟩ := hu.2
  let Φ : (StateVec d × StateVec d) ≃L[ℝ] WithLp 2 (StateVec d × StateVec d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)).symm
  have hTS_cone := sigma_hasDiscreteConeField Φ rfl DS
    (fun i a b ↦ congrArg Prod.fst (hDS_apply i a b))
    (fun i _ _ _ hD ↦ isLinearizedAt_of_DS_eq hd heps hI_min lam u i (DS i) (hDS_apply i) hD)
    hμ hα0 hα1 hβ0 hβ1 hcone_eq
  obtain ⟨δ₀, hδ₀_pos, EuS, EsS, hsplitS, -, -⟩ :=
    Dynamics.exists_isHyperbolicSubspaceSplitting_of_hasDiscreteConeField hTS_cone
  let L_lp := fun i : ℤ ↦ toLp2CLE (DL i); let F_lp := fun i : ℤ ↦ toLp2CLE (DF i)
  have hconj_prod : ∀ i : ℤ, DF i = (DL i).symm.trans ((DS i).trans (DL (i + 1))) := fun i ↦ by
    have hF_comp : (L_equiv ∘ S_equiv ∘ L_equiv.symm) = ⇑F_equiv :=
      funext fun z ↦ by
        change L_equiv (L_equiv.symm (F_equiv (L_equiv (L_equiv.symm z)))) = F_equiv z
        simp
    have h1 : HasFDerivAt ⇑L_equiv.symm
        ((DL i).symm : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d)) (u i, p i) :=
      (coe_fderivEquivOfHomeo_symm L_equiv hL_diff hLinv_diff (u (i - 1), u i)).symm ▸
        (hL_orbit i).symm ▸ (hLinv_diff (u i, p i)).hasFDerivAt
    have h2 : HasFDerivAt ⇑S_equiv
        (DS i : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d))
        (L_equiv.symm (u i, p i)) :=
      (coe_fderivEquivOfHomeo S_equiv hS_diff hSinv_diff (u (i - 1), u i)).symm ▸
        (hLinv_orbit i).symm ▸ (hS_diff (u (i - 1), u i)).hasFDerivAt
    have h3 : HasFDerivAt ⇑L_equiv
        (DL (i + 1) : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d))
        (S_equiv (L_equiv.symm (u i, p i))) := by
      rw [hLinv_orbit i, hS_orbit i, coe_fderivEquivOfHomeo]
      simpa only [add_sub_cancel_right] using (hL_diff (u i, u (i + 1))).hasFDerivAt
    have hcomp : HasFDerivAt ⇑F_equiv
        ((DL (i + 1) : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d)).comp
          ((DS i : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d)).comp
            ((DL i).symm : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d))))
        (u i, p i) := by
      rw [← hF_comp]; exact h3.comp (u i, p i) (h2.comp (u i, p i) h1)
    refine ContinuousLinearEquiv.ext (funext fun (v : StateVec d × StateVec d) ↦ ?_)
    change DF i v = DL (i + 1) (DS i ((DL i).symm v))
    rw [fderivEquivOfHomeo_apply, hcomp.fderiv]; rfl
  let W := WithLp 2 (StateVec d × StateVec d)
  have hconj_lp : ∀ i : ℤ, F_lp i = (L_lp i).symm.trans ((toLp2CLE (DS i)).trans (L_lp (i + 1))) :=
    fun i ↦ ContinuousLinearEquiv.ext (funext fun (v : W) ↦
      congrArg (WithLp.toLp 2) (DFunLike.congr_fun (hconj_prod i) (v.fst, v.snd)))
  obtain ⟨⟨hC₁_pos, hL_bound⟩, ⟨hC₂_pos, hLinv_bound⟩⟩ :=
    legendre_lp_bounds hd heps hEcap hI_sv u DL hDL_apply hDL_symm_apply
  set C₁ : ℝ := √(1 + 2 * Ecap ^ 2); set C₂ : ℝ := √(3 + 2 * eps⁻¹ ^ 2)
  obtain ⟨hcompl, hmapU, hmapS, hbwd, hfwd, hsep, hproj⟩ :=
    hsplitS.conj hconj_lp hC₁_pos hC₂_pos hL_bound hLinv_bound
  let Eu := fun i : ℤ ↦ Submodule.map (L_lp i : W →ₗ[ℝ] W) (EuS i)
  let Es := fun i : ℤ ↦ Submodule.map (L_lp i : W →ₗ[ℝ] W) (EsS i)
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec d) (StateVec d)
  have hDF_coe : ∀ i : ℤ, (F_lp i : W →L[ℝ] W) = E.symm.toContinuousLinearMap.comp
      ((fderiv ℝ F_lam (u i, p i)).comp E.toContinuousLinearMap) := fun i ↦ by
    have hDF_eq : (DF i : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d)) =
        fderiv ℝ F_lam (u i, p i) := by rw [coe_fderivEquivOfHomeo, hF_coe]
    exact congrArg (fun T : (StateVec d × StateVec d) →L[ℝ] (StateVec d × StateVec d) ↦
      E.symm.toContinuousLinearMap.comp (T.comp E.toContinuousLinearMap)) hDF_eq
  have hproj' : ∀ i v w, v ∈ Eu i → w ∈ Es i →
      ‖v‖ ≤ (δ₀ / (C₁ * C₂))⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ (δ₀ / (C₁ * C₂))⁻¹ * ‖v + w‖ :=
    fun i v w hv hw ↦ by
      rw [show (δ₀ / (C₁ * C₂))⁻¹ = (C₁ * C₂) * δ₀⁻¹ by rw [inv_div]; ring]; exact hproj i v w hv hw
  exact ⟨F_lp, Eu, Es, C₁ * C₂, μ, δ₀ / (C₁ * C₂), hDF_coe, mul_pos hC₁_pos hC₂_pos, hμ,
    div_pos hδ₀_pos (mul_pos hC₁_pos hC₂_pos), hcompl, hmapU, hmapS, hbwd, hfwd, hsep, hproj'⟩

end TwistMapHyperbolicity

section ShortRangeAlmostPeriodicFK

/-- A $C^2$ function $V : \mathbb{R} \to \mathbb{R}$ is almost-periodic of class $C^2$ if for every
$\varepsilon > 0$, there exists a relatively dense subset $\Lambda \subseteq \mathbb{R}$ such that
$\|V(\cdot + x) - V(\cdot)\|_{C^2(\mathbb{R})} < \varepsilon$ for all $x \in \Lambda$. -/
def IsC2AlmostPeriodicReal (V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
  ∀ ε > 0, ∃ Λ : Set ℝ,
    (∃ R > 0, ∀ x : ℝ, ∃ y ∈ Λ, |y - x| < R) ∧
    ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
      (∀ y, |V (y + x) - V y| ≤ M0) ∧
      (∀ y, |deriv V (y + x) - deriv V y| ≤ M1) ∧
      (∀ y, |deriv (deriv V) (y + x) - deriv (deriv V) y| ≤ M2)

/-- Definitional unfolding of `IsC2AlmostPeriodicReal`. -/
theorem isC2AlmostPeriodicReal_def (V : ℝ → ℝ) :
    IsC2AlmostPeriodicReal V ↔
      ContDiff ℝ 2 V ∧
      ∀ ε > 0, ∃ Λ : Set ℝ,
        (∃ R > 0, ∀ x : ℝ, ∃ y ∈ Λ, |y - x| < R) ∧
        ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
          (∀ y, |V (y + x) - V y| ≤ M0) ∧
          (∀ y, |deriv V (y + x) - deriv V y| ≤ M1) ∧
          (∀ y, |deriv (deriv V) (y + x) - deriv (deriv V) y| ≤ M2) :=
  Iff.rfl

/-- Characterization of `IsC2AlmostPeriodicReal`. -/
@[simp, grind =]
theorem isC2AlmostPeriodicReal_iff (V : ℝ → ℝ) :
    IsC2AlmostPeriodicReal V ↔
      ContDiff ℝ 2 V ∧
      ∀ ε > 0, ∃ Λ : Set ℝ,
        (∃ R > 0, ∀ x : ℝ, ∃ y ∈ Λ, |y - x| < R) ∧
        ∀ x ∈ Λ, ∃ M0 M1 M2 : ℝ, M0 + M1 + M2 < ε ∧
          (∀ y, |V (y + x) - V y| ≤ M0) ∧
          (∀ y, |deriv V (y + x) - deriv V y| ≤ M1) ∧
          (∀ y, |deriv (deriv V) (y + x) - deriv (deriv V) y| ≤ M2) :=
  Iff.rfl

/-- Standard twist map $(x, p) \mapsto (x + p + \lambda V'(x), p + \lambda V'(x))$ on
$\mathbb{R} \times \mathbb{R}$ associated with the short-range Frenkel–Kontorova model. -/
noncomputable def standardMap (V : ℝ → ℝ) (lam : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun xp ↦ (xp.1 + xp.2 + lam * deriv V xp.1, xp.2 + lam * deriv V xp.1)

/-- Definitional unfolding of `standardMap`. -/
theorem standardMap_def (V : ℝ → ℝ) (lam : ℝ) :
    standardMap V lam =
      fun xp ↦ (xp.1 + xp.2 + lam * deriv V xp.1, xp.2 + lam * deriv V xp.1) :=
  rfl

/-- Pointwise evaluation of `standardMap`. -/
@[simp, grind =]
theorem standardMap_apply (V : ℝ → ℝ) (lam x p : ℝ) :
    standardMap V lam (x, p) = (x + p + lam * deriv V x, p + lam * deriv V x) :=
  rfl

private def mkVec1 (t : ℝ) : StateVec 1 := WithLp.toLp 2 (fun _ ↦ t)

@[simp]
private lemma mkVec1_apply (t : ℝ) (i : Fin 1) : mkVec1 t i = t := rfl

private lemma stateVec1_norm_eq (x : StateVec 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma norm_e1_eq_one : ‖mkVec1 1‖ = 1 := by
  simp [stateVec1_norm_eq]

private noncomputable def liftPot1 (V : ℝ → ℝ) : StateVec 1 → ℝ := fun x ↦ V (x 0)

private lemma contDiff_liftPot1 {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) : ContDiff ℝ 2 (liftPot1 V) :=
  hV.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff

private lemma gradient_liftPot1 {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) (x : StateVec 1) :
    gradient (liftPot1 V) x = mkVec1 (deriv V (x 0)) := by
  let p₀ : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hhas : HasFDerivAt (liftPot1 V)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv V (x 0))).comp p₀) x :=
    (hV_diff (p₀ x)).hasDerivAt.hasFDerivAt.comp x p₀.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (StateVec 1) (mkVec1 (deriv V (x 0))) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv V (x 0))).comp p₀ := by
    ext v; simp [p₀, PiLp.inner_apply, mkVec1, mul_comm]
  rw [← hdual, ← hasGradientAt_iff_hasFDerivAt] at hhas
  exact hhas.gradient

private lemma fderiv_gradient_liftPot1 {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) (x : StateVec 1) :
    fderiv ℝ (gradient (liftPot1 V)) x =
      (deriv (deriv V) (x 0)) • ContinuousLinearMap.id ℝ (StateVec 1) := by
  let p₀ : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let mkCLM1 : ℝ →L[ℝ] StateVec 1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (mkVec1 1)
  have hgrad_eq : gradient (liftPot1 V) = mkCLM1 ∘ deriv V ∘ p₀ := by
    ext y i; fin_cases i
    simp [gradient_liftPot1 hV, mkCLM1, p₀, mkVec1]
  have hderiv_diff : Differentiable ℝ (deriv V) :=
    ((ContDiff.fderiv_right hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiff_const).differentiable (by decide)
  have hhas : HasFDerivAt (mkCLM1 ∘ deriv V ∘ p₀)
      (mkCLM1.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (deriv V) (x 0))).comp p₀)) x :=
    mkCLM1.hasFDerivAt.comp x ((hderiv_diff (p₀ x)).hasDerivAt.hasFDerivAt.comp x p₀.hasFDerivAt)
  rw [hgrad_eq, hhas.fderiv]
  ext v i; fin_cases i
  simp [mkCLM1, p₀, mkVec1, mul_comm]

private lemma isC2AlmostPeriodic_liftPot1 {V : ℝ → ℝ} (hV : IsC2AlmostPeriodicReal V) :
    IsC2AlmostPeriodic (liftPot1 V) := by
  refine ⟨contDiff_liftPot1 hV.1, fun ε hε ↦ ?_⟩
  obtain ⟨Λ, ⟨R, hR_pos, hR⟩, hΛ⟩ := hV.2 ε hε
  refine ⟨{x : StateVec 1 | x 0 ∈ Λ}, ⟨R, hR_pos, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨y, hyΛ, hyx⟩ := hR (x 0)
    refine ⟨mkVec1 y, hyΛ, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, stateVec1_norm_eq]
    simpa [mkVec1_apply] using hyx
  · obtain ⟨M0, M1, M2, hsum, hM0, hM1, hM2⟩ := hΛ (x 0) hx
    refine ⟨M0, M1, M2, hsum, fun y ↦ hM0 (y 0), fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [gradient_liftPot1 hV.1 (y + x), gradient_liftPot1 hV.1 y, stateVec1_norm_eq]
      simpa [mkVec1_apply] using hM1 (y 0)
    · rw [fderiv_gradient_liftPot1 hV.1 (y + x), fderiv_gradient_liftPot1 hV.1 y, ← sub_smul]
      have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
      refine ContinuousLinearMap.opNorm_le_bound _ hM2_nn fun v ↦ ?_
      rw [smul_apply, ContinuousLinearMap.coe_id', id_eq, norm_smul,
        Real.norm_eq_abs, PiLp.add_apply]
      exact mul_le_mul_of_nonneg_right (hM2 (y 0)) (norm_nonneg v)

private lemma isHyperbolicOrbit_of_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂)
    {F₁ : E₁ × E₁ → E₁ × E₁} {F₂ : E₂ × E₂ → E₂ × E₂}
    {u₁ p₁ : ℤ → E₁} {u₂ p₂ : ℤ → E₂}
    (hu : ∀ i, u₂ i = e (u₁ i)) (hp : ∀ i, p₂ i = e (p₁ i))
    (hF : ∀ x y, F₂ (e x, e y) = (e (F₁ (x, y)).1, e (F₁ (x, y)).2))
    (hF₁_diff : ∀ i, DifferentiableAt ℝ F₁ (u₁ i, p₁ i))
    (horb : IsHyperbolicOrbit F₁ u₁ p₁) :
    IsHyperbolicOrbit F₂ u₂ p₂ := by
  let W₁ := WithLp 2 (E₁ × E₁); let W₂ := WithLp 2 (E₂ × E₂)
  let Φ₁ := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₁
  let Φ₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂
  let eCLE : E₁ ≃L[ℝ] E₂ := e.toContinuousLinearEquiv
  let eProd : (E₁ × E₁) ≃L[ℝ] (E₂ × E₂) := eCLE.prodCongr eCLE
  let L : W₁ ≃L[ℝ] W₂ := Φ₁.trans (eProd.trans Φ₂.symm)
  have hL_norm : ∀ v : W₁, ‖L v‖ = ‖v‖ := fun v ↦ by
    rw [WithLp.prod_norm_eq_of_L2 v]
    have h1 : L v = WithLp.toLp 2 (e v.fst, e v.snd) := rfl
    rw [h1, WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, e.norm_map]
  have hL_symm_norm : ∀ w : W₂, ‖L.symm w‖ = ‖w‖ := fun w ↦ by
    have h := (hL_norm (L.symm w)).symm
    rwa [L.apply_symm_apply] at h
  obtain ⟨DF₁, Eu₁, Es₁, C, μ, δ, hDF₁_coe, hC_pos, hμ_gt, hδ_pos,
    hcompl₁, hmapU₁, hmapS₁, hbwd₁, hfwd₁, hsep₁, hproj₁⟩ := horb
  let DF₂ : ℤ → (W₂ ≃L[ℝ] W₂) := fun i ↦ L.symm.trans ((DF₁ i).trans L)
  let Eu₂ : ℤ → Submodule ℝ W₂ := fun i ↦ Submodule.map (L : W₁ →ₗ[ℝ] W₂) (Eu₁ i)
  let Es₂ : ℤ → Submodule ℝ W₂ := fun i ↦ Submodule.map (L : W₁ →ₗ[ℝ] W₂) (Es₁ i)
  have hF₂_eq : F₂ = ⇑eProd ∘ F₁ ∘ ⇑eProd.symm := by
    ext q
    · have h := congrArg Prod.fst (hF (e.symm q.1) (e.symm q.2))
      simpa [eProd, eCLE] using h
    · have h := congrArg Prod.snd (hF (e.symm q.1) (e.symm q.2))
      simpa [eProd, eCLE] using h
  have hDF₂_coe : ∀ i, (DF₂ i : W₂ →L[ℝ] W₂) =
      Φ₂.symm.toContinuousLinearMap.comp
        ((fderiv ℝ F₂ (u₂ i, p₂ i)).comp Φ₂.toContinuousLinearMap) := by
    intro i
    have hpt : eProd.symm (u₂ i, p₂ i) = (u₁ i, p₁ i) :=
      Prod.ext (by rw [hu i]; exact e.symm_apply_apply _) (by rw [hp i]; exact e.symm_apply_apply _)
    have hF₁_pt : HasFDerivAt F₁ (fderiv ℝ F₁ (u₁ i, p₁ i)) (eProd.symm (u₂ i, p₂ i)) := by
      rw [hpt]; exact (hF₁_diff i).hasFDerivAt
    have h1 : HasFDerivAt (F₁ ∘ ⇑eProd.symm)
        ((fderiv ℝ F₁ (u₁ i, p₁ i)).comp (eProd.symm : (E₂ × E₂) →L[ℝ] (E₁ × E₁)))
        (u₂ i, p₂ i) :=
      hF₁_pt.comp (u₂ i, p₂ i) eProd.symm.hasFDerivAt
    have hcomp : HasFDerivAt F₂
        ((eProd : (E₁ × E₁) →L[ℝ] (E₂ × E₂)).comp
          ((fderiv ℝ F₁ (u₁ i, p₁ i)).comp (eProd.symm : (E₂ × E₂) →L[ℝ] (E₁ × E₁))))
        (u₂ i, p₂ i) := by
      rw [hF₂_eq]; exact eProd.hasFDerivAt.comp (u₂ i, p₂ i) h1
    apply ContinuousLinearMap.ext; intro w
    apply (WithLp.ofLp_injective 2); ext
    · have h := congrArg Prod.fst (DFunLike.congr_fun hcomp.fderiv (Φ₂ w))
      have hleft := congrArg (fun z : W₁ ↦ e (Φ₁ z).1)
        (DFunLike.congr_fun (hDF₁_coe i) (Φ₁.symm (eProd.symm (Φ₂ w))))
      exact hleft.trans h.symm
    · have h := congrArg Prod.snd (DFunLike.congr_fun hcomp.fderiv (Φ₂ w))
      have hleft := congrArg (fun z : W₁ ↦ e (Φ₁ z).2)
        (DFunLike.congr_fun (hDF₁_coe i) (Φ₁.symm (eProd.symm (Φ₂ w))))
      exact hleft.trans h.symm
  have hcocycle : ∀ m (k : ℕ),
      Dynamics.cocycleFwd DF₂ m k = L.symm.trans ((Dynamics.cocycleFwd DF₁ m k).trans L) := by
    intro m k
    induction k with
    | zero => ext w; exact (L.apply_symm_apply w).symm
    | succ k ih =>
      ext w
      simp [Dynamics.cocycleFwd_succ, ContinuousLinearEquiv.trans_apply, ih, DF₂]
  have hcompl₂ : ∀ i, IsCompl (Eu₂ i) (Es₂ i) := by
    intro i
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro w ⟨u, hu_mem, rfl⟩ ⟨s, hs_mem, heq⟩
      have hus : u = s := L.injective heq.symm
      have hu0 : u = 0 := Submodule.disjoint_def.mp (hcompl₁ i).disjoint u hu_mem (hus ▸ hs_mem)
      simp [hu0]
    · intro w _
      obtain ⟨u, hu_mem, s, hs_mem, hus⟩ := Submodule.mem_sup.mp
        ((hcompl₁ i).sup_eq_top ▸ Submodule.mem_top (x := L.symm w))
      have hw : w = L u + L s := by rw [← map_add, hus, L.apply_symm_apply]
      rw [hw]
      exact Submodule.add_mem_sup
        (Submodule.mem_map_of_mem hu_mem) (Submodule.mem_map_of_mem hs_mem)
  have hmapU₂ : ∀ i, Submodule.map (DF₂ i : W₂ →ₗ[ℝ] W₂) (Eu₂ i) = Eu₂ (i + 1) := by
    intro i; ext w; simp only [Submodule.mem_map, Eu₂, DF₂]
    constructor
    · rintro ⟨_, ⟨u, hu_mem, rfl⟩, rfl⟩
      have hmem : DF₁ i u ∈ Eu₁ (i + 1) := hmapU₁ i ▸ Submodule.mem_map_of_mem hu_mem
      exact ⟨DF₁ i u, hmem, by simp⟩
    · rintro ⟨u, hu_mem, rfl⟩
      obtain ⟨v, hv_mem, rfl⟩ := Submodule.mem_map.mp (hmapU₁ i ▸ hu_mem)
      exact ⟨L v, ⟨v, hv_mem, rfl⟩, by simp⟩
  have hmapS₂ : ∀ i, Submodule.map (DF₂ i : W₂ →ₗ[ℝ] W₂) (Es₂ i) = Es₂ (i + 1) := by
    intro i; ext w; simp only [Submodule.mem_map, Es₂, DF₂]
    constructor
    · rintro ⟨_, ⟨u, hu_mem, rfl⟩, rfl⟩
      have hmem : DF₁ i u ∈ Es₁ (i + 1) := hmapS₁ i ▸ Submodule.mem_map_of_mem hu_mem
      exact ⟨DF₁ i u, hmem, by simp⟩
    · rintro ⟨u, hu_mem, rfl⟩
      obtain ⟨v, hv_mem, rfl⟩ := Submodule.mem_map.mp (hmapS₁ i ▸ hu_mem)
      exact ⟨L v, ⟨v, hv_mem, rfl⟩, by simp⟩
  have hL_coe : ∀ v : W₁, (L : W₁ →ₗ[ℝ] W₂) v = L v := fun _ ↦ rfl
  refine ⟨DF₂, Eu₂, Es₂, C, μ, δ, hDF₂_coe, hC_pos, hμ_gt, hδ_pos, hcompl₂, hmapU₂, hmapS₂,
    ?_, ?_, ?_, ?_⟩
  · rintro i n _ ⟨u, hu_mem, rfl⟩
    simp only [hL_coe]
    have hinv_eq : (Dynamics.cocycleFwd DF₂ (i - n) n).symm (L u) =
        L ((Dynamics.cocycleFwd DF₁ (i - n) n).symm u) := by
      rw [hcocycle]; simp
    rw [hinv_eq, hL_norm, hL_norm]
    exact hbwd₁ i n u hu_mem
  · rintro i n _ ⟨u, hu_mem, rfl⟩
    simp only [hL_coe]
    have hfwd_eq : Dynamics.cocycleFwd DF₂ i n (L u) =
        L (Dynamics.cocycleFwd DF₁ i n u) := by
      rw [hcocycle]; simp
    rw [hfwd_eq, hL_norm, hL_norm]
    exact hfwd₁ i n u hu_mem
  · rintro i _ _ ⟨u, hu_mem, rfl⟩ hu1 ⟨s, hs_mem, rfl⟩ hs1
    simp only [hL_coe] at hu1 hs1 ⊢
    rw [← map_sub, hL_norm]
    rw [hL_norm] at hu1 hs1
    exact hsep₁ i u s hu_mem hu1 hs_mem hs1
  · rintro i _ _ ⟨u, hu_mem, rfl⟩ ⟨s, hs_mem, rfl⟩
    simp only [hL_coe]
    rw [← map_add, hL_norm, hL_norm, hL_norm]
    exact hproj₁ i u s hu_mem hs_mem

private noncomputable def shortRangeKinetic (x : StateVec 1) : ℝ := (1 / 2 : ℝ) * (x 0) ^ 2

private lemma gradient_shortRangeKinetic (x : StateVec 1) : gradient shortRangeKinetic x = x := by
  let p₀ : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [show shortRangeKinetic = fun y : StateVec 1 ↦ (1 / 2 : ℝ) * (p₀ y) ^ 2 from rfl,
    (((p₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)).hasGradientAt.gradient]
  apply (InnerProductSpace.toDual ℝ (StateVec 1)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h : 1
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p₀]; ring

private lemma contDiff_shortRangeKinetic : ContDiff ℝ 2 shortRangeKinetic :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.pow 2)

private lemma shortRangeKinetic_sv (x : StateVec 1) :
    1 ≤ minSingularValue (fderiv ℝ (gradient shortRangeKinetic) x) ∧
      maxSingularValue (fderiv ℝ (gradient shortRangeKinetic) x) ≤ 1 := by
  have hfderiv_id : fderiv ℝ (gradient shortRangeKinetic) x =
      ContinuousLinearMap.id ℝ (StateVec 1) :=
    (show gradient shortRangeKinetic = id from funext gradient_shortRangeKinetic) ▸ fderiv_id
  rw [hfderiv_id]
  refine ⟨le_minSingularValue_of_forall one_pos zero_le_one fun v ↦ by
      rw [ContinuousLinearMap.id_apply, one_mul],
    by rw [maxSingularValue_eq_opNorm, ContinuousLinearMap.norm_id]⟩

private lemma variationalLipConst_shortRangeKinetic (ρ : LatticeSite 1 →+ StateVec 1) (R : ℝ) :
    variationalLipConst shortRangeKinetic ρ R ≤ 4 := by
  rw [variationalLipConst_def]
  have hmax : ∀ x : StateVec 1,
      maxSingularValue (fderiv ℝ (gradient shortRangeKinetic) x) ≤ 1 :=
    fun x ↦ (shortRangeKinetic_sv x).2
  have hs := Real.sSup_le
    (s := (fun x ↦ maxSingularValue (fderiv ℝ (gradient shortRangeKinetic) x)) ''
      Metric.ball 0 (‖ρ (fun _ ↦ 1)‖ + 2 * R))
    (Set.forall_mem_image.mpr fun x _ ↦ hmax x) zero_le_one
  linarith

/-- **Short-range almost-periodic Frenkel–Kontorova theorem**: if $V : \mathbb{R} \to \mathbb{R}$ is
almost-periodic of class $C^2$ and admits at least one non-degenerate critical point, then there
exists $\lambda_0 > 0$ depending only on $V$ such that for every $\lambda > \lambda_0$ and every
$\rho \in \mathbb{R}$, there exists a bi-infinite configuration $\{u_n\}_{n \in \mathbb{Z}}$
satisfying:
1. $u_{n+1} + u_{n-1} - 2 u_n - \lambda V'(u_n) = 0$ for all $n \in \mathbb{Z}$,
2. $\lim_{n \to \infty} \frac{u_n - u_0}{n} = \rho$, and
3. $\{(u_n, u_n - u_{n-1})\}_{n \in \mathbb{Z}}$ is a hyperbolic orbit of `standardMap V lam`. -/
theorem shortRange_almostPeriodic_fk_theorem {V : ℝ → ℝ}
    (hV_ap : IsC2AlmostPeriodicReal V)
    (hV_nd : ∃ z : ℝ, deriv V z = 0 ∧ deriv (deriv V) z ≠ 0) :
    ∃ lam₀ > (0 : ℝ), ∀ lam > lam₀, ∀ ρ : ℝ,
      ∃ u : ℤ → ℝ,
        (∀ n : ℤ, u (n + 1) + u (n - 1) - 2 * u n - lam * deriv V (u n) = 0) ∧
        Filter.Tendsto (fun n : ℤ ↦ (u n - u 0) / (n : ℝ)) Filter.atTop (𝓝 ρ) ∧
        IsHyperbolicOrbit (standardMap V lam) u (fun n ↦ u n - u (n - 1)) := by
  have hV₁ : ContDiff ℝ 2 (liftPot1 V) := contDiff_liftPot1 hV_ap.1
  have hz₁ : ∃ z : StateVec 1, IsNonDegenerateCriticalPoint (liftPot1 V) z := by
    obtain ⟨z, hz0, hz2⟩ := hV_nd
    refine ⟨mkVec1 z, ?_, ?_⟩
    · rw [gradient_liftPot1 hV_ap.1]
      ext i; fin_cases i; simp [mkVec1_apply, hz0]
    · rw [fderiv_gradient_liftPot1 hV_ap.1, mkVec1_apply]
      change LinearMap.det ((deriv (deriv V) z) • LinearMap.id) ≠ 0
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
      exact hz2
  obtain ⟨O, R, r, m, hV_aubry⟩ :=
    almostPeriodic_aubry hV₁ hz₁ (isC2AlmostPeriodic_liftPot1 hV_ap)
  have hr_pos := hV_aubry.r_pos; have hR_pos := hV_aubry.R_pos; have hm_pos := hV_aubry.m_pos
  have hrR_pos : 0 < r + R := add_pos hr_pos hR_pos
  refine ⟨4 * (r + R) / (r * m), by positivity, fun lam hlam ρ ↦ ?_⟩
  have hlam_pos : 0 < lam := (by positivity : (0 : ℝ) < 4 * (r + R) / (r * m)).trans hlam
  let ρ₁ : LatticeSite 1 →+ StateVec 1 :=
    { toFun := fun i ↦ mkVec1 ((i 0 : ℝ) * ρ)
      map_zero' := by ext j; fin_cases j; simp [mkVec1_apply]
      map_add' := fun x y ↦ by ext j; fin_cases j; simp [mkVec1_apply]; ring }
  obtain ⟨hΔ_inv, hΔ_hom, hΔ_lip⟩ := variationalDiffOp_invariant_and_lipschitz shortRangeKinetic
  have hK_le : variationalLipConst shortRangeKinetic ρ₁ (r + R) ≤ 4 :=
    variationalLipConst_shortRangeKinetic ρ₁ (r + R)
  have hlam_bound : (variationalLipConst shortRangeKinetic ρ₁ (r + R) * (r + R) +
      ‖invariantOpOnHom (variationalDiffOp shortRangeKinetic) ρ₁‖) / (r * m) ≤ lam := by
    rw [hΔ_hom ρ₁, norm_zero, add_zero]
    have hnum : variationalLipConst shortRangeKinetic ρ₁ (r + R) * (r + R) ≤ 4 * (r + R) :=
      mul_le_mul_of_nonneg_right hK_le hrR_pos.le
    exact ((div_le_div_of_nonneg_right hnum (mul_pos hr_pos hm_pos).le).trans hlam.le)
  obtain ⟨u₁, hu₁_eq, hu₁_near, hu₁_dist, -, -⟩ :=
    main_antiIntegrable_theorem hΔ_inv hV_aubry
      (fun ρ' R' ↦ variationalLipConst shortRangeKinetic ρ' R')
      (fun ρ' R' hR' ↦ hΔ_lip contDiff_shortRangeKinetic ρ' hR')
      ρ₁ lam hlam_pos hlam_bound
  let u : ℤ → ℝ := fun n ↦ ofConfig1 u₁ n 0
  refine ⟨u, fun n ↦ ?_, ?_, ?_⟩
  · have hsite := congrArg (fun f : Config 1 1 ↦ f (fun _ ↦ n) 0) hu₁_eq
    have hsub1 : (fun _ : Fin 1 ↦ (fun _ : Fin 1 ↦ n) 0 + 1) = fun _ ↦ n + 1 := rfl
    have hsub2 : (fun _ : Fin 1 ↦ (fun _ : Fin 1 ↦ n) 0 - 1) = fun _ ↦ n - 1 := rfl
    simp only [variationalDiffOp_apply, pointwiseOp_apply, gradient_shortRangeKinetic,
      gradient_liftPot1 hV_ap.1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, mkVec1_apply] at hsite
    dsimp only [u, ofConfig1_apply]
    linarith
  · have hbound : ∀ n : ℤ, |u n - (n : ℝ) * ρ| ≤ r + R := fun n ↦ by
      have hed := (edist_apply_le_configEDist u₁ (⇑ρ₁) (fun _ ↦ n)).trans hu₁_dist
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hrR_pos.le, stateVec1_norm_eq]
        at hed
      simpa [u, ofConfig1_apply, ρ₁, mkVec1_apply] using hed
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r + R) / ε)
    refine ⟨(N : ℤ) + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
    have hdiff : (u n - u 0) / (n : ℝ) - ρ =
        ((u n - (n : ℝ) * ρ) - (u 0 - (0 : ℤ) * ρ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have habs_num : |(u n - (n : ℝ) * ρ) - (u 0 - (0 : ℤ) * ρ)| ≤ 2 * (r + R) :=
      (abs_sub _ _).trans (by linarith [hbound n, hbound 0])
    have hn_gt : 2 * (r + R) < (n : ℝ) * ε := by
      have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (N : ℤ) < n)
      exact (div_lt_iff₀ hε).mp (hN.trans h1)
    exact habs_num.trans_lt (by linarith)
  · have hu_eq₁ : IsEquilibrium shortRangeKinetic (liftPot1 V) lam (ofConfig1 u₁) := by
      rw [isEquilibrium_iff_variationalDiffOp, toConfig1_ofConfig1]
      exact fun i ↦ congrFun hu₁_eq i
    have hu_close₁ : ∀ i : ℤ, ∃ z ∈ O, ‖ofConfig1 u₁ i - z‖ ≤ r :=
      fun i ↦ hu₁_near (fun _ ↦ i)
    have hu_dist₁ : configEDist (toConfig1 (ofConfig1 u₁)) (⇑ρ₁) ≤ ENNReal.ofReal (r + R) := by
      simpa only [toConfig1_ofConfig1] using hu₁_dist
    have hlam_hyp :
        ((r + R) / (r * m)) * variationalLipConst shortRangeKinetic ρ₁ (r + R) ≤ lam := by
      have hid : ((r + R) / (r * m)) * variationalLipConst shortRangeKinetic ρ₁ (r + R) =
          (variationalLipConst shortRangeKinetic ρ₁ (r + R) * (r + R) +
            ‖invariantOpOnHom (variationalDiffOp shortRangeKinetic) ρ₁‖) / (r * m) := by
        rw [hΔ_hom ρ₁, norm_zero, add_zero]; ring
      exact hid ▸ hlam_bound
    have hhyp := hyperbolic_of_antiIntegrable one_pos contDiff_shortRangeKinetic hV₁
      hV_aubry ρ₁ hlam_pos hlam_hyp hu_eq₁ hu_close₁ hu_dist₁
    have hI_min : ∀ x, 1 ≤ minSingularValue (fderiv ℝ (gradient shortRangeKinetic) x) :=
      fun x ↦ (shortRangeKinetic_sv x).1
    obtain ⟨_, _, horb⟩ := twistMap_orbit_isHyperbolic one_pos contDiff_shortRangeKinetic hV₁
      zero_lt_one zero_lt_one shortRangeKinetic_sv hhyp
    let e : StateVec 1 ≃ₗᵢ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0
        invFun := mkVec1
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by rw [stateVec1_norm_eq, Real.norm_eq_abs]; rfl }
    have hp_eq : ∀ n : ℤ, u n - u (n - 1) =
        e (-gradient shortRangeKinetic (ofConfig1 u₁ n - ofConfig1 u₁ (n + 1)) -
          lam • gradient (liftPot1 V) (ofConfig1 u₁ n)) := fun n ↦ by
      have heqn := hhyp.1 n
      rw [gradient_shortRangeKinetic, gradient_shortRangeKinetic] at heqn
      have hp_alt : -gradient shortRangeKinetic (ofConfig1 u₁ n - ofConfig1 u₁ (n + 1)) -
          lam • gradient (liftPot1 V) (ofConfig1 u₁ n) =
          -(ofConfig1 u₁ (n - 1) - ofConfig1 u₁ n) := by
        rw [gradient_shortRangeKinetic]
        have hid : -(ofConfig1 u₁ n - ofConfig1 u₁ (n + 1)) -
            lam • gradient (liftPot1 V) (ofConfig1 u₁ n) =
            -(ofConfig1 u₁ (n - 1) - ofConfig1 u₁ n) -
              (ofConfig1 u₁ n - ofConfig1 u₁ (n + 1) - (ofConfig1 u₁ (n - 1) - ofConfig1 u₁ n) +
                lam • gradient (liftPot1 V) (ofConfig1 u₁ n)) := by abel
        rw [hid, heqn, sub_zero]
      rw [hp_alt]
      change (ofConfig1 u₁ n).ofLp 0 - (ofConfig1 u₁ (n - 1)).ofLp 0 =
        -((ofConfig1 u₁ (n - 1)).ofLp 0 - (ofConfig1 u₁ n).ofLp 0)
      ring
    have hF_conj : ∀ x y : StateVec 1,
        standardMap V lam (e x, e y) =
          (e (twistMap one_pos contDiff_shortRangeKinetic zero_lt_one hI_min (liftPot1 V) lam
            (x, y)).1,
           e (twistMap one_pos contDiff_shortRangeKinetic zero_lt_one hI_min (liftPot1 V) lam
            (x, y)).2) := fun x y ↦ by
      have hneg_symm : ∀ w : StateVec 1,
          (negGradHomeo one_pos contDiff_shortRangeKinetic zero_lt_one hI_min).symm w = -w := by
        intro w
        have h := negGradHomeo_symm_apply one_pos contDiff_shortRangeKinetic zero_lt_one hI_min (-w)
        rwa [gradient_shortRangeKinetic, neg_neg] at h
      simp only [standardMap_apply, twistMap_apply, hneg_symm, gradient_liftPot1 hV_ap.1]
      ext
      · change x.ofLp 0 + y.ofLp 0 + lam * deriv V (x.ofLp 0) =
          x.ofLp 0 - -(y.ofLp 0 + lam * deriv V (x.ofLp 0))
        ring
      · change y.ofLp 0 + lam * deriv V (x.ofLp 0) = y.ofLp 0 + lam * deriv V (x.ofLp 0)
        rfl
    have hF_diff : ∀ i : ℤ,
        DifferentiableAt ℝ
          (twistMap one_pos contDiff_shortRangeKinetic zero_lt_one hI_min (liftPot1 V) lam)
          (ofConfig1 u₁ i,
            -gradient shortRangeKinetic (ofConfig1 u₁ i - ofConfig1 u₁ (i + 1)) -
              lam • gradient (liftPot1 V) (ofConfig1 u₁ i)) := fun i ↦
      (contDiff_twistMap one_pos contDiff_shortRangeKinetic zero_lt_one hI_min (liftPot1 V) hV₁
        lam).differentiable one_ne_zero _
    exact isHyperbolicOrbit_of_linearIsometryEquiv e (fun _ ↦ rfl) hp_eq hF_conj hF_diff horb

end ShortRangeAlmostPeriodicFK

section Witnesses

private noncomputable def fkKinetic (x : StateVec 1) : ℝ := (1 / 2 : ℝ) * (x 0) ^ 2
private noncomputable def fkPotential (x : StateVec 1) : ℝ := 1 - Real.cos (x 0)
private noncomputable def fkTranslatingSeq : ℤ → StateVec 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ 2 * (i : ℝ) * Real.pi
private noncomputable def fkSlopeRho : LatticeSite 1 →+ StateVec 1 where
  toFun i := WithLp.toLp 2 fun _ ↦ 2 * (i 0 : ℝ) * Real.pi
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp; ring
private lemma norm_fk_e1_eq_one : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) : StateVec 1)‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

private lemma gradient_fkKinetic (x : StateVec 1) : gradient fkKinetic x = x := by
  let p₀ : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [show fkKinetic = fun y : StateVec 1 ↦ (1 / 2 : ℝ) * (p₀ y) ^ 2 from rfl,
    (((p₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)).hasGradientAt.gradient]
  apply (InnerProductSpace.toDual ℝ (StateVec 1)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h : 1
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p₀]; ring

private lemma gradient_fkPotential (x : StateVec 1) : gradient fkPotential x = sinSiteFn x := by
  let p₀ : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfderiv : HasFDerivAt fkPotential ((0 - -Real.sin (p₀ x)) • p₀) x :=
    ((hasDerivAt_const (p₀ x) (1 : ℝ)).sub (Real.hasDerivAt_cos (p₀ x))).comp_hasFDerivAt
      x p₀.hasFDerivAt
  rw [hfderiv.hasGradientAt.gradient]
  apply (InnerProductSpace.toDual ℝ (StateVec 1)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h : 1
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p₀, sinSiteFn_apply]; ring

/-- Non-degenerate intended-domain witness for `hyperbolic_of_antiIntegrable` and
`twistMap_orbit_isHyperbolic`: for the 1D Frenkel–Kontorova model with kinetic energy
$I(x) = \frac{1}{2} x_0^2$, periodic potential $V(x) = 1 - \cos x_0$, rotation vector
$\rho(i) = 2\pi i$, and $\lambda = 88$, the unbounded translating sequence $u_i = 2\pi i$ is a
hyperbolic equilibrium whose lifted sequence $\{(2\pi i, 2\pi)\}_{i \in \mathbb{Z}}$ is a
hyperbolic orbit of the global $C^1$ twist map $F_\lambda$. -/
theorem fk_antiIntegrable_orbit_witness :
    let I : StateVec 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let V : StateVec 1 → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let u : ℤ → StateVec 1 := fun i ↦ WithLp.toLp 2 fun _ ↦ 2 * (i : ℝ) * Real.pi
    ∃ (F_lam : StateVec 1 × StateVec 1 → StateVec 1 × StateVec 1) (p : ℤ → StateVec 1),
      IsHyperbolicEquilibrium I V 88 u ∧
      (∃ F_equiv : (StateVec 1 × StateVec 1) ≃ₜ (StateVec 1 × StateVec 1),
        (⇑F_equiv = F_lam) ∧ ContDiff ℝ 1 F_lam ∧ ContDiff ℝ 1 F_equiv.symm) ∧
      (∀ i : ℤ, F_lam (u i, p i) = (u (i + 1), p (i + 1))) ∧
      IsHyperbolicOrbit F_lam u p := by
  change ∃ F_lam p, IsHyperbolicEquilibrium fkKinetic fkPotential 88 fkTranslatingSeq ∧ _
  have hproj : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  have hfkI : ContDiff ℝ 2 fkKinetic := contDiff_const.mul (hproj.pow 2)
  have hfkV : ContDiff ℝ 2 fkPotential := contDiff_const.sub (Real.contDiff_cos.comp hproj)
  have hfderiv_id : ∀ x : StateVec 1,
      fderiv ℝ (gradient fkKinetic) x = ContinuousLinearMap.id ℝ (StateVec 1) :=
    fun x ↦ (show gradient fkKinetic = id from funext gradient_fkKinetic) ▸ fderiv_id
  have hmax_sv : ∀ x : StateVec 1, maxSingularValue (fderiv ℝ (gradient fkKinetic) x) = 1 :=
    fun x ↦ by rw [hfderiv_id x, maxSingularValue_eq_opNorm, ContinuousLinearMap.norm_id]
  have hmin_sv : ∀ x : StateVec 1, minSingularValue (fderiv ℝ (gradient fkKinetic) x) = 1 :=
    fun x ↦ by
      rw [hfderiv_id x]
      refine le_antisymm ?_ (le_minSingularValue_of_forall one_pos zero_le_one fun v ↦ by
        rw [ContinuousLinearMap.id_apply, one_mul])
      simpa [norm_fk_e1_eq_one] using minSingularValue_mul_norm_le one_pos
        (ContinuousLinearMap.id ℝ (StateVec 1))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) : StateVec 1)
  have hK_le : variationalLipConst fkKinetic fkSlopeRho (1 / 2 + 5) ≤ 4 := by
    rw [variationalLipConst_def]
    have hs := Real.sSup_le
      (s := (fun x ↦ maxSingularValue (fderiv ℝ (gradient fkKinetic) x)) ''
        Metric.ball 0 (‖fkSlopeRho (fun _ ↦ 1)‖ + 2 * (1 / 2 + 5)))
      (Set.forall_mem_image.mpr fun x _ ↦ (hmax_sv x).le) zero_le_one
    linarith
  have hu_eq : IsEquilibrium fkKinetic fkPotential 88 fkTranslatingSeq := by
    rw [isEquilibrium_iff]; intro i
    have hsin : sinSiteFn (fkTranslatingSeq i) = 0 := by
      ext j; fin_cases j
      rw [sinSiteFn_apply]
      simp [fkTranslatingSeq, show 2 * (i : ℝ) * Real.pi = ((2 * i : ℤ) : ℝ) * Real.pi
        by push_cast; ring, Real.sin_int_mul_pi]
    rw [gradient_fkKinetic, gradient_fkKinetic, gradient_fkPotential, hsin, smul_zero, add_zero]
    ext j; fin_cases j; simp [fkTranslatingSeq]; ring
  have hhyp := hyperbolic_of_antiIntegrable one_pos hfkI hfkV
    ((show gradient fkPotential = sinSiteFn from funext gradient_fkPotential) ▸
      sin_satisfiesAubryCriterion) fkSlopeRho (by norm_num) (by linarith) hu_eq
    (fun i ↦ ⟨fkTranslatingSeq i,
      (mem_sinZeroSet_iff _).mpr ⟨i, by simp [fkTranslatingSeq]⟩, by simp⟩) (by
      rw [show toConfig1 fkTranslatingSeq = ⇑fkSlopeRho by
        ext i j; fin_cases j; simp [toConfig1_apply, fkTranslatingSeq, fkSlopeRho]]
      rw [configEDist_self]; exact bot_le)
  exact ⟨_, _, hhyp, twistMap_orbit_isHyperbolic one_pos hfkI hfkV zero_lt_one
    zero_lt_one (fun x ↦ ⟨(hmin_sv x).ge, (hmax_sv x).le⟩) hhyp⟩

/-- Sharpness witness for `IsEquilibrium` vs `IsHyperbolicEquilibrium`: when the potential vanishes
($V = 0$), the zero configuration is an equilibrium of $S_1$ with $I(x) = \frac{1}{2} x_0^2$, but is
not hyperbolic because arithmetic-progression perturbations solve the linearized equation without
geometric cone contraction. -/
theorem not_isHyperbolicEquilibrium_zero_potential :
    let I : StateVec 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    IsEquilibrium I (fun _ ↦ 0) 1 0 ∧ ¬ IsHyperbolicEquilibrium I (fun _ ↦ 0) 1 0 := by
  change IsEquilibrium fkKinetic (fun _ ↦ 0) 1 0 ∧
    ¬ IsHyperbolicEquilibrium fkKinetic (fun _ ↦ 0) 1 0
  have hgradI : gradient fkKinetic = id := funext gradient_fkKinetic
  have hgradV : gradient (fun _ : StateVec 1 ↦ (0 : ℝ)) = 0 :=
    funext fun x ↦ (hasGradientAt_const x (0 : ℝ)).gradient
  refine ⟨by rw [isEquilibrium_iff]; intro i; rw [hgradI, hgradV]; simp, ?_⟩
  rintro ⟨_, μ, α, β, -, hα0, hα1, -, -, hcone⟩; classical
  have hex : ∃ k : ℕ, α * ((k : ℝ) + 1) < (k : ℝ) :=
    (exists_nat_gt (α / (1 - α))).imp fun N hN ↦ by linarith [(div_lt_iff₀ (sub_pos.mpr hα1)).mp hN]
  have hk_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hs := Nat.find_spec hex; rw [hk0] at hs; simp at hs; linarith
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hm_le : (m : ℝ) ≤ α * ((m : ℝ) + 1) :=
    le_of_not_gt (Nat.find_min hex (show m < Nat.find hex by omega))
  have hk_spec : α * ((m : ℝ) + 1 + 1) < (m : ℝ) + 1 := by
    have hs := Nat.find_spec hex; rw [hm_eq, Nat.cast_succ] at hs; exact hs
  let e₀ : StateVec 1 := WithLp.toLp 2 fun _ ↦ 1
  have hlin : IsLinearizedAt fkKinetic (fun _ ↦ 0) 1 0 0
      ((m : ℝ) • e₀) (((m : ℝ) + 1) • e₀) (((m : ℝ) + 2) • e₀) := by
    rw [isLinearizedAt_iff, hgradI, hgradV]
    simp only [fderiv_id, ContinuousLinearMap.coe_id', id_eq]
    rw [show (0 : ℤ → StateVec 1) 0 = (0 : StateVec 1) from rfl,
      show (0 : StateVec 1 → StateVec 1) = fun _ ↦ 0 from rfl,
      (hasFDerivAt_const (0 : StateVec 1) (0 : StateVec 1)).fderiv]
    simp only [zero_apply, smul_zero, add_zero]
    rw [← sub_smul, ← sub_smul,
      show ((m : ℝ) + 1 - ((m : ℝ) + 2)) = ((m : ℝ) - ((m : ℝ) + 1)) by ring, sub_self]
  have hn : ∀ c : ℝ, 0 ≤ c → ‖c • e₀‖ = c :=
    fun c hc ↦ by rw [norm_smul, norm_fk_e1_eq_one, mul_one, Real.norm_of_nonneg hc]
  have hstep := (hcone 0 ((m : ℝ) • e₀) (((m : ℝ) + 1) • e₀) (((m : ℝ) + 2) • e₀) hlin).1
    (by rw [hn _ (by positivity), hn _ (by positivity)]; exact hm_le)
  rw [hn _ (by positivity), hn _ (by positivity)] at hstep; linarith

/-- Concrete intended-domain witness for `IsC2AlmostPeriodicReal` and
`shortRange_almostPeriodic_fk_theorem` on $V(x) = 1 - \cos x$. -/
theorem cos_shortRange_fk_witness :
    let V : ℝ → ℝ := fun x ↦ 1 - Real.cos x
    IsC2AlmostPeriodicReal V ∧ (deriv V 0 = 0 ∧ deriv (deriv V) 0 ≠ 0) ∧
      ∃ lam₀ > (0 : ℝ), ∀ lam > lam₀, ∀ ρ : ℝ,
        ∃ u : ℤ → ℝ,
          (∀ n : ℤ, u (n + 1) + u (n - 1) - 2 * u n - lam * deriv V (u n) = 0) ∧
          Filter.Tendsto (fun n : ℤ ↦ (u n - u 0) / (n : ℝ)) Filter.atTop (𝓝 ρ) ∧
          IsHyperbolicOrbit (standardMap V lam) u (fun n ↦ u n - u (n - 1)) := by
  let V : ℝ → ℝ := fun x ↦ 1 - Real.cos x
  have hV_c2 : ContDiff ℝ 2 V := contDiff_const.sub Real.contDiff_cos
  have hderiv : deriv V = Real.sin := by
    ext x
    exact ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).deriv.trans (by ring)
  have hderiv2 : deriv (deriv V) = Real.cos := by
    rw [hderiv]; exact Real.deriv_sin
  have hV_ap : IsC2AlmostPeriodicReal V := by
    refine ⟨hV_c2, fun ε hε ↦ ⟨Set.range (fun k : ℤ ↦ 2 * (k : ℝ) * Real.pi),
      ⟨2 * Real.pi + 1, by positivity, fun x ↦ ?_⟩, ?_⟩⟩
    · let k : ℤ := Int.floor (x / (2 * Real.pi))
      refine ⟨2 * (k : ℝ) * Real.pi, ⟨k, rfl⟩, ?_⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hk1 : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have hk2 : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hle1 : 2 * (k : ℝ) * Real.pi ≤ x := by
        calc 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by ring
          _ ≤ (x / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_right hk1 h2pi.le
          _ = x := div_mul_cancel₀ x h2pi.ne'
      have hlt2 : x < 2 * (k : ℝ) * Real.pi + 2 * Real.pi := by
        calc x = (x / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ x h2pi.ne').symm
          _ < ((k : ℝ) + 1) * (2 * Real.pi) := mul_lt_mul_of_pos_right hk2 h2pi
          _ = 2 * (k : ℝ) * Real.pi + 2 * Real.pi := by ring
      rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
      linarith
    · rintro _ ⟨k, rfl⟩
      refine ⟨0, 0, 0, by simpa using hε, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
      · simp [V, show y + 2 * (k : ℝ) * Real.pi = y + k * (2 * Real.pi) by ring]
      · simp [hderiv, show y + 2 * (k : ℝ) * Real.pi = y + k * (2 * Real.pi) by ring]
      · simp [hderiv2, show y + 2 * (k : ℝ) * Real.pi = y + k * (2 * Real.pi) by ring]
  have hV_nd : deriv V 0 = 0 ∧ deriv (deriv V) 0 ≠ 0 := by
    rw [hderiv] at hderiv2
    rw [hderiv, hderiv2]
    simp
  exact ⟨hV_ap, hV_nd, shortRange_almostPeriodic_fk_theorem hV_ap ⟨0, hV_nd⟩⟩

end Witnesses

end Papers.arxiv_2501_12142
