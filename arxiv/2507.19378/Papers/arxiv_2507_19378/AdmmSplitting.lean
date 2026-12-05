module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# General Variable Splitting, Scaled Augmented Lagrangian, ADMM, and Plug-and-Play ADMM

This module formalizes the variable-splitting framework, the scaled Augmented Lagrangian,
Algorithm 1 (ADMM), Remark 1 (proximal interpretation of the $w$-update), an abstract
Douglas–Rachford / firmly-nonexpansive splitting convergence theorem, and Algorithm 2
(Plug-and-Play ADMM) from Section 2 of Alessandro Benfenati, *Plug and Play Splitting Techniques
for Poisson Image Restoration* (`arXiv:2507.19378v2`):

- **Primal and constrained splitting problems (`splitPrimalObj`, `IsSplitPrimalMin`,
  `IsConstrainedSplitMin`)**: equivalence between $\min_x \psi(x) + \beta \varphi(M x)$ and
  $\min_{x, w} \psi(x) + \beta \varphi(w)$ subject to $M x - w + c = 0$ (`eq:varProb`).
- **Scaled Augmented Lagrangian (`scaledAugLagrangian`, `IsScaledAdmmSaddlePoint`)**:
  $\mathcal{L}_\gamma(x, w, \lambda) = \psi(x) + \beta\varphi(w) +
  \frac{1}{2\gamma}\|M x - w + \lambda + c\|^2 - \frac{1}{2\gamma}\|\lambda\|^2$, bridged
  directly to `ADMM.admmAugLagrangian` and `ADMM.IsAdmmSaddlePoint`.
- **Algorithm 1 (`IsAdmmTraj`) & Remark 1 (`isAdmmWStep_iff_eq_proximalOp`)**: exact proximal
  characterization $w^{k+1} = \mathrm{prox}_{\gamma\beta\varphi}(M x^{k+1} + \lambda^k + c)$.
- **Abstract Douglas–Rachford / firmly-nonexpansive splitting convergence
  (`douglasRachford_residuals_tendsto_zero`, `douglasRachford_pair_converges`)**: vanishing of
  splitting residuals and full convergence of $(u^{k+1}, w^k, \lambda^k)$ for any pair of
  firmly-nonexpansive updates admitting a fixed pair $(w^\star, \lambda^\star)$, shared by
  Proposition 1 (`AdmmConvergence.lean`) and Plug-and-Play ADMM (`PnpSplitPlus.lean`).
- **Algorithm 2 (`IsPnPAdmmTraj`)**: Plug-and-Play ADMM replacing the $w$-update with a denoiser
  $D$, and equivalence with Algorithm 1 when $D = \mathrm{prox}_{\gamma\beta\varphi}$.

## Main declarations

- `Papers.arxiv_2507_19378.splitPrimalObj`, `Papers.arxiv_2507_19378.IsSplitPrimalMin`,
  `Papers.arxiv_2507_19378.IsConstrainedSplitMin`,
  `Papers.arxiv_2507_19378.isSplitPrimalMin_iff_isConstrainedSplitMin`.
- `Papers.arxiv_2507_19378.scaledAugLagrangian`,
  `Papers.arxiv_2507_19378.scaledAugLagrangian_eq_admmAugLagrangian`,
  `Papers.arxiv_2507_19378.IsScaledAdmmSaddlePoint`,
  `Papers.arxiv_2507_19378.isScaledAdmmSaddlePoint_of_isAdmmSaddlePoint`.
- `Papers.arxiv_2507_19378.IsAdmmTraj`,
  `Papers.arxiv_2507_19378.isAdmmWStep_iff_eq_proximalOp`,
  `Papers.arxiv_2507_19378.scaledAdmmLyapunov`.
- `Papers.arxiv_2507_19378.douglasRachford_residuals_tendsto_zero`,
  `Papers.arxiv_2507_19378.douglasRachford_pair_converges`.
- `Papers.arxiv_2507_19378.IsPnPAdmmTraj`,
  `Papers.arxiv_2507_19378.isPnPAdmmTraj_iff_isAdmmTraj_of_prox`.

## Source correspondence

- `\label{eq:varProb}` (`PoissPnP.tex`, lines 151–159): `splitPrimalObj`, `IsSplitPrimalMin`,
  `IsConstrainedSplitMin`, `isSplitPrimalMin_iff_isConstrainedSplitMin`.
- `\label{eq:saddlepoint}` (`PoissPnP.tex`, lines 160–168): `scaledAugLagrangian`,
  `IsScaledAdmmSaddlePoint`, `scaledAugLagrangian_eq_admmAugLagrangian`.
- `\label{al:ADMM}` & Remark 1 (`PoissPnP.tex`, lines 170–188): `IsAdmmTraj`,
  `isAdmmWStep_iff_eq_proximalOp`.
- `\label{al:Pnp}` (`PoissPnP.tex`, lines 209–222): `IsPnPAdmmTraj`,
  `isPnPAdmmTraj_iff_isAdmmTraj_of_prox`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_19378

/-! ### Primal splitting problem and scaled Augmented Lagrangian -/

section SplittingFormulation

variable {H₁ H₂ : Type*}

/-- Unconstrained primal composite objective $\psi(x) + \beta \varphi(M x)$
(`PoissPnP.tex`, lines 151–154). -/
noncomputable def splitPrimalObj (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (x : H₁) : EReal :=
  ψ x + (β : EReal) * φ (M x)

/-- Definitional unfolding of `splitPrimalObj`. -/
theorem splitPrimalObj_def (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (x : H₁) :
    splitPrimalObj ψ β φ M x = ψ x + (β : EReal) * φ (M x) :=
  by rfl

/-- Global minimizer predicate for the unconstrained composite problem `splitPrimalObj`. -/
@[expose] def IsSplitPrimalMin (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (xStar : H₁) : Prop :=
  ∀ x : H₁, splitPrimalObj ψ β φ M xStar ≤ splitPrimalObj ψ β φ M x

/-- Global minimizer predicate for the linearly constrained variable-splitting problem
$\min_{x, w} \psi(x) + \beta \varphi(w)$ subject to $M x - w + c = 0$
(`PoissPnP.tex`, lines 156–159). -/
@[expose] def IsConstrainedSplitMin [AddCommGroup H₂] (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (c : H₂) (xStar : H₁) (wStar : H₂) : Prop :=
  M xStar - wStar + c = 0 ∧
    ∀ (x : H₁) (w : H₂), M x - w + c = 0 →
      ψ xStar + (β : EReal) * φ wStar ≤ ψ x + (β : EReal) * φ w

/-- Equivalence between unconstrained composite minimizers (`eq:varProb`) and linearly
constrained variable-splitting minimizers when `c = 0`. -/
theorem isSplitPrimalMin_iff_isConstrainedSplitMin [AddCommGroup H₂]
    (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal) (M : H₁ → H₂) (xStar : H₁) :
    IsSplitPrimalMin ψ β φ M xStar ↔ IsConstrainedSplitMin ψ β φ M 0 xStar (M xStar) := by
  refine ⟨fun hmin ↦ ⟨by simp, fun x w hfeas ↦ ?_⟩, fun ⟨_, hcon⟩ x ↦ ?_⟩
  · have hw : w = M x := by
      rw [add_zero, sub_eq_zero] at hfeas
      exact hfeas.symm
    subst hw
    exact hmin x
  · exact hcon x (M x) (by simp)

end SplittingFormulation

section ScaledAugLag

variable {H₁ H₂ : Type*}
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Scaled Augmented Lagrangian (`PoissPnP.tex`, lines 160–164, with affine shift `c`):
$\mathcal{L}_\gamma(x, w, \lambda) = \psi(x) + \beta \varphi(w) +
\frac{1}{2\gamma}\|M x - w + \lambda + c\|^2 - \frac{1}{2\gamma}\|\lambda\|^2$. -/
noncomputable def scaledAugLagrangian (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (c : H₂) (γ : ℝ) (x : H₁) (w lam : H₂) : EReal :=
  ψ x + (β : EReal) * φ w +
    (((1 / (2 * γ)) * ‖M x - w + lam + c‖ ^ 2 - (1 / (2 * γ)) * ‖lam‖ ^ 2 : ℝ) : EReal)

omit [InnerProductSpace ℝ H₂] in
/-- Definitional unfolding of `scaledAugLagrangian`. -/
theorem scaledAugLagrangian_def (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (c : H₂) (γ : ℝ) (x : H₁) (w lam : H₂) :
    scaledAugLagrangian ψ β φ M c γ x w lam =
      ψ x + (β : EReal) * φ w +
        (((1 / (2 * γ)) * ‖M x - w + lam + c‖ ^ 2 - (1 / (2 * γ)) * ‖lam‖ ^ 2 : ℝ) : EReal) :=
  by rfl

/-- Algebraic expansion of the quadratic penalty term in `scaledAugLagrangian` for `γ ≠ 0`:
$\frac{1}{2\gamma}\|r + \lambda\|^2 - \frac{1}{2\gamma}\|\lambda\|^2 =
\gamma^{-1}\langle \lambda, r\rangle + \frac{1}{2\gamma}\|r\|^2$. -/
theorem scaled_penalty_eq_inner_add_sq {γ : ℝ} (hγ : γ ≠ 0) (r lam : H₂) :
    (1 / (2 * γ)) * ‖r + lam‖ ^ 2 - (1 / (2 * γ)) * ‖lam‖ ^ 2 =
      γ⁻¹ * ⟪lam, r⟫_ℝ + (1 / (2 * γ)) * ‖r‖ ^ 2 := by
  have hnorm : ‖r + lam‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪lam, r⟫_ℝ + ‖lam‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
  rw [hnorm]
  field_simp [hγ]
  ring

/-- Exact bridge between the paper's scaled Augmented Lagrangian `scaledAugLagrangian` and
`ADMM.admmAugLagrangian` (`PaperLib.Optimization.ADMM.Basic`) with penalty `ρ = γ⁻¹` and
unscaled multiplier `γ⁻¹ • lam`. -/
theorem scaledAugLagrangian_eq_admmAugLagrangian [SeminormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ →L[ℝ] H₂) (c : H₂) {γ : ℝ} (hγ : γ ≠ 0) (x : H₁) (w lam : H₂) :
    scaledAugLagrangian ψ β φ M c γ x w lam =
      ADMM.admmAugLagrangian ψ (fun z ↦ (β : EReal) * φ z) M
        (-ContinuousLinearMap.id ℝ H₂) (-c) γ⁻¹ x w (γ⁻¹ • lam) := by
  rw [scaledAugLagrangian_def, ADMM.admmAugLagrangian_eq,
    show M x - w + lam + c = (M x - w + c) + lam by abel,
    scaled_penalty_eq_inner_add_sq hγ (M x - w + c) lam]
  congr 1
  congr 1
  rw [neg_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
  have hvec : M x + -w - -c = M x - w + c := by abel
  rw [hvec]
  ring

/-- Saddle-point predicate for the scaled Augmented Lagrangian `scaledAugLagrangian`
(`PoissPnP.tex`, lines 165–168). -/
@[expose] def IsScaledAdmmSaddlePoint (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (c : H₂) (γ : ℝ) (xStar : H₁) (wStar lamStar : H₂) : Prop :=
  (∀ lam : H₂, scaledAugLagrangian ψ β φ M c γ xStar wStar lam ≤
    scaledAugLagrangian ψ β φ M c γ xStar wStar lamStar) ∧
  (∀ (x : H₁) (w : H₂), scaledAugLagrangian ψ β φ M c γ xStar wStar lamStar ≤
    scaledAugLagrangian ψ β φ M c γ x w lamStar)

end ScaledAugLag

/-! ### Algorithm 1 (ADMM), Remark 1 (Proximal W-Step), and Proposition 1 -/

section AdmmConvergence

variable {H₁ H₂ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Every `ADMM.IsAdmmSaddlePoint` yields a saddle point of `scaledAugLagrangian` for `0 < γ`. -/
theorem isScaledAdmmSaddlePoint_of_isAdmmSaddlePoint
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_bot : ∀ x, ψ x ≠ ⊥) (hφ_bot : ∀ w, (β : EReal) * φ w ≠ ⊥)
    (hdom : ∃ x w, ψ x ≠ ⊤ ∧ (β : EReal) * φ w ≠ ⊤)
    {xStar : H₁} {wStar : H₂} {muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    IsScaledAdmmSaddlePoint ψ β φ M c γ xStar wStar (γ • muStar) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have haug := hsad.augLagrangian_saddle hψ_bot hφ_bot hdom (inv_nonneg.mpr hγ.le)
  refine ⟨fun lam ↦ ?_, fun x w ↦ ?_⟩
  · rw [scaledAugLagrangian_eq_admmAugLagrangian ψ β φ M c hγ_ne,
      scaledAugLagrangian_eq_admmAugLagrangian ψ β φ M c hγ_ne,
      smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
    exact haug.1 (γ⁻¹ • lam)
  · rw [scaledAugLagrangian_eq_admmAugLagrangian ψ β φ M c hγ_ne,
      scaledAugLagrangian_eq_admmAugLagrangian ψ β φ M c hγ_ne,
      smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
    exact haug.2 x w

/-- Trajectory predicate for Algorithm 1 (ADMM, `PoissPnP.tex`, lines 170–183):
at each iteration `k`:
1. `x (k + 1)` minimizes `u ↦ ψ u + (1 / (2 * γ)) * ‖M u - w k + lam k + c‖ ^ 2`;
2. `w (k + 1)` minimizes `z ↦ β * φ z + (1 / (2 * γ)) * ‖M (x (k + 1)) - z + lam k + c‖ ^ 2`;
3. `lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1) + c`. -/
@[expose] def IsAdmmTraj (ψ : H₁ → EReal) (β : ℝ) (φ : H₂ → EReal)
    (M : H₁ → H₂) (c : H₂) (γ : ℝ)
    (x : ℕ → H₁) (w lam : ℕ → H₂) : Prop :=
  ∀ k : ℕ,
    (∀ u : H₁,
      ψ (x (k + 1)) + (((1 / (2 * γ)) * ‖M (x (k + 1)) - w k + lam k + c‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u - w k + lam k + c‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ z : H₂, (β : EReal) * φ (w (k + 1)) +
      (((1 / (2 * γ)) * ‖M (x (k + 1)) - w (k + 1) + lam k + c‖ ^ 2 : ℝ) : EReal) ≤
      (β : EReal) * φ z +
      (((1 / (2 * γ)) * ‖M (x (k + 1)) - z + lam k + c‖ ^ 2 : ℝ) : EReal)) ∧
    lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1) + c

omit [InnerProductSpace ℝ H₂] in
/-- **Remark 1 (`PoissPnP.tex`, lines 186–188)**: for `0 < γ`, the `w`-subproblem update in
Algorithm 1 is characterized by membership in the Moreau–Yosida resolvent of
`z ↦ (β : EReal) * φ z` at `v = M (x (k + 1)) + lam k + c` with step size `Real.toNNReal γ`. -/
theorem isAdmmWStep_iff_mem_moreauYosidaResolvent (β : ℝ) (φ : H₂ → EReal)
    {γ : ℝ} (hγ : 0 < γ) (v wNext : H₂) :
    (∀ z : H₂, (β : EReal) * φ wNext + (((1 / (2 * γ)) * ‖v - wNext‖ ^ 2 : ℝ) : EReal) ≤
      (β : EReal) * φ z + (((1 / (2 * γ)) * ‖v - z‖ ^ 2 : ℝ) : EReal)) ↔
      wNext ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (β : EReal) * φ z)
        (Real.toNNReal γ) v := by
  have hτ : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ v wNext,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ v z,
    dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ.le]
  have hcoef : ∀ r : ℝ, (1 / (2 * γ)) * r = r / (2 * γ) := fun r ↦ by ring
  rw [hcoef, hcoef]

/-- Under properness, epigraphical convexity, and lower semicontinuity of `z ↦ (β : EReal) * φ z`
(`0 < γ`), the `w`-update of Algorithm 1 equals `VariationalAnalysis.proximalOp`. -/
theorem isAdmmWStep_iff_eq_proximalOp [CompleteSpace H₂] {β : ℝ} {φ : H₂ → EReal}
    (hprop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * φ z))
    (hconv : Convex ℝ {q : H₂ × ℝ | (β : EReal) * φ q.1 ≤ (q.2 : EReal)})
    (hlsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {γ : ℝ} (hγ : 0 < γ) (v wNext : H₂) :
    (∀ z : H₂, (β : EReal) * φ wNext + (((1 / (2 * γ)) * ‖v - wNext‖ ^ 2 : ℝ) : EReal) ≤
      (β : EReal) * φ z + (((1 / (2 * γ)) * ‖v - z‖ ^ 2 : ℝ) : EReal)) ↔
      wNext = VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * φ z)
        (Real.toNNReal γ) v := by
  rw [isAdmmWStep_iff_mem_moreauYosidaResolvent β φ hγ v wNext,
    ← VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop hconv hlsc
      (Real.toNNReal_pos.mpr hγ)]

/-- Bridge from `IsAdmmTraj` (with real-valued convex `f` and `0 < γ`) to `ADMM.IsInexactAdmmTraj`
with zero perturbation `e = 0`, penalty `ρ = γ⁻¹`, `A = M`, `B = -id`, shift `-c`, and unscaled
multiplier `k ↦ γ⁻¹ • lam k`. -/
theorem IsAdmmTraj.toIsInexactAdmmTraj {f : H₁ → ℝ} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj (fun u ↦ (f u : EReal)) β φ M c γ x w lam) :
    ADMM.IsInexactAdmmTraj f (fun z ↦ (β : EReal) * φ z) M (-ContinuousLinearMap.id ℝ H₂)
      (-c) γ⁻¹ x w w (fun _ ↦ 0) (fun k ↦ γ⁻¹ • lam k) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  intro k
  obtain ⟨hxk, hwk, hlamk⟩ := htraj k
  refine ⟨?_, ?_, ?_⟩
  · rw [ADMM.isAdmmXMin_iff]
    intro y
    have hy := hxk y
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    have hquad : ∀ u : H₁,
        (1 / (2 * γ)) * ‖M u - w k + lam k + c‖ ^ 2 =
          ⟪γ⁻¹ • lam k, M u⟫_ℝ +
            (γ⁻¹ / 2) * ‖M u + (-ContinuousLinearMap.id ℝ H₂) (w k) - (-c)‖ ^ 2 +
            (⟪γ⁻¹ • lam k, -w k + c⟫_ℝ + (1 / (2 * γ)) * ‖lam k‖ ^ 2) := by
      intro u
      have h1 := scaled_penalty_eq_inner_add_sq hγ_ne (M u - w k + c) (lam k)
      have hinner : ⟪lam k, M u - w k + c⟫_ℝ = ⟪lam k, M u⟫_ℝ + ⟪lam k, -w k + c⟫_ℝ := by
        rw [show M u - w k + c = M u + (-w k + c) by abel, inner_add_right]
      rw [hinner] at h1
      rw [show M u - w k + lam k + c = (M u - w k + c) + lam k by abel,
        neg_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_left,
        show M u + -w k - -c = M u - w k + c by abel]
      linarith [show (1 / (2 * γ)) * ‖M u - w k + c‖ ^ 2 =
        (γ⁻¹ / 2) * ‖M u - w k + c‖ ^ 2 by ring]
    rw [hquad (x (k + 1)), hquad y] at hy
    linarith
  · rw [ADMM.isInexactZUpdate_zero_err, ADMM.isAdmmZMin_iff]
    refine ⟨fun z ↦ ?_, rfl⟩
    have hz := hwk z
    have hquad : ∀ u : H₂,
        (((1 / (2 * γ)) * ‖M (x (k + 1)) - u + lam k + c‖ ^ 2 : ℝ) : EReal) =
          ((⟪γ⁻¹ • lam k, (-ContinuousLinearMap.id ℝ H₂) u⟫_ℝ +
            (γ⁻¹ / 2) * ‖M (x (k + 1)) +
              (-ContinuousLinearMap.id ℝ H₂) u - (-c)‖ ^ 2 : ℝ) : EReal) +
          (((⟪γ⁻¹ • lam k, M (x (k + 1)) + c⟫_ℝ +
            (1 / (2 * γ)) * ‖lam k‖ ^ 2 : ℝ) : EReal)) := by
      intro u
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      have h1 := scaled_penalty_eq_inner_add_sq hγ_ne (M (x (k + 1)) - u + c) (lam k)
      have hinner : ⟪lam k, M (x (k + 1)) - u + c⟫_ℝ =
          ⟪lam k, -u⟫_ℝ + ⟪lam k, M (x (k + 1)) + c⟫_ℝ := by
        rw [show M (x (k + 1)) - u + c = -u + (M (x (k + 1)) + c) by abel, inner_add_right]
      rw [hinner] at h1
      rw [show M (x (k + 1)) - u + lam k + c = (M (x (k + 1)) - u + c) + lam k by abel,
        neg_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_left,
        show M (x (k + 1)) + -u - -c = M (x (k + 1)) - u + c by abel]
      linarith [show (1 / (2 * γ)) * ‖M (x (k + 1)) - u + c‖ ^ 2 =
        (γ⁻¹ / 2) * ‖M (x (k + 1)) - u + c‖ ^ 2 by ring]
    rw [hquad (w (k + 1)), hquad z] at hz
    set shift : ℝ := ⟪γ⁻¹ • lam k, M (x (k + 1)) + c⟫_ℝ + (1 / (2 * γ)) * ‖lam k‖ ^ 2
    have hadd := add_le_add hz (le_refl ((-shift : ℝ) : EReal))
    have hcancel : ∀ a : EReal, a + (shift : EReal) + ((-shift : ℝ) : EReal) = a := by
      intro a
      induction a using EReal.rec with
      | bot | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rwa [← add_assoc, ← add_assoc, hcancel, hcancel] at hadd
  · dsimp only
    rw [ADMM.admmDualUpdate_def, hlamk, neg_apply, ContinuousLinearMap.id_apply,
      show lam k + M (x (k + 1)) - w (k + 1) + c =
        lam k + (M (x (k + 1)) + -w (k + 1) - -c) by abel, smul_add]

/-- Scaled ADMM Lyapunov energy
$V_{(w^\star, \lambda^\star)}(w, \lambda) =
\gamma^{-1}\|\lambda - \lambda^\star\|^2 + \gamma^{-1}\|w - w^\star\|^2$. -/
noncomputable def scaledAdmmLyapunov (γ : ℝ) (wStar lamStar w lam : H₂) : ℝ :=
  γ⁻¹ * ‖lam - lamStar‖ ^ 2 + γ⁻¹ * ‖w - wStar‖ ^ 2

omit [InnerProductSpace ℝ H₂] in
/-- Definitional unfolding of `scaledAdmmLyapunov`. -/
theorem scaledAdmmLyapunov_def (γ : ℝ) (wStar lamStar w lam : H₂) :
    scaledAdmmLyapunov γ wStar lamStar w lam =
      γ⁻¹ * ‖lam - lamStar‖ ^ 2 + γ⁻¹ * ‖w - wStar‖ ^ 2 :=
  by rfl

omit [InnerProductSpace ℝ H₂] in
/-- Nonnegativity of `scaledAdmmLyapunov` when `0 ≤ γ`. -/
theorem scaledAdmmLyapunov_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (wStar lamStar w lam : H₂) :
    0 ≤ scaledAdmmLyapunov γ wStar lamStar w lam := by
  rw [scaledAdmmLyapunov_def]
  positivity

end AdmmConvergence

/-! ### Abstract Douglas–Rachford / Firmly-Nonexpansive Splitting Convergence -/

section DouglasRachford

private lemma norm_le_of_sq_le_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : H} (h : ‖b‖ ^ 2 ≤ ⟪a, b⟫_ℝ) : ‖b‖ ≤ ‖a‖ := by
  have h1 : ‖b‖ ^ 2 ≤ ‖a‖ * ‖b‖ := h.trans (real_inner_le_norm a b)
  by_cases hb : ‖b‖ = 0
  · rw [hb]; exact norm_nonneg a
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    nlinarith

private lemma douglasRachford_fejer_step {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u w lam : ℕ → H₂}
    (hlam : ∀ k : ℕ, lam (k + 1) = lam k + u (k + 1) - w (k + 1))
    {w0 lam0 : H₂}
    (hu0 : ∀ k : ℕ,
      ‖u (k + 1) - w0‖ ^ 2 ≤
        ⟪(w k - lam k) - (w0 - lam0), u (k + 1) - w0⟫_ℝ)
    (hw0 : ∀ k : ℕ,
      ‖w (k + 1) - w0‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (w0 + lam0), w (k + 1) - w0⟫_ℝ)
    (k : ℕ) :
    ‖(u (k + 2) + lam (k + 1)) - (w0 + lam0)‖ ^ 2 +
      ‖(u (k + 2) + lam (k + 1)) - (u (k + 1) + lam k)‖ ^ 2 ≤
    ‖(u (k + 1) + lam k) - (w0 + lam0)‖ ^ 2 := by
  set p0 : H₂ := w0 + lam0
  set z0 : H₂ := w0 - lam0
  set pk : H₂ := u (k + 1) + lam k
  set pk1 : H₂ := u (k + 2) + lam (k + 1)
  have hpk_eq : pk = w (k + 1) + lam (k + 1) := by
    dsimp only [pk]
    rw [hlam k]
    abel
  have hz_eq : (w (k + 1) - lam (k + 1)) - z0 = (2 : ℝ) • (w (k + 1) - w0) - (pk - p0) := by
    rw [hpk_eq, two_smul]
    dsimp only [p0, z0]
    abel
  have hstep1 : ‖(w (k + 1) - lam (k + 1)) - z0‖ ^ 2 ≤ ‖pk - p0‖ ^ 2 := by
    rw [hz_eq, norm_sub_sq_real, norm_smul, Real.norm_ofNat, mul_pow,
      real_inner_smul_left, real_inner_comm]
    have hw := hw0 k
    nlinarith
  have hp_eq : (2 : ℝ) • (pk1 - p0) - (pk - p0) =
      (2 : ℝ) • (u (k + 2) - w0) - ((w (k + 1) - lam (k + 1)) - z0) := by
    rw [hpk_eq, two_smul, two_smul]
    dsimp only [pk1, p0, z0]
    abel
  have hstep2 : ‖(2 : ℝ) • (pk1 - p0) - (pk - p0)‖ ^ 2 ≤
      ‖(w (k + 1) - lam (k + 1)) - z0‖ ^ 2 := by
    rw [hp_eq, norm_sub_sq_real, norm_smul, Real.norm_ofNat, mul_pow,
      real_inner_smul_left, real_inner_comm]
    have hu := hu0 (k + 1)
    nlinarith
  have hpol : ‖(2 : ℝ) • (pk1 - p0) - (pk - p0)‖ ^ 2 =
      2 * ‖pk1 - p0‖ ^ 2 + 2 * ‖pk1 - pk‖ ^ 2 - ‖pk - p0‖ ^ 2 := by
    have hdiff : pk1 - pk = (pk1 - p0) - (pk - p0) := by abel
    rw [hdiff, norm_sub_sq_real ((2 : ℝ) • (pk1 - p0)) (pk - p0),
      norm_sub_sq_real (pk1 - p0) (pk - p0), norm_smul, Real.norm_ofNat, mul_pow,
      real_inner_smul_left]
    ring
  linarith

private lemma douglasRachford_p_diff_tendsto_zero {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u w lam : ℕ → H₂}
    (hlam : ∀ k : ℕ, lam (k + 1) = lam k + u (k + 1) - w (k + 1))
    {wStar lamStar : H₂}
    (hu_star : ∀ k : ℕ,
      ‖u (k + 1) - wStar‖ ^ 2 ≤
        ⟪(w k - lam k) - (wStar - lamStar), u (k + 1) - wStar⟫_ℝ)
    (hw_star : ∀ k : ℕ,
      ‖w (k + 1) - wStar‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (wStar + lamStar), w (k + 1) - wStar⟫_ℝ) :
    Tendsto (fun k : ℕ ↦ ‖(u (k + 2) + lam (k + 1)) - (u (k + 1) + lam k)‖) atTop (𝓝 0) := by
  set p : ℕ → H₂ := fun k ↦ u (k + 1) + lam k
  set pStar : H₂ := wStar + lamStar
  have hstep : ∀ k : ℕ, ‖p (k + 1) - pStar‖ ^ 2 + ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p k - pStar‖ ^ 2 :=
    fun k ↦ douglasRachford_fejer_step hlam hu_star hw_star k
  have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p 0 - pStar‖ ^ 2 := by
    intro K
    have htel : ∑ k ∈ Finset.range K, ‖p (k + 1) - p k‖ ^ 2 ≤
        ‖p 0 - pStar‖ ^ 2 - ‖p K - pStar‖ ^ 2 := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep K]
    linarith [sq_nonneg ‖p K - pStar‖]
  have hsq : Tendsto (fun k : ℕ ↦ ‖p (k + 1) - p k‖ ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), p]

/-- Vanishing of splitting residuals for any pair of firmly-nonexpansive updates admitting a fixed
pair `(wStar, lamStar)` on a real inner product space (without requiring `ProperSpace`). -/
theorem douglasRachford_residuals_tendsto_zero {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u w lam : ℕ → H₂}
    (hlam : ∀ k : ℕ, lam (k + 1) = lam k + u (k + 1) - w (k + 1))
    (hw_fne : ∀ j k : ℕ,
      ‖w (k + 1) - w (j + 1)‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (u (j + 1) + lam j), w (k + 1) - w (j + 1)⟫_ℝ)
    {wStar lamStar : H₂}
    (hu_star : ∀ k : ℕ,
      ‖u (k + 1) - wStar‖ ^ 2 ≤
        ⟪(w k - lam k) - (wStar - lamStar), u (k + 1) - wStar⟫_ℝ)
    (hw_star : ∀ k : ℕ,
      ‖w (k + 1) - wStar‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (wStar + lamStar), w (k + 1) - wStar⟫_ℝ) :
    Tendsto (fun k ↦ ‖u (k + 1) - w (k + 1)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖lam (k + 1) - lam k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) := by
  set p : ℕ → H₂ := fun k ↦ u (k + 1) + lam k
  have hp_zero : Tendsto (fun k : ℕ ↦ ‖p (k + 1) - p k‖) atTop (𝓝 0) :=
    douglasRachford_p_diff_tendsto_zero hlam hu_star hw_star
  have hw_succ : Tendsto (fun k : ℕ ↦ ‖w (k + 2) - w (k + 1)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_le_of_sq_le_inner (hw_fne k (k + 1))) hp_zero
  have hw_zero : Tendsto (fun k : ℕ ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hw_succ
  have hlam_succ : Tendsto (fun k : ℕ ↦ ‖lam (k + 2) - lam (k + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hp_zero.add hw_succ)
    have hdiff : lam (k + 2) - lam (k + 1) = (p (k + 1) - p k) - (w (k + 2) - w (k + 1)) := by
      dsimp only [p]
      rw [hlam (k + 1), hlam k]
      abel
    rw [hdiff]
    exact norm_sub_le _ _
  have hlam_zero : Tendsto (fun k : ℕ ↦ ‖lam (k + 1) - lam k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hlam_succ
  have huw_zero : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - w (k + 1)‖) atTop (𝓝 0) := by
    refine hlam_zero.congr fun k ↦ ?_
    rw [hlam k]
    congr 1
    abel
  exact ⟨huw_zero, hlam_zero, hw_zero⟩

/-- Abstract Douglas–Rachford / firmly-nonexpansive splitting convergence theorem: on a proper
real Hilbert space `H₂`, if `lam (k + 1) = lam k + u (k + 1) - w (k + 1)` and both `u` and `w`
satisfy firm nonexpansiveness against each other and against a fixed pair `(wStar, lamStar)`, then
`w`, `lam`, and `k ↦ u (k + 1)` converge to a limit pair `(wHat, lamHat)` that also satisfies both
firm-nonexpansiveness inequalities. -/
theorem douglasRachford_pair_converges {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {u w lam : ℕ → H₂}
    (hlam : ∀ k : ℕ, lam (k + 1) = lam k + u (k + 1) - w (k + 1))
    (hu_fne : ∀ j k : ℕ,
      ‖u (k + 1) - u (j + 1)‖ ^ 2 ≤
        ⟪(w k - lam k) - (w j - lam j), u (k + 1) - u (j + 1)⟫_ℝ)
    (hw_fne : ∀ j k : ℕ,
      ‖w (k + 1) - w (j + 1)‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (u (j + 1) + lam j), w (k + 1) - w (j + 1)⟫_ℝ)
    {wStar lamStar : H₂}
    (hu_star : ∀ k : ℕ,
      ‖u (k + 1) - wStar‖ ^ 2 ≤
        ⟪(w k - lam k) - (wStar - lamStar), u (k + 1) - wStar⟫_ℝ)
    (hw_star : ∀ k : ℕ,
      ‖w (k + 1) - wStar‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (wStar + lamStar), w (k + 1) - wStar⟫_ℝ) :
    ∃ (wHat lamHat : H₂),
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 wHat) ∧
      (∀ k : ℕ, ‖u (k + 1) - wHat‖ ^ 2 ≤
        ⟪(w k - lam k) - (wHat - lamHat), u (k + 1) - wHat⟫_ℝ) ∧
      (∀ k : ℕ, ‖w (k + 1) - wHat‖ ^ 2 ≤
        ⟪(u (k + 1) + lam k) - (wHat + lamHat), w (k + 1) - wHat⟫_ℝ) := by
  set p : ℕ → H₂ := fun k ↦ u (k + 1) + lam k
  set pStar : H₂ := wStar + lamStar
  have hp_eq : ∀ k : ℕ, p k = w (k + 1) + lam (k + 1) := fun k ↦ by
    dsimp only [p]; rw [hlam k]; abel
  obtain ⟨huw_zero, hlam_zero, hw_zero⟩ :=
    douglasRachford_residuals_tendsto_zero hlam hw_fne hu_star hw_star
  have hp_anti : Antitone (fun k ↦ ‖p k - pStar‖ ^ 2) := antitone_nat_of_succ_le fun k ↦ by
    linarith [douglasRachford_fejer_step hlam hu_star hw_star k, sq_nonneg ‖p (k + 1) - p k‖]
  have hp_bdd : ∀ k : ℕ, ‖p k - pStar‖ ≤ ‖p 0 - pStar‖ := fun k ↦ by
    have hsq : ‖p k - pStar‖ ^ 2 ≤ ‖p 0 - pStar‖ ^ 2 := hp_anti (Nat.zero_le k)
    nlinarith [norm_nonneg (p k - pStar), norm_nonneg (p 0 - pStar)]
  have hw_bdd : ∀ k : ℕ, dist (w (k + 1)) wStar ≤ ‖p 0 - pStar‖ := fun k ↦ by
    rw [dist_eq_norm]
    exact (norm_le_of_sq_le_inner (hw_star k)).trans (hp_bdd k)
  have hlam_bdd : ∀ k : ℕ, dist (lam (k + 1)) lamStar ≤ 2 * ‖p 0 - pStar‖ := fun k ↦ by
    rw [dist_eq_norm]
    have hsub : lam (k + 1) - lamStar = (p k - pStar) - (w (k + 1) - wStar) := by
      rw [hp_eq k]; dsimp only [pStar]; abel
    rw [hsub]
    calc ‖(p k - pStar) - (w (k + 1) - wStar)‖
        ≤ ‖p k - pStar‖ + ‖w (k + 1) - wStar‖ := norm_sub_le _ _
      _ ≤ ‖p 0 - pStar‖ + ‖p 0 - pStar‖ := by
          linarith [hp_bdd k, norm_le_of_sq_le_inner (hw_star k)]
      _ = 2 * ‖p 0 - pStar‖ := by ring
  have hcomp : IsCompact (Metric.closedBall wStar ‖p 0 - pStar‖ ×ˢ
      Metric.closedBall lamStar (2 * ‖p 0 - pStar‖)) :=
    (isCompact_closedBall wStar _).prod (isCompact_closedBall lamStar _)
  obtain ⟨⟨wHat, lamHat⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun k ↦ (w (k + 1), lam (k + 1))) fun k ↦ ⟨hw_bdd k, hlam_bdd k⟩
  have hw_succ_sub : Tendsto (fun j ↦ w (φ j + 1)) atTop (𝓝 wHat) :=
    (continuous_fst.tendsto (wHat, lamHat)).comp hφ_lim
  have hlam_succ_sub : Tendsto (fun j ↦ lam (φ j + 1)) atTop (𝓝 lamHat) :=
    (continuous_snd.tendsto (wHat, lamHat)).comp hφ_lim
  have hw_sub : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 wHat) := by
    have hd : Tendsto (fun j ↦ w (φ j + 1) - w (φ j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hw_zero.comp hφ_mono.tendsto_atTop)
    simpa using hw_succ_sub.sub hd
  have hlam_sub : Tendsto (fun j ↦ lam (φ j)) atTop (𝓝 lamHat) := by
    have hd : Tendsto (fun j ↦ lam (φ j + 1) - lam (φ j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hlam_zero.comp hφ_mono.tendsto_atTop)
    simpa using hlam_succ_sub.sub hd
  have hu_succ_sub : Tendsto (fun j ↦ u (φ j + 1)) atTop (𝓝 wHat) := by
    have hd : Tendsto (fun j ↦ u (φ j + 1) - w (φ j + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (huw_zero.comp hφ_mono.tendsto_atTop)
    simpa using hd.add hw_succ_sub
  have hp_sub : Tendsto (fun j ↦ p (φ j)) atTop (𝓝 (wHat + lamHat)) :=
    (hw_succ_sub.add hlam_succ_sub).congr fun j ↦ (hp_eq (φ j)).symm
  have hu_hat : ∀ k : ℕ,
      ‖u (k + 1) - wHat‖ ^ 2 ≤ ⟪(w k - lam k) - (wHat - lamHat), u (k + 1) - wHat⟫_ℝ := fun k ↦
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hu_succ_sub).norm.pow 2)
      ((tendsto_const_nhds.sub (hw_sub.sub hlam_sub)).inner (tendsto_const_nhds.sub hu_succ_sub))
      (Filter.Eventually.of_forall fun j ↦ hu_fne (φ j) k)
  have hw_hat : ∀ k : ℕ,
      ‖w (k + 1) - wHat‖ ^ 2 ≤ ⟪p k - (wHat + lamHat), w (k + 1) - wHat⟫_ℝ := fun k ↦
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hw_succ_sub).norm.pow 2)
      ((tendsto_const_nhds.sub hp_sub).inner (tendsto_const_nhds.sub hw_succ_sub))
      (Filter.Eventually.of_forall fun j ↦ hw_fne (φ j) k)
  have hp_hat_anti : Antitone (fun k ↦ ‖p k - (wHat + lamHat)‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      linarith [douglasRachford_fejer_step hlam hu_hat hw_hat k, sq_nonneg ‖p (k + 1) - p k‖]
  have hp_hat_sub : Tendsto (fun j ↦ ‖p (φ j) - (wHat + lamHat)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hp_sub.sub (tendsto_const_nhds (x := wHat + lamHat))).norm.pow 2
  have hp_hat_sq_zero : Tendsto (fun k ↦ ‖p k - (wHat + lamHat)‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hp_hat_sub ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hp_hat_sub ε hε
    refine ⟨φ J, fun k hk ↦ ?_⟩
    have hle := hp_hat_anti hk
    have hJ' := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hJ' ⊢
    linarith
  have hp_lim : Tendsto p atTop (𝓝 (wHat + lamHat)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hp_hat_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hw_succ_lim : Tendsto (fun k ↦ w (k + 1)) atTop (𝓝 wHat) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_le_of_sq_le_inner (hw_hat k))
      (tendsto_iff_norm_sub_tendsto_zero.mp hp_lim)
  have hw_lim : Tendsto w atTop (𝓝 wHat) := (tendsto_add_atTop_iff_nat 1).mp hw_succ_lim
  have hlam_succ_lim : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lamHat) := by
    have h := hp_lim.sub hw_succ_lim
    rw [add_sub_cancel_left] at h
    exact h.congr fun k ↦ by rw [hp_eq k]; abel
  have hlam_lim : Tendsto lam atTop (𝓝 lamHat) := (tendsto_add_atTop_iff_nat 1).mp hlam_succ_lim
  have hu_succ_lim : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 wHat) := by
    have hd : Tendsto (fun k ↦ u (k + 1) - w (k + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr huw_zero
    simpa using hd.add hw_succ_lim
  exact ⟨wHat, lamHat, hw_lim, hlam_lim, hu_succ_lim, hu_hat, hw_hat⟩

end DouglasRachford

/-! ### Algorithm 2: General Plug-and-Play ADMM -/

section PnPAdmm

variable {H₁ H₂ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Trajectory predicate for Algorithm 2 (Plug-and-Play ADMM, `PoissPnP.tex`, lines 209–222),
replacing the `w`-subproblem minimization by an operator `D : H₂ → H₂`:
1. `x (k + 1)` minimizes `u ↦ ψ u + (1 / (2 * γ)) * ‖M u - w k + lam k + c‖ ^ 2`;
2. `w (k + 1) = D (M (x (k + 1)) + lam k + c)`;
3. `lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1) + c`. -/
@[expose] def IsPnPAdmmTraj (ψ : H₁ → EReal) (M : H₁ → H₂) (c : H₂) (γ : ℝ)
    (D : H₂ → H₂) (x : ℕ → H₁) (w lam : ℕ → H₂) : Prop :=
  ∀ k : ℕ,
    (∀ u : H₁,
      ψ (x (k + 1)) + (((1 / (2 * γ)) * ‖M (x (k + 1)) - w k + lam k + c‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u - w k + lam k + c‖ ^ 2 : ℝ) : EReal)) ∧
    w (k + 1) = D (M (x (k + 1)) + lam k + c) ∧
    lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1) + c

omit [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] in
/-- Equivalence between Algorithm 2 (`IsPnPAdmmTraj`) and Algorithm 1 (`IsAdmmTraj`) whenever
`D = VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * φ z) (Real.toNNReal γ)` for a proper,
convex-epigraph, lower semicontinuous regularizer (`0 < γ`). -/
theorem isPnPAdmmTraj_iff_isAdmmTraj_of_prox [CompleteSpace H₂] {ψ : H₁ → EReal}
    {β : ℝ} {φ : H₂ → EReal}
    (hprop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * φ z))
    (hconv : Convex ℝ {q : H₂ × ℝ | (β : EReal) * φ q.1 ≤ (q.2 : EReal)})
    (hlsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    (M : H₁ → H₂) (c : H₂) {γ : ℝ} (hγ : 0 < γ)
    (x : ℕ → H₁) (w lam : ℕ → H₂) :
    IsPnPAdmmTraj ψ M c γ
        (VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * φ z) (Real.toNNReal γ))
        x w lam ↔
      IsAdmmTraj ψ β φ M c γ x w lam := by
  refine forall_congr' fun k ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have h1 : ∀ z : H₂,
      M (x (k + 1)) - z + lam k + c = (M (x (k + 1)) + lam k + c) - z := fun z ↦ by abel
  simp only [h1]
  exact (isAdmmWStep_iff_eq_proximalOp hprop hconv hlsc hγ
    (M (x (k + 1)) + lam k + c) (w (k + 1))).symm

end PnPAdmm

end Papers.arxiv_2507_19378
