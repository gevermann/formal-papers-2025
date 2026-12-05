module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Bauer, Alice Le Brigant, Cy Maor, "A Riemannian viewpoint on the Amari-Cencov
alpha-connections and Proudman-Johnson equations", arXiv:2508.00371 (v1),
https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_00371.ProudmanJohnsonDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The Proudman–Johnson Equations and the Non-Invariant $\dot H^1$-Metric (`arXiv:2508.00371v1`)

Complete formalization of Section 3.2 (`The Proudman--Johnson equations and the non-invariant
\dot H^1-metric on Diff(ℝ)`, lines 541–616) of Martin Bauer, Alice Le Brigant, and Cy Maor, *A
Riemannian viewpoint on the Amari-Čencov $\alpha$-connections and Proudman-Johnson equations*
(`arXiv:2508.00371v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00371.alphaDotH1Metric`: the $\alpha\dot H^1$ Riemannian metric on
  $\widetilde{\mathrm{Diff}}(\mathbb{R})$, pullback identity (`alphaDotH1Metric_eq_pullback`)
  via `shiftedAlphaFisherRao` and `thetaPullback`, chain-rule form
  (`alphaDotH1Metric_eq_integral_comp`), positive definiteness
  (`alphaDotH1Metric_self_eq_zero_iff`), and right-invariance
  (`alphaDotH1Metric_rightInvariant_iff`).
- `Papers.arxiv_2508_00371.exists_pushforward_pullback_alphaZero_ne`: counterexample for
  $\varphi \mapsto \varphi_* \mathrm{d}x$ (`thetaPushforward`) at $\alpha = 0$.
- `Papers.arxiv_2508_00371.exists_curve_hasDerivAt_shiftedAlphaFisherRao`,
  `Papers.arxiv_2508_00371.IsShiftedDensityAlphaGeodesic`,
  `Papers.arxiv_2508_00371.IsAlphaDotH1Geodesic`,
  `Papers.arxiv_2508_00371.isAlphaDotH1Geodesic_iff_pullback`, and
  `Papers.arxiv_2508_00371.isAlphaDotH1Geodesic_iff_criticalAction`: curve realization of the
  metric directional derivative on $\widetilde{\mathrm{Dens}}_+(\mathbb{R})$, pullback geodesic
  equivalence, and variational Euler–Lagrange principle for $G^{\alpha\dot H^1}$.
- `Papers.arxiv_2508_00371.IsGenProudmanJohnsonSol`,
  `Papers.arxiv_2508_00371.IsSmoothLagrangianFlow`, and
  `Papers.arxiv_2508_00371.isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol`: equivalence of the
  Euler–Arnold geodesic equation of $G^{\alpha\dot H^1}$ and the generalized Proudman–Johnson PDE.
- `Papers.arxiv_2508_00371.IsGlobalGPJFlow`,
  `Papers.arxiv_2508_00371.IsGloballyWellPosedGPJ`,
  `Papers.arxiv_2508_00371.existsUnique_isGlobalGPJFlow_one`,
  `Papers.arxiv_2508_00371.not_exists_forwardGPJFlow_of_ne_one`, and
  `Papers.arxiv_2508_00371.isGloballyWellPosedGPJ_iff_eq_one`: global well-posedness on
  $\mathfrak{g}$ iff $\alpha = 1$, with finite-time breakdown for $\alpha \neq 1$.

## Source correspondence (`alpha_v2.tex`, `arXiv:2508.00371v1`)

- Lines 571–580 (`\label{alpha-doth1}` and right-invariance iff $\alpha = 0$):
  `alphaDotH1Metric`, `alphaDotH1Metric_eq_integral_comp`, `alphaDotH1Metric_rightInvariant_iff`.
- Lines 585–608: `shiftedAlphaFisherRao`, `thetaPullback`,
  `alphaDotH1Metric_eq_pullback`.
- Lines 543–545 and 610–615 (Euler–Arnold formulation and global well-posedness iff $\alpha = 1$):
  `IsGenProudmanJohnsonSol`, `isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol`,
  `existsUnique_isGlobalGPJFlow_one`, `not_exists_forwardGPJFlow_of_ne_one`,
  `isGloballyWellPosedGPJ_iff_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### The $\alpha\dot H^1$ Metric and Right-Invariance -/

/-- The `α Ḣ¹` Riemannian metric
`G^{α Ḣ¹}_φ(u ∘ φ, v ∘ φ) = ∫ φ_x^{-α - 1} (u ∘ φ)_x (v ∘ φ)_x dx` on `Diff̃(ℝ)`. -/
def alphaDotH1Metric (α : ℝ) (φ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra) : ℝ :=
  ∫ x, (deriv φ x) ^ (-α - 1) * deriv (u ∘ φ) x * deriv (v ∘ φ) x

theorem alphaDotH1Metric_def (α : ℝ) (φ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ u v =
      ∫ x, (deriv φ x) ^ (-α - 1) * deriv (u ∘ φ) x * deriv (v ∘ φ) x := by rw [alphaDotH1Metric]

@[simp, grind =]
theorem alphaDotH1Metric_apply (α : ℝ) (φ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ u v =
      ∫ x, (deriv φ x) ^ (-α - 1) * deriv (u ∘ φ) x * deriv (v ∘ φ) x := by rw [alphaDotH1Metric]

/-- Pullback identity `G^{α Ḣ¹}_φ(u ∘ φ, v ∘ φ) = (Θ^* G^α)_φ(u ∘ φ, v ∘ φ)` for `Θ(φ) = φ_x`. -/
theorem alphaDotH1Metric_eq_pullback (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ u v =
      shiftedAlphaFisherRao α (thetaPullback φ) (dThetaPullback φ u) (dThetaPullback φ v) := by
  simp [alphaDotH1Metric_apply, shiftedAlphaFisherRao_apply]

/-- Integrability of the `α Ḣ¹` metric integrand on `Diff̃(ℝ)`. -/
theorem integrable_alphaDotH1Metric (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u v : ShiftedDiffLieAlgebra) :
    Integrable (fun x ↦ (deriv φ x) ^ (-α - 1) * deriv (u ∘ φ) x * deriv (v ∘ φ) x) volume := by
  simpa using
    integrable_shiftedAlphaFisherRao α (thetaPullback φ) (dThetaPullback φ u) (dThetaPullback φ v)

/-- Chain-rule form `G^{α Ḣ¹}_φ(u ∘ φ, v ∘ φ) = ∫ φ_x^{-α + 1} (u_x ∘ φ) (v_x ∘ φ) dx`. -/
theorem alphaDotH1Metric_eq_integral_comp (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ u v = ∫ x, (deriv φ x) ^ (-α + 1) * deriv u (φ x) * deriv v (φ x) := by
  rw [alphaDotH1Metric_apply]; congr 1; ext x
  rw [((u.differentiable (φ x)).hasDerivAt.comp x (φ.differentiable x).hasDerivAt).deriv,
    ((v.differentiable (φ x)).hasDerivAt.comp x (φ.differentiable x).hasDerivAt).deriv]
  have hp : (deriv φ x) ^ (-α - 1) * deriv φ x * deriv φ x = (deriv φ x) ^ (-α + 1) := by
    rw [← Real.rpow_add_one (φ.deriv_pos x).ne', ← Real.rpow_add_one (φ.deriv_pos x).ne']
    congr 1; ring
  calc (deriv φ x) ^ (-α - 1) * (deriv u (φ x) * deriv φ x) * (deriv v (φ x) * deriv φ x)
      = ((deriv φ x) ^ (-α - 1) * deriv φ x * deriv φ x) * deriv u (φ x) * deriv v (φ x) := by
        ring
    _ = (deriv φ x) ^ (-α + 1) * deriv u (φ x) * deriv v (φ x) := by rw [hp]

/-- At `α = 0`, `G^{0 Ḣ¹}_φ(u ∘ φ, v ∘ φ) = ∫ u_x(y) v_x(y) dy` is independent of `φ`. -/
theorem alphaDotH1Metric_zero_eq (φ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric 0 φ u v = ∫ y, deriv u y * deriv v y := by
  rw [alphaDotH1Metric_eq_integral_comp, show
    (fun x ↦ (deriv φ x) ^ (-(0 : ℝ) + 1) * deriv u (φ x) * deriv v (φ x)) =
      fun x ↦ (deriv u (φ x) * deriv v (φ x)) * deriv φ x from funext fun x ↦ by
        simp [Real.rpow_one]; ring]
  exact (φ.integrable_and_integral_comp_mul_deriv
    (u.memSobolevInftyOne_deriv.contDiff.continuous.mul
      v.memSobolevInftyOne_deriv.contDiff.continuous)
    (u.memSobolevInftyOne_deriv.mul v.memSobolevInftyOne_deriv).integrable).2

/-- Symmetry of `G^{α Ḣ¹}`. -/
theorem alphaDotH1Metric_comm (α : ℝ) (φ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ u v = alphaDotH1Metric α φ v u := by
  rw [alphaDotH1Metric_eq_pullback, alphaDotH1Metric_eq_pullback, shiftedAlphaFisherRao_comm]

/-- Left additivity of `G^{α Ḣ¹}`. -/
theorem alphaDotH1Metric_add_left (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u₁ u₂ v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ (u₁ + u₂) v = alphaDotH1Metric α φ u₁ v + alphaDotH1Metric α φ u₂ v := by
  have hd : dThetaPullback φ (u₁ + u₂) = dThetaPullback φ u₁ + dThetaPullback φ u₂ := by
    ext x; simp only [dThetaPullback_apply, ShiftedDensityTangentR.add_apply]
    exact deriv_add ((u₁.differentiable (φ x)).comp x (φ.differentiable x))
      ((u₂.differentiable (φ x)).comp x (φ.differentiable x))
  rw [alphaDotH1Metric_eq_pullback, hd, shiftedAlphaFisherRao_add_left,
    ← alphaDotH1Metric_eq_pullback, ← alphaDotH1Metric_eq_pullback]

/-- Left scalar linearity of `G^{α Ḣ¹}`. -/
theorem alphaDotH1Metric_smul_left (α c : ℝ) (φ : ShiftedDiffeomorphR)
    (u v : ShiftedDiffLieAlgebra) :
    alphaDotH1Metric α φ (c • u) v = c * alphaDotH1Metric α φ u v := by
  have hd : dThetaPullback φ (c • u) = c • dThetaPullback φ u := by
    ext x; simp only [dThetaPullback_apply, ShiftedDensityTangentR.smul_apply]
    exact deriv_const_mul c ((u.differentiable (φ x)).comp x (φ.differentiable x))
  rw [alphaDotH1Metric_eq_pullback, hd, shiftedAlphaFisherRao_smul_left,
    ← alphaDotH1Metric_eq_pullback]

/-- Nonnegativity of `G^{α Ḣ¹}_φ(u ∘ φ, u ∘ φ)`. -/
theorem alphaDotH1Metric_self_nonneg (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u : ShiftedDiffLieAlgebra) : 0 ≤ alphaDotH1Metric α φ u u := by
  rw [alphaDotH1Metric_eq_pullback]
  exact shiftedAlphaFisherRao_self_nonneg α (thetaPullback φ) (dThetaPullback φ u)

/-- Positive definiteness of `G^{α Ḣ¹}`: `G^{α Ḣ¹}_φ(u ∘ φ, u ∘ φ) = 0 ↔ u = 0`. -/
theorem alphaDotH1Metric_self_eq_zero_iff (α : ℝ) (φ : ShiftedDiffeomorphR)
    (u : ShiftedDiffLieAlgebra) : alphaDotH1Metric α φ u u = 0 ↔ u = 0 := by
  rw [alphaDotH1Metric_eq_pullback, shiftedAlphaFisherRao_self_eq_zero_iff]
  constructor
  · intro h0; apply ShiftedDiffLieAlgebra.eq_of_deriv_eq; ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : dThetaPullback φ u x = 0 := congrArg (fun r : ShiftedDensityTangentR ↦ r x) h0
    rw [dThetaPullback_apply,
      ((u.differentiable (φ x)).hasDerivAt.comp x (φ.differentiable x).hasDerivAt).deriv] at hx
    rcases mul_eq_zero.mp hx with hdu | hdφ
    · rw [show ((0 : ShiftedDiffLieAlgebra) : ℝ → ℝ) = 0 from
        funext ShiftedDiffLieAlgebra.zero_apply, deriv_zero, hdu]; rfl
    · exact absurd hdφ (φ.deriv_pos x).ne'
  · rintro rfl; ext x
    rw [dThetaPullback_apply, ShiftedDensityTangentR.zero_apply,
      show (((0 : ShiftedDiffLieAlgebra) : ℝ → ℝ) ∘ φ) = 0 from
        funext fun z ↦ ShiftedDiffLieAlgebra.zero_apply (φ z), deriv_zero]
    rfl

/-- Right-invariance: `G^{α Ḣ¹}` is right-invariant on `Diff̃(ℝ)` iff `α = 0`. -/
theorem alphaDotH1Metric_rightInvariant_iff (α : ℝ) :
    (∀ (φ ψ : ShiftedDiffeomorphR) (u v : ShiftedDiffLieAlgebra),
      alphaDotH1Metric α (φ * ψ) u v = alphaDotH1Metric α φ u v) ↔ α = 0 := by
  constructor
  · intro hinv; by_contra hα
    let h_gauss : ShiftedDensityR := ⟨fun x ↦ 1 + Real.exp (-x ^ 2),
      by simpa using memSobolevInftyOne_gaussian, fun _ ↦ by positivity⟩
    let ψ : ShiftedDiffeomorphR := thetaPullback.symm h_gauss
    have hψ_gt_one : ∀ x, 1 < deriv ψ x := fun x ↦ by
      have h1 := congrArg (fun d : ShiftedDensityR ↦ d x) (thetaPullback.apply_symm_apply h_gauss)
      rw [thetaPullback_apply] at h1; rw [h1]; linarith [Real.exp_pos (-x ^ 2)]
    let u := gaussianVelocity
    have heq := hinv 1 ψ u u; rw [one_mul] at heq
    have hdu_sq_int : Integrable (fun y ↦ (deriv u y) ^ 2) volume := by
      simpa only [pow_two] using
        (u.memSobolevInftyOne_deriv.mul u.memSobolevInftyOne_deriv).integrable
    have h1 : alphaDotH1Metric α 1 u u = ∫ x, (deriv u (ψ x)) ^ 2 * deriv ψ x := by
      rw [alphaDotH1Metric_eq_integral_comp, show
        (∫ x, (deriv (1 : ShiftedDiffeomorphR) x) ^ (-α + 1) *
          deriv u ((1 : ShiftedDiffeomorphR) x) * deriv u ((1 : ShiftedDiffeomorphR) x)) =
          ∫ y, (deriv u y) ^ 2 by congr 1; ext y; simp [Real.one_rpow]; ring]
      exact (ψ.integrable_and_integral_comp_mul_deriv (g := fun y ↦ (deriv u y) ^ 2)
        (u.memSobolevInftyOne_deriv.contDiff.continuous.pow 2) hdu_sq_int).2.symm
    rw [alphaDotH1Metric_eq_integral_comp α ψ u u, h1] at heq
    have hint_rhs : Integrable (fun x ↦ (deriv u (ψ x)) ^ 2 * deriv ψ x) volume :=
      (ψ.integrable_and_integral_comp_mul_deriv (g := fun y ↦ (deriv u y) ^ 2)
        (u.memSobolevInftyOne_deriv.contDiff.continuous.pow 2) hdu_sq_int).1
    have hint_lhs : Integrable
        (fun x ↦ (deriv ψ x) ^ (-α + 1) * deriv u (ψ x) * deriv u (ψ x)) volume := by
      simpa only [thetaPullback_apply, show -(α - 2) - 1 = -α + 1 by ring] using
        integrable_shiftedAlphaFisherRao (α - 2) (thetaPullback ψ)
          ⟨fun x ↦ deriv u (ψ x), u.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR ψ⟩
          ⟨fun x ↦ deriv u (ψ x), u.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR ψ⟩
    obtain ⟨x₁, hx₁⟩ := ψ.surjective 1
    have hpos_x1 : 0 < (deriv u (ψ x₁)) ^ 2 * deriv ψ x₁ := by
      rw [hx₁]; exact mul_pos (sq_pos_of_ne_zero (by
        rw [deriv_gaussianVelocity 1]; linarith [Real.exp_pos (-(1 : ℝ) ^ 2)])) (ψ.deriv_pos x₁)
    let sgn : ℝ := if α < 0 then 1 else -1
    let F : ℝ → ℝ := fun x ↦ sgn * ((deriv ψ x) ^ (-α) - 1) * ((deriv u (ψ x)) ^ 2 * deriv ψ x)
    have hF_eq : F = fun x ↦ sgn * ((deriv ψ x) ^ (-α + 1) * deriv u (ψ x) * deriv u (ψ x) -
        (deriv u (ψ x)) ^ 2 * deriv ψ x) := funext fun x ↦ by
      dsimp [F]
      rw [show -α + 1 = -α + (1 : ℝ) by ring, Real.rpow_add (ψ.deriv_pos x), Real.rpow_one]; ring
    have hsub : ∫ x, F x = 0 := by
      rw [hF_eq, integral_const_mul, integral_sub hint_lhs hint_rhs, sub_eq_zero.mpr heq,
        mul_zero]
    have hsgn_pos : ∀ x, 0 < sgn * ((deriv ψ x) ^ (-α) - 1) := fun x ↦ by
      by_cases hlt : α < 0
      · simp only [sgn, hlt, ↓reduceIte, one_mul, sub_pos]
        exact Real.one_lt_rpow (hψ_gt_one x) (by linarith)
      · simp only [sgn, hlt, ↓reduceIte]
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (hψ_gt_one x)
          (by linarith [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hα)] : -α < 0)]
    have hF_cont : Continuous F :=
      (continuous_const.mul (((contDiff_infty_iff_deriv.mp ψ.contDiff).2.rpow_const_of_ne fun x ↦
          (ψ.deriv_pos x).ne').continuous.sub continuous_const)).mul
        (((u.memSobolevInftyOne_deriv.contDiff.continuous.comp ψ.contDiff.continuous).pow 2).mul
          (contDiff_infty_iff_deriv.mp ψ.contDiff).2.continuous)
    have hF_int : Integrable F volume := hF_eq ▸ (hint_lhs.sub hint_rhs).const_mul sgn
    have hF_zero := Continuous.ae_eq_iff_eq volume hF_cont continuous_const |>.mp
      ((integral_eq_zero_iff_of_nonneg
        (fun x ↦ mul_nonneg (hsgn_pos x).le (mul_nonneg (sq_nonneg _) (ψ.deriv_pos x).le))
        hF_int).mp hsub)
    linarith [mul_pos (hsgn_pos x₁) hpos_x1, show F x₁ = 0 from congrFun hF_zero x₁]
  · rintro rfl φ ψ u v; rw [alphaDotH1Metric_zero_eq, alphaDotH1Metric_zero_eq]

/-! ### Pushforward Density Counterexample for $\varphi \mapsto \varphi_* \lambda$ -/

/-- Counterexample for `φ ↦ φ_* λ`: even at `α = 0` (the classical Fisher–Rao metric), there exist
`φ ∈ Diff̃(ℝ)` and `u ∈ 𝔤` with `(Θ_push^* G^0)_φ(u ∘ φ, u ∘ φ) ≠ G^{0 Ḣ¹}_φ(u ∘ φ, u ∘ φ)`. -/
theorem exists_pushforward_pullback_alphaZero_ne :
    ∃ (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra),
      shiftedAlphaFisherRao 0 (thetaPushforward φ)
          (dThetaPushforward φ u) (dThetaPushforward φ u) ≠ alphaDotH1Metric 0 φ u u := by
  let h₀ : ShiftedDensityR := ⟨fun y ↦ 1 + Real.exp (-y ^ 2),
    by simpa using memSobolevInftyOne_gaussian, fun _ ↦ by positivity⟩
  let φ : ShiftedDiffeomorphR := (thetaPullback.symm h₀)⁻¹
  have hpush : thetaPushforward φ = h₀ := by
    rw [thetaPushforward_def, inv_inv, thetaPullback.apply_symm_apply]
  let u := gaussianVelocity
  refine ⟨φ, u, ?_⟩
  rw [hpush, alphaDotH1Metric_zero_eq, shiftedAlphaFisherRao_apply]
  have hd_prod : ∀ y, dThetaPushforward φ u y = -deriv u y * (1 + 2 * Real.exp (-y ^ 2)) :=
    fun y ↦ by
      rw [dThetaPushforward_apply, hpush, show (fun z ↦ u z * h₀ z) =
          fun z ↦ Real.exp (-z ^ 2) + Real.exp (-2 * z ^ 2) from funext fun z ↦ by
        rw [show u z = Real.exp (-z ^ 2) from gaussianVelocity_apply z,
          show h₀ z = 1 + Real.exp (-z ^ 2) from rfl, mul_add, mul_one, ← Real.exp_add]
        congr 2; ring]
      have hd1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) (-2 * y * Real.exp (-y ^ 2)) y := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (((hasDerivAt_pow 2 y).fun_neg).exp)
      have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-2 * z ^ 2))
          ((-4 * y) * Real.exp (-2 * y ^ 2)) y := by
        convert ((hasDerivAt_pow 2 y).const_mul (-2 : ℝ)).exp using 1; norm_num; ring
      rw [(hd1.fun_add hd2).deriv, deriv_gaussianVelocity y,
        show Real.exp (-2 * y ^ 2) = Real.exp (-y ^ 2) * Real.exp (-y ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
  let L : ℝ → ℝ := fun y ↦ (h₀ y) ^ (-(0 : ℝ) - 1) * dThetaPushforward φ u y *
    dThetaPushforward φ u y
  let R : ℝ → ℝ := fun y ↦ deriv u y * deriv u y
  have hL_int : Integrable L volume := by
    simpa [L, hpush] using integrable_shiftedAlphaFisherRao 0 (thetaPushforward φ)
      (dThetaPushforward φ u) (dThetaPushforward φ u)
  have hR_int : Integrable R volume :=
    (u.memSobolevInftyOne_deriv.mul u.memSobolevInftyOne_deriv).integrable
  intro heq
  have hsub : ∫ y, (L y - R y) = 0 :=
    (integral_sub hL_int hR_int).trans (sub_eq_zero.mpr heq)
  have hdiff_pt : ∀ y, L y - R y = (deriv u y) ^ 2 *
      ((3 * Real.exp (-y ^ 2) + 4 * (Real.exp (-y ^ 2)) ^ 2) / (1 + Real.exp (-y ^ 2))) :=
    fun y ↦ by
      dsimp [L, R]
      rw [show (h₀ y) ^ (-(0 : ℝ) - 1) = (1 + Real.exp (-y ^ 2))⁻¹ by
        change (1 + Real.exp (-y ^ 2)) ^ (-(0 : ℝ) - 1) = _
        rw [show -(0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one], hd_prod y]
      field_simp [(by positivity : 1 + Real.exp (-y ^ 2) ≠ 0)]; ring
  have hcont : Continuous (fun y ↦ L y - R y) := by
    rw [funext hdiff_pt]
    exact (u.memSobolevInftyOne_deriv.contDiff.continuous.pow 2).mul
      (((continuous_const.mul memSobolevInftyOne_gaussian.contDiff.continuous).add
        (continuous_const.mul (memSobolevInftyOne_gaussian.contDiff.continuous.pow 2))).div
        (continuous_const.add memSobolevInftyOne_gaussian.contDiff.continuous)
        fun _ ↦ by positivity)
  have hzero := Continuous.ae_eq_iff_eq volume hcont continuous_const |>.mp
    ((integral_eq_zero_iff_of_nonneg (f := fun y ↦ L y - R y)
      (fun y : ℝ ↦ by change 0 ≤ L y - R y; rw [hdiff_pt y]; positivity)
      (hL_int.sub hR_int)).mp hsub)
  have hpos1 : 0 < L 1 - R 1 := by
    rw [hdiff_pt 1, deriv_gaussianVelocity 1]
    exact mul_pos (sq_pos_of_ne_zero (by linarith [Real.exp_pos (-(1 : ℝ) ^ 2)])) (by positivity)
  linarith [show L 1 - R 1 = 0 from congrFun hzero 1]

/-! ### Two-Variable Calculus Helpers on $I \times \mathbb{R}$ -/

private lemma hasFDerivAt_two_var {F : ℝ → ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, x)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (deriv (fun s ↦ F s x) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (F t) x • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
  refine hF.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dt, dx⟩
  have hdec : ((dt, dx) : ℝ × ℝ) = dt • ((1 : ℝ), (0 : ℝ)) + dx • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, (TauCeti.hasDerivAt_slice_left hF).deriv.symm,
    (TauCeti.hasDerivAt_slice_right hF).deriv.symm]
  simp [mul_comm]

private lemma contDiffOn_deriv_snd {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (I ×ˢ univ) := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  refine ((hF.fderiv_of_isOpen hU (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦
    (TauCeti.hasDerivAt_slice_right ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp))).deriv

private lemma contDiffOn_deriv_fst {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1) (I ×ˢ univ) := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  refine ((hF.fderiv_of_isOpen hU (by simp)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦
    (TauCeti.hasDerivAt_slice_left ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp))).deriv

private lemma deriv_fst_deriv_snd_comm {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    deriv (fun s ↦ deriv (F s) x) t = deriv (fun y ↦ deriv (fun s ↦ F s y) t) x := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  let G : ℝ × ℝ → ℝ := fun q ↦ F q.1 q.2
  have hFc : ContDiffAt ℝ 2 G (t, x) :=
    (hF.contDiffAt (hU.mem_nhds ⟨ht, trivial⟩)).of_le (by simp)
  have hf' : DifferentiableAt ℝ (fderiv ℝ G) (t, x) :=
    (hFc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlhs : deriv (fun s ↦ deriv (F s) x) t = fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, 1) := by
    have hev : (fun s ↦ deriv (F s) x) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ G (s, x) (0, 1) :=
      mem_of_superset (hI.mem_nhds ht) fun s hs ↦
        (TauCeti.hasDerivAt_slice_right
          ((hF.contDiffAt (hU.mem_nhds ⟨hs, trivial⟩)).differentiableAt (by simp))).deriv
    rw [hev.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hf' (0, 1)).deriv]
  have hrhs : deriv (fun y ↦ deriv (fun s ↦ F s y) t) x =
      fderiv ℝ (fderiv ℝ G) (t, x) (0, 1) (1, 0) := by
    rw [show (fun y ↦ deriv (fun s ↦ F s y) t) = fun y ↦ fderiv ℝ G (t, y) (1, 0) from
      funext fun y ↦ (TauCeti.hasDerivAt_slice_left
        ((hF.contDiffAt (hU.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp))).deriv,
      (TauCeti.hasDerivAt_fderiv_apply_snd hf' (1, 0)).deriv]
  rw [hlhs, hrhs]
  exact (hFc.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma hasDerivAt_slice_of_contDiffOn {G : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hG : ContDiffOn ℝ ∞ G (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ G (s, x)) (deriv (fun s ↦ G (s, x)) t) t :=
  (((hG.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt
    (by simp)).comp t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).differentiableAt).hasDerivAt

private lemma continuousOn_slice_of_contDiffOn {G : ℝ × ℝ → ℝ} {I : Set ℝ}
    (hG : ContDiffOn ℝ ∞ G (I ×ˢ univ)) (x : ℝ) :
    ContinuousOn (fun t ↦ G (t, x)) I :=
  hG.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, trivial⟩

/-! ### Pullback Geodesics and Variational Principle -/

/-- Every tangent vector `a` at `h ∈ Dens̃_+(ℝ)` is realized by a curve `γ : ℝ → Dens̃_+(ℝ)` with
`γ 0 = h` along which the directional derivative of `shiftedAlphaFisherRao α` at `t = 0` equals
`dShiftedAlphaFisherRao α h a`. -/
theorem exists_curve_hasDerivAt_shiftedAlphaFisherRao (α : ℝ) (h : ShiftedDensityR)
    (a b c : ShiftedDensityTangentR) :
    ∃ γ : ℝ → ShiftedDensityR, γ 0 = h ∧ (∀ x, HasDerivAt (fun t ↦ γ t x) (a x) 0) ∧
      HasDerivAt (fun t ↦ shiftedAlphaFisherRao α (γ t) b c)
        (dShiftedAlphaFisherRao α h a b c) 0 := by
  obtain ⟨δ, hδ0, M, _, hδM⟩ := h.exists_pos_lower_upper
  obtain ⟨Ma, _, hMa⟩ := a.memSobolevInftyOne.exists_abs_le
  let ε : ℝ := δ / (2 * (Ma + 1))
  have hε0 : 0 < ε := by positivity
  let s : ℝ → ℝ := fun t ↦ if |t| < ε then t else 0
  have hs_ev : s =ᶠ[𝓝 0] id := mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hε0) fun t ht ↦ by
    simp [s, show |t| < ε by simpa [Real.dist_eq] using ht]
  have hs_deriv : HasDerivAt s 1 0 := (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hs_ev
  have hs_bound : ∀ t x, |s t * a x| ≤ δ / 2 := fun t x ↦ by
    by_cases ht : |t| < ε
    · simp only [s, ht, ↓reduceIte, abs_mul]
      calc |t| * |a x| ≤ ε * Ma := mul_le_mul ht.le (hMa x) (abs_nonneg _) hε0.le
        _ ≤ ε * (Ma + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
        _ = δ / 2 := by dsimp [ε]; field_simp [(by positivity : (Ma + 1 : ℝ) ≠ 0)]
    · simp only [s, ht, ↓reduceIte, zero_mul, abs_zero]; positivity
  let γ : ℝ → ShiftedDensityR := fun t ↦
    { profile := fun x ↦ h x + s t * a x
      memSobolevInftyOne_sub_one := by
        rw [show (fun x ↦ h x + s t * a x - 1) = (fun x ↦ h x - 1) + s t • (a : ℝ → ℝ) from
          funext fun x ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        exact h.memSobolevInftyOne_sub_one.add (a.memSobolevInftyOne.const_smul (s t))
      pos := fun x ↦ by linarith [(hδM x).1, (abs_le.mp (hs_bound t x)).1] }
  refine ⟨γ, by ext x; simp [γ, s],
    fun x ↦ by simpa [γ] using (hs_deriv.mul_const (a x)).const_add (h x), ?_⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_id' (Icc (δ / 2) (M + δ / 2))).rpow_const (p := -α - 2)
      fun z hz ↦ Or.inl (by linarith [hz.1]))
  let B : ℝ := |-α - 1| * max K 0
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball (0 : ℝ) ε)
    (F := fun t x ↦ (h x + t * a x) ^ (-α - 1) * b x * c x)
    (F' := fun t x ↦ (-α - 1) * (h x + t * a x) ^ (-α - 2) * a x * b x * c x)
    (bound := fun x ↦ B * |a x * b x * c x|) (Metric.ball_mem_nhds (0 : ℝ) hε0)
    (mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hε0) fun t ht ↦ by
      have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
      simpa [γ, s, ht'] using (integrable_shiftedAlphaFisherRao α (γ t) b c).aestronglyMeasurable)
    (by simpa using integrable_shiftedAlphaFisherRao α h b c)
    (by simpa using (integrable_dShiftedAlphaFisherRao α h a b c).aestronglyMeasurable)
    (Eventually.of_forall fun x t ht ↦ by
      have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
      have hb : |t * a x| ≤ δ / 2 := by simpa [s, ht'] using hs_bound t x
      have hmem : h x + t * a x ∈ Icc (δ / 2) (M + δ / 2) :=
        ⟨by linarith [(hδM x).1, (abs_le.mp hb).1], by linarith [(hδM x).2, (abs_le.mp hb).2]⟩
      have hrp : |(h x + t * a x) ^ (-α - 2)| ≤ max K 0 :=
        ((by simpa [Real.norm_eq_abs] using hK (h x + t * a x) hmem :
          |(h x + t * a x) ^ (-α - 2)| ≤ K).trans (le_max_left _ _))
      rw [Real.norm_eq_abs, show (-α - 1) * (h x + t * a x) ^ (-α - 2) * a x * b x * c x =
        (-α - 1) * (h x + t * a x) ^ (-α - 2) * (a x * b x * c x) by ring, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrp (abs_nonneg _)) (abs_nonneg _))
    ((((a.memSobolevInftyOne.mul b.memSobolevInftyOne).mul
      c.memSobolevInftyOne).integrable.abs.const_mul B).congr (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun x t ht ↦ by
      have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
      have hb : |t * a x| ≤ δ / 2 := by simpa [s, ht'] using hs_bound t x
      have hpos : 0 < h x + t * a x := by linarith [(hδM x).1, (abs_le.mp hb).1]
      have hd := ((((hasDerivAt_id' t).mul_const (a x)).const_add (h x)).rpow_const
        (p := -α - 1) (Or.inl hpos.ne')).mul_const (b x * c x)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv ?_
      rw [show (-α - 1 : ℝ) - 1 = -α - 2 by ring]; ring)).2
  refine (hdom.congr_of_eventuallyEq ?_).congr_deriv (by simp [dShiftedAlphaFisherRao_apply])
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε0] with t ht
  simp [shiftedAlphaFisherRao_apply, γ, s, show |t| < ε by simpa [Real.dist_eq] using ht]

/-- Geodesic equation `2 h(t, x) h_{tt}(t, x) = (1 + α) h_t(t, x)^2` (vanishing covariant
acceleration `h_{tt} + Γ^α_h(h_t, h_t) = 0`) of `shiftedAlphaFisherRao α` on `Dens̃_+(ℝ)`,
together with joint `C^2` regularity of `(t, x) ↦ h(t, x)` on `I × ℝ`. -/
def IsShiftedDensityAlphaGeodesic (α : ℝ) (I : Set ℝ) (h : ℝ → ShiftedDensityR) : Prop :=
  (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (t, x)) ∧
  ∀ t ∈ I, ∀ x : ℝ,
    2 * h t x * deriv (deriv fun s ↦ h s x) t = (1 + α) * (deriv (fun s ↦ h s x) t) ^ 2

theorem isShiftedDensityAlphaGeodesic_def (α : ℝ) (I : Set ℝ) (h : ℝ → ShiftedDensityR) :
    IsShiftedDensityAlphaGeodesic α I h =
      ((∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        2 * h t x * deriv (deriv fun s ↦ h s x) t = (1 + α) * (deriv (fun s ↦ h s x) t) ^ 2) := by
  rw [IsShiftedDensityAlphaGeodesic]

theorem isShiftedDensityAlphaGeodesic_iff (α : ℝ) (I : Set ℝ) (h : ℝ → ShiftedDensityR) :
    IsShiftedDensityAlphaGeodesic α I h ↔
      (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        2 * h t x * deriv (deriv fun s ↦ h s x) t = (1 + α) * (deriv (fun s ↦ h s x) t) ^ 2 := by
  rw [IsShiftedDensityAlphaGeodesic]

/-- Geodesic equation `2 φ_x ∂_{tt}(φ_x) = (1 + α) (∂_t(φ_x))^2` of `G^{α Ḣ¹}` on `Diff̃(ℝ)`,
together with joint `C^3` regularity of `(t, x) ↦ φ(t, x)` on `I × ℝ`. -/
def IsAlphaDotH1Geodesic (α : ℝ) (I : Set ℝ) (φ : ℝ → ShiftedDiffeomorphR) : Prop :=
  (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) (t, x)) ∧
  ∀ t ∈ I, ∀ x : ℝ,
    2 * deriv (φ t) x * deriv (deriv fun s ↦ deriv (φ s) x) t =
      (1 + α) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2

theorem isAlphaDotH1Geodesic_def (α : ℝ) (I : Set ℝ) (φ : ℝ → ShiftedDiffeomorphR) :
    IsAlphaDotH1Geodesic α I φ =
      ((∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        2 * deriv (φ t) x * deriv (deriv fun s ↦ deriv (φ s) x) t =
          (1 + α) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2) := by
  rw [IsAlphaDotH1Geodesic]

theorem isAlphaDotH1Geodesic_iff (α : ℝ) (I : Set ℝ) (φ : ℝ → ShiftedDiffeomorphR) :
    IsAlphaDotH1Geodesic α I φ ↔
      (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        2 * deriv (φ t) x * deriv (deriv fun s ↦ deriv (φ s) x) t =
          (1 + α) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2 := by
  rw [IsAlphaDotH1Geodesic]

/-- Pullback geodesic equivalence: `φ` satisfies the `G^{α Ḣ¹}` geodesic equation on `I` iff its
pullback density `Θ ∘ φ` satisfies the `α`-connection geodesic equation on `Dens̃_+(ℝ)`. -/
theorem isAlphaDotH1Geodesic_iff_pullback (α : ℝ) (I : Set ℝ) (φ : ℝ → ShiftedDiffeomorphR)
    (hφ : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) (t, x)) :
    IsAlphaDotH1Geodesic α I φ ↔
      IsShiftedDensityAlphaGeodesic α I (fun t ↦ thetaPullback (φ t)) := by
  have hh_c2 : ∀ t ∈ I, ∀ x : ℝ,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ thetaPullback (φ p.1) p.2) (t, x) := fun t ht x ↦ by
    have hc := hφ t ht x
    refine ((hc.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (by simp)] with q hq
    rw [thetaPullback_apply]
    exact (TauCeti.hasDerivAt_slice_right (hq.differentiableAt (by simp))).deriv
  rw [isAlphaDotH1Geodesic_iff, isShiftedDensityAlphaGeodesic_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hh_c2, by simpa only [thetaPullback_apply] using h⟩,
    fun ⟨_, h⟩ ↦ ⟨hφ, by simpa only [thetaPullback_apply] using h⟩⟩

/-- Smooth Lagrangian–Eulerian flow `(φ, u)` on `I ⊆ ℝ`: `(t, x) ↦ φ t x` and `(t, y) ↦ u t y`
are jointly `C^∞` on `I × ℝ`, `φ_t(t, x) = u(t, φ(t, x))`, and `u_t(t)` lies in `𝔤`. -/
structure IsSmoothLagrangianFlow (I : Set ℝ) (φ : ℝ → ShiftedDiffeomorphR)
    (u : ℝ → ShiftedDiffLieAlgebra) : Prop where
  /-- Joint smoothness of `(t, x) ↦ φ t x` on `I × ℝ`. -/
  contDiffOn_flow : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (I ×ˢ univ)
  /-- Joint smoothness of `(t, y) ↦ u t y` on `I × ℝ`. -/
  contDiffOn_vel : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2) (I ×ˢ univ)
  /-- Lagrangian ODE `φ_t(t, x) = u(t, φ(t, x))` on `I × ℝ`. -/
  flow_eq : ∀ t ∈ I, ∀ x : ℝ, deriv (fun s ↦ φ s x) t = u t (φ t x)
  /-- Tangency of `u_t(t)` to `𝔤`. -/
  mem_lie_deriv_vel : ∀ t ∈ I, ∃ w : ShiftedDiffLieAlgebra, ∀ y : ℝ, deriv (fun s ↦ u s y) t = w y

/-- Energy action `E_α(φ) = (1 / 2) ∫_{t₁}^{t₂} ∫_ℝ φ_x^{-α - 1} (∂_t φ_x)^2 dx dt` on `[t₁, t₂]`.
-/
def alphaDotH1Action (α t₁ t₂ : ℝ) (φ : ℝ → ShiftedDiffeomorphR) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in t₁..t₂,
    ∫ x, (deriv (φ t) x) ^ (-α - 1) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2

/-- Along a smooth Lagrangian–Eulerian flow `(φ, u)` on an open `I` containing `[[t₁, t₂]]`,
`alphaDotH1Action` equals `(1 / 2) ∫_{t₁}^{t₂} G^{α Ḣ¹}_{φ(t)}(u(t), u(t)) dt`. -/
theorem alphaDotH1Action_eq_integral_metric (α t₁ t₂ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → ShiftedDiffeomorphR} {u : ℝ → ShiftedDiffLieAlgebra}
    (hflow : IsSmoothLagrangianFlow I φ u) (ht : uIcc t₁ t₂ ⊆ I) :
    alphaDotH1Action α t₁ t₂ φ =
      (1 / 2 : ℝ) * ∫ t in t₁..t₂, alphaDotH1Metric α (φ t) (u t) (u t) := by
  rw [alphaDotH1Action]; congr 1
  refine intervalIntegral.integral_congr fun t htm ↦ ?_
  rw [alphaDotH1Metric_apply]; congr 1; ext x
  rw [deriv_fst_deriv_snd_comm (F := fun s y ↦ φ s y) hI hflow.contDiffOn_flow (ht htm) x,
    show (fun y ↦ deriv (fun s ↦ φ s y) t) = (u t ∘ φ t) from funext (hflow.flow_eq t (ht htm))]
  ring

/-- Spatial-fiber energy `(1 / 2) ∫_{t₁}^{t₂} φ_x(t, x)^{-α - 1} (∂_t φ_x(t, x))^2 dt`. -/
def alphaDotH1FiberAction (α t₁ t₂ x : ℝ) (φ : ℝ → ShiftedDiffeomorphR) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in t₁..t₂,
    (deriv (φ t) x) ^ (-α - 1) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2

/-- First-variation Euler–Lagrange formula for `alphaDotH1FiberAction` along endpoint-fixing
variations in `Diff̃(ℝ)`. -/
theorem exists_variation_hasDerivAt_alphaDotH1FiberAction (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → ShiftedDiffeomorphR} {u : ℝ → ShiftedDiffLieAlgebra}
    (hflow : IsSmoothLagrangianFlow I φ u) {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) (htI : Icc t₁ t₂ ⊆ I)
    (x₀ : ℝ) (η : ℝ → ℝ) (hηc : ContDiff ℝ ∞ η) (hη1 : η t₁ = 0) (hη2 : η t₂ = 0)
    (r : ShiftedDensityTangentR) (hr_supp : ∀ y, y ∉ Ioo (x₀ - 1) (x₀ + 1) → r y = 0) :
    ∃ ψ : ℝ → ℝ → ShiftedDiffeomorphR,
      ψ 0 = φ ∧ (∀ s, ψ s t₁ = φ t₁ ∧ ψ s t₂ = φ t₂) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ y, HasDerivAt (fun s ↦ deriv (ψ s t) y) (η t * r y) 0) ∧
      HasDerivAt (fun s ↦ alphaDotH1FiberAction α t₁ t₂ x₀ (ψ s))
        (∫ t in t₁..t₂, -(1 / 2 : ℝ) * η t * r x₀ * (deriv (φ t) x₀) ^ (-α - 2) *
          (2 * deriv (φ t) x₀ * deriv (deriv fun τ ↦ deriv (φ τ) x₀) t -
            (1 + α) * (deriv (fun τ ↦ deriv (φ τ) x₀) t) ^ 2)) 0 := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hh_sm := contDiffOn_deriv_snd (F := fun t x ↦ φ t x) hI hflow.contDiffOn_flow
  have hht_sm := contDiffOn_deriv_fst (F := fun t x ↦ deriv (φ t) x) hI hh_sm
  have hhtt_sm := contDiffOn_deriv_fst (F := fun t x ↦ deriv (fun s ↦ deriv (φ s) x) t) hI hht_sm
  obtain ⟨δ_t, hδt0, hδt_sub⟩ := isCompact_Icc.exists_thickening_subset_open hI htI
  let K_t : Set ℝ := Metric.cthickening (δ_t / 2) (Icc t₁ t₂)
  have hKt_comp : IsCompact K_t := Metric.isCompact_of_isClosed_isBounded
    Metric.isClosed_cthickening isCompact_Icc.isBounded.cthickening
  have hKt_sub : K_t ⊆ I :=
    (Metric.cthickening_subset_thickening' (by positivity) (half_lt_self hδt0) _).trans hδt_sub
  have hIcc_nhds : ∀ t ∈ Icc t₁ t₂, K_t ∈ 𝓝 t := fun t ht ↦ mem_of_superset
    (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (half_pos hδt0) _ ht))
    (Metric.thickening_subset_cthickening _ _)
  obtain ⟨p_min, _, hp_min⟩ := (hKt_comp.prod (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)))
    |>.exists_isMinOn ⟨(t₁, x₀), ⟨Metric.self_subset_cthickening _ (left_mem_Icc.mpr ht12.le),
      by linarith, by linarith⟩⟩ (hh_sm.continuousOn.mono (prod_mono hKt_sub (subset_univ _)))
  let δ : ℝ := deriv (φ p_min.1) p_min.2
  have hδ0 : 0 < δ := (φ p_min.1).deriv_pos p_min.2
  obtain ⟨Mη, hMη⟩ := hKt_comp.exists_bound_of_continuousOn hηc.continuous.continuousOn
  obtain ⟨Mr, _, hMr⟩ := r.memSobolevInftyOne.exists_abs_le
  let Cpert : ℝ := max Mη 0 * Mr + 1
  let ε : ℝ := δ / (2 * Cpert)
  have hε0 : 0 < ε := by positivity
  have hdens_pos : ∀ {s : ℝ}, |s| < ε → ∀ {t : ℝ}, t ∈ K_t → ∀ y,
      0 < deriv (φ t) y + s * η t * r y := fun {s} hs {t} ht y ↦ by
    by_cases hy : y ∈ Icc (x₀ - 1) (x₀ + 1)
    · have hη_le : |η t| ≤ max Mη 0 :=
        ((by simpa [Real.norm_eq_abs] using hMη t ht : |η t| ≤ Mη).trans (le_max_left _ _))
      have hprod : |η t| * |r y| ≤ Cpert := by
        dsimp [Cpert]; linarith [mul_le_mul hη_le (hMr y) (abs_nonneg _) (le_max_right Mη 0)]
      have hpert : |s * η t * r y| ≤ δ / 2 := by
        calc |s * η t * r y| = |s| * (|η t| * |r y|) := by rw [abs_mul, abs_mul, mul_assoc]
          _ ≤ ε * Cpert := mul_le_mul hs.le hprod (by positivity) hε0.le
          _ = δ / 2 := by dsimp [ε]; field_simp [(by positivity : Cpert ≠ 0)]
      have hlo : δ ≤ deriv (φ t) y :=
        hp_min (show (t, y) ∈ K_t ×ˢ Icc (x₀ - 1) (x₀ + 1) from ⟨ht, hy⟩)
      linarith [(abs_le.mp hpert).1]
    · rw [hr_supp y fun hy' ↦ hy (Ioo_subset_Icc_self hy'), mul_zero, add_zero]
      exact (φ t).deriv_pos y
  classical
  let dens : ℝ → ℝ → ShiftedDensityR := fun s t ↦
    if hs : |s| < ε ∧ t ∈ K_t then
      { profile := fun y ↦ deriv (φ t) y + s * η t * r y
        memSobolevInftyOne_sub_one := by
          rw [show (fun y ↦ deriv (φ t) y + s * η t * r y - 1) =
            (fun y ↦ deriv (φ t) y - 1) + (s * η t) • (r : ℝ → ℝ) from funext fun y ↦ by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
          exact (φ t).memSobolevInftyOne_deriv_sub_one.add
            (r.memSobolevInftyOne.const_smul (s * η t))
        pos := hdens_pos hs.1 hs.2 }
    else thetaPullback (φ t)
  let ψ : ℝ → ℝ → ShiftedDiffeomorphR := fun s t ↦ thetaPullback.symm (dens s t)
  have hψ_deriv : ∀ {s : ℝ}, |s| < ε → ∀ {t : ℝ}, t ∈ K_t → ∀ y,
      deriv (ψ s t) y = deriv (φ t) y + s * η t * r y := fun {s} hs {t} ht y ↦ by
    have h1 := congrArg (fun d : ShiftedDensityR ↦ d y)
      (thetaPullback.apply_symm_apply (dens s t))
    rw [thetaPullback_apply] at h1; rw [h1]
    simp only [dens, hs, ht, and_self, ↓reduceDIte, ShiftedDensityR.coe_mk]
  have hψ_eq_of_zero : ∀ s t, s * η t = 0 → ψ s t = φ t := fun s t h0 ↦ by
    have hd : dens s t = thetaPullback (φ t) := by
      ext y; by_cases hst : |s| < ε ∧ t ∈ K_t <;> simp [dens, hst, h0, thetaPullback_apply]
    change thetaPullback.symm (dens s t) = φ t; rw [hd, thetaPullback.symm_apply_apply]
  refine ⟨ψ, funext fun t ↦ hψ_eq_of_zero 0 t (zero_mul _),
    fun s ↦ ⟨hψ_eq_of_zero s t₁ (by rw [hη1, mul_zero]),
      hψ_eq_of_zero s t₂ (by rw [hη2, mul_zero])⟩, fun t ht y ↦ ?_, ?_⟩
  · refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (η t * r y)).const_add
      (deriv (φ t) y)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε0] with s hs
    simpa only [id_eq, mul_assoc] using
      hψ_deriv (by simpa [Real.dist_eq] using hs) (Metric.self_subset_cthickening _ ht) y
  · let q : ℝ → ℝ := fun t ↦ deriv (φ t) x₀
    have hq_d : ∀ t ∈ I, HasDerivAt q (deriv q t) t := fun t ht ↦
      hasDerivAt_slice_of_contDiffOn hI hh_sm ht x₀
    have hq'_d : ∀ t ∈ I, HasDerivAt (deriv q) (deriv (deriv q) t) t := fun t ht ↦
      hasDerivAt_slice_of_contDiffOn hI hht_sm ht x₀
    let L : ℝ → ℝ → ℝ := fun s t ↦
      (1 / 2 : ℝ) * (q t + s * η t * r x₀) ^ (-α - 1) * (deriv q t + s * deriv η t * r x₀) ^ 2
    let L' : ℝ → ℝ → ℝ := fun s t ↦
      (1 / 2 : ℝ) * ((-α - 1) * (q t + s * η t * r x₀) ^ (-α - 2) * (η t * r x₀) *
        (deriv q t + s * deriv η t * r x₀) ^ 2 + (q t + s * η t * r x₀) ^ (-α - 1) *
          (2 * (deriv q t + s * deriv η t * r x₀) * (deriv η t * r x₀)))
    have hact_ev : (fun s ↦ alphaDotH1FiberAction α t₁ t₂ x₀ (ψ s)) =ᶠ[𝓝 0]
        fun s ↦ ∫ t in Ioc t₁ t₂, L s t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε0] with s hs
      have hs' : |s| < ε := by simpa [Real.dist_eq] using hs
      rw [alphaDotH1FiberAction, intervalIntegral.integral_of_le ht12.le, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht_oc ↦ ?_
      have ht_cc : t ∈ Icc t₁ t₂ := Ioc_subset_Icc_self ht_oc
      have ht_ev : (fun τ ↦ deriv (ψ s τ) x₀) =ᶠ[𝓝 t] fun τ ↦ q τ + s * η τ * r x₀ :=
        mem_of_superset (hIcc_nhds t ht_cc) fun τ hτ ↦ hψ_deriv hs' hτ x₀
      rw [hψ_deriv hs' (Metric.self_subset_cthickening _ ht_cc) x₀, ht_ev.deriv_eq,
        ((hq_d t (htI ht_cc)).fun_add
          ((((hηc.differentiable (by simp)) t).hasDerivAt.const_mul s).mul_const (r x₀))).deriv]
      dsimp [L]; ring
    let K_st : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) (ε / 2) ×ˢ Icc t₁ t₂
    have hsnd_map : MapsTo Prod.snd K_st (Icc t₁ t₂) := fun _ hp ↦ hp.2
    have hpos_st : ∀ p ∈ K_st, q p.2 + p.1 * η p.2 * r x₀ ≠ 0 := fun p hp ↦
      (hdens_pos ((by simpa [Real.dist_eq] using hp.1 : |p.1| ≤ ε / 2).trans_lt
        (half_lt_self hε0)) (Metric.self_subset_cthickening _ hp.2) x₀).ne'
    have hq_cont : ContinuousOn q (Icc t₁ t₂) :=
      (continuousOn_slice_of_contDiffOn hh_sm x₀).mono htI
    have hq'_cont : ContinuousOn (deriv q) (Icc t₁ t₂) :=
      (continuousOn_slice_of_contDiffOn hht_sm x₀).mono htI
    have hη_st : ContinuousOn (fun p : ℝ × ℝ ↦ η p.2) K_st :=
      (hηc.continuous.comp continuous_snd).continuousOn
    have hdη_st : ContinuousOn (fun p : ℝ × ℝ ↦ deriv η p.2) K_st :=
      (((contDiff_infty_iff_deriv.mp hηc).2.continuous).comp continuous_snd).continuousOn
    have hbase_c : ContinuousOn (fun p : ℝ × ℝ ↦ q p.2 + p.1 * η p.2 * r x₀) K_st :=
      (hq_cont.comp continuousOn_snd hsnd_map).add
        ((continuousOn_fst.mul hη_st).mul continuousOn_const)
    have hvel_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv q p.2 + p.1 * deriv η p.2 * r x₀) K_st :=
      (hq'_cont.comp continuousOn_snd hsnd_map).add
        ((continuousOn_fst.mul hdη_st).mul continuousOn_const)
    have hpow_c (k : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ (q p.2 + p.1 * η p.2 * r x₀) ^ k) K_st :=
      hbase_c.rpow_const fun p hp ↦ Or.inl (hpos_st p hp)
    have hL_cont : ContinuousOn (Function.uncurry L) K_st :=
      (continuousOn_const.mul (hpow_c (-α - 1))).mul (hvel_c.pow 2)
    have hL'_cont : ContinuousOn (Function.uncurry L') K_st :=
      continuousOn_const.mul ((((continuousOn_const.mul (hpow_c (-α - 2))).mul
        (hη_st.mul continuousOn_const)).mul (hvel_c.pow 2)).add ((hpow_c (-α - 1)).mul
          ((continuousOn_const.mul hvel_c).mul (hdη_st.mul continuousOn_const))))
    obtain ⟨CL, hCL⟩ :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hL'_cont
    have hball2 : Metric.ball (0 : ℝ) (ε / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (half_pos hε0)
    have h0_mem : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc t₁ t₂) K_st :=
      fun _ ht ↦ ⟨Metric.mem_closedBall_self (half_pos hε0).le, ht⟩
    have hint_L0 : Integrable (L 0) (volume.restrict (Ioc t₁ t₂)) :=
      ((hL_cont.comp (continuousOn_const.prodMk continuousOn_id) h0_mem).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_L'0 : Integrable (L' 0) (volume.restrict (Ioc t₁ t₂)) :=
      ((hL'_cont.comp (continuousOn_const.prodMk continuousOn_id) h0_mem).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc t₁ t₂)) (s := Metric.ball 0 (ε / 2))
      (F := L) (F' := L') (bound := fun _ ↦ max CL 0) hball2
      (mem_of_superset hball2 fun s hs ↦
        ((hL_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨Metric.ball_subset_closedBall hs, ht⟩).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      hint_L0 hint_L'0.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht s hs ↦
        (hCL (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht⟩).trans
          (le_max_left _ _)))
      (integrableOn_const (hs := by simp))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht s hs ↦ ?_))).2
    · refine (hdom.congr_of_eventuallyEq hact_ev).congr_deriv ?_
      rw [← intervalIntegral.integral_of_le ht12.le]
      let U : ℝ → ℝ := fun t ↦ (q t) ^ (-α - 1) * deriv q t * r x₀
      let U' : ℝ → ℝ := fun t ↦ ((-α - 1) * (q t) ^ (-α - 2) * (deriv q t) ^ 2 +
        (q t) ^ (-α - 1) * deriv (deriv q) t) * r x₀
      have hU_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt U (U' t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le ht12.le] at ht
        refine ((((hq_d t (htI ht)).rpow_const (p := -α - 1)
          (Or.inl ((φ t).deriv_pos x₀).ne')).fun_mul (hq'_d t (htI ht))).mul_const
          (r x₀)).congr_deriv ?_
        dsimp [U']; rw [show (-α - 1 : ℝ) - 1 = -α - 2 by ring]; ring
      have hq_pow (k : ℝ) : ContinuousOn (fun t ↦ (q t) ^ k) (Icc t₁ t₂) :=
        hq_cont.rpow_const fun t _ ↦ Or.inl ((φ t).deriv_pos x₀).ne'
      have hU'_cont : ContinuousOn U' (Set.uIcc t₁ t₂) := by
        rw [Set.uIcc_of_le ht12.le]
        exact (((continuousOn_const.mul (hq_pow (-α - 2))).mul (hq'_cont.pow 2)).add
          ((hq_pow (-α - 1)).mul
            ((continuousOn_slice_of_contDiffOn hhtt_sm x₀).mono htI))).mul continuousOn_const
      have hibp := intervalIntegral.integral_deriv_mul_eq_sub
        (u := η) (u' := deriv η) (v := U) (v' := U')
        (fun t _ ↦ ((hηc.differentiable (by simp)) t).hasDerivAt) hU_deriv
        (((contDiff_infty_iff_deriv.mp hηc).2.continuous).intervalIntegrable t₁ t₂)
        hU'_cont.intervalIntegrable
      rw [hη1, hη2, zero_mul, zero_mul, sub_zero] at hibp
      let A_fn : ℝ → ℝ := fun t ↦
        (1 / 2 : ℝ) * (-α - 1) * (q t) ^ (-α - 2) * (η t * r x₀) * (deriv q t) ^ 2
      have hA_int : IntervalIntegrable A_fn volume t₁ t₂ :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le ht12.le]
          exact ((continuousOn_const.mul (hq_pow (-α - 2))).mul
            (hηc.continuous.continuousOn.mul continuousOn_const)).mul (hq'_cont.pow 2))
      have hdηU_int : IntervalIntegrable (fun t ↦ deriv η t * U t) volume t₁ t₂ :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le ht12.le]
          exact (((contDiff_infty_iff_deriv.mp hηc).2.continuous).continuousOn).mul
            (((hq_pow (-α - 1)).mul hq'_cont).mul continuousOn_const))
      have hηU'_int : IntervalIntegrable (fun t ↦ η t * U' t) volume t₁ t₂ :=
        (hηc.continuous.continuousOn.mul hU'_cont).intervalIntegrable
      rw [intervalIntegral.integral_add hdηU_int hηU'_int] at hibp
      rw [show L' 0 = fun t ↦ A_fn t + deriv η t * U t from funext fun t ↦ by
          dsimp [L', A_fn, U]; ring, intervalIntegral.integral_add hA_int hdηU_int,
        show (∫ t in t₁..t₂, deriv η t * U t) = -∫ t in t₁..t₂, η t * U' t by linarith,
        ← sub_eq_add_neg, ← intervalIntegral.integral_sub hA_int hηU'_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [A_fn, U', q]
      rw [show (deriv (φ t) x₀) ^ (-α - 1) = (deriv (φ t) x₀) ^ (-α - 2) * deriv (φ t) x₀ by
        rw [← Real.rpow_add_one ((φ t).deriv_pos x₀).ne']; congr 1; ring]; ring
    · have hpos_pt : q t + s * η t * r x₀ ≠ 0 :=
        hpos_st (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht⟩
      have hd_b : HasDerivAt (fun w ↦ q t + w * η t * r x₀) (η t * r x₀) s := by
        simpa [mul_assoc] using ((hasDerivAt_id' s).mul_const (η t * r x₀)).const_add (q t)
      have hd_v : HasDerivAt (fun w ↦ deriv q t + w * deriv η t * r x₀) (deriv η t * r x₀) s := by
        simpa [mul_assoc] using
          ((hasDerivAt_id' s).mul_const (deriv η t * r x₀)).const_add (deriv q t)
      refine (((hd_b.rpow_const (p := -α - 1) (Or.inl hpos_pt)).fun_mul
        (hd_v.pow 2)).const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp [L]; ring)).congr_deriv ?_
      dsimp [L']; rw [show (-α - 1 : ℝ) - 1 = -α - 2 by ring]; ring

/-- Variational Euler–Lagrange characterization of `IsAlphaDotH1Geodesic`: for an open `I` and
smooth flow `(φ, u)` on `I`, `φ` satisfies the `G^{α Ḣ¹}` geodesic equation on `I` iff the first
variation vanishes for every `[t₁, t₂] ⊆ I` (`t₁ < t₂`), `x₀ ∈ ℝ`, and smooth `η` vanishing at
`t₁, t₂`. -/
theorem isAlphaDotH1Geodesic_iff_criticalAction (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → ShiftedDiffeomorphR} {u : ℝ → ShiftedDiffLieAlgebra}
    (hflow : IsSmoothLagrangianFlow I φ u) :
    IsAlphaDotH1Geodesic α I φ ↔
      ∀ ⦃t₁ t₂ : ℝ⦄, t₁ < t₂ → Icc t₁ t₂ ⊆ I → ∀ (x₀ : ℝ) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η → η t₁ = 0 → η t₂ = 0 →
        (∫ t in t₁..t₂, -(1 / 2 : ℝ) * η t * (deriv (φ t) x₀) ^ (-α - 2) *
          (2 * deriv (φ t) x₀ * deriv (deriv fun τ ↦ deriv (φ τ) x₀) t -
            (1 + α) * (deriv (fun τ ↦ deriv (φ τ) x₀) t) ^ 2)) = 0 := by
  have hh_sm := contDiffOn_deriv_snd (F := fun t x ↦ φ t x) hI hflow.contDiffOn_flow
  have hht_sm := contDiffOn_deriv_fst (F := fun t x ↦ deriv (φ t) x) hI hh_sm
  have hhtt_sm := contDiffOn_deriv_fst (F := fun t x ↦ deriv (fun s ↦ deriv (φ s) x) t) hI hht_sm
  constructor
  · intro hgeo t₁ t₂ ht12 htI x₀ η _ _ _
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ht12.le] at ht; rw [hgeo.2 t (htI ht) x₀, sub_self, mul_zero]
  · intro hcrit
    refine ⟨fun t ht x ↦
      (hflow.contDiffOn_flow.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).of_le
        (by simp), fun t₀ ht₀ x₀ ↦ ?_⟩
    by_contra hne
    let G : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (deriv (φ t) x₀) ^ (-α - 2) *
      (2 * deriv (φ t) x₀ * deriv (deriv fun τ ↦ deriv (φ τ) x₀) t -
        (1 + α) * (deriv (fun τ ↦ deriv (φ τ) x₀) t) ^ 2)
    have hGt0 : G t₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos ((φ t₀).deriv_pos x₀) _).ne') (sub_ne_zero.mpr hne)
    let sgn : ℝ := if 0 < G t₀ then 1 else -1
    have hsgn_pos : 0 < sgn * G t₀ := by
      by_cases hp : 0 < G t₀
      · simp [sgn, hp]
      · simp only [sgn, hp, ↓reduceIte]; linarith [lt_of_le_of_ne (not_lt.mp hp) hGt0]
    have hG_on : ContinuousOn G I := by
      have hp_on := continuousOn_slice_of_contDiffOn hh_sm x₀
      have hpt_on := continuousOn_slice_of_contDiffOn hht_sm x₀
      have hptt_on := continuousOn_slice_of_contDiffOn hhtt_sm x₀
      exact (continuousOn_const.mul (hp_on.rpow_const fun t _ ↦
        Or.inl ((φ t).deriv_pos x₀).ne')).mul
        (((continuousOn_const.mul hp_on).mul hptt_on).sub (continuousOn_const.mul (hpt_on.pow 2)))
    obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      ((((continuous_const.mul continuous_id).continuousAt.comp
        (hG_on.continuousAt (hI.mem_nhds ht₀))).eventually
        (Ici_mem_nhds (half_lt_self hsgn_pos))).and (hI.mem_nhds ht₀))
    let ρ : ℝ := δ₀ / 2
    have hρ : 0 < ρ := half_pos hδ₀
    have hIcc_b : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), t ∈ Metric.ball t₀ δ₀ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, show ρ = δ₀ / 2 from rfl],
        by linarith [ht.2, show ρ = δ₀ / 2 from rfl]⟩
    have hIcc_I : Icc (t₀ - ρ) (t₀ + ρ) ⊆ I := fun t ht ↦ (hball_sub t (hIcc_b t ht)).2
    let η : ℝ → ℝ := fun t ↦ sgn * (t - (t₀ - ρ)) * ((t₀ + ρ) - t)
    have h0_int := hcrit (by linarith : t₀ - ρ < t₀ + ρ) hIcc_I x₀ η
      ((contDiff_const.mul (contDiff_fun_id.sub contDiff_const)).mul
        (contDiff_const.sub contDiff_fun_id)) (by simp [η]) (by simp [η])
    let W : ℝ → ℝ := fun t ↦ ((t - (t₀ - ρ)) * ((t₀ + ρ) - t)) * (sgn * G t)
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (by dsimp [η, G, W]; ring : _ = W t)]
      at h0_int
    have hW_int : IntegrableOn W (Ioc (t₀ - ρ) (t₀ + ρ)) volume :=
      (((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id)).mul
        (continuousOn_const.mul (hG_on.mono hIcc_I))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hW_nn : ∀ t ∈ Ioc (t₀ - ρ) (t₀ + ρ), 0 ≤ W t := fun t ht ↦
      mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))
        ((by positivity : 0 ≤ sgn * G t₀ / 2).trans
          (hball_sub t (hIcc_b t (Ioc_subset_Icc_self ht))).1)
    have hsub_oc : Ioc (t₀ - ρ / 2) (t₀ + ρ / 2) ⊆ Ioc (t₀ - ρ) (t₀ + ρ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let c₀ : ℝ := (ρ ^ 2 / 4) * (sgn * G t₀ / 2)
    have hc₀_pos : 0 < c₀ := by positivity
    have hlo_int : ∫ _ in Ioc (t₀ - ρ / 2) (t₀ + ρ / 2), c₀ ≤ ∫ t in Ioc (t₀ - ρ) (t₀ + ρ), W t :=
      (setIntegral_mono_on (integrableOn_const (hs := by simp)) (hW_int.mono_set hsub_oc)
        measurableSet_Ioc fun t ht ↦ by
          dsimp [c₀, W]
          exact mul_le_mul (by nlinarith [ht.1, ht.2])
            (hball_sub t (hIcc_b t (Ioc_subset_Icc_self (hsub_oc ht)))).1
            (by positivity : 0 ≤ sgn * G t₀ / 2) (by nlinarith [ht.1, ht.2])).trans
        (setIntegral_mono_set hW_int ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall hW_nn)) (Eventually.of_forall hsub_oc))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
      show (t₀ + ρ / 2) - (t₀ - ρ / 2) = ρ by ring, smul_eq_mul] at hlo_int
    linarith [mul_pos hρ hc₀_pos]

/-! ### Euler–Arnold Equivalence with the Generalized Proudman–Johnson PDE -/

/-- A time-dependent velocity profile `u : ℝ → ℝ → ℝ` solves the generalized Proudman–Johnson
equation `u_{txx} + (2 - α) u_x u_{xx} + u u_{xxx} = 0` on `I × ℝ`, together with joint `C^3`
regularity of `(t, x) ↦ u(t, x)` on `I × ℝ`. -/
def IsGenProudmanJohnsonSol (α : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ u p.1 p.2) (t, x)) ∧
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (deriv fun y ↦ deriv (fun s ↦ u s y) t) x +
      (2 - α) * deriv (u t) x * deriv (deriv (u t)) x + u t x * deriv (deriv (deriv (u t))) x = 0

theorem isGenProudmanJohnsonSol_def (α : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsGenProudmanJohnsonSol α I u =
      ((∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ u p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (deriv fun y ↦ deriv (fun s ↦ u s y) t) x +
          (2 - α) * deriv (u t) x * deriv (deriv (u t)) x +
          u t x * deriv (deriv (deriv (u t))) x = 0) := by rw [IsGenProudmanJohnsonSol]

theorem isGenProudmanJohnsonSol_iff (α : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsGenProudmanJohnsonSol α I u ↔
      (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ u p.1 p.2) (t, x)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (deriv fun y ↦ deriv (fun s ↦ u s y) t) x +
          (2 - α) * deriv (u t) x * deriv (deriv (u t)) x +
          u t x * deriv (deriv (deriv (u t))) x = 0 := by rw [IsGenProudmanJohnsonSol]

/-- Equivalence between the `G^{α Ḣ¹}` geodesic equation on `Diff̃(ℝ)` and the once-integrated
generalized Proudman–Johnson equation `u_{tx} + u u_{xx} + ((1 - α) / 2) u_x^2 = 0` on `I × ℝ`. -/
theorem isAlphaDotH1Geodesic_iff_integratedGPJ (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → ShiftedDiffeomorphR} {u : ℝ → ShiftedDiffLieAlgebra}
    (hflow : IsSmoothLagrangianFlow I φ u) :
    IsAlphaDotH1Geodesic α I φ ↔ ∀ t ∈ I, ∀ y : ℝ,
      deriv (fun z ↦ deriv (fun s ↦ u s z) t) y + u t y * deriv (deriv (u t)) y +
        ((1 - α) / 2) * (deriv (u t) y) ^ 2 = 0 := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have huy_sm := contDiffOn_deriv_snd (F := fun t y ↦ u t y) hI hflow.contDiffOn_vel
  have hφx_dt : ∀ t ∈ I, ∀ x : ℝ,
      deriv (fun s ↦ deriv (φ s) x) t = deriv (u t) (φ t x) * deriv (φ t) x := fun t ht x ↦ by
    rw [deriv_fst_deriv_snd_comm (F := fun s y ↦ φ s y) hI hflow.contDiffOn_flow ht x,
      funext (hflow.flow_eq t ht)]
    exact (((u t).differentiable (φ t x)).hasDerivAt.comp x
      ((φ t).differentiable x).hasDerivAt).deriv
  have hφx_dtt : ∀ t ∈ I, ∀ x : ℝ, deriv (deriv fun s ↦ deriv (φ s) x) t =
      (deriv (fun z ↦ deriv (fun s ↦ u s z) t) (φ t x) +
        u t (φ t x) * deriv (deriv (u t)) (φ t x) + (deriv (u t) (φ t x)) ^ 2) *
        deriv (φ t) x := fun t ht x ↦ by
    rw [EventuallyEq.deriv_eq (mem_of_superset (hI.mem_nhds ht) fun s hs ↦ hφx_dt s hs x)]
    have huy_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (t, φ t x) :=
      (huy_sm.contDiffAt (hU.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
    have hφ_t : HasDerivAt (fun s ↦ φ s x) (u t (φ t x)) t := by
      have hd := hasDerivAt_slice_of_contDiffOn hI hflow.contDiffOn_flow ht x
      rwa [hflow.flow_eq t ht x] at hd
    have hcomp_uy : HasDerivAt (fun s ↦ deriv (u s) (φ s x))
        (deriv (fun z ↦ deriv (fun s ↦ u s z) t) (φ t x) +
          u t (φ t x) * deriv (deriv (u t)) (φ t x)) t := by
      have hc := (hasFDerivAt_two_var (F := fun s y ↦ deriv (u s) y) huy_diff).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk hφ_t)
      change HasDerivAt (fun s ↦ deriv (u s) (φ s x)) _ t at hc
      exact hc.congr_deriv (by
        simp [deriv_fst_deriv_snd_comm (F := fun s z ↦ u s z) hI hflow.contDiffOn_vel ht (φ t x),
          mul_comm])
    have hφx_d : HasDerivAt (fun s ↦ deriv (φ s) x) (deriv (u t) (φ t x) * deriv (φ t) x) t := by
      have hd := hasDerivAt_slice_of_contDiffOn hI
        (contDiffOn_deriv_snd (F := fun s y ↦ φ s y) hI hflow.contDiffOn_flow) ht x
      rwa [hφx_dt t ht x] at hd
    rw [(hcomp_uy.fun_mul hφx_d).deriv]; ring
  have hkey : ∀ t ∈ I, ∀ x : ℝ,
      2 * deriv (φ t) x * deriv (deriv fun s ↦ deriv (φ s) x) t -
        (1 + α) * (deriv (fun s ↦ deriv (φ s) x) t) ^ 2 =
      2 * (deriv (φ t) x) ^ 2 * (deriv (fun z ↦ deriv (fun s ↦ u s z) t) (φ t x) +
        u t (φ t x) * deriv (deriv (u t)) (φ t x) +
        ((1 - α) / 2) * (deriv (u t) (φ t x)) ^ 2) := fun t ht x ↦ by
    rw [hφx_dt t ht x, hφx_dtt t ht x]; ring
  rw [isAlphaDotH1Geodesic_iff]; constructor
  · intro hgeo t ht y; obtain ⟨x, rfl⟩ := (φ t).surjective y
    have h0 := sub_eq_zero.mpr (hgeo.2 t ht x); rw [hkey t ht x] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero two_ne_zero (sq_pos_of_pos ((φ t).deriv_pos x)).ne')
  · intro hint
    refine ⟨fun t ht x ↦
      (hflow.contDiffOn_flow.contDiffAt (hU.mem_nhds ⟨ht, trivial⟩)).of_le (by simp),
      fun t ht x ↦ ?_⟩
    refine sub_eq_zero.mp ?_; rw [hkey t ht x, hint t ht (φ t x), mul_zero]

/-- Main Euler–Arnold equivalence: for an open `I` and smooth Lagrangian–Eulerian flow `(φ, u)` on
`I`, `φ` satisfies the `G^{α Ḣ¹}` geodesic equation on `I` iff `u` solves the generalized
Proudman–Johnson PDE `u_{txx} + (2 - α) u_x u_{xx} + u u_{xxx} = 0` on `I × ℝ`. -/
theorem isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {φ : ℝ → ShiftedDiffeomorphR} {u : ℝ → ShiftedDiffLieAlgebra}
    (hflow : IsSmoothLagrangianFlow I φ u) :
    IsAlphaDotH1Geodesic α I φ ↔ IsGenProudmanJohnsonSol α I (fun t y ↦ u t y) := by
  rw [isAlphaDotH1Geodesic_iff_integratedGPJ α hI hflow, isGenProudmanJohnsonSol_iff]
  let P : ℝ → ℝ → ℝ := fun t y ↦ deriv (fun z ↦ deriv (fun s ↦ u s z) t) y +
    u t y * deriv (deriv (u t)) y + ((1 - α) / 2) * (deriv (u t) y) ^ 2
  have hP_deriv : ∀ t ∈ I, ∀ y : ℝ, HasDerivAt (P t)
      (deriv (deriv fun z ↦ deriv (fun s ↦ u s z) t) y +
        (2 - α) * deriv (u t) y * deriv (deriv (u t)) y +
        u t y * deriv (deriv (deriv (u t))) y) y := fun t ht y ↦ by
    obtain ⟨w, hw⟩ := hflow.mem_lie_deriv_vel t ht
    have hd_utx : HasDerivAt (deriv fun z ↦ deriv (fun s ↦ u s z) t)
        (deriv (deriv fun z ↦ deriv (fun s ↦ u s z) t) y) y := by
      rw [funext hw]
      exact ((contDiff_infty_iff_deriv.mp w.memSobolevInftyOne_deriv.contDiff).1 y).hasDerivAt
    have hd_ux := ((contDiff_infty_iff_deriv.mp (u t).memSobolevInftyOne_deriv.contDiff).1
      y).hasDerivAt
    have hd_uxx := ((contDiff_infty_iff_deriv.mp
      (u t).memSobolevInftyOne_deriv.deriv_mem.contDiff).1 y).hasDerivAt
    exact (((hd_utx.fun_add (((u t).differentiable y).hasDerivAt.fun_mul hd_uxx)).fun_add
      ((hd_ux.fun_mul hd_ux).const_mul ((1 - α) / 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [P]; ring)).congr_deriv (by ring)
  constructor
  · intro hP0
    refine ⟨fun t ht x ↦
      (hflow.contDiffOn_vel.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).of_le
        (by simp), fun t ht x ↦ ?_⟩
    have hd := (hP_deriv t ht x).deriv
    rw [show P t = 0 from funext (hP0 t ht), deriv_zero] at hd; exact hd.symm
  · intro hgpj t ht y
    have hconst : ∀ z : ℝ, P t z = P t y := fun z ↦
      is_const_of_deriv_eq_zero (fun w ↦ (hP_deriv t ht w).differentiableAt)
        (fun w ↦ (hP_deriv t ht w).deriv.trans (hgpj.2 t ht w)) z y
    obtain ⟨w, hw⟩ := hflow.mem_lie_deriv_vel t ht
    have hlim_utx : Tendsto (deriv fun z ↦ deriv (fun s ↦ u s z) t) atBot (𝓝 0) :=
      funext hw ▸ w.memSobolevInftyOne_deriv.tendsto_atBot
    have hlim_P : Tendsto (P t) atBot (𝓝 0) := by
      simpa [P] using (hlim_utx.add
        ((u t).tendsto_atBot.mul (u t).memSobolevInftyOne_deriv.deriv_mem.tendsto_atBot)).add
        (((u t).memSobolevInftyOne_deriv.tendsto_atBot.pow 2).const_mul ((1 - α) / 2))
    exact tendsto_nhds_unique (funext hconst ▸ tendsto_const_nhds) hlim_P

/-! ### Global Well-Posedness on $\mathfrak{g}$ iff $\alpha = 1$ -/

/-- A global smooth Lagrangian–Eulerian solution `(φ, u)` on `ℝ` of the generalized
Proudman–Johnson Cauchy problem with initial velocity `u₀ ∈ 𝔤`. -/
structure IsGlobalGPJFlow (α : ℝ) (u₀ : ShiftedDiffLieAlgebra)
    (φ : ℝ → ShiftedDiffeomorphR) (u : ℝ → ShiftedDiffLieAlgebra) : Prop where
  /-- Smooth Lagrangian–Eulerian flow coupling on all of `ℝ`. -/
  smooth_flow : IsSmoothLagrangianFlow univ φ u
  /-- Identity initial diffeomorphism `φ(0) = 1`. -/
  init_flow : φ 0 = 1
  /-- Prescribed initial Eulerian velocity `u(0) = u₀`. -/
  init_vel : u 0 = u₀
  /-- Satisfaction of the generalized Proudman–Johnson PDE on `ℝ × ℝ`. -/
  sol_gpj : IsGenProudmanJohnsonSol α univ (fun t y ↦ u t y)

/-- Global well-posedness of the generalized Proudman–Johnson Cauchy problem on `𝔤`: for every
`u₀ ∈ 𝔤`, there exists a unique global smooth flow `(φ, u)` on `ℝ`. -/
def IsGloballyWellPosedGPJ (α : ℝ) : Prop :=
  ∀ u₀ : ShiftedDiffLieAlgebra, ∃ φ : ℝ → ShiftedDiffeomorphR, ∃ u : ℝ → ShiftedDiffLieAlgebra,
    IsGlobalGPJFlow α u₀ φ u ∧ ∀ φ' u', IsGlobalGPJFlow α u₀ φ' u' → φ' = φ ∧ u' = u

theorem isGloballyWellPosedGPJ_def (α : ℝ) :
    IsGloballyWellPosedGPJ α = (∀ u₀ : ShiftedDiffLieAlgebra, ∃ φ : ℝ → ShiftedDiffeomorphR,
      ∃ u : ℝ → ShiftedDiffLieAlgebra,
        IsGlobalGPJFlow α u₀ φ u ∧ ∀ φ' u', IsGlobalGPJFlow α u₀ φ' u' → φ' = φ ∧ u' = u) := by
  rw [IsGloballyWellPosedGPJ]

@[simp, grind =]
theorem isGloballyWellPosedGPJ_iff (α : ℝ) :
    IsGloballyWellPosedGPJ α ↔ ∀ u₀ : ShiftedDiffLieAlgebra, ∃ φ : ℝ → ShiftedDiffeomorphR,
      ∃ u : ℝ → ShiftedDiffLieAlgebra,
        IsGlobalGPJFlow α u₀ φ u ∧ ∀ φ' u', IsGlobalGPJFlow α u₀ φ' u' → φ' = φ ∧ u' = u := by
  rw [IsGloballyWellPosedGPJ]

private lemma hasDerivAt_Iic_exp_pow {g : ℝ → ℝ} (hg : MemSobolevInftyOne g)
    (m : ℕ) (x t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in Iic x,
        if m = 0 then Real.exp (t * g y) - 1 else (g y) ^ m * Real.exp (t * g y))
      (∫ y in Iic x, (g y) ^ (m + 1) * Real.exp (t₀ * g y)) t₀ := by
  obtain ⟨Mg, _, hMg⟩ := hg.exists_abs_le
  have hInt : ∀ (k : ℕ) (t : ℝ), Integrable
      (fun y ↦ if k = 0 then Real.exp (t * g y) - 1 else (g y) ^ k * Real.exp (t * g y))
      (volume.restrict (Iic x)) := fun k t ↦ by
    cases k with
    | zero => exact ((hg.const_smul t).exp_sub_one).integrable.integrableOn
    | succ k =>
      have hpow : MemSobolevInftyOne (fun y ↦ (g y) ^ (k + 1)) := by
        induction k with
        | zero => simpa using hg
        | succ k ih => simpa [pow_succ] using ih.mul hg
      rw [show (fun y ↦ if k + 1 = 0 then Real.exp (t * g y) - 1
          else (g y) ^ (k + 1) * Real.exp (t * g y)) =
          fun y ↦ (g y) ^ (k + 1) * Real.exp ((t • g) y) by
            ext y; simp [Pi.smul_apply, smul_eq_mul]]
      exact (hpow.mul_exp (hg.const_smul t)).integrable.integrableOn
  let B : ℝ := Real.exp ((|t₀| + 1) * Mg) * Mg ^ m
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ (g y) ^ (m + 1) * Real.exp (t₀ * g y)) (volume.restrict (Iic x)) := by
    simpa only [Nat.succ_ne_zero, ↓reduceIte] using (hInt (m + 1) t₀).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic x)) (s := Metric.ball t₀ 1)
    (F := fun t y ↦ if m = 0 then Real.exp (t * g y) - 1 else (g y) ^ m * Real.exp (t * g y))
    (F' := fun t y ↦ (g y) ^ (m + 1) * Real.exp (t * g y))
    (bound := fun y ↦ B * |g y|) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (hInt m t).aestronglyMeasurable) (hInt m t₀) hF'_meas
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y _ t ht ↦ by
      have ht1 : |t| ≤ |t₀| + 1 := by
        linarith [show |t - t₀| < 1 by simpa [Real.dist_eq] using ht,
          abs_sub_abs_le_abs_sub t t₀]
      have hexp : Real.exp (t * g y) ≤ Real.exp ((|t₀| + 1) * Mg) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul ht1 (hMg y) (abs_nonneg _) (by positivity)))
      have hpow : |g y| ^ (m + 1) ≤ Mg ^ m * |g y| := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hMg y) m)
          (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      calc |g y| ^ (m + 1) * Real.exp (t * g y)
          ≤ (Mg ^ m * |g y|) * Real.exp ((|t₀| + 1) * Mg) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        _ = B * |g y| := by dsimp [B]; ring))
    ((hg.integrable.abs.const_mul B).integrableOn)
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun y _ t _ ↦ by
      cases m with
      | zero =>
        simpa [pow_one, mul_comm] using (((hasDerivAt_id' t).mul_const (g y)).exp).sub_const 1
      | succ m =>
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
          ((((hasDerivAt_id' t).mul_const (g y)).exp).const_mul ((g y) ^ (m + 1)))))).2

private lemma contDiff_expFlow (g : ℝ → ℝ) (hg : MemSobolevInftyOne g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 + ∫ y in Iic p.2, (Real.exp (p.1 * g y) - 1)) := by
  let I_m : ℕ → ℝ → ℝ := fun m t ↦ ∫ y in Iic (0 : ℝ),
    if m = 0 then Real.exp (t * g y) - 1 else (g y) ^ m * Real.exp (t * g y)
  have hIm_deriv : ∀ (m : ℕ) (t₀ : ℝ), HasDerivAt (I_m m) (I_m (m + 1) t₀) t₀ := fun m t₀ ↦ by
    simpa only [I_m, Nat.succ_ne_zero, ↓reduceIte] using hasDerivAt_Iic_exp_pow hg m 0 t₀
  have hA_smooth : ContDiff ℝ ∞ (I_m 0) := by
    have hit : ∀ m : ℕ, iteratedDeriv m (I_m 0) = I_m m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [iteratedDeriv_succ, ih]; exact funext fun t ↦ (hIm_deriv m t).deriv
    exact contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun m _ ↦ by
      rw [hit m]; exact fun t ↦ (hIm_deriv m t).differentiableAt
  have hB_eq : ∀ p : ℝ × ℝ, (∫ y in (0 : ℝ)..p.2, (Real.exp (p.1 * g y) - 1)) =
      ∫ s in Ioc (0 : ℝ) 1, p.2 * (Real.exp (p.1 * g (s * p.2)) - 1) := fun ⟨t, x⟩ ↦ by
    dsimp only; by_cases hx : x = 0
    · subst hx; simp
    · have hcomp := intervalIntegral.integral_comp_mul_right
        (f := fun y ↦ Real.exp (t * g y) - 1) (a := (0 : ℝ)) (b := 1) hx
      rw [zero_mul, one_mul, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one] at hcomp
      rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hB_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      ∫ s in Ioc (0 : ℝ) 1, p.2 * (Real.exp (p.1 * g (s * p.2)) - 1)) :=
    ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp) (n := (⊤ : ℕ∞))
      (contDiff_fst.snd.mul ((contDiff_fst.fst.mul
        (hg.contDiff.comp (contDiff_snd.mul contDiff_fst.snd))).exp.sub contDiff_const))
  rw [show (fun p : ℝ × ℝ ↦ p.2 + ∫ y in Iic p.2, (Real.exp (p.1 * g y) - 1)) =
      fun p ↦ p.2 + ((I_m 0) p.1 + ∫ s in Ioc (0 : ℝ) 1, p.2 * (Real.exp (p.1 * g (s * p.2)) - 1))
    from funext fun p ↦ by
      have hint_p : Integrable (fun y ↦ Real.exp (p.1 * g y) - 1) volume :=
        ((hg.const_smul p.1).exp_sub_one).integrable
      rw [setIntegral_Iic_eq_add_intervalIntegral hint_p p.2, hB_eq p]; rfl]
  exact contDiff_snd.add ((hA_smooth.comp contDiff_fst).add hB_smooth)

/-- Global existence and uniqueness at `α = 1`: for every `u₀ ∈ 𝔤`, the generalized
Proudman–Johnson Cauchy problem admits a unique global smooth solution `(φ, u)` on `ℝ`, given in
Lagrangian coordinates by `φ_x(t, x) = exp(t u₀'(x))`. -/
theorem existsUnique_isGlobalGPJFlow_one (u₀ : ShiftedDiffLieAlgebra) :
    ∃ φ : ℝ → ShiftedDiffeomorphR, ∃ u : ℝ → ShiftedDiffLieAlgebra,
      IsGlobalGPJFlow 1 u₀ φ u ∧ ∀ φ' u', IsGlobalGPJFlow 1 u₀ φ' u' → φ' = φ ∧ u' = u := by
  let g : ℝ → ℝ := deriv u₀
  have hg : MemSobolevInftyOne g := u₀.memSobolevInftyOne_deriv
  let φ : ℝ → ShiftedDiffeomorphR := fun t ↦
    thetaPullback.symm ⟨fun x ↦ Real.exp (t * g x), (hg.const_smul t).exp_sub_one,
      fun _ ↦ Real.exp_pos _⟩
  have hφ_deriv : ∀ t x, deriv (φ t) x = Real.exp (t * g x) := fun t x ↦ by
    have h1 := congrArg (fun d : ShiftedDensityR ↦ d x) (thetaPullback.apply_symm_apply
      ⟨fun z ↦ Real.exp (t * g z), (hg.const_smul t).exp_sub_one, fun _ ↦ Real.exp_pos _⟩)
    rwa [thetaPullback_apply] at h1
  have hφ_apply : ∀ t x, φ t x = x + ∫ y in Iic x, (Real.exp (t * g y) - 1) := fun t x ↦ by
    rw [(φ t).coe_apply, thetaPullback_symm_shift]
  have hφ0 : φ 0 = 1 := thetaPullback.injective (by
    ext x; rw [thetaPullback_apply, hφ_deriv]; simp)
  have hF_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) := by
    simpa only [← hφ_apply] using contDiff_expFlow g hg
  have hF_on : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (univ ×ˢ univ) := hF_smooth.contDiffOn
  let V : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
  have hV_on := contDiffOn_deriv_fst (F := fun s x ↦ φ s x) isOpen_univ hF_on
  have hV_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ V p.1 p.2) := by
    rw [univ_prod_univ] at hV_on; exact contDiffOn_univ.mp hV_on
  have hφx_dt : ∀ t x, HasDerivAt (fun s ↦ deriv (φ s) x) (g x * Real.exp (t * g x)) t :=
    fun t x ↦ by
      simp_rw [hφ_deriv]; simpa [mul_comm] using ((hasDerivAt_id' t).mul_const (g x)).exp
  have hVx : ∀ t x, deriv (V t) x = g x * Real.exp (t * g x) := fun t x ↦ by
    rw [← deriv_fst_deriv_snd_comm (F := fun s y ↦ φ s y) isOpen_univ hF_on (mem_univ t) x,
      (hφx_dt t x).deriv]
  have hV_int : ∀ t x, V t x = ∫ y in Iic x, g y * Real.exp (t * g y) := fun t x ↦ by
    have hd : HasDerivAt (fun s ↦ x + ∫ y in Iic x, (Real.exp (s * g y) - 1))
        (∫ y in Iic x, g y * Real.exp (t * g y)) t := by
      simpa using (hasDerivAt_Iic_exp_pow hg 0 x t).const_add x
    rw [show (fun s ↦ x + ∫ y in Iic x, (Real.exp (s * g y) - 1)) = fun s ↦ φ s x from
      funext fun s ↦ (hφ_apply s x).symm] at hd
    exact hd.deriv
  have hinv_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (φ q.1)⁻¹ q.2) := by
    rw [contDiff_iff_contDiffAt]; intro q₀
    let x₀ : ℝ := (φ q₀.1)⁻¹ q₀.2
    let p₀ : ℝ × ℝ := (q₀.1, x₀)
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, φ p.1 p.2)
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, (φ q.1)⁻¹ q.2)
    have hΦ_sm : ContDiffAt ℝ ∞ Φ p₀ := (contDiff_fst.prodMk hF_smooth).contDiffAt
    have heq_p0 : Φ p₀ = q₀ := Prod.ext rfl ((φ q₀.1).apply_inv_apply q₀.2)
    have ha_pos : 0 < Real.exp (q₀.1 * g x₀) := Real.exp_pos _
    let f1 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (V q₀.1 x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (q₀.1 * g x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let f2 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(V q₀.1 x₀ / Real.exp (q₀.1 * g x₀))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (q₀.1 * g x₀))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse f1 f2
      (fun ⟨dt, dx⟩ ↦ Prod.ext rfl (by simp [f1, f2]; field_simp [ha_pos.ne']; ring))
      (fun ⟨dt, dy⟩ ↦ Prod.ext rfl (by simp [f1, f2]; field_simp [ha_pos.ne']; ring))
    have hfderiv_F : HasFDerivAt (fun p : ℝ × ℝ ↦ φ p.1 p.2)
        (V q₀.1 x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Real.exp (q₀.1 * g x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
      have hf := hasFDerivAt_two_var (F := fun t x ↦ φ t x)
        (hF_smooth.contDiffAt.differentiableAt (by simp)) (t := q₀.1) (x := x₀)
      rwa [hφ_deriv q₀.1 x₀] at hf
    have hΦ_fderiv : HasFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p₀ :=
      (hasFDerivAt_fst.prodMk hfderiv_F).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨dt, dx⟩; ext <;> simp [e, f1])
    have hΨ_sm : ContDiffAt ℝ ∞ Ψ q₀ := heq_p0 ▸
      (hΦ_sm.to_localInverse hΦ_fderiv (by simp)).congr_of_eventuallyEq
        ((hΦ_sm.hasStrictFDerivAt hΦ_fderiv (by simp)).localInverse_unique
          (Eventually.of_forall fun ⟨t, x⟩ ↦ Prod.ext rfl ((φ t).inv_apply_apply x)))
    exact contDiffAt_snd.comp q₀ hΨ_sm
  have huv_deriv : ∀ t y, HasDerivAt (fun z ↦ V t ((φ t)⁻¹ z)) (g ((φ t)⁻¹ y)) y := fun t y ↦ by
    have hdV : HasDerivAt (V t) (g ((φ t)⁻¹ y) * Real.exp (t * g ((φ t)⁻¹ y))) ((φ t)⁻¹ y) := by
      have hd : HasDerivAt (V t) (deriv (V t) ((φ t)⁻¹ y)) ((φ t)⁻¹ y) :=
        (((contDiff_infty_iff_deriv.mp (hV_smooth.comp
          ((contDiff_const (c := t)).prodMk contDiff_fun_id))).1 ((φ t)⁻¹ y)).hasDerivAt)
      rwa [hVx] at hd
    have hd_inv : HasDerivAt ((φ t)⁻¹ : ShiftedDiffeomorphR) (Real.exp (t * g ((φ t)⁻¹ y)))⁻¹ y :=
      by have h := (((φ t)⁻¹).differentiable y).hasDerivAt
         rw [(φ t).deriv_inv_apply, hφ_deriv] at h; exact h
    exact (hdV.comp y hd_inv).congr_deriv (by
      field_simp [(Real.exp_pos (t * g ((φ t)⁻¹ y))).ne'])
  let u : ℝ → ShiftedDiffLieAlgebra := fun t ↦
    { toFun := fun y ↦ V t ((φ t)⁻¹ y)
      contDiff := hV_smooth.comp (contDiff_const.prodMk
        (hinv_smooth.comp (contDiff_const.prodMk contDiff_fun_id)))
      memSobolevInftyOne_deriv := by
        rw [show deriv (fun y ↦ V t ((φ t)⁻¹ y)) = fun y ↦ g ((φ t)⁻¹ y) from
          funext fun y ↦ (huv_deriv t y).deriv]
        exact hg.comp_shiftedDiffeomorphR (φ t)⁻¹
      tendsto_atBot := by
        simp_rw [hV_int t]
        exact (tendsto_setIntegral_Iic_atBot
          (hg.mul_exp (hg.const_smul t)).integrable).comp ((φ t)⁻¹).tendsto_atBot_coe }
  have hu_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ u q.1 q.2) :=
    hV_smooth.comp (contDiff_fst.prodMk hinv_smooth)
  have hu0 : u 0 = u₀ := by
    apply ShiftedDiffLieAlgebra.eq_of_deriv_eq; ext y
    rw [(huv_deriv 0 y).deriv, hφ0, inv_one, ShiftedDiffeomorphR.one_apply]
  have hflow_u : IsSmoothLagrangianFlow univ φ u :=
    { contDiffOn_flow := hF_on
      contDiffOn_vel := hu_smooth.contDiffOn
      flow_eq := fun t _ x ↦ by change V t x = V t ((φ t)⁻¹ (φ t x)); rw [(φ t).inv_apply_apply]
      mem_lie_deriv_vel := fun t _ ↦ by
        have hwt_c : ContDiff ℝ ∞ (fun y ↦ deriv (fun s ↦ u s y) t) :=
          (contDiffOn_deriv_fst isOpen_univ hu_smooth.contDiffOn).comp_contDiff
            (contDiff_const.prodMk contDiff_fun_id) fun _ ↦ ⟨trivial, trivial⟩
        have hVt_int : ∀ x, deriv (fun s ↦ V s x) t =
            ∫ z in Iic x, (g z) ^ 2 * Real.exp (t * g z) := fun x ↦ by
          have hd : HasDerivAt (fun s ↦ ∫ z in Iic x, g z * Real.exp (s * g z))
              (∫ z in Iic x, (g z) ^ 2 * Real.exp (t * g z)) t := by
            simpa using hasDerivAt_Iic_exp_pow hg 1 x t
          rw [show (fun s ↦ V s x) = fun s ↦ ∫ z in Iic x, g z * Real.exp (s * g z) from
            funext fun s ↦ hV_int s x]
          exact hd.deriv
        have hut_formula : ∀ y, deriv (fun s ↦ u s y) t =
            (∫ z in Iic ((φ t)⁻¹ y), (g z) ^ 2 * Real.exp (t * g z)) -
              g ((φ t)⁻¹ y) * u t y := fun y ↦ by
          let x := (φ t)⁻¹ y
          have hxy : φ t x = y := (φ t).apply_inv_apply y
          have hφ_td : HasDerivAt (fun s ↦ φ s x) (u t y) t :=
            ((hF_smooth.contDiffAt.differentiableAt (by simp)).comp t
              ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).differentiableAt).hasDerivAt
          have hqf : HasFDerivAt (fun q : ℝ × ℝ ↦ u q.1 q.2)
              (deriv (fun s ↦ u s y) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
                g x • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ t x) := by
            rw [hxy]
            have hf := hasFDerivAt_two_var (F := fun s z ↦ u s z)
              (hu_smooth.contDiffAt.differentiableAt (by simp)) (t := t) (x := y)
            rwa [(huv_deriv t y).deriv] at hf
          have hchain : HasDerivAt (fun s ↦ V s x) (deriv (fun s ↦ u s y) t + u t y * g x) t := by
            have hc := hqf.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hφ_td)
            change HasDerivAt (fun s ↦ u s (φ s x)) _ t at hc
            rw [show (fun s ↦ u s (φ s x)) = fun s ↦ V s x from funext fun s ↦ by
              change V s ((φ s)⁻¹ (φ s x)) = V s x; rw [(φ s).inv_apply_apply]] at hc
            exact hc.congr_deriv (by simp [mul_comm])
          linarith [hchain.deriv, hVt_int x]
        have hwt_deriv : deriv (fun y ↦ deriv (fun s ↦ u s y) t) =
            fun y ↦ -(u t y * deriv (deriv (u t)) y) := funext fun y ↦ by
          rw [funext hut_formula]
          let x := (φ t)⁻¹ y
          have hd_inv : HasDerivAt ((φ t)⁻¹ : ShiftedDiffeomorphR)
              (Real.exp (t * g x))⁻¹ y := by
            have h := (((φ t)⁻¹).differentiable y).hasDerivAt
            rw [(φ t).deriv_inv_apply, hφ_deriv] at h; exact h
          have hg2_m : MemSobolevInftyOne (fun z ↦ (g z) ^ 2 * Real.exp (t * g z)) := by
            have hm := (hg.mul hg).mul_exp (hg.const_smul t)
            rwa [show (fun z ↦ g z * g z * Real.exp ((t • g) z)) =
              fun z ↦ (g z) ^ 2 * Real.exp (t * g z) from funext fun z ↦ by
                simp only [Pi.smul_apply, smul_eq_mul]; ring] at hm
          have hd_int : HasDerivAt
              (fun w ↦ ∫ z in Iic ((φ t)⁻¹ w), (g z) ^ 2 * Real.exp (t * g z))
              (((g x) ^ 2 * Real.exp (t * g x)) * (Real.exp (t * g x))⁻¹) y :=
            HasDerivAt.comp (h₂ := fun u ↦ ∫ z in Iic u, (g z) ^ 2 * Real.exp (t * g z)) y
              (hasDerivAt_setIntegral_Iic hg2_m.contDiff.continuous hg2_m.integrable x) hd_inv
          have hd_g : HasDerivAt (fun w ↦ g ((φ t)⁻¹ w))
              (deriv g x * (Real.exp (t * g x))⁻¹) y :=
            HasDerivAt.comp (h₂ := g) y ((contDiff_infty_iff_deriv.mp hg.contDiff).1 x).hasDerivAt
              hd_inv
          have huxx : deriv (deriv (u t)) y = deriv g x * (Real.exp (t * g x))⁻¹ := by
            rw [show deriv (u t : ℝ → ℝ) = fun w ↦ g ((φ t)⁻¹ w) from
              funext fun w ↦ (huv_deriv t w).deriv]
            exact hd_g.deriv
          rw [(hd_int.fun_sub (hd_g.fun_mul (huv_deriv t y))).deriv, huxx]
          field_simp [(Real.exp_pos (t * g x)).ne']; ring
        refine ⟨{ toFun := fun y ↦ deriv (fun s ↦ u s y) t, contDiff := hwt_c
                  memSobolevInftyOne_deriv := hwt_deriv ▸ ((u t).mul_memSobolevInftyOne
                    (u t).memSobolevInftyOne_deriv.deriv_mem).neg
                  tendsto_atBot := by
                    rw [funext hut_formula]
                    have h1 : Tendsto (fun y ↦ ∫ z in Iic ((φ t)⁻¹ y),
                        (g z) ^ 2 * Real.exp (t * g z)) atBot (𝓝 0) :=
                      (tendsto_setIntegral_Iic_atBot (by simpa [pow_two] using
                        ((hg.mul hg).mul_exp (hg.const_smul t)).integrable)).comp
                        ((φ t)⁻¹).tendsto_atBot_coe
                    have h2 : Tendsto (fun y ↦ g ((φ t)⁻¹ y) * u t y) atBot (𝓝 0) := by
                      simpa using (hg.tendsto_atBot.comp ((φ t)⁻¹).tendsto_atBot_coe).mul
                        (u t).tendsto_atBot
                    simpa using h1.sub h2 }, fun _ ↦ rfl⟩ }
  have hgeo_one : IsAlphaDotH1Geodesic 1 univ φ := by
    rw [isAlphaDotH1Geodesic_iff]
    refine ⟨fun t _ x ↦ hF_smooth.contDiffAt.of_le (by simp), fun t _ x ↦ ?_⟩
    have hd2 : HasDerivAt (deriv fun s ↦ deriv (φ s) x) ((g x) ^ 2 * Real.exp (t * g x)) t := by
      rw [show (deriv fun s ↦ deriv (φ s) x) = fun s ↦ g x * Real.exp (s * g x) from
        funext fun s ↦ (hφx_dt s x).deriv]
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id' t).mul_const (g x)).exp).const_mul (g x)
    rw [hφ_deriv, (hφx_dt t x).deriv, hd2.deriv]; ring
  have hsol_one : IsGenProudmanJohnsonSol 1 univ (fun t y ↦ u t y) :=
    (isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol 1 isOpen_univ hflow_u).mp hgeo_one
  refine ⟨φ, u, ⟨hflow_u, hφ0, hu0, hsol_one⟩, fun φ' u' h' ↦ ?_⟩
  have hgeo' : IsAlphaDotH1Geodesic 1 univ φ' :=
    (isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol 1 isOpen_univ h'.smooth_flow).mpr h'.sol_gpj
  have hφ'_eq : φ' = φ := by
    ext t : 1; apply thetaPullback.injective; ext x
    rw [thetaPullback_apply, thetaPullback_apply, hφ_deriv]
    let q : ℝ → ℝ := fun s ↦ deriv (φ' s) x
    have hq_pos : ∀ s, 0 < q s := fun s ↦ (φ' s).deriv_pos x
    have hq_sm : ContDiff ℝ ∞ q := by
      have hon := contDiffOn_deriv_snd (F := fun s z ↦ φ' s z) isOpen_univ
        h'.smooth_flow.contDiffOn_flow
      rw [univ_prod_univ] at hon
      exact (contDiffOn_univ.mp hon).comp (contDiff_fun_id.prodMk contDiff_const)
    have hq_d : ∀ s, HasDerivAt q (deriv q s) s := fun s ↦
      ((contDiff_infty_iff_deriv.mp hq_sm).1 s).hasDerivAt
    have hq'_d : ∀ s, HasDerivAt (deriv q) (deriv (deriv q) s) s := fun s ↦
      ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hq_sm).2).1 s).hasDerivAt
    have hlog_d : ∀ s, HasDerivAt (fun τ ↦ deriv q τ / q τ) 0 s := fun s ↦
      ((hq'_d s).div (hq_d s) (hq_pos s).ne').congr_deriv (by
        have hg_eq := hgeo'.2 s (mem_univ s) x; dsimp [q] at *
        exact div_eq_zero_iff.mpr (Or.inl (by linarith)))
    have hq0 : q 0 = 1 := by simp [q, h'.init_flow]
    have hq'0 : deriv q 0 = g x := by
      dsimp [q]
      rw [deriv_fst_deriv_snd_comm (F := fun s z ↦ φ' s z) isOpen_univ
          h'.smooth_flow.contDiffOn_flow (mem_univ 0) x,
        funext (h'.smooth_flow.flow_eq 0 (mem_univ 0)), h'.init_flow, h'.init_vel]
      congr 1; ext z; exact congrArg u₀ (ShiftedDiffeomorphR.one_apply z)
    have hlog_const : ∀ s, deriv q s / q s = g x := fun s ↦ by
      have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hlog_d τ).differentiableAt)
        (fun τ ↦ (hlog_d τ).deriv) s 0
      rwa [hq0, hq'0, div_one] at hc
    have hexp_d : ∀ s, HasDerivAt (fun τ ↦ q τ * Real.exp (-τ * g x)) 0 s := fun s ↦ by
      have hd_e : HasDerivAt (fun τ ↦ Real.exp (-τ * g x)) (-g x * Real.exp (-s * g x)) s := by
        simpa [mul_comm] using (((hasDerivAt_id' s).neg.mul_const (g x)).exp)
      refine ((hq_d s).fun_mul hd_e).congr_deriv ?_
      rw [(div_eq_iff (hq_pos s).ne').mp (hlog_const s)]; ring
    have hexp_const := is_const_of_deriv_eq_zero (fun τ ↦ (hexp_d τ).differentiableAt)
      (fun τ ↦ (hexp_d τ).deriv) t 0
    simp only [hq0, neg_zero, zero_mul, Real.exp_zero, mul_one] at hexp_const
    calc q t = (q t * Real.exp (-t * g x)) * Real.exp (t * g x) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (t * g x) := by rw [hexp_const, one_mul]
  refine ⟨hφ'_eq, ?_⟩
  ext t y; obtain ⟨x, rfl⟩ := (φ t).surjective y
  have h1 := h'.smooth_flow.flow_eq t (mem_univ t) x
  rw [hφ'_eq] at h1; exact h1.symm.trans (hflow_u.flow_eq t (mem_univ t) x)

private lemma eq_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f 0 t) (hlim : Tendsto f (𝓝[>] 0) (𝓝 c))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : f t = c :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦
    (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun τ hτ ↦ (hf τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hf τ hτ).deriv) hs ht).symm)) hlim

/-- Finite-time breakdown on `(0, ∞)` for every `α ≠ 1`: there exists no smooth forward-time
generalized Proudman–Johnson flow `(φ, u)` on `(0, ∞)` attaining the initial data `φ(0⁺) = 1` and
`φ_{tx}(0⁺, x) = (gaussianVelocity)'(x)`. -/
theorem not_exists_forwardGPJFlow_of_ne_one {α : ℝ} (hα : α ≠ 1) :
    ¬ ∃ (φ : ℝ → ShiftedDiffeomorphR) (u : ℝ → ShiftedDiffLieAlgebra),
        IsSmoothLagrangianFlow (Ioi 0) φ u ∧
        IsGenProudmanJohnsonSol α (Ioi 0) (fun t y ↦ u t y) ∧
        (∀ x : ℝ, Tendsto (fun t ↦ deriv (φ t) x) (𝓝[>] 0) (𝓝 1) ∧
          Tendsto (fun t ↦ deriv (fun s ↦ deriv (φ s) x) t) (𝓝[>] 0)
            (𝓝 (deriv (gaussianVelocity : ℝ → ℝ) x))) := by
  rintro ⟨φ, u, hflow, hsol, hinit⟩
  have hgeo : IsAlphaDotH1Geodesic α (Ioi 0) φ :=
    (isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol α isOpen_Ioi hflow).mpr hsol
  let x₀ : ℝ := if 0 < 1 - α then 1 else -1
  let p : ℝ := (1 - α) / 2
  let c : ℝ := p * deriv (gaussianVelocity : ℝ → ℝ) x₀
  have hc_neg : c < 0 := by
    dsimp [c, x₀, p]; by_cases hpos : 0 < 1 - α
    · simp only [hpos, ↓reduceIte, deriv_gaussianVelocity]
      exact mul_neg_of_pos_of_neg (half_pos hpos)
        (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
    · have hneg : 1 - α < 0 := lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hα.symm)
      simp only [hpos, ↓reduceIte, deriv_gaussianVelocity]
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
  let q : ℝ → ℝ := fun t ↦ deriv (φ t) x₀
  have hh_sm := contDiffOn_deriv_snd (F := fun t x ↦ φ t x) isOpen_Ioi hflow.contDiffOn_flow
  have hht_sm := contDiffOn_deriv_fst (F := fun t x ↦ deriv (φ t) x) (I := Ioi (0 : ℝ))
    isOpen_Ioi hh_sm
  have hq_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt q (deriv q t) t := fun t ht ↦
    hasDerivAt_slice_of_contDiffOn isOpen_Ioi hh_sm ht x₀
  have hq'_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (deriv q) (deriv (deriv q) t) t := fun t ht ↦
    hasDerivAt_slice_of_contDiffOn isOpen_Ioi hht_sm ht x₀
  let w : ℝ → ℝ := fun t ↦ (q t) ^ p
  let w' : ℝ → ℝ := fun t ↦ p * (q t) ^ (p - 1) * deriv q t
  have hw_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (w' t) t := fun t ht ↦
    ((hq_d t ht).rpow_const (p := p) (Or.inl ((φ t).deriv_pos x₀).ne')).congr_deriv
      (by dsimp [w']; ring)
  have hw'_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w' 0 t := fun t ht ↦ by
    refine (((hq_d t ht).rpow_const (p := p - 1)
      (Or.inl ((φ t).deriv_pos x₀).ne')).const_mul p |>.fun_mul (hq'_d t ht)).congr_deriv ?_
    have hg_eq : 2 * q t * deriv (deriv q) t = (1 + α) * (deriv q t) ^ 2 := hgeo.2 t ht x₀
    rw [show (q t) ^ (p - 1) = (q t) ^ (p - 1 - 1) * q t by
      rw [← Real.rpow_add_one ((φ t).deriv_pos x₀).ne']; congr 1; ring]
    calc p * (deriv q t * (p - 1) * (q t) ^ (p - 1 - 1)) * deriv q t +
          p * ((q t) ^ (p - 1 - 1) * q t) * deriv (deriv q) t
        = (p / 2) * (q t) ^ (p - 1 - 1) *
            (2 * q t * deriv (deriv q) t + 2 * (p - 1) * (deriv q t) ^ 2) := by ring
      _ = 0 := by rw [hg_eq, show p - 1 = -(1 + α) / 2 by dsimp [p]; ring]; ring
  have hw'_const : ∀ t ∈ Ioi (0 : ℝ), w' t = c := fun t ht ↦
    eq_of_hasDerivAt_zero_Ioi hw'_d (by
      simpa only [w', q, c, Function.comp_apply, Real.one_rpow, mul_one] using
        (((Real.continuousAt_rpow_const 1 (p - 1) (Or.inl one_ne_zero)).tendsto.comp
          (hinit x₀).1).const_mul p).mul (hinit x₀).2) ht
  have hw_aff_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ w s - c * s) 0 t := fun t ht ↦
    ((hw_d t ht).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv
      (by rw [hw'_const t ht]; ring)
  have hw_val : ∀ t ∈ Ioi (0 : ℝ), w t = 1 + c * t := fun t ht ↦ by
    have hlim_aff : Tendsto (fun s ↦ w s - c * s) (𝓝[>] 0) (𝓝 1) := by
      have h1 := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp (hinit x₀).1
      have h2 : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [w, q, Function.comp_apply, Real.one_rpow, mul_zero, sub_zero] using h1.sub h2
    linarith [eq_of_hasDerivAt_zero_Ioi hw_aff_d hlim_aff ht]
  let t_star : ℝ := (-c)⁻¹
  have ht_pos : t_star ∈ Ioi (0 : ℝ) := inv_pos.mpr (neg_pos.mpr hc_neg)
  have hw_zero : w t_star = 0 := by
    rw [hw_val t_star ht_pos]; dsimp [t_star]
    rw [inv_neg, mul_neg, mul_inv_cancel₀ hc_neg.ne, add_neg_cancel]
  exact (Real.rpow_pos_of_pos ((φ t_star).deriv_pos x₀) p).ne' hw_zero

/-- Non-existence of global solutions for `gaussianVelocity` whenever `α ≠ 1`. -/
theorem not_exists_isGlobalGPJFlow_of_ne_one {α : ℝ} (hα : α ≠ 1) :
    ¬ ∃ (φ : ℝ → ShiftedDiffeomorphR) (u : ℝ → ShiftedDiffLieAlgebra),
        IsGlobalGPJFlow α gaussianVelocity φ u := by
  rintro ⟨φ, u, hglob⟩
  refine not_exists_forwardGPJFlow_of_ne_one hα ⟨φ, u,
    { contDiffOn_flow := hglob.smooth_flow.contDiffOn_flow.mono
        (prod_mono (subset_univ _) (subset_univ _))
      contDiffOn_vel := hglob.smooth_flow.contDiffOn_vel.mono
        (prod_mono (subset_univ _) (subset_univ _))
      flow_eq := fun t _ x ↦ hglob.smooth_flow.flow_eq t (mem_univ t) x
      mem_lie_deriv_vel := fun t _ ↦ hglob.smooth_flow.mem_lie_deriv_vel t (mem_univ t) },
    ⟨fun t _ y ↦ hglob.sol_gpj.1 t (mem_univ t) y,
      fun t _ y ↦ hglob.sol_gpj.2 t (mem_univ t) y⟩, fun x ↦ ?_⟩
  have hh_sm := contDiffOn_deriv_snd (F := fun t z ↦ φ t z) isOpen_univ
    hglob.smooth_flow.contDiffOn_flow
  have hht_sm := contDiffOn_deriv_fst (F := fun t z ↦ deriv (φ t) z) isOpen_univ hh_sm
  have hc1 := continuousOn_univ.mp (continuousOn_slice_of_contDiffOn hh_sm x)
  have hc2 := continuousOn_univ.mp (continuousOn_slice_of_contDiffOn hht_sm x)
  have hval1 : deriv (φ 0) x = 1 := by simp [hglob.init_flow]
  have hval2 : deriv (fun s ↦ deriv (φ s) x) 0 = deriv (gaussianVelocity : ℝ → ℝ) x := by
    rw [deriv_fst_deriv_snd_comm (F := fun s z ↦ φ s z) isOpen_univ
        hglob.smooth_flow.contDiffOn_flow (mem_univ 0) x,
      funext (hglob.smooth_flow.flow_eq 0 (mem_univ 0)), hglob.init_flow, hglob.init_vel]
    congr 1; ext z; exact congrArg gaussianVelocity (ShiftedDiffeomorphR.one_apply z)
  exact ⟨hval1 ▸ hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hval2 ▸ hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Headline characterization: the generalized Proudman–Johnson equations are globally well-posed
on `𝔤` if and only if `α = 1`. -/
theorem isGloballyWellPosedGPJ_iff_eq_one (α : ℝ) : IsGloballyWellPosedGPJ α ↔ α = 1 := by
  constructor
  · intro hgwp; by_contra hα
    obtain ⟨φ, u, hglob, _⟩ := hgwp gaussianVelocity
    exact not_exists_isGlobalGPJFlow_of_ne_one hα ⟨φ, u, hglob⟩
  · rintro rfl; exact existsUnique_isGlobalGPJFlow_one

end Papers.arxiv_2508_00371

end
