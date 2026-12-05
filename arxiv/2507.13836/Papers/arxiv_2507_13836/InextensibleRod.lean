module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ElasticGeodesics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inextensible Elastic Rod

Formalization under standard Lean axioms of Section 6.3 in
Laura Weigl, Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into
vector bundles Part II: Application to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- `IsInextensibleRod`, `IsRodBoundaryValid`: inextensibility and clamped sphere boundary
  conditions (`\eqref{B.C}`).
- `rodBendingEnergy`, `rodMixedEnergy`, `rodBendingEnergy_eq_rodMixedEnergy`, `rodLagrangian`,
  `rodLagrangian_eq_rodMixedEnergy`: pure and mixed bending formulations (`\eqref{min_prob}`,
  `\eqref{eq:Mixed}`).
- `rodResidual`, `rodEuclideanDeriv`, `rodConnectionTerm`, `rodConnectionTermLiteral`,
  `rodResidual_connection_eq`, `rodConnectionTerm_one_eq_literal`, `hasDerivAt_rodResidual`,
  `rodConnectionTerm_ne_without_stiffness`: equilibrium system (`\eqref{eq:systemRod}`),
  covariant Newton derivative decomposition, and stiffness-factor verification.
- `rodInitY0`, `rodInitY1`, `rodInitV0`, `rodInitV1`, `rodInitV0_mem_sphere`,
  `rodInitV1_mem_sphere`: experimental boundary vectors.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.3 (`\label{sec:inextensibleRod}`, lines 909–1073).

## Formalization Notes

- In `contentMain.tex` (`arXiv:2507.13836v1`), Section 6.3,
  unnumbered display at line 972, the displayed connection contribution omits the flexural
  stiffness factor `σ(s)` multiplying `⟪v'(s), (P'(v(s)) δv(s) φ_v(s))'⟫` when evaluating
  the second component of `\eqref{eq:systemRod}` at `(0, P'(v) δv φ_v, 0)`. In the numerical
  experiment at line 976 (`σ ≡ 1`), both formulas agree (`rodConnectionTerm_one_eq_literal`). For
  general stiffness satisfying `0 < σ̲ ≤ σ(s) < σ̄` (such as `σ ≡ 2` with `σ̲ = 1`, `σ̄ = 3`),
  `rodConnectionTerm_ne_without_stiffness` proves that the directional derivative uses the
  `σ`-weighted term `rodConnectionTerm` rather than the unscaled `rodConnectionTermLiteral`.
-/

@[expose] public section

open Bundle Filter Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

/-! ### Inextensible elastic rod -/

section InextensibleRod

/-- Pointwise inextensibility constraint `y'(s) ∈ S(0, 1)` for all `s ∈ [0, 1]`. -/
def IsInextensibleRod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℝ → E) : Prop :=
  ∀ s ∈ Set.uIcc (0 : ℝ) 1, deriv y s ∈ Metric.sphere (0 : E) 1

/-- Definitional formula for `IsInextensibleRod`. -/
theorem isInextensibleRod_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) :
    IsInextensibleRod y = ∀ s ∈ Set.uIcc (0 : ℝ) 1, deriv y s ∈ Metric.sphere (0 : E) 1 := rfl

/-- Characterization of `IsInextensibleRod`. -/
@[simp, grind =]
theorem isInextensibleRod_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) :
    IsInextensibleRod y ↔ ∀ s ∈ Set.uIcc (0 : ℝ) 1, deriv y s ∈ Metric.sphere (0 : E) 1 := Iff.rfl

/-- Clamped boundary conditions `y(0) = y_a`, `y(1) = y_b`, `v(0) = v_a`, `v(1) = v_b` with
unit-sphere tangent directions `v(s) ∈ S(0, 1)` along `[0, 1]` for the mixed rod problem. -/
def IsRodBoundaryValid {E : Type*} [NormedAddCommGroup E]
    (ya yb va vb : E) (y v : ℝ → E) : Prop :=
  y 0 = ya ∧ y 1 = yb ∧ v 0 = va ∧ v 1 = vb ∧
    ∀ s ∈ Set.uIcc (0 : ℝ) 1, v s ∈ Metric.sphere (0 : E) 1

/-- Definitional formula for `IsRodBoundaryValid`. -/
theorem isRodBoundaryValid_def {E : Type*} [NormedAddCommGroup E]
    (ya yb va vb : E) (y v : ℝ → E) :
    IsRodBoundaryValid ya yb va vb y v =
      (y 0 = ya ∧ y 1 = yb ∧ v 0 = va ∧ v 1 = vb ∧
        ∀ s ∈ Set.uIcc (0 : ℝ) 1, v s ∈ Metric.sphere (0 : E) 1) := rfl

/-- Characterization of `IsRodBoundaryValid`. -/
@[simp, grind =]
theorem isRodBoundaryValid_iff {E : Type*} [NormedAddCommGroup E]
    (ya yb va vb : E) (y v : ℝ → E) :
    IsRodBoundaryValid ya yb va vb y v ↔
      y 0 = ya ∧ y 1 = yb ∧ v 0 = va ∧ v 1 = vb ∧
        ∀ s ∈ Set.uIcc (0 : ℝ) 1, v s ∈ Metric.sphere (0 : E) 1 := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pure bending energy `(1 / 2) * ∫₀¹ σ(s) ‖y''(s)‖² ds` of an inextensible elastic rod. -/
noncomputable def rodBendingEnergy (σ : ℝ → ℝ) (y : ℝ → E) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖deriv (deriv y) s‖ ^ 2

/-- Definitional formula for `rodBendingEnergy`. -/
theorem rodBendingEnergy_def (σ : ℝ → ℝ) (y : ℝ → E) :
    rodBendingEnergy σ y = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖deriv (deriv y) s‖ ^ 2 := rfl

/-- Mixed bending energy `(1 / 2) * ∫₀¹ σ(s) ‖v'(s)‖² ds` in terms of `v = y'`. -/
noncomputable def rodMixedEnergy (σ : ℝ → ℝ) (v : ℝ → E) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖deriv v s‖ ^ 2

/-- Definitional formula for `rodMixedEnergy`. -/
theorem rodMixedEnergy_def (σ : ℝ → ℝ) (v : ℝ → E) :
    rodMixedEnergy σ v = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, σ s * ‖deriv v s‖ ^ 2 := rfl

/-- Under the kinematic constraint `y' = v`, `rodBendingEnergy` equals `rodMixedEnergy`. -/
theorem rodBendingEnergy_eq_rodMixedEnergy {σ : ℝ → ℝ} {y v : ℝ → E}
    (hkin : ∀ s : ℝ, deriv y s = v s) :
    rodBendingEnergy σ y = rodMixedEnergy σ v := by
  have hEq : deriv y = v := funext hkin
  rw [rodBendingEnergy_def, rodMixedEnergy_def, hEq]

/-- Mixed Lagrangian `L(y, v, λ) = ∫₀¹ ((1/2) σ(s) ‖v'(s)‖² + λ(s)(y'(s) - v(s))) ds`. -/
noncomputable def rodLagrangian (σ : ℝ → ℝ) (y v : ℝ → E) (lam : ℝ → StrongDual ℝ E) : ℝ :=
  ∫ s in (0 : ℝ)..1, ((1 / 2 : ℝ) * σ s * ‖deriv v s‖ ^ 2 + lam s (deriv y s - v s))

/-- Definitional formula for `rodLagrangian`. -/
theorem rodLagrangian_def (σ : ℝ → ℝ) (y v : ℝ → E) (lam : ℝ → StrongDual ℝ E) :
    rodLagrangian σ y v lam =
      ∫ s in (0 : ℝ)..1, ((1 / 2 : ℝ) * σ s * ‖deriv v s‖ ^ 2 + lam s (deriv y s - v s)) := rfl

/-- Under the kinematic constraint `y' = v`, `rodLagrangian` reduces to `rodMixedEnergy` for
every multiplier field `λ`. -/
theorem rodLagrangian_eq_rodMixedEnergy {σ : ℝ → ℝ} {y v : ℝ → E} (lam : ℝ → StrongDual ℝ E)
    (hkin : ∀ s : ℝ, deriv y s = v s) :
    rodLagrangian σ y v lam = rodMixedEnergy σ v := by
  rw [rodLagrangian_def, rodMixedEnergy_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [hkin s, mul_assoc]

/-- Mixed equilibrium residual `F(y, v, λ)(φ_y, φ_v, φ_λ)` for the inextensible elastic rod. -/
noncomputable def rodResidual (σ : ℝ → ℝ) (ω : E → StrongDual ℝ E) (y v : ℝ → E)
    (lam : ℝ → StrongDual ℝ E) (φy φv : ℝ → E) (φlam : ℝ → StrongDual ℝ E) : ℝ :=
  (∫ s in (0 : ℝ)..1, (ω (y s) (φy s) + lam s (deriv φy s))) +
    (∫ s in (0 : ℝ)..1, (σ s * ⟪deriv v s, deriv φv s⟫_ℝ - lam s (φv s))) +
    ∫ s in (0 : ℝ)..1, φlam s (deriv y s - v s)

/-- Definitional formula for `rodResidual`. -/
theorem rodResidual_def (σ : ℝ → ℝ) (ω : E → StrongDual ℝ E) (y v : ℝ → E)
    (lam : ℝ → StrongDual ℝ E) (φy φv : ℝ → E) (φlam : ℝ → StrongDual ℝ E) :
    rodResidual σ ω y v lam φy φv φlam =
      (∫ s in (0 : ℝ)..1, (ω (y s) (φy s) + lam s (deriv φy s))) +
        (∫ s in (0 : ℝ)..1, (σ s * ⟪deriv v s, deriv φv s⟫_ℝ - lam s (φv s))) +
        ∫ s in (0 : ℝ)..1, φlam s (deriv y s - v s) := rfl

/-- Euclidean derivative `F'_{\mathbb{R}^9}(y, v, λ)(δy, δv, δλ)(φ_y, φ_v, φ_λ)`. -/
noncomputable def rodEuclideanDeriv (σ : ℝ → ℝ) (ω' : E → E →L[ℝ] StrongDual ℝ E)
    (y δy δv : ℝ → E) (δlam : ℝ → StrongDual ℝ E)
    (φy φv : ℝ → E) (φlam : ℝ → StrongDual ℝ E) : ℝ :=
  (∫ s in (0 : ℝ)..1, (ω' (y s) (δy s) (φy s) + δlam s (deriv φy s))) +
    (∫ s in (0 : ℝ)..1, (σ s * ⟪deriv δv s, deriv φv s⟫_ℝ - δlam s (φv s))) +
    ∫ s in (0 : ℝ)..1, (φlam s (deriv δy s) - φlam s (δv s))

/-- Definitional formula for `rodEuclideanDeriv`. -/
theorem rodEuclideanDeriv_def (σ : ℝ → ℝ) (ω' : E → E →L[ℝ] StrongDual ℝ E)
    (y δy δv : ℝ → E) (δlam : ℝ → StrongDual ℝ E)
    (φy φv : ℝ → E) (φlam : ℝ → StrongDual ℝ E) :
    rodEuclideanDeriv σ ω' y δy δv δlam φy φv φlam =
      (∫ s in (0 : ℝ)..1, (ω' (y s) (δy s) (φy s) + δlam s (deriv φy s))) +
        (∫ s in (0 : ℝ)..1, (σ s * ⟪deriv δv s, deriv φv s⟫_ℝ - δlam s (φv s))) +
        ∫ s in (0 : ℝ)..1, (φlam s (deriv δy s) - φlam s (δv s)) := rfl

/-- Stiffness-weighted connection contribution `∫₀¹ (σ(s) ⟪v'(s), (P'(v(s))δv(s)φ_v(s))'⟫ -
λ(s)(P'(v(s))δv(s)φ_v(s))) ds`. -/
noncomputable def rodConnectionTerm (σ : ℝ → ℝ) (v : ℝ → E) (lam : ℝ → StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (σ s * ⟪deriv v s, deriv (fun t ↦ P' (v t) (δv t) (φv t)) s⟫_ℝ -
      lam s (P' (v s) (δv s) (φv s)))

/-- Definitional formula for `rodConnectionTerm`. -/
theorem rodConnectionTerm_def (σ : ℝ → ℝ) (v : ℝ → E) (lam : ℝ → StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) :
    rodConnectionTerm σ v lam P' δv φv =
      ∫ s in (0 : ℝ)..1,
        (σ s * ⟪deriv v s, deriv (fun t ↦ P' (v t) (δv t) (φv t)) s⟫_ℝ -
          lam s (P' (v s) (δv s) (φv s))) := rfl

/-- Unscaled connection expression omitting the flexural stiffness factor `σ(s)`. -/
noncomputable def rodConnectionTermLiteral (v : ℝ → E) (lam : ℝ → StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (⟪deriv v s, deriv (fun t ↦ P' (v t) (δv t) (φv t)) s⟫_ℝ - lam s (P' (v s) (δv s) (φv s)))

/-- Definitional formula for `rodConnectionTermLiteral`. -/
theorem rodConnectionTermLiteral_def (v : ℝ → E) (lam : ℝ → StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) :
    rodConnectionTermLiteral v lam P' δv φv =
      ∫ s in (0 : ℝ)..1,
        (⟪deriv v s, deriv (fun t ↦ P' (v t) (δv t) (φv t)) s⟫_ℝ -
          lam s (P' (v s) (δv s) (φv s))) := rfl

/-- Evaluating `rodResidual` at `(0, P'(v)δv φ_v, 0)` isolates `rodConnectionTerm`. -/
theorem rodResidual_connection_eq (σ : ℝ → ℝ) (ω : E → StrongDual ℝ E) (y v : ℝ → E)
    (lam : ℝ → StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) :
    rodResidual σ ω y v lam 0 (fun t ↦ P' (v t) (δv t) (φv t)) 0 =
      rodConnectionTerm σ v lam P' δv φv := by
  simp [rodResidual_def, rodConnectionTerm_def]

/-- When `σ ≡ 1`, `rodConnectionTerm` equals `rodConnectionTermLiteral`. -/
theorem rodConnectionTerm_one_eq_literal (v : ℝ → E) (lam : ℝ → StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δv φv : ℝ → E) :
    rodConnectionTerm (fun _ ↦ 1) v lam P' δv φv =
      rodConnectionTermLiteral v lam P' δv φv := by
  simp [rodConnectionTerm_def, rodConnectionTermLiteral_def]

private theorem hasDerivAt_rod_y_integral {ω : E → StrongDual ℝ E}
    {y δy φy : ℝ → E} {lam δlam : ℝ → StrongDual ℝ E}
    (hω : ContDiff ℝ 1 ω) (hy : ContDiff ℝ 1 y) (hδy : ContDiff ℝ 1 δy) (hφy : ContDiff ℝ 1 φy)
    (hlam : Continuous lam) (hδlam : Continuous δlam) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1,
        (ω (y s + ε • δy s) (φy s) + (lam s + ε • δlam s) (deriv φy s)))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ ω (y s) (δy s) (φy s) + δlam s (deriv φy s))) (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε s ↦ ω (y s + ε • δy s) (φy s) + (lam s + ε • δlam s) (deriv φy s)
  let G' : ℝ → ℝ → ℝ := fun ε s ↦ fderiv ℝ ω (y s + ε • δy s) (δy s) (φy s) + δlam s (deriv φy s)
  have hyCont : Continuous (fun q : ℝ × ℝ ↦ y q.2 + q.1 • δy q.2) :=
    (hy.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδy.continuous.comp continuous_snd))
  have hInt := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 1) (G := G) (G' := G')
    (((hω.continuous.comp hyCont).clm_apply (hφy.continuous.comp continuous_snd)).add
      (((hlam.comp continuous_snd).add
        (continuous_fst.smul (hδlam.comp continuous_snd))).clm_apply
        ((hφy.continuous_deriv le_rfl).comp continuous_snd)))
    (((((hω.continuous_fderiv one_ne_zero).comp hyCont).clm_apply
      (hδy.continuous.comp continuous_snd)).clm_apply (hφy.continuous.comp continuous_snd)).add
      ((hδlam.comp continuous_snd).clm_apply ((hφy.continuous_deriv le_rfl).comp continuous_snd)))
    (fun ε s ↦ (hasDerivAt_clm_apply_const ((hω.differentiable one_ne_zero _).hasFDerivAt
      |>.comp_hasDerivAt ε (hasDerivAt_const_add_smul (y s) (δy s) ε)) (φy s)).fun_add (by
      simpa using (hasDerivAt_const ε (lam s (deriv φy s))).fun_add
        ((hasDerivAt_id ε).mul_const (δlam s (deriv φy s)))))
  simpa [G, G'] using hInt

private theorem hasDerivAt_rod_v_integral {σ : ℝ → ℝ} {P : E → E →L[ℝ] E}
    {v δv φv : ℝ → E} {lam δlam : ℝ → StrongDual ℝ E}
    (hσ : Continuous σ) (hP : ContDiff ℝ 2 P)
    (hv : ContDiff ℝ 2 v) (hδv : ContDiff ℝ 2 δv) (hφv : ContDiff ℝ 2 φv)
    (hlam : Continuous lam) (hδlam : Continuous δlam)
    (hPφ : ∀ s ∈ Set.uIcc (0 : ℝ) 1, P (v s) (φv s) = φv s) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1,
        (σ s * ⟪deriv (fun t ↦ v t + ε • δv t) s,
          deriv (fun t ↦ P (v t + ε • δv t) (φv t)) s⟫_ℝ -
          (lam s + ε • δlam s) (P (v s + ε • δv s) (φv s))))
      ((∫ s in (0 : ℝ)..1, (σ s * ⟪deriv δv s, deriv φv s⟫_ℝ - δlam s (φv s))) +
        rodConnectionTerm σ v lam (fderiv ℝ P) δv φv)
      (0 : ℝ) := by
  have hIntA := hasDerivAt_integral_transported_inner (a := 0) (b := 1) zero_ne_one
    hσ hP hv hδv hφv hPφ
  have hIntB := hasDerivAt_integral_dual_transport (a := 0) (b := 1)
    (α := fun ε s ↦ lam s + ε • δlam s) (α' := fun _ s ↦ δlam s)
    ((hlam.comp continuous_snd).add (continuous_fst.smul (hδlam.comp continuous_snd)))
    (hδlam.comp continuous_snd) (fun ε s ↦ hasDerivAt_const_add_smul (lam s) (δlam s) ε)
    hP hv hδv hφv hPφ
  have hSplit : (fun ε : ℝ ↦ ∫ s in (0 : ℝ)..1,
      (σ s * ⟪deriv (fun t ↦ v t + ε • δv t) s,
        deriv (fun t ↦ P (v t + ε • δv t) (φv t)) s⟫_ℝ -
        (lam s + ε • δlam s) (P (v s + ε • δv s) (φv s)))) =
      fun ε : ℝ ↦ (∫ s in (0 : ℝ)..1, σ s * ⟪deriv (fun t ↦ v t + ε • δv t) s,
          deriv (fun t ↦ P (v t + ε • δv t) (φv t)) s⟫_ℝ) -
        ∫ s in (0 : ℝ)..1, (lam s + ε • δlam s) (P (v s + ε • δv s) (φv s)) := by
    ext ε
    have hvε : ContDiff ℝ 2 (fun t : ℝ ↦ v t + ε • δv t) :=
      hv.add ((contDiff_const (c := ε)).smul hδv)
    have hψε : ContDiff ℝ 2 (fun t : ℝ ↦ P (v t + ε • δv t) (φv t)) :=
      (hP.comp hvε).clm_apply hφv
    have hlamε : Continuous (fun s : ℝ ↦ lam s + ε • δlam s) :=
      hlam.add ((continuous_const (y := ε)).smul hδlam)
    have hIA : IntervalIntegrable
        (fun s ↦ σ s * ⟪deriv (fun t ↦ v t + ε • δv t) s,
          deriv (fun t ↦ P (v t + ε • δv t) (φv t)) s⟫_ℝ) MeasureTheory.volume 0 1 :=
      (hσ.mul ((hvε.continuous_deriv one_le_two).inner
        (hψε.continuous_deriv one_le_two))).intervalIntegrable 0 1
    have hIB : IntervalIntegrable
        (fun s ↦ (lam s + ε • δlam s) (P (v s + ε • δv s) (φv s))) MeasureTheory.volume 0 1 :=
      (hlamε.clm_apply hψε.continuous).intervalIntegrable 0 1
    exact intervalIntegral.integral_sub hIA hIB
  have hη : ContDiff ℝ 1 (fun t ↦ fderiv ℝ P (v t) (δv t) (φv t)) :=
    (((hP.fderiv_right (m := 1) le_rfl).comp (hv.of_le one_le_two)).clm_apply
      (hδv.of_le one_le_two)).clm_apply (hφv.of_le one_le_two)
  have hK1 : IntervalIntegrable (fun s ↦ σ s * ⟪deriv δv s, deriv φv s⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    (hσ.mul ((hδv.continuous_deriv one_le_two).inner
      (hφv.continuous_deriv one_le_two))).intervalIntegrable 0 1
  have hK2 : IntervalIntegrable (fun s ↦ δlam s (φv s)) MeasureTheory.volume 0 1 :=
    (hδlam.clm_apply hφv.continuous).intervalIntegrable 0 1
  have hC1 : IntervalIntegrable
      (fun s ↦ σ s * ⟪deriv v s, deriv (fun t ↦ fderiv ℝ P (v t) (δv t) (φv t)) s⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    (hσ.mul ((hv.continuous_deriv one_le_two).inner
      (hη.continuous_deriv le_rfl))).intervalIntegrable 0 1
  have hC2 : IntervalIntegrable (fun s ↦ lam s (fderiv ℝ P (v s) (δv s) (φv s)))
      MeasureTheory.volume 0 1 :=
    (hlam.clm_apply hη.continuous).intervalIntegrable 0 1
  rw [hSplit]
  refine (hIntA.sub hIntB).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [rodConnectionTerm_def, intervalIntegral.integral_sub hK1 hK2,
    intervalIntegral.integral_sub hC1 hC2]
  abel

private theorem hasDerivAt_rod_lam_integral {y v δy δv : ℝ → E} {φlam : ℝ → StrongDual ℝ E}
    (hy : ContDiff ℝ 1 y) (hδy : ContDiff ℝ 1 δy) (hv : ContDiff ℝ 2 v) (hδv : ContDiff ℝ 2 δv)
    (hφlam : Continuous φlam) :
    HasDerivAt
      (fun ε ↦ ∫ s in (0 : ℝ)..1, φlam s (deriv (fun t ↦ y t + ε • δy t) s - (v s + ε • δv s)))
      (∫ s in (0 : ℝ)..1, (φlam s (deriv δy s) - φlam s (δv s))) (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε s ↦ φlam s (deriv y s + ε • deriv δy s - (v s + ε • δv s))
  let G' : ℝ → ℝ → ℝ := fun _ s ↦ φlam s (deriv δy s) - φlam s (δv s)
  have hInt := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 1) (G := G) (G' := G')
    ((hφlam.comp continuous_snd).clm_apply
      ((((hy.continuous_deriv le_rfl).comp continuous_snd).add
        (continuous_fst.smul ((hδy.continuous_deriv le_rfl).comp continuous_snd))).sub
        ((hv.continuous.comp continuous_snd).add
          (continuous_fst.smul (hδv.continuous.comp continuous_snd)))))
    (((hφlam.comp continuous_snd).clm_apply
      ((hδy.continuous_deriv le_rfl).comp continuous_snd)).sub
      ((hφlam.comp continuous_snd).clm_apply (hδv.continuous.comp continuous_snd)))
    (fun ε s ↦ by
      have hlin : (fun x ↦ G x s) =
          fun x ↦ φlam s (deriv y s - v s) + x * (φlam s (deriv δy s) - φlam s (δv s)) := by
        ext x
        simp only [G, map_add, map_sub, map_smul, smul_eq_mul]
        ring
      rw [hlin]
      simpa using (hasDerivAt_const ε (φlam s (deriv y s - v s))).fun_add
        ((hasDerivAt_id ε).mul_const (φlam s (deriv δy s) - φlam s (δv s))))
  have hFunEq : (fun ε ↦ ∫ s in (0 : ℝ)..1,
      φlam s (deriv (fun t ↦ y t + ε • δy t) s - (v s + ε • δv s))) =
      fun ε ↦ ∫ s in (0 : ℝ)..1, G ε s := by
    ext ε
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hdY : deriv (fun t ↦ y t + ε • δy t) s = deriv y s + ε • deriv δy s :=
      ((hy.differentiable one_ne_zero s).hasDerivAt.fun_add
        ((hδy.differentiable one_ne_zero s).hasDerivAt.const_smul ε)).deriv
    simp only [G, hdY]
  rw [hFunEq]
  exact hInt

/-- Continuous covariant Newton derivative identity for the mixed inextensible rod system. -/
theorem hasDerivAt_rodResidual {σ : ℝ → ℝ} {ω : E → StrongDual ℝ E}
    {P : E → E →L[ℝ] E} {y v δy δv φy φv : ℝ → E} {lam δlam φlam : ℝ → StrongDual ℝ E}
    (hσ : Continuous σ) (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P)
    (hy : ContDiff ℝ 1 y) (hδy : ContDiff ℝ 1 δy) (hφy : ContDiff ℝ 1 φy)
    (hv : ContDiff ℝ 2 v) (hδv : ContDiff ℝ 2 δv) (hφv : ContDiff ℝ 2 φv)
    (hlam : Continuous lam) (hδlam : Continuous δlam) (hφlam : Continuous φlam)
    (hPφ : ∀ s ∈ Set.uIcc (0 : ℝ) 1, P (v s) (φv s) = φv s) :
    HasDerivAt
      (fun ε ↦ rodResidual σ ω (fun s ↦ y s + ε • δy s) (fun s ↦ v s + ε • δv s)
        (fun s ↦ lam s + ε • δlam s) φy (fun s ↦ P (v s + ε • δv s) (φv s)) φlam)
      (rodEuclideanDeriv σ (fderiv ℝ ω) y δy δv δlam φy φv φlam +
        rodConnectionTerm σ v lam (fderiv ℝ P) δv φv)
      (0 : ℝ) := by
  have h1 := hasDerivAt_rod_y_integral hω hy hδy hφy hlam hδlam
  have h2 := hasDerivAt_rod_v_integral hσ hP hv hδv hφv hlam hδlam hPφ
  have h3 := hasDerivAt_rod_lam_integral hy hδy hv hδv hφlam
  refine (((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [rodEuclideanDeriv_def]
  abel

/-- Smooth inextensible rod configuration on `S² ⊂ ℝ³` with valid stiffness `1 ≤ σ(s) = 2 < 3`,
kinematic link `y'(s) = v(s) ∈ S²`, and tangent perturbations vanishing at `{0, 1}`, proving that
omitting `σ` from the connection term yields half the true connection contribution (`-1 / 30` vs
`-1 / 15`) and fails to match the true directional derivative of the transported rod residual. -/
theorem rodConnectionTerm_ne_without_stiffness :
    let σ : ℝ → ℝ := fun _ ↦ 2
    let y : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin s, 1 - Real.cos s, 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos s, Real.sin s, 0]
    let δv : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (s * (1 - s)) • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1])
    let φv : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (s * (1 - s)) • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1])
    let ω₀ : EuclideanSpace ℝ (Fin 3) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := 0
    (0 : ℝ) < 1 ∧
      (∀ s : ℝ, (1 : ℝ) ≤ σ s ∧ σ s < 3) ∧
      (∀ s : ℝ, HasDerivAt y (v s) s) ∧
      (∀ s : ℝ, v s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsRodBoundaryValid (y 0) (y 1) (v 0) (v 1) y v ∧
      (∀ s : ℝ, ⟪v s, δv s⟫_ℝ = 0 ∧ ⟪v s, φv s⟫_ℝ = 0) ∧
      δv 0 = 0 ∧ δv 1 = 0 ∧ φv 0 = 0 ∧ φv 1 = 0 ∧
      rodConnectionTermLiteral v 0 sphereOrthProjDeriv δv φv =
        (1 / 2 : ℝ) * rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv ∧
      rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv ≠
        rodConnectionTermLiteral v 0 sphereOrthProjDeriv δv φv ∧
      HasDerivAt
        (fun ε ↦ rodResidual σ ω₀ y (fun s ↦ v s + ε • δv s) 0 0
          (fun s ↦ sphereOrthProj (v s + ε • δv s) (φv s)) 0)
        (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv 0 +
          rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv)
        (0 : ℝ) ∧
      ¬ HasDerivAt
        (fun ε ↦ rodResidual σ ω₀ y (fun s ↦ v s + ε • δv s) 0 0
          (fun s ↦ sphereOrthProj (v s + ε • δv s) (φv s)) 0)
        (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv 0 +
          rodConnectionTermLiteral v 0 sphereOrthProjDeriv δv φv)
        (0 : ℝ) := by
  intro σ y v δv φv ω₀
  let e₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
  let dv : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-Real.sin s, Real.cos s, 0]
  have hyEq : y = fun s ↦ Real.sin s • e₀ + (1 - Real.cos s) • e₁ := by
    ext s i
    fin_cases i <;> simp [y, e₀, e₁]
  have hvEq : v = fun s ↦ Real.cos s • e₀ + Real.sin s • e₁ := by
    ext s i
    fin_cases i <;> simp [v, e₀, e₁]
  have hdvEq : ∀ s, dv s = (-Real.sin s) • e₀ + Real.cos s • e₁ := fun s ↦ by
    ext i
    fin_cases i <;> simp [dv, e₀, e₁]
  have hyDeriv : ∀ s : ℝ, HasDerivAt y (v s) s := fun s ↦ by
    rw [hyEq]
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin s) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
    have hsum := ((Real.hasDerivAt_sin s).smul_const e₀).fun_add (hcos.smul_const e₁)
    simpa [hvEq] using hsum
  have hvSphere : ∀ s : ℝ, v s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s ↦ by
    have hsq : ‖v s‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.isValue, v,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [add_comm]
      exact Real.sin_sq_add_cos_sq s
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (v s)]
  have hvOrtho : ∀ s : ℝ, ⟪v s, δv s⟫_ℝ = 0 ∧ ⟪v s, φv s⟫_ℝ = 0 := fun s ↦ by
    have h0 : ⟪v s, φv s⟫_ℝ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three, v, φv]
    exact ⟨h0, h0⟩
  have hdv : ∀ s : ℝ, HasDerivAt v (dv s) s := fun s ↦ by
    rw [hvEq, hdvEq]
    exact ((Real.hasDerivAt_cos s).smul_const e₀).fun_add ((Real.hasDerivAt_sin s).smul_const e₁)
  have hConnFun : (fun t : ℝ ↦ sphereOrthProjDeriv (v t) (δv t) (φv t)) =
      fun t : ℝ ↦ -((t * (1 - t)) ^ 2 • v t) := by
    ext t
    have hInner1 : ⟪δv t, φv t⟫_ℝ = (t * (1 - t)) ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, δv, φv, PiLp.smul_apply,
        smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, mul_one, zero_add, RCLike.inner_apply, conj_trivial]
      ring
    rw [sphereOrthProjDeriv_apply, hInner1, (hvOrtho t).2, zero_smul, sub_zero]
  have hIntegrand : ∀ s : ℝ,
      ⟪deriv v s, deriv (fun t ↦ sphereOrthProjDeriv (v t) (δv t) (φv t)) s⟫_ℝ =
        -(s * (1 - s)) ^ 2 := fun s ↦ by
    have hPoly : HasDerivAt (fun t : ℝ ↦ (t * (1 - t)) ^ 2)
        (2 * (s * (1 - s)) * (1 - 2 * s)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * s) s := by
        simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_pow 2 s)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) ^ 2)
          ((2 : ℕ) * (s - s ^ 2) ^ (2 - 1) * (1 - 2 * s)) s := h1.pow 2
      have hFun : (fun t : ℝ ↦ (t - t ^ 2) ^ 2) = fun t : ℝ ↦ (t * (1 - t)) ^ 2 := by
        ext t
        ring
      rw [hFun] at h2
      convert h2 using 1
      ring
    have hDConn : HasDerivAt (fun t ↦ sphereOrthProjDeriv (v t) (δv t) (φv t))
        (-((2 * (s * (1 - s)) * (1 - 2 * s)) • v s + (s * (1 - s)) ^ 2 • dv s)) s := by
      rw [hConnFun]
      convert (hPoly.smul (hdv s)).fun_neg using 1
      abel
    have hdv_v : ⟪dv s, v s⟫_ℝ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, dv, v,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero, RCLike.inner_apply, conj_trivial]
      ring
    have hdv_dv : ⟪dv s, dv s⟫_ℝ = 1 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, dv,
        WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero, RCLike.inner_apply, conj_trivial]
      have hsq : -Real.sin s * -Real.sin s + Real.cos s * Real.cos s =
          Real.sin s ^ 2 + Real.cos s ^ 2 := by ring
      rw [hsq, Real.sin_sq_add_cos_sq]
    rw [(hdv s).deriv, hDConn.deriv, inner_neg_right, inner_add_right, inner_smul_right,
      inner_smul_right, hdv_v, hdv_dv, mul_zero, zero_add, mul_one]
  have hAntiDeriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5)) (-(s * (1 - s)) ^ 2) s := by
    intro s _
    convert ((((hasDerivAt_pow 3 s).div_const 3).fun_sub
      ((hasDerivAt_pow 4 s).div_const 2)).fun_add
      ((hasDerivAt_pow 5 s).div_const 5)).fun_neg using 1
    ring
  have hIntVal : ∫ s in (0 : ℝ)..1, -(s * (1 - s)) ^ 2 = -(1 / 30 : ℝ) := by
    have hPolyCont : Continuous (fun t : ℝ ↦ -(t * (1 - t)) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hAntiDeriv
      (hPolyCont.intervalIntegrable 0 1)]
    norm_num
  have hLit : rodConnectionTermLiteral v 0 sphereOrthProjDeriv δv φv = -(1 / 30 : ℝ) := by
    rw [rodConnectionTermLiteral_def]
    simp only [Pi.zero_apply, zero_apply, sub_zero]
    rw [intervalIntegral.integral_congr (fun s _ ↦ hIntegrand s), hIntVal]
  have hTrue : rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv = -(1 / 15 : ℝ) := by
    rw [rodConnectionTerm_def]
    simp only [σ, Pi.zero_apply, zero_apply, sub_zero]
    rw [intervalIntegral.integral_congr (fun s _ ↦ by rw [hIntegrand s]),
      intervalIntegral.integral_const_mul, hIntVal]
    norm_num
  have hNe : rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv ≠
      rodConnectionTermLiteral v 0 sphereOrthProjDeriv δv φv := by
    rw [hTrue, hLit]
    norm_num
  have hySmooth : ContDiff ℝ 1 y := by
    rw [hyEq]
    exact (Real.contDiff_sin.smul contDiff_const).add
      ((contDiff_const.sub Real.contDiff_cos).smul contDiff_const)
  have hvSmooth : ContDiff ℝ 2 v := by
    rw [hvEq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hφSmooth : ContDiff ℝ 2 φv :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hDerivRaw := hasDerivAt_rodResidual (σ := σ) (ω := ω₀) (P := sphereOrthProj)
    (y := y) (v := v) (δy := 0) (δv := δv) (φy := 0) (φv := φv)
    (lam := 0) (δlam := 0) (φlam := 0)
    continuous_const contDiff_const contDiff_sphereOrthProj
    hySmooth contDiff_const contDiff_const hvSmooth hφSmooth hφSmooth
    continuous_const continuous_const continuous_const
    (fun s _ ↦ sphereOrthProj_eq_self_of_inner_eq_zero (hvOrtho s).2)
  have hfderivP : fderiv ℝ (sphereOrthProj (E := EuclideanSpace ℝ (Fin 3))) =
      sphereOrthProjDeriv := funext fderiv_sphereOrthProj
  have hDerivTrue : HasDerivAt
      (fun ε ↦ rodResidual σ ω₀ y (fun s ↦ v s + ε • δv s) 0 0
        (fun s ↦ sphereOrthProj (v s + ε • δv s) (φv s)) 0)
      (rodEuclideanDeriv σ (fderiv ℝ ω₀) y 0 δv 0 0 φv 0 +
        rodConnectionTerm σ v 0 sphereOrthProjDeriv δv φv)
      (0 : ℝ) := by
    rw [hfderivP] at hDerivRaw
    refine hDerivRaw.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
    simp only [Pi.zero_apply, smul_zero, add_zero]
    rfl
  refine ⟨zero_lt_one, fun _ ↦ ⟨by norm_num [σ], by norm_num [σ]⟩, hyDeriv, hvSphere,
    ⟨rfl, rfl, rfl, rfl, fun s _ ↦ hvSphere s⟩, hvOrtho,
    by simp [δv], by simp [δv], by simp [φv], by simp [φv],
    by rw [hLit, hTrue]; norm_num, hNe, hDerivTrue,
    fun hFalse ↦ hNe (add_left_cancel (hDerivTrue.unique hFalse))⟩

/-- Initial left endpoint position `y(0) = (0, 0, 0)` in the inextensible rod experiment. -/
noncomputable def rodInitY0 : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional formula for `rodInitY0`. -/
theorem rodInitY0_def : rodInitY0 = 0 := rfl

/-- Initial right endpoint position `y(1) = (4 / 5, 0, 0)` (`(0.8, 0, 0)`). -/
noncomputable def rodInitY1 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4 / 5, 0, 0]

/-- Definitional formula for `rodInitY1`. -/
theorem rodInitY1_def : rodInitY1 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4 / 5, 0, 0] := rfl

/-- Initial left endpoint tangent direction `v(0) = (√5)⁻¹ (1, 0, 2)`. -/
noncomputable def rodInitV0 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 5)⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 2])

/-- Definitional formula for `rodInitV0`. -/
theorem rodInitV0_def :
    rodInitV0 = (Real.sqrt 5)⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 2]) := rfl

/-- Initial right endpoint tangent direction `v(1) = (√(1.64))⁻¹ (1, 0, 0.8)`. -/
noncomputable def rodInitV1 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (41 / 25))⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 4 / 5])

/-- Definitional formula for `rodInitV1`. -/
theorem rodInitV1_def :
    rodInitV1 =
      (Real.sqrt (41 / 25))⁻¹ • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 4 / 5]) := rfl

/-- The left endpoint tangent condition `rodInitV0` lies on the unit sphere `S²`. -/
theorem rodInitV0_mem_sphere : rodInitV0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    rodInitV0_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 5)),
    inv_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  norm_num

/-- The right endpoint tangent condition `rodInitV1` lies on the unit sphere `S²`. -/
theorem rodInitV1_mem_sphere : rodInitV1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    rodInitV1_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (41 / 25))),
    inv_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp
  norm_num

end InextensibleRod

end Papers.arxiv_2507_13836
