module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hyperbolic Balance Laws with Stiff Relaxation (`arXiv:2510.08134`, Section 2.0–2.2)

Formalization of Section 2.0–2.2 of S. Sahu, E. Macca, and R. Samala, *Semi-Implicit Central
scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term*
(`manuscript.tex`), under standard Lean axioms.

## Main declarations

- **General 1D balance laws**: `IsClassicalScalarBalanceSolution`,
  `isClassicalScalarBalanceSolution_zero_iff`, `IsClassicalBalanceSolution`,
  `IsClassicalConservationSystem`, `isClassicalBalanceSolution_zero_iff`,
  `isClassicalBalanceSolution_iff_component`.
- **Jin–Xin model**: `jinXinFlux`, `jinXinRelaxSource`, `jinXinSource`, `IsJinXinSolution`,
  `jinXinJacobian`, `hasFDerivAt_jinXinFlux`, `jinXinEigenvalues`, `jinXinJacobian_mulVec_pos`,
  `jinXinJacobian_mulVec_neg`, `linearIndependent_jinXinEigenvectors`,
  `jinXin_subcharacteristic_iff`, `jinXin_diffusivity_pos_iff`, `jinXinSource_eq_zero_iff`,
  `isJinXinSolution_rowZero_equilibrium_iff`, `jinXinExpMode`,
  `exists_nonconstant_isJinXinSolution`.
- **Shallow water model**: `shallowWaterFlux`, `shallowWaterRelaxSource`, `shallowWaterSource`,
  `IsShallowWaterSolution`, `shallowWaterJacobian`, `hasFDerivAt_shallowWaterFlux`,
  `linearIndependent_shallowWaterEigenvectors`, `shallowWaterSource_eq_zero_iff`,
  `isShallowWaterSolution_rowZero_equilibrium_iff`, `shallowWaterRelaxingState`,
  `isShallowWaterSolution_shallowWaterRelaxingState`,
  `isShallowWaterSolution_rowZero_burgers_witness`.

## Source correspondence

- `manuscript.tex`:
  - Section 2.0 (`\eqref{equ:scal_equ}`, `\eqref{equ:scalar_balance}`, `\eqref{equ:hyp_law}`).
  - Section 2.1 (`\eqref{Xin_Jin_model}`, `\eqref{X_J_relax}`).
  - Section 2.2 (`\eqref{ShallowWater_model}`, `\eqref{ShallowWater_relax}`).
-/

public section

namespace Papers.arxiv_2510_08134
noncomputable section
open Set Matrix

private abbrev proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_eq_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' x :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b s : ℝ} (hf : HasDerivAt f a s) (h : a = b) :
    HasDerivAt f b s := h ▸ hf

private lemma hasDerivAt_vec2 {f : ℝ → Fin 2 → ℝ} {a0 a1 s : ℝ}
    (h0 : HasDerivAt (fun r ↦ f r 0) a0 s) (h1 : HasDerivAt (fun r ↦ f r 1) a1 s) :
    HasDerivAt f ![a0, a1] s := by rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption

/-! ### 1. General 1D Balance Laws and Conservation Systems -/

section BalanceLaws

/-- Classical solution of the 1D scalar balance law
$\partial_t u + \partial_x (f(u)) = s(u)$ on $I \times \Omega \subseteq \mathbb{R}^2$. -/
def IsClassicalScalarBalanceSolution (f s : ℝ → ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
      deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x))

theorem isClassicalScalarBalanceSolution_def (f s : ℝ → ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) :
    IsClassicalScalarBalanceSolution f s I Ω u = ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
        deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x)) := (rfl)

@[simp, grind =]
theorem isClassicalScalarBalanceSolution_iff {f s : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalScalarBalanceSolution f s I Ω u ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
        deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x)) := (Iff.rfl)

/-- Domain monotonicity for classical solutions of scalar balance laws. -/
theorem IsClassicalScalarBalanceSolution.mono {f s : ℝ → ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ}
    {u : ℝ × ℝ → ℝ} (h : IsClassicalScalarBalanceSolution f s I₂ Ω₂ u)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) : IsClassicalScalarBalanceSolution f s I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Constructor for `IsClassicalScalarBalanceSolution` from slice `HasDerivAt` witnesses. -/
theorem isClassicalScalarBalanceSolution_of_hasDerivAt {f s : ℝ → ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ}
    (h : ∀ t ∈ I, ∀ x ∈ Ω, ∃ ut fx, HasDerivAt (fun τ ↦ u (τ, x)) ut t ∧
      HasDerivAt (fun y ↦ f (u (t, y))) fx x ∧ ut + fx = s (u (t, x))) :
    IsClassicalScalarBalanceSolution f s I Ω u := by
  intro t ht x hx; rcases h t ht x hx with ⟨ut, fx, hut, hfx, heq⟩
  exact ⟨hut.differentiableAt, hfx.differentiableAt, by rwa [hut.deriv, hfx.deriv]⟩

/-- Zero-source scalar balance laws agree with `TauCeti.PDE.IsClassicalConservationSolution`. -/
theorem isClassicalScalarBalanceSolution_zero_iff {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalScalarBalanceSolution f 0 I Ω u ↔
      TauCeti.PDE.IsClassicalConservationSolution f I Ω u := by
  rw [isClassicalScalarBalanceSolution_iff, TauCeti.PDE.isClassicalConservationSolution_iff]; rfl

/-- Non-tautology check: `(t, x) ↦ t` fails the zero-flux scalar balance law. -/
theorem not_isClassicalScalarBalanceSolution_fst :
    ¬ IsClassicalScalarBalanceSolution (fun _ ↦ 0) 0 univ univ Prod.fst := by
  intro h; obtain ⟨_, _, heq⟩ := h 0 (mem_univ 0) 0 (mem_univ 0)
  have ht : deriv (fun τ : ℝ ↦ τ) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hx : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
  change deriv (fun τ : ℝ ↦ τ) 0 + deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 at heq
  rw [ht, hx] at heq; norm_num at heq

/-- Classical solution of the 1D $d$-component balance-law system
$\partial_t U + \partial_x (F(U)) = S(U)$ on $I \times \Omega \subseteq \mathbb{R}^2$. -/
def IsClassicalBalanceSolution {d : ℕ} (F S : (Fin d → ℝ) → (Fin d → ℝ))
    (I Ω : Set ℝ) (U : ℝ × ℝ → (Fin d → ℝ)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
      deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = S (U (t, x))

theorem isClassicalBalanceSolution_def {d : ℕ} (F S : (Fin d → ℝ) → (Fin d → ℝ))
    (I Ω : Set ℝ) (U : ℝ × ℝ → (Fin d → ℝ)) :
    IsClassicalBalanceSolution F S I Ω U = ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
        deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = S (U (t, x)) := (rfl)

@[simp, grind =]
theorem isClassicalBalanceSolution_iff {d : ℕ} {F S : (Fin d → ℝ) → (Fin d → ℝ)}
    {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)} :
    IsClassicalBalanceSolution F S I Ω U ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
        deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = S (U (t, x)) := (Iff.rfl)

/-- Domain monotonicity for classical solutions of balance-law systems. -/
theorem IsClassicalBalanceSolution.mono {d : ℕ} {F S : (Fin d → ℝ) → (Fin d → ℝ)}
    {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)}
    (h : IsClassicalBalanceSolution F S I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalBalanceSolution F S I₁ Ω₁ U := fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Constructor for `IsClassicalBalanceSolution` from slice `HasDerivAt` witnesses. -/
theorem isClassicalBalanceSolution_of_hasDerivAt {d : ℕ} {F S : (Fin d → ℝ) → (Fin d → ℝ)}
    {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)}
    (h : ∀ t ∈ I, ∀ x ∈ Ω, ∃ Ut Fx, HasDerivAt (fun τ ↦ U (τ, x)) Ut t ∧
      HasDerivAt (fun y ↦ F (U (t, y))) Fx x ∧ Ut + Fx = S (U (t, x))) :
    IsClassicalBalanceSolution F S I Ω U := by
  intro t ht x hx; rcases h t ht x hx with ⟨Ut, Fx, hUt, hFx, heq⟩
  exact ⟨hUt.differentiableAt, hFx.differentiableAt, by rwa [hUt.deriv, hFx.deriv]⟩

/-- Classical solution of the 1D $d$-component conservation-law system
$\partial_t U + \partial_x (F(U)) = 0$ on $I \times \Omega \subseteq \mathbb{R}^2$. -/
def IsClassicalConservationSystem {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (I Ω : Set ℝ) (U : ℝ × ℝ → (Fin d → ℝ)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
      deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = 0

theorem isClassicalConservationSystem_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (I Ω : Set ℝ) (U : ℝ × ℝ → (Fin d → ℝ)) :
    IsClassicalConservationSystem F I Ω U = ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
        deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = 0 := (rfl)

@[simp, grind =]
theorem isClassicalConservationSystem_iff {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)} :
    IsClassicalConservationSystem F I Ω U ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun τ ↦ U (τ, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y))) x ∧
        deriv (fun τ ↦ U (τ, x)) t + deriv (fun y ↦ F (U (t, y))) x = 0 := (Iff.rfl)

/-- Domain monotonicity for classical solutions of conservation-law systems. -/
theorem IsClassicalConservationSystem.mono {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)}
    (h : IsClassicalConservationSystem F I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalConservationSystem F I₁ Ω₁ U := fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Zero-source system balance laws reduce to `IsClassicalConservationSystem`. -/
theorem isClassicalBalanceSolution_zero_iff {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)} :
    IsClassicalBalanceSolution F 0 I Ω U ↔ IsClassicalConservationSystem F I Ω U := (Iff.rfl)

/-- Componentwise scalar PDE equivalence for `IsClassicalBalanceSolution`. -/
theorem isClassicalBalanceSolution_iff_component {d : ℕ}
    {F S : (Fin d → ℝ) → (Fin d → ℝ)} {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)} :
    IsClassicalBalanceSolution F S I Ω U ↔
      ∀ i : Fin d, ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ U (τ, x) i) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y)) i) x ∧
          deriv (fun τ ↦ U (τ, x) i) t + deriv (fun y ↦ F (U (t, y)) i) x = S (U (t, x)) i := by
  constructor
  · intro h i t ht x hx; obtain ⟨hUt, hFx, heq⟩ := h t ht x hx
    have hUt_i := (hasDerivAt_pi.mp hUt.hasDerivAt) i
    have hFx_i := (hasDerivAt_pi.mp hFx.hasDerivAt) i
    refine ⟨hUt_i.differentiableAt, hFx_i.differentiableAt, ?_⟩
    rw [hUt_i.deriv, hFx_i.deriv]; simpa using congr_fun heq i
  · intro h t ht x hx
    have hUt := differentiableAt_pi.mpr fun i ↦ (h i t ht x hx).1
    have hFx := differentiableAt_pi.mpr fun i ↦ (h i t ht x hx).2.1
    refine ⟨hUt, hFx, ?_⟩; ext i
    have hUt_i := (hasDerivAt_pi.mp hUt.hasDerivAt) i
    have hFx_i := (hasDerivAt_pi.mp hFx.hasDerivAt) i
    simpa [← hUt_i.deriv, ← hFx_i.deriv] using (h i t ht x hx).2.2

/-- Componentwise scalar PDE equivalence for homogeneous conservation-law systems. -/
theorem isClassicalConservationSystem_iff_component {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {I Ω : Set ℝ} {U : ℝ × ℝ → (Fin d → ℝ)} :
    IsClassicalConservationSystem F I Ω U ↔
      ∀ i : Fin d, ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ U (τ, x) i) t ∧ DifferentiableAt ℝ (fun y ↦ F (U (t, y)) i) x ∧
          deriv (fun τ ↦ U (τ, x) i) t + deriv (fun y ↦ F (U (t, y)) i) x = 0 := by
  simpa [← isClassicalBalanceSolution_zero_iff] using
    (isClassicalBalanceSolution_iff_component (F := F) (S := (0 : (Fin d → ℝ) → (Fin d → ℝ)))
      (I := I) (Ω := Ω) (U := U))
end BalanceLaws

/-! ### 2. Jin–Xin Relaxation Model (Section 2.1) -/

section JinXinModel

/-- Flux vector $F(U) = [v, u]^T$ for the 1D Jin–Xin model with $U = [u, v]^T$. -/
def jinXinFlux (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 1, U 0]
/-- Unscaled relaxation source $g(U) = [0, -(v - a u)]^T$ for the 1D Jin–Xin model. -/
def jinXinRelaxSource (a : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, -(U 1 - a * U 0)]
/-- Stiff Jin–Xin relaxation source $S(U, \varepsilon) = -\varepsilon^{-1}[0, v - a u]^T$. -/
def jinXinSource (a ε : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ := ε⁻¹ • jinXinRelaxSource a U

section
variable (a ε : ℝ) (U : Fin 2 → ℝ)
theorem jinXinFlux_def : jinXinFlux U = ![U 1, U 0] := (rfl)
theorem jinXinRelaxSource_def : jinXinRelaxSource a U = ![0, -(U 1 - a * U 0)] := (rfl)
theorem jinXinSource_def : jinXinSource a ε U = ε⁻¹ • jinXinRelaxSource a U := (rfl)
@[simp, grind =] theorem jinXinFlux_zero : jinXinFlux U 0 = U 1 := (rfl)
@[simp, grind =] theorem jinXinFlux_one : jinXinFlux U 1 = U 0 := (rfl)
@[simp, grind =] theorem jinXinRelaxSource_zero : jinXinRelaxSource a U 0 = 0 := (rfl)
@[simp, grind =] theorem jinXinRelaxSource_one :
    jinXinRelaxSource a U 1 = -(U 1 - a * U 0) := (rfl)
@[simp, grind =] theorem jinXinSource_zero : jinXinSource a ε U 0 = 0 := by simp [jinXinSource_def]
@[simp, grind =] theorem jinXinSource_one :
    jinXinSource a ε U 1 = ε⁻¹ * -(U 1 - a * U 0) := (rfl)
end

/-- Classical solution of the 1D Jin–Xin relaxation system on `I × Ω`. -/
def IsJinXinSolution (a ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 2 → ℝ) : Prop :=
  IsClassicalBalanceSolution jinXinFlux (jinXinSource a ε) I Ω U

theorem isJinXinSolution_def (a ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 2 → ℝ) :
    IsJinXinSolution a ε I Ω U =
      IsClassicalBalanceSolution jinXinFlux (jinXinSource a ε) I Ω U := (rfl)
@[simp, grind =]
theorem isJinXinSolution_iff {a ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} :
    IsJinXinSolution a ε I Ω U ↔
      IsClassicalBalanceSolution jinXinFlux (jinXinSource a ε) I Ω U := (Iff.rfl)
/-- Domain monotonicity for classical Jin–Xin solutions. -/
theorem IsJinXinSolution.mono {a ε : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsJinXinSolution a ε I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsJinXinSolution a ε I₁ Ω₁ U := IsClassicalBalanceSolution.mono h hI hΩ

/-- Explicit two-equation PDE characterization of `IsJinXinSolution`. -/
theorem isJinXinSolution_iff_pde {a ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} :
    IsJinXinSolution a ε I Ω U ↔
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ U (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 0) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ U (t, y) 0) x =
          -(U (t, x) 1 - a * U (t, x) 0) / ε) := by
  rw [isJinXinSolution_iff, isClassicalBalanceSolution_iff_component]; constructor
  · intro h; refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · simpa [jinXinFlux_zero, jinXinSource_zero] using h 0 t ht x hx
    · simpa [jinXinFlux_one, jinXinSource_one, div_eq_mul_inv, mul_comm] using h 1 t ht x hx
  · rintro ⟨h0, h1⟩ i t ht x hx; fin_cases i
    · simpa [jinXinFlux_zero, jinXinSource_zero] using h0 t ht x hx
    · simpa [jinXinFlux_one, jinXinSource_one, div_eq_mul_inv, mul_comm] using h1 t ht x hx

/-- Flux Jacobian matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of `jinXinFlux`. -/
def jinXinJacobian : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
theorem jinXinJacobian_def : jinXinJacobian = Matrix.of ![![0, 1], ![1, 0]] := (rfl)
@[simp, grind =] theorem jinXinJacobian_apply (i j : Fin 2) :
    jinXinJacobian i j = ![![0, 1], ![1, 0]] i j := (rfl)

/-- Exact Fréchet derivative of `jinXinFlux` at any state `U : Fin 2 → ℝ`. -/
theorem hasFDerivAt_jinXinFlux (U : Fin 2 → ℝ) :
    HasFDerivAt jinXinFlux (Matrix.toLin' jinXinJacobian).toContinuousLinearMap U := by
  have hpi : HasFDerivAt jinXinFlux
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with | 0 => proj2 1 | 1 => proj2 0) U := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact (proj2 1).hasFDerivAt
    · exact (proj2 0).hasFDerivAt
  refine hasFDerivAt_eq_of_apply hpi fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]; ext i
  fin_cases i <;> simp [jinXinJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj2]

/-- Characteristic wave speeds `![1, -1]` of `jinXinJacobian`. -/
def jinXinEigenvalues : Fin 2 → ℝ := ![1, -1]
theorem jinXinEigenvalues_def : jinXinEigenvalues = ![1, -1] := (rfl)
@[simp, grind =] theorem jinXinEigenvalues_zero : jinXinEigenvalues 0 = 1 := (rfl)
@[simp, grind =] theorem jinXinEigenvalues_one : jinXinEigenvalues 1 = -1 := (rfl)

/-- Right eigenvector `![1, 1]` of `jinXinJacobian` with eigenvalue `+1`. -/
theorem jinXinJacobian_mulVec_pos :
    jinXinJacobian *ᵥ (![1, 1] : Fin 2 → ℝ) = (1 : ℝ) • ![1, 1] := by
  ext i; fin_cases i <;> simp [jinXinJacobian_apply, Matrix.mulVec, dotProduct]

/-- Right eigenvector `![1, -1]` of `jinXinJacobian` with eigenvalue `-1`. -/
theorem jinXinJacobian_mulVec_neg :
    jinXinJacobian *ᵥ (![1, -1] : Fin 2 → ℝ) = (-1 : ℝ) • ![1, -1] := by
  ext i; fin_cases i <;> simp [jinXinJacobian_apply, Matrix.mulVec, dotProduct]

/-- Linear independence of the Jin–Xin characteristic eigenvectors `![1, 1]` and `![1, -1]`. -/
theorem linearIndependent_jinXinEigenvectors :
    LinearIndependent ℝ ![ (![1, 1] : Fin 2 → ℝ), ![1, -1] ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hc 0
  have h1 : c 0 - c 1 = 0 := by simpa [Fin.sum_univ_two, sub_eq_add_neg] using congr_fun hc 1
  intro i; fin_cases i <;> dsimp <;> linarith

/-- Subcharacteristic condition: `a` lies strictly between `jinXinEigenvalues` `-1` and `1` iff
`|a| < 1`. -/
theorem jinXin_subcharacteristic_iff (a : ℝ) :
    jinXinEigenvalues 1 < a ∧ a < jinXinEigenvalues 0 ↔ |a| < 1 := abs_lt.symm

/-- Equivalence of positive Chapman–Enskog diffusivity `0 < 1 - a ^ 2` with `|a| < 1`. -/
theorem jinXin_diffusivity_pos_iff (a : ℝ) :
    0 < 1 - a ^ 2 ↔ jinXinEigenvalues 1 < a ∧ a < jinXinEigenvalues 0 := by
  rw [sub_pos, sq_lt_one_iff_abs_lt_one, jinXin_subcharacteristic_iff]

/-- Equilibrium manifold of the Jin–Xin source (`0 < ε`): `jinXinSource a ε U = 0 ↔ U 1 = a * U 0`.
-/
theorem jinXinSource_eq_zero_iff {a ε : ℝ} (hε : 0 < ε) {U : Fin 2 → ℝ} :
    jinXinSource a ε U = 0 ↔ U 1 = a * U 0 := by
  constructor
  · intro h; have h1 := congr_fun h 1
    simp only [jinXinSource_one, Pi.zero_apply, mul_eq_zero, inv_eq_zero, neg_eq_zero,
      sub_eq_zero] at h1
    exact h1.resolve_left hε.ne'
  · intro h; ext i; fin_cases i <;> simp [h]

/-- Equilibrium reduction of the Jin–Xin model: if `U q = ![u q, a * u q]`, row 0 of
`IsJinXinSolution` holds iff
`TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) I Ω u`. -/
theorem isJinXinSolution_rowZero_equilibrium_iff {a ε : ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ∀ q, U q = ![u q, a * u q]) :
    (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
      DifferentiableAt ℝ (fun y ↦ jinXinFlux (U (t, y)) 0) x ∧
      deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ jinXinFlux (U (t, y)) 0) x =
        jinXinSource a ε (U (t, x)) 0) ↔
      TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) I Ω u := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  have ht_eq : (fun τ ↦ U (τ, x) 0) = fun τ ↦ u (τ, x) := funext fun τ ↦ by rw [hU]; rfl
  have hx_eq : (fun y ↦ jinXinFlux (U (t, y)) 0) = fun y ↦ a * u (t, y) :=
    funext fun y ↦ by rw [jinXinFlux_zero, hU]; rfl
  simp only [ht_eq, hx_eq, jinXinSource_zero]

/-- Forward reduction from a full Jin–Xin solution on the equilibrium manifold to the scalar
conservation law $\partial_t u + \partial_x (a u) = 0$. -/
theorem isClassicalConservationSolution_of_isJinXinSolution_eq {a ε : ℝ} (hε : 0 < ε)
    {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} (hsol : IsJinXinSolution a ε I Ω U)
    (heq : ∀ q, jinXinSource a ε (U q) = 0) :
    TauCeti.PDE.IsClassicalConservationSolution (fun z ↦ a * z) I Ω (fun q ↦ U q 0) := by
  have hU : ∀ q, U q = ![U q 0, a * U q 0] := fun q ↦ by
    ext i; fin_cases i
    · exact rfl
    · exact (jinXinSource_eq_zero_iff hε).mp (heq q)
  refine (isJinXinSolution_rowZero_equilibrium_iff (ε := ε) hU).mp fun t ht x hx ↦ ?_
  simpa using (isClassicalBalanceSolution_iff_component.mp hsol) 0 t ht x hx

/-- Exact exponential-mode wave for the full Jin–Xin system with mode velocity parameter `γ`. -/
def jinXinExpMode (a ε γ : ℝ) (q : ℝ × ℝ) : Fin 2 → ℝ :=
  let β := (γ - a) / (ε * (γ ^ 2 - 1)); let α := β * γ
  ![Real.exp (-α * q.1 + β * q.2), γ * Real.exp (-α * q.1 + β * q.2)]

theorem jinXinExpMode_def (a ε γ : ℝ) :
    jinXinExpMode a ε γ = fun q ↦
      let β := (γ - a) / (ε * (γ ^ 2 - 1)); let α := β * γ
      ![Real.exp (-α * q.1 + β * q.2), γ * Real.exp (-α * q.1 + β * q.2)] := (rfl)

@[simp, grind =] theorem jinXinExpMode_apply (a ε γ : ℝ) (q : ℝ × ℝ) :
    jinXinExpMode a ε γ q =
      ![Real.exp (-((γ - a) / (ε * (γ ^ 2 - 1)) * γ) * q.1 +
          (γ - a) / (ε * (γ ^ 2 - 1)) * q.2),
        γ * Real.exp (-((γ - a) / (ε * (γ ^ 2 - 1)) * γ) * q.1 +
          (γ - a) / (ε * (γ ^ 2 - 1)) * q.2)] := (rfl)

/-- Smoothness (`C^∞`) of `jinXinExpMode a ε γ` on `ℝ × ℝ`. -/
theorem contDiff_jinXinExpMode (a ε γ : ℝ) : ContDiff ℝ ⊤ (jinXinExpMode a ε γ) := by
  rw [jinXinExpMode_def, contDiff_pi]; intro i
  let β := (γ - a) / (ε * (γ ^ 2 - 1)); let α := β * γ
  have hexp : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.exp (-α * q.1 + β * q.2)) :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).exp
  fin_cases i
  · exact hexp
  · exact contDiff_const.mul hexp

/-- For any `ε ≠ 0` and `γ ^ 2 ≠ 1`, `jinXinExpMode a ε γ` solves the full Jin–Xin system on
`ℝ × ℝ`. -/
theorem isJinXinSolution_jinXinExpMode {a ε γ : ℝ} (hε : ε ≠ 0) (hγ : γ ^ 2 ≠ 1) :
    IsJinXinSolution a ε univ univ (jinXinExpMode a ε γ) := by
  apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
  let β := (γ - a) / (ε * (γ ^ 2 - 1)); let α := β * γ; let e := Real.exp (-α * t + β * x)
  have ht_arg : HasDerivAt (fun τ ↦ -α * τ + β * x) (-α) t := by
    simpa using (((hasDerivAt_id t).const_mul (-α)).add_const (β * x))
  have hx_arg : HasDerivAt (fun y ↦ -α * t + β * y) β x := by
    simpa using (((hasDerivAt_id x).const_mul β).const_add (-α * t))
  have ht_exp := hasDerivAt_eq ht_arg.exp (by ring : Real.exp (-α * t + β * x) * -α = -α * e)
  have hx_exp := hasDerivAt_eq hx_arg.exp (by ring : Real.exp (-α * t + β * x) * β = β * e)
  refine ⟨![-α * e, γ * (-α * e)], ![γ * (β * e), β * e],
    hasDerivAt_vec2 (by simpa [jinXinExpMode_apply] using ht_exp)
      (by simpa [jinXinExpMode_apply] using ht_exp.const_mul γ),
    hasDerivAt_vec2 (by simpa [jinXinFlux_zero, jinXinExpMode_apply] using hx_exp.const_mul γ)
      (by simpa [jinXinFlux_one, jinXinExpMode_apply] using hx_exp), ?_⟩
  have hγ1 : γ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; match i with
  | 0 => simp only [Pi.add_apply, Matrix.cons_val_zero, jinXinSource_zero]; dsimp only [α]; ring
  | 1 =>
    have he0 : jinXinExpMode a ε γ (t, x) 0 = e := by rw [jinXinExpMode_def]; rfl
    have he1 : jinXinExpMode a ε γ (t, x) 1 = γ * e := by rw [jinXinExpMode_def]; rfl
    rw [Pi.add_apply, jinXinSource_one, he0, he1]; dsimp only [α, β]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hε, hγ1]; ring

/-- **Non-vacuity witness for the full Jin–Xin system**: for every `|a| < 1` and `ε > 0`, there
exists a global `C^∞`, positive-density, non-constant solution of the full $2 \times 2$ Jin–Xin
system. -/
theorem exists_nonconstant_isJinXinSolution {a ε : ℝ} (ha : |a| < 1) (hε : 0 < ε) :
    ∃ U : ℝ × ℝ → Fin 2 → ℝ, ContDiff ℝ ⊤ U ∧ IsJinXinSolution a ε univ univ U ∧
      U (0, 1) ≠ U (0, 0) ∧ ∀ t x, 0 < U (t, x) 0 := by
  have ha' : -1 < a ∧ a < 1 := abs_lt.mp ha; let γ : ℝ := (a + 1) / 2
  have hγ_sq : γ ^ 2 ≠ 1 := by dsimp [γ]; nlinarith
  let β : ℝ := (γ - a) / (ε * (γ ^ 2 - 1))
  have hβ_neg : β < 0 := div_neg_of_pos_of_neg (by dsimp [γ]; linarith)
    (mul_neg_of_pos_of_neg hε (by dsimp [γ]; nlinarith))
  refine ⟨jinXinExpMode a ε γ, contDiff_jinXinExpMode a ε γ,
    isJinXinSolution_jinXinExpMode hε.ne' hγ_sq, ?_,
    fun t x ↦ by simp [jinXinExpMode_apply, Real.exp_pos]⟩
  intro hEq; have h0 := congr_fun hEq 0
  simp only [jinXinExpMode_apply, mul_zero, zero_add, mul_one, Matrix.cons_val_zero,
    Real.exp_zero] at h0
  exact (Real.exp_lt_one_iff.mpr hβ_neg).ne h0

/-- Non-tautology check: a constant state off equilibrium fails the Jin–Xin system. -/
theorem not_isJinXinSolution_const_off_equilibrium {a ε : ℝ} (hε : 0 < ε) :
    ¬ IsJinXinSolution a ε univ univ (fun _ ↦ ![1, a + 1]) := by
  intro hsol; have h1 := (isJinXinSolution_iff_pde.mp hsol).2 0 (mem_univ 0) 0 (mem_univ 0)
  have hzero : ∀ (c : ℝ), deriv (fun _ : ℝ ↦ c) 0 = 0 := fun c ↦ (hasDerivAt_const 0 c).deriv
  have hEq := h1.2.2; rw [hzero, hzero] at hEq
  have hne : -((a + 1 - a * 1) / ε) ≠ 0 := by
    simp only [mul_one, add_sub_cancel_left, neg_ne_zero]; exact div_ne_zero one_ne_zero hε.ne'
  exact hne (by simpa using hEq.symm)
end JinXinModel

/-! ### 3. Shallow Water Model with Stiff Relaxation (Section 2.2) -/

section ShallowWaterModel

/-- Flux vector $F(U) = [hu, (hu)^2 / h + \frac{1}{2} h^2]^T$ for shallow water ($U = [h, hu]^T$).
-/
def shallowWaterFlux (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 1, U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 ^ 2]
/-- Unscaled relaxation source $g(U) = [0, -(hu - \frac{1}{2} h^2)]^T$ for shallow water. -/
def shallowWaterRelaxSource (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, -(U 1 - (1 / 2 : ℝ) * U 0 ^ 2)]
/-- Stiff shallow water relaxation source $S(U, \varepsilon) = \varepsilon^{-1} g(U)$. -/
def shallowWaterSource (ε : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ := ε⁻¹ • shallowWaterRelaxSource U

section
variable (ε : ℝ) (U : Fin 2 → ℝ)
theorem shallowWaterFlux_def :
    shallowWaterFlux U = ![U 1, U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 ^ 2] := (rfl)
theorem shallowWaterRelaxSource_def :
    shallowWaterRelaxSource U = ![0, -(U 1 - (1 / 2 : ℝ) * U 0 ^ 2)] := (rfl)
theorem shallowWaterSource_def : shallowWaterSource ε U = ε⁻¹ • shallowWaterRelaxSource U := (rfl)
@[simp, grind =] theorem shallowWaterFlux_zero : shallowWaterFlux U 0 = U 1 := (rfl)
@[simp, grind =] theorem shallowWaterFlux_one :
    shallowWaterFlux U 1 = U 1 ^ 2 / U 0 + (1 / 2 : ℝ) * U 0 ^ 2 := (rfl)
@[simp, grind =] theorem shallowWaterRelaxSource_zero : shallowWaterRelaxSource U 0 = 0 := (rfl)
@[simp, grind =] theorem shallowWaterRelaxSource_one :
    shallowWaterRelaxSource U 1 = -(U 1 - (1 / 2 : ℝ) * U 0 ^ 2) := (rfl)
@[simp, grind =] theorem shallowWaterSource_zero : shallowWaterSource ε U 0 = 0 := by
  simp [shallowWaterSource_def]
@[simp, grind =] theorem shallowWaterSource_one :
    shallowWaterSource ε U 1 = ε⁻¹ * -(U 1 - (1 / 2 : ℝ) * U 0 ^ 2) := (rfl)
end

/-- Classical solution of the 1D shallow water system (`0 < U (t, x) 0` on `I × Ω`). -/
def IsShallowWaterSolution (ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 2 → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ∧
    IsClassicalBalanceSolution shallowWaterFlux (shallowWaterSource ε) I Ω U

theorem isShallowWaterSolution_def (ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 2 → ℝ) :
    IsShallowWaterSolution ε I Ω U = ((∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ∧
      IsClassicalBalanceSolution shallowWaterFlux (shallowWaterSource ε) I Ω U) := (rfl)
@[simp, grind =]
theorem isShallowWaterSolution_iff {ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} :
    IsShallowWaterSolution ε I Ω U ↔ (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ∧
      IsClassicalBalanceSolution shallowWaterFlux (shallowWaterSource ε) I Ω U := (Iff.rfl)
/-- Domain monotonicity for classical shallow water solutions. -/
theorem IsShallowWaterSolution.mono {ε : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsShallowWaterSolution ε I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsShallowWaterSolution ε I₁ Ω₁ U :=
  ⟨fun t ht x hx ↦ h.1 t (hI ht) x (hΩ hx), h.2.mono hI hΩ⟩
/-- Strict water-height positivity projection for a classical shallow water solution. -/
theorem IsShallowWaterSolution.height_pos {ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsShallowWaterSolution ε I Ω U) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    0 < U (t, x) 0 := h.1 t ht x hx

/-- Explicit PDE characterization of `IsShallowWaterSolution`. -/
theorem isShallowWaterSolution_iff_pde {ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} :
    IsShallowWaterSolution ε I Ω U ↔
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ U (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ
          (fun y ↦ U (t, y) 1 ^ 2 / U (t, y) 0 + (1 / 2 : ℝ) * U (t, y) 0 ^ 2) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t +
          deriv (fun y ↦ U (t, y) 1 ^ 2 / U (t, y) 0 + (1 / 2 : ℝ) * U (t, y) 0 ^ 2) x =
          -(U (t, x) 1 - (1 / 2 : ℝ) * U (t, x) 0 ^ 2) / ε) := by
  rw [isShallowWaterSolution_iff, isClassicalBalanceSolution_iff_component]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩, ?_⟩
  · simpa [shallowWaterFlux_zero, shallowWaterSource_zero] using h 0 t ht x hx
  · simpa [shallowWaterFlux_one, shallowWaterSource_one, div_eq_mul_inv, mul_comm] using
      h 1 t ht x hx
  · rintro ⟨h0, h1⟩ i t ht x hx; fin_cases i
    · simpa [shallowWaterFlux_zero, shallowWaterSource_zero] using h0 t ht x hx
    · simpa [shallowWaterFlux_one, shallowWaterSource_one, div_eq_mul_inv, mul_comm] using
        h1 t ht x hx

/-- Flux Jacobian matrix of `shallowWaterFlux`. -/
def shallowWaterJacobian (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![U 0 - U 1 ^ 2 / U 0 ^ 2, 2 * U 1 / U 0]]
theorem shallowWaterJacobian_def (U : Fin 2 → ℝ) :
    shallowWaterJacobian U =
      Matrix.of ![![0, 1], ![U 0 - U 1 ^ 2 / U 0 ^ 2, 2 * U 1 / U 0]] := (rfl)
@[simp, grind =] theorem shallowWaterJacobian_apply (U : Fin 2 → ℝ) (i j : Fin 2) :
    shallowWaterJacobian U i j =
      ![![0, 1], ![U 0 - U 1 ^ 2 / U 0 ^ 2, 2 * U 1 / U 0]] i j := (rfl)

/-- Exact Fréchet derivative of `shallowWaterFlux` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_shallowWaterFlux {U : Fin 2 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt shallowWaterFlux
      (Matrix.toLin' (shallowWaterJacobian U)).toContinuousLinearMap U := by
  have h0 := (proj2 0).hasFDerivAt (x := U); have h1 := (proj2 1).hasFDerivAt (x := U)
  have hinv := hasFDerivAt_eq_of_apply ((hasFDerivAt_inv hU).comp U h0)
    (fun v ↦ by simp [proj2, mul_comm]) (g' := (-(U 0 ^ 2)⁻¹) • proj2 0)
  have hnum := hasFDerivAt_eq_of_apply (h1.pow 2) (fun v ↦ by simp [proj2])
    (g' := (2 * U 1) • proj2 1)
  have hquot : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 ^ 2 / q 0)
      ((U 1 ^ 2) • ((-(U 0 ^ 2)⁻¹) • proj2 0) + (U 0)⁻¹ • ((2 * U 1) • proj2 1)) U := by
    rw [show (fun q : Fin 2 → ℝ ↦ q 1 ^ 2 / q 0) = fun q ↦ q 1 ^ 2 * (q 0)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]; exact hnum.mul hinv
  have hgrav := hasFDerivAt_eq_of_apply ((h0.pow 2).const_mul (1 / 2 : ℝ))
    (fun v ↦ by simp [proj2]) (g' := (1 / 2 : ℝ) • ((2 * U 0) • proj2 0))
  have hpi : HasFDerivAt shallowWaterFlux (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
      | 0 => proj2 1
      | 1 => ((U 1 ^ 2) • ((-(U 0 ^ 2)⁻¹) • proj2 0) + (U 0)⁻¹ • ((2 * U 1) • proj2 1)) +
          (1 / 2 : ℝ) • ((2 * U 0) • proj2 0)) U := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h1
    · exact hquot.add hgrav
  refine hasFDerivAt_eq_of_apply hpi fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]; ext i; match i with
  | 0 => simp [shallowWaterJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj2]
  | 1 =>
    simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, shallowWaterJacobian_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hU]; ring

private lemma shallowWaterJacobian_mulVec_eigen_aux {U : Fin 2 → ℝ} (h0 : 0 < U 0) (s : ℝ)
    (hs : s ^ 2 = U 0) :
    shallowWaterJacobian U *ᵥ ![1, U 1 / U 0 + s] = (U 1 / U 0 + s) • ![1, U 1 / U 0 + s] := by
  have hne : U 0 ≠ 0 := h0.ne'; ext i; match i with
  | 0 => simp [shallowWaterJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | 1 =>
    simp only [shallowWaterJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]; rw [← hs]; ring

/-- Right eigenvector `![1, U 1 / U 0 + √(U 0)]` of `shallowWaterJacobian U` for `0 < U 0`. -/
theorem shallowWaterJacobian_mulVec_pos {U : Fin 2 → ℝ} (h0 : 0 < U 0) :
    shallowWaterJacobian U *ᵥ ![1, U 1 / U 0 + Real.sqrt (U 0)] =
      (U 1 / U 0 + Real.sqrt (U 0)) • ![1, U 1 / U 0 + Real.sqrt (U 0)] :=
  shallowWaterJacobian_mulVec_eigen_aux h0 (Real.sqrt (U 0)) (Real.sq_sqrt h0.le)

/-- Right eigenvector `![1, U 1 / U 0 - √(U 0)]` of `shallowWaterJacobian U` for `0 < U 0`. -/
theorem shallowWaterJacobian_mulVec_neg {U : Fin 2 → ℝ} (h0 : 0 < U 0) :
    shallowWaterJacobian U *ᵥ ![1, U 1 / U 0 - Real.sqrt (U 0)] =
      (U 1 / U 0 - Real.sqrt (U 0)) • ![1, U 1 / U 0 - Real.sqrt (U 0)] := by
  simpa [sub_eq_add_neg] using
    shallowWaterJacobian_mulVec_eigen_aux h0 (-Real.sqrt (U 0)) (by simp [Real.sq_sqrt h0.le])

/-- Linear independence of `![1, U 1 / U 0 ± √(U 0)]` whenever `0 < U 0`. -/
theorem linearIndependent_shallowWaterEigenvectors {U : Fin 2 → ℝ} (h0 : 0 < U 0) :
    LinearIndependent ℝ
      ![ (![1, U 1 / U 0 + Real.sqrt (U 0)] : Fin 2 → ℝ),
         ![1, U 1 / U 0 - Real.sqrt (U 0)] ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum0 : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hc 0
  have hsum1 : c 0 * (U 1 / U 0 + Real.sqrt (U 0)) + c 1 * (U 1 / U 0 - Real.sqrt (U 0)) = 0 := by
    simpa [Fin.sum_univ_two] using congr_fun hc 1
  have hc1 : c 1 = -c 0 := by linarith
  have hsqrt : 2 * Real.sqrt (U 0) * c 0 = 0 := by rw [hc1] at hsum1; linarith
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp hsqrt).resolve_left (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr h0).ne')
  have hc1' : c 1 = 0 := by linarith
  intro i; fin_cases i <;> simp [hc0, hc1']

/-- Equilibrium manifold of the shallow water source (`0 < ε`):
`shallowWaterSource ε U = 0 ↔ U 1 = U 0 ^ 2 / 2`. -/
theorem shallowWaterSource_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {U : Fin 2 → ℝ} :
    shallowWaterSource ε U = 0 ↔ U 1 = U 0 ^ 2 / 2 := by
  constructor
  · intro h; have h1 := congr_fun h 1
    simp only [shallowWaterSource_one, Pi.zero_apply, mul_eq_zero, inv_eq_zero, neg_eq_zero,
      sub_eq_zero] at h1
    linarith [h1.resolve_left hε.ne']
  · intro h; ext i; match i with
    | 0 => simp
    | 1 =>
      rw [shallowWaterSource_one, Pi.zero_apply, mul_eq_zero, inv_eq_zero, neg_eq_zero, sub_eq_zero]
      right; linarith

/-- Equilibrium reduction of the shallow water model: if `U q = ![h q, (1 / 2) * h q ^ 2]`,
row 0 of `IsShallowWaterSolution` holds iff
`TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux I Ω h`. -/
theorem isShallowWaterSolution_rowZero_equilibrium_iff {ε : ℝ} {I Ω : Set ℝ}
    {h : ℝ × ℝ → ℝ} {U : ℝ × ℝ → Fin 2 → ℝ} (hU : ∀ q, U q = ![h q, (1 / 2 : ℝ) * h q ^ 2]) :
    (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
      DifferentiableAt ℝ (fun y ↦ shallowWaterFlux (U (t, y)) 0) x ∧
      deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ shallowWaterFlux (U (t, y)) 0) x =
        shallowWaterSource ε (U (t, x)) 0) ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux I Ω h := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  have ht_eq : (fun τ ↦ U (τ, x) 0) = fun τ ↦ h (τ, x) := funext fun τ ↦ by rw [hU]; rfl
  have hx_eq : (fun y ↦ shallowWaterFlux (U (t, y)) 0) =
      fun y ↦ TauCeti.PDE.burgersFlux (h (t, y)) :=
    funext fun y ↦ by rw [shallowWaterFlux_zero, hU, TauCeti.PDE.burgersFlux_apply]; rfl
  simp only [ht_eq, hx_eq, shallowWaterSource_zero]

/-- Forward reduction from an equilibrium shallow water solution to Burgers' conservation law. -/
theorem isClassicalConservationSolution_burgersFlux_of_isShallowWaterSolution_eq {ε : ℝ}
    (hε : 0 < ε) {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 2 → ℝ}
    (hsol : IsShallowWaterSolution ε I Ω U) (heq : ∀ q, shallowWaterSource ε (U q) = 0) :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux I Ω (fun q ↦ U q 0) := by
  have hU : ∀ q, U q = ![U q 0, (1 / 2 : ℝ) * U q 0 ^ 2] := fun q ↦ by
    ext i; match i with
    | 0 => rfl
    | 1 =>
      change U q 1 = (1 / 2 : ℝ) * U q 0 ^ 2
      linarith [(shallowWaterSource_eq_zero_iff hε).mp (heq q)]
  exact (isShallowWaterSolution_rowZero_equilibrium_iff (ε := ε) hU).mp fun t ht x hx ↦
    (isClassicalBalanceSolution_iff_component.mp hsol.2) 0 t ht x hx

/-- Spatially homogeneous relaxing shallow water state. -/
def shallowWaterRelaxingState (h₀ c ε : ℝ) (q : ℝ × ℝ) : Fin 2 → ℝ :=
  ![h₀, (1 / 2 : ℝ) * h₀ ^ 2 + c * Real.exp (-q.1 / ε)]
theorem shallowWaterRelaxingState_def (h₀ c ε : ℝ) :
    shallowWaterRelaxingState h₀ c ε = fun q ↦
      ![h₀, (1 / 2 : ℝ) * h₀ ^ 2 + c * Real.exp (-q.1 / ε)] := (rfl)
@[simp, grind =] theorem shallowWaterRelaxingState_zero (h₀ c ε : ℝ) (q : ℝ × ℝ) :
    shallowWaterRelaxingState h₀ c ε q 0 = h₀ := (rfl)
@[simp, grind =] theorem shallowWaterRelaxingState_one (h₀ c ε : ℝ) (q : ℝ × ℝ) :
    shallowWaterRelaxingState h₀ c ε q 1 = (1 / 2 : ℝ) * h₀ ^ 2 + c * Real.exp (-q.1 / ε) := (rfl)

/-- Positive non-vacuity and non-equilibrium witness for `IsShallowWaterSolution`. -/
theorem isShallowWaterSolution_shallowWaterRelaxingState {h₀ c ε : ℝ} (hh₀ : 0 < h₀)
    (hε : 0 < ε) :
    IsShallowWaterSolution ε univ univ (shallowWaterRelaxingState h₀ c ε) ∧
      (c ≠ 0 →
        shallowWaterRelaxingState h₀ c ε (ε, 0) ≠ shallowWaterRelaxingState h₀ c ε (0, 0)) := by
  refine ⟨⟨fun _ _ _ _ ↦ by simpa [shallowWaterRelaxingState_zero] using hh₀, ?_⟩, fun hc hEq ↦ ?_⟩
  · apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
    have hlin : HasDerivAt (fun τ ↦ -τ / ε) (-(ε⁻¹)) t := by
      simpa [neg_div, div_eq_mul_inv] using ((hasDerivAt_id t).neg.div_const ε)
    have hm := ((hasDerivAt_eq hlin.exp (by ring : Real.exp (-t / ε) * -(ε⁻¹) =
      -(ε⁻¹) * Real.exp (-t / ε))).const_mul c).const_add ((1 / 2 : ℝ) * h₀ ^ 2)
    refine ⟨![0, c * (-(ε⁻¹) * Real.exp (-t / ε))], ![0, 0],
      hasDerivAt_vec2 (by simpa [shallowWaterRelaxingState_zero] using hasDerivAt_const t h₀)
        (by simpa [shallowWaterRelaxingState_one] using hm),
      hasDerivAt_vec2
        (by simpa [shallowWaterFlux_zero, shallowWaterRelaxingState_one] using
          hasDerivAt_const x _)
        (by simpa [shallowWaterFlux_one, shallowWaterRelaxingState_zero,
          shallowWaterRelaxingState_one] using hasDerivAt_const x _), ?_⟩
    ext i; fin_cases i <;> simp [shallowWaterRelaxingState_zero, shallowWaterRelaxingState_one]
    ring
  · have h1 := congr_fun hEq 1
    simp only [shallowWaterRelaxingState_one, neg_zero, zero_div, Real.exp_zero, mul_one] at h1
    rw [show -ε / ε = -1 by field_simp [hε.ne']] at h1
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact hlt.ne (mul_left_cancel₀ hc (by simpa using h1))

/-- Positive space–time varying exact Burgers equilibrium witness `(1 + x) / (1 + t)` on
`(0, ∞) × (0, ∞)` satisfying the equilibrium Burgers law and row 0 of `IsShallowWaterSolution`. -/
theorem isShallowWaterSolution_rowZero_burgers_witness (ε : ℝ) :
    let h : ℝ × ℝ → ℝ := fun q ↦ (1 + q.2) / (1 + q.1)
    let U : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ ![h q, (1 / 2 : ℝ) * h q ^ 2]
    (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ), 0 < U (t, x) 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ shallowWaterFlux (U (t, y)) 0) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ shallowWaterFlux (U (t, y)) 0) x =
          shallowWaterSource ε (U (t, x)) 0) ∧
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux (Ioi 0) (Ioi 0) h := by
  intro h U
  have hburg : TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Ioi 0) (Ioi 0) h := by
    rw [TauCeti.PDE.isClassicalConservationSolution_iff]; intro t ht x hx
    have ht1 : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hdt : HasDerivAt (fun τ ↦ (1 + x) / (1 + τ)) (-(1 + x) / (1 + t) ^ 2) t := by
      simpa [div_eq_mul_inv] using hasDerivAt_eq
        (((hasDerivAt_inv ht1).comp t ((hasDerivAt_id t).const_add 1)).const_mul (1 + x)) (by ring)
    have hdx_h : HasDerivAt (fun y ↦ (1 + y) / (1 + t)) (1 / (1 + t)) x := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id x).const_add 1).div_const (1 + t))
    have hdx : HasDerivAt (fun y ↦ TauCeti.PDE.burgersFlux ((1 + y) / (1 + t)))
        ((1 + x) / (1 + t) ^ 2) x := by
      simp_rw [TauCeti.PDE.burgersFlux_apply]
      refine hasDerivAt_eq ((hdx_h.pow 2).const_mul (1 / 2 : ℝ)) ?_; norm_num; field_simp [ht1]
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩; rw [hdt.deriv, hdx.deriv]; ring
  exact ⟨fun t ht x hx ↦ div_pos (by linarith [mem_Ioi.mp hx]) (by linarith [mem_Ioi.mp ht]),
    (isShallowWaterSolution_rowZero_equilibrium_iff (ε := ε) fun _ ↦ rfl).mpr hburg, hburg⟩

/-- Non-tautology check: zero state fails `IsShallowWaterSolution`. -/
theorem not_isShallowWaterSolution_zero (ε : ℝ) : ¬ IsShallowWaterSolution ε univ univ 0 :=
  fun h ↦ lt_irrefl 0 (h.1 0 (mem_univ 0) 0 (mem_univ 0))
end ShallowWaterModel

end
end Papers.arxiv_2510_08134
