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

public import Papers.arxiv_2510_08134.BalanceLaws
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Broadwell Relaxation Model (`arXiv:2510.08134`, Section 2.3)

Formalization of Section 2.3 (Broadwell Model) of S. Sahu, E. Macca, and R. Samala,
*Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term*
(`manuscript.tex`), under standard Lean axioms.

## Main declarations

- **Broadwell system**: `broadwellFlux`, `broadwellRelaxSource`, `broadwellSource`,
  `IsBroadwellSolution`, `IsBroadwellSolution.mono`, `isBroadwellSolution_iff_pde`.
- **Jacobian & eigenstructure**: `broadwellJacobian`, `hasFDerivAt_broadwellFlux`,
  `broadwellJacobian_mulVec_zero`, `broadwellJacobian_mulVec_pos`, `broadwellJacobian_mulVec_neg`,
  `linearIndependent_broadwellEigenvectors`.
- **Equilibrium limit & witnesses**: `broadwellSource_eq_zero_iff`, `broadwellEqFlux`,
  `IsBroadwellEqSolution`, `isBroadwellEqSolution_of_isBroadwellSolution_equilibrium`,
  `isBroadwellEqSolution_iff_broadwell_rows`, `broadwellWave`, `broadwellEqWave`,
  `isBroadwellSolution_broadwellWave`, `isBroadwellEqSolution_broadwellEqWave`,
  `broadwellRelaxingState`, `isBroadwellSolution_broadwellRelaxingState`,
  `not_isBroadwellEqSolution_zero_density`.

## Source correspondence

- `manuscript.tex`, Section 2.3
  (`\eqref{Broadwell_model}`, `\eqref{B_W_relax}`).
-/

public section

namespace Papers.arxiv_2510_08134
noncomputable section
open Set Matrix

private abbrev proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
private lemma hasFDerivAt_eq_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' x :=
  (ContinuousLinearMap.ext h) ▸ hf
private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b s : ℝ} (hf : HasDerivAt f a s) (h : a = b) :
    HasDerivAt f b s := h ▸ hf
private lemma hasDerivAt_vec3 {f : ℝ → Fin 3 → ℝ} {a0 a1 a2 s : ℝ}
    (h0 : HasDerivAt (fun r ↦ f r 0) a0 s) (h1 : HasDerivAt (fun r ↦ f r 1) a1 s)
    (h2 : HasDerivAt (fun r ↦ f r 2) a2 s) : HasDerivAt f ![a0, a1, a2] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption

/-! ### 1. Broadwell Flux, Source, and Classical Solutions -/

section BroadwellModel

/-- Flux vector $F(U) = [m, z, m]^T$ for the 1D Broadwell model with $U = [\rho, m, z]^T$. -/
def broadwellFlux (U : Fin 3 → ℝ) : Fin 3 → ℝ := ![U 1, U 2, U 1]
/-- Unscaled relaxation source $g(U) = [0, 0, \frac{1}{2}(\rho^2 + m^2 - 2\rho z)]^T$ for
Broadwell. -/
def broadwellRelaxSource (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, (U 0 ^ 2 + U 1 ^ 2 - 2 * U 0 * U 2) / 2]
/-- Stiff Broadwell relaxation source
$S(U, \varepsilon) = \frac{1}{2\varepsilon}[0, 0, \rho^2 + m^2 - 2\rho z]^T$. -/
def broadwellSource (ε : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := ε⁻¹ • broadwellRelaxSource U

section
variable (ε : ℝ) (U : Fin 3 → ℝ)
theorem broadwellFlux_def : broadwellFlux U = ![U 1, U 2, U 1] := (rfl)
theorem broadwellRelaxSource_def :
    broadwellRelaxSource U = ![0, 0, (U 0 ^ 2 + U 1 ^ 2 - 2 * U 0 * U 2) / 2] := (rfl)
theorem broadwellSource_def : broadwellSource ε U = ε⁻¹ • broadwellRelaxSource U := (rfl)
@[simp, grind =] theorem broadwellFlux_zero : broadwellFlux U 0 = U 1 := (rfl)
@[simp, grind =] theorem broadwellFlux_one : broadwellFlux U 1 = U 2 := (rfl)
@[simp, grind =] theorem broadwellFlux_two : broadwellFlux U 2 = U 1 := (rfl)
@[simp, grind =] theorem broadwellRelaxSource_zero : broadwellRelaxSource U 0 = 0 := (rfl)
@[simp, grind =] theorem broadwellRelaxSource_one : broadwellRelaxSource U 1 = 0 := (rfl)
@[simp, grind =] theorem broadwellRelaxSource_two :
    broadwellRelaxSource U 2 = (U 0 ^ 2 + U 1 ^ 2 - 2 * U 0 * U 2) / 2 := (rfl)
@[simp, grind =] theorem broadwellSource_zero :
    broadwellSource ε U 0 = 0 := by simp [broadwellSource_def]
@[simp, grind =] theorem broadwellSource_one :
    broadwellSource ε U 1 = 0 := by simp [broadwellSource_def]
@[simp, grind =] theorem broadwellSource_two :
    broadwellSource ε U 2 = ε⁻¹ * ((U 0 ^ 2 + U 1 ^ 2 - 2 * U 0 * U 2) / 2) := (rfl)
end

/-- Classical solution of the 1D Broadwell balance-law system on `I × Ω`. -/
def IsBroadwellSolution (ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  IsClassicalBalanceSolution broadwellFlux (broadwellSource ε) I Ω U

theorem isBroadwellSolution_def (ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) :
    IsBroadwellSolution ε I Ω U =
      IsClassicalBalanceSolution broadwellFlux (broadwellSource ε) I Ω U := (rfl)
@[simp, grind =]
theorem isBroadwellSolution_iff {ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} :
    IsBroadwellSolution ε I Ω U ↔
      IsClassicalBalanceSolution broadwellFlux (broadwellSource ε) I Ω U := (Iff.rfl)
/-- Domain monotonicity for classical Broadwell solutions. -/
theorem IsBroadwellSolution.mono {ε : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (h : IsBroadwellSolution ε I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsBroadwellSolution ε I₁ Ω₁ U := IsClassicalBalanceSolution.mono h hI hΩ

/-- Explicit three-equation PDE characterization of `IsBroadwellSolution`. -/
theorem isBroadwellSolution_iff_pde {ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} :
    IsBroadwellSolution ε I Ω U ↔
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ U (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 2) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ U (t, y) 2) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 2) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 2) t + deriv (fun y ↦ U (t, y) 1) x =
          (U (t, x) 0 ^ 2 + U (t, x) 1 ^ 2 - 2 * U (t, x) 0 * U (t, x) 2) / (2 * ε)) := by
  rw [isBroadwellSolution_iff, isClassicalBalanceSolution_iff_component]; constructor
  · intro h; exact ⟨fun t ht x hx ↦ by simpa using h 0 t ht x hx,
      fun t ht x hx ↦ by simpa using h 1 t ht x hx,
      fun t ht x hx ↦ by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h 2 t ht x hx⟩
  · rintro ⟨h0, h1, h2⟩ i t ht x hx; fin_cases i
    · simpa using h0 t ht x hx
    · simpa using h1 t ht x hx
    · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2 t ht x hx

/-! ### 2. Flux Jacobian and Hyperbolic Eigenstructure -/

/-- Flux Jacobian matrix of `broadwellFlux`. -/
def broadwellJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]]
theorem broadwellJacobian_def :
    broadwellJacobian = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]] := (rfl)
@[simp, grind =] theorem broadwellJacobian_apply (i j : Fin 3) :
    broadwellJacobian i j = ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]] i j := (rfl)

/-- Exact Fréchet derivative of `broadwellFlux` at any state `U : Fin 3 → ℝ`. -/
theorem hasFDerivAt_broadwellFlux (U : Fin 3 → ℝ) :
    HasFDerivAt broadwellFlux (Matrix.toLin' broadwellJacobian).toContinuousLinearMap U := by
  have hpi : HasFDerivAt broadwellFlux (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
      | 0 => proj3 1 | 1 => proj3 2 | 2 => proj3 1) U := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> exact (proj3 _).hasFDerivAt
  refine hasFDerivAt_eq_of_apply hpi fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]; ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, proj3]

/-- Right eigenvector `![1, 0, 0]` of `broadwellJacobian` with eigenvalue `0`. -/
theorem broadwellJacobian_mulVec_zero :
    broadwellJacobian *ᵥ (![1, 0, 0] : Fin 3 → ℝ) = (0 : ℝ) • ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Right eigenvector `![1, 1, 1]` of `broadwellJacobian` with eigenvalue `+1`. -/
theorem broadwellJacobian_mulVec_pos :
    broadwellJacobian *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • ![1, 1, 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Right eigenvector `![1, -1, 1]` of `broadwellJacobian` with eigenvalue `-1`. -/
theorem broadwellJacobian_mulVec_neg :
    broadwellJacobian *ᵥ (![1, -1, 1] : Fin 3 → ℝ) = (-1 : ℝ) • ![1, -1, 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Linear independence of `![1, 0, 0]`, `![1, 1, 1]`, and `![1, -1, 1]`. -/
theorem linearIndependent_broadwellEigenvectors :
    LinearIndependent ℝ ![ (![1, 0, 0] : Fin 3 → ℝ), ![1, 1, 1], ![1, -1, 1] ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : c 0 + c 1 + c 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using congr_fun hc 0
  have h1 : c 1 - c 2 = 0 := by simpa [Fin.sum_univ_three, sub_eq_add_neg] using congr_fun hc 1
  have h2 : c 1 + c 2 = 0 := by simpa [Fin.sum_univ_three] using congr_fun hc 2
  intro i; fin_cases i <;> dsimp <;> linarith

/-! ### 3. Equilibrium Manifold and Reduced Conservation System -/

/-- Equilibrium manifold of the Broadwell source (`0 < ε`, `U 0 ≠ 0`):
`broadwellSource ε U = 0 ↔ U 2 = (U 0 ^ 2 + U 1 ^ 2) / (2 * U 0)`. -/
theorem broadwellSource_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) :
    broadwellSource ε U = 0 ↔ U 2 = (U 0 ^ 2 + U 1 ^ 2) / (2 * U 0) := by
  constructor
  · intro h; have h2 := congr_fun h 2
    simp only [broadwellSource_two, Pi.zero_apply, mul_eq_zero, inv_eq_zero, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false] at h2
    have hnum := h2.resolve_left hε.ne'; have h20 : 2 * U 0 ≠ 0 := mul_ne_zero two_ne_zero h0
    field_simp [h20]; linarith
  · intro h; ext i; match i with
    | 0 => simp | 1 => simp
    | 2 =>
      rw [broadwellSource_two, Pi.zero_apply, mul_eq_zero, inv_eq_zero, div_eq_zero_iff]
      right; left; rw [h]; field_simp [mul_ne_zero two_ne_zero h0]; ring

/-- Equilibrium flux $F_{\mathrm{eq}}(\rho, m) = [m, (\rho^2 + m^2)/(2\rho)]^T$ for the reduced
Broadwell equilibrium system. -/
def broadwellEqFlux (W : Fin 2 → ℝ) : Fin 2 → ℝ := ![W 1, (W 0 ^ 2 + W 1 ^ 2) / (2 * W 0)]

section
variable (W : Fin 2 → ℝ)
theorem broadwellEqFlux_def :
    broadwellEqFlux W = ![W 1, (W 0 ^ 2 + W 1 ^ 2) / (2 * W 0)] := (rfl)
@[simp, grind =] theorem broadwellEqFlux_zero : broadwellEqFlux W 0 = W 1 := (rfl)
@[simp, grind =] theorem broadwellEqFlux_one :
    broadwellEqFlux W 1 = (W 0 ^ 2 + W 1 ^ 2) / (2 * W 0) := (rfl)
end

/-- Classical solution of the reduced Broadwell equilibrium system on `I × Ω`, guarded by
`W (t, x) 0 ≠ 0`. -/
def IsBroadwellEqSolution (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, W (t, x) 0 ≠ 0) ∧ IsClassicalConservationSystem broadwellEqFlux I Ω W

theorem isBroadwellEqSolution_def (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) :
    IsBroadwellEqSolution I Ω W = ((∀ t ∈ I, ∀ x ∈ Ω, W (t, x) 0 ≠ 0) ∧
      IsClassicalConservationSystem broadwellEqFlux I Ω W) := (rfl)
@[simp, grind =]
theorem isBroadwellEqSolution_iff {I Ω : Set ℝ} {W : ℝ × ℝ → Fin 2 → ℝ} :
    IsBroadwellEqSolution I Ω W ↔ (∀ t ∈ I, ∀ x ∈ Ω, W (t, x) 0 ≠ 0) ∧
      IsClassicalConservationSystem broadwellEqFlux I Ω W := (Iff.rfl)
/-- Domain monotonicity for classical Broadwell equilibrium solutions. -/
theorem IsBroadwellEqSolution.mono {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {W : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsBroadwellEqSolution I₂ Ω₂ W) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsBroadwellEqSolution I₁ Ω₁ W := ⟨fun t ht x hx ↦ h.1 t (hI ht) x (hΩ hx), h.2.mono hI hΩ⟩

/-- Explicit two-equation PDE characterization of `IsBroadwellEqSolution`. -/
theorem isBroadwellEqSolution_iff_pde {I Ω : Set ℝ} {W : ℝ × ℝ → Fin 2 → ℝ} :
    IsBroadwellEqSolution I Ω W ↔
      (∀ t ∈ I, ∀ x ∈ Ω, W (t, x) 0 ≠ 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ W (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ W (t, y) 1) x ∧
        deriv (fun τ ↦ W (τ, x) 0) t + deriv (fun y ↦ W (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ W (τ, x) 1) t ∧
        DifferentiableAt ℝ
          (fun y ↦ (W (t, y) 0 ^ 2 + W (t, y) 1 ^ 2) / (2 * W (t, y) 0)) x ∧
        deriv (fun τ ↦ W (τ, x) 1) t +
          deriv (fun y ↦ (W (t, y) 0 ^ 2 + W (t, y) 1 ^ 2) / (2 * W (t, y) 0)) x = 0) := by
  rw [isBroadwellEqSolution_iff, isClassicalConservationSystem_iff_component]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun t ht x hx ↦ by simpa using h 0 t ht x hx,
    fun t ht x hx ↦ by simpa using h 1 t ht x hx⟩, ?_⟩
  · rintro ⟨h0, h1⟩ i t ht x hx; fin_cases i
    · simpa using h0 t ht x hx
    · simpa using h1 t ht x hx

/-- Reduction from an equilibrium Broadwell solution (`U 0 ≠ 0` and `broadwellSource ε U = 0`) to
`IsBroadwellEqSolution`. -/
theorem isBroadwellEqSolution_of_isBroadwellSolution_equilibrium {ε : ℝ} (hε : 0 < ε)
    {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsBroadwellSolution ε I Ω U)
    (h0 : ∀ q, U q 0 ≠ 0) (heq : ∀ q, broadwellSource ε (U q) = 0) :
    IsBroadwellEqSolution I Ω (fun q ↦ ![U q 0, U q 1]) := by
  refine ⟨fun t _ x _ ↦ h0 (t, x), ?_⟩; rw [isClassicalConservationSystem_iff_component]
  have hcomp := isClassicalBalanceSolution_iff_component.mp hsol
  have hz : ∀ q, U q 2 = (U q 0 ^ 2 + U q 1 ^ 2) / (2 * U q 0) :=
    fun q ↦ (broadwellSource_eq_zero_iff hε (h0 q)).mp (heq q)
  intro i t ht x hx; fin_cases i
  · simpa using hcomp 0 t ht x hx
  · have h2eq : ∀ q, broadwellEqFlux ![U q 0, U q 1] 1 = U q 2 := fun q ↦ by simp [hz q]
    simpa [h2eq] using hcomp 1 t ht x hx

/-- Equivalence between the first two rows of an equilibrium Broadwell field and
`IsBroadwellEqSolution`. -/
theorem isBroadwellEqSolution_iff_broadwell_rows {ε : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (hU : ∀ q, U q = ![W q 0, W q 1, (W q 0 ^ 2 + W q 1 ^ 2) / (2 * W q 0)]) :
    IsBroadwellEqSolution I Ω W ↔
      (∀ t ∈ I, ∀ x ∈ Ω, W (t, x) 0 ≠ 0) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
          DifferentiableAt ℝ (fun y ↦ broadwellFlux (U (t, y)) 0) x ∧
          deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ broadwellFlux (U (t, y)) 0) x =
            broadwellSource ε (U (t, x)) 0) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
          DifferentiableAt ℝ (fun y ↦ broadwellFlux (U (t, y)) 1) x ∧
          deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ broadwellFlux (U (t, y)) 1) x =
            broadwellSource ε (U (t, x)) 1) := by
  rw [isBroadwellEqSolution_iff, isClassicalConservationSystem_iff_component]
  refine and_congr_right fun _ ↦ ?_
  have hr0 : ∀ q, U q 0 = W q 0 := fun q ↦ by rw [hU]; rfl
  have hr1 : ∀ q, U q 1 = W q 1 := fun q ↦ by rw [hU]; rfl
  have hf0 : ∀ q, broadwellFlux (U q) 0 = broadwellEqFlux (W q) 0 := fun q ↦ by simp [hU]
  have hf1 : ∀ q, broadwellFlux (U q) 1 = broadwellEqFlux (W q) 1 := fun q ↦ by simp [hU]
  constructor
  · intro h; exact ⟨fun t ht x hx ↦ by simpa [hr0, hf0] using h 0 t ht x hx,
      fun t ht x hx ↦ by simpa [hr1, hf1] using h 1 t ht x hx⟩
  · rintro ⟨h0, h1⟩ i t ht x hx; fin_cases i
    · simpa [hr0, hf0] using h0 t ht x hx
    · simpa [hr1, hf1] using h1 t ht x hx

/-! ### 4. Explicit Global Witnesses and Non-Tautology Checks -/

/-- Positive traveling-wave solution `![φ (x - t), φ (x - t), φ (x - t)]` with
`φ ξ = 2 + sin ξ` for the Broadwell model. -/
def broadwellWave (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let φ := 2 + Real.sin (q.2 - q.1); ![φ, φ, φ]
/-- Positive traveling-wave solution `![2 + sin (x - t), 2 + sin (x - t)]` for the reduced
Broadwell equilibrium system. -/
def broadwellEqWave (q : ℝ × ℝ) : Fin 2 → ℝ :=
  let φ := 2 + Real.sin (q.2 - q.1); ![φ, φ]

section
variable (q : ℝ × ℝ)
theorem broadwellWave_def :
    broadwellWave = fun q ↦ let φ := 2 + Real.sin (q.2 - q.1); ![φ, φ, φ] := (rfl)
@[simp, grind =] theorem broadwellWave_zero :
    broadwellWave q 0 = 2 + Real.sin (q.2 - q.1) := (rfl)
@[simp, grind =] theorem broadwellWave_one :
    broadwellWave q 1 = 2 + Real.sin (q.2 - q.1) := (rfl)
@[simp, grind =] theorem broadwellWave_two :
    broadwellWave q 2 = 2 + Real.sin (q.2 - q.1) := (rfl)
theorem broadwellEqWave_def :
    broadwellEqWave = fun q ↦ let φ := 2 + Real.sin (q.2 - q.1); ![φ, φ] := (rfl)
@[simp, grind =] theorem broadwellEqWave_zero :
    broadwellEqWave q 0 = 2 + Real.sin (q.2 - q.1) := (rfl)
@[simp, grind =] theorem broadwellEqWave_one :
    broadwellEqWave q 1 = 2 + Real.sin (q.2 - q.1) := (rfl)
end

private lemma broadwellWave_pos (q : ℝ × ℝ) : 0 < broadwellWave q 0 := by
  simp only [broadwellWave_zero]; linarith [Real.neg_one_le_sin (q.2 - q.1)]

/-- Concrete non-constant positive global witness for `IsBroadwellSolution`. -/
theorem isBroadwellSolution_broadwellWave (ε : ℝ) :
    IsBroadwellSolution ε univ univ broadwellWave ∧ (∀ t x, 0 < broadwellWave (t, x) 0) ∧
      broadwellWave (0, Real.pi / 2) ≠ broadwellWave (0, 0) := by
  refine ⟨?_, fun t x ↦ broadwellWave_pos (t, x), ?_⟩
  · apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
    have ht_arg : HasDerivAt (fun τ ↦ x - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hx_arg : HasDerivAt (fun y ↦ y - t) 1 x := by simpa using (hasDerivAt_id x).sub_const t
    have ht_φ : HasDerivAt (fun τ ↦ 2 + Real.sin (x - τ)) (-Real.cos (x - t)) t :=
      hasDerivAt_eq ((hasDerivAt_const t 2).add ht_arg.sin) (by ring)
    have hx_φ : HasDerivAt (fun y ↦ 2 + Real.sin (y - t)) (Real.cos (x - t)) x :=
      hasDerivAt_eq ((hasDerivAt_const x 2).add hx_arg.sin) (by ring)
    refine ⟨![-Real.cos (x - t), -Real.cos (x - t), -Real.cos (x - t)],
      ![Real.cos (x - t), Real.cos (x - t), Real.cos (x - t)],
      hasDerivAt_vec3 (by simpa using ht_φ) (by simpa using ht_φ) (by simpa using ht_φ),
      hasDerivAt_vec3 (by simpa using hx_φ) (by simpa using hx_φ) (by simpa using hx_φ), ?_⟩
    ext i; match i with
    | 0 => simp | 1 => simp
    | 2 =>
      change -Real.cos (x - t) + Real.cos (x - t) = broadwellSource ε (broadwellWave (t, x)) 2
      rw [broadwellSource_two, broadwellWave_zero, broadwellWave_one, broadwellWave_two]; ring
  · intro hEq; have h0 := congr_fun hEq 0; simp at h0

/-- Concrete non-constant positive global witness for `IsBroadwellEqSolution`. -/
theorem isBroadwellEqSolution_broadwellEqWave :
    IsBroadwellEqSolution univ univ broadwellEqWave ∧ (∀ t x, 0 < broadwellEqWave (t, x) 0) ∧
      broadwellEqWave (0, Real.pi / 2) ≠ broadwellEqWave (0, 0) := by
  have hb := isBroadwellSolution_broadwellWave 1
  have hsol :
      IsBroadwellEqSolution univ univ (fun q ↦ ![broadwellWave q 0, broadwellWave q 1]) :=
    isBroadwellEqSolution_of_isBroadwellSolution_equilibrium one_pos hb.1
      (fun q ↦ (broadwellWave_pos q).ne') fun q ↦ by
        ext i; match i with
        | 0 => simp | 1 => simp
        | 2 =>
          simp only [Pi.zero_apply, broadwellSource_two, broadwellWave_zero, broadwellWave_one,
            broadwellWave_two]; ring
  have heq_fn : (fun q ↦ ![broadwellWave q 0, broadwellWave q 1]) = broadwellEqWave := by
    ext q i; fin_cases i <;> simp
  rw [heq_fn] at hsol; refine ⟨hsol, fun t x ↦ hb.2.1 t x, ?_⟩
  intro hEq; have h0 := congr_fun hEq 0; simp at h0

/-- Spatially homogeneous non-equilibrium relaxing Broadwell state. -/
def broadwellRelaxingState (ρ₀ m₀ c ε : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![ρ₀, m₀, (ρ₀ ^ 2 + m₀ ^ 2) / (2 * ρ₀) + c * Real.exp (-(ρ₀ / ε) * q.1)]

section
variable (ρ₀ m₀ c ε : ℝ) (q : ℝ × ℝ)
theorem broadwellRelaxingState_def :
    broadwellRelaxingState ρ₀ m₀ c ε = fun q ↦
      ![ρ₀, m₀, (ρ₀ ^ 2 + m₀ ^ 2) / (2 * ρ₀) + c * Real.exp (-(ρ₀ / ε) * q.1)] := (rfl)
@[simp, grind =] theorem broadwellRelaxingState_zero :
    broadwellRelaxingState ρ₀ m₀ c ε q 0 = ρ₀ := (rfl)
@[simp, grind =] theorem broadwellRelaxingState_one :
    broadwellRelaxingState ρ₀ m₀ c ε q 1 = m₀ := (rfl)
@[simp, grind =] theorem broadwellRelaxingState_two :
    broadwellRelaxingState ρ₀ m₀ c ε q 2 =
      (ρ₀ ^ 2 + m₀ ^ 2) / (2 * ρ₀) + c * Real.exp (-(ρ₀ / ε) * q.1) := (rfl)
end

/-- Positive non-equilibrium global witness for `IsBroadwellSolution`. -/
theorem isBroadwellSolution_broadwellRelaxingState {ρ₀ m₀ c ε : ℝ} (hρ₀ : 0 < ρ₀)
    (hε : 0 < ε) : IsBroadwellSolution ε univ univ (broadwellRelaxingState ρ₀ m₀ c ε) := by
  apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
  have hlin : HasDerivAt (fun τ ↦ -(ρ₀ / ε) * τ) (-(ρ₀ / ε)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(ρ₀ / ε))
  have hz := ((hasDerivAt_eq hlin.exp (by ring : Real.exp (-(ρ₀ / ε) * t) * -(ρ₀ / ε) =
    -(ρ₀ / ε) * Real.exp (-(ρ₀ / ε) * t))).const_mul c).const_add ((ρ₀ ^ 2 + m₀ ^ 2) / (2 * ρ₀))
  refine ⟨![0, 0, c * (-(ρ₀ / ε) * Real.exp (-(ρ₀ / ε) * t))], ![0, 0, 0],
    hasDerivAt_vec3 (by simpa using hasDerivAt_const t ρ₀) (by simpa using hasDerivAt_const t m₀)
      (by simpa using hz),
    hasDerivAt_vec3 (by simpa using hasDerivAt_const x m₀) (by simpa using hasDerivAt_const x _)
      (by simpa using hasDerivAt_const x m₀), ?_⟩
  ext i; match i with
  | 0 => simp | 1 => simp
  | 2 =>
    change c * (-(ρ₀ / ε) * Real.exp (-(ρ₀ / ε) * t)) + 0 =
      broadwellSource ε (broadwellRelaxingState ρ₀ m₀ c ε (t, x)) 2
    rw [broadwellSource_two, broadwellRelaxingState_zero, broadwellRelaxingState_one,
      broadwellRelaxingState_two]
    have hρne : ρ₀ ≠ 0 := hρ₀.ne'; have hεne : ε ≠ 0 := hε.ne'
    field_simp [hρne, hεne]; ring

/-- Non-tautology check: zero density fails `IsBroadwellEqSolution`. -/
theorem not_isBroadwellEqSolution_zero_density : ¬ IsBroadwellEqSolution univ univ 0 :=
  fun h ↦ h.1 0 (mem_univ 0) 0 (mem_univ 0) rfl

end BroadwellModel

end
end Papers.arxiv_2510_08134
