module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DifferentialLyapunov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2512_14015.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.FDeriv.Det.Rpow
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Open-System Wavepacket Dynamics, Covariance Positivity, and Appendix B Algebra

This module formalizes Proposition 2.1, Section 3.1–3.2 (open-system covariance, inverse
covariance, and amplitude evolution), Theorem 3.1 (symmetry, positive definiteness, uniqueness,
and dual Lyapunov dynamics for the Riccati equation), the Appendix B local-potential algebraic
cancellation and trace identities, and a non-vacuity witness using the Example 1 parameters from
Xu, Huang, and Zhou (`arXiv:2512.14015v1`), developed under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2512_14015.covEvolution`: differential Lyapunov evolution `Σ(t)` of the
  wavepacket covariance matrix.
* `Papers.arxiv_2512_14015.invCovEvolution`: inverse covariance evolution `G(t) = Σ(t)⁻¹`.
* `Papers.arxiv_2512_14015.amplitudeEvolution`: normalized wavepacket amplitude evolution
  `A(t) = (2 π ε)^(-n) (det Σ(t))^(-1/2)`.

## Main results

* `Papers.arxiv_2512_14015.diffLyapunov_exists_isSymm` and
  `Papers.arxiv_2512_14015.diffLyapunov_exists_posDef`: Proposition 2.1
  (`prop:positive_definiteness_of_X`).
* `Papers.arxiv_2512_14015.hasDerivAt_covEvolution`,
  `Papers.arxiv_2512_14015.hasDerivAt_invCovEvolution`,
  `Papers.arxiv_2512_14015.hasDerivAt_amplitudeEvolution`: open-system parameter ODEs
  (`eq:Sigma_dynamics_open`, `eq:G_dynamics_open`, `eq:A_dynamics_open`).
* `Papers.arxiv_2512_14015.riccati_unique_and_posDef`: Theorem 3.1
  (`thm:G_positive_definite`).
* `Papers.arxiv_2512_14015.gaussianWavepacket_amplitudeEvolution_eq_pdf`: density preservation
  of the evolved Gaussian wavepacket.
* `Papers.arxiv_2512_14015.appendixB_leading_order_identity` and
  `Papers.arxiv_2512_14015.appendixB_trace_identity`: Appendix B `O(ε⁻¹)` cancellation and
  `O(1)` diffusion trace identities.
* `Papers.arxiv_2512_14015.wavepacketDynamics_example1_nonvacuous`: non-vacuity witness with
  the Example 1 harmonic-potential parameters.
-/

public section

namespace Papers.arxiv_2512_14015

open scoped Matrix Matrix.Norms.Operator Topology
open PaperLib

/-! ### Private continuity and inverse-differentiation helpers -/

private lemma continuous_to_linftyOp {ι : Type*} [Fintype ι] {f : ℝ → Matrix ι ι ℝ}
    (hf : Continuous f) :
    @Continuous ℝ (Matrix ι ι ℝ) _ (Matrix.linftyOpTopologicalSpace ι ι ℝ) f := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private lemma continuous_of_linftyOp {ι : Type*} [Fintype ι] {f : ℝ → Matrix ι ι ℝ}
    (hf : @Continuous ℝ (Matrix ι ι ℝ) _ (Matrix.linftyOpTopologicalSpace ι ι ℝ) f) :
    Continuous f := by
  rwa [Matrix.linftyOpTopologicalSpace_eq] at hf

private lemma continuous_hamiltonianCMatrix {n : ℕ}
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H) :
    Continuous (fun s ↦ hamiltonianCMatrix (H s)) := by
  refine continuous_matrix fun i j ↦ ?_
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    | inr j =>
      simpa using (continuous_const : Continuous fun _ : ℝ ↦ if i = j then (1 : ℝ) else 0)
  | inr i =>
    cases j with
    | inl j => simpa using (hH.matrix_elem i j).neg
    | inr j => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))

/-- Continuity of `s ↦ lyapunovDriftMatrix γ μ (H s)` from continuity of `H`. -/
theorem continuous_lyapunovDriftMatrix {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H) :
    Continuous (fun s ↦ lyapunovDriftMatrix γ μ (H s)) := by
  have heq : (fun s ↦ lyapunovDriftMatrix γ μ (H s)) =
      fun s ↦ -(gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H s)) :=
    funext fun s ↦ lyapunovDriftMatrix_def γ μ (H s)
  rw [heq]
  exact ((continuous_const.add continuous_const).sub (continuous_hamiltonianCMatrix hH)).neg

private lemma hasDerivAt_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℝ → Matrix ι ι ℝ} {X' : Matrix ι ι ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hpos : (X t).PosDef) :
    HasDerivAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) t := by
  have hunit : IsUnit (X t) := hpos.isUnit
  let u : (Matrix ι ι ℝ)ˣ := hunit.unit
  have hu : (u : Matrix ι ι ℝ) = X t := IsUnit.unit_spec hunit
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hX hu
  have hfun : Ring.inverse ∘ X = fun s ↦ (X s)⁻¹ :=
    funext fun s ↦ (Matrix.nonsing_inv_eq_ringInverse (X s)).symm
  rw [hfun] at hi
  refine hi.congr_deriv ?_
  simp [Matrix.nonsing_inv_eq_ringInverse, hu, neg_mul, Matrix.mul_assoc]

/-! ### Proposition 2.1 (`prop:positive_definiteness_of_X`) -/

/-- Symmetry preservation for the differential Lyapunov equation
(Proposition 2.1, first assertion). -/
theorem diffLyapunov_exists_isSymm {ι : Type*} [Fintype ι]
    {A D : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (hD : Continuous D)
    {X₀ : Matrix ι ι ℝ} (hX₀ : X₀.IsSymm) (hDs : ∀ s, (D s).IsSymm) :
    ∃ X : ℝ → Matrix ι ι ℝ,
      X 0 = X₀ ∧
      (∀ t, HasDerivAt X (A t * X t + X t * (A t)ᵀ + D t) t) ∧
      (∀ Y : ℝ → Matrix ι ι ℝ,
        Y 0 = X₀ → (∀ t, HasDerivAt Y (A t * Y t + Y t * (A t)ᵀ + D t) t) → Y = X) ∧
      (∀ t, (X t).IsSymm) := by
  classical
  have hA' := continuous_to_linftyOp hA
  have hD' := continuous_to_linftyOp hD
  refine ⟨Matrix.diffLyapunovSol A D X₀, Matrix.diffLyapunovSol_zero A D X₀,
    Matrix.hasDerivAt_diffLyapunovSol hA' hD' X₀, ?_,
    Matrix.isSymm_diffLyapunovSol hA' hD' hX₀ hDs⟩
  intro Y hY0 hYode
  funext t
  rw [Matrix.eq_diffLyapunovSol hA' hD' hYode t, hY0]

/-- Existence, uniqueness, symmetry, and positive-definiteness preservation for the differential
Lyapunov equation (Proposition 2.1, `prop:positive_definiteness_of_X`). -/
theorem diffLyapunov_exists_posDef {ι : Type*} [Fintype ι]
    {A D : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (hD : Continuous D)
    {X₀ : Matrix ι ι ℝ} (hX₀ : X₀.PosDef) (hD_psd : ∀ s, 0 ≤ s → (D s).PosSemidef) :
    ∃ X : ℝ → Matrix ι ι ℝ,
      X 0 = X₀ ∧
      (∀ t, HasDerivAt X (A t * X t + X t * (A t)ᵀ + D t) t) ∧
      (∀ Y : ℝ → Matrix ι ι ℝ,
        Y 0 = X₀ → (∀ t, HasDerivAt Y (A t * Y t + Y t * (A t)ᵀ + D t) t) → Y = X) ∧
      (∀ t, 0 ≤ t → (X t).IsSymm ∧ (X t).PosDef) := by
  classical
  have hA' := continuous_to_linftyOp hA
  have hD' := continuous_to_linftyOp hD
  refine ⟨Matrix.diffLyapunovSol A D X₀, Matrix.diffLyapunovSol_zero A D X₀,
    Matrix.hasDerivAt_diffLyapunovSol hA' hD' X₀, ?_, ?_⟩
  · intro Y hY0 hYode
    funext t
    rw [Matrix.eq_diffLyapunovSol hA' hD' hYode t, hY0]
  · intro t ht
    have hpd := Matrix.posDef_diffLyapunovSol hA' hD' hX₀ hD_psd ht
    exact ⟨Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian, hpd⟩

/-! ### Open-System Covariance, Inverse Covariance, and Amplitude Evolution -/

/-- Open-system covariance matrix evolution `Σ(t)` solving the differential Lyapunov equation
with drift `-(Γ₂ + \widetilde{M} - C(t))` and diffusion `B - Γ₁`. -/
noncomputable def covEvolution {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diffLyapunovSol (fun s ↦ lyapunovDriftMatrix γ μ (H s))
    (fun _ ↦ diffusionDiffMatrix α β γ) S₀ t

/-- Open-system inverse covariance evolution `G(t) = Σ(t)⁻¹`. -/
noncomputable def invCovEvolution {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (covEvolution α β γ μ H S₀ t)⁻¹

/-- Open-system normalized Gaussian wavepacket amplitude evolution
`A(t) = (2 π ε)^(-n) (det Σ(t))^(-1/2)`. -/
noncomputable def amplitudeEvolution {n : ℕ} (ε : ℝ) (α β : Fin n → ℝ) (γ : Fin n → ℂ)
    (μ : Fin n → ℝ) (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ (-(n : ℝ)) * (covEvolution α β γ μ H S₀ t).det ^ (-(1 : ℝ) / 2)

theorem covEvolution_def {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    covEvolution α β γ μ H S₀ t =
      Matrix.diffLyapunovSol (fun s ↦ lyapunovDriftMatrix γ μ (H s))
        (fun _ ↦ diffusionDiffMatrix α β γ) S₀ t := (rfl)

@[simp]
theorem covEvolution_zero {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ) (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    covEvolution α β γ μ H S₀ 0 = S₀ := Matrix.diffLyapunovSol_zero _ _ S₀

theorem invCovEvolution_def {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    invCovEvolution α β γ μ H S₀ t = (covEvolution α β γ μ H S₀ t)⁻¹ := (rfl)

@[simp]
theorem invCovEvolution_zero {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ) (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    invCovEvolution α β γ μ H S₀ 0 = S₀⁻¹ := by
  rw [invCovEvolution_def, covEvolution_zero]

theorem amplitudeEvolution_def {n : ℕ} (ε : ℝ) (α β : Fin n → ℝ) (γ : Fin n → ℂ)
    (μ : Fin n → ℝ) (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    amplitudeEvolution ε α β γ μ H S₀ t =
      (2 * Real.pi * ε) ^ (-(n : ℝ)) * (covEvolution α β γ μ H S₀ t).det ^ (-(1 : ℝ) / 2) := (rfl)

@[simp]
theorem amplitudeEvolution_zero {n : ℕ} (ε : ℝ) (α β : Fin n → ℝ) (γ : Fin n → ℂ)
    (μ : Fin n → ℝ) (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    amplitudeEvolution ε α β γ μ H S₀ 0 =
      (2 * Real.pi * ε) ^ (-(n : ℝ)) * S₀.det ^ (-(1 : ℝ) / 2) := by
  rw [amplitudeEvolution_def, covEvolution_zero]

/-- Continuity of `covEvolution` for continuous Hessian trajectory `H`. -/
theorem continuous_covEvolution {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Continuous (covEvolution α β γ μ H S₀) := by
  rw [show covEvolution α β γ μ H S₀ = Matrix.diffLyapunovSol
      (fun s ↦ lyapunovDriftMatrix γ μ (H s)) (fun _ ↦ diffusionDiffMatrix α β γ) S₀ from
    funext (covEvolution_def α β γ μ H S₀)]
  exact continuous_of_linftyOp (Matrix.continuous_diffLyapunovSol
    (continuous_to_linftyOp (continuous_lyapunovDriftMatrix γ μ hH))
    (continuous_to_linftyOp continuous_const) S₀)

/-- Symmetry preservation of `covEvolution`. -/
theorem isSymm_covEvolution {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.IsSymm) (t : ℝ) :
    (covEvolution α β γ μ H S₀ t).IsSymm := by
  rw [covEvolution_def]
  exact Matrix.isSymm_diffLyapunovSol
    (continuous_to_linftyOp (continuous_lyapunovDriftMatrix γ μ hH))
    (continuous_to_linftyOp continuous_const) hS₀ (fun _ ↦ isSymm_diffusionDiffMatrix α β γ) t

/-- Positive definiteness of `covEvolution` for all `t ≥ 0`. -/
theorem posDef_covEvolution {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (covEvolution α β γ μ H S₀ t).PosDef := by
  rw [covEvolution_def]
  exact Matrix.posDef_diffLyapunovSol
    (continuous_to_linftyOp (continuous_lyapunovDriftMatrix γ μ hH))
    (continuous_to_linftyOp continuous_const) hS₀ (fun _ _ ↦ hD) ht

/-- Positive definiteness of `invCovEvolution` for all `t ≥ 0`. -/
theorem posDef_invCovEvolution {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (invCovEvolution α β γ μ H S₀ t).PosDef := by
  rw [invCovEvolution_def]
  exact (posDef_covEvolution μ hH hS₀ hD ht).inv

/-- Symmetry of `invCovEvolution` for all `t ≥ 0`. -/
theorem isSymm_invCovEvolution {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (invCovEvolution α β γ μ H S₀ t).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_invCovEvolution μ hH hS₀ hD ht).isHermitian

/-- `covEvolution` satisfies the repaired open-system differential Lyapunov equation
(`eq:Sigma_dynamics_open` with `\widetilde{\mathcal{M}}`). -/
theorem hasDerivAt_covEvolution {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) :
    HasDerivAt (covEvolution α β γ μ H S₀)
      (-covEvolution α β γ μ H S₀ t *
          (gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) -
        (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) *
          covEvolution α β γ μ H S₀ t -
        (gammaOneMatrix γ - diffusionBMatrix α β)) t := by
  rw [show covEvolution α β γ μ H S₀ = Matrix.diffLyapunovSol
      (fun s ↦ lyapunovDriftMatrix γ μ (H s)) (fun _ ↦ diffusionDiffMatrix α β γ) S₀ from
    funext (covEvolution_def α β γ μ H S₀)]
  refine (Matrix.hasDerivAt_diffLyapunovSol
    (continuous_to_linftyOp (continuous_lyapunovDriftMatrix γ μ hH))
    (continuous_to_linftyOp continuous_const) S₀ t).congr_deriv ?_
  rw [transpose_lyapunovDriftMatrix, lyapunovDriftMatrix_def, diffusionDiffMatrix_def]
  noncomm_ring

/-- `invCovEvolution` satisfies the open-system matrix Riccati ODE (`eq:G_dynamics_open`)
for all `t ≥ 0`. -/
theorem hasDerivAt_invCovEvolution {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (invCovEvolution α β γ μ H S₀)
      ((gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) *
          invCovEvolution α β γ μ H S₀ t +
        invCovEvolution α β γ μ H S₀ t *
          (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) +
        invCovEvolution α β γ μ H S₀ t * (gammaOneMatrix γ - diffusionBMatrix α β) *
          invCovEvolution α β γ μ H S₀ t) t := by
  rw [show invCovEvolution α β γ μ H S₀ = fun s ↦ (Matrix.diffLyapunovSol
      (fun r ↦ lyapunovDriftMatrix γ μ (H r)) (fun _ ↦ diffusionDiffMatrix α β γ) S₀ s)⁻¹ from
    funext fun s ↦ by rw [invCovEvolution_def, covEvolution_def]]
  refine (Matrix.hasDerivAt_inv_diffLyapunovSol
    (continuous_to_linftyOp (continuous_lyapunovDriftMatrix γ μ hH))
    (continuous_to_linftyOp continuous_const) hS₀ (fun _ _ ↦ hD) ht).congr_deriv ?_
  rw [transpose_lyapunovDriftMatrix, lyapunovDriftMatrix_def, diffusionDiffMatrix_def]
  noncomm_ring

/-! ### Theorem 3.1 (`thm:G_positive_definite`) -/

/-- Theorem 3.1 (`thm:G_positive_definite`): any solution `G(t)` of the open-system matrix
Riccati ODE (`eq:G_dynamics_open`) for `t ≥ 0` with positive definite initial value `G(0)`
coincides with `invCovEvolution` of `G(0)⁻¹`, remains symmetric and positive definite for all
`t ≥ 0`, and its inverse `Σ(t) = G(t)⁻¹` satisfies the repaired differential Lyapunov equation
(`eq:Sigma_dynamics_open` with `\widetilde{\mathcal{M}}`). -/
theorem riccati_unique_and_posDef {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} {μ : Fin n → ℝ}
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef)
    {G : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG0 : (G 0).PosDef)
    (hG_ode : ∀ t, 0 ≤ t →
      HasDerivAt G
        ((gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) * G t +
          G t * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) +
          G t * (gammaOneMatrix γ - diffusionBMatrix α β) * G t) t) :
    ∀ t, 0 ≤ t →
      G t = invCovEvolution α β γ μ H (G 0)⁻¹ t ∧
      ((G t).IsSymm ∧ (G t).PosDef) ∧
      HasDerivAt (fun s ↦ (G s)⁻¹)
        (-(G t)⁻¹ * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) -
          (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) * (G t)⁻¹ -
          (gammaOneMatrix γ - diffusionBMatrix α β)) t := by
  let Gtilde : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    invCovEvolution α β γ μ H (G 0)⁻¹
  have hS0 : (G 0)⁻¹.PosDef := hG0.inv
  have hGtilde_ode : ∀ s, 0 ≤ s →
      HasDerivAt Gtilde
        ((gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H s))ᵀ) * Gtilde s +
          Gtilde s * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H s)) +
          Gtilde s * (gammaOneMatrix γ - diffusionBMatrix α β) * Gtilde s) s :=
    fun s hs ↦ hasDerivAt_invCovEvolution μ hH hS0 hD hs
  have hGtilde0 : Gtilde 0 = G 0 := by
    simp only [Gtilde, invCovEvolution_zero]
    exact Matrix.nonsing_inv_nonsing_inv (G 0) ((Matrix.isUnit_iff_isUnit_det _).mp hG0.isUnit)
  have huniq : ∀ T, 0 ≤ T → G T = Gtilde T := by
    intro T hT
    let I : Set ℝ := Set.Icc 0 T
    let E : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun s ↦ G s - Gtilde s
    let A_R : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun s ↦ gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H s)
    let A_RT : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun s ↦ gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H s))ᵀ
    let D_R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      gammaOneMatrix γ - diffusionBMatrix α β
    have hE_deriv : ∀ s ∈ I,
        HasDerivWithinAt E
          (A_RT s * E s + E s * A_R s + E s * D_R * G s + Gtilde s * D_R * E s) I s := by
      intro s hs
      have hd := ((hG_ode s hs.1).sub (hGtilde_ode s hs.1)).hasDerivWithinAt (s := I)
      refine hd.congr_deriv ?_
      change A_RT s * G s + G s * A_R s + G s * D_R * G s -
          (A_RT s * Gtilde s + Gtilde s * A_R s + Gtilde s * D_R * Gtilde s) =
        A_RT s * (G s - Gtilde s) + (G s - Gtilde s) * A_R s +
          (G s - Gtilde s) * D_R * G s + Gtilde s * D_R * (G s - Gtilde s)
      noncomm_ring
    have hA_R_cont : Continuous A_R :=
      (continuous_const.add continuous_const).sub (continuous_hamiltonianCMatrix hH)
    have hA_RT_cont : Continuous A_RT :=
      (continuous_const.add continuous_const).sub
        (continuous_hamiltonianCMatrix hH).matrix_transpose
    have hcomp : IsCompact I := isCompact_Icc
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn
      (f := G) (fun s hs ↦ (hG_ode s hs.1).continuousAt.continuousWithinAt)
    obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn
      (f := Gtilde) (fun s hs ↦ (hGtilde_ode s hs.1).continuousAt.continuousWithinAt)
    obtain ⟨M₃, hM₃⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_to_linftyOp hA_R_cont).continuousOn
    obtain ⟨M₄, hM₄⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_to_linftyOp hA_RT_cont).continuousOn
    let K : ℝ := max M₄ 0 + max M₃ 0 + ‖D_R‖ * max M₁ 0 + max M₂ 0 * ‖D_R‖
    have hK_nonneg : 0 ≤ K := by positivity
    have hbound : ∀ s ∈ I,
        ‖A_RT s * E s + E s * A_R s + E s * D_R * G s + Gtilde s * D_R * E s‖ ≤
          K * ‖E s‖ + 0 := by
      intro s hs
      have h1 : ‖G s‖ ≤ max M₁ 0 := (hM₁ s hs).trans (le_max_left _ _)
      have h2 : ‖Gtilde s‖ ≤ max M₂ 0 := (hM₂ s hs).trans (le_max_left _ _)
      have h3 : ‖A_R s‖ ≤ max M₃ 0 := (hM₃ s hs).trans (le_max_left _ _)
      have h4 : ‖A_RT s‖ ≤ max M₄ 0 := (hM₄ s hs).trans (le_max_left _ _)
      have ht1 : ‖A_RT s * E s‖ ≤ max M₄ 0 * ‖E s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      have ht2 : ‖E s * A_R s‖ ≤ max M₃ 0 * ‖E s‖ := by
        rw [mul_comm (max M₃ 0)]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      have ht3 : ‖E s * D_R * G s‖ ≤ (‖D_R‖ * max M₁ 0) * ‖E s‖ := by
        have h := (norm_mul_le (E s * D_R) (G s)).trans <|
          mul_le_mul (norm_mul_le (E s) D_R) h1 (norm_nonneg _) (by positivity)
        linarith
      have ht4 : ‖Gtilde s * D_R * E s‖ ≤ (max M₂ 0 * ‖D_R‖) * ‖E s‖ :=
        (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _)
      have hs1 := norm_add_le (A_RT s * E s + E s * A_R s + E s * D_R * G s) (Gtilde s * D_R * E s)
      have hs2 := norm_add_le (A_RT s * E s + E s * A_R s) (E s * D_R * G s)
      have hs3 := norm_add_le (A_RT s * E s) (E s * A_R s)
      have hK_eq : max M₄ 0 * ‖E s‖ + max M₃ 0 * ‖E s‖ +
          (‖D_R‖ * max M₁ 0) * ‖E s‖ + (max M₂ 0 * ‖D_R‖) * ‖E s‖ = K * ‖E s‖ + 0 := by
        simp only [K]; ring
      linarith
    have hE0 : ‖E 0‖ ≤ 0 := by simp [E, hGtilde0]
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ I) hE_deriv hE0 hbound T ⟨hT, le_rfl⟩
    have hgb : gronwallBound 0 K 0 |T - 0| ≤ 0 := by
      simpa using TauCeti.gronwallBound_zero_le_mul_exp (x := |T - 0|) hK_nonneg le_rfl
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hgron.trans hgb) (norm_nonneg _)))
  intro t ht
  have heq : G t = Gtilde t := huniq t ht
  have hpd : (G t).PosDef := heq ▸ posDef_invCovEvolution μ hH hS0 hD ht
  refine ⟨heq, ⟨Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian, hpd⟩, ?_⟩
  refine (hasDerivAt_inv_of_posDef (hG_ode t ht) hpd).congr_deriv ?_
  have hdet : IsUnit (G t).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hL : (G t)⁻¹ * G t = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR : G t * (G t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  set A_R := gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)
  set A_RT := gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ
  set D_R := gammaOneMatrix γ - diffusionBMatrix α β
  calc -(G t)⁻¹ * (A_RT * G t + G t * A_R + G t * D_R * G t) * (G t)⁻¹
      = -(G t)⁻¹ * A_RT * (G t * (G t)⁻¹) - ((G t)⁻¹ * G t) * A_R * (G t)⁻¹ -
          ((G t)⁻¹ * G t) * D_R * (G t * (G t)⁻¹) := by noncomm_ring
    _ = -(G t)⁻¹ * A_RT - A_R * (G t)⁻¹ - D_R := by simp only [hL, hR, mul_one, one_mul]

/-! ### Amplitude ODE (`eq:A_dynamics_open`) and Density Preservation -/

/-- `amplitudeEvolution` satisfies the open-system amplitude ODE (`eq:A_dynamics_open`)
for all `t ≥ 0`. -/
theorem hasDerivAt_amplitudeEvolution {n : ℕ} (ε : ℝ) {α β : Fin n → ℝ} {γ : Fin n → ℂ}
    (μ : Fin n → ℝ) {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (amplitudeEvolution ε α β γ μ H S₀)
      ((gammaTwoMatrix γ -
          (1 / 2 : ℝ) • (diffusionDiffMatrix α β γ * invCovEvolution α β γ μ H S₀ t)).trace *
        amplitudeEvolution ε α β γ μ H S₀ t) t := by
  let S := covEvolution α β γ μ H S₀
  have hdet_pos : 0 < (S t).det := (posDef_covEvolution μ hH hS₀ hD ht).det_pos
  have hdet_ev : ∀ᶠ s in 𝓝 t, 0 < (S s).det :=
    (continuous_covEvolution α β γ μ hH S₀).matrix_det.continuousAt.eventually
      (lt_mem_nhds hdet_pos)
  have habs_deriv := Matrix.hasDerivAt_abs_det_rpow (r := -(1 : ℝ) / 2)
    (hasDerivAt_covEvolution α β γ μ hH S₀ t) hdet_pos.ne'
  have hcongr : (fun s ↦ |(S s).det| ^ (-(1 : ℝ) / 2)) =ᶠ[𝓝 t]
      (fun s ↦ (S s).det ^ (-(1 : ℝ) / 2)) := by
    filter_upwards [hdet_ev] with s hs; rw [abs_of_pos hs]
  have hpow_deriv := habs_deriv.congr_of_eventuallyEq hcongr.symm
  rw [abs_of_pos hdet_pos] at hpow_deriv
  have hdet_unit : IsUnit (S t).det := hdet_pos.ne'.isUnit
  have hL : (S t)⁻¹ * S t = 1 := Matrix.nonsing_inv_mul _ hdet_unit
  have hR : S t * (S t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet_unit
  set A_R := gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)
  set A_RT := gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ
  have htr1 : (S t * A_RT * (S t)⁻¹).trace = (gammaTwoMatrix γ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, one_mul]
    simp only [A_RT, Matrix.trace_sub, Matrix.trace_add, trace_lambShiftTildeMatrix,
      Matrix.trace_transpose, trace_hamiltonianCMatrix, add_zero, sub_zero]
  have htr2 : (A_R * S t * (S t)⁻¹).trace = (gammaTwoMatrix γ).trace := by
    rw [Matrix.mul_assoc, hR, mul_one]
    simp only [A_R, Matrix.trace_sub, Matrix.trace_add, trace_lambShiftTildeMatrix,
      trace_hamiltonianCMatrix, add_zero, sub_zero]
  have htr_tot :
      ((-S t * A_RT - A_R * S t - (gammaOneMatrix γ - diffusionBMatrix α β)) * (S t)⁻¹).trace =
        -2 * (gammaTwoMatrix γ).trace + (diffusionDiffMatrix α β γ * (S t)⁻¹).trace := by
    have hsplit :
        (-S t * A_RT - A_R * S t - (gammaOneMatrix γ - diffusionBMatrix α β)) * (S t)⁻¹ =
          -(S t * A_RT * (S t)⁻¹) - A_R * S t * (S t)⁻¹ +
            diffusionDiffMatrix α β γ * (S t)⁻¹ := by
      rw [diffusionDiffMatrix_def]; noncomm_ring
    rw [hsplit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, htr1, htr2]; ring
  rw [show amplitudeEvolution ε α β γ μ H S₀ =
      fun s ↦ (2 * Real.pi * ε) ^ (-(n : ℝ)) * (S s).det ^ (-(1 : ℝ) / 2) from
    funext (amplitudeEvolution_def ε α β γ μ H S₀)]
  refine (hpow_deriv.const_mul ((2 * Real.pi * ε) ^ (-(n : ℝ)))).congr_deriv ?_
  rw [htr_tot, invCovEvolution_def, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  change (2 * Real.pi * ε) ^ (-(n : ℝ)) *
      (-(1 : ℝ) / 2 *
        (-2 * (gammaTwoMatrix γ).trace + (diffusionDiffMatrix α β γ * (S t)⁻¹).trace) *
        (S t).det ^ (-(1 : ℝ) / 2)) =
    ((gammaTwoMatrix γ).trace - 1 / 2 * (diffusionDiffMatrix α β γ * (S t)⁻¹).trace) *
      ((2 * Real.pi * ε) ^ (-(n : ℝ)) * (S t).det ^ (-(1 : ℝ) / 2))
  ring

/-- The evolved normalized Gaussian wavepacket equals the `ε`-scaled multivariate Gaussian density
with covariance `ε • covEvolution ... t` for all `t ≥ 0`. -/
theorem gaussianWavepacket_amplitudeEvolution_eq_pdf {n : ℕ} {ε : ℝ}
    {α β : Fin n → ℝ} {γ : Fin n → ℂ} (μ : Fin n → ℝ)
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    {S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef)
    (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (z y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gaussianWavepacket ε (amplitudeEvolution ε α β γ μ H S₀ t) z
        (covEvolution α β γ μ H S₀ t) y =
      TauCeti.Probability.multivariateGaussianPDFReal z
        (ε • covEvolution α β γ μ H S₀ t) y :=
  gaussianWavepacket_eq_multivariateGaussianPDFReal hε
    (posDef_covEvolution μ hH hS₀ hD ht)
    (amplitudeEvolution_def ε α β γ μ H S₀ t)

/-! ### Appendix B Exact Local-Potential Wavepacket Algebra -/

/-- Exact `O(ε⁻¹)` algebraic cancellation identity from Appendix B: when `z'` and `G'` satisfy
the open-system center and Riccati equations, the quadratic form `T(y) = (y - z) ⬝ᵥ G (y - z)`
satisfies the leading-order equation identically at every phase-space point `y`. -/
theorem appendixB_leading_order_identity {n : ℕ}
    (α β : Fin n → ℝ) (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ)
    {G G' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {z z' k₀ : Fin n ⊕ Fin n → ℝ}
    (hG : G.IsSymm)
    (hz' : z' = -((gammaTwoMatrix γ + lambShiftTildeMatrix μ) *ᵥ z) + k₀)
    (hG' : G' =
      (gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix H)ᵀ) * G +
        G * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix H) +
        G * (gammaOneMatrix γ - diffusionBMatrix α β) * G)
    (y : Fin n ⊕ Fin n → ℝ) :
    let u := y - z
    let gradT := (2 : ℝ) • (G *ᵥ u)
    let ky := k₀ + hamiltonianCMatrix H *ᵥ u
    (u ⬝ᵥ (G' *ᵥ u) - 2 * (z' ⬝ᵥ (G *ᵥ u))) + ky ⬝ᵥ gradT =
      y ⬝ᵥ ((gammaTwoMatrix γ + lambShiftTildeMatrix μ) *ᵥ gradT) -
        (1 / 4 : ℝ) * (gradT ⬝ᵥ (diffusionDiffMatrix α β γ *ᵥ gradT)) := by
  intro u gradT ky
  set M := gammaTwoMatrix γ + lambShiftTildeMatrix μ
  set C := hamiltonianCMatrix H
  set D := diffusionDiffMatrix α β γ
  have hM : M.IsSymm := (isSymm_gammaTwoMatrix γ).add (isSymm_lambShiftTildeMatrix μ)
  have hsym_dot : ∀ {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ},
      A.IsSymm → ∀ v w, v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := fun hA v w ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
  have h1 : u ⬝ᵥ ((M * G) *ᵥ u) = u ⬝ᵥ (M *ᵥ (G *ᵥ u)) := by rw [Matrix.mulVec_mulVec]
  have h2 : u ⬝ᵥ ((G * M) *ᵥ u) = u ⬝ᵥ (M *ᵥ (G *ᵥ u)) := by
    rw [← Matrix.mulVec_mulVec, hsym_dot hG, hsym_dot hM, dotProduct_comm]
  have h3 : u ⬝ᵥ ((Cᵀ * G) *ᵥ u) = (C *ᵥ u) ⬝ᵥ (G *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  have h4 : u ⬝ᵥ ((G * C) *ᵥ u) = (C *ᵥ u) ⬝ᵥ (G *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, hsym_dot hG, dotProduct_comm]
  have h5 : u ⬝ᵥ ((G * D * G) *ᵥ u) = (G *ᵥ u) ⬝ᵥ (D *ᵥ (G *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hsym_dot hG, ← Matrix.mulVec_mulVec]
  have hG'_expand : G' = M * G - Cᵀ * G + G * M - G * C - G * D * G := by
    rw [hG', show gammaOneMatrix γ - diffusionBMatrix α β = -D from
      (neg_diffusionDiffMatrix_eq α β γ).symm]
    noncomm_ring
  have huG'u : u ⬝ᵥ (G' *ᵥ u) =
      2 * (u ⬝ᵥ (M *ᵥ (G *ᵥ u))) - 2 * ((C *ᵥ u) ⬝ᵥ (G *ᵥ u)) -
        (G *ᵥ u) ⬝ᵥ (D *ᵥ (G *ᵥ u)) := by
    rw [hG'_expand]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      h1, h2, h3, h4, h5]
    ring
  have hRHS1 : y ⬝ᵥ (M *ᵥ gradT) =
      2 * (z ⬝ᵥ (M *ᵥ (G *ᵥ u))) + 2 * (u ⬝ᵥ (M *ᵥ (G *ᵥ u))) := by
    rw [show y = z + u by simp [u]]
    simp only [gradT, Matrix.mulVec_smul, dotProduct_smul, add_dotProduct, smul_eq_mul]; ring
  have hRHS2 : (1 / 4 : ℝ) * (gradT ⬝ᵥ (D *ᵥ gradT)) = (G *ᵥ u) ⬝ᵥ (D *ᵥ (G *ᵥ u)) := by
    simp only [gradT, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hLHS2 : z' ⬝ᵥ (G *ᵥ u) = -(z ⬝ᵥ (M *ᵥ (G *ᵥ u))) + k₀ ⬝ᵥ (G *ᵥ u) := by
    rw [hz', add_dotProduct, neg_dotProduct, ← hsym_dot hM]
  have hLHS3 : ky ⬝ᵥ gradT = 2 * (k₀ ⬝ᵥ (G *ᵥ u)) + 2 * ((C *ᵥ u) ⬝ᵥ (G *ᵥ u)) := by
    simp only [ky, gradT, C, add_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [huG'u, hLHS2, hLHS3, hRHS1, hRHS2]; ring

/-- Exact `O(1)` diffusion trace identity from Appendix B: for any symmetric matrix `G`, the
componentwise second-derivative sum in the Gaussian ansatz equals
`-((1 / 2) • ((B - Γ₁) * G)).trace`. -/
theorem appendixB_trace_identity {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ)
    {G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hG : G.IsSymm) :
    -(1 / 2 : ℝ) *
        ∑ k : Fin n,
          (β k * G (Sum.inl k) (Sum.inl k) + α k * G (Sum.inr k) (Sum.inr k) -
            2 * (γ k).re * G (Sum.inl k) (Sum.inr k)) =
      -((1 / 2 : ℝ) • (diffusionDiffMatrix α β γ * G)).trace := by
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : (diffusionDiffMatrix α β γ * G).trace =
      ∑ k : Fin n,
        (β k * G (Sum.inl k) (Sum.inl k) + α k * G (Sum.inr k) (Sum.inr k) -
          2 * (γ k).re * G (Sum.inl k) (Sum.inr k)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
      diffusionDiffMatrix_inl_inl, diffusionDiffMatrix_inl_inr,
      diffusionDiffMatrix_inr_inl, diffusionDiffMatrix_inr_inr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hG.apply (Sum.inl k) (Sum.inr k)]
    ring
  rw [htr]
  ring

/-! ### Non-Vacuity Witness (Example 1 Parameters) -/

/-- Non-vacuity witness using the Example 1 harmonic-potential parameters
(`n = 1`, `α = 0.4`, `β = 0.1`, `γ = i`, `μ = -1`, `H(t) = 1`, `Σ₀ = diag(5, 5)`):
`B - Γ₁` is positive semidefinite, `Σ₀` is positive definite, and `invCovEvolution` satisfies
Theorem 3.1 and remains symmetric and positive definite for all `t ≥ 0`. -/
theorem wavepacketDynamics_example1_nonvacuous :
    let α : Fin 1 → ℝ := fun _ ↦ 0.4
    let β : Fin 1 → ℝ := fun _ ↦ 0.1
    let γ : Fin 1 → ℂ := fun _ ↦ Complex.I
    let μ : Fin 1 → ℝ := fun _ ↦ -1
    let H : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (5 : ℝ))
    (diffusionDiffMatrix α β γ).PosSemidef ∧
    S₀.PosDef ∧
    ∀ t : ℝ, 0 ≤ t →
      (invCovEvolution α β γ μ H S₀ t).IsSymm ∧
      (invCovEvolution α β γ μ H S₀ t).PosDef := by
  intro α β γ μ H S₀
  have hD : (diffusionDiffMatrix α β γ).PosSemidef := by
    refine posSemidef_diffusionDiffMatrix (fun _ ↦ by norm_num [α]) (fun _ ↦ by norm_num [β]) ?_
    intro _
    simp [α, β, γ]
    norm_num
  have hS₀ : S₀.PosDef := Matrix.PosDef.diagonal (fun _ ↦ by norm_num)
  have hH : Continuous H := continuous_const
  have hG0 : (invCovEvolution α β γ μ H S₀ 0).PosDef := by
    rw [invCovEvolution_zero]; exact hS₀.inv
  have hthm := riccati_unique_and_posDef hH hD hG0
    (fun t ht ↦ hasDerivAt_invCovEvolution μ hH hS₀ hD ht)
  exact ⟨hD, hS₀, fun t ht ↦ (hthm t ht).2.1⟩

end Papers.arxiv_2512_14015
