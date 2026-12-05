module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siqi Wei, Victoria Guenter, Raymond J.
   Spiteri, "Improving the stability and efficiency of high-order operator-splitting methods",
   arXiv:2501.02310, https://arxiv.org/abs/2501.02310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02310.OrderObstructions

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FSRK Operator-Ordering Duality, Pole Elimination, and Backward-Step Stability Bounds

Formalizes Theorem 2.1 on operator-ordering duality between `DR` and
`RD` FSRK stability functions under adjoint splitting coefficients, pole-free polynomial stability
of explicit Runge–Kutta sub-integrators versus left-half-plane poles of implicit sub-integrators on
backward sub-steps, and the repaired positive-real backward-step stability ordering for Forward
Euler, Heun, and Kutta's RK3 alongside its complex right half-plane counterexample.

## Main declarations

- `Papers.arxiv_2501_02310.drStabilityFunction_eq_rdStabilityFunction_adjoint`: Theorem 2.1
  (`R_{DR}^M = R_{RD}^{M*}` under stage-reversed sub-integrator correspondence).
- `Papers.arxiv_2501_02310.drStabilityFunction_eq_rdStabilityFunction_of_isPalindromic`,
  `Papers.arxiv_2501_02310.lieTrotterTwoSplit_drStabilityFunction_eq_rdStabilityFunction`,
  `Papers.arxiv_2501_02310.aks3PrintedTwoSplit_drStabilityFunction_eq_rdStabilityFunction`,
  `Papers.arxiv_2501_02310.os437DRMinXPrintedTwoSplit_adjoint_operator_ordering`: palindromic
  and specific-method operator-ordering corollaries.
- `Papers.arxiv_2501_02310.explicit_stabilityPencil_det_eq_one`,
  `Papers.arxiv_2501_02310.sdirk23Tableau_pole_iff`,
  `Papers.arxiv_2501_02310.sdirk23Tableau_scaled_pole_re_neg`: pole elimination via explicit
  sub-integrators and left-half-plane SDIRK pole location on backward sub-steps.
- `Papers.arxiv_2501_02310.norm_stabilityFunction_fe_lt_heun_lt_rk3_of_pos`,
  `Papers.arxiv_2501_02310.not_norm_stabilityFunction_fe_lt_heun_rightHalfPlane`,
  `Papers.arxiv_2501_02310.not_norm_stabilityFunction_heun_lt_rk3_rightHalfPlane`: repaired
  positive-real ordering `1 < |R_FE(x)| < |R_Heun(x)| < |R_RK3(x)|` (`x > 0`) and complex right
  half-plane counterexample (`z = 1/10 + i`).

## Source correspondence

- `beat_ruth_thesis.tex` (`arXiv:2501.02310`):
  - Section 1, lines 159–170:
    `lieTrotterTwoSplit_drStabilityFunction_eq_rdStabilityFunction`,
    `drStabilityFunction_eq_rdStabilityFunction_of_isPalindromic`.
  - Section 2.4, Theorem 2.1 and lines
    632–636: `drStabilityFunction_eq_rdStabilityFunction_adjoint`,
    `sdirk23Tableau_pole_iff`, `sdirk23Tableau_scaled_pole_re_neg`.
  - Section 4.2, lines 1087 and 1161:
    `os437DRMinXPrintedTwoSplit_adjoint_operator_ordering`,
    `aks3PrintedTwoSplit_drStabilityFunction_eq_rdStabilityFunction`.
  - Section 4.4 (`lines 1258–1273`):
    `explicit_stabilityPencil_det_eq_one`,
    `norm_stabilityFunction_fe_lt_heun_lt_rk3_of_pos`,
    `not_norm_stabilityFunction_fe_lt_heun_rightHalfPlane`,
    `not_norm_stabilityFunction_heun_lt_rk3_rightHalfPlane`.

## Formalization Notes

- Section 4.4 (lines 1271–1273) states `|R_FE(z)| < |R_Heun(z)| < |R_RK3(z)|` "for `z` values
  with positive real parts". This holds for positive real `z > 0`
  (`norm_stabilityFunction_fe_lt_heun_lt_rk3_of_pos`), which is the regime `z = α λ Δt > 0` arising
  from backward sub-steps (`α < 0`) with real negative eigenvalues (`λ < 0`), but fails for complex
  `z` with `Re z > 0` (disproved at `z = 1/10 + i` in
  `not_norm_stabilityFunction_fe_lt_heun_rightHalfPlane` and
  `not_norm_stabilityFunction_heun_lt_rk3_rightHalfPlane`). See `README.md#formalization-notes`.
-/

@[expose] public section

open NumericalAnalysis

namespace Papers.arxiv_2501_02310

/-! ### Theorem 2.1: Operator-Ordering Duality Under Adjoint Splitting Methods -/

section OperatorOrderingDuality

/-- **Theorem 2.1**: If the stagewise Runge–Kutta sub-integrators
satisfy `R_k^{*[D]} = R_{s-1-k}^{[D]}` and `R_k^{*[R]} = R_{s-1-k}^{[R]}` for all `k`, then the
diffusion–reaction (`DR`) stability function of `M` equals the reaction–diffusion (`RD`) stability
function of its adjoint `M*` identically on `ℂ`. -/
theorem drStabilityFunction_eq_rdStabilityFunction_adjoint {s : ℕ} (M : TwoSplitMethod s)
    {R_D R_R R_star_D R_star_R : Fin s → ℂ → ℂ}
    (hD : ∀ k : Fin s, R_star_D k = R_D k.rev)
    (hR : ∀ k : Fin s, R_star_R k = R_R k.rev) (ρ : ℝ) (z : ℂ) :
    drStabilityFunction M R_D R_R ρ z =
      rdStabilityFunction M.adjoint R_star_D R_star_R ρ z := by
  rw [drStabilityFunction_def, rdStabilityFunction_def]
  calc
    (∏ k : Fin s, R_D k (M.weights1 k * ((ρ : ℂ) * z)) * R_R k (M.weights2 k * z))
        = ∏ k : Fin s, R_D k.rev (M.weights1 k.rev * ((ρ : ℂ) * z)) *
            R_R k.rev (M.weights2 k.rev * z) :=
          (Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
    _ = ∏ k : Fin s, R_star_R k (M.adjoint.weights1 k * z) *
          R_star_D k (M.adjoint.weights2 k * ((ρ : ℂ) * z)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [hD k, hR k, TwoSplitMethod.adjoint_weights1, TwoSplitMethod.adjoint_weights2,
            mul_comm]

/-- For any palindromic two-split method (`M* = M`) with stage-symmetric sub-integrators
(`R_{s-1-k} = R_k`), swapping the diffusion and reaction operator ordering leaves the linear
stability function unchanged (`R_{DR}^M = R_{RD}^M`). -/
theorem drStabilityFunction_eq_rdStabilityFunction_of_isPalindromic {s : ℕ}
    {M : TwoSplitMethod s} (hpal : M.IsPalindromic) {R_D R_R : Fin s → ℂ → ℂ}
    (hD : ∀ k : Fin s, R_D k.rev = R_D k) (hR : ∀ k : Fin s, R_R k.rev = R_R k)
    (ρ : ℝ) (z : ℂ) :
    drStabilityFunction M R_D R_R ρ z = rdStabilityFunction M R_D R_R ρ z := by
  calc
    drStabilityFunction M R_D R_R ρ z
        = rdStabilityFunction M.adjoint R_D R_R ρ z :=
          drStabilityFunction_eq_rdStabilityFunction_adjoint M
            (fun k ↦ (hD k).symm) (fun k ↦ (hR k).symm) ρ z
    _ = rdStabilityFunction M R_D R_R ρ z := by
          rw [TwoSplitMethod.isPalindromic_iff.mp hpal]

/-- For the 1-stage Lie–Trotter method with stage-independent sub-integrators, `R_{DR}` and
`R_{RD}` coincide identically. -/
theorem lieTrotterTwoSplit_drStabilityFunction_eq_rdStabilityFunction
    (R_D R_R : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    drStabilityFunction lieTrotterTwoSplit (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z =
      rdStabilityFunction lieTrotterTwoSplit (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z :=
  drStabilityFunction_eq_rdStabilityFunction_of_isPalindromic lieTrotterTwoSplit_isPalindromic
    (fun _ ↦ rfl) (fun _ ↦ rfl) ρ z

/-- For the palindromic `AKS3` method with stage-independent sub-integrators, `R_{DR}` and
`R_{RD}` coincide identically. -/
theorem aks3PrintedTwoSplit_drStabilityFunction_eq_rdStabilityFunction
    (R_D R_R : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    drStabilityFunction aks3PrintedTwoSplit (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z =
      rdStabilityFunction aks3PrintedTwoSplit (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z :=
  drStabilityFunction_eq_rdStabilityFunction_of_isPalindromic aks3PrintedTwoSplit_isPalindromic
    (fun _ ↦ rfl) (fun _ ↦ rfl) ρ z

/-- Applying `OS_2(4,3)7_{DR x̂}` in the `DR` ordering produces the exact same stability function as
applying its adjoint `OS_2(4,3)7_{DR x̂}^*` in the `RD` ordering (Section 4.2). -/
theorem os437DRMinXPrintedTwoSplit_adjoint_operator_ordering
    (R_D R_R : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    drStabilityFunction os437DRMinXPrintedTwoSplit (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z =
      rdStabilityFunction os437DRMinXPrintedTwoSplit.adjoint (fun _ ↦ R_D) (fun _ ↦ R_R) ρ z :=
  drStabilityFunction_eq_rdStabilityFunction_adjoint os437DRMinXPrintedTwoSplit
    (fun _ ↦ rfl) (fun _ ↦ rfl) ρ z

end OperatorOrderingDuality

/-! ### Backward-Step Pole Elimination and SDIRK Left-Half-Plane Poles -/

section PoleAnalysis

/-- Every explicit Runge–Kutta tableau has unit stability-pencil determinant `det(I_s - z A_ℂ) = 1`
for all `z : ℂ`, eliminating all stability-function poles during backward-in-time integration. -/
theorem explicit_stabilityPencil_det_eq_one {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (z : ℂ) : (T.stabilityPencil z).det = 1 := by
  have htri : (T.stabilityPencil z).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_ne (ne_of_lt hlt),
      hExp i j (le_of_lt hlt), Complex.ofReal_zero, mul_zero, sub_self]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [ButcherTableau.stabilityPencil_apply, hExp i i (le_refl i)]

/-- Exact pole characterization for `sdirk23Tableau`: `det(I_2 - z A_ℂ) = 0` if and only if
`z = γ^{-1}`. -/
theorem sdirk23Tableau_pole_iff (z : ℂ) :
    (sdirk23Tableau.stabilityPencil z).det = 0 ↔ z = ((sdirk23Gamma : ℂ))⁻¹ := by
  rw [det_sdirk23Tableau_stabilityPencil, sq_eq_zero_iff, sub_eq_zero]
  have hγ_ne : (sdirk23Gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sdirk23Gamma_ne_zero
  constructor
  · intro h
    calc
      z = ((sdirk23Gamma : ℂ))⁻¹ * ((sdirk23Gamma : ℂ) * z) := by
            rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul]
      _ = ((sdirk23Gamma : ℂ))⁻¹ := by rw [← h, mul_one]
  · rintro rfl
    exact (mul_inv_cancel₀ hγ_ne).symm

/-- When an implicit SDIRK(2,3) sub-integrator is applied to a backward sub-step `α < 0` on an
operator with stiffness ratio `ρ > 0` (same-sign negative eigenvalues `λ^{[D]}, λ^{[R]} < 0`), the
resulting pole in `z = λ^{[R]} Δt` lies strictly in the open left half-plane `Re z < 0`. -/
theorem sdirk23Tableau_scaled_pole_re_neg {α ρ : ℝ} (hα : α < 0) (hρ : 0 < ρ) :
    let zPole : ℂ := ((sdirk23Gamma * ρ * α : ℝ) : ℂ)⁻¹
    (sdirk23Tableau.stabilityPencil ((α : ℂ) * ((ρ : ℂ) * zPole))).det = 0 ∧
      zPole.re < 0 := by
  dsimp only
  have hγ : 0 < sdirk23Gamma := sdirk23Gamma_pos
  have hprod_neg : sdirk23Gamma * ρ * α < 0 := mul_neg_of_pos_of_neg (mul_pos hγ hρ) hα
  have hprod_ne : (sdirk23Gamma * ρ * α : ℝ) ≠ 0 := ne_of_lt hprod_neg
  have hprod_c_ne : ((sdirk23Gamma * ρ * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hprod_ne
  refine ⟨?_, ?_⟩
  · rw [sdirk23Tableau_pole_iff]
    push_cast
    field_simp [hprod_c_ne, Complex.ofReal_ne_zero.mpr sdirk23Gamma_ne_zero,
      Complex.ofReal_ne_zero.mpr (ne_of_gt hρ), Complex.ofReal_ne_zero.mpr (ne_of_lt hα)]
  · rw [← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_lt_zero.mpr hprod_neg

end PoleAnalysis

/-! ### Backward-in-Time Explicit RK Amplification Comparison & Right Half-Plane Counterexample -/

section ExplicitAmplificationComparison

/-- **Repaired Positive-Real Ordering (Section 4.4)**: for every positive real number `x > 0`
(the regime `x = α λ Δt > 0` arising from backward sub-steps `α < 0` with real negative
eigenvalues `λ < 0`), the stability polynomials of Forward Euler, Heun's method, and Kutta's RK3
satisfy `1 < |R_FE(x)| < |R_Heun(x)| < |R_RK3(x)|`. -/
theorem norm_stabilityFunction_fe_lt_heun_lt_rk3_of_pos {x : ℝ} (hx : 0 < x) :
    1 < ‖forwardEulerTableau.stabilityFunction x‖ ∧
      ‖forwardEulerTableau.stabilityFunction x‖ < ‖heunTableau.stabilityFunction x‖ ∧
      ‖heunTableau.stabilityFunction x‖ < ‖kuttaRK3Tableau.stabilityFunction x‖ := by
  rw [forwardEulerTableau_stabilityFunction, heunTableau_stabilityFunction,
    kuttaRK3Tableau_stabilityFunction]
  have hfe : ‖(1 : ℂ) + (x : ℂ)‖ = |1 + x| := by
    have h : ((1 + (x : ℂ)) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hheun : ‖(1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2‖ = |1 + x + x ^ 2 / 2| := by
    have h : ((1 + (x : ℂ) + (x : ℂ) ^ 2 / 2) : ℂ) = ((1 + x + x ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hrk3 : ‖(1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 3 / 6‖ =
      |1 + x + x ^ 2 / 2 + x ^ 3 / 6| := by
    have h : ((1 + (x : ℂ) + (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 3 / 6) : ℂ) =
        ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  rw [hfe, hheun, hrk3]
  have hx2 : 0 < x ^ 2 / 2 := by positivity
  have hx3 : 0 < x ^ 3 / 6 := by positivity
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + x + x ^ 2 / 2 := by linarith
  have h3 : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by linarith
  rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Source Erratum Counterexample (Section 4.4, lines 1271–1273)**: the inequality
`|R_FE(z)| < |R_Heun(z)|` fails on the open right half-plane `{z ∈ ℂ | Re z > 0}`; specifically,
at `z = 1/10 + i` (`Re z = 1/10 > 0`), `|R_Heun(z)| < |R_FE(z)|`. -/
theorem not_norm_stabilityFunction_fe_lt_heun_rightHalfPlane :
    ¬ ∀ z : ℂ, 0 < z.re →
      ‖forwardEulerTableau.stabilityFunction z‖ < ‖heunTableau.stabilityFunction z‖ := by
  intro hAll
  let z0 : ℂ := (1 / 10 : ℂ) + Complex.I
  have hz0 : 0 < z0.re := by simp [z0]
  have hlt := hAll z0 hz0
  rw [forwardEulerTableau_stabilityFunction, heunTableau_stabilityFunction] at hlt
  have hsq : ‖1 + z0‖ ^ 2 < ‖1 + z0 + z0 ^ 2 / 2‖ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hlt)
  rw [Complex.sq_norm, Complex.sq_norm] at hsq
  simp only [Complex.normSq_apply, z0, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sq, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] at hsq
  norm_num at hsq

/-- **Source Erratum Counterexample (Section 4.4, lines 1271–1273)**: the inequality
`|R_Heun(z)| < |R_RK3(z)|` also fails on the open right half-plane `{z ∈ ℂ | Re z > 0}`; at
`z = 1/10 + i` (`Re z = 1/10 > 0`), `|R_RK3(z)| < |R_Heun(z)|`. -/
theorem not_norm_stabilityFunction_heun_lt_rk3_rightHalfPlane :
    ¬ ∀ z : ℂ, 0 < z.re →
      ‖heunTableau.stabilityFunction z‖ < ‖kuttaRK3Tableau.stabilityFunction z‖ := by
  intro hAll
  let z0 : ℂ := (1 / 10 : ℂ) + Complex.I
  have hz0 : 0 < z0.re := by simp [z0]
  have hlt := hAll z0 hz0
  rw [heunTableau_stabilityFunction, kuttaRK3Tableau_stabilityFunction] at hlt
  have hsq : ‖1 + z0 + z0 ^ 2 / 2‖ ^ 2 < ‖1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6‖ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hlt)
  rw [Complex.sq_norm, Complex.sq_norm] at hsq
  simp only [Complex.normSq_apply, z0, pow_succ, pow_zero, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] at hsq
  norm_num at hsq

end ExplicitAmplificationComparison

end Papers.arxiv_2501_02310
