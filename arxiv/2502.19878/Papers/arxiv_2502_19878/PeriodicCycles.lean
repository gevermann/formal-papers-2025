module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2502_19878.HybridDynamics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Form Periodic Cycles and Fixed-Point Uniqueness

This module formalizes the periodic-cycle theory of Section III (`Dynamics`, lines 205--261) of
Medvedev, Proskurnikov, and Zhusubaliyev (`arXiv:2502.19878v1`), using standard Lean axioms:
the closed-form `1`-cycle fixed-point formula `X = λ (exp(-T • A) - I)⁻¹ B`, explicit coordinate
formulas for distinct decay rates and positivity/monotonicity across arbitrary positive decay
rates via simplex integral representations, existence and uniqueness of the `1`-cycle under
standing conditions **C1--C3**, and higher-multiplicity `m`-cycles.

## Main declarations

- **Closed-form 1-cycle and existence & uniqueness**:
  - `Papers.«arxiv-2502.19878».oneCyclePoint`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_def`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_apply`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_smul`,
    `Papers.«arxiv-2502.19878».isUnit_exp_neg_smul_wienerMatrix_sub_one`,
    `Papers.«arxiv-2502.19878».firingMap_eq_self_iff_oneCyclePoint`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_zero_apply`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_one_apply`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_two_apply`,
    `Papers.«arxiv-2502.19878».oneCyclePoint_pos`,
    `Papers.«arxiv-2502.19878».continuousOn_linearOutput_oneCyclePoint`,
    `Papers.«arxiv-2502.19878».strictAntiOn_linearOutput_oneCyclePoint`,
    `Papers.«arxiv-2502.19878».existsUnique_fixedPt_firingMap`,
    `Papers.«arxiv-2502.19878».exists_pos_fixedPt_firingMap`.
- **Higher-multiplicity `m`-cycles**:
  - `Papers.«arxiv-2502.19878».IsMCycle`,
    `Papers.«arxiv-2502.19878».isMCycle_def`,
    `Papers.«arxiv-2502.19878».isMCycle_iff`,
    `Papers.«arxiv-2502.19878».isMCycle_one_iff`,
    `Papers.«arxiv-2502.19878».IsMCycle.iterate`,
    `Papers.«arxiv-2502.19878».IsMCycle.pos`.

## Source correspondence

- `EMBC25.tex`, Section III (`Dynamics`, lines 205--261):
  - `\label{eq:1-cycle}` and `\label{eq:fp_alpha}` (lines 207--216): `oneCyclePoint`,
    `isUnit_exp_neg_smul_wienerMatrix_sub_one`, `firingMap_eq_self_iff_oneCyclePoint`,
    `oneCyclePoint_zero_apply`, `oneCyclePoint_one_apply`, `oneCyclePoint_two_apply`,
    `oneCyclePoint_pos`, `continuousOn_linearOutput_oneCyclePoint`,
    `strictAntiOn_linearOutput_oneCyclePoint`, `existsUnique_fixedPt_firingMap`,
    `exists_pos_fixedPt_firingMap`.
  - `\label{eq:Q_m}` and `\label{eq:m-cycle}` (lines 246--260): `IsMCycle`,
    `isMCycle_one_iff`, `IsMCycle.iterate`, `IsMCycle.pos`.

-/

public section

open Filter intervalIntegral
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Closed-form 1-cycle and existence & uniqueness -/

/-- Closed-form 1-cycle fixed-point formula
`X = λ (exp(-T • A) - I)⁻¹ B` corresponding to least period `T` and impulse weight `λ`. -/
noncomputable def oneCyclePoint (A : Matrix (Fin 3) (Fin 3) ℝ) (T lam : ℝ) : Fin 3 → ℝ :=
  lam • ((NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ inputVec)

/-- Definitional expansion of `oneCyclePoint`. -/
theorem oneCyclePoint_def (A : Matrix (Fin 3) (Fin 3) ℝ) (T lam : ℝ) :
    oneCyclePoint A T lam = lam • ((NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ inputVec) := by
  rfl

/-- Evaluation rule for `oneCyclePoint`. -/
@[simp, grind =]
theorem oneCyclePoint_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (T lam : ℝ) :
    oneCyclePoint A T lam = lam • ((NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ inputVec) := by
  rfl

/-- Linearity of `oneCyclePoint A T lam` in the impulse weight `lam`. -/
theorem oneCyclePoint_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (T lam : ℝ) :
    oneCyclePoint A T lam = lam • oneCyclePoint A T 1 := by
  simp [oneCyclePoint]

/-- For positive decay rates `0 < a₁, a₂, a₃` and strictly positive period `0 < T`, the matrix
`exp((-T) • wienerMatrix a₁ a₂ a₃ g₁ g₂) - 1` is invertible. -/
theorem isUnit_exp_neg_smul_wienerMatrix_sub_one {a₁ a₂ a₃ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) (g₁ g₂ : ℝ) :
    IsUnit (NormedSpace.exp ((-T) • wienerMatrix a₁ a₂ a₃ g₁ g₂) - 1) := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  set E := NormedSpace.exp ((-T) • A)
  have hlt : E.IsLowerTriangular := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ (-T)
  have hdiag := exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ (-T)
  have h00 : E 0 0 = Real.exp (a₁ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.1
  have h11 : E 1 1 = Real.exp (a₂ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.2.1
  have h22 : E 2 2 = Real.exp (a₃ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.2.2
  have hdet : (E - 1).det =
      (Real.exp (a₁ * T) - 1) * (Real.exp (a₂ * T) - 1) * (Real.exp (a₃ * T) - 1) := by
    have h01 : E 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
    have h02 : E 0 2 = 0 := hlt (by decide : (0 : Fin 3) < 2)
    have h12 : E 1 2 = 0 := hlt (by decide : (1 : Fin 3) < 2)
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      Fin.reduceEq, sub_zero, h01, h02, h12, h00, h11, h22]
    ring
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  have he1 : 0 < Real.exp (a₁ * T) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT))
  have he2 : 0 < Real.exp (a₂ * T) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₂ hT))
  have he3 : 0 < Real.exp (a₃ * T) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₃ hT))
  exact (mul_pos (mul_pos he1 he2) he3).ne'.isUnit

/-- **1-cycle fixed-point characterization**: when `0 < a₁, a₂, a₃` and `0 < Φ(C X)`, a state `X`
is a fixed point of `firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ` if and only if
`X = oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) (Φ (linearOutput X)) (F (linearOutput X))`. -/
theorem firingMap_eq_self_iff_oneCyclePoint {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    {X : Fin 3 → ℝ} (hΦ : 0 < Φ (linearOutput X)) :
    firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X ↔
      X = oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂)
        (Φ (linearOutput X)) (F (linearOutput X)) := by
  rw [firingMap_apply]
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  set T := Φ (linearOutput X)
  set lam := F (linearOutput X)
  have hcomm : Commute ((-T) • A) (T • A) := ((Commute.refl A).smul_left (-T)).smul_right T
  have hexp_inv1 : NormedSpace.exp ((-T) • A) * NormedSpace.exp (T • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hexp_inv2 : NormedSpace.exp (T • A) * NormedSpace.exp ((-T) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hdet_unit : IsUnit (NormedSpace.exp ((-T) • A) - 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_neg_smul_wienerMatrix_sub_one ha₁ ha₂ ha₃ hΦ g₁ g₂)
  constructor
  · intro hfix
    have h1 : NormedSpace.exp ((-T) • A) *ᵥ (NormedSpace.exp (T • A) *ᵥ (X + lam • inputVec)) =
        NormedSpace.exp ((-T) • A) *ᵥ X := congrArg (NormedSpace.exp ((-T) • A) *ᵥ ·) hfix
    rw [Matrix.mulVec_mulVec, hexp_inv1, Matrix.one_mulVec] at h1
    have h2 : (NormedSpace.exp ((-T) • A) - 1) *ᵥ X = lam • inputVec := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← h1, add_sub_cancel_left]
    have h3 : (NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ ((NormedSpace.exp ((-T) • A) - 1) *ᵥ X) =
        (NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ (lam • inputVec) :=
      congrArg ((NormedSpace.exp ((-T) • A) - 1)⁻¹ *ᵥ ·) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h3
    exact h3
  · intro hfp
    have h1 : (NormedSpace.exp ((-T) • A) - 1) *ᵥ X = lam • inputVec := by
      rw [hfp, oneCyclePoint_apply, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add'] at h1
    have h2 : NormedSpace.exp (T • A) *ᵥ (NormedSpace.exp ((-T) • A) *ᵥ X) =
        NormedSpace.exp (T • A) *ᵥ (X + lam • inputVec) :=
      congrArg (NormedSpace.exp (T • A) *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, hexp_inv2, Matrix.one_mulVec] at h2
    exact h2.symm

private noncomputable def phiExp (s : ℝ) : ℝ :=
  1 / (Real.exp s - 1)

private noncomputable def phiExp' (s : ℝ) : ℝ :=
  -Real.exp s / (Real.exp s - 1) ^ 2

private noncomputable def phiExp'' (s : ℝ) : ℝ :=
  Real.exp s * (Real.exp s + 1) / (Real.exp s - 1) ^ 3

private noncomputable def phiExp''' (s : ℝ) : ℝ :=
  -Real.exp s * (Real.exp (2 * s) + 4 * Real.exp s + 1) / (Real.exp s - 1) ^ 4

private lemma hasDerivAt_phiExp {s : ℝ} (hs : 0 < s) :
    HasDerivAt phiExp (phiExp' s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  exact ((hasDerivAt_const s (1 : ℝ)).div hsub hne).congr_deriv (by
    dsimp only [phiExp']
    ring)

private lemma hasDerivAt_phiExp' {s : ℝ} (hs : 0 < s) :
    HasDerivAt phiExp' (phiExp'' s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hnum := (Real.hasDerivAt_exp s).neg
  have hden := ((Real.hasDerivAt_exp s).sub_const 1).fun_pow 2
  exact (hnum.div hden (pow_ne_zero 2 hne)).congr_deriv (by
    dsimp only [phiExp'']
    simp only [Pi.neg_apply]
    field_simp
    ring)

private lemma hasDerivAt_phiExp'' {s : ℝ} (hs : 0 < s) :
    HasDerivAt phiExp'' (phiExp''' s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hnum := (Real.hasDerivAt_exp s).mul ((Real.hasDerivAt_exp s).add_const 1)
  have hden := ((Real.hasDerivAt_exp s).sub_const 1).fun_pow 3
  exact (hnum.div hden (pow_ne_zero 3 hne)).congr_deriv (by
    dsimp only [phiExp''']
    simp only [Pi.mul_apply]
    have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [two_mul, Real.exp_add]
    rw [hexp2]
    field_simp
    ring)

private lemma phiExp''_pos {s : ℝ} (hs : 0 < s) : 0 < phiExp'' s := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  dsimp [phiExp'']
  positivity

private lemma two_mul_phiExp''_add_mul_phiExp'''_neg {s : ℝ} (hs : 0 < s) :
    2 * phiExp'' s + s * phiExp''' s < 0 := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr he).ne'
  have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [two_mul, Real.exp_add]
  have hrew : 2 * phiExp'' s + s * phiExp''' s =
      Real.exp s * ((2 - s) * Real.exp (2 * s) - 4 * s * Real.exp s - (2 + s)) /
        (Real.exp s - 1) ^ 4 := by
    dsimp [phiExp'', phiExp''']
    rw [hexp2]
    field_simp
    ring
  rw [hrew]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos s) ?_)
    (pow_pos (sub_pos.mpr he) 4)
  let ψ : ℝ → ℝ := fun u ↦ (2 - u) * Real.exp (2 * u) - 4 * u * Real.exp u - (2 + u)
  let ψ' : ℝ → ℝ := fun u ↦ (3 - 2 * u) * Real.exp (2 * u) - 4 * (1 + u) * Real.exp u - 1
  let ψ'' : ℝ → ℝ := fun u ↦ 4 * Real.exp u * ((1 - u) * Real.exp u - (2 + u))
  have hdψ : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := by
    intro u
    have he2u : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (Real.exp (2 * u) * 2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).exp
    have heu : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 - r) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 2
    have h2 : HasDerivAt (fun r : ℝ ↦ 4 * r) 4 u := by
      simpa using (hasDerivAt_id u).const_mul 4
    have h3 : HasDerivAt (fun r : ℝ ↦ 2 + r) 1 u := by
      simpa using (hasDerivAt_id u).const_add 2
    convert ((h1.mul he2u).sub (h2.mul heu)).sub h3 using 1
    dsimp [ψ']; ring
  have hdψ' : ∀ u : ℝ, HasDerivAt ψ' (ψ'' u) u := by
    intro u
    have he2u : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (Real.exp (2 * u) * 2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).exp
    have heu : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h1 : HasDerivAt (fun r : ℝ ↦ 3 - 2 * r) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_sub 3
    have h2 : HasDerivAt (fun r : ℝ ↦ 4 * (1 + r)) 4 u := by
      simpa using ((hasDerivAt_id u).const_add 1).const_mul 4
    convert ((h1.mul he2u).sub (h2.mul heu)).sub_const 1 using 1
    dsimp [ψ'']
    have hexp2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [two_mul, Real.exp_add]
    rw [hexp2u]; ring
  have hψ''_neg : ∀ u ≥ 0, ψ'' u < 0 := by
    intro u hu
    dsimp [ψ'']
    refine mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos u)) ?_
    by_cases hu1 : 1 ≤ u
    · have : (1 - u) * Real.exp u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos u).le
      linarith
    · push Not at hu1
      have hpos : 0 < 1 - u := by linarith
      have hexp_inv : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hmul : (1 - u) * Real.exp u ≤ 1 := by
        calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos u).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
  have hψ'_anti : AntitoneOn ψ' (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ ↦ (hdψ' u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hdψ' u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hdψ' u).deriv]; exact (hψ''_neg u hu.le).le)
  have hψ'_neg : ∀ u ≥ 0, ψ' u < 0 := by
    intro u hu
    have h0 : ψ' 0 = -2 := by dsimp [ψ']; norm_num
    linarith [hψ'_anti (le_rfl : (0 : ℝ) ≤ 0) hu hu]
  have hψ_anti : StrictAntiOn ψ (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun u _ ↦ (hdψ u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hdψ u).deriv]; exact hψ'_neg u hu.le)
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; norm_num
  simpa [ψ, hψ0] using hψ_anti (le_rfl : (0 : ℝ) ≤ 0) hs.le hs

private lemma exp_neg_smul_wienerMatrix_subdiag_distinct {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) :
    NormedSpace.exp ((-T) • wienerMatrix a₁ a₂ a₃ g₁ g₂) 1 0 =
        -g₁ * (Real.exp (a₁ * T) - Real.exp (a₂ * T)) / (a₁ - a₂) ∧
      NormedSpace.exp ((-T) • wienerMatrix a₁ a₂ a₃ g₁ g₂) 2 1 =
        -g₂ * (Real.exp (a₂ * T) - Real.exp (a₃ * T)) / (a₂ - a₃) ∧
      NormedSpace.exp ((-T) • wienerMatrix a₁ a₂ a₃ g₁ g₂) 2 0 =
        g₁ * g₂ * (Real.exp (a₁ * T) / ((a₁ - a₂) * (a₁ - a₃)) +
          Real.exp (a₂ * T) / ((a₂ - a₁) * (a₂ - a₃)) +
          Real.exp (a₃ * T) / ((a₃ - a₁) * (a₃ - a₂))) := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hcomm : ∀ u : ℝ, NormedSpace.exp ((-u) • A) * A = A * NormedSpace.exp ((-u) • A) := fun u ↦
    ((Commute.refl A).smul_left (-u)).exp_left.eq
  have hd_entry : ∀ (u : ℝ) (i j : Fin 3),
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i j)
        (-(A * NormedSpace.exp ((-u) • A)) i j) u := by
    intro u i j
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) u := (hasDerivAt_id u).neg
    have h := (Matrix.hasDerivAt_exp_smul_const_apply A (-u) i j).comp u hneg
    rw [hcomm] at h
    convert h using 1
    · funext s; simp
    · ring
  have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha₁₂
  have h13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr ha₁₃
  have h23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr ha₂₃
  have h21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₂.symm
  have h31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₃.symm
  have h32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr ha₂₃.symm
  have h10 : ∀ u : ℝ, NormedSpace.exp ((-u) • A) 1 0 =
      -g₁ * (Real.exp (a₁ * u) - Real.exp (a₂ * u)) / (a₁ - a₂) := by
    intro u
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-a₂ * s) * (NormedSpace.exp ((-s) • A) 1 0 -
      (-g₁ * (Real.exp (a₁ * s) - Real.exp (a₂ * s)) / (a₁ - a₂)))
    have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-a₂ * r)) (Real.exp (-a₂ * s) * (-a₂)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-a₂)).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) 1 0)
          (-g₁ * Real.exp (a₁ * s) + a₂ * NormedSpace.exp ((-s) • A) 1 0) s := by
        have h := hd_entry s 1 0
        have hdiag0 : NormedSpace.exp ((-s) • A) 0 0 = Real.exp (a₁ * s) := by
          simpa using (exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ (-s)).1
        convert h using 1
        simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_one_zero,
          wienerMatrix_one_one, wienerMatrix_one_two, zero_mul, add_zero, neg_add_rev,
          neg_mul, neg_neg, A]
        rw [hdiag0]
        ring
      have he3 : HasDerivAt (fun r : ℝ ↦ -g₁ * (Real.exp (a₁ * r) - Real.exp (a₂ * r)) / (a₁ - a₂))
          (-g₁ * (Real.exp (a₁ * s) * a₁ - Real.exp (a₂ * s) * a₂) / (a₁ - a₂)) s := by
        have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (a₁ * r)) (Real.exp (a₁ * s) * a₁) s := by
          simpa using ((hasDerivAt_id s).const_mul a₁).exp
        have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (a₂ * r)) (Real.exp (a₂ * s) * a₂) s := by
          simpa using ((hasDerivAt_id s).const_mul a₂).exp
        exact ((ha.sub hb).const_mul (-g₁)).div_const (a₁ - a₂)
      convert he1.mul (he2.sub he3) using 1
      dsimp only [Pi.sub_apply]
      field_simp; ring
    have hc : φ u = 0 := by
      have := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
        (fun s ↦ (hφ s).deriv) u 0
      simpa [φ, NormedSpace.exp_zero] using this
    dsimp [φ] at hc
    rcases mul_eq_zero.mp hc with he0 | hdiff
    · exact absurd he0 (Real.exp_pos _).ne'
    · exact sub_eq_zero.mp hdiff
  have h21_eq : ∀ u : ℝ, NormedSpace.exp ((-u) • A) 2 1 =
      -g₂ * (Real.exp (a₂ * u) - Real.exp (a₃ * u)) / (a₂ - a₃) := by
    intro u
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-a₃ * s) * (NormedSpace.exp ((-s) • A) 2 1 -
      (-g₂ * (Real.exp (a₂ * s) - Real.exp (a₃ * s)) / (a₂ - a₃)))
    have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-a₃ * r)) (Real.exp (-a₃ * s) * (-a₃)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-a₃)).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) 2 1)
          (-g₂ * Real.exp (a₂ * s) + a₃ * NormedSpace.exp ((-s) • A) 2 1) s := by
        have h := hd_entry s 2 1
        have hdiag1 : NormedSpace.exp ((-s) • A) 1 1 = Real.exp (a₂ * s) := by
          simpa using (exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ (-s)).2.1
        convert h using 1
        simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_two_zero,
          wienerMatrix_two_one, wienerMatrix_two_two, zero_mul, zero_add, neg_add_rev,
          neg_mul, neg_neg, A]
        rw [hdiag1]
        ring
      have he3 : HasDerivAt (fun r : ℝ ↦ -g₂ * (Real.exp (a₂ * r) - Real.exp (a₃ * r)) / (a₂ - a₃))
          (-g₂ * (Real.exp (a₂ * s) * a₂ - Real.exp (a₃ * s) * a₃) / (a₂ - a₃)) s := by
        have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (a₂ * r)) (Real.exp (a₂ * s) * a₂) s := by
          simpa using ((hasDerivAt_id s).const_mul a₂).exp
        have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (a₃ * r)) (Real.exp (a₃ * s) * a₃) s := by
          simpa using ((hasDerivAt_id s).const_mul a₃).exp
        exact ((ha.sub hb).const_mul (-g₂)).div_const (a₂ - a₃)
      convert he1.mul (he2.sub he3) using 1
      dsimp only [Pi.sub_apply]
      field_simp; ring
    have hc : φ u = 0 := by
      have := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
        (fun s ↦ (hφ s).deriv) u 0
      simpa [φ, NormedSpace.exp_zero] using this
    dsimp [φ] at hc
    rcases mul_eq_zero.mp hc with he0 | hdiff
    · exact absurd he0 (Real.exp_pos _).ne'
    · exact sub_eq_zero.mp hdiff
  have h20 : NormedSpace.exp ((-T) • A) 2 0 =
      g₁ * g₂ * (Real.exp (a₁ * T) / ((a₁ - a₂) * (a₁ - a₃)) +
        Real.exp (a₂ * T) / ((a₂ - a₁) * (a₂ - a₃)) +
        Real.exp (a₃ * T) / ((a₃ - a₁) * (a₃ - a₂))) := by
    let rhs : ℝ → ℝ := fun s ↦ g₁ * g₂ * (Real.exp (a₁ * s) / ((a₁ - a₂) * (a₁ - a₃)) +
      Real.exp (a₂ * s) / ((a₂ - a₁) * (a₂ - a₃)) +
      Real.exp (a₃ * s) / ((a₃ - a₁) * (a₃ - a₂)))
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-a₃ * s) * (NormedSpace.exp ((-s) • A) 2 0 - rhs s)
    have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-a₃ * r)) (Real.exp (-a₃ * s) * (-a₃)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-a₃)).exp
      have he2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) 2 0)
          (-g₂ * NormedSpace.exp ((-s) • A) 1 0 + a₃ * NormedSpace.exp ((-s) • A) 2 0) s := by
        have h := hd_entry s 2 0
        convert h using 1
        simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_two_zero,
          wienerMatrix_two_one, wienerMatrix_two_two, zero_mul, zero_add, neg_add_rev,
          neg_mul, neg_neg, A]
        ring
      have he3 : HasDerivAt rhs (g₁ * g₂ *
          (Real.exp (a₁ * s) * a₁ / ((a₁ - a₂) * (a₁ - a₃)) +
           Real.exp (a₂ * s) * a₂ / ((a₂ - a₁) * (a₂ - a₃)) +
           Real.exp (a₃ * s) * a₃ / ((a₃ - a₁) * (a₃ - a₂)))) s := by
        have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (a₁ * r)) (Real.exp (a₁ * s) * a₁) s := by
          simpa using ((hasDerivAt_id s).const_mul a₁).exp
        have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (a₂ * r)) (Real.exp (a₂ * s) * a₂) s := by
          simpa using ((hasDerivAt_id s).const_mul a₂).exp
        have hc : HasDerivAt (fun r : ℝ ↦ Real.exp (a₃ * r)) (Real.exp (a₃ * s) * a₃) s := by
          simpa using ((hasDerivAt_id s).const_mul a₃).exp
        exact (((ha.div_const _).add (hb.div_const _)).add (hc.div_const _)).const_mul (g₁ * g₂)
      convert he1.mul (he2.sub he3) using 1
      dsimp only [Pi.sub_apply, rhs]
      rw [h10 s]
      field_simp
      ring
    have hc : φ T = 0 := by
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
        (fun s ↦ (hφ s).deriv) T 0
      have h0_id : (1 : ℝ) / ((a₁ - a₂) * (a₁ - a₃)) +
          1 / ((a₂ - a₁) * (a₂ - a₃)) + 1 / ((a₃ - a₁) * (a₃ - a₂)) = 0 := by
        field_simp; ring
      have hφ0 : φ 0 = 0 := by
        change Real.exp (-a₃ * 0) * (NormedSpace.exp ((-0 : ℝ) • A) 2 0 -
          g₁ * g₂ * (Real.exp (a₁ * 0) / ((a₁ - a₂) * (a₁ - a₃)) +
            Real.exp (a₂ * 0) / ((a₂ - a₁) * (a₂ - a₃)) +
            Real.exp (a₃ * 0) / ((a₃ - a₁) * (a₃ - a₂)))) = 0
        simp only [neg_zero, zero_smul, NormedSpace.exp_zero,
          Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
          mul_zero, Real.exp_zero, h0_id, sub_zero]
      rwa [hφ0] at hconst
    dsimp [φ] at hc
    rcases mul_eq_zero.mp hc with he0 | hdiff
    · exact absurd he0 (Real.exp_pos _).ne'
    · exact sub_eq_zero.mp hdiff
  exact ⟨h10 T, h21_eq T, h20⟩

private lemma wiener_inv_coord_identities {a₁ a₂ a₃ e₁ e₂ e₃ g₁ g₂ lam : ℝ}
    (h12 : a₁ - a₂ ≠ 0) (h13 : a₁ - a₃ ≠ 0) (h23 : a₂ - a₃ ≠ 0)
    (h21 : a₂ - a₁ ≠ 0) (h31 : a₃ - a₁ ≠ 0) (h32 : a₃ - a₂ ≠ 0)
    (he1 : e₁ - 1 ≠ 0) (he2 : e₂ - 1 ≠ 0) (he3 : e₃ - 1 ≠ 0) :
    let x0 := lam / (e₁ - 1)
    let x1 := lam * g₁ * (1 / ((a₂ - a₁) * (e₁ - 1)) + 1 / ((a₁ - a₂) * (e₂ - 1)))
    let x2 := lam * g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (e₁ - 1)) +
      1 / ((a₁ - a₂) * (a₃ - a₂) * (e₂ - 1)) + 1 / ((a₁ - a₃) * (a₂ - a₃) * (e₃ - 1)))
    (e₁ - 1) * x0 = lam ∧
      (-g₁ * (e₁ - e₂) / (a₁ - a₂)) * x0 + (e₂ - 1) * x1 = 0 ∧
      (g₁ * g₂ * (e₁ / ((a₁ - a₂) * (a₁ - a₃)) + e₂ / ((a₂ - a₁) * (a₂ - a₃)) +
        e₃ / ((a₃ - a₁) * (a₃ - a₂)))) * x0 +
        (-g₂ * (e₂ - e₃) / (a₂ - a₃)) * x1 + (e₃ - 1) * x2 = 0 := by
  refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

private lemma oneCyclePoint_distinct_coords {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam =
      ![lam / (Real.exp (a₁ * T) - 1),
        lam * g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
          1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1))),
        lam * g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
          1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
          1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1)))] := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  set E := NormedSpace.exp ((-T) • A)
  let x0 : ℝ := lam / (Real.exp (a₁ * T) - 1)
  let x1 : ℝ := lam * g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
    1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1)))
  let x2 : ℝ := lam * g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
    1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
    1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1)))
  let X : Fin 3 → ℝ := ![x0, x1, x2]
  have hdet_unit : IsUnit (E - 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_neg_smul_wienerMatrix_sub_one ha₁ ha₂ ha₃ hT g₁ g₂)
  have hlt : E.IsLowerTriangular := isLowerTriangular_exp_smul_wienerMatrix a₁ a₂ a₃ g₁ g₂ (-T)
  have h01 : E 0 1 = 0 := hlt (by decide : (0 : Fin 3) < 1)
  have h02 : E 0 2 = 0 := hlt (by decide : (0 : Fin 3) < 2)
  have h12 : E 1 2 = 0 := hlt (by decide : (1 : Fin 3) < 2)
  have hdiag := exp_smul_wienerMatrix_diag a₁ a₂ a₃ g₁ g₂ (-T)
  have h00 : E 0 0 = Real.exp (a₁ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.1
  have h11 : E 1 1 = Real.exp (a₂ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.2.1
  have h22 : E 2 2 = Real.exp (a₃ * T) := by
    simpa [E, A, mul_neg, neg_mul, neg_neg] using hdiag.2.2
  have hsub := exp_neg_smul_wienerMatrix_subdiag_distinct (T := T) (g₁ := g₁) (g₂ := g₂)
    ha₁₂ ha₁₃ ha₂₃
  have h10 : E 1 0 = -g₁ * (Real.exp (a₁ * T) - Real.exp (a₂ * T)) / (a₁ - a₂) := hsub.1
  have h21 : E 2 1 = -g₂ * (Real.exp (a₂ * T) - Real.exp (a₃ * T)) / (a₂ - a₃) := hsub.2.1
  have h20 : E 2 0 = g₁ * g₂ * (Real.exp (a₁ * T) / ((a₁ - a₂) * (a₁ - a₃)) +
      Real.exp (a₂ * T) / ((a₂ - a₁) * (a₂ - a₃)) +
      Real.exp (a₃ * T) / ((a₃ - a₁) * (a₃ - a₂))) := hsub.2.2
  have hid := wiener_inv_coord_identities (g₁ := g₁) (g₂ := g₂) (lam := lam)
    (sub_ne_zero.mpr ha₁₂) (sub_ne_zero.mpr ha₁₃) (sub_ne_zero.mpr ha₂₃)
    (sub_ne_zero.mpr ha₁₂.symm) (sub_ne_zero.mpr ha₁₃.symm) (sub_ne_zero.mpr ha₂₃.symm)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT))).ne'
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₂ hT))).ne'
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₃ hT))).ne'
  have hsys : (E - 1) *ᵥ X = lam • inputVec := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    match i with
    | 0 =>
      simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
        Fin.reduceEq, Pi.smul_apply, inputVec_zero, smul_eq_mul]
      change (E 0 0 - 1) * x0 + (E 0 1 - 0) * x1 + (E 0 2 - 0) * x2 = lam * 1
      rw [h00, h01, h02]
      linarith [hid.1]
    | 1 =>
      simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        Fin.reduceEq, Pi.smul_apply, inputVec_one, smul_eq_mul]
      change (E 1 0 - 0) * x0 + (E 1 1 - 1) * x1 + (E 1 2 - 0) * x2 = lam * 0
      rw [h10, h11, h12]
      linarith [hid.2.1]
    | 2 =>
      simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, Pi.smul_apply, inputVec_two, smul_eq_mul]
      change (E 2 0 - 0) * x0 + (E 2 1 - 0) * x1 + (E 2 2 - 1) * x2 = lam * 0
      rw [h20, h21, h22]
      linarith [hid.2.2]
  have hmul := congrArg ((E - 1)⁻¹ *ᵥ ·) hsys
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  exact hmul.symm

/-- First coordinate formula `X_0 = λ / (exp(a₁ T) - 1)` for the 1-cycle fixed point. -/
theorem oneCyclePoint_zero_apply {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam 0 =
      lam / (Real.exp (a₁ * T) - 1) := by
  rw [oneCyclePoint_distinct_coords ha₁ ha₂ ha₃ ha₁₂ ha₁₃ ha₂₃ hT]
  rfl

/-- Second coordinate closed-form formula for the 1-cycle fixed point. -/
theorem oneCyclePoint_one_apply {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam 1 =
      lam * g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
        1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1))) := by
  rw [oneCyclePoint_distinct_coords ha₁ ha₂ ha₃ ha₁₂ ha₁₃ ha₂₃ hT]
  rfl

/-- Third coordinate closed-form formula for the 1-cycle fixed point. -/
theorem oneCyclePoint_two_apply {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam 2 =
      lam * g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
        1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
        1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1))) := by
  rw [oneCyclePoint_distinct_coords ha₁ ha₂ ha₃ ha₁₂ ha₁₃ ha₂₃ hT]
  rfl

private noncomputable def simplexRate (a₁ a₂ a₃ s t : ℝ) : ℝ :=
  a₁ + s * (a₂ - a₁) + t * (a₃ - a₁)

private lemma simplexRate_pos {a₁ a₂ a₃ s t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t ≤ 1) :
    0 < simplexRate a₁ a₂ a₃ s t := by
  have hrew : simplexRate a₁ a₂ a₃ s t = (1 - s - t) * a₁ + s * a₂ + t * a₃ := by
    dsimp [simplexRate]; ring
  rw [hrew]
  have h1 : 0 ≤ (1 - s - t) * a₁ := mul_nonneg (by linarith) ha₁.le
  have h2 : 0 ≤ s * a₂ := mul_nonneg hs0 ha₂.le
  have h3 : 0 ≤ t * a₃ := mul_nonneg ht0 ha₃.le
  by_cases hs : 0 < s
  · linarith [mul_pos hs ha₂]
  · by_cases ht : 0 < t
    · linarith [mul_pos ht ha₃]
    · have : 0 < 1 - s - t := by linarith
      linarith [mul_pos this ha₁]

private noncomputable def clampedSimplexRate (a₁ a₂ a₃ s t : ℝ) : ℝ :=
  let s' := max 0 (min 1 s)
  let t' := max 0 (min (1 - s') t)
  simplexRate a₁ a₂ a₃ s' t'

private lemma clampedSimplexRate_eq {a₁ a₂ a₃ s t : ℝ}
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t ≤ 1) :
    clampedSimplexRate a₁ a₂ a₃ s t = simplexRate a₁ a₂ a₃ s t := by
  have hs1 : s ≤ 1 := by linarith
  have ht1 : t ≤ 1 - s := by linarith
  simp [clampedSimplexRate, min_eq_right hs1, max_eq_right hs0, min_eq_right ht1, max_eq_right ht0]

private lemma clampedSimplexRate_pos {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (s t : ℝ) :
    0 < clampedSimplexRate a₁ a₂ a₃ s t := by
  dsimp [clampedSimplexRate]
  set s' := max 0 (min 1 s)
  set t' := max 0 (min (1 - s') t)
  have hs0 : 0 ≤ s' := le_max_left _ _
  have hs1 : s' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ht0 : 0 ≤ t' := le_max_left _ _
  have ht1 : t' ≤ 1 - s' := max_le (sub_nonneg.mpr hs1) (min_le_left _ _)
  exact simplexRate_pos ha₁ ha₂ ha₃ hs0 ht0 (by linarith)

private lemma continuous_clampedSimplexRate (a₁ a₂ a₃ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ clampedSimplexRate a₁ a₂ a₃ p.1 p.2) := by
  dsimp [clampedSimplexRate, simplexRate]
  have hs : Continuous (fun p : ℝ × ℝ ↦ max 0 (min 1 p.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have ht : Continuous (fun p : ℝ × ℝ ↦ max 0 (min (1 - max 0 (min 1 p.1)) p.2)) :=
    continuous_const.max ((continuous_const.sub hs).min continuous_snd)
  exact (continuous_const.add (hs.mul continuous_const)).add (ht.mul continuous_const)

private noncomputable def intOneCycle1 (a₁ a₂ g₁ T : ℝ) : ℝ :=
  g₁ * ∫ s in (0 : ℝ)..1, (-T * phiExp' (clampedSimplexRate a₁ a₂ a₁ s 0 * T))

private noncomputable def intOneCycle2 (a₁ a₂ a₃ g₁ g₂ T : ℝ) : ℝ :=
  g₁ * g₂ * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
    T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T)

private lemma intOneCycle_distinct_eq {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    intOneCycle1 a₁ a₂ g₁ T =
        g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
          1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1))) ∧
      intOneCycle2 a₁ a₂ a₃ g₁ g₂ T =
        g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
          1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
          1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1))) := by
  have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha₁₂
  have h13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr ha₁₃
  have h23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr ha₂₃
  have h21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₂.symm
  have h31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₃.symm
  have h32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr ha₂₃.symm
  have hT_ne : T ≠ 0 := hT.ne'
  have hcont_phi' : ContinuousOn phiExp' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp' hx).continuousAt.continuousWithinAt
  have hcont_phi'' : ContinuousOn phiExp'' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp'' hx).continuousAt.continuousWithinAt
  have hint1 : ∫ s in (0 : ℝ)..1, (-T * phiExp' (clampedSimplexRate a₁ a₂ a₁ s 0 * T)) =
      1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
        1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1)) := by
    have hcongr1 : Set.EqOn
        (fun s : ℝ ↦ -T * phiExp' (clampedSimplexRate a₁ a₂ a₁ s 0 * T))
        (fun s : ℝ ↦ -T * phiExp' (simplexRate a₁ a₂ a₁ s 0 * T)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      dsimp only
      rw [clampedSimplexRate_eq hs.1 le_rfl (by linarith [hs.2])]
    rw [integral_congr hcongr1]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -phiExp (simplexRate a₁ a₂ a₁ r 0 * T) / (a₂ - a₁))
          (-T * phiExp' (simplexRate a₁ a₂ a₁ s 0 * T)) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hr : 0 < simplexRate a₁ a₂ a₁ s 0 * T :=
        mul_pos (simplexRate_pos ha₁ ha₂ ha₁ hs.1 le_rfl (by linarith [hs.2])) hT
      have hlin : HasDerivAt (fun r : ℝ ↦ simplexRate a₁ a₂ a₁ r 0 * T)
          ((a₂ - a₁) * T) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ a₁ + r * (a₂ - a₁) + 0 * (a₁ - a₁)) (a₂ - a₁) s := by
          simpa using (((hasDerivAt_id s).mul_const (a₂ - a₁)).const_add a₁).add_const
            (0 * (a₁ - a₁))
        exact h1.mul_const T
      exact (((hasDerivAt_phiExp hr).comp s hlin).neg.div_const (a₂ - a₁)).congr_deriv
        (by field_simp)
    have hint_able : IntervalIntegrable
        (fun s : ℝ ↦ -T * phiExp' (simplexRate a₁ a₂ a₁ s 0 * T)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine continuousOn_const.mul (hcont_phi'.comp ?_ fun s hs ↦ ?_)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).add
          continuous_const).mul continuous_const).continuousOn
      · exact mul_pos (simplexRate_pos ha₁ ha₂ ha₁ hs.1 le_rfl (by linarith [hs.2])) hT
    rw [integral_eq_sub_of_hasDerivAt hd hint_able]
    simp only [simplexRate, one_mul, zero_mul, add_zero, add_sub_cancel, phiExp]
    field_simp
    ring
  have hint2_inner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(1 - s), T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T) =
        (T / (a₃ - a₁)) * (phiExp' (simplexRate a₁ a₂ a₃ s (1 - s) * T) -
          phiExp' (simplexRate a₁ a₂ a₃ s 0 * T)) := by
    intro s hs
    have hcongr2 : Set.EqOn
        (fun t : ℝ ↦ T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T))
        (fun t : ℝ ↦ T ^ 2 * phiExp'' (simplexRate a₁ a₂ a₃ s t * T)) (Set.uIcc 0 (1 - s)) := by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hs.2)]
      intro t ht
      dsimp only
      rw [clampedSimplexRate_eq hs.1 ht.1 (by linarith [ht.2])]
    rw [integral_congr hcongr2]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - s),
        HasDerivAt (fun r : ℝ ↦ (T / (a₃ - a₁)) * phiExp' (simplexRate a₁ a₂ a₃ s r * T))
          (T ^ 2 * phiExp'' (simplexRate a₁ a₂ a₃ s t * T)) t := by
      intro t ht
      rw [Set.uIcc_of_le (sub_nonneg.mpr hs.2)] at ht
      have hr : 0 < simplexRate a₁ a₂ a₃ s t * T :=
        mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 ht.1 (by linarith [ht.2])) hT
      have hlin : HasDerivAt (fun r : ℝ ↦ simplexRate a₁ a₂ a₃ s r * T)
          ((a₃ - a₁) * T) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ a₁ + s * (a₂ - a₁) + r * (a₃ - a₁)) (a₃ - a₁) t := by
          simpa using ((hasDerivAt_id t).mul_const (a₃ - a₁)).const_add (a₁ + s * (a₂ - a₁))
        exact h1.mul_const T
      exact (((hasDerivAt_phiExp' hr).comp t hlin).const_mul (T / (a₃ - a₁))).congr_deriv
        (by field_simp)
    have hint_able : IntervalIntegrable
        (fun t : ℝ ↦ T ^ 2 * phiExp'' (simplexRate a₁ a₂ a₃ s t * T))
        MeasureTheory.volume 0 (1 - s) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (sub_nonneg.mpr hs.2) ?_
      refine continuousOn_const.mul (hcont_phi''.comp ?_ fun t ht ↦ ?_)
      · exact ((continuous_const.add (continuous_id.mul continuous_const)).mul
          continuous_const).continuousOn
      · exact mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 ht.1 (by linarith [ht.2])) hT
    rw [integral_eq_sub_of_hasDerivAt hd hint_able, ← mul_sub]
  have hint2 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
      T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T) =
      1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
        1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
        1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1)) := by
    have hcongr : Set.EqOn
        (fun s : ℝ ↦ ∫ t in (0 : ℝ)..(1 - s),
          T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T))
        (fun s : ℝ ↦ (T / (a₃ - a₁)) * (phiExp' (simplexRate a₁ a₂ a₃ s (1 - s) * T) -
          phiExp' (simplexRate a₁ a₂ a₃ s 0 * T))) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hint2_inner
    rw [integral_congr hcongr]
    let prim : ℝ → ℝ := fun r ↦
      (1 / ((a₃ - a₁) * (a₂ - a₃))) * phiExp (simplexRate a₁ a₂ a₃ r (1 - r) * T) -
        (1 / ((a₃ - a₁) * (a₂ - a₁))) * phiExp (simplexRate a₁ a₂ a₃ r 0 * T)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt prim ((T / (a₃ - a₁)) * (phiExp' (simplexRate a₁ a₂ a₃ s (1 - s) * T) -
          phiExp' (simplexRate a₁ a₂ a₃ s 0 * T))) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hr1 : 0 < simplexRate a₁ a₂ a₃ s (1 - s) * T :=
        mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 (sub_nonneg.mpr hs.2) (by linarith)) hT
      have hr0 : 0 < simplexRate a₁ a₂ a₃ s 0 * T :=
        mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 le_rfl (by linarith [hs.2])) hT
      have hlin1 : HasDerivAt (fun r : ℝ ↦ simplexRate a₁ a₂ a₃ r (1 - r) * T)
          ((a₂ - a₃) * T) s := by
        have heq : (fun r : ℝ ↦ simplexRate a₁ a₂ a₃ r (1 - r) * T) =
            fun r : ℝ ↦ (a₃ + r * (a₂ - a₃)) * T := by
          funext r; dsimp [simplexRate]; ring
        rw [heq]
        simpa using (((hasDerivAt_id s).mul_const (a₂ - a₃)).const_add a₃).mul_const T
      have hlin0 : HasDerivAt (fun r : ℝ ↦ simplexRate a₁ a₂ a₃ r 0 * T)
          ((a₂ - a₁) * T) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ a₁ + r * (a₂ - a₁) + 0 * (a₃ - a₁)) (a₂ - a₁) s := by
          simpa using (((hasDerivAt_id s).mul_const (a₂ - a₁)).const_add a₁).add_const
            (0 * (a₃ - a₁))
        exact h1.mul_const T
      exact ((((hasDerivAt_phiExp hr1).comp s hlin1).const_mul
        (1 / ((a₃ - a₁) * (a₂ - a₃)))).sub
        (((hasDerivAt_phiExp hr0).comp s hlin0).const_mul
          (1 / ((a₃ - a₁) * (a₂ - a₁))))).congr_deriv (by field_simp)
    have hint_able : IntervalIntegrable
        (fun s : ℝ ↦ (T / (a₃ - a₁)) * (phiExp' (simplexRate a₁ a₂ a₃ s (1 - s) * T) -
          phiExp' (simplexRate a₁ a₂ a₃ s 0 * T))) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine continuousOn_const.mul ((hcont_phi'.comp ?_ fun s hs ↦ ?_).sub
        (hcont_phi'.comp ?_ fun s hs ↦ ?_))
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).add
          ((continuous_const.sub continuous_id).mul continuous_const)).mul
          continuous_const).continuousOn
      · exact mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 (sub_nonneg.mpr hs.2) (by linarith)) hT
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).add
          continuous_const).mul continuous_const).continuousOn
      · exact mul_pos (simplexRate_pos ha₁ ha₂ ha₃ hs.1 le_rfl (by linarith [hs.2])) hT
    rw [integral_eq_sub_of_hasDerivAt hd hint_able]
    simp only [prim, simplexRate, one_mul, zero_mul, sub_self, add_zero, sub_zero,
      add_sub_cancel, phiExp]
    field_simp
    ring
  exact ⟨by dsimp [intOneCycle1]; rw [hint1], by dsimp [intOneCycle2]; rw [hint2]⟩

private lemma oneCyclePoint_eq_intOneCycle {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1 =
      ![phiExp (a₁ * T), intOneCycle1 a₁ a₂ g₁ T, intOneCycle2 a₁ a₂ a₃ g₁ g₂ T] := by
  let P := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let lhs : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q ↦
    oneCyclePoint (wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) T 1
  let rhs : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q ↦
    ![phiExp (q.1 * T), intOneCycle1 q.1 q.2.1 g₁ T, intOneCycle2 q.1 q.2.1 q.2.2 g₁ g₂ T]
  have hcont_phi' : ContinuousOn phiExp' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp' hx).continuousAt.continuousWithinAt
  have hcont_phi'' : ContinuousOn phiExp'' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp'' hx).continuousAt.continuousWithinAt
  have hcont_lhs : ContinuousOn lhs P := by
    intro p hp
    have hw : Continuous (fun q : ℝ × ℝ × ℝ ↦ wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          wienerMatrix_zero_zero, wienerMatrix_zero_one, wienerMatrix_zero_two,
          wienerMatrix_one_zero, wienerMatrix_one_one, wienerMatrix_one_two,
          wienerMatrix_two_zero, wienerMatrix_two_one, wienerMatrix_two_two]
      · exact continuous_fst.neg
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_fst.comp continuous_snd).neg
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_snd.comp continuous_snd).neg
    have hmat_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
        NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1) := by
      simpa [Function.comp_def, Pi.sub_def] using
        (continuous_exp_matrix3.comp (hw.const_smul (-T))).sub
          (continuous_const (y := (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    have hdet_ne :
        (NormedSpace.exp ((-T) • wienerMatrix p.1 p.2.1 p.2.2 g₁ g₂) - 1).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_exp_neg_smul_wienerMatrix_sub_one hp.1 hp.2.1 hp.2.2 hT g₁ g₂)).ne_zero
    have hinv_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
        (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1)⁻¹) p := by
      have hadj : Continuous (fun q : ℝ × ℝ × ℝ ↦
          (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).adjugate) :=
        hmat_cont.matrix_adjugate
      have hdet : Continuous (fun q : ℝ × ℝ × ℝ ↦
          (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).det) :=
        hmat_cont.matrix_det
      have hEq : (fun q : ℝ × ℝ × ℝ ↦
          (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1)⁻¹) =
          fun q ↦ (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).det⁻¹ •
            (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).adjugate := by
        funext q; rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [hEq]
      exact (hdet.continuousAt.inv₀ hdet_ne).smul hadj.continuousAt
    have hvec_cont : ContinuousAt lhs p := by
      simp only [lhs, oneCyclePoint_apply, one_smul]
      refine continuousAt_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hij : ∀ j : Fin 3, ContinuousAt
          (fun q : ℝ × ℝ × ℝ ↦
            (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1)⁻¹ i j) p :=
        fun j ↦ (continuous_apply_apply i j).continuousAt.comp hinv_cont
      exact (((hij 0).tendsto.mul tendsto_const_nhds).add
        ((hij 1).tendsto.mul tendsto_const_nhds)).add
        ((hij 2).tendsto.mul tendsto_const_nhds)
    exact hvec_cont.continuousWithinAt
  have hcont_clamp : Continuous (fun r : P × ℝ × ℝ ↦
      clampedSimplexRate r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2.1 r.2.2 * T) := by
    dsimp [clampedSimplexRate, simplexRate]
    have h1 : Continuous (fun r : P × ℝ × ℝ ↦ r.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun r : P × ℝ × ℝ ↦ r.1.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have h3 : Continuous (fun r : P × ℝ × ℝ ↦ r.1.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hs : Continuous (fun r : P × ℝ × ℝ ↦ max 0 (min 1 r.2.1)) :=
      continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
    have ht : Continuous (fun r : P × ℝ × ℝ ↦
        max 0 (min (1 - max 0 (min 1 r.2.1)) r.2.2)) :=
      continuous_const.max
        ((continuous_const.sub hs).min (continuous_snd.comp continuous_snd))
    exact ((h1.add (hs.mul (h2.sub h1))).add (ht.mul (h3.sub h1))).mul continuous_const
  have hcont_rhs : ContinuousOn rhs P := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    match i with
    | 0 =>
      have hcont_phi : ContinuousOn phiExp (Set.Ioi 0) :=
        fun x hx ↦ (hasDerivAt_phiExp hx).continuousAt.continuousWithinAt
      exact hcont_phi.comp (continuous_fst.mul continuous_const).continuousOn
        fun p hp ↦ mul_pos hp.1 hT
    | 1 =>
      dsimp [rhs, intOneCycle1]
      refine continuousOn_const.mul ?_
      rw [continuousOn_iff_continuous_domRestrict]
      have hparam1 : Continuous (Function.uncurry fun (q : P) (s : ℝ) ↦
          -T * phiExp' (clampedSimplexRate q.1.1 q.1.2.1 q.1.1 s 0 * T)) := by
        refine continuous_const.mul (hcont_phi'.comp_continuous ?_ fun ⟨q, s⟩ ↦
          mul_pos (clampedSimplexRate_pos q.2.1 q.2.2.1 q.2.1 s 0) hT)
        have hmap : (fun r : P × ℝ ↦ clampedSimplexRate r.1.1.1 r.1.1.2.1 r.1.1.1 r.2 0 * T) =
            (fun r : P × ℝ × ℝ ↦ clampedSimplexRate r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2.1 r.2.2 * T) ∘
              fun r : P × ℝ ↦ (⟨(r.1.1.1, r.1.1.2.1, r.1.1.1),
                ⟨r.1.2.1, r.1.2.2.1, r.1.2.1⟩⟩, (r.2, 0)) := rfl
        rw [hmap]
        refine hcont_clamp.comp (Continuous.prodMk ?_ (continuous_snd.prodMk continuous_const))
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_fst.comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hparam1 0 1
    | 2 =>
      dsimp [rhs, intOneCycle2]
      refine continuousOn_const.mul ?_
      rw [continuousOn_iff_continuous_domRestrict]
      have hinner : Continuous (Function.uncurry fun (r : P × ℝ) (t : ℝ) ↦
          T ^ 2 * phiExp'' (clampedSimplexRate r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2 t * T)) := by
        have harg : Continuous (fun x : (P × ℝ) × ℝ ↦
            clampedSimplexRate x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.1.2 x.2 * T) :=
          hcont_clamp.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        exact continuous_const.mul (hcont_phi''.comp_continuous harg
          fun x ↦ mul_pos
            (clampedSimplexRate_pos x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2) hT)
      have hparam2 : Continuous (Function.uncurry fun (q : P) (s : ℝ) ↦
          ∫ t in (0 : ℝ)..(1 - s),
            T ^ 2 * phiExp'' (clampedSimplexRate q.1.1 q.1.2.1 q.1.2.2 s t * T)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hinner (continuous_const.sub continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hparam2 0 1
  let seq : ℕ → ℝ × ℝ × ℝ := fun n ↦
    (a₁ + 1 / ((n : ℝ) + 1), a₂ + 2 / ((n : ℝ) + 1), a₃ + 3 / ((n : ℝ) + 1))
  have hp0 : (a₁, a₂, a₃) ∈ P := ⟨ha₁, ha₂, ha₃⟩
  have hseq_mem : ∀ n : ℕ, seq n ∈ P := fun n ↦
    ⟨by change 0 < a₁ + 1 / ((n : ℝ) + 1); positivity,
     by change 0 < a₂ + 2 / ((n : ℝ) + 1); positivity,
     by change 0 < a₃ + 3 / ((n : ℝ) + 1); positivity⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ a₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 a₁) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 1)
  have h2 : Tendsto (fun n : ℕ ↦ a₂ + 2 / ((n : ℝ) + 1)) atTop (𝓝 a₂) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 2)
  have h3 : Tendsto (fun n : ℕ ↦ a₃ + 3 / ((n : ℝ) + 1)) atTop (𝓝 a₃) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 3)
  have htend : Tendsto seq atTop (𝓝 (a₁, a₂, a₃)) := h1.prodMk_nhds (h2.prodMk_nhds h3)
  have hev_ne : ∀ (a b c d : ℝ), c ≠ d →
      Tendsto (fun n : ℕ ↦ a + c / ((n : ℝ) + 1)) atTop (𝓝 a) →
      Tendsto (fun n : ℕ ↦ b + d / ((n : ℝ) + 1)) atTop (𝓝 b) →
      ∀ᶠ n : ℕ in atTop, a + c / ((n : ℝ) + 1) ≠ b + d / ((n : ℝ) + 1) := by
    intro a b c d hcd hta htb
    by_cases hab : a = b
    · subst hab
      refine Filter.Eventually.of_forall fun n heq ↦ hcd ?_
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact (div_left_inj₀ hn).mp (add_left_cancel heq)
    · filter_upwards [(hta.sub htb).eventually_ne (sub_ne_zero.mpr hab)] with n hn heq
      exact hn (sub_eq_zero.mpr heq)
  have hd12_ev := hev_ne a₁ a₂ 1 2 (by norm_num) h1 h2
  have hd13_ev := hev_ne a₁ a₃ 1 3 (by norm_num) h1 h3
  have hd23_ev := hev_ne a₂ a₃ 2 3 (by norm_num) h2 h3
  have hseq_eq : ∀ᶠ n : ℕ in atTop, lhs (seq n) = rhs (seq n) := by
    filter_upwards [hd12_ev, hd13_ev, hd23_ev] with n hd12 hd13 hd23
    have hmem := hseq_mem n
    have hl := oneCyclePoint_distinct_coords (g₁ := g₁) (g₂ := g₂) (lam := 1)
      hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    have hr := intOneCycle_distinct_eq (g₁ := g₁) (g₂ := g₂)
      hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    dsimp only [lhs, rhs]
    rw [hl, hr.1, hr.2]
    ext i
    fin_cases i <;> simp [phiExp]
  have htend_within : Tendsto seq atTop (𝓝[P] (a₁, a₂, a₃)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend
      (Filter.Eventually.of_forall hseq_mem)
  have hl_lim := (hcont_lhs (a₁, a₂, a₃) hp0).tendsto.comp htend_within
  have hr_lim := (hcont_rhs (a₁, a₂, a₃) hp0).tendsto.comp htend_within
  have hr_lim' : Tendsto (lhs ∘ seq) atTop (𝓝 (rhs (a₁, a₂, a₃))) :=
    hr_lim.congr' (by filter_upwards [hseq_eq] with n hn; exact hn.symm)
  exact tendsto_nhds_unique hl_lim hr_lim'

/-- **Coordinatewise strict positivity of the 1-cycle fixed point**: for `0 < a₁, a₂, a₃`,
`0 < g₁, g₂`, `0 < T`, and `0 < lam`, every coordinate of
`oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam` is strictly positive. -/
theorem oneCyclePoint_pos {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam) (i : Fin 3) :
    0 < oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam i := by
  rw [oneCyclePoint_smul, Pi.smul_apply, smul_eq_mul]
  refine mul_pos hlam ?_
  rw [oneCyclePoint_eq_intOneCycle ha₁ ha₂ ha₃ hT]
  have hcont_phi' : ContinuousOn phiExp' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp' hx).continuousAt.continuousWithinAt
  have hcont_phi'' : ContinuousOn phiExp'' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp'' hx).continuousAt.continuousWithinAt
  match i with
  | 0 =>
    change 0 < phiExp (a₁ * T)
    dsimp only [phiExp]
    exact one_div_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT)))
  | 1 =>
    change 0 < intOneCycle1 a₁ a₂ g₁ T
    dsimp only [intOneCycle1]
    refine mul_pos hg₁ (intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩)
    · refine continuousOn_const.mul (hcont_phi'.comp ?_ fun s _ ↦
        mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₁ s 0) hT)
      exact (((continuous_clampedSimplexRate a₁ a₂ a₁).comp
        (continuous_id.prodMk continuous_const)).mul continuous_const).continuousOn
    · intro s _
      have hr : 0 < clampedSimplexRate a₁ a₂ a₁ s 0 * T :=
        mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₁ s 0) hT
      have he : 1 < Real.exp (clampedSimplexRate a₁ a₂ a₁ s 0 * T) :=
        Real.one_lt_exp_iff.mpr hr
      have hneg : phiExp' (clampedSimplexRate a₁ a₂ a₁ s 0 * T) < 0 := by
        dsimp [phiExp']
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (pow_pos (sub_pos.mpr he) 2)
      nlinarith
    · have hr : 0 < clampedSimplexRate a₁ a₂ a₁ 0 0 * T :=
        mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₁ 0 0) hT
      have he : 1 < Real.exp (clampedSimplexRate a₁ a₂ a₁ 0 0 * T) :=
        Real.one_lt_exp_iff.mpr hr
      have hneg : phiExp' (clampedSimplexRate a₁ a₂ a₁ 0 0 * T) < 0 := by
        dsimp [phiExp']
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (pow_pos (sub_pos.mpr he) 2)
      nlinarith
  | 2 =>
    change 0 < intOneCycle2 a₁ a₂ a₃ g₁ g₂ T
    dsimp only [intOneCycle2]
    refine mul_pos (mul_pos hg₁ hg₂) (intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩)
    · have hcont2 : Continuous (Function.uncurry fun (s : ℝ) (t : ℝ) ↦
          T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T)) :=
        continuous_const.mul (hcont_phi''.comp_continuous
          ((continuous_clampedSimplexRate a₁ a₂ a₃).mul continuous_const)
          fun p ↦ mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ p.1 p.2) hT)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hcont2 (continuous_const.sub continuous_id)).continuousOn
    · intro s hs
      refine intervalIntegral.integral_nonneg (sub_nonneg.mpr hs.2) fun t _ ↦ ?_
      exact mul_nonneg (sq_nonneg T)
        (phiExp''_pos (mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ s t) hT)).le
    · simp only [sub_zero]
      refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
        ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      · refine continuousOn_const.mul (hcont_phi''.comp ?_ fun t _ ↦
          mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 t) hT)
        exact (((continuous_clampedSimplexRate a₁ a₂ a₃).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const).continuousOn
      · intro t _
        exact mul_nonneg (sq_nonneg T)
          (phiExp''_pos (mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 t) hT)).le
      · exact mul_pos (sq_nonneg T |>.lt_of_ne' (pow_ne_zero 2 hT.ne'))
          (phiExp''_pos (mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 0) hT))

/-- Continuity of `T ↦ linearOutput (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1)` on
`(0, ∞)`. -/
theorem continuousOn_linearOutput_oneCyclePoint {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    ContinuousOn (fun T : ℝ ↦ linearOutput (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1))
      (Set.Ioi 0) := by
  intro T hT
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hmat_cont : Continuous (fun u : ℝ ↦ NormedSpace.exp ((-u) • A) - 1) :=
    (continuous_exp_matrix3.comp (continuous_neg.smul continuous_const)).sub continuous_const
  have hdet_ne : (NormedSpace.exp ((-T) • A) - 1).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_neg_smul_wienerMatrix_sub_one ha₁ ha₂ ha₃ hT g₁ g₂)).ne_zero
  have hinv_cont : ContinuousAt (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) - 1)⁻¹) T := by
    have hadj : Continuous (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) - 1).adjugate) :=
      hmat_cont.matrix_adjugate
    have hdet : Continuous (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) - 1).det) :=
      hmat_cont.matrix_det
    have hEq : (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) - 1)⁻¹) =
        fun u ↦ (NormedSpace.exp ((-u) • A) - 1).det⁻¹ •
          (NormedSpace.exp ((-u) • A) - 1).adjugate := by
      funext u; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hEq]
    exact (hdet.continuousAt.inv₀ hdet_ne).smul hadj.continuousAt
  have hcoord : ContinuousAt
      (fun u : ℝ ↦ linearOutput (oneCyclePoint A u 1)) T := by
    simp only [linearOutput_apply, oneCyclePoint_apply, one_smul, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    have hij : ∀ j : Fin 3,
        ContinuousAt (fun u : ℝ ↦ (NormedSpace.exp ((-u) • A) - 1)⁻¹ 2 j) T := fun j ↦
      (continuous_apply_apply 2 j).continuousAt.comp hinv_cont
    exact (((hij 0).tendsto.mul tendsto_const_nhds).add
      ((hij 1).tendsto.mul tendsto_const_nhds)).add
      ((hij 2).tendsto.mul tendsto_const_nhds)
  exact hcoord.continuousWithinAt

/-- **Strict monotonicity of the 1-cycle unit-dose output**: for `0 < a₁, a₂, a₃` and `0 < g₁, g₂`,
the scalar map `T ↦ linearOutput (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1)` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_linearOutput_oneCyclePoint {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    StrictAntiOn (fun T : ℝ ↦ linearOutput (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1))
      (Set.Ioi 0) := by
  have hterm_anti : ∀ {c : ℝ}, 0 < c →
      StrictAntiOn (fun T : ℝ ↦ T ^ 2 * phiExp'' (c * T)) (Set.Ioi 0) := by
    intro c hc
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro T hT
      have hcT : 0 < c * T := mul_pos hc hT
      exact ((continuousAt_id.pow 2).mul ((hasDerivAt_phiExp'' hcT).continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).continuousWithinAt
    · intro T hT
      rw [interior_Ioi] at hT
      have hT0 : 0 < T := hT
      have hcT : 0 < c * T := mul_pos hc hT0
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 * phiExp'' (c * u))
          (T * (2 * phiExp'' (c * T) + (c * T) * phiExp''' (c * T))) T := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * T) T := by simpa using hasDerivAt_pow 2 T
        have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c T := by
          simpa using (hasDerivAt_id T).const_mul c
        have h2 : HasDerivAt (fun u : ℝ ↦ phiExp'' (c * u)) (phiExp''' (c * T) * c) T :=
          (hasDerivAt_phiExp'' hcT).comp T hlin
        exact (h1.mul h2).congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_neg_of_pos_of_neg hT0 (two_mul_phiExp''_add_mul_phiExp'''_neg hcT)
  intro T₁ hT₁ T₂ hT₂ hT12
  simp only [linearOutput_apply]
  rw [oneCyclePoint_eq_intOneCycle ha₁ ha₂ ha₃ hT₁, oneCyclePoint_eq_intOneCycle ha₁ ha₂ ha₃ hT₂]
  change intOneCycle2 a₁ a₂ a₃ g₁ g₂ T₂ < intOneCycle2 a₁ a₂ a₃ g₁ g₂ T₁
  dsimp only [intOneCycle2]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hg₁ hg₂)
  have hcont_phi'' : ContinuousOn phiExp'' (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_phiExp'' hx).continuousAt.continuousWithinAt
  have houter_cont : ∀ T : ℝ, 0 < T → ContinuousOn
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..(1 - s),
        T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T)) (Set.Icc 0 1) := by
    intro T hT
    have hcont2 : Continuous (Function.uncurry fun (s : ℝ) (t : ℝ) ↦
        T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T)) :=
      continuous_const.mul (hcont_phi''.comp_continuous
        ((continuous_clampedSimplexRate a₁ a₂ a₃).mul continuous_const)
        fun p ↦ mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ p.1 p.2) hT)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hcont2 (continuous_const.sub continuous_id)).continuousOn
  have hdiff_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (∫ t in (0 : ℝ)..(1 - s), T₁ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₁)) -
        (∫ t in (0 : ℝ)..(1 - s), T₂ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₂)) := by
    intro s hs
    have hle : (∫ t in (0 : ℝ)..(1 - s), T₂ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₂)) ≤
        (∫ t in (0 : ℝ)..(1 - s), T₁ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₁)) := by
      refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hs.2) ?_ ?_ fun t _ ↦ ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc (sub_nonneg.mpr hs.2) ?_
        refine continuousOn_const.mul (hcont_phi''.comp ?_ fun t _ ↦
          mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ s t) hT₂)
        exact (((continuous_clampedSimplexRate a₁ a₂ a₃).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const).continuousOn
      · refine ContinuousOn.intervalIntegrable_of_Icc (sub_nonneg.mpr hs.2) ?_
        refine continuousOn_const.mul (hcont_phi''.comp ?_ fun t _ ↦
          mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ s t) hT₁)
        exact (((continuous_clampedSimplexRate a₁ a₂ a₃).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const).continuousOn
      · exact (hterm_anti (clampedSimplexRate_pos ha₁ ha₂ ha₃ s t) hT₁ hT₂ hT12).le
    linarith
  have hdiff_pos0 :
      0 < (∫ t in (0 : ℝ)..(1 - 0), T₁ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ 0 t * T₁)) -
        (∫ t in (0 : ℝ)..(1 - 0), T₂ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ 0 t * T₂)) := by
    simp only [sub_zero]
    have hcont_t : ∀ T : ℝ, 0 < T → ContinuousOn
        (fun t : ℝ ↦ T ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ 0 t * T)) (Set.Icc 0 1) := by
      intro T hT
      refine continuousOn_const.mul (hcont_phi''.comp ?_ fun t _ ↦
        mul_pos (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 t) hT)
      exact (((continuous_clampedSimplexRate a₁ a₂ a₃).comp
        (continuous_const.prodMk continuous_id)).mul continuous_const).continuousOn
    rw [← intervalIntegral.integral_sub
      ((hcont_t T₁ hT₁).intervalIntegrable_of_Icc zero_le_one)
      ((hcont_t T₂ hT₂).intervalIntegrable_of_Icc zero_le_one)]
    refine intervalIntegral.integral_pos zero_lt_one ((hcont_t T₁ hT₁).sub (hcont_t T₂ hT₂))
      (fun t _ ↦ sub_nonneg.mpr
        ((hterm_anti (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 t) hT₁ hT₂ hT12).le))
      ⟨0, ⟨le_rfl, zero_le_one⟩, sub_pos.mpr
        (hterm_anti (clampedSimplexRate_pos ha₁ ha₂ ha₃ 0 0) hT₁ hT₂ hT12)⟩
  have houter_int : 0 < ∫ s in (0 : ℝ)..1,
      ((∫ t in (0 : ℝ)..(1 - s), T₁ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₁)) -
        (∫ t in (0 : ℝ)..(1 - s), T₂ ^ 2 * phiExp'' (clampedSimplexRate a₁ a₂ a₃ s t * T₂))) :=
    intervalIntegral.integral_pos zero_lt_one
      ((houter_cont T₁ hT₁).sub (houter_cont T₂ hT₂))
      (fun s hs ↦ hdiff_nonneg s ⟨hs.1.le, hs.2⟩)
      ⟨0, ⟨le_rfl, zero_le_one⟩, hdiff_pos0⟩
  rw [intervalIntegral.integral_sub
    ((houter_cont T₁ hT₁).intervalIntegrable_of_Icc zero_le_one)
    ((houter_cont T₂ hT₂).intervalIntegrable_of_Icc zero_le_one)] at houter_int
  linarith

/-- **Existence and uniqueness of the 1-cycle**: for positive decay rates `0 < a₁, a₂, a₃`,
positive gains `0 < g₁, g₂`, and modulation functions `(F, Φ)` satisfying
`IsContinuousMonotoneModulation`, `IsNegativeFeedbackModulation`, and
`IsBoundedPositiveModulation`, the discrete firing map
`firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ` possesses a unique fixed point `X` in the
nonnegative orthant, and every coordinate of `X` is strictly positive. -/
theorem existsUnique_fixedPt_firingMap {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc1 : IsContinuousMonotoneModulation F Φ)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) :
    ∃! X : Fin 3 → ℝ, (∀ i, 0 ≤ X i) ∧
      firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  let u : ℝ → ℝ := fun T ↦ linearOutput (oneCyclePoint A T 1)
  let g : ℝ → ℝ := fun z ↦ F z * u (Φ z)
  have hu_pos : ∀ {T : ℝ}, 0 < T → 0 < u T := by
    intro T hT
    dsimp only [u]
    rw [linearOutput_apply]
    exact oneCyclePoint_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT zero_lt_one 2
  have hg_pos : ∀ {z : ℝ}, 0 ≤ z → 0 < g z := fun hz ↦
    mul_pos (hc3.pos_of_nonneg hz).2 (hu_pos (hc3.pos_of_nonneg hz).1)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hc1.1.mul ((continuousOn_linearOutput_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃).comp hc1.2.1
      fun z hz ↦ (hc3.pos_of_nonneg hz).1)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro z₁ hz₁ z₂ hz₂ hz12
    have hF1 : 0 < F z₁ := (hc3.pos_of_nonneg hz₁).2
    have hF2 : 0 < F z₂ := (hc3.pos_of_nonneg hz₂).2
    have hΦ1 : 0 < Φ z₁ := (hc3.pos_of_nonneg hz₁).1
    have hΦ2 : 0 < Φ z₂ := (hc3.pos_of_nonneg hz₂).1
    have hF_le : F z₂ ≤ F z₁ := hc2.1 hz₁ hz₂ hz12
    have hΦ_le : Φ z₁ ≤ Φ z₂ := hc2.2 hz₁ hz₂ hz12
    have hu_le : u (Φ z₂) ≤ u (Φ z₁) :=
      (strictAntiOn_linearOutput_oneCyclePoint ha₁ ha₂ ha₃ hg₁ hg₂).antitoneOn hΦ1 hΦ2 hΦ_le
    exact mul_le_mul hF_le hu_le (hu_pos hΦ2).le hF1.le
  let h : ℝ → ℝ := fun z ↦ z - g z
  have hh_cont : ContinuousOn h (Set.Icc 0 (g 0)) :=
    (continuousOn_id.sub hg_cont).mono fun z hz ↦ hz.1
  have hg0_nonneg : 0 ≤ g 0 := (hg_pos le_rfl).le
  have hh0 : h 0 ≤ 0 := by dsimp [h]; linarith [hg0_nonneg]
  have hhg0 : 0 ≤ h (g 0) := by
    dsimp [h]
    linarith [hg_anti (le_rfl : (0 : ℝ) ≤ 0) hg0_nonneg hg0_nonneg]
  obtain ⟨yBar, hyBar_mem, hyBar_root⟩ :=
    intermediate_value_Icc hg0_nonneg hh_cont ⟨hh0, hhg0⟩
  have hyBar_eq : g yBar = yBar := by
    dsimp [h] at hyBar_root
    linarith
  have hyBar_unique : ∀ z ≥ 0, g z = z → z = yBar := by
    intro z hz hgz
    rcases lt_trichotomy z yBar with hlt | rfl | hgt
    · have := hg_anti hz hyBar_mem.1 hlt.le
      linarith
    · rfl
    · have := hg_anti hyBar_mem.1 hz hgt.le
      linarith
  let X₀ : Fin 3 → ℝ := oneCyclePoint A (Φ yBar) (F yBar)
  have hX₀_pos : ∀ i, 0 < X₀ i := fun i ↦
    oneCyclePoint_pos ha₁ ha₂ ha₃ hg₁ hg₂
      (hc3.pos_of_nonneg hyBar_mem.1).1 (hc3.pos_of_nonneg hyBar_mem.1).2 i
  have hX₀_out : linearOutput X₀ = yBar := by
    change linearOutput (oneCyclePoint A (Φ yBar) (F yBar)) = yBar
    rw [oneCyclePoint_smul, linearOutput_apply, Pi.smul_apply, smul_eq_mul,
      ← linearOutput_apply (oneCyclePoint A (Φ yBar) 1)]
    exact hyBar_eq
  have hX₀_fix : firingMap A F Φ X₀ = X₀ := by
    refine (firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃ ?_).mpr ?_
    · rw [hX₀_out]; exact (hc3.pos_of_nonneg hyBar_mem.1).1
    · rw [hX₀_out]
  refine ⟨X₀, ⟨fun i ↦ (hX₀_pos i).le, hX₀_fix⟩, ?_⟩
  rintro Y ⟨hY_nonneg, hY_fix⟩
  have houtY : 0 ≤ linearOutput Y := by rw [linearOutput_apply]; exact hY_nonneg 2
  have hY_fp : Y = oneCyclePoint A (Φ (linearOutput Y)) (F (linearOutput Y)) :=
    (firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃
      (hc3.pos_of_nonneg houtY).1).mp hY_fix
  have hg_outY : g (linearOutput Y) = linearOutput Y := by
    dsimp [g, u]
    calc F (linearOutput Y) * linearOutput (oneCyclePoint A (Φ (linearOutput Y)) 1)
        = linearOutput (F (linearOutput Y) • oneCyclePoint A (Φ (linearOutput Y)) 1) := by
            simp [linearOutput_apply]
      _ = linearOutput (oneCyclePoint A (Φ (linearOutput Y)) (F (linearOutput Y))) := by
            rw [← oneCyclePoint_smul]
      _ = linearOutput Y := by rw [← hY_fp]
  have houtY_eq : linearOutput Y = yBar := hyBar_unique (linearOutput Y) houtY hg_outY
  rw [hY_fp, houtY_eq]

/-- Strict coordinatewise positivity of the unique 1-cycle fixed point under continuous monotone
negative-feedback bounded positive modulation. -/
theorem exists_pos_fixedPt_firingMap {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc1 : IsContinuousMonotoneModulation F Φ)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) :
    ∃ X : Fin 3 → ℝ, (∀ i, 0 < X i) ∧
      firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X ∧
      ∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) →
        firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ Y = Y → Y = X := by
  obtain ⟨X, ⟨hX_nonneg, hX_fix⟩, hX_uniq⟩ :=
    existsUnique_fixedPt_firingMap ha₁ ha₂ ha₃ hg₁ hg₂ hc1 hc2 hc3
  have houtX : 0 ≤ linearOutput X := by rw [linearOutput_apply]; exact hX_nonneg 2
  have hX_fp : X = oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂)
      (Φ (linearOutput X)) (F (linearOutput X)) :=
    (firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃
      (hc3.pos_of_nonneg houtX).1).mp hX_fix
  have hX_pos : ∀ i, 0 < X i := by
    intro i
    rw [hX_fp]
    exact oneCyclePoint_pos ha₁ ha₂ ha₃ hg₁ hg₂
      (hc3.pos_of_nonneg houtX).1 (hc3.pos_of_nonneg houtX).2 i
  exact ⟨X, hX_pos, hX_fix, fun Y hY_nonneg hY_fix ↦ hX_uniq Y ⟨hY_nonneg, hY_fix⟩⟩

/-! ### 2. Higher-multiplicity `m`-cycles -/

/-- A point `X : Fin 3 → ℝ` generates an `m`-cycle (`m ≥ 1`) of the discrete firing map
`firingMap A F Φ` if `(firingMap A F Φ)^[m] X = X`. -/
def IsMCycle (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (m : ℕ) (X : Fin 3 → ℝ) : Prop :=
  0 < m ∧ Function.IsPeriodicPt (firingMap A F Φ) m X

/-- Definitional expansion of `IsMCycle`. -/
theorem isMCycle_def (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (m : ℕ) (X : Fin 3 → ℝ) :
    IsMCycle A F Φ m X ↔ 0 < m ∧ Function.IsPeriodicPt (firingMap A F Φ) m X := by
  rfl

/-- Characterization of `IsMCycle A F Φ m X` in terms of `m`-fold iteration
`(firingMap A F Φ)^[m] X = X`. -/
@[simp, grind =]
theorem isMCycle_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {m : ℕ} {X : Fin 3 → ℝ} :
    IsMCycle A F Φ m X ↔ 0 < m ∧ (firingMap A F Φ)^[m] X = X := by
  rfl

/-- A `1`-cycle (`m = 1`) is equivalent to a fixed point `firingMap A F Φ X = X`. -/
theorem isMCycle_one_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ} :
    IsMCycle A F Φ 1 X ↔ firingMap A F Φ X = X := by
  simp [IsMCycle, Function.IsPeriodicPt, Function.IsFixedPt]

/-- Forward iterates along an `m`-cycle remain `m`-cycle points. -/
theorem IsMCycle.iterate {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {m : ℕ} {X : Fin 3 → ℝ}
    (h : IsMCycle A F Φ m X) (k : ℕ) :
    IsMCycle A F Φ m ((firingMap A F Φ)^[k] X) := by
  refine ⟨h.1, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply, h.2]

/-- **Strict positivity of every point on an `m`-cycle**: for positive gains `0 < g₁`, `0 < g₂`
and strictly positive modulation functions `Φ, F > 0` on `[0, ∞)`, any nonnegative `m`-cycle point
`X` has strictly positive coordinates `0 < X i` for every `i : Fin 3`. -/
theorem IsMCycle.pos {a₁ a₂ a₃ g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    {F Φ : ℝ → ℝ} (hΦ : ∀ z ≥ 0, 0 < Φ z) (hF : ∀ z ≥ 0, 0 < F z)
    {m : ℕ} {X : Fin 3 → ℝ} (hX_nonneg : ∀ i, 0 ≤ X i)
    (hcyc : IsMCycle (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ m X) (i : Fin 3) :
    0 < X i := by
  rw [← hcyc.2]
  exact iterate_firingMap_pos a₁ a₂ a₃ hg₁ hg₂ hΦ hF hX_nonneg hcyc.1 i

end Papers.arxiv_2502_19878
