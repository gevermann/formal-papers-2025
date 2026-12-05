module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2512_21620.RadiationControl
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled Tumor-Immune Dynamics and Local Stability (`arXiv:2512.21620v3`, Section 4.5)

This module formalizes the coupled tumor-immune equilibrium, Routh-Hurwitz eigenvalue
characterization, and Poincaré-Lyapunov local exponential stability analysis from Section 4.5 of
Sumit Roy, *A mathematical model to predict growth and treatment for UPS cancer*
(`arXiv:2512.21620v3`), under standard Lean axioms. The Section 4.4 optimal radiation fractionation
control analysis lives in `Papers.arxiv_2512_21620.RadiationControl` and is re-exported here.

## Main declarations

* `immunoEffectorRhs_eq_zero_iff`, `immunoEquilibriumEffector_pos`,
  `immunoJacobian_zero_zero_eq_of_equilibrium`, `immunoField`, `hasFDerivAt_immunoField`,
  `immunoJacobian_eigenvalues_re_neg_iff`, `immunoJacobian_eigenvalues_re_neg_of_entry_bounds`,
  `exists_ball_localExpDecay_immunoEquilibrium`,
  `exists_immunoEquilibrium_hurwitzStable_witness`, `exists_immunoEquilibrium`:
  equilibrium effector density (Theorem 4.5), exact Fréchet derivative of the coupled tumor-immune
  vector field `(4.8)`, `2 × 2` Routh-Hurwitz eigenvalue criterion, Poincaré-Lyapunov local
  exponential asymptotic stability, and positive tumor-immune equilibrium existence.

## Source correspondence

* Section 4.5: Theorem 4.5 (Immunotherapy Dynamics), equation `(4.8)` in
  `FINAL_afterreview2_unmarked_.tex` (`arXiv:2512.21620v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21620

/-! ### Coupled Tumor-Immune Dynamics and Routh-Hurwitz Stability -/

section ImmunotherapyStability

/-- Equilibrium characterization (Theorem 4.5) for the effector immune equation: when
`η^2 + V*^2 ≠ 0` and `μ (η^2 + V*^2) - ρ V*^2 ≠ 0`, `immunoEffectorRhs s ρ η μ V* E* = 0` holds
if and only if `E* = immunoEquilibriumEffector s ρ η μ V*`. -/
theorem immunoEffectorRhs_eq_zero_iff {s rho eta mu Vstar Estar : ℝ}
    (hden1 : eta ^ 2 + Vstar ^ 2 ≠ 0)
    (hden2 : mu * (eta ^ 2 + Vstar ^ 2) - rho * Vstar ^ 2 ≠ 0) :
    immunoEffectorRhs s rho eta mu Vstar Estar = 0 ↔
      Estar = immunoEquilibriumEffector s rho eta mu Vstar := by
  rw [immunoEffectorRhs_apply, immunoEquilibriumEffector_def]
  constructor
  · intro h
    have hmul : s * (eta ^ 2 + Vstar ^ 2) + rho * Estar * Vstar ^ 2 -
        mu * Estar * (eta ^ 2 + Vstar ^ 2) = 0 := by
      have h' := congrArg (· * (eta ^ 2 + Vstar ^ 2)) h
      simp only [zero_mul] at h'
      calc
        s * (eta ^ 2 + Vstar ^ 2) + rho * Estar * Vstar ^ 2 -
            mu * Estar * (eta ^ 2 + Vstar ^ 2)
            = (s + rho * Estar * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2) - mu * Estar) *
                (eta ^ 2 + Vstar ^ 2) := by
              field_simp [hden1]
        _ = 0 := h'
    exact (eq_div_iff hden2).mpr (by linear_combination -hmul)
  · intro h
    set d := mu * (eta ^ 2 + Vstar ^ 2) - rho * Vstar ^ 2
    rw [h]
    calc
      s + rho * (s * (eta ^ 2 + Vstar ^ 2) / d) * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2) -
          mu * (s * (eta ^ 2 + Vstar ^ 2) / d)
          = s + rho * s * Vstar ^ 2 / d - mu * s * (eta ^ 2 + Vstar ^ 2) / d := by
            field_simp [hden1]
      _ = s * (d - (mu * (eta ^ 2 + Vstar ^ 2) - rho * Vstar ^ 2)) / d := by
            field_simp [hden2]
            ring
      _ = 0 := by simp [d]

/-- Positivity of the equilibrium effector cell density (Theorem 4.5) when `s > 0`, `η > 0`, and
`ρ V*^2 < μ (η^2 + V*^2)`. -/
theorem immunoEquilibriumEffector_pos {s rho eta mu Vstar : ℝ}
    (hs : 0 < s) (heta : 0 < eta) (hsub : rho * Vstar ^ 2 < mu * (eta ^ 2 + Vstar ^ 2)) :
    0 < immunoEquilibriumEffector s rho eta mu Vstar := by
  rw [immunoEquilibriumEffector_def]
  have hnum : 0 < s * (eta ^ 2 + Vstar ^ 2) := mul_pos hs (by positivity)
  exact div_pos hnum (sub_pos.mpr hsub)

/-- At a positive tumor equilibrium `immunoTumorRhs r K δ m V* E* = 0` (`V* > 0`, `m > 0`), the
`(0, 0)` Jacobian entry simplifies to `δ E* V* / (m + V*)^2 - r`. -/
theorem immunoJacobian_zero_zero_eq_of_equilibrium {r K delta m rho eta mu Vstar Estar : ℝ}
    (hV : 0 < Vstar) (hm : 0 < m) (heq : immunoTumorRhs r K delta m Vstar Estar = 0) :
    immunoJacobian r K delta m rho eta mu Vstar Estar 0 0 =
      delta * Estar * Vstar / (m + Vstar) ^ 2 - r := by
  rw [immunoTumorRhs_apply] at heq
  rw [immunoJacobian_zero_zero]
  have hmV : m + Vstar ≠ 0 := by linarith
  have hlog : r * Real.log (K / Vstar) = delta * Estar / (m + Vstar) := by
    have h1 : (r * Real.log (K / Vstar)) * Vstar = (delta * Estar / (m + Vstar)) * Vstar := by
      calc
        (r * Real.log (K / Vstar)) * Vstar = r * Vstar * Real.log (K / Vstar) := by ring
        _ = delta * Estar * Vstar / (m + Vstar) := sub_eq_zero.mp heq
        _ = (delta * Estar / (m + Vstar)) * Vstar := by ring
    exact mul_right_cancel₀ hV.ne' h1
  rw [hlog]
  field_simp [hmV]
  ring

/-- Coupled tumor-immune vector field `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` from `(4.8)`. -/
def immunoField (r K delta m s rho eta mu : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![immunoTumorRhs r K delta m (x 0) (x 1), immunoEffectorRhs s rho eta mu (x 0) (x 1)]

/-- Definitional unfolding of `immunoField`. -/
lemma immunoField_def (r K delta m s rho eta mu : ℝ) :
    immunoField r K delta m s rho eta mu =
      fun x ↦ ![immunoTumorRhs r K delta m (x 0) (x 1),
        immunoEffectorRhs s rho eta mu (x 0) (x 1)] := by
  funext x
  rw [immunoField]

/-- Evaluation formula for `immunoField`. -/
@[simp]
lemma immunoField_apply (r K delta m s rho eta mu : ℝ) (x : Fin 2 → ℝ) :
    immunoField r K delta m s rho eta mu x =
      ![immunoTumorRhs r K delta m (x 0) (x 1), immunoEffectorRhs s rho eta mu (x 0) (x 1)] := by
  rw [immunoField]

private abbrev projTwo (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_immunoTumor_coord {r K delta m Vstar Estar : ℝ}
    (hK : 0 < K) (hV : 0 < Vstar) (hm : 0 < m) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ immunoTumorRhs r K delta m (x 0) (x 1))
      ((r * Real.log (K / Vstar) - r - delta * Estar * m / (m + Vstar) ^ 2) • projTwo 0 +
        (-delta * Vstar / (m + Vstar)) • projTwo 1)
      ![Vstar, Estar] := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (projTwo 0) ![Vstar, Estar] :=
    (projTwo 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) (projTwo 1) ![Vstar, Estar] :=
    (projTwo 1).hasFDerivAt
  have hlog_real : HasDerivAt (fun v ↦ Real.log (K / v)) (-Vstar⁻¹) Vstar := by
    have hdiv : HasDerivAt (fun v ↦ K * v⁻¹) (K * (-1 / Vstar ^ 2)) Vstar := by
      simpa only [Pi.inv_apply, id_eq] using ((hasDerivAt_id Vstar).inv hV.ne').const_mul K
    have hdiv' : HasDerivAt (fun v ↦ K / v) (K * (-1 / Vstar ^ 2)) Vstar := by
      simpa only [div_eq_mul_inv] using hdiv
    convert hdiv'.log (div_ne_zero hK.ne' hV.ne') using 1
    field_simp [hK.ne', hV.ne']
  have hlog :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.log (K / x 0)) ((-Vstar⁻¹) • projTwo 0)
        ![Vstar, Estar] := by
    simpa only [Function.comp_def] using hlog_real.comp_hasFDerivAt ![Vstar, Estar] hp0
  have hterm1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ r * x 0 * Real.log (K / x 0))
      ((r * Real.log (K / Vstar) - r) • projTwo 0) ![Vstar, Estar] := by
    convert (hp0.const_mul r).mul hlog using 1
    ext w
    simp only [Matrix.cons_val_zero, add_apply, smul_apply, smul_eq_mul]
    field_simp [hV.ne']
    ring
  have hmV : m + Vstar ≠ 0 := by linarith
  have hnum : HasFDerivAt (fun x : Fin 2 → ℝ ↦ delta * x 1 * x 0)
      ((delta * Vstar) • projTwo 1 + (delta * Estar) • projTwo 0) ![Vstar, Estar] := by
    convert (hp1.const_mul delta).mul hp0 using 1
    ext w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hden_inv_real : HasDerivAt (fun v ↦ (m + v)⁻¹) (-1 / (m + Vstar) ^ 2) Vstar := by
    have hd : HasDerivAt (fun v ↦ m + v) 1 Vstar := (hasDerivAt_id Vstar).const_add m
    convert hd.inv hmV using 1
  have hden_inv :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ (m + x 0)⁻¹) ((-1 / (m + Vstar) ^ 2) • projTwo 0)
        ![Vstar, Estar] := by
    simpa only [Function.comp_def] using hden_inv_real.comp_hasFDerivAt ![Vstar, Estar] hp0
  have hterm2 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ delta * x 1 * x 0 / (m + x 0))
      ((delta * Estar * m / (m + Vstar) ^ 2) • projTwo 0 +
        (delta * Vstar / (m + Vstar)) • projTwo 1)
      ![Vstar, Estar] := by
    convert hnum.fun_mul hden_inv using 1
    · ext x
      simp only [div_eq_mul_inv]
    · ext w
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_apply, smul_apply, smul_eq_mul]
      field_simp [hmV]
      ring
  convert hterm1.sub hterm2 using 1
  · ext x
    simp [immunoTumorRhs_apply]
  · ext w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_immunoEffector_coord {s rho eta mu Vstar Estar : ℝ}
    (heta : 0 < eta) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ immunoEffectorRhs s rho eta mu (x 0) (x 1))
      ((2 * rho * eta ^ 2 * Estar * Vstar / (eta ^ 2 + Vstar ^ 2) ^ 2) • projTwo 0 +
        (rho * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2) - mu) • projTwo 1)
      ![Vstar, Estar] := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (projTwo 0) ![Vstar, Estar] :=
    (projTwo 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) (projTwo 1) ![Vstar, Estar] :=
    (projTwo 1).hasFDerivAt
  have hsq :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) ((2 * Vstar) • projTwo 0) ![Vstar, Estar] := by
    convert hp0.pow 2 using 1
    ext w
    simp only [Matrix.cons_val_zero, smul_apply, smul_eq_mul]
    ring
  have hnum : HasFDerivAt (fun x : Fin 2 → ℝ ↦ rho * x 1 * x 0 ^ 2)
      ((rho * Vstar ^ 2) • projTwo 1 + (2 * rho * Estar * Vstar) • projTwo 0) ![Vstar, Estar] := by
    convert (hp1.const_mul rho).mul hsq using 1
    ext w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hden_ne : eta ^ 2 + Vstar ^ 2 ≠ 0 := by positivity
  have hden_inv_real :
      HasDerivAt (fun v ↦ (eta ^ 2 + v ^ 2)⁻¹)
        (-(2 * Vstar) / (eta ^ 2 + Vstar ^ 2) ^ 2) Vstar := by
    have hd : HasDerivAt (fun v ↦ eta ^ 2 + v ^ 2) (2 * Vstar) Vstar := by
      simpa using (hasDerivAt_pow 2 Vstar).const_add (eta ^ 2)
    convert hd.inv hden_ne using 1
  have hden_inv :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ (eta ^ 2 + x 0 ^ 2)⁻¹)
        ((-(2 * Vstar) / (eta ^ 2 + Vstar ^ 2) ^ 2) • projTwo 0) ![Vstar, Estar] := by
    simpa only [Function.comp_def] using hden_inv_real.comp_hasFDerivAt ![Vstar, Estar] hp0
  have hquot : HasFDerivAt (fun x : Fin 2 → ℝ ↦ rho * x 1 * x 0 ^ 2 / (eta ^ 2 + x 0 ^ 2))
      ((2 * rho * eta ^ 2 * Estar * Vstar / (eta ^ 2 + Vstar ^ 2) ^ 2) • projTwo 0 +
        (rho * Vstar ^ 2 / (eta ^ 2 + Vstar ^ 2)) • projTwo 1)
      ![Vstar, Estar] := by
    convert hnum.fun_mul hden_inv using 1
    · ext x
      simp only [div_eq_mul_inv]
    · ext w
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_apply, smul_apply, smul_eq_mul]
      field_simp [hden_ne]
      ring
  convert (hquot.const_add s).sub (hp1.const_mul mu) using 1
  · ext x
    simp [immunoEffectorRhs_apply]
  · ext w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring

/-- Exact Fréchet derivative of the coupled tumor-immune vector field `(4.8)` at `(V*, E*)`
equals the linear map induced by `immunoJacobian`. -/
theorem hasFDerivAt_immunoField {r K delta m s rho eta mu Vstar Estar : ℝ}
    (hK : 0 < K) (hV : 0 < Vstar) (hm : 0 < m) (heta : 0 < eta) :
    HasFDerivAt (immunoField r K delta m s rho eta mu)
      (LinearMap.toContinuousLinearMap
        (immunoJacobian r K delta m rho eta mu Vstar Estar).mulVecLin)
      ![Vstar, Estar] := by
  rw [immunoField_def]
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · refine (hasFDerivAt_immunoTumor_coord (r := r) (delta := delta) (Estar := Estar) hK hV
      hm).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [projTwo, ContinuousLinearMap.comp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      immunoJacobian_zero_zero, immunoJacobian_zero_one]
  · refine (hasFDerivAt_immunoEffector_coord (s := s) (rho := rho) (mu := mu) (Vstar := Vstar)
      (Estar := Estar) heta).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [projTwo, ContinuousLinearMap.comp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      immunoJacobian_one_zero, immunoJacobian_one_one]

/-- `2 × 2` Routh-Hurwitz equivalence for `immunoJacobian`: all complex eigenvalues have strictly
negative real part if and only if `trace(J) < 0` and `det(J) > 0`. -/
theorem immunoJacobian_eigenvalues_re_neg_iff (r K delta m rho eta mu Vstar Estar : ℝ) :
    (∀ z : ℂ,
      Polynomial.aeval z (immunoJacobian r K delta m rho eta mu Vstar Estar).charpoly = 0 →
        z.re < 0) ↔
      (immunoJacobian r K delta m rho eta mu Vstar Estar).trace < 0 ∧
        0 < (immunoJacobian r K delta m rho eta mu Vstar Estar).det := by
  set J := immunoJacobian r K delta m rho eta mu Vstar Estar
  have hmap : ∀ z : ℂ, Polynomial.aeval z J.charpoly =
      (J.map Complex.ofReal).charpoly.eval z := by
    intro z
    have hcoe : J.map Complex.ofReal = J.map (algebraMap ℝ ℂ) := rfl
    rw [hcoe, Matrix.charpoly_map, Polynomial.eval_map, Polynomial.aeval_def]
  simpa only [hmap] using ODE.forall_re_neg_of_charpoly_finTwo_iff J

/-- Entrywise sufficient condition for all eigenvalues of `immunoJacobian` to have strictly
negative real part: when `δ, m, V*, ρ, η, E* > 0`, the off-diagonal entries satisfy `J₁₂ < 0` and
`J₂₁ > 0`, so `J₁₁ < 0` (tumor saturation) and `J₂₂ < 0` (immune homeostasis) imply `trace(J) < 0`
and `det(J) > 0`. -/
theorem immunoJacobian_eigenvalues_re_neg_of_entry_bounds
    {r K delta m rho eta mu Vstar Estar : ℝ}
    (hdelta : 0 < delta) (hm : 0 < m) (hV : 0 < Vstar)
    (hrho : 0 < rho) (heta : 0 < eta) (hE : 0 < Estar)
    (hJ00 : immunoJacobian r K delta m rho eta mu Vstar Estar 0 0 < 0)
    (hJ11 : immunoJacobian r K delta m rho eta mu Vstar Estar 1 1 < 0) :
    ∀ z : ℂ,
      Polynomial.aeval z (immunoJacobian r K delta m rho eta mu Vstar Estar).charpoly = 0 →
        z.re < 0 := by
  rw [immunoJacobian_eigenvalues_re_neg_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hJ01 : immunoJacobian r K delta m rho eta mu Vstar Estar 0 1 < 0 := by
    rw [immunoJacobian_zero_one]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdelta) hV) (by linarith)
  have hJ10 : 0 < immunoJacobian r K delta m rho eta mu Vstar Estar 1 0 := by
    rw [immunoJacobian_one_zero]
    positivity
  exact ⟨by linarith, by nlinarith⟩

private lemma norm_sq_le_sum_sq_fin_two (u : Fin 2 → ℝ) :
    ‖u‖ ^ 2 ≤ (u 0) ^ 2 + (u 1) ^ 2 := by
  have hpi : ‖u‖ ≤ Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    fin_cases i
    · change ‖u 0‖ ≤ _
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 1)])
    · change ‖u 1‖ ≤ _
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 0)])
  calc
    ‖u‖ ^ 2 ≤ (Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)) ^ 2 := by gcongr
    _ = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)

private lemma sum_sq_le_two_norm_sq_fin_two (u : Fin 2 → ℝ) :
    (u 0) ^ 2 + (u 1) ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
  have h0 : |u 0| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 1
  have hs0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs (u 0)]; gcongr
  have hs1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs (u 1)]; gcongr
  linarith

/-- Poincaré-Lyapunov local exponential asymptotic stability of a positive tumor-immune
equilibrium `(V*, E*)` satisfying the Routh-Hurwitz conditions `trace(J) < 0` and `det(J) > 0`. -/
theorem exists_ball_localExpDecay_immunoEquilibrium
    {r K delta m s rho eta mu Vstar Estar rad : ℝ}
    (hK : 0 < K) (hV : 0 < Vstar) (hm : 0 < m) (heta : 0 < eta) (hrad : 0 < rad)
    (heqV : immunoTumorRhs r K delta m Vstar Estar = 0)
    (heqE : immunoEffectorRhs s rho eta mu Vstar Estar = 0)
    (htrace : (immunoJacobian r K delta m rho eta mu Vstar Estar).trace < 0)
    (hdet : 0 < (immunoJacobian r K delta m rho eta mu Vstar Estar).det) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) rad, ∃ C ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (immunoField r K delta m s rho eta mu (x t))
          (Set.Ici 0) t) →
        ‖x 0 - ![Vstar, Estar]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![Vstar, Estar]‖ < rad ∧
          ‖x t - ![Vstar, Estar]‖ ≤ C * Real.exp (-α * t) * ‖x 0 - ![Vstar, Estar]‖ := by
  set F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := immunoField r K delta m s rho eta mu
  set J : Matrix (Fin 2) (Fin 2) ℝ := immunoJacobian r K delta m rho eta mu Vstar Estar
  set xstar : Fin 2 → ℝ := ![Vstar, Estar]
  set a : ℝ := J 0 0
  set b : ℝ := J 0 1
  set c : ℝ := J 1 0
  set d : ℝ := J 1 1
  let Q : (Fin 2 → ℝ) → ℝ := fun u ↦
    J.det * ((u 0) ^ 2 + (u 1) ^ 2) + (b * u 1 - d * u 0) ^ 2 + (c * u 0 - a * u 1) ^ 2
  let DQ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦
    2 * J.det * (u 0 * v 0 + u 1 * v 1) +
      2 * (b * u 1 - d * u 0) * (b * v 1 - d * v 0) +
      2 * (c * u 0 - a * u 1) * (c * v 0 - a * v 1)
  let C₂ : ℝ := J.det + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
  have hC₂_ge : J.det ≤ C₂ := by
    dsimp [C₂]; linarith [show 0 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) by positivity]
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hdet hC₂_ge
  have hQ_low : ∀ u : Fin 2 → ℝ, J.det * ‖u‖ ^ 2 ≤ Q u := by
    intro u
    have h1 := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq_fin_two u) hdet.le
    dsimp only [Q]
    linarith [sq_nonneg (b * u 1 - d * u 0), sq_nonneg (c * u 0 - a * u 1)]
  have hQ_up_sum : ∀ u : Fin 2 → ℝ, Q u ≤ C₂ * ((u 0) ^ 2 + (u 1) ^ 2) := by
    intro u
    have hbd1 : (b * u 1 - d * u 0) ^ 2 ≤ 2 * (b ^ 2 + d ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by
      nlinarith [sq_nonneg (b * u 1 + d * u 0), sq_nonneg (b * u 0), sq_nonneg (d * u 1)]
    have hbd2 : (c * u 0 - a * u 1) ^ 2 ≤ 2 * (c ^ 2 + a ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by
      nlinarith [sq_nonneg (c * u 0 + a * u 1), sq_nonneg (c * u 1), sq_nonneg (a * u 0)]
    dsimp only [Q, C₂]
    linarith
  have hQ_up : ∀ u : Fin 2 → ℝ, Q u ≤ (2 * C₂) * ‖u‖ ^ 2 := fun u ↦ by
    linarith [hQ_up_sum u, mul_le_mul_of_nonneg_left (sum_sq_le_two_norm_sq_fin_two u) hC₂_pos.le]
  have hDQ_mulVec : ∀ u : Fin 2 → ℝ,
      DQ u (J.mulVec u) = 2 * J.det * J.trace * ((u 0) ^ 2 + (u 1) ^ 2) := by
    intro u
    dsimp only [DQ]
    rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, a, b, c, d]
    ring
  let M_Q : ℝ := 4 * J.det + 2 * (|b| + |d|) ^ 2 + 2 * (|c| + |a|) ^ 2
  have hM_Q_pos : 0 < M_Q := by
    dsimp only [M_Q]
    linarith [hdet, sq_nonneg (|b| + |d|), sq_nonneg (|c| + |a|)]
  have hDQ_bound : ∀ u v : Fin 2 → ℝ, DQ u v ≤ M_Q * ‖u‖ * ‖v‖ := by
    intro u v
    have hu0 : |u 0| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 0
    have hu1 : |u 1| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 1
    have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have ht1 : u 0 * v 0 + u 1 * v 1 ≤ 2 * ‖u‖ * ‖v‖ := by
      have h0 : u 0 * v 0 ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul hu0 hv0 (abs_nonneg _) (norm_nonneg _))
      have h1 : u 1 * v 1 ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul hu1 hv1 (abs_nonneg _) (norm_nonneg _))
      linarith
    have ht2u : |b * u 1 - d * u 0| ≤ (|b| + |d|) * ‖u‖ := by
      calc
        |b * u 1 - d * u 0| ≤ |b * u 1| + |d * u 0| := abs_sub _ _
        _ = |b| * |u 1| + |d| * |u 0| := by rw [abs_mul, abs_mul]
        _ ≤ |b| * ‖u‖ + |d| * ‖u‖ := by gcongr
        _ = (|b| + |d|) * ‖u‖ := by ring
    have ht2v : |b * v 1 - d * v 0| ≤ (|b| + |d|) * ‖v‖ := by
      calc
        |b * v 1 - d * v 0| ≤ |b * v 1| + |d * v 0| := abs_sub _ _
        _ = |b| * |v 1| + |d| * |v 0| := by rw [abs_mul, abs_mul]
        _ ≤ |b| * ‖v‖ + |d| * ‖v‖ := by gcongr
        _ = (|b| + |d|) * ‖v‖ := by ring
    have ht2 : (b * u 1 - d * u 0) * (b * v 1 - d * v 0) ≤ (|b| + |d|) ^ 2 * ‖u‖ * ‖v‖ := by
      calc
        (b * u 1 - d * u 0) * (b * v 1 - d * v 0)
            ≤ |(b * u 1 - d * u 0) * (b * v 1 - d * v 0)| := le_abs_self _
        _ = |b * u 1 - d * u 0| * |b * v 1 - d * v 0| := abs_mul _ _
        _ ≤ ((|b| + |d|) * ‖u‖) * ((|b| + |d|) * ‖v‖) :=
          mul_le_mul ht2u ht2v (abs_nonneg _) (by positivity)
        _ = (|b| + |d|) ^ 2 * ‖u‖ * ‖v‖ := by ring
    have ht3u : |c * u 0 - a * u 1| ≤ (|c| + |a|) * ‖u‖ := by
      calc
        |c * u 0 - a * u 1| ≤ |c * u 0| + |a * u 1| := abs_sub _ _
        _ = |c| * |u 0| + |a| * |u 1| := by rw [abs_mul, abs_mul]
        _ ≤ |c| * ‖u‖ + |a| * ‖u‖ := by gcongr
        _ = (|c| + |a|) * ‖u‖ := by ring
    have ht3v : |c * v 0 - a * v 1| ≤ (|c| + |a|) * ‖v‖ := by
      calc
        |c * v 0 - a * v 1| ≤ |c * v 0| + |a * v 1| := abs_sub _ _
        _ = |c| * |v 0| + |a| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |c| * ‖v‖ + |a| * ‖v‖ := by gcongr
        _ = (|c| + |a|) * ‖v‖ := by ring
    have ht3 : (c * u 0 - a * u 1) * (c * v 0 - a * v 1) ≤ (|c| + |a|) ^ 2 * ‖u‖ * ‖v‖ := by
      calc
        (c * u 0 - a * u 1) * (c * v 0 - a * v 1)
            ≤ |(c * u 0 - a * u 1) * (c * v 0 - a * v 1)| := le_abs_self _
        _ = |c * u 0 - a * u 1| * |c * v 0 - a * v 1| := abs_mul _ _
        _ ≤ ((|c| + |a|) * ‖u‖) * ((|c| + |a|) * ‖v‖) :=
          mul_le_mul ht3u ht3v (abs_nonneg _) (by positivity)
        _ = (|c| + |a|) ^ 2 * ‖u‖ * ‖v‖ := by ring
    dsimp only [DQ, M_Q]
    linarith [mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ 2 * J.det)]
  have hF0 : F xstar = 0 := by
    dsimp only [F, xstar]
    rw [immunoField_apply]
    ext i
    fin_cases i
    · exact heqV
    · exact heqE
  have hfderiv := hasFDerivAt_immunoField (r := r) (delta := delta) (m := m) (s := s)
    (rho := rho) (mu := mu) (Estar := Estar) hK hV hm heta
  let eps : ℝ := J.det * (-J.trace) / M_Q
  have heps_pos : 0 < eps := div_pos (mul_pos hdet (neg_pos.mpr htrace)) hM_Q_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ :=
    Metric.eventually_nhds_iff.mp (hfderiv.isLittleO.bound heps_pos)
  let r₀ : ℝ := min (rad / 2) (δ₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hrad) (half_pos hδ₁_pos)
  have hr₀_lt_rad : r₀ < rad := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrad)
  have hr₀_lt_δ₁ : r₀ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
  let ratio : ℝ := J.det / (2 * C₂)
  have hratio_pos : 0 < ratio := div_pos hdet (by linarith)
  have hratio_lt_one : ratio < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let δ : ℝ := r₀ * Real.sqrt ratio
  have hsqrt_pos : 0 < Real.sqrt ratio := Real.sqrt_pos.mpr hratio_pos
  have hsqrt_lt_one : Real.sqrt ratio < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hratio_pos.le hratio_lt_one
  have hδ_pos : 0 < δ := mul_pos hr₀_pos hsqrt_pos
  have hδ_lt_rad : δ < rad :=
    (mul_lt_of_lt_one_right hr₀_pos hsqrt_lt_one).trans hr₀_lt_rad
  let μ : ℝ := J.det * (-J.trace) / C₂
  have hμ_pos : 0 < μ := div_pos (mul_pos hdet (neg_pos.mpr htrace)) hC₂_pos
  let C : ℝ := Real.sqrt (2 * C₂ / J.det)
  have hC_ge : 1 ≤ C := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hdet).mpr (by linarith))
  refine ⟨δ, ⟨hδ_pos, hδ_lt_rad⟩, C, hC_ge, μ / 2, half_pos hμ_pos,
    fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ Q (x s - xstar)
  let V' : ℝ → ℝ := fun s ↦ DQ (x s - xstar) (F (x s))
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    have hu_cont : ContinuousOn (fun s ↦ x s - xstar) (Set.Ici 0) :=
      hx_cont.sub continuousOn_const
    have h0 : ContinuousOn (fun s ↦ (x s - xstar) 0) (Set.Ici 0) :=
      (projTwo 0).continuous.comp_continuousOn hu_cont
    have h1 : ContinuousOn (fun s ↦ (x s - xstar) 1) (Set.Ici 0) :=
      (projTwo 1).continuous.comp_continuousOn hu_cont
    dsimp only [V, Q]
    fun_prop
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hsub : HasDerivWithinAt (fun t ↦ x t - xstar) (F (x s)) (Set.Ici s) s :=
      ((hx_deriv s hs).sub_const xstar).mono (Set.Ici_subset_Ici.mpr hs)
    have h0 : HasDerivWithinAt (fun t ↦ (x t - xstar) 0) ((F (x s)) 0) (Set.Ici s) s :=
      (projTwo 0).hasFDerivAt.comp_hasDerivWithinAt s hsub
    have h1 : HasDerivWithinAt (fun t ↦ (x t - xstar) 1) ((F (x s)) 1) (Set.Ici s) s :=
      (projTwo 1).hasFDerivAt.comp_hasDerivWithinAt s hsub
    have hsum : HasDerivWithinAt (fun t ↦ (x t - xstar) 0 ^ 2 + (x t - xstar) 1 ^ 2)
        (2 * ((x s - xstar) 0 * (F (x s)) 0 + (x s - xstar) 1 * (F (x s)) 1)) (Set.Ici s) s := by
      convert (h0.pow 2).add (h1.pow 2) using 1
      ring
    have ht2 : HasDerivWithinAt (fun t ↦ (b * (x t - xstar) 1 - d * (x t - xstar) 0) ^ 2)
        (2 * (b * (x s - xstar) 1 - d * (x s - xstar) 0) *
          (b * (F (x s)) 1 - d * (F (x s)) 0)) (Set.Ici s) s := by
      convert ((h1.const_mul b).sub (h0.const_mul d)).pow 2 using 1
      simp only [Pi.sub_apply]
      ring
    have ht3 : HasDerivWithinAt (fun t ↦ (c * (x t - xstar) 0 - a * (x t - xstar) 1) ^ 2)
        (2 * (c * (x s - xstar) 0 - a * (x s - xstar) 1) *
          (c * (F (x s)) 0 - a * (F (x s)) 1)) (Set.Ici s) s := by
      convert ((h0.const_mul c).sub (h1.const_mul a)).pow 2 using 1
      simp only [Pi.sub_apply]
      ring
    convert ((hsum.const_mul J.det).add ht2).add ht3 using 1
    dsimp only [V', DQ]
    ring
  let B : ℝ := J.det * r₀ ^ 2
  have hB_pos : 0 < B := mul_pos hdet (sq_pos_of_pos hr₀_pos)
  have hV0_le : V 0 ≤ B := by
    have hsq_lt : ‖x 0 - xstar‖ ^ 2 ≤ δ ^ 2 := by gcongr
    have hδ_sq : δ ^ 2 = r₀ ^ 2 * ratio := by
      dsimp only [δ]
      rw [mul_pow, Real.sq_sqrt hratio_pos.le]
    have h2C : 2 * C₂ * δ ^ 2 = B := by
      rw [hδ_sq]
      dsimp only [ratio, B]
      field_simp [hC₂_pos.ne']
    exact (hQ_up (x 0 -
      xstar)).trans ((mul_le_mul_of_nonneg_left hsq_lt (by linarith)).trans_eq h2C)
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ B → V' s ≤ -μ * V s := by
    intro s _ hVs
    set u : Fin 2 → ℝ := x s - xstar
    have hnorm_sq : ‖u‖ ^ 2 ≤ r₀ ^ 2 := by
      have h1 : J.det * ‖u‖ ^ 2 ≤ J.det * r₀ ^ 2 := (hQ_low u).trans hVs
      exact le_of_mul_le_mul_left h1 hdet
    have hnorm_le : ‖u‖ ≤ r₀ := le_of_sq_le_sq hnorm_sq hr₀_pos.le
    have hdist_lt : dist (x s) xstar < δ₁ := by
      rw [dist_eq_norm]
      exact hnorm_le.trans_lt hr₀_lt_δ₁
    have hrem : ‖F (x s) - J.mulVec u‖ ≤ eps * ‖u‖ := by
      have hb : ‖F (x s) - F xstar - J.mulVec u‖ ≤ eps * ‖u‖ := hδ₁_bound hdist_lt
      simpa only [hF0, sub_zero] using hb
    have hDQ_split : V' s = DQ u (J.mulVec u) + DQ u (F (x s) - J.mulVec u) := by
      change DQ u (F (x s)) = DQ u (J.mulVec u) + DQ u (F (x s) - J.mulVec u)
      dsimp only [DQ]
      simp only [Pi.sub_apply]
      ring
    have hrem_bd : DQ u (F (x s) - J.mulVec u) ≤ M_Q * ‖u‖ * (eps * ‖u‖) :=
      (hDQ_bound u (F (x s) - J.mulVec u)).trans
        (mul_le_mul_of_nonneg_left hrem (by positivity))
    have hMeps : M_Q * ‖u‖ * (eps * ‖u‖) ≤ J.det * (-J.trace) * ((u 0) ^ 2 + (u 1) ^ 2) := by
      have hcalc : M_Q * ‖u‖ * (eps * ‖u‖) = J.det * (-J.trace) * ‖u‖ ^ 2 := by
        dsimp only [eps]
        field_simp [hM_Q_pos.ne']
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq_fin_two u)
        (mul_nonneg hdet.le (neg_nonneg.mpr htrace.le))
    have hlin_bd : V' s ≤ -(J.det * (-J.trace)) * ((u 0) ^ 2 + (u 1) ^ 2) := by
      rw [hDQ_split, hDQ_mulVec u]
      linarith
    have hV_div : V s / C₂ ≤ (u 0) ^ 2 + (u 1) ^ 2 :=
      (div_le_iff₀ hC₂_pos).mpr (by rw [mul_comm]; exact hQ_up_sum u)
    calc
      V' s ≤ -(J.det * (-J.trace)) * ((u 0) ^ 2 + (u 1) ^ 2) := hlin_bd
      _ ≤ -(J.det * (-J.trace)) * (V s / C₂) := mul_le_mul_of_nonpos_left hV_div
        (neg_nonpos.mpr (mul_nonneg hdet.le (neg_nonneg.mpr htrace.le)))
      _ = -μ * V s := by dsimp only [μ]; ring
  obtain ⟨hVt_B, hVt_exp⟩ := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ_pos hB_pos
    hV_cont hV_deriv hV0_le hV_dec ht
  rw [sub_zero] at hVt_exp
  refine ⟨?_, ?_⟩
  · have hsq_le : ‖x t - xstar‖ ^ 2 ≤ r₀ ^ 2 :=
      le_of_mul_le_mul_left ((hQ_low (x t - xstar)).trans hVt_B) hdet
    exact (le_of_sq_le_sq hsq_le hr₀_pos.le).trans_lt hr₀_lt_rad
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : J.det * ‖x t - xstar‖ ^ 2 ≤ (2 * C₂) * ‖x 0 - xstar‖ ^ 2 * Real.exp (-μ * t) :=
      (hQ_low (x t - xstar)).trans (hVt_exp.trans (by gcongr; exact hQ_up (x 0 - xstar)))
    have h2 : ‖x t - xstar‖ ^ 2 ≤
        (2 * C₂ / J.det) * Real.exp (-μ * t) * ‖x 0 - xstar‖ ^ 2 := by
      have hrew : (2 * C₂ / J.det) * Real.exp (-μ * t) * ‖x 0 - xstar‖ ^ 2 =
          (2 * C₂ * ‖x 0 - xstar‖ ^ 2 * Real.exp (-μ * t)) / J.det := by ring
      rw [hrew, le_div_iff₀ hdet]
      linarith
    have hsq_exp : (Real.exp (-(μ / 2) * t)) ^ 2 = Real.exp (-μ * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      ‖x t - xstar‖ ^ 2 ≤ (2 * C₂ / J.det) * Real.exp (-μ * t) * ‖x 0 - xstar‖ ^ 2 := h2
      _ = (C * Real.exp (-(μ / 2) * t) * ‖x 0 - xstar‖) ^ 2 := by
        dsimp only [C]
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (by linarith) hdet).le, hsq_exp]

/-- Non-vacuity witness: there exist explicit strictly positive parameters and a positive
tumor-immune equilibrium `(V*, E*)` with `V* < K` where both equilibrium equations hold,
`trace(J) < 0`, and `det(J) > 0`. -/
theorem exists_immunoEquilibrium_hurwitzStable_witness :
    ∃ r K delta m s rho eta mu Vstar Estar : ℝ,
      0 < r ∧ 0 < K ∧ 0 < delta ∧ 0 < m ∧ 0 < s ∧ 0 < rho ∧ 0 < eta ∧ 0 < mu ∧
      0 < Vstar ∧ Vstar < K ∧ 0 < Estar ∧
      immunoTumorRhs r K delta m Vstar Estar = 0 ∧
      immunoEffectorRhs s rho eta mu Vstar Estar = 0 ∧
      Estar = immunoEquilibriumEffector s rho eta mu Vstar ∧
      (immunoJacobian r K delta m rho eta mu Vstar Estar).trace < 0 ∧
      0 < (immunoJacobian r K delta m rho eta mu Vstar Estar).det := by
  refine ⟨1, Real.exp 1, 1, 1, 1, 1, 1, 1, 1, 2, ?_⟩
  have hlog : Real.log (Real.exp 1 / 1) = 1 := by rw [div_one, Real.log_exp]
  refine ⟨by norm_num, Real.exp_pos 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [immunoTumorRhs_apply, hlog]
    norm_num
  · rw [immunoEffectorRhs_apply]
    norm_num
  · rw [immunoEquilibriumEffector_def]
    norm_num
  · rw [Matrix.trace_fin_two, immunoJacobian_zero_zero, immunoJacobian_one_one, hlog]
    norm_num
  · rw [Matrix.det_fin_two, immunoJacobian_zero_zero, immunoJacobian_zero_one,
      immunoJacobian_one_zero, immunoJacobian_one_one, hlog]
    norm_num

/-- Existence of an interior positive tumor-immune equilibrium `(V*, E*)` with `0 < V* < K` and
`E* > 0` for any positive parameter regime satisfying `0 ≤ ρ < μ`. -/
theorem exists_immunoEquilibrium {r K delta m s rho eta mu : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hdelta : 0 < delta) (hm : 0 < m)
    (hs : 0 < s) (hrho : 0 ≤ rho) (heta : 0 < eta) (hmu : 0 < mu) (hrho_lt : rho < mu) :
    ∃ Vstar ∈ Set.Ioo (0 : ℝ) K, ∃ Estar > (0 : ℝ),
      Estar = immunoEquilibriumEffector s rho eta mu Vstar ∧
      immunoTumorRhs r K delta m Vstar Estar = 0 ∧
      immunoEffectorRhs s rho eta mu Vstar Estar = 0 := by
  let Efun : ℝ → ℝ := fun V ↦ immunoEquilibriumEffector s rho eta mu V
  have hmu_sub : 0 < mu - rho := sub_pos.mpr hrho_lt
  have hden_ge : ∀ V : ℝ,
      (mu - rho) * (eta ^ 2 + V ^ 2) ≤ mu * (eta ^ 2 + V ^ 2) - rho * V ^ 2 := by
    intro V
    have hrem : 0 ≤ rho * eta ^ 2 := mul_nonneg hrho (sq_nonneg eta)
    linarith
  have hden_pos : ∀ V : ℝ, 0 < mu * (eta ^ 2 + V ^ 2) - rho * V ^ 2 := by
    intro V
    have hmu_term : 0 < mu * (eta ^ 2 + V ^ 2) := mul_pos hmu (by positivity)
    have hsub_term : 0 < (mu - rho) * (eta ^ 2 + V ^ 2) := mul_pos hmu_sub (by positivity)
    linarith [hden_ge V]
  have hE_pos : ∀ V : ℝ, 0 < Efun V := by
    intro V
    dsimp only [Efun]
    rw [immunoEquilibriumEffector_def]
    exact div_pos (mul_pos hs (by positivity)) (hden_pos V)
  have hE_le : ∀ V : ℝ, Efun V ≤ s / (mu - rho) := by
    intro V
    dsimp only [Efun]
    rw [immunoEquilibriumEffector_def, div_le_div_iff₀ (hden_pos V) hmu_sub]
    have hmul := mul_le_mul_of_nonneg_left (hden_ge V) hs.le
    linarith
  let g : ℝ → ℝ := fun V ↦ r * Real.log (K / V) - delta * Efun V / (m + V)
  have hE_cont : Continuous Efun := by
    unfold Efun
    simp only [immunoEquilibriumEffector_def]
    fun_prop (disch := intro V; exact (hden_pos V).ne')
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    unfold g
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_const.div continuousOn_id fun _ hv ↦ hv.ne'
      · intro V hv
        exact div_ne_zero hK.ne' hv.ne'
    · refine (continuousOn_const.mul hE_cont.continuousOn).div
        (continuousOn_const.add continuousOn_id) ?_
      intro V hv
      linarith [hv.out]
  have hgK : g K < 0 := by
    have hlogK : Real.log (K / K) = 0 := by rw [div_self hK.ne', Real.log_one]
    have htermK : 0 < delta * Efun K / (m + K) :=
      div_pos (mul_pos hdelta (hE_pos K)) (by linarith)
    dsimp only [g]
    rw [hlogK]
    linarith
  let c : ℝ := delta * s / (r * m * (mu - rho)) + 1
  let V₀ : ℝ := min (K / 2) (K * Real.exp (-c))
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hV₀_pos : 0 < V₀ :=
    lt_min (half_pos hK) (mul_pos hK (Real.exp_pos (-c)))
  have hV₀_lt_K : V₀ < K :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hK)
  have hgV₀ : 0 < g V₀ := by
    have hV₀_le : V₀ ≤ K * Real.exp (-c) := min_le_right _ _
    have hexp_le : Real.exp c ≤ K / V₀ := by
      rw [le_div_iff₀ hV₀_pos]
      calc
        Real.exp c * V₀ ≤ Real.exp c * (K * Real.exp (-c)) :=
          mul_le_mul_of_nonneg_left hV₀_le (Real.exp_pos c).le
        _ = K * (Real.exp c * Real.exp (-c)) := by ring
        _ = K := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hlog_ge : c ≤ Real.log (K / V₀) := by
      calc
        c = Real.log (Real.exp c) := (Real.log_exp c).symm
        _ ≤ Real.log (K / V₀) := Real.log_le_log (Real.exp_pos c) hexp_le
    have hrc : r * c = delta * (s / (mu - rho)) / m + r := by
      dsimp only [c]
      field_simp [hr.ne', hm.ne', hmu_sub.ne']
    have hnum_le : delta * Efun V₀ ≤ delta * (s / (mu - rho)) :=
      mul_le_mul_of_nonneg_left (hE_le V₀) hdelta.le
    have hquot_le : delta * Efun V₀ / (m + V₀) ≤ delta * (s / (mu - rho)) / m := by
      calc
        delta * Efun V₀ / (m + V₀) ≤ delta * (s / (mu - rho)) / (m + V₀) :=
          div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ delta * (s / (mu - rho)) / m :=
          div_le_div_of_nonneg_left (by positivity) hm (by linarith)
    have hmul_ge : r * c ≤ r * Real.log (K / V₀) :=
      mul_le_mul_of_nonneg_left hlog_ge hr.le
    dsimp only [g]
    linarith
  have hivt : (0 : ℝ) ∈ g '' Set.Icc V₀ K :=
    intermediate_value_Icc' hV₀_lt_K.le
      (hg_cont.mono fun V hV ↦ lt_of_lt_of_le hV₀_pos hV.1) ⟨hgK.le, hgV₀.le⟩
  obtain ⟨Vstar, hVstar_mem, hgVstar⟩ := hivt
  have hVstar_pos : 0 < Vstar := lt_of_lt_of_le hV₀_pos hVstar_mem.1
  have hVstar_ne_K : Vstar ≠ K := fun hEq ↦ by
    rw [hEq] at hgVstar
    linarith
  have hVstar_lt_K : Vstar < K := lt_of_le_of_ne hVstar_mem.2 hVstar_ne_K
  refine ⟨Vstar, ⟨hVstar_pos, hVstar_lt_K⟩, Efun Vstar, hE_pos Vstar, rfl, ?_, ?_⟩
  · have hmulV : Vstar * g Vstar = 0 := by rw [hgVstar, mul_zero]
    rw [immunoTumorRhs_apply]
    dsimp only [g] at hmulV
    linarith [show Vstar * (r * Real.log (K / Vstar) - delta * Efun Vstar / (m + Vstar)) =
      r * Vstar * Real.log (K / Vstar) - delta * Efun Vstar * Vstar / (m + Vstar) by ring]
  · exact (immunoEffectorRhs_eq_zero_iff (by positivity) (hden_pos Vstar).ne').mpr rfl

end ImmunotherapyStability

end Papers.arxiv_2512_21620
