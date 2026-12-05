/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.Model

import Papers.arxiv_2502_17798.CaputoLimitFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Non-Constant Caputo Solutions and `β → 1⁻` Limit Witnesses

Formalizes non-constant global Caputo trajectory witnesses and uniform `β → 1⁻` classical-limit
non-vacuity witnesses for the 2D single-cell (`\eqref{eq:DML_2D}`), 4D linearly coupled
(`\eqref{eq:DML_4D}`), and 4D sigmoidally coupled (`\eqref{eq:dML_4D_chemical}`) denatured
Morris–Lecar models of `arXiv:2502.17798`, proved on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

## Main results

- `exists_nonconst_isCaputo2DSol`, `exists_nonconst_isCaputo4DLinearSol`,
  `exists_nonconst_isCaputo4DSigmoidSol`: non-constant global Caputo solution witnesses for every
  order `β ∈ (0, 1)` at `DMLParams.paperDefault` (`\eqref{eq:param}`) via quadratic Lyapunov
  dissipativity and `exists_lyapunov_caputo_family`.
- `exists_nonconst_caputo2DSol_nhdsLT_one_limit`,
  `exists_nonconst_caputo4DLinearSol_nhdsLT_one_limit`,
  `exists_nonconst_caputo4DSigmoidSol_nhdsLT_one_limit`: non-vacuity witnesses for the
  `β → 1⁻` integer-order ODE limit (`\eqref{eq:dML}`, `\eqref{eq:Caputo2}`), exhibiting `T > 0`,
  a `β`-indexed family of non-constant Caputo solutions converging uniformly on `[0, T]` to a
  non-constant classical solution with nonzero derivative on `(0, T)`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`):
  - Section 2 (`\eqref{eq:dML}`, `\eqref{eq:Caputo2}`, `β → 1` integer-order limit)
  - Section 3 (`\eqref{eq:DML_2D}`, `\eqref{eq:DML_4D}`, `\eqref{eq:dML_4D_chemical}`,
    `\eqref{eq:param}`).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter Set
open scoped Topology

/-! ### Non-Constant Caputo Solutions and `β → 1⁻` Limit Witnesses -/

section NonconstantWitnesses

private noncomputable def lyapunovEquiv2D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toFun := fun z ↦ ![z 0, (z 0 + z 1) / 4], invFun := fun u ↦ ![u 0, -u 0 + 4 * u 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp; ring
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · change Continuous (fun z : Fin 2 → ℝ ↦ z 0); fun_prop
        · change Continuous (fun z : Fin 2 → ℝ ↦ (z 0 + z 1) / 4); fun_prop
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i
        · change Continuous (fun u : Fin 2 → ℝ ↦ u 0); fun_prop
        · change Continuous (fun u : Fin 2 → ℝ ↦ -u 0 + 4 * u 1); fun_prop }

private lemma lyapunovEquiv2D_apply (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovEquiv2D z = ![z 0, (z 0 + z 1) / 4] := rfl

private lemma lyapunovEquiv2D_symm_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    lyapunovEquiv2D.symm u i = (![u 0, -u 0 + 4 * u 1] : Fin 2 → ℝ) i := rfl

private noncomputable def lyapunovEquiv4D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).trans
    { toFun := fun z ↦ ![z 0, (z 0 + z 1) / 4, z 2, (z 2 + z 3) / 4]
      invFun := fun u ↦ ![u 0, -u 0 + 4 * u 1, u 2, -u 2 + 4 * u 3]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · change Continuous (fun z : Fin 4 → ℝ ↦ z 0); fun_prop
        · change Continuous (fun z : Fin 4 → ℝ ↦ (z 0 + z 1) / 4); fun_prop
        · change Continuous (fun z : Fin 4 → ℝ ↦ z 2); fun_prop
        · change Continuous (fun z : Fin 4 → ℝ ↦ (z 2 + z 3) / 4); fun_prop
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i
        · change Continuous (fun u : Fin 4 → ℝ ↦ u 0); fun_prop
        · change Continuous (fun u : Fin 4 → ℝ ↦ -u 0 + 4 * u 1); fun_prop
        · change Continuous (fun u : Fin 4 → ℝ ↦ u 2); fun_prop
        · change Continuous (fun u : Fin 4 → ℝ ↦ -u 2 + 4 * u 3); fun_prop }

private lemma lyapunovEquiv4D_apply (z : EuclideanSpace ℝ (Fin 4)) :
    lyapunovEquiv4D z = ![z 0, (z 0 + z 1) / 4, z 2, (z 2 + z 3) / 4] := rfl

private lemma lyapunovEquiv4D_symm_apply (u : Fin 4 → ℝ) (i : Fin 4) :
    lyapunovEquiv4D.symm u i = (![u 0, -u 0 + 4 * u 1, u 2, -u 2 + 4 * u 3] : Fin 4 → ℝ) i := rfl

private lemma inner_lyapunov2D_split (z : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℝ) :
    inner ℝ z (lyapunovEquiv2D.symm w) = z 0 * w 0 + z 1 * (-w 0 + 4 * w 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]; rfl

private lemma inner_lyapunov4D_split (z : EuclideanSpace ℝ (Fin 4)) (w : Fin 4 → ℝ) :
    inner ℝ z (lyapunovEquiv4D.symm w) =
      (z 0 * w 0 + z 1 * (-w 0 + 4 * w 1)) + (z 2 * w 2 + z 3 * (-w 2 + 4 * w 3)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four, Real.inner_apply, Real.inner_apply,
    Real.inner_apply, Real.inner_apply]
  simp [lyapunovEquiv4D_symm_apply]; ring

private noncomputable def lyapPair (p : DMLParams) (x y : ℝ) : ℝ :=
  x * (x ^ 2 * (1 - x) - (x + y) / 4) +
  y * (-(x ^ 2 * (1 - x) - (x + y) / 4) +
    4 * (p.A * (Real.exp (p.α * x) - 1) - p.γ * ((x + y) / 4)))

private lemma lyapunov2D_scalar_bound {z₀ z₁ : ℝ}
    (hz₀ : |z₀| ≤ 1 / 10000) (hz₁ : |z₁| ≤ 1 / 10000) :
    lyapPair DMLParams.paperDefault z₀ z₁ ≤ -(44 / 10000) * z₀ ^ 2 - (35 / 10000) * z₁ ^ 2 := by
  let p := DMLParams.paperDefault
  have hp : p = ⟨0.0041, 5.276, 0.3⟩ := DMLParams.paperDefault_def
  have hpA : p.A = 41 / 10000 := by rw [hp]; norm_num
  have hpα : p.α = 5276 / 1000 := by rw [hp]; norm_num
  have hpγ : p.γ = 3 / 10 := by rw [hp]; norm_num
  have hQ : -(1 / 4 : ℝ) * z₀ ^ 2 + (4 * p.A * p.α - p.γ) * z₀ * z₁ + (1 / 4 - p.γ) * z₁ ^ 2 ≤
      -(49 / 10000) * z₀ ^ 2 - (35 / 10000) * z₁ ^ 2 := by
    rw [hpA, hpα, hpγ]; nlinarith [sq_nonneg ((99 / 200 : ℝ) * z₀ + (133421 / 618750 : ℝ) * z₁)]
  have hcub : |(z₀ - z₁) * (z₀ ^ 2 * (1 - z₀))| ≤ (4 / 10000) * z₀ ^ 2 := by
    have ha1 : |z₀ - z₁| ≤ 2 / 10000 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hz₀).1, (abs_le.mp hz₁).2],
       by linarith [(abs_le.mp hz₀).2, (abs_le.mp hz₁).1]⟩
    have ha2 : |1 - z₀| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hz₀).2], by linarith [(abs_le.mp hz₀).1]⟩
    rw [abs_mul, abs_mul, abs_pow, sq_abs]
    exact (mul_le_mul ha1 (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)) (by positivity)
      (by positivity)).trans_eq (by ring)
  have hexp : |4 * z₁ * p.A * (Real.exp (p.α * z₀) - 1 - p.α * z₀)| ≤ (1 / 10000) * z₀ ^ 2 := by
    have hexp1 := Real.abs_exp_sub_one_sub_id_le (x := p.α * z₀)
      (by rw [hpα, abs_mul, abs_of_pos (by norm_num)]; linarith)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hpA,
      abs_of_pos (by norm_num : (0 : ℝ) < 41 / 10000)]
    have hmul : 4 * |z₁| * (41 / 10000) * |Real.exp (p.α * z₀) - 1 - p.α * z₀| ≤
        4 * (1 / 10000) * (41 / 10000) * (p.α * z₀) ^ 2 := by gcongr
    rw [hpα] at hmul ⊢; nlinarith [sq_nonneg z₀]
  have hid : lyapPair p z₀ z₁ =
      (-(1 / 4 : ℝ) * z₀ ^ 2 + (4 * p.A * p.α - p.γ) * z₀ * z₁ + (1 / 4 - p.γ) * z₁ ^ 2) +
      (z₀ - z₁) * (z₀ ^ 2 * (1 - z₀)) +
      4 * z₁ * p.A * (Real.exp (p.α * z₀) - 1 - p.α * z₀) := by dsimp [lyapPair]; ring
  linarith [hid, hQ, (abs_le.mp hcub).2, (abs_le.mp hexp).2]

private lemma inner_lyapunov2D_nonpos (z : EuclideanSpace ℝ (Fin 2)) (hz : ‖z‖ < 1 / 10000) :
    let p := DMLParams.paperDefault
    inner ℝ z (lyapunovEquiv2D.symm
      (dml2DField p (IInf p 0) (![0, yInf p 0] + lyapunovEquiv2D z))) ≤ 0 := by
  intro p
  have hyγ : p.γ * (p.A / p.γ) = p.A :=
    mul_div_cancel₀ _ (by norm_num [p, DMLParams.paperDefault_def] : p.γ ≠ 0)
  have hbound := lyapunov2D_scalar_bound ((PiLp.norm_apply_le z 0).trans hz.le)
    ((PiLp.norm_apply_le z 1).trans hz.le)
  rw [show inner ℝ z (lyapunovEquiv2D.symm (dml2DField p (IInf p 0)
    (![0, yInf p 0] + lyapunovEquiv2D z))) = lyapPair p (z 0) (z 1) from by
    rw [inner_lyapunov2D_split, lyapunovEquiv2D_apply]
    simp [lyapPair, yInf_def, IInf_def, mul_add, hyγ]
    ring]
  exact hbound.trans (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])

private lemma inner_lyapunov4DLinear_nonpos (z : EuclideanSpace ℝ (Fin 4))
    (hz : ‖z‖ < 1 / 10000) :
    let p := DMLParams.paperDefault
    inner ℝ z (lyapunovEquiv4D.symm (dml4DLinearField p (IInf p 0) 0.008
      (![0, yInf p 0, 0, yInf p 0] + lyapunovEquiv4D z))) ≤ 0 := by
  intro p
  have hyγ : p.γ * (p.A / p.γ) = p.A :=
    mul_div_cancel₀ _ (by norm_num [p, DMLParams.paperDefault_def] : p.γ ≠ 0)
  have hb01 := lyapunov2D_scalar_bound ((PiLp.norm_apply_le z 0).trans hz.le)
    ((PiLp.norm_apply_le z 1).trans hz.le)
  have hb23 := lyapunov2D_scalar_bound ((PiLp.norm_apply_le z 2).trans hz.le)
    ((PiLp.norm_apply_le z 3).trans hz.le)
  rw [show inner ℝ z (lyapunovEquiv4D.symm (dml4DLinearField p (IInf p 0) 0.008
      (![0, yInf p 0, 0, yInf p 0] + lyapunovEquiv4D z))) =
      lyapPair p (z 0) (z 1) + lyapPair p (z 2) (z 3) +
      (0.008 * (z 2 - z 0) * (z 0 - z 1) + 0.008 * (z 0 - z 2) * (z 2 - z 3)) from by
    rw [inner_lyapunov4D_split, lyapunovEquiv4D_apply]
    simp [lyapPair, yInf_def, IInf_def, mul_add, hyγ]
    ring]
  nlinarith [hb01, hb23, sq_nonneg ((z 0 - z 2) - (2 / 5 : ℝ) * (z 1 - z 3)),
    sq_nonneg (z 0 + z 2), sq_nonneg (z 1 + z 3)]

private lemma sigmoidCoupling_sub_zero_abs_le {u : ℝ} (hu : |u| ≤ 1 / 10000) :
    |sigmoidCoupling 10 (-0.25) u - sigmoidCoupling 10 (-0.25) 0| ≤ |u| := by
  have hderiv_le : ∀ x ∈ Icc (-(1 / 10000 : ℝ)) (1 / 10000),
      ‖deriv (sigmoidCoupling 10 (-0.25)) x‖ ≤ 1 := fun x hx ↦ by
    have h1 : (13 / 10 : ℝ) ≤ Real.exp (3 / 10) := by linarith [Real.add_one_le_exp (3 / 10 : ℝ)]
    have h2 : (8 : ℝ) ≤ Real.exp (24 / 10) := by
      rw [show (24 / 10 : ℝ) = ((8 : ℕ) : ℝ) * (3 / 10) by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (8 : ℝ) ≤ (13 / 10 : ℝ) ^ 8).trans (pow_le_pow_left₀ (by norm_num) h1 8)
    let t := Real.exp (-10 * (x - (-0.25)))
    have ht_le : t ≤ 1 / 8 := by
      rw [show t = (Real.exp (10 * (x - (-0.25))))⁻¹ by
        dsimp only [t]; rw [← Real.exp_neg]; congr 1; ring, one_div]
      exact inv_anti₀ (by norm_num) (h2.trans (Real.exp_le_exp.mpr (by linarith [hx.1])))
    have hpoly : 10 * t ≤ (1 + t) ^ 2 := by linarith [ht_le, sq_nonneg t]
    rw [Real.norm_eq_abs, (hasDerivAt_sigmoidCoupling 10 (-0.25) x).deriv,
      abs_of_nonneg (sigmoidDerivR_nonneg (by norm_num) _ _), sigmoidDerivR_def]
    exact (div_le_one (by positivity)).mpr hpoly
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ ↦ (hasDerivAt_sigmoidCoupling 10 (-0.25) x).differentiableAt) hderiv_le
    (convex_Icc (-(1 / 10000 : ℝ)) (1 / 10000))
    (show (0 : ℝ) ∈ Icc (-(1 / 10000 : ℝ)) (1 / 10000) from ⟨by norm_num, by norm_num⟩)
    (abs_le.mp hu)

private lemma sigmoid_coup_term_le {z₀ z₁ z₂ ζ dζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hd : |dζ| ≤ |z₂|) :
    (0.001 * (-z₀ * ζ + 2 * dζ)) * (z₀ - z₁) ≤
      0.0015 * z₀ ^ 2 + 0.0015 * z₁ ^ 2 + 0.002 * z₂ ^ 2 := by
  have hneg : -(0.001 : ℝ) * z₀ ^ 2 * ζ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg z₀)) hζ0
  have hm1 : z₀ * z₁ * ζ ≤ (z₀ ^ 2 + z₁ ^ 2) / 2 := by
    have h1 := (mul_le_mul_of_nonneg_right (le_abs_self (z₀ * z₁)) hζ0).trans
      (mul_le_of_le_one_right (abs_nonneg _) hζ1)
    have h2 : |z₀ * z₁| ≤ (z₀ ^ 2 + z₁ ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|z₀| - |z₁|), sq_abs z₀, sq_abs z₁]
    linarith
  have hm2 : (z₀ - z₁) * dζ ≤ (z₀ ^ 2 + z₁ ^ 2) / 2 + z₂ ^ 2 := by
    have ha1 : |z₀ - z₁| ≤ |z₀| + |z₁| := abs_le.mpr
      ⟨by linarith [neg_abs_le z₀, le_abs_self z₁], by linarith [le_abs_self z₀, neg_abs_le z₁]⟩
    have h1 : |z₀ - z₁| * |dζ| ≤ (|z₀| + |z₁|) * |z₂| := by gcongr
    have h2 : (|z₀| + |z₁|) * |z₂| ≤ (z₀ ^ 2 + z₁ ^ 2) / 2 + z₂ ^ 2 := by
      nlinarith [sq_nonneg (|z₀| - |z₂|), sq_nonneg (|z₁| - |z₂|), sq_abs z₀, sq_abs z₁, sq_abs z₂]
    linarith [(le_abs_self ((z₀ - z₁) * dζ)).trans_eq (abs_mul _ _)]
  linarith

private lemma inner_lyapunov4DSigmoid_nonpos (z : EuclideanSpace ℝ (Fin 4))
    (hz : ‖z‖ < 1 / 10000) :
    let p := DMLParams.paperDefault
    let I := IInfSigmoid p 0.001 10 (-0.25) 2 0
    inner ℝ z (lyapunovEquiv4D.symm (dml4DSigmoidField p I 0.001 10 (-0.25) 2
      (![0, yInf p 0, 0, yInf p 0] + lyapunovEquiv4D z))) ≤ 0 := by
  intro p I
  have hyγ : p.γ * (p.A / p.γ) = p.A :=
    mul_div_cancel₀ _ (by norm_num [p, DMLParams.paperDefault_def] : p.γ ≠ 0)
  have hb01 := lyapunov2D_scalar_bound ((PiLp.norm_apply_le z 0).trans hz.le)
    ((PiLp.norm_apply_le z 1).trans hz.le)
  have hb23 := lyapunov2D_scalar_bound ((PiLp.norm_apply_le z 2).trans hz.le)
    ((PiLp.norm_apply_le z 3).trans hz.le)
  set ζ0 := sigmoidCoupling 10 (-0.25) 0; set ζz0 := sigmoidCoupling 10 (-0.25) (z 0)
  set ζz2 := sigmoidCoupling 10 (-0.25) (z 2)
  have hζz2_nn : 0 ≤ ζz2 := by
    dsimp only [ζz2]; rw [sigmoidCoupling_def]; exact Real.sigmoid_nonneg _
  have hζz2_le : ζz2 ≤ 1 := by
    dsimp only [ζz2]; rw [sigmoidCoupling_def]; exact Real.sigmoid_le_one _
  have hζz0_nn : 0 ≤ ζz0 := by
    dsimp only [ζz0]; rw [sigmoidCoupling_def]; exact Real.sigmoid_nonneg _
  have hζz0_le : ζz0 ≤ 1 := by
    dsimp only [ζz0]; rw [sigmoidCoupling_def]; exact Real.sigmoid_le_one _
  have hsc0 := sigmoid_coup_term_le (z₀ := z 0) (z₁ := z 1) (z₂ := z 2) hζz2_nn hζz2_le
    (sigmoidCoupling_sub_zero_abs_le ((PiLp.norm_apply_le z 2).trans hz.le))
  have hsc2 := sigmoid_coup_term_le (z₀ := z 2) (z₁ := z 3) (z₂ := z 0) hζz0_nn hζz0_le
    (sigmoidCoupling_sub_zero_abs_le ((PiLp.norm_apply_le z 0).trans hz.le))
  rw [show inner ℝ z (lyapunovEquiv4D.symm (dml4DSigmoidField p I 0.001 10 (-0.25) 2
      (![0, yInf p 0, 0, yInf p 0] + lyapunovEquiv4D z))) =
      lyapPair p (z 0) (z 1) + lyapPair p (z 2) (z 3) +
      ((0.001 * (-z 0 * ζz2 + 2 * (ζz2 - ζ0))) * (z 0 - z 1) +
        (0.001 * (-z 2 * ζz0 + 2 * (ζz0 - ζ0))) * (z 2 - z 3)) from by
    rw [inner_lyapunov4D_split, lyapunovEquiv4D_apply]
    simp [lyapPair, I, IInfSigmoid_def, IInf_def, yInf_def, ζ0, ζz0, ζz2, mul_add, hyγ]; ring]
  change (0.001 * (-z 0 * ζz2 + 2 * (ζz2 - ζ0))) * (z 0 - z 1) ≤
    0.0015 * z 0 ^ 2 + 0.0015 * z 1 ^ 2 + 0.002 * z 2 ^ 2 at hsc0
  change (0.001 * (-z 2 * ζz0 + 2 * (ζz0 - ζ0))) * (z 2 - z 3) ≤
    0.0015 * z 2 ^ 2 + 0.0015 * z 3 ^ 2 + 0.002 * z 0 ^ 2 at hsc2
  nlinarith [hb01, hb23, hsc0, hsc2, sq_nonneg (z 0), sq_nonneg (z 1),
    sq_nonneg (z 2), sq_nonneg (z 3)]

private lemma norm_lyapunovEquiv2D_symm_pert_lt :
    let p := DMLParams.paperDefault
    ‖lyapunovEquiv2D.symm (![0, yInf p 0 + 1 / 200000] - ![0, yInf p 0])‖ <
      (1 / 10000 : ℝ) / 2 := by
  intro p; rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]; simp [lyapunovEquiv2D_symm_apply]; ring_nf; norm_num

private lemma norm_lyapunovEquiv4D_symm_pert_lt :
    let p := DMLParams.paperDefault
    ‖lyapunovEquiv4D.symm (![0, yInf p 0 + 1 / 200000, 0, yInf p 0 + 1 / 200000] -
      ![0, yInf p 0, 0, yInf p 0])‖ < (1 / 10000 : ℝ) / 2 := by
  intro p; rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]; simp [lyapunovEquiv4D_symm_apply]; ring_nf; norm_num

private lemma dml2DField_pert_ne :
    let p := DMLParams.paperDefault
    dml2DField p (IInf p 0) ![0, yInf p 0 + 1 / 200000] ≠ 0 :=
  fun h ↦ by have h0 := congrFun h 0; simp [IInf_def, yInf_def] at h0

private lemma dml4DLinearField_pert_ne :
    let p := DMLParams.paperDefault
    dml4DLinearField p (IInf p 0) 0.008 ![0, yInf p 0 + 1 / 200000, 0, yInf p 0 + 1 / 200000] ≠ 0 :=
  fun h ↦ by have h0 := congrFun h 0; simp [IInf_def, yInf_def] at h0

private lemma dml4DSigmoidField_pert_ne :
    let p := DMLParams.paperDefault
    dml4DSigmoidField p (IInfSigmoid p 0.001 10 (-0.25) 2 0) 0.001 10 (-0.25) 2
      ![0, yInf p 0 + 1 / 200000, 0, yInf p 0 + 1 / 200000] ≠ 0 :=
  fun h ↦ by
    have h0 := congrFun h 0
    simp [IInfSigmoid_def, IInf_def, yInf_def] at h0
    ring_nf at h0; norm_num at h0

/-- Non-constant global solution witness for the 2D Caputo system `\eqref{eq:DML_2D}` at
`DMLParams.paperDefault` for every order `β ∈ (0, 1)`. -/
theorem exists_nonconst_isCaputo2DSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ X : ℝ → Fin 2 → ℝ,
      IsCaputo2DSol DMLParams.paperDefault (IInf DMLParams.paperDefault 0) β X ∧
        X 0 ≠ ![0, yInf DMLParams.paperDefault 0] ∧
        dml2DField DMLParams.paperDefault (IInf DMLParams.paperDefault 0) (X 0) ≠ 0 ∧
        ∃ t > 0, X t ≠ X 0 := by
  obtain ⟨X, hX⟩ := exists_lyapunov_caputo_family
    (contDiff_dml2DField DMLParams.paperDefault (IInf DMLParams.paperDefault 0))
    lyapunovEquiv2D inner_lyapunov2D_nonpos norm_lyapunovEquiv2D_symm_pert_lt dml2DField_pert_ne
  obtain ⟨hsol, hx0, hnc⟩ := hX β ⟨hβ0, hβ1⟩
  exact ⟨X β, hsol, by rw [hx0]; intro h; have h1 := congrFun h 1; simp at h1,
    hx0.symm ▸ dml2DField_pert_ne, hnc⟩

/-- Non-constant global solution witness for the 4D linearly coupled Caputo dimer
`\eqref{eq:DML_4D}` at `DMLParams.paperDefault` and `θ = 0.008` for every `β ∈ (0, 1)`. -/
theorem exists_nonconst_isCaputo4DLinearSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ X : ℝ → Fin 4 → ℝ,
      IsCaputo4DLinearSol DMLParams.paperDefault (IInf DMLParams.paperDefault 0) 0.008 β X ∧
        X 0 ≠ ![0, yInf DMLParams.paperDefault 0, 0, yInf DMLParams.paperDefault 0] ∧
        dml4DLinearField DMLParams.paperDefault (IInf DMLParams.paperDefault 0) 0.008 (X 0) ≠ 0 ∧
        ∃ t > 0, X t ≠ X 0 := by
  obtain ⟨X, hX⟩ := exists_lyapunov_caputo_family
    (contDiff_dml4DLinearField DMLParams.paperDefault (IInf DMLParams.paperDefault 0) 0.008)
    lyapunovEquiv4D inner_lyapunov4DLinear_nonpos norm_lyapunovEquiv4D_symm_pert_lt
    dml4DLinearField_pert_ne
  obtain ⟨hsol, hx0, hnc⟩ := hX β ⟨hβ0, hβ1⟩
  exact ⟨X β, hsol, by rw [hx0]; intro h; have h1 := congrFun h 1; simp at h1,
    hx0.symm ▸ dml4DLinearField_pert_ne, hnc⟩

/-- Non-constant global solution witness for the 4D sigmoidally coupled Caputo dimer
`\eqref{eq:dML_4D_chemical}` at `DMLParams.paperDefault`, `σ = 0.001`, `λ = 10`, `q = -0.25`,
`v_s = 2` for every `β ∈ (0, 1)`. -/
theorem exists_nonconst_isCaputo4DSigmoidSol {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ X : ℝ → Fin 4 → ℝ,
      IsCaputo4DSigmoidSol DMLParams.paperDefault
          (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0) 0.001 10 (-0.25) 2 β X ∧
        X 0 ≠ ![0, yInf DMLParams.paperDefault 0, 0, yInf DMLParams.paperDefault 0] ∧
        dml4DSigmoidField DMLParams.paperDefault
          (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0)
          0.001 10 (-0.25) 2 (X 0) ≠ 0 ∧
        ∃ t > 0, X t ≠ X 0 := by
  obtain ⟨X, hX⟩ := exists_lyapunov_caputo_family
    (contDiff_dml4DSigmoidField DMLParams.paperDefault
      (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0) 0.001 10 (-0.25) 2)
    lyapunovEquiv4D inner_lyapunov4DSigmoid_nonpos norm_lyapunovEquiv4D_symm_pert_lt
    dml4DSigmoidField_pert_ne
  obtain ⟨hsol, hx0, hnc⟩ := hX β ⟨hβ0, hβ1⟩
  exact ⟨X β, hsol, by rw [hx0]; intro h; have h1 := congrFun h 1; simp at h1,
    hx0.symm ▸ dml4DSigmoidField_pert_ne, hnc⟩

/-- Non-vacuity witness for `deriv_eq_dml2DField_of_caputo_nhdsLT_one`: there exist `T > 0`,
a family `X` of non-constant `IsCaputo2DSol` trajectories, and a non-constant limit `X₁` with
`TendstoUniformlyOn X X₁ (𝓝[<] 1) (Icc 0 T)` and nonzero classical derivative on `(0, T)`. -/
theorem exists_nonconst_caputo2DSol_nhdsLT_one_limit :
    ∃ (T : ℝ) (X : ℝ → ℝ → Fin 2 → ℝ) (X₁ : ℝ → Fin 2 → ℝ), 0 < T ∧
      (∀ᶠ β in 𝓝[<] (1 : ℝ),
        IsCaputo2DSol DMLParams.paperDefault (IInf DMLParams.paperDefault 0) β (X β)) ∧
      TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T) ∧
      X₁ T ≠ X₁ 0 ∧ ∀ t ∈ Ioo 0 T, deriv X₁ t ≠ 0 :=
  let ⟨T, X, X₁, hT, hX, hlim, hT_ne, hder⟩ :=
    exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov
      (contDiff_dml2DField DMLParams.paperDefault (IInf DMLParams.paperDefault 0))
      lyapunovEquiv2D inner_lyapunov2D_nonpos norm_lyapunovEquiv2D_symm_pert_lt dml2DField_pert_ne
  let hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  ⟨T, X, X₁, hT, hmem.mono fun β hβ ↦ (hX β hβ).1, hlim, hT_ne, hder⟩

/-- Non-vacuity witness for `deriv_eq_dml4DLinearField_of_caputo_nhdsLT_one` at `θ = 0.008`. -/
theorem exists_nonconst_caputo4DLinearSol_nhdsLT_one_limit :
    ∃ (T : ℝ) (X : ℝ → ℝ → Fin 4 → ℝ) (X₁ : ℝ → Fin 4 → ℝ), 0 < T ∧
      (∀ᶠ β in 𝓝[<] (1 : ℝ),
        IsCaputo4DLinearSol DMLParams.paperDefault
          (IInf DMLParams.paperDefault 0) 0.008 β (X β)) ∧
      TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T) ∧
      X₁ T ≠ X₁ 0 ∧ ∀ t ∈ Ioo 0 T, deriv X₁ t ≠ 0 :=
  let ⟨T, X, X₁, hT, hX, hlim, hT_ne, hder⟩ :=
    exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov
      (contDiff_dml4DLinearField DMLParams.paperDefault (IInf DMLParams.paperDefault 0) 0.008)
      lyapunovEquiv4D inner_lyapunov4DLinear_nonpos norm_lyapunovEquiv4D_symm_pert_lt
      dml4DLinearField_pert_ne
  let hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  ⟨T, X, X₁, hT, hmem.mono fun β hβ ↦ (hX β hβ).1, hlim, hT_ne, hder⟩

/-- Non-vacuity witness for `deriv_eq_dml4DSigmoidField_of_caputo_nhdsLT_one` at `σ = 0.001`,
`λ = 10`, `q = -0.25`, `v_s = 2`. -/
theorem exists_nonconst_caputo4DSigmoidSol_nhdsLT_one_limit :
    ∃ (T : ℝ) (X : ℝ → ℝ → Fin 4 → ℝ) (X₁ : ℝ → Fin 4 → ℝ), 0 < T ∧
      (∀ᶠ β in 𝓝[<] (1 : ℝ),
        IsCaputo4DSigmoidSol DMLParams.paperDefault
          (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0)
          0.001 10 (-0.25) 2 β (X β)) ∧
      TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T) ∧
      X₁ T ≠ X₁ 0 ∧ ∀ t ∈ Ioo 0 T, deriv X₁ t ≠ 0 :=
  let ⟨T, X, X₁, hT, hX, hlim, hT_ne, hder⟩ :=
    exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov
      (contDiff_dml4DSigmoidField DMLParams.paperDefault
        (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0) 0.001 10 (-0.25) 2)
      lyapunovEquiv4D inner_lyapunov4DSigmoid_nonpos norm_lyapunovEquiv4D_symm_pert_lt
      dml4DSigmoidField_pert_ne
  let hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  ⟨T, X, X₁, hT, hmem.mono fun β hβ ↦ (hX β hβ).1, hlim, hT_ne, hder⟩

end NonconstantWitnesses

end Papers.arxiv_2502_17798
