module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.SpectralRadius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Secant Decay Ratio and Discrete Lyapunov Matrix Construction

Decay properties of the secant ratio `\phi`, asymptotic rate `r_\phi`, and condition-number
bound `\sigma_\phi` (`appendices/app_local_acceleration.tex`, lines 1196–1415), together with
the discrete Lyapunov matrix `P` satisfying `G^\top P G - P = -((1+\delta) r)^2 I`
(`\label{la:lem:lyap-eps}`, lines 1614–1630), for *Adaptive Acceleration Without Strong
Convexity Priors Or Restarts* (`arXiv:2506.13033v3`).
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter Set Topology
open scoped Matrix

/-! ### Secant Decay Ratio `\phi`, `r_\phi`, and `\sigma_\phi` (`\eqref{la:def:phi}`) -/

/-- Secant spectral-radius ratio `\phi(s, a, b)` (`\eqref{la:def:phi}`). -/
def phiRatio (LBar s a b : ℝ) : ℝ :=
  if 0 < nagSpectralRadius LBar s b then
    min 1 (nagSpectralRadius LBar s a / nagSpectralRadius LBar s b)
  else 1

theorem phiRatio_mem_Icc (LBar s a b : ℝ) : phiRatio LBar s a b ∈ Icc 0 1 := by
  rw [phiRatio]; split_ifs with hpos
  · exact ⟨le_min zero_le_one (div_nonneg (nagSpectralRadius_nonneg _ _ _) hpos.le),
      min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Asymptotic secant decay ratio `r_\phi(\delta_u, \delta_\ell, \kappa)`
(`\eqref{la:ineq:phi-leq-rphi}`). -/
def rPhi (δu δl κ : ℝ) : ℝ :=
  (κ - (1 + δl) + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) /
    (κ - 1 + Real.sqrt ((κ - 1) * (δu + δl + δu * δl)))

/-- Effective condition-number multiplier `\sigma_\phi(\delta_u, \delta_\ell, \kappa)`. -/
def sigmaPhi (δu δl κ : ℝ) : ℝ :=
  1 / ((1 - rPhi δu δl κ ^ 2) ^ 2 * κ)

private def phiExpr (LBar m δ ℓ : ℝ) : ℝ :=
  (LBar - ℓ + Real.sqrt δ * Real.sqrt ((LBar - ℓ) * ℓ)) /
    (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m))

theorem phiRatio_mul_one_add_eq {LBar m δ ℓ : ℝ} (hm : 0 < m) (hmL : m < LBar) (hδ : 0 ≤ δ)
    (hℓm : m ≤ ℓ) (hℓL : (1 + δ) * ℓ ≤ LBar) :
    phiRatio LBar ((1 + δ) * ℓ) ℓ m =
      (LBar - ℓ + Real.sqrt ((LBar - ℓ) * δ * ℓ)) /
        (LBar - m + Real.sqrt ((LBar - m) * ((1 + δ) * ℓ - m))) := by
  set s := (1 + δ) * ℓ; have hL := hm.trans hmL
  obtain ⟨hℓs, hs0⟩ : ℓ ≤ s ∧ 0 < s := ⟨by dsimp [s]; nlinarith, by dsimp [s]; nlinarith⟩
  have hsqL := Real.sqrt_pos.mpr hL; have hden := add_pos hsqL (Real.sqrt_pos.mpr hs0)
  have hρ : ∀ x : ℝ, 0 ≤ x → x ≤ s → nagSpectralRadius LBar s x =
      (LBar - x + Real.sqrt ((LBar - x) * (s - x))) /
        (Real.sqrt LBar * (Real.sqrt LBar + Real.sqrt s)) := fun x hx0 hxs ↦ by
    have hLx : 0 ≤ LBar - x := by linarith
    rw [nagSpectralRadius_of_le hL hx0 hxs hℓL, Real.sqrt_mul hLx]
    field_simp; nlinarith [Real.sq_sqrt hLx]
  have hρm_pos : 0 < nagSpectralRadius LBar s m := by
    rw [hρ m hm.le (hℓm.trans hℓs)]
    exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hmL) (Real.sqrt_nonneg _))
      (mul_pos hsqL hden)
  have hle1 : nagSpectralRadius LBar s ℓ ≤ nagSpectralRadius LBar s m :=
    nagSpectralRadius_le_of_le ⟨hs0, hℓL⟩ hm.le hℓm (hℓs.trans hℓL)
  rw [phiRatio]; split_ifs
  rw [min_eq_right ((div_le_one hρm_pos).mpr hle1),
    hρ ℓ (hm.le.trans hℓm) hℓs, hρ m hm.le (hℓm.trans hℓs), div_div_div_cancel_right₀
    (mul_pos hsqL hden).ne', show s - ℓ = δ * ℓ by dsimp [s]; ring, ← mul_assoc]

private lemma phiRatio_eq_phiExpr {LBar m δ ℓ : ℝ} (hm : 0 < m) (hmL : m < LBar) (hδ : 0 ≤ δ)
    (hℓm : m ≤ ℓ) (hℓL : (1 + δ) * ℓ ≤ LBar) :
    phiRatio LBar ((1 + δ) * ℓ) ℓ m = phiExpr LBar m δ ℓ := by
  rw [phiRatio_mul_one_add_eq hm hmL hδ hℓm hℓL, phiExpr,
    show (LBar - ℓ) * δ * ℓ = δ * ((LBar - ℓ) * ℓ) by ring,
    Real.sqrt_mul hδ, Real.sqrt_mul (sub_nonneg.mpr hmL.le)]

theorem phiRatio_one_add_mul_eq_rPhi {LBar m δu δl : ℝ} (hm : 0 < m) (hmL : m < LBar)
    (hδu : 0 ≤ δu) (hδl : 0 ≤ δl) (hL : (1 + δu) * ((1 + δl) * m) ≤ LBar) :
    phiRatio LBar ((1 + δu) * ((1 + δl) * m)) ((1 + δl) * m) m =
      rPhi δu δl (LBar / m) := by
  set κ := LBar / m
  have hL_eq : LBar = κ * m := (div_mul_cancel₀ LBar hm.ne').symm
  have hκ_gt1 : 1 < κ := (one_lt_div hm).mpr hmL
  have hκ_ge : 1 + δl ≤ κ := by dsimp [κ]; rw [le_div_iff₀ hm]; nlinarith
  have hsq_m2 : Real.sqrt (m ^ 2) = m := Real.sqrt_sq hm.le
  have hnum_sqrt : Real.sqrt ((LBar - (1 + δl) * m) * δu * ((1 + δl) * m)) =
      Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) * m := by
    have hsub : 0 ≤ κ - (1 + δl) := by linarith
    rw [show (LBar - (1 + δl) * m) * δu * ((1 + δl) * m) =
        ((κ - (1 + δl)) * δu * (1 + δl)) * m ^ 2 by rw [hL_eq]; ring,
      Real.sqrt_mul (by positivity), hsq_m2]
  have hden_sqrt : Real.sqrt ((LBar - m) * ((1 + δu) * ((1 + δl) * m) - m)) =
      Real.sqrt ((κ - 1) * (δu + δl + δu * δl)) * m := by
    have hsub : 0 ≤ κ - 1 := by linarith
    rw [show (LBar - m) * ((1 + δu) * ((1 + δl) * m) - m) =
        ((κ - 1) * (δu + δl + δu * δl)) * m ^ 2 by rw [hL_eq]; ring,
      Real.sqrt_mul (by positivity), hsq_m2]
  have hden_pos : 0 < κ - 1 + Real.sqrt ((κ - 1) * (δu + δl + δu * δl)) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hden_m : LBar - m + Real.sqrt ((κ - 1) * (δu + δl + δu * δl)) * m =
      (κ - 1 + Real.sqrt ((κ - 1) * (δu + δl + δu * δl))) * m := by rw [hL_eq]; ring
  have hnum_m : LBar - (1 + δl) * m + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) * m =
      (κ - (1 + δl) + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) * m := by rw [hL_eq]; ring
  rw [phiRatio_mul_one_add_eq hm hmL hδu (by nlinarith) hL, rPhi, hnum_sqrt, hden_sqrt,
    hnum_m, hden_m, mul_div_mul_right _ _ hm.ne']

private def phiExprDeriv (LBar m δ ℓ : ℝ) : ℝ :=
  ((-1 + Real.sqrt δ * ((LBar - 2 * ℓ) / (2 * Real.sqrt ((LBar - ℓ) * ℓ)))) *
      (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m)) -
    (LBar - ℓ + Real.sqrt δ * Real.sqrt ((LBar - ℓ) * ℓ)) *
      (Real.sqrt (LBar - m) * ((1 + δ) / (2 * Real.sqrt ((1 + δ) * ℓ - m))))) /
    (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m)) ^ 2

private lemma phiExpr_deriv_poly_pos {s A B C M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hA0 : 0 < A) (hB0 : 0 < B) (hC0 : 0 < C) (hAM : A ≤ M) (h1 : C ^ 2 < (1 + s ^ 2) * B ^ 2)
    (hM_lt : M < A + B) :
    0 < (1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
      (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C) := by
  have hsC_lt : s * C < (1 + s ^ 2) * B := by
    have hsq_lt : (s * C) ^ 2 < ((1 + s ^ 2) * B) ^ 2 := by
      calc
        (s * C) ^ 2 = s ^ 2 * C ^ 2 := by ring
        _ < s ^ 2 * ((1 + s ^ 2) * B ^ 2) := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hs0)
        _ ≤ (1 + s ^ 2) ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (1 - s ^ 2), sq_nonneg B]
        _ = ((1 + s ^ 2) * B) ^ 2 := by ring
    nlinarith [mul_pos hs0 hC0, mul_pos (by positivity : 0 < 1 + s ^ 2) hB0]
  have hbr1 : 0 < s * (1 + s ^ 2) * A ^ 2 * B ^ 2 - s * A ^ 2 * C ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left h1 (mul_pos hs0 (sq_pos_of_pos hA0))
    linarith
  have hbr2 : 0 < (1 + s ^ 2) * A ^ 3 * B + 2 * A * B * C * M - s * A ^ 2 * C * M := by
    have hltM : s * A ^ 2 * C * M < s * A ^ 2 * C * (A + B) :=
      mul_lt_mul_of_pos_left hM_lt (mul_pos (mul_pos hs0 (sq_pos_of_pos hA0)) hC0)
    have hltA : s * A ^ 3 * C < (1 + s ^ 2) * A ^ 3 * B := by
      have := mul_lt_mul_of_pos_right hsC_lt (pow_pos hA0 3)
      linarith
    have hleB : s * A ^ 2 * C * B ≤ 2 * A * B * C * M := by
      have hs2 : s ≤ 2 := by linarith
      have := mul_le_mul hs2 hAM hA0.le (by norm_num)
      have := mul_le_mul_of_nonneg_right this (mul_pos (mul_pos hA0 hB0) hC0).le
      linarith
    linarith
  have hM0 : 0 < M := hA0.trans_le hAM
  have hrewrite : (1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
      (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C) =
    ((1 + s ^ 2) * A ^ 3 * B + 2 * A * B * C * M - s * A ^ 2 * C * M) +
      (s * (1 + s ^ 2) * A ^ 2 * B ^ 2 - s * A ^ 2 * C ^ 2) +
      (2 * A * B * C ^ 2 + s * B ^ 2 * C * (M + C)) := by ring
  rw [hrewrite]; positivity

private lemma hasDerivAt_phiExpr_and_neg {LBar m δ ℓ : ℝ} (hm : 0 < m) (hδ : δ ∈ Ioc 0 1)
    (hℓm : m ≤ ℓ) (hℓL : (1 + δ) * ℓ ≤ LBar) :
    HasDerivAt (phiExpr LBar m δ) (phiExprDeriv LBar m δ ℓ) ℓ ∧
      phiExprDeriv LBar m δ ℓ < 0 := by
  have hℓ0 : 0 < ℓ := hm.trans_le hℓm
  have hℓ_lt_L : ℓ < LBar := by nlinarith [hδ.1]
  have hm_lt_L : m < LBar := hℓm.trans_lt hℓ_lt_L
  have hLℓ : 0 < LBar - ℓ := sub_pos.mpr hℓ_lt_L
  have hLm : 0 < LBar - m := sub_pos.mpr hm_lt_L
  have hC0 : 0 < (1 + δ) * ℓ - m := by nlinarith [hδ.1]
  set s := Real.sqrt δ; set A := Real.sqrt (LBar - ℓ); set B := Real.sqrt ℓ
  set C := Real.sqrt ((1 + δ) * ℓ - m); set M := Real.sqrt (LBar - m)
  have hv_pos : 0 < LBar - m + M * C := add_pos_of_pos_of_nonneg hLm (by positivity)
  obtain ⟨hs0, hs1⟩ : 0 < s ∧ s ≤ 1 := ⟨Real.sqrt_pos.mpr hδ.1, Real.sqrt_le_one.mpr hδ.2⟩
  obtain ⟨hA0, hB0, hC0', hM0⟩ : 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < M :=
    ⟨Real.sqrt_pos.mpr hLℓ, Real.sqrt_pos.mpr hℓ0, Real.sqrt_pos.mpr hC0, Real.sqrt_pos.mpr hLm⟩
  have hs_sq : s ^ 2 = δ := Real.sq_sqrt hδ.1.le
  have hA_sq : A ^ 2 = LBar - ℓ := Real.sq_sqrt hLℓ.le
  have hB_sq : B ^ 2 = ℓ := Real.sq_sqrt hℓ0.le
  have hC_sq : C ^ 2 = (1 + s ^ 2) * B ^ 2 - m := by
    dsimp [C]; rw [Real.sq_sqrt hC0.le, hs_sq, hB_sq]
  have hM_sq : M ^ 2 = A ^ 2 + B ^ 2 - m := by
    dsimp [M]; rw [Real.sq_sqrt hLm.le, hA_sq, hB_sq]; ring
  have hAM : A ≤ M := Real.sqrt_le_sqrt (by linarith)
  have hM_lt_AB : M < A + B := by
    have : M ^ 2 < (A + B) ^ 2 := by nlinarith
    nlinarith
  have hneg : phiExprDeriv LBar m δ ℓ < 0 := by
    rw [phiExprDeriv, div_neg_iff]; right; refine ⟨?_, sq_pos_of_pos hv_pos⟩
    have hpoly := phiExpr_deriv_poly_pos hs0 hs1 hA0 hB0 hC0' hAM (by rw [hC_sq]; linarith) hM_lt_AB
    have hsqAB : Real.sqrt ((LBar - ℓ) * ℓ) = A * B := Real.sqrt_mul hLℓ.le ℓ
    change (-1 + s * ((LBar - 2 * ℓ) / (2 * Real.sqrt ((LBar - ℓ) * ℓ)))) * (LBar - m + M * C) -
        (LBar - ℓ + s * Real.sqrt ((LBar - ℓ) * ℓ)) * (M * ((1 + δ) / (2 * C))) < 0
    rw [hsqAB, ← hs_sq]
    have hL_sub : LBar - 2 * ℓ = A ^ 2 - B ^ 2 := by linarith [hA_sq, hB_sq]
    have hLm_eq : LBar - m = M ^ 2 := (Real.sq_sqrt hLm.le).symm
    have hLℓ_eq : LBar - ℓ = A ^ 2 := hA_sq.symm
    rw [hL_sub, hLm_eq, hLℓ_eq]
    have hAB_ne : 2 * (A * B) ≠ 0 := by positivity
    have hC_ne : 2 * C ≠ 0 := by positivity
    have hnum_id : ((-1 + s * ((A ^ 2 - B ^ 2) / (2 * (A * B)))) * (M ^ 2 + M * C) -
          (A ^ 2 + s * (A * B)) * (M * ((1 + s ^ 2) / (2 * C)))) * (2 * A * B * C) =
        -M * ((1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
          (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C)) := by field_simp; ring
    have hrhs_neg : -M * ((1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
        (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C)) < 0 := by
      rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hM0 hpoly)
    have hmul_pos : 0 < 2 * A * B * C := by positivity
    exact neg_of_mul_neg_left (hnum_id.trans_lt hrhs_neg) hmul_pos.le
  refine ⟨?_, hneg⟩
  have hq_deriv : HasDerivAt (fun x ↦ (LBar - x) * x) (LBar - 2 * ℓ) ℓ := by
    convert ((hasDerivAt_id ℓ).const_sub LBar).mul (hasDerivAt_id ℓ) using 1
    · ext x; simp
    · simp; ring
  have hu : HasDerivAt (fun x ↦ LBar - x + Real.sqrt δ * Real.sqrt ((LBar - x) * x))
      (-1 + Real.sqrt δ * ((LBar - 2 * ℓ) / (2 * Real.sqrt ((LBar - ℓ) * ℓ)))) ℓ := by
    convert ((hasDerivAt_id ℓ).const_sub LBar).add
      ((hq_deriv.sqrt (mul_pos hLℓ hℓ0).ne').const_mul (Real.sqrt δ)) using 1
    ext x; simp
  have hv : HasDerivAt (fun x ↦ LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * x - m))
      (Real.sqrt (LBar - m) * ((1 + δ) / (2 * Real.sqrt ((1 + δ) * ℓ - m)))) ℓ := by
    have hc : HasDerivAt (fun x ↦ (1 + δ) * x - m) (1 + δ) ℓ := by
      convert (((hasDerivAt_id ℓ).const_mul (1 + δ)).sub_const m) using 1
      · ext x; simp
      · simp
    convert ((hc.sqrt hC0.ne').const_mul (Real.sqrt (LBar - m))).const_add (LBar - m) using 1
  exact hu.div hv hv_pos.ne'

/-- Strict decrease of `\ell \mapsto \phi((1 + \delta) \ell, \ell, m)`. -/
theorem strictAntiOn_phiRatio {LBar m δ : ℝ} (hδ : δ ∈ Ioc 0 1) (hm : 0 < m) :
    StrictAntiOn (fun ℓ ↦ phiRatio LBar ((1 + δ) * ℓ) ℓ m) (Icc m (LBar / (1 + δ))) := by
  have hδ1 : 0 < 1 + δ := by linarith [hδ.1]
  by_cases htriv : LBar / (1 + δ) ≤ m
  · intro a ha b hb hab
    exact absurd (ha.1.trans_lt (hab.trans_le (hb.2.trans htriv))) (lt_irrefl m)
  · push Not at htriv
    have hmL : m < LBar := by have := (lt_div_iff₀ hδ1).mp htriv; nlinarith [hδ.1]
    have heq : EqOn (phiExpr LBar m δ) (fun ℓ ↦ phiRatio LBar ((1 + δ) * ℓ) ℓ m)
        (Icc m (LBar / (1 + δ))) := fun ℓ hℓ ↦
      (phiRatio_eq_phiExpr hm hmL hδ.1.le hℓ.1 (by linarith [(le_div_iff₀ hδ1).mp hℓ.2])).symm
    refine StrictAntiOn.congr ?_ heq
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun ℓ hℓ ↦ (hasDerivAt_phiExpr_and_neg hm hδ
      hℓ.1 (by linarith [(le_div_iff₀ hδ1).mp hℓ.2])).1.continuousAt.continuousWithinAt)
      fun ℓ hℓ ↦ ?_
    rw [interior_Icc] at hℓ
    have hd := hasDerivAt_phiExpr_and_neg hm hδ hℓ.1.le (by linarith [(le_div_iff₀ hδ1).mp hℓ.2.le])
    rw [hd.1.deriv]; exact hd.2

theorem antitoneOn_phiRatio {LBar m δ : ℝ} (hδ : δ ∈ Ioc 0 1) (hm : 0 < m) :
    AntitoneOn (fun ℓ ↦ phiRatio LBar ((1 + δ) * ℓ) ℓ m) (Icc m (LBar / (1 + δ))) :=
  (strictAntiOn_phiRatio hδ hm).antitoneOn

theorem phiRatio_le_rPhi {LBar m δu δl ℓ : ℝ} (hδu : δu ∈ Ioc 0 1) (hδl : 0 ≤ δl) (hm : 0 < m)
    (hℓ : ℓ ∈ Icc ((1 + δl) * m) (LBar / (1 + δu))) :
    phiRatio LBar ((1 + δu) * ℓ) ℓ m ≤ rPhi δu δl (LBar / m) := by
  have hδu0 := hδu.1
  have hδu1 : 0 < 1 + δu := by linarith
  have ha_le_b := hℓ.1.trans hℓ.2
  have ha_mul : (1 + δu) * ((1 + δl) * m) ≤ LBar := by
    have := (le_div_iff₀ hδu1).mp ha_le_b; linarith
  have hmL : m < LBar := by
    have : 0 < (δu + δl + δu * δl) * m := by positivity
    linarith
  exact (antitoneOn_phiRatio hδu hm ⟨by nlinarith, ha_le_b⟩ ⟨by nlinarith [hℓ.1], hℓ.2⟩
    hℓ.1).trans_eq (phiRatio_one_add_mul_eq_rPhi hm hmL hδu.1.le hδl ha_mul)

theorem rPhi_mem_Ico {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) (hκ : 1 + δl ≤ κ) :
    rPhi δu δl κ ∈ Ico 0 1 := by
  rw [rPhi, mem_Ico]; have hκ1 : 0 < κ - 1 := by linarith
  have hκ_sub : 0 ≤ κ - (1 + δl) := by linarith
  have hden := add_pos_of_pos_of_nonneg hκ1 (Real.sqrt_nonneg ((κ - 1) * (δu + δl + δu * δl)))
  refine ⟨div_nonneg (by positivity) hden.le, (div_lt_one hden).mpr ?_⟩
  have hsq_lt : Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) <
      Real.sqrt ((κ - 1) * (δu + δl + δu * δl)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hle1 := mul_le_mul_of_nonneg_right (by linarith : κ - (1 + δl) ≤ κ - 1)
      (by positivity : 0 ≤ δu * (1 + δl))
    have hlt2 := mul_lt_mul_of_pos_left (by nlinarith : δu * (1 + δl) < δu + δl + δu * δl) hκ1
    nlinarith
  linarith

theorem rPhi_mem_Ioo {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) (hκ : 1 + δl < κ) :
    rPhi δu δl κ ∈ Ioo 0 1 := by
  refine ⟨?_, (rPhi_mem_Ico hδu hδl hκ.le).2⟩
  rw [rPhi]
  exact div_pos (add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    (add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- Exact rate identity `r_\phi(\delta_u, \delta_\ell, \kappa)^2 =
r_{\textup{NAG}}(\sigma_\phi \kappa)`. -/
theorem rPhi_sq_eq_accRate {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) (hκ : 1 + δl ≤ κ) :
    rPhi δu δl κ ^ 2 = accRate (sigmaPhi δu δl κ * κ) := by
  have hmem := rPhi_mem_Ico hδu hδl hκ
  have hκ0 : 0 < κ := by linarith
  have h1mr : 0 < 1 - rPhi δu δl κ ^ 2 := by nlinarith [hmem.1, hmem.2]
  rw [accRate_apply, show sigmaPhi δu δl κ * κ = (1 / (1 - rPhi δu δl κ ^ 2)) ^ 2 by
    rw [sigmaPhi]; field_simp, Real.sqrt_sq (by positivity)]
  field_simp; ring

theorem rPhi_sq_le_accRate {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) (hκ : 1 + δl ≤ κ) :
    rPhi δu δl κ ^ 2 ≤ accRate (sigmaPhi δu δl κ * κ) :=
  (rPhi_sq_eq_accRate hδu hδl hκ).le

/-- Uniform boundedness of `\kappa \mapsto \sigma_\phi(\delta_u, \delta_\ell, \kappa)` on
`[1 + \delta_\ell, \infty)`. -/
theorem exists_upperBound_sigmaPhi {δu δl : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) :
    ∃ M > 0, ∀ κ ≥ 1 + δl, sigmaPhi δu δl κ ≤ M := by
  set δs := δu + δl + δu * δl; set d := Real.sqrt δs - Real.sqrt (δu * (1 + δl))
  have hd : 0 < d := sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by dsimp [δs]; linarith))
  set c₀ := d / (Real.sqrt 2 * (1 + Real.sqrt δs)); set K := max 2 (1 + δl)
  have hc₀ : 0 < c₀ := div_pos hd (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))
  have hcont_rPhi : ContinuousOn (rPhi δu δl) (Icc (1 + δl) K) := by
    change ContinuousOn
      (fun κ ↦ (κ - (1 + δl) + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) /
        (κ - 1 + Real.sqrt ((κ - 1) * (δu + δl + δu * δl)))) (Icc (1 + δl) K)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun κ hκ ↦
      (add_pos_of_pos_of_nonneg (by linarith [hκ.1]) (Real.sqrt_nonneg _)).ne'
  have hcont_sig : ContinuousOn (sigmaPhi δu δl) (Icc (1 + δl) K) := by
    change ContinuousOn (fun κ ↦ 1 / ((1 - rPhi δu δl κ ^ 2) ^ 2 * κ)) (Icc (1 + δl) K)
    refine continuousOn_const.div
      ((continuousOn_const.sub (hcont_rPhi.pow 2)).pow 2 |>.mul continuousOn_id) fun κ hκ ↦ ?_
    have hmem := rPhi_mem_Ico hδu hδl hκ.1
    have : 0 < 1 - rPhi δu δl κ ^ 2 := by nlinarith [hmem.1, hmem.2]
    have : 0 < κ := by linarith [hκ.1]
    positivity
  obtain ⟨κ₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_right _ _)) hcont_sig
  refine ⟨max (sigmaPhi δu δl κ₀) (1 / c₀ ^ 2),
    (div_pos zero_lt_one (sq_pos_of_pos hc₀)).trans_le (le_max_right _ _), fun κ hκ ↦ ?_⟩
  rcases le_or_gt κ K with hle | hgt
  · exact (hmax ⟨hκ, hle⟩).trans (le_max_left _ _)
  · have hκ2 : 2 ≤ κ := (le_max_left 2 (1 + δl)).trans hgt.le
    have hκ0 : 0 < κ := by linarith
    have hδs0 : 0 < δs := by dsimp [δs]; positivity
    have hmem := rPhi_mem_Ico hδu hδl hκ
    have h1mr : 0 < 1 - rPhi δu δl κ ^ 2 := by nlinarith [hmem.1, hmem.2]
    have hden_pos : 0 < κ - 1 + Real.sqrt ((κ - 1) * δs) :=
      add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hden_le : κ - 1 + Real.sqrt ((κ - 1) * δs) ≤ (1 + Real.sqrt δs) * κ := by
      have h1 : Real.sqrt ((κ - 1) * δs) ≤ Real.sqrt δs * κ :=
        (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right ((by linarith : κ - 1 ≤ κ).trans
            (by nlinarith : κ ≤ κ ^ 2)) hδs0.le)).trans_eq
          (by rw [mul_comm, Real.sqrt_mul hδs0.le, Real.sqrt_sq hκ0.le])
      linarith
    have hnum_ge : d * Real.sqrt (κ - 1) ≤
        δl + Real.sqrt ((κ - 1) * δs) - Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) := by
      have h1 : Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) ≤
          Real.sqrt (κ - 1) * Real.sqrt (δu * (1 + δl)) := by
        rw [← Real.sqrt_mul (by linarith : 0 ≤ κ - 1), mul_assoc]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith : κ - (1 + δl) ≤ κ - 1)
          (by positivity))
      rw [Real.sqrt_mul (by linarith : 0 ≤ κ - 1) δs]; dsimp [d]; linarith
    have hscaled : c₀ ≤ (1 - rPhi δu δl κ) * Real.sqrt κ := by
      have h1m_eq : 1 - rPhi δu δl κ =
          (δl + Real.sqrt ((κ - 1) * δs) - Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) /
            (κ - 1 + Real.sqrt ((κ - 1) * δs)) := by
        rw [rPhi]; change 1 - _ / (κ - 1 + Real.sqrt ((κ - 1) * δs)) = _
        field_simp [hden_pos.ne']; ring
      rw [h1m_eq, div_mul_eq_mul_div]
      have hsq2 : Real.sqrt (κ / 2) * Real.sqrt κ = κ / Real.sqrt 2 := by
        rw [Real.sqrt_div hκ0.le, div_mul_eq_mul_div, ← sq, Real.sq_sqrt hκ0.le]
      have hhalf_le : κ / 2 ≤ κ - 1 := by linarith
      have hnum_prod : d / Real.sqrt 2 * κ ≤
          (δl + Real.sqrt ((κ - 1) * δs) - Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) *
            Real.sqrt κ := by
        rw [show d / Real.sqrt 2 * κ = d * (Real.sqrt (κ / 2) * Real.sqrt κ) by rw [hsq2]; ring,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhalf_le) hd.le).trans hnum_ge)
          (Real.sqrt_nonneg _)
      have hnum_nn : 0 ≤ (δl + Real.sqrt ((κ - 1) * δs) -
          Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) * Real.sqrt κ :=
        le_trans (by positivity) hnum_prod
      have hc₀_eq : c₀ = (d / Real.sqrt 2 * κ) / ((1 + Real.sqrt δs) * κ) := by
        dsimp [c₀]; field_simp
      rw [hc₀_eq]
      exact div_le_div₀ hnum_nn hnum_prod hden_pos hden_le
    have hden_lb : c₀ ^ 2 ≤ (1 - rPhi δu δl κ ^ 2) ^ 2 * κ := by
      have hsqκ : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ0.le
      rw [show (1 - rPhi δu δl κ ^ 2) ^ 2 * κ =
          (1 + rPhi δu δl κ) ^ 2 * ((1 - rPhi δu δl κ) * Real.sqrt κ) ^ 2 by nlinarith [hsqκ]]
      have : 1 ≤ (1 + rPhi δu δl κ) ^ 2 := by nlinarith [hmem.1]
      have := pow_le_pow_left₀ hc₀.le hscaled 2; nlinarith [sq_pos_of_pos hc₀]
    rw [sigmaPhi]
    exact ((div_le_div_iff_of_pos_left zero_lt_one (by positivity) (sq_pos_of_pos hc₀)).mpr
      hden_lb).trans (le_max_right _ _)

theorem bddAbove_sigmaPhi {δu δl : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) :
    BddAbove (sigmaPhi δu δl '' Ici (1 + δl)) := by
  obtain ⟨M, _, hM⟩ := exists_upperBound_sigmaPhi hδu hδl
  exact ⟨M, by rintro _ ⟨κ, hκ, rfl⟩; exact hM κ hκ⟩

/-- Exponential rate improvement `\phi((1 + \delta_u) \ell, \ell, m)^2 \le
r_{\textup{NAG}}(\sigma_\phi \kappa)^{1 + \alpha_\phi (\ell - (1 + \delta_\ell) m)}`. -/
theorem exists_alphaPhi_phiRatio_sq_le_rpow {LBar m δu δl : ℝ} (hδu : δu ∈ Ioc 0 1)
    (hδl : δl ∈ Ioc 0 1) (hm : 0 < m) :
    ∃ αPhi > 0, ∀ ℓ ∈ Icc ((1 + δl) * m) (LBar / (1 + δu)),
      phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 ≤
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ^
          (1 + αPhi * (ℓ - (1 + δl) * m)) := by
  have hδu0 := hδu.1; have hδl0 := hδl.1
  set a := (1 + δl) * m; set b := LBar / (1 + δu); set κ := LBar / m
  have hδu1 : 0 < 1 + δu := by linarith
  have hm_le_a : m ≤ a := by dsimp [a]; nlinarith
  have ha0 : 0 < a := hm.trans_le hm_le_a
  by_cases hab : b ≤ a
  · refine ⟨1, zero_lt_one, fun ℓ hℓ ↦ ?_⟩
    have hℓEq : ℓ = a := le_antisymm (hℓ.2.trans hab) hℓ.1
    subst hℓEq; rw [sub_self, mul_zero, add_zero, Real.rpow_one]
    have haL : (1 + δu) * a ≤ LBar := by linarith [(le_div_iff₀ hδu1).mp hℓ.2]
    have hκ_ge : 1 + δl ≤ κ := by
      dsimp [κ]; rw [le_div_iff₀ hm]; dsimp [a] at haL; nlinarith
    exact (pow_le_pow_left₀ (phiRatio_mem_Icc _ _ _ _).1 (phiRatio_le_rPhi hδu hδl0.le hm hℓ)
      2).trans (rPhi_sq_le_accRate hδu0 hδl0 hκ_ge)
  · push Not at hab
    have haL : (1 + δu) * a < LBar := by linarith [(lt_div_iff₀ hδu1).mp hab]
    have hmL : m < LBar := by dsimp [a] at haL; nlinarith
    have hκ_gt : 1 + δl < κ := by
      dsimp [κ]; rw [lt_div_iff₀ hm]; dsimp [a] at haL; nlinarith
    set r₀ := accRate (sigmaPhi δu δl κ * κ)
    have hr₀_eq : r₀ = rPhi δu δl κ ^ 2 := (rPhi_sq_eq_accRate hδu0 hδl0 hκ_gt.le).symm
    have hrPhi_ioo := rPhi_mem_Ioo hδu0 hδl0 hκ_gt
    have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact sq_pos_of_pos hrPhi_ioo.1
    have hlog_r₀_neg : Real.log r₀ < 0 :=
      Real.log_neg hr₀_pos (by rw [hr₀_eq]; nlinarith [hrPhi_ioo.1, hrPhi_ioo.2])
    set g : ℝ → ℝ := fun ℓ ↦ Real.log (phiExpr LBar m δu ℓ)
    set g' : ℝ → ℝ := fun ℓ ↦ phiExprDeriv LBar m δu ℓ / phiExpr LBar m δu ℓ
    have hphi_pos : ∀ ℓ ∈ Icc a b, 0 < phiExpr LBar m δu ℓ := fun ℓ hℓ ↦ by
      have hmul : (1 + δu) * ℓ ≤ LBar := by linarith [(le_div_iff₀ hδu1).mp hℓ.2]
      have hℓ0 : 0 < ℓ := ha0.trans_le hℓ.1
      rw [phiExpr]; exact div_pos (add_pos_of_pos_of_nonneg (by nlinarith) (by positivity))
        (add_pos_of_pos_of_nonneg (sub_pos.mpr hmL) (by positivity))
    have hderiv_g : ∀ ℓ ∈ Icc a b, HasDerivAt g (g' ℓ) ℓ ∧ g' ℓ < 0 := fun ℓ hℓ ↦ by
      have hm_le : m ≤ ℓ := hm_le_a.trans hℓ.1
      have hmul : (1 + δu) * ℓ ≤ LBar := by linarith [(le_div_iff₀ hδu1).mp hℓ.2]
      have hd := hasDerivAt_phiExpr_and_neg hm hδu hm_le hmul
      exact ⟨hd.1.log (hphi_pos ℓ hℓ).ne', div_neg_of_neg_of_pos hd.2 (hphi_pos ℓ hℓ)⟩
    have hcont_g : ContinuousOn g (Icc a b) :=
      fun ℓ hℓ ↦ (hderiv_g ℓ hℓ).1.continuousAt.continuousWithinAt
    have hcont_phi : ContinuousOn (phiExpr LBar m δu) (Icc a b) :=
      (Real.continuous_exp.comp_continuousOn hcont_g).congr fun ℓ hℓ ↦
        (Real.exp_log (hphi_pos ℓ hℓ)).symm
    have hcont_g' : ContinuousOn g' (Icc a b) := by
      have hq_ne : ∀ ℓ ∈ Icc a b, 2 * Real.sqrt ((LBar - ℓ) * ℓ) ≠ 0 := fun ℓ hℓ ↦ by
        have hℓ0 : 0 < ℓ := ha0.trans_le hℓ.1
        have hmul : (1 + δu) * ℓ ≤ LBar := by linarith [(le_div_iff₀ hδu1).mp hℓ.2]
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos (by nlinarith) hℓ0)).ne'
      have hc_ne : ∀ ℓ ∈ Icc a b, 2 * Real.sqrt ((1 + δu) * ℓ - m) ≠ 0 := fun ℓ hℓ ↦ by
        have hℓ_ge : a ≤ ℓ := hℓ.1
        have hpos : 0 < (1 + δu) * ℓ - m := by dsimp [a] at hℓ_ge; nlinarith
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
      have hv_ne : ∀ ℓ ∈ Icc a b,
          (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δu) * ℓ - m)) ^ 2 ≠ 0 := fun _ _ ↦
        (sq_pos_of_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hmL) (by positivity))).ne'
      dsimp [g', phiExprDeriv]
      refine ContinuousOn.div (ContinuousOn.div
        (((continuousOn_const.add (continuousOn_const.mul
          (ContinuousOn.div (by fun_prop) (by fun_prop) hq_ne))).mul (by fun_prop)).sub
          ((by fun_prop : ContinuousOn
            (fun ℓ ↦ LBar - ℓ + Real.sqrt δu * Real.sqrt ((LBar - ℓ) * ℓ)) (Icc a b)).mul
            (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hc_ne))))
        (by fun_prop) hv_ne)
        hcont_phi (fun ℓ hℓ ↦ (hphi_pos ℓ hℓ).ne')
    obtain ⟨ℓ₀, hℓ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont_g'
    set cMax := g' ℓ₀; set αPhi := 2 * cMax / Real.log r₀
    refine ⟨αPhi, div_pos_of_neg_of_neg (by linarith [(hderiv_g ℓ₀ hℓ₀).2]) hlog_r₀_neg,
      fun ℓ hℓ ↦ ?_⟩
    have hm_le_ℓ : m ≤ ℓ := hm_le_a.trans hℓ.1
    have hmul_le : (1 + δu) * ℓ ≤ LBar := by linarith [(le_div_iff₀ hδu1).mp hℓ.2]
    have hmvt : g ℓ - g a ≤ cMax * (ℓ - a) := by
      refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
        (fun x hx ↦ (hderiv_g x hx).1.continuousAt.continuousWithinAt)
        (by rw [interior_Icc]; exact fun x hx ↦
          (hderiv_g x ⟨hx.1.le, hx.2.le⟩).1.differentiableAt.differentiableWithinAt)
        ?_ a ⟨le_rfl, hab.le⟩ ℓ hℓ hℓ.1
      rw [interior_Icc]; intro x hx
      rw [(hderiv_g x ⟨hx.1.le, hx.2.le⟩).1.deriv]; exact hmax ⟨hx.1.le, hx.2.le⟩
    have hga : 2 * g a = Real.log r₀ := by
      dsimp [g]
      rw [← phiRatio_eq_phiExpr hm hmL hδu0.le hm_le_a haL.le,
        phiRatio_one_add_mul_eq_rPhi hm hmL hδu0.le hδl0.le haL.le, hr₀_eq, Real.log_pow]; ring
    have hgℓ : 2 * g ℓ = Real.log (phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2) := by
      dsimp [g]; rw [phiRatio_eq_phiExpr hm hmL hδu0.le hm_le_ℓ hmul_le, Real.log_pow]; ring
    have hrhs_log : Real.log r₀ + 2 * cMax * (ℓ - a) = Real.log r₀ * (1 + αPhi * (ℓ - a)) := by
      dsimp [αPhi]; have : Real.log r₀ ≠ 0 := hlog_r₀_neg.ne; field_simp
    have hphi_ℓ_pos : 0 < phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 := by
      rw [phiRatio_eq_phiExpr hm hmL hδu0.le hm_le_ℓ hmul_le]
      exact sq_pos_of_pos (hphi_pos ℓ hℓ)
    rw [← Real.exp_log hphi_ℓ_pos, Real.rpow_def_of_pos hr₀_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### Discrete Lyapunov Matrix Construction -/

/-- Squared Euclidean norm `v_0^2 + v_1^2` on `Fin 2 → ℝ`. -/
def vecNormSq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

theorem vecNormSq_nonneg (v : Fin 2 → ℝ) : 0 ≤ vecNormSq v := by rw [vecNormSq]; positivity
@[simp] theorem vecNormSq_zero : vecNormSq 0 = 0 := by simp [vecNormSq]

theorem vecNormSq_pos_iff {v : Fin 2 → ℝ} : 0 < vecNormSq v ↔ v ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hne ↦ ?_⟩
  by_contra hle; push Not at hle
  have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm hle (vecNormSq_nonneg v)
  obtain ⟨hv0, hv1⟩ : v 0 = 0 ∧ v 1 = 0 := ⟨by nlinarith, by nlinarith⟩
  apply hne; ext i; fin_cases i <;> simp [hv0, hv1]

/-- Uniform operator-norm bound `‖G_i(s) v‖_2^2 ≤ 9 ‖v‖_2^2` (`\eqref{la:ineq:Gi-norm}`). -/
theorem vecNormSq_companionMat_mulVec_le {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Icc 0 LBar) (v : Fin 2 → ℝ) :
    vecNormSq (companionMat LBar s ℓ *ᵥ v) ≤ 9 * vecNormSq v := by
  rw [vecNormSq, vecNormSq, companionMat_mulVec_zero, companionMat_mulVec_one]
  set d := nagFreeMomentum LBar s * (1 - ℓ / LBar)
  set t := (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar)
  have hβ0 := nagFreeMomentum_nonneg hs.2; have hβ1 := (nagFreeMomentum_lt_one LBar hs.1).le
  have hq0 : 0 ≤ 1 - ℓ / LBar := sub_nonneg.mpr ((div_le_one hL).mpr hℓ.2)
  have hq1 : 1 - ℓ / LBar ≤ 1 := by linarith [div_nonneg hℓ.1 hL.le]
  have hd1 : d ≤ 1 := by dsimp [d]; nlinarith
  have ht2 : t ≤ 2 := by dsimp [t]; nlinarith
  have hcs : (-d * v 0 + t * v 1) ^ 2 ≤ (d ^ 2 + t ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (t * v 0 + d * v 1)]
  have hdt : d ^ 2 + t ^ 2 ≤ 5 := by
    nlinarith [mul_nonneg hβ0 hq0, mul_nonneg (by linarith : 0 ≤ 1 + nagFreeMomentum LBar s) hq0]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Quadratic form `v^\top P v` associated with a `2 × 2` real matrix `P`. -/
def quadForm (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, v i * P i j * v j

/-- Perturbed quadratic-form inequality (`\eqref{la:ineq:Lyap-aux-perturbed}`). -/
theorem quadForm_add_le {P : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (hSym : Pᵀ = P)
    (hpsd : ∀ z : Fin 2 → ℝ, 0 ≤ quadForm P z)
    (hub : ∀ z : Fin 2 → ℝ, quadForm P z ≤ B * vecNormSq z) (u w : Fin 2 → ℝ) :
    quadForm P (u + w) ≤
      quadForm P u + B * (2 * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq w) + vecNormSq w) := by
  have hP01 : P 1 0 = P 0 1 := by
    have := congr_fun (congr_fun hSym 0) 1; simpa [Matrix.transpose_apply] using this
  set bil := u 0 * P 0 0 * w 0 + u 0 * P 0 1 * w 1 + u 1 * P 1 0 * w 0 + u 1 * P 1 1 * w 1
  have hexp : quadForm P (u + w) = quadForm P u + 2 * bil + quadForm P w := by
    simp only [quadForm, Fin.sum_univ_two, Pi.add_apply]; dsimp [bil]; rw [hP01]; ring
  set nu := Real.sqrt (vecNormSq u); set nw := Real.sqrt (vecNormSq w)
  have hzero : ∀ z : Fin 2 → ℝ, Real.sqrt (vecNormSq z) = 0 → z 0 = 0 ∧ z 1 = 0 := by
    intro z hz
    have hsq : vecNormSq z = 0 := by
      have := congr_arg (· ^ 2) hz; simpa [Real.sq_sqrt (vecNormSq_nonneg z)] using this
    rw [vecNormSq] at hsq; exact ⟨by nlinarith, by nlinarith⟩
  have hbil_le : 2 * bil ≤ 2 * B * nu * nw := by
    by_cases h0 : nu = 0 ∨ nw = 0
    · rcases h0 with hnu0 | hnw0
      · obtain ⟨h1, h2⟩ := hzero u hnu0; simp [bil, hnu0, h1, h2]
      · obtain ⟨h1, h2⟩ := hzero w hnw0; simp [bil, hnw0, h1, h2]
    · push Not at h0
      have hnu_pos : 0 < nu := lt_of_le_of_ne (Real.sqrt_nonneg _) h0.1.symm
      have hnw_pos : 0 < nw := lt_of_le_of_ne (Real.sqrt_nonneg _) h0.2.symm
      have hdiff_psd := hpsd (fun i ↦ nw * u i - nu * w i)
      have hdiff_eq : quadForm P (fun i ↦ nw * u i - nu * w i) =
          nw ^ 2 * quadForm P u - 2 * nu * nw * bil + nu ^ 2 * quadForm P w := by
        simp only [quadForm, Fin.sum_univ_two]; dsimp [bil]; rw [hP01]; ring
      have hdiff_nn : 0 ≤ nw ^ 2 * quadForm P u - 2 * nu * nw * bil + nu ^ 2 * quadForm P w :=
        hdiff_eq ▸ hdiff_psd
      have hqu : nw ^ 2 * quadForm P u ≤ nw ^ 2 * (B * nu ^ 2) :=
        mul_le_mul_of_nonneg_left ((hub u).trans_eq (by rw [Real.sq_sqrt (vecNormSq_nonneg u)]))
          (sq_nonneg nw)
      have hqw : nu ^ 2 * quadForm P w ≤ nu ^ 2 * (B * nw ^ 2) :=
        mul_le_mul_of_nonneg_left ((hub w).trans_eq (by rw [Real.sq_sqrt (vecNormSq_nonneg w)]))
          (sq_nonneg nu)
      have hprod_le : 2 * nu * nw * bil ≤ 2 * B * nu ^ 2 * nw ^ 2 := by linarith
      have hnunw_ne := (mul_pos hnu_pos hnw_pos).ne'
      rw [show 2 * bil = 2 * nu * nw * bil / (nu * nw) by field_simp,
        show 2 * B * nu * nw = 2 * B * nu ^ 2 * nw ^ 2 / (nu * nw) by field_simp]
      exact div_le_div_of_nonneg_right hprod_le (mul_pos hnu_pos hnw_pos).le
  linarith [hub w]

/-- Infinite-series discrete Lyapunov matrix
`P = \sum_{k \ge 0} ((1+\delta) r)^{-2k} (G^k)^\top G^k`. -/
def lyapMatrix (LBar s ℓ r δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦
    ∑' k : ℕ, (((1 + δ) * r) ^ 2)⁻¹ ^ k *
      ∑ idx : Fin 2, (companionMat LBar s ℓ ^ k) idx p * (companionMat LBar s ℓ ^ k) idx q

theorem lyapMatrix_transpose (LBar s ℓ r δ : ℝ) :
    (lyapMatrix LBar s ℓ r δ)ᵀ = lyapMatrix LBar s ℓ r δ := by
  ext p q; simp only [lyapMatrix, Matrix.transpose_apply, Matrix.of_apply]
  congr 1; ext k; congr 1; congr 1; ext idx; ring

/-- Operator-norm upper bound constant for `lyapMatrix`. -/
def lyapNormBound (M₂ r δ : ℝ) : ℝ :=
  (1 + (1 + δ)⁻¹ ^ 2) / (1 - (1 + δ)⁻¹ ^ 2) +
    2 * M₂ ^ 2 / ((1 + δ) ^ 2 * r ^ 2) *
      ((1 + (1 + δ)⁻¹ ^ 2) / (1 - (1 + δ)⁻¹ ^ 2) ^ 3)

theorem lyapNormBound_le_of_half_le (M₂ : ℝ) {r δ : ℝ} (hr : 1 / 2 ≤ r) (hδ : 0 < δ) :
    lyapNormBound M₂ r δ ≤
      2 / (1 - (1 + δ)⁻¹ ^ 2) + 16 * M₂ ^ 2 / (1 - (1 + δ)⁻¹ ^ 2) ^ 3 := by
  rw [lyapNormBound]; have h1δ : 1 < 1 + δ := by linarith
  have hinv_lt := inv_lt_one_of_one_lt₀ h1δ
  have hinv_nn : 0 ≤ (1 + δ)⁻¹ := by positivity
  have hα_lt : (1 + δ)⁻¹ ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - (1 + δ)⁻¹ ^ 2 := by linarith
  have h1 := div_le_div_of_nonneg_right (by linarith : 1 + (1 + δ)⁻¹ ^ 2 ≤ 2) hden_pos.le
  have hν_ge : 1 / 4 ≤ (1 + δ) ^ 2 * r ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
    have : 1 ≤ (1 + δ) ^ 2 := by nlinarith
    nlinarith
  have h2a : 2 * M₂ ^ 2 / ((1 + δ) ^ 2 * r ^ 2) ≤ 8 * M₂ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg M₂]
  have hmul := mul_le_mul h2a (div_le_div_of_nonneg_right (by linarith : 1 + (1 + δ)⁻¹ ^ 2 ≤ 2)
    (by positivity : 0 ≤ (1 - (1 + δ)⁻¹ ^ 2) ^ 3)) (by positivity) (by positivity)
  rw [show 8 * M₂ ^ 2 * (2 / (1 - (1 + δ)⁻¹ ^ 2) ^ 3) =
    16 * M₂ ^ 2 / (1 - (1 + δ)⁻¹ ^ 2) ^ 3 by ring] at hmul
  linarith

private def cVecNormSq (z : Fin 2 → ℂ) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2

private def schurUnitary (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℝ := 1 / Real.sqrt (1 + ‖ζ‖ ^ 2)
  Matrix.of ![![(c : ℂ), (-(c : ℂ)) * star ζ], ![(c : ℂ) * ζ, (c : ℂ)]]

private lemma schurScaleSq (ζ : ℂ) :
    ((1 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) ^ 2 * (1 + star ζ * ζ) = 1 := by
  have hc_real : (1 / Real.sqrt (1 + ‖ζ‖ ^ 2)) ^ 2 * (1 + ‖ζ‖ ^ 2) = 1 := by
    have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
    field_simp; rw [Real.sq_sqrt hpos.le]
  have hstar_eq : star ζ * ζ = ↑(‖ζ‖ ^ 2) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hstar_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, hc_real, Complex.ofReal_one]

private lemma schurUnitary_mul_conjTranspose (ζ : ℂ) :
    (schurUnitary ζ)ᴴ * schurUnitary ζ = 1 ∧ schurUnitary ζ * (schurUnitary ζ)ᴴ = 1 := by
  have hc := schurScaleSq ζ; rw [one_div, Complex.ofReal_inv, Complex.star_def] at hc
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [schurUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, ite_true, Fin.zero_eta, Fin.mk_one, Fin.isValue, Complex.star_def,
        one_div, Complex.ofReal_inv, map_mul, map_neg, map_inv₀, Complex.conj_ofReal,
        Complex.conj_conj]
    · calc
        _ = (↑(Real.sqrt (1 + ‖ζ‖ ^ 2)))⁻¹ ^ 2 * (1 + (starRingEnd ℂ) ζ * ζ) := by ring
        _ = 1 := hc
    · simp only [h01, ite_false]; ring
    · simp only [h10, ite_false]; ring
    · calc
        _ = (↑(Real.sqrt (1 + ‖ζ‖ ^ 2)))⁻¹ ^ 2 * (1 + (starRingEnd ℂ) ζ * ζ) := by ring
        _ = 1 := hc

private lemma cVecNormSq_schurUnitary_mulVec (ζ : ℂ) (w : Fin 2 → ℂ) :
    cVecNormSq (schurUnitary ζ *ᵥ w) = cVecNormSq w ∧
      cVecNormSq ((schurUnitary ζ)ᴴ *ᵥ w) = cVecNormSq w := by
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hc := schurScaleSq ζ
  constructor
  · simp only [cVecNormSq, hnorm_re, ← Complex.add_re]
    congr 1
    simp only [schurUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc
      _ = (((1 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) ^ 2 * (1 + star ζ * ζ)) *
            (star (w 0) * w 0 + star (w 1) * w 1) := by
        simp only [Complex.star_def, one_div, Complex.ofReal_inv, map_add, map_mul, map_neg,
          map_inv₀, Complex.conj_ofReal, Complex.conj_conj]; ring
      _ = star (w 0) * w 0 + star (w 1) * w 1 := by rw [hc, one_mul]
  · simp only [cVecNormSq, hnorm_re, ← Complex.add_re]
    congr 1
    simp only [schurUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      _ = (((1 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) ^ 2 * (1 + star ζ * ζ)) *
            (star (w 0) * w 0 + star (w 1) * w 1) := by
        simp only [Complex.star_def, one_div, Complex.ofReal_inv, map_add, map_mul, map_neg,
          map_inv₀, Complex.conj_ofReal, Complex.conj_conj]; ring
      _ = star (w 0) * w 0 + star (w 1) * w 1 := by rw [hc, one_mul]

private lemma schur_upper_bound_entry {LBar s ℓ : ℝ} (hL : 0 < LBar) (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Icc 0 LBar) :
    let ζ := nagEigPlus LBar s ℓ
    let ξ := nagEigMinus LBar s ℓ
    let GC : Matrix (Fin 2) (Fin 2) ℂ := (companionMat LBar s ℓ).map Complex.ofReal
    let T := (schurUnitary ζ)ᴴ * GC * schurUnitary ζ
    T 0 0 = ζ ∧ T 1 0 = 0 ∧ T 1 1 = ξ ∧ ‖T 0 1‖ ≤ 3 := by
  set G := companionMat LBar s ℓ; set GC : Matrix (Fin 2) (Fin 2) ℂ := G.map Complex.ofReal
  set ζ := nagEigPlus LBar s ℓ; set ξ := nagEigMinus LBar s ℓ
  set U := schurUnitary ζ; set T := Uᴴ * GC * U; set c : ℝ := 1 / Real.sqrt (1 + ‖ζ‖ ^ 2)
  have hc_sq_c : (c : ℂ) ^ 2 * (1 + star ζ * ζ) = 1 := schurScaleSq ζ
  have hvieta_sum := nagEigPlus_add_nagEigMinus LBar s ℓ
  have hvieta_prod := nagEigPlus_mul_nagEigMinus LBar s ℓ
  rw [trace_companionMat] at hvieta_sum; rw [det_companionMat] at hvieta_prod
  have hGC10 : GC 1 0 = -(ζ * ξ) := by
    change (((companionMat LBar s ℓ 1 0 : ℝ) : ℂ)) = -(ζ * ξ)
    rw [companionMat_one_zero]
    rw [show ((-nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ) =
      -(((nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ)) by push_cast; ring, ← hvieta_prod]
  have hGC11 : GC 1 1 = ζ + ξ := by
    change (((companionMat LBar s ℓ 1 1 : ℝ) : ℂ)) = ζ + ξ
    rw [companionMat_one_one, ← hvieta_sum]
  have hGC00 : GC 0 0 = 0 := by simp [GC, G]
  have hGC01 : GC 0 1 = 1 := by simp [GC, G]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [schurUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hGC00, hGC01, hGC10, hGC11]
    calc
      _ = ((c : ℂ) ^ 2 * (1 + star ζ * ζ)) * ζ := by
        dsimp only [c]
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]; ring
      _ = ζ := by rw [hc_sq_c, one_mul]
  · simp only [schurUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hGC00, hGC01, hGC10, hGC11, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_conj]; ring
  · simp only [schurUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hGC00, hGC01, hGC10, hGC11]
    calc
      _ = ((c : ℂ) ^ 2 * (1 + star ζ * ζ)) * ξ := by
        dsimp only [c]
        simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
          Complex.conj_conj]; ring
      _ = ξ := by rw [hc_sq_c, one_mul]
  · have hb_eq : T 0 1 = (c ^ 2 : ℝ) * (1 + star ζ * ((ζ * ξ) * star ζ + (ζ + ξ))) := by
      simp only [T, U, schurUnitary, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hGC00, hGC01, hGC10, hGC11]
      dsimp only [c]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal,
        Complex.ofReal_pow]; ring
    have hc2_eq : c ^ 2 = 1 / (1 + ‖ζ‖ ^ 2) := by
      dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hc2_nn := sq_nonneg c
    have hc2_le1 : c ^ 2 ≤ 1 := by
      rw [hc2_eq]; exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖ζ‖]) (by positivity)
    have hc2_z2 : c ^ 2 * ‖ζ‖ ^ 2 ≤ 1 := by
      rw [hc2_eq, one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr (by linarith)
    have hc2_z1 : c ^ 2 * ‖ζ‖ ≤ 1 / 2 := by
      rw [hc2_eq, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (1 - ‖ζ‖)]
    have hβ0 := nagFreeMomentum_nonneg hs.2; have hβ1 := (nagFreeMomentum_lt_one LBar hs.1).le
    have hq0 : 0 ≤ 1 - ℓ / LBar := sub_nonneg.mpr ((div_le_one hL).mpr hℓ.2)
    have hq1 : 1 - ℓ / LBar ≤ 1 := by linarith [div_nonneg hℓ.1 hL.le]
    have hd_le : ‖ζ * ξ‖ ≤ 1 := by
      rw [hvieta_prod, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hβ0 hq0)]; nlinarith
    have ht_le : ‖ζ + ξ‖ ≤ 2 := by
      rw [hvieta_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
    dsimp only [T] at hb_eq ⊢
    rw [hb_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2_nn]
    have htri1 : ‖1 + star ζ * ((ζ * ξ) * star ζ + (ζ + ξ))‖ ≤
        1 + ‖ζ‖ * (‖ζ * ξ‖ * ‖ζ‖ + ‖ζ + ξ‖) := by
      calc
        ‖1 + star ζ * ((ζ * ξ) * star ζ + (ζ + ξ))‖ ≤
            ‖(1 : ℂ)‖ + ‖star ζ * ((ζ * ξ) * star ζ + (ζ + ξ))‖ := norm_add_le _ _
        _ ≤ 1 + ‖ζ‖ * (‖(ζ * ξ) * star ζ‖ + ‖ζ + ξ‖) := by
            rw [norm_one, norm_mul, norm_star]; gcongr; exact norm_add_le _ _
        _ = 1 + ‖ζ‖ * (‖ζ * ξ‖ * ‖ζ‖ + ‖ζ + ξ‖) := by rw [norm_mul, norm_star]
    have hmul_tri := mul_le_mul_of_nonneg_left htri1 hc2_nn
    have h1 : c ^ 2 * (1 + ‖ζ‖ * (‖ζ * ξ‖ * ‖ζ‖ + ‖ζ + ξ‖)) ≤
        c ^ 2 + c ^ 2 * ‖ζ‖ ^ 2 + 2 * (c ^ 2 * ‖ζ‖) := by
      have := mul_le_mul_of_nonneg_left
        (show ‖ζ * ξ‖ * ‖ζ‖ + ‖ζ + ξ‖ ≤ ‖ζ‖ + 2 by nlinarith [norm_nonneg ζ])
        (by positivity : 0 ≤ c ^ 2 * ‖ζ‖); linarith
    linarith

private lemma vecNormSq_companionMat_pow_succ_le {LBar s ℓ : ℝ} (hL : 0 < LBar)
    (hs : s ∈ Ioc 0 LBar) (hℓ : ℓ ∈ Icc 0 LBar) (k : ℕ) (v : Fin 2 → ℝ) :
    vecNormSq ((companionMat LBar s ℓ ^ (k + 1)) *ᵥ v) ≤
      (nagSpectralRadius LBar s ℓ ^ (k + 1) +
        (k + 1 : ℝ) * 3 * nagSpectralRadius LBar s ℓ ^ k) ^ 2 * vecNormSq v := by
  set G := companionMat LBar s ℓ; set GC : Matrix (Fin 2) (Fin 2) ℂ := G.map Complex.ofReal
  set ζ := nagEigPlus LBar s ℓ; set ξ := nagEigMinus LBar s ℓ; set ρ := nagSpectralRadius LBar s ℓ
  set U := schurUnitary ζ; set T := Uᴴ * GC * U; have hU := schurUnitary_mul_conjTranspose ζ
  obtain ⟨hT00, hT10, hT11, hb_le⟩ := schur_upper_bound_entry hL hs hℓ
  obtain ⟨hT00', hT10', hT11'⟩ : T 0 0 = ζ ∧ T 1 0 = 0 ∧ T 1 1 = ξ := ⟨hT00, hT10, hT11⟩
  have hT_pow_diag : ∀ m : ℕ, (T ^ m) 0 0 = ζ ^ m ∧ (T ^ m) 1 0 = 0 ∧ (T ^ m) 1 1 = ξ ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]; refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, hT00', hT10', pow_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ih.2.1, hT10']
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ih.2.1, ih.2.2, hT11', pow_succ]
  have hζ_le := norm_nagEigPlus_le_nagSpectralRadius LBar s ℓ
  have hξ_le := norm_nagEigMinus_le_nagSpectralRadius LBar s ℓ
  have hρ_nn := nagSpectralRadius_nonneg LBar s ℓ
  have hT_pow_off : ∀ m : ℕ, ‖(T ^ (m + 1)) 0 1‖ ≤ (m + 1 : ℝ) * 3 * ρ ^ m := by
    intro m; induction m with
    | zero => simpa using hb_le
    | succ m ih =>
      rw [pow_succ T (m + 1), Matrix.mul_apply, Fin.sum_univ_two, (hT_pow_diag (m + 1)).1, hT11']
      calc
        ‖ζ ^ (m + 1) * T 0 1 + (T ^ (m + 1)) 0 1 * ξ‖ ≤
            ‖ζ‖ ^ (m + 1) * ‖T 0 1‖ + ‖(T ^ (m + 1)) 0 1‖ * ‖ξ‖ := by
          simpa [norm_mul, norm_pow] using norm_add_le (ζ ^ (m + 1) * T 0 1) ((T ^ (m + 1)) 0 1 * ξ)
        _ ≤ ρ ^ (m + 1) * 3 + ((m + 1 : ℝ) * 3 * ρ ^ m) * ρ :=
            add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ_le _) hb_le
              (norm_nonneg _) (by positivity))
              (mul_le_mul ih hξ_le (norm_nonneg _) (by positivity))
        _ = ((m + 1 : ℕ) + 1 : ℝ) * 3 * ρ ^ (m + 1) := by push_cast; rw [pow_succ ρ m]; ring
  have hGC_conj : ∀ m : ℕ, GC ^ m = U * T ^ m * Uᴴ := by
    have hGC1 : GC = U * T * Uᴴ := by
      calc GC = (U * Uᴴ) * GC * (U * Uᴴ) := by rw [hU.2, one_mul, mul_one]
        _ = U * T * Uᴴ := by simp [T, Matrix.mul_assoc]
    intro m; induction m with
    | zero => simpa using hU.2.symm
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, hGC1]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ, hU.1, one_mul]
  set vC : Fin 2 → ℂ := fun i ↦ (v i : ℂ)
  have hvec_eq : vecNormSq ((G ^ (k + 1)) *ᵥ v) = cVecNormSq ((GC ^ (k + 1)) *ᵥ vC) := by
    have hmap_pow : ((G ^ (k + 1)).map Complex.ofReal) = GC ^ (k + 1) :=
      RingHom.map_pow Complex.ofRealHom.mapMatrix G (k + 1)
    have hmul_c : ∀ i : Fin 2, (((G ^ (k + 1)) *ᵥ v) i : ℂ) = ((GC ^ (k + 1)) *ᵥ vC) i := fun i ↦ by
      rw [← hmap_pow]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vC]
    simp only [cVecNormSq, ← hmul_c, Complex.norm_real, Real.norm_eq_abs, sq_abs, vecNormSq]
  rw [hvec_eq, hGC_conj (k + 1), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, (cVecNormSq_schurUnitary_mulVec ζ _).1]
  set w := Uᴴ *ᵥ vC; set u := (T ^ (k + 1)) *ᵥ w
  have hw_norm : cVecNormSq w = vecNormSq v := by
    rw [(cVecNormSq_schurUnitary_mulVec ζ vC).2]; simp [cVecNormSq, vC, vecNormSq]
  set p := ρ ^ (k + 1); set qk := (k + 1 : ℝ) * 3 * ρ ^ k
  obtain ⟨hp0, hqk0⟩ : 0 ≤ p ∧ 0 ≤ qk := ⟨by positivity, by positivity⟩
  have hnu0 : ‖u 0‖ ≤ p * ‖w 0‖ + qk * ‖w 1‖ := by
    have hu0 : u 0 = ζ ^ (k + 1) * w 0 + (T ^ (k + 1)) 0 1 * w 1 := by
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hT_pow_diag (k + 1)).1]
    rw [hu0]
    calc
      ‖ζ ^ (k + 1) * w 0 + (T ^ (k + 1)) 0 1 * w 1‖ ≤
          ‖ζ‖ ^ (k + 1) * ‖w 0‖ + ‖(T ^ (k + 1)) 0 1‖ * ‖w 1‖ := by
        simpa [norm_mul, norm_pow] using norm_add_le (ζ ^ (k + 1) * w 0) ((T ^ (k + 1)) 0 1 * w 1)
      _ ≤ p * ‖w 0‖ + qk * ‖w 1‖ := add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hζ_le _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hT_pow_off k) (norm_nonneg _))
  have hnu1 : ‖u 1‖ ≤ p * ‖w 1‖ := by
    have hu1 : u 1 = ξ ^ (k + 1) * w 1 := by
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hT_pow_diag (k + 1)).2.1,
        (hT_pow_diag (k + 1)).2.2]
    rw [hu1, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ_le _) (norm_nonneg _)
  change cVecNormSq u ≤ (p + qk) ^ 2 * vecNormSq v; rw [← hw_norm]; dsimp [cVecNormSq]
  have hmul_pq := mul_le_mul_of_nonneg_left
    (show 2 * (‖w 0‖ * ‖w 1‖) ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 by nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖)])
    (mul_nonneg hp0 hqk0)
  have hq_nn : 0 ≤ qk ^ 2 * ‖w 0‖ ^ 2 := by positivity
  have hpq_nn : 0 ≤ p * qk * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by positivity
  calc
    ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ (p * ‖w 0‖ + qk * ‖w 1‖) ^ 2 + (p * ‖w 1‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnu0 2) (pow_le_pow_left₀ (norm_nonneg _) hnu1 2)
    _ = p ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) + p * qk * (2 * (‖w 0‖ * ‖w 1‖)) +
          qk ^ 2 * ‖w 1‖ ^ 2 := by ring
    _ ≤ (p + qk) ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by linarith

private lemma hasSum_succ_sq_mul_geometric {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℝ) ^ 2 * α ^ k) ((1 + α) / (1 - α) ^ 3) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_sq_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
    (by rw [Real.norm_of_nonneg hα0.le]; exact hα1))
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
  have hmul := hshift.mul_left α⁻¹
  rw [show α⁻¹ * (α * (1 + α) / (1 - α) ^ 3) = (1 + α) / (1 - α) ^ 3 by field_simp] at hmul
  refine hmul.congr_fun fun k ↦ ?_; rw [pow_succ']; field_simp; ring

/-- Complete properties of `lyapMatrix LBar s ℓ r δ`. -/
theorem lyapMatrix_properties {LBar s ℓ r δ : ℝ} (hL : 0 < LBar) (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Icc 0 LBar) (hr_lo : nagSpectralRadius LBar s ℓ ≤ r) (hr0 : 0 < r) (hδ : 0 < δ)
    (_hν : (1 + δ) * r < 1) :
    (lyapMatrix LBar s ℓ r δ)ᵀ = lyapMatrix LBar s ℓ r δ ∧
      (∀ v : Fin 2 → ℝ, vecNormSq v ≤ quadForm (lyapMatrix LBar s ℓ r δ) v) ∧
      (∀ v : Fin 2 → ℝ,
        quadForm (lyapMatrix LBar s ℓ r δ) (companionMat LBar s ℓ *ᵥ v) =
          ((1 + δ) * r) ^ 2 * (quadForm (lyapMatrix LBar s ℓ r δ) v - vecNormSq v)) ∧
      (∀ v : Fin 2 → ℝ,
        quadForm (lyapMatrix LBar s ℓ r δ) (companionMat LBar s ℓ *ᵥ v) ≤
          ((1 + δ) * r) ^ 2 * quadForm (lyapMatrix LBar s ℓ r δ) v) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 →
        quadForm (lyapMatrix LBar s ℓ r δ) (companionMat LBar s ℓ *ᵥ v) <
          ((1 + δ) * r) ^ 2 * quadForm (lyapMatrix LBar s ℓ r δ) v) ∧
      (∃ cP : ℝ, 1 ≤ cP ∧ cP < lyapNormBound 4 r δ ∧
        ∀ v : Fin 2 → ℝ, quadForm (lyapMatrix LBar s ℓ r δ) v ≤ cP * vecNormSq v) := by
  set G := companionMat LBar s ℓ; set ν := (1 + δ) * r; set ρ := nagSpectralRadius LBar s ℓ
  set q := (1 + δ)⁻¹; set α := q ^ 2
  have h1δ : 1 < 1 + δ := by linarith
  have hν0 := mul_pos (zero_lt_one.trans h1δ) hr0
  have hq0 := inv_pos.mpr (zero_lt_one.trans h1δ); have hq1 := inv_lt_one_of_one_lt₀ h1δ
  have hα0 := sq_pos_of_pos hq0; have hα1 : α < 1 := by dsimp [α]; nlinarith
  have hρν_le : ρ / ν ≤ q := by
    rw [show q = r / ν by dsimp [ν, q]; field_simp]; exact div_le_div_of_nonneg_right hr_lo hν0.le
  have hρν_nn := div_nonneg (nagSpectralRadius_nonneg LBar s ℓ) hν0.le
  set maj : ℕ → ℝ := fun k ↦ 2 * α ^ (k + 1) + 18 / ν ^ 2 * ((k + 1 : ℝ) ^ 2 * α ^ k)
  have hsum_maj : HasSum maj (2 * α / (1 - α) + 18 / ν ^ 2 * ((1 + α) / (1 - α) ^ 3)) := by
    have hg1 : HasSum (fun k : ℕ ↦ 2 * α ^ (k + 1)) (2 * α / (1 - α)) := by
      have := (hasSum_geometric_of_lt_one hα0.le hα1).mul_left (2 * α)
      rw [show 2 * α * (1 - α)⁻¹ = 2 * α / (1 - α) by ring] at this
      exact this.congr_fun fun k ↦ by rw [pow_succ']; ring
    exact hg1.add ((hasSum_succ_sq_mul_geometric hα0 hα1).mul_left (18 / ν ^ 2))
  have hterm_le : ∀ (k : ℕ) (v : Fin 2 → ℝ),
      (ν ^ 2)⁻¹ ^ (k + 1) * vecNormSq ((G ^ (k + 1)) *ᵥ v) ≤ maj k * vecNormSq v := fun k v ↦ by
    have hpow : (ν ^ 2)⁻¹ ^ (k + 1) = (ν⁻¹ ^ (k + 1)) ^ 2 := by
      rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 1)]
    have h1 : (ν ^ 2)⁻¹ ^ (k + 1) * (ρ ^ (k + 1) + (k + 1 : ℝ) * 3 * ρ ^ k) ^ 2 =
        ((ρ / ν) ^ (k + 1) + 3 / ν * (k + 1 : ℝ) * (ρ / ν) ^ k) ^ 2 := by
      rw [hpow, ← mul_pow, div_eq_mul_inv, div_eq_mul_inv]
      congr 1; rw [mul_pow, pow_succ ν⁻¹ k]; ring
    have h2 : (ρ / ν) ^ (k + 1) + 3 / ν * (k + 1 : ℝ) * (ρ / ν) ^ k ≤
        q ^ (k + 1) + 3 / ν * (k + 1 : ℝ) * q ^ k :=
      add_le_add (pow_le_pow_left₀ hρν_nn hρν_le _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρν_nn hρν_le _) (by positivity))
    have h3 : (q ^ (k + 1) + 3 / ν * (k + 1 : ℝ) * q ^ k) ^ 2 ≤ maj k := by
      dsimp [maj]
      have hq_k1 : (q ^ (k + 1)) ^ 2 = α ^ (k + 1) := by
        dsimp [α]; rw [← pow_mul, mul_comm, pow_mul]
      have hq_k : (q ^ k) ^ 2 = α ^ k := by dsimp [α]; rw [← pow_mul, mul_comm, pow_mul]
      calc
        (q ^ (k + 1) + 3 / ν * (k + 1 : ℝ) * q ^ k) ^ 2 ≤
            2 * (q ^ (k + 1)) ^ 2 + 2 * (3 / ν * (k + 1 : ℝ) * q ^ k) ^ 2 := by
          nlinarith [sq_nonneg (q ^ (k + 1) - 3 / ν * (k + 1 : ℝ) * q ^ k)]
        _ = 2 * α ^ (k + 1) + 18 / ν ^ 2 * ((k + 1 : ℝ) ^ 2 * α ^ k) := by
          rw [mul_pow, mul_pow, div_pow, hq_k1, hq_k]; ring
    have hcomb := (pow_le_pow_left₀ (by positivity) h2 2).trans h3
    rw [← h1] at hcomb
    exact (mul_le_mul_of_nonneg_left (vecNormSq_companionMat_pow_succ_le hL hs hℓ k v)
      (by positivity)).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_right hcomb (vecNormSq_nonneg v))
  have hsummable_vec : ∀ v : Fin 2 → ℝ,
      Summable (fun k : ℕ ↦ (ν ^ 2)⁻¹ ^ k * vecNormSq ((G ^ k) *ᵥ v)) := fun v ↦ by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) _) (vecNormSq_nonneg _))
      (fun k ↦ by simpa [add_comm 1 k] using hterm_le k v)
      (hsum_maj.summable.mul_right (vecNormSq v))
  have hsummable_entry : ∀ p q : Fin 2,
      Summable (fun k : ℕ ↦ (ν ^ 2)⁻¹ ^ k * ∑ idx : Fin 2, (G ^ k) idx p * (G ^ k) idx q) := by
    intro p q
    refine Summable.of_norm_bounded
      ((hsummable_vec (Pi.single p 1)).add (hsummable_vec (Pi.single q 1))) fun k ↦ ?_
    have he : ∀ r : Fin 2,
        vecNormSq ((G ^ k) *ᵥ Pi.single r 1) = ∑ idx : Fin 2, ((G ^ k) idx r) ^ 2 := fun r ↦ by
      fin_cases r <;> simp [vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcoeff_nn : 0 ≤ (ν ^ 2)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn, ← mul_add, he p, he q]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn; simp only [Fin.sum_univ_two]
    have hpair : ∀ a b : ℝ, |a * b| ≤ a ^ 2 + b ^ 2 := fun a b ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
    exact (abs_add_le _ _).trans (by
      linarith [hpair ((G ^ k) 0 p) ((G ^ k) 0 q), hpair ((G ^ k) 1 p) ((G ^ k) 1 q)])
  have hquad_eq : ∀ v : Fin 2 → ℝ,
      quadForm (lyapMatrix LBar s ℓ r δ) v =
        ∑' k : ℕ, (ν ^ 2)⁻¹ ^ k * vecNormSq ((G ^ k) *ᵥ v) := fun v ↦ by
    have hsum_fin := hasSum_sum fun p (_ : p ∈ Finset.univ) ↦
      hasSum_sum fun q (_ : q ∈ Finset.univ) ↦
        ((hsummable_entry p q).hasSum.mul_left (v p)).mul_right (v q)
    have htsum := hsum_fin.tsum_eq
    change ∑ p : Fin 2, ∑ q : Fin 2,
      v p * (∑' k : ℕ, (ν ^ 2)⁻¹ ^ k * ∑ idx : Fin 2, (G ^ k) idx p * (G ^ k) idx q) * v q = _
    rw [← htsum]; congr 1; ext k
    simp only [vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hlb : ∀ v : Fin 2 → ℝ, vecNormSq v ≤ quadForm (lyapMatrix LBar s ℓ r δ) v := fun v ↦ by
    rw [hquad_eq v, (hsummable_vec v).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec]
    have hnonneg : 0 ≤ ∑' b : ℕ, (ν ^ 2)⁻¹ ^ (b + 1) * vecNormSq ((G ^ (b + 1)) *ᵥ v) :=
      tsum_nonneg fun b ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) _) (vecNormSq_nonneg _)
    linarith
  have hident : ∀ v : Fin 2 → ℝ,
      quadForm (lyapMatrix LBar s ℓ r δ) (G *ᵥ v) =
        ν ^ 2 * (quadForm (lyapMatrix LBar s ℓ r δ) v - vecNormSq v) := fun v ↦ by
    rw [hquad_eq (G *ᵥ v), hquad_eq v, (hsummable_vec v).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec, add_sub_cancel_left]
    have hν2_ne : ν ^ 2 ≠ 0 := (sq_pos_of_pos hν0).ne'
    rw [show (fun k : ℕ ↦ (ν ^ 2)⁻¹ ^ k * vecNormSq ((G ^ k) *ᵥ (G *ᵥ v))) =
        fun k : ℕ ↦ ν ^ 2 * ((ν ^ 2)⁻¹ ^ (k + 1) * vecNormSq ((G ^ (k + 1)) *ᵥ v)) by
      ext k
      rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ' ((ν ^ 2)⁻¹) k, ← mul_assoc, ← mul_assoc]
      congr 1; rw [mul_inv_cancel₀ hν2_ne, one_mul], tsum_mul_left]
  set cP := (1 + α) / (1 - α) + 18 / ν ^ 2 * ((1 + α) / (1 - α) ^ 3)
  have hcP_ge1 : 1 ≤ cP := by
    dsimp [cP]; have : 0 < 1 - α := by linarith
    have := (one_le_div this).mpr (by linarith : 1 - α ≤ 1 + α)
    have : 0 ≤ 18 / ν ^ 2 * ((1 + α) / (1 - α) ^ 3) := by positivity
    linarith
  have hcP_lt : cP < lyapNormBound 4 r δ := by
    rw [lyapNormBound]; dsimp [cP, α, q, ν]
    have hden_pos : 0 < 1 - (1 + δ)⁻¹ ^ 2 := by dsimp [α, q] at hα1; linarith
    have hcoef_lt : 18 / (((1 + δ) * r) ^ 2) < 2 * 4 ^ 2 / ((1 + δ) ^ 2 * r ^ 2) := by
      rw [show ((1 + δ) * r) ^ 2 = (1 + δ) ^ 2 * r ^ 2 by ring]
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)
    linarith [mul_lt_mul_of_pos_right hcoef_lt
      (by positivity : 0 < (1 + (1 + δ)⁻¹ ^ 2) / (1 - (1 + δ)⁻¹ ^ 2) ^ 3)]
  have hub_P : ∀ v : Fin 2 → ℝ,
      quadForm (lyapMatrix LBar s ℓ r δ) v ≤ cP * vecNormSq v := fun v ↦ by
    rw [hquad_eq v, (hsummable_vec v).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec]
    have htail := Summable.tsum_le_tsum (fun k ↦ hterm_le k v)
      ((summable_nat_add_iff 1).mpr (hsummable_vec v)) (hsum_maj.summable.mul_right (vecNormSq v))
    rw [tsum_mul_right, hsum_maj.tsum_eq] at htail
    have h1 : (1 + (2 * α / (1 - α) + 18 / ν ^ 2 * ((1 + α) / (1 - α) ^ 3))) * vecNormSq v =
        cP * vecNormSq v := by
      dsimp [cP]; have hne : 1 - α ≠ 0 := by linarith
      field_simp; ring
    linarith
  exact ⟨lyapMatrix_transpose LBar s ℓ r δ, hlb, hident,
    fun v ↦ by rw [hident v]; nlinarith [vecNormSq_nonneg v, sq_pos_of_pos hν0],
    fun v hv ↦ by rw [hident v]; nlinarith [vecNormSq_pos_iff.mpr hv, sq_pos_of_pos hν0],
    ⟨cP, hcP_ge1, hcP_lt, hub_P⟩⟩

/-- Existence of a symmetric positive-definite Lyapunov matrix `P` for `companionMat LBar s ℓ`
with condition-number bound `\eqref{la:ineq:max-cond-P-bound}`. -/
theorem exists_lyapMatrix_companionMat {LBar m γ : ℝ} (hm : 0 < m) (hmL : m ≤ LBar)
    (hγ : 1 < γ) :
    ∃ M₂ > 0, ∀ s ∈ Icc (m / γ) LBar, ∀ ℓ ∈ Icc m LBar,
      ∀ r ∈ Ico (nagSpectralRadius LBar s ℓ) 1, 0 < r → ∀ δ > 0, (1 + δ) * r < 1 →
        ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (cP : ℝ),
          Pᵀ = P ∧ 1 ≤ cP ∧
          cP < (1 + (1 + δ)⁻¹ ^ 2) / (1 - (1 + δ)⁻¹ ^ 2) +
            2 * M₂ ^ 2 / ((1 + δ) ^ 2 * r ^ 2) *
              ((1 + (1 + δ)⁻¹ ^ 2) / (1 - (1 + δ)⁻¹ ^ 2) ^ 3) ∧
          (∀ v : Fin 2 → ℝ, vecNormSq v ≤ quadForm P v) ∧
          (∀ v : Fin 2 → ℝ, quadForm P v ≤ cP * vecNormSq v) ∧
          (∀ v : Fin 2 → ℝ,
            quadForm P (companionMat LBar s ℓ *ᵥ v) ≤ ((1 + δ) * r) ^ 2 * quadForm P v) ∧
          (∀ v : Fin 2 → ℝ, v ≠ 0 →
            quadForm P (companionMat LBar s ℓ *ᵥ v) < ((1 + δ) * r) ^ 2 * quadForm P v) := by
  refine ⟨4, by norm_num, fun s hs ℓ hℓ r hr hr0 δ hδ hν ↦ ?_⟩
  have hs0 := (div_pos hm (zero_lt_one.trans hγ)).trans_le hs.1
  obtain ⟨hSym, hlb, _, hle, hlt, cP, hc1, hclt, hub⟩ :=
    lyapMatrix_properties (hm.trans_le hmL) ⟨hs0, hs.2⟩ ⟨hm.le.trans hℓ.1, hℓ.2⟩ hr.1 hr0 hδ hν
  rw [lyapNormBound] at hclt
  exact ⟨lyapMatrix LBar s ℓ r δ, cP, hSym, hc1, hclt, hlb, hub, hle, hlt⟩

end

end Papers.arxiv_2506_13033
