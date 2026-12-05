/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Sobolev.Wkp.Translation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Higher-Order Boussinesq System: Core Definitions and Functionals

Core spaces, parameter thresholds, quadratic/nonlinear variational functionals, energy densities,
constraint manifold, ground-state set, translations, and variational derivatives for the
one-dimensional higher-order Boussinesq traveling-wave system of Capistrano-Filho, Muñoz, and
Quintero (`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`).

## Main declarations

* `Papers.arxiv_2502_15106.H2R`, `Papers.arxiv_2502_15106.EnergySpace`,
  `Papers.arxiv_2502_15106.R4`: canonical Sobolev carrier `H²(ℝ)`, energy space
  `X = H²(ℝ) × H²(ℝ)` with `ℓ²` product norm, and Euclidean `ℝ⁴`.
* `Papers.arxiv_2502_15106.omegaMax`: upper wave-speed threshold
  `min {1, -a/b, -c/b, a₂/b₂, c₂/b₂}`.
* `Papers.arxiv_2502_15106.jet1`, `Papers.arxiv_2502_15106.radialDeriv`: 1-jet evaluation
  `x ↦ (ψ(x), ψ'(x), v(x), v'(x))` and Euler radial derivative `G(w) = w · ∇F(w)`.
* `Papers.arxiv_2502_15106.sigmaDensity`, `Papers.arxiv_2502_15106.rhoDensity`,
  `Papers.arxiv_2502_15106.energyMeasure`: pointwise Sobolev and `I_ω` energy densities and the
  associated concentration-compactness measure `ν(A) = ∫_A ρ(ψ, v) dx`.
* `Papers.arxiv_2502_15106.I₁`, `Papers.arxiv_2502_15106.I₂`,
  `Papers.arxiv_2502_15106.I₂ω`, `Papers.arxiv_2502_15106.Iω`,
  `Papers.arxiv_2502_15106.Bω`: quadratic energy functionals and symmetric bilinear form.
* `Papers.arxiv_2502_15106.K`, `Papers.arxiv_2502_15106.N`,
  `Papers.arxiv_2502_15106.Jω`, `Papers.arxiv_2502_15106.Pω`,
  `Papers.arxiv_2502_15106.Jωp`: nonlinear functionals, action `J_ω`, Nehari constraint `P_ω`,
  and auxiliary functional `J_{ω,p}`.
* `Papers.arxiv_2502_15106.constraintManifold`, `Papers.arxiv_2502_15106.Sω`,
  `Papers.arxiv_2502_15106.groundStateSet`, `Papers.arxiv_2502_15106.IsMinimizingSeq`,
  `Papers.arxiv_2502_15106.IsWeakTravelingWave`: Nehari manifold, ground-state level, ground
  states, minimizing sequences, and weak solutions.
* `Papers.arxiv_2502_15106.translateEnergy`, `Papers.arxiv_2502_15106.H1Var`,
  `Papers.arxiv_2502_15106.H2Var`: spatial shift on `X` and classical variational nonlinearities.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Lines 238–250: variational nonlinearities `H_1, H_2` (`H1Var`, `H2Var`).
  * Lines 271–338 (`\label{trav-eqs}`, `\label{J_w}`–`\label{sw}`): `EnergySpace`, `I₁`, `I₂`,
    `I₂ω`, `Iω`, `K`, `N`, `Jω`, `Pω`, `constraintManifold`, `Sω`, `IsWeakTravelingWave`.
  * Lines 341–354: `radialDeriv` (`G(w) = w · ∇F(w)`).
  * Lines 438–442: `Jωp`.
  * Lines 560–575: `sigmaDensity`, `rhoDensity`, `energyMeasure`.
  * Lines 833–836: `groundStateSet`.

## Formalization Notes

None in this module (the standard Nehari nonzero restriction `Ψ ≠ 0`, explicit in (2.16),
Theorem 1.1, and (2.21), is incorporated in the definition of `Sω`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2502_15106

/-! ### Canonical Carriers -/

/-- Canonical real whole-line Sobolev space `H²(ℝ) = W^{2,2}(ℝ)`. -/
abbrev H2R : Type := TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2

/-- Energy space `X = H²(ℝ) × H²(ℝ)` equipped with the `ℓ²` product norm
`‖(ψ, v)‖² = ‖ψ‖_{H²}² + ‖v‖_{H²}²`. -/
abbrev EnergySpace : Type := WithLp 2 (H2R × H2R)

/-- Euclidean space `ℝ⁴` carrying the 1-jet `(ψ(x), ψ'(x), v(x), v'(x))`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Coordinate basis vector `e_i` of `R4 = EuclideanSpace ℝ (Fin 4)`. -/
def eR4 (i : Fin 4) : R4 :=
  EuclideanSpace.single i (1 : ℝ)

theorem eR4_def (i : Fin 4) : eR4 i = EuclideanSpace.single i (1 : ℝ) := (rfl)

/-- First coordinate projection `X →L[ℝ] H²(ℝ)`. -/
def energyFstL : EnergySpace →L[ℝ] H2R :=
  WithLp.fstL 2 ℝ H2R H2R

/-- Second coordinate projection `X →L[ℝ] H²(ℝ)`. -/
def energySndL : EnergySpace →L[ℝ] H2R :=
  WithLp.sndL 2 ℝ H2R H2R

/-- Pair constructor `H²(ℝ) × H²(ℝ) → X`. -/
def energyMk (ψ v : H2R) : EnergySpace :=
  WithLp.toLp 2 (ψ, v)

theorem energyFstL_def : energyFstL = WithLp.fstL 2 ℝ H2R H2R := (rfl)

theorem energySndL_def : energySndL = WithLp.sndL 2 ℝ H2R H2R := (rfl)

theorem energyMk_def (ψ v : H2R) : energyMk ψ v = WithLp.toLp 2 (ψ, v) := (rfl)

theorem energyFstL_apply (u : EnergySpace) : energyFstL u = u.fst := (rfl)

theorem energySndL_apply (u : EnergySpace) : energySndL u = u.snd := (rfl)

theorem energyMk_fst (ψ v : H2R) : (energyMk ψ v).fst = ψ := (rfl)

theorem energyMk_snd (ψ v : H2R) : (energyMk ψ v).snd = v := (rfl)

theorem energyMk_eta (u : EnergySpace) : energyMk u.fst u.snd = u := (rfl)

@[simp] theorem energyMk_zero : energyMk 0 0 = (0 : EnergySpace) := (rfl)

theorem energyMk_add (ψ₁ v₁ ψ₂ v₂ : H2R) :
    energyMk (ψ₁ + ψ₂) (v₁ + v₂) = energyMk ψ₁ v₁ + energyMk ψ₂ v₂ := (rfl)

theorem energyMk_sub (ψ₁ v₁ ψ₂ v₂ : H2R) :
    energyMk (ψ₁ - ψ₂) (v₁ - v₂) = energyMk ψ₁ v₁ - energyMk ψ₂ v₂ := (rfl)

theorem energyMk_neg (ψ v : H2R) :
    energyMk (-ψ) (-v) = -energyMk ψ v := (rfl)

theorem energyMk_smul (t : ℝ) (ψ v : H2R) :
    energyMk (t • ψ) (t • v) = t • energyMk ψ v := (rfl)

/-- Extensionality for `EnergySpace`. -/
theorem energySpace_ext {u w : EnergySpace} (h1 : u.fst = w.fst) (h2 : u.snd = w.snd) :
    u = w := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 h2

/-- Squared `X`-norm decomposes as `‖ψ‖_{H²}² + ‖v‖_{H²}²`. -/
theorem norm_sq_energySpace (u : EnergySpace) :
    ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Full six-term `L²`-norm expansion of `‖u‖_X²`. -/
theorem norm_sq_energySpace_eq_six (u : EnergySpace) :
    ‖u‖ ^ 2 = ‖h2ValueL u.fst‖ ^ 2 + ‖h2DerivL u.fst‖ ^ 2 + ‖h2SecondDerivL u.fst‖ ^ 2 +
      ‖h2ValueL u.snd‖ ^ 2 + ‖h2DerivL u.snd‖ ^ 2 + ‖h2SecondDerivL u.snd‖ ^ 2 := by
  rw [norm_sq_energySpace, norm_sq_h2_eq, norm_sq_h2_eq]
  ring

/-! ### Wave-Speed Threshold -/

/-- Upper threshold `min {1, -a/b, -c/b, a₂/b₂, c₂/b₂}` for admissible wave speeds `|ω|`. -/
def omegaMax (a b c a₂ b₂ c₂ : ℝ) : ℝ :=
  min 1 (min (-a / b) (min (-c / b) (min (a₂ / b₂) (c₂ / b₂))))

theorem omegaMax_def (a b c a₂ b₂ c₂ : ℝ) :
    omegaMax a b c a₂ b₂ c₂ =
      min 1 (min (-a / b) (min (-c / b) (min (a₂ / b₂) (c₂ / b₂)))) := (rfl)

/-- Under the standing sign assumptions `a, c < 0` and `b, a₂, b₂, c₂ > 0`, `omegaMax` is
strictly positive. -/
theorem omegaMax_pos {a b c a₂ b₂ c₂ : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) :
    0 < omegaMax a b c a₂ b₂ c₂ := by
  rw [omegaMax_def]
  have h1 : 0 < -a / b := div_pos (neg_pos.mpr ha) hb
  have h2 : 0 < -c / b := div_pos (neg_pos.mpr hc) hb
  have h3 : 0 < a₂ / b₂ := div_pos ha₂ hb₂
  have h4 : 0 < c₂ / b₂ := div_pos hc₂ hb₂
  exact lt_min zero_lt_one (lt_min h1 (lt_min h2 (lt_min h3 h4)))

theorem omegaMax_le_one (a b c a₂ b₂ c₂ : ℝ) : omegaMax a b c a₂ b₂ c₂ ≤ 1 := by
  rw [omegaMax_def]; exact min_le_left _ _

theorem abs_lt_one_of_lt_omegaMax {a b c a₂ b₂ c₂ ω : ℝ}
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) : |ω| < 1 :=
  lt_of_lt_of_le hω (omegaMax_le_one a b c a₂ b₂ c₂)

theorem mul_abs_lt_neg_a_of_lt_omegaMax {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) : b * |ω| < -a := by
  have h : |ω| < -a / b :=
    lt_of_lt_of_le hω ((min_le_right _ _).trans (min_le_left _ _))
  have h' := (lt_div_iff₀ hb).mp h
  linarith

theorem mul_abs_lt_neg_c_of_lt_omegaMax {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) : b * |ω| < -c := by
  have h : |ω| < -c / b :=
    lt_of_lt_of_le hω
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h' := (lt_div_iff₀ hb).mp h
  linarith

theorem mul_abs_lt_a₂_of_lt_omegaMax {a b c a₂ b₂ c₂ ω : ℝ} (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) : b₂ * |ω| < a₂ := by
  have h : |ω| < a₂ / b₂ :=
    lt_of_lt_of_le hω
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h' := (lt_div_iff₀ hb₂).mp h
  linarith

theorem mul_abs_lt_c₂_of_lt_omegaMax {a b c a₂ b₂ c₂ ω : ℝ} (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) : b₂ * |ω| < c₂ := by
  have h : |ω| < c₂ / b₂ :=
    lt_of_lt_of_le hω
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h' := (lt_div_iff₀ hb₂).mp h
  linarith

/-- Consequence of `|ω| < omegaMax`: `|ω| < √(a * c) / b`. -/
theorem abs_lt_sqrt_ac_div_b {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) :
    |ω| < Real.sqrt (a * c) / b := by
  have h1 := mul_abs_lt_neg_a_of_lt_omegaMax hb hω
  have h2 := mul_abs_lt_neg_c_of_lt_omegaMax hb hω
  have hnn : 0 ≤ b * |ω| := mul_nonneg hb.le (abs_nonneg ω)
  have hsq : (b * |ω|) ^ 2 < a * c := by nlinarith
  have hlt : b * |ω| < Real.sqrt (a * c) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact (lt_div_iff₀ hb).mpr (by linarith)

/-- Consequence of `|ω| < omegaMax`: `|ω| < √(a₂ * c₂) / b₂`. -/
theorem abs_lt_sqrt_a2c2_div_b2 {a b c a₂ b₂ c₂ ω : ℝ} (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) :
    |ω| < Real.sqrt (a₂ * c₂) / b₂ := by
  have h1 := mul_abs_lt_a₂_of_lt_omegaMax hb₂ hω
  have h2 := mul_abs_lt_c₂_of_lt_omegaMax hb₂ hω
  have hnn : 0 ≤ b₂ * |ω| := mul_nonneg hb₂.le (abs_nonneg ω)
  have hsq : (b₂ * |ω|) ^ 2 < a₂ * c₂ := by nlinarith
  have hlt : b₂ * |ω| < Real.sqrt (a₂ * c₂) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact (lt_div_iff₀ hb₂).mpr (by linarith)

/-! ### 1-Jet Evaluation and Euler Radial Derivative -/

/-- Pointwise 1-jet `(ψ(x), ψ'(x), v(x), v'(x)) ∈ ℝ⁴` of `u = (ψ, v) ∈ X`. -/
def jet1 (u : EnergySpace) (x : ℝ) : R4 :=
  WithLp.toLp 2 ![h2ValueL u.fst x, h2DerivL u.fst x, h2ValueL u.snd x, h2DerivL u.snd x]

theorem jet1_def (u : EnergySpace) (x : ℝ) :
    jet1 u x =
      WithLp.toLp 2 ![h2ValueL u.fst x, h2DerivL u.fst x, h2ValueL u.snd x, h2DerivL u.snd x] :=
  (rfl)

@[simp] theorem jet1_apply_0 (u : EnergySpace) (x : ℝ) :
    jet1 u x 0 = h2ValueL u.fst x := (rfl)

@[simp] theorem jet1_apply_1 (u : EnergySpace) (x : ℝ) :
    jet1 u x 1 = h2DerivL u.fst x := (rfl)

@[simp] theorem jet1_apply_2 (u : EnergySpace) (x : ℝ) :
    jet1 u x 2 = h2ValueL u.snd x := (rfl)

@[simp] theorem jet1_apply_3 (u : EnergySpace) (x : ℝ) :
    jet1 u x 3 = h2DerivL u.snd x := (rfl)

/-- Basis expansion of `jet1 u x` in `ℝ⁴`. -/
theorem jet1_eq_sum (u : EnergySpace) (x : ℝ) :
    jet1 u x = h2ValueL u.fst x • eR4 0 + h2DerivL u.fst x • eR4 1 +
      h2ValueL u.snd x • eR4 2 + h2DerivL u.snd x • eR4 3 := by
  ext i
  fin_cases i <;> simp [eR4_def, EuclideanSpace.single]

/-- Euclidean norm squared of `jet1 u x`. -/
theorem norm_sq_jet1 (u : EnergySpace) (x : ℝ) :
    ‖jet1 u x‖ ^ 2 = h2ValueL u.fst x ^ 2 + h2DerivL u.fst x ^ 2 +
      h2ValueL u.snd x ^ 2 + h2DerivL u.snd x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
    jet1_apply_0, jet1_apply_1, jet1_apply_2, jet1_apply_3]

/-- Almost everywhere, `jet1 0 = 0`. -/
theorem jet1_zero_ae : ∀ᵐ x ∂(volume : Measure ℝ), jet1 0 x = 0 := by
  have h0 : (h2ValueL (0 : H2R) : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 volume
  have h1 : (h2DerivL (0 : H2R) : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 volume
  filter_upwards [h0, h1] with x hx0 hx1
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx0
  · exact hx1

/-- Almost everywhere, `jet1 (t • u) x = t • jet1 u x`. -/
theorem jet1_smul_ae (t : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), jet1 (t • u) x = t • jet1 u x := by
  have h0 := Lp.coeFn_smul t (h2ValueL u.fst)
  have h1 := Lp.coeFn_smul t (h2DerivL u.fst)
  have h2 := Lp.coeFn_smul t (h2ValueL u.snd)
  have h3 := Lp.coeFn_smul t (h2DerivL u.snd)
  filter_upwards [h0, h1, h2, h3] with x hx0 hx1 hx2 hx3
  ext i
  fin_cases i
  · change h2ValueL (t • u.fst) x = t * h2ValueL u.fst x
    rw [map_smul]; exact hx0
  · change h2DerivL (t • u.fst) x = t * h2DerivL u.fst x
    rw [map_smul]; exact hx1
  · change h2ValueL (t • u.snd) x = t * h2ValueL u.snd x
    rw [map_smul]; exact hx2
  · change h2DerivL (t • u.snd) x = t * h2DerivL u.snd x
    rw [map_smul]; exact hx3

/-- Almost everywhere, `jet1 (u + w) x = jet1 u x + jet1 w x`. -/
theorem jet1_add_ae (u w : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), jet1 (u + w) x = jet1 u x + jet1 w x := by
  have h0 := Lp.coeFn_add (h2ValueL u.fst) (h2ValueL w.fst)
  have h1 := Lp.coeFn_add (h2DerivL u.fst) (h2DerivL w.fst)
  have h2 := Lp.coeFn_add (h2ValueL u.snd) (h2ValueL w.snd)
  have h3 := Lp.coeFn_add (h2DerivL u.snd) (h2DerivL w.snd)
  filter_upwards [h0, h1, h2, h3] with x hx0 hx1 hx2 hx3
  ext i
  fin_cases i
  · change h2ValueL (u.fst + w.fst) x = h2ValueL u.fst x + h2ValueL w.fst x
    rw [map_add]; exact hx0
  · change h2DerivL (u.fst + w.fst) x = h2DerivL u.fst x + h2DerivL w.fst x
    rw [map_add]; exact hx1
  · change h2ValueL (u.snd + w.snd) x = h2ValueL u.snd x + h2ValueL w.snd x
    rw [map_add]; exact hx2
  · change h2DerivL (u.snd + w.snd) x = h2DerivL u.snd x + h2DerivL w.snd x
    rw [map_add]; exact hx3

/-- Almost everywhere, `jet1 (u - w) x = jet1 u x - jet1 w x`. -/
theorem jet1_sub_ae (u w : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), jet1 (u - w) x = jet1 u x - jet1 w x := by
  have h0 := Lp.coeFn_sub (h2ValueL u.fst) (h2ValueL w.fst)
  have h1 := Lp.coeFn_sub (h2DerivL u.fst) (h2DerivL w.fst)
  have h2 := Lp.coeFn_sub (h2ValueL u.snd) (h2ValueL w.snd)
  have h3 := Lp.coeFn_sub (h2DerivL u.snd) (h2DerivL w.snd)
  filter_upwards [h0, h1, h2, h3] with x hx0 hx1 hx2 hx3
  ext i
  fin_cases i
  · change h2ValueL (u.fst - w.fst) x = h2ValueL u.fst x - h2ValueL w.fst x
    rw [map_sub]; exact hx0
  · change h2DerivL (u.fst - w.fst) x = h2DerivL u.fst x - h2DerivL w.fst x
    rw [map_sub]; exact hx1
  · change h2ValueL (u.snd - w.snd) x = h2ValueL u.snd x - h2ValueL w.snd x
    rw [map_sub]; exact hx2
  · change h2DerivL (u.snd - w.snd) x = h2DerivL u.snd x - h2DerivL w.snd x
    rw [map_sub]; exact hx3

/-- `jet1 u` is almost-everywhere strongly measurable. -/
theorem aestronglyMeasurable_jet1 (u : EnergySpace) :
    AEStronglyMeasurable (jet1 u) (volume : Measure ℝ) := by
  have heq : jet1 u = fun x ↦ h2ValueL u.fst x • eR4 0 + h2DerivL u.fst x • eR4 1 +
      h2ValueL u.snd x • eR4 2 + h2DerivL u.snd x • eR4 3 := funext (jet1_eq_sum u)
  rw [heq]
  exact (((Lp.aestronglyMeasurable _).smul_const (eR4 0)).add
    ((Lp.aestronglyMeasurable _).smul_const (eR4 1))).add
    ((Lp.aestronglyMeasurable _).smul_const (eR4 2)) |>.add
    ((Lp.aestronglyMeasurable _).smul_const (eR4 3))

/-- Euler radial derivative `G(w) = w · ∇F(w) = fderiv ℝ F w w` on `ℝ⁴`. -/
def radialDeriv (F : R4 → ℝ) (w : R4) : ℝ :=
  fderiv ℝ F w w

theorem radialDeriv_def (F : R4 → ℝ) (w : R4) :
    radialDeriv F w = fderiv ℝ F w w := (rfl)

@[simp] theorem radialDeriv_zero (F : R4 → ℝ) : radialDeriv F 0 = 0 := by
  rw [radialDeriv_def, map_zero]

/-- On `ℝ⁴`, `radialDeriv F w` equals the inner product `⟪gradient F w, w⟫_ℝ`. -/
theorem radialDeriv_eq_inner_gradient (F : R4 → ℝ) (w : R4) :
    radialDeriv F w = ⟪gradient F w, w⟫_ℝ := by
  rw [radialDeriv_def, gradient, InnerProductSpace.toDual_symm_apply]

/-! ### Energy Densities and Quadratic Functionals -/

/-- Pointwise `H² × H²` density
`σ(ψ, v) = ψ² + v² + (ψ')² + (v')² + (ψ'')² + (v'')²`. -/
def sigmaDensity (u : EnergySpace) (x : ℝ) : ℝ :=
  h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 + h2DerivL u.fst x ^ 2 +
    h2DerivL u.snd x ^ 2 + h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2

theorem sigmaDensity_def (u : EnergySpace) (x : ℝ) :
    sigmaDensity u x =
      h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 + h2DerivL u.fst x ^ 2 +
        h2DerivL u.snd x ^ 2 + h2SecondDerivL u.fst x ^ 2 + h2SecondDerivL u.snd x ^ 2 := (rfl)

/-- `sigmaDensity` is pointwise nonnegative. -/
theorem sigmaDensity_nonneg (u : EnergySpace) (x : ℝ) : 0 ≤ sigmaDensity u x := by
  rw [sigmaDensity_def]
  positivity

/-- Pointwise quadratic energy density `ρ(ψ, v)` of the functional `I_ω`. -/
def rhoDensity (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) (x : ℝ) : ℝ :=
  h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 + c₂ * h2SecondDerivL u.fst x ^ 2 +
    h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2 + a₂ * h2SecondDerivL u.snd x ^ 2 -
    2 * ω * (h2ValueL u.fst x * h2ValueL u.snd x + b * h2DerivL u.fst x * h2DerivL u.snd x +
      b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x)

theorem rhoDensity_def (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) (x : ℝ) :
    rhoDensity a b c a₂ b₂ c₂ ω u x =
      h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 + c₂ * h2SecondDerivL u.fst x ^ 2 +
        h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2 + a₂ * h2SecondDerivL u.snd x ^ 2 -
        2 * ω * (h2ValueL u.fst x * h2ValueL u.snd x + b * h2DerivL u.fst x * h2DerivL u.snd x +
          b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) := (rfl)

private lemma integrable_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ f x ^ 2) (volume : Measure ℝ) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (μ := (volume : Measure ℝ)) f f
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma integral_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x, f x ^ 2 = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℝ) f f
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma integrable_mul_lp (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ f x * g x) (volume : Measure ℝ) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (μ := (volume : Measure ℝ)) f g
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_mul_lp (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x, f x * g x = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `sigmaDensity u` is integrable on `ℝ`. -/
theorem integrable_sigmaDensity (u : EnergySpace) :
    Integrable (sigmaDensity u) (volume : Measure ℝ) := by
  unfold sigmaDensity
  exact (((((integrable_sq_lp _).add (integrable_sq_lp _)).add (integrable_sq_lp _)).add
    (integrable_sq_lp _)).add (integrable_sq_lp _)).add (integrable_sq_lp _)

/-- `∫_ℝ σ(ψ, v) dx = ‖(ψ, v)‖_X²`. -/
theorem integral_sigmaDensity_eq_norm_sq (u : EnergySpace) :
    ∫ x, sigmaDensity u x = ‖u‖ ^ 2 := by
  have h1 := integrable_sq_lp (h2ValueL u.fst)
  have h2 := integrable_sq_lp (h2ValueL u.snd)
  have h3 := integrable_sq_lp (h2DerivL u.fst)
  have h4 := integrable_sq_lp (h2DerivL u.snd)
  have h5 := integrable_sq_lp (h2SecondDerivL u.fst)
  have h6 := integrable_sq_lp (h2SecondDerivL u.snd)
  have h12 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2) volume := h1.add h2
  have h13 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 +
      h2DerivL u.fst x ^ 2) volume := h12.add h3
  have h14 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 +
      h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2) volume := h13.add h4
  have h15 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 +
      h2DerivL u.fst x ^ 2 + h2DerivL u.snd x ^ 2 + h2SecondDerivL u.fst x ^ 2) volume :=
    h14.add h5
  unfold sigmaDensity
  rw [integral_add h15 h6, integral_add h14 h5, integral_add h13 h4, integral_add h12 h3,
    integral_add h1 h2, integral_sq_lp, integral_sq_lp, integral_sq_lp, integral_sq_lp,
    integral_sq_lp, integral_sq_lp, norm_sq_energySpace_eq_six]
  ring

/-- `rhoDensity a b c a₂ b₂ c₂ ω u` is integrable on `ℝ`. -/
theorem integrable_rhoDensity (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Integrable (rhoDensity a b c a₂ b₂ c₂ ω u) (volume : Measure ℝ) := by
  unfold rhoDensity
  have h1 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2 +
      a₂ * h2SecondDerivL u.snd x ^ 2) (volume : Measure ℝ) :=
    (((((integrable_sq_lp _).sub ((integrable_sq_lp _).const_mul c)).add
      ((integrable_sq_lp _).const_mul c₂)).add (integrable_sq_lp _)).sub
      ((integrable_sq_lp _).const_mul a)).add ((integrable_sq_lp _).const_mul a₂)
  have h2 : Integrable (fun x ↦ 2 * ω * (h2ValueL u.fst x * h2ValueL u.snd x +
      b * h2DerivL u.fst x * h2DerivL u.snd x +
      b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x)) (volume : Measure ℝ) := by
    have ha : Integrable (fun x ↦ b * h2DerivL u.fst x * h2DerivL u.snd x) volume := by
      simpa only [mul_assoc] using (integrable_mul_lp (h2DerivL u.fst) (h2DerivL u.snd)).const_mul b
    have hb : Integrable (fun x ↦ b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) volume := by
      simpa only [mul_assoc] using
        (integrable_mul_lp (h2SecondDerivL u.snd) (h2SecondDerivL u.fst)).const_mul b₂
    exact (((integrable_mul_lp _ _).add ha).add hb).const_mul (2 * ω)
  exact h1.sub h2

/-- Diagonal quadratic energy functional
`I₁(ψ, v) = ∫ (ψ² - c(ψ')² + c₂(ψ'')² + v² - a(v')² + a₂(v'')²) dx`. -/
def I₁ (a c a₂ c₂ : ℝ) (u : EnergySpace) : ℝ :=
  ‖h2ValueL u.fst‖ ^ 2 - c * ‖h2DerivL u.fst‖ ^ 2 + c₂ * ‖h2SecondDerivL u.fst‖ ^ 2 +
    ‖h2ValueL u.snd‖ ^ 2 - a * ‖h2DerivL u.snd‖ ^ 2 + a₂ * ‖h2SecondDerivL u.snd‖ ^ 2

theorem I₁_def (a c a₂ c₂ : ℝ) (u : EnergySpace) :
    I₁ a c a₂ c₂ u =
      ‖h2ValueL u.fst‖ ^ 2 - c * ‖h2DerivL u.fst‖ ^ 2 + c₂ * ‖h2SecondDerivL u.fst‖ ^ 2 +
        ‖h2ValueL u.snd‖ ^ 2 - a * ‖h2DerivL u.snd‖ ^ 2 + a₂ * ‖h2SecondDerivL u.snd‖ ^ 2 := (rfl)

/-- Integral representation of `I₁`. -/
theorem I₁_eq_integral (a c a₂ c₂ : ℝ) (u : EnergySpace) :
    I₁ a c a₂ c₂ u = ∫ x, (h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2 +
      a₂ * h2SecondDerivL u.snd x ^ 2) := by
  have h1 := integrable_sq_lp (h2ValueL u.fst)
  have h2 := (integrable_sq_lp (h2DerivL u.fst)).const_mul c
  have h3 := (integrable_sq_lp (h2SecondDerivL u.fst)).const_mul c₂
  have h4 := integrable_sq_lp (h2ValueL u.snd)
  have h5 := (integrable_sq_lp (h2DerivL u.snd)).const_mul a
  have h6 := (integrable_sq_lp (h2SecondDerivL u.snd)).const_mul a₂
  have h12 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2) volume :=
    h1.sub h2
  have h13 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2) volume := h12.add h3
  have h14 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2 + h2ValueL u.snd x ^ 2) volume := h13.add h4
  have h15 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2)
      volume := h14.sub h5
  rw [integral_add h15 h6, integral_sub h14 h5, integral_add h13 h4, integral_add h12 h3,
    integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sq_lp, integral_sq_lp, integral_sq_lp, integral_sq_lp,
    integral_sq_lp, integral_sq_lp, I₁_def]

/-- Cross-coupling quadratic functional
`I₂(ψ, v) = ∫ (ψ v + b ψ' v' + b₂ v'' ψ'') dx`. -/
def I₂ (b b₂ : ℝ) (u : EnergySpace) : ℝ :=
  ⟪h2ValueL u.fst, h2ValueL u.snd⟫_ℝ + b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ +
    b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ

theorem I₂_def (b b₂ : ℝ) (u : EnergySpace) :
    I₂ b b₂ u =
      ⟪h2ValueL u.fst, h2ValueL u.snd⟫_ℝ + b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ +
        b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ := (rfl)

/-- Integral representation of `I₂`. -/
theorem I₂_eq_integral (b b₂ : ℝ) (u : EnergySpace) :
    I₂ b b₂ u = ∫ x, (h2ValueL u.fst x * h2ValueL u.snd x +
      b * h2DerivL u.fst x * h2DerivL u.snd x +
      b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) := by
  have h1 := integrable_mul_lp (h2ValueL u.fst) (h2ValueL u.snd)
  have h2 : Integrable (fun x ↦ b * h2DerivL u.fst x * h2DerivL u.snd x) volume := by
    simpa only [mul_assoc] using (integrable_mul_lp (h2DerivL u.fst) (h2DerivL u.snd)).const_mul b
  have h3 : Integrable (fun x ↦ b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) volume := by
    simpa only [mul_assoc] using
      (integrable_mul_lp (h2SecondDerivL u.snd) (h2SecondDerivL u.fst)).const_mul b₂
  have h12 : Integrable (fun x ↦ h2ValueL u.fst x * h2ValueL u.snd x +
      b * h2DerivL u.fst x * h2DerivL u.snd x) volume := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2]
  have hi2 : ∫ x, b * h2DerivL u.fst x * h2DerivL u.snd x =
      b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_lp]
  have hi3 : ∫ x, b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x =
      b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_lp, real_inner_comm]
  rw [integral_mul_lp, hi2, hi3, I₂_def]

/-- Wave-speed-weighted cross functional `I_{2,ω}(ψ, v) = -2 ω I₂(ψ, v)`. -/
def I₂ω (b b₂ ω : ℝ) (u : EnergySpace) : ℝ :=
  -2 * ω * I₂ b b₂ u

theorem I₂ω_def (b b₂ ω : ℝ) (u : EnergySpace) :
    I₂ω b b₂ ω u = -2 * ω * I₂ b b₂ u := (rfl)

/-- Total quadratic energy functional `I_ω(ψ, v) = I₁(ψ, v) + I_{2,ω}(ψ, v)`. -/
def Iω (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) : ℝ :=
  I₁ a c a₂ c₂ u + I₂ω b b₂ ω u

theorem Iω_def (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u = I₁ a c a₂ c₂ u + I₂ω b b₂ ω u := (rfl)

/-- Integral representation `I_ω(u) = ∫_ℝ ρ(u) dx`. -/
theorem Iω_eq_integral_rhoDensity (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u = ∫ x, rhoDensity a b c a₂ b₂ c₂ ω u x := by
  have h1 : Integrable (fun x ↦ h2ValueL u.fst x ^ 2 - c * h2DerivL u.fst x ^ 2 +
      c₂ * h2SecondDerivL u.fst x ^ 2 + h2ValueL u.snd x ^ 2 - a * h2DerivL u.snd x ^ 2 +
      a₂ * h2SecondDerivL u.snd x ^ 2) (volume : Measure ℝ) :=
    (((((integrable_sq_lp _).sub ((integrable_sq_lp _).const_mul c)).add
      ((integrable_sq_lp _).const_mul c₂)).add (integrable_sq_lp _)).sub
      ((integrable_sq_lp _).const_mul a)).add ((integrable_sq_lp _).const_mul a₂)
  have h2 : Integrable (fun x ↦ h2ValueL u.fst x * h2ValueL u.snd x +
      b * h2DerivL u.fst x * h2DerivL u.snd x +
      b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) (volume : Measure ℝ) := by
    have ha : Integrable (fun x ↦ b * h2DerivL u.fst x * h2DerivL u.snd x) volume := by
      simpa only [mul_assoc] using (integrable_mul_lp (h2DerivL u.fst) (h2DerivL u.snd)).const_mul b
    have hb : Integrable (fun x ↦ b₂ * h2SecondDerivL u.snd x * h2SecondDerivL u.fst x) volume := by
      simpa only [mul_assoc] using
        (integrable_mul_lp (h2SecondDerivL u.snd) (h2SecondDerivL u.fst)).const_mul b₂
    exact ((integrable_mul_lp _ _).add ha).add hb
  unfold rhoDensity
  rw [integral_sub h1 (h2.const_mul (2 * ω)), integral_const_mul, ← I₁_eq_integral,
    ← I₂_eq_integral, Iω_def, I₂ω_def]
  ring

/-- Symmetric bilinear form polarizing `I_ω`, so `Bω ... u u = Iω ... u`. -/
def Bω (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) : ℝ :=
  ⟪h2ValueL u.fst, h2ValueL w.fst⟫_ℝ - c * ⟪h2DerivL u.fst, h2DerivL w.fst⟫_ℝ +
    c₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL w.fst⟫_ℝ +
    ⟪h2ValueL u.snd, h2ValueL w.snd⟫_ℝ - a * ⟪h2DerivL u.snd, h2DerivL w.snd⟫_ℝ +
    a₂ * ⟪h2SecondDerivL u.snd, h2SecondDerivL w.snd⟫_ℝ -
    ω * (⟪h2ValueL u.fst, h2ValueL w.snd⟫_ℝ + ⟪h2ValueL u.snd, h2ValueL w.fst⟫_ℝ +
      b * (⟪h2DerivL u.fst, h2DerivL w.snd⟫_ℝ + ⟪h2DerivL u.snd, h2DerivL w.fst⟫_ℝ) +
      b₂ * (⟪h2SecondDerivL u.fst, h2SecondDerivL w.snd⟫_ℝ +
        ⟪h2SecondDerivL u.snd, h2SecondDerivL w.fst⟫_ℝ))

theorem Bω_def (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω u w =
      ⟪h2ValueL u.fst, h2ValueL w.fst⟫_ℝ - c * ⟪h2DerivL u.fst, h2DerivL w.fst⟫_ℝ +
        c₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL w.fst⟫_ℝ +
        ⟪h2ValueL u.snd, h2ValueL w.snd⟫_ℝ - a * ⟪h2DerivL u.snd, h2DerivL w.snd⟫_ℝ +
        a₂ * ⟪h2SecondDerivL u.snd, h2SecondDerivL w.snd⟫_ℝ -
        ω * (⟪h2ValueL u.fst, h2ValueL w.snd⟫_ℝ + ⟪h2ValueL u.snd, h2ValueL w.fst⟫_ℝ +
          b * (⟪h2DerivL u.fst, h2DerivL w.snd⟫_ℝ + ⟪h2DerivL u.snd, h2DerivL w.fst⟫_ℝ) +
          b₂ * (⟪h2SecondDerivL u.fst, h2SecondDerivL w.snd⟫_ℝ +
            ⟪h2SecondDerivL u.snd, h2SecondDerivL w.fst⟫_ℝ)) := (rfl)

@[simp] theorem Bω_self (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω u u = Iω a b c a₂ b₂ c₂ ω u := by
  rw [Bω_def, Iω_def, I₁_def, I₂ω_def, I₂_def,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (h2ValueL u.snd), real_inner_comm (h2DerivL u.snd),
    real_inner_comm (h2SecondDerivL u.snd)]
  ring

theorem Bω_symm (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω u w = Bω a b c a₂ b₂ c₂ ω w u := by
  rw [Bω_def, Bω_def,
    real_inner_comm (h2ValueL u.fst), real_inner_comm (h2DerivL u.fst),
    real_inner_comm (h2SecondDerivL u.fst), real_inner_comm (h2ValueL u.snd),
    real_inner_comm (h2DerivL u.snd), real_inner_comm (h2SecondDerivL u.snd),
    real_inner_comm (h2ValueL u.fst) (h2ValueL w.snd),
    real_inner_comm (h2ValueL u.snd) (h2ValueL w.fst),
    real_inner_comm (h2DerivL u.fst) (h2DerivL w.snd),
    real_inner_comm (h2DerivL u.snd) (h2DerivL w.fst),
    real_inner_comm (h2SecondDerivL u.fst) (h2SecondDerivL w.snd),
    real_inner_comm (h2SecondDerivL u.snd) (h2SecondDerivL w.fst)]
  ring

theorem Bω_add_left (a b c a₂ b₂ c₂ ω : ℝ) (u₁ u₂ w : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω (u₁ + u₂) w =
      Bω a b c a₂ b₂ c₂ ω u₁ w + Bω a b c a₂ b₂ c₂ ω u₂ w := by
  rw [Bω_def, Bω_def, Bω_def]
  have hf : (u₁ + u₂).fst = u₁.fst + u₂.fst := rfl
  have hs : (u₁ + u₂).snd = u₁.snd + u₂.snd := rfl
  rw [hf, hs]
  simp only [map_add, inner_add_left]
  ring

theorem Bω_add_right (a b c a₂ b₂ c₂ ω : ℝ) (u w₁ w₂ : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω u (w₁ + w₂) =
      Bω a b c a₂ b₂ c₂ ω u w₁ + Bω a b c a₂ b₂ c₂ ω u w₂ := by
  rw [Bω_symm, Bω_add_left, Bω_symm, Bω_symm _ _ _ _ _ _ _ w₂]

theorem Bω_smul_left (a b c a₂ b₂ c₂ ω t : ℝ) (u w : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω (t • u) w = t * Bω a b c a₂ b₂ c₂ ω u w := by
  rw [Bω_def, Bω_def]
  have hf : (t • u).fst = t • u.fst := rfl
  have hs : (t • u).snd = t • u.snd := rfl
  rw [hf, hs]
  simp only [map_smul, real_inner_smul_left]
  ring

theorem Bω_smul_right (a b c a₂ b₂ c₂ ω t : ℝ) (u w : EnergySpace) :
    Bω a b c a₂ b₂ c₂ ω u (t • w) = t * Bω a b c a₂ b₂ c₂ ω u w := by
  rw [Bω_symm, Bω_smul_left, Bω_symm]

@[simp] theorem I₁_zero (a c a₂ c₂ : ℝ) : I₁ a c a₂ c₂ 0 = 0 := by
  rw [I₁_def]
  change ‖h2ValueL (0 : H2R)‖ ^ 2 - c * ‖h2DerivL (0 : H2R)‖ ^ 2 +
    c₂ * ‖h2SecondDerivL (0 : H2R)‖ ^ 2 + ‖h2ValueL (0 : H2R)‖ ^ 2 -
    a * ‖h2DerivL (0 : H2R)‖ ^ 2 + a₂ * ‖h2SecondDerivL (0 : H2R)‖ ^ 2 = 0
  simp

@[simp] theorem I₂_zero (b b₂ : ℝ) : I₂ b b₂ 0 = 0 := by
  rw [I₂_def]
  change ⟪h2ValueL (0 : H2R), h2ValueL (0 : H2R)⟫_ℝ +
    b * ⟪h2DerivL (0 : H2R), h2DerivL (0 : H2R)⟫_ℝ +
    b₂ * ⟪h2SecondDerivL (0 : H2R), h2SecondDerivL (0 : H2R)⟫_ℝ = 0
  simp

@[simp] theorem I₂ω_zero (b b₂ ω : ℝ) : I₂ω b b₂ ω 0 = 0 := by
  simp [I₂ω_def]

@[simp] theorem Iω_zero (a b c a₂ b₂ c₂ ω : ℝ) : Iω a b c a₂ b₂ c₂ ω 0 = 0 := by
  simp [Iω_def]

theorem I₁_smul (a c a₂ c₂ t : ℝ) (u : EnergySpace) :
    I₁ a c a₂ c₂ (t • u) = t ^ 2 * I₁ a c a₂ c₂ u := by
  rw [I₁_def, I₁_def]
  have hf : (t • u).fst = t • u.fst := rfl
  have hs : (t • u).snd = t • u.snd := rfl
  rw [hf, hs]
  simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem I₂_smul (b b₂ t : ℝ) (u : EnergySpace) :
    I₂ b b₂ (t • u) = t ^ 2 * I₂ b b₂ u := by
  rw [I₂_def, I₂_def]
  have hf : (t • u).fst = t • u.fst := rfl
  have hs : (t • u).snd = t • u.snd := rfl
  rw [hf, hs]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem I₂ω_smul (b b₂ ω t : ℝ) (u : EnergySpace) :
    I₂ω b b₂ ω (t • u) = t ^ 2 * I₂ω b b₂ ω u := by
  rw [I₂ω_def, I₂ω_def, I₂_smul]
  ring

theorem Iω_smul (a b c a₂ b₂ c₂ ω t : ℝ) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω (t • u) = t ^ 2 * Iω a b c a₂ b₂ c₂ ω u := by
  rw [Iω_def, Iω_def, I₁_smul, I₂ω_smul]
  ring

theorem Iω_add (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω (u + w) =
      Iω a b c a₂ b₂ c₂ ω u + 2 * Bω a b c a₂ b₂ c₂ ω u w + Iω a b c a₂ b₂ c₂ ω w := by
  rw [← Bω_self, Bω_add_left, Bω_add_right, Bω_add_right, Bω_self, Bω_self, Bω_symm _ _ _ _ _ _ _ w]
  ring

theorem Iω_sub (a b c a₂ b₂ c₂ ω : ℝ) (u w : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω (u - w) =
      Iω a b c a₂ b₂ c₂ ω u - 2 * Bω a b c a₂ b₂ c₂ ω u w + Iω a b c a₂ b₂ c₂ ω w := by
  have h : u - w = u + (-1 : ℝ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, Iω_add, Bω_smul_right, Iω_smul]
  ring

/-- `I_ω(ψ, v)` split into `I₁(ψ, 0) + I₁(0, v) - 2 ω I₂(ψ, v)`. -/
theorem Iω_eq_I₁_fst_add_I₁_snd_sub (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω u =
      I₁ a c a₂ c₂ (energyMk u.fst 0) + I₁ a c a₂ c₂ (energyMk 0 u.snd) -
        2 * ω * I₂ b b₂ u := by
  rw [Iω_def, I₂ω_def, I₁_def, I₁_def, I₁_def,
    energyMk_fst, energyMk_snd, energyMk_fst, energyMk_snd]
  simp only [map_zero, norm_zero]
  ring

/-! ### Nonlinear Functionals, Action, Nehari Manifold, and Ground States -/

/-- Nonlinear potential energy `K(ψ, v) = ∫_ℝ F(ψ, ψ', v, v') dx`. -/
def K (F : R4 → ℝ) (u : EnergySpace) : ℝ :=
  ∫ x, F (jet1 u x)

theorem K_def (F : R4 → ℝ) (u : EnergySpace) : K F u = ∫ x, F (jet1 u x) := (rfl)

/-- Nonlinear virial functional `N(ψ, v) = ∫_ℝ G(ψ, ψ', v, v') dx`. -/
def N (F : R4 → ℝ) (u : EnergySpace) : ℝ :=
  ∫ x, radialDeriv F (jet1 u x)

theorem N_def (F : R4 → ℝ) (u : EnergySpace) : N F u = ∫ x, radialDeriv F (jet1 u x) := (rfl)

@[simp] theorem K_zero {F : R4 → ℝ} (hF0 : F 0 = 0) : K F 0 = 0 := by
  rw [K_def, integral_congr_ae (jet1_zero_ae.mono fun x hx ↦ by rw [hx, hF0]), integral_zero]

@[simp] theorem N_zero (F : R4 → ℝ) : N F 0 = 0 := by
  rw [N_def, integral_congr_ae (jet1_zero_ae.mono fun x hx ↦ by rw [hx, radialDeriv_zero]),
    integral_zero]

/-- Action functional `J_ω(ψ, v) = (1/2) I_ω(ψ, v) - K(ψ, v)`. -/
def Jω (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) : ℝ :=
  (1 / 2) * Iω a b c a₂ b₂ c₂ ω u - K F u

theorem Jω_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) :
    Jω a b c a₂ b₂ c₂ ω F u = (1 / 2) * Iω a b c a₂ b₂ c₂ ω u - K F u := (rfl)

/-- Nehari constraint functional `P_ω(ψ, v) = I_ω(ψ, v) - N(ψ, v)`. -/
def Pω (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) : ℝ :=
  Iω a b c a₂ b₂ c₂ ω u - N F u

theorem Pω_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) :
    Pω a b c a₂ b₂ c₂ ω F u = Iω a b c a₂ b₂ c₂ ω u - N F u := (rfl)

@[simp] theorem Jω_zero {F : R4 → ℝ} (hF0 : F 0 = 0) (a b c a₂ b₂ c₂ ω : ℝ) :
    Jω a b c a₂ b₂ c₂ ω F 0 = 0 := by
  simp [Jω_def, K_zero hF0]

@[simp] theorem Pω_zero (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) :
    Pω a b c a₂ b₂ c₂ ω F 0 = 0 := by
  simp [Pω_def]

/-- Auxiliary functional `J_{ω,p}(Ψ) = J_ω(Ψ) - (1 / (p + 2)) P_ω(Ψ)`. -/
def Jωp (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (p : ℝ) (u : EnergySpace) : ℝ :=
  Jω a b c a₂ b₂ c₂ ω F u - (1 / (p + 2)) * Pω a b c a₂ b₂ c₂ ω F u

theorem Jωp_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (p : ℝ) (u : EnergySpace) :
    Jωp a b c a₂ b₂ c₂ ω F p u =
      Jω a b c a₂ b₂ c₂ ω F u - (1 / (p + 2)) * Pω a b c a₂ b₂ c₂ ω F u := (rfl)

/-- Algebraic rewriting `J_{ω,p}(u) = (p / (2 (p + 2))) I_ω(u) + (1 / (p + 2)) N(u) - K(u)`. -/
theorem Jωp_eq_split {p : ℝ} (hp : p + 2 ≠ 0) (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ)
    (u : EnergySpace) :
    Jωp a b c a₂ b₂ c₂ ω F p u =
      p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u + (1 / (p + 2)) * N F u - K F u := by
  rw [Jωp_def, Jω_def, Pω_def]
  field_simp [hp]
  ring

/-- On the constraint set `P_ω(u) = 0`, `J_{ω,p}(u) = J_ω(u)`. -/
theorem Jωp_eq_Jω_of_Pω_eq_zero {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p : ℝ} {u : EnergySpace}
    (hP : Pω a b c a₂ b₂ c₂ ω F u = 0) :
    Jωp a b c a₂ b₂ c₂ ω F p u = Jω a b c a₂ b₂ c₂ ω F u := by
  rw [Jωp_def, hP, mul_zero, sub_zero]

/-- Constraint set `M_ω = {u ∈ X : P_ω(u) = 0}`. -/
def constraintManifold (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) : Set EnergySpace :=
  {u : EnergySpace | Pω a b c a₂ b₂ c₂ ω F u = 0}

theorem mem_constraintManifold_iff (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) :
    u ∈ constraintManifold a b c a₂ b₂ c₂ ω F ↔ Pω a b c a₂ b₂ c₂ ω F u = 0 := Iff.rfl

/-- Ground-state energy level `S(ω) = inf {J_ω(u) : u ∈ M_ω \ {0}}`. -/
def Sω (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) : ℝ :=
  sInf (Jω a b c a₂ b₂ c₂ ω F '' (constraintManifold a b c a₂ b₂ c₂ ω F \ {0}))

theorem Sω_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) :
    Sω a b c a₂ b₂ c₂ ω F =
      sInf (Jω a b c a₂ b₂ c₂ ω F '' (constraintManifold a b c a₂ b₂ c₂ ω F \ {0})) := (rfl)

/-- Set of ground states `G_ω = {u ∈ X \ {0} : J_ω(u) = S(ω) ∧ P_ω(u) = 0}`. -/
def groundStateSet (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) : Set EnergySpace :=
  {u : EnergySpace | u ≠ 0 ∧ Jω a b c a₂ b₂ c₂ ω F u = Sω a b c a₂ b₂ c₂ ω F ∧
    Pω a b c a₂ b₂ c₂ ω F u = 0}

theorem mem_groundStateSet_iff (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) :
    u ∈ groundStateSet a b c a₂ b₂ c₂ ω F ↔
      u ≠ 0 ∧ Jω a b c a₂ b₂ c₂ ω F u = Sω a b c a₂ b₂ c₂ ω F ∧
        Pω a b c a₂ b₂ c₂ ω F u = 0 := Iff.rfl

/-- Minimizing sequence for `S(ω)` in `M_ω \ {0}`. -/
def IsMinimizingSeq (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : ℕ → EnergySpace) : Prop :=
  (∀ n, u n ∈ constraintManifold a b c a₂ b₂ c₂ ω F \ {0}) ∧
    Tendsto (fun n ↦ Jω a b c a₂ b₂ c₂ ω F (u n)) atTop (𝓝 (Sω a b c a₂ b₂ c₂ ω F))

theorem isMinimizingSeq_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : ℕ → EnergySpace) :
    IsMinimizingSeq a b c a₂ b₂ c₂ ω F u ↔
      (∀ n, u n ∈ constraintManifold a b c a₂ b₂ c₂ ω F \ {0}) ∧
        Tendsto (fun n ↦ Jω a b c a₂ b₂ c₂ ω F (u n)) atTop (𝓝 (Sω a b c a₂ b₂ c₂ ω F)) :=
  Iff.rfl

/-- A weak traveling-wave solution is a critical point of the action functional `J_ω` on `X`. -/
def IsWeakTravelingWave (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) : Prop :=
  fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u = 0

theorem isWeakTravelingWave_def (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (u : EnergySpace) :
    IsWeakTravelingWave a b c a₂ b₂ c₂ ω F u ↔
      fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u = 0 := Iff.rfl

/-! ### Translation, Energy Measure, and Classical Variational Nonlinearities -/

/-- Spatial translation `(ψ, v) ↦ (ψ(· + y), v(· + y))` on `X = H²(ℝ) × H²(ℝ)`. -/
def translateEnergy (y : ℝ) (u : EnergySpace) : EnergySpace :=
  energyMk (TauCeti.Wkp.translate y 2 u.fst) (TauCeti.Wkp.translate y 2 u.snd)

theorem translateEnergy_def (y : ℝ) (u : EnergySpace) :
    translateEnergy y u =
      energyMk (TauCeti.Wkp.translate y 2 u.fst) (TauCeti.Wkp.translate y 2 u.snd) := (rfl)

theorem translateEnergy_fst (y : ℝ) (u : EnergySpace) :
    (translateEnergy y u).fst = TauCeti.Wkp.translate y 2 u.fst := (rfl)

theorem translateEnergy_snd (y : ℝ) (u : EnergySpace) :
    (translateEnergy y u).snd = TauCeti.Wkp.translate y 2 u.snd := (rfl)

/-- Nonnegative Borel measure `ν(A) = ∫_A ρ(ψ, v) dx` used in Lions's concentration-compactness
principle. -/
def energyMeasure (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (rhoDensity a b c a₂ b₂ c₂ ω u x))

theorem energyMeasure_def (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    energyMeasure a b c a₂ b₂ c₂ ω u =
      (volume : Measure ℝ).withDensity
        (fun x ↦ ENNReal.ofReal (rhoDensity a b c a₂ b₂ c₂ ω u x)) := (rfl)

/-- First variational Euler–Lagrange nonlinearity
`H₁(q, r, z, s, t, w) = F_q - r F_{qr} - z F_{rr} - t F_{sr} - w F_{tr}`. -/
def H1Var (F : R4 → ℝ) (q r z s t w : ℝ) : ℝ :=
  let x : R4 := WithLp.toLp 2 ![q, r, s, t]
  fderiv ℝ F x (eR4 0) - r * fderiv ℝ (fderiv ℝ F) x (eR4 0) (eR4 1) -
    z * fderiv ℝ (fderiv ℝ F) x (eR4 1) (eR4 1) -
    t * fderiv ℝ (fderiv ℝ F) x (eR4 2) (eR4 1) -
    w * fderiv ℝ (fderiv ℝ F) x (eR4 3) (eR4 1)

/-- Second variational Euler–Lagrange nonlinearity
`H₂(q, r, z, s, t, w) = F_s - r F_{qt} - z F_{rt} - t F_{st} - w F_{tt}`. -/
def H2Var (F : R4 → ℝ) (q r z s t w : ℝ) : ℝ :=
  let x : R4 := WithLp.toLp 2 ![q, r, s, t]
  fderiv ℝ F x (eR4 2) - r * fderiv ℝ (fderiv ℝ F) x (eR4 0) (eR4 3) -
    z * fderiv ℝ (fderiv ℝ F) x (eR4 1) (eR4 3) -
    t * fderiv ℝ (fderiv ℝ F) x (eR4 2) (eR4 3) -
    w * fderiv ℝ (fderiv ℝ F) x (eR4 3) (eR4 3)

theorem H1Var_def (F : R4 → ℝ) (q r z s t w : ℝ) :
    H1Var F q r z s t w =
      let x : R4 := WithLp.toLp 2 ![q, r, s, t]
      fderiv ℝ F x (eR4 0) - r * fderiv ℝ (fderiv ℝ F) x (eR4 0) (eR4 1) -
        z * fderiv ℝ (fderiv ℝ F) x (eR4 1) (eR4 1) -
        t * fderiv ℝ (fderiv ℝ F) x (eR4 2) (eR4 1) -
        w * fderiv ℝ (fderiv ℝ F) x (eR4 3) (eR4 1) := (rfl)

theorem H2Var_def (F : R4 → ℝ) (q r z s t w : ℝ) :
    H2Var F q r z s t w =
      let x : R4 := WithLp.toLp 2 ![q, r, s, t]
      fderiv ℝ F x (eR4 2) - r * fderiv ℝ (fderiv ℝ F) x (eR4 0) (eR4 3) -
        z * fderiv ℝ (fderiv ℝ F) x (eR4 1) (eR4 3) -
        t * fderiv ℝ (fderiv ℝ F) x (eR4 2) (eR4 3) -
        w * fderiv ℝ (fderiv ℝ F) x (eR4 3) (eR4 3) := (rfl)

end Papers.arxiv_2502_15106
