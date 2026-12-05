module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2510_20398.SaddlePoint

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regularized Fermionic Saddle Branches and Erratum 4 (`eq:QFbelow`–`eq:QFabove`)

This module formalizes the regularized fermionic Schwinger–Dyson saddle branches
`fermiSaddleReg κ ξ epsTilde` (`κ ∈ Fin 2`) from Section 8.3.3 of Delporte, La Scala,
Sasakura, and Toriumi (`arXiv:2510.20398v1`) under the standard Lean axioms, including the
exact stationary equations, the free-theory boundary limit `(ξ, ε̃) → (0⁺, 0⁺)`, the
subcritical/critical limit `0 < ξ ≤ 1 / 4`, and the supercritical limit `ξ > 1 / 4` resolving
the branch-label swap of `eq:QFabove` (Erratum 4).

## Main declarations

* `Papers.arxiv_2510_20398.fermiSaddleReg`: regularized fermionic saddle branch `Q^F_κ(ξ, ε̃)`.
* `Papers.arxiv_2510_20398.fermiSaddleReg_stationary`: slit-plane membership and exact
  stationary equation `-ξ Q^F_κ + 1 - (Q^F_κ)⁻¹ + i s_κ √ε̃ = 0`.
* `Papers.arxiv_2510_20398.tendsto_fermiSaddleReg_zero`: free-theory limit `Q^F_κ → 1` as
  `(ξ, ε̃) → (0⁺, 0⁺)`.
* `Papers.arxiv_2510_20398.tendsto_fermiSaddleReg_subcritical`: convergence to
  `signedSaddle ξ` for `0 < ξ ≤ 1 / 4`.
* `Papers.arxiv_2510_20398.tendsto_fermiSaddleReg_supercritical`: conjugate supercritical
  limits for `ξ > 1 / 4` (Erratum 4).

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.3.3 (`eq:QFbelow`–`eq:QFabove`, `main.tex:1725–1750`).

## Formalization Notes

* `main.tex:1739` (`eq:QFabove`): under `s_1 = 1, s_2 = -1` and the principal square-root branch
  cut along `(-∞, 0]`, `fermiSaddleReg 0 ξ epsTilde → (1 - i √(4 ξ - 1)) / (2 ξ)` and
  `fermiSaddleReg 1 ξ epsTilde → (1 + i √(4 ξ - 1)) / (2 ξ)` as `epsTilde → 0⁺` for `ξ > 1 / 4`,
  swapping the printed labels `Q^F_1` and `Q^F_2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Topology

/-- Regularized fermionic saddle branch `Q^F_κ(ξ, ε̃)` (`main.tex:1730–1731`), with `κ = 0`
corresponding to `s_1 = +1` and `κ = 1` to `s_2 = -1`. -/
def fermiSaddleReg (κ : Fin 2) (ξ epsTilde : ℝ) : ℂ :=
  let w : ℂ := 1 + Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ)
  (w - (w ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ)) / (2 * (ξ : ℂ))

theorem fermiSaddleReg_def (κ : Fin 2) (ξ epsTilde : ℝ) :
    fermiSaddleReg κ ξ epsTilde =
      let w : ℂ := 1 + Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ)
      (w - (w ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ)) / (2 * (ξ : ℂ)) := by rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h : ((z ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2) = z := Complex.cpow_nat_inv_pow z two_ne_zero
  simp [one_div]

private lemma fermiSaddleReg_re_pos (κ : Fin 2) {ξ epsTilde : ℝ} (hξ : 0 < ξ)
    (heps : 0 ≤ epsTilde) : 0 < (fermiSaddleReg κ ξ epsTilde).re := by
  set s : ℝ := if κ = 0 then 1 else -1
  set w : ℂ := 1 + Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ)
  set r : ℂ := (w ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ)
  have hsq : r ^ 2 = w ^ 2 - 4 * (ξ : ℂ) := cpow_half_sq _
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hw_eq : w = (1 : ℝ) + ((s * Real.sqrt epsTilde : ℝ) : ℂ) * Complex.I := by
    dsimp [w, s]
    split_ifs <;> push_cast <;> ring
  have hw2 : w ^ 2 =
      ((1 - epsTilde : ℝ) : ℂ) + ((2 * s * Real.sqrt epsTilde : ℝ) : ℂ) * Complex.I := by
    rw [hw_eq]
    have hsq_e : Real.sqrt epsTilde ^ 2 = epsTilde := Real.sq_sqrt heps
    have hre_id : 1 - s ^ 2 * Real.sqrt epsTilde ^ 2 = 1 - epsTilde := by
      rw [hs_sq, one_mul, hsq_e]
    calc ((1 : ℝ) + ((s * Real.sqrt epsTilde : ℝ) : ℂ) * Complex.I) ^ 2
        = ((1 - s ^ 2 * Real.sqrt epsTilde ^ 2 : ℝ) : ℂ) +
            ((2 * s * Real.sqrt epsTilde : ℝ) : ℂ) * Complex.I := by
          push_cast
          linear_combination (Real.sqrt epsTilde : ℂ) ^ 2 * (s : ℂ) ^ 2 * Complex.I_sq
      _ = ((1 - epsTilde : ℝ) : ℂ) + ((2 * s * Real.sqrt epsTilde : ℝ) : ℂ) * Complex.I := by
          rw [hre_id]
  have hre_sq : r.re ^ 2 - r.im ^ 2 = 1 - epsTilde - 4 * ξ := by
    have h := congrArg Complex.re hsq
    rw [hw2, pow_two, Complex.mul_re] at h
    simpa [← pow_two] using h
  have him_prod : r.re * r.im = s * Real.sqrt epsTilde := by
    have h := congrArg Complex.im hsq
    rw [hw2, pow_two] at h
    simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hr_lt_one : r.re < 1 := by
    by_cases h0 : r.re = 0
    · rw [h0]; exact zero_lt_one
    · have hprod_sq : (r.re * r.im) ^ 2 = epsTilde := by
        rw [him_prod, mul_pow, hs_sq, one_mul, Real.sq_sqrt heps]
      have hid : (r.re ^ 2 - 1) * (r.re ^ 2 + epsTilde) = -(4 * ξ * r.re ^ 2) := by
        nlinarith [hre_sq, hprod_sq]
      have hneg : (r.re ^ 2 - 1) * (r.re ^ 2 + epsTilde) < 0 := by
        have : 0 < 4 * ξ * r.re ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero h0)
        linarith
      have hden_pos : 0 < r.re ^ 2 + epsTilde := by positivity
      have hlt1 : r.re ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (r.re - 1)]
  have hdecomp : fermiSaddleReg κ ξ epsTilde =
      (((1 - r.re) / (2 * ξ) : ℝ) : ℂ) +
        (((s * Real.sqrt epsTilde - r.im) / (2 * ξ) : ℝ) : ℂ) * Complex.I := by
    have hr_eq : r = (r.re : ℂ) + (r.im : ℂ) * Complex.I := (Complex.re_add_im r).symm
    have hξ0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
    rw [fermiSaddleReg_def]
    change (w - r) / (2 * (ξ : ℂ)) = _
    rw [hw_eq]
    conv_lhs => rw [hr_eq]
    push_cast
    field_simp [hξ0]
    ring
  rw [hdecomp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  exact div_pos (sub_pos.mpr hr_lt_one) (by linarith)

/-- Exact stationary equation `-ξ Q^F_κ + 1 - 1 / Q^F_κ + i s_κ √ε̃ = 0` (`main.tex:1728`)
and non-vanishing / slit-plane membership of `fermiSaddleReg κ ξ epsTilde` for `ξ > 0, ε̃ ≥ 0`. -/
theorem fermiSaddleReg_stationary (κ : Fin 2) {ξ epsTilde : ℝ} (hξ : 0 < ξ)
    (heps : 0 ≤ epsTilde) :
    fermiSaddleReg κ ξ epsTilde ∈ Complex.slitPlane ∧
      -(ξ : ℂ) * fermiSaddleReg κ ξ epsTilde + 1 - (fermiSaddleReg κ ξ epsTilde)⁻¹ +
        Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ) = 0 := by
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (fermiSaddleReg_re_pos κ hξ heps))
  refine ⟨hslit, ?_⟩
  have hq0 : fermiSaddleReg κ ξ epsTilde ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hξ0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  set w : ℂ := 1 + Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ)
  set r : ℂ := (w ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ)
  have hsq : r ^ 2 = w ^ 2 - 4 * (ξ : ℂ) := cpow_half_sq _
  have hquad : -(ξ : ℂ) * fermiSaddleReg κ ξ epsTilde ^ 2 + w * fermiSaddleReg κ ξ epsTilde - 1 =
      0 := by
    rw [fermiSaddleReg_def]
    calc -(ξ : ℂ) * ((w - r) / (2 * (ξ : ℂ))) ^ 2 + w * ((w - r) / (2 * (ξ : ℂ))) - 1
        = (w ^ 2 - r ^ 2 - 4 * (ξ : ℂ)) / (4 * (ξ : ℂ)) := by
          field_simp [hξ0]
          ring
      _ = 0 := by rw [hsq]; ring
  field_simp [hq0]
  dsimp [w] at hquad
  linear_combination hquad

/-- Free-theory boundary condition `fermiSaddleReg κ ξ epsTilde → 1` as `(ξ, ε̃) → (0⁺, 0⁺)`. -/
theorem tendsto_fermiSaddleReg_zero (κ : Fin 2) :
    Tendsto (fun p : ℝ × ℝ ↦ fermiSaddleReg κ p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
  let s : ℂ := if κ = 0 then 1 else -1
  have hw : Tendsto
      (fun p : ℝ × ℝ ↦ 1 + Complex.I * s * (Real.sqrt p.2 : ℂ))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
    have hsnd : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hrt : Tendsto (fun p : ℝ × ℝ ↦ (Real.sqrt p.2 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsnd)
      rw [Real.sqrt_zero, Complex.ofReal_zero] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Complex.I * s)).mul hrt)
  have hz : Tendsto
      (fun p : ℝ × ℝ ↦ (1 + Complex.I * s * (Real.sqrt p.2 : ℂ)) ^ 2 - 4 * (p.1 : ℂ))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
    have hfst : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hξ : Tendsto (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hfst
      rw [Complex.ofReal_zero] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    simpa using (hw.pow 2).sub (tendsto_const_nhds.mul hξ)
  have hr : Tendsto
      (fun p : ℝ × ℝ ↦
        ((1 + Complex.I * s * (Real.sqrt p.2 : ℂ)) ^ 2 - 4 * (p.1 : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
    simpa using hz.cpow tendsto_const_nhds (by simp)
  have hquot : Tendsto
      (fun p : ℝ × ℝ ↦ (2 : ℂ) /
        ((1 + Complex.I * s * (Real.sqrt p.2 : ℂ)) +
          ((1 + Complex.I * s * (Real.sqrt p.2 : ℂ)) ^ 2 - 4 * (p.1 : ℂ)) ^ (1 / 2 : ℂ)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := (2 : ℂ))).div (hw.add hr) (by norm_num)
    rw [show (2 : ℂ) / (1 + 1) = 1 by norm_num] at hdiv
    exact hdiv.congr fun _ ↦ by simp only [Pi.div_apply]
  refine hquot.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  have hp1 : 0 < p.1 := hp.1
  have hξ0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp1)
  set w : ℂ := 1 + Complex.I * s * (Real.sqrt p.2 : ℂ)
  set r : ℂ := (w ^ 2 - 4 * (p.1 : ℂ)) ^ (1 / 2 : ℂ)
  have hmul : (w - r) * (w + r) = 4 * (p.1 : ℂ) := by
    calc (w - r) * (w + r) = w ^ 2 - r ^ 2 := by ring
      _ = 4 * (p.1 : ℂ) := by rw [cpow_half_sq]; ring
  have hne : w + r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hξ0 (by linear_combination -hmul / 4)
  change 2 / (w + r) = fermiSaddleReg κ p.1 p.2
  rw [fermiSaddleReg_def]
  field_simp [hne, hξ0]
  linear_combination -hmul

/-- Subcritical and critical limit (`0 < ξ ≤ 1 / 4`): `fermiSaddleReg κ ξ epsTilde →
signedSaddle ξ` as `epsTilde → 0⁺` (`eq:QFbelow`). -/
theorem tendsto_fermiSaddleReg_subcritical (κ : Fin 2) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : ξ ≤ 1 / 4) :
    Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg κ ξ epsTilde) (𝓝[>] 0)
      (𝓝 (signedSaddle ξ)) := by
  let s : ℂ := if κ = 0 then 1 else -1
  have hw : Tendsto (fun t : ℝ ↦ 1 + Complex.I * s * (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        Real.continuous_sqrt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds |>.trans
        (by simp [Real.sqrt_zero])
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Complex.I * s)).mul hrt)
  have hz : Tendsto
      (fun t : ℝ ↦ (1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ))
      (𝓝[>] 0) (𝓝 (1 - 4 * (ξ : ℂ))) := by
    simpa using (hw.pow 2).sub tendsto_const_nhds
  have hr : Tendsto
      (fun t : ℝ ↦ ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (sqrtOneSub (4 * ξ))) := by
    rcases lt_or_eq_of_le hξ with hlt | rfl
    · have hslit : 1 - 4 * (ξ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      rw [sqrtOneSub_eq_cpow]
      simpa using hz.cpow tendsto_const_nhds hslit
    · have h14 : (1 - 4 * ((1 / 4 : ℝ) : ℂ)) = 0 := by norm_num
      rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, sqrtOneSub_of_le_one (le_refl _),
        sub_self, Real.sqrt_zero, Complex.ofReal_zero]
      rw [h14] at hz
      have hnorm : Tendsto
          (fun t : ℝ ↦
            ‖((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * ((1 / 4 : ℝ) : ℂ)) ^
              (1 / 2 : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
        have hnz : Tendsto
            (fun t : ℝ ↦
              ‖(1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * ((1 / 4 : ℝ) : ℂ)‖ ^
                (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          have h0 := (hz.norm).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          simpa using h0
        refine hnz.congr fun t ↦ ?_
        rw [← Complex.norm_cpow_real]
        norm_num
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  rw [signedSaddle_def]
  exact ((hw.sub hr).div_const (2 * (ξ : ℂ))).congr fun _ ↦ (fermiSaddleReg_def _ _ _).symm

/-- Supercritical limit (`1 / 4 < ξ`) and Erratum 4 (`eq:QFabove`, `main.tex:1739`):
under `s_1 = +1` (`κ = 0`) and `s_2 = -1` (`κ = 1`), as `epsTilde → 0⁺`,
`fermiSaddleReg 0 ξ epsTilde → (1 - i √(4 ξ - 1)) / (2 ξ) = signedSaddle ξ` and
`fermiSaddleReg 1 ξ epsTilde → (1 + i √(4 ξ - 1)) / (2 ξ) = star (signedSaddle ξ)`. -/
theorem tendsto_fermiSaddleReg_supercritical (κ : Fin 2) {ξ : ℝ} (hξ : 1 / 4 < ξ) :
    Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg κ ξ epsTilde) (𝓝[>] 0)
      (𝓝 (if κ = 0 then (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ))
          else (1 + Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)))) := by
  let s : ℂ := if κ = 0 then 1 else -1
  have hw : Tendsto (fun t : ℝ ↦ 1 + Complex.I * s * (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        Real.continuous_sqrt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).trans
        (by simp [Real.sqrt_zero])
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Complex.I * s)).mul hrt)
  have hz : Tendsto
      (fun t : ℝ ↦ (1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ))
      (𝓝[>] 0) (𝓝 (((1 - 4 * ξ : ℝ) : ℂ))) := by
    have hlim : (1 : ℂ) ^ 2 - 4 * (ξ : ℂ) = ((1 - 4 * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [← hlim]
    exact (hw.pow 2).sub tendsto_const_nhds
  have hre : (((1 - 4 * ξ : ℝ) : ℂ)).re < 0 := by
    rw [Complex.ofReal_re]
    linarith
  have him : (((1 - 4 * ξ : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  have hnorm_lim : Real.log ‖((1 - 4 * ξ : ℝ) : ℂ)‖ = Real.log (4 * ξ - 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring_nf
  have hcpow_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ) =
        Complex.exp (Complex.log ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) *
          (1 / 2 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine Complex.cpow_def_of_ne_zero ?_ _
    intro h0
    have him0 : ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im = 0 := by
      rw [h0, Complex.zero_im]
    have him_val : ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im =
        (if κ = 0 then (1 : ℝ) else -1) * (2 * Real.sqrt t) := by
      dsimp [s]
      fin_cases κ <;> simp [pow_two] <;> ring
    rw [him_val] at him0
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    fin_cases κ <;> simp at him0 <;> linarith
  have hexp_half_log : Real.exp (Real.log (4 * ξ - 1) / 2) = Real.sqrt (4 * ξ - 1) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), mul_comm, ← div_eq_mul_one_div]
  have hexp_half : ∀ sign : ℝ,
      Complex.exp (((Real.log (4 * ξ - 1) : ℂ) + (sign * Real.pi : ℝ) * Complex.I) *
          (1 / 2 : ℂ)) =
        (Real.sqrt (4 * ξ - 1) : ℂ) *
          ((Real.cos (sign * Real.pi / 2) : ℂ) +
            (Real.sin (sign * Real.pi / 2) : ℂ) * Complex.I) := by
    intro sign
    have hsplit : ((Real.log (4 * ξ - 1) : ℂ) + (sign * Real.pi : ℝ) * Complex.I) *
          (1 / 2 : ℂ) =
        ((Real.log (4 * ξ - 1) / 2 : ℝ) : ℂ) + ((sign * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, hexp_half_log,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  fin_cases κ
  · simp only [Fin.isValue]
    change Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 0 ξ epsTilde) (𝓝[>] 0)
      (𝓝 ((1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ))))
    have hz_in : Tendsto
        (fun t : ℝ ↦ (1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ))
        (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] ((1 - 4 * ξ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have him_val : ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im =
          2 * Real.sqrt t := by
        dsimp [s]
        simp [pow_two]
        ring
      change 0 ≤ ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im
      rw [him_val]
      positivity
    have hlog :=
      (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hz_in
    rw [hnorm_lim] at hlog
    have hr_exp : Tendsto
        (fun t : ℝ ↦
          Complex.exp (Complex.log ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) *
            (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 (Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ))) := by
      have hlim_eq : Complex.exp (((Real.log (4 * ξ - 1) : ℂ) + Real.pi * Complex.I) *
          (1 / 2 : ℂ)) = Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ) := by
        have hex := hexp_half 1
        simp only [one_mul] at hex
        have hcs : (Real.cos (Real.pi / 2) : ℂ) + (Real.sin (Real.pi / 2) : ℂ) * Complex.I =
            Complex.I := by
          rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        rw [hcs] at hex
        simpa [mul_comm] using hex
      rw [← hlim_eq]
      exact Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul tendsto_const_nhds)
    have hr : Tendsto
        (fun t : ℝ ↦
          ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[>] 0) (𝓝 (Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ))) :=
      hr_exp.congr' (hcpow_eq.mono fun _ h ↦ h.symm)
    exact ((hw.sub hr).div_const (2 * (ξ : ℂ))).congr fun _ ↦ (fermiSaddleReg_def _ _ _).symm
  · have hne0 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [hne0, ↓reduceIte]
    have hz_in : Tendsto
        (fun t : ℝ ↦ (1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ))
        (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] ((1 - 4 * ξ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have him_val : ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im =
          -(2 * Real.sqrt t) := by
        dsimp [s]
        simp [pow_two]
        ring
      change ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)).im < 0
      rw [him_val]
      have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      linarith
    have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hz_in
    rw [hnorm_lim] at hlog
    have hr_exp : Tendsto
        (fun t : ℝ ↦
          Complex.exp (Complex.log ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) *
            (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 (-(Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)))) := by
      have hlim_eq : Complex.exp (((Real.log (4 * ξ - 1) : ℂ) - Real.pi * Complex.I) *
          (1 / 2 : ℂ)) = -(Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) := by
        have hex := hexp_half (-1)
        have hcs : (Real.cos ((-1 : ℝ) * Real.pi / 2) : ℂ) +
            (Real.sin ((-1 : ℝ) * Real.pi / 2) : ℂ) * Complex.I = -Complex.I := by
          rw [show (-1 : ℝ) * Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
            Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
          simp
        rw [hcs] at hex
        calc Complex.exp (((Real.log (4 * ξ - 1) : ℂ) - Real.pi * Complex.I) * (1 / 2 : ℂ))
            = Complex.exp (((Real.log (4 * ξ - 1) : ℂ) +
                ((-1 : ℝ) * Real.pi : ℝ) * Complex.I) * (1 / 2 : ℂ)) := by
              push_cast; ring_nf
          _ = (Real.sqrt (4 * ξ - 1) : ℂ) * (-Complex.I) := hex
          _ = -(Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) := by ring
      rw [← hlim_eq]
      exact Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul tendsto_const_nhds)
    have hr : Tendsto
        (fun t : ℝ ↦
          ((1 + Complex.I * s * (Real.sqrt t : ℂ)) ^ 2 - 4 * (ξ : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[>] 0) (𝓝 (-(Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)))) :=
      hr_exp.congr' (hcpow_eq.mono fun _ h ↦ h.symm)
    have hsub : (1 - -(Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ))) / (2 * (ξ : ℂ)) =
        (1 + Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)) := by ring
    rw [← hsub]
    exact ((hw.sub hr).div_const (2 * (ξ : ℂ))).congr fun _ ↦ (fermiSaddleReg_def _ _ _).symm

end Papers.arxiv_2510_20398
