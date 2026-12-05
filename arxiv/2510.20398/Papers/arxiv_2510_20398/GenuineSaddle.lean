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
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2510_20398.GenuineBosonSaddle
public import Papers.arxiv_2510_20398.GenuineFermiSaddle
public import Papers.arxiv_2510_20398.SaddlePoint

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Genuine Effective Action and Half-Supersymmetry Cancellation (`eq:nseffq`, `eq:nh`)

This module formalizes the genuine Schwinger–Dyson effective action `genuineEffAction`, its
free-theory normalization `genuineEffActionZero`, and the half-supersymmetry cancellation theorem
showing that the normalized regularized effective action along the regularized fermionic and
bosonic saddle branches converges as `(ε, ε̃) → (0⁺, 0⁺)` to
`Re[signedEffAction ξ (signedSaddle ξ)]` for all `ξ > 0` (including the critical point
`ξ = 1 / 4`), from Sections 8.3.2 and 8.3.5 of Delporte, La Scala, Sasakura, and Toriumi
(`arXiv:2510.20398v1`) under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_20398.genuineEffAction`: genuine Schwinger–Dyson effective action
  `S^{eff}(Q^B, Q^F)`.
* `Papers.arxiv_2510_20398.genuineEffActionZero`,
  `Papers.arxiv_2510_20398.genuineEffActionZero_eq`: free-theory normalization `S^{eff}_0` and
  its closed value `N p (1 - log 2)`.
* `Papers.arxiv_2510_20398.tendsto_genuineEffAction_half_susy`: joint `(ε, ε̃) → (0⁺, 0⁺)`
  half-supersymmetry cancellation theorem for all `ξ > 0`.
* `Papers.arxiv_2510_20398.tendsto_genuineEffAction_half_susy_critical`: critical-point
  specialization at `ξ = 1 / 4`.

## Source correspondence

* `arXiv:2510.20398v1`, Sections 8.3.2 and 8.3.5 (`eq:nseffq`, `eq:qatzero`, `eq:nzlarge`,
  `eq:nzperpexp`, `eq:nh`, `main.tex:1683–1724, 1784–1812`).

## Formalization Notes

None (see `GenuineFermiSaddle.lean` for Erratum 4 on `eq:QFabove`, `main.tex:1739`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Topology

/-- Genuine Schwinger–Dyson effective action `S^{eff}(Q^B, Q^F)` (`eq:nseffq`,
`main.tex:1683–1691`). -/
def genuineEffAction (N p : ℕ) (ξ eps epsTilde : ℝ) (QB1 QB2 QB3 QF1 QF2 : ℂ) : ℂ :=
  ((N : ℂ) * (p : ℂ)) *
    ((-(ξ : ℂ) / 2 * QF1 ^ 2 + QF1 - Complex.log QF1 +
        Complex.I * (Real.sqrt epsTilde : ℂ) * QF1) +
      (-(ξ : ℂ) / 2 * QF2 ^ 2 + QF2 - Complex.log QF2 -
        Complex.I * (Real.sqrt epsTilde : ℂ) * QF2) -
      2 * (ξ : ℂ) * (QB1 * QB3 + QB2 ^ 2) - QB1 + 2 * Complex.I * QB2 - (eps : ℂ) * QB3 +
      (1 / 2 : ℂ) * Complex.log (QB1 * QB3 - QB2 ^ 2))

theorem genuineEffAction_def (N p : ℕ) (ξ eps epsTilde : ℝ) (QB1 QB2 QB3 QF1 QF2 : ℂ) :
    genuineEffAction N p ξ eps epsTilde QB1 QB2 QB3 QF1 QF2 =
      ((N : ℂ) * (p : ℂ)) *
        ((-(ξ : ℂ) / 2 * QF1 ^ 2 + QF1 - Complex.log QF1 +
            Complex.I * (Real.sqrt epsTilde : ℂ) * QF1) +
          (-(ξ : ℂ) / 2 * QF2 ^ 2 + QF2 - Complex.log QF2 -
            Complex.I * (Real.sqrt epsTilde : ℂ) * QF2) -
          2 * (ξ : ℂ) * (QB1 * QB3 + QB2 ^ 2) - QB1 + 2 * Complex.I * QB2 - (eps : ℂ) * QB3 +
          (1 / 2 : ℂ) * Complex.log (QB1 * QB3 - QB2 ^ 2)) := by rfl

/-- Free-theory normalization constant `S^{eff}_0` at `ξ = ε = ε̃ = 0`,
`(Q^B_1, Q^B_2, Q^B_3) = (0, i/2, 1/2)`, `Q^F_κ = 1` (`eq:qatzero`, `eq:nzlarge`). -/
def genuineEffActionZero (N p : ℕ) : ℂ :=
  genuineEffAction N p 0 0 0 0 (Complex.I / 2) (1 / 2) 1 1

theorem genuineEffActionZero_def (N p : ℕ) :
    genuineEffActionZero N p =
      genuineEffAction N p 0 0 0 0 (Complex.I / 2) (1 / 2) 1 1 := by rfl

/-- Closed value `genuineEffActionZero N p = N p (1 - log 2)`. -/
theorem genuineEffActionZero_eq (N p : ℕ) :
    genuineEffActionZero N p = (N : ℂ) * (p : ℂ) * (1 - (Real.log 2 : ℂ)) := by
  rw [genuineEffActionZero_def, genuineEffAction_def]
  have hlog :
      Complex.log (0 * (1 / 2 : ℂ) - (Complex.I / 2) ^ 2) = -(2 * (Real.log 2 : ℂ)) := by
    have hval : 0 * (1 / 2 : ℂ) - (Complex.I / 2) ^ 2 = ((4⁻¹ : ℝ) : ℂ) := by
      calc 0 * (1 / 2 : ℂ) - (Complex.I / 2) ^ 2 = -((Complex.I ^ 2) / 4) := by ring
        _ = 1 / 4 := by rw [Complex.I_sq]; ring
        _ = ((4⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hval, ← Complex.ofReal_log (by positivity), Real.log_inv, h4]
    push_cast
    ring
  rw [hlog]
  have hI : 2 * Complex.I * (Complex.I / 2) = -1 := by
    rw [← mul_div_assoc, mul_assoc, ← pow_two, Complex.I_sq]
    norm_num
  simp only [Complex.ofReal_zero, Real.sqrt_zero, Complex.log_one]
  linear_combination (N : ℂ) * (p : ℂ) * hI

private lemma fermiPart_limit_subcritical (κ : Fin 2) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : ξ ≤ 1 / 4) :
    Tendsto
      (fun epsTilde : ℝ ↦
        -(ξ : ℂ) / 2 * fermiSaddleReg κ ξ epsTilde ^ 2 + fermiSaddleReg κ ξ epsTilde -
          Complex.log (fermiSaddleReg κ ξ epsTilde) +
          Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ) *
            fermiSaddleReg κ ξ epsTilde)
      (𝓝[>] 0) (𝓝 (signedEffAction ξ (signedSaddle ξ) + 1)) := by
  have hQ := tendsto_fermiSaddleReg_subcritical κ hξ0 hξ
  have hslit : signedSaddle ξ ∈ Complex.slitPlane := signedSaddle_mem_slitPlane hξ0
  have hlog := hQ.clog hslit
  have hrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      Real.continuous_sqrt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).trans
      (by simp [Real.sqrt_zero])
  have hreg : Tendsto
      (fun t : ℝ ↦ Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt t : ℂ) *
        fermiSaddleReg κ ξ t)
      (𝓝[>] 0) (𝓝 0) := by
    have h :=
      (tendsto_const_nhds (x := Complex.I * if κ = 0 then (1 : ℂ) else -1).mul hrt).mul hQ
    rwa [mul_zero, zero_mul] at h
  have hcomb :=
    ((((tendsto_const_nhds (x := -(ξ : ℂ) / 2)).mul (hQ.pow 2)).add hQ).sub hlog).add hreg
  rw [add_zero] at hcomb
  rw [signedEffAction_def, sub_add_cancel]
  exact hcomb

private lemma fermiPart_limit_supercritical (κ : Fin 2) {ξ : ℝ} (hξ : 1 / 4 < ξ) :
    let q : ℂ := if κ = 0 then signedSaddle ξ else star (signedSaddle ξ)
    Tendsto
      (fun epsTilde : ℝ ↦
        -(ξ : ℂ) / 2 * fermiSaddleReg κ ξ epsTilde ^ 2 + fermiSaddleReg κ ξ epsTilde -
          Complex.log (fermiSaddleReg κ ξ epsTilde) +
          Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt epsTilde : ℂ) *
            fermiSaddleReg κ ξ epsTilde)
      (𝓝[>] 0) (𝓝 (signedEffAction ξ q + 1)) := by
  intro q
  have hξ0 : 0 < ξ := by linarith
  have hQ0 := tendsto_fermiSaddleReg_supercritical κ hξ
  have hq_eq : q =
      (if κ = 0 then (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ))
       else (1 + Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ))) := by
    dsimp [q]
    rw [signedSaddle_eq_supercritical hξ]
    by_cases hκ : κ = 0
    · subst hκ
      simp
    · have hκ1 : κ = 1 := by fin_cases κ <;> [exact absurd rfl hκ; rfl]
      subst hκ1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      change starRingEnd ℂ ((1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ))) = _
      rw [map_div₀, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_mul, Complex.conj_ofReal, map_ofNat]
      ring
  rw [← hq_eq] at hQ0
  have hq_re_pos : 0 < q.re := by
    dsimp [q]
    split_ifs
    · exact signedSaddle_re_pos hξ0
    · simpa using signedSaddle_re_pos hξ0
  have hslit : q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hq_re_pos)
  have hlog := hQ0.clog hslit
  have hrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      Real.continuous_sqrt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).trans
      (by simp [Real.sqrt_zero])
  have hreg : Tendsto
      (fun t : ℝ ↦ Complex.I * (if κ = 0 then (1 : ℂ) else -1) * (Real.sqrt t : ℂ) *
        fermiSaddleReg κ ξ t)
      (𝓝[>] 0) (𝓝 0) := by
    have h :=
      (tendsto_const_nhds (x := Complex.I * if κ = 0 then (1 : ℂ) else -1).mul hrt).mul hQ0
    rwa [mul_zero, zero_mul] at h
  have hcomb :=
    ((((tendsto_const_nhds (x := -(ξ : ℂ) / 2)).mul (hQ0.pow 2)).add hQ0).sub hlog).add hreg
  rw [add_zero] at hcomb
  rw [signedEffAction_def, sub_add_cancel]
  exact hcomb

private lemma signedEffAction_star_eq {ξ : ℝ} (hξ : 0 < ξ) :
    signedEffAction ξ (star (signedSaddle ξ)) = star (signedEffAction ξ (signedSaddle ξ)) := by
  have hre : 0 < (signedSaddle ξ).re := signedSaddle_re_pos hξ
  have harg : (signedSaddle ξ).arg ≠ Real.pi := by
    intro hpi
    have hlt := Complex.arg_eq_pi_iff.mp hpi
    linarith
  rw [signedEffAction_def, signedEffAction_def]
  change -(ξ : ℂ) / 2 * (starRingEnd ℂ (signedSaddle ξ)) ^ 2 +
      starRingEnd ℂ (signedSaddle ξ) - Complex.log (starRingEnd ℂ (signedSaddle ξ)) - 1 =
    starRingEnd ℂ (-(ξ : ℂ) / 2 * signedSaddle ξ ^ 2 + signedSaddle ξ -
      Complex.log (signedSaddle ξ) - 1)
  rw [Complex.log_conj _ harg]
  simp only [map_sub, map_add, map_mul, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
    map_ofNat, map_one]

/-- Half-supersymmetry cancellation (`eq:nzperpexp`, `eq:nh`, `main.tex:1790–1801`) for all
`ξ > 0`: the normalized regularized effective action `(S^{eff}(Q^{reg}) - S^{eff}_0) / (N p)`
converges as `(ε, ε̃) → (0⁺, 0⁺)` to `Re[s^{eff}(ξ, signedSaddle ξ)]`, with the bosonic sector
cancelling half of the fermionic contribution. -/
theorem tendsto_genuineEffAction_half_susy {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto
      (fun r : ℝ × ℝ ↦
        (genuineEffAction N p ξ r.1 r.2 (bosonQB1Reg ξ r.1) (bosonQB2Reg ξ r.1)
            (bosonQB3Reg ξ r.1) (fermiSaddleReg 0 ξ r.2) (fermiSaddleReg 1 ξ r.2) -
          genuineEffActionZero N p) / ((N : ℂ) * (p : ℂ)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (((signedEffAction ξ (signedSaddle ξ)).re : ℝ) : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hb := (tendsto_bosonPart hξ).comp (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hdiv_eq : ∀ r : ℝ × ℝ,
      (genuineEffAction N p ξ r.1 r.2 (bosonQB1Reg ξ r.1) (bosonQB2Reg ξ r.1)
          (bosonQB3Reg ξ r.1) (fermiSaddleReg 0 ξ r.2) (fermiSaddleReg 1 ξ r.2) -
        genuineEffActionZero N p) / ((N : ℂ) * (p : ℂ)) =
      ((-(ξ : ℂ) / 2 * fermiSaddleReg 0 ξ r.2 ^ 2 + fermiSaddleReg 0 ξ r.2 -
          Complex.log (fermiSaddleReg 0 ξ r.2) +
          Complex.I * 1 * (Real.sqrt r.2 : ℂ) * fermiSaddleReg 0 ξ r.2) +
        (-(ξ : ℂ) / 2 * fermiSaddleReg 1 ξ r.2 ^ 2 + fermiSaddleReg 1 ξ r.2 -
          Complex.log (fermiSaddleReg 1 ξ r.2) +
          Complex.I * (-1) * (Real.sqrt r.2 : ℂ) * fermiSaddleReg 1 ξ r.2) +
        (-2 * (ξ : ℂ) * (bosonQB1Reg ξ r.1 * bosonQB3Reg ξ r.1 + bosonQB2Reg ξ r.1 ^ 2) -
          bosonQB1Reg ξ r.1 + 2 * Complex.I * bosonQB2Reg ξ r.1 -
          (r.1 : ℂ) * bosonQB3Reg ξ r.1 +
          (1 / 2 : ℂ) * Complex.log (bosonQB1Reg ξ r.1 * bosonQB3Reg ξ r.1 -
            bosonQB2Reg ξ r.1 ^ 2))) - (1 - (Real.log 2 : ℂ)) := by
    intro r
    rw [genuineEffAction_def, genuineEffActionZero_eq]
    field_simp [hN0, hp0]
    ring
  simp_rw [hdiv_eq]
  rcases le_or_gt ξ (1 / 4) with hle | hgt
  · have hf0 := (fermiPart_limit_subcritical 0 hξ hle).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    have hf1 := (fermiPart_limit_subcritical 1 hξ hle).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    have hre_sub : ((signedEffAction ξ (signedSaddle ξ)).re : ℂ) =
        signedEffAction ξ (signedSaddle ξ) := by
      set r : ℝ := (1 - Real.sqrt (1 - 4 * ξ)) / (2 * ξ)
      have hpos : 0 < r := by
        have hlt : Real.sqrt (1 - 4 * ξ) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
        exact div_pos (by linarith) (by linarith)
      have hs_eq : signedSaddle ξ = (r : ℂ) := by
        rw [signedSaddle_eq_subcritical hle]
      have hact_eq : signedEffAction ξ (signedSaddle ξ) =
          (((-ξ / 2 * r ^ 2 + r - Real.log r - 1 : ℝ) : ℂ)) := by
        rw [signedEffAction_def, hs_eq, ← Complex.ofReal_log (le_of_lt hpos)]
        push_cast
        ring
      rw [hact_eq, Complex.ofReal_re]
    have h_alg :
        (signedEffAction ξ (signedSaddle ξ) + 1) + (signedEffAction ξ (signedSaddle ξ) + 1) +
          (((-1 / 2 - 1 / (1 + Real.sqrt (1 - 4 * ξ)) -
              Real.log (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ)) -
          (1 - (Real.log 2 : ℂ)) =
          ((signedEffAction ξ (signedSaddle ξ)).re : ℂ) := by
      rw [hre_sub, signedEffAction_def]
      set q := signedSaddle ξ
      have hquad : (ξ : ℂ) * q ^ 2 = q - 1 := by
        have h := signedSaddle_quad (ne_of_gt hξ)
        change q - (ξ : ℂ) * q ^ 2 - 1 = 0 at h
        linear_combination -h
      have hq_real : q = ((2 / (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ) := by
        dsimp [q]
        rw [signedSaddle_eq_subcritical hle]
        have hr_sq : Real.sqrt (1 - 4 * ξ) ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith)
        congr 1
        field_simp [ne_of_gt hξ, show 1 + Real.sqrt (1 - 4 * ξ) ≠ 0 by positivity]
        nlinarith [hr_sq]
      have hlog_q : Complex.log q =
          (Real.log 2 : ℂ) - (Real.log (1 + Real.sqrt (1 - 4 * ξ)) : ℂ) := by
        rw [hq_real, ← Complex.ofReal_log (by positivity),
          Real.log_div two_ne_zero (by positivity)]
        push_cast; rfl
      have hcalc : -(ξ : ℂ) / 2 * q ^ 2 + q - Complex.log q - 1 =
          q / 2 - 1 / 2 - Complex.log q := by linear_combination -(1 / 2 : ℂ) * hquad
      rw [hcalc, hlog_q, hq_real]
      push_cast
      ring
    have htot := (((hf0.add hf1).add hb).sub (tendsto_const_nhds (x := 1 - (Real.log 2 : ℂ))))
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), h_alg] at htot
    simpa using htot
  · have hf0 := (fermiPart_limit_supercritical 0 hgt).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    have hf1 := (fermiPart_limit_supercritical 1 hgt).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    have h_alg :
        (signedEffAction ξ (signedSaddle ξ) + 1) +
            (signedEffAction ξ (star (signedSaddle ξ)) + 1) +
          (((-1 / 2 - 1 / (4 * ξ) - (1 / 2) * Real.log (4 * ξ) : ℝ) : ℂ)) -
          (1 - (Real.log 2 : ℂ)) =
          ((signedEffAction ξ (signedSaddle ξ)).re : ℂ) := by
      have hsum :
          signedEffAction ξ (signedSaddle ξ) + signedEffAction ξ (star (signedSaddle ξ)) =
            2 * ((signedEffAction ξ (signedSaddle ξ)).re : ℂ) := by
        rw [signedEffAction_star_eq hξ, Complex.star_def, Complex.add_conj]
        push_cast
        ring
      set q := signedSaddle ξ
      have hquad : (ξ : ℂ) * q ^ 2 = q - 1 := by
        have h := signedSaddle_quad (ne_of_gt hξ)
        change q - (ξ : ℂ) * q ^ 2 - 1 = 0 at h
        linear_combination -h
      have hq_re : q.re = 1 / (2 * ξ) := by
        dsimp [q]
        rw [signedSaddle_eq_supercritical hgt]
        have : (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)) =
            ((1 / (2 * ξ) : ℝ) : ℂ) +
              ((-(Real.sqrt (4 * ξ - 1) / (2 * ξ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
      have hq_norm : ‖q‖ ^ 2 = 1 / ξ := by
        dsimp [q]
        rw [signedSaddle_eq_supercritical hgt, norm_div, div_pow, ← Complex.normSq_eq_norm_sq]
        have h1 : Complex.normSq (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) = 4 * ξ := by
          rw [show (1 : ℂ) - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ) =
              (1 : ℝ) + ((-Real.sqrt (4 * ξ - 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.normSq_add_mul_I, one_pow, neg_sq, Real.sq_sqrt (by linarith)]
          ring
        have h2 : ‖2 * (ξ : ℂ)‖ ^ 2 = 4 * ξ ^ 2 := by
          rw [show (2 : ℂ) * (ξ : ℂ) = ((2 * ξ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          ring
        rw [h1, h2]
        field_simp [ne_of_gt hξ]
      have hlog_re : (Complex.log q).re = -(1 / 2) * Real.log ξ := by
        rw [Complex.log_re, show ‖q‖ = Real.sqrt (‖q‖ ^ 2) from
          (Real.sqrt_sq (norm_nonneg q)).symm, hq_norm, Real.log_sqrt (by positivity),
          one_div, Real.log_inv]
        ring
      have hre_val : (signedEffAction ξ q).re =
          1 / (4 * ξ) - 1 / 2 + (1 / 2) * Real.log ξ := by
        have hcalc : signedEffAction ξ q = q / 2 - 1 / 2 - Complex.log q := by
          rw [signedEffAction_def]
          linear_combination -(1 / 2 : ℂ) * hquad
        rw [hcalc]
        simp only [Complex.sub_re, Complex.div_ofNat_re, hq_re, Complex.one_re, hlog_re]
        ring
      have hlog4x : Real.log (4 * ξ) = 2 * Real.log 2 + Real.log ξ := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hξ),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hgroup :
          (signedEffAction ξ q + 1) + (signedEffAction ξ (star q) + 1) =
            (signedEffAction ξ q + signedEffAction ξ (star q)) + 2 := by ring
      rw [hgroup, hsum, hre_val, hlog4x]
      push_cast
      ring
    have htot := (((hf0.add hf1).add hb).sub (tendsto_const_nhds (x := 1 - (Real.log 2 : ℂ))))
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at htot
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), h_alg] at htot
    simpa using htot

/-- Critical-point specialization `ξ = 1 / 4` of `tendsto_genuineEffAction_half_susy`. -/
theorem tendsto_genuineEffAction_half_susy_critical {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Tendsto
      (fun r : ℝ × ℝ ↦
        (genuineEffAction N p (1 / 4) r.1 r.2 (bosonQB1Reg (1 / 4) r.1)
            (bosonQB2Reg (1 / 4) r.1) (bosonQB3Reg (1 / 4) r.1)
            (fermiSaddleReg 0 (1 / 4) r.2) (fermiSaddleReg 1 (1 / 4) r.2) -
          genuineEffActionZero N p) / ((N : ℂ) * (p : ℂ)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (((signedEffAction (1 / 4) (signedSaddle (1 / 4))).re : ℝ) : ℂ)) :=
  tendsto_genuineEffAction_half_susy hN hp (by norm_num)

end Papers.arxiv_2510_20398
