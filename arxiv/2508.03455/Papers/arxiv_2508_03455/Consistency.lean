module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03455.CharacteristicEstimates
public import Papers.arxiv_2508_03455.CompositionEstimates
public import Papers.arxiv_2508_03455.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2508_03455.AdvectiveStep
import Papers.arxiv_2508_03455.BellPolynomials
import Papers.arxiv_2508_03455.ConsistencyHelpers
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Consistency Estimates for the Fully Semi-Lagrangian Diffusive Scheme

This module proves the $L^2(\mathbb{T})$, $H^s(\mathbb{T})$-seminorm, $\|\cdot\|_{s,2,*}$, and
weighted $\|\cdot\|_{s,2,\Delta}$ consistency estimates for `truncationError` in Section 3.1 of
`arXiv:2508.03455v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.consistencyConst0`, `consistencyConstS`, `consistencyStarConst`,
  `consistencyWeightedConst`: positive, monotone consistency constants in $(\nu, C_{\Delta 2},
  f, M)$.
* `Papers.arxiv_2508_03455.lpNormT_truncationError_le`: $O(\Delta t)$ consistency in
  $L^2(\mathbb{T})$ without a CFL condition.
* `Papers.arxiv_2508_03455.memPeriodicHs_truncationError`,
  `sobolevSeminormT_truncationError_le`, `hsStarNorm_truncationError_le`,
  `hsWeightedNorm_truncationError_le`: $H^s(\mathbb{T})$ membership and $O(\Delta t)$ consistency in
  $|\cdot|_{s,2}$, $\|\cdot\|_{s,2,*}$, and
  $\|\cdot\|_{s,2,\Delta}$.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Section 3.1, Theorem 1, and Theorem 2.

## Formalization Notes

* In `\label{t0}` (lines 274–288 of `FSL_main.tex`), the printed decomposition reverses the
  sign of $\tau_{h1}^n$, omits $f$ in $\tau_{h2}^n$, prints incorrect coefficients $1/3$ and $6\nu$
  (instead of $1/6$ and $\nu$, with reversed sign on $\tau_{h3}^n$), and prints $-\Delta t/6$ and
  $z^3$ rather than $-\Delta t/12$ and $(b - z)^3$ in $\tau_{h4\pm}^n$. The exact 4th-order Taylor
  decomposition proved here establishes `\label{tau_0}`, and
  `\label{b32}` faithfully.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### 1. Private algebraic bounds -/

private theorem tauH3_poly_le {Cm Cc ν wf M : ℝ} (hCm : 1 ≤ Cm) (hCc : 1 ≤ Cc)
    (hν : 0 ≤ ν) (hwf : 0 ≤ wf) (hM : 0 ≤ M) :
    Cm ^ 2 * Cc ^ 2 * wf ^ 2 * M +
      ((1 / 3 : ℝ) * Cm ^ 3 * Cc ^ 3 * wf ^ 3 + 2 * Cm * Cc * ν * wf) * M ≤
      4 * Cm ^ 4 * Cc ^ 4 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by
  set Q := (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2); have hQ0 : 0 ≤ Q := by positivity
  have ht (i j a b c : ℕ) (hi : i ≤ 4 := by omega) (hj : j ≤ 4 := by omega)
      (ha : a ≤ 2 := by omega) (hb : b ≤ 4 := by omega) (hc : c ≤ 2 := by omega) :
      Cm ^ i * Cc ^ j * (ν ^ a * wf ^ b * M ^ c) ≤ Cm ^ 4 * Cc ^ 4 * Q :=
    mul_le_mul (by gcongr) (monomial_le_quad hwf hM ha hb hc) (by positivity) (by positivity)
  have h1 := ht 2 2 0 2 1; have h2 := ht 3 3 0 3 1; have h3 := ht 1 1 1 1 1
  simp only [pow_zero, pow_one, one_mul] at h1 h2 h3
  have hle : Cm ^ 2 * Cc ^ 2 * wf ^ 2 * M +
      ((1 / 3 : ℝ) * Cm ^ 3 * Cc ^ 3 * wf ^ 3 + 2 * Cm * Cc * ν * wf) * M ≤
      4 * (Cm ^ 4 * Cc ^ 4 * Q) := by
    have h1' : Cm ^ 2 * Cc ^ 2 * wf ^ 2 * M ≤ Cm ^ 4 * Cc ^ 4 * Q := by linarith
    have h2' : Cm ^ 3 * Cc ^ 3 * wf ^ 3 * M ≤ Cm ^ 4 * Cc ^ 4 * Q := by linarith
    have h3' : Cm * Cc * ν * wf * M ≤ Cm ^ 4 * Cc ^ 4 * Q := by linarith
    have h4' : 0 ≤ Cm ^ 4 * Cc ^ 4 * Q := by positivity
    linarith
  exact hle.trans_eq (by dsimp [Q]; ring)

private theorem tauH4_poly_le {Cm Ch Cc ν wf M : ℝ} (hCh : 0 ≤ Ch)
    (hCc : 2 ≤ Cc) (hwf : 0 ≤ wf) (hM : 0 ≤ M) :
    (1 / 12 : ℝ) * (Cm * (8 * Cm ^ 3 * (Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2)) * (4 * (1 + Ch) * M)) ≤
      6 * Cm ^ 4 * (1 + Ch) * Cc ^ 4 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by
  set Q := (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2); have hQ0 : 0 ≤ Q := by positivity
  have hCc4 : 4 ≤ Cc ^ 4 :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hCc 4)
  have ha := monomial_le_quad (ν := ν) hwf hM (a := 0) (b := 4) (c := 1)
    (by omega) (by omega) (by omega)
  have hb := monomial_le_quad (ν := ν) hwf hM (a := 2) (b := 0) (c := 1)
    (by omega) (by omega) (by omega)
  simp only [pow_zero, pow_one, one_mul, mul_one] at ha hb
  have hsum : (Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2) * M ≤ 2 * Cc ^ 4 * Q := by
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Cc ^ 4),
      mul_le_mul hCc4 hb (by positivity) (by positivity)]
  have hQ : 0 ≤ Cm ^ 4 * (1 + Ch) * Cc ^ 4 * Q := by positivity
  calc _ = (8 / 3 : ℝ) * Cm ^ 4 * (1 + Ch) * ((Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2) * M) := by ring
    _ ≤ (8 / 3 : ℝ) * Cm ^ 4 * (1 + Ch) * (2 * Cc ^ 4 * Q) := by gcongr
    _ ≤ 6 * Cm ^ 4 * (1 + Ch) * Cc ^ 4 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by
      linarith [show (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) = Q from rfl]

private theorem consistencyS_sum_le {Cm Ch Cd Cc ν wf M : ℝ} (hCm : 1 ≤ Cm) (hCh : 0 ≤ Ch)
    (hCd : 0 ≤ Cd) (hCc : 1 ≤ Cc) (hν : 0 ≤ ν) (hwf : 0 ≤ wf) :
    (2 * ν * (1 + M ^ 2) + 2 * Cm * (1 + Cd + Cc) * wf * (1 + M ^ 2)) +
      2 * Cm * (1 + Cd) * wf * M ^ 2 +
      4 * Cm ^ 4 * Cc ^ 4 * ((1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)) +
      2 * (6 * Cm ^ 4 * (1 + Ch) * Cc ^ 4 * ((1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2))) ≤
      32 * Cm ^ 4 * (1 + Ch) * (1 + Cd + Cc ^ 4) *
        (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by
  set Q := (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)
  set P := Cm ^ 4 * (1 + Ch) * (1 + Cd + Cc ^ 4) * Q
  have hQ0 : 0 ≤ Q := by positivity
  have hCm4 : Cm ≤ Cm ^ 4 := by simpa using pow_le_pow_right₀ hCm (by omega : 1 ≤ 4)
  have hCc4 : Cc ≤ Cc ^ 4 := by simpa using pow_le_pow_right₀ hCc (by omega : 1 ≤ 4)
  have h1Cm : 1 ≤ Cm ^ 4 := one_le_pow₀ hCm
  have h1Cc4 : 1 ≤ Cc ^ 4 := one_le_pow₀ hCc
  have h1w : (1 : ℝ) ≤ (1 + wf ^ 2) ^ 2 := by nlinarith [sq_nonneg wf]
  have hν1 : ν ≤ 1 + ν ^ 2 := by simpa using pow_le_one_add_sq (x := ν) (k := 1) (by omega)
  have hwf1 : wf ≤ (1 + wf ^ 2) ^ 2 := by
    simpa using pow_le_one_add_sq_sq hwf (k := 1) (by omega)
  have h1Ch : 1 ≤ 1 + Ch := by linarith
  have h1ν : 1 ≤ 1 + ν ^ 2 := by linarith [sq_nonneg ν]
  have hM2 : M ^ 2 ≤ 1 + M ^ 2 := by linarith
  have h1Cd : 1 + Cd ≤ 1 + Cd + Cc ^ 4 := le_add_of_nonneg_right (by positivity)
  have h1a : ν * (1 + M ^ 2) ≤ P := by
    calc ν * (1 + M ^ 2) = 1 * 1 * 1 * (ν * 1 * (1 + M ^ 2)) := by ring
      _ ≤ P := by dsimp [P, Q]; gcongr; linarith
  have h1b : Cm * (1 + Cd + Cc) * wf * (1 + M ^ 2) ≤ P := by
    calc Cm * (1 + Cd + Cc) * wf * (1 + M ^ 2) =
        Cm * 1 * (1 + Cd + Cc) * (1 * wf * (1 + M ^ 2)) := by ring
      _ ≤ P := by dsimp [P, Q]; gcongr
  have h2 : Cm * (1 + Cd) * wf * M ^ 2 ≤ P := by
    calc Cm * (1 + Cd) * wf * M ^ 2 = Cm * 1 * (1 + Cd) * (1 * wf * M ^ 2) := by ring
      _ ≤ P := by dsimp [P, Q]; gcongr
  have h3 : Cm ^ 4 * Cc ^ 4 * Q ≤ P := by
    calc Cm ^ 4 * Cc ^ 4 * Q = Cm ^ 4 * 1 * Cc ^ 4 * Q := by ring
      _ ≤ P := by dsimp [P]; gcongr; linarith
  have h4 : Cm ^ 4 * (1 + Ch) * Cc ^ 4 * Q ≤ P := by dsimp [P]; gcongr; linarith
  have hP0 : 0 ≤ P := by positivity
  have htot : (2 * ν * (1 + M ^ 2) + 2 * Cm * (1 + Cd + Cc) * wf * (1 + M ^ 2)) +
      2 * Cm * (1 + Cd) * wf * M ^ 2 + 4 * Cm ^ 4 * Cc ^ 4 * Q +
      2 * (6 * Cm ^ 4 * (1 + Ch) * Cc ^ 4 * Q) ≤ 32 * P := by linarith
  exact htot.trans_eq (by dsimp [P, Q]; ring)

/-! ### 2. Truncation error decomposition and `tauH2`, `tauH3`, `tauH4` bounds -/

private noncomputable def tauH2 (f : ℝ → ℝ) (uPrev uCurr : UnitAddCircle → ℝ)
    (x : UnitAddCircle) : ℝ := (f (uCurr x) - f (uPrev x)) * periodicDeriv uPrev x

private noncomputable def tauH3 (ν dt : ℝ) (f : ℝ → ℝ) (uPrev uCurr : UnitAddCircle → ℝ)
    (x : UnitAddCircle) : ℝ :=
  dt * (-(1 / 2 : ℝ) * f (uCurr x) ^ 2 * periodicIteratedDeriv 2 uPrev x +
    ((1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x)) * periodicIteratedDeriv 3 uPrev x)

private noncomputable def remIntegrand (ν dt : ℝ) (f : ℝ → ℝ)
    (uPrev uCurr : UnitAddCircle → ℝ) (σ θ : ℝ) (x : UnitAddCircle) : ℝ :=
  (1 - θ) ^ 3 * periodicIteratedDeriv 4 uPrev (approxChar (θ * dt) (f ∘ uCurr) x +
    ((σ * θ * Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle))

private noncomputable def remIntegral (ν dt : ℝ) (f : ℝ → ℝ)
    (uPrev uCurr : UnitAddCircle → ℝ) (σ : ℝ) (x : UnitAddCircle) : ℝ :=
  ∫ θ in (0 : ℝ)..1, remIntegrand ν dt f uPrev uCurr σ θ x

private noncomputable def tauH4 (ν dt : ℝ) (f : ℝ → ℝ)
    (uPrev uCurr : UnitAddCircle → ℝ) (σ : ℝ) (x : UnitAddCircle) : ℝ :=
  -(1 / 12 : ℝ) * dt * (-f (uCurr x) * Real.sqrt dt + σ * Real.sqrt (2 * ν)) ^ 4 *
    remIntegral ν dt f uPrev uCurr σ x

private theorem remArg_eq (ν dt θ σ r : ℝ) (f : ℝ → ℝ) (uCurr : UnitAddCircle → ℝ) :
    approxChar (θ * dt) (f ∘ uCurr) (r : UnitAddCircle) +
      ((σ * θ * Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle) =
      ((r + θ * (-f (periodicLift uCurr r) * dt +
        σ * Real.sqrt 2 * Real.sqrt (ν * dt)) : ℝ) : UnitAddCircle) := by
  simp only [approxChar_apply, Function.comp_apply, periodicLift_apply]
  rw [← AddCircle.coe_sub, ← AddCircle.coe_add]; congr 1; ring

private theorem truncationError_decomp {s q : ℕ} {ν dt T tPrev : ℝ} {f : ℝ → ℝ}
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u) (x : UnitAddCircle) :
    truncationError ν dt f (u tPrev) (u (tPrev + dt)) x =
      tauH1 dt tPrev u x + tauH2 f (u tPrev) (u (tPrev + dt)) x +
        tauH3 ν dt f (u tPrev) (u (tPrev + dt)) x +
        tauH4 ν dt f (u tPrev) (u (tPrev + dt)) 1 x +
        tauH4 ν dt f (u tPrev) (u (tPrev + dt)) (-1) x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [isDiffusiveConservationSolution_iff] at hsol; rw [solutionBochnerRegularity_iff] at hreg
  have hg4 : ContDiff ℝ 4 (periodicLift (u tPrev)) :=
    (contDiff_periodicLift_of_memPeriodicHs (by omega) (hreg.1 tPrev ⟨ht0, by linarith⟩).1).of_le
      (by exact_mod_cast (by omega : 4 ≤ s + 3))
  have hpde := hsol.2 tPrev ⟨ht0, by linarith⟩ (r : UnitAddCircle)
  set uP := u tPrev; set uC := u (tPrev + dt)
  let a : ℝ := -f (uC (r : UnitAddCircle)) * dt
  let b : ℝ := Real.sqrt 2 * Real.sqrt (ν * dt); let δ : ℝ → ℝ := fun σ ↦ a + σ * b
  have hplus : approxChar dt (f ∘ uC) (r : UnitAddCircle) + ((Real.sqrt 2 * Real.sqrt (ν * dt) :
      ℝ) : UnitAddCircle) = ((r + δ 1 : ℝ) : UnitAddCircle) := by
    simpa [δ, a, b, mul_assoc] using remArg_eq ν dt 1 1 r f uC
  have hminus : approxChar dt (f ∘ uC) (r : UnitAddCircle) - ((Real.sqrt 2 * Real.sqrt (ν * dt) :
      ℝ) : UnitAddCircle) = ((r + δ (-1) : ℝ) : UnitAddCircle) := by
    simpa [δ, a, b, sub_eq_add_neg, AddCircle.coe_neg, mul_assoc] using remArg_eq ν dt 1 (-1) r f uC
  have hrem (σ : ℝ) : remIntegral ν dt f uP uC σ (r : UnitAddCircle) =
      ∫ θ in (0 : ℝ)..1, (1 - θ) ^ 3 * iteratedDeriv 4 (periodicLift uP) (r + θ * δ σ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [remIntegrand, remArg_eq, periodicIteratedDeriv_coe, periodicLift_apply]
      congr 2; dsimp only [δ, a, b]; ring
  have hδ_pow (σ : ℝ) : δ σ ^ 4 =
      dt ^ 2 * (-f (uC (r : UnitAddCircle)) * Real.sqrt dt + σ * Real.sqrt (2 * ν)) ^ 4 := by
    have hδ_eq : δ σ = Real.sqrt dt *
        (-f (uC (r : UnitAddCircle)) * Real.sqrt dt + σ * Real.sqrt (2 * ν)) := by
      dsimp only [δ, a, b]
      rw [Real.sqrt_mul hν dt, Real.sqrt_mul zero_le_two ν,
        show Real.sqrt dt * (-f (uC (r : UnitAddCircle)) * Real.sqrt dt +
          σ * (Real.sqrt 2 * Real.sqrt ν)) = -f (uC (r : UnitAddCircle)) * Real.sqrt dt ^ 2 +
            σ * (Real.sqrt 2 * (Real.sqrt ν * Real.sqrt dt)) by ring,
        Real.sq_sqrt hdt0.le]
    rw [hδ_eq, mul_pow, show Real.sqrt dt ^ 4 = (Real.sqrt dt ^ 2) ^ 2 by ring,
      Real.sq_sqrt hdt0.le]
  have ht_p := taylor4_integral_remainder hg4 r (δ 1)
  have ht_m := taylor4_integral_remainder hg4 r (δ (-1))
  rw [← hrem 1, hδ_pow 1] at ht_p; rw [← hrem (-1), hδ_pow (-1)] at ht_m
  simp only [periodicLift_apply, ← periodicDeriv_coe, ← periodicIteratedDeriv_coe] at ht_p ht_m
  have hb2 : b ^ 2 = 2 * ν * dt := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (mul_nonneg hν hdt0.le)]; ring
  have h12 : δ 1 + δ (-1) = 2 * a := by dsimp only [δ]; ring
  have h22 : δ 1 ^ 2 + δ (-1) ^ 2 = 2 * a ^ 2 + 4 * ν * dt := by
    dsimp only [δ]; linear_combination 2 * hb2
  have h32 : δ 1 ^ 3 + δ (-1) ^ 3 = 2 * a ^ 3 + 12 * a * ν * dt := by
    dsimp only [δ]; linear_combination 6 * a * hb2
  have hsum_pm : uP ((r + δ 1 : ℝ) : UnitAddCircle) + uP ((r + δ (-1) : ℝ) : UnitAddCircle) =
      2 * uP ↑r + periodicDeriv uP ↑r * (2 * a) +
      (1 / 2 : ℝ) * periodicIteratedDeriv 2 uP ↑r * (2 * a ^ 2 + 4 * ν * dt) +
      (1 / 6 : ℝ) * periodicIteratedDeriv 3 uP ↑r * (2 * a ^ 3 + 12 * a * ν * dt) +
      (1 / 6 : ℝ) * dt ^ 2 * ((-f (uC ↑r) * Real.sqrt dt + 1 * Real.sqrt (2 * ν)) ^ 4 *
        remIntegral ν dt f uP uC 1 ↑r + (-f (uC ↑r) * Real.sqrt dt +
        (-1 : ℝ) * Real.sqrt (2 * ν)) ^ 4 * remIntegral ν dt f uP uC (-1) ↑r) := by
    linear_combination ht_p + ht_m + periodicDeriv uP ↑r * h12 +
      (1 / 2 : ℝ) * periodicIteratedDeriv 2 uP ↑r * h22 +
      (1 / 6 : ℝ) * periodicIteratedDeriv 3 uP ↑r * h32
  have hdt_eq : deriv (fun τ ↦ u τ ↑r) tPrev =
      ν * periodicIteratedDeriv 2 uP ↑r - f (uP ↑r) * periodicDeriv uP ↑r := by linarith
  rw [truncationError_apply, diffusiveStep_apply, hplus, hminus, add_comm (uP ↑(r + δ (-1))),
    hsum_pm]
  simp only [tauH1_apply, tauH2, tauH3, tauH4, uP, uC, a, hdt_eq]; field_simp [hdt0.ne']; ring

private theorem remIntegral_cont_and_l2_le {s : ℕ} (hs : 2 ≤ s) {ν dt M : ℝ}
    {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ}
    (hf : MemWInftyR 1 f) (huP : MemPeriodicHs (s + 4) uPrev)
    (huC : MemPeriodicHs (s + 4) uCurr) (hMP : sobolevNormT (s + 4) uPrev ≤ M) (σ : ℝ) :
    Continuous (remIntegral ν dt f uPrev uCurr σ) ∧
      lpNormT 2 (remIntegral ν dt f uPrev uCurr σ) ≤ 2 * M := by
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) uPrev).trans hMP
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) ^ 3 * iteratedDeriv 4 (periodicLift uPrev)
    (p.1 + p.2 * (-f (periodicLift uCurr p.1) * dt + σ * Real.sqrt 2 * Real.sqrt (ν * dt)))
  have hcd4 := (contDiff_periodicLift_of_memPeriodicHs (by omega) huP).continuous_iteratedDeriv 4
    (by exact_mod_cast (by omega : 4 ≤ s + 4 - 1))
  have hΦ_c : Continuous Φ := ((continuous_const.sub continuous_snd).pow 3).mul (hcd4.comp
    (continuous_fst.add (continuous_snd.mul ((((continuous_of_memWInftyR hf).comp
      ((contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s + 4) huC).continuous.comp
        continuous_fst)).neg.mul continuous_const).add continuous_const))))
  have hlift : periodicLift (remIntegral ν dt f uPrev uCurr σ) =
      fun r ↦ ∫ θ in Ioc (0 : ℝ) 1, Φ (r, θ) := by
    ext r; rw [periodicLift_apply, remIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
      simp only [remIntegrand, remArg_eq ν dt θ σ r f uCurr, periodicIteratedDeriv_coe, Φ]
  have hcont : Continuous (remIntegral ν dt f uPrev uCurr σ) :=
    continuous_of_periodicLift (hlift ▸ (ContDiff.parametric_integral (𝕜 := ℝ) (n := (0 : ℕ∞))
      isCompact_Icc Ioc_subset_Icc_self (by simp) (contDiff_zero.mpr hΦ_c)).continuous)
  refine ⟨hcont, (lpNormT_two_le_lpNormT_top _ (memLp_top_unitAddCircle_of_continuous hcont)).trans
    (lpNormT_top_le_of_forall_le (by positivity) fun x ↦ ?_)⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hci : Continuous (fun θ ↦ remIntegrand ν dt f uPrev uCurr σ θ (r : UnitAddCircle)) :=
    (show (fun θ ↦ remIntegrand ν dt f uPrev uCurr σ θ (r : UnitAddCircle)) =
      fun θ ↦ Φ (r, θ) from funext fun θ ↦ by
        simp only [remIntegrand, remArg_eq ν dt θ σ r f uCurr, periodicIteratedDeriv_coe, Φ]) ▸
      hΦ_c.comp (continuous_const.prodMk continuous_id)
  have hbd : ∀ θ ∈ Icc (0 : ℝ) 1,
      |remIntegrand ν dt f uPrev uCurr σ θ (r : UnitAddCircle)| ≤ 2 * M := fun θ hθ ↦ by
    rw [remIntegrand, abs_mul, abs_pow, abs_of_nonneg (by linarith [hθ.2])]
    exact (mul_le_mul (pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1]))
      ((abs_periodicIteratedDeriv_le_two_sobolevNormT (by omega : 4 ≤ s + 3) huP _).trans
        (mul_le_mul_of_nonneg_left hMP zero_le_two))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [remIntegral]; exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hci.abs.intervalIntegrable 0 1)
      intervalIntegrable_const hbd).trans_eq (by simp))

private theorem remIntegral_hs {s : ℕ} (hs : 2 ≤ s) {ν dt wf M : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ}
    (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    (huP : MemPeriodicHs (s + 4) uPrev) (huC : MemPeriodicHs (s + 4) uCurr)
    (hMP : sobolevNormT (s + 4) uPrev ≤ M) (hMC : sobolevNormT (s + 4) uCurr ≤ M)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ uCurr ≤ 1 / 2) (σ : ℝ) :
    MemPeriodicHs s (remIntegral ν dt f uPrev uCurr σ) ∧
      hsStarNorm s (remIntegral ν dt f uPrev uCurr σ) ≤
        4 * (1 + charCompBoundPoly s wf M) * M := by
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) uPrev).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  have hf_s := hf.mono (Nat.le_succ s); have huC_s := huC.mono (by omega : s ≤ s + 4)
  have hv4 := memPeriodicHs_periodicIteratedDeriv (by omega : 4 ≤ s + 4) huP
  have hv4_b := hsStarNorm_periodicIteratedDeriv_le le_rfl hMP
  have huC_b : hsStarNorm s uCurr ≤ M := (hsStarNorm_le_sobolevNormT (by omega) uCurr).trans
    ((sobolevNormT_mono (by omega : s ≤ s + 4) uCurr).trans hMC)
  have hCh0 := (charCompBoundPoly_pos s wf M).le
  set B : ℝ := (1 + charCompBoundPoly s wf M) * (2 * M); have hB0 : 0 ≤ B := by positivity
  let G : ℝ → UnitAddCircle → ℝ := remIntegrand ν dt f uPrev uCurr σ
  have hcfl_θ : ∀ θ ∈ Icc (0 : ℝ) 1,
      (θ * dt) * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ uCurr ≤ 1 / 2 := fun θ hθ ↦ by
    have hnn := mul_nonneg (wInftySeminormR_nonneg 1 f) (sobolevSeminormT_nonneg 1 ∞ uCurr)
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hdt0 hθ.2) hnn]
  have hG_mem : ∀ θ ∈ Icc (0 : ℝ) 1, MemPeriodicHs s (G θ) := fun θ hθ ↦
    ((hv4.comp_approxChar_add hs (mul_nonneg hθ.1 hdt0) hf_s huC_s (hcfl_θ θ hθ) _).const_mul _)
  have hG_star : ∀ θ ∈ Icc (0 : ℝ) 1, hsStarNorm s (G θ) ≤ B := fun θ hθ ↦ by
    have hθdt : θ * dt ≤ 1 := (mul_le_of_le_one_left hdt0 hθ.2).trans hdt1
    have hg := hsStarNorm_comp_approxChar_add_le hs (mul_nonneg hθ.1 hdt0) hθdt hf_s hv4 huC_s
      (hcfl_θ θ hθ) ((σ * θ * Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)
    have h1c : 1 + charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s uCurr) * (θ * dt) ≤
        1 + charCompBoundPoly s wf M := by
      have := mul_le_mul (charCompBoundPoly_mono s (wInftyNormR_nonneg s f)
        ((wInftyNormR_mono (Nat.le_succ s) f).trans hwf) (hsStarNorm_nonneg s uCurr) huC_b)
        hθdt (mul_nonneg hθ.1 hdt0) hCh0; linarith
    have hc3 : |(1 - θ) ^ 3| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg (by linarith [hθ.2])]
      exact pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1])
    change hsStarNorm s (fun x ↦ (1 - θ) ^ 3 * periodicIteratedDeriv 4 uPrev _) ≤ B
    rw [hsStarNorm_const_mul]
    exact (mul_le_mul hc3 (hg.trans (mul_le_mul h1c hv4_b (hsStarNorm_nonneg _ _)
      (by positivity))) (hsStarNorm_nonneg _ _) zero_le_one).trans_eq (one_mul B)
  have hG_cd : ContDiff ℝ (s - 1 : ℕ) (fun p : ℝ × ℝ ↦ periodicLift (G p.1) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ periodicLift (G p.1) p.2) = fun p : ℝ × ℝ ↦ (1 - p.1) ^ 3 *
        iteratedDeriv 4 (periodicLift uPrev) (p.2 + p.1 * (-f (periodicLift uCurr p.2) * dt +
          σ * Real.sqrt 2 * Real.sqrt (ν * dt))) from funext fun ⟨θ, r⟩ ↦ by
      simp only [G, remIntegrand, periodicLift_apply, remArg_eq ν dt θ σ r f uCurr,
        periodicIteratedDeriv_coe]]
    have huP_cd := contDiff_iteratedDeriv_nat ((contDiff_periodicLift_of_memPeriodicHs
      (by omega) huP).of_le (by exact_mod_cast (by omega : (s - 1) + 4 ≤ s + 4 - 1)))
    have hf_cd : ContDiff ℝ (s - 1 : ℕ) f :=
      ((memWInftyR_succ_iff s f).mp hf).1.of_le (by exact_mod_cast Nat.sub_le s 1)
    have huC_cd : ContDiff ℝ (s - 1 : ℕ) (periodicLift uCurr) :=
      (contDiff_periodicLift_of_memPeriodicHs (by omega) huC).of_le
        (by exact_mod_cast (by omega : s - 1 ≤ s + 4 - 1))
    exact ((contDiff_const.sub contDiff_fst).pow 3).mul (huP_cd.comp (contDiff_snd.add
      (contDiff_fst.mul ((((hf_cd.comp (huC_cd.comp contDiff_snd)).neg.mul contDiff_const).add
        contDiff_const)))))
  obtain ⟨hmem, hl2, hhs⟩ := memPeriodicHs_and_norm_parametric_integral hs hB0 hG_mem
    (fun θ hθ ↦ by simpa only [sobolevSeminormT_zero] using
      (sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) (hG_mem θ hθ)).trans (hG_star θ hθ))
    (fun θ hθ ↦ (sobolevSeminormT_le_hsStarNorm le_rfl (hG_mem θ hθ)).trans (hG_star θ hθ)) hG_cd
  have hper : Function.Periodic (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..1, periodicLift (G θ) r) 1 :=
    fun r ↦ intervalIntegral.integral_congr fun θ _ ↦ periodic_periodicLift (G θ) r
  have hI_eq : hper.lift = remIntegral ν dt f uPrev uCurr σ := by
    ext x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [Function.Periodic.lift_coe]; simp only [periodicLift_apply]; rfl
  rw [hI_eq] at hmem hl2 hhs
  exact ⟨hmem, (hsStarNorm_le_sum_c s _).trans (by dsimp [B] at hl2 hhs; linarith)⟩

private theorem tauH2_l2_le {s q : ℕ} {T wf M tPrev dt : ℝ} {f : ℝ → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hdt0 : 0 ≤ dt) (ht0 : 0 ≤ tPrev)
    (htT : tPrev + dt ≤ T) (hf : MemWInftyR 1 f) (hwf : wInftyNormR 1 f ≤ wf)
    (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) :
    MemLp (tauH2 f (u tPrev) (u (tPrev + dt))) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (tauH2 f (u tPrev) (u (tPrev + dt))) ≤ 2 * wf * M ^ 2 * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have huP := (hreg'.1 tPrev htPrev).1; have huC := (hreg'.1 (tPrev + dt) ⟨by linarith, htT⟩).1
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) (u tPrev)).trans (hM tPrev htPrev).1
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg 1 f).trans hwf; have hf_c := continuous_of_memWInftyR hf
  rw [show tauH2 f (u tPrev) (u (tPrev + dt)) = fun x ↦ periodicDeriv (u tPrev) x *
      (f (u (tPrev + dt) x) - f (u tPrev x)) by ext x; simp [tauH2, mul_comm]]
  obtain ⟨hm, hmul⟩ := lpNormT_two_mul_le_of_forall_le (mul_nonneg zero_le_two hM0)
    (periodicDeriv_def _ ▸ continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega) huP)
    (memLp_two_unitAddCircle_of_continuous ((hf_c.comp (continuous_of_memPeriodicHs
      (by omega : 1 ≤ s + 4) huC)).sub (hf_c.comp (continuous_of_memPeriodicHs (by omega) huP))))
    fun x ↦ periodicDeriv_def _ ▸ (abs_periodicIteratedDeriv_le_two_sobolevNormT
      (by omega : 1 ≤ s + 3) huP x).trans
      (mul_le_mul_of_nonneg_left (hM tPrev htPrev).1 zero_le_two)
  have hsub := sobolevSeminormT_time_sub_le hreg hM ht0 (by linarith) htT (Nat.zero_le (s + 2))
  rw [sobolevSeminormT_zero, show tPrev + dt - tPrev = dt by ring] at hsub
  exact ⟨hm, (hmul.trans (mul_le_mul_of_nonneg_left
    ((lpNormT_comp_sub_comp_le le_rfl hf huC huP).trans
      (mul_le_mul ((wInftySeminormR_le_wInftyNormR le_rfl f).trans hwf) hsub
        (lpNormT_nonneg _ _) hwf0)) (by positivity))).trans_eq (by ring)⟩

private theorem tauH3_l2_le {s : ℕ} {ν dt wf M : ℝ} {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) (hf : MemWInftyR 1 f)
    (hwf : wInftyNormR 1 f ≤ wf) (huP : MemPeriodicHs (s + 4) uPrev)
    (huC : MemPeriodicHs (s + 4) uCurr) (hMP : sobolevNormT (s + 4) uPrev ≤ M) :
    MemLp (tauH3 ν dt f uPrev uCurr) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (tauH3 ν dt f uPrev uCurr) ≤
        ((1 / 2 : ℝ) * wf ^ 2 + (1 / 6 : ℝ) * wf ^ 3 + ν * wf) * M * dt := by
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) uPrev).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg 1 f).trans hwf
  have hfuC_c := (continuous_of_memWInftyR hf).comp
    (continuous_of_memPeriodicHs (by omega : 1 ≤ s + 4) huC)
  have hf_bd := abs_f_comp_le hf hwf uCurr
  have hd_b (k : ℕ) (hk : k ≤ s + 4) : lpNormT 2 (periodicIteratedDeriv k uPrev) ≤ M :=
    (sobolevSeminormT_def k 2 uPrev ▸ sobolevSeminormT_le_sobolevNormT hk uPrev).trans hMP
  obtain ⟨hm1, hb1⟩ := lpNormT_two_mul_le_of_forall_le (by positivity : 0 ≤ (1 / 2 : ℝ) * wf ^ 2)
    (a := fun x ↦ -(1 / 2 : ℝ) * f (uCurr x) ^ 2) (continuous_const.mul (hfuC_c.pow 2))
    (huP.memLp_periodicIteratedDeriv (by omega : 2 ≤ s + 4)) fun x ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf_bd x) 2) (by norm_num)
  obtain ⟨hm2, hb2⟩ := lpNormT_two_mul_le_of_forall_le
    (by positivity : 0 ≤ (1 / 6 : ℝ) * wf ^ 3 + ν * wf)
    (a := fun x ↦ (1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x))
    ((continuous_const.mul (hfuC_c.pow 3)).add (continuous_const.mul hfuC_c))
    (huP.memLp_periodicIteratedDeriv (by omega : 3 ≤ s + 4)) fun x ↦ by
      have h1 : |(1 / 6 : ℝ) * dt| ≤ 1 / 6 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), abs_of_nonneg hdt0]; nlinarith
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hf_bd x) 3)
          (by positivity) (by norm_num)
      · rw [abs_mul, abs_of_nonneg hν]; exact mul_le_mul_of_nonneg_left (hf_bd x) hν
  refine ⟨(hm1.add hm2).const_mul dt, ?_⟩
  rw [show tauH3 ν dt f uPrev uCurr = fun x ↦ dt * ((-(1 / 2 : ℝ) * f (uCurr x) ^ 2 *
      periodicIteratedDeriv 2 uPrev x) + (((1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x)) *
      periodicIteratedDeriv 3 uPrev x)) from rfl, lpNormT_const_smul, abs_of_nonneg hdt0]
  have h1 := hb1.trans (mul_le_mul_of_nonneg_left (hd_b 2 (by omega)) (by positivity))
  have h2 := hb2.trans (mul_le_mul_of_nonneg_left (hd_b 3 (by omega)) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((lpNormT_add_le one_le_two hm1).trans (add_le_add h1 h2))
    hdt0).trans_eq (by ring)

private theorem tauH4_l2_le {s : ℕ} (hs : 2 ≤ s) {ν dt wf M σ : ℝ}
    (hν : 0 ≤ ν) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) (hσ : |σ| ≤ 1)
    {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ} (hf : MemWInftyR 1 f)
    (hwf : wInftyNormR 1 f ≤ wf) (huP : MemPeriodicHs (s + 4) uPrev)
    (huC : MemPeriodicHs (s + 4) uCurr) (hMP : sobolevNormT (s + 4) uPrev ≤ M) :
    MemLp (tauH4 ν dt f uPrev uCurr σ) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (tauH4 ν dt f uPrev uCurr σ) ≤ (4 / 3 : ℝ) * (wf ^ 4 + 4 * ν ^ 2) * M * dt := by
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg 1 f).trans hwf
  have hfuC_c := (continuous_of_memWInftyR hf).comp
    (continuous_of_memPeriodicHs (by omega : 1 ≤ s + 4) huC)
  obtain ⟨hrem_c, hrem_l2⟩ := remIntegral_cont_and_l2_le hs hf huP huC hMP σ
  have ha_c : Continuous (fun x ↦ -(1 / 12 : ℝ) * dt *
      (-f (uCurr x) * Real.sqrt dt + σ * Real.sqrt (2 * ν)) ^ 4) :=
    continuous_const.mul (((hfuC_c.neg.mul continuous_const).add continuous_const).pow 4)
  have ha_bd (x : UnitAddCircle) :
      |-(1 / 12 : ℝ) * dt * (-f (uCurr x) * Real.sqrt dt + σ * Real.sqrt (2 * ν)) ^ 4| ≤
        (2 / 3 : ℝ) * dt * (wf ^ 4 + 4 * ν ^ 2) := by
    have hsub : |-f (uCurr x) * Real.sqrt dt| ≤ wf := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg dt)]
      exact (mul_le_mul (abs_f_comp_le hf hwf uCurr x) ((Real.sqrt_le_sqrt hdt1).trans_eq
        Real.sqrt_one) (Real.sqrt_nonneg dt) hwf0).trans_eq (mul_one wf)
    have hp1 : (-f (uCurr x) * Real.sqrt dt) ^ 4 ≤ wf ^ 4 := by
      rw [show (-f (uCurr x) * Real.sqrt dt) ^ 4 = ((-f (uCurr x) * Real.sqrt dt) ^ 2) ^ 2 by ring,
        ← sq_abs (-f (uCurr x) * Real.sqrt dt)]
      exact (pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ (abs_nonneg _) hsub 2) 2).trans_eq (by ring)
    have hp2 : (σ * Real.sqrt (2 * ν)) ^ 4 ≤ 4 * ν ^ 2 := by
      have hσ4 : σ ^ 4 ≤ 1 := by
        rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, ← sq_abs σ]
        simpa using pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hσ 2) 2
      rw [mul_pow, show Real.sqrt (2 * ν) ^ 4 = (Real.sqrt (2 * ν) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right hσ4 (by positivity)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12),
      abs_of_nonneg hdt0, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) _)]
    linarith [mul_le_mul_of_nonneg_left ((add_four_pow_le (-f (uCurr x) * Real.sqrt dt)
      (σ * Real.sqrt (2 * ν))).trans (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by norm_num)))
      (by positivity : 0 ≤ (1 / 12 : ℝ) * dt)]
  obtain ⟨hm, hmul⟩ := lpNormT_two_mul_le_of_forall_le (by positivity) ha_c
    (memLp_two_unitAddCircle_of_continuous hrem_c) ha_bd
  exact ⟨hm, (hmul.trans (mul_le_mul_of_nonneg_left hrem_l2 (by positivity))).trans_eq (by ring)⟩

private theorem poly_mono_factors {s : ℕ} (M : ℝ) :
    1 ≤ (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ) ∧ 2 ≤ compHsBoundPoly s M := by
  have h1 : (1 : ℝ) ≤ 4 ^ (s + 2) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast Nat.succ_pos s
  refine ⟨by nlinarith, ?_⟩; rw [compHsBoundPoly_def]
  linarith [sq_nonneg M, Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 2 s) ↦ mul_nonneg
    (bellPoly_const_nonneg s k zero_le_one) (pow_nonneg (by positivity : 0 ≤ 1 + M ^ 2) k)]

private theorem tauH2_hs_le {s q : ℕ} {T wf M tPrev dt : ℝ} {f : ℝ → ℝ}
    {u : ℝ → UnitAddCircle → ℝ} (hs : 2 ≤ s) (hdt0 : 0 ≤ dt) (ht0 : 0 ≤ tPrev)
    (htT : tPrev + dt ≤ T) (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) :
    MemPeriodicHs s (tauH2 f (u tPrev) (u (tPrev + dt))) ∧
      hsStarNorm s (tauH2 f (u tPrev) (u (tPrev + dt))) ≤
        2 * (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ) *
          (1 + compDiffHsBoundPoly s M M) * wf * M ^ 2 * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) (u tPrev)).trans (hM tPrev htPrev).1
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  have hCd0 : 0 ≤ 1 + compDiffHsBoundPoly s M M := by linarith [compDiffHsBoundPoly_pos s M M]
  have huP := (hreg'.1 tPrev htPrev).1; have huC := (hreg'.1 (tPrev + dt) ⟨by linarith, htT⟩).1
  have hf_s : MemWInftyR s f := hf.mono (Nat.le_succ s)
  have hm_diff := (MemPeriodicHs.comp_memWInftyR hs hf_s (huC.mono (by omega))).sub
    (MemPeriodicHs.comp_memWInftyR hs hf_s (huP.mono (by omega)))
  have hm_duP : MemPeriodicHs s (periodicDeriv (u tPrev)) :=
    (periodicDeriv_def _ ▸ memPeriodicHs_periodicIteratedDeriv
      (by omega : 1 ≤ s + 4) huP).mono (by omega)
  have hduP_s : hsStarNorm s (periodicDeriv (u tPrev)) ≤ M :=
    (hsStarNorm_le_sobolevNormT (by omega) _).trans
      ((sobolevNormT_periodicDeriv_le (by omega : 1 ≤ s + 1) _).trans
        ((sobolevNormT_mono (by omega : s + 1 ≤ s + 4) _).trans (hM tPrev htPrev).1))
  have hfd := hsStarNorm_f_time_sub_le hs hf hwf hreg hM ht0 (by linarith) htT
  rw [add_sub_cancel_left] at hfd
  obtain ⟨hm, hb⟩ := hsStarNorm_mul_le_of (by omega) (by positivity) hm_diff hm_duP hfd hduP_s
  exact ⟨hm, hb.trans_eq (by ring)⟩

private theorem tauH3_hs_le {s : ℕ} (hs : 2 ≤ s) {ν dt wf M : ℝ}
    (hν : 0 ≤ ν) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f : ℝ → ℝ}
    {uPrev uCurr : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f)
    (hwf : wInftyNormR (s + 1) f ≤ wf) (huP : MemPeriodicHs (s + 4) uPrev)
    (huC : MemPeriodicHs (s + 4) uCurr) (hMP : sobolevNormT (s + 4) uPrev ≤ M)
    (hMC : sobolevNormT (s + 4) uCurr ≤ M) :
    MemPeriodicHs s (tauH3 ν dt f uPrev uCurr) ∧
      hsStarNorm s (tauH3 ν dt f uPrev uCurr) ≤
        4 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (compHsBoundPoly s M) ^ 4 *
          (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) * dt := by
  set Cm : ℝ := (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ); set Cc : ℝ := compHsBoundPoly s M
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) uPrev).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  have hCc0 : 0 ≤ Cc := (compHsBoundPoly_pos s M).le
  obtain ⟨hF_m, hF_b⟩ := hsStarNorm_f_comp_le hs hf hwf huC hMC
  obtain ⟨hF2_m, hF2_b⟩ := mem_sq_hsStar (by omega) (by positivity) hF_m hF_b
  have hF2_b' : hsStarNorm s (fun x ↦ f (uCurr x) ^ 2) ≤ Cm * Cc ^ 2 * wf ^ 2 :=
    hF2_b.trans_eq (by ring)
  obtain ⟨hF3_m', hF3_b'⟩ := hsStarNorm_mul_le_of (by omega) (by positivity) hF_m hF2_m hF_b hF2_b'
  have hF3_m : MemPeriodicHs s (fun x ↦ f (uCurr x) ^ 3) := by
    simpa only [show ∀ z : ℝ, z ^ 3 = z * z ^ 2 from fun z ↦ by ring] using hF3_m'
  have hF3_b : hsStarNorm s (fun x ↦ f (uCurr x) ^ 3) ≤ Cm ^ 2 * Cc ^ 3 * wf ^ 3 := by
    simpa only [show ∀ z : ℝ, z ^ 3 = z * z ^ 2 from fun z ↦ by ring] using
      hF3_b'.trans_eq (by dsimp [Cm]; ring)
  have h1a_b : hsStarNorm s (fun x ↦ -(1 / 2 : ℝ) * f (uCurr x) ^ 2) ≤
      (1 / 2 : ℝ) * Cm * Cc ^ 2 * wf ^ 2 := by
    rw [hsStarNorm_const_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hF2_b' (by norm_num)).trans_eq (by ring)
  obtain ⟨hm1, h1_b'⟩ := hsStarNorm_mul_le_of (by omega) (by positivity) (hF2_m.const_mul _)
    ((memPeriodicHs_periodicIteratedDeriv (by omega : 2 ≤ s + 4) huP).mono
      (by omega : s ≤ s + 4 - 2))
    h1a_b (hsStarNorm_periodicIteratedDeriv_le (by omega : 2 ≤ 4) hMP)
  have h2a_b : hsStarNorm s (fun x ↦ (1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x)) ≤
      (1 / 6 : ℝ) * Cm ^ 2 * Cc ^ 3 * wf ^ 3 + ν * Cc * wf := by
    refine (hsStarNorm_add_le (hF3_m.const_mul _) (hF_m.const_mul ν)).trans ?_
    rw [hsStarNorm_const_mul, hsStarNorm_const_mul, abs_of_nonneg (by positivity), abs_of_nonneg hν]
    linarith [mul_le_mul (by nlinarith : (1 / 6 : ℝ) * dt ≤ 1 / 6) hF3_b (hsStarNorm_nonneg _ _)
      (by norm_num), mul_le_mul_of_nonneg_left hF_b hν]
  obtain ⟨hm2, h2_b'⟩ := hsStarNorm_mul_le_of (by omega) (by positivity)
    ((hF3_m.const_mul _).add (hF_m.const_mul ν)) ((memPeriodicHs_periodicIteratedDeriv
    (by omega : 3 ≤ s + 4) huP).mono (by omega : s ≤ s + 4 - 3)) h2a_b
    (hsStarNorm_periodicIteratedDeriv_le (by omega : 3 ≤ 4) hMP)
  refine ⟨(hm1.add hm2).const_mul dt, ?_⟩
  rw [show tauH3 ν dt f uPrev uCurr = fun x ↦ dt * ((-(1 / 2 : ℝ) * f (uCurr x) ^ 2 *
      periodicIteratedDeriv 2 uPrev x) + ((1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x)) *
      periodicIteratedDeriv 3 uPrev x) by ext x; simp [tauH3],
    hsStarNorm_const_mul, abs_of_nonneg hdt0]
  have hpoly := tauH3_poly_le (poly_mono_factors (s := s) M).1
    (by linarith [(poly_mono_factors (s := s) M).2] : 1 ≤ Cc) hν hwf0 hM0
  have htri : hsStarNorm s (fun x ↦ -(1 / 2 : ℝ) * f (uCurr x) ^ 2 *
        periodicIteratedDeriv 2 uPrev x +
        ((1 / 6 : ℝ) * dt * f (uCurr x) ^ 3 + ν * f (uCurr x)) *
          periodicIteratedDeriv 3 uPrev x) ≤
      Cm ^ 2 * Cc ^ 2 * wf ^ 2 * M +
        ((1 / 3 : ℝ) * Cm ^ 3 * Cc ^ 3 * wf ^ 3 + 2 * Cm * Cc * ν * wf) * M := by
    have := hsStarNorm_add_le hm1 hm2; dsimp only [Cm] at h1_b' h2_b' ⊢; linarith
  exact (mul_le_mul_of_nonneg_left (htri.trans hpoly) hdt0).trans_eq (by dsimp [Cm, Cc]; ring)

private theorem tauH4_hs_le {s : ℕ} (hs : 2 ≤ s) {ν dt wf M σ : ℝ}
    (hν : 0 ≤ ν) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) (hσ : |σ| ≤ 1)
    {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f)
    (hwf : wInftyNormR (s + 1) f ≤ wf) (huP : MemPeriodicHs (s + 4) uPrev)
    (huC : MemPeriodicHs (s + 4) uCurr) (hMP : sobolevNormT (s + 4) uPrev ≤ M)
    (hMC : sobolevNormT (s + 4) uCurr ≤ M)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ uCurr ≤ 1 / 2) :
    MemPeriodicHs s (tauH4 ν dt f uPrev uCurr σ) ∧
      hsStarNorm s (tauH4 ν dt f uPrev uCurr σ) ≤
        6 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (1 + charCompBoundPoly s wf M) *
          (compHsBoundPoly s M) ^ 4 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) * dt := by
  set Cm : ℝ := (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ); set Cc : ℝ := compHsBoundPoly s M
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg (s + 4) uPrev).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  have hCc0 : 0 ≤ Cc := (compHsBoundPoly_pos s M).le
  obtain ⟨hF_m, hF_b⟩ := hsStarNorm_f_comp_le hs hf hwf huC hMC
  let w1 : UnitAddCircle → ℝ := fun x ↦ -f (uCurr x) * Real.sqrt dt + σ * Real.sqrt (2 * ν)
  have hw1_eq : w1 = fun x ↦ (-Real.sqrt dt) * f (uCurr x) + σ * Real.sqrt (2 * ν) :=
    funext fun x ↦ by dsimp only [w1]; ring
  have hw1_m : MemPeriodicHs s w1 :=
    hw1_eq ▸ (hF_m.const_mul (-Real.sqrt dt)).add (memPeriodicHs_const_c s _)
  have hw1_b : hsStarNorm s w1 ≤ Cc * wf + Real.sqrt (2 * ν) := by
    rw [hw1_eq]; have htri := hsStarNorm_add_le (hF_m.const_mul (-Real.sqrt dt))
      (memPeriodicHs_const_c s (σ * Real.sqrt (2 * ν)))
    rw [hsStarNorm_const_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg dt),
      hsStarNorm_const_c s (by omega), abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 * ν))] at htri
    have h1 := (mul_le_mul ((Real.sqrt_le_sqrt hdt1).trans_eq Real.sqrt_one) hF_b
      (hsStarNorm_nonneg _ _) zero_le_one).trans_eq (one_mul _)
    have h2 := (mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg (2 * ν))).trans_eq (one_mul _)
    linarith
  obtain ⟨hw2_m, hw2_b⟩ := mem_sq_hsStar (by omega) (by positivity) hw1_m hw1_b
  obtain ⟨hw4_m, hw4_b'⟩ := mem_sq_hsStar (by omega) (by positivity) hw2_m hw2_b
  have hw4_m' : MemPeriodicHs s (fun x ↦ w1 x ^ 4) := by
    simpa only [show ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 from fun z ↦ by ring] using hw4_m
  have hw4_b : hsStarNorm s (fun x ↦ w1 x ^ 4) ≤ 8 * Cm ^ 3 * (Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2) := by
    have hsq : Real.sqrt (2 * ν) ^ 4 = 4 * ν ^ 2 := by
      rw [show Real.sqrt (2 * ν) ^ 4 = (Real.sqrt (2 * ν) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      ring
    have h4 : (Cc * wf + Real.sqrt (2 * ν)) ^ 4 ≤ 8 * (Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2) := by
      linarith [add_four_pow_le (Cc * wf) (Real.sqrt (2 * ν))]
    have hle : hsStarNorm s (fun x ↦ w1 x ^ 4) ≤ Cm ^ 3 * (Cc * wf + Real.sqrt (2 * ν)) ^ 4 := by
      simpa only [show ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 from fun z ↦ by ring] using
        hw4_b'.trans_eq (by dsimp [Cm]; ring)
    exact hle.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))
  obtain ⟨hrem_m, hrem_b⟩ := remIntegral_hs (ν := ν) hs hdt0 hdt1 hf hwf huP huC hMP hMC hcfl σ
  rw [show tauH4 ν dt f uPrev uCurr σ = fun x ↦ (-(1 / 12 : ℝ) * dt) * (w1 x ^ 4 *
      remIntegral ν dt f uPrev uCurr σ x) from funext fun x ↦ by dsimp only [tauH4, w1]; ring]
  obtain ⟨hm, hmul⟩ := hsStarNorm_mul_le_of (by omega) (by positivity) hw4_m' hrem_m hw4_b hrem_b
  refine ⟨hm.const_mul _, ?_⟩
  rw [hsStarNorm_const_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12),
    abs_of_nonneg hdt0]
  have hpoly := tauH4_poly_le (Cm := Cm) (ν := ν) (charCompBoundPoly_pos s wf M).le
    (poly_mono_factors (s := s) M).2 hwf0 hM0
  have h12 := (mul_le_mul_of_nonneg_left (show hsStarNorm s (fun x ↦ w1 x ^ 4 *
    remIntegral ν dt f uPrev uCurr σ x) ≤ Cm * (8 * Cm ^ 3 * (Cc ^ 4 * wf ^ 4 + 4 * ν ^ 2)) *
      (4 * (1 + charCompBoundPoly s wf M) * M) by dsimp [Cm]; exact hmul)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans hpoly
  calc (1 / 12 : ℝ) * dt * hsStarNorm s (fun x ↦ w1 x ^ 4 *
        remIntegral ν dt f uPrev uCurr σ x)
      = dt * ((1 / 12 : ℝ) * hsStarNorm s (fun x ↦ w1 x ^ 4 *
          remIntegral ν dt f uPrev uCurr σ x)) := by ring
    _ ≤ dt * (6 * Cm ^ 4 * (1 + charCompBoundPoly s wf M) * Cc ^ 4 *
          (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)) := mul_le_mul_of_nonneg_left h12 hdt0
    _ = 6 * Cm ^ 4 * (1 + charCompBoundPoly s wf M) * Cc ^ 4 *
          (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) * dt := by dsimp [Cm, Cc]; ring

/-! ### 3. Consistency constants and Section 3.1 estimates (`\label{tau_0}`–`\label{b32}`) -/

/-- Positive monotone constant $C_{\tau,0}(\nu, \|f\|_{1,\infty}, M)$. -/
noncomputable def consistencyConst0 (ν wf M : ℝ) : ℝ :=
  32 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)

/-- Unfolding identity for `consistencyConst0`. -/
theorem consistencyConst0_def (ν wf M : ℝ) :
    consistencyConst0 ν wf M = 32 * (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by rfl

/-- Strict positivity of `consistencyConst0`. -/
theorem consistencyConst0_pos (ν wf M : ℝ) : 0 < consistencyConst0 ν wf M := by
  rw [consistencyConst0_def]; positivity

/-- Monotonicity of `consistencyConst0` on $[0, \infty)^3$. -/
theorem consistencyConst0_mono {ν₁ ν₂ wf₁ wf₂ M₁ M₂ : ℝ} (hν : 0 ≤ ν₁) (hνl : ν₁ ≤ ν₂)
    (hwf : 0 ≤ wf₁) (hwfl : wf₁ ≤ wf₂) (hM : 0 ≤ M₁) (hMl : M₁ ≤ M₂) :
    consistencyConst0 ν₁ wf₁ M₁ ≤ consistencyConst0 ν₂ wf₂ M₂ := by
  rw [consistencyConst0_def, consistencyConst0_def]; gcongr

/-- Positive monotone constant $C_{\tau,s}(s, \nu, \|f\|_{s+1,\infty}, M)$. -/
noncomputable def consistencyConstS (s : ℕ) (ν wf M : ℝ) : ℝ :=
  32 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (1 + charCompBoundPoly s wf M) *
    (1 + compDiffHsBoundPoly s M M + compHsBoundPoly s M ^ 4) *
    (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)

/-- Unfolding identity for `consistencyConstS`. -/
theorem consistencyConstS_def (s : ℕ) (ν wf M : ℝ) :
    consistencyConstS s ν wf M =
      32 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (1 + charCompBoundPoly s wf M) *
        (1 + compDiffHsBoundPoly s M M + compHsBoundPoly s M ^ 4) *
        (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2) := by rfl

/-- Strict positivity of `consistencyConstS`. -/
theorem consistencyConstS_pos (s : ℕ) (ν wf M : ℝ) : 0 < consistencyConstS s ν wf M := by
  rw [consistencyConstS_def]; have := charCompBoundPoly_pos s wf M
  have := compDiffHsBoundPoly_pos s M M; have := compHsBoundPoly_pos s M; positivity

/-- Monotonicity of `consistencyConstS` on $[0, \infty)^3$. -/
theorem consistencyConstS_mono (s : ℕ) {ν₁ ν₂ wf₁ wf₂ M₁ M₂ : ℝ} (hν : 0 ≤ ν₁) (hνl : ν₁ ≤ ν₂)
    (hwf : 0 ≤ wf₁) (hwfl : wf₁ ≤ wf₂) (hM : 0 ≤ M₁) (hMl : M₁ ≤ M₂) :
    consistencyConstS s ν₁ wf₁ M₁ ≤ consistencyConstS s ν₂ wf₂ M₂ := by
  rw [consistencyConstS_def, consistencyConstS_def]
  have := (charCompBoundPoly_pos s wf₁ M₁).le; have := (compDiffHsBoundPoly_pos s M₁ M₁).le
  have := (compHsBoundPoly_pos s M₁).le; have := (charCompBoundPoly_pos s wf₂ M₂).le
  have := (compDiffHsBoundPoly_pos s M₂ M₂).le; have := (compHsBoundPoly_pos s M₂).le
  have h1 := charCompBoundPoly_mono s hwf hwfl hM hMl
  have h2 := compDiffHsBoundPoly_mono s hM hMl hM hMl
  have h3 := pow_le_pow_left₀ (compHsBoundPoly_pos s M₁).le (compHsBoundPoly_mono s hM hMl) 4
  gcongr

/-- Positive monotone constant for the $\|\cdot\|_{s,2,*}$ consistency estimate. -/
noncomputable def consistencyStarConst (s : ℕ) (ν wf M : ℝ) : ℝ :=
  consistencyConst0 ν wf M + consistencyConstS s ν wf M

/-- Unfolding identity for `consistencyStarConst`. -/
theorem consistencyStarConst_def (s : ℕ) (ν wf M : ℝ) :
    consistencyStarConst s ν wf M = consistencyConst0 ν wf M + consistencyConstS s ν wf M := by rfl

/-- Strict positivity of `consistencyStarConst`. -/
theorem consistencyStarConst_pos (s : ℕ) (ν wf M : ℝ) : 0 < consistencyStarConst s ν wf M :=
  add_pos (consistencyConst0_pos ν wf M) (consistencyConstS_pos s ν wf M)

/-- Monotonicity of `consistencyStarConst` on $[0, \infty)^3$. -/
theorem consistencyStarConst_mono (s : ℕ) {ν₁ ν₂ wf₁ wf₂ M₁ M₂ : ℝ} (hν : 0 ≤ ν₁) (hνl : ν₁ ≤ ν₂)
    (hwf : 0 ≤ wf₁) (hwfl : wf₁ ≤ wf₂) (hM : 0 ≤ M₁) (hMl : M₁ ≤ M₂) :
    consistencyStarConst s ν₁ wf₁ M₁ ≤ consistencyStarConst s ν₂ wf₂ M₂ :=
  add_le_add (consistencyConst0_mono hν hνl hwf hwfl hM hMl)
    (consistencyConstS_mono s hν hνl hwf hwfl hM hMl)

/-- Positive monotone constant for the $\|\cdot\|_{s,2,\Delta}$ estimate. -/
noncomputable def consistencyWeightedConst (s : ℕ) (ν CΔ2 wf M : ℝ) : ℝ :=
  consistencyConst0 ν wf M + (1 + CΔ2 ^ 2) * consistencyConstS s ν wf M

/-- Unfolding identity for `consistencyWeightedConst`. -/
theorem consistencyWeightedConst_def (s : ℕ) (ν CΔ2 wf M : ℝ) :
    consistencyWeightedConst s ν CΔ2 wf M =
      consistencyConst0 ν wf M + (1 + CΔ2 ^ 2) * consistencyConstS s ν wf M := by rfl

/-- Strict positivity of `consistencyWeightedConst`. -/
theorem consistencyWeightedConst_pos (s : ℕ) (ν CΔ2 wf M : ℝ) :
    0 < consistencyWeightedConst s ν CΔ2 wf M := by
  rw [consistencyWeightedConst_def]
  have := consistencyConst0_pos ν wf M; have := consistencyConstS_pos s ν wf M; positivity

/-- Monotonicity of `consistencyWeightedConst` on $[0, \infty)^4$. -/
theorem consistencyWeightedConst_mono (s : ℕ) {ν₁ ν₂ C₁ C₂ wf₁ wf₂ M₁ M₂ : ℝ}
    (hν : 0 ≤ ν₁) (hνl : ν₁ ≤ ν₂) (hC : 0 ≤ C₁) (hCl : C₁ ≤ C₂)
    (hwf : 0 ≤ wf₁) (hwfl : wf₁ ≤ wf₂) (hM : 0 ≤ M₁) (hMl : M₁ ≤ M₂) :
    consistencyWeightedConst s ν₁ C₁ wf₁ M₁ ≤ consistencyWeightedConst s ν₂ C₂ wf₂ M₂ := by
  rw [consistencyWeightedConst_def, consistencyWeightedConst_def]
  have := consistencyConst0_mono hν hνl hwf hwfl hM hMl
  have := consistencyConstS_mono s hν hνl hwf hwfl hM hMl
  have := (consistencyConstS_pos s ν₁ wf₁ M₁).le; gcongr

/-- $L^2(\mathbb{T})$ consistency estimate:
$\|\tau_h^n\|_{0,2} \le C_{\tau,0} \Delta t$ without a CFL condition. -/
theorem lpNormT_truncationError_le {s q : ℕ} {ν dt T tPrev wf M : ℝ} {f : ℝ → ℝ}
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T) (hf : MemWInftyR 1 f) (hwf : wInftyNormR 1 f ≤ wf)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u) (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) :
    lpNormT 2 (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      consistencyConst0 ν wf M * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have huP := (hreg'.1 tPrev htPrev).1; have huC := (hreg'.1 (tPrev + dt) ⟨by linarith, htT⟩).1
  have hMP := (hM tPrev htPrev).1; have hM0 : 0 ≤ M := (sobolevNormT_nonneg _ _).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg 1 f).trans hwf
  obtain ⟨hm1, hb1⟩ := tauH1_l2_le hs hν hdt0 ht0 htT hf hwf hsol hreg hM
  obtain ⟨hm2, hb2⟩ := tauH2_l2_le hs hdt0.le ht0 htT hf hwf hreg hM
  obtain ⟨hm3, hb3⟩ := tauH3_l2_le hs hν hdt0.le hdt1 hf hwf huP huC hMP
  obtain ⟨hm4p, hb4p⟩ := tauH4_l2_le hs hν hdt0.le hdt1 (by norm_num : |(1 : ℝ)| ≤ 1)
    hf hwf huP huC hMP
  obtain ⟨_, hb4m⟩ := tauH4_l2_le hs hν hdt0.le hdt1 (by norm_num : |(-1 : ℝ)| ≤ 1)
    hf hwf huP huC hMP
  have htri : lpNormT 2 (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      lpNormT 2 (tauH1 dt tPrev u) + lpNormT 2 (tauH2 f (u tPrev) (u (tPrev + dt))) +
        lpNormT 2 (tauH3 ν dt f (u tPrev) (u (tPrev + dt))) +
        lpNormT 2 (tauH4 ν dt f (u tPrev) (u (tPrev + dt)) 1) +
        lpNormT 2 (tauH4 ν dt f (u tPrev) (u (tPrev + dt)) (-1)) := by
    rw [show truncationError ν dt f (u tPrev) (u (tPrev + dt)) = _ from
      funext (truncationError_decomp hs hν hdt0 ht0 htT hsol hreg)]
    exact (lpNormT_add_le one_le_two (((hm1.add hm2).add hm3).add hm4p)).trans (add_le_add
      ((lpNormT_add_le one_le_two ((hm1.add hm2).add hm3)).trans (add_le_add
        ((lpNormT_add_le one_le_two (hm1.add hm2)).trans (add_le_add
          (lpNormT_add_le one_le_two hm1) le_rfl)) le_rfl)) le_rfl)
  set Q := (1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2); have hQ0 : 0 ≤ Q := by positivity
  have hm (a b c : ℕ) (ha : a ≤ 2 := by omega) (hb : b ≤ 4 := by omega) (hc : c ≤ 2 := by omega) :
      ν ^ a * wf ^ b * M ^ c ≤ Q := monomial_le_quad hwf0 hM0 ha hb hc
  have h1 := hm 1 0 1; have h2 := hm 0 1 2; have h3 := hm 0 1 1; have h4 := hm 0 2 1
  have h5 := hm 0 3 1; have h6 := hm 1 1 1; have h7 := hm 0 4 1; have h8 := hm 2 0 1
  simp only [pow_zero, pow_one, one_mul] at h1 h2 h3 h4 h5 h7 h8
  have hcoef : (ν * M + 2 * M ^ 2 * wf + wf * M) + 2 * wf * M ^ 2 +
      ((1 / 2 : ℝ) * wf ^ 2 + (1 / 6 : ℝ) * wf ^ 3 + ν * wf) * M +
      2 * ((4 / 3 : ℝ) * (wf ^ 4 + 4 * ν ^ 2) * M) ≤ 32 * Q := by linarith
  rw [consistencyConst0_def]
  exact (htri.trans (by linarith)).trans ((mul_le_mul_of_nonneg_right hcoef hdt0.le).trans_eq
    (by dsimp [Q]; ring))

/-- $H^s(\mathbb{T})$ regularity of the truncation error under the CFL condition. -/
theorem memPeriodicHs_truncationError {s : ℕ} (hs : 2 ≤ s) {ν dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {uPrev uCurr : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (huP : MemPeriodicHs s uPrev) (huC : MemPeriodicHs s uCurr)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ uCurr ≤ 1 / 2) :
    MemPeriodicHs s (truncationError ν dt f uPrev uCurr) :=
  truncationError_def ν dt f uPrev uCurr ▸
    (huC.sub ((huP.diffusiveStep ν dt).comp_approxChar hs hdt0 hf huC hcfl)).const_mul (1 / dt)

/-- $H^s(\mathbb{T})$-seminorm consistency estimate:
$|\tau_h^n|_{s,2} \le C_{\tau,s} \Delta t$. -/
theorem sobolevSeminormT_truncationError_le {s q : ℕ} {ν dt T tPrev wf M : ℝ} {f : ℝ → ℝ}
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T) (hf : MemWInftyR (s + 1) f)
    (hwf : wInftyNormR (s + 1) f ≤ wf) (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u) (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u (tPrev + dt)) ≤ 1 / 2) :
    sobolevSeminormT s 2 (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      consistencyConstS s ν wf M * dt := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have htPrev : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have huP := (hreg'.1 tPrev htPrev).1; have huC := (hreg'.1 (tPrev + dt) ⟨by linarith, htT⟩).1
  have hMP := (hM tPrev htPrev).1; have hMC := (hM (tPrev + dt) ⟨by linarith, htT⟩).1
  have hM0 : 0 ≤ M := (sobolevNormT_nonneg _ _).trans hMP
  have hwf0 : 0 ≤ wf := (wInftyNormR_nonneg (s + 1) f).trans hwf
  have hm1 : MemPeriodicHs s (tauH1 dt tPrev u) := by
    rw [show tauH1 dt tPrev u = fun x ↦ (1 / dt) * (u (tPrev + dt) x - u tPrev x) -
        deriv (fun τ ↦ u τ x) tPrev from funext (tauH1_apply dt tPrev u)]
    exact ((((huC.sub huP).const_mul (1 / dt)).mono (by omega : s + 2 ≤ s + 4)).sub
      (hreg'.1 tPrev htPrev).2.2).mono (by omega)
  have hb1 := tauH1_hs_le hs hν hdt0 ht0 htT hf hwf hsol hreg hM
  obtain ⟨hm2, hb2⟩ := tauH2_hs_le hs hdt0.le ht0 htT hf hwf hreg hM
  obtain ⟨hm3, hb3⟩ := tauH3_hs_le hs hν hdt0.le hdt1 hf hwf huP huC hMP hMC
  obtain ⟨hm4p, hb4p⟩ := tauH4_hs_le hs hν hdt0.le hdt1 (by norm_num : |(1 : ℝ)| ≤ 1)
    hf hwf huP huC hMP hMC hcfl
  obtain ⟨hm4m, hb4m⟩ := tauH4_hs_le hs hν hdt0.le hdt1 (by norm_num : |(-1 : ℝ)| ≤ 1)
    hf hwf huP huC hMP hMC hcfl
  have htri : sobolevSeminormT s 2 (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      sobolevSeminormT s 2 (tauH1 dt tPrev u) + hsStarNorm s (tauH2 f (u tPrev) (u (tPrev + dt))) +
        hsStarNorm s (tauH3 ν dt f (u tPrev) (u (tPrev + dt))) +
        hsStarNorm s (tauH4 ν dt f (u tPrev) (u (tPrev + dt)) 1) +
        hsStarNorm s (tauH4 ν dt f (u tPrev) (u (tPrev + dt)) (-1)) := by
    rw [show truncationError ν dt f (u tPrev) (u (tPrev + dt)) = _ from
      funext (truncationError_decomp hs hν hdt0 ht0 htT hsol hreg)]
    exact (sobolevSeminormT_add_le (((hm1.add hm2).add hm3).add hm4p) hm4m).trans (add_le_add
      ((sobolevSeminormT_add_le ((hm1.add hm2).add hm3) hm4p).trans (add_le_add
        ((sobolevSeminormT_add_le (hm1.add hm2) hm3).trans (add_le_add
          ((sobolevSeminormT_add_le hm1 hm2).trans (add_le_add le_rfl
            (sobolevSeminormT_le_hsStarNorm le_rfl hm2)))
          (sobolevSeminormT_le_hsStarNorm le_rfl hm3)))
        (sobolevSeminormT_le_hsStarNorm le_rfl hm4p))) (sobolevSeminormT_le_hsStarNorm le_rfl hm4m))
  have hsum := consistencyS_sum_le (M := M) (poly_mono_factors (s := s) M).1
    (charCompBoundPoly_pos s wf M).le (compDiffHsBoundPoly_pos s M M).le
    (by linarith [(poly_mono_factors (s := s) M).2] : 1 ≤ compHsBoundPoly s M) hν hwf0
  rw [consistencyConstS_def]
  have hsum_dt : sobolevSeminormT s 2 (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      (2 * ν * (1 + M ^ 2) + 2 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) *
          (1 + compDiffHsBoundPoly s M M + compHsBoundPoly s M) * wf * (1 + M ^ 2) +
        2 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) * (1 + compDiffHsBoundPoly s M M) * wf * M ^ 2 +
        4 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (compHsBoundPoly s M) ^ 4 *
          ((1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)) +
        2 * (6 * ((4 : ℝ) ^ (s + 2) * (s + 1 : ℝ)) ^ 4 * (1 + charCompBoundPoly s wf M) *
          (compHsBoundPoly s M) ^ 4 * ((1 + ν ^ 2) * (1 + wf ^ 2) ^ 2 * (1 + M ^ 2)))) * dt := by
    linarith [htri, hb1, hb2, hb3, hb4p, hb4m]
  exact hsum_dt.trans ((mul_le_mul_of_nonneg_right hsum hdt0.le).trans_eq (by ring))

/-- $\|\cdot\|_{s,2,*}$ consistency estimate:
$\|\tau_h^n\|_{s,2,*} \le C_{\tau,*} \Delta t$. -/
theorem hsStarNorm_truncationError_le {s q : ℕ} {ν dt T tPrev wf M : ℝ} {f : ℝ → ℝ}
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T) (hf : MemWInftyR (s + 1) f)
    (hwf : wInftyNormR (s + 1) f ≤ wf) (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u) (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u (tPrev + dt)) ≤ 1 / 2) :
    hsStarNorm s (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      consistencyStarConst s ν wf M * dt := by
  have hl2 := lpNormT_truncationError_le hs hν hdt0 hdt1 ht0 htT (hf.mono (by omega : 1 ≤ s + 1))
    ((wInftyNormR_mono (by omega : 1 ≤ s + 1) f).trans hwf) hsol hreg hM
  have hhs := sobolevSeminormT_truncationError_le hs hν hdt0 hdt1 ht0 htT hf hwf hsol hreg hM hcfl
  rw [consistencyStarConst_def]
  linarith [hsStarNorm_le_sum_c s (truncationError ν dt f (u tPrev) (u (tPrev + dt)))]

/-- Weighted $\|\cdot\|_{s,2,\Delta}$ consistency estimate:
$\|\tau_h^n\|_{s,2,\Delta} \le C_{\tau,\Delta} \Delta t$ under
$h^{2s}/\Delta t \le C_{\Delta 2}$. -/
theorem hsWeightedNorm_truncationError_le {s q : ℕ} {ν h dt T tPrev CΔ2 wf M : ℝ}
    {f : ℝ → ℝ} {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hs : 2 ≤ s) (hν : 0 ≤ ν) (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (ht0 : 0 ≤ tPrev) (htT : tPrev + dt ≤ T) (hratio : h ^ (2 * s) / dt ≤ CΔ2)
    (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u) (hreg : SolutionBochnerRegularity T s q u)
    (hM : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u (tPrev + dt)) ≤ 1 / 2) :
    hsWeightedNorm s h dt (truncationError ν dt f (u tPrev) (u (tPrev + dt))) ≤
      consistencyWeightedConst s ν CΔ2 wf M * dt := by
  have hl2 := lpNormT_truncationError_le hs hν hdt0 hdt1 ht0 htT (hf.mono (by omega : 1 ≤ s + 1))
    ((wInftyNormR_mono (by omega : 1 ≤ s + 1) f).trans hwf) hsol hreg hM
  have hhs := sobolevSeminormT_truncationError_le hs hν hdt0 hdt1 ht0 htT hf hwf hsol hreg hM hcfl
  have hC0 := (consistencyConst0_pos ν wf M).le; have hCs := (consistencyConstS_pos s ν wf M).le
  have hCΔ0 : 0 ≤ CΔ2 := (div_nonneg (pow_nonneg hh _) hdt0.le).trans hratio
  rw [hsWeightedNorm_def, consistencyWeightedConst_def, Real.sqrt_le_left (by positivity)]
  set τ := truncationError ν dt f (u tPrev) (u (tPrev + dt))
  have hsq1 : lpNormT 2 τ ^ 2 ≤ (consistencyConst0 ν wf M * dt) ^ 2 :=
    pow_le_pow_left₀ (lpNormT_nonneg 2 τ) hl2 2
  have hsq2 : sobolevSeminormT s 2 τ ^ 2 ≤ (consistencyConstS s ν wf M * dt) ^ 2 :=
    pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 τ) hhs 2
  have hCΔ : CΔ2 ≤ (1 + CΔ2 ^ 2) ^ 2 := by nlinarith [sq_nonneg (CΔ2 - 1 / 2), sq_nonneg CΔ2]
  have hrw : (h ^ (2 * s) / dt) * sobolevSeminormT s 2 τ ^ 2 ≤
      (1 + CΔ2 ^ 2) ^ 2 * (consistencyConstS s ν wf M * dt) ^ 2 :=
    (mul_le_mul hratio hsq2 (sq_nonneg _) hCΔ0).trans (mul_le_mul_of_nonneg_right hCΔ (sq_nonneg _))
  nlinarith [mul_nonneg (mul_nonneg hC0 hdt0.le) (mul_nonneg (by positivity : 0 ≤ 1 + CΔ2 ^ 2)
    (mul_nonneg hCs hdt0.le))]

end Papers.arxiv_2508_03455
