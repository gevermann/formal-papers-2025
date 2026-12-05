module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_16818.Stationarity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SBAL Smoothing Approximation, Convergence, and Algorithm 5.1

Smoothed barrier augmented Lagrangian (`SBAL`) approximation of `(SVF)` for
"A Surrogate Value Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and Ma,
`arXiv:2510.16818v1`), formalized under standard Lean axioms:

- Barrier problem `(P_x^r)`, augmented Lagrangian `\varphi_r^\rho`, explicit slack/multiplier
  functions `z_i` and `\kappa_i`, and substituted augmented Lagrangian `f_r^\rho`.
- Lemma 4.1: algebraic and complementarity identities `(1)`–`(2)` and
  partial derivatives `(3)` of `z_i` and `\kappa_i` with respect to `(x, u)`, `x`, `u`, `s`,
  and `\rho`, plus the envelope gradient identities `(4.2)–(4.3)`.
- Perturbed KKT mappings `\phi^{r,\rho}` and `\psi^{r,\rho}`, smoothed subproblem `(SVF_{r,\rho})`,
  feasibility/solution sets `\mathcal{F}_{r,\rho}` and `S_{r,\rho}`, and lower-level solution set
  `S_r^\rho(x)`.
- Theorem 4.1: outer limit inclusion `\limsup_{r\to 0,\rho\to\bar\rho}
  S_{r,\rho} \subseteq S_{SV}` under Assumptions 3.1 and 4.1.

## Main declarations

- `BilevelProgram.sbalAugLag`, `BilevelProgram.sbalSlack`, `BilevelProgram.sbalKappa`,
  `BilevelProgram.sbalReducedAugLag`, `BilevelProgram.sbalPhi`, `BilevelProgram.sbalPsi`.
- `BilevelProgram.sbalSlack_nonneg`, `BilevelProgram.sbalKappa_nonneg`,
  `BilevelProgram.sbalSlack_add_lowerCon`, `BilevelProgram.sbalSlack_mul_sbalKappa`,
  `BilevelProgram.sbalSlack_add_lowerCon_eq_zero_iff`,
  `BilevelProgram.hasFDerivAt_sbalSlack_xu`, `BilevelProgram.hasFDerivAt_sbalKappa_xu`,
  `BilevelProgram.hasFDerivAt_sbalSlack_x`, `BilevelProgram.hasFDerivAt_sbalSlack_u`,
  `BilevelProgram.hasFDerivAt_sbalSlack_s`, `BilevelProgram.hasDerivAt_sbalSlack_rho`,
  `BilevelProgram.hasFDerivAt_sbalKappa_x`, `BilevelProgram.hasFDerivAt_sbalKappa_u`,
  `BilevelProgram.hasFDerivAt_sbalKappa_s`, `BilevelProgram.hasDerivAt_sbalKappa_rho`,
  `BilevelProgram.grad₂_sbalReducedAugLag_eq_sbalPhi`,
  `BilevelProgram.gradient_sbalReducedAugLag_s_eq_sbalPsi`.
- `BilevelProgram.sbalLowerSolSet`, `BilevelProgram.IsSVFSmoothFeasible`,
  `BilevelProgram.svfSmoothFeasibleSet`, `BilevelProgram.svfSmoothSolSet`,
  `BilevelProgram.HasNonemptySBALLowerSolSet`, `BilevelProgram.IsSVFSmoothStationary`.
- `BilevelProgram.limsup_svfSmoothSolSet_subset_svfSolSet` (Theorem 4.1).
- `sbalRSeq`, `sbalRhoSeq`, `tendsto_sbalRSeq_zero`, `tendsto_sbalRhoSeq`,
  `compositeError`, `perfRatioError`, `perfRatioTime`, `perfProfile`.

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 4.
- Section 5.1: Algorithm 5.1 and parameter update sequence.
- Section 5.2: solution/objective/composite error and Dolan–Moré performance
  profiles.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

namespace BilevelProgram
variable {d l m : ℕ}

/-! ### SBAL Functions and Lemma 4.1 -/

/-- Augmented Lagrangian `\varphi_r^\rho(x, u, z, s)` of the barrier-regularized lower-level
problem `(P_x^r)`. -/
noncomputable def sbalAugLag (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (z s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.lowerObj (x, u) + ∑ i, (-r * Real.log (z i) + s i * (z i + P.lowerCon i (x, u)) +
    (1 / (2 * rho)) * (z i + P.lowerCon i (x, u)) ^ 2)
/-- Explicit SBAL slack variable `z_i(x, u, s_i, r, ρ)`. -/
noncomputable def sbalSlack (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) -
    (rho * s_i + P.lowerCon i (x, u)))
/-- Explicit SBAL shifted multiplier variable `\kappa_i(x, u, s_i, r, ρ)`. -/
noncomputable def sbalKappa (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) +
    (rho * s_i + P.lowerCon i (x, u)))
/-- Substituted SBAL augmented Lagrangian `f_r^\rho(x, u, s)`. -/
noncomputable def sbalReducedAugLag (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.sbalAugLag r rho x u (WithLp.toLp 2 fun i ↦ P.sbalSlack i x u (s i) r rho) s
/-- Perturbed lower-level stationarity residual `\phi^{r,\rho}(x, u, s)`. -/
noncomputable def sbalPhi (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) :=
  P.lowerGradY x u + ∑ i, (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u
/-- Perturbed lower-level complementarity residual `\psi^{r,\rho}(x, u, s)`. -/
noncomputable def sbalPsi (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)

/-- Definitional unfolding of `sbalAugLag`. -/
theorem sbalAugLag_def (P : BilevelProgram d l m) (r rho : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (z s : EuclideanSpace ℝ (Fin m)) :
    P.sbalAugLag r rho x u z s = P.lowerObj (x, u) + ∑ i, (-r * Real.log (z i) +
      s i * (z i + P.lowerCon i (x, u)) + (1 / (2 * rho)) * (z i + P.lowerCon i (x, u)) ^ 2) :=
  rfl
/-- Definitional unfolding of `sbalSlack`. -/
theorem sbalSlack_def (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) :
    P.sbalSlack i x u s_i r rho = (1 / 2 : ℝ) *
      (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) -
        (rho * s_i + P.lowerCon i (x, u))) := rfl
/-- Definitional unfolding of `sbalKappa`. -/
theorem sbalKappa_def (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) :
    P.sbalKappa i x u s_i r rho = (1 / 2 : ℝ) *
      (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) +
        (rho * s_i + P.lowerCon i (x, u))) := rfl
/-- Definitional unfolding of `sbalReducedAugLag`. -/
theorem sbalReducedAugLag_def (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : P.sbalReducedAugLag r rho x u s =
    P.sbalAugLag r rho x u (WithLp.toLp 2 fun i ↦ P.sbalSlack i x u (s i) r rho) s := rfl
/-- Definitional unfolding of `sbalPhi`. -/
theorem sbalPhi_def (P : BilevelProgram d l m) (r rho : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : P.sbalPhi r rho x u s =
    P.lowerGradY x u + ∑ i, (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u := rfl
/-- Definitional unfolding of `sbalPsi`. -/
theorem sbalPsi_def (P : BilevelProgram d l m) (r rho : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : P.sbalPsi r rho x u s =
    WithLp.toLp 2 fun i ↦ P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u) := rfl
/-- Componentwise evaluation of `sbalPsi`. -/
@[simp, grind =] theorem sbalPsi_apply (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalPsi r rho x u s i = P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u) := rfl

private lemma sbalRad_ge_abs (a r rho : ℝ) (hr : 0 ≤ r) (hrho : 0 ≤ rho) :
    |a| ≤ Real.sqrt (a ^ 2 + 4 * r * rho) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hr hrho])
private lemma sbalRad_pos (a r rho : ℝ) (hr : 0 < r) (hrho : 0 < rho) :
    0 < a ^ 2 + 4 * r * rho := by positivity

/-- Lemma 4.1(1a): `z_i ≥ 0` for `r ≥ 0` and `ρ > 0`. -/
theorem sbalSlack_nonneg (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) (hr : 0 ≤ r) (hrho : 0 < rho) :
    0 ≤ P.sbalSlack i x u s_i r rho := by
  rw [sbalSlack_def]
  linarith [(le_abs_self _).trans (sbalRad_ge_abs (rho * s_i + P.lowerCon i (x, u)) r rho hr
    hrho.le)]
/-- Lemma 4.1(1b): `\kappa_i ≥ 0` for `r ≥ 0` and `ρ > 0`. -/
theorem sbalKappa_nonneg (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) (hr : 0 ≤ r) (hrho : 0 < rho) :
    0 ≤ P.sbalKappa i x u s_i r rho := by
  rw [sbalKappa_def]
  linarith [(neg_le_abs _).trans (sbalRad_ge_abs (rho * s_i + P.lowerCon i (x, u)) r rho hr
    hrho.le)]
/-- Strict positivity of `z_i` when `r > 0` and `ρ > 0`. -/
theorem sbalSlack_pos (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) (hr : 0 < r) (hrho : 0 < rho) :
    0 < P.sbalSlack i x u s_i r rho := by
  rw [sbalSlack_def]; set a := rho * s_i + P.lowerCon i (x, u)
  have hlt : a ^ 2 < a ^ 2 + 4 * r * rho := by linarith [mul_pos hr hrho]
  have habs : |a| < Real.sqrt (a ^ 2 + 4 * r * rho) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [(le_abs_self a).trans_lt habs]
/-- Strict positivity of `\kappa_i` when `r > 0` and `ρ > 0`. -/
theorem sbalKappa_pos (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) (hr : 0 < r) (hrho : 0 < rho) :
    0 < P.sbalKappa i x u s_i r rho := by
  rw [sbalKappa_def]; set a := rho * s_i + P.lowerCon i (x, u)
  have hlt : a ^ 2 < a ^ 2 + 4 * r * rho := by linarith [mul_pos hr hrho]
  have habs : |a| < Real.sqrt (a ^ 2 + 4 * r * rho) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [(neg_le_abs a).trans_lt habs]
/-- Lemma 4.1(1c): `z_i + g_i(x, u) = κ_i - ρ s_i`. -/
theorem sbalSlack_add_lowerCon (P : BilevelProgram d l m) (i : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) :
    P.sbalSlack i x u s_i r rho + P.lowerCon i (x, u) =
      P.sbalKappa i x u s_i r rho - rho * s_i := by
  rw [sbalSlack_def, sbalKappa_def]; ring
/-- Sum identity `z_i + κ_i = √((ρ s_i + g_i(x, u))² + 4 r ρ)`. -/
theorem sbalSlack_add_sbalKappa (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ) :
    P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho =
      Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) := by
  rw [sbalSlack_def, sbalKappa_def]; ring
/-- Lemma 4.1(1d): `z_i * κ_i = ρ * r` for `r ≥ 0` and `ρ > 0`. -/
theorem sbalSlack_mul_sbalKappa (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ)
    (hr : 0 ≤ r) (hrho : 0 < rho) :
    P.sbalSlack i x u s_i r rho * P.sbalKappa i x u s_i r rho = rho * r := by
  rw [sbalSlack_def, sbalKappa_def]
  have hsq : Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) ^ 2 =
      (rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho :=
    Real.sq_sqrt (by positivity)
  linarith [show (1 / 2 : ℝ) * (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) -
      (rho * s_i + P.lowerCon i (x, u))) * ((1 / 2 : ℝ) *
        (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) +
        (rho * s_i + P.lowerCon i (x, u)))) = (1 / 4 : ℝ) *
      (Real.sqrt ((rho * s_i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho) ^ 2 -
        (rho * s_i + P.lowerCon i (x, u)) ^ 2) by ring]

/-- Lemma 4.1(2): `g_i(x, u) + z_i = 0` iff `g_i(x, u) ≤ 0`, `s_i ≥ 0`, and
`s_i * g_i(x, u) = -r`. -/
theorem sbalSlack_add_lowerCon_eq_zero_iff (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ)
    (hr : 0 ≤ r) (hrho : 0 < rho) :
    P.lowerCon i (x, u) + P.sbalSlack i x u s_i r rho = 0 ↔
      P.lowerCon i (x, u) ≤ 0 ∧ 0 ≤ s_i ∧ s_i * P.lowerCon i (x, u) = -r := by
  have hz_nn := P.sbalSlack_nonneg i x u s_i r rho hr hrho
  have hk_nn := P.sbalKappa_nonneg i x u s_i r rho hr hrho
  have hadd := P.sbalSlack_add_lowerCon i x u s_i r rho
  have hmul := P.sbalSlack_mul_sbalKappa i x u s_i r rho hr hrho
  constructor
  · intro h0
    have hzk : P.sbalSlack i x u s_i r rho = -P.lowerCon i (x, u) := by linarith
    have hk_eq : P.sbalKappa i x u s_i r rho = rho * s_i := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · have : 0 ≤ rho * s_i := hk_eq ▸ hk_nn
      exact (mul_nonneg_iff_of_pos_left hrho).1 this
    · rw [hzk, hk_eq] at hmul
      have : rho * (s_i * P.lowerCon i (x, u)) = rho * (-r) := by linarith
      exact mul_left_cancel₀ hrho.ne' this
  · rintro ⟨hg, hs, hsg⟩
    set a := rho * s_i + P.lowerCon i (x, u)
    set d := rho * s_i - P.lowerCon i (x, u)
    have hd_nn : 0 ≤ d := by nlinarith [mul_nonneg hrho.le hs]
    have hd_sq : d ^ 2 = a ^ 2 + 4 * r * rho := by dsimp [d, a]; linear_combination -4 * rho * hsg
    have hsqrt : Real.sqrt (a ^ 2 + 4 * r * rho) = d := by rw [← hd_sq, Real.sqrt_sq hd_nn]
    rw [sbalSlack_def]; change P.lowerCon i (x, u) + (1 / 2 : ℝ) *
      (Real.sqrt (a ^ 2 + 4 * r * rho) - a) = 0
    rw [hsqrt]; dsimp [d, a]; ring

/-- At `r = 0`, `z_i + g_i = 0` reduces to complementarity `g_i ≤ 0 ∧ s_i ≥ 0 ∧ s_i g_i = 0`,
and `κ_i / ρ = s_i`. -/
theorem sbalKappa_div_rho_of_r_zero (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i rho : ℝ)
    (hrho : 0 < rho) :
    (P.lowerCon i (x, u) + P.sbalSlack i x u s_i 0 rho = 0 →
      P.sbalKappa i x u s_i 0 rho / rho = s_i) ∧
    (0 < P.sbalSlack i x u s_i 0 rho → P.sbalKappa i x u s_i 0 rho = 0) := by
  have hmul := P.sbalSlack_mul_sbalKappa i x u s_i 0 rho le_rfl hrho
  rw [mul_zero] at hmul
  refine ⟨fun h0 ↦ ?_, fun hzpos ↦ (mul_eq_zero.1 hmul).resolve_left hzpos.ne'⟩
  have hadd := P.sbalSlack_add_lowerCon i x u s_i 0 rho
  have hk_eq : P.sbalKappa i x u s_i 0 rho = rho * s_i := by linarith
  rw [hk_eq, mul_div_cancel_left₀ _ hrho.ne']

private lemma hasFDerivAt_sbalSlack_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {a' : E →L[ℝ] ℝ} {x : E} {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    (ha : HasFDerivAt a a' x) :
    let z := fun y ↦ (1 / 2 : ℝ) * (Real.sqrt ((a y) ^ 2 + 4 * r * rho) - a y)
    let k := fun y ↦ (1 / 2 : ℝ) * (Real.sqrt ((a y) ^ 2 + 4 * r * rho) + a y)
    HasFDerivAt z ((-z x / (z x + k x)) • a') x := by
  intro z k
  set D := z x + k x
  have hD_eq : D = Real.sqrt ((a x) ^ 2 + 4 * r * rho) := by dsimp [D, z, k]; ring
  have hrad_pos : 0 < (a x) ^ 2 + 4 * r * rho := sbalRad_pos (a x) r rho hr hrho
  have hD_pos : 0 < D := hD_eq ▸ Real.sqrt_pos.2 hrad_pos
  have hsq : HasFDerivAt (fun y ↦ (a y) ^ 2 + 4 * r * rho) ((2 * a x) • a') x := by
    refine ((ha.pow 2).add_const (4 * r * rho)).congr_fderiv ?_
    congr 1; simp
  have hsqrt : HasFDerivAt (fun y ↦ Real.sqrt ((a y) ^ 2 + 4 * r * rho)) ((a x / D) • a') x := by
    have h0 := hsq.sqrt hrad_pos.ne'
    rw [← hD_eq, smul_smul] at h0
    refine h0.congr_fderiv ?_
    congr 1; field_simp [hD_pos.ne']
  have hsub := (hsqrt.sub ha).const_mul (1 / 2 : ℝ)
  have hcoeff : (1 / 2 : ℝ) * (a x / D - 1) = -z x / D := by
    change (1 / 2 : ℝ) * (a x / D - 1) =
      -((1 / 2 : ℝ) * (Real.sqrt ((a x) ^ 2 + 4 * r * rho) - a x)) / D
    rw [← hD_eq]; field_simp [hD_pos.ne']; ring
  refine hsub.congr_fderiv ?_
  change (1 / 2 : ℝ) • ((a x / D) • a' - a') = (-z x / D) • a'
  nth_rw 2 [← one_smul ℝ a']; rw [← sub_smul, smul_smul, hcoeff]

/-- Lemma 4.1(3a): partial derivative `∇_1 z_i = -(z_i / (z_i + κ_i)) ∇_1 g_i(x, u)`. -/
theorem hasFDerivAt_sbalSlack_x {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hgx : DifferentiableAt ℝ (fun x' ↦ P.lowerCon i (x', u)) x) :
    HasFDerivAt (fun x' ↦ P.sbalSlack i x' u s_i r rho)
      ((-P.sbalSlack i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x) x :=
  hasFDerivAt_sbalSlack_core hr hrho (hgx.hasFDerivAt.const_add (rho * s_i))

/-- Lemma 4.1(3b): partial derivative `∇_2 z_i = -(z_i / (z_i + κ_i)) ∇_2 g_i(x, u)`. -/
theorem hasFDerivAt_sbalSlack_u {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hgu : DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :
    HasFDerivAt (fun u' ↦ P.sbalSlack i x u' s_i r rho)
      ((-P.sbalSlack i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u :=
  hasFDerivAt_sbalSlack_core hr hrho (hgu.hasFDerivAt.const_add (rho * s_i))

/-- Lemma 4.1(3c): partial derivative `∇_s z_i = -(ρ z_i / (z_i + κ_i)) e_i`. -/
theorem hasFDerivAt_sbalSlack_s (P : BilevelProgram d l m) (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ P.sbalSlack i x u (s' i) r rho)
      ((-rho * P.sbalSlack i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s := by
  have ha : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ rho * s' i + P.lowerCon i (x, u))
      (rho • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).hasFDerivAt.const_mul rho).add_const _
  refine (hasFDerivAt_sbalSlack_core hr hrho ha).congr_fderiv ?_
  rw [smul_smul]; congr 1
  change (-P.sbalSlack i x u (s i) r rho /
    (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) * rho =
    -rho * P.sbalSlack i x u (s i) r rho /
      (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)
  ring

private lemma sbalKappa_div_eq {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) :
    -P.sbalSlack i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho) + 1 =
      P.sbalKappa i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho) := by
  have hsum_pos : 0 < P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho :=
    add_pos (P.sbalSlack_pos i x u s_i r rho hr hrho) (P.sbalKappa_pos i x u s_i r rho hr hrho)
  field_simp [hsum_pos.ne']; ring

/-- Lemma 4.1(3d): partial derivative `∇_1 κ_i = (κ_i / (z_i + κ_i)) ∇_1 g_i(x, u)`. -/
theorem hasFDerivAt_sbalKappa_x {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hgx : DifferentiableAt ℝ (fun x' ↦ P.lowerCon i (x', u)) x) :
    HasFDerivAt (fun x' ↦ P.sbalKappa i x' u s_i r rho)
      ((P.sbalKappa i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x) x := by
  have h0 := (((P.hasFDerivAt_sbalSlack_x i hr hrho x u s_i hgx).add hgx.hasFDerivAt).add_const
    (rho * s_i))
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.add_apply]; rw [P.sbalSlack_add_lowerCon]; ring
  · nth_rw 2 [← one_smul ℝ (fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x)]
    rw [← add_smul, P.sbalKappa_div_eq i hr hrho x u s_i]

/-- Lemma 4.1(3e): partial derivative `∇_2 κ_i = (κ_i / (z_i + κ_i)) ∇_2 g_i(x, u)`. -/
theorem hasFDerivAt_sbalKappa_u {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hgu : DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :
    HasFDerivAt (fun u' ↦ P.sbalKappa i x u' s_i r rho)
      ((P.sbalKappa i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u := by
  have h0 := (((P.hasFDerivAt_sbalSlack_u i hr hrho x u s_i hgu).add hgu.hasFDerivAt).add_const
    (rho * s_i))
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.add_apply]; rw [P.sbalSlack_add_lowerCon]; ring
  · nth_rw 2 [← one_smul ℝ (fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u)]
    rw [← add_smul, P.sbalKappa_div_eq i hr hrho x u s_i]

/-- Lemma 4.1(3f): partial derivative `∇_s κ_i = (ρ κ_i / (z_i + κ_i)) e_i`. -/
theorem hasFDerivAt_sbalKappa_s (P : BilevelProgram d l m) (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ P.sbalKappa i x u (s' i) r rho)
      ((rho * P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s := by
  have hs_lin : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ rho * s' i)
      (rho • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).hasFDerivAt.const_mul rho
  have h0 := (((P.hasFDerivAt_sbalSlack_s i hr hrho x u s).add_const (P.lowerCon i (x, u))).add
    hs_lin)
  have hsum_pos : 0 < P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho :=
    add_pos (P.sbalSlack_pos i x u (s i) r rho hr hrho)
      (P.sbalKappa_pos i x u (s i) r rho hr hrho)
  have hcoeff : -rho * P.sbalSlack i x u (s i) r rho /
      (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) + rho =
      rho * P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) := by
    field_simp [hsum_pos.ne']; ring
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.add_apply]; rw [P.sbalSlack_add_lowerCon]; ring
  · rw [← add_smul, hcoeff]

/-- Lemma 4.1(3): joint derivative `∇_{12} z_i = -(z_i / (z_i + κ_i)) ∇ g_i(x, u)`. -/
theorem hasFDerivAt_sbalSlack_xu {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hg : DifferentiableAt ℝ (P.lowerCon i) (x, u)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.sbalSlack i p.1 p.2 s_i r rho)
      ((-P.sbalSlack i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (P.lowerCon i) (x, u)) (x, u) := by
  have hg' : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerCon i (p.1, p.2)) (fderiv ℝ (P.lowerCon i) (x, u)) (x, u) := hg.hasFDerivAt
  have hcore := hasFDerivAt_sbalSlack_core hr hrho (hg'.const_add (rho * s_i))
  exact (hcore.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv rfl

/-- Lemma 4.1(3): joint derivative `∇_{12} κ_i = (κ_i / (z_i + κ_i)) ∇ g_i(x, u)`. -/
theorem hasFDerivAt_sbalKappa_xu {P : BilevelProgram d l m} (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) (hg : DifferentiableAt ℝ (P.lowerCon i) (x, u)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.sbalKappa i p.1 p.2 s_i r rho)
      ((P.sbalKappa i x u s_i r rho /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) •
        fderiv ℝ (P.lowerCon i) (x, u)) (x, u) := by
  have hg' : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerCon i (p.1, p.2)) (fderiv ℝ (P.lowerCon i) (x, u)) (x, u) := hg.hasFDerivAt
  have h0 := ((P.hasFDerivAt_sbalSlack_xu i hr hrho x u s_i hg).add hg').add_const (rho * s_i)
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.add_apply]; rw [P.sbalSlack_add_lowerCon]; ring
  · nth_rw 2 [← one_smul ℝ (fderiv ℝ (P.lowerCon i) (x, u))]
    rw [← add_smul, P.sbalKappa_div_eq i hr hrho x u s_i]

/-- Lemma 4.1(3): partial derivative `∂_ρ z_i = (r - s_i z_i) / (z_i + κ_i)` for `r, ρ > 0`. -/
theorem hasDerivAt_sbalSlack_rho (P : BilevelProgram d l m) (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) :
    HasDerivAt (fun rho' ↦ P.sbalSlack i x u s_i r rho')
      ((r - s_i * P.sbalSlack i x u s_i r rho) /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) rho := by
  let a := fun rho' : ℝ ↦ rho' * s_i + P.lowerCon i (x, u)
  have ha : HasDerivAt a s_i rho :=
    (((hasDerivAt_id rho).mul_const s_i).add_const
      (P.lowerCon i (x, u))).congr_deriv (one_mul s_i)
  have hrad : HasDerivAt (fun rho' ↦ (a rho') ^ 2 + 4 * r * rho')
      (2 * a rho * s_i + 4 * r) rho := by
    have h1 : HasDerivAt (fun rho' ↦ (a rho') ^ 2) (s_i * a rho + a rho * s_i) rho :=
      (ha.mul ha).congr_of_eventuallyEq (Eventually.of_forall fun rho' ↦ sq (a rho'))
    have h2 : HasDerivAt (fun rho' ↦ 4 * r * rho') (4 * r * 1) rho :=
      (hasDerivAt_id rho).const_mul (4 * r)
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv
      (by ring)
    dsimp only [Pi.add_apply]
  have hrad_pos : 0 < (a rho) ^ 2 + 4 * r * rho := sbalRad_pos (a rho) r rho hr hrho
  have hD : P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho =
      Real.sqrt ((a rho) ^ 2 + 4 * r * rho) :=
    P.sbalSlack_add_sbalKappa i x u s_i r rho
  have hD_pos : 0 < P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho :=
    add_pos (P.sbalSlack_pos i x u s_i r rho hr hrho)
      (P.sbalKappa_pos i x u s_i r rho hr hrho)
  have ha_eq : a rho = (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho) -
      2 * P.sbalSlack i x u s_i r rho := by
    rw [hD, sbalSlack_def]; ring
  have h0 := ((hrad.sqrt hrad_pos.ne').sub ha).const_mul (1 / 2 : ℝ)
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, sbalSlack]
  · rw [← hD, ha_eq]; field_simp [hD_pos.ne']; ring

/-- Lemma 4.1(3): partial derivative `∂_ρ κ_i = (r + s_i κ_i) / (z_i + κ_i)` for `r, ρ > 0`. -/
theorem hasDerivAt_sbalKappa_rho (P : BilevelProgram d l m) (i : Fin m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s_i : ℝ) :
    HasDerivAt (fun rho' ↦ P.sbalKappa i x u s_i r rho')
      ((r + s_i * P.sbalKappa i x u s_i r rho) /
        (P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho)) rho := by
  have hlin : HasDerivAt (fun rho' : ℝ ↦ rho' * s_i) s_i rho :=
    ((hasDerivAt_id rho).mul_const s_i).congr_deriv (one_mul s_i)
  have h0 := ((P.hasDerivAt_sbalSlack_rho i hr hrho x u s_i).add_const
    (P.lowerCon i (x, u))).add hlin
  have hD_pos : 0 < P.sbalSlack i x u s_i r rho + P.sbalKappa i x u s_i r rho :=
    add_pos (P.sbalSlack_pos i x u s_i r rho hr hrho) (P.sbalKappa_pos i x u s_i r rho hr hrho)
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun rho' ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply]; linarith [P.sbalSlack_add_lowerCon i x u s_i r rho']
  · field_simp [hD_pos.ne']; ring

private lemma sbal_envelope_coeff (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ)
    (hr : 0 < r) (hrho : 0 < rho) :
    -r / P.sbalSlack i x u s_i r rho + s_i +
      (1 / rho) * (P.sbalSlack i x u s_i r rho + P.lowerCon i (x, u)) = 0 := by
  have hz_pos := P.sbalSlack_pos i x u s_i r rho hr hrho
  have hmul := P.sbalSlack_mul_sbalKappa i x u s_i r rho hr.le hrho
  rw [P.sbalSlack_add_lowerCon i x u s_i r rho]
  field_simp [hz_pos.ne', hrho.ne']; linarith

private lemma sbal_penalty_coeff (P : BilevelProgram d l m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s_i r rho : ℝ)
    (hrho : 0 < rho) :
    s_i + (1 / rho) * (P.sbalSlack i x u s_i r rho + P.lowerCon i (x, u)) =
      P.sbalKappa i x u s_i r rho / rho := by
  rw [P.sbalSlack_add_lowerCon i x u s_i r rho]
  field_simp [hrho.ne']; ring

/-- Envelope gradient identity `(4.2)`:
`\nabla_2 f_r^\rho(x, u, s) = \phi^{r,\rho}(x, u, s)`. -/
theorem grad₂_sbalReducedAugLag_eq_sbalPhi {P : BilevelProgram d l m} {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m))
    (hfu : DifferentiableAt ℝ (fun u' ↦ P.lowerObj (x, u')) u)
    (hgu : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :
    grad₂ (fun p ↦ P.sbalReducedAugLag r rho p.1 p.2 s) x u = P.sbalPhi r rho x u s := by
  have hterm : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun u' ↦ -r * Real.log (P.sbalSlack i x u' (s i) r rho) +
        s i * (P.sbalSlack i x u' (s i) r rho + P.lowerCon i (x, u')) +
        (1 / (2 * rho)) * (P.sbalSlack i x u' (s i) r rho + P.lowerCon i (x, u')) ^ 2)
      ((P.sbalKappa i x u (s i) r rho / rho) •
        fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u := by
    intro i _
    have hz_pos := P.sbalSlack_pos i x u (s i) r rho hr hrho
    have hz := P.hasFDerivAt_sbalSlack_u i hr hrho x u (s i) (hgu i)
    have hg := (hgu i).hasFDerivAt
    have hzg : HasFDerivAt (fun u' ↦ P.sbalSlack i x u' (s i) r rho + P.lowerCon i (x, u'))
        ((-P.sbalSlack i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
          fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u +
          fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u := by
      refine (hz.add hg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
      dsimp only [Pi.add_apply]
    have hlog := ((Real.hasDerivAt_log hz_pos.ne').comp_hasFDerivAt u hz).const_mul (-r)
    have hlin := hzg.const_mul (s i)
    have hsq := (hzg.mul hzg).const_mul (1 / (2 * rho))
    refine (((hlog.add hlin).add hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun u' ↦ ?_)).congr_fderiv ?_
    · dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]; rw [sq]
    · ext du
      simp only [add_apply, smul_apply, smul_eq_mul]
      have henv := P.sbal_envelope_coeff i x u (s i) r rho hr hrho
      have hpen := P.sbal_penalty_coeff i x u (s i) r rho hrho
      have hc1 : (-r) * (P.sbalSlack i x u (s i) r rho)⁻¹ + s i +
          (1 / (2 * rho)) * ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
            (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) = 0 := by
        have hrew : (-r) * (P.sbalSlack i x u (s i) r rho)⁻¹ + s i +
            (1 / (2 * rho)) * ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
              (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) =
            -r / P.sbalSlack i x u (s i) r rho + s i +
              (1 / rho) * (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) := by
          field_simp [hz_pos.ne', hrho.ne']; ring
        rw [hrew]; exact henv
      have hc2 : s i + (1 / (2 * rho)) *
          ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
            (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) =
          P.sbalKappa i x u (s i) r rho / rho := by
        rw [show (1 / (2 * rho)) *
            ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
              (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) =
            (1 / rho) * (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) by
          field_simp [hrho.ne']; ring]
        exact hpen
      linear_combination
        ((-P.sbalSlack i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) *
          (fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u du)) * hc1 +
        (fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u du) * hc2
  have htot : HasFDerivAt (fun u' ↦ P.sbalReducedAugLag r rho x u' s)
      (fderiv ℝ (fun u' ↦ P.lowerObj (x, u')) u + ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u := by
    refine (hfu.hasFDerivAt.add (HasFDerivAt.fun_sum hterm)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)
    dsimp only [Pi.add_apply, sbalReducedAugLag, sbalAugLag, WithLp.ofLp_toLp]
  refine ext_inner_right ℝ fun du ↦ ?_
  rw [inner_grad₂_eq_fderiv, htot.fderiv, add_apply, sum_apply, sbalPhi_def, inner_add_left,
    sum_inner, lowerGradY_def, inner_grad₂_eq_fderiv]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, real_inner_smul_left, lowerConGradY_def, inner_grad₂_eq_fderiv]

/-- Envelope gradient identity `(4.3)`:
`\nabla_s f_r^\rho(x, u, s) = \psi^{r,\rho}(x, u, s)`. -/
theorem gradient_sbalReducedAugLag_s_eq_sbalPsi (P : BilevelProgram d l m) {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    gradient (fun s' ↦ P.sbalReducedAugLag r rho x u s') s = P.sbalPsi r rho x u s := by
  have hterm : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun s' : EuclideanSpace ℝ (Fin m) ↦ -r * Real.log (P.sbalSlack i x u (s' i) r rho) +
        s' i * (P.sbalSlack i x u (s' i) r rho + P.lowerCon i (x, u)) +
        (1 / (2 * rho)) * (P.sbalSlack i x u (s' i) r rho + P.lowerCon i (x, u)) ^ 2)
      ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s := by
    intro i _
    let pi_i := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i
    have hz_pos := P.sbalSlack_pos i x u (s i) r rho hr hrho
    have hz := P.hasFDerivAt_sbalSlack_s i hr hrho x u s
    have hzg : HasFDerivAt
        (fun s' : EuclideanSpace ℝ (Fin m) ↦
          P.sbalSlack i x u (s' i) r rho + P.lowerCon i (x, u))
        ((-rho * P.sbalSlack i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) • pi_i) s :=
      hz.add_const (P.lowerCon i (x, u))
    have hlog := ((Real.hasDerivAt_log hz_pos.ne').comp_hasFDerivAt s hz).const_mul (-r)
    have hmul := pi_i.hasFDerivAt.mul hzg
    have hsq := (hzg.mul hzg).const_mul (1 / (2 * rho))
    refine (((hlog.add hmul).add hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun s' ↦ ?_)).congr_fderiv ?_
    · dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [sq]; rfl
    · ext ds
      have hpi_s : pi_i s = s i := rfl
      simp only [add_apply, smul_apply, smul_eq_mul, hpi_s]
      have henv := P.sbal_envelope_coeff i x u (s i) r rho hr hrho
      have hc1 : (-r) * (P.sbalSlack i x u (s i) r rho)⁻¹ + s i +
          (1 / (2 * rho)) * ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
            (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) = 0 := by
        have hrew : (-r) * (P.sbalSlack i x u (s i) r rho)⁻¹ + s i +
            (1 / (2 * rho)) * ((P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) +
              (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u))) =
            -r / P.sbalSlack i x u (s i) r rho + s i +
              (1 / rho) * (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) := by
          field_simp [hz_pos.ne', hrho.ne']; ring
        rw [hrew]; exact henv
      linear_combination
        ((-rho * P.sbalSlack i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) * pi_i ds) * hc1
  have htot : HasFDerivAt (fun s' ↦ P.sbalReducedAugLag r rho x u s')
      (∑ i, (P.sbalSlack i x u (s i) r rho + P.lowerCon i (x, u)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s := by
    refine ((HasFDerivAt.fun_sum hterm).const_add (P.lowerObj (x, u))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)
    dsimp only [sbalReducedAugLag, sbalAugLag, WithLp.ofLp_toLp]
  refine ext_inner_right ℝ fun ds ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, htot.fderiv, sum_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sbalPsi_apply, mul_comm]

/-- Joint continuity of `sbalSlack` on `(x, u, s, r, ρ)` when `g_i` is continuous. -/
theorem continuous_sbalSlack {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
      P.sbalSlack i p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have ha : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
        p.2.2.2.2 * p.2.2.1 + P.lowerCon i (p.1, p.2.1)) :=
    (continuous_snd.snd.snd.snd.mul continuous_snd.snd.fst).add
      (hg.comp (continuous_fst.prodMk continuous_snd.fst))
  have hrad : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
        (p.2.2.2.2 * p.2.2.1 + P.lowerCon i (p.1, p.2.1)) ^ 2 +
          4 * p.2.2.2.1 * p.2.2.2.2) :=
    (ha.pow 2).add ((continuous_const.mul continuous_snd.snd.snd.fst).mul
      continuous_snd.snd.snd.snd)
  exact continuous_const.mul (hrad.sqrt.sub ha)

/-- Joint continuity of `sbalKappa` on `(x, u, s, r, ρ)` when `g_i` is continuous. -/
theorem continuous_sbalKappa {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
      P.sbalKappa i p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have ha : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
        p.2.2.2.2 * p.2.2.1 + P.lowerCon i (p.1, p.2.1)) :=
    (continuous_snd.snd.snd.snd.mul continuous_snd.snd.fst).add
      (hg.comp (continuous_fst.prodMk continuous_snd.fst))
  have hrad : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) × ℝ × ℝ × ℝ ↦
        (p.2.2.2.2 * p.2.2.1 + P.lowerCon i (p.1, p.2.1)) ^ 2 +
          4 * p.2.2.2.1 * p.2.2.2.2) :=
    (ha.pow 2).add ((continuous_const.mul continuous_snd.snd.snd.fst).mul
      continuous_snd.snd.snd.snd)
  exact continuous_const.mul (hrad.sqrt.add ha)

/-! ### Smoothed Subproblems `(SVF_{r,\rho})` and Theorem 4.1 -/

/-- Solution set `S_r^\rho(x)` of the smoothed lower-level KKT system `(4.2)–(4.3)`. -/
def sbalLowerSolSet (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  {q | P.sbalPhi r rho x q.1 q.2 = 0 ∧ P.sbalPsi r rho x q.1 q.2 = 0}
/-- Definitional unfolding of `sbalLowerSolSet`. -/
theorem sbalLowerSolSet_def (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : P.sbalLowerSolSet r rho x =
    {q | P.sbalPhi r rho x q.1 q.2 = 0 ∧ P.sbalPsi r rho x q.1 q.2 = 0} := rfl
/-- Membership in `sbalLowerSolSet`. -/
@[simp, grind =] theorem mem_sbalLowerSolSet_iff (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (u, s) ∈ P.sbalLowerSolSet r rho x ↔
      P.sbalPhi r rho x u s = 0 ∧ P.sbalPsi r rho x u s = 0 := Iff.rfl

/-- Feasibility of `(x, y, u, s)` for the smoothed subproblem `(SVF_{r,\rho})`. -/
def IsSVFSmoothFeasible (P : BilevelProgram d l m) (r rho : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.lowerObj (x, y) - P.lowerObj (x, u) ≤ 0 ∧ (u, s) ∈ P.sbalLowerSolSet r rho x ∧
    P.IsLowerFeasible x y
/-- Feasible region `\mathcal{F}_{r,\rho}` of `(SVF_{r,\rho})`. -/
def svfSmoothFeasibleSet (P : BilevelProgram d l m) (r rho : ℝ) : Set (SVFPoint d l m) :=
  {q | P.IsSVFSmoothFeasible r rho q.1 q.2.1 q.2.2.1 q.2.2.2}
/-- Global optimal solution set `S_{r,\rho}` of `(SVF_{r,\rho})`. -/
def svfSmoothSolSet (P : BilevelProgram d l m) (r rho : ℝ) : Set (SVFPoint d l m) :=
  {q | q ∈ P.svfSmoothFeasibleSet r rho ∧
    ∀ q' ∈ P.svfSmoothFeasibleSet r rho, P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1)}
/-- Definitional unfolding of `IsSVFSmoothFeasible`. -/
theorem isSVFSmoothFeasible_def (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : P.IsSVFSmoothFeasible r rho x y u s ↔
    P.lowerObj (x, y) - P.lowerObj (x, u) ≤ 0 ∧ (u, s) ∈ P.sbalLowerSolSet r rho x ∧
      P.IsLowerFeasible x y := Iff.rfl
/-- Definitional unfolding of `svfSmoothFeasibleSet`. -/
theorem svfSmoothFeasibleSet_def (P : BilevelProgram d l m) (r rho : ℝ) :
    P.svfSmoothFeasibleSet r rho =
      {q | P.IsSVFSmoothFeasible r rho q.1 q.2.1 q.2.2.1 q.2.2.2} := rfl
/-- Membership in `svfSmoothFeasibleSet`. -/
@[simp, grind =] theorem mem_svfSmoothFeasibleSet_iff (P : BilevelProgram d l m) (r rho : ℝ)
    (q : SVFPoint d l m) :
    q ∈ P.svfSmoothFeasibleSet r rho ↔ P.IsSVFSmoothFeasible r rho q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  Iff.rfl
/-- Definitional unfolding of `svfSmoothSolSet`. -/
theorem svfSmoothSolSet_def (P : BilevelProgram d l m) (r rho : ℝ) :
    P.svfSmoothSolSet r rho = {q | q ∈ P.svfSmoothFeasibleSet r rho ∧
      ∀ q' ∈ P.svfSmoothFeasibleSet r rho,
        P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1)} := rfl
/-- Membership in `svfSmoothSolSet`. -/
@[simp, grind =] theorem mem_svfSmoothSolSet_iff (P : BilevelProgram d l m) (r rho : ℝ)
    (q : SVFPoint d l m) : q ∈ P.svfSmoothSolSet r rho ↔ q ∈ P.svfSmoothFeasibleSet r rho ∧
      ∀ q' ∈ P.svfSmoothFeasibleSet r rho,
        P.upperObj (q.1, q.2.1) ≤ P.upperObj (q'.1, q'.2.1) := Iff.rfl

/-- Assumption 4.1: `S_r^\rho(x)` is nonempty for every `x` and `r, ρ > 0`. -/
def HasNonemptySBALLowerSolSet (P : BilevelProgram d l m) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ r > (0 : ℝ), ∀ rho > (0 : ℝ),
    (P.sbalLowerSolSet r rho x).Nonempty
/-- Definitional unfolding of `HasNonemptySBALLowerSolSet`. -/
theorem hasNonemptySBALLowerSolSet_def (P : BilevelProgram d l m) :
    P.HasNonemptySBALLowerSolSet ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r > (0 : ℝ), ∀ rho > (0 : ℝ),
        (P.sbalLowerSolSet r rho x).Nonempty := Iff.rfl

private lemma continuous_grad₂_pair {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] {φ : E₁ × E₂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : E₁ × E₂ ↦ gradient (fun y' ↦ φ (p.1, y')) p.2) := by
  have hcont_f : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have heq : ∀ p : E₁ × E₂, gradient (fun y' ↦ φ (p.1, y')) p.2 =
      (InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by
    intro p; rw [gradient]; congr 1
    have hinr : HasFDerivAt (fun y' ↦ (p.1, y')) (ContinuousLinearMap.inr ℝ E₁ E₂) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hinr).fderiv
  simp_rw [heq]
  exact (InnerProductSpace.toDual ℝ E₂).symm.continuous.comp
    ((((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
      (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous).comp hcont_f)

private lemma tendsto_finset_sum_nhds {ι κ E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset κ) {lF : Filter ι} {f : κ → ι → E} {a : κ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) lF (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) lF (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma tendsto_sbalSlack_of_tendsto {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) {ι : Type*} {lF : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → EuclideanSpace ℝ (Fin l)}
    {s : ι → EuclideanSpace ℝ (Fin m)} {r rho : ι → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {rhoBar : ℝ}
    (hx : Tendsto x lF (𝓝 xBar)) (hu : Tendsto u lF (𝓝 uBar)) (hs : Tendsto s lF (𝓝 sBar))
    (hr : Tendsto r lF (𝓝 0)) (hrho : Tendsto rho lF (𝓝 rhoBar)) :
    Tendsto (fun k ↦ P.sbalSlack i (x k) (u k) (s k i) (r k) (rho k)) lF
      (𝓝 (P.sbalSlack i xBar uBar (sBar i) 0 rhoBar)) := by
  have hsi : Tendsto (fun k ↦ s k i) lF (𝓝 (sBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar).comp hs
  have ha : Tendsto (fun k ↦ rho k * s k i + P.lowerCon i (x k, u k)) lF
      (𝓝 (rhoBar * sBar i + P.lowerCon i (xBar, uBar))) :=
    (hrho.mul hsi).add ((hg.tendsto (xBar, uBar)).comp (hx.prodMk_nhds hu))
  have hrad : Tendsto (fun k ↦ (rho k * s k i + P.lowerCon i (x k, u k)) ^ 2 +
      4 * r k * rho k) lF
      (𝓝 ((rhoBar * sBar i + P.lowerCon i (xBar, uBar)) ^ 2 + 4 * 0 * rhoBar)) :=
    (ha.pow 2).add (((tendsto_const_nhds.mul hr).mul hrho))
  exact (tendsto_const_nhds.mul (hrad.sqrt.sub ha)).congr fun _ ↦ rfl

private lemma tendsto_sbalKappa_of_tendsto {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) {ι : Type*} {lF : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → EuclideanSpace ℝ (Fin l)}
    {s : ι → EuclideanSpace ℝ (Fin m)} {r rho : ι → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {rhoBar : ℝ}
    (hx : Tendsto x lF (𝓝 xBar)) (hu : Tendsto u lF (𝓝 uBar)) (hs : Tendsto s lF (𝓝 sBar))
    (hr : Tendsto r lF (𝓝 0)) (hrho : Tendsto rho lF (𝓝 rhoBar)) :
    Tendsto (fun k ↦ P.sbalKappa i (x k) (u k) (s k i) (r k) (rho k)) lF
      (𝓝 (P.sbalKappa i xBar uBar (sBar i) 0 rhoBar)) := by
  have hsi : Tendsto (fun k ↦ s k i) lF (𝓝 (sBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar).comp hs
  have ha : Tendsto (fun k ↦ rho k * s k i + P.lowerCon i (x k, u k)) lF
      (𝓝 (rhoBar * sBar i + P.lowerCon i (xBar, uBar))) :=
    (hrho.mul hsi).add ((hg.tendsto (xBar, uBar)).comp (hx.prodMk_nhds hu))
  have hrad : Tendsto (fun k ↦ (rho k * s k i + P.lowerCon i (x k, u k)) ^ 2 +
      4 * r k * rho k) lF
      (𝓝 ((rhoBar * sBar i + P.lowerCon i (xBar, uBar)) ^ 2 + 4 * 0 * rhoBar)) :=
    (ha.pow 2).add (((tendsto_const_nhds.mul hr).mul hrho))
  exact (tendsto_const_nhds.mul (hrad.sqrt.add ha)).congr fun _ ↦ rfl

/-- Limit of feasible points `(x_k, y_k, u_k, s_k) ∈ \mathcal{F}_{r_k, \rho_k}` as
`r_k → 0` and `\rho_k → \bar{\rho} > 0` lies in `\mathcal{F}_S`. -/
theorem isSVFFeasible_of_tendsto_isSVFSmoothFeasible {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {ι : Type*} {lF : Filter ι} [lF.NeBot]
    {r rho : ι → ℝ} {q : ι → SVFPoint d l m} {rhoBar : ℝ} {qBar : SVFPoint d l m}
    (hr_lim : Tendsto r lF (𝓝 0)) (hrho_lim : Tendsto rho lF (𝓝 rhoBar)) (hrhoBar : 0 < rhoBar)
    (hq_lim : Tendsto q lF (𝓝 qBar))
    (hfea : ∀ᶠ k in lF, P.IsSVFSmoothFeasible (r k) (rho k) (q k).1 (q k).2.1 (q k).2.2.1
      (q k).2.2.2) :
    P.IsSVFFeasible qBar.1 qBar.2.1 qBar.2.2.1 qBar.2.2.2 := by
  have hf_cont : Continuous P.lowerObj := hsm.1.continuous
  have hg_cont : ∀ i, Continuous (P.lowerCon i) := fun i ↦ (hsm.2.1 i).continuous
  have hx_lim : Tendsto (fun k ↦ (q k).1) lF (𝓝 qBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hq_lim
  have hy_lim : Tendsto (fun k ↦ (q k).2.1) lF (𝓝 qBar.2.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_lim)
  have hu_lim : Tendsto (fun k ↦ (q k).2.2.1) lF (𝓝 qBar.2.2.1) :=
    continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_lim))
  have hs_lim : Tendsto (fun k ↦ (q k).2.2.2) lF (𝓝 qBar.2.2.2) :=
    continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_lim))
  have hobj_diff_lim : Tendsto (fun k ↦
      P.lowerObj ((q k).1, (q k).2.1) - P.lowerObj ((q k).1, (q k).2.2.1)) lF
      (𝓝 (P.lowerObj (qBar.1, qBar.2.1) - P.lowerObj (qBar.1, qBar.2.2.1))) :=
    (hf_cont.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim)).sub
      (hf_cont.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hu_lim))
  have hobj_le : P.lowerObj (qBar.1, qBar.2.1) - P.lowerObj (qBar.1, qBar.2.2.1) ≤ 0 :=
    le_of_tendsto hobj_diff_lim (hfea.mono fun _ hk ↦ hk.1)
  have hgy_lim : ∀ i, P.lowerCon i (qBar.1, qBar.2.1) ≤ 0 := fun i ↦
    le_of_tendsto ((hg_cont i).continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim))
      (hfea.mono fun _ hk ↦ hk.2.2 i)
  have hcomp_i : ∀ i : Fin m, 0 ≤ qBar.2.2.2 i ∧ P.lowerCon i (qBar.1, qBar.2.2.1) ≤ 0 ∧
      qBar.2.2.2 i * P.lowerCon i (qBar.1, qBar.2.2.1) = 0 := fun i ↦ by
    have hz_lim := P.tendsto_sbalSlack_of_tendsto i (hg_cont i) hx_lim hu_lim hs_lim hr_lim hrho_lim
    have hgu_lim : Tendsto (fun k ↦ P.lowerCon i ((q k).1, (q k).2.2.1)) lF
        (𝓝 (P.lowerCon i (qBar.1, qBar.2.2.1))) :=
      (hg_cont i).continuousAt.tendsto.comp (hx_lim.prodMk_nhds hu_lim)
    have hpsi_ev : ∀ᶠ k in lF,
        P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
          P.lowerCon i ((q k).1, (q k).2.2.1) = 0 := hfea.mono fun _ hk ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hk.2.1.2
      simpa using this
    have hpsi0 : P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar +
        P.lowerCon i (qBar.1, qBar.2.2.1) = 0 := tendsto_nhds_unique (hz_lim.add hgu_lim)
      (tendsto_const_nhds.congr' (hpsi_ev.mono fun _ hk ↦ hk.symm))
    have hcomp0 := (P.sbalSlack_add_lowerCon_eq_zero_iff i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0
      rhoBar le_rfl hrhoBar).1 (by linarith)
    refine ⟨hcomp0.2.1, hcomp0.1, ?_⟩; linarith [hcomp0.2.2]
  have hkappa_lim : ∀ i : Fin m, Tendsto
      (fun k ↦ P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) lF
      (𝓝 (qBar.2.2.2 i)) := fun i ↦ by
    have hk_lim := P.tendsto_sbalKappa_of_tendsto i (hg_cont i) hx_lim hu_lim hs_lim hr_lim hrho_lim
    have hk_lim' := hk_lim.div hrho_lim hrhoBar.ne'
    have hz0 : P.lowerCon i (qBar.1, qBar.2.2.1) +
        P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar = 0 :=
      (P.sbalSlack_add_lowerCon_eq_zero_iff i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar
        le_rfl hrhoBar).2 ⟨(hcomp_i i).2.1, (hcomp_i i).1, by linarith [(hcomp_i i).2.2]⟩
    rwa [(P.sbalKappa_div_rho_of_r_zero i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) rhoBar hrhoBar).1 hz0]
      at hk_lim'
  have hphi_lim : Tendsto (fun k ↦ P.sbalPhi (r k) (rho k) (q k).1 (q k).2.2.1 (q k).2.2.2) lF
      (𝓝 (P.kktMapY qBar.1 qBar.2.2.1 qBar.2.2.2)) := by
    have hfy_lim := ((continuous_grad₂_pair hsm.1).tendsto _).comp (hx_lim.prodMk_nhds hu_lim)
    refine hfy_lim.add (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_)
    exact (hkappa_lim i).smul (((continuous_grad₂_pair (hsm.2.1 i)).tendsto _).comp
      (hx_lim.prodMk_nhds hu_lim))
  have hkkt : P.kktMapY qBar.1 qBar.2.2.1 qBar.2.2.2 = 0 :=
    tendsto_nhds_unique hphi_lim (tendsto_const_nhds.congr' (hfea.mono fun _ hk ↦ hk.2.1.1.symm))
  exact ⟨hobj_le, hkkt, hcomp_i, hgy_lim⟩

/-- **Theorem 4.1**: Under Assumptions 3.1 and 4.1, any accumulation point of
solutions `(x_k, y_k, u_k, s_k) ∈ S_{r_k, \rho_k}` as `r_k → 0`, `\rho_k → \bar{\rho} > 0`
belongs to `S_{SV}`. -/
theorem limsup_svfSmoothSolSet_subset_svfSolSet {P : BilevelProgram d l m}
    (hF_cont : Continuous P.upperObj) (hsm : P.IsLowerSmooth)
    (hpseudo : P.HasPseudoconvexLagrangian) (hnonempty : P.HasNonemptySBALLowerSolSet)
    {ι : Type*} {lF : Filter ι} [lF.NeBot] {r rho : ι → ℝ} {q : ι → SVFPoint d l m}
    {rhoBar : ℝ} {qBar : SVFPoint d l m} (hr_pos : ∀ᶠ k in lF, 0 < r k)
    (hrho_pos : ∀ᶠ k in lF, 0 < rho k) (hr_lim : Tendsto r lF (𝓝 0))
    (hrho_lim : Tendsto rho lF (𝓝 rhoBar)) (hrhoBar : 0 < rhoBar)
    (hq_lim : Tendsto q lF (𝓝 qBar))
    (hsol : ∀ᶠ k in lF, q k ∈ P.svfSmoothSolSet (r k) (rho k)) :
    qBar ∈ P.svfSolSet := by
  have hfea : P.IsSVFFeasible qBar.1 qBar.2.1 qBar.2.2.1 qBar.2.2.2 :=
    P.isSVFFeasible_of_tendsto_isSVFSmoothFeasible hsm
      hr_lim hrho_lim hrhoBar hq_lim (hsol.mono fun _ hk ↦ hk.1)
  refine ⟨hfea, fun qStar hqStar ↦ ?_⟩
  have hyStar_sol := (mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hqStar).1
  have hyStar_eq := (mem_lowerSolSet_of_isSVFFeasible hsm hpseudo hqStar).2.2
  have hx_lim : Tendsto (fun k ↦ (q k).1) lF (𝓝 qBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hq_lim
  have hy_lim : Tendsto (fun k ↦ (q k).2.1) lF (𝓝 qBar.2.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_lim)
  have hF_lim : Tendsto (fun k ↦ P.upperObj ((q k).1, (q k).2.1)) lF
      (𝓝 (P.upperObj (qBar.1, qBar.2.1))) :=
    hF_cont.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
  refine le_of_tendsto hF_lim ?_
  filter_upwards [hr_pos, hrho_pos, hsol] with k hrk hrhok hqk
  obtain ⟨⟨uTilde, sTilde⟩, husTilde⟩ := hnonempty qStar.1 (r k) hrk (rho k) hrhok
  have hqTilde_fea : (qStar.1, qStar.2.1, uTilde, sTilde) ∈
      P.svfSmoothFeasibleSet (r k) (rho k) := by
    refine ⟨?_, husTilde, hqStar.2.2.2⟩
    have hu_feas : P.IsLowerFeasible qStar.1 uTilde := fun i ↦ by
      have hpsi : P.lowerCon i (qStar.1, uTilde) +
          P.sbalSlack i qStar.1 uTilde (sTilde i) (r k) (rho k) = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) husTilde.2
        simpa [add_comm] using this
      exact ((P.sbalSlack_add_lowerCon_eq_zero_iff i qStar.1 uTilde (sTilde i) (r k) (rho k)
        hrk.le hrhok).1 hpsi).1
    have hle := hyStar_sol.2 uTilde hu_feas
    rw [hyStar_eq]
    exact sub_nonpos.2 hle
  exact hqk.2 (qStar.1, qStar.2.1, uTilde, sTilde) hqTilde_fea

/-- KKT stationarity of `(x, y, u, s)` for the smoothed subproblem `(SVF_{r,\rho})`, corresponding
to equations `(4.8)–(4.11)` with multipliers `(λ_0, λ, μ, β)`. -/
def IsSVFSmoothStationary (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) : Prop :=
  P.IsSVFSmoothFeasible r rho x y u s ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
    lam0 * (P.lowerObj (x, y) - P.lowerObj (x, u)) = 0 ∧
    (∀ i, lam i * P.lowerCon i (x, y) = 0) ∧
    P.upperGradX x y +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u +
      lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
      ∑ i, lam i • P.lowerConGradX i x y = 0 ∧
    P.upperGradY x y + lam0 • P.lowerGradY x y + ∑ i, lam i • P.lowerConGradY i x y = 0 ∧
    -(lam0 • P.lowerGradY x u) +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ = 0 ∧
    ∀ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) -
      (rho * β i * P.sbalSlack i x u (s i) r rho) /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) = 0
/-- Definitional unfolding of `IsSVFSmoothStationary`. -/
theorem isSVFSmoothStationary_def (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    P.IsSVFSmoothStationary r rho x y u s lam0 lam μ β ↔
      P.IsSVFSmoothFeasible r rho x y u s ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
        lam0 * (P.lowerObj (x, y) - P.lowerObj (x, u)) = 0 ∧
        (∀ i, lam i * P.lowerCon i (x, y) = 0) ∧
        P.upperGradX x y +
          ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ +
          ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
            P.lowerConGradX i x u +
          lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
          ∑ i, lam i • P.lowerConGradX i x y = 0 ∧
        P.upperGradY x y + lam0 • P.lowerGradY x y + ∑ i, lam i • P.lowerConGradY i x y = 0 ∧
        -(lam0 • P.lowerGradY x u) +
          ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
            P.lowerConGradY i x u +
          ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ = 0 ∧
        ∀ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) -
          (rho * β i * P.sbalSlack i x u (s i) r rho) /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) = 0 := Iff.rfl

end BilevelProgram

/-! ### Algorithm 5.1 (`algo3-1`) and Section 5.2 Performance Profiles -/

/-- Smoothing barrier parameter sequence `r_k = δ^k r_0` of Algorithm 5.1 (`SVF-SBAL`). -/
def sbalRSeq (r0 delta : ℝ) (k : ℕ) : ℝ := delta ^ k * r0
/-- Definitional unfolding of `sbalRSeq`. -/
theorem sbalRSeq_def (r0 delta : ℝ) (k : ℕ) : sbalRSeq r0 delta k = delta ^ k * r0 := rfl
/-- Step recurrence `r_{k+1} = δ r_k` of Algorithm 5.1 Step 4. -/
@[simp, grind =] theorem sbalRSeq_succ (r0 delta : ℝ) (k : ℕ) :
    sbalRSeq r0 delta (k + 1) = delta * sbalRSeq r0 delta k := by
  simp [sbalRSeq, pow_succ', mul_assoc]
/-- Penalty parameter sequence `ρ_0`, `ρ_{k+1} = max(\bar{ρ}, δ ρ_k)` of Algorithm 5.1. -/
def sbalRhoSeq (rho0 rhoBar delta : ℝ) : ℕ → ℝ
  | 0 => rho0
  | k + 1 => max rhoBar (delta * sbalRhoSeq rho0 rhoBar delta k)
/-- Initial value `ρ_0` of `sbalRhoSeq`. -/
@[simp, grind =] theorem sbalRhoSeq_zero (rho0 rhoBar delta : ℝ) :
    sbalRhoSeq rho0 rhoBar delta 0 = rho0 := rfl
/-- Step recurrence `ρ_{k+1} = max(\bar{ρ}, δ ρ_k)` of Algorithm 5.1 Step 4. -/
theorem sbalRhoSeq_step (rho0 rhoBar delta : ℝ) (k : ℕ) :
    sbalRhoSeq rho0 rhoBar delta (k + 1) =
      max rhoBar (delta * sbalRhoSeq rho0 rhoBar delta k) := rfl
/-- Nonnegativity `0 ≤ r_k` when `0 ≤ r_0` and `0 ≤ δ`. -/
theorem sbalRSeq_nonneg {r0 delta : ℝ} (hr0 : 0 ≤ r0) (hd : 0 ≤ delta) (k : ℕ) :
    0 ≤ sbalRSeq r0 delta k := mul_nonneg (pow_nonneg hd k) hr0
/-- Strict positivity `0 < r_k` when `0 < r_0` and `0 < δ`. -/
theorem sbalRSeq_pos {r0 delta : ℝ} (hr0 : 0 < r0) (hd : 0 < delta) (k : ℕ) :
    0 < sbalRSeq r0 delta k := mul_pos (pow_pos hd k) hr0
/-- Strict positivity `0 < ρ_k` for all `k : ℕ` when `0 < ρ_0` and `0 < \bar{ρ}`. -/
theorem sbalRhoSeq_pos {rho0 rhoBar : ℝ} (hrho0 : 0 < rho0) (hrhoBar : 0 < rhoBar)
    (delta : ℝ) (k : ℕ) : 0 < sbalRhoSeq rho0 rhoBar delta k := by
  induction k with
  | zero => exact hrho0
  | succ _ _ => exact lt_max_of_lt_left hrhoBar
/-- Convergence `r_k → 0` as `k → ∞` for `0 ≤ δ < 1`. -/
theorem tendsto_sbalRSeq_zero (r0 : ℝ) {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta < 1) :
    Tendsto (sbalRSeq r0 delta) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const r0
  rwa [zero_mul] at hp
/-- Closed-form identity `ρ_{k+1} = max(\bar{ρ}, δ^{k+1} ρ_0)` for `0 < \bar{ρ}` and `0 ≤ δ < 1`. -/
theorem sbalRhoSeq_succ (rho0 : ℝ) {rhoBar delta : ℝ} (hrhoBar : 0 < rhoBar)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (k : ℕ) :
    sbalRhoSeq rho0 rhoBar delta (k + 1) = max rhoBar (delta ^ (k + 1) * rho0) := by
  induction k with
  | zero => simp [sbalRhoSeq]
  | succ k ih =>
    rw [sbalRhoSeq, ih, mul_max_of_nonneg _ _ hd0, ← max_assoc]
    have hle : delta * rhoBar ≤ rhoBar := by nlinarith
    rw [max_eq_left hle, ← mul_assoc, ← pow_succ']
/-- Convergence `ρ_k → \bar{ρ}` as `k → ∞` for `0 < \bar{ρ}` and `0 ≤ δ < 1`. -/
theorem tendsto_sbalRhoSeq (rho0 : ℝ) {rhoBar delta : ℝ} (hrhoBar : 0 < rhoBar)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) :
    Tendsto (sbalRhoSeq rho0 rhoBar delta) atTop (𝓝 rhoBar) := by
  have h0 : Tendsto (fun k : ℕ ↦ delta ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun k : ℕ ↦ delta ^ (k + 1) * rho0) atTop (𝓝 0) := by
    simpa using h0.mul_const rho0
  have hmax : Tendsto (fun k : ℕ ↦ max rhoBar (delta ^ (k + 1) * rho0)) atTop
      (𝓝 (max rhoBar 0)) := tendsto_const_nhds.max hmul
  rw [max_eq_left hrhoBar.le] at hmax
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hmax.congr fun k ↦ (sbalRhoSeq_succ rho0 hrhoBar hd0 hd1 k).symm

/-- Solution error `ε_{p,sl}^x = ‖(x_{p,sl}, y_{p,sl}) - (x_p^*, y_p^*)‖`. -/
noncomputable def solutionError {d l : ℕ}
    (sol ref : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) : ℝ := ‖sol - ref‖
/-- Objective value gap `ε_{p,sl}^f = ‖(F_{p,sl} - F_p^*, f_{p,sl} - f_p^*)‖`. -/
noncomputable def objectiveError (Fsol Fref fsol fref : ℝ) : ℝ :=
  ‖((WithLp.toLp 2 ![Fsol - Fref, fsol - fref]) : EuclideanSpace ℝ (Fin 2))‖
/-- Composite optimality error `\omega_{p,sl} = min(ε_{p,sl}^x, ε_{p,sl}^f)`. -/
noncomputable def compositeError {d l : ℕ}
    (sol ref : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))
    (Fsol Fref fsol fref : ℝ) : ℝ :=
  min (solutionError sol ref) (objectiveError Fsol Fref fsol fref)
/-- Dolan–Moré error performance ratio `r_{p,sl}` on Section 5.2's log10 scale. -/
noncomputable def perfRatioError {Sl : Type*} [Fintype Sl] [Nonempty Sl]
    (omega : Sl → ℝ) (sl : Sl) : ℝ :=
  let m := Finset.univ.inf' Finset.univ_nonempty omega
  if m ≠ 0 ∧ 0 < omega sl ∧ omega sl ≤ (1e-3 : ℝ) then Real.logb 10 (omega sl / m)
  else if m = 0 ∧ omega sl = 0 then 0
  else if m = 0 ∧ 0 < omega sl ∧ omega sl ≤ (1e-3 : ℝ) then 50
  else 100
/-- Dolan–Moré CPU-time performance ratio `r_{p,sl} = \log_{10}(t_{p,sl} / \min_{sl'} t_{p,sl'})`.
-/
noncomputable def perfRatioTime {Sl : Type*} [Fintype Sl] [Nonempty Sl]
    (t : Sl → ℝ) (sl : Sl) : ℝ :=
  Real.logb 10 (t sl / Finset.univ.inf' Finset.univ_nonempty t)
/-- Cumulative Dolan–Moré performance profile `P_{sl}(γ) = |{p ∈ P : r_{p,sl} ≤ γ}| / |P|`. -/
noncomputable def perfProfile {Prob : Type*} [Fintype Prob] (r : Prob → ℝ) (gamma : ℝ) : ℝ :=
  ((Finset.univ.filter fun p ↦ r p ≤ gamma).card : ℝ) / (Fintype.card Prob : ℝ)

/-- Every performance profile value lies in `[0, 1]`. -/
theorem perfProfile_mem_Icc {Prob : Type*} [Fintype Prob] (r : Prob → ℝ) (gamma : ℝ) :
    perfProfile r gamma ∈ Set.Icc 0 1 := by
  rw [perfProfile, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne (Fintype.card Prob) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne))]
    exact Nat.cast_le.2 (Finset.card_le_univ _)
/-- Monotonicity of `perfProfile r` in the threshold `γ`. -/
theorem perfProfile_mono {Prob : Type*} [Fintype Prob] (r : Prob → ℝ) :
    Monotone (perfProfile r) := fun _ _ hγ ↦
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun _ hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.trans hγ))
    (Nat.cast_nonneg _)

end Papers.arxiv_2510_16818

