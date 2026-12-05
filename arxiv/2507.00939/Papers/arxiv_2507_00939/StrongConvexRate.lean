module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Convergence
   Rate Analysis for Monotone Accelerated Proximal Gradient Method", arXiv:2507.00939 (v3),
   https://arxiv.org/abs/2507.00939. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2507_00939.Energy

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Linear Convergence Rate Analysis of M-APM in the Strongly Convex Setting

Lyapunov energy upper bounds and linear-plus-sublinear convergence rates for `M-APM` and general
inertial proximal-gradient methods under `μ`-strong convexity (`0 < μ ≤ L`), without knowledge of
`μ`, following Wang and Peypouquet (`arXiv:2507.00939v3`), plus Hilbert-space benchmarks on `ℓ²(ℕ)`.

## Main declarations

* `Papers.arxiv_2507_00939.half_norm_sq_mapmXi_succ_sub_le_of_inertial`,
  `Papers.arxiv_2507_00939.energy_succ_le_of_inertial`: shared inertial Lyapunov upper bounds.
* `Papers.arxiv_2507_00939.mapmLinearRate`, `Papers.arxiv_2507_00939.mapmLinearRate_def`,
  `Papers.arxiv_2507_00939.mapmLinearRate_pos`,
  `Papers.arxiv_2507_00939.mapmLinearRate_one_div_two_mul`,
  `Papers.arxiv_2507_00939.mapmLinearRate_one_div_two_thirds`,
  `Papers.arxiv_2507_00939.mapmLinearRate_one_of_one_div`,
  `Papers.arxiv_2507_00939.mapmLinearRate_base_lt_fast`,
  `Papers.arxiv_2507_00939.asymptoticBaseRate_le`,
  `Papers.arxiv_2507_00939.asymptoticBaseRate_one_div_two_mul`,
  `Papers.arxiv_2507_00939.asymptoticFastRate_le`,
  `Papers.arxiv_2507_00939.asymptoticFastRate_two_thirds`: contraction rate `ρ` and bounds.
* `Papers.arxiv_2507_00939.energy_succ_sub_le_neg_mapmLinearRate_mul_of_inertial`,
  `Papers.arxiv_2507_00939.energy_le_energy_zero_mul_rpow_of_inertial`,
  `Papers.arxiv_2507_00939.compositeObj_y_sub_le_strongConvex_of_inertial`:
  shared strong-convex convergence engine (`k ≥ 2`).
* `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_le`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_le_of_isMinOn`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le_neg_mapmLinearRate_mul`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.energy_le_energy_zero_mul_rpow`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_strongConvex`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.exists_linear_rate_strongConvex`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_one_div_two_mul`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_one_div_two_thirds`,
  `Papers.arxiv_2507_00939.mapmY_compositeObj_sub_le_strongConvex`,
  `Papers.arxiv_2507_00939.mapmY_compositeObj_sub_le_one_div_two_mul`,
  `Papers.arxiv_2507_00939.mapmY_compositeObj_sub_le_one_div_two_thirds`:
  `M-APM` and canonical `mapmY` convergence rates.
* `Papers.arxiv_2507_00939.exists_nondegenerate_mapm_benchmark`,
  `Papers.arxiv_2507_00939.exists_infinite_dim_lp_mapm_benchmark`: non-vacuity benchmarks.

## Source correspondence (`main.tex`, `arXiv:2507.00939v3`, §4)

Proposition 6 corresponds to `energy_succ_le_of_inertial` and
`IsMAPMSeq.energy_succ_le`; Theorem 7 to `mapmLinearRate`,
`*_of_inertial`, `IsMAPMSeq.compositeObj_y_sub_le_strongConvex`, and
`mapmY_compositeObj_sub_le_strongConvex`; Remarks 8 and 9 to `mapmLinearRate_one_of_one_div`,
`mapmLinearRate_base_lt_fast`,
`asymptoticBaseRate_*`, and `asymptoticFastRate_*`; and Corollaries 8 and 9 to
`mapmLinearRate_one_div_*` and
`*_one_div_two_{mul,thirds}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00939

open Metric Set TauCeti
open scoped RealInnerProductSpace

/-! ### Shared inertial-prox squared-norm and energy upper bounds -/

private lemma half_norm_add_three_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) :
    (1 / 2 : ℝ) * ‖a + b + c‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 := norm_add_sq_real a (b + c); have h2 := norm_sub_sq_real a (b + c)
  have h3 := norm_add_sq_real b c; have h4 := norm_sub_sq_real b c
  rw [add_assoc]; linarith [sq_nonneg ‖a - (b + c)‖, sq_nonneg ‖b - c‖]

private lemma inner_sub_half_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} (hμ : 0 < μ) (v u : H) :
    ⟪v, u⟫ - μ / 2 * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 / (2 * μ) := by
  have hsq : 0 ≤ ‖v - μ • u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
    real_inner_smul_right] at hsq
  rw [le_div_iff₀ (by positivity : 0 < 2 * μ)]; nlinarith

/-- Squared-norm upper bound on `ξ_{k+1} - xStar` from `ξ_{k+1} - ξ_k = -(γ s t_k) G_s(x_k)`. -/
theorem half_norm_sq_mapmXi_succ_sub_le_of_inertial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (hs : 0 < s) (xStar : H) {k : ℕ}
    (hinert : mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)) :
    (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 ≤
      (nesterovWeight k - 1) ^ 2 * ‖x k - y k‖ ^ 2 + 2 * ‖x k - xStar‖ ^ 2 +
        2 * γ ^ 2 * nesterovWeight k ^ 2 *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
  set tk : ℝ := nesterovWeight k; set Gk : H := gradMapping grad_f g (Real.toNNReal s) (x k)
  have hnorm_sg : ‖s • Gk‖ ^ 2 = s ^ 2 * ‖Gk‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have hxi : mapmXi x y (k + 1) - xStar =
      (tk - 1) • (x k - y k) + (x k - xStar) + -(γ * s * tk) • Gk := by
    have hsplit : mapmXi x y (k + 1) - xStar =
        (mapmXi x y k - xStar) + (mapmXi x y (k + 1) - mapmXi x y k) := by abel
    rw [hsplit, hinert, mapmXi_def]; dsimp only [tk, Gk]; abel
  rw [hxi]; refine (half_norm_add_three_sq_le _ _ _).trans_eq ?_; dsimp only [tk]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_smul, norm_neg, Real.norm_eq_abs,
    mul_pow, sq_abs, hnorm_sg]; ring

/-- Shared Lyapunov energy upper bound on `E_{k+1}` for any inertial proximal-gradient sequence
when `0 < μ`, `0 < s`, `0 ≤ γ`, and `g xStar ≠ ⊤`. -/
theorem energy_succ_le_of_inertial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ} {x y : ℕ → H}
    (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (hs : 0 < s) (hγ : 0 ≤ γ)
    {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ}
    (hy_le : compositeObj f g (y (k + 1)) ≤
      compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x k)))
    (hinert : mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)) :
    mapmEnergy f g s γ x y xStar (k + 1) ≤
      (nesterovWeight k - 1) ^ 2 * ‖x k - y k‖ ^ 2 + 2 * ‖x k - xStar‖ ^ 2 +
        (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * nesterovWeight k ^ 2 / (2 * μ * s)) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
  set tk : ℝ := nesterovWeight k; set Gk : H := gradMapping grad_f g (Real.toNNReal s) (x k)
  have hxi := half_norm_sq_mapmXi_succ_sub_le_of_inertial hs xStar hinert
  have hdesc := compositeObj_proxGradStep_le_of_isCompositeObjective hF hs (x k) hxStar
  have hquad := inner_sub_half_mul_norm_sq_le hμ Gk (x k - xStar)
  have hμ_ne : μ ≠ 0 := hμ.ne'; have hs_ne : s ≠ 0 := hs.ne'
  have halg : ‖Gk‖ ^ 2 / (2 * μ) - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 =
      (1 - μ * s * (2 - s * L)) / (2 * μ) * ‖Gk‖ ^ 2 := by field_simp
  dsimp only [Gk] at hquad halg
  have hF_le : compositeObj f g (y (k + 1)) - compositeObj f g xStar ≤
      (1 - μ * s * (2 - s * L)) / (2 * μ) * ‖Gk‖ ^ 2 := by linarith
  have hsq_sub : nesterovWeight (k + 1) * (nesterovWeight (k + 1) - 1) = tk ^ 2 := by
    rw [mul_sub_one, ← sq, nesterovWeight_sq_sub]
  have hmul_F := mul_le_mul_of_nonneg_left hF_le (by positivity : 0 ≤ γ * s * tk ^ 2)
  have hnorm_sg : ‖s • Gk‖ ^ 2 = s ^ 2 * ‖Gk‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have hscale :
      2 * γ ^ 2 * tk ^ 2 * ‖s • Gk‖ ^ 2 +
          γ * s * tk ^ 2 * ((1 - μ * s * (2 - s * L)) / (2 * μ) * ‖Gk‖ ^ 2) =
        (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * tk ^ 2 / (2 * μ * s)) * ‖s • Gk‖ ^ 2 := by
    rw [hnorm_sg]; field_simp; ring
  rw [mapmEnergy_def, mul_assoc (γ * s), hsq_sub]
  dsimp only [tk, Gk] at hmul_F hscale; linarith

/-! ### Linear contraction factor `mapmLinearRate` -/

/-- Explicit linear Lyapunov contraction rate
`ρ = min (μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L))) (μ * γ * s / 2)`. -/
@[expose] def mapmLinearRate (L μ s γ : ℝ) : ℝ :=
  min (μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L))) (μ * γ * s / 2)

/-- Defining formula for `Papers.arxiv_2507_00939.mapmLinearRate`. -/
theorem mapmLinearRate_def (L μ s γ : ℝ) :
    mapmLinearRate L μ s γ =
      min (μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L))) (μ * γ * s / 2) := by
  rfl

private lemma linearRate_params_pos {L μ s γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L)) :
    0 < L ∧ s * L ≤ 1 ∧ 0 < γ ∧ 0 < 2 - γ - s * L ∧ 0 < 1 - μ * s * (2 - 4 * γ - s * L) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsL : s * L ≤ 1 := (le_div_iff₀ hL).1 hs.2
  have hμs_pos : 0 < μ * s := mul_pos hμ hs.1
  have hμs_le : μ * s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hμL hs.1.le).trans (by rw [mul_comm]; exact hsL)
  have hlt : 2 - 4 * γ - s * L < 1 := by linarith [hγ.1]
  have hmul : μ * s * (2 - 4 * γ - s * L) < μ * s := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hμs_pos
  exact ⟨hL, hsL, by linarith [hγ.1], by linarith [hγ.2], by linarith⟩

/-- Strict positivity `0 < mapmLinearRate L μ s γ` on `s ∈ Ioc 0 (1 / L)` and
`γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L)` when `0 < μ ≤ L`. -/
theorem mapmLinearRate_pos {L μ s γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L)) :
    0 < mapmLinearRate L μ s γ := by
  obtain ⟨_, _, hγ_pos, h2γL, hden⟩ := linearRate_params_pos hμ hμL hs hγ
  have hs_pos : 0 < s := hs.1
  rw [mapmLinearRate_def, lt_min_iff]; exact ⟨div_pos (by positivity) hden, by positivity⟩

/-- Evaluation `mapmLinearRate L μ (1 / (2 * L)) 1 = μ / (4 * L + 5 * μ)` for `0 < μ ≤ L`. -/
theorem mapmLinearRate_one_div_two_mul {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    mapmLinearRate L μ (1 / (2 * L)) 1 = μ / (4 * L + 5 * μ) := by
  have hL : 0 < L := hμ.trans_le hμL; have hL_ne : L ≠ 0 := hL.ne'
  have h4L5μ : 4 * L + 5 * μ ≠ 0 := by positivity
  rw [mapmLinearRate_def,
    show μ * (1 / (2 * L)) * (2 - 1 - 1 / (2 * L) * L) = μ / (4 * L) by field_simp; ring,
    show 1 - μ * (1 / (2 * L)) * (2 - 4 * 1 - 1 / (2 * L) * L) = (4 * L + 5 * μ) / (4 * L) by
      field_simp; ring,
    show μ * 1 * (1 / (2 * L)) / 2 = μ / (4 * L) by field_simp; ring,
    show μ / (4 * L) / ((4 * L + 5 * μ) / (4 * L)) = μ / (4 * L + 5 * μ) by field_simp,
    min_eq_left_iff]
  exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)

/-- Evaluation `mapmLinearRate L μ (1 / L) (2 / 3) = μ / (3 * L + 5 * μ)` for `0 < μ ≤ L`. -/
theorem mapmLinearRate_one_div_two_thirds {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    mapmLinearRate L μ (1 / L) (2 / 3) = μ / (3 * L + 5 * μ) := by
  have hL : 0 < L := hμ.trans_le hμL; have hL_ne : L ≠ 0 := hL.ne'
  have h3L5μ : 3 * L + 5 * μ ≠ 0 := by positivity
  rw [mapmLinearRate_def,
    show μ * (1 / L) * (2 - 2 / 3 - 1 / L * L) = μ / (3 * L) by field_simp; ring,
    show 1 - μ * (1 / L) * (2 - 4 * (2 / 3) - 1 / L * L) = (3 * L + 5 * μ) / (3 * L) by
      field_simp; ring,
    show μ * (2 / 3) * (1 / L) / 2 = μ / (3 * L) by field_simp,
    show μ / (3 * L) / ((3 * L + 5 * μ) / (3 * L)) = μ / (3 * L + 5 * μ) by field_simp,
    min_eq_left_iff]
  exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)

/-- Vanishing `mapmLinearRate L μ (1 / L) 1 = 0` at `γ = 1` and critical step `s = 1 / L`. -/
theorem mapmLinearRate_one_of_one_div {L μ : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    mapmLinearRate L μ (1 / L) 1 = 0 := by
  rw [mapmLinearRate_def, show μ * (1 / L) * (2 - 1 - 1 / L * L) = 0 by
      rw [one_div_mul_cancel hL.ne']; ring, zero_div, min_eq_left_iff]; positivity

/-- Strict improvement `μ / (4 * L + 5 * μ) < μ / (3 * L + 5 * μ)` when `0 < μ ≤ L`. -/
theorem mapmLinearRate_base_lt_fast {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    μ / (4 * L + 5 * μ) < μ / (3 * L + 5 * μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  exact div_lt_div_of_pos_left hμ (by positivity) (by linarith)

/-- Leading-order asymptotic upper bound `min (μ * s * (1 - s * L)) (μ * s / 2) ≤ μ / (4 * L)`. -/
theorem asymptoticBaseRate_le {L μ s : ℝ} (hμ : 0 ≤ μ) (hs : s ∈ Ioo 0 (1 / L)) :
    min (μ * s * (1 - s * L)) (μ * s / 2) ≤ μ / (4 * L) := by
  have hL : 0 < L := one_div_pos.1 (hs.1.trans hs.2); have hL_ne : L ≠ 0 := hL.ne'
  have hsq : 0 ≤ μ / L * (s * L - 1 / 2) ^ 2 := by positivity
  have hid : μ / (4 * L) - μ * s * (1 - s * L) = μ / L * (s * L - 1 / 2) ^ 2 := by
    field_simp; ring
  exact (min_le_left _ _).trans (by linarith)

/-- Attainment of the leading-order bound `μ / (4 * L)` at `s = 1 / (2 * L)`. -/
theorem asymptoticBaseRate_one_div_two_mul {L : ℝ} (μ : ℝ) (hL : 0 < L) :
    min (μ * (1 / (2 * L)) * (1 - 1 / (2 * L) * L)) (μ * (1 / (2 * L)) / 2) = μ / (4 * L) := by
  have hL_ne : L ≠ 0 := hL.ne'
  rw [show μ * (1 / (2 * L)) * (1 - 1 / (2 * L) * L) = μ / (4 * L) by field_simp; ring,
    show μ * (1 / (2 * L)) / 2 = μ / (4 * L) by field_simp; ring, min_self]

/-- Leading-order asymptotic upper bound `(μ / L) * min (1 - γ) (γ / 2) ≤ μ / (3 * L)`. -/
theorem asymptoticFastRate_le {L μ : ℝ} (γ : ℝ) (hμ : 0 ≤ μ) (hL : 0 < L) :
    (μ / L) * min (1 - γ) (γ / 2) ≤ μ / (3 * L) := by
  have hmin : min (1 - γ) (γ / 2) ≤ 1 / 3 := by
    linarith [min_le_left (1 - γ) (γ / 2), min_le_right (1 - γ) (γ / 2)]
  exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans_eq (by ring)

/-- Attainment of the leading-order bound `μ / (3 * L)` at `γ = 2 / 3`. -/
theorem asymptoticFastRate_two_thirds (L μ : ℝ) :
    (μ / L) * min (1 - (2 / 3 : ℝ)) ((2 / 3 : ℝ) / 2) = μ / (3 * L) := by
  rw [show min (1 - (2 / 3 : ℝ)) ((2 / 3 : ℝ) / 2) = 1 / 3 by norm_num]; ring

/-! ### Shared strong-convex decay engine and `M-APM` convergence rates -/

section StrongConvexConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Shared one-step multiplicative Lyapunov decay
`E_{k+1} - E_k ≤ -mapmLinearRate L μ s γ * E_{k+1}` for every `k ≥ 2`. -/
theorem energy_succ_sub_le_neg_mapmLinearRate_mul_of_inertial {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (hy_top : ∀ j : ℕ, g (y (j + 1)) ≠ ⊤)
    (hy_le : ∀ j : ℕ, compositeObj f g (y (j + 1)) ≤
      compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x j)))
    {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 2 ≤ k)
    (hinert : mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -mapmLinearRate L μ s γ * mapmEnergy f g s γ x y xStar (k + 1) := by
  obtain ⟨_, _, hγ_pos, _, hden_pos⟩ := linearRate_params_pos hμ hF.mu_le_L hs hγ
  have hs_pos : 0 < s := hs.1
  set tk : ℝ := nesterovWeight k; set sg : H := s • gradMapping grad_f g (Real.toNNReal s) (x k)
  set ρ : ℝ := mapmLinearRate L μ s γ
  have htk_ge_two : (2 : ℝ) ≤ tk :=
    two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone hk)
  have hρ_pos : 0 < ρ := mapmLinearRate_pos hμ hF.mu_le_L hs hγ
  have hρ_le_left : ρ ≤ μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L)) :=
    min_le_left _ _
  have hρ_le_right : ρ ≤ μ * γ * s / 2 := min_le_right _ _
  have hdiff := energy_succ_sub_le_of_inertial hF hs_pos hγ_pos.le hy_top hy_le hxStar hinert
  rw [neg_mul] at hdiff
  have hupp := energy_succ_le_of_inertial hF hμ hs_pos hγ_pos.le hxStar (hy_le k) hinert
  have hmul_upp : ρ * mapmEnergy f g s γ x y xStar (k + 1) ≤
      ρ * ((tk - 1) ^ 2 * ‖x k - y k‖ ^ 2) + ρ * (2 * ‖x k - xStar‖ ^ 2) +
        ρ * ((1 - μ * s * (2 - 4 * γ - s * L)) * (γ * tk ^ 2 / (2 * μ * s)) * ‖sg‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hupp hρ_pos.le; rwa [mul_add, mul_add] at hm
  have hμγs_nn : 0 ≤ μ * γ * s / 2 := by positivity
  have hterm1 : ρ * ((tk - 1) ^ 2 * ‖x k - y k‖ ^ 2) ≤
      μ * γ * s * tk * (tk - 1) / 2 * ‖x k - y k‖ ^ 2 := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ρ * (tk - 1) ^ 2 ≤ (μ * γ * s / 2) * (tk - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hρ_le_right (sq_nonneg _)
      _ ≤ (μ * γ * s / 2) * (tk * (tk - 1)) := mul_le_mul_of_nonneg_left (by nlinarith) hμγs_nn
      _ = μ * γ * s * tk * (tk - 1) / 2 := by ring
  have hterm2 : ρ * (2 * ‖x k - xStar‖ ^ 2) ≤ μ * γ * s * tk / 2 * ‖x k - xStar‖ ^ 2 := by
    have hcoef : 2 * ρ ≤ μ * γ * s * tk / 2 := by
      calc 2 * ρ ≤ (μ * γ * s / 2) * 2 := by linarith
        _ ≤ (μ * γ * s / 2) * tk := mul_le_mul_of_nonneg_left htk_ge_two hμγs_nn
        _ = μ * γ * s * tk / 2 := by ring
    rw [← mul_assoc, mul_comm ρ 2]; exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hterm3 :
      ρ * ((1 - μ * s * (2 - 4 * γ - s * L)) * (γ * tk ^ 2 / (2 * μ * s)) * ‖sg‖ ^ 2) ≤
        (γ * tk ^ 2 * (2 - γ - s * L) / 2) * ‖sg‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hρ_le_left
      (by positivity : 0 ≤ (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * tk ^ 2 / (2 * μ * s)))
    have hμs_ne : 2 * μ * s ≠ 0 := by positivity
    have hid : μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L)) *
        ((1 - μ * s * (2 - 4 * γ - s * L)) * (γ * tk ^ 2 / (2 * μ * s))) =
      γ * tk ^ 2 * (2 - γ - s * L) / 2 := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne', mul_div_assoc',
        div_eq_div_iff hμs_ne two_ne_zero]; ring
    rw [hid] at hm; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  dsimp only [tk, sg, ρ] at hmul_upp hterm1 hterm2 hterm3
  rw [neg_mul]; linarith

/-- Shared geometric Lyapunov energy bound `E_k ≤ E_0 * (1 + mapmLinearRate L μ s γ) ^ (-k + 2)`
for every `k ≥ 2` along any inertial proximal-gradient sequence. -/
theorem energy_le_energy_zero_mul_rpow_of_inertial {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (hy_top : ∀ j : ℕ, g (y (j + 1)) ≠ ⊤)
    (hy_le : ∀ j : ℕ, compositeObj f g (y (j + 1)) ≤
      compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x j)))
    {xStar : H} (hxStar : g xStar ≠ ⊤)
    (hinert : ∀ j : ℕ, mapmXi x y (j + 1) - mapmXi x y j =
      -(γ * s * nesterovWeight j) • gradMapping grad_f g (Real.toNNReal s) (x j))
    {k : ℕ} (hk : 2 ≤ k) :
    mapmEnergy f g s γ x y xStar k ≤
      mapmEnergy f g s γ x y xStar 0 * (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) := by
  obtain ⟨_, _, hγ_pos, h2γL, _⟩ := linearRate_params_pos hμ hF.mu_le_L hs hγ
  have hmono : ∀ j : ℕ, mapmEnergy f g s γ x y xStar (j + 1) ≤
      mapmEnergy f g s γ x y xStar j := fun j ↦ by
    have hstep := energy_succ_sub_le_of_inertial hF hs.1 hγ_pos.le hy_top hy_le hxStar (hinert j)
    rw [neg_mul] at hstep
    have hs_pos := hs.1; have htj := (nesterovWeight_pos j).le
    have htj1 := sub_nonneg.2 (one_le_nesterovWeight j)
    linarith [show 0 ≤ γ * nesterovWeight j ^ 2 * (2 - γ - s * L) / 2 *
        ‖s • gradMapping grad_f g (Real.toNNReal s) (x j)‖ ^ 2 by positivity,
      show 0 ≤ μ * γ * s * nesterovWeight j * (nesterovWeight j - 1) / 2 *
        ‖x j - y j‖ ^ 2 by positivity,
      show 0 ≤ μ * γ * s * nesterovWeight j / 2 * ‖x j - xStar‖ ^ 2 by positivity]
  set ρ : ℝ := mapmLinearRate L μ s γ
  have h1ρ : 0 < 1 + ρ := by linarith [mapmLinearRate_pos hμ hF.mu_le_L hs hγ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero =>
    rw [zero_add, Nat.cast_two, neg_add_cancel, Real.rpow_zero, mul_one]
    exact (hmono 1).trans (hmono 0)
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
    have hstep := energy_succ_sub_le_neg_mapmLinearRate_mul_of_inertial
      hF hμ hs hγ hy_top hy_le hxStar hm2 (hinert (m + 2))
    have hmul_step : (1 + ρ) * mapmEnergy f g s γ x y xStar (m + 1 + 2) ≤
        mapmEnergy f g s γ x y xStar (m + 2) := by
      rw [show m + 1 + 2 = m + 2 + 1 by omega, add_mul, one_mul]; rw [neg_mul] at hstep; linarith
    have hcomb : (1 + ρ) * mapmEnergy f g s γ x y xStar (m + 1 + 2) ≤
        (1 + ρ) * (mapmEnergy f g s γ x y xStar 0 * (1 + ρ) ^ (-((m + 1 + 2 : ℕ) : ℝ) + 2)) :=
      calc (1 + ρ) * mapmEnergy f g s γ x y xStar (m + 1 + 2)
          ≤ mapmEnergy f g s γ x y xStar (m + 2) := hmul_step
        _ ≤ mapmEnergy f g s γ x y xStar 0 * (1 + ρ) ^ (-((m + 2 : ℕ) : ℝ) + 2) := ih
        _ = (1 + ρ) * (mapmEnergy f g s γ x y xStar 0 *
            (1 + ρ) ^ (-((m + 1 + 2 : ℕ) : ℝ) + 2)) := by
          rw [show -((m + 2 : ℕ) : ℝ) + 2 = (-((m + 1 + 2 : ℕ) : ℝ) + 2) + 1 by push_cast; ring,
            Real.rpow_add_one h1ρ.ne']; ring
    exact le_of_mul_le_mul_left hcomb h1ρ

/-- Shared strong-convex convergence rate `F(y_k) - F(xStar) ≤`
`‖x 0 - xStar‖ ^ 2 / (2 * γ * s * t_k * (t_k - 1)) * (1 + mapmLinearRate L μ s γ) ^ (-k + 2)`
for `k ≥ 2` along any inertial proximal-gradient sequence. -/
theorem compositeObj_y_sub_le_strongConvex_of_inertial {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (hy_top : ∀ j : ℕ, g (y (j + 1)) ≠ ⊤)
    (hy_le : ∀ j : ℕ, compositeObj f g (y (j + 1)) ≤
      compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x j)))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar)
    (hinert : ∀ j : ℕ, mapmXi x y (j + 1) - mapmXi x y j =
      -(γ * s * nesterovWeight j) • gradMapping grad_f g (Real.toNNReal s) (x j))
    {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin
  obtain ⟨_, _, hγ_pos, _, _⟩ := linearRate_params_pos hμ hF.mu_le_L hs hγ
  have hs_pos : 0 < s := hs.1
  have htk_ge_two : (2 : ℝ) ≤ nesterovWeight k :=
    two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone hk)
  have htk_pos : 0 < nesterovWeight k := by linarith
  have htk1_pos : 0 < nesterovWeight k - 1 := by linarith
  have hE_low : γ * s * nesterovWeight k * (nesterovWeight k - 1) *
      (compositeObj f g (y k) - compositeObj f g xStar) ≤ mapmEnergy f g s γ x y xStar k := by
    rw [mapmEnergy_def]; linarith [sq_nonneg ‖mapmXi x y k - xStar‖]
  have hE_decay :=
    energy_le_energy_zero_mul_rpow_of_inertial hF hμ hs hγ hy_top hy_le hxStar hinert hk
  rw [mapmEnergy_zero] at hE_decay
  have hden_pos : 0 < γ * s * nesterovWeight k * (nesterovWeight k - 1) := by positivity
  have hdiv :
      compositeObj f g (y k) - compositeObj f g xStar ≤
        (1 / 2 : ℝ) * ‖x 0 - xStar‖ ^ 2 / (γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
          (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]; exact hE_low.trans hE_decay
  refine hdiv.trans_eq ?_; congr 1
  rw [div_eq_div_iff hden_pos.ne' (ne_of_gt (by positivity))]; ring

namespace IsMAPMSeq

private lemma compositeObj_y_succ_le_proxGradStep {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) (j : ℕ) :
    compositeObj f g (y (j + 1)) ≤
      compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x j)) :=
  (h.compositeObj_y_succ_le_z hF hs j).trans_eq (congrArg (compositeObj f g) (h.z_eq j))

/-- Upper bound on `E_{k+1}` along any `M-APM` sequence when `0 < μ`, `0 < s`, `0 ≤ γ`, and
`g xStar ≠ ⊤`. -/
theorem energy_succ_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (hs : 0 < s)
    (hγ : 0 ≤ γ) (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H} (hxStar : g xStar ≠ ⊤)
    (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) ≤
      (nesterovWeight k - 1) ^ 2 * ‖x k - y k‖ ^ 2 + 2 * ‖x k - xStar‖ ^ 2 +
        (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * nesterovWeight k ^ 2 / (2 * μ * s)) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 :=
  energy_succ_le_of_inertial hF hμ hs hγ hxStar
    (h.compositeObj_y_succ_le_proxGradStep hF hs k) (h.mapmXi_succ_sub hs k)

/-- Upper bound on `E_{k+1}` along any `M-APM` sequence with `0 < μ`, `s ∈ Ioc 0 (1 / L)`, and
`γ ∈ Ioo 0 (2 - s * L)` relative to a global minimizer `xStar`. -/
theorem energy_succ_le_of_isMinOn {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo 0 (2 - s * L)) (h : IsMAPMSeq f grad_f g s γ x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) ≤
      (nesterovWeight k - 1) ^ 2 * ‖x k - y k‖ ^ 2 + 2 * ‖x k - xStar‖ ^ 2 +
        (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * nesterovWeight k ^ 2 / (2 * μ * s)) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 :=
  h.energy_succ_le hF hμ hs.1 hγ.1.le (ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin) k

/-- One-step multiplicative Lyapunov decay `E_{k+1} - E_k ≤ -mapmLinearRate L μ s γ * E_{k+1}`
for every `k ≥ 2` along an `M-APM` sequence. -/
theorem energy_succ_sub_le_neg_mapmLinearRate_mul {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 2 ≤ k) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -mapmLinearRate L μ s γ * mapmEnergy f g s γ x y xStar (k + 1) :=
  energy_succ_sub_le_neg_mapmLinearRate_mul_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (h.compositeObj_y_succ_le_proxGradStep hF hs.1) hxStar hk (h.mapmXi_succ_sub hs.1 k)

/-- Geometric Lyapunov energy bound `E_k ≤ E_0 * (1 + mapmLinearRate L μ s γ) ^ (-k + 2)`
(`k ≥ 2`). -/
theorem energy_le_energy_zero_mul_rpow {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 2 ≤ k) :
    mapmEnergy f g s γ x y xStar k ≤
      mapmEnergy f g s γ x y xStar 0 * (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) :=
  energy_le_energy_zero_mul_rpow_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (h.compositeObj_y_succ_le_proxGradStep hF hs.1) hxStar (h.mapmXi_succ_sub hs.1) hk

/-- **Linear-plus-sublinear convergence rate of `M-APM` under strong convexity** (`k ≥ 2`). -/
theorem compositeObj_y_sub_le_strongConvex {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) :=
  compositeObj_y_sub_le_strongConvex_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (h.compositeObj_y_succ_le_proxGradStep hF hs.1) hmin (h.mapmXi_succ_sub hs.1) hk

/-- Existential linear-rate formulation under strong convexity for `M-APM` (`k ≥ 2`). -/
theorem exists_linear_rate_strongConvex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    ∃ ρ ≥ min (μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L))) (μ * γ * s / 2),
      ∀ k : ℕ, 2 ≤ k →
        compositeObj f g (y k) - compositeObj f g xStar ≤
          ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + ρ) ^ (-(k : ℝ) + 2) :=
  ⟨mapmLinearRate L μ s γ, le_rfl,
    fun _ hk ↦ h.compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk⟩

/-- Explicit convergence rate of `M-APM` at `s = 1 / (2 * L)` and `γ = 1` (`k ≥ 2`). -/
theorem compositeObj_y_sub_le_one_div_two_mul {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (h : IsMAPMSeq f grad_f g (1 / (2 * L)) 1 x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      L * ‖x 0 - xStar‖ ^ 2 / (nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (4 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  have hL : 0 < L := hμ.trans_le hF.mu_le_L; have hL_ne : L ≠ 0 := hL.ne'
  have hs : 1 / (2 * L) ∈ Ioc 0 (1 / L) :=
    ⟨by positivity, one_div_le_one_div_of_le hL (by linarith)⟩
  have hγ : (1 : ℝ) ∈ Ioo ((1 - 1 / (2 * L) * L) / 4) (2 - 1 / (2 * L) * L) := by
    rw [show 1 / (2 * L) * L = 1 / 2 by field_simp]; constructor <;> norm_num
  refine (h.compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk).trans_eq ?_
  rw [mapmLinearRate_one_div_two_mul hμ hF.mu_le_L]; congr 1
  have htk := two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone hk)
  have htk_pos : 0 < nesterovWeight k := by linarith
  have htk1_pos : 0 < nesterovWeight k - 1 := by linarith
  field_simp

/-- Explicit convergence rate of `M-APM` at `s = 1 / L` and `γ = 2 / 3` (`k ≥ 2`). -/
theorem compositeObj_y_sub_le_one_div_two_thirds {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hμ : 0 < μ) (h : IsMAPMSeq f grad_f g (1 / L) (2 / 3) x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      3 * L * ‖x 0 - xStar‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (3 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  have hL : 0 < L := hμ.trans_le hF.mu_le_L; have hL_ne : L ≠ 0 := hL.ne'
  have hs : 1 / L ∈ Ioc 0 (1 / L) := ⟨by positivity, le_rfl⟩
  have hγ : (2 / 3 : ℝ) ∈ Ioo ((1 - 1 / L * L) / 4) (2 - 1 / L * L) := by
    rw [one_div_mul_cancel hL_ne]; constructor <;> norm_num
  refine (h.compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk).trans_eq ?_
  rw [mapmLinearRate_one_div_two_thirds hμ hF.mu_le_L]; congr 1
  have htk := two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone hk)
  have htk_pos : 0 < nesterovWeight k := by linarith
  have htk1_pos : 0 < nesterovWeight k - 1 := by linarith
  field_simp; norm_num

end IsMAPMSeq

/-- Canonical-trajectory strong-convex convergence rate for `mapmY` (`k ≥ 2`). -/
theorem mapmY_compositeObj_sub_le_strongConvex {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s γ : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L)) (x₀ y₀ : H)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (mapmY f grad_f g s γ x₀ y₀ k) - compositeObj f g xStar ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) := by
  simpa only [mapmX_zero] using
    (isMAPMSeq_mapm f grad_f g s γ x₀ y₀).compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk

/-- Canonical-trajectory strong-convex rate for `mapmY` at `s = 1 / (2 * L)` and `γ = 1`. -/
theorem mapmY_compositeObj_sub_le_one_div_two_mul {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (x₀ y₀ : H) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (mapmY f grad_f g (1 / (2 * L)) 1 x₀ y₀ k) - compositeObj f g xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 / (nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (4 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  simpa only [mapmX_zero] using (isMAPMSeq_mapm f grad_f g (1 / (2 * L)) 1 x₀
    y₀).compositeObj_y_sub_le_one_div_two_mul hF hμ hmin hk

/-- Canonical-trajectory strong-convex rate for `mapmY` at `s = 1 / L` and `γ = 2 / 3`. -/
theorem mapmY_compositeObj_sub_le_one_div_two_thirds {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (x₀ y₀ : H) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (mapmY f grad_f g (1 / L) (2 / 3) x₀ y₀ k) - compositeObj f g xStar ≤
      3 * L * ‖x₀ - xStar‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (3 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  simpa only [mapmX_zero] using (isMAPMSeq_mapm f grad_f g (1 / L) (2 / 3) x₀
    y₀).compositeObj_y_sub_le_one_div_two_thirds hF hμ hmin hk

end StrongConvexConvergence

/-! ### Non-degenerate intended-domain joint non-vacuity benchmarks -/

section AnisotropicModel

private def benchmarkReg {H : Type*} [NormedAddCommGroup H] : H → EReal :=
  VariationalAnalysis.charIndicator (closedBall (0 : H) 1)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def benchmarkObj (e₀ : H) (u : H) : ℝ := ‖u‖ ^ 2 / 2 + ⟪e₀, u⟫ ^ 2 / 2

private def benchmarkGrad (e₀ : H) (u : H) : H := u + ⟪e₀, u⟫ • e₀

private lemma norm_affine_sq_eq (a b : ℝ) (hab : a + b = 1) (u v : H) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  nlinarith [norm_sub_sq_real u v,
    show a ^ 2 = a - a * b by rw [show b = 1 - a by linarith]; ring,
    show b ^ 2 = b - a * b by rw [show a = 1 - b by linarith]; ring]

private lemma strongConvexOn_benchmarkObj (e₀ : H) : StrongConvexOn univ 1 (benchmarkObj e₀) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [benchmarkObj, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hnorm := norm_affine_sq_eq a b hab u v
  have hsq : (a * ⟪e₀, u⟫ + b * ⟪e₀, v⟫) ^ 2 ≤ a * ⟪e₀, u⟫ ^ 2 + b * ⟪e₀, v⟫ ^ 2 := by
    have hid : a * ⟪e₀, u⟫ ^ 2 + b * ⟪e₀, v⟫ ^ 2 - (a * ⟪e₀, u⟫ + b * ⟪e₀, v⟫) ^ 2 =
        a * b * (⟪e₀, u⟫ - ⟪e₀, v⟫) ^ 2 := by rw [show b = 1 - a by linarith]; ring
    nlinarith [sq_nonneg (⟪e₀, u⟫ - ⟪e₀, v⟫), mul_nonneg ha hb]
  have hsq2 := div_le_div_of_nonneg_right hsq zero_le_two
  rw [hnorm, show a * (‖u‖ ^ 2 / 2 + ⟪e₀, u⟫ ^ 2 / 2) + b * (‖v‖ ^ 2 / 2 + ⟪e₀, v⟫ ^ 2 / 2) -
      a * b * (1 / 2 * ‖u - v‖ ^ 2) = (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2) / 2 +
      (a * ⟪e₀, u⟫ ^ 2 + b * ⟪e₀, v⟫ ^ 2) / 2 by ring]; linarith

private lemma hasLipschitzGrad_benchmarkObj {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    HasLipschitzGrad 2 (benchmarkObj e₀) (benchmarkGrad e₀) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hd1 := hasLipschitzGrad_half_norm_sq.hasFDerivAt u
    let L : H →L[ℝ] ℝ := innerSL ℝ e₀
    have hdL : HasFDerivAt (fun w : H ↦ L w * L w) (L u • L + L u • L) u :=
      (L.hasFDerivAt (x := u)).mul (L.hasFDerivAt (x := u))
    have hd2 : HasFDerivAt (fun w : H ↦ ⟪e₀, w⟫ ^ 2 / 2) (innerSL ℝ (⟪e₀, u⟫ • e₀)) u := by
      have hsm : HasFDerivAt (fun w : H ↦ ⟪e₀, w⟫ ^ 2 / 2)
          ((2 : ℝ)⁻¹ • (L u • L + L u • L)) u := by
        convert hdL.const_smul (2 : ℝ)⁻¹ using 1
        ext w; simp only [Pi.smul_apply, smul_eq_mul, L, innerSL_apply_apply]; ring
      refine hsm.congr_fderiv ?_; ext w
      simp only [smul_apply, add_apply, L, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    refine (hd1.add hd2).congr_fderiv ?_; ext w; simp [benchmarkGrad]
  · simp only [benchmarkGrad]
    rw [show (u + ⟪e₀, u⟫ • e₀) - (v + ⟪e₀, v⟫ • e₀) = (u - v) + ⟪e₀, u - v⟫ • e₀ by
      rw [inner_sub_right, sub_smul]; abel]
    have htri := norm_add_le (u - v) (⟪e₀, u - v⟫ • e₀)
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one] at htri
    have hcs := abs_real_inner_le_norm e₀ (u - v); rw [he₀, one_mul] at hcs; linarith

private lemma not_hasLipschitzGrad_benchmarkObj_of_lt {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {L' : ℝ} (hL' : L' < 2) : ¬ HasLipschitzGrad L' (benchmarkObj e₀) (benchmarkGrad e₀) := by
  intro h; have hlip := h.lipschitz e₀ 0
  have he0_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  simp only [benchmarkGrad, he0_inner, one_smul, inner_zero_right, zero_smul, add_zero,
    sub_zero, ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one] at hlip
  linarith

private lemma isCompositeObjective_benchmark_one {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    IsCompositeObjective (benchmarkObj e₀) (benchmarkGrad e₀) benchmarkReg 2 1 :=
  isCompositeObjective_iff.2 ⟨zero_le_one, by norm_num, strongConvexOn_benchmarkObj e₀,
    hasLipschitzGrad_benchmarkObj he₀,
    isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp [benchmarkReg]⟩⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_closedBall,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_closedBall (0 : H) 1)⟩

private lemma isCompositeObjective_benchmark_zero {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    IsCompositeObjective (benchmarkObj e₀) (benchmarkGrad e₀) benchmarkReg 2 0 :=
  let h1 := isCompositeObjective_benchmark_one he₀
  isCompositeObjective_iff.2 ⟨le_rfl, by norm_num, h1.strongConvexOn.mono zero_le_one,
    h1.hasLipschitzGrad, h1.isProper, h1.lowerSemicontinuous, h1.convex_epigraph⟩

private lemma isMinOn_benchmark_zero (e₀ : H) :
    IsMinOn (erealCompositeObj (benchmarkObj e₀) benchmarkReg) univ 0 :=
  isMinOn_iff.2 fun u _ ↦ by
    have hfu : 0 ≤ benchmarkObj e₀ u := by dsimp only [benchmarkObj]; positivity
    rw [erealCompositeObj_def, erealCompositeObj_def, show benchmarkObj e₀ 0 = 0 by
      simp [benchmarkObj], show benchmarkReg (0 : H) = 0 by simp [benchmarkReg],
      EReal.coe_zero, zero_add]
    exact add_nonneg (EReal.coe_nonneg.2 hfu) (VariationalAnalysis.charIndicator_nonneg _ u)

end AnisotropicModel

private lemma not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let evalLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
    rw [linearIndependent_iff']; intro s g hg i hi
    have hi_eval := congrArg (evalLM i) hg; rw [map_sum, map_zero] at hi_eval
    have hsum : ∑ j ∈ s, evalLM i (g j • lp.single 2 j (1 : ℝ)) = g i := by
      have hterm : ∀ j ∈ s, evalLM i (g j • lp.single 2 j (1 : ℝ)) =
          if i = j then g j else 0 := by
        intro j _; change g j * (Pi.single j (1 : ℝ) : ℕ → ℝ) i = if i = j then g j else 0
        rcases eq_or_ne i j with rfl | hij
        · simp
        · rw [Pi.single_eq_of_ne hij, mul_zero, ite_eq_right_iff.2 fun h ↦ absurd h hij]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g,
        ite_eq_left_iff.2 fun h ↦ absurd hi h]
    exact hsum.symm.trans hi_eval
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma benchmark_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    (1 / (2 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 2) ∧
    (2 / 3 : ℝ) ∈ Ioo ((1 - (1 / 2 : ℝ) * 2) / 4) (2 - (1 / 2 : ℝ) * 2) ∧
    (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) ∧
    (1 : ℝ) ∈ Ioo ((1 - (1 / 4 : ℝ) * 2) / 4) (2 - (1 / 4 : ℝ) * 2) ∧
    IsMinOn (erealCompositeObj (benchmarkObj e₀) benchmarkReg) univ 0 ∧
    benchmarkReg ((2 : ℝ) • e₀) = ⊤ ∧ benchmarkReg (0 : H) = 0 ∧ ((2 : ℝ) • e₀) ≠ 0 ∧
    benchmarkReg (mapmY (benchmarkObj e₀) (benchmarkGrad e₀) benchmarkReg
      (1 / 2) (2 / 3) ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) 1) ≠ ⊤ ∧
    benchmarkReg (mapmY (benchmarkObj e₀) (benchmarkGrad e₀) benchmarkReg
      (1 / 4) 1 ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) 1) ≠ ⊤ ∧
    (∀ k : ℕ, 2 ≤ k →
      compositeObj (benchmarkObj e₀) benchmarkReg (mapmY (benchmarkObj e₀) (benchmarkGrad e₀)
        benchmarkReg (1 / 2) (2 / 3) ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) k) -
        compositeObj (benchmarkObj e₀) benchmarkReg 0 ≤
        3 * 2 * ‖(2 : ℝ) • e₀ - 0‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
          (1 + (1 : ℝ) / (3 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) ∧
    (∀ k : ℕ, 2 ≤ k →
      compositeObj (benchmarkObj e₀) benchmarkReg (mapmY (benchmarkObj e₀) (benchmarkGrad e₀)
        benchmarkReg (1 / 4) 1 ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) k) -
        compositeObj (benchmarkObj e₀) benchmarkReg 0 ≤
        2 * ‖(2 : ℝ) • e₀ - 0‖ ^ 2 / (nesterovWeight k * (nesterovWeight k - 1)) *
          (1 + (1 : ℝ) / (4 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) := by
  let x₀ : H := (2 : ℝ) • e₀
  have hx₀ : ‖x₀‖ = 2 := by rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀; norm_num at hx₀
  have hx₀_not : x₀ ∉ closedBall (0 : H) 1 := by rw [mem_closedBall_zero_iff, hx₀]; norm_num
  have hF1 := isCompositeObjective_benchmark_one he₀; have hmin := isMinOn_benchmark_zero e₀
  refine ⟨⟨by norm_num, le_rfl⟩, by constructor <;> norm_num, by constructor <;> norm_num,
    by constructor <;> norm_num, hmin, VariationalAnalysis.charIndicator_of_notMem hx₀_not,
    VariationalAnalysis.charIndicator_of_mem (mem_closedBall_self zero_le_one), hx₀_ne,
    (isMAPMSeq_mapm _ _ _ _ _ x₀ x₀).y_succ_ne_top hF1 (by norm_num) 0,
    (isMAPMSeq_mapm _ _ _ _ _ x₀ x₀).y_succ_ne_top hF1 (by norm_num) 0,
    fun k hk ↦ mapmY_compositeObj_sub_le_one_div_two_thirds hF1 zero_lt_one x₀ x₀ hmin hk,
    fun k hk ↦ ?_⟩
  have hbase := mapmY_compositeObj_sub_le_one_div_two_mul hF1 zero_lt_one x₀ x₀ hmin hk
  rwa [show (1 / (2 * (2 : ℝ))) = 1 / 4 by norm_num] at hbase

/-- **Joint intended-domain non-vacuity benchmark on any nontrivial real Hilbert space**:
witnesses `0 < μ = 1 < L = 2` (with sharp `L = 2`), `g` taking both `0` and `⊤`, infeasible
start `x₀ ≠ 0`, and both the fast (`s = 1 / 2`, `γ = 2 / 3`) and base (`s = 1 / 4`, `γ = 1`)
rates for `k ≥ 2`. -/
theorem exists_nondegenerate_mapm_benchmark {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (x₀ : H),
      IsCompositeObjective f grad_f g 2 1 ∧ IsCompositeObjective f grad_f g 2 0 ∧
      (∀ L' < 2, ¬ HasLipschitzGrad L' f grad_f) ∧ (1 / (2 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      (2 / 3 : ℝ) ∈ Ioo ((1 - (1 / 2 : ℝ) * 2) / 4) (2 - (1 / 2 : ℝ) * 2) ∧
      (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      (1 : ℝ) ∈ Ioo ((1 - (1 / 4 : ℝ) * 2) / 4) (2 - (1 / 4 : ℝ) * 2) ∧
      IsMinOn (erealCompositeObj f g) univ 0 ∧ g x₀ = ⊤ ∧ g 0 = 0 ∧ x₀ ≠ 0 ∧
      g (mapmY f grad_f g (1 / 2) (2 / 3) x₀ x₀ 1) ≠ ⊤ ∧
      g (mapmY f grad_f g (1 / 4) 1 x₀ x₀ 1) ≠ ⊤ ∧
      (∀ k : ℕ, 2 ≤ k →
        compositeObj f g (mapmY f grad_f g (1 / 2) (2 / 3) x₀ x₀ k) - compositeObj f g 0 ≤
          3 * 2 * ‖x₀ - 0‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + (1 : ℝ) / (3 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) ∧
      (∀ k : ℕ, 2 ≤ k →
        compositeObj f g (mapmY f grad_f g (1 / 4) 1 x₀ x₀ k) - compositeObj f g 0 ≤
          2 * ‖x₀ - 0‖ ^ 2 / (nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + (1 : ℝ) / (4 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  let e₀ : H := ‖v‖⁻¹ • v
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  exact ⟨benchmarkObj e₀, benchmarkGrad e₀, benchmarkReg, (2 : ℝ) • e₀,
    isCompositeObjective_benchmark_one he₀, isCompositeObjective_benchmark_zero he₀,
    fun L' hL' ↦ not_hasLipschitzGrad_benchmarkObj_of_lt he₀ hL', benchmark_tail he₀⟩

/-- **Concrete infinite-dimensional Hilbert-space benchmark on `ℓ²(ℕ)`**:
`lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ` and witnesses sharp `μ = 1` and `L = 2`,
`g` taking both `0` and `⊤`, `x₀ ∉ dom(g)`, and both the fast (`s = 1 / 2`, `γ = 2 / 3`) and
base (`s = 1 / 4`, `γ = 1`) convergence rates for `k ≥ 2`. -/
theorem exists_infinite_dim_lp_mapm_benchmark :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (grad_f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (g : lp (fun _ : ℕ ↦ ℝ) 2 → EReal) (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      IsCompositeObjective f grad_f g 2 1 ∧ IsCompositeObjective f grad_f g 2 0 ∧
      (∀ L' < 2, ¬ HasLipschitzGrad L' f grad_f) ∧ (∀ μ' > 1, ¬ StrongConvexOn univ μ' f) ∧
      (1 / (2 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      (2 / 3 : ℝ) ∈ Ioo ((1 - (1 / 2 : ℝ) * 2) / 4) (2 - (1 / 2 : ℝ) * 2) ∧
      (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      (1 : ℝ) ∈ Ioo ((1 - (1 / 4 : ℝ) * 2) / 4) (2 - (1 / 4 : ℝ) * 2) ∧
      IsMinOn (erealCompositeObj f g) univ 0 ∧ g x₀ = ⊤ ∧ g 0 = 0 ∧ x₀ ≠ 0 ∧
      g (mapmY f grad_f g (1 / 2) (2 / 3) x₀ x₀ 1) ≠ ⊤ ∧
      g (mapmY f grad_f g (1 / 4) 1 x₀ x₀ 1) ≠ ⊤ ∧
      (∀ k : ℕ, 2 ≤ k →
        compositeObj f g (mapmY f grad_f g (1 / 2) (2 / 3) x₀ x₀ k) - compositeObj f g 0 ≤
          3 * 2 * ‖x₀ - 0‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + (1 : ℝ) / (3 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) ∧
      (∀ k : ℕ, 2 ≤ k →
        compositeObj f g (mapmY f grad_f g (1 / 4) 1 x₀ x₀ k) - compositeObj f g 0 ≤
          2 * ‖x₀ - 0‖ ^ 2 / (nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + (1 : ℝ) / (4 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num)]; norm_num
  have he₁ : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [lp.norm_single (by norm_num)]; norm_num
  have horth : ⟪e₀, e₁⟫ = 0 := by
    dsimp only [e₀, e₁]; rw [lp.inner_single_left]
    change ⟪(1 : ℝ), (Pi.single 1 (1 : ℝ) : ℕ → ℝ) 0⟫ = 0; simp
  have hnot_sc : ∀ μ' > 1, ¬ StrongConvexOn univ μ' (benchmarkObj e₀) := fun μ' hμ' hsc ↦ by
    have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt
      ((hasLipschitzGrad_benchmarkObj he₀).hasFDerivAt 0) e₁
    rw [show benchmarkObj e₀ 0 = 0 by simp [benchmarkObj],
      show benchmarkGrad e₀ 0 = 0 by simp [benchmarkGrad], inner_zero_left, sub_zero, he₁,
      one_pow, mul_one, show benchmarkObj e₀ e₁ = 1 / 2 by simp [benchmarkObj, he₁, horth]]
      at hlow; linarith
  exact ⟨not_finiteDimensional_lp_nat_two, benchmarkObj e₀, benchmarkGrad e₀, benchmarkReg,
    (2 : ℝ) • e₀, isCompositeObjective_benchmark_one he₀, isCompositeObjective_benchmark_zero he₀,
    fun L' hL' ↦ not_hasLipschitzGrad_benchmarkObj_of_lt he₀ hL', hnot_sc, benchmark_tail he₀⟩

end Papers.arxiv_2507_00939

end
