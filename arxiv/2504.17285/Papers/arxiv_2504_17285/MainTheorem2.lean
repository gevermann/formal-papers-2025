module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyInequality
public import Papers.arxiv_2504_17285.EnergyLimits
public import Papers.arxiv_2504_17285.Iteration
public import Papers.arxiv_2504_17285.Regimes

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second Main Liouville Theorem (Theorem 1.2)

This module proves Theorem 1.2 (`\label{main2}`, lines 210–214 and 696–744) of Dong–Zhang
(`arXiv:2504.17285v1`) in Lean with standard axioms across all eight parameter regimes
`(A10)`–`(A17)` for `3 / 2 < p < 3`.

## Main declarations

* `Papers.«arxiv-2504.17285».liouville_theorem_main2`: unconditional Theorem 1.2 (`\label{main2}`)
  under `liminf_{R → +∞} (X_{α,p,R} + Y_{β,q,R} + \overline{Z}_{γ,r,R}) < +∞`.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 1, Theorem 1.2
  (`\label{main2}`, lines 210–214), and Section 3, Proof of Theorem 1.2 (lines 696–744),
  treating all eight cases `(A10)`–`(A17)` explicitly.

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Sequence Extraction from `liminf < ⊤` -/

/-- From `liminf_{R → +∞} ofReal (X_{α,p,R} + Y_{β,q,R} + \overline{Z}_{γ,r,R}) < ⊤`, extract a
strictly increasing sequence `R_j → +∞` of positive radii along which all three annular quantities
are uniformly bounded by a positive constant `M`. -/
private lemma exists_seq_annular_bdd_of_liminf_lt_top
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} {p q r α β γ : ℝ}
    (hliminf : Filter.liminf
      (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v + annularZBar γ r R θ))
      Filter.atTop < ⊤) :
    ∃ (R : ℕ → ℝ) (M : ℝ),
      (∀ j, 0 < R j) ∧ StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      0 < M ∧
      (∀ j, annularX α p (R j) u ≤ M) ∧
      (∀ j, annularY β q (R j) v ≤ M) ∧
      (∀ j, annularZBar γ r (R j) θ ≤ M) := by
  let g : ℝ → ℝ := fun R ↦ annularX α p R u + annularY β q R v + annularZBar γ r R θ
  set L : ℝ≥0∞ := Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (g R)) Filter.atTop
  let M : ℝ := L.toReal + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := L)]
  have hL_lt : L < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hliminf.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (by dsimp [M]; linarith)
  have hex : ∀ R₀ : ℝ, ∃ R > R₀, g R ≤ M := fun R₀ ↦ by
    obtain ⟨R, hR_gt, hR_lt⟩ := Filter.frequently_atTop'.1
      (Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hL_lt) R₀
    exact ⟨R, hR_gt, ((ENNReal.ofReal_lt_ofReal_iff hM_pos).1 hR_lt).le⟩
  choose next hnext_gt hnext_le using hex
  let R : ℕ → ℝ := Nat.rec (next 0) (fun j rj ↦ next (max (rj + 1) ((j : ℝ) + 1)))
  have hR_pos : ∀ j, 0 < R j := fun j ↦ by
    induction j with
    | zero => exact hnext_gt 0
    | succ j ih =>
      have := hnext_gt (max (R j + 1) ((j : ℝ) + 1))
      linarith [le_max_left (R j + 1) ((j : ℝ) + 1)]
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun j ↦ by
    have := hnext_gt (max (R j + 1) ((j : ℝ) + 1))
    linarith [le_max_left (R j + 1) ((j : ℝ) + 1)]
  have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ (j : ℝ)) (fun j ↦ by
      cases j with
      | zero => push_cast; exact (hR_pos 0).le
      | succ j =>
        have := hnext_gt (max (R j + 1) ((j : ℝ) + 1))
        push_cast; linarith [le_max_right (R j + 1) ((j : ℝ) + 1)]) tendsto_natCast_atTop_atTop
  have hg_le : ∀ j, g (R j) ≤ M := fun j ↦ by
    cases j with | zero => exact hnext_le 0 | succ j => exact hnext_le (max (R j + 1) ((j : ℝ) + 1))
  refine ⟨R, M, hR_pos, hR_mono, hR_top, hM_pos, ?_, ?_, ?_⟩ <;> intro j <;>
    have := annularX_nonneg (α := α) (p := p) (hR_pos j).le u <;>
    have := annularY_nonneg (β := β) (q := q) (hR_pos j).le v <;>
    have := annularZBar_nonneg (γ := γ) (r := r) (hR_pos j).le θ <;>
    have hg := hg_le j <;> dsimp [g] at hg <;> linarith

/-! ## Asymptotic Helpers -/

private lemma rpow_prod_one_rpow_neg_eq {R C a d e X : ℝ} (hR : 0 < R) (he : a + (-d) = e) :
    C * (R ^ a * X) * 2 ^ d * R ^ (-d) = C * 2 ^ d * (R ^ e * X) := by
  calc _ = C * 2 ^ d * ((R ^ a * R ^ (-d)) * X) := by ring
    _ = _ := by rw [← Real.rpow_add hR, he]

private lemma rpow_prod_two_rpow_neg_eq {R C a b d e X Y : ℝ} (hR : 0 < R) (he : a + b + (-d) = e) :
    C * (R ^ a * X) * (R ^ b * Y) * 2 ^ d * R ^ (-d) = C * 2 ^ d * (R ^ e * (X * Y)) := by
  calc _ = C * 2 ^ d * ((R ^ a * R ^ b * R ^ (-d)) * (X * Y)) := by ring
    _ = _ := by rw [rpow_three_mul hR, he]

private lemma rpow_prod_three_rpow_neg_eq {R C c a b d e X Y : ℝ} (hR : 0 < R)
    (he : c + a + b + (-d) = e) :
    C * R ^ c * (R ^ a * X) * (R ^ b * Y) * 2 ^ d * R ^ (-d) = C * 2 ^ d * (R ^ e * (X * Y)) := by
  calc _ = C * 2 ^ d * ((R ^ c * R ^ a * R ^ b * R ^ (-d)) * (X * Y)) := by ring
    _ = _ := by rw [rpow_four_mul hR, he]

private lemma rpow_stage2_three_eq {R C a b e X Y Z : ℝ} (hR : 0 < R) (he : -1 + a + b = e) :
    2 * C * R ^ (-(1 : ℝ)) * (R ^ a * X) * (R ^ b * Y) * Z = 2 * C * R ^ e * (X * Y) * Z := by
  calc _ = 2 * C * ((R ^ (-(1 : ℝ)) * R ^ a * R ^ b) * (X * Y)) * Z := by ring
    _ = _ := by rw [rpow_three_mul hR, he]; ring

private lemma rpow_stage2_four_eq {R C c a b e X Y Z : ℝ} (hR : 0 < R)
    (he : -1 + c + a + b = e) :
    2 * C * R ^ (-(1 : ℝ)) * R ^ c * (R ^ a * X) * (R ^ b * Y) * Z =
      2 * C * R ^ e * (X * Y) * Z := by
  calc _ = 2 * C * ((R ^ (-(1 : ℝ)) * R ^ c * R ^ a * R ^ b) * (X * Y)) * Z := by ring
    _ = _ := by rw [rpow_four_mul hR, he]; ring

private lemma mul_div_eq_div_mul (a b c : ℝ) : a * b / c = (a / c) * b := by ring

private lemma div_mul_three_eq (C d x y z : ℝ) :
    (C / d) * x * y * z = C * ((1 / d) * x * y * z) := by ring

private lemma div_mul_four_eq (C d x y z w : ℝ) :
    (C / d) * x * y * z * w = C * ((1 / d) * x * y * z * w) := by ring

private lemma div_mul_three_comm (C d r F2 u : ℝ) :
    (C / d) * r * F2 * u = C * ((1 / d) * (r * F2 * u)) := by ring

private lemma div_mul_four_comm (C d r v θ g : ℝ) :
    (C / d) * r * v * θ * g = C * ((1 / d) * r * θ * v * g) := by ring

private lemma mul_rpow_le_of_le {C A d R B : ℝ} (hC : 0 ≤ C) (h : A * 2 ^ d * R ^ (-d) ≤ B) :
    C * A * 2 ^ d * R ^ (-d) ≤ C * B := by
  rw [mul_assoc C, mul_assoc C]; exact mul_le_mul_of_nonneg_left h hC

private lemma rpow_mul_bounded_le_of_nonpos {R e a M : ℝ}
    (hR1 : 1 ≤ R) (he : e ≤ 0) (ha0 : 0 ≤ a) (haM : a ≤ M) : R ^ e * a ≤ M := by
  simpa using mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hR1 he) haM ha0 zero_le_one

private lemma tendsto_rpow_mul_bounded_zero {R a : ℕ → ℝ}
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {e M : ℝ} (he : e < 0) (ha0 : ∀ j, 0 ≤ a j) (haM : ∀ j, a j ≤ M) :
    Filter.Tendsto (fun j ↦ R j ^ e * a j) Filter.atTop (nhds 0) := by
  have hpow0 := tendsto_rpow_neg_atTop hR_pos hR_top he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hpow0.mul_const M)
    (Filter.Eventually.of_forall fun j ↦ mul_nonneg (Real.rpow_nonneg (hR_pos j).le _) (ha0 j))
    (Filter.Eventually.of_forall fun j ↦
      mul_le_mul_of_nonneg_left (haM j) (Real.rpow_nonneg (hR_pos j).le _))

private lemma tendsto_rpow_le_zero_mul_bounded_mul_zero {R a b : ℕ → ℝ}
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {e M : ℝ} (he : e ≤ 0)
    (ha0 : ∀ j, 0 ≤ a j) (haM : ∀ j, a j ≤ M)
    (hb0 : ∀ j, 0 ≤ b j) (hb_lim : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ R j ^ e * a j * b j) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hb_lim.const_mul M)
    (Filter.Eventually.of_forall fun j ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hR_pos j).le _) (ha0 j)) (hb0 j)) ?_
  filter_upwards [hR_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with j hR1
  exact mul_le_mul_of_nonneg_right (rpow_mul_bounded_le_of_nonpos hR1 he (ha0 j) (haM j)) (hb0 j)

private lemma tendsto_lpNorm_rpow_zero {f : ℕ → ℝ} {e : ℝ} (he : 0 < e)
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ f j ^ e) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def, Real.zero_rpow he.ne'] using
    (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp hlim

/-! ## Exponent Algebraic Identities for `(A10)`–`(A17)` -/

private lemma exp_J1_u_nonpos {p α : ℝ} (hp1 : 3 / 2 < p) (hp3 : p < 3)
    (hα : α ≤ 2 / p - 1 / 3) : 1 - 6 / p + 2 * α ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 / 3 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have h2 : 6 / p = 3 * (2 / p) := by ring
  have hα2 : 2 * α ≤ 2 * (2 / p) - 2 / 3 := by linarith
  linarith

private lemma exp_J1_qr_nonpos {q β : ℝ} (hβ : β ≤ 3 / q - 1 / 2) : 1 - 6 / q + 2 * β ≤ 0 := by
  linarith [show 2 * (3 / q) = 6 / q by ring]

private lemma exp_J2_stage1_nonpos {p α : ℝ} (hp1 : 3 / 2 < p) (hα : α ≤ 2 / p - 1 / 3) :
    -((6 - p) / (2 * p - 3)) + (3 * p / (2 * p - 3)) * α ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have h2p3 : 0 < 2 * p - 3 := by linarith
  have hmul : 3 * p * α ≤ 6 - p := by
    have h1 := mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ 3 * p)
    have h2 : 3 * p * (2 / p - 1 / 3) = 6 - p := by field_simp [hp0.ne']; ring
    linarith
  calc -((6 - p) / (2 * p - 3)) + (3 * p / (2 * p - 3)) * α
      = (3 * p * α - (6 - p)) / (2 * p - 3) := by ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2p3.le

private lemma exp_J2_stage2_nonpos {p α : ℝ} (hp1 : 3 / 2 < p) (hp3 : p < 3)
    (hα : α ≤ 2 / p - 1 / 3) : -1 + (3 * p / (6 - p)) * α ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have h6p : 0 < 6 - p := by linarith
  have hmul : 3 * p * α ≤ 6 - p := by
    have h1 := mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ 3 * p)
    have h2 : 3 * p * (2 / p - 1 / 3) = 6 - p := by field_simp [hp0.ne']; ring
    linarith
  linarith [show (3 * p / (6 - p)) * α ≤ 1 by rw [div_mul_eq_mul_div, div_le_one h6p]; exact hmul]

private lemma exp_J34_small_stage1_nonpos {p q α β : ℝ}
    (hp1 : 3 / 2 < p) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    (hrel : α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) :
    -((6 - q) * conjExp p / ((3 - conjExp p) * q)) +
      ((6 - q) * conjExp p / ((3 - conjExp p) * q)) * α + 2 * β ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have h2p3 : 0 < 2 * p - 3 := by linarith
  have hq0 : 0 < q := by linarith
  have hp' : conjExp p = p / (p - 1) := conjExp_def p
  have hp'lt3 : conjExp p < 3 := by rw [hp', div_lt_iff₀ hp_sub]; linarith
  have h6q : 0 < 6 - q := by linarith
  have hden2 : 0 < (2 * p - 3) * q := mul_pos h2p3 hq0
  rw [show (6 - q) * conjExp p / ((3 - conjExp p) * q) = (6 - q) * p / ((2 * p - 3) * q) by
    rw [hp']; field_simp [hp_sub.ne', h2p3.ne', hq0.ne']; ring]
  have hprod : ((6 - q) * p / ((2 * p - 3) * q)) * (((4 * p - 6) * q / ((6 - q) * p)) * β) =
      2 * β := by
    rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hden2.ne' (mul_ne_zero h6q.ne' hp0.ne'))]; ring
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by positivity : 0 ≤ (6 - q) * p) hden2.le)
    (by linarith : -1 + α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 0),
    show ((6 - q) * p / ((2 * p - 3) * q)) * (-1 + α + ((4 * p - 6) * q / ((6 - q) * p)) * β) =
      -((6 - q) * p / ((2 * p - 3) * q)) + ((6 - q) * p / ((2 * p - 3) * q)) * α + 2 * β by
      linarith]

private lemma exp_J34_small_stage2_nonpos {p q α β : ℝ}
    (hp1 : 3 / 2 < p) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    (hrel : α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) :
    -1 + α + (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) * β ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hp' : conjExp p = p / (p - 1) := conjExp_def p
  have hp'lt3 : conjExp p < 3 := by rw [hp', div_lt_iff₀ hp_sub]; linarith
  have h6q : 0 < 6 - q := by linarith
  rw [show 2 * (3 - conjExp p) * q / ((6 - q) * conjExp p) = (4 * p - 6) * q / ((6 - q) * p) by
    rw [hp']; field_simp [hp_sub.ne', hp0.ne', h6q.ne']; ring]
  linarith

private lemma exp_J34_large_neg {p q α β : ℝ}
    (hrel : α + 2 * β < 3 / p + 6 / q - 2) : 2 - 3 / p - 6 / q + α + 2 * β < 0 := by linarith

private lemma exp_J5_lt_lt_stage1_nonpos {q r β γ : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q < 2) (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hrel : (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) :
    -((6 - q) * (6 - r) / (q * (6 - r) + r * (6 - q))) +
      (2 * q * (6 - r) / (q * (6 - r) + r * (6 - q))) * β +
      (2 * r * (6 - q) / (q * (6 - r) + r * (6 - q))) * γ ≤ 0 := by
  have h6q : 0 < 6 - q := by linarith
  have h6r : 0 < 6 - r := by linarith
  have hD : 0 < q * (6 - r) + r * (6 - q) := by positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by positivity : 0 ≤ (6 - q) * (6 - r)) hD.le)
    (by linarith : -1 + (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 0),
    show ((6 - q) * (6 - r) / (q * (6 - r) + r * (6 - q))) *
      (-1 + (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ) =
      -((6 - q) * (6 - r) / (q * (6 - r) + r * (6 - q))) +
        (2 * q * (6 - r) / (q * (6 - r) + r * (6 - q))) * β +
        (2 * r * (6 - q) / (q * (6 - r) + r * (6 - q))) * γ by
      field_simp [hD.ne', h6q.ne', h6r.ne']]

private lemma exp_J5_lt_ge_stage1_nonpos {q r β γ : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q < 2) (hr1 : 2 ≤ r)
    (hrel : (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) :
    -(2 * (6 - q) / (6 + q)) + 3 * (r - 2) * (6 - q) / (r * (6 + q)) +
      (4 * q / (6 + q)) * β + (2 * (6 - q) / (6 + q)) * γ ≤ 0 := by
  have h6q : 0 < 6 - q := by linarith
  have h6pq : 0 < 6 + q := by linarith
  have hr0 : 0 < r := by linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by positivity : 0 ≤ 2 * (6 - q)) h6pq.le)
    (by linarith : -((6 - r) / (2 * r)) + (2 * q / (6 - q)) * β + γ ≤ 0),
    show (2 * (6 - q) / (6 + q)) * (-((6 - r) / (2 * r)) + (2 * q / (6 - q)) * β + γ) =
      -(2 * (6 - q) / (6 + q)) + 3 * (r - 2) * (6 - q) / (r * (6 + q)) +
        (4 * q / (6 + q)) * β + (2 * (6 - q) / (6 + q)) * γ by
      field_simp [h6pq.ne', h6q.ne', hr0.ne']; ring]

private lemma exp_J5_lt_ge_stage2_nonpos {q r β γ : ℝ}
    (hr1 : 2 ≤ r) (hrel : (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) :
    -1 + 3 * (1 / 2 - 1 / r) + (2 * q / (6 - q)) * β + γ ≤ 0 := by
  have hr0 : 0 < r := by linarith
  linarith [show -1 + 3 * (1 / 2 - 1 / r) = -((6 - r) / (2 * r)) by field_simp [hr0.ne']; ring]

private lemma exp_J5_ge_ge_neg {q r β γ : ℝ}
    (hrel : β + γ < 3 / q + 3 / r - 2) : -1 + 3 * (1 - 1 / q - 1 / r) + β + γ < 0 := by
  linarith [show 3 * (1 - 1 / q - 1 / r) = 3 - 3 / q - 3 / r by ring]

/-! ## Modular Stage 1 Bounds for $J_1 + J_2$, $J_3$, $J_4$, $J_5$ -/

private lemma exists_termJ12_stage1_bound
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ}
    {p q r α β γ ε δ σ M : ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hq1 : 1 ≤ q) (hq6 : q ≤ 6) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (hα : α ≤ 2 / p - 1 / 3) (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ) (hM : 0 < M) :
    ∃ (α₁₂ : Fin 7 → ℝ) (A₁₂ : ℝ → Fin 7 → ℝ) (B₁₂ : ℝ),
      (∀ i, 0 ≤ α₁₂ i) ∧ 0 ≤ B₁₂ ∧
      (∀ {R : ℝ}, 0 < R → ∀ i, 0 ≤ A₁₂ R i) ∧
      (∀ {R s t : ℝ}, 0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → Continuous θ →
        termJ1 R s t u v θ + termJ2 R s t u ≤
          (2 * ε) * MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet R t)) ^ 2 +
          δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          σ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) 6
            (volume.restrict (annulusSet R t)) ^ 2 +
          ∑ i : Fin 7, A₁₂ R i / (t - s) ^ α₁₂ i) ∧
      (∀ {R : ℝ}, 1 ≤ R →
        annularX α p R u ≤ M → annularY β q R v ≤ M → annularZBar γ r R θ ≤ M →
        ∑ i : Fin 7, A₁₂ R i * 2 ^ α₁₂ i * R ^ (-α₁₂ i) ≤ B₁₂) := by
  have h2p3 : 0 < 2 * p - 3 := by linarith
  obtain ⟨C_ε1, C_δ1, C_σ1, C_1, hCε1, hCδ1, hCσ1, hC1, hJ1⟩ :=
    exists_termJ1_le_young (p := p) (by linarith) hq1 hr1 hε hδ hσ
  obtain ⟨C_ε2, hCε2, hJ2⟩ := exists_termJ2_le_young_of_lt_three hp1 hp3 hε
  let α₁₂ : Fin 7 → ℝ := ![6 / p - 1, 2, 6 / q - 1, 2, 6 / r - 1, 2, (6 - p) / (2 * p - 3)]
  let A₁₂ : ℝ → Fin 7 → ℝ := fun R ↦ ![
    C_ε1 * MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_1 * R ^ (3 - 6 / p) *
      MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_δ1 * MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_1 * R ^ (3 - 6 / q) *
      MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_σ1 * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
      (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_1 * R ^ (3 - 6 / r) *
      MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) ^ 2,
    C_ε2 * MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
      (3 * p / (2 * p - 3))
  ]
  let B₁₂ : ℝ :=
    C_ε1 * 2 ^ (α₁₂ 0) * M ^ 2 + C_1 * 2 ^ (α₁₂ 1) * M ^ 2 +
    C_δ1 * 2 ^ (α₁₂ 2) * M ^ 2 + C_1 * 2 ^ (α₁₂ 3) * M ^ 2 +
    C_σ1 * 2 ^ (α₁₂ 4) * M ^ 2 + C_1 * 2 ^ (α₁₂ 5) * M ^ 2 +
    C_ε2 * 2 ^ (α₁₂ 6) * M ^ (3 * p / (2 * p - 3))
  have hα_nonneg : ∀ i, 0 ≤ α₁₂ i := fun i ↦ by
    fin_cases i <;> dsimp [α₁₂]
    · have : 1 ≤ 6 / p := (one_le_div (by linarith)).2 (by linarith); linarith
    · norm_num
    · have : 1 ≤ 6 / q := (one_le_div (by linarith)).2 hq6; linarith
    · norm_num
    · have : 1 ≤ 6 / r := (one_le_div (by linarith)).2 hr6; linarith
    · norm_num
    · have h6p : 0 < 6 - p := by linarith
      positivity
  have hA_nonneg : ∀ {R : ℝ}, 0 < R → ∀ i, 0 ≤ A₁₂ R i := fun {R} hR i ↦ by
    have := Real.rpow_nonneg hR.le (3 - 6 / p)
    have := Real.rpow_nonneg hR.le (3 - 6 / q)
    have := Real.rpow_nonneg hR.le (3 - 6 / r)
    fin_cases i <;> dsimp [A₁₂] <;>
      first | positivity | exact mul_nonneg hCε2.le (Real.rpow_nonneg lpNorm_nonneg _)
  refine ⟨α₁₂, A₁₂, B₁₂, hα_nonneg, by dsimp [B₁₂]; positivity, @hA_nonneg, ?_, ?_⟩
  · intro R s t hR hs hst ht hu hv hθ
    exact (add_le_add (hJ1 hR hs hst ht hu hv hθ) (hJ2 hR hs hst ht hu)).trans_eq
      (by rw [Fin.sum_univ_seven]; dsimp [α₁₂, A₁₂]; simp only [Real.rpow_two]; ring)
  · intro R hR1 hX hY hZ
    have hR : 0 < R := by linarith
    have hX0 : 0 ≤ annularX α p R u := annularX_nonneg hR.le u
    have hY0 : 0 ≤ annularY β q R v := annularY_nonneg hR.le v
    have hZ0 : 0 ≤ annularZBar γ r R θ := annularZBar_nonneg hR.le θ
    have hsq_bd : ∀ {C c a d e X : ℝ}, 0 ≤ C → 0 ≤ X → X ≤ M → e ≤ 0 →
        c + a * 2 + (-d) = e →
        C * R ^ c * (R ^ a * X) ^ 2 * 2 ^ d * R ^ (-d) ≤ C * 2 ^ d * M ^ 2 := by
      intro C c a d e X hC hX_nn hX_le he hexp
      rw [mul_pow, ← Real.rpow_mul_natCast hR.le]
      have hrew : C * R ^ c * (R ^ (a * (2 : ℕ)) * X ^ 2) * 2 ^ d * R ^ (-d) =
          C * 2 ^ d * (R ^ e * X ^ 2) := by
        calc _ = C * 2 ^ d * ((R ^ c * R ^ (a * (2 : ℕ)) * R ^ (-d)) * X ^ 2) := by ring
          _ = C * 2 ^ d * (R ^ (c + a * (2 : ℕ) + (-d)) * X ^ 2) := by rw [rpow_three_mul hR]
          _ = _ := by push_cast at hexp ⊢; rw [hexp]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (rpow_mul_bounded_le_of_nonpos hR1 he (sq_nonneg X) (pow_le_pow_left₀ hX_nn hX_le 2))
        (by positivity)
    have hsq0_bd : ∀ {C a d e X : ℝ}, 0 ≤ C → 0 ≤ X → X ≤ M → e ≤ 0 → a * 2 + (-d) = e →
        C * (R ^ a * X) ^ 2 * 2 ^ d * R ^ (-d) ≤ C * 2 ^ d * M ^ 2 := by
      intro C a d e X hC hX_nn hX_le he hexp
      simpa using hsq_bd (c := 0) (e := _) hC hX_nn hX_le he (by linarith)
    rw [Fin.sum_univ_seven]; dsimp [B₁₂, α₁₂, A₁₂]
    have ht0 : C_ε1 * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (6 / p - 1) * R ^ (-(6 / p - 1)) ≤ C_ε1 * 2 ^ (6 / p - 1) * M ^ 2 := by
      rw [lpNorm_u_eq_rpow_annularX (α := α) hR u]
      exact hsq0_bd (e := 1 - 6 / p + 2 * α) hCε1.le hX0 hX (exp_J1_u_nonpos hp1 hp3 hα) (by ring)
    have ht1 : C_1 * R ^ (3 - 6 / p) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (2 : ℝ) * R ^ (-(2 : ℝ)) ≤ C_1 * 2 ^ (2 : ℝ) * M ^ 2 := by
      rw [lpNorm_u_eq_rpow_annularX (α := α) hR u]
      exact hsq_bd (c := 3 - 6 / p) (e := 1 - 6 / p + 2 * α)
        hC1.le hX0 hX (exp_J1_u_nonpos hp1 hp3 hα) (by ring)
    have ht2 : C_δ1 * lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (6 / q - 1) * R ^ (-(6 / q - 1)) ≤ C_δ1 * 2 ^ (6 / q - 1) * M ^ 2 := by
      rw [lpNorm_v_eq_rpow_annularY (β := β) hR v]
      exact hsq0_bd (e := 1 - 6 / q + 2 * β) hCδ1.le hY0 hY (exp_J1_qr_nonpos hβ) (by ring)
    have ht3 : C_1 * R ^ (3 - 6 / q) *
        lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (2 : ℝ) * R ^ (-(2 : ℝ)) ≤ C_1 * 2 ^ (2 : ℝ) * M ^ 2 := by
      rw [lpNorm_v_eq_rpow_annularY (β := β) hR v]
      exact hsq_bd (c := 3 - 6 / q) (e := 1 - 6 / q + 2 * β)
        hC1.le hY0 hY (exp_J1_qr_nonpos hβ) (by ring)
    have ht4 : C_σ1 *
        lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (6 / r - 1) * R ^ (-(6 / r - 1)) ≤ C_σ1 * 2 ^ (6 / r - 1) * M ^ 2 := by
      rw [lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ]
      exact hsq0_bd (e := 1 - 6 / r + 2 * γ) hCσ1.le hZ0 hZ (exp_J1_qr_nonpos hγ) (by ring)
    have ht5 : C_1 * R ^ (3 - 6 / r) *
        lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet R (2 * R))) ^ 2 *
        2 ^ (2 : ℝ) * R ^ (-(2 : ℝ)) ≤ C_1 * 2 ^ (2 : ℝ) * M ^ 2 := by
      rw [lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ]
      exact hsq_bd (c := 3 - 6 / r) (e := 1 - 6 / r + 2 * γ)
        hC1.le hZ0 hZ (exp_J1_qr_nonpos hγ) (by ring)
    have ht6 : C_ε2 *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
          (3 * p / (2 * p - 3)) *
        2 ^ ((6 - p) / (2 * p - 3)) * R ^ (-((6 - p) / (2 * p - 3))) ≤
        C_ε2 * 2 ^ ((6 - p) / (2 * p - 3)) * M ^ (3 * p / (2 * p - 3)) := by
      rw [lpNorm_u_rpow_eq (α := α) hR u,
        rpow_prod_one_rpow_neg_eq hR
          (e := -((6 - p) / (2 * p - 3)) + (3 * p / (2 * p - 3)) * α) (by ring)]
      exact mul_le_mul_of_nonneg_left
        (rpow_mul_bounded_le_of_nonpos hR1 (exp_J2_stage1_nonpos hp1 hα)
          (Real.rpow_nonneg hX0 _) (Real.rpow_le_rpow hX0 hX (by positivity))) (by positivity)
    linarith

/-- Shared Stage 1 bound for `J₃` and `J₄` across `q < 2p'` and `2p' ≤ q`. -/
private lemma exists_termJ34_stage1_abstract
    {u : Euc3 → Euc3} {p q α β M : ℝ} {F Z : ℝ → ℝ}
    (hp1 : 3 / 2 < p) (hq1 : 1 ≤ q) (hM : 0 < M)
    (hF_eq : ∀ {R : ℝ}, 0 < R → F R = R ^ β * Z R)
    (hZ_nn : ∀ {R : ℝ}, 0 ≤ R → 0 ≤ Z R)
    (hcond :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2)) :
    ∃ (α₀ : ℝ) (A₀ : ℝ → ℝ) (B₀ : ℝ),
      0 ≤ α₀ ∧ 0 ≤ B₀ ∧ (∀ {R : ℝ}, 0 < R → 0 ≤ A₀ R) ∧
      (∀ {R : ℝ}, 0 < R →
        (q < 2 * conjExp p →
          α₀ = (6 - q) * conjExp p / ((3 - conjExp p) * q) ∧
          A₀ R = lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
            ((6 - q) * conjExp p / ((3 - conjExp p) * q)) * F R ^ 2) ∧
        (2 * conjExp p ≤ q →
          α₀ = 1 ∧
            A₀ R = R ^ (3 - 3 / p - 6 / q) * F R ^ 2 *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))))) ∧
      (∀ {R : ℝ}, 1 ≤ R → annularX α p R u ≤ M → Z R ≤ M → A₀ R * 2 ^ α₀ * R ^ (-α₀) ≤ B₀) := by
  have hp_sub : 0 < p - 1 := by linarith
  have hp' : conjExp p = p / (p - 1) := conjExp_def p
  have hp'3 : conjExp p < 3 := by rw [hp', div_lt_iff₀ hp_sub]; linarith
  have hp'0 : 0 < conjExp p := by rw [hp']; positivity
  rcases hcond with ⟨hq2, hrel⟩ | ⟨hq2, hrel⟩
  · let a : ℝ := (6 - q) * conjExp p / ((3 - conjExp p) * q)
    have h6q : 0 < 6 - q := by linarith
    have h3p' : 0 < 3 - conjExp p := by linarith
    have hq0 : 0 < q := by linarith
    have ha_pos : 0 < a := by dsimp [a]; positivity
    refine ⟨a,
      fun R ↦ lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ a * F R ^ 2,
      2 ^ a * (M ^ a * M ^ 2), ha_pos.le, by positivity,
      fun _ ↦ mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (sq_nonneg _),
      fun {_} _ ↦ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hge ↦ absurd hq2 (not_lt.mpr hge)⟩,
      fun {R} hR1 hX hZ ↦ ?_⟩
    have hR : 0 < R := by linarith
    have hX0 : 0 ≤ annularX α p R u := annularX_nonneg hR.le u
    have hZ0 : 0 ≤ Z R := hZ_nn hR.le
    dsimp only
    rw [lpNorm_u_rpow_eq (α := α) hR u, hF_eq hR, mul_pow, ← Real.rpow_mul_natCast hR.le,
      show (R ^ (α * a) * annularX α p R u ^ a) * (R ^ (β * (2 : ℕ)) * Z R ^ 2) *
        2 ^ a * R ^ (-a) =
        1 * 2 ^ a * (R ^ (-a + a * α + 2 * β) * (annularX α p R u ^ a * Z R ^ 2)) by
        simpa using rpow_prod_two_rpow_neg_eq (C := 1) hR (e := -a + a * α + 2 * β) (by ring),
      one_mul]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_bounded_le_of_nonpos hR1 (exp_J34_small_stage1_nonpos hp1 hq1 hq2 hrel)
        (mul_nonneg (Real.rpow_nonneg hX0 _) (sq_nonneg _))
        (mul_le_mul (Real.rpow_le_rpow hX0 hX ha_pos.le) (pow_le_pow_left₀ hZ0 hZ 2)
          (sq_nonneg _) (Real.rpow_nonneg hM.le a))) (by positivity)
  · refine ⟨1, fun R ↦ R ^ (3 - 3 / p - 6 / q) * F R ^ 2 *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))),
      2 ^ (1 : ℝ) * (M ^ 2 * M), zero_le_one, by positivity,
      fun hR ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _)) lpNorm_nonneg,
      fun {_} _ ↦ ⟨fun hlt ↦ absurd hlt (not_lt.mpr hq2), fun _ ↦ ⟨rfl, rfl⟩⟩,
      fun {R} hR1 hX hZ ↦ ?_⟩
    have hR : 0 < R := by linarith
    have hX0 : 0 ≤ annularX α p R u := annularX_nonneg hR.le u
    have hZ0 : 0 ≤ Z R := hZ_nn hR.le
    dsimp only
    rw [lpNorm_u_eq_rpow_annularX (α := α) hR u, hF_eq hR, mul_pow, ← Real.rpow_mul_natCast hR.le,
      ← one_mul (R ^ (3 - 3 / p - 6 / q)),
      rpow_prod_three_rpow_neg_eq (C := 1) hR (e := 2 - 3 / p - 6 / q + α + 2 * β)
        (by push_cast; ring), one_mul]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_bounded_le_of_nonpos hR1 (exp_J34_large_neg hrel).le
        (mul_nonneg (sq_nonneg _) hX0)
        (mul_le_mul (pow_le_pow_left₀ hZ0 hZ 2) hX hX0 (sq_nonneg _))) (by positivity)

private lemma exists_termJ3_stage1_bound
    {u v : Euc3 → Euc3} {p q α β C_bog δ M : ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hq1 : 1 ≤ q) (hCbog : 0 < C_bog) (hδ : 0 < δ) (hM : 0 < M)
    (hJ3_cond :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2)) :
    ∃ (α₃ : ℝ) (A₃ : ℝ → ℝ) (B₃ : ℝ),
      0 ≤ α₃ ∧ 0 ≤ B₃ ∧ (∀ {R : ℝ}, 0 < R → 0 ≤ A₃ R) ∧
      (∀ {R s t : ℝ} {w : Euc3 → Euc3},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → ContDiff ℝ 1 w →
        lpNorm (fderiv ℝ w) (ENNReal.ofReal p) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
          (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
        termJ3 s t u v w ≤
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 + A₃ R / (t - s) ^ α₃) ∧
      (∀ {R : ℝ}, 1 ≤ R → annularX α p R u ≤ M → annularY β q R v ≤ M →
        A₃ R * 2 ^ α₃ * R ^ (-α₃) ≤ B₃) := by
  obtain ⟨α₃, A₀, B₀, hα₃, hB₀, hA₀, hform, hbdd⟩ := exists_termJ34_stage1_abstract
    (u := u) (F := fun R ↦ lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))))
    (Z := fun R ↦ annularY β q R v) hp1 hq1 hM
    (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v) (fun hR ↦ annularY_nonneg hR v) hJ3_cond
  rcases hJ3_cond with ⟨hq2, _⟩ | ⟨hq2, _⟩
  · obtain ⟨C_δ, hC_δ, hJ3⟩ := exists_termJ3_le_young hp1 (by linarith) hq1 hq2 hCbog hδ
    refine ⟨α₃, fun R ↦ C_δ * A₀ R, C_δ * B₀, hα₃, by positivity,
      fun hR ↦ mul_nonneg hC_δ.le (hA₀ hR),
      fun {R s t w} hR hs hst ht hu hv hw_cd hw_bd ↦ by
        obtain ⟨hαeq, hAeq⟩ := (hform hR).1 hq2
        have est := hJ3 hR hs hst ht hu hv hw_cd hw_bd
        dsimp only; rw [hAeq, hαeq]
        simp only [mul_div_right_comm, mul_assoc] at est ⊢; exact est,
      fun hR1 hX hY ↦ mul_rpow_le_of_le hC_δ.le (hbdd hR1 hX hY)⟩
  · obtain ⟨C, hC, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 (by linarith) hq2 hCbog
    obtain ⟨hαeq, _⟩ := (hform one_pos).2 hq2; rw [hαeq] at hbdd
    refine ⟨1, fun R ↦ C * A₀ R, C * B₀, zero_le_one, by positivity,
      fun hR ↦ mul_nonneg hC.le (hA₀ hR),
      fun {R s t w} hR hs hst ht hu hv hw_cd hw_bd ↦ by
        obtain ⟨_, hAeq⟩ := (hform hR).2 hq2
        have est := hJ3 hR hs hst ht hu hv hw_cd hw_bd
        dsimp only; rw [hAeq, Real.rpow_one]
        simp only [mul_div_right_comm, mul_assoc] at est ⊢
        have hnonneg : 0 ≤ δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 := by positivity
        linarith,
      fun hR1 hX hY ↦ mul_rpow_le_of_le hC.le (hbdd hR1 hX hY)⟩

private lemma exists_termJ4_stage1_bound
    {u : Euc3 → Euc3} {θ : Euc3 → ℝ} {p r α γ σ M : ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hr1 : 1 ≤ r) (hσ : 0 < σ) (hM : 0 < M)
    (hJ4_cond :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2)) :
    ∃ (α₄ : ℝ) (A₄ : ℝ → ℝ) (B₄ : ℝ),
      0 ≤ α₄ ∧ 0 ≤ B₄ ∧ (∀ {R : ℝ}, 0 < R → 0 ≤ A₄ R) ∧
      (∀ {R s t : ℝ}, 0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous θ →
        termJ4 R s t u θ ≤
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
            A₄ R / (t - s) ^ α₄) ∧
      (∀ {R : ℝ}, 1 ≤ R → annularX α p R u ≤ M → annularZBar γ r R θ ≤ M →
        A₄ R * 2 ^ α₄ * R ^ (-α₄) ≤ B₄) := by
  obtain ⟨α₄, A₀, B₀, hα₄, hB₀, hA₀, hform, hbdd⟩ := exists_termJ34_stage1_abstract
    (u := u) (F := fun R ↦ lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
      (volume.restrict (annulusSet R (2 * R))))
    (Z := fun R ↦ annularZBar γ r R θ) hp1 hr1 hM
    (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
    (fun hR ↦ annularZBar_nonneg hR θ) hJ4_cond
  rcases hJ4_cond with ⟨hr2, _⟩ | ⟨hr2, _⟩
  · obtain ⟨C_σ, hC_σ, hJ4⟩ := exists_termJ4_le_young hp1 (by linarith) hr1 hr2 hσ
    refine ⟨α₄, fun R ↦ C_σ * A₀ R, C_σ * B₀, hα₄, by positivity,
      fun hR ↦ mul_nonneg hC_σ.le (hA₀ hR),
      fun {R s t} hR hs hst ht hu hθ ↦ by
        obtain ⟨hαeq, hAeq⟩ := (hform hR).1 hr2
        have est := hJ4 hR hs hst ht hu hθ
        dsimp only; rw [hAeq, hαeq]
        simp only [mul_div_right_comm, mul_assoc] at est ⊢; exact est,
      fun hR1 hX hZ ↦ mul_rpow_le_of_le hC_σ.le (hbdd hR1 hX hZ)⟩
  · obtain ⟨C, hC, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 (by linarith) hr2
    obtain ⟨hαeq, _⟩ := (hform one_pos).2 hr2; rw [hαeq] at hbdd
    refine ⟨1, fun R ↦ C * A₀ R, C * B₀, zero_le_one, by positivity,
      fun hR ↦ mul_nonneg hC.le (hA₀ hR),
      fun {R s t} hR hs hst ht hu hθ ↦ by
        obtain ⟨_, hAeq⟩ := (hform hR).2 hr2
        have est := hJ4 hR hs hst ht hu hθ
        dsimp only; rw [hAeq, Real.rpow_one]
        simp only [mul_div_right_comm, mul_assoc] at est ⊢
        have hnonneg : 0 ≤ σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6
            (volume.restrict (annulusSet R t)) ^ 2 := by positivity
        linarith,
      fun hR1 hX hZ ↦ mul_rpow_le_of_le hC.le (hbdd hR1 hX hZ)⟩

private lemma exists_termJ5_stage1_bound
    {v : Euc3 → Euc3} {θ : Euc3 → ℝ} {q r β γ δ σ M : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hM : 0 < M)
    (hJ5_cond :
      (1 ≤ q ∧ q < 2 ∧ 1 ≤ r ∧ r < 2 ∧
        (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (1 ≤ q ∧ q < 2 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 1 ≤ r ∧ r < 2 ∧
        β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        β + γ < 3 / q + 3 / r - 2)) :
    ∃ (α₅ : ℝ) (A₅ : ℝ → ℝ) (B₅ : ℝ),
      0 ≤ α₅ ∧ 0 ≤ B₅ ∧ (∀ {R : ℝ}, 0 < R → 0 ≤ A₅ R) ∧
      (∀ {R s t : ℝ}, 0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          A₅ R / (t - s) ^ α₅) ∧
      (∀ {R : ℝ}, 1 ≤ R → annularY β q R v ≤ M → annularZBar γ r R θ ≤ M →
        A₅ R * 2 ^ α₅ * R ^ (-α₅) ≤ B₅) := by
  have hasym : ∀ {q₀ r₀ β₀ γ₀ : ℝ} {F₁ F₂ Z₁ Z₂ : ℝ → ℝ},
      1 ≤ q₀ → q₀ < 2 → 2 ≤ r₀ →
      (2 * q₀ / (6 - q₀)) * β₀ + γ₀ ≤ (6 - r₀) / (2 * r₀) →
      (∀ {R : ℝ}, 0 < R → 0 ≤ F₁ R) → (∀ {R : ℝ}, 0 < R → 0 ≤ F₂ R) →
      (∀ {R : ℝ}, 0 < R → F₁ R = R ^ β₀ * Z₁ R) → (∀ {R : ℝ}, 0 < R → F₂ R = R ^ γ₀ * Z₂ R) →
      (∀ {R : ℝ}, 0 ≤ R → 0 ≤ Z₁ R) → (∀ {R : ℝ}, 0 ≤ R → 0 ≤ Z₂ R) →
      ∃ (A₀ : ℝ → ℝ) (B₀ : ℝ),
        0 ≤ 2 * (6 - q₀) / (6 + q₀) ∧ 0 ≤ B₀ ∧ (∀ {R : ℝ}, 0 < R → 0 ≤ A₀ R) ∧
        (∀ {R : ℝ}, 0 < R →
          A₀ R = R ^ (3 * (r₀ - 2) * (6 - q₀) / (r₀ * (6 + q₀))) *
            F₁ R ^ (4 * q₀ / (6 + q₀)) * F₂ R ^ (2 * (6 - q₀) / (6 + q₀))) ∧
        (∀ {R : ℝ}, 1 ≤ R → Z₁ R ≤ M → Z₂ R ≤ M →
          A₀ R * 2 ^ (2 * (6 - q₀) / (6 + q₀)) * R ^ (-(2 * (6 - q₀) / (6 + q₀))) ≤ B₀) := by
    intro q₀ r₀ β₀ γ₀ F₁ F₂ Z₁ Z₂ hq1' hq2' hr1' hrel' hF1_nn hF2_nn hF1_eq hF2_eq hZ1_nn hZ2_nn
    have h6q : 0 < 6 - q₀ := by linarith
    have h6pq : 0 < 6 + q₀ := by linarith
    have hr_sub : 0 ≤ r₀ - 2 := by linarith
    have hr_pos : 0 < r₀ := by linarith
    let a : ℝ := 2 * (6 - q₀) / (6 + q₀)
    let b1 : ℝ := 4 * q₀ / (6 + q₀)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
    refine ⟨fun R ↦ R ^ (3 * (r₀ - 2) * (6 - q₀) / (r₀ * (6 + q₀))) *
      F₁ R ^ b1 * F₂ R ^ a, 2 ^ a * (M ^ b1 * M ^ a), ha_pos.le, by positivity,
      fun hR ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _)
        (Real.rpow_nonneg (hF1_nn hR) _)) (Real.rpow_nonneg (hF2_nn hR) _),
      fun {_} _ ↦ rfl, fun {R} hR1 hZ1 hZ2 ↦ ?_⟩
    have hR : 0 < R := by linarith
    have hZ10 : 0 ≤ Z₁ R := hZ1_nn hR.le
    have hZ20 : 0 ≤ Z₂ R := hZ2_nn hR.le
    dsimp only
    rw [hF1_eq hR, Real.mul_rpow (Real.rpow_nonneg hR.le _) hZ10, ← Real.rpow_mul hR.le,
      hF2_eq hR, Real.mul_rpow (Real.rpow_nonneg hR.le _) hZ20, ← Real.rpow_mul hR.le,
      ← one_mul (R ^ (3 * (r₀ - 2) * (6 - q₀) / (r₀ * (6 + q₀)))),
      rpow_prod_three_rpow_neg_eq (C := 1) hR
        (e := -a + 3 * (r₀ - 2) * (6 - q₀) / (r₀ * (6 + q₀)) + b1 * β₀ + a * γ₀) (by ring),
      one_mul]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_bounded_le_of_nonpos hR1 (exp_J5_lt_ge_stage1_nonpos hq1' hq2' hr1' hrel')
        (mul_nonneg (Real.rpow_nonneg hZ10 _) (Real.rpow_nonneg hZ20 _))
        (mul_le_mul (Real.rpow_le_rpow hZ10 hZ1 hb1) (Real.rpow_le_rpow hZ20 hZ2 ha_pos.le)
          (Real.rpow_nonneg hZ20 _) (Real.rpow_nonneg hM.le b1))) (by positivity)
  rcases hJ5_cond with ⟨hq1, hq2, hr1, hr2, hrel⟩ | ⟨hq1, hq2, hr1, hr6, hrel⟩ |
      ⟨hq1, hq6, hr1, hr2, hrel⟩ | ⟨hq1, hq6, hr1, hr6, hrel⟩
  · obtain ⟨C_ds, hC_ds, hJ5⟩ := exists_termJ5_le_young_lt_two hq1 hq2 hr1 hr2 hδ hσ
    let D : ℝ := q * (6 - r) + r * (6 - q)
    have h6q : 0 < 6 - q := by linarith
    have h6r : 0 < 6 - r := by linarith
    have hD : 0 < D := by dsimp [D]; positivity
    let a : ℝ := (6 - q) * (6 - r) / D
    let b1 : ℝ := 2 * q * (6 - r) / D
    let b2 : ℝ := 2 * r * (6 - q) / D
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
    have hb2 : 0 ≤ b2 := by dsimp [b2]; positivity
    refine ⟨a, fun R ↦ C_ds *
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ b1 *
      lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) ^ b2,
      C_ds * 2 ^ a * (M ^ b1 * M ^ b2), ha_pos.le, by positivity,
      fun {_} _ ↦ mul_nonneg (mul_nonneg hC_ds.le (Real.rpow_nonneg lpNorm_nonneg _))
        (Real.rpow_nonneg lpNorm_nonneg _),
      fun {R s t} hR hs hst ht hv hθ ↦ by
        have b := hJ5 hR hs hst ht hv hθ; dsimp only [a, b1, b2]
        simp only [mul_div_right_comm] at b ⊢; exact b,
      fun {R} hR1 hY hZ ↦ ?_⟩
    have hR : 0 < R := by linarith
    have hY0 : 0 ≤ annularY β q R v := annularY_nonneg hR.le v
    have hZ0 : 0 ≤ annularZBar γ r R θ := annularZBar_nonneg hR.le θ
    dsimp only
    rw [lpNorm_v_rpow_eq (β := β) hR v, lpNorm_theta_sub_rpow_eq (γ := γ) hR θ,
      rpow_prod_two_rpow_neg_eq hR (e := -a + b1 * β + b2 * γ) (by ring)]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_bounded_le_of_nonpos hR1 (exp_J5_lt_lt_stage1_nonpos hq1 hq2 hr1 hr2 hrel)
        (mul_nonneg (Real.rpow_nonneg hY0 _) (Real.rpow_nonneg hZ0 _))
        (mul_le_mul (Real.rpow_le_rpow hY0 hY hb1) (Real.rpow_le_rpow hZ0 hZ hb2)
          (Real.rpow_nonneg hZ0 _) (Real.rpow_nonneg hM.le b1))) (by positivity)
  · obtain ⟨C_δ, hC_δ, hJ5⟩ := exists_termJ5_le_young_left hq1 hq2 hr1 hr6 hδ
    obtain ⟨A₀, B₀, hα₀, hB₀, hA₀, hform, hbdd⟩ := hasym hq1 hq2 hr1 hrel
      (fun {_} _ ↦ lpNorm_nonneg) (fun {_} _ ↦ lpNorm_nonneg)
      (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v)
      (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
      (fun hR ↦ annularY_nonneg hR v) (fun hR ↦ annularZBar_nonneg hR θ)
    refine ⟨2 * (6 - q) / (6 + q), fun R ↦ C_δ * A₀ R, C_δ * B₀, hα₀, by positivity,
      fun hR ↦ mul_nonneg hC_δ.le (hA₀ hR),
      fun {R s t} hR hs hst ht hv hθ ↦ by
        have b := hJ5 hR hs hst ht hv hθ; dsimp only; rw [hform hR]
        simp only [mul_div_right_comm] at b ⊢
        have hnonneg : 0 ≤ σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6
            (volume.restrict (annulusSet R t)) ^ 2 := by positivity
        linarith,
      fun hR1 hY hZ ↦ mul_rpow_le_of_le hC_δ.le (hbdd hR1 hY hZ)⟩
  · obtain ⟨C_σ, hC_σ, hJ5⟩ := exists_termJ5_le_young_right hq1 hq6 hr1 hr2 hσ
    obtain ⟨A₀, B₀, hα₀, hB₀, hA₀, hform, hbdd⟩ :=
      hasym hr1 hr2 hq1 (by rw [add_comm]; exact hrel)
        (fun {_} _ ↦ lpNorm_nonneg) (fun {_} _ ↦ lpNorm_nonneg)
        (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
        (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v)
        (fun hR ↦ annularZBar_nonneg hR θ) (fun hR ↦ annularY_nonneg hR v)
    refine ⟨2 * (6 - r) / (6 + r), fun R ↦ C_σ * A₀ R, C_σ * B₀, hα₀, by positivity,
      fun hR ↦ mul_nonneg hC_σ.le (hA₀ hR),
      fun {R s t} hR hs hst ht hv hθ ↦ by
        have b := hJ5 hR hs hst ht hv hθ; dsimp only; rw [hform hR]
        simp only [mul_div_right_comm] at b ⊢
        have hnonneg : 0 ≤ δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 := by positivity
        linarith,
      fun hR1 hY hZ ↦ mul_rpow_le_of_le hC_σ.le (hbdd hR1 hZ hY)⟩
  · obtain ⟨C, hC, hJ5⟩ := exists_termJ5_le_of_ge_two hq1 hq6 hr1 hr6
    refine ⟨1, fun R ↦ C * R ^ (3 * (1 - 1 / q - 1 / r)) *
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) *
      lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))),
      C * 2 ^ (1 : ℝ) * (M * M), zero_le_one, by positivity,
      fun hR ↦ mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
        lpNorm_nonneg) lpNorm_nonneg,
      fun {R s t} hR hs hst ht hv hθ ↦ ?_, fun {R} hR1 hY hZ ↦ ?_⟩
    · have b := hJ5 hR hs hst ht hv hθ; simp only [Real.rpow_one, mul_div_eq_div_mul]
      have hd : 0 ≤ δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 := by positivity
      have hs' : 0 ≤ σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6
          (volume.restrict (annulusSet R t)) ^ 2 := by positivity
      linarith
    · have hR : 0 < R := by linarith
      have hY0 : 0 ≤ annularY β q R v := annularY_nonneg hR.le v
      have hZ0 : 0 ≤ annularZBar γ r R θ := annularZBar_nonneg hR.le θ
      dsimp only
      rw [lpNorm_v_eq_rpow_annularY (β := β) hR v,
        lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ,
        rpow_prod_three_rpow_neg_eq hR (e := -1 + 3 * (1 - 1 / q - 1 / r) + β + γ) (by ring)]
      exact mul_le_mul_of_nonneg_left
        (rpow_mul_bounded_le_of_nonpos hR1 (exp_J5_ge_ge_neg hrel).le
          (mul_nonneg hY0 hZ0) (mul_le_mul hY hZ hZ0 hM.le)) (by positivity)

private lemma isRegimeA10To17_to_J345 {p q r α β γ : ℝ} (hA : IsRegimeA10To17 p q r α β γ) :
    ((q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2)) ∧
    ((r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2)) ∧
    ((1 ≤ q ∧ q < 2 ∧ 1 ≤ r ∧ r < 2 ∧
        (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (1 ≤ q ∧ q < 2 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 1 ≤ r ∧ r < 2 ∧
        β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        β + γ < 3 / q + 3 / r - 2)) := by
  have two_conjExp_bounds : ∀ {p : ℝ}, 3 / 2 < p → 2 < 2 * conjExp p ∧ 2 * conjExp p < 6 :=
    fun {p} hp1 ↦ by
      rw [conjExp_def]; have hp_sub : 0 < p - 1 := by linarith
      have h1 : 1 < p / (p - 1) := (one_lt_div hp_sub).2 (by linarith)
      have h2 : p / (p - 1) < 3 := (div_lt_iff₀ hp_sub).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
  rcases hA with ⟨hp, hq, hr, h1, h2, h3⟩ | ⟨hp, hq, hr, h1, h2, h3⟩ |
      ⟨hp, hq, hr, h1, h2, h3⟩ | ⟨hp, hq, hr, h1, h2, h3⟩ |
      ⟨hp, hq, hr, h1, h2, h3⟩ | ⟨hp, hq, hr, h1, h2, h3⟩ |
      ⟨hp, hq, hr, h1, h2, h3⟩ | ⟨hp, hq, hr, h1, h2, h3⟩ <;>
    obtain ⟨h2p', h2p'_lt6⟩ := two_conjExp_bounds hp.1
  · exact ⟨Or.inl ⟨by linarith [hq.2], h1⟩, Or.inl ⟨by linarith [hr.2], h2⟩,
      Or.inl ⟨hq.1, hq.2, hr.1, hr.2, h3⟩⟩
  · exact ⟨Or.inl ⟨by linarith [hq.2], h1⟩, Or.inl ⟨hr.2, h2⟩,
      Or.inr (Or.inl ⟨hq.1, hq.2, hr.1, by linarith [hr.2], h3⟩)⟩
  · exact ⟨Or.inl ⟨by linarith [hq.2], h1⟩, Or.inr ⟨hr.1, h2⟩,
      Or.inr (Or.inl ⟨hq.1, hq.2, by linarith [hr.1], hr.2, h3⟩)⟩
  · exact ⟨Or.inl ⟨hq.2, h1⟩, Or.inl ⟨by linarith [hr.2], h2⟩,
      Or.inr (Or.inr (Or.inl ⟨hq.1, by linarith [hq.2], hr.1, hr.2, h3⟩))⟩
  · exact ⟨Or.inl ⟨hq.2, h1⟩, Or.inl ⟨hr.2, h2⟩,
      Or.inr (Or.inr (Or.inr ⟨hq.1, by linarith [hq.2], hr.1, by linarith [hr.2], h3⟩))⟩
  · exact ⟨Or.inl ⟨hq.2, h1⟩, Or.inr ⟨hr.1, h2⟩,
      Or.inr (Or.inr (Or.inr ⟨hq.1, by linarith [hq.2], by linarith [hr.1], hr.2, h3⟩))⟩
  · exact ⟨Or.inr ⟨hq.1, h1⟩, Or.inl ⟨by linarith [hr.2], h2⟩,
      Or.inr (Or.inr (Or.inl ⟨by linarith [hq.1], hq.2, hr.1, hr.2, h3⟩))⟩
  · exact ⟨Or.inr ⟨hq.1, h1⟩, Or.inl ⟨hr.2, h2⟩,
      Or.inr (Or.inr (Or.inr ⟨by linarith [hq.1], hq.2, hr.1, by linarith [hr.2], h3⟩))⟩

/-! ## Modular Stage 2 Asymptotic Vanishing Bounds for $J_1 + J_2$, $J_3$, $J_4$, $J_5$ -/

private lemma exists_termJ12_stage2_bound
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} {p α M : ℝ} {R : ℕ → ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hα : α ≤ 2 / p - 1 / 3)
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v) (hθ_cd : ContDiff ℝ 1 θ)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M)
    (hu6_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm u 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hv6_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hgθ2_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0)) :
    ∃ G₁₂ : ℝ → ℝ,
      (∀ j, termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ +
        termJ2 (R j) (3 * R j / 2) (2 * R j) u ≤ G₁₂ (R j)) ∧
      Filter.Tendsto (fun j ↦ G₁₂ (R j)) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁, hJ1⟩ := exists_termJ1_le_l6
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hCPS : 0 < C_PS := poincareSobolevShell3Const_pos 2
  let G₁₂ : ℝ → ℝ := fun r ↦
    4 * C₁ * (lpNorm u 6 (volume.restrict (annulusSet r (2 * r))) ^ 2 +
      lpNorm v 6 (volume.restrict (annulusSet r (2 * r))) ^ 2 +
      (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r)))) ^ 2) +
    2 * r ^ (-1 + (3 * p / (6 - p)) * α) * annularX α p r u ^ (3 * p / (6 - p)) *
      lpNorm u 6 (volume.restrict (annulusSet r (2 * r))) ^ ((18 - 6 * p) / (6 - p))
  refine ⟨G₁₂, fun j ↦ ?_, ?_⟩
  · have hR : 0 < R j := hR_pos j
    have b1 := hJ1 hR le_rfl (by linarith) le_rfl hu_cd.continuous hv_cd.continuous hθ_cd.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [show C₁ * R j ^ 2 / (2 * R j - 3 * R j / 2) ^ 2 = 4 * C₁ by
      rw [hsub]; field_simp [hR.ne']; norm_num] at b1
    have hps_sq : lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 ≤
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hR hθ_cd) 2
    have hsum_le : lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 ≤
        lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 := by
      linarith
    have b1' := b1.trans (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) hC₁.le))
    have b2 := termJ2_le_of_lt_three (by linarith) hp3 hR le_rfl (by linarith) le_rfl
      hu_cd.continuous
    rw [show 1 / (2 * R j - 3 * R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
        rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
      lpNorm_u_rpow_eq (α := α) hR u] at b2
    have hrew : 2 * R j ^ (-(1 : ℝ)) *
        (R j ^ (α * (3 * p / (6 - p))) * annularX α p (R j) u ^ (3 * p / (6 - p))) *
        lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ ((18 - 6 * p) / (6 - p)) =
        2 * R j ^ (-1 + (3 * p / (6 - p)) * α) * annularX α p (R j) u ^ (3 * p / (6 - p)) *
          lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^
            ((18 - 6 * p) / (6 - p)) := by
      have hadd : -(1 : ℝ) + α * (3 * p / (6 - p)) = -1 + (3 * p / (6 - p)) * α := by ring
      calc _ = 2 * (R j ^ (-(1 : ℝ)) * R j ^ (α * (3 * p / (6 - p)))) *
              annularX α p (R j) u ^ (3 * p / (6 - p)) *
              lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^
                ((18 - 6 * p) / (6 - p)) := by ring
        _ = _ := by rw [← Real.rpow_add hR, hadd]
    rw [hrew] at b2; dsimp [G₁₂]; linarith
  · have hu6_seq := hu6_lim.comp hR_top
    have h1 := (((hu6_seq.pow 2).add ((hv6_lim.comp hR_top).pow 2)).add
      (((hgθ2_lim.comp hR_top).const_mul C_PS).pow 2)).const_mul (4 * C₁)
    simp only [zero_pow two_ne_zero, add_zero, mul_zero] at h1
    have h6p : 0 < 6 - p := by linarith
    have h2 := (tendsto_rpow_le_zero_mul_bounded_mul_zero hR_pos hR_top
      (exp_J2_stage2_nonpos hp1 hp3 hα)
      (fun j ↦ Real.rpow_nonneg (annularX_nonneg (hR_pos j).le u) _)
      (fun j ↦ Real.rpow_le_rpow (annularX_nonneg (hR_pos j).le u) (hX_bdd j)
        (z := 3 * p / (6 - p)) (by positivity))
      (fun _ ↦ Real.rpow_nonneg lpNorm_nonneg _)
      (tendsto_lpNorm_rpow_zero (div_pos (sub_pos.mpr (by linarith : 6 * p < 18)) h6p) hu6_seq)
      ).const_mul 2
    simp only [mul_zero] at h2
    have hsum := h1.add h2; simp only [add_zero] at hsum
    exact hsum.congr fun j ↦ by dsimp [G₁₂]; ring

/-- Shared Stage 2 asymptotic bound for `J₃` and `J₄` across `q < 2p'` and `2p' ≤ q`. -/
private lemma exists_termJ34_stage2_abstract
    {u : Euc3 → Euc3} {p q α β M : ℝ} {R : ℕ → ℝ} {F Z H : ℝ → ℝ}
    (hp1 : 3 / 2 < p) (_hp3 : p < 3) (hq1 : 1 ≤ q) (hM : 0 < M)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hZ_bdd : ∀ j, Z (R j) ≤ M)
    (hF_eq : ∀ {rad : ℝ}, 0 < rad → F rad = rad ^ β * Z rad)
    (hZ_nn : ∀ {rad : ℝ}, 0 ≤ rad → 0 ≤ Z rad)
    (hH_nn : ∀ {rad : ℝ}, 0 ≤ H rad) (hH_lim : Filter.Tendsto H Filter.atTop (nhds 0))
    (hcond :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2)) :
    ∃ G₀ : ℝ → ℝ,
      (∀ j : ℕ,
        (q < 2 * conjExp p →
          (1 / (2 * R j - 3 * R j / 2)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j))) *
            F (R j) ^ (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
            H (R j) ^ ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)) ≤ G₀ (R j)) ∧
        (2 * conjExp p ≤ q →
          (1 / (2 * R j - 3 * R j / 2)) *
            (R j ^ (3 - 3 / p - 6 / q) * F (R j) ^ 2 *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j)))) ≤
            G₀ (R j))) ∧
      Filter.Tendsto (fun j ↦ G₀ (R j)) Filter.atTop (nhds 0) := by
  have hp_sub : 0 < p - 1 := by linarith
  have hp' : conjExp p = p / (p - 1) := conjExp_def p
  have hp'3 : conjExp p < 3 := by rw [hp', div_lt_iff₀ hp_sub]; linarith
  have hp'0 : 0 < conjExp p := by rw [hp']; positivity
  rcases hcond with ⟨hq2, hrel⟩ | ⟨hq2, hrel⟩
  · let b : ℝ := 2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)
    let c : ℝ := (12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)
    have h6q : 0 < 6 - q := by linarith
    have h3p' : 0 < 3 - conjExp p := by linarith
    have hq0 : 0 < q := by linarith
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hc : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by positivity)
    let G₀ : ℝ → ℝ := fun rad ↦
      2 * 1 * rad ^ (-1 + α + b * β) * (annularX α p rad u * Z rad ^ b) * H rad ^ c
    refine ⟨G₀, fun j ↦ ⟨fun _ ↦ ?_, fun hge ↦ absurd hq2 (not_lt.mpr hge)⟩, ?_⟩
    · have hR : 0 < R j := hR_pos j
      have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      dsimp [G₀]
      rw [show 1 / (2 * R j - 3 * R j / 2) = 2 * 1 * R j ^ (-(1 : ℝ)) by
          rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
        lpNorm_u_eq_rpow_annularX (α := α) hR u, hF_eq hR,
        Real.mul_rpow (Real.rpow_nonneg hR.le _) (hZ_nn hR.le), ← Real.rpow_mul hR.le]
      exact (rpow_stage2_three_eq hR (e := -1 + α + b * β) (by ring)).le
    · have hcore := (tendsto_rpow_le_zero_mul_bounded_mul_zero hR_pos hR_top
        (exp_J34_small_stage2_nonpos hp1 hq1 hq2 hrel)
        (fun j ↦ mul_nonneg (annularX_nonneg (hR_pos j).le u)
          (Real.rpow_nonneg (hZ_nn (hR_pos j).le) _))
        (fun j ↦ mul_le_mul (hX_bdd j) (Real.rpow_le_rpow (hZ_nn (hR_pos j).le) (hZ_bdd j) hb)
          (Real.rpow_nonneg (hZ_nn (hR_pos j).le) _) hM.le)
        (fun _ ↦ Real.rpow_nonneg hH_nn _)
        (tendsto_lpNorm_rpow_zero hc (hH_lim.comp hR_top))).const_mul 2
      simp only [mul_zero] at hcore
      exact hcore.congr fun j ↦ by ring
  · let G₀ : ℝ → ℝ := fun rad ↦
      2 * (rad ^ (2 - 3 / p - 6 / q + α + 2 * β) * (Z rad ^ 2 * annularX α p rad u))
    refine ⟨G₀, fun j ↦ ⟨fun hlt ↦ absurd hlt (not_lt.mpr hq2), fun _ ↦ ?_⟩, ?_⟩
    · have hR : 0 < R j := hR_pos j
      have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      dsimp [G₀]
      rw [show 1 / (2 * R j - 3 * R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
          rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
        lpNorm_u_eq_rpow_annularX (α := α) hR u, hF_eq hR, mul_pow, ← Real.rpow_mul_natCast hR.le]
      have hexp : -(1 : ℝ) + (3 - 3 / p - 6 / q) + β * (2 : ℕ) + α =
          2 - 3 / p - 6 / q + α + 2 * β := by push_cast; ring
      have hrew : 2 * R j ^ (-(1 : ℝ)) *
          (R j ^ (3 - 3 / p - 6 / q) * (R j ^ (β * (2 : ℕ)) * Z (R j) ^ 2) *
            (R j ^ α * annularX α p (R j) u)) =
          2 * (R j ^ (2 - 3 / p - 6 / q + α + 2 * β) * (Z (R j) ^ 2 * annularX α p (R j) u)) := by
        calc _ = 2 * ((R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) * R j ^ (β * (2 : ℕ)) *
                R j ^ α) * (Z (R j) ^ 2 * annularX α p (R j) u)) := by ring
          _ = _ := by rw [rpow_four_mul hR, hexp]
      exact hrew.le
    · have hcore := tendsto_rpow_mul_bounded_zero hR_pos hR_top (exp_J34_large_neg hrel)
        (fun j ↦ mul_nonneg (sq_nonneg _) (annularX_nonneg (hR_pos j).le u))
        (fun j ↦ mul_le_mul (pow_le_pow_left₀ (hZ_nn (hR_pos j).le) (hZ_bdd j) 2)
          (hX_bdd j) (annularX_nonneg (hR_pos j).le u) (sq_nonneg M))
      simpa [G₀] using hcore.const_mul 2

private lemma exists_termJ3_stage2_bound
    {u v : Euc3 → Euc3} {p q α β C_bog M : ℝ} {R : ℕ → ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hq1 : 1 ≤ q) (hCbog : 0 < C_bog) (hM : 0 < M)
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hY_bdd : ∀ j, annularY β q (R j) v ≤ M)
    (hv6_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hJ3_cond :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2)) :
    ∃ G₃ : ℝ → ℝ,
      (∀ (j : ℕ) (w : Euc3 → Euc3), ContDiff ℝ 1 w →
        lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
            (volume.restrict (annulusSet (2 * (2 * R j) / 3) (2 * R j))) ≤
          (C_bog / (2 * R j - 3 * R j / 2)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (3 * R j / 2) (2 * R j))) →
        termJ3 (3 * R j / 2) (2 * R j) u v w ≤ G₃ (R j)) ∧
      Filter.Tendsto (fun j ↦ G₃ (R j)) Filter.atTop (nhds 0) := by
  obtain ⟨G₀, hG₀_le, hG₀_lim⟩ := exists_termJ34_stage2_abstract
    (u := u) (F := fun r ↦ lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet r (2 * r))))
    (Z := fun r ↦ annularY β q r v)
    (H := fun r ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r))))
    hp1 hp3 hq1 hM hR_pos hR_top hX_bdd hY_bdd
    (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v) (fun hR ↦ annularY_nonneg hR v)
    (fun {_} ↦ lpNorm_nonneg) hv6_lim hJ3_cond
  rcases hJ3_cond with ⟨hq2, _⟩ | ⟨hq2, _⟩
  · obtain ⟨C, hC, hJ3⟩ := exists_termJ3_le_interp hp1 (by linarith) hq1 hq2 hCbog
    refine ⟨fun r ↦ C * G₀ r, fun j w hw_cd hw_bd ↦ ?_, by simpa using hG₀_lim.const_mul C⟩
    have hR := hR_pos j
    have est := hJ3 hR le_rfl (by linarith) le_rfl hu_cd.continuous hv_cd.continuous hw_cd hw_bd
    rw [div_mul_three_eq] at est
    exact est.trans (mul_le_mul_of_nonneg_left ((hG₀_le j).1 hq2) hC.le)
  · obtain ⟨C, hC, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 (by linarith) hq2 hCbog
    refine ⟨fun r ↦ C * G₀ r, fun j w hw_cd hw_bd ↦ ?_, by simpa using hG₀_lim.const_mul C⟩
    have hR := hR_pos j
    have est := hJ3 hR le_rfl (by linarith) le_rfl hu_cd.continuous hv_cd.continuous hw_cd hw_bd
    rw [div_mul_three_comm] at est
    exact est.trans (mul_le_mul_of_nonneg_left ((hG₀_le j).2 hq2) hC.le)

private lemma exists_termJ4_stage2_bound
    {u : Euc3 → Euc3} {θ : Euc3 → ℝ} {p r α γ M : ℝ} {R : ℕ → ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hr1 : 1 ≤ r) (hM : 0 < M)
    (hu_cd : ContDiff ℝ 1 u) (hθ_cd : ContDiff ℝ 1 θ)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M)
    (hgθ2_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hJ4_cond :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2)) :
    ∃ G₄ : ℝ → ℝ,
      (∀ j : ℕ, termJ4 (R j) (3 * R j / 2) (2 * R j) u θ ≤ G₄ (R j)) ∧
      Filter.Tendsto (fun j ↦ G₄ (R j)) Filter.atTop (nhds 0) := by
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hCPS : 0 < C_PS := poincareSobolevShell3Const_pos 2
  obtain ⟨G₀, hG₀_le, hG₀_lim⟩ := exists_termJ34_stage2_abstract
    (u := u) (F := fun rad ↦ lpNorm (fun x ↦ θ x - thetaMean rad θ) (ENNReal.ofReal r)
      (volume.restrict (annulusSet rad (2 * rad))))
    (Z := fun rad ↦ annularZBar γ r rad θ)
    (H := fun rad ↦ C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet rad (2 * rad))))
    hp1 hp3 hr1 hM hR_pos hR_top hX_bdd hZ_bdd
    (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
    (fun hR ↦ annularZBar_nonneg hR θ)
    (fun {_} ↦ mul_nonneg hCPS.le lpNorm_nonneg)
    (by simpa using hgθ2_lim.const_mul C_PS) hJ4_cond
  rcases hJ4_cond with ⟨hr2, _⟩ | ⟨hr2, _⟩
  · have hp_sub : 0 < p - 1 := by linarith
    have hp' : conjExp p = p / (p - 1) := conjExp_def p
    have hp'3 : conjExp p < 3 := by rw [hp', div_lt_iff₀ hp_sub]; linarith
    have hp'0 : 0 < conjExp p := by rw [hp']; positivity
    let c : ℝ := (12 * conjExp p - 6 * r) / ((6 - r) * conjExp p)
    have h6r : 0 < 6 - r := by linarith
    have hc : 0 < c := by dsimp [c]; exact div_pos (by linarith) (mul_pos h6r hp'0)
    refine ⟨G₀, fun j ↦ ?_, hG₀_lim⟩
    have hR : 0 < R j := hR_pos j
    have est := termJ4_le_interp hp1 (by linarith) hr1 hr2 (u := u) (θ := θ)
      hR le_rfl (by linarith) le_rfl hu_cd.continuous hθ_cd.continuous
    have hps_pow := Real.rpow_le_rpow lpNorm_nonneg
      (lpNorm_sub_thetaMean_annulusSet_le hR hθ_cd) hc.le
    have hpref : 0 ≤ (1 / (2 * R j - 3 * R j / 2)) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j))) *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^
          (2 * (3 - conjExp p) * r / ((6 - r) * conjExp p)) :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr (by linarith)) lpNorm_nonneg)
        (Real.rpow_nonneg lpNorm_nonneg _)
    exact (est.trans (mul_le_mul_of_nonneg_left hps_pow hpref)).trans ((hG₀_le j).1 hr2)
  · obtain ⟨C, hC, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 (by linarith) hr2
    refine ⟨fun rad ↦ C * G₀ rad, fun j ↦ ?_, by simpa using hG₀_lim.const_mul C⟩
    have hR := hR_pos j
    have est := hJ4 hR le_rfl (by linarith) le_rfl hu_cd.continuous hθ_cd.continuous
    rw [div_mul_three_comm] at est
    exact est.trans (mul_le_mul_of_nonneg_left ((hG₀_le j).2 hr2) hC.le)

private lemma exists_termJ5_stage2_bound
    {v : Euc3 → Euc3} {θ : Euc3 → ℝ} {q r β γ M : ℝ} {R : ℕ → ℝ}
    (hM : 0 < M) (hv_cd : ContDiff ℝ 1 v) (hθ_cd : ContDiff ℝ 1 θ)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M) (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M)
    (hv6_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hgθ2_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hJ5_cond :
      (1 ≤ q ∧ q < 2 ∧ 1 ≤ r ∧ r < 2 ∧
        (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (1 ≤ q ∧ q < 2 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 1 ≤ r ∧ r < 2 ∧
        β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ q ≤ 6 ∧ 2 ≤ r ∧ r ≤ 6 ∧
        β + γ < 3 / q + 3 / r - 2)) :
    ∃ G₅ : ℝ → ℝ,
      (∀ j : ℕ, termJ5 (R j) (3 * R j / 2) (2 * R j) v θ ≤ G₅ (R j)) ∧
      Filter.Tendsto (fun j ↦ G₅ (R j)) Filter.atTop (nhds 0) := by
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hCPS : 0 < C_PS := poincareSobolevShell3Const_pos 2
  have hasym : ∀ {q₀ r₀ β₀ γ₀ : ℝ} {F₁ F₂ Z₁ Z₂ H₁ : ℝ → ℝ},
      1 ≤ q₀ → q₀ < 2 → 2 ≤ r₀ → (2 * q₀ / (6 - q₀)) * β₀ + γ₀ ≤ (6 - r₀) / (2 * r₀) →
      (∀ j, Z₁ (R j) ≤ M) → (∀ j, Z₂ (R j) ≤ M) →
      (∀ {rad : ℝ}, 0 < rad → F₁ rad = rad ^ β₀ * Z₁ rad) →
      (∀ {rad : ℝ}, 0 < rad → F₂ rad = rad ^ γ₀ * Z₂ rad) →
      (∀ {rad : ℝ}, 0 ≤ rad → 0 ≤ Z₁ rad) → (∀ {rad : ℝ}, 0 ≤ rad → 0 ≤ Z₂ rad) →
      (∀ {rad : ℝ}, 0 ≤ H₁ rad) → Filter.Tendsto H₁ Filter.atTop (nhds 0) →
      ∃ G₀ : ℝ → ℝ,
        (∀ j : ℕ,
          (1 / (2 * R j - 3 * R j / 2)) * R j ^ (3 * (1 / 2 - 1 / r₀)) *
            F₁ (R j) ^ (2 * q₀ / (6 - q₀)) * F₂ (R j) *
            H₁ (R j) ^ (3 * (2 - q₀) / (6 - q₀)) ≤ G₀ (R j)) ∧
        Filter.Tendsto (fun j ↦ G₀ (R j)) Filter.atTop (nhds 0) := by
    intro q₀ r₀ β₀ γ₀ F₁ F₂ Z₁ Z₂ H₁ hq1' hq2' hr1' hrel'
      hZ1_bdd hZ2_bdd hF1_eq hF2_eq hZ1_nn hZ2_nn hH1_nn hH1_lim
    have h6q : 0 < 6 - q₀ := by linarith
    have hq0 : 0 < q₀ := by linarith
    let b1 : ℝ := 2 * q₀ / (6 - q₀); let c1 : ℝ := 3 * (2 - q₀) / (6 - q₀)
    have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
    have hc1 : 0 < c1 := by dsimp [c1]; exact div_pos (by linarith) h6q
    let G₀ : ℝ → ℝ := fun rad ↦
      2 * rad ^ (-1 + 3 * (1 / 2 - 1 / r₀) + b1 * β₀ + γ₀) *
        (Z₁ rad ^ b1 * Z₂ rad) * H₁ rad ^ c1
    refine ⟨G₀, fun j ↦ ?_, ?_⟩
    · have hR : 0 < R j := hR_pos j
      have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      dsimp [G₀]
      rw [show 1 / (2 * R j - 3 * R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
          rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
        hF1_eq hR, hF2_eq hR,
        Real.mul_rpow (Real.rpow_nonneg hR.le _) (hZ1_nn hR.le), ← Real.rpow_mul hR.le]
      simpa using (rpow_stage2_four_eq hR (C := 1)
        (e := -1 + 3 * (1 / 2 - 1 / r₀) + b1 * β₀ + γ₀) (by ring)).le
    · have hcore := (tendsto_rpow_le_zero_mul_bounded_mul_zero hR_pos hR_top
        (exp_J5_lt_ge_stage2_nonpos hr1' hrel')
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (hZ1_nn (hR_pos j).le) b1)
          (hZ2_nn (hR_pos j).le))
        (fun j ↦ mul_le_mul (Real.rpow_le_rpow (hZ1_nn (hR_pos j).le) (hZ1_bdd j) hb1)
          (hZ2_bdd j) (hZ2_nn (hR_pos j).le) (Real.rpow_nonneg hM.le b1))
        (fun _ ↦ Real.rpow_nonneg hH1_nn c1)
        (tendsto_lpNorm_rpow_zero hc1 (hH1_lim.comp hR_top))).const_mul 2
      simp only [mul_zero] at hcore; exact hcore.congr fun j ↦ by ring
  rcases hJ5_cond with ⟨hq1, hq2, hr1, hr2, hrel⟩ | ⟨hq1, hq2, hr1, hr6, hrel⟩ |
      ⟨hq1, hq6, hr1, hr2, hrel⟩ | ⟨hq1, hq6, hr1, hr6, hrel⟩
  · have h6q : 0 < 6 - q := by linarith
    have h6r : 0 < 6 - r := by linarith
    let b1 : ℝ := 2 * q / (6 - q); let b2 : ℝ := 2 * r / (6 - r)
    let c1 : ℝ := 3 * (2 - q) / (6 - q); let c2 : ℝ := 3 * (2 - r) / (6 - r)
    have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
    have hb2 : 0 ≤ b2 := by dsimp [b2]; positivity
    have hc1 : 0 < c1 := by dsimp [c1]; exact div_pos (by linarith) h6q
    have hc2 : 0 < c2 := by dsimp [c2]; exact div_pos (by linarith) h6r
    let G₅ : ℝ → ℝ := fun rad ↦
      2 * C_PS ^ c2 * rad ^ (-1 + b1 * β + b2 * γ) *
        (annularY β q rad v ^ b1 * annularZBar γ r rad θ ^ b2) *
        (lpNorm v 6 (volume.restrict (annulusSet rad (2 * rad))) ^ c1 *
          lpNorm (gradient θ) 2 (volume.restrict (annulusSet rad (2 * rad))) ^ c2)
    refine ⟨G₅, fun j ↦ ?_, ?_⟩
    · have hR : 0 < R j := hR_pos j
      have est := termJ5_le_interp_lt_two hq1 hq2 hr1 hr2 (v := v) (θ := θ)
        (s := 3 * R j / 2) (t := 2 * R j) hR le_rfl (by linarith) hv_cd.continuous hθ_cd.continuous
      have hps_pow := Real.rpow_le_rpow lpNorm_nonneg
        (lpNorm_sub_thetaMean_annulusSet_le hR hθ_cd) hc2.le
      rw [Real.mul_rpow hCPS.le lpNorm_nonneg] at hps_pow
      have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      rw [show 1 / (2 * R j - 3 * R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
          rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
        lpNorm_v_rpow_eq (β := β) hR v, lpNorm_theta_sub_rpow_eq (γ := γ) hR θ] at est
      have hpref : 0 ≤ 2 * R j ^ (-(1 : ℝ)) * (R j ^ (β * b1) * annularY β q (R j) v ^ b1) *
          (R j ^ (γ * b2) * annularZBar γ r (R j) θ ^ b2) *
          lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hR.le _)
            (Real.rpow_nonneg (annularY_nonneg (β := β) (q := q) hR.le v) _)))
          (mul_nonneg (Real.rpow_nonneg hR.le _)
            (Real.rpow_nonneg (annularZBar_nonneg (γ := γ) (r := r) hR.le θ) _)))
          (Real.rpow_nonneg lpNorm_nonneg _)
      have est' := est.trans (mul_le_mul_of_nonneg_left hps_pow hpref)
      calc termJ5 (R j) (3 * R j / 2) (2 * R j) v θ
          ≤ 2 * C_PS ^ c2 * R j ^ (-(1 : ℝ)) * (R j ^ (β * b1) * annularY β q (R j) v ^ b1) *
              (R j ^ (γ * b2) * annularZBar γ r (R j) θ ^ b2) *
              (lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c1 *
                lpNorm (gradient θ) 2
                  (volume.restrict (annulusSet (R j) (2 * R j))) ^ c2) := by linarith
        _ = G₅ (R j) := by rw [rpow_stage2_three_eq hR (e := -1 + b1 * β + b2 * γ) (by ring)]
    · have hv6_seq := tendsto_lpNorm_rpow_zero hc1 (hv6_lim.comp hR_top)
      have hgθ_seq := tendsto_lpNorm_rpow_zero hc2 (hgθ2_lim.comp hR_top)
      have hexp : -1 + b1 * β + b2 * γ ≤ 0 := by dsimp [b1, b2]; linarith
      have hcore := (tendsto_rpow_le_zero_mul_bounded_mul_zero hR_pos hR_top hexp
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (annularY_nonneg (hR_pos j).le v) b1)
          (Real.rpow_nonneg (annularZBar_nonneg (hR_pos j).le θ) b2))
        (fun j ↦ mul_le_mul (Real.rpow_le_rpow (annularY_nonneg (hR_pos j).le v) (hY_bdd j) hb1)
          (Real.rpow_le_rpow (annularZBar_nonneg (hR_pos j).le θ) (hZ_bdd j) hb2)
          (Real.rpow_nonneg (annularZBar_nonneg (hR_pos j).le θ) b2)
          (Real.rpow_nonneg hM.le b1))
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg lpNorm_nonneg c1) (Real.rpow_nonneg lpNorm_nonneg c2))
        (by simpa using hv6_seq.mul hgθ_seq)).const_mul (2 * C_PS ^ c2)
      simp only [mul_zero] at hcore; exact hcore.congr fun j ↦ by ring
  · obtain ⟨C, hC, hJ5⟩ := exists_termJ5_le_interp_left hq1 hq2 hr1 hr6
    obtain ⟨G₀, hG₀_le, hG₀_lim⟩ := hasym hq1 hq2 hr1 hrel hY_bdd hZ_bdd
      (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v)
      (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
      (fun hR ↦ annularY_nonneg hR v) (fun hR ↦ annularZBar_nonneg hR θ)
      (fun {_} ↦ lpNorm_nonneg) hv6_lim
    refine ⟨fun rad ↦ C * G₀ rad, fun j ↦ ?_, by simpa using hG₀_lim.const_mul C⟩
    have hR := hR_pos j
    have est := hJ5 hR le_rfl (by linarith) le_rfl hv_cd.continuous hθ_cd.continuous
    rw [div_mul_four_eq] at est
    exact est.trans (mul_le_mul_of_nonneg_left (hG₀_le j) hC.le)
  · obtain ⟨C, hC, hJ5⟩ := exists_termJ5_le_interp_right hq1 hq6 hr1 hr2
    have h6r : 0 < 6 - r := by linarith
    let c2 : ℝ := 3 * (2 - r) / (6 - r)
    have hc2 : 0 < c2 := by dsimp [c2]; exact div_pos (by linarith) h6r
    obtain ⟨G₀, hG₀_le, hG₀_lim⟩ :=
      hasym hr1 hr2 hq1 (by rw [add_comm]; exact hrel) hZ_bdd hY_bdd
        (fun hR ↦ lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ)
        (fun hR ↦ lpNorm_v_eq_rpow_annularY (β := β) hR v)
        (fun hR ↦ annularZBar_nonneg hR θ) (fun hR ↦ annularY_nonneg hR v)
        (fun {_} ↦ mul_nonneg hCPS.le lpNorm_nonneg)
        (by simpa using hgθ2_lim.const_mul C_PS)
    refine ⟨fun rad ↦ C * G₀ rad, fun j ↦ ?_, by simpa using hG₀_lim.const_mul C⟩
    have hR : 0 < R j := hR_pos j
    have est := hJ5 hR le_rfl (by linarith) le_rfl hv_cd.continuous hθ_cd.continuous
    have hps_pow := Real.rpow_le_rpow lpNorm_nonneg
      (lpNorm_sub_thetaMean_annulusSet_le hR hθ_cd) hc2.le
    have hpref : 0 ≤ (C / (2 * R j - 3 * R j / 2)) * R j ^ (3 * (1 / 2 - 1 / q)) *
        lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet (R j) (2 * R j))) *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ (2 * r / (6 - r)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC.le (by linarith))
        (Real.rpow_nonneg hR.le _)) lpNorm_nonneg) (Real.rpow_nonneg lpNorm_nonneg _)
    have est' := est.trans (mul_le_mul_of_nonneg_left hps_pow hpref)
    rw [div_mul_four_comm] at est'
    exact est'.trans (mul_le_mul_of_nonneg_left (hG₀_le j) hC.le)
  · obtain ⟨C, hC, hJ5⟩ := exists_termJ5_le_of_ge_two hq1 hq6 hr1 hr6
    let G₅ : ℝ → ℝ := fun rad ↦
      2 * C * (rad ^ (-1 + 3 * (1 - 1 / q - 1 / r) + β + γ) *
        (annularY β q rad v * annularZBar γ r rad θ))
    refine ⟨G₅, fun j ↦ ?_, ?_⟩
    · have hR : 0 < R j := hR_pos j
      have est := hJ5 hR le_rfl (by linarith) le_rfl hv_cd.continuous hθ_cd.continuous
      have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      rw [show C / (2 * R j - 3 * R j / 2) = 2 * C * R j ^ (-(1 : ℝ)) by
          rw [hsub, Real.rpow_neg hR.le, Real.rpow_one]; field_simp [hR.ne'],
        lpNorm_v_eq_rpow_annularY (β := β) hR v,
        lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR θ] at est
      calc termJ5 (R j) (3 * R j / 2) (2 * R j) v θ
          ≤ 2 * C * ((R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) * R j ^ β * R j ^ γ) *
              (annularY β q (R j) v * annularZBar γ r (R j) θ)) := by linarith
        _ = G₅ (R j) := by rw [rpow_four_mul hR]
    · simpa [G₅] using (tendsto_rpow_mul_bounded_zero hR_pos hR_top (exp_J5_ge_ge_neg hrel)
        (fun j ↦ mul_nonneg (annularY_nonneg (hR_pos j).le v) (annularZBar_nonneg (hR_pos j).le θ))
        (fun j ↦ mul_le_mul (hY_bdd j) (hZ_bdd j) (annularZBar_nonneg (hR_pos j).le θ) hM.le)
        ).const_mul (2 * C)

/-! ## Stage 1 Boundedness & Stage 2 Asymptotic Vanishing Assembly -/

private lemma isSteady_contDiff_one {u v : Euc3 → Euc3} {pr θ : Euc3 → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ) :
    ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 θ :=
  ⟨hsol.1.of_le (by simp), hsol.2.2.1.of_le (by simp), hsol.2.2.2.1.of_le (by simp)⟩

/-- Stage 1 of Theorem 1.2: uniform boundedness of `energyBall (R j) (R j) u v θ` along
`R j → +∞` across all eight parameter regimes `(A10)`–`(A17)`. -/
private lemma exists_energyBall_bdd_of_regimeA10To17
    {u : Euc3 → Euc3} {pr : Euc3 → ℝ} {v : Euc3 → Euc3} {θ : Euc3 → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ) {p q r α β γ M : ℝ} {R : ℕ → ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hq1 : 1 ≤ q) (hq6 : q ≤ 6) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (hα : α ≤ 2 / p - 1 / 3) (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2)
    (hA : IsRegimeA10To17 p q r α β γ)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop) (hM_pos : 0 < M)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hY_bdd : ∀ j, annularY β q (R j) v ≤ M)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M) :
    ∃ M_E : ℝ, ∀ j : ℕ, energyBall (R j) (R j) u v θ ≤ M_E := by
  obtain ⟨hu1, hv1, hθ1⟩ := isSteady_contDiff_one hsol
  obtain ⟨C, C_bog, hC_pos, hCbog_pos, hstep⟩ := exists_energyBall_step_bound
  have hp_gt1 : 1 < p := by linarith
  let δ : ℝ := 1 / (24 * C); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨hJ3_cond, hJ4_cond, hJ5_cond⟩ := isRegimeA10To17_to_J345 hA
  obtain ⟨α₁₂, A₁₂, B₁₂, hα₁₂_nn, hB₁₂_nn, hA₁₂_nn, hJ12_step, hJ12_bdd⟩ :=
    exists_termJ12_stage1_bound hp1 hp3 hq1 hq6 hr1 hr6 hα hβ hγ hδ_pos hδ_pos hδ_pos hM_pos
  obtain ⟨α₃, A₃, B₃, hα₃_nn, hB₃_nn, hA₃_nn, hJ3_step, hJ3_bdd⟩ :=
    exists_termJ3_stage1_bound hp1 hp3 hq1 (hCbog_pos hp_gt1) hδ_pos hM_pos hJ3_cond
  obtain ⟨α₄, A₄, B₄, hα₄_nn, hB₄_nn, hA₄_nn, hJ4_step, hJ4_bdd⟩ :=
    exists_termJ4_stage1_bound hp1 hp3 hr1 hδ_pos hM_pos hJ4_cond
  obtain ⟨α₅, A₅, B₅, hα₅_nn, hB₅_nn, hA₅_nn, hJ5_step, hJ5_bdd⟩ :=
    exists_termJ5_stage1_bound hδ_pos hδ_pos hM_pos hJ5_cond
  let α_vec : Fin 10 → ℝ := ![α₁₂ 0, α₁₂ 1, α₁₂ 2, α₁₂ 3, α₁₂ 4, α₁₂ 5, α₁₂ 6, α₃, α₄, α₅]
  let A_vec : ℝ → Fin 10 → ℝ := fun rad ↦
    ![C * A₁₂ rad 0, C * A₁₂ rad 1, C * A₁₂ rad 2, C * A₁₂ rad 3, C * A₁₂ rad 4,
      C * A₁₂ rad 5, C * A₁₂ rad 6, C * A₃ rad, C * A₄ rad, C * A₅ rad]
  have hα_vec_nn : ∀ i : Fin 10, 0 ≤ α_vec i := fun i ↦ by
    fin_cases i <;> first | exact hα₁₂_nn _ | exact hα₃_nn | exact hα₄_nn | exact hα₅_nn
  have hA_vec_nn : ∀ {rad : ℝ}, 0 < rad → ∀ i : Fin 10, 0 ≤ A_vec rad i := fun hrad i ↦ by
    fin_cases i <;> exact mul_nonneg hC_pos.le
      (by first | exact hA₁₂_nn hrad _ | exact hA₃_nn hrad | exact hA₄_nn hrad | exact hA₅_nn hrad)
  have hstep_iter : ∀ (j : ℕ) (s t : ℝ), 3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
      energyBall (R j) s u v θ ≤
        (1 / 2 : ℝ) * energyBall (R j) t u v θ +
          ∑ i : Fin 10, A_vec (R j) i / (t - s) ^ α_vec i := by
    intro j s t hs hst ht
    have hRj := hR_pos j
    obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep (u := u) (pr := pr) (v := v) (θ := θ)
      (R := R j) (s := s) (t := t) hsol hRj hs hst ht
    have hsum_terms : C * (termJ1 (R j) s t u v θ + termJ2 (R j) s t u + termJ3 s t u v w +
        termJ4 (R j) s t u θ + termJ5 (R j) s t v θ) ≤
        (C * (2 * δ)) * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * (3 * δ)) * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * (3 * δ)) * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 +
        ∑ i : Fin 10, A_vec (R j) i / (t - s) ^ α_vec i := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hmul := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
        (hJ12_step hRj hs hst ht hu1.continuous hv1.continuous hθ1.continuous)
        (hJ3_step hRj hs hst ht hu1.continuous hv1.continuous
          (hw_cd.of_le (by simp)) (hw_bd hp_gt1)))
        (hJ4_step hRj hs hst ht hu1.continuous hθ1.continuous))
        (hJ5_step hRj hs hst ht hv1.continuous hθ1.continuous)) hC_pos.le
      rw [Fin.sum_univ_seven] at hmul; simp only [mul_div_assoc] at hmul ⊢; linarith
    have habs_energy :
        (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * (2 * δ)) * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * (3 * δ)) * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * (3 * δ)) * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 ≤ (1 / 2 : ℝ) * energyBall (R j) t u v θ := by
      rw [show C * (2 * δ) = 1 / 12 by dsimp [δ]; field_simp [hC_pos.ne']; norm_num,
        show C * (3 * δ) = 1 / 8 by dsimp [δ]; field_simp [hC_pos.ne']; norm_num, energyBall_def]
      linarith [lpNorm_sq_annulusSet_le_ball hu1.continuous 6 (by linarith : R j ≤ t),
        lpNorm_sq_annulusSet_le_ball hv1.continuous 6 (by linarith : R j ≤ t),
        lpNorm_sq_annulusSet_le_ball (f := fun x ↦ θ x - thetaMean (R j) θ)
          (hθ1.continuous.sub continuous_const) 6 (by linarith : R j ≤ t),
        lpNorm_sq_annulusSet_le_ball (contDiff_one_iff_fderiv.mp hu1).2 2 (by linarith : R j ≤ t),
        sq_nonneg (lpNorm u 6 (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm v 6 (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 t))),
        sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 t)))]
    linarith
  let M_tail : ℝ := iterationConst α_vec (1 / 2 : ℝ) * (C * (B₁₂ + B₃ + B₄ + B₅))
  have htail_bdd : ∀ {j : ℕ}, 1 ≤ R j → energyBall (R j) (R j) u v θ ≤ M_tail := fun {j} hRj1 ↦ by
    refine (le_of_monotoneOn_iteration_three_halves_two_zero (hR_pos j) hα_vec_nn (by norm_num)
      (by norm_num) (hA_vec_nn (hR_pos j))
      (monotoneOn_energyBall (R := R j) (hR_pos j) hu1 hv1 hθ1) (hstep_iter j)).trans
      (mul_le_mul_of_nonneg_left ?_ (iterationConst_nonneg hα_vec_nn (by norm_num) (by norm_num)))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have b12 := hJ12_bdd hRj1 (hX_bdd j) (hY_bdd j) (hZ_bdd j)
    rw [Fin.sum_univ_seven] at b12
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b12
      (hJ3_bdd hRj1 (hX_bdd j) (hY_bdd j))) (hJ4_bdd hRj1 (hX_bdd j) (hZ_bdd j)))
      (hJ5_bdd hRj1 (hY_bdd j) (hZ_bdd j))) hC_pos.le]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hR_top.eventually (Filter.eventually_ge_atTop 1))
  let S : Finset ℝ := insert M_tail ((Finset.range N).image fun j ↦ energyBall (R j) (R j) u v θ)
  refine ⟨S.max' ⟨M_tail, Finset.mem_insert_self _ _⟩, fun j ↦ ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr hj)))
  · exact (htail_bdd (hN j hj)).trans (Finset.le_max' S M_tail (Finset.mem_insert_self _ _))

/-- Stage 2 of Theorem 1.2: once global `L⁶`/`L²` decay (`\eqref{ine3.8}`) holds,
`energyBall (R j) (R j) u v θ → 0` as `j → ∞` across all eight regimes `(A10)`–`(A17)`. -/
private lemma tendsto_energyBall_zero_of_regimeA10To17
    {u : Euc3 → Euc3} {pr : Euc3 → ℝ} {v : Euc3 → Euc3} {θ : Euc3 → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ) {p q r α β γ M : ℝ} {R : ℕ → ℝ}
    (hp1 : 3 / 2 < p) (hp3 : p < 3) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hα : α ≤ 2 / p - 1 / 3)
    (hA : IsRegimeA10To17 p q r α β γ)
    (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop) (hM_pos : 0 < M)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hY_bdd : ∀ j, annularY β q (R j) v ≤ M)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M)
    (hu6_lim : Filter.Tendsto
      (fun rad : ℝ ↦ lpNorm u 6 (volume.restrict (annulusSet rad (2 * rad)))) Filter.atTop (nhds 0))
    (hv6_lim : Filter.Tendsto
      (fun rad : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet rad (2 * rad)))) Filter.atTop (nhds 0))
    (hfu2_lim : Filter.Tendsto
      (fun rad : ℝ ↦ lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet rad (2 * rad))))
      Filter.atTop (nhds 0))
    (hgθ2_lim : Filter.Tendsto
      (fun rad : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet rad (2 * rad))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ energyBall (R j) (R j) u v θ) Filter.atTop (nhds 0) := by
  obtain ⟨hu1, hv1, hθ1⟩ := isSteady_contDiff_one hsol
  obtain ⟨C, C_bog, hC_pos, hCbog_pos, hstep⟩ := exists_energyBall_step_bound
  have hp_gt1 : 1 < p := by linarith
  obtain ⟨hJ3_cond, hJ4_cond, hJ5_cond⟩ := isRegimeA10To17_to_J345 hA
  obtain ⟨G₁₂, hG₁₂_le, hG₁₂_lim⟩ := exists_termJ12_stage2_bound
    hp1 hp3 hα hu1 hv1 hθ1 hR_pos hR_top hX_bdd hu6_lim hv6_lim hgθ2_lim
  obtain ⟨G₃, hG₃_le, hG₃_lim⟩ := exists_termJ3_stage2_bound
    hp1 hp3 hq1 (hCbog_pos hp_gt1) hM_pos hu1 hv1 hR_pos hR_top hX_bdd hY_bdd hv6_lim hJ3_cond
  obtain ⟨G₄, hG₄_le, hG₄_lim⟩ := exists_termJ4_stage2_bound
    hp1 hp3 hr1 hM_pos hu1 hθ1 hR_pos hR_top hX_bdd hZ_bdd hgθ2_lim hJ4_cond
  obtain ⟨G₅, hG₅_le, hG₅_lim⟩ := exists_termJ5_stage2_bound
    hM_pos hv1 hθ1 hR_pos hR_top hY_bdd hZ_bdd hv6_lim hgθ2_lim hJ5_cond
  let G : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
    C * (G₁₂ (R j) + G₃ (R j) + G₄ (R j) + G₅ (R j))
  have hG_lim : Filter.Tendsto G Filter.atTop (nhds 0) := by
    simpa [G] using (((hfu2_lim.comp hR_top).pow 2).const_mul (1 / 2 : ℝ)).add
      ((((hG₁₂_lim.add hG₃_lim).add hG₄_lim).add hG₅_lim).const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_lim
    (fun j ↦ energyBall_nonneg (R j) (R j) u v θ) (fun j ↦ ?_)
  have hRj := hR_pos j
  obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep (u := u) (pr := pr) (v := v) (θ := θ)
    (R := R j) (s := 3 * R j / 2) (t := 2 * R j) hsol hRj le_rfl (by linarith) le_rfl
  dsimp [G]; linarith [monotoneOn_energyBall (R := R j) hRj hu1 hv1 hθ1
      (a := R j) (b := 3 * R j / 2) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith),
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (hG₁₂_le j)
      (hG₃_le j w (hw_cd.of_le (by simp)) (hw_bd hp_gt1))) (hG₄_le j)) (hG₅_le j)) hC_pos.le]

/-! ## Main Theorems (Theorem 1.2, `\label{main2}`) -/

/-- Bounded-sequence form of Theorem 1.2 (`\label{main2}`) along `R_j → +∞`. -/
private lemma liouville_theorem_main2_of_seq
    {u v : Euc3 → Euc3} {pr θ : Euc3 → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ) {p q r α β γ M : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hα : α ≤ 2 / p - 1 / 3) (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop) (hM_pos : 0 < M)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M) (hY_bdd : ∀ j, annularY β q (R j) v ≤ M)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M) (hA : IsRegimeA10To17 p q r α β γ) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  obtain ⟨hu1, hv1, hθ1⟩ := isSteady_contDiff_one hsol
  obtain ⟨M_E, hME⟩ := exists_energyBall_bdd_of_regimeA10To17 hsol
    hp.1 hp.2 hq.1 hq.2 hr.1 hr.2 hα hβ hγ hA hR_pos hR_top hM_pos hX_bdd hY_bdd hZ_bdd
  obtain ⟨_, _, _, _, _, hu6_lim, hv6_lim, hfu2_lim, _, hgθ2_lim⟩ :=
    memLp_and_tendsto_annulus_of_energyBall_bdd hu1 hv1 hθ1 hR_pos hR_top hME
  exact eq_zero_and_const_of_tendsto_energyBall_zero hu1 hv1 hθ1 hR_pos hR_top
    (tendsto_energyBall_zero_of_regimeA10To17 hsol hp.1 hp.2 hq.1 hr.1 hα hA
      hR_pos hR_top hM_pos hX_bdd hY_bdd hZ_bdd hu6_lim hv6_lim hfu2_lim hgθ2_lim)

/-- **Theorem 1.2 (`\label{main2}`, lines 210–214 and 696–744 of `main.tex`):** if `(u, pr, v, θ)`
is a smooth solution of the 3D steady tropical climate system satisfying
`liminf_{R → +∞} (X_{α,p,R}(u) + Y_{β,q,R}(v) + \overline{Z}_{γ,r,R}(θ)) < +∞` in any of the
eight regimes `(A10)`–`(A17)` (`3 / 2 < p < 3`), then `u = 0`, `v = 0`, and `θ` is constant. -/
theorem liouville_theorem_main2
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ) {p q r α β γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3)) (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2))
    (hliminf : Filter.liminf
      (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v + annularZBar γ r R θ))
      Filter.atTop < ⊤)
    (hA : IsRegimeA10To17 p q r α β γ) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hX_bdd, hY_bdd, hZ_bdd⟩ :=
    exists_seq_annular_bdd_of_liminf_lt_top hliminf
  exact liouville_theorem_main2_of_seq hsol hp hq hr hα.2 hβ.2 hγ.2
    hR_pos hR_top hM_pos hX_bdd hY_bdd hZ_bdd hA

end Papers.arxiv_2504_17285
end
end
