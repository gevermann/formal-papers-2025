module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Papers.arxiv_2510_26279.ChannelModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Computational Complexity Analysis for `ADMM-APG` and Benchmarks

This module formalizes under standard Lean axioms Section III-E and Section IV-F
(`Table I`) of Fuying Li, Yajun Wang, Zhuxian Lian, and Wen
Chen, *"Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems"*
(`arXiv:2510.26279v1`), proving non-asymptotic and asymptotic complex multiplication counts, Table I
numerical verifications, tightness of the linear bound `10 M_t M_r M_i`, and asymptotic dominance
over `LADMM`, `AO`, `SPGM`, and massive-MIMO `PGM`.

## Main declarations

* `Papers.arxiv_2510_26279.admmApgStep1Cost`,
  `Papers.arxiv_2510_26279.admmApgStep2DominantCost`,
  `Papers.arxiv_2510_26279.admmApgStep3Cost`,
  `Papers.arxiv_2510_26279.admmApgStep4Cost`,
  `Papers.arxiv_2510_26279.admmApgIterCost`,
  `Papers.arxiv_2510_26279.admmApg_step_sum_eq`,
  `Papers.arxiv_2510_26279.admmApgTotalCost` — per-step and total complex multiplication
  counts of `ADMM-APG` in Section III-E and Eq. (16).
* `Papers.arxiv_2510_26279.ladmmTotalCost`, `Papers.arxiv_2510_26279.aoIterCost`,
  `Papers.arxiv_2510_26279.pgmIterCost`, `Papers.arxiv_2510_26279.spgmTotalCost`,
  `Papers.arxiv_2510_26279.table1_complexity_comparison`,
  `Papers.arxiv_2510_26279.massiveMimo_complexity_comparison` — Table I benchmark formulas and
  numerical evaluations.
* `Papers.arxiv_2510_26279.admmApgIterCost_diag_eq`,
  `Papers.arxiv_2510_26279.admmApgIterCost_le_linear_Mi`,
  `Papers.arxiv_2510_26279.admmApgIterCost_linear_Mi_sharp`,
  `Papers.arxiv_2510_26279.admmApgIterCost_isBigO_Mi`,
  `Papers.arxiv_2510_26279.aoIterCost_isBigO_Mi`,
  `Papers.arxiv_2510_26279.admmApgIterCost_eventually_lt_ladmm`,
  `Papers.arxiv_2510_26279.admmApgIterCost_eventually_lt_ao`,
  `Papers.arxiv_2510_26279.admmApgIterCost_eventually_lt_spgm`,
  `Papers.arxiv_2510_26279.admmApgIterCost_eventually_lt_pgm_Mt`,
  `Papers.arxiv_2510_26279.section4_pathLossGain_value` — tight linear scaling in `M_i`,
  asymptotic dominance over `LADMM`, `AO`, `SPGM`, and massive-MIMO `PGM`, and Section IV
  path-loss evaluation.

## Source correspondence

* `SE.tex`, Section III-E and Section IV-F
  (`Table I`): all complexity formulas, Table I identities,
  linear scaling bounds, and asymptotic dominance theorems.
* `SE.tex`, Section IV (`C(d) = C_0 (d / d_0)^{-\beta}`):
  `section4_pathLossGain_value`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

/-! ### Computational Complexity Analysis (Section III-E Eq. (16) and Section IV-F Table I) -/

section Complexity

/-- Step (1) complex multiplication count for updating `\mathbf{G}`:
`M_t M_r \min(M_t, M_r) + M_t M_r M_i + M_r M_i`. -/
def admmApgStep1Cost (Mt Mr Mi : ℕ) : ℝ :=
  (Mt : ℝ) * Mr * min Mt Mr + Mt * Mr * Mi + Mr * Mi

/-- Dominant Step (2) complex multiplication count for updating `\mathbf{Y}`:
`\frac{1}{2} M_r^3 + \frac{1}{2} M_r^2 M_s`. -/
def admmApgStep2DominantCost (Mr Ms : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Mr : ℝ) ^ 3 + (1 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms

/-- Step (3) complex multiplication count for computing
`\nabla_{\boldsymbol{\theta}} g(\boldsymbol{\theta})` in Eq. (14):
`M_t M_r M_s + \frac{1}{2} M_r^2 M_s + M_r^2 M_i + M_r M_i M_s + M_t M_i M_s + M_s M_i`. -/
def admmApgStep3Cost (Mt Mr Mi Ms : ℕ) : ℝ :=
  (Mt : ℝ) * Mr * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms + (Mr : ℝ) ^ 2 * Mi +
    Mr * Mi * Ms + Mt * Mi * Ms + Ms * Mi

/-- Step (4) complex multiplication count for updating the dual matrix `\mathbf{Z}` in Eq. (5d):
`(M_t + 1) M_r M_i + M_t M_r M_s + \frac{1}{2} M_r^2 M_s`. -/
def admmApgStep4Cost (Mt Mr Mi Ms : ℕ) : ℝ :=
  ((Mt : ℝ) + 1) * Mr * Mi + Mt * Mr * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms

/-- Per-iteration complex multiplication count of `ADMM-APG` in Eq. (16) and Table I:
`2 M_t M_r M_i + M_t M_r \min(M_t, M_r) + M_r^2 M_i + M_t M_i M_s + M_r M_i M_s + M_s M_i +
\frac{3}{2} M_r^2 M_s + M_t M_r M_s + \frac{1}{2} M_r^3`. -/
def admmApgIterCost (Mt Mr Mi Ms : ℕ) : ℝ :=
  2 * (Mt : ℝ) * Mr * Mi + Mt * Mr * min Mt Mr + (Mr : ℝ) ^ 2 * Mi +
    Mt * Mi * Ms + Mr * Mi * Ms + Ms * Mi + (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms +
    Mt * Mr * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 3

/-- Exact relation between the raw sum of the four per-step complex multiplication expressions in
Section III-E and `admmApgIterCost` in Eq. (16) (reusing
`\mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}}` from Step (3) in Step (4)
and dropping the lower-order `2 M_r M_i` term). -/
theorem admmApg_step_sum_eq (Mt Mr Mi Ms : ℕ) :
    admmApgStep1Cost Mt Mr Mi + admmApgStep2DominantCost Mr Ms +
      admmApgStep3Cost Mt Mr Mi Ms + admmApgStep4Cost Mt Mr Mi Ms =
      admmApgIterCost Mt Mr Mi Ms + 2 * (Mr : ℝ) * Mi + Mt * Mr * Ms := by
  simp only [admmApgStep1Cost, admmApgStep2DominantCost, admmApgStep3Cost, admmApgStep4Cost,
    admmApgIterCost]; ring

/-- `K`-iteration total complex multiplication count of `ADMM-APG`. -/
def admmApgTotalCost (Mt Mr Mi Ms K : ℕ) : ℝ :=
  (K : ℝ) * admmApgIterCost Mt Mr Mi Ms

/-- Table I complex multiplication formula for `LADMM`:
`M_t M_r \min(M_t, M_r) + M_i^2 M_t + M_t M_r M_i + I_L M_i^2`. -/
def ladmmTotalCost (Mt Mr Mi Il : ℕ) : ℝ :=
  (Mt : ℝ) * Mr * min Mt Mr + (Mi : ℝ) ^ 2 * Mt + Mt * Mr * Mi + (Il : ℝ) * (Mi : ℝ) ^ 2

/-- Table I per-iteration complex multiplication formula for `AO`:
`(L_{AO} + 1) M_t M_r M_i + L_{AO} (r^3 + \frac{1}{2} M_t^2 r) +
I_{AO} (M_t^3 + M_t^2 M_i + 2 M_t M_r M_i + (2 M_t M_r^2 + 2 M_r^3) M_i + r^3 +
\frac{1}{2} M_t^2 r)` where `r = \min(M_t, M_r)`. -/
def aoIterCost (Mt Mr Mi Lao Iao : ℕ) : ℝ :=
  let r : ℝ := min (Mt : ℝ) Mr
  ((Lao : ℝ) + 1) * Mt * Mr * Mi + (Lao : ℝ) * (r ^ 3 + (1 / 2 : ℝ) * (Mt : ℝ) ^ 2 * r) +
    (Iao : ℝ) * ((Mt : ℝ) ^ 3 + (Mt : ℝ) ^ 2 * Mi + 2 * Mt * Mr * Mi +
      (2 * Mt * (Mr : ℝ) ^ 2 + 2 * (Mr : ℝ) ^ 3) * Mi + r ^ 3 + (1 / 2 : ℝ) * (Mt : ℝ) ^ 2 * r)

/-- Table I per-iteration complex multiplication formula for `PGM`:
`2 M_t M_r M_i + 2 M_t^2 M_r + M_r M_i + M_t M_i + \frac{3}{2} M_t^3 +
\frac{3}{2} M_r^2 M_t + 3 M_i + M_r^3`. -/
def pgmIterCost (Mt Mr Mi : ℕ) : ℝ :=
  2 * (Mt : ℝ) * Mr * Mi + 2 * (Mt : ℝ) ^ 2 * Mr + Mr * Mi + Mt * Mi +
    (3 / 2 : ℝ) * (Mt : ℝ) ^ 3 + (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Mt + 3 * Mi + (Mr : ℝ) ^ 3

/-- Table I complex multiplication formula for `SPGM`:
`M_t M_r \min(M_t, M_r) + M_i^2 M_t + M_t M_r M_i + I_s M_i^3`. -/
def spgmTotalCost (Mt Mr Mi Is : ℕ) : ℝ :=
  (Mt : ℝ) * Mr * min Mt Mr + (Mi : ℝ) ^ 2 * Mt + Mt * Mr * Mi + (Is : ℝ) * (Mi : ℝ) ^ 3

/-- Table I benchmark verification (`M_t = 16, M_r = 4, M_i = 100, M_s = 4`):
1. `ADMM-APG` (10 iterations): `234,400` CMs;
2. `LADMM` (`I_L = 20`): `366,656` CMs;
3. `AO` (`L_{AO} = 100, I_{AO} = 10`): `1,774,720` CMs;
4. `PGM` (10 iterations): `237,400` CMs;
5. `SPGM` (`I_s = 20`): `20,166,656` CMs;
6. `ADMM-APG` incurs strictly fewer CMs than every benchmark (`PGM`, `LADMM`, `AO`, `SPGM`),
   at `63.93%` of `LADMM` and `98.74%` of `PGM` (Section IV-F). -/
theorem table1_complexity_comparison :
    admmApgTotalCost 16 4 100 4 10 = 234400 ∧ ladmmTotalCost 16 4 100 20 = 366656 ∧
      aoIterCost 16 4 100 100 10 = 1774720 ∧ 10 * pgmIterCost 16 4 100 = 237400 ∧
      spgmTotalCost 16 4 100 20 = 20166656 ∧
      admmApgTotalCost 16 4 100 4 10 < 10 * pgmIterCost 16 4 100 ∧
      10 * pgmIterCost 16 4 100 < ladmmTotalCost 16 4 100 20 ∧
      ladmmTotalCost 16 4 100 20 < aoIterCost 16 4 100 100 10 ∧
      aoIterCost 16 4 100 100 10 < spgmTotalCost 16 4 100 20 ∧
      |admmApgTotalCost 16 4 100 4 10 / ladmmTotalCost 16 4 100 20 - 6393 / 10000| < 1 / 10000 ∧
      |admmApgTotalCost 16 4 100 4 10 / (10 * pgmIterCost 16 4 100) - 9874 / 10000| <
        1 / 10000 := by
  simp only [admmApgTotalCost, admmApgIterCost, ladmmTotalCost, aoIterCost, pgmIterCost,
    spgmTotalCost]; norm_num

/-- Massive MIMO complexity evaluation (`M_t = 64, M_r = 8, M_i = 600, M_s = 4`, Section IV-F):
`ADMM-APG` requires `834,784` CMs per iteration, whereas `PGM` requires `1,124,808` CMs per
iteration (Section IV-F prose prints `1,063,368` for `PGM`; in both cases `ADMM-APG` uses
strictly fewer CMs due to the absence of the `\frac{3}{2} M_t^3` cubic transmit-antenna term). -/
theorem massiveMimo_complexity_comparison :
    admmApgIterCost 64 8 600 4 = 834784 ∧ pgmIterCost 64 8 600 = 1124808 ∧
      admmApgIterCost 64 8 600 4 < pgmIterCost 64 8 600 := by
  simp only [admmApgIterCost, pgmIterCost]; norm_num

/-- Exact diagonal specialization of the per-iteration complex multiplication count:
`\mathrm{CC}_{\mathrm{ADMM\text{-}APG}}(M, M, M, M) = 9 M^3 + M^2`. -/
theorem admmApgIterCost_diag_eq (M : ℕ) :
    admmApgIterCost M M M M = 9 * (M : ℝ) ^ 3 + (M : ℝ) ^ 2 := by
  simp only [admmApgIterCost, min_self]; ring

/-- Non-asymptotic linear upper bound in `M_i` (Section III-E):
whenever `1 \le M_r \le M_t \le M_i` and `M_s \le M_r`,
`\mathrm{CC}_{\mathrm{ADMM\text{-}APG}}(M_t, M_r, M_i, M_s) \le 10 M_t M_r M_i`,
attained with equality when `M_s = M_r = M_t = M_i = 1`, since
`\mathrm{CC}_{\mathrm{ADMM\text{-}APG}}(M, M, M, M) = 9 M^3 + M^2`. -/
theorem admmApgIterCost_le_linear_Mi {Mt Mr Mi Ms : ℕ}
    (hMr1 : 1 ≤ Mr) (hMrMt : Mr ≤ Mt) (hMtMi : Mt ≤ Mi) (hMsMr : Ms ≤ Mr) :
    admmApgIterCost Mt Mr Mi Ms ≤ 10 * (Mt : ℝ) * Mr * Mi := by
  have h1 : (1 : ℝ) ≤ Mr := by exact_mod_cast hMr1
  have hrm : (Mr : ℝ) ≤ Mt := by exact_mod_cast hMrMt
  have hti : (Mt : ℝ) ≤ Mi := by exact_mod_cast hMtMi
  have hsr : (Ms : ℝ) ≤ Mr := by exact_mod_cast hMsMr
  have hri : (Mr : ℝ) ≤ Mi := hrm.trans hti
  have hst : (Ms : ℝ) ≤ Mt := hsr.trans hrm
  have hsi : (Ms : ℝ) ≤ Mi := hst.trans hti
  have hMr0 : (0 : ℝ) ≤ Mr := Nat.cast_nonneg Mr
  have hMt0 : (0 : ℝ) ≤ Mt := Nat.cast_nonneg Mt
  have hMi0 : (0 : ℝ) ≤ Mi := Nat.cast_nonneg Mi
  have hMs0 : (0 : ℝ) ≤ Ms := Nat.cast_nonneg Ms
  have hmin : (Mt : ℝ) * Mr * ↑(min Mt Mr) ≤ (Mt : ℝ) * Mr * Mi := by
    rw [Nat.cast_min]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hri) (mul_nonneg hMt0 hMr0)
  have tMr2Mi : (Mr : ℝ) ^ 2 * Mi ≤ (Mt : ℝ) * Mr * Mi := by
    calc (Mr : ℝ) ^ 2 * Mi = (Mr : ℝ) * ((Mr : ℝ) * Mi) := by ring
      _ ≤ (Mt : ℝ) * ((Mr : ℝ) * Mi) := mul_le_mul_of_nonneg_right hrm (mul_nonneg hMr0 hMi0)
      _ = (Mt : ℝ) * Mr * Mi := by ring
  have tMtMiMs : (Mt : ℝ) * Mi * Ms ≤ (Mt : ℝ) * Mr * Mi := by
    calc (Mt : ℝ) * Mi * Ms ≤ (Mt : ℝ) * Mi * Mr :=
          mul_le_mul_of_nonneg_left hsr (mul_nonneg hMt0 hMi0)
      _ = (Mt : ℝ) * Mr * Mi := by ring
  have tMrMiMs : (Mr : ℝ) * Mi * Ms ≤ (Mt : ℝ) * Mr * Mi := by
    calc (Mr : ℝ) * Mi * Ms ≤ (Mr : ℝ) * Mi * Mt :=
          mul_le_mul_of_nonneg_left hst (mul_nonneg hMr0 hMi0)
      _ = (Mt : ℝ) * Mr * Mi := by ring
  have tMsMi : (Ms : ℝ) * Mi ≤ (Mt : ℝ) * Mr * Mi := by
    have h1' : (1 : ℝ) ≤ Mt := h1.trans hrm
    have hst1 : (Ms : ℝ) ≤ (Mt : ℝ) * Mr := by
      calc (Ms : ℝ) ≤ Mr := hsr
        _ = 1 * Mr := (one_mul _).symm
        _ ≤ Mt * Mr := mul_le_mul_of_nonneg_right h1' hMr0
    exact mul_le_mul_of_nonneg_right hst1 hMi0
  have tMr2Ms : (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms ≤ (3 / 2 : ℝ) * ((Mt : ℝ) * Mr * Mi) := by
    have h1' : (Mr : ℝ) * Ms ≤ (Mt : ℝ) * Mi := mul_le_mul hrm hsi hMs0 hMt0
    have h2' : (Mr : ℝ) * ((Mr : ℝ) * Ms) ≤ (Mr : ℝ) * ((Mt : ℝ) * Mi) :=
      mul_le_mul_of_nonneg_left h1' hMr0
    have heq : (Mr : ℝ) ^ 2 * Ms = (Mr : ℝ) * ((Mr : ℝ) * Ms) := by ring
    linarith
  have tMtMrMs : (Mt : ℝ) * Mr * Ms ≤ (Mt : ℝ) * Mr * Mi :=
    mul_le_mul_of_nonneg_left hsi (mul_nonneg hMt0 hMr0)
  have tMr3 : (1 / 2 : ℝ) * (Mr : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * ((Mt : ℝ) * Mr * Mi) := by
    have h1' : (Mr : ℝ) * Mr ≤ (Mt : ℝ) * Mi := mul_le_mul hrm hri hMr0 hMt0
    have h2' : (Mr : ℝ) * ((Mr : ℝ) * Mr) ≤ (Mr : ℝ) * ((Mt : ℝ) * Mi) :=
      mul_le_mul_of_nonneg_left h1' hMr0
    have heq : (Mr : ℝ) ^ 3 = (Mr : ℝ) * ((Mr : ℝ) * Mr) := by ring
    linarith
  rw [admmApgIterCost]
  linarith

/-- Sharpness witness for the non-asymptotic linear upper bound `10 M_t M_r M_i` in
`admmApgIterCost_le_linear_Mi`: equality holds at `M_t = M_r = M_i = M_s = 1`. -/
theorem admmApgIterCost_linear_Mi_sharp :
    admmApgIterCost 1 1 1 1 = 10 * (1 : ℝ) * 1 * 1 := by
  simp only [admmApgIterCost]; norm_num

/-- Asymptotic linear complexity scaling
`\mathrm{CC}_{\mathrm{ADMM\text{-}APG}}(M_t, M_r, M_i, M_s) = \mathcal{O}(M_i)` as
`M_i \to \infty` for any fixed `(M_t, M_r, M_s)` (Section III-E). -/
theorem admmApgIterCost_isBigO_Mi (Mt Mr Ms : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun Mi : ℕ ↦ admmApgIterCost Mt Mr Mi Ms) (fun Mi : ℕ ↦ (Mi : ℝ)) := by
  let a : ℝ := 2 * (Mt : ℝ) * Mr + (Mr : ℝ) ^ 2 + (Mt : ℝ) * Ms + (Mr : ℝ) * Ms + Ms
  let b : ℝ := (Mt : ℝ) * Mr * min (Mt : ℝ) Mr + (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms +
      (Mt : ℝ) * Mr * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 3
  refine Asymptotics.isBigO_iff.mpr ⟨a + b, Filter.eventually_atTop.mpr ⟨1, fun Mi hMi ↦ ?_⟩⟩
  have hMi1 : (1 : ℝ) ≤ Mi := by exact_mod_cast hMi
  have hMi0 : (0 : ℝ) ≤ Mi := Nat.cast_nonneg Mi
  have hcost : admmApgIterCost Mt Mr Mi Ms = a * (Mi : ℝ) + b := by
    simp only [admmApgIterCost, Nat.cast_min, a, b]; ring
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  rw [hcost, Real.norm_of_nonneg (add_nonneg (mul_nonneg ha hMi0) hb), Real.norm_of_nonneg hMi0]
  have hb_le : b ≤ b * (Mi : ℝ) := le_mul_of_one_le_right hb hMi1
  linarith

/-- Asymptotic linear complexity scaling in `M_i` for `AO` (Table I):
`\mathrm{CC}_{\mathrm{AO}}(M_t, M_r, M_i, L_{AO}, I_{AO}) = \mathcal{O}(M_i)` as
`M_i \to \infty` for any fixed `(M_t, M_r, L_{AO}, I_{AO})`. -/
theorem aoIterCost_isBigO_Mi (Mt Mr Lao Iao : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun Mi : ℕ ↦ aoIterCost Mt Mr Mi Lao Iao) (fun Mi : ℕ ↦ (Mi : ℝ)) := by
  let r : ℝ := min (Mt : ℝ) Mr
  let a : ℝ := ((Lao : ℝ) + 1) * Mt * Mr +
      (Iao : ℝ) * ((Mt : ℝ) ^ 2 + 2 * Mt * Mr + 2 * Mt * (Mr : ℝ) ^ 2 + 2 * (Mr : ℝ) ^ 3)
  let b : ℝ := (Iao : ℝ) * (Mt : ℝ) ^ 3 +
      ((Lao : ℝ) + Iao) * (r ^ 3 + (1 / 2 : ℝ) * (Mt : ℝ) ^ 2 * r)
  refine Asymptotics.isBigO_iff.mpr ⟨a + b, Filter.eventually_atTop.mpr ⟨1, fun Mi hMi ↦ ?_⟩⟩
  have hMi1 : (1 : ℝ) ≤ Mi := by exact_mod_cast hMi
  have hMi0 : (0 : ℝ) ≤ Mi := Nat.cast_nonneg Mi
  have hr0 : 0 ≤ r := le_min (Nat.cast_nonneg Mt) (Nat.cast_nonneg Mr)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hcost : aoIterCost Mt Mr Mi Lao Iao = a * (Mi : ℝ) + b := by
    simp only [aoIterCost, r, a, b]; ring
  rw [hcost, Real.norm_of_nonneg (add_nonneg (mul_nonneg ha hMi0) hb),
    Real.norm_of_nonneg hMi0]
  have hb_le : b ≤ b * (Mi : ℝ) := le_mul_of_one_le_right hb hMi1
  linarith

/-- Asymptotic dominance over `LADMM` (Section III-E / Table I): because `LADMM` scales
quadratically as `\mathcal{O}(M_i^2)` while `ADMM-APG` scales linearly as `\mathcal{O}(M_i)`,
for any fixed `(M_t, M_r, M_s, I_L)` with `0 < M_t`,
`admmApgIterCost Mt Mr Mi Ms < ladmmTotalCost Mt Mr Mi Il` for all sufficiently large `M_i`. -/
theorem admmApgIterCost_eventually_lt_ladmm {Mt Mr Ms Il : ℕ} (hMt : 0 < Mt) :
    ∀ᶠ Mi : ℕ in Filter.atTop, admmApgIterCost Mt Mr Mi Ms < ladmmTotalCost Mt Mr Mi Il := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (admmApgIterCost_isBigO_Mi Mt Mr Ms)
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨N0, hN0⟩ := hC
  obtain ⟨N1, hN1⟩ := exists_nat_gt C
  refine ⟨max N0 (max N1 1), fun Mi hMi ↦ ?_⟩
  have hMi_ge_N0 : N0 ≤ Mi := le_trans (le_max_left _ _) hMi
  have hMi_ge_N1 : N1 ≤ Mi := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMi
  have hMi_ge_1 : 1 ≤ Mi := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMi
  have hMi1 : (1 : ℝ) ≤ Mi := by exact_mod_cast hMi_ge_1
  have hMt1 : (1 : ℝ) ≤ Mt := by exact_mod_cast hMt
  have hbound : admmApgIterCost Mt Mr Mi Ms ≤ C * (Mi : ℝ) := by
    have hnorm := hN0 Mi hMi_ge_N0
    rw [Real.norm_eq_abs (admmApgIterCost Mt Mr Mi Ms),
      Real.norm_of_nonneg (Nat.cast_nonneg Mi)] at hnorm
    exact (le_abs_self _).trans hnorm
  have hCMi : C < (Mi : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hMi_ge_N1)
  have hMi_pos : (0 : ℝ) < Mi := by linarith
  have hlt1 : C * (Mi : ℝ) < (Mi : ℝ) ^ 2 := by
    calc C * (Mi : ℝ) < (Mi : ℝ) * (Mi : ℝ) := mul_lt_mul_of_pos_right hCMi hMi_pos
      _ = (Mi : ℝ) ^ 2 := (sq (Mi : ℝ)).symm
  have hle2 : (Mi : ℝ) ^ 2 ≤ (Mi : ℝ) ^ 2 * (Mt : ℝ) :=
    le_mul_of_one_le_right (sq_nonneg (Mi : ℝ)) hMt1
  have hrest :
      0 ≤ (Mt : ℝ) * Mr * ↑(min Mt Mr) + Mt * Mr * Mi + (Il : ℝ) * (Mi : ℝ) ^ 2 := by
    positivity
  rw [ladmmTotalCost]
  linarith

/-- Asymptotic dominance over per-iteration `AO` in large-IRS regimes: although both `ADMM-APG`
and `AO` scale linearly in `M_i`, whenever `0 < M_t`, `0 < M_r`, `M_s \le M_r`, and `0 < I_{AO}`,
`admmApgIterCost Mt Mr Mi Ms < aoIterCost Mt Mr Mi Lao Iao` for all sufficiently large `M_i`. -/
theorem admmApgIterCost_eventually_lt_ao {Mt Mr Ms Lao Iao : ℕ}
    (hMt : 0 < Mt) (hMr : 0 < Mr) (hMsMr : Ms ≤ Mr) (hIao : 0 < Iao) :
    ∀ᶠ Mi : ℕ in Filter.atTop, admmApgIterCost Mt Mr Mi Ms < aoIterCost Mt Mr Mi Lao Iao := by
  let cAdmm : ℝ := 2 * (Mt : ℝ) * Mr + (Mr : ℝ) ^ 2 + Mt * Ms + Mr * Ms + Ms
  let bAdmm : ℝ := (Mt : ℝ) * Mr * min (Mt : ℝ) Mr + (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms +
      (Mt : ℝ) * Mr * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 3
  let r : ℝ := min (Mt : ℝ) Mr
  let cAo : ℝ := ((Lao : ℝ) + 1) * Mt * Mr +
      (Iao : ℝ) * ((Mt : ℝ) ^ 2 + 2 * Mt * Mr + 2 * Mt * (Mr : ℝ) ^ 2 + 2 * (Mr : ℝ) ^ 3)
  let bAo : ℝ := (Iao : ℝ) * (Mt : ℝ) ^ 3 +
      ((Lao : ℝ) + Iao) * (r ^ 3 + (1 / 2 : ℝ) * (Mt : ℝ) ^ 2 * r)
  have hMt1 : (1 : ℝ) ≤ Mt := by exact_mod_cast hMt
  have hMr1 : (1 : ℝ) ≤ Mr := by exact_mod_cast hMr
  have hMsr : (Ms : ℝ) ≤ Mr := by exact_mod_cast hMsMr
  have hIao1 : (1 : ℝ) ≤ Iao := by exact_mod_cast hIao
  have hgap : cAdmm + 1 ≤ cAo := by
    have h1 : (Mt : ℝ) * Ms ≤ Mt * Mr :=
      mul_le_mul_of_nonneg_left hMsr (Nat.cast_nonneg Mt)
    have h2 : (Mr : ℝ) * Ms ≤ (Mr : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hMsr (Nat.cast_nonneg Mr)).trans_eq (sq (Mr : ℝ)).symm
    have h3 : (Mr : ℝ) ≤ (Mr : ℝ) ^ 2 :=
      (le_mul_of_one_le_right (Nat.cast_nonneg Mr) hMr1).trans_eq (sq (Mr : ℝ)).symm
    have h4 : (Mr : ℝ) ^ 2 ≤ (Mr : ℝ) ^ 3 := by
      calc (Mr : ℝ) ^ 2 = (Mr : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Mr : ℝ) ^ 2 * Mr := mul_le_mul_of_nonneg_left hMr1 (sq_nonneg _)
        _ = (Mr : ℝ) ^ 3 := by ring
    have h5 : (Mr : ℝ) ^ 2 ≤ Mt * (Mr : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg (Mr : ℝ)) hMt1
    have h6 : (1 : ℝ) ≤ (Mt : ℝ) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (Mt : ℝ) * Mt := mul_le_mul hMt1 hMt1 zero_le_one (Nat.cast_nonneg Mt)
        _ = (Mt : ℝ) ^ 2 := (sq (Mt : ℝ)).symm
    have hMtMr2 : 0 ≤ (Mt : ℝ) * (Mr : ℝ) ^ 2 := by positivity
    have h7 :
        (Mt : ℝ) ^ 2 + 2 * Mt * Mr + 2 * Mt * (Mr : ℝ) ^ 2 + 2 * (Mr : ℝ) ^ 3 ≤
          (Iao : ℝ) *
            ((Mt : ℝ) ^ 2 + 2 * Mt * Mr + 2 * Mt * (Mr : ℝ) ^ 2 + 2 * (Mr : ℝ) ^ 3) :=
      le_mul_of_one_le_left (by positivity) hIao1
    have hLao1 : (1 : ℝ) ≤ (Lao : ℝ) + 1 := by linarith [(Nat.cast_nonneg Lao : (0 : ℝ) ≤ Lao)]
    have h8 : (Mt : ℝ) * Mr ≤ ((Lao : ℝ) + 1) * Mt * Mr := by
      calc (Mt : ℝ) * Mr = 1 * ((Mt : ℝ) * Mr) := (one_mul _).symm
        _ ≤ ((Lao : ℝ) + 1) * ((Mt : ℝ) * Mr) := mul_le_mul_of_nonneg_right hLao1 (by positivity)
        _ = ((Lao : ℝ) + 1) * Mt * Mr := by ring
    dsimp only [cAdmm, cAo]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt bAdmm
  rw [Filter.eventually_atTop]
  refine ⟨N, fun Mi hMi ↦ ?_⟩
  have hMi_gt : bAdmm < (Mi : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hMi)
  have hAdmm : admmApgIterCost Mt Mr Mi Ms = cAdmm * (Mi : ℝ) + bAdmm := by
    simp only [admmApgIterCost, Nat.cast_min, cAdmm, bAdmm]; ring
  have hAo : aoIterCost Mt Mr Mi Lao Iao = cAo * (Mi : ℝ) + bAo := by
    simp only [aoIterCost, r, cAo, bAo]; ring
  have hr0 : 0 ≤ r := le_min (Nat.cast_nonneg Mt) (Nat.cast_nonneg Mr)
  have hbAo : 0 ≤ bAo := by positivity
  have hmul : (cAdmm + 1) * (Mi : ℝ) ≤ cAo * (Mi : ℝ) :=
    mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg Mi)
  rw [hAdmm, hAo]
  linarith

/-- Asymptotic dominance over `SPGM`: for any fixed `(M_t, M_r, M_s)` and `I_s > 0`,
`admmApgIterCost Mt Mr Mi Ms < spgmTotalCost Mt Mr Mi Is` for all sufficiently large `M_i`. -/
theorem admmApgIterCost_eventually_lt_spgm (Mt Mr Ms : ℕ) {Is : ℕ} (hIs : 0 < Is) :
    ∀ᶠ Mi : ℕ in Filter.atTop, admmApgIterCost Mt Mr Mi Ms < spgmTotalCost Mt Mr Mi Is := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (admmApgIterCost_isBigO_Mi Mt Mr Ms)
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨N0, hN0⟩ := hC; obtain ⟨N1, hN1⟩ := exists_nat_gt C
  refine ⟨max N0 (max N1 1), fun Mi hMi ↦ ?_⟩
  have hMi1 : (1 : ℝ) ≤ Mi := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMi
  have hbound : admmApgIterCost Mt Mr Mi Ms ≤ C * (Mi : ℝ) := by
    have hnorm := hN0 Mi (le_trans (le_max_left _ _) hMi)
    rw [Real.norm_eq_abs (admmApgIterCost Mt Mr Mi Ms),
      Real.norm_of_nonneg (Nat.cast_nonneg Mi)] at hnorm
    exact (le_abs_self _).trans hnorm
  have hCMi : C < (Mi : ℝ) :=
    lt_of_lt_of_le hN1
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMi)
  have hIs1 : (1 : ℝ) ≤ Is := by exact_mod_cast hIs
  have hMi_pos : (0 : ℝ) < Mi := by linarith
  have hsq : C * (Mi : ℝ) < (Mi : ℝ) ^ 2 := by
    calc C * (Mi : ℝ) < (Mi : ℝ) * (Mi : ℝ) := mul_lt_mul_of_pos_right hCMi hMi_pos
      _ = (Mi : ℝ) ^ 2 := (sq (Mi : ℝ)).symm
  have h1 : (Mi : ℝ) ^ 2 ≤ (Mi : ℝ) ^ 3 := by
    calc (Mi : ℝ) ^ 2 = (Mi : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (Mi : ℝ) ^ 2 * Mi := mul_le_mul_of_nonneg_left hMi1 (sq_nonneg _)
      _ = (Mi : ℝ) ^ 3 := by ring
  have h2 : (Mi : ℝ) ^ 3 ≤ (Is : ℝ) * (Mi : ℝ) ^ 3 := by
    calc (Mi : ℝ) ^ 3 = 1 * (Mi : ℝ) ^ 3 := (one_mul _).symm
      _ ≤ (Is : ℝ) * (Mi : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hIs1 (pow_nonneg hMi_pos.le 3)
  have hrest :
      0 ≤ (Mt : ℝ) * Mr * ↑(min Mt Mr) + (Mi : ℝ) ^ 2 * Mt + Mt * Mr * Mi := by positivity
  rw [spgmTotalCost]
  linarith

/-- Asymptotic dominance over `PGM` in the massive-MIMO antenna regime (`M_t \to \infty`):
for any fixed `(M_r, M_i, M_s)`, `admmApgIterCost Mt Mr Mi Ms < pgmIterCost Mt Mr Mi` for all
sufficiently large `M_t` due to `PGM`'s cubic `\frac{3}{2} M_t^3` term. -/
theorem admmApgIterCost_eventually_lt_pgm_Mt (Mr Mi Ms : ℕ) :
    ∀ᶠ Mt : ℕ in Filter.atTop, admmApgIterCost Mt Mr Mi Ms < pgmIterCost Mt Mr Mi := by
  let a : ℝ := (Mr : ℝ) ^ 2 + (Mi : ℝ) * Ms + (Mr : ℝ) * Ms
  let b : ℝ := (Mr : ℝ) ^ 2 * Mi + (Mr : ℝ) * Mi * Ms + (Ms : ℝ) * Mi +
      (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Ms + (1 / 2 : ℝ) * (Mr : ℝ) ^ 3
  obtain ⟨N, hN⟩ := exists_nat_gt (a + b)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun Mt hMt ↦ ?_⟩
  have hMt1 : (1 : ℝ) ≤ Mt := by exact_mod_cast le_trans (le_max_right _ _) hMt
  have hMt_pos : (0 : ℝ) < Mt := by linarith
  have hab_lt : a + b < (Mt : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hMt)
  have hmin : (Mt : ℝ) * Mr * ↑(min Mt Mr) ≤ (Mt : ℝ) ^ 2 * Mr := by
    rw [Nat.cast_min]
    exact (mul_le_mul_of_nonneg_left (min_le_left (Mt : ℝ) Mr) (by positivity)).trans_eq
      (by ring)
  have hMr_sq : (Mr : ℝ) ≤ (Mr : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos Mr with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ Mr := by exact_mod_cast hpos
      calc (Mr : ℝ) = (Mr : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Mr : ℝ) * Mr := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Mr)
        _ = (Mr : ℝ) ^ 2 := (sq (Mr : ℝ)).symm
  have hMt_sq : (Mt : ℝ) ≤ (Mt : ℝ) ^ 2 := by
    calc (Mt : ℝ) = (Mt : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Mt : ℝ) * Mt := mul_le_mul_of_nonneg_left hMt1 hMt_pos.le
      _ = (Mt : ℝ) ^ 2 := (sq (Mt : ℝ)).symm
  have h1_sq : (1 : ℝ) ≤ (Mt : ℝ) ^ 2 := hMt1.trans hMt_sq
  have hb_le : b ≤ b * (Mt : ℝ) ^ 2 := by
    have hb0 : 0 ≤ b := by positivity
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * (Mt : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1_sq hb0
  have ha_le : (Mt : ℝ) ^ 2 * Mr + Mt * Mi * Ms + Mt * Mr * Ms ≤ a * (Mt : ℝ) ^ 2 := by
    have t1 : (Mt : ℝ) ^ 2 * Mr ≤ (Mr : ℝ) ^ 2 * (Mt : ℝ) ^ 2 := by
      calc (Mt : ℝ) ^ 2 * Mr = (Mr : ℝ) * (Mt : ℝ) ^ 2 := by ring
        _ ≤ (Mr : ℝ) ^ 2 * (Mt : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hMr_sq (sq_nonneg (Mt : ℝ))
    have hlin : (0 : ℝ) ≤ (Mi : ℝ) * Ms + (Mr : ℝ) * Ms := by positivity
    have t2 :
        (Mt : ℝ) * Mi * Ms + Mt * Mr * Ms ≤ ((Mi : ℝ) * Ms + (Mr : ℝ) * Ms) * (Mt : ℝ) ^ 2 := by
      calc (Mt : ℝ) * Mi * Ms + Mt * Mr * Ms
          = ((Mi : ℝ) * Ms + (Mr : ℝ) * Ms) * (Mt : ℝ) := by ring
        _ ≤ ((Mi : ℝ) * Ms + (Mr : ℝ) * Ms) * (Mt : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hMt_sq hlin
    calc (Mt : ℝ) ^ 2 * Mr + Mt * Mi * Ms + Mt * Mr * Ms
        = (Mt : ℝ) ^ 2 * Mr + ((Mt : ℝ) * Mi * Ms + Mt * Mr * Ms) := by ring
      _ ≤ (Mr : ℝ) ^ 2 * (Mt : ℝ) ^ 2 +
            ((Mi : ℝ) * Ms + (Mr : ℝ) * Ms) * (Mt : ℝ) ^ 2 := add_le_add t1 t2
      _ = a * (Mt : ℝ) ^ 2 := by simp only [a]; ring
  have hcubic : (a + b) * (Mt : ℝ) ^ 2 < (3 / 2 : ℝ) * (Mt : ℝ) ^ 3 := by
    calc (a + b) * (Mt : ℝ) ^ 2
        < (Mt : ℝ) * (Mt : ℝ) ^ 2 := mul_lt_mul_of_pos_right hab_lt (sq_pos_of_pos hMt_pos)
      _ = (Mt : ℝ) ^ 3 := by ring
      _ ≤ (3 / 2 : ℝ) * (Mt : ℝ) ^ 3 := by linarith [pow_pos hMt_pos 3]
  have hpgm_rest : 0 ≤ 2 * (Mt : ℝ) ^ 2 * Mr + Mr * Mi + Mt * Mi +
      (3 / 2 : ℝ) * (Mr : ℝ) ^ 2 * Mt + 3 * Mi + (Mr : ℝ) ^ 3 := by positivity
  calc admmApgIterCost Mt Mr Mi Ms
      = 2 * (Mt : ℝ) * Mr * Mi +
          ((Mt : ℝ) * Mr * ↑(min Mt Mr) + Mt * Mi * Ms + Mt * Mr * Ms) + b := by
        rw [admmApgIterCost]; simp only [b]; ring
    _ ≤ 2 * (Mt : ℝ) * Mr * Mi +
          ((Mt : ℝ) ^ 2 * Mr + Mt * Mi * Ms + Mt * Mr * Ms) + b := by
        linarith [hmin]
    _ ≤ 2 * (Mt : ℝ) * Mr * Mi + a * (Mt : ℝ) ^ 2 + b * (Mt : ℝ) ^ 2 := by
        linarith [ha_le, hb_le]
    _ = 2 * (Mt : ℝ) * Mr * Mi + (a + b) * (Mt : ℝ) ^ 2 := by ring
    _ < 2 * (Mt : ℝ) * Mr * Mi + (3 / 2 : ℝ) * (Mt : ℝ) ^ 3 := by
        linarith [hcubic]
    _ ≤ pgmIterCost Mt Mr Mi := by
        rw [pgmIterCost]; linarith

/-- Verification of the Section IV simulation path-loss gain:
at `C_0 = 10^{-3}` (`-30 dB`), `d = 30 m`, `d_0 = 1 m`, and `\beta = 2`,
`pathLossGain (1 / 1000) 30 1 2 = 1 / 900000`. -/
theorem section4_pathLossGain_value :
    pathLossGain (1 / 1000) 30 1 2 = 1 / 900000 := by
  rw [pathLossGain_def]
  have hrpow : ((30 : ℝ) / 1) ^ (-(2 : ℝ)) = 1 / 900 := by
    rw [div_one, show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  rw [hrpow]; norm_num

end Complexity

end Papers.arxiv_2510_26279
