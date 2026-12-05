module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
public import Papers.arxiv_2504_15276.QMCSDP
public import Papers.arxiv_2504_15276.QMCState
public import Papers.arxiv_2504_15276.GaussianRounding
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analysis of the Quantum MaxCut Algorithm (Lemma 6, Remark 2, and Theorem 2)

This module proves **Lemma 6 (`lem:minimax_reduction`)**, **Remark 2 (`rem:s_t_negative`)**, the
deterministic-matching `PMATCH` expectation lower bound (repaired Eq. `eq:e1_qmc`), the numerical
minimax certificates for `d = 14/15` (`> 0.611`) and `d = 1` (`> 0.614`), and **Theorem 2
(`thm:qmc_improved`)** of `arXiv:2504.15276` (using the repaired complementary angles
`π / 2 - 1.286` / `π / 2 - 1.288` and deterministic SDP-weight matching selection; see
`QMCCounterexamples` for compiling standard-Lean-axiom counterexamples to the literal source
statements).

## Main definitions

* `qmcEPM`, `qmcEPM'`, `qmcEPM''`, `qmcEM`: single-edge approximation ratios (Eqs. 529–535).
* `qmcThetaOpt`, `qmcThetaOptOne`: complementary optimal angles `π / 2 - 1.286` and `π / 2 - 1.288`.

## Main results

* `lem_minimax_reduction`: **Lemma 6 (`lem:minimax_reduction`)**.
* `rem_s_t_negative`: **Remark 2 (`rem:s_t_negative`)**.
* `qmc_minimax_bound_14_15`, `qmc_minimax_bound_one`: certified bounds `> 0.611` and `> 0.614`.
* `expectation_pmatch_ge`: repaired Eq. (`eq:e1_qmc`) for deterministic-matching `PMATCH`.
* `thm_qmc_improved`: **Theorem 2 (`thm:qmc_improved`)** (`> 0.611` under `d = 14 / 15`).
* `thm_qmc_improved_of_d_eq_one`: `> 0.614` bound under `d = 1` (§4.2).
-/

public section

open Matrix Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2504_15276

/-! ### Section 1: Lemma 6 (`lem:minimax_reduction`) -/

section MinimaxReduction

/-- **Lemma 6 (`lem:minimax_reduction`)**: reducing worst-case approximation bounds over a finite
weighted edge set `E` to a single-edge minimax inequality over `b ∈ (0, b_max]`. -/
theorem lem_minimax_reduction {ι : Type*} {k : ℕ} (hk : 0 < k)
    (E : Finset ι) (w b : ι → ℝ) (b_max : ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hb : ∀ e ∈ E, b e ∈ Set.Ioc 0 b_max)
    (a : Fin k → ℝ → ℝ) (μ : Fin k → ℝ)
    (hμ_nn : ∀ l, 0 ≤ μ l) (hμ_sum : ∑ l, μ l = 1)
    {α : ℝ} (hmin : ∀ x ∈ Set.Ioc 0 b_max, α ≤ ∑ l, μ l * (a l x / x)) :
    ∃ l : Fin k, α * (∑ e ∈ E, w e * b e) ≤ ∑ e ∈ E, w e * a l (b e) := by
  have hconv : α * (∑ e ∈ E, w e * b e) ≤ ∑ l : Fin k, μ l * (∑ e ∈ E, w e * a l (b e)) := by
    calc α * (∑ e ∈ E, w e * b e)
        = ∑ e ∈ E, (w e * b e) * α := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ e ∈ E, (w e * b e) * (∑ l : Fin k, μ l * (a l (b e) / b e)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hwb : 0 ≤ w e * b e := mul_nonneg (hw e he) (hb e he).1.le
          exact mul_le_mul_of_nonneg_left (hmin (b e) (hb e he)) hwb
      _ = ∑ e ∈ E, ∑ l : Fin k, μ l * (w e * a l (b e)) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hbe : b e ≠ 0 := (hb e he).1.ne'
          field_simp [hbe]
      _ = ∑ l : Fin k, ∑ e ∈ E, μ l * (w e * a l (b e)) := Finset.sum_comm
      _ = ∑ l : Fin k, μ l * (∑ e ∈ E, w e * a l (b e)) := by
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨l₀, _, hl₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun l => ∑ e ∈ E, w e * a l (b e)) hne
  refine ⟨l₀, hconv.trans ?_⟩
  calc ∑ l : Fin k, μ l * (∑ e ∈ E, w e * a l (b e))
      ≤ ∑ l : Fin k, μ l * (∑ e ∈ E, w e * a l₀ (b e)) :=
        Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hl₀_max l (Finset.mem_univ l)) (hμ_nn l)
    _ = (∑ l : Fin k, μ l) * (∑ e ∈ E, w e * a l₀ (b e)) := (Finset.sum_mul _ _ _).symm
    _ = ∑ e ∈ E, w e * a l₀ (b e) := by rw [hμ_sum, one_mul]

end MinimaxReduction

/-! ### Section 2: Single-Edge Ratios (Eqs. 529–535) and Remark 2 -/

section SingleEdgeRatios

/-- Single-edge `PMATCH` ratio `E_{PM}(θ)` on edges in `M ∪ S̃₂` (`eq:e1_qmc_ratio`). -/
@[expose] noncomputable def qmcEPM (d θ s : ℝ) : ℝ :=
  (1 - brietF3 s * Real.cos θ ^ 2 +
    d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)

/-- Quotient formula for `qmcEPM`. -/
theorem qmcEPM_eq_div (d θ s : ℝ) :
    qmcEPM d θ s =
      (1 - brietF3 s * Real.cos θ ^ 2 +
        d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * max (-(1 + 3 * s) / 2) 0) /
        (1 - 3 * s) := rfl

/-- Single-edge `PMATCH` ratio `E_{PM}'(θ)` with factor `cos θ` (`eq:e1_qmc_ratio_S_0`). -/
@[expose] noncomputable def qmcEPM' (d θ s : ℝ) : ℝ :=
  (1 - brietF3 s * Real.cos θ +
    d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)

/-- Single-edge `PMATCH` ratio `E_{PM}''(θ)` with factor `1` (`eq:e1_qmc_ratio_S_1`). -/
@[expose] noncomputable def qmcEPM'' (d θ s : ℝ) : ℝ :=
  (1 - brietF3 s +
    d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)

/-- Single-edge `MATCH` ratio `E_M` (`eq:e2_qmc_ratio`). -/
@[expose] noncomputable def qmcEM (d s : ℝ) : ℝ :=
  (1 + 3 * d * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)

/-- Quotient formula for `qmcEM`. -/
theorem qmcEM_eq_div (d s : ℝ) :
    qmcEM d s = (1 + 3 * d * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s) := rfl

/-- Ordering on `s ∈ [0, 1/3)` (`main.tex` line 541): `E_{PM}'' ≤ E_{PM}' ≤ E_{PM}`. -/
theorem qmcEPM_order_nonneg {d θ s : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hs0 : 0 ≤ s) (hs1 : s < 1 / 3) :
    qmcEPM'' d θ s ≤ qmcEPM' d θ s ∧ qmcEPM' d θ s ≤ qmcEPM d θ s := by
  have hden : 0 < 1 - 3 * s := by linarith
  have hF : 0 ≤ brietF3 s := brietF3_nonneg hs0
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hc2 : Real.cos θ ^ 2 ≤ Real.cos θ := by nlinarith
  unfold qmcEPM qmcEPM' qmcEPM''
  constructor <;> refine div_le_div_of_nonneg_right ?_ hden.le <;> nlinarith

/-- Ordering on `s ≤ 0` (`main.tex` line 541): `E_{PM} ≤ E_{PM}' ≤ E_{PM}''`. -/
theorem qmcEPM_order_nonpos {d θ s : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (hs : s ≤ 0) :
    qmcEPM d θ s ≤ qmcEPM' d θ s ∧ qmcEPM' d θ s ≤ qmcEPM'' d θ s := by
  have hden : 0 < 1 - 3 * s := by linarith
  have hF : brietF3 s ≤ 0 := by
    have h1 : 0 ≤ brietF3 (-s) := brietF3_nonneg (by linarith)
    rw [brietF3_neg] at h1; linarith
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hc2 : Real.cos θ ^ 2 ≤ Real.cos θ := by nlinarith
  unfold qmcEPM qmcEPM' qmcEPM''
  constructor <;> refine div_le_div_of_nonneg_right ?_ hden.le <;> nlinarith

/-- **Remark 2 (`rem:s_t_negative`)**: for `s ∈ [0, 1/3)` and `θ ∈ [0, π/2]`, `E_M ≥ 1` and
`E_{PM}(θ) ≥ E_{PM}'(θ) ≥ E_{PM}''(θ) ≥ 1`. -/
theorem rem_s_t_negative {d θ s : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hs0 : 0 ≤ s) (hs1 : s < 1 / 3) :
    1 ≤ qmcEM d s ∧ 1 ≤ qmcEPM'' d θ s ∧ 1 ≤ qmcEPM' d θ s ∧ 1 ≤ qmcEPM d θ s := by
  have hden : 0 < 1 - 3 * s := by linarith
  have hmax : max (-(1 + 3 * s) / 2) 0 = 0 := max_eq_right (by linarith)
  have hFle : brietF3 s ≤ s := brietF3_le_self hs0 (by linarith)
  obtain ⟨hord1, hord2⟩ := qmcEPM_order_nonneg (d := d) hθ hs0 hs1
  have hEM : 1 ≤ qmcEM d s := by unfold qmcEM; rw [hmax, le_div_iff₀ hden]; linarith
  have hEPM'' : 1 ≤ qmcEPM'' d θ s := by unfold qmcEPM''; rw [hmax, le_div_iff₀ hden]; linarith
  exact ⟨hEM, hEPM'', hEPM''.trans hord1, (hEPM''.trans hord1).trans hord2⟩

end SingleEdgeRatios

/-! ### Section 3: Certified Minimax Lower Bounds for `d = 14 / 15` and `d = 1` -/

section NumericalMinimax

/-- Repaired optimal QMC entanglement angle `θ = π / 2 - 1.286` for `d = 14 / 15`
(complementary to the literal `1.286` in Algorithm 3 / §4.2 of `arXiv:2504.15276`). -/
@[expose] noncomputable def qmcThetaOpt : ℝ := Real.pi / 2 - 1.286

/-- Complementary-angle formula for `qmcThetaOpt`. -/
theorem qmcThetaOpt_eq_sub : qmcThetaOpt = Real.pi / 2 - 1.286 := rfl

/-- Repaired optimal QMC entanglement angle `θ = π / 2 - 1.288` for `d = 1`
(complementary to the literal `1.288` in §4.2 of `arXiv:2504.15276`). -/
@[expose] noncomputable def qmcThetaOptOne : ℝ := Real.pi / 2 - 1.288

theorem qmcThetaOpt_mem : qmcThetaOpt ∈ Set.Icc 0 (Real.pi / 2) := by
  unfold qmcThetaOpt
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor <;> linarith

theorem qmcThetaOptOne_mem : qmcThetaOptOne ∈ Set.Icc 0 (Real.pi / 2) := by
  unfold qmcThetaOptOne
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor <;> linarith

private theorem sin_cos_qmcThetaOpt_bounds :
    (28096 / 100000 : ℝ) ≤ Real.sin qmcThetaOpt ∧
    (95971 / 100000 : ℝ) ≤ Real.cos qmcThetaOpt := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hθ_lo : (284796 / 1000000 : ℝ) ≤ qmcThetaOpt := by unfold qmcThetaOpt; linarith
  have hθ_hi : qmcThetaOpt ≤ (2847965 / 10000000 : ℝ) := by unfold qmcThetaOpt; linarith
  have hsin_mono : Real.sin (284796 / 1000000 : ℝ) ≤ Real.sin qmcThetaOpt := by
    refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ hθ_lo
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [qmcThetaOpt_mem.1], qmcThetaOpt_mem.2⟩
  have hcos_anti : Real.cos (2847965 / 10000000 : ℝ) ≤ Real.cos qmcThetaOpt := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hθ_hi
    · exact ⟨qmcThetaOpt_mem.1, by linarith [qmcThetaOpt_mem.2, Real.pi_pos]⟩
    · exact ⟨by norm_num, by linarith⟩
  have hsb := Real.sin_bound_ten (x := (284796 / 1000000 : ℝ)) (by norm_num)
  have hcb := Real.cos_bound_ten (x := (2847965 / 10000000 : ℝ)) (by norm_num)
  rw [abs_le] at hsb hcb
  norm_num at hsb hcb
  exact ⟨by linarith, by linarith⟩

private theorem sin_cos_qmcThetaOptOne_bounds :
    (27904 / 100000 : ℝ) ≤ Real.sin qmcThetaOptOne ∧
    (96027 / 100000 : ℝ) ≤ Real.cos qmcThetaOptOne := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hθ_lo : (282796 / 1000000 : ℝ) ≤ qmcThetaOptOne := by unfold qmcThetaOptOne; linarith
  have hθ_hi : qmcThetaOptOne ≤ (2827965 / 10000000 : ℝ) := by unfold qmcThetaOptOne; linarith
  have hsin_mono : Real.sin (282796 / 1000000 : ℝ) ≤ Real.sin qmcThetaOptOne := by
    refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ hθ_lo
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [qmcThetaOptOne_mem.1], qmcThetaOptOne_mem.2⟩
  have hcos_anti : Real.cos (2827965 / 10000000 : ℝ) ≤ Real.cos qmcThetaOptOne := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hθ_hi
    · exact ⟨qmcThetaOptOne_mem.1, by linarith [qmcThetaOptOne_mem.2, Real.pi_pos]⟩
    · exact ⟨by norm_num, by linarith⟩
  have hsb := Real.sin_bound_ten (x := (282796 / 1000000 : ℝ)) (by norm_num)
  have hcb := Real.cos_bound_ten (x := (2827965 / 10000000 : ℝ)) (by norm_num)
  rw [abs_le] at hsb hcb
  norm_num at hsb hcb
  exact ⟨by linarith, by linarith⟩

private theorem brietF3_poly_const_ge :
    (8 / (3 * (3141593 / 1000000 : ℝ)) : ℝ) ≤ 8 / (3 * Real.pi) := by
  have hpi := Real.pi_lt_d6
  have hpos : 0 < 3 * Real.pi := by positivity
  exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)

/-- Core single-edge linear inequality on ALL `s ∈ [-1, 1]` for `d = 14 / 15`, `θ = π/2 - 1.286`,
`μ = 0.861`, achieving strict margin above `0.611`. -/
theorem qmc_edge_margin_14_15 {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    let θ := qmcThetaOpt
    let d : ℝ := 14 / 15
    let μ : ℝ := 861 / 1000
    let α : ℝ := 611 / 1000
    let mpos := max (-(1 + 3 * s) / 2) 0
    let aPM := min (1 - brietF3 s * Real.cos θ ^ 2)
      (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) +
      d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * mpos
    let aM := 1 + 3 * d * mpos
    α * (1 - 3 * s) ≤ μ * aPM + (1 - μ) * aM ∧
      (s < 1 / 3 → α * (1 - 3 * s) < μ * aPM + (1 - μ) * aM) := by
  dsimp only
  set θ := qmcThetaOpt
  set d : ℝ := 14 / 15
  set μ : ℝ := 861 / 1000
  set α : ℝ := 611 / 1000
  set mpos := max (-(1 + 3 * s) / 2) 0
  have hθ := qmcThetaOpt_mem
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos2 : Real.cos θ ^ 2 ≤ Real.cos θ := by nlinarith
  by_cases hs0 : 0 ≤ s
  · -- Case `s ∈ [0, 1]`: `mpos = 0`, `min = 1 - F₃(s)`
    have hF0 : 0 ≤ brietF3 s := brietF3_nonneg hs0
    have hFle : brietF3 s ≤ s := brietF3_le_self hs0 hs.2
    have hmin_eq : min (1 - brietF3 s * Real.cos θ ^ 2)
        (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) = 1 - brietF3 s := by
      have h1 : 1 - brietF3 s ≤ 1 - brietF3 s * Real.cos θ := by nlinarith
      have h2 : 1 - brietF3 s * Real.cos θ ≤ 1 - brietF3 s * Real.cos θ ^ 2 := by nlinarith
      rw [min_eq_right h1, min_eq_right (h1.trans h2)]
    have hmpos0 : mpos = 0 := max_eq_right (by linarith)
    rw [hmin_eq, hmpos0]
    simp only [mul_zero, add_zero]
    dsimp only [μ, α]
    exact ⟨by linarith [hFle, hs0], fun _ => by linarith [hFle, hs0]⟩
  · -- Case `s ∈ [-1, 0)`: set `u = -s ∈ (0, 1]`
    push Not at hs0
    set u := -s
    have hu0 : 0 < u := by linarith
    have hu1 : u ≤ 1 := by linarith [hs.1]
    have hF_eq : brietF3 s = -brietF3 u := by
      rw [show s = -u by ring, brietF3_neg]
    have hFu0 : 0 ≤ brietF3 u := brietF3_nonneg hu0.le
    have hmin_eq : min (1 - brietF3 s * Real.cos θ ^ 2)
        (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) = 1 + brietF3 u * Real.cos θ ^ 2 := by
      rw [hF_eq]
      have h1 : 1 - (-brietF3 u) * Real.cos θ ^ 2 ≤ 1 - (-brietF3 u) * Real.cos θ := by nlinarith
      have h2 : 1 - (-brietF3 u) * Real.cos θ ≤ 1 - (-brietF3 u) := by nlinarith
      rw [min_eq_left h2, min_eq_left h1]; ring
    rw [hmin_eq, hF_eq]
    -- Replace `sin θ`, `cos θ`, `F₃(u)` by certified rational lower bounds
    obtain ⟨hs_lo, hc_lo⟩ := sin_cos_qmcThetaOpt_bounds
    set c_pi : ℝ := 8 / (3 * (3141593 / 1000000 : ℝ))
    have hFu_lo : c_pi * u * (1 + u ^ 2 / 10) ≤ brietF3 u := by
      have h1 := brietF3_ge_poly3 hu0.le hu1
      have h2 := brietF3_poly_const_ge
      have hpos : 0 ≤ u * (1 + u ^ 2 / 10) := by positivity
      calc c_pi * u * (1 + u ^ 2 / 10)
          = c_pi * (u * (1 + u ^ 2 / 10)) := by ring
        _ ≤ (8 / (3 * Real.pi)) * (u * (1 + u ^ 2 / 10)) := mul_le_mul_of_nonneg_right h2 hpos
        _ = (8 / (3 * Real.pi)) * u * (1 + u ^ 2 / 10) := by ring
        _ ≤ brietF3 u := h1
    set s_lo : ℝ := 28096 / 100000
    set c_lo : ℝ := 95971 / 100000
    set F_lo : ℝ := c_pi * u * (1 + u ^ 2 / 10)
    have hFlo_nn : 0 ≤ F_lo := by positivity
    have hmpos_nn : 0 ≤ mpos := le_max_right _ _
    have hmon : μ * (1 + F_lo * c_lo ^ 2 + d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) ≤
        μ * (1 + brietF3 u * Real.cos θ ^ 2 +
          d * Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) := by
      have h1 : F_lo * c_lo ^ 2 ≤ brietF3 u * Real.cos θ ^ 2 := by
        have hc2_le : c_lo ^ 2 ≤ Real.cos θ ^ 2 := by
          dsimp only [θ, c_lo] at hc_lo ⊢
          nlinarith [hc_lo]
        exact mul_le_mul hFu_lo hc2_le (by positivity) hFu0
      have h2 : 1 + F_lo * (1 + s_lo) ≤ 1 - -brietF3 u * (1 + Real.sin θ) := by
        have : F_lo * (1 + s_lo) ≤ brietF3 u * (1 + Real.sin θ) :=
          mul_le_mul hFu_lo (by linarith) (by positivity) hFu0
        linarith
      have h3 : s_lo * (1 + F_lo * (1 + s_lo)) ≤
          Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) :=
        mul_le_mul hs_lo h2 (by positivity) hsin0
      have h4 : d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos ≤
          d * Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) * mpos := by
        have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ d)
        have := mul_le_mul_of_nonneg_right this hmpos_nn
        linarith
      have hμ0 : (0 : ℝ) ≤ μ := by norm_num [μ]
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h4) hμ0]
    have hstrict : α * (1 + 3 * u) <
        μ * (1 + F_lo * c_lo ^ 2 + d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) := by
      by_cases hu_split : u ≤ 1 / 3
      · have hm0 : mpos = 0 := max_eq_right (by linarith)
        rw [hm0]
        simp only [mul_zero, add_zero, F_lo, c_pi, s_lo, c_lo, d, μ, α]
        nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hu0.le]
      · push Not at hu_split
        have hm1 : mpos = (3 * u - 1) / 2 := by
          have : -(1 + 3 * s) / 2 = (3 * u - 1) / 2 := by ring
          rw [show mpos = max (-(1 + 3 * s) / 2) 0 from rfl, this]
          exact max_eq_left (by linarith)
        rw [hm1]
        -- Certified sum-of-squares positivity around `u₀ = 431 / 1000` on `[1/3, 1]`
        set t := u - 431 / 1000
        have ht_ge : -(98 / 1000 : ℝ) ≤ t := by dsimp only [t]; linarith
        have hu_t : u = t + 431 / 1000 := by ring
        rw [show F_lo = c_pi * u * (1 + u ^ 2 / 10) from rfl, hu_t]
        simp only [c_pi, s_lo, c_lo, d, μ, α]
        have hpoly : 0 < (1 : ℝ) - 611 / 1000 * (1 + 3 * (t + 431 / 1000)) +
            (861 / 1000 * (8 / (3 * (3141593 / 1000000)) * (t + 431 / 1000) *
              (1 + (t + 431 / 1000) ^ 2 / 10) * (95971 / 100000) ^ 2 +
            14 / 15 * (28096 / 100000) *
              (1 + 8 / (3 * (3141593 / 1000000)) * (t + 431 / 1000) *
                (1 + (t + 431 / 1000) ^ 2 / 10) * (1 + 28096 / 100000)) *
              ((3 * (t + 431 / 1000) - 1) / 2)) +
            (1 - 861 / 1000) * (3 * (14 / 15) * ((3 * (t + 431 / 1000) - 1) / 2))) := by
          -- Express as `b0 + b1*t + b2*t^2 + b3*t^3 + b4*t^4` with `b3, b4 > 0`
          have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
          have ht4 : 0 ≤ t ^ 4 := by positivity
          have ht3 : -(98 / 1000 : ℝ) * t ^ 2 ≤ t ^ 3 := by
            have : t ^ 3 - (-(98 / 1000 : ℝ) * t ^ 2) = t ^ 2 * (t + 98 / 1000) := by ring
            nlinarith [mul_nonneg ht2 (by linarith : 0 ≤ t + 98 / 1000)]
          nlinarith [sq_nonneg (t - 28 / 100000)]
        linarith
    have h13 : 1 - 3 * s = 1 + 3 * u := by ring
    rw [h13]
    exact ⟨(hstrict.trans_le hmon).le, fun _ => hstrict.trans_le hmon⟩

/-- Core single-edge linear inequality on ALL `s ∈ [-1, 1]` for `d = 1`, `θ = π/2 - 1.288`,
`μ = 0.881`, achieving strict margin above `0.614`. -/
theorem qmc_edge_margin_one {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    let θ := qmcThetaOptOne
    let d : ℝ := 1
    let μ : ℝ := 881 / 1000
    let α : ℝ := 614 / 1000
    let mpos := max (-(1 + 3 * s) / 2) 0
    let aPM := min (1 - brietF3 s * Real.cos θ ^ 2)
      (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) +
      d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * mpos
    let aM := 1 + 3 * d * mpos
    α * (1 - 3 * s) ≤ μ * aPM + (1 - μ) * aM ∧
      (s < 1 / 3 → α * (1 - 3 * s) < μ * aPM + (1 - μ) * aM) := by
  dsimp only
  set θ := qmcThetaOptOne
  set d : ℝ := 1
  set μ : ℝ := 881 / 1000
  set α : ℝ := 614 / 1000
  set mpos := max (-(1 + 3 * s) / 2) 0
  have hθ := qmcThetaOptOne_mem
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos2 : Real.cos θ ^ 2 ≤ Real.cos θ := by nlinarith
  by_cases hs0 : 0 ≤ s
  · have hF0 : 0 ≤ brietF3 s := brietF3_nonneg hs0
    have hFle : brietF3 s ≤ s := brietF3_le_self hs0 hs.2
    have hmin_eq : min (1 - brietF3 s * Real.cos θ ^ 2)
        (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) = 1 - brietF3 s := by
      have h1 : 1 - brietF3 s ≤ 1 - brietF3 s * Real.cos θ := by nlinarith
      have h2 : 1 - brietF3 s * Real.cos θ ≤ 1 - brietF3 s * Real.cos θ ^ 2 := by nlinarith
      rw [min_eq_right h1, min_eq_right (h1.trans h2)]
    have hmpos0 : mpos = 0 := max_eq_right (by linarith)
    rw [hmin_eq, hmpos0]
    simp only [mul_zero, add_zero]
    dsimp only [μ, α, d]
    exact ⟨by linarith [hFle, hs0], fun _ => by linarith [hFle, hs0]⟩
  · push Not at hs0
    set u := -s
    have hu0 : 0 < u := by linarith
    have hu1 : u ≤ 1 := by linarith [hs.1]
    have hF_eq : brietF3 s = -brietF3 u := by
      rw [show s = -u by ring, brietF3_neg]
    have hFu0 : 0 ≤ brietF3 u := brietF3_nonneg hu0.le
    have hmin_eq : min (1 - brietF3 s * Real.cos θ ^ 2)
        (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) = 1 + brietF3 u * Real.cos θ ^ 2 := by
      rw [hF_eq]
      have h1 : 1 - (-brietF3 u) * Real.cos θ ^ 2 ≤ 1 - (-brietF3 u) * Real.cos θ := by nlinarith
      have h2 : 1 - (-brietF3 u) * Real.cos θ ≤ 1 - (-brietF3 u) := by nlinarith
      rw [min_eq_left h2, min_eq_left h1]; ring
    rw [hmin_eq, hF_eq]
    obtain ⟨hs_lo, hc_lo⟩ := sin_cos_qmcThetaOptOne_bounds
    set c_pi : ℝ := 8 / (3 * (3141593 / 1000000 : ℝ))
    have hFu_lo : c_pi * u * (1 + u ^ 2 / 10) ≤ brietF3 u := by
      have h1 := brietF3_ge_poly3 hu0.le hu1
      have h2 := brietF3_poly_const_ge
      have hpos : 0 ≤ u * (1 + u ^ 2 / 10) := by positivity
      calc c_pi * u * (1 + u ^ 2 / 10)
          = c_pi * (u * (1 + u ^ 2 / 10)) := by ring
        _ ≤ (8 / (3 * Real.pi)) * (u * (1 + u ^ 2 / 10)) := mul_le_mul_of_nonneg_right h2 hpos
        _ = (8 / (3 * Real.pi)) * u * (1 + u ^ 2 / 10) := by ring
        _ ≤ brietF3 u := h1
    set s_lo : ℝ := 27904 / 100000
    set c_lo : ℝ := 96027 / 100000
    set F_lo : ℝ := c_pi * u * (1 + u ^ 2 / 10)
    have hFlo_nn : 0 ≤ F_lo := by positivity
    have hmpos_nn : 0 ≤ mpos := le_max_right _ _
    have hmon : μ * (1 + F_lo * c_lo ^ 2 + d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) ≤
        μ * (1 + brietF3 u * Real.cos θ ^ 2 +
          d * Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) := by
      have h1 : F_lo * c_lo ^ 2 ≤ brietF3 u * Real.cos θ ^ 2 := by
        have hc2_le : c_lo ^ 2 ≤ Real.cos θ ^ 2 := by
          dsimp only [θ, c_lo] at hc_lo ⊢
          nlinarith [hc_lo]
        exact mul_le_mul hFu_lo hc2_le (by positivity) hFu0
      have h2 : 1 + F_lo * (1 + s_lo) ≤ 1 - -brietF3 u * (1 + Real.sin θ) := by
        have : F_lo * (1 + s_lo) ≤ brietF3 u * (1 + Real.sin θ) :=
          mul_le_mul hFu_lo (by linarith) (by positivity) hFu0
        linarith
      have h3 : s_lo * (1 + F_lo * (1 + s_lo)) ≤
          Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) :=
        mul_le_mul hs_lo h2 (by positivity) hsin0
      have h4 : d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos ≤
          d * Real.sin θ * (1 - -brietF3 u * (1 + Real.sin θ)) * mpos := by
        have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ d)
        have := mul_le_mul_of_nonneg_right this hmpos_nn
        linarith
      have hμ0 : (0 : ℝ) ≤ μ := by norm_num [μ]
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h4) hμ0]
    have hstrict : α * (1 + 3 * u) <
        μ * (1 + F_lo * c_lo ^ 2 + d * s_lo * (1 + F_lo * (1 + s_lo)) * mpos) +
        (1 - μ) * (1 + 3 * d * mpos) := by
      by_cases hu_split : u ≤ 1 / 3
      · have hm0 : mpos = 0 := max_eq_right (by linarith)
        rw [hm0]
        simp only [mul_zero, add_zero, F_lo, c_pi, s_lo, c_lo, d, μ, α]
        nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hu0.le]
      · push Not at hu_split
        have hm1 : mpos = (3 * u - 1) / 2 := by
          have : -(1 + 3 * s) / 2 = (3 * u - 1) / 2 := by ring
          rw [show mpos = max (-(1 + 3 * s) / 2) 0 from rfl, this]
          exact max_eq_left (by linarith)
        rw [hm1]
        set t := u - 424 / 1000
        have ht_ge : -(91 / 1000 : ℝ) ≤ t := by dsimp only [t]; linarith
        have hu_t : u = t + 424 / 1000 := by ring
        rw [show F_lo = c_pi * u * (1 + u ^ 2 / 10) from rfl, hu_t]
        simp only [c_pi, s_lo, c_lo, d, μ, α]
        have hpoly : 0 < (1 : ℝ) - 614 / 1000 * (1 + 3 * (t + 424 / 1000)) +
            (881 / 1000 * (8 / (3 * (3141593 / 1000000)) * (t + 424 / 1000) *
              (1 + (t + 424 / 1000) ^ 2 / 10) * (96027 / 100000) ^ 2 +
            1 * (27904 / 100000) *
              (1 + 8 / (3 * (3141593 / 1000000)) * (t + 424 / 1000) *
                (1 + (t + 424 / 1000) ^ 2 / 10) * (1 + 27904 / 100000)) *
              ((3 * (t + 424 / 1000) - 1) / 2)) +
            (1 - 881 / 1000) * (3 * 1 * ((3 * (t + 424 / 1000) - 1) / 2))) := by
          have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
          have ht4 : 0 ≤ t ^ 4 := by positivity
          have ht3 : -(91 / 1000 : ℝ) * t ^ 2 ≤ t ^ 3 := by
            have : t ^ 3 - (-(91 / 1000 : ℝ) * t ^ 2) = t ^ 2 * (t + 91 / 1000) := by ring
            nlinarith [mul_nonneg ht2 (by linarith : 0 ≤ t + 91 / 1000)]
          nlinarith [sq_nonneg (t + 8 / 100000)]
        linarith
    have h13 : 1 - 3 * s = 1 + 3 * u := by ring
    rw [h13]
    exact ⟨(hstrict.trans_le hmon).le, fun _ => hstrict.trans_le hmon⟩

/-- Certified minimax ratio bound `> 0.611` for `d = 14 / 15` on `s ∈ [-1, 1/3)` (`main.tex` line
549, at the complementary angle `θ = π/2 - 1.286` and `μ = 0.861`). -/
theorem qmc_minimax_bound_14_15 {s : ℝ} (hs : s ∈ Set.Ico (-1 : ℝ) (1 / 3)) :
    (611 / 1000 : ℝ) <
      (861 / 1000) * min (qmcEPM (14 / 15) qmcThetaOpt s)
        (min (qmcEPM' (14 / 15) qmcThetaOpt s) (qmcEPM'' (14 / 15) qmcThetaOpt s)) +
      (1 - 861 / 1000) * qmcEM (14 / 15) s := by
  have hden : 0 < 1 - 3 * s := by linarith [hs.2]
  have hmargin := (qmc_edge_margin_14_15 ⟨hs.1, by linarith [hs.2]⟩).2 hs.2
  have hmd : ∀ a b : ℝ, min (a / (1 - 3 * s)) (b / (1 - 3 * s)) = min a b / (1 - 3 * s) :=
    fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hden.le)]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hden.le)]
  have hmin_div : min (qmcEPM (14 / 15) qmcThetaOpt s)
      (min (qmcEPM' (14 / 15) qmcThetaOpt s) (qmcEPM'' (14 / 15) qmcThetaOpt s)) =
      (min (1 - brietF3 s * Real.cos qmcThetaOpt ^ 2)
        (min (1 - brietF3 s * Real.cos qmcThetaOpt) (1 - brietF3 s)) +
        (14 / 15 : ℝ) * Real.sin qmcThetaOpt *
          (1 - brietF3 s * (1 + Real.sin qmcThetaOpt)) * max (-(1 + 3 * s) / 2) 0) /
        (1 - 3 * s) := by
    unfold qmcEPM qmcEPM' qmcEPM''
    rw [hmd, hmd, ← min_add_add_right, ← min_add_add_right]
  rw [hmin_div, qmcEM]
  have hcomb : (861 / 1000 : ℝ) * ((min (1 - brietF3 s * Real.cos qmcThetaOpt ^ 2)
      (min (1 - brietF3 s * Real.cos qmcThetaOpt) (1 - brietF3 s)) +
      (14 / 15 : ℝ) * Real.sin qmcThetaOpt *
        (1 - brietF3 s * (1 + Real.sin qmcThetaOpt)) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)) +
      (1 - 861 / 1000) * ((1 + 3 * (14 / 15 : ℝ) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)) =
      ((861 / 1000 : ℝ) * (min (1 - brietF3 s * Real.cos qmcThetaOpt ^ 2)
        (min (1 - brietF3 s * Real.cos qmcThetaOpt) (1 - brietF3 s)) +
        (14 / 15 : ℝ) * Real.sin qmcThetaOpt *
          (1 - brietF3 s * (1 + Real.sin qmcThetaOpt)) * max (-(1 + 3 * s) / 2) 0) +
        (1 - 861 / 1000) * (1 + 3 * (14 / 15 : ℝ) * max (-(1 + 3 * s) / 2) 0)) / (1 - 3 * s) := by
    ring
  rw [hcomb, lt_div_iff₀ hden]
  exact hmargin

/-- Certified minimax ratio bound `> 0.614` for `d = 1` on `s ∈ [-1, 1/3)` (`main.tex` line 549,
at the complementary angle `θ = π/2 - 1.288` and `μ = 0.881`). -/
theorem qmc_minimax_bound_one {s : ℝ} (hs : s ∈ Set.Ico (-1 : ℝ) (1 / 3)) :
    (614 / 1000 : ℝ) <
      (881 / 1000) * min (qmcEPM 1 qmcThetaOptOne s)
        (min (qmcEPM' 1 qmcThetaOptOne s) (qmcEPM'' 1 qmcThetaOptOne s)) +
      (1 - 881 / 1000) * qmcEM 1 s := by
  have hden : 0 < 1 - 3 * s := by linarith [hs.2]
  have hmargin := (qmc_edge_margin_one ⟨hs.1, by linarith [hs.2]⟩).2 hs.2
  have hmd : ∀ a b : ℝ, min (a / (1 - 3 * s)) (b / (1 - 3 * s)) = min a b / (1 - 3 * s) :=
    fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hden.le)]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hden.le)]
  have hmin_div : min (qmcEPM 1 qmcThetaOptOne s)
      (min (qmcEPM' 1 qmcThetaOptOne s) (qmcEPM'' 1 qmcThetaOptOne s)) =
      (min (1 - brietF3 s * Real.cos qmcThetaOptOne ^ 2)
        (min (1 - brietF3 s * Real.cos qmcThetaOptOne) (1 - brietF3 s)) +
        (1 : ℝ) * Real.sin qmcThetaOptOne *
          (1 - brietF3 s * (1 + Real.sin qmcThetaOptOne)) * max (-(1 + 3 * s) / 2) 0) /
        (1 - 3 * s) := by
    unfold qmcEPM qmcEPM' qmcEPM''
    rw [hmd, hmd, ← min_add_add_right, ← min_add_add_right]
  rw [hmin_div, qmcEM]
  have hcomb : (881 / 1000 : ℝ) * ((min (1 - brietF3 s * Real.cos qmcThetaOptOne ^ 2)
      (min (1 - brietF3 s * Real.cos qmcThetaOptOne) (1 - brietF3 s)) +
      (1 : ℝ) * Real.sin qmcThetaOptOne *
        (1 - brietF3 s * (1 + Real.sin qmcThetaOptOne)) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)) +
      (1 - 881 / 1000) * ((1 + 3 * (1 : ℝ) * max (-(1 + 3 * s) / 2) 0) / (1 - 3 * s)) =
      ((881 / 1000 : ℝ) * (min (1 - brietF3 s * Real.cos qmcThetaOptOne ^ 2)
        (min (1 - brietF3 s * Real.cos qmcThetaOptOne) (1 - brietF3 s)) +
        (1 : ℝ) * Real.sin qmcThetaOptOne *
          (1 - brietF3 s * (1 + Real.sin qmcThetaOptOne)) * max (-(1 + 3 * s) / 2) 0) +
        (1 - 881 / 1000) * (1 + 3 * (1 : ℝ) * max (-(1 + 3 * s) / 2) 0)) / (1 - 3 * s) := by
    ring
  rw [hcomb, lt_div_iff₀ hden]
  exact hmargin

end NumericalMinimax

/-! ### Section 4: Repaired `PMATCH` Expectation Bound and Theorem 2 (`thm:qmc_improved`) -/

section Theorem2

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem integral_blochDotSym2 {S : Matrix V V ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ v, S v v = 1) (e : Sym2 V) :
    ∫ Z, blochDotSym2 (prodRoundBloch S hS Z) e ∂(stdGaussianMat V) =
      brietF3 (sym2Entry S e) := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [sym2Entry_eq_of_isSymm hS.isHermitian.isSymm i j]
    simp only [blochDotSym2_mk]
    exact integral_prodRoundBloch_dotProduct hS hdiag i j

private theorem integrable_blochDotSym2 {S : Matrix V V ℝ} (hS : S.PosSemidef) (e : Sym2 V) :
    Integrable (fun Z => blochDotSym2 (prodRoundBloch S hS Z) e) (stdGaussianMat V) := by
  induction e using Sym2.ind with
  | _ i j =>
    simp only [blochDotSym2_mk]
    exact integrable_prodRoundBloch_dotProduct hS i j

/-- **Repaired Eq. (`eq:e1_qmc`)**: choosing the matching `M` deterministically as a maximum-weight
integral matching for the SDP expected rescaled weights
`u_e = w_e (sin θ (1 - F₃(s_e)(1 + sin θ)) / 2)⁺` eliminates random-set correlation and yields the
exact expectation lower bound of Eq. (`eq:e1_qmc`) for `PMATCH(θ)`. -/
theorem expectation_pmatch_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {d : ℝ} (hd0 : 0 ≤ d)
    {S : Matrix V V ℝ} (hS : IsQMCSDPCorrelation G d S) (θ : ℝ) :
    ∃ M : Finset (Sym2 V), ∃ hM : IsMatchingSet G M,
      (∀ e ∈ M, 0 ≤ Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) / 2) ∧
      ∑ e ∈ G.edgeFinset, w e / 2 *
        (min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
          (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) +
          d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
            max (-(1 + 3 * sym2Entry S e) / 2) 0) ≤
      ∫ Z, ((qmcHamiltonian G w *
          pmatchState G M hM (prodRoundBloch S hS.posSemidef Z) θ).trace).re
        ∂(stdGaussianMat V) := by
  let u : Sym2 V → ℝ := pmatchRescaledWeight w (fun e => brietF3 (sym2Entry S e)) θ
  have hu : ∀ e ∈ G.edgeFinset, 0 ≤ u e := fun e he =>
    mul_nonneg (hw e he) (le_max_right _ _)
  obtain ⟨M₀, hM₀, hM₀_max⟩ := exists_maxIntegralMatching G u
  -- Drop negative-gain edges without decreasing total rescaled weight `u`
  let M := M₀.filter fun e =>
    0 ≤ Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) / 2
  have hM_sub : M ⊆ M₀ := Finset.filter_subset _ _
  have hM : IsMatchingSet G M :=
    ⟨hM_sub.trans hM₀.1, fun e₁ h₁ e₂ h₂ => hM₀.2 e₁ (hM_sub h₁) e₂ (hM_sub h₂)⟩
  have hM_nn : ∀ e ∈ M,
      0 ≤ Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) / 2 :=
    fun e he => (Finset.mem_filter.mp he).2
  have hM_wt : ∑ e ∈ M,
      w e / 2 * (Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ))) =
      maxIntegralMatching G u := by
    have h1 : ∑ e ∈ M, u e = ∑ e ∈ M₀, u e := by
      rw [← Finset.sum_sdiff hM_sub]
      have hzero : ∑ e ∈ M₀ \ M, u e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hlt : ¬(0 ≤ Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) / 2) := by
          intro hge
          exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hge⟩)
        push Not at hlt
        simp only [u, pmatchRescaledWeight_eq_mul_max, max_eq_right hlt.le, mul_zero]
      rw [hzero, zero_add]
    rw [← hM₀_max, ← h1]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [u, pmatchRescaledWeight_eq_mul_max, max_eq_left (hM_nn e he)]
    ring
  refine ⟨M, hM, hM_nn, ?_⟩
  -- Apply `pmatch_energy_eq` pointwise and integrate linearly over `stdGaussianMat V`
  have hpt : ∀ Z,
      ((qmcHamiltonian G w * pmatchState G M hM (prodRoundBloch S hS.posSemidef Z) θ).trace).re =
      (∑ e ∈ G.edgeFinset,
        w e / 2 * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * Real.cos θ ^ 2)) +
      (∑ e ∈ M, w e / 2 * (Real.sin θ *
        (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * (1 + Real.sin θ)))) -
      (∑ e ∈ unmatchedEdgesS0 G M,
        w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 * Real.sin θ ^ 2) +
      (∑ e ∈ unmatchedEdgesS1 G M,
        w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 *
          (Real.cos θ ^ 2 - Real.cos θ)) :=
    fun Z => pmatch_energy_eq G w M hM (prodRoundBloch_unit hS.posSemidef Z) θ
  simp_rw [hpt]
  have hint1 : Integrable (fun Z => ∑ e ∈ G.edgeFinset,
      w e / 2 * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * Real.cos θ ^ 2))
      (stdGaussianMat V) := by
    refine MeasureTheory.integrable_finsetSum _ fun e _ => ?_
    exact ((integrable_const 1).sub
      ((integrable_blochDotSym2 hS.posSemidef e).mul_const _)).const_mul _
  have hint2 : Integrable (fun Z => ∑ e ∈ M, w e / 2 *
      (Real.sin θ * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * (1 + Real.sin θ))))
      (stdGaussianMat V) := by
    refine MeasureTheory.integrable_finsetSum _ fun e _ => ?_
    exact (((integrable_const 1).sub
      ((integrable_blochDotSym2 hS.posSemidef e).mul_const _)).const_mul _).const_mul _
  have hint3 : Integrable (fun Z => ∑ e ∈ unmatchedEdgesS0 G M,
      w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 * Real.sin θ ^ 2)
      (stdGaussianMat V) := by
    refine MeasureTheory.integrable_finsetSum _ fun e _ => ?_
    exact ((((integrable_blochDotSym2 hS.posSemidef e).const_mul _).div_const _).mul_const _)
  have hint4 : Integrable (fun Z => ∑ e ∈ unmatchedEdgesS1 G M,
      w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 *
        (Real.cos θ ^ 2 - Real.cos θ))
      (stdGaussianMat V) := by
    refine MeasureTheory.integrable_finsetSum _ fun e _ => ?_
    exact ((((integrable_blochDotSym2 hS.posSemidef e).const_mul _).div_const _).mul_const _)
  have hint12 : Integrable (fun Z =>
      (∑ e ∈ G.edgeFinset,
        w e / 2 * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * Real.cos θ ^ 2)) +
      (∑ e ∈ M, w e / 2 * (Real.sin θ *
        (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * (1 + Real.sin θ)))))
      (stdGaussianMat V) := hint1.add hint2
  have hint123 : Integrable (fun Z =>
      (∑ e ∈ G.edgeFinset,
        w e / 2 * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * Real.cos θ ^ 2)) +
      (∑ e ∈ M, w e / 2 * (Real.sin θ *
        (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * (1 + Real.sin θ)))) -
      (∑ e ∈ unmatchedEdgesS0 G M,
        w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 * Real.sin θ ^ 2))
      (stdGaussianMat V) := hint12.sub hint3
  rw [integral_add hint123 hint4, integral_sub hint12 hint3, integral_add hint1 hint2]
  have heval1 : ∫ Z, (∑ e ∈ G.edgeFinset, w e / 2 *
      (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * Real.cos θ ^ 2))
        ∂(stdGaussianMat V) =
      ∑ e ∈ G.edgeFinset, w e / 2 * (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_const_mul,
        integral_sub (integrable_const 1) ((integrable_blochDotSym2 hS.posSemidef e).mul_const _),
        integral_const, probReal_univ, one_smul, integral_mul_const,
        integral_blochDotSym2 hS.posSemidef hS.diag e]
    · intro e _
      exact ((integrable_const 1).sub
        ((integrable_blochDotSym2 hS.posSemidef e).mul_const _)).const_mul _
  have heval2 : ∫ Z, (∑ e ∈ M, w e / 2 *
      (Real.sin θ * (1 - blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e * (1 + Real.sin θ))))
        ∂(stdGaussianMat V) =
      ∑ e ∈ M, w e / 2 * (Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ))) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_const_mul, integral_const_mul,
        integral_sub (integrable_const 1) ((integrable_blochDotSym2 hS.posSemidef e).mul_const _),
        integral_const, probReal_univ, one_smul, integral_mul_const,
        integral_blochDotSym2 hS.posSemidef hS.diag e]
    · intro e _
      exact (((integrable_const 1).sub
        ((integrable_blochDotSym2 hS.posSemidef e).mul_const _)).const_mul _).const_mul _
  have heval3 : ∫ Z, (∑ e ∈ unmatchedEdgesS0 G M,
      w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 * Real.sin θ ^ 2)
        ∂(stdGaussianMat V) =
      ∑ e ∈ unmatchedEdgesS0 G M, w e * brietF3 (sym2Entry S e) / 2 * Real.sin θ ^ 2 := by
    rw [MeasureTheory.integral_finsetSum _ fun e _ =>
      ((((integrable_blochDotSym2 hS.posSemidef e).const_mul _).div_const _).mul_const _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_mul_const, integral_div, integral_const_mul,
      integral_blochDotSym2 hS.posSemidef hS.diag e]
  have heval4 : ∫ Z, (∑ e ∈ unmatchedEdgesS1 G M,
      w e * blochDotSym2 (prodRoundBloch S hS.posSemidef Z) e / 2 * (Real.cos θ ^ 2 - Real.cos θ))
        ∂(stdGaussianMat V) =
      ∑ e ∈ unmatchedEdgesS1 G M,
        w e * brietF3 (sym2Entry S e) / 2 * (Real.cos θ ^ 2 - Real.cos θ) := by
    rw [MeasureTheory.integral_finsetSum _ fun e _ =>
      ((((integrable_blochDotSym2 hS.posSemidef e).const_mul _).div_const _).mul_const _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_mul_const, integral_div, integral_const_mul,
      integral_blochDotSym2 hS.posSemidef hS.diag e]
  rw [heval1, heval2, heval3, heval4, hM_wt]
  -- Apply matching-polytope constraint `hS.matching_le u hu`
  have hpoly := hS.matching_le u hu
  have hpoly_lb : ∑ e ∈ G.edgeFinset, w e / 2 *
      (d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
        max (-(1 + 3 * sym2Entry S e) / 2) 0) ≤ maxIntegralMatching G u := by
    refine le_trans ?_ hpoly
    refine Finset.sum_le_sum fun e he => ?_
    simp only [u, pmatchRescaledWeight_eq_mul_max]
    have hle := le_max_left (Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) / 2) 0
    have hfac : 0 ≤ w e * d * max (-(1 + 3 * sym2Entry S e) / 2) 0 :=
      mul_nonneg (mul_nonneg (hw e he) hd0) (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hfac
    linarith
  -- Combine `S̃₀` and `S̃₁` corrections into the single-edge minimum
  have hS0_sub : unmatchedEdgesS0 G M ⊆ G.edgeFinset :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hS1_sub : unmatchedEdgesS1 G M ⊆ G.edgeFinset :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hdisj : ∀ e, e ∈ unmatchedEdgesS0 G M → e ∉ unmatchedEdgesS1 G M := fun e h0 h1 => by
    obtain ⟨_, ⟨v, hv, hmv⟩, _⟩ := Finset.mem_filter.mp h1
    exact (Finset.mem_filter.mp h0).2 v hv hmv
  have hcorr : ∑ e ∈ G.edgeFinset, w e / 2 *
      min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
        (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) ≤
      (∑ e ∈ G.edgeFinset, w e / 2 * (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)) -
      (∑ e ∈ unmatchedEdgesS0 G M, w e * brietF3 (sym2Entry S e) / 2 * Real.sin θ ^ 2) +
      (∑ e ∈ unmatchedEdgesS1 G M,
        w e * brietF3 (sym2Entry S e) / 2 * (Real.cos θ ^ 2 - Real.cos θ)) := by
    rw [← Finset.inter_eq_right.mpr hS0_sub,
      ← Finset.sum_ite_mem G.edgeFinset (unmatchedEdgesS0 G M),
      ← Finset.inter_eq_right.mpr hS1_sub,
      ← Finset.sum_ite_mem G.edgeFinset (unmatchedEdgesS1 G M),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hwe : 0 ≤ w e / 2 := div_nonneg (hw e he) zero_le_two
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    by_cases h0 : e ∈ unmatchedEdgesS0 G M
    · rw [ite_eq_left h0, ite_eq_right (hdisj e h0), hsc]
      have hmin_le : min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
          (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) ≤
          1 - brietF3 (sym2Entry S e) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have heq : w e / 2 * (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2) -
          w e * brietF3 (sym2Entry S e) / 2 * (1 - Real.cos θ ^ 2) + 0 =
          w e / 2 * (1 - brietF3 (sym2Entry S e)) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hmin_le hwe
    · by_cases h1 : e ∈ unmatchedEdgesS1 G M
      · rw [ite_eq_right h0, ite_eq_left h1]
        have hmin_le : min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
            (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) ≤
            1 - brietF3 (sym2Entry S e) * Real.cos θ :=
          (min_le_right _ _).trans (min_le_left _ _)
        have heq : w e / 2 * (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2) - 0 +
            w e * brietF3 (sym2Entry S e) / 2 * (Real.cos θ ^ 2 - Real.cos θ) =
            w e / 2 * (1 - brietF3 (sym2Entry S e) * Real.cos θ) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hmin_le hwe
      · rw [ite_eq_right h0, ite_eq_right h1, sub_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hwe
  have hsplit_lhs : ∑ e ∈ G.edgeFinset, w e / 2 *
      (min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
        (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) +
        d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
          max (-(1 + 3 * sym2Entry S e) / 2) 0) =
      (∑ e ∈ G.edgeFinset, w e / 2 *
        min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
          (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e)))) +
      (∑ e ∈ G.edgeFinset, w e / 2 *
        (d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
          max (-(1 + 3 * sym2Entry S e) / 2) 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  linarith

/-- Existence of a deterministic sample `Z` achieving at least the Gaussian expectation. -/
private theorem exists_pmatch_ge_expectation (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (θ : ℝ) :
    ∃ Z : Fin 3 → EuclideanSpace ℝ V,
      ∫ Z', ((qmcHamiltonian G w * pmatchState G M hM (prodRoundBloch S hS Z') θ).trace).re
          ∂(stdGaussianMat V) ≤
        ((qmcHamiltonian G w * pmatchState G M hM (prodRoundBloch S hS Z) θ).trace).re := by
  set f : (Fin 3 → EuclideanSpace ℝ V) → ℝ := fun Z =>
    ((qmcHamiltonian G w * pmatchState G M hM (prodRoundBloch S hS Z) θ).trace).re
  set E := ∫ Z', f Z' ∂(stdGaussianMat V)
  have hf_int : Integrable f (stdGaussianMat V) := by
    have hpt : ∀ Z, f Z =
        (∑ e ∈ G.edgeFinset,
          w e / 2 * (1 - blochDotSym2 (prodRoundBloch S hS Z) e * Real.cos θ ^ 2)) +
        (∑ e ∈ M, w e / 2 *
          (Real.sin θ * (1 - blochDotSym2 (prodRoundBloch S hS Z) e * (1 + Real.sin θ)))) -
        (∑ e ∈ unmatchedEdgesS0 G M,
          w e * blochDotSym2 (prodRoundBloch S hS Z) e / 2 * Real.sin θ ^ 2) +
        (∑ e ∈ unmatchedEdgesS1 G M,
          w e * blochDotSym2 (prodRoundBloch S hS Z) e / 2 * (Real.cos θ ^ 2 - Real.cos θ)) :=
      fun Z => pmatch_energy_eq G w M hM (prodRoundBloch_unit hS Z) θ
    have heq : f = _ := funext hpt
    rw [heq]
    refine (((MeasureTheory.integrable_finsetSum _ fun e _ =>
        ((integrable_const 1).sub ((integrable_blochDotSym2 hS e).mul_const _)).const_mul _).add
      (MeasureTheory.integrable_finsetSum _ fun e _ =>
        (((integrable_const 1).sub
          ((integrable_blochDotSym2 hS e).mul_const _)).const_mul _).const_mul _)).sub
      (MeasureTheory.integrable_finsetSum _ fun e _ =>
        (((integrable_blochDotSym2 hS e).const_mul _).div_const _).mul_const _)).add
      (MeasureTheory.integrable_finsetSum _ fun e _ =>
        (((integrable_blochDotSym2 hS e).const_mul _).div_const _).mul_const _)
  by_contra hnot
  push Not at hnot
  have hpos : 0 < ∫ Z, (E - f Z) ∂(stdGaussianMat V) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun Z => sub_nonneg.mpr (hnot Z).le)
      ((integrable_const E).sub hf_int)]
    have hsupp : Function.support (fun Z => E - f Z) = Set.univ := by
      ext Z
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (sub_pos.mpr (hnot Z)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const E) hf_int, integral_const, probReal_univ, one_smul,
    sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- Generic combining theorem: given any `d > 0`, `θ ∈ [0, π/2]`, `μ ∈ [0, 1]`, `α ≥ 0` satisfying
the single-edge margin inequality on `[-1, 1]`, choosing the better of `MATCH` and
deterministic-matching `PMATCH(θ)` achieves an `α`-approximation to QMC. -/
private theorem qmc_combined_of_margin (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {d θ μ α : ℝ}
    (hd : StrengthenedMonogamyHypothesis d)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hα_nn : 0 ≤ α)
    (hmargin : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      let mpos := max (-(1 + 3 * s) / 2) 0
      let aPM := min (1 - brietF3 s * Real.cos θ ^ 2)
        (min (1 - brietF3 s * Real.cos θ) (1 - brietF3 s)) +
        d * Real.sin θ * (1 - brietF3 s * (1 + Real.sin θ)) * mpos
      let aM := 1 + 3 * d * mpos
      α * (1 - 3 * s) ≤ μ * aPM + (1 - μ) * aM ∧
        (s < 1 / 3 → α * (1 - 3 * s) < μ * aPM + (1 - μ) * aM)) :
    ∃ ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ, Cslib.Quantum.IsDensityMatrix ρ ∧
      α * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
        ((qmcHamiltonian G w * ρ).trace).re ∧
      (0 < maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) →
        α * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) <
          ((qmcHamiltonian G w * ρ).trace).re) := by
  have hd_pos : 0 < d := ((strengthenedMonogamyHypothesis_iff d).mp hd).1
  obtain ⟨S, hS, hlam_le⟩ := exists_optimal_qmcSDP G w hd
  obtain ⟨ρM, hρM_dm, hρM_en⟩ := exists_matchState_optimal G w
  obtain ⟨M, hM, _, hPM_exp⟩ := expectation_pmatch_ge G hw hd_pos.le hS θ
  obtain ⟨Z, hZ_ge⟩ := exists_pmatch_ge_expectation G w M hM hS.posSemidef θ
  set ρPM := pmatchState G M hM (prodRoundBloch S hS.posSemidef Z) θ
  have hρPM_dm : Cslib.Quantum.IsDensityMatrix ρPM :=
    pmatchState_isDensityMatrix G M hM (prodRoundBloch_unit hS.posSemidef Z) θ
  have hS_icc : ∀ e : Sym2 V, sym2Entry S e ∈ Set.Icc (-1 : ℝ) 1 := fun e => by
    induction e using Sym2.ind with
    | _ i j =>
      rw [sym2Entry_eq_of_isSymm hS.posSemidef.isHermitian.isSymm i j]
      exact abs_le.mp (abs_entry_le_one_of_posSemidef_diag_one hS.posSemidef hS.diag i j)
  -- MATCH lower bound via Eq. (14) applied to `u = w`
  have hM_lb : ∑ e ∈ G.edgeFinset, w e / 2 * (1 + 3 * d * max (-(1 + 3 * sym2Entry S e) / 2) 0) ≤
      ((qmcHamiltonian G w * ρM).trace).re := by
    rw [hρM_en]
    have hpoly := hS.matching_le w hw
    have hrew : ∑ e ∈ G.edgeFinset, w e / 2 * (1 + 3 * d * max (-(1 + 3 * sym2Entry S e) / 2) 0) =
        (3 * ∑ e ∈ G.edgeFinset, w e * d * max (-(1 + 3 * sym2Entry S e) / 2) 0 +
          totalWeight G w) / 2 := by
      rw [totalWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hPM_lb : ∑ e ∈ G.edgeFinset, w e / 2 *
      (min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
        (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) +
        d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
          max (-(1 + 3 * sym2Entry S e) / 2) 0) ≤
      ((qmcHamiltonian G w * ρPM).trace).re := hPM_exp.trans hZ_ge
  -- Convex combination `μ * E(ρPM) + (1 - μ) * E(ρM)`
  have hcomb_ge : α * qmcSDPObjective G w S ≤
      μ * ((qmcHamiltonian G w * ρPM).trace).re +
      (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re := by
    have h1 := mul_le_mul_of_nonneg_left hPM_lb hμ.1
    have h2 := mul_le_mul_of_nonneg_left hM_lb (sub_nonneg.mpr hμ.2)
    have hsum : α * qmcSDPObjective G w S ≤
        μ * (∑ e ∈ G.edgeFinset, w e / 2 *
          (min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
            (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) +
            d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
              max (-(1 + 3 * sym2Entry S e) / 2) 0)) +
        (1 - μ) * (∑ e ∈ G.edgeFinset, w e / 2 *
          (1 + 3 * d * max (-(1 + 3 * sym2Entry S e) / 2) 0)) := by
      rw [qmcSDPObjective_eq_sum]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have hm := (hmargin (sym2Entry S e) (hS_icc e)).1
      have hwe : 0 ≤ w e / 2 := div_nonneg (hw e he) zero_le_two
      have hmul := mul_le_mul_of_nonneg_left hm hwe
      linarith
    linarith
  have hcomb_strict : 0 < qmcSDPObjective G w S →
      α * qmcSDPObjective G w S <
        μ * ((qmcHamiltonian G w * ρPM).trace).re +
        (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re := by
    intro hpos
    have hex : ∃ e ∈ G.edgeFinset, 0 < w e ∧ sym2Entry S e < 1 / 3 := by
      by_contra hall
      push Not at hall
      have hle0 : qmcSDPObjective G w S ≤ 0 := by
        rw [qmcSDPObjective_eq_sum]
        refine Finset.sum_nonpos fun e he => ?_
        by_cases hw0 : w e = 0
        · rw [hw0, zero_mul]
        · have hwpos : 0 < w e := lt_of_le_of_ne (hw e he) (Ne.symm hw0)
          have hge := hall e he hwpos
          exact mul_nonpos_of_nonneg_of_nonpos hwpos.le (by linarith)
      linarith
    obtain ⟨e₀, he₀, hwe₀, hs₀⟩ := hex
    have h1 := mul_le_mul_of_nonneg_left hPM_lb hμ.1
    have h2 := mul_le_mul_of_nonneg_left hM_lb (sub_nonneg.mpr hμ.2)
    have hsum : α * qmcSDPObjective G w S <
        μ * (∑ e ∈ G.edgeFinset, w e / 2 *
          (min (1 - brietF3 (sym2Entry S e) * Real.cos θ ^ 2)
            (min (1 - brietF3 (sym2Entry S e) * Real.cos θ) (1 - brietF3 (sym2Entry S e))) +
            d * Real.sin θ * (1 - brietF3 (sym2Entry S e) * (1 + Real.sin θ)) *
              max (-(1 + 3 * sym2Entry S e) / 2) 0)) +
        (1 - μ) * (∑ e ∈ G.edgeFinset, w e / 2 *
          (1 + 3 * d * max (-(1 + 3 * sym2Entry S e) / 2) 0)) := by
      rw [qmcSDPObjective_eq_sum]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun e he => ?_) ⟨e₀, he₀, ?_⟩
      · have hm := (hmargin (sym2Entry S e) (hS_icc e)).1
        have hmul := mul_le_mul_of_nonneg_left hm (div_nonneg (hw e he) zero_le_two)
        linarith
      · have hm := (hmargin (sym2Entry S e₀) (hS_icc e₀)).2 hs₀
        have hmul := mul_lt_mul_of_pos_left hm (div_pos hwe₀ zero_lt_two)
        linarith
    linarith
  -- Choose the better of `ρPM` and `ρM`
  by_cases hbest : ((qmcHamiltonian G w * ρM).trace).re ≤ ((qmcHamiltonian G w * ρPM).trace).re
  · refine ⟨ρPM, hρPM_dm, ?_, ?_⟩
    · have hle : μ * ((qmcHamiltonian G w * ρPM).trace).re +
          (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re ≤
          ((qmcHamiltonian G w * ρPM).trace).re := by nlinarith [hμ.1, hμ.2]
      exact (mul_le_mul_of_nonneg_left hlam_le hα_nn).trans (hcomb_ge.trans hle)
    · intro hpos
      have hle : μ * ((qmcHamiltonian G w * ρPM).trace).re +
          (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re ≤
          ((qmcHamiltonian G w * ρPM).trace).re := by nlinarith [hμ.1, hμ.2]
      exact (mul_le_mul_of_nonneg_left hlam_le hα_nn).trans_lt
        ((hcomb_strict (hpos.trans_le hlam_le)).trans_le hle)
  · push Not at hbest
    refine ⟨ρM, hρM_dm, ?_, ?_⟩
    · have hle : μ * ((qmcHamiltonian G w * ρPM).trace).re +
          (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re ≤
          ((qmcHamiltonian G w * ρM).trace).re := by nlinarith [hμ.1, hμ.2]
      exact (mul_le_mul_of_nonneg_left hlam_le hα_nn).trans (hcomb_ge.trans hle)
    · intro hpos
      have hle : μ * ((qmcHamiltonian G w * ρPM).trace).re +
          (1 - μ) * ((qmcHamiltonian G w * ρM).trace).re ≤
          ((qmcHamiltonian G w * ρM).trace).re := by nlinarith [hμ.1, hμ.2]
      exact (mul_le_mul_of_nonneg_left hlam_le hα_nn).trans_lt
        ((hcomb_strict (hpos.trans_le hlam_le)).trans_le hle)

/-- **Theorem 2 (`thm:qmc_improved`)**: under the strengthened monogamy bound
`StrengthenedMonogamyHypothesis (14 / 15)` (Lemma 3 / Gribling et al. 2025), for every finite
weighted graph `G(V, E, w)` with nonnegative weights, taking the better of `MATCH` and
deterministic-matching `PMATCH(π / 2 - 1.286)` outputs a valid `n`-qubit density matrix `ρ`
achieving at least `0.611 * λ_max(H_G^{QMC})` (and strictly `> 0.611 * λ_max` when `λ_max > 0`). -/
theorem thm_qmc_improved (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (hd : StrengthenedMonogamyHypothesis (14 / 15)) :
    ∃ ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ, Cslib.Quantum.IsDensityMatrix ρ ∧
      (0.611 : ℝ) * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
        ((qmcHamiltonian G w * ρ).trace).re ∧
      (0 < maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) →
        (0.611 : ℝ) * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) <
          ((qmcHamiltonian G w * ρ).trace).re) := by
  have h := qmc_combined_of_margin G hw hd (θ := qmcThetaOpt)
    (μ := 861 / 1000) (α := 611 / 1000) (by constructor <;> norm_num) (by norm_num)
    (fun s hs => qmc_edge_margin_14_15 hs)
  simpa [show (611 / 1000 : ℝ) = (0.611 : ℝ) by norm_num] using h

/-- **Section 4.2 (`d = 1` improvement, `main.tex` line 549)**: under
`StrengthenedMonogamyHypothesis 1`, taking the better of `MATCH` and deterministic-matching
`PMATCH(π / 2 - 1.288)` achieves `> 0.614 * λ_max(H_G^{QMC})`. -/
theorem thm_qmc_improved_of_d_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (hd : StrengthenedMonogamyHypothesis 1) :
    ∃ ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ, Cslib.Quantum.IsDensityMatrix ρ ∧
      (0.614 : ℝ) * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
        ((qmcHamiltonian G w * ρ).trace).re ∧
      (0 < maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) →
        (0.614 : ℝ) * maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) <
          ((qmcHamiltonian G w * ρ).trace).re) := by
  have h := qmc_combined_of_margin G hw hd (θ := qmcThetaOptOne)
    (μ := 881 / 1000) (α := 614 / 1000) (by constructor <;> norm_num) (by norm_num)
    (fun s hs => qmc_edge_margin_one hs)
  simpa [show (614 / 1000 : ℝ) = (0.614 : ℝ) by norm_num] using h

end Theorem2

end Papers.arxiv_2504_15276
