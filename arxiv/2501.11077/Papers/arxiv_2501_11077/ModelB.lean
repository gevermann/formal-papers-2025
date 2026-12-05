module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelBAdapted
public import Mathlib.Analysis.PSeries

/-!
# Model B Summable-Perturbation Asymptotics and Pure-Deletion Regime

Deterministic summable-perturbation isolated-vertex asymptotics (with power-law families) and the
pure-deletion (`q_m = 0`) almost-sure isolation limit and counterexample for Model B
(`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Proposition 3.8 (`\label{prop:modelc2}`):
  `Papers.«arxiv-2501.11077».exists_integral_modelBDegreeCount_zero_le_of_summable`,
  `Papers.«arxiv-2501.11077».tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable`,
  `Papers.«arxiv-2501.11077».tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable`,
  `Papers.«arxiv-2501.11077».exists_powerLaw_summable_modelB_first`,
  `Papers.«arxiv-2501.11077».exists_powerLaw_summable_modelB_second`.
* Pure-deletion (`q_m = 0`) regime:
  `Papers.«arxiv-2501.11077».ae_modelBVertCount_eq_of_q_eq_zero`,
  `Papers.«arxiv-2501.11077».ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero`,
  `Papers.«arxiv-2501.11077».not_ae_tendsto_modelBDegreeCount_zero_div_zero_of_q_eq_zero`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 3 (`\label{sec:results}`, lines 257–258): pure-deletion `q_m = 0` discussion for Model B
  (`ae_modelBVertCount_eq_of_q_eq_zero`, `ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero`,
  `not_ae_tendsto_modelBDegreeCount_zero_div_zero_of_q_eq_zero`).
* Proposition 3.8 (`\label{prop:modelc2}`, lines 416–428; proof lines 974–1007):
  `exists_integral_modelBDegreeCount_zero_le_of_summable`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable`,
  `exists_powerLaw_summable_modelB_first`, `exists_powerLaw_summable_modelB_second`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Proposition 3.8: deterministic summable-perturbation regime and power-law examples -/

/-- In Model B with deterministic parameters satisfying `p_k, q_k, r_k ∈ [0, 1]`,
`1 / 2 ≤ r_k ∨ q_k ≤ (2 * (1 - r_k))⁻¹`, and `∑ (p_k (1 - r_k) + 2 (1 - q_k)) < ∞`, the expected
isolated-vertex count `𝔼[N_{m,0}]` is uniformly bounded over `m ≥ m₀`. -/
theorem exists_integral_modelBDegreeCount_zero_le_of_summable {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p q r : ℕ → ℝ}
    (hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1)
    (hqr : ∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹)
    (hsum : Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k)))) :
    ∃ C > 0, ∀ m ≥ m₀,
      ∫ ω, (modelBDegreeCount G₀ m 0 ω : ℝ) ∂modelBDetMeasure G₀ p q r ≤ C := by
  let μ := modelBDetMeasure G₀ p q r
  let a : ℕ → ℝ := fun j ↦ p (m₀ + j) * (1 - r (m₀ + j)) + 2 * (1 - q (m₀ + j))
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    obtain ⟨hp₀, _, _, hq₁, _, hr₁⟩ := hbds (m₀ + j) (Nat.le_add_right m₀ j)
    dsimp only [a]; nlinarith
  have hrec : ∀ t : ℕ, ∫ ω, (modelBDegreeCount G₀ (m₀ + t) 0 ω : ℝ) ∂μ ≤
      (degreeCount G₀ 0 : ℝ) + ∑ j ∈ Finset.range t, a j := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      let k := m₀ + t
      obtain ⟨hp₀, hp₁, hq₀, hq₁, hr₀, hr₁⟩ := hbds k (Nat.le_add_right m₀ t)
      have hcoef : 2 * q k * (1 - r k) - 1 ≤ 0 := by
        rcases hqr k (Nat.le_add_right m₀ t) with hr_ge | hq_le
        · nlinarith
        · rcases eq_or_lt_of_le hr₁ with hr_eq | hr_lt
          · rw [hr_eq]; norm_num
          · have h2pos : 0 < 2 * (1 - r k) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hq_le h2pos.le
            rw [inv_mul_cancel₀ h2pos.ne'] at hmul; linarith
      have hstep : ∫ ω, (modelBDegreeCount G₀ (k + 1) 0 ω : ℝ) ∂μ -
          ∫ ω, (modelBDegreeCount G₀ k 0 ω : ℝ) ∂μ ≤ a t := by
        rw [← integral_sub (integrable_modelBDegreeCount G₀ (k + 1) 0 μ)
          (integrable_modelBDegreeCount G₀ k 0 μ)]
        dsimp only [μ]; rw [modelBDetMeasure_def, ← integral_condExp ((ddFiltration m₀).le k)]
        have hce := condExp_sub_modelBDegreeCount_zero_succ (m := k + 1) hm₀ (by omega) G₀
          (p_seq := fun n _ ↦ p n) (q_seq := fun n _ ↦ q n) (r_seq := fun n _ ↦ r n)
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
          (fun _ ↦ stronglyMeasurable_const)
          (Eventually.of_forall fun _ ↦ hp₀) (Eventually.of_forall fun _ ↦ hp₁)
          (Eventually.of_forall fun _ ↦ hq₀) (Eventually.of_forall fun _ ↦ hq₁)
          (Eventually.of_forall fun _ ↦ hr₀) (Eventually.of_forall fun _ ↦ hr₁)
        rw [Nat.add_sub_cancel k 1, show k + 1 - 2 = k - 1 by omega] at hce
        refine (integral_mono_ae integrable_condExp (integrable_const (a t))
          (hce.mono fun ω hω ↦ ?_)).trans_eq (by simp)
        refine hω.trans_le
          ((modelB_zero_step_drift_le k hm₀ G₀ ω hp₀ hp₁ hq₀ hq₁ hr₁ (k - 1)).trans ?_)
        obtain ⟨hz₀, _⟩ := modelBDegreeCount_zero_div_bounds hm₀ G₀ k ω
        have hpq : p k * q k * (1 - r k) ≤ p k * (1 - r k) :=
          mul_le_of_le_one_right (mul_nonneg hp₀ (sub_nonneg.mpr hr₁)) hq₁ |> fun h ↦ by linarith
        dsimp only [a, k] at hpq hcoef ⊢; nlinarith
      rw [show m₀ + (t + 1) = k + 1 by omega, Finset.sum_range_succ]; linarith
  have htsum_nn : 0 ≤ ∑' j, a j := tsum_nonneg ha_nn
  refine ⟨(degreeCount G₀ 0 : ℝ) + (∑' j, a j) + 1, by positivity, fun m hm ↦ ?_⟩
  rw [(Nat.add_sub_of_le hm).symm]
  linarith [hrec (m - m₀), hsum.sum_le_tsum (Finset.range (m - m₀)) fun j _ ↦ ha_nn j]

/-- Under the deterministic summable-perturbation hypotheses in Model B, `N_{m,0} / m` converges
to `0` in probability as `m → ∞`. -/
theorem tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p q r : ℕ → ℝ}
    (hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1)
    (hqr : ∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹)
    (hsum : Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k)))) :
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (m : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let μ := modelBDetMeasure G₀ p q r
  obtain ⟨C, _, hC⟩ := exists_integral_modelBDegreeCount_zero_le_of_summable hm₀ G₀ hbds hqr hsum
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ ↦ (C / ε) / (m : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hm)
  have hsub : {ω : ddTrajSpace m₀ | ε ≤ ‖(modelBDegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) - 0‖} ⊆
      {ω : ddTrajSpace m₀ | ε * (m : ℝ) ≤ (modelBDegreeCount G₀ m 0 ω : ℝ)} := fun ω hω ↦ by
    change ε ≤ ‖(modelBDegreeCount G₀ m 0 ω : ℝ) / (m : ℝ) - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)] at hω
    exact (le_div_iff₀ hm_pos).mp hω
  exact (measureReal_mono hsub).trans
    ((measureReal_ge_le_integral_div (integrable_modelBDegreeCount G₀ m 0 μ)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) (mul_pos hε hm_pos)).trans
      ((div_le_div_of_nonneg_right (hC m hm) (mul_pos hε hm_pos).le).trans_eq (by ring)))

/-- Under the deterministic summable-perturbation hypotheses in Model B, the isolated-vertex
proportion `N_{m,0} / N_m` converges to `0` in probability as `m → ∞`. -/
theorem tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p q r : ℕ → ℝ}
    (hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1)
    (hqr : ∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹)
    (hsum : Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k)))) :
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_integral_modelBDegreeCount_zero_le_of_summable hm₀ G₀ hbds hqr hsum
  let a : ℕ → ℝ := fun j ↦ p (m₀ + j) * (1 - r (m₀ + j)) + 2 * (1 - q (m₀ + j))
  let B := ∑' j, a j
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    obtain ⟨hp₀, _, _, hq₁, _, hr₁⟩ := hbds (m₀ + j) (Nat.le_add_right m₀ j)
    dsimp only [a]; nlinarith
  rw [modelBDetMeasure_def] at hC ⊢
  refine tendstoInMeasure_modelBDegreeCount_zero_div_of_sum_q hm₀ G₀
    (fun n _ ↦ p n) (q_seq := fun n _ ↦ q n)
    (fun n _ ↦ r n) (fun _ ↦ stronglyMeasurable_const)
    (fun k hk ↦ Eventually.of_forall fun _ ↦ ⟨(hbds k hk).2.2.1, (hbds k hk).2.2.2.1⟩) hC ?_
  filter_upwards [eventually_ge_atTop (max m₀ (Nat.ceil B))] with m hm
  have hm_ge : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm_B : B ≤ (m : ℝ) :=
    (Nat.le_ceil B).trans (Nat.cast_le.mpr ((le_max_right m₀ (Nat.ceil B)).trans hm))
  refine Eventually.of_forall fun _ ↦ ?_
  have h1 : 2 * ∑ t ∈ Finset.range (m - m₀), (1 - q (m₀ + t)) ≤ B := by
    refine ( ?_ : 2 * ∑ t ∈ Finset.range (m - m₀), (1 - q (m₀ + t)) ≤
        ∑ t ∈ Finset.range (m - m₀), a t).trans (hsum.sum_le_tsum _ fun j _ ↦ ha_nn j)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨hp₀, _, _, _, _, hr₁⟩ := hbds (m₀ + t) (Nat.le_add_right m₀ t)
    dsimp only [a]; nlinarith
  have h1q : ∑ t ∈ Finset.range (m - m₀), (1 - q (m₀ + t)) =
      ((m - m₀ : ℕ) : ℝ) - ∑ t ∈ Finset.range (m - m₀), q (m₀ + t) := by
    simp [Finset.sum_sub_distrib]
  rw [Nat.cast_sub hm_ge] at h1q; linarith

private lemma rpow_neg_bounds_of_ge_two {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 < α) :
    0 < (k : ℝ) ^ (-α) ∧ (k : ℝ) ^ (-α) < 1 / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨Real.rpow_pos_of_pos hk_pos (-α), ?_⟩
  have h2_gt : (2 : ℝ) < (k : ℝ) ^ α :=
    ((Real.rpow_one 2).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα)).trans_le
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hk) (by linarith))
  rw [Real.rpow_neg hk_pos.le]
  exact (inv_lt_comm₀ (Real.rpow_pos_of_pos hk_pos α) (by norm_num)).mpr
    (by norm_num; exact h2_gt)

private lemma summable_shift_rpow_neg (m₀ : ℕ) {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ ↦ ((m₀ + k : ℕ) : ℝ) ^ (-α)) :=
  ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-α)) m₀).mpr
    (Real.summable_nat_rpow.mpr (by linarith))).congr fun k ↦ by rw [Nat.add_comm]

/-- First deterministic power-law parameter family for Model B (`p_k = k^{-α₁}`,
`q_k = 1 - k^{-α₂}` with `α₁, α₂ > 1`), satisfying the summable-perturbation hypotheses and
vanishing isolated-vertex proportion in probability. -/
theorem exists_powerLaw_summable_modelB_first {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) {r : ℕ → ℝ}
    (hr : ∀ k ≥ m₀, max 0 (1 - (2 * (1 - (k : ℝ) ^ (-α₂)))⁻¹) ≤ r k ∧ r k ≤ 1) :
    let p : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-α₁); let q : ℕ → ℝ := fun k ↦ 1 - (k : ℝ) ^ (-α₂)
    (∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1) ∧
    (∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹) ∧
    Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k))) ∧
    (∃ C > 0, ∀ m ≥ m₀, ∫ ω, (modelBDegreeCount G₀ m 0 ω : ℝ) ∂modelBDetMeasure G₀ p q r ≤ C) ∧
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (fun _ ↦ (0 : ℝ)) ∧
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  intro p q; have hm₀1 : 1 ≤ m₀ := by omega
  have hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1 := fun k hk ↦ by
    obtain ⟨hp₀, hp_half⟩ := rpow_neg_bounds_of_ge_two (hm₀.trans hk) hα₁
    obtain ⟨hq₀, hq_half⟩ := rpow_neg_bounds_of_ge_two (hm₀.trans hk) hα₂
    exact ⟨hp₀.le, by dsimp only [p]; linarith, by dsimp only [q]; linarith,
      by dsimp only [q]; linarith, (le_max_left _ _).trans (hr k hk).1, (hr k hk).2⟩
  have hqr : ∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹ := fun k hk ↦ by
    obtain ⟨_, hq_half⟩ := rpow_neg_bounds_of_ge_two (hm₀.trans hk) hα₂
    have hq_pos : 0 < q k := by dsimp only [q]; linarith
    rcases eq_or_lt_of_le (hr k hk).2 with hr_eq | hr_lt
    · left; linarith
    · right
      have h1r : 1 - (2 * q k)⁻¹ ≤ r k := (le_max_right _ _).trans (hr k hk).1
      have h2pos : 0 < 2 * (1 - r k) := by linarith
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - r k ≤ (2 * q k)⁻¹)
        (by positivity : 0 ≤ 2 * q k)
      rw [mul_inv_cancel₀ (by positivity)] at hmul
      exact (show q k = (q k * (2 * (1 - r k))) * (2 * (1 - r k))⁻¹ by
        field_simp [h2pos.ne']).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith)
          (inv_nonneg.mpr h2pos.le)).trans_eq (one_mul _))
  have hsum : Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      ((summable_shift_rpow_neg m₀ hα₁).add ((summable_shift_rpow_neg m₀ hα₂).mul_left 2))
    · obtain ⟨hp₀, _, _, hq₁, _, hr₁⟩ := hbds (m₀ + k) (Nat.le_add_right m₀ k); nlinarith
    · obtain ⟨hp₀, _, _, _, hr₀, _⟩ := hbds (m₀ + k) (Nat.le_add_right m₀ k)
      have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - r (m₀ + k) ≤ 1) hp₀
      dsimp only [p, q] at h1 ⊢; linarith
  exact ⟨hbds, hqr, hsum,
    exists_integral_modelBDegreeCount_zero_le_of_summable hm₀1 G₀ hbds hqr hsum,
    tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable hm₀1 G₀ hbds hqr hsum,
    tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable hm₀1 G₀ hbds hqr hsum⟩

/-- Second deterministic power-law parameter family for Model B (`q_k = 1 - k^{-α₁}`,
`r_k = max (1 / 2) (1 - k^{-α₂})` with `α₁, α₂ > 1`), satisfying the summable-perturbation
hypotheses and vanishing isolated-vertex proportion in probability. -/
theorem exists_powerLaw_summable_modelB_second {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) {p : ℕ → ℝ}
    (hp : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1) :
    let q : ℕ → ℝ := fun k ↦ 1 - (k : ℝ) ^ (-α₁)
    let r : ℕ → ℝ := fun k ↦ max (1 / 2) (1 - (k : ℝ) ^ (-α₂))
    (∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1) ∧
    (∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹) ∧
    Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k))) ∧
    (∃ C > 0, ∀ m ≥ m₀, ∫ ω, (modelBDegreeCount G₀ m 0 ω : ℝ) ∂modelBDetMeasure G₀ p q r ≤ C) ∧
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (m : ℝ)) atTop (fun _ ↦ (0 : ℝ)) ∧
    TendstoInMeasure (modelBDetMeasure G₀ p q r)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  intro q r; have hm₀1 : 1 ≤ m₀ := by omega
  have hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1 := fun k hk ↦ by
    obtain ⟨hq₀, hq_half⟩ := rpow_neg_bounds_of_ge_two (hm₀.trans hk) hα₁
    obtain ⟨hr₀, _⟩ := rpow_neg_bounds_of_ge_two (hm₀.trans hk) hα₂
    exact ⟨(hp k hk).1, (hp k hk).2, by dsimp only [q]; linarith, by dsimp only [q]; linarith,
      by dsimp only [r]; exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _),
      by dsimp only [r]; exact max_le (by norm_num) (by linarith)⟩
  have hqr : ∀ k ≥ m₀, 1 / 2 ≤ r k ∨ q k ≤ (2 * (1 - r k))⁻¹ := fun _ _ ↦ Or.inl (le_max_left _ _)
  have hsum : Summable (fun k : ℕ ↦ p (m₀ + k) * (1 - r (m₀ + k)) + 2 * (1 - q (m₀ + k))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      ((summable_shift_rpow_neg m₀ hα₂).add ((summable_shift_rpow_neg m₀ hα₁).mul_left 2))
    · obtain ⟨hp₀, _, _, hq₁, _, hr₁⟩ := hbds (m₀ + k) (Nat.le_add_right m₀ k); nlinarith
    · have hr_ge : 1 - ((m₀ + k : ℕ) : ℝ) ^ (-α₂) ≤ r (m₀ + k) := le_max_right _ _
      obtain ⟨_, hp₁, _, _, _, hr₁⟩ := hbds (m₀ + k) (Nat.le_add_right m₀ k)
      have h1 : p (m₀ + k) * (1 - r (m₀ + k)) ≤ 1 * ((m₀ + k : ℕ) : ℝ) ^ (-α₂) :=
        (mul_le_mul_of_nonneg_right hp₁ (sub_nonneg.mpr hr₁)).trans (by linarith)
      dsimp only [q]; linarith
  exact ⟨hbds, hqr, hsum,
    exists_integral_modelBDegreeCount_zero_le_of_summable hm₀1 G₀ hbds hqr hsum,
    tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable hm₀1 G₀ hbds hqr hsum,
    tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable hm₀1 G₀ hbds hqr hsum⟩

/-! ### 2. Pure-deletion (`q_m = 0`) regime: fixed vertex count and almost-sure isolation -/

private lemma ae_all_not_isDup_of_q_eq_zero {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p r : ℕ → ℝ) :
    ∀ᵐ ω ∂modelBDetMeasure G₀ p (fun _ ↦ 0) r, ∀ t : ℕ, (ω (t + 1)).1 = false := by
  rw [ae_all_iff]; intro t
  let μ := modelBDetMeasure G₀ p (fun _ ↦ 0) r
  let dupInd : ddTrajSpace m₀ → ℝ := fun ω ↦ if (ω (t + 1)).1 = true then 1 else 0
  have hI_int : Integrable dupInd μ := integrable_of_congr (m := m₀ + t + 1)
    (fun _ _ h ↦ by dsimp only [dupInd]; rw [h (t + 1) (by omega)]) μ
  have hnn : 0 ≤ᵐ[μ] dupInd :=
    Eventually.of_forall fun ω ↦ by dsimp only [dupInd]; cases (ω (t + 1)).1 <;> norm_num
  have hint : ∫ ω, dupInd ω ∂μ = 0 := by
    dsimp only [μ, dupInd]; rw [modelBDetMeasure_def, ← integral_condExp ((ddFiltration m₀).le _)]
    rw [integral_congr_ae (condExp_modelB_isDup_at G₀ (fun n _ ↦ p n) (q_seq := fun _ _ ↦ 0)
      (fun n _ ↦ r n) t stronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ zero_le_one))]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hI_int).mp hint] with ω hω
  dsimp only [dupInd, Pi.zero_apply] at hω
  cases h : (ω (t + 1)).1 <;> [rfl; (rw [h] at hω; norm_num at hω)]

/-- In Model B with pure edge deletion (`q_m = 0`), the vertex count `N_m` remains almost surely
equal to `m₀` for all `m ≥ m₀`. -/
theorem ae_modelBVertCount_eq_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (p r : ℕ → ℝ) :
    ∀ᵐ ω ∂modelBDetMeasure G₀ p (fun _ ↦ 0) r, ∀ m ≥ m₀, modelBVertCount G₀ m ω = m₀ := by
  filter_upwards [ae_all_not_isDup_of_q_eq_zero G₀ p r] with ω hnodup m _
  rw [modelBVertCount_eq_add_sum_isDup hm₀]; simp [hnodup]

private def vertNotIsolSigma (i : ℕ) (st : Σ n : ℕ, SimpleGraph (Fin n)) : ℝ :=
  if h : i < st.1 then (if vertexDegree st.2 ⟨i, h⟩ = 0 then 0 else 1) else 0

private lemma vertNotIsolSigma_delOnly_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (i : ℕ) :
    vertNotIsolSigma i ⟨n, delOnlyStepGraph G v⟩ ≤ vertNotIsolSigma i ⟨n, G⟩ := by
  dsimp only [vertNotIsolSigma]; by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]; by_cases hd : vertexDegree G ⟨i, hi⟩ = 0
    · simp [hd, Nat.eq_zero_of_le_zero
        ((vertexDegree_mono (delOnlyStepGraph_le G v) ⟨i, hi⟩).trans_eq hd)]
    · simp only [hd, ↓reduceIte]; split_ifs <;> norm_num
  · simp [hi]

/-- In Model B with pure edge deletion (`q_m = 0`) and `0 ≤ p_k, r_k ≤ 1` for `k ≥ m₀`, the
isolated-vertex proportion `N_{m,0} / N_m` converges almost surely to `1` as `m → ∞`. -/
theorem ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p r : ℕ → ℝ}
    (hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1) :
    ∀ᵐ ω ∂modelBDetMeasure G₀ p (fun _ ↦ 0) r,
      Tendsto (fun m : ℕ ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
        atTop (𝓝 1) := by
  let μ := modelBDetMeasure G₀ p (fun _ ↦ 0) r
  let Y : Fin m₀ → ℕ → ddTrajSpace m₀ → ℝ := fun i m ω ↦
    if vertexDegree (modelBGraph G₀ m ω)
        ⟨i.val, lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)⟩ = 0 then 0 else 1
  have hY_eq : ∀ (i : Fin m₀) (m : ℕ) (ω : ddTrajSpace m₀),
      Y i m ω = vertNotIsolSigma i.val (modelBGraphPairAt G₀ (m - m₀) ω) := fun i m ω ↦ by
    have hi : i.val < (modelBGraphPairAt G₀ (m - m₀) ω).1 :=
      lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)
    dsimp only [Y, vertNotIsolSigma]; simp only [hi, ↓reduceDIte, modelBGraph_def]
  have hY_int : ∀ (i : Fin m₀) (m : ℕ), Integrable (Y i m) μ := fun i m ↦
    integrable_of_congr (m := m) (fun _ _ h ↦ by
      rw [hY_eq, hY_eq, modelBGraphPairAt_congr G₀ (m - m₀) h]) μ
  have hY_nn : ∀ (i : Fin m₀) (m : ℕ), 0 ≤ Y i m := fun _ _ _ ↦ by
    dsimp only [Y]; split_ifs <;> norm_num
  have hY_anti : ∀ (i : Fin m₀) {ω : ddTrajSpace m₀},
      (∀ t : ℕ, (ω (t + 1)).1 = false) → ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Y i m₂ ω ≤ Y i m₁ ω := by
    intro i ω hnodup m₁ m₂ hm₁₂
    have hmono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        vertNotIsolSigma i.val (modelBGraphPairAt G₀ t₂ ω) ≤
          vertNotIsolSigma i.val (modelBGraphPairAt G₀ t₁ ω) := fun {t₁ t₂} ht ↦ by
      induction t₂, ht using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        rw [modelBGraphPairAt_succ hm₀ G₀ k ω]
        simp only [hnodup k, Bool.false_eq_true, ↓reduceIte]
        exact (vertNotIsolSigma_delOnly_le _ _ _).trans ih
    rw [hY_eq, hY_eq]; exact hmono (Nat.sub_le_sub_right hm₁₂ m₀)
  have hY_decay : ∀ (i : Fin m₀) (m : ℕ), m₀ ≤ m →
      ((m - 1 : ℕ) : ℝ) * ∫ ω, Y i m ω ∂μ ≤ (m₀ : ℝ) := fun i m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 : ∫ ω, Y i m₀ ω ∂μ ≤ 1 := (integral_mono_ae (hY_int i m₀) (integrable_const 1)
        (Eventually.of_forall fun _ ↦ by
          dsimp only [Y]; split_ifs <;> norm_num)).trans_eq (by simp)
      nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le m₀ 1),
        integral_nonneg (μ := μ) (hY_nn i m₀)]
    | succ k hk ih =>
      obtain ⟨hp₀, hp₁, hr₀, hr₁⟩ := hbds k hk
      have hce : μ[Y i (k + 1) | ddFiltration m₀ k] ≤ᵐ[μ] fun ω ↦ (1 - (k : ℝ)⁻¹) * Y i k ω :=
        condExp_modelB_not_isolated_of_zero_q (m := k + 1) hm₀ (by omega) G₀ hp₀ hp₁ hr₀ hr₁ i
      have hstep : ∫ ω, Y i (k + 1) ω ∂μ ≤ (1 - (k : ℝ)⁻¹) * ∫ ω, Y i k ω ∂μ := by
        rw [← integral_condExp ((ddFiltration m₀).le k)]
        exact (integral_mono_ae integrable_condExp ((hY_int i k).const_mul _) hce).trans_eq
          (integral_const_mul _ _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hk)
      refine (mul_le_mul_of_nonneg_left hstep hk_pos.le).trans (le_of_eq_of_le ?_ ih)
      rw [← mul_assoc]; congr 1
      rw [Nat.cast_sub (lt_of_lt_of_le hm₀ hk)]; field_simp [hk_pos.ne']; ring
  have hae_ev_zero : ∀ i : Fin m₀,
      ∀ᵐ ω ∂μ, (∀ t : ℕ, (ω (t + 1)).1 = false) → ∃ M ≥ m₀, ∀ m ≥ M, Y i m ω = 0 := fun i ↦ by
    let B : Set (ddTrajSpace m₀) := {ω | (∀ t : ℕ, (ω (t + 1)).1 = false) ∧ ∀ m ≥ m₀, Y i m ω = 1}
    have hB_real : μ.real B = 0 := by
      have hle_seq : ∀ k : ℕ, μ.real B ≤ (m₀ : ℝ) / ((k + m₀ : ℕ) : ℝ) := fun k ↦ by
        let m := k + m₀ + 1
        have hpos : (0 : ℝ) < ((k + m₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub : B ⊆ {ω | 1 ≤ Y i m ω} := fun ω hω ↦ by
          change 1 ≤ Y i m ω; rw [hω.2 m (by omega)]
        exact (measureReal_mono hsub).trans
          ((measureReal_ge_le_integral_div (hY_int i m) (Eventually.of_forall (hY_nn i m))
            zero_lt_one).trans ((div_one _).trans_le ((le_div_iff₀' hpos).mpr
            (hY_decay i m (by omega)))))
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m₀)))
        hle_seq) measureReal_nonneg
    filter_upwards [compl_mem_ae_iff.mpr ((measureReal_eq_zero_iff (s := B)).mp hB_real)]
      with ω hnotB hnodup
    obtain ⟨M, hM_ge, hYM_ne1⟩ : ∃ M ≥ m₀, Y i M ω ≠ 1 := by
      by_contra hall; push Not at hall; exact hnotB ⟨hnodup, hall⟩
    have hYM_zero : Y i M ω = 0 := by
      dsimp only [Y] at hYM_ne1 ⊢
      split_ifs with hdeg <;> [rfl; exact False.elim (hYM_ne1 (by simp [hdeg]))]
    exact ⟨M, hM_ge, fun m hm ↦ le_antisymm ((hY_anti i hnodup hm).trans_eq hYM_zero)
      (hY_nn i m ω)⟩
  filter_upwards [ae_all_not_isDup_of_q_eq_zero G₀ p r, ae_all_iff.mpr hae_ev_zero]
    with ω hnodup hall
  choose M_fn _ hM_zero using fun i ↦ hall i hnodup
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.sup M_fn + m₀)] with m hm
  have hN_eq : modelBVertCount G₀ m ω = m₀ := by
    rw [modelBVertCount_eq_add_sum_isDup hm₀]; simp [hnodup]
  have hall_isol : ∀ v : Fin (modelBVertCount G₀ m ω),
      vertexDegree (modelBGraph G₀ m ω) v = 0 := fun v ↦ by
    let i : Fin m₀ := ⟨v.val, v.isLt.trans_eq hN_eq⟩
    have hYi := hM_zero i m ((Finset.le_sup (f := M_fn) (Finset.mem_univ i)).trans (by omega))
    dsimp only [Y] at hYi
    rw [show (⟨i.val, lt_of_lt_of_le i.isLt (le_modelBVertCount hm₀ G₀ ω)⟩ :
      Fin (modelBVertCount G₀ m ω)) = v from Fin.ext rfl] at hYi
    by_contra hne; simp only [hne, ↓reduceIte] at hYi; exact one_ne_zero hYi
  have hdeg_eq : modelBDegreeCount G₀ m 0 ω = modelBVertCount G₀ m ω := by
    rw [modelBDegreeCount_def, degreeCount_eq_sum_ite]; simp [hall_isol]
  rw [hdeg_eq, hN_eq, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- In Model B with pure edge deletion (`q_m = 0`) and `0 ≤ p_k, r_k ≤ 1` for `k ≥ m₀`, the
isolated-vertex proportion `N_{m,0} / N_m` does not converge almost surely to `0` as `m → ∞`. -/
theorem not_ae_tendsto_modelBDegreeCount_zero_div_zero_of_q_eq_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p r : ℕ → ℝ}
    (hbds : ∀ k ≥ m₀, 0 ≤ p k ∧ p k ≤ 1 ∧ 0 ≤ r k ∧ r k ≤ 1) :
    ¬ (∀ᵐ ω ∂modelBDetMeasure G₀ p (fun _ ↦ 0) r,
      Tendsto (fun m : ℕ ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
        atTop (𝓝 0)) := fun h0 ↦ by
  obtain ⟨ω, hω0, hω1⟩ :=
    (h0.and (ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero hm₀ G₀ hbds)).exists
  exact one_ne_zero (tendsto_nhds_unique hω1 hω0)

end Papers.arxiv_2501_11077
