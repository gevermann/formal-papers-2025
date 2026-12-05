module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.ZeroDelaySub

/-!
# Super-Halfin–Whitt Zero-Waiting Bounds (`arXiv:2509.23918v1`, Theorem `\ref{thm:zerodelay}`)

Non-asymptotic and asymptotic (`IsBigO` / `Filter.Tendsto`) zero-waiting bounds on blocking
probability `p_B`, expected waiting jobs `𝔼[Q_W]`, expected waiting time `𝔼[W]`, and waiting
probability `p_W` in the Super-Halfin–Whitt heavy-traffic regime (`SuperHWAssumptions` with
arbitrary valid `IsJFSQRouting` policies, and conditional `μ₁`-free `p_W` under
`c · 𝔼[S] ≤ 𝔼[T_Q]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23918

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Asymptotics

section SuperHalfinWhittZeroDelay

private lemma superHW_N_ge {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    480 ≤ (N : ℝ) ^ (1 - α) ∧ (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ α ∧ (N : ℝ) ^ α ≤ (N : ℝ) ∧
      (3 : ℝ) / 4 ≤ lam ∧ (b : ℝ) ≤ (N : ℝ) / 96 := by
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsup.hN.le
  have hμ₁_ge1 : 1 ≤ μ ⟨0, hN0⟩ := hsup.hμ_one
  have hε_le1 : ε ≤ 1 := hsup.hε_le_one
  have hratio : 1 ≤ μ ⟨0, hN0⟩ / ε :=
    (one_le_div hsup.hε_pos).mpr (by linarith only [hμ₁_ge1, hε_le1])
  have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have hlog2 := hsup.hlog_ge_two
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    positivity
  have hbound : 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - α) :=
    (one_le_div hden_pos).mp (hratio.trans hsup.hμ₁_bound)
  have hlog2 := hsup.hlog_ge_two
  have hlog_sq : 4 ≤ Real.log (N : ℝ) ^ 2 := by rw [sq]; nlinarith only [hlog2]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have h480 : 480 ≤ (N : ℝ) ^ (1 - α) := by
    have h1 : 480 ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hrb : 5 ≤ (r : ℝ) * (b : ℝ) := by nlinarith only [hr1, hb5]
      nlinarith only [hrb, hlog_sq]
    linarith only [h1, hbound]
  have h1a_le_a : (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hsup.hα_ge])
  have ha_le_N : (N : ℝ) ^ α ≤ (N : ℝ) := by
    calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hsup.hα_lt.le
      _ = (N : ℝ) := Real.rpow_one _
  have hlam : (3 : ℝ) / 4 ≤ lam := by
    have hNa_ge : 4 ≤ (N : ℝ) ^ α := by linarith only [h480, h1a_le_a]
    have hNa_pos : 0 < (N : ℝ) ^ α := by linarith only [hNa_ge]
    have hinv : (N : ℝ) ^ (-α) ≤ 1 / 4 := by
      rw [Real.rpow_neg hN_pos.le, inv_eq_one_div, div_le_div_iff₀ hNa_pos (by norm_num)]
      linarith only [hNa_ge]
    linarith only [hinv, hsup.hlam]
  have hbN : (b : ℝ) ≤ (N : ℝ) / 96 := by
    have h1 : 96 * (b : ℝ) ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hrlog : 4 ≤ (r : ℝ) * Real.log (N : ℝ) ^ 2 := by nlinarith only [hr1, hlog_sq]
      nlinarith only [hrlog, hb5]
    have h2 : 96 * (b : ℝ) ≤ (N : ℝ) := by linarith only [h1, hbound, h1a_le_a, ha_le_N]
    linarith only [h2]
  exact ⟨h480, h1a_le_a, ha_le_N, hlam, hbN⟩

private lemma superHW_eta_le {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) ≤ 3 / 2 := by
  intro μ₁ k
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hlog2 := hsup.hlog_ge_two
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := hsup.hr; omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    linarith only [this]
  have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hμ₁_pos : 0 < μ₁ := hsup.hμ_pos ⟨0, hN0⟩
  have hk_le : k * Real.log (N : ℝ) ≤ (1 / 2) * (N : ℝ) ^ (1 - α) := by
    have h1 : k ≤ 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) := by
      dsimp only [k, kSuper]
      have hb_le : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
      have hnonneg : 0 ≤ 24 * (r : ℝ) * (μ₁ / ε) := by
        have hε := hsup.hε_pos; positivity
      calc 24 * (r : ℝ) * ((b : ℝ) - 1) * μ₁ / ε
          = ((b : ℝ) - 1) * (24 * (r : ℝ) * (μ₁ / ε)) := by ring
        _ ≤ (b : ℝ) * (24 * (r : ℝ) * (μ₁ / ε)) :=
            mul_le_mul_of_nonneg_right hb_le hnonneg
        _ = 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) := by ring
    have h2 : 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) * Real.log (N : ℝ) ≤
        (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) := by
      calc 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) * Real.log (N : ℝ)
          ≤ 24 * (r : ℝ) * (b : ℝ) *
              ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) *
              Real.log (N : ℝ) := by
            have hnonneg : 0 ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) := by positivity
            calc 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) * Real.log (N : ℝ)
                = (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ)) * (μ₁ / ε) := by ring
              _ ≤ (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ)) *
                    ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hsup.hμ₁_bound hnonneg
              _ = 24 * (r : ℝ) * (b : ℝ) *
                    ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) *
                    Real.log (N : ℝ) := by ring
        _ = (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) := by
            have hsq : Real.log (N : ℝ) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
            rw [hsq]
            field_simp [hr_pos.ne', hb_pos.ne', hlog_pos.ne']
    have h3 : (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) ≤ (1 / 2) * (N : ℝ) ^ (1 - α) := by
      rw [div_le_iff₀ hlog_pos]
      nlinarith only [hlog2, hN1a_pos]
    calc k * Real.log (N : ℝ)
        ≤ 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ ≤ (1 / 2) * (N : ℝ) ^ (1 - α) := h2.trans h3
  have hdiv : k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) ≤ 1 / 2 :=
    (div_le_iff₀ hN1a_pos).mpr hk_le
  linarith only [hdiv]

private lemma superHW_k_log_div_le_inv_log {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) ≤ 1 / Real.log (N : ℝ) := by
  intro μ₁ k
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hlog2 := hsup.hlog_ge_two
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := hsup.hr; omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    linarith only [this]
  have h1 : k * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) := by
    have hk_le : k ≤ 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) := by
      dsimp only [k, kSuper]
      have hb_le : (b : ℝ) - 1 ≤ (b : ℝ) := by linarith
      have hμ₁_pos : 0 < μ₁ := hsup.hμ_pos ⟨0, hN0⟩
      have hnonneg : 0 ≤ 24 * (r : ℝ) * (μ₁ / ε) := by have hε := hsup.hε_pos; positivity
      calc 24 * (r : ℝ) * ((b : ℝ) - 1) * μ₁ / ε
          = ((b : ℝ) - 1) * (24 * (r : ℝ) * (μ₁ / ε)) := by ring
        _ ≤ (b : ℝ) * (24 * (r : ℝ) * (μ₁ / ε)) := mul_le_mul_of_nonneg_right hb_le hnonneg
        _ = 24 * (r : ℝ) * (b : ℝ) * (μ₁ / ε) := by ring
    calc k * Real.log (N : ℝ)
        ≤ (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ)) * (μ₁ / ε) := by
          have h := mul_le_mul_of_nonneg_right hk_le hlog_pos.le
          linarith only [h]
      _ ≤ (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ)) *
            ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsup.hμ₁_bound (by positivity)
      _ = (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) := by
          have hsq : Real.log (N : ℝ) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
          rw [hsq]
          field_simp [hr_pos.ne', hb_pos.ne', hlog_pos.ne']
  rw [div_le_div_iff₀ hN1a_pos hlog_pos]
  calc k * Real.log (N : ℝ) * Real.log (N : ℝ)
      ≤ ((N : ℝ) ^ (1 - α) / Real.log (N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hlog_pos.le
    _ = 1 * (N : ℝ) ^ (1 - α) := by rw [div_mul_cancel₀ _ hlog_pos.ne', one_mul]

private lemma superHW_k_one_log_ge {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    192 ≤ kSuper 1 b μ₁ ε * Real.log (N : ℝ) := by
  intro μ₁
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hε_le1 : ε ≤ 1 := hsup.hε_le_one
  have hratio : 1 ≤ μ₁ / ε :=
    (one_le_div hsup.hε_pos).mpr (by linarith only [hμ₁_ge1, hε_le1])
  have hb4 : (4 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    linarith only [this]
  have hlog2 := hsup.hlog_ge_two
  have hk_ge96 : 96 ≤ kSuper 1 b μ₁ ε := by
    dsimp only [kSuper]
    calc (96 : ℝ) = 24 * 1 * 4 * 1 := by norm_num
      _ ≤ 24 * ((1 : ℕ) : ℝ) * ((b : ℝ) - 1) * (μ₁ / ε) := by
          have h1 : 4 * 1 ≤ ((b : ℝ) - 1) * (μ₁ / ε) :=
            mul_le_mul hb4 hratio zero_le_one (by linarith only [hb4])
          push_cast; linarith only [h1]
      _ = 24 * ((1 : ℕ) : ℝ) * ((b : ℝ) - 1) * μ₁ / ε := by ring
  nlinarith only [hk_ge96, hlog2]

/-- Theorem `\ref{thm:zerodelay}` (2a), blocking probability (`arXiv:2509.23918v1`, Section 2):
in the Super-Halfin–Whitt regime under any valid JFSQ routing rule `prob`,
`p_B ≤ 10 (2 r / ((b - η) N^{1 - α}))^r ≤ 10 (2 r / N^{1 - α})^r`. -/
theorem thm_zerodelay_super_blockingProb {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    let η := 1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    blockingProb π ≤ 10 * (2 * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r ∧
      blockingProb π ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  intro μ₁ k η π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have hη_le : η ≤ 3 / 2 := superHW_eta_le hsup
  have hbη_ge : (7 / 2 : ℝ) ≤ (b : ℝ) - η := by linarith only [hb5, hη_le]
  have hη_lt : η < (b : ℝ) := by linarith only [hbη_ge]
  have hbη_ge1 : 1 ≤ (b : ℝ) - η := by linarith only [hbη_ge]
  have hm := blockingProb_le_of_moment_bound hN0 hη_lt π (thm_main_super hsup hprob)
  have hfirst : blockingProb π ≤ 10 * (2 * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r := by
    calc blockingProb π
        ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r / ((b : ℝ) - η) ^ r := hm
      _ = 10 * ((2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) / ((b : ℝ) - η)) ^ r := by
          rw [mul_div_assoc, ← div_pow]
      _ = 10 * (2 * (r : ℝ) / ((b - η) * (N : ℝ) ^ (1 - α))) ^ r := by
          rw [div_div, mul_comm ((N : ℝ) ^ (1 - α)) ((b : ℝ) - η)]
  refine ⟨hfirst, hfirst.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ r) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) hN1a_pos
    (le_mul_of_one_le_left hN1a_pos.le hbη_ge1)

private lemma superHW_one_sub_blockingProb_ge_half {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    (1 : ℝ) / 2 ≤ 1 - blockingProb π := by
  intro π
  have hbp := (thm_zerodelay_super_blockingProb hsup.toOrderOne hprob).2
  have h480 := (superHW_N_ge hsup.toOrderOne).1
  have h1 : 10 * (2 * ((1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) ^ 1 ≤ 20 / 480 := by
    simp only [pow_one, Nat.cast_one, mul_one]
    have h2 : (2 : ℝ) / (N : ℝ) ^ (1 - α) ≤ 2 / 480 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h480
    linarith only [h2]
  linarith only [hbp, h1]

/-- Expected waiting-jobs bound in the Super-Halfin–Whitt regime
(`arXiv:2509.23918v1`, Section 3.4):
`𝔼[Q_W] ≤ N^{1 - α} / μ_1 + 2 k_{super}^{(1)} N^α log N + 20 N^α + 1`. -/
theorem thm_zerodelay_super_waitingJobs {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    waitingJobs π ≤
      (N : ℝ) ^ (1 - α) / μ₁ + 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) +
        20 * (N : ℝ) ^ α + 1 := by
  intro μ₁ k₁ π
  classical
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hlog2 := hsup.hlog_ge_two
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hμ₁_pos : 0 < μ₁ := hsup.hμ_pos ⟨0, hN0⟩
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
  have hsup1 := hsup.toOrderOne
  let c₁ : ℝ := 1 / (6 * μ₁)
  let E_super : Set (QueueState N b) :=
    {q : QueueState N b | superHWLyapunov α k₁ q < 3 * c₁ * (N : ℝ) ^ (1 - α)}
  let E_small : Set (QueueState N b) :=
    {q : QueueState N b |
      totalWaitingJobs q - k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) ≤ (N : ℝ) - totalBusyServers q}
  have h3c₁ : 3 * c₁ = 1 / (2 * μ₁) := by dsimp only [c₁]; field_simp [hμ₁_pos.ne']; ring
  have hk₁_nn : 0 ≤ k₁ := by
    dsimp only [k₁, kSuper]
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    have hb_sub : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith only [hb5]
    have hε := hsup.hε_pos
    positivity
  let η₁ : ℝ := 1 + k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)
  have hm := thm_main_super hsup1 hprob
  simp only [pow_one, Nat.cast_one, mul_one] at hm
  have hm_N : ∑ q : QueueState N b, π.real {q} *
      ((N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ))) ≤ 20 * (N : ℝ) ^ α := by
    calc ∑ q : QueueState N b, π.real {q} *
          ((N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)))
        = (N : ℝ) * ∑ q : QueueState N b, π.real {q} *
            steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ (N : ℝ) * (10 * (2 / (N : ℝ) ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left hm hN_pos.le
      _ = 20 * ((N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
      _ = 20 * (N : ℝ) ^ α := by
          congr 1
          rw [div_eq_iff hN1a_pos.ne', mul_comm, ← Real.rpow_add hN_pos, sub_add_cancel,
            Real.rpow_one]
  have hN_mul_eta₁ : (N : ℝ) * η₁ = (N : ℝ) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
    dsimp only [η₁]
    have hdiv : (N : ℝ) / (N : ℝ) ^ (1 - α) = (N : ℝ) ^ α := by
      rw [div_eq_iff hN1a_pos.ne', mul_comm, ← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    calc (N : ℝ) * (1 + k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))
        = (N : ℝ) + k₁ * ((N : ℝ) / (N : ℝ) ^ (1 - α)) * Real.log (N : ℝ) := by ring
      _ = (N : ℝ) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by rw [hdiv]
  have hpt1 : ∀ q : QueueState N b, q ∈ E_super ∩ E_small →
      totalWaitingJobs q ≤
        (N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
    intro q ⟨hqS, hqM⟩
    have hqS' : superHWLyapunov α k₁ q < (N : ℝ) ^ (1 - α) / (2 * μ₁) := by
      simpa [E_super, h3c₁, one_div, div_eq_mul_inv, mul_comm] using hqS
    have hV_eq : superHWLyapunov α k₁ q =
        totalWaitingJobs q - k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
      rw [superHWLyapunov_def]
      exact min_eq_left hqM
    rw [hV_eq] at hqS'
    linarith only [hqS']
  have hpt2 : ∀ q : QueueState N b, q ∈ E_super ∩ E_smallᶜ →
      totalWaitingJobs q ≤
        (N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)) +
          (N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
    intro q ⟨hqS, hqMc⟩
    have hqS' : superHWLyapunov α k₁ q < (N : ℝ) ^ (1 - α) / (2 * μ₁) := by
      simpa [E_super, h3c₁, one_div, div_eq_mul_inv, mul_comm] using hqS
    have hqM' : (N : ℝ) - totalBusyServers q <
        totalWaitingJobs q - k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
      simp only [E_small, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hqMc
      exact hqMc
    have hV_eq : superHWLyapunov α k₁ q = (N : ℝ) - totalBusyServers q := by
      rw [superHWLyapunov_def]
      exact min_eq_right hqM'.le
    rw [hV_eq] at hqS'
    have htot := totalQueueLen_eq_busy_add_waiting q
    have hst : totalQueueLen q - (N : ℝ) - k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) ≤
        (N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)) := by
      rw [steinTestFun_def, pow_one]
      have hmax := le_max_left (totalQueueLen q / (N : ℝ) - η₁) 0
      have hmul := mul_le_mul_of_nonneg_left hmax hN_pos.le
      calc totalQueueLen q - (N : ℝ) - k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)
          = (N : ℝ) * (totalQueueLen q / (N : ℝ) - η₁) := by
            rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne', hN_mul_eta₁]; ring
        _ ≤ (N : ℝ) * max (totalQueueLen q / (N : ℝ) - η₁) 0 := hmul
    linarith only [hqS', htot, hst]
  have hssc := lem_ssc_super_three hsup1 hprob
  have hE_compl : π.real E_superᶜ ≤ 1 / (N : ℝ) ^ 2 := by
    have h1 : E_superᶜ =
        {q : QueueState N b | 3 * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k₁ q} := by
      ext q; simp [E_super]
    rw [h1]
    have hexp : Real.exp (-2 * ((1 : ℕ) : ℝ) * Real.log (N : ℝ)) = 1 / (N : ℝ) ^ 2 := by
      rw [show -2 * ((1 : ℕ) : ℝ) * Real.log (N : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (N : ℝ))
        by norm_num, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos, one_div]
    exact hssc.trans_eq hexp
  have huniv : ∑ q : QueueState N b, π.real {q} = 1 := sum_measureReal_singleton_eq_one π
  have hsplit_top := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : QueueState N b ↦ q ∈ E_super) (fun q ↦ π.real {q} * totalWaitingJobs q)
  have hsplit_in := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super))
    (fun q : QueueState N b ↦ q ∈ E_small) (fun q ↦ π.real {q} * totalWaitingJobs q)
  simp_rw [Finset.filter_filter] at hsplit_in
  have hsum1 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ q ∈ E_small),
      π.real {q} * totalWaitingJobs q ≤
      (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ q ∈ E_small), π.real {q}) *
        ((N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    exact hpt1 q (Finset.mem_filter.mp hq).2
  have hsum2 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
      π.real {q} * totalWaitingJobs q ≤
      20 * (N : ℝ) ^ α +
        (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
          π.real {q}) * ((N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
    calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
          π.real {q} * totalWaitingJobs q
        ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
            π.real {q} * ((N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)) +
              ((N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ))) := by
          refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          linarith only [hpt2 q (Finset.mem_filter.mp hq).2]
      _ = (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
              π.real {q} * ((N : ℝ) * steinTestFun η₁ 1 (totalQueueLen q / (N : ℝ)))) +
            (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
              π.real {q}) * ((N : ℝ) ^ (1 - α) / (2 * μ₁) +
                k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 20 * (N : ℝ) ^ α +
            (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
              π.real {q}) * ((N : ℝ) ^ (1 - α) / (2 * μ₁) +
                k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
          gcongr
          refine (Finset.sum_le_univ_sum_of_nonneg fun q ↦ ?_).trans hm_N
          exact mul_nonneg measureReal_nonneg
            (mul_nonneg hN_pos.le (steinTestFun_nonneg _ _ _))
  have hsum_prob : (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ q ∈ E_small),
        π.real {q}) +
      (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super ∧ ¬ q ∈ E_small),
        π.real {q}) ≤ 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super))
      (fun q : QueueState N b ↦ q ∈ E_small) (fun q ↦ π.real {q})
    simp_rw [Finset.filter_filter] at h1
    have h2 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super), π.real {q} ≤
        ∑ q : QueueState N b, π.real {q} :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    linarith only [h1, h2, huniv]
  have hsum12_comb : (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super),
      π.real {q} * totalWaitingJobs q) ≤
      ((N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) +
        20 * (N : ℝ) ^ α := by
    have hnonneg : 0 ≤ (N : ℝ) ^ (1 - α) / (2 * μ₁) + k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hsum_prob hnonneg
    linarith only [hsplit_in, hsum1, hsum2, hmul]
  have hsum3 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
      π.real {q} * totalWaitingJobs q ≤ 1 := by
    have hw_le : ∀ q : QueueState N b, totalWaitingJobs q ≤ (N : ℝ) * (b : ℝ) := fun q ↦ by
      have h1 := totalQueueLen_eq_busy_add_waiting q
      have h2 := totalBusyServers_nonneg q
      have h3 := totalQueueLen_le q
      linarith only [h1, h2, h3]
    have hbN := (superHW_N_ge hsup).2.2.2.2
    calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
          π.real {q} * totalWaitingJobs q
        ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
            π.real {q} * ((N : ℝ) * (b : ℝ)) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hw_le q) measureReal_nonneg
      _ = (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super), π.real {q}) *
            ((N : ℝ) * (b : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = π.real E_superᶜ * ((N : ℝ) * (b : ℝ)) := by
          congr 1
          rw [← measureReal_biUnion_finset
            (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            (fun _ _ ↦ measurableSet_singleton _)]
          congr 1; ext q; simp
      _ ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hE_compl (by positivity)
      _ = (b : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 1 / 96 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith only [hbN]
      _ ≤ 1 := by norm_num
  have hk_term_nn : 0 ≤ k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by positivity
  have hdouble : (N : ℝ) ^ (1 - α) / (2 * μ₁) ≤ (N : ℝ) ^ (1 - α) / μ₁ := by
    apply div_le_div_of_nonneg_left hN1a_pos.le hμ₁_pos (by linarith only [hμ₁_pos])
  rw [waitingJobs_def]
  linarith only [hsplit_top, hsum12_comb, hsum3, hk_term_nn, hdouble]

private lemma superHW_waitingJobs_div_N_le {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    waitingJobs π / (N : ℝ) ≤
      (203 / 96 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
  intro μ₁ k₁ π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁_ge1]
  obtain ⟨_, h1a_le_a, ha_le_N, _, _⟩ := superHW_N_ge hsup
  have hw : waitingJobs π ≤
      (N : ℝ) ^ (1 - α) / μ₁ + 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) +
        20 * (N : ℝ) ^ α + 1 := thm_zerodelay_super_waitingJobs hsup hprob
  have hk_log := superHW_k_one_log_ge hsup
  have hX_nn : 0 ≤ k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
    have : 0 ≤ k₁ * Real.log (N : ℝ) := by linarith only [hk_log]
    positivity
  have hN1a_div : (N : ℝ) ^ (1 - α) / (N : ℝ) = 1 / (N : ℝ) ^ α := by
    rw [div_eq_div_iff hN_pos.ne' hNa_pos.ne', one_mul,
      ← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have hNa_div : (N : ℝ) ^ α / (N : ℝ) = 1 / (N : ℝ) ^ (1 - α) := by
    rw [div_eq_div_iff hN_pos.ne' hN1a_pos.ne', one_mul,
      ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  have hinv_N1a_le : 1 / (N : ℝ) ^ (1 - α) ≤
      (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc 1 / (N : ℝ) ^ (1 - α) = (1 / 192 : ℝ) * (192 / (N : ℝ) ^ (1 - α)) := by ring
      _ ≤ (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by gcongr
  have ht1 : (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) ≤
      (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ)
        = (1 / μ₁) * ((N : ℝ) ^ (1 - α) / (N : ℝ)) := by ring
      _ ≤ 1 * (1 / (N : ℝ) ^ α) := by
          rw [hN1a_div]
          exact mul_le_mul_of_nonneg_right ((div_le_one hμ₁_pos).mpr hμ₁_ge1) (by positivity)
      _ = 1 / (N : ℝ) ^ α := one_mul _
      _ ≤ 1 / (N : ℝ) ^ (1 - α) := div_le_div_of_nonneg_left zero_le_one hN1a_pos h1a_le_a
      _ ≤ (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := hinv_N1a_le
  have ht2 : 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) =
      2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ)
        = 2 * k₁ * Real.log (N : ℝ) * ((N : ℝ) ^ α / (N : ℝ)) := by ring
      _ = 2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by rw [hNa_div]; ring
  have ht3 : 20 * (N : ℝ) ^ α / (N : ℝ) ≤
      (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc 20 * (N : ℝ) ^ α / (N : ℝ)
        = 20 * (1 / (N : ℝ) ^ (1 - α)) := by rw [mul_div_assoc, hNa_div]
      _ ≤ 20 * ((1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left hinv_N1a_le (by norm_num)
      _ = (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
  have ht4 : 1 / (N : ℝ) ≤ (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) :=
    (div_le_div_of_nonneg_left zero_le_one hN1a_pos (h1a_le_a.trans ha_le_N)).trans hinv_N1a_le
  have hw_div : waitingJobs π / (N : ℝ) ≤
      (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) +
        2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) +
        20 * (N : ℝ) ^ α / (N : ℝ) + 1 / (N : ℝ) := by
    simpa only [add_div] using div_le_div_of_nonneg_right hw hN_pos.le
  calc waitingJobs π / (N : ℝ)
      ≤ (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) +
          2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) +
          20 * (N : ℝ) ^ α / (N : ℝ) + 1 / (N : ℝ) := hw_div
    _ ≤ (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) +
          2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) +
          (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) +
          (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
        rw [ht2]; exact add_le_add (add_le_add (add_le_add ht1 le_rfl) ht3) ht4
    _ = (203 / 96 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring

private lemma superHW_blockingProb_le {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    blockingProb π ≤ (40 / 7 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
  intro μ₁ k₁ π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hbp := (thm_zerodelay_super_blockingProb hsup.toOrderOne hprob).1
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
  have hη_le := superHW_eta_le hsup.toOrderOne
  let η₁ := 1 + k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)
  have hbη : (7 / 2 : ℝ) ≤ (b : ℝ) - η₁ := by dsimp only [η₁]; linarith only [hb5, hη_le]
  have hk_log := superHW_k_one_log_ge hsup
  have hinv_N1a_le : 1 / (N : ℝ) ^ (1 - α) ≤
      (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc 1 / (N : ℝ) ^ (1 - α) = (1 / 192 : ℝ) * (192 / (N : ℝ) ^ (1 - α)) := by ring
      _ ≤ (1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by gcongr
  have h1 : 10 * (2 * ((1 : ℕ) : ℝ) / (((b : ℝ) - η₁) * (N : ℝ) ^ (1 - α))) ^ 1 ≤
      (40 / 7 : ℝ) * (1 / (N : ℝ) ^ (1 - α)) := by
    simp only [pow_one, Nat.cast_one, mul_one]
    have hsub_le := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      (mul_le_mul_of_nonneg_right hbη hN1a_pos.le)
    calc 10 * (2 / ((b - η₁) * (N : ℝ) ^ (1 - α)))
        ≤ 10 * (2 / ((7 / 2) * (N : ℝ) ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left hsub_le (by norm_num)
      _ = (40 / 7 : ℝ) * (1 / (N : ℝ) ^ (1 - α)) := by ring
  calc blockingProb π
      ≤ (40 / 7 : ℝ) * (1 / (N : ℝ) ^ (1 - α)) := hbp.trans h1
    _ ≤ (40 / 7 : ℝ) * ((1 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) :=
        mul_le_mul_of_nonneg_left hinv_N1a_le (by norm_num)
    _ = (40 / 7 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring

private lemma superHW_k_one_le {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    kSuper 1 b μ₁ ε ≤ kSuper r b μ₁ ε := by
  intro μ₁
  dsimp only [kSuper]
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hμ₁_pos : 0 < μ₁ := hsup.hμ_pos ⟨0, hN0⟩
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
  have hb4 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    linarith only [this]
  have hε := hsup.hε_pos
  gcongr
  exact hsup.hr

/-- Theorem `\ref{thm:zerodelay}` (2b), expected waiting time (`arXiv:2509.23918v1`, Section 2):
in the Super-Halfin–Whitt regime under any valid JFSQ routing rule `prob`,
`𝔼[W] ≤ 6 (k_{super}^{(1)} log N / N^{1 - α} + log N / √N) ≤`
`6 (k_{super} log N / N^{1 - α} + log N / √N)`. -/
theorem thm_zerodelay_super_expectedWaitingTime {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let k := kSuper r b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    expectedWaitingTime lam π ≤
      6 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) + Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ∧
      expectedWaitingTime lam π ≤
        6 * (k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) + Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
  intro μ₁ k₁ k π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁_ge1]
  have hlog2 := hsup.hlog_ge_two
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  obtain ⟨_, _, ha_le_N, hlam_ge, _⟩ := superHW_N_ge hsup
  have hbp_ge := superHW_one_sub_blockingProb_ge_half hsup hprob
  have hw : waitingJobs π ≤
      (N : ℝ) ^ (1 - α) / μ₁ + 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) +
        20 * (N : ℝ) ^ α + 1 := thm_zerodelay_super_waitingJobs hsup hprob
  have hden_ge : (3 / 8 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) * (1 - blockingProb π) := by
    have h1 : (3 / 4 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_ge hN_pos.le
    calc (3 / 8 : ℝ) * (N : ℝ)
        = (3 / 4 : ℝ) * (N : ℝ) * (1 / 2) := by ring
      _ ≤ lam * (N : ℝ) * (1 - blockingProb π) :=
          mul_le_mul h1 hbp_ge (by norm_num) (by positivity)
  have hN1a_div : (N : ℝ) ^ (1 - α) / (N : ℝ) = 1 / (N : ℝ) ^ α := by
    rw [div_eq_div_iff hN_pos.ne' hNa_pos.ne', one_mul,
      ← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have hNa_div : (N : ℝ) ^ α / (N : ℝ) = 1 / (N : ℝ) ^ (1 - α) := by
    rw [div_eq_div_iff hN_pos.ne' hN1a_pos.ne', one_mul,
      ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  have hsqrt_le_Na : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsup.hN.le) hsup.hα_ge
  have ht1 : (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by
    calc (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ)
        = (1 / μ₁) * ((N : ℝ) ^ (1 - α) / (N : ℝ)) := by ring
      _ ≤ 1 * (1 / (N : ℝ) ^ α) := by
          rw [hN1a_div]
          exact mul_le_mul_of_nonneg_right ((div_le_one hμ₁_pos).mpr hμ₁_ge1) (by positivity)
      _ = 1 / (N : ℝ) ^ α := one_mul _
      _ ≤ 1 / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_left zero_le_one hsqrt_pos hsqrt_le_Na
      _ ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlog2]) hsqrt_pos.le
  have hk_log := superHW_k_one_log_ge hsup
  have ht3 : 20 * (N : ℝ) ^ α / (N : ℝ) ≤
      (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc 20 * (N : ℝ) ^ α / (N : ℝ)
        = 20 / (N : ℝ) ^ (1 - α) := by rw [mul_div_assoc, hNa_div]; ring
      _ = (20 / 192 : ℝ) * (192 / (N : ℝ) ^ (1 - α)) := by ring
      _ ≤ (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
          gcongr
  have ht4 : 1 / (N : ℝ) ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ (N : ℝ) := hsqrt_le_Na.trans ha_le_N
    calc 1 / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hsqrt_pos h1
      _ ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlog2]) hsqrt_pos.le
  have hdiv_N : waitingJobs π / (N : ℝ) ≤
      (9 / 4 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) +
        Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
    have ht2 : 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) =
        2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
      calc 2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ)
          = 2 * k₁ * Real.log (N : ℝ) * ((N : ℝ) ^ α / (N : ℝ)) := by ring
        _ = 2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by rw [hNa_div]; ring
    have hw_div : waitingJobs π / (N : ℝ) ≤
        (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) +
          2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) +
          20 * (N : ℝ) ^ α / (N : ℝ) + 1 / (N : ℝ) := by
      simpa only [add_div] using div_le_div_of_nonneg_right hw hN_pos.le
    have hA : 0 ≤ k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
      have : 0 ≤ k₁ * Real.log (N : ℝ) := by linarith only [hk_log]
      positivity
    have hB : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by positivity
    calc waitingJobs π / (N : ℝ)
        ≤ (N : ℝ) ^ (1 - α) / μ₁ / (N : ℝ) +
            2 * k₁ * (N : ℝ) ^ α * Real.log (N : ℝ) / (N : ℝ) +
            20 * (N : ℝ) ^ α / (N : ℝ) + 1 / (N : ℝ) := hw_div
      _ ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) +
            2 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) +
            (20 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) +
            Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by
          rw [ht2]; exact add_le_add (add_le_add (add_le_add ht1 le_rfl) ht3) ht4
      _ ≤ (9 / 4 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) +
            Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
          nlinarith only [hA, hB]
  have hfirst : expectedWaitingTime lam π ≤
      6 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) + Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
    rw [expectedWaitingTime_def]
    have hw_nn : 0 ≤ waitingJobs π := by
      rw [waitingJobs_def]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg measureReal_nonneg (totalWaitingJobs_nonneg q)
    calc waitingJobs π / (lam * (N : ℝ) * (1 - blockingProb π))
        ≤ waitingJobs π / ((3 / 8 : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_left hw_nn (by positivity) hden_ge
      _ = (8 / 3 : ℝ) * (waitingJobs π / (N : ℝ)) := by ring
      _ ≤ (8 / 3 : ℝ) * ((9 / 4 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) +
            Real.log (N : ℝ) / Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_N (by norm_num)
      _ = 6 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) +
            Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hk₁_le_k := superHW_k_one_le hsup
  gcongr

/-- Unconditional repaired waiting probability bound (`Theorem \ref{thm:zerodelay}`, part 2c)
in the Super-Halfin–Whitt regime under any valid JFSQ routing rule `prob`:
`p_W ≤ 3 μ_1 (k_{super}^{(1)} log N / N^{1 - α}) ≤ 3 μ_1 (k_{super} log N / N^{1 - α})`. -/
theorem thm_zerodelay_super_waitingProb {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let k := kSuper r b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    waitingProb π ≤ 3 * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) ∧
      waitingProb π ≤ 3 * μ₁ * (k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
  intro μ₁ k₁ k π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁_ge1]
  have hlog2 := hsup.hlog_ge_two
  obtain ⟨_, _, _, hlam_ge, _⟩ := superHW_N_ge hsup
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
  have hfb := lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs hN0 (by have := hsup.hb; omega)
    hsup.hlam_pos hsup.hμ_pos hsup.hanti hprob
  have hw_div := superHW_waitingJobs_div_N_le hsup hprob
  have hbp := superHW_blockingProb_le hsup hprob
  have hk_log := superHW_k_one_log_ge hsup
  have hX_nn : 0 ≤ k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
    have : 0 ≤ k₁ * Real.log (N : ℝ) := by linarith only [hk_log]
    positivity
  have hnbp_le : nonBlockedWaitProb π ≤
      (4 / 3 : ℝ) * (203 / 96 : ℝ) * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    have hlamN : (3 / 4 : ℝ) * (N : ℝ) ≤ lam * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_ge hN_pos.le
    have hnbp_nn : 0 ≤ nonBlockedWaitProb π := by
      rw [nonBlockedWaitProb_def]; exact measureReal_nonneg
    have h1 : (3 / 4 : ℝ) * (N : ℝ) * nonBlockedWaitProb π ≤ μ₁ * waitingJobs π :=
      (mul_le_mul_of_nonneg_right hlamN hnbp_nn).trans hfb
    have hdiv : nonBlockedWaitProb π ≤ μ₁ * (waitingJobs π / (N : ℝ)) / (3 / 4 : ℝ) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)]
      calc nonBlockedWaitProb π * (3 / 4 : ℝ)
          = ((3 / 4 : ℝ) * (N : ℝ) * nonBlockedWaitProb π) / (N : ℝ) := by
            field_simp [hN_pos.ne']
        _ ≤ (μ₁ * waitingJobs π) / (N : ℝ) := div_le_div_of_nonneg_right h1 hN_pos.le
        _ = μ₁ * (waitingJobs π / (N : ℝ)) := by ring
    calc nonBlockedWaitProb π
        ≤ μ₁ * (waitingJobs π / (N : ℝ)) / (3 / 4 : ℝ) := hdiv
      _ ≤ μ₁ * ((203 / 96 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_div hμ₁_pos.le) (by norm_num)
      _ = (4 / 3 : ℝ) * (203 / 96 : ℝ) * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
          ring
  have hbp_le : blockingProb π ≤
      (40 / 7 / 192 : ℝ) * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc blockingProb π
        ≤ (40 / 7 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := hbp
      _ ≤ (40 / 7 / 192 : ℝ) * (μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX_nn hμ₁_ge1) (by norm_num)
      _ = (40 / 7 / 192 : ℝ) * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
  have hfirst : waitingProb π ≤ 3 * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    have hM_nn : 0 ≤ μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) :=
      mul_nonneg hμ₁_pos.le hX_nn
    rw [waitingProb_eq_blockingProb_add_nonBlockedWaitProb (by have := hsup.hb; omega) π]
    calc blockingProb π + nonBlockedWaitProb π
        ≤ ((40 / 7 / 192 : ℝ) + (4 / 3 : ℝ) * (203 / 96 : ℝ)) *
            (μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) := by
          linarith only [hbp_le, hnbp_le]
      _ ≤ 3 * (μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) := by
          nlinarith only [hM_nn]
      _ = 3 * μ₁ * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hk₁_le_k := superHW_k_one_le hsup
  gcongr

/-- Conditional `μ_1`-free waiting probability bound (`Theorem \ref{thm:zerodelay}`, part 2c)
in the Super-Halfin–Whitt regime when `c * 𝔼[S] ≤ 𝔼[T_Q]`, `2 / N^α ≤ ε`, `1 / log N ≤ ε`, and
idle servers in the fastest `N_2` prefix are prioritized (as under `jfsqPriorityProb`):
`p_W ≤ (1 + 25 / c) (k_{super}^{(1)} log N / N^{1 - α})`. -/
theorem thm_zerodelay_super_waitingProb_of_condWaitTime_ge {N b r N₂ : ℕ} {lam α ε c : ℝ}
    {μ : Fin N → ℝ} {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ) (hprob : IsJFSQRouting μ prob)
    (hc : 0 < c) (hε_lower : 2 / (N : ℝ) ^ α ≤ ε) (hε_log : 1 / Real.log (N : ℝ) ≤ ε)
    (hroute : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hcond : c * expectedServiceTime lam (jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob) ≤
      expectedCondWaitTime lam (jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob)) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k₁ := kSuper 1 b μ₁ ε
    let k := kSuper r b μ₁ ε
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    waitingProb π ≤ (1 + 25 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) ∧
      waitingProb π ≤ (1 + 25 / c) * (k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
  intro μ₁ k₁ k π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsup.hN.le
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hμ₁_pos : 0 < μ₁ := by linarith only [hμ₁_ge1]
  have hlog2 := hsup.hlog_ge_two
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
  obtain ⟨h480, h1a_le_a, ha_le_N, _, _⟩ := superHW_N_ge hsup
  have hN_ge480 : (480 : ℝ) ≤ (N : ℝ) := by linarith only [h480, h1a_le_a, ha_le_N]
  have hN1a_le_sqrt : (N : ℝ) ^ (1 - α) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hsup.hα_ge])
  have h5sqrt : 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
    have hε_le1 : ε ≤ 1 := hsup.hε_le_one
    have hratio : 1 ≤ μ₁ / ε :=
      (one_le_div hsup.hε_pos).mpr (by linarith only [hμ₁_ge1, hε_le1])
    have hbound : 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - α) :=
      (one_le_div hden_pos).mp (hratio.trans hsup.hμ₁_bound)
    have h240 : 240 * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : 240 * Real.log (N : ℝ) ≤ 120 * Real.log (N : ℝ) ^ 2 := by
        rw [sq]; nlinarith only [hlog2, hlog_pos]
      have h2 : 120 * Real.log (N : ℝ) ^ 2 ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
        have hrb : 5 ≤ (r : ℝ) * (b : ℝ) := by nlinarith only [hr1, hb5]
        have hsq_nn : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hrb, hsq_nn]
      linarith only [h1, h2, hbound, hN1a_le_sqrt]
    calc 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        ≤ 5 * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / 240) := by
          gcongr; linarith only [h240]
      _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / 48 := by ring
      _ = (N : ℝ) / 48 := by rw [Real.mul_self_sqrt hN_pos.le]
      _ ≤ (N : ℝ) / 4 := by linarith only [hN_pos]
  let μ_N2 := rateAt (Nat.le_of_lt hsup.hN) μ N₂
  have hN₂_lt := hsup.hN₂_lt
  have hμ_N2_eq : μ_N2 = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hμ_N2_upper : μ_N2 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
    have hle1 : μ_N2 ≤ μ₁ := by
      rw [hμ_N2_eq]; exact hsup.hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hε_le1 : ε ≤ 1 := hsup.hε_le_one
    have hμ₁_le : μ₁ ≤ μ₁ / ε := le_div_self hμ₁_pos.le hsup.hε_pos hε_le1
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    have hden_ge : Real.log (N : ℝ) ≤ 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hsq : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by rw [sq]; nlinarith only [hlog2]
      have hrb : 1 ≤ 24 * (r : ℝ) * (b : ℝ) := by nlinarith only [hr1, hb5]
      have hsq_nn : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hrb, hsq_nn]
    have h2 := hsup.hμ₁_bound.trans
      (div_le_div_of_nonneg_left hN1a_pos.le hlog_pos hden_ge)
    have h3 : (N : ℝ) ^ (1 - α) / Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hN1a_le_sqrt hlog_pos.le
    exact hle1.trans (hμ₁_le.trans (h2.trans h3))
  have hmost := lem_most_n2 hsup.hN (by have := hsup.hb; omega) hsup.hlam_pos hsup.hμ_pos
    hsup.hμ_sum hsup.hN₂_sum
    (fun n hn ↦ by rw [hμ_N2_eq]; exact hsup.hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt hn)))
    (by rw [hμ_N2_eq]; exact hsup.hμ_pos _)
    (hμ_N2_eq ▸ hsup.hμ_lower ⟨N₂, hN₂_lt⟩)
    hμ_N2_upper hprob hroute
  have hε_exp : Real.exp (-ε * Real.log (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ ε * Real.log (N : ℝ) ^ 2 := by
      have hmul := (div_le_iff₀ hlog_pos).mp hε_log
      rw [sq]
      nlinarith only [hmul, hlog_pos]
    calc Real.exp (-ε * Real.log (N : ℝ) ^ 2)
        ≤ Real.exp (-Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 / (N : ℝ) := by rw [Real.exp_neg, Real.exp_log hN_pos, one_div]
  have htail_compl : π.real ({q : QueueState N b |
      idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ ≤ 1 / 2 := by
    have hcompl : π.real ({q : QueueState N b |
        idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ =
        1 - π.real {q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)} := by
      conv_lhs => rw [Measure.real_def]
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top π _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real_def]
    calc π.real ({q : QueueState N b |
          idlePrefixCount N₂ q ≤ 5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)})ᶜ
        ≤ Real.exp (-ε * Real.log (N : ℝ) ^ 2) := by
          linarith only [hmost, hcompl]
      _ ≤ 1 / (N : ℝ) := hε_exp
      _ ≤ 1 / 480 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge480
      _ ≤ 1 / 2 := by norm_num
  have hbusy_ge : (N : ℝ) / 8 ≤ busyServers π :=
    busyServers_ge_eighth_N hN0 hsup.hlam hsup.hε_pos hsup.hμ_lower hsup.hμ_sum hsup.hN₂_le
      hsup.hN₂_sum hε_lower h5sqrt π htail_compl
  have hbusy_pos : 0 < busyServers π := lt_of_lt_of_le (by positivity) hbusy_ge
  have hnbp := nonBlockedWaitProb_le_of_condWaitTime hN0 (by have := hsup.hb; omega) hsup.hlam_pos
    hsup.hμ_pos hprob hc hbusy_pos hcond
  have hw_div := superHW_waitingJobs_div_N_le hsup hprob
  have hbp := superHW_blockingProb_le hsup hprob
  have hk_log := superHW_k_one_log_ge hsup
  have hX_nn : 0 ≤ k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
    have : 0 ≤ k₁ * Real.log (N : ℝ) := by linarith only [hk_log]
    positivity
  have hnbp_le : nonBlockedWaitProb π ≤
      (25 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    have hw_nn : 0 ≤ waitingJobs π := by
      rw [waitingJobs_def]
      exact Finset.sum_nonneg fun q _ ↦
        mul_nonneg measureReal_nonneg (totalWaitingJobs_nonneg q)
    calc nonBlockedWaitProb π
        ≤ waitingJobs π / (c * busyServers π) := hnbp
      _ ≤ waitingJobs π / (c * ((N : ℝ) / 8)) :=
          div_le_div_of_nonneg_left hw_nn (by positivity) (mul_le_mul_of_nonneg_left hbusy_ge hc.le)
      _ = (8 / c) * (waitingJobs π / (N : ℝ)) := by ring
      _ ≤ (8 / c) * ((203 / 96 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) :=
          mul_le_mul_of_nonneg_left hw_div (by positivity)
      _ ≤ (25 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
          have h8 : (8 : ℝ) * (203 / 96 : ℝ) ≤ 25 := by norm_num
          have hc_pos : 0 ≤ (1 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by positivity
          calc (8 / c) * ((203 / 96 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)))
              = (8 * (203 / 96 : ℝ)) *
                  ((1 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) := by ring
            _ ≤ 25 * ((1 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α))) :=
                mul_le_mul_of_nonneg_right h8 hc_pos
            _ = (25 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by ring
  have hbp_le : blockingProb π ≤ 1 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    calc blockingProb π
        ≤ (40 / 7 / 192 : ℝ) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := hbp
      _ ≤ 1 * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by nlinarith only [hX_nn]
  have hfirst : waitingProb π ≤ (1 + 25 / c) * (k₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)) := by
    rw [waitingProb_eq_blockingProb_add_nonBlockedWaitProb (by have := hsup.hb; omega) π]
    linarith only [hbp_le, hnbp_le]
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hk₁_le_k := superHW_k_one_le hsup
  gcongr

/-- Asymptotic `IsBigO` formulation of Theorem `\ref{thm:zerodelay}` (2)
(`arXiv:2509.23918v1`, Section 2) for sequences of Super-Halfin–Whitt systems. -/
theorem thm_zerodelay_super_isBigO {N b r N₂ : ℕ → ℕ} {lam α ε : ℕ → ℝ}
    {μ : (m : ℕ) → Fin (N m) → ℝ}
    {prob : (m : ℕ) → QueueState (N m) (b m) → Fin (N m) → ℝ}
    (hsup : ∀ m : ℕ, SuperHWAssumptions (N m) (b m) (r m) (N₂ m) (lam m) (α m) (ε m) (μ m))
    (hprob : ∀ m : ℕ, IsJFSQRouting (μ m) (prob m)) :
    let μ₁ := fun m ↦ μ m ⟨0, lt_trans zero_lt_one (hsup m).hN⟩
    let k := fun m ↦ kSuper (r m) (b m) (μ₁ m) (ε m)
    let π := fun m ↦ jfsqStationary (hsup m).hlam_pos (hsup m).hμ_pos (hprob m)
    let rateW := fun m ↦ k m * Real.log (N m : ℝ) / (N m : ℝ) ^ (1 - α m) +
      Real.log (N m : ℝ) / Real.sqrt (N m : ℝ)
    let rateP := fun m ↦ k m * Real.log (N m : ℝ) / (N m : ℝ) ^ (1 - α m)
    (fun m ↦ expectedWaitingTime (lam m) (π m)) =O[atTop] rateW ∧
      (∀ M : ℝ, (∀ᶠ m in atTop, μ₁ m ≤ M) → (fun m ↦ waitingProb (π m)) =O[atTop] rateP) ∧
      (∀ c : ℝ, 0 < c →
        (∀ᶠ m in atTop, 2 / (N m : ℝ) ^ (α m) ≤ ε m ∧ 1 / Real.log (N m : ℝ) ≤ ε m ∧
          (∀ q : QueueState (N m) (b m), (∃ i : Fin (N m), i.val < N₂ m ∧ (q i : ℕ) = 0) →
            ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₂ m ∧ (q n : ℕ) = 0),
              prob m q n = 1) ∧
          c * expectedServiceTime (lam m) (π m) ≤ expectedCondWaitTime (lam m) (π m)) →
        (fun m ↦ waitingProb (π m)) =O[atTop] rateP) := by
  intro μ₁ k π rateW rateP
  have hrateP_nn : ∀ m : ℕ, 0 ≤ rateP m := fun m ↦ by
    have hN0 : 0 < N m := lt_trans zero_lt_one (hsup m).hN
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hN0
    have hlog2 := (hsup m).hlog_ge_two
    have hr1 : (1 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast (hsup m).hr
    have hb5 : (5 : ℝ) ≤ (b m : ℝ) := by exact_mod_cast (hsup m).hb
    have hb_sub : (0 : ℝ) ≤ (b m : ℝ) - 1 := by linarith only [hb5]
    have hμ₁_pos : 0 < μ₁ m := (hsup m).hμ_pos ⟨0, hN0⟩
    have hε := (hsup m).hε_pos
    dsimp only [rateP, k, kSuper]; positivity
  have hrateW_nn : ∀ m : ℕ, 0 ≤ rateW m := fun m ↦ by
    have hN0 : 0 < N m := lt_trans zero_lt_one (hsup m).hN
    have hlog2 := (hsup m).hlog_ge_two
    have hsqrt_nn : 0 ≤ Real.sqrt (N m : ℝ) := Real.sqrt_nonneg _
    have hp := hrateP_nn m
    dsimp only [rateW]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6, Eventually.of_forall fun m ↦ ?_⟩
    have hw_nn : 0 ≤ expectedWaitingTime (lam m) (π m) := by
      have hN0 : 0 < N m := lt_trans zero_lt_one (hsup m).hN
      have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hN0
      have hprob_π : IsProbabilityMeasure (π m) :=
        isProbabilityMeasure_jfsqStationary (hsup m).hlam_pos (hsup m).hμ_pos (hprob m)
      have hbp_lt : blockingProb (π m) < 1 :=
        blockingProb_lt_one hN0 (by have := (hsup m).hb; omega)
          (hsup m).hlam_pos (hsup m).hμ_pos (hprob m)
      have hw_sum : 0 ≤ waitingJobs (π m) := by
        rw [waitingJobs_def]
        exact Finset.sum_nonneg fun q _ ↦ mul_nonneg measureReal_nonneg (totalWaitingJobs_nonneg q)
      rw [expectedWaitingTime_def]
      exact div_nonneg hw_sum
        (mul_nonneg (mul_nonneg (hsup m).hlam_pos.le hN_pos.le) (sub_nonneg.mpr hbp_lt.le))
    rw [Real.norm_of_nonneg hw_nn, Real.norm_of_nonneg (hrateW_nn m)]
    exact (thm_zerodelay_super_expectedWaitingTime (hsup m) (hprob m)).2
  · intro M hM
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * max M 1, ?_⟩
    filter_upwards [hM] with m hmM
    have hwp_nn : 0 ≤ waitingProb (π m) := by rw [waitingProb_def]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hwp_nn, Real.norm_of_nonneg (hrateP_nn m)]
    have h1 := (thm_zerodelay_super_waitingProb (hsup m) (hprob m)).2
    have hM1 : μ₁ m ≤ max M 1 := hmM.trans (le_max_left _ _)
    have h2 : 3 * μ₁ m * rateP m ≤ 3 * max M 1 * rateP m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 (by norm_num)) (hrateP_nn m)
    exact h1.trans h2
  · intro c hc hcond
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + 25 / c, ?_⟩
    filter_upwards [hcond] with m ⟨hε_low, hε_log, hroute, hm_cond⟩
    have hwp_nn : 0 ≤ waitingProb (π m) := by rw [waitingProb_def]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg hwp_nn, Real.norm_of_nonneg (hrateP_nn m)]
    exact (thm_zerodelay_super_waitingProb_of_condWaitTime_ge (hsup m) (hprob m) hc
      hε_low hε_log hroute hm_cond).2

/-- Asymptotic zero-waiting convergence (`Tendsto ... (𝓝 0)`) in the Super-Halfin–Whitt regime
for arbitrary `α m ∈ [1/2, 1)` and growing `N m → ∞`. -/
theorem thm_zerodelay_super_tendsto {N b r N₂ : ℕ → ℕ} {lam α ε : ℕ → ℝ}
    {μ : (m : ℕ) → Fin (N m) → ℝ}
    {prob : (m : ℕ) → QueueState (N m) (b m) → Fin (N m) → ℝ}
    (hsup : ∀ m : ℕ, SuperHWAssumptions (N m) (b m) (r m) (N₂ m) (lam m) (α m) (ε m) (μ m))
    (hprob : ∀ m : ℕ, IsJFSQRouting (μ m) (prob m))
    (hN_tendsto : Tendsto N atTop atTop) :
    let μ₁ := fun m ↦ μ m ⟨0, lt_trans zero_lt_one (hsup m).hN⟩
    let π := fun m ↦ jfsqStationary (hsup m).hlam_pos (hsup m).hμ_pos (hprob m)
    Tendsto (fun m ↦ expectedWaitingTime (lam m) (π m)) atTop (nhds 0) ∧
      (∀ M : ℝ, (∀ᶠ m in atTop, μ₁ m ≤ M) →
        Tendsto (fun m ↦ waitingProb (π m)) atTop (nhds 0)) ∧
      (∀ c : ℝ, 0 < c →
        (∀ᶠ m in atTop, 2 / (N m : ℝ) ^ (α m) ≤ ε m ∧ 1 / Real.log (N m : ℝ) ≤ ε m ∧
          (∀ q : QueueState (N m) (b m), (∃ i : Fin (N m), i.val < N₂ m ∧ (q i : ℕ) = 0) →
            ∑ n ∈ Finset.univ.filter (fun n : Fin (N m) ↦ n.val < N₂ m ∧ (q n : ℕ) = 0),
              prob m q n = 1) ∧
          c * expectedServiceTime (lam m) (π m) ≤ expectedCondWaitTime (lam m) (π m)) →
        Tendsto (fun m ↦ waitingProb (π m)) atTop (nhds 0)) := by
  intro μ₁ π
  let k := fun m ↦ kSuper (r m) (b m) (μ₁ m) (ε m)
  let rateP := fun m ↦ k m * Real.log (N m : ℝ) / (N m : ℝ) ^ (1 - α m)
  let rateW := fun m ↦ rateP m + Real.log (N m : ℝ) / Real.sqrt (N m : ℝ)
  have hN_real : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_tendsto
  have hlog_comp : Tendsto (fun m ↦ Real.log (N m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_real
  have hinv_log : Tendsto (fun m ↦ 1 / Real.log (N m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_comp
  have hrateP_nn : ∀ m : ℕ, 0 ≤ rateP m := fun m ↦ by
    have hN0 : 0 < N m := lt_trans zero_lt_one (hsup m).hN
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hN0
    have hlog2 := (hsup m).hlog_ge_two
    have hr1 : (1 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast (hsup m).hr
    have hb5 : (5 : ℝ) ≤ (b m : ℝ) := by exact_mod_cast (hsup m).hb
    have hb_sub : (0 : ℝ) ≤ (b m : ℝ) - 1 := by linarith only [hb5]
    have hμ₁_pos : 0 < μ₁ m := (hsup m).hμ_pos ⟨0, hN0⟩
    have hε := (hsup m).hε_pos
    dsimp only [rateP, k, kSuper]; positivity
  have hrateP_zero : Tendsto rateP atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_log hrateP_nn
      (fun m ↦ superHW_k_log_div_le_inv_log (hsup m))
  have hsqrt_zero :
      Tendsto (fun m ↦ Real.log (N m : ℝ) / Real.sqrt (N m : ℝ)) atTop (nhds 0) := by
    have hq_zero : Tendsto (fun m ↦ 4 * (N m : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hN_real
      simpa only [Function.comp_apply, mul_zero] using h1.const_mul (4 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_zero
      (fun m ↦ by
        have hlog2 := (hsup m).hlog_ge_two
        exact div_nonneg (by linarith only [hlog2]) (Real.sqrt_nonneg _))
      (fun m ↦ by
        have h1 : Real.log (N m : ℝ) / Real.sqrt (N m : ℝ) ≤ 4 * (N m : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hx := (hsup m).hlog_ge_two
          have hx1 : (1 : ℝ) ≤ (N m : ℝ) := by exact_mod_cast (hsup m).hN.le
          have hx0 : 0 < (N m : ℝ) := by linarith only [hx1]
          have hx14_pos : 0 < (N m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
          have hlog_eq : Real.log (N m : ℝ) = 4 * Real.log ((N m : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.log_rpow hx0]; ring
          have hlog_le : Real.log ((N m : ℝ) ^ (1 / 4 : ℝ)) ≤ (N m : ℝ) ^ (1 / 4 : ℝ) := by
            have h := Real.add_one_le_exp (Real.log ((N m : ℝ) ^ (1 / 4 : ℝ)))
            rw [Real.exp_log hx14_pos] at h
            linarith only [h]
          have hsqrt_eq : Real.sqrt (N m : ℝ) =
              (N m : ℝ) ^ (1 / 4 : ℝ) * (N m : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; congr 1; norm_num
          rw [hlog_eq, hsqrt_eq, Real.rpow_neg hx0.le, ← div_eq_mul_inv]
          calc 4 * Real.log ((N m : ℝ) ^ (1 / 4 : ℝ)) /
                ((N m : ℝ) ^ (1 / 4 : ℝ) * (N m : ℝ) ^ (1 / 4 : ℝ))
              ≤ 4 * (N m : ℝ) ^ (1 / 4 : ℝ) /
                  ((N m : ℝ) ^ (1 / 4 : ℝ) * (N m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
            _ = 4 / (N m : ℝ) ^ (1 / 4 : ℝ) := by field_simp [hx14_pos.ne']
        exact h1)
  have hrateW_zero : Tendsto rateW atTop (nhds 0) := by
    simpa only [rateW, add_zero] using hrateP_zero.add hsqrt_zero
  obtain ⟨hO_w, hO_p1, hO_p2⟩ := thm_zerodelay_super_isBigO hsup hprob
  exact ⟨hO_w.trans_tendsto hrateW_zero,
    fun M hM ↦ (hO_p1 M hM).trans_tendsto hrateP_zero,
    fun c hc hcond ↦ (hO_p2 c hc hcond).trans_tendsto hrateP_zero⟩

end SuperHalfinWhittZeroDelay

end Papers.arxiv_2509_23918

end
