module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.InitialContainment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Revision Lemma for Graph Containers

This module formalizes Section 4.4 (`sect:revisionLemma`, `main.tex:656-719`) of Cameron Seth,
*A Tolerant Independent Set Tester* (`arXiv:2503.21441`):

* `Papers.arxiv_2503_21441.revision_lemma`: Lemma `lem:revision` (`main.tex:664-674`),
  showing that when the final container `C` is large relative to the worst removal ratio `r`
  achieved at a step `D ⊇ C`, there exists a revision vertex `v ∈ J` such that removing `D_{↑v}`
  reduces `|C|` to `(1 - γ) ρ n` while losing at most `(16 γ log₂²(8 ρ / ε) / √ℓ) |J|`
  vertices from `J`.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section Helpers

/-- Elementary upper bound `Real.log 2 < 3 / 4` (via `exp(1) ≥ 8 / 3`, so `2^4 = 16 < e^3`). -/
theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow, Nat.cast_one, Nat.cast_mul] at hsum
    norm_num at hsum ⊢
    linarith
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have h1 : ((8 : ℝ) / 3) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp1 3
    have h2 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2] at h1
    norm_num at h1 ⊢
    linarith
  have hlog : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log (Real.exp 3) :=
    Real.log_lt_log (by norm_num) (by norm_num at hexp3 ⊢; exact hexp3)
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog ⊢
  linarith

/-- Binomial edge-sampling ratio bound: for `2 ≤ b ≤ a`, `(a - 2).choose (b - 2) / a.choose b ≤
b² / a²`. -/
theorem choose_ratio_le_sq_div {a b : ℕ} (hab : b ≤ a) (hb : 2 ≤ b) :
    ((a - 2).choose (b - 2) : ℝ) / (a.choose b : ℝ) ≤ (b : ℝ) ^ 2 / (a : ℝ) ^ 2 := by
  have hmul_step : ∀ u v : ℕ, v ≤ u →
      (u + 1) * u.choose v = (v + 1) * (u + 1).choose (v + 1) := by
    intro u v hvu
    have h1 := Nat.choose_mul_factorial_mul_factorial hvu
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hvu)
    have hsub : u + 1 - (v + 1) = u - v := by omega
    rw [hsub] at h2
    have hpos : 0 < v.factorial * (u - v).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have heq : ((u + 1) * u.choose v) * (v.factorial * (u - v).factorial) =
        ((v + 1) * (u + 1).choose (v + 1)) * (v.factorial * (u - v).factorial) := by
      calc
        ((u + 1) * u.choose v) * (v.factorial * (u - v).factorial)
            = (u + 1) * (u.choose v * v.factorial * (u - v).factorial) := by ring
        _ = (u + 1) * u.factorial := by rw [h1]
        _ = (u + 1).factorial := (Nat.factorial_succ u).symm
        _ = (u + 1).choose (v + 1) * (v + 1).factorial * (u - v).factorial := h2.symm
        _ = (u + 1).choose (v + 1) * ((v + 1) * v.factorial) * (u - v).factorial := by
              rw [Nat.factorial_succ]
        _ = ((v + 1) * (u + 1).choose (v + 1)) * (v.factorial * (u - v).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have h1 := hmul_step (a - 1) (b - 1) (by omega)
  have h2 := hmul_step (a - 2) (b - 2) (by omega)
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have ha2 : a - 2 + 1 = a - 1 := by omega
  have hb2 : b - 2 + 1 = b - 1 := by omega
  rw [ha1, hb1] at h1
  rw [ha2, hb2] at h2
  have hid : a * (a - 1) * (a - 2).choose (b - 2) = b * (b - 1) * a.choose b := by
    calc
      a * (a - 1) * (a - 2).choose (b - 2)
          = a * ((a - 1) * (a - 2).choose (b - 2)) := by ring
      _ = a * ((b - 1) * (a - 1).choose (b - 1)) := by rw [h2]
      _ = (b - 1) * (a * (a - 1).choose (b - 1)) := by ring
      _ = (b - 1) * (b * a.choose b) := by rw [h1]
      _ = b * (b - 1) * a.choose b := by ring
  have hid_real : (a : ℝ) * ((a : ℝ) - 1) * ((a - 2).choose (b - 2) : ℝ) =
      (b : ℝ) * ((b : ℝ) - 1) * (a.choose b : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hid
    push_cast [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b)] at this
    exact this
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
    linarith
  have hch_pos : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hab
  have heq_ratio : ((a - 2).choose (b - 2) : ℝ) / (a.choose b : ℝ) =
      ((b : ℝ) * ((b : ℝ) - 1)) / ((a : ℝ) * ((a : ℝ) - 1)) := by
    rw [div_eq_div_iff hch_pos.ne' (mul_pos ha_pos ha1_pos).ne']
    linarith
  rw [heq_ratio, div_le_div_iff₀ (mul_pos ha_pos ha1_pos) (sq_pos_of_pos ha_pos)]
  have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
  have hdiff : (b : ℝ) ^ 2 * ((a : ℝ) * ((a : ℝ) - 1)) -
      (b : ℝ) * ((b : ℝ) - 1) * (a : ℝ) ^ 2 =
      (a : ℝ) * (b : ℝ) * ((a : ℝ) - (b : ℝ)) := by ring
  have hnn : 0 ≤ (a : ℝ) * (b : ℝ) * ((a : ℝ) - (b : ℝ)) := by
    have : 0 ≤ (a : ℝ) - (b : ℝ) := by linarith
    positivity
  linarith

private theorem choose_one_ratio_eq {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    ((a - 1).choose (b - 1) : ℝ) / (a.choose b : ℝ) = (b : ℝ) / (a : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : b - 1 ≤ a - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hab
  have hsub : a - 1 - (b - 1) = a - b := by omega
  rw [hsub] at h1
  have hpos : 0 < (b - 1).factorial * (a - b).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have hid : a * (a - 1).choose (b - 1) = b * a.choose b := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      a * (a - 1).choose (b - 1) * ((b - 1).factorial * (a - b).factorial)
          = a * ((a - 1).choose (b - 1) * (b - 1).factorial * (a - b).factorial) := by ring
      _ = a * (a - 1).factorial := by rw [h1]
      _ = a.factorial := by rw [← ha1, Nat.factorial_succ]; simp
      _ = a.choose b * b.factorial * (a - b).factorial := h2.symm
      _ = a.choose b * (b * (b - 1).factorial) * (a - b).factorial := by
            rw [← hb1, Nat.factorial_succ]; simp
      _ = b * a.choose b * ((b - 1).factorial * (a - b).factorial) := by ring
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hch_pos : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hab
  rw [div_eq_div_iff hch_pos.ne' ha_pos.ne']
  have : ((a * (a - 1).choose (b - 1) : ℕ) : ℝ) = ((b * a.choose b : ℕ) : ℝ) := by
    exact_mod_cast hid
  push_cast at this
  linarith

end Helpers

/-! ### Revision Lemma (`lem:revision`) -/

section RevisionHelpers

variable {V : Type*}

/-- Claim 1 inside the proof of `lem:revision` (`main.tex:677-681`):
if `MRR_G(J, D) ≤ r |D \ Y| / |J|` and `d ≥ ε r |D \ Y| / (√ℓ ρ²)`, then at most
`2 ε r |J| |D \ Y| / (d ℓ ρ²)` vertices in `J` have strictly more than `d` neighbors in `D`. -/
private theorem revision_highDeg_J_bound [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ r d : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hℓ : 16 ≤ ℓ) (hr_pos : 0 < r)
    {J D Y : Finset V} (hJ : J.Nonempty) (hDY_pos : 0 < ((D \ Y).card : ℝ))
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hmrr : mrr G ρ ε ℓ J D ≤ r * ((D \ Y).card : ℝ) / (J.card : ℝ))
    (hd : (ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2) ≤ d) :
    ((highDegSet G J D d).card : ℝ) ≤
      (2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2) ∧
    (highDegSet G J D d).card < J.card := by
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsqrt_ge : 4 ≤ Real.sqrt ℓ := by
    have h4 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ℓ := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 (by linarith) hJ
  have hdeg_gt : ∀ v ∈ highDegSet G J D d,
      d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ)) < (G.inducedDeg J v : ℝ) := by
    intro v hv
    rcases mem_highDegSet_iff.mp hv with ⟨hvJ, hdv⟩
    have hstep := (stepRatio_down_le_mrr G ρ ε ℓ J D hvJ).trans hmrr
    rw [stepRatio_down] at hstep
    have h1 : stepThreshold ρ ε ℓ J < (G.inducedDeg J v : ℝ) := by
      by_contra hle
      push Not at hle
      rw [max_eq_right hle] at hstep
      have hgt : r * ((D \ Y).card : ℝ) / (J.card : ℝ) <
          (G.inducedDeg D v : ℝ) / stepThreshold ρ ε ℓ J := by
        rw [div_lt_div_iff₀ hJpos hthresh_pos]
        have hstep_eq : r * ((D \ Y).card : ℝ) * stepThreshold ρ ε ℓ J =
            ((ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ) := by
          rw [stepThreshold_eq]; ring
        rw [hstep_eq]
        nlinarith
      linarith
    rw [max_eq_left h1.le] at hstep
    have hdeg_pos : 0 < (G.inducedDeg J v : ℝ) := lt_trans hthresh_pos h1
    rw [div_le_div_iff₀ hdeg_pos hJpos] at hstep
    rw [div_lt_iff₀ (mul_pos hr_pos hDY_pos)]
    nlinarith
  have hcard_le : ((highDegSet G J D d).card : ℝ) ≤
      (2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2) := by
    have hsum_le : ∑ v ∈ highDegSet G J D d, (G.inducedDeg J v : ℝ) ≤
        2 * (inducedEdgeCount G J : ℝ) := by
      have h2 : ∑ v ∈ J, (G.inducedDeg J v : ℝ) = 2 * (inducedEdgeCount G J : ℝ) := by
        exact_mod_cast (two_mul_inducedEdgeCount G J).symm
      rw [← h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
      intro u hu
      exact (mem_highDegSet_iff.mp hu).1
    have hsum_ge : ((highDegSet G J D d).card : ℝ) *
        (d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ))) ≤
        ∑ v ∈ highDegSet G J D d, (G.inducedDeg J v : ℝ) := by
      calc
        ((highDegSet G J D d).card : ℝ) * (d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ)))
            = ∑ _v ∈ highDegSet G J D d, (d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ highDegSet G J D d, (G.inducedDeg J v : ℝ) :=
              Finset.sum_le_sum fun v hv ↦ (hdeg_gt v hv).le
    have hcomb : ((highDegSet G J D d).card : ℝ) *
        (d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ))) ≤
        2 * ((ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : (0 : ℝ) ≤ r * ((D \ Y).card : ℝ) * (ℓ * ρ ^ 2))
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have hlhs : r * ((D \ Y).card : ℝ) * (ℓ * ρ ^ 2) *
        (((highDegSet G J D d).card : ℝ) * (d * (J.card : ℝ) / (r * ((D \ Y).card : ℝ)))) =
        (J.card : ℝ) * (((highDegSet G J D d).card : ℝ) * (d * ℓ * ρ ^ 2)) := by
      field_simp [hr_pos.ne', hDY_pos.ne']
    have hrhs : r * ((D \ Y).card : ℝ) * (ℓ * ρ ^ 2) *
        (2 * (ε / (ℓ * ρ ^ 2) * (J.card : ℝ) ^ 2)) =
        (J.card : ℝ) * (2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) := by
      field_simp [hℓpos.ne', hρ0.ne']
    rw [hlhs, hrhs] at hmul
    exact le_of_mul_le_mul_left hmul hJpos
  refine ⟨hcard_le, ?_⟩
  have hlt : ((highDegSet G J D d).card : ℝ) < (J.card : ℝ) := by
    have hhalf : ((highDegSet G J D d).card : ℝ) ≤ (J.card : ℝ) / 2 := by
      refine hcard_le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hd
        (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt ℓ * ρ ^ 2)
      have hlhs : 4 * Real.sqrt ℓ * ρ ^ 2 *
          (ε * r * ((D \ Y).card : ℝ) / (Real.sqrt ℓ * ρ ^ 2)) =
          4 * ε * r * ((D \ Y).card : ℝ) := by
        field_simp [hsqrt_pos.ne', hρ0.ne']
      rw [hlhs] at hmul
      have h4_le_ℓ : 4 * Real.sqrt ℓ ≤ ℓ := by nlinarith
      have hle2 : 4 * ε * r * ((D \ Y).card : ℝ) ≤ d * ℓ * ρ ^ 2 := by
        calc
          4 * ε * r * ((D \ Y).card : ℝ)
              ≤ 4 * Real.sqrt ℓ * ρ ^ 2 * d := hmul
          _ = (4 * Real.sqrt ℓ) * (d * ρ ^ 2) := by ring
          _ ≤ ℓ * (d * ρ ^ 2) := mul_le_mul_of_nonneg_right h4_le_ℓ (by positivity)
          _ = d * ℓ * ρ ^ 2 := by ring
      have hrew1 : 2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ) * 2 =
          (4 * ε * r * ((D \ Y).card : ℝ)) * (J.card : ℝ) := by ring
      have hrew2 : (J.card : ℝ) * (d * ℓ * ρ ^ 2) = (d * ℓ * ρ ^ 2) * (J.card : ℝ) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hle2 hJpos.le
    linarith
  exact_mod_cast hlt

/-- Degree-threshold step of Claim 2 inside `lem:revision`: if `|E(D \ Y)|` exceeds the Claim-2
bound, then there exists `d ∈ [ε r |D \ Y| / (√ℓ ρ²), |D \ Y|]` with many high-degree vertices
in `G[D \ Y]`. -/
private theorem revision_sdiff_deg_exists [DecidableEq V] {G : SimpleGraph V}
    {ρ ε ℓ r : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    {D Y : Finset V} (hDY_pos : 0 < ((D \ Y).card : ℝ))
    (hr : Real.sqrt ℓ / (16 * Real.logb 2 (8 * ρ / ε)) < r)
    (hgt : (16 * (Real.logb 2 (8 * ρ / ε)) ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) *
        ((D \ Y).card : ℝ) ^ 2 < (inducedEdgeCount G (D \ Y) : ℝ)) :
    let L := Real.logb 2 (8 * ρ / ε)
    ∃ d : ℝ,
      (ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2) ≤ d ∧
      d ≤ ((D \ Y).card : ℝ) ∧
      (16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2 ≤
        ((highDegSet G (D \ Y) (D \ Y) d).card : ℝ) := by
  intro L
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  set mUW : ℝ := (32 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) ^ 2
  have hmUW_pos : 0 < mUW := by positivity
  have hsum_deg : mUW ≤ ∑ u ∈ D \ Y, (G.inducedDeg (D \ Y) u : ℝ) := by
    have h2 : ∑ u ∈ D \ Y, (G.inducedDeg (D \ Y) u : ℝ) =
        2 * (inducedEdgeCount G (D \ Y) : ℝ) := by
      exact_mod_cast (two_mul_inducedEdgeCount G (D \ Y)).symm
    have hm2 : mUW = 2 * ((16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) ^ 2) := by
      simp only [mUW]; ring
    linarith
  obtain ⟨d, hd1, hd2, hhigh⟩ := degree_threshold_existence_ln G (D \ Y) (D \ Y) hmUW_pos hsum_deg
  have hr_mul : Real.sqrt ℓ < 16 * L * r := by
    have := (div_lt_iff₀ (by positivity)).mp hr
    linarith
  have hd_lb : (ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2) ≤ d := by
    refine le_trans ?_ hd1
    have hrew : mUW / (2 * ((D \ Y).card : ℝ)) =
        (16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) := by
      simp only [mUW]
      field_simp [hDY_pos.ne']
      ring
    rw [hrew]
    have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have h1 : ℓ < 16 * L * r * Real.sqrt ℓ := by nlinarith only [hr_mul, hsq, hsqrt_pos]
    rw [div_le_iff₀ (by positivity)]
    have h3 : (16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) *
        (Real.sqrt ℓ * ρ ^ 2) =
        (ε * r * ((D \ Y).card : ℝ)) * (16 * L ^ 2 * r * Real.sqrt ℓ / ℓ) := by
      field_simp [hℓpos.ne', hρ0.ne']
    rw [h3]
    have hge1 : 1 ≤ 16 * L ^ 2 * r * Real.sqrt ℓ / ℓ := by
      rw [one_le_div hℓpos]
      have hLle : L ≤ L ^ 2 := by nlinarith only [hL4]
      have hfac : 0 ≤ 16 * r * Real.sqrt ℓ := by positivity
      calc
        ℓ ≤ 16 * L * r * Real.sqrt ℓ := h1.le
        _ = L * (16 * r * Real.sqrt ℓ) := by ring
        _ ≤ L ^ 2 * (16 * r * Real.sqrt ℓ) := mul_le_mul_of_nonneg_right hLle hfac
        _ = 16 * L ^ 2 * r * Real.sqrt ℓ := by ring
    nlinarith only [hge1, mul_pos (mul_pos hε hr_pos) hDY_pos]
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lb
  have hln_le_L : Real.log (2 * ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) / mUW) ≤ L := by
    have harg_lt : 2 * ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) / mUW < 2 * (8 * ρ / ε) := by
      have hℓ_lt : ℓ < 256 * L ^ 2 * r ^ 2 := by
        have hsq_lt : Real.sqrt ℓ ^ 2 < (16 * L * r) ^ 2 := by nlinarith only [hr_mul, hsqrt_pos]
        have h1 : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
        linarith
      have hrew : 2 * ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) / mUW =
          (ℓ * ρ ^ 2) / (16 * L ^ 2 * ε * r ^ 2) := by
        simp only [mUW]
        have hℓpos : (0 : ℝ) < ℓ := by linarith
        field_simp [hDY_pos.ne', hLpos.ne', hε.ne', hr_pos.ne', hℓpos.ne', hρ0.ne']
        ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      have h1 : ℓ * ρ ^ 2 < 256 * L ^ 2 * r ^ 2 * ρ ^ 2 :=
        mul_lt_mul_of_pos_right hℓ_lt (sq_pos_of_pos hρ0)
      have h2 : 256 * L ^ 2 * r ^ 2 * ρ ^ 2 ≤ 256 * L ^ 2 * r ^ 2 * ρ := by
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ0, hρ1]
        have hfac : 0 ≤ 256 * L ^ 2 * r ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hρ2 hfac
      have h3 : 2 * (8 * ρ / ε) * (16 * L ^ 2 * ε * r ^ 2) = 256 * L ^ 2 * r ^ 2 * ρ := by
        field_simp [hε.ne']; ring
      linarith
    have hlog_lt := Real.log_le_log (by positivity) harg_lt.le
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog_lt
    have hlog_eq : Real.log (8 * ρ / ε) = L * Real.log 2 := by
      simp only [L, Real.logb]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp [hlog2_pos.ne']
    rw [hlog_eq] at hlog_lt
    have hlog2 := log_two_lt_three_fourths
    nlinarith only [hlog_lt, hlog2, hL4]
  refine ⟨d, hd_lb, hd2, le_trans ?_ hhigh⟩
  have hln_pos : 0 < Real.log (2 * ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) / mUW) := by
    have hle2 : ∑ u ∈ D \ Y, (G.inducedDeg (D \ Y) u : ℝ) ≤
        ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) := by
      calc
        ∑ u ∈ D \ Y, (G.inducedDeg (D \ Y) u : ℝ)
            ≤ ∑ _u ∈ D \ Y, ((D \ Y).card : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ by exact_mod_cast G.inducedDeg_le_card (D \ Y) u
        _ = ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have harg2 : (2 : ℝ) ≤ 2 * ((D \ Y).card : ℝ) * ((D \ Y).card : ℝ) / mUW := by
      rw [le_div_iff₀ hmUW_pos]; linarith
    exact Real.log_pos (by linarith)
  have hrew : (16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2 =
      mUW / (2 * d * L) := by
    simp only [mUW]
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    field_simp [hLpos.ne', hℓpos.ne', hρ0.ne', hd_pos.ne']
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_left hmUW_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left hln_le_L (by positivity))

/-- Claim 2 inside the proof of `lem:revision` (`main.tex:700-711`, sharpened by a factor of 4):
`|E(D \ Y)| ≤ (16 log₂²(8 ρ / ε) ε r² / (ℓ ρ²)) |D \ Y|²`. -/
private theorem revision_sdiff_edgeCount_le [DecidableEq V] {G : SimpleGraph V}
    {ρ ε ℓ r : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    {J D Y : Finset V} (hJ : J.Nonempty) (hDY_pos : 0 < ((D \ Y).card : ℝ))
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hr : Real.sqrt ℓ / (16 * Real.logb 2 (8 * ρ / ε)) < r)
    (hmrr : mrr G ρ ε ℓ J D ≤ r * ((D \ Y).card : ℝ) / (J.card : ℝ)) :
    (inducedEdgeCount G (D \ Y) : ℝ) ≤
      (16 * (Real.logb 2 (8 * ρ / ε)) ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) *
        ((D \ Y).card : ℝ) ^ 2 := by
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 (by linarith) hJ
  by_contra hgt
  push Not at hgt
  obtain ⟨d, hd_lb, hd2, hhigh_ge⟩ :=
    revision_sdiff_deg_exists hε hρ0 hρ1 hερ hℓ hDY_pos hr hgt
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lb
  -- Pick `v ∈ J \ highDegSet G J D d` maximizing `inducedDeg G D v`
  obtain ⟨hJgt_card, hJgt_lt⟩ :=
    revision_highDeg_J_bound hε hρ0 hℓ hr_pos hJ hDY_pos hJsparse hmrr hd_lb
  let Jle : Finset V := J \ highDegSet G J D d
  have hJle_ne : Jle.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image Jle (fun u ↦ G.inducedDeg D u) hJle_ne
  have hvJ : v ∈ J := (Finset.mem_sdiff.mp hv_mem).1
  have hv_le_d : (G.inducedDeg D v : ℝ) ≤ d := by
    have hnot := (Finset.mem_sdiff.mp hv_mem).2
    rw [mem_highDegSet_iff] at hnot
    push Not at hnot
    exact hnot hvJ
  have hD_sub : highDegSet G (D \ Y) (D \ Y) d ⊆ higherDegSet G D v := by
    intro u hu
    rcases mem_highDegSet_iff.mp hu with ⟨huDY, hdu⟩
    rw [mem_higherDegSet_iff]
    refine ⟨(Finset.mem_sdiff.mp huDY).1, ?_⟩
    have hmono : G.inducedDeg (D \ Y) u ≤ G.inducedDeg D u :=
      G.inducedDeg_le_of_subset Finset.sdiff_subset u
    have hdu' : d < (G.inducedDeg D u : ℝ) := lt_of_lt_of_le hdu (by exact_mod_cast hmono)
    exact_mod_cast lt_of_le_of_lt hv_le_d hdu'
  have hJ_sub : higherDegSet G D v ∩ J ⊆ highDegSet G J D d := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huH, huJ⟩
    have hgt_v : G.inducedDeg D v < G.inducedDeg D u := (mem_higherDegSet_iff.mp huH).2
    by_contra hnot
    have := hv_max u (Finset.mem_sdiff.mpr ⟨huJ, hnot⟩)
    omega
  have hnum_ge : (16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2 ≤
      ((higherDegSet G D v).card : ℝ) :=
    hhigh_ge.trans (by exact_mod_cast Finset.card_le_card hD_sub)
  have hden_le : ((higherDegSet G D v ∩ J).card : ℝ) ≤
      (2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2) :=
    (by exact_mod_cast Finset.card_le_card hJ_sub :
      ((higherDegSet G D v ∩ J).card : ℝ) ≤ ((highDegSet G J D d).card : ℝ)).trans hJgt_card
  have hstep := (stepRatio_up_le_mrr G ρ ε ℓ J D hvJ).trans hmrr
  rw [stepRatio_up] at hstep
  have hmax_pos : 0 < max ((higherDegSet G D v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) :=
    lt_of_lt_of_le hthresh_pos (le_max_right _ _)
  rw [div_le_div_iff₀ hmax_pos hJpos] at hstep
  have hstrict :
      r * ((D \ Y).card : ℝ) *
          max ((2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2))
            (stepThreshold ρ ε ℓ J) <
        ((16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2) * (J.card : ℝ) := by
    rw [mul_max_of_nonneg _ _ (by positivity)]
    apply max_lt
    · have hℓpos : (0 : ℝ) < ℓ := by linarith
      have h1 : r * ((D \ Y).card : ℝ) *
          ((2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2)) =
          (2 * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ) ^ 2) / (d * ℓ * ρ ^ 2) := by ring
      have h2 : ((16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2) * (J.card : ℝ) =
          (16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ) ^ 2) / (d * ℓ * ρ ^ 2) := by
        ring
      rw [h1, h2]
      apply div_lt_div_of_pos_right _ (by positivity)
      have hpos : 0 < ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ) ^ 2 := by positivity
      nlinarith only [hL4, hpos]
    · have hℓpos : (0 : ℝ) < ℓ := by linarith
      have hr_mul : Real.sqrt ℓ < 16 * L * r := by
        have := (div_lt_iff₀ (by positivity)).mp hr
        linarith
      have h1 : r * ((D \ Y).card : ℝ) * stepThreshold ρ ε ℓ J =
          (ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ) * Real.sqrt ℓ) / (ℓ * ρ ^ 2) := by
        rw [stepThreshold_eq]
        field_simp [hsqrt_pos.ne', hℓpos.ne', hρ0.ne']
        ring_nf
        rw [Real.sq_sqrt (by linarith)]
      have h2 : (ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ) * Real.sqrt ℓ) / (ℓ * ρ ^ 2) <
          (16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (ℓ * ρ ^ 2) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        have hpos : 0 < ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ) :=
          mul_pos (mul_pos (mul_pos hε hr_pos) hJpos) hDY_pos
        have hmul := mul_lt_mul_of_pos_left hr_mul hpos
        linarith [show ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ) * (16 * L * r) =
          16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ) by ring]
      have h3 : (16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (ℓ * ρ ^ 2) ≤
          ((16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2) * (J.card : ℝ) := by
        have hrhs : ((16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2) *
            (J.card : ℝ) =
            ((16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (ℓ * ρ ^ 2)) *
              (((D \ Y).card : ℝ) / d) := by
          field_simp [hℓpos.ne', hρ0.ne', hd_pos.ne']
        rw [hrhs]
        have hge1 : 1 ≤ ((D \ Y).card : ℝ) / d := (one_le_div hd_pos).mpr hd2
        nlinarith only [hge1, show (0 : ℝ) <
          (16 * L * ε * r ^ 2 * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (ℓ * ρ ^ 2) by positivity]
      linarith
  have hmax_le := max_le_max_right (stepThreshold ρ ε ℓ J) hden_le
  have hlhs_le : r * ((D \ Y).card : ℝ) *
      max ((higherDegSet G D v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) ≤
      r * ((D \ Y).card : ℝ) *
      max ((2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (d * ℓ * ρ ^ 2))
        (stepThreshold ρ ε ℓ J) :=
    mul_le_mul_of_nonneg_left hmax_le (by positivity)
  have hrhs_ge : ((16 * L * ε * r ^ 2 / (ℓ * ρ ^ 2 * d)) * ((D \ Y).card : ℝ) ^ 2) * (J.card : ℝ) ≤
      ((higherDegSet G D v).card : ℝ) * (J.card : ℝ) :=
    mul_le_mul_of_nonneg_right hnum_ge hJpos.le
  linarith

end RevisionHelpers

section Revision

variable {V : Type*} [Fintype V]

/-- Claim 3 inside `lem:revision`: averaging over `m`-subsets `R ⊆ D \ Y` lower-bounds
`|E(Y, D \ Y)|`. -/
private theorem revision_interedges_gt [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ ε ℓ r : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J C D Y : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hYC : Y ⊆ C)
    (hCedge : (inducedEdgeCount G C : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4)
    (hr : Real.sqrt ℓ / (16 * Real.logb 2 (8 * ρ / ε)) < r)
    (hmrr_Y : mrr G ρ ε ℓ J D ≤ r * ((D \ Y).card : ℝ) / (J.card : ℝ))
    (hm_ge1 : 1 ≤ ⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card)
    (hm_le_DY : ⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card ≤ (D \ Y).card)
    (hm_lt_2η : ((⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card : ℕ) : ℝ) <
      2 * ((Real.sqrt ℓ / (16 * r * Real.logb 2 (8 * ρ / ε))) * (ρ * (Fintype.card V : ℝ)))) :
    let L := Real.logb 2 (8 * ρ / ε)
    (4 * L * ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * (Fintype.card V : ℝ)) * ((D \ Y).card : ℝ) <
      (#(G.interedges Y (D \ Y)) : ℝ) := by
  intro L
  set n : ℝ := (Fintype.card V : ℝ)
  set η : ℝ := Real.sqrt ℓ / (16 * r * L)
  set k : ℕ := ⌊ρ * n⌋₊
  set m : ℕ := k - Y.card
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
  have hDY_pos : 0 < ((D \ Y).card : ℝ) := by exact_mod_cast (by omega : 0 < (D \ Y).card)
  have hE_DY := revision_sdiff_edgeCount_le hε hρ0 hρ1 hερ hℓ hJ hDY_pos hJsparse hr hmrr_Y
  have hchoose_pos : (0 : ℝ) < ((D \ Y).card.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm_le_DY
  have hsum_ge : ((D \ Y).card.choose m : ℝ) * (ε * n ^ 2) ≤
      ∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G (Y ∪ R) : ℝ) := by
    calc
      ((D \ Y).card.choose m : ℝ) * (ε * n ^ 2)
          = ∑ _R ∈ (D \ Y).powersetCard m, (ε * n ^ 2) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G (Y ∪ R) : ℝ) := by
            refine Finset.sum_le_sum fun R hR ↦ ?_
            rcases Finset.mem_powersetCard.mp hR with ⟨hRDY, hRm⟩
            have hdisj : Disjoint Y R :=
              Disjoint.mono_right hRDY Finset.disjoint_sdiff
            have hcard : (Y ∪ R).card = k := by
              rw [Finset.card_union_of_disjoint hdisj, hRm]; omega
            exact (isEpsFar_hasRhoIndepSet_iff G ρ ε).mp hfar (Y ∪ R) hcard
  have hsum_decomp :
      ∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G (Y ∪ R) : ℝ) =
        ((D \ Y).card.choose m : ℝ) * (inducedEdgeCount G Y : ℝ) +
          (∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G R : ℝ)) +
          (∑ R ∈ (D \ Y).powersetCard m, (#(G.interedges Y R) : ℝ)) := by
    have hterm : ∀ R ∈ (D \ Y).powersetCard m,
        (inducedEdgeCount G (Y ∪ R) : ℝ) =
          (inducedEdgeCount G Y : ℝ) + (inducedEdgeCount G R : ℝ) +
            (#(G.interedges Y R) : ℝ) := by
      intro R hR
      have hdisj : Disjoint Y R :=
        Disjoint.mono_right (Finset.mem_powersetCard.mp hR).1 Finset.disjoint_sdiff
      exact_mod_cast inducedEdgeCount_union_of_disjoint G hdisj
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hEY_le : (inducedEdgeCount G Y : ℝ) ≤ ε * n ^ 2 / 4 :=
    (by exact_mod_cast inducedEdgeCount_mono G hYC :
      (inducedEdgeCount G Y : ℝ) ≤ (inducedEdgeCount G C : ℝ)).trans hCedge
  have havgR_le : (∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G R : ℝ)) /
      ((D \ Y).card.choose m : ℝ) ≤ ε * n ^ 2 / 4 := by
    by_cases hm2 : 2 ≤ m
    · have hsumR : ∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G R : ℝ) =
          (((D \ Y).card - 2).choose (m - 2) : ℝ) * (inducedEdgeCount G (D \ Y) : ℝ) := by
        exact_mod_cast sum_inducedEdgeCount_powersetCard G (D \ Y) hm2
      rw [hsumR, mul_div_right_comm]
      have hrat := choose_ratio_le_sq_div hm_le_DY hm2
      have h1 : (((D \ Y).card - 2).choose (m - 2) : ℝ) / ((D \ Y).card.choose m : ℝ) *
          (inducedEdgeCount G (D \ Y) : ℝ) ≤
          ((m : ℝ) ^ 2 / ((D \ Y).card : ℝ) ^ 2) *
            ((16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) ^ 2) :=
        mul_le_mul hrat hE_DY (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      have h2 : ((m : ℝ) ^ 2 / ((D \ Y).card : ℝ) ^ 2) *
          ((16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) ^ 2) =
          (16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * (m : ℝ) ^ 2 := by
        field_simp [hDY_pos.ne']
      rw [h2]
      have hmsq : (m : ℝ) ^ 2 ≤ (2 * (η * (ρ * n))) ^ 2 := by
        nlinarith only [hm_lt_2η, Nat.cast_nonneg (α := ℝ) m]
      have h3 : (16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2)) * (2 * (η * (ρ * n))) ^ 2 =
          ε * n ^ 2 / 4 := by
        simp only [η]
        have hℓpos : (0 : ℝ) < ℓ := by linarith
        field_simp [hℓpos.ne', hρ0.ne', hr_pos.ne', hLpos.ne']
        ring_nf
        rw [Real.sq_sqrt (by linarith)]
      nlinarith only [hmsq, h3, show 0 ≤ 16 * L ^ 2 * ε * r ^ 2 / (ℓ * ρ ^ 2) by positivity]
    · have hm1 : m = 1 := by omega
      have hsum0 : ∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G R : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun R hR ↦ ?_
        have hle := inducedEdgeCount_le_choose_two G R
        rw [(Finset.mem_powersetCard.mp hR).2, hm1] at hle
        simp only [Nat.choose_eq_zero_of_lt (by omega : 1 < 2), Nat.le_zero] at hle
        simp [hle]
      rw [hsum0, zero_div]
      positivity
  have havgInter_eq :
      (∑ R ∈ (D \ Y).powersetCard m, (#(G.interedges Y R) : ℝ)) /
          ((D \ Y).card.choose m : ℝ) =
        ((m : ℝ) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) := by
    have hnat := sum_card_interedges_powersetCard G Y (D \ Y) hm_ge1
    have hcast : ∑ R ∈ (D \ Y).powersetCard m, (#(G.interedges Y R) : ℝ) =
        (((D \ Y).card - 1).choose (m - 1) : ℝ) * (#(G.interedges Y (D \ Y)) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast, mul_div_right_comm, choose_one_ratio_eq hm_le_DY hm_ge1]
  have hdiv_ge : ε * n ^ 2 ≤
      (inducedEdgeCount G Y : ℝ) +
        (∑ R ∈ (D \ Y).powersetCard m, (inducedEdgeCount G R : ℝ)) /
          ((D \ Y).card.choose m : ℝ) +
        ((m : ℝ) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) := by
    rw [← havgInter_eq]
    have h := div_le_div_of_nonneg_right (hsum_decomp ▸ hsum_ge) hchoose_pos.le
    rw [mul_div_cancel_left₀ _ hchoose_pos.ne', add_div, add_div,
      mul_div_cancel_left₀ _ hchoose_pos.ne'] at h
    exact h
  have hhalf : ε * n ^ 2 / 2 ≤
      ((m : ℝ) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) := by linarith
  have hinter_pos : 0 < (#(G.interedges Y (D \ Y)) : ℝ) := by
    by_contra h0
    have : (#(G.interedges Y (D \ Y)) : ℝ) ≤ 0 := le_of_not_gt h0
    have hmul0 : ((m : ℝ) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    have : 0 < ε * n ^ 2 / 2 := by positivity
    linarith
  have hlt_mul : ((m : ℝ) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) <
      (2 * (η * (ρ * n)) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hm_lt_2η hDY_pos) hinter_pos
  have h1 : ε * n ^ 2 / 2 <
      (2 * (η * (ρ * n)) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) :=
    lt_of_le_of_lt hhalf hlt_mul
  have hrew : (4 * L * ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * n) * ((D \ Y).card : ℝ) =
      (ε * n ^ 2 / 2) * ((D \ Y).card : ℝ) / (2 * (η * (ρ * n))) := by
    simp only [η]
    field_simp [hsqrt_pos.ne', hρ0.ne', hr_pos.ne', hLpos.ne', hn_pos.ne']
    ring
  rw [hrew, div_lt_iff₀ (by positivity)]
  have h1' := mul_lt_mul_of_pos_right h1 hDY_pos
  have hrhs : (2 * (η * (ρ * n)) / ((D \ Y).card : ℝ)) * (#(G.interedges Y (D \ Y)) : ℝ) *
      ((D \ Y).card : ℝ) = (#(G.interedges Y (D \ Y)) : ℝ) * (2 * (η * (ρ * n))) := by
    field_simp [hDY_pos.ne']
  linarith

/-- Claim 4 inside `lem:revision`: for each `y`-subset `Y ⊆ C`, there exists `vY ∈ J` whose
`↑`-operation removes many vertices from `Y` relative to `max(|D_{↑vY} ∩ J|, stepThreshold)`. -/
private theorem revision_per_Y [DecidableEq V] {G : SimpleGraph V}
    {ρ ε ℓ r : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J C D Y : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hCD : C ⊆ D) (hYC : Y ⊆ C)
    (hCedge : (inducedEdgeCount G C : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4)
    (hr : Real.sqrt ℓ / (16 * Real.logb 2 (8 * ρ / ε)) < r)
    (hY_le_ρn : (Y.card : ℝ) ≤ ρ * (Fintype.card V : ℝ))
    (hmrr_Y : mrr G ρ ε ℓ J D ≤ r * ((D \ Y).card : ℝ) / (J.card : ℝ))
    (hm_ge1 : 1 ≤ ⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card)
    (hm_le_DY : ⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card ≤ (D \ Y).card)
    (hm_lt_2η : ((⌊ρ * (Fintype.card V : ℝ)⌋₊ - Y.card : ℕ) : ℝ) <
      2 * ((Real.sqrt ℓ / (16 * r * Real.logb 2 (8 * ρ / ε))) * (ρ * (Fintype.card V : ℝ)))) :
    let L := Real.logb 2 (8 * ρ / ε)
    ∃ vY ∈ J,
      (Real.sqrt ℓ * (ρ * (Fintype.card V : ℝ))) / (16 * L * (J.card : ℝ)) *
          max ((higherDegSet G D vY ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) ≤
        ((Y ∩ higherDegSet G D vY).card : ℝ) := by
  classical
  intro L
  set n : ℝ := (Fintype.card V : ℝ)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
  have hYD : Y ⊆ D := hYC.trans hCD
  have hDY_pos : 0 < ((D \ Y).card : ℝ) := by exact_mod_cast (by omega : 0 < (D \ Y).card)
  have hinter_gt := revision_interedges_gt hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse hYC hCedge hr
    hmrr_Y hm_ge1 hm_le_DY hm_lt_2η
  set mY : ℝ := (4 * L * ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * n) * ((D \ Y).card : ℝ)
  have hmY_pos : 0 < mY := by positivity
  have hsum_Y : mY ≤ ∑ u ∈ Y, (G.inducedDeg (D \ Y) u : ℝ) := by
    have hrew : ∑ u ∈ Y, (G.inducedDeg (D \ Y) u : ℝ) = (#(G.interedges Y (D \ Y)) : ℝ) := by
      exact_mod_cast (card_interedges_eq_sum_inducedDeg G Y (D \ Y)).symm
    rw [hrew]; exact hinter_gt.le
  obtain ⟨dY, hdY1, hdY2, hhighY⟩ := degree_threshold_existence G Y (D \ Y) hmY_pos hsum_Y
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by
    by_contra h0
    have hYe : Y = ∅ := Finset.card_eq_zero.mp (by
      exact_mod_cast le_antisymm (le_of_not_gt h0) (Nat.cast_nonneg _))
    rw [hYe, Finset.sum_empty] at hsum_Y
    linarith
  have hdY_lb : (ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2) ≤ dY := by
    refine le_trans ?_ hdY1
    rw [le_div_iff₀ (by positivity)]
    have hlhs : (ε * r * ((D \ Y).card : ℝ)) / (Real.sqrt ℓ * ρ ^ 2) * (2 * (Y.card : ℝ)) =
        (2 * ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (Y.card : ℝ) * ((D \ Y).card : ℝ) := by ring
    rw [hlhs]
    have h1 : 2 * (Y.card : ℝ) ≤ 4 * L * (ρ * n) := by
      nlinarith only [hY_le_ρn, hL4, mul_pos hρ0 hn_pos]
    have h2 : (2 * ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (Y.card : ℝ) * ((D \ Y).card : ℝ) =
        (ε * r / (Real.sqrt ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) * (2 * (Y.card : ℝ)) := by ring
    have h3 : mY = (ε * r / (Real.sqrt ℓ * ρ ^ 2)) * ((D \ Y).card : ℝ) *
        (4 * L * (ρ * n)) := by simp only [mY]; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdY_pos : 0 < dY := lt_of_lt_of_le (by positivity) hdY_lb
  have hlogY_le : Real.logb 2 (2 * (Y.card : ℝ) * ((D \ Y).card : ℝ) / mY) ≤ L := by
    have harg_le : 2 * (Y.card : ℝ) * ((D \ Y).card : ℝ) / mY ≤ 8 * ρ / ε := by
      have hr_mul : Real.sqrt ℓ < 16 * L * r := by
        have := (div_lt_iff₀ (by positivity)).mp hr
        linarith
      have hrew : 2 * (Y.card : ℝ) * ((D \ Y).card : ℝ) / mY =
          (2 * (Y.card : ℝ) * Real.sqrt ℓ * ρ ^ 2) / (4 * L * ε * r * (ρ * n)) := by
        simp only [mY]
        field_simp [hDY_pos.ne', hsqrt_pos.ne', hρ0.ne', hLpos.ne', hε.ne', hr_pos.ne', hn_pos.ne']
      rw [hrew, div_le_div_iff₀ (by positivity) hε]
      have h1 : 2 * (Y.card : ℝ) * Real.sqrt ℓ ≤ 2 * (ρ * n) * (16 * L * r) :=
        mul_le_mul (by linarith) hr_mul.le hsqrt_pos.le (by positivity)
      have h2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ0, hρ1]
      have h3 : 2 * (Y.card : ℝ) * Real.sqrt ℓ * ρ ^ 2 * ε ≤
          2 * (ρ * n) * (16 * L * r) * ρ * ε := by
        have ha := mul_le_mul h1 h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right ha hε.le
      linarith
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
  have hhighY_ge : (ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ) ≤
      ((highDegSet G Y (D \ Y) dY).card : ℝ) := by
    refine le_trans ?_ hhighY
    have hlogY_pos : 0 < Real.logb 2 (2 * (Y.card : ℝ) * ((D \ Y).card : ℝ) / mY) := by
      have hle2 : ∑ u ∈ Y, (G.inducedDeg (D \ Y) u : ℝ) ≤ (Y.card : ℝ) * ((D \ Y).card : ℝ) := by
        calc
          ∑ u ∈ Y, (G.inducedDeg (D \ Y) u : ℝ)
              ≤ ∑ _u ∈ Y, ((D \ Y).card : ℝ) :=
                Finset.sum_le_sum fun u _ ↦ by exact_mod_cast G.inducedDeg_le_card (D \ Y) u
          _ = (Y.card : ℝ) * ((D \ Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have harg2 : (2 : ℝ) ≤ 2 * (Y.card : ℝ) * ((D \ Y).card : ℝ) / mY := by
        rw [le_div_iff₀ hmY_pos]; linarith
      exact Real.logb_pos (by norm_num) (by linarith)
    have hrew : (ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ) =
        mY / (4 * dY * L) := by
      simp only [mY]
      field_simp [hsqrt_pos.ne', hρ0.ne', hdY_pos.ne', hLpos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left hmY_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hlogY_le (by positivity))
  obtain ⟨hJgt_card, hJgt_lt⟩ :=
    revision_highDeg_J_bound hε hρ0 hℓ hr_pos hJ hDY_pos hJsparse hmrr_Y hdY_lb
  let Jle : Finset V := J \ highDegSet G J D dY
  have hJle_ne : Jle.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨vY, hvY_mem, hvY_max⟩ := Finset.exists_max_image Jle (fun u ↦ G.inducedDeg D u) hJle_ne
  have hvYJ : vY ∈ J := (Finset.mem_sdiff.mp hvY_mem).1
  have hvY_le : (G.inducedDeg D vY : ℝ) ≤ dY := by
    have hnot := (Finset.mem_sdiff.mp hvY_mem).2
    rw [mem_highDegSet_iff] at hnot
    push Not at hnot
    exact hnot hvYJ
  have hY_sub : highDegSet G Y (D \ Y) dY ⊆ Y ∩ higherDegSet G D vY := by
    intro u hu
    rcases mem_highDegSet_iff.mp hu with ⟨huY, hdu⟩
    refine Finset.mem_inter.mpr ⟨huY, mem_higherDegSet_iff.mpr ⟨hYD huY, ?_⟩⟩
    have hmono : G.inducedDeg (D \ Y) u ≤ G.inducedDeg D u :=
      G.inducedDeg_le_of_subset Finset.sdiff_subset u
    have hdu' : dY < (G.inducedDeg D u : ℝ) := lt_of_lt_of_le hdu (by exact_mod_cast hmono)
    exact_mod_cast lt_of_le_of_lt hvY_le hdu'
  have hJ_sub : higherDegSet G D vY ∩ J ⊆ highDegSet G J D dY := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huH, huJ⟩
    have hgt_v : G.inducedDeg D vY < G.inducedDeg D u := (mem_higherDegSet_iff.mp huH).2
    by_contra hnot
    have := hvY_max u (Finset.mem_sdiff.mpr ⟨huJ, hnot⟩)
    omega
  have hnum_ge : (ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ) ≤
      ((Y ∩ higherDegSet G D vY).card : ℝ) :=
    hhighY_ge.trans (by exact_mod_cast Finset.card_le_card hY_sub)
  have hden_le : ((higherDegSet G D vY ∩ J).card : ℝ) ≤
      (2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (dY * ℓ * ρ ^ 2) :=
    (by exact_mod_cast Finset.card_le_card hJ_sub :
      ((higherDegSet G D vY ∩ J).card : ℝ) ≤ ((highDegSet G J D dY).card : ℝ)).trans hJgt_card
  refine ⟨vY, hvYJ, le_trans ?_ hnum_ge⟩
  have hcoeff_nn : 0 ≤ (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) := by positivity
  have hmax_le := max_le_max_right (stepThreshold ρ ε ℓ J) hden_le
  refine (mul_le_mul_of_nonneg_left hmax_le hcoeff_nn).trans ?_
  rw [mul_max_of_nonneg _ _ hcoeff_nn]
  apply max_le
  · have hℓpos : (0 : ℝ) < ℓ := by linarith
    have h1 : (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) *
        ((2 * ε * r * (J.card : ℝ) * ((D \ Y).card : ℝ)) / (dY * ℓ * ρ ^ 2)) =
        ((ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ)) * (1 / (8 * L)) := by
      field_simp [hLpos.ne', hJpos.ne', hdY_pos.ne', hℓpos.ne', hρ0.ne', hsqrt_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (by linarith)]
    rw [h1]
    have hle1 : 1 / (8 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith only [hle1,
      show 0 ≤ (ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ) by positivity]
  · have h1 : (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) * stepThreshold ρ ε ℓ J =
        (ε / (16 * L * ρ ^ 2)) * (ρ * n) := by
      rw [stepThreshold_eq]
      field_simp [hsqrt_pos.ne', hLpos.ne', hJpos.ne', hρ0.ne']
    rw [h1]
    have h2 : (ε / (16 * L * ρ ^ 2)) * (ρ * n) ≤
        (ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * n) := by
      have hr_mul : Real.sqrt ℓ ≤ 16 * L * r := by
        have := (div_lt_iff₀ (by positivity)).mp hr
        linarith
      have : ε / (16 * L * ρ ^ 2) ≤ ε * r / (Real.sqrt ℓ * ρ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ ε * ρ ^ 2 := by positivity
        calc
          ε * (Real.sqrt ℓ * ρ ^ 2) = (ε * ρ ^ 2) * Real.sqrt ℓ := by ring
          _ ≤ (ε * ρ ^ 2) * (16 * L * r) := mul_le_mul_of_nonneg_left hr_mul hfac
          _ = ε * r * (16 * L * ρ ^ 2) := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine h2.trans ?_
    have h3 : (ε * r / (Real.sqrt ℓ * ρ ^ 2 * dY)) * (ρ * n) * ((D \ Y).card : ℝ) =
        ((ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * n)) * (((D \ Y).card : ℝ) / dY) := by ring
    rw [h3]
    have hge1 : 1 ≤ ((D \ Y).card : ℝ) / dY := (one_le_div hdY_pos).mpr hdY2
    nlinarith only [hge1, show 0 ≤ (ε * r / (Real.sqrt ℓ * ρ ^ 2)) * (ρ * n) by positivity]

/-- **Lemma `lem:revision` (Revision Lemma, `main.tex:664-674`)**:
Under the hypotheses of `lem:revision`, there exist `v ∈ J` and `γ ≥ √ℓ / (16 r log₂(8 ρ / ε))`
such that `|C \ D_{↑v}| ≤ (1 - γ) ρ n` and `|D_{↑v} ∩ J| ≤ (16 γ log₂²(8 ρ / ε) / √ℓ) |J|`. -/
theorem revision_lemma [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ r : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J C D : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hCD : C ⊆ D)
    (hCedge : (inducedEdgeCount G C : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4)
    (hDcard : ρ * (Fintype.card V : ℝ) ≤ (D.card : ℝ))
    (hr : Real.sqrt ℓ / (16 * Real.logb 2 (8 * ρ / ε)) < r)
    (hCcard : (1 - Real.sqrt ℓ / (16 * r * Real.logb 2 (8 * ρ / ε))) *
        (ρ * (Fintype.card V : ℝ)) ≤ (C.card : ℝ))
    (hmrr : mrr G ρ ε ℓ J D ≤
      (r * ((D.card : ℝ) -
        (1 - Real.sqrt ℓ / (16 * r * Real.logb 2 (8 * ρ / ε))) *
          (ρ * (Fintype.card V : ℝ)))) / (J.card : ℝ)) :
    ∃ v ∈ J, ∃ γ : ℝ,
      Real.sqrt ℓ / (16 * r * Real.logb 2 (8 * ρ / ε)) ≤ γ ∧
      ((C \ higherDegSet G D v).card : ℝ) ≤ (1 - γ) * (ρ * (Fintype.card V : ℝ)) ∧
      ((higherDegSet G D v ∩ J).card : ℝ) ≤
        (16 * γ * (Real.logb 2 (8 * ρ / ε)) ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  set η : ℝ := Real.sqrt ℓ / (16 * r * L)
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    simp only [η]
    rw [div_lt_one (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hr
    linarith
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hn_pos_nat : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hn_pos_nat
  have hthresh_pos : 0 < stepThreshold ρ ε ℓ J := stepThreshold_pos hε hρ0 (by linarith) hJ
  -- Set `k = ⌊ρ n⌋`, `y = ⌊(1 - η) ρ n⌋`, `m = k - y`
  set k : ℕ := ⌊ρ * n⌋₊
  have hk2 : 2 ≤ k := two_le_floor_rho_mul_card_of_isEpsFar hfar hε hρ1 hn_pos_nat
  have hk_le_rho : (k : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hC_lt_k : C.card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨U, hUC, hUk⟩ := Finset.exists_subset_card_eq hge
    have hfar_U := (isEpsFar_hasRhoIndepSet_iff G ρ ε).mp hfar U hUk
    have hmono : (inducedEdgeCount G U : ℝ) ≤ (inducedEdgeCount G C : ℝ) := by
      exact_mod_cast inducedEdgeCount_mono G hUC
    have : 0 < ε * n ^ 2 := by positivity
    linarith
  have hC_le_rho : (C.card : ℝ) ≤ ρ * n := by
    have : (C.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hC_lt_k.le
    linarith
  have hη_ρn_ge1 : 1 ≤ η * (ρ * n) := by
    have hC1 : (C.card : ℝ) ≤ (k : ℝ) - 1 := by
      have : C.card + 1 ≤ k := hC_lt_k
      have : (C.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    linarith
  set y : ℕ := ⌊(1 - η) * (ρ * n)⌋₊
  have hy_le_C : y ≤ C.card := Nat.floor_le_of_le hCcard
  have hy_le_real : (y : ℝ) ≤ (1 - η) * (ρ * n) := Nat.floor_le (by
    have : 0 ≤ 1 - η := by linarith
    positivity)
  have hy_gt : (1 - η) * (ρ * n) - 1 < (y : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - η) * (ρ * n))
    linarith
  set m : ℕ := k - y
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt_2η : (m : ℝ) < 2 * (η * (ρ * n)) := by
    have hcast : (m : ℝ) = (k : ℝ) - (y : ℝ) := Nat.cast_sub (by omega)
    linarith
  -- Apply `revision_per_Y` for every `Y ∈ C.powersetCard y`
  have hperY : ∀ Y ∈ C.powersetCard y,
      ∃ vY ∈ J,
        (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) *
            max ((higherDegSet G D vY ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) ≤
          ((Y ∩ higherDegSet G D vY).card : ℝ) := by
    intro Y hY
    rcases Finset.mem_powersetCard.mp hY with ⟨hYC, hYcard⟩
    have hYD : Y ⊆ D := hYC.trans hCD
    have hDY_card : (D \ Y).card = D.card - y := by
      rw [Finset.card_sdiff_of_subset hYD, hYcard]
    have hD_ge_k : k ≤ D.card := by exact_mod_cast hk_le_rho.trans hDcard
    have hDY_ge : (D.card : ℝ) - (1 - η) * (ρ * n) ≤ ((D \ Y).card : ℝ) := by
      rw [hDY_card, Nat.cast_sub (by omega)]
      linarith
    have hmrr_Y : mrr G ρ ε ℓ J D ≤ r * ((D \ Y).card : ℝ) / (J.card : ℝ) := by
      refine hmrr.trans ?_
      apply div_le_div_of_nonneg_right _ hJpos.le
      exact mul_le_mul_of_nonneg_left hDY_ge hr_pos.le
    have hY_le_ρn : (Y.card : ℝ) ≤ ρ * n := by
      rw [hYcard]
      have : 0 ≤ η * (ρ * n) := by positivity
      linarith
    exact revision_per_Y hε hρ0 hρ1 hερ hℓ hfar hJ hJsparse hCD hYC hCedge hr hY_le_ρn hmrr_Y
      (by rw [hYcard]; exact hm_ge1)
      (by rw [hYcard, hDY_card]; exact Nat.sub_le_sub_right hD_ge_k y)
      (by rw [hYcard]; exact hm_lt_2η)
  -- Pick `v` minimizing `inducedDeg G D (v_Y)` across all `Y ∈ C.powersetCard y`
  have hpow_ne : (C.powersetCard y).Nonempty := by
    obtain ⟨Y₀, hY₀C, hY₀card⟩ := Finset.exists_subset_card_eq hy_le_C
    exact ⟨Y₀, Finset.mem_powersetCard.mpr ⟨hY₀C, hY₀card⟩⟩
  let vOf : ∀ Y ∈ C.powersetCard y, V := fun Y hY ↦ Classical.choose (hperY Y hY)
  have hvOf_mem : ∀ Y (hY : Y ∈ C.powersetCard y), vOf Y hY ∈ J :=
    fun Y hY ↦ (Classical.choose_spec (hperY Y hY)).1
  have hvOf_bound : ∀ Y (hY : Y ∈ C.powersetCard y),
      (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) *
          max ((higherDegSet G D (vOf Y hY) ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) ≤
        ((Y ∩ higherDegSet G D (vOf Y hY)).card : ℝ) :=
    fun Y hY ↦ (Classical.choose_spec (hperY Y hY)).2
  let degOf : Finset V → ℕ := fun Y ↦
    if hY : Y ∈ C.powersetCard y then G.inducedDeg D (vOf Y hY) else 0
  obtain ⟨Ystar, hYstar, hYstar_min⟩ := Finset.exists_min_image (C.powersetCard y) degOf hpow_ne
  let v : V := vOf Ystar hYstar
  have hvJ : v ∈ J := hvOf_mem Ystar hYstar
  have hv_le_all : ∀ Y (hY : Y ∈ C.powersetCard y),
      G.inducedDeg D v ≤ G.inducedDeg D (vOf Y hY) := by
    intro Y hY
    have hmin := hYstar_min Y hY
    simp only [degOf, hYstar, hY, ↓reduceDIte] at hmin
    exact hmin
  refine ⟨v, hvJ, ?_⟩
  -- Split on whether `|D_{↑v} ∩ J| ≥ (L / r) |J|`
  by_cases hbig : (L / r) * (J.card : ℝ) ≤ ((higherDegSet G D v ∩ J).card : ℝ)
  · set γ : ℝ := (Real.sqrt ℓ / (16 * L)) * (((higherDegSet G D v ∩ J).card : ℝ) / (J.card : ℝ))
    have hγ_ge : η ≤ γ := by
      simp only [η, γ]
      have h1 : L / r ≤ ((higherDegSet G D v ∩ J).card : ℝ) / (J.card : ℝ) :=
        (le_div_iff₀ hJpos).mpr hbig
      have h2 : Real.sqrt ℓ / (16 * r * L) ≤ (Real.sqrt ℓ / (16 * L)) * (L / r) := by
        have hrew : (Real.sqrt ℓ / (16 * L)) * (L / r) = Real.sqrt ℓ / (16 * r) := by
          field_simp [hLpos.ne', hr_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left hsqrt_pos.le (by positivity) (by nlinarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hrem_ge : γ * (ρ * n) ≤ ((C ∩ higherDegSet G D v).card : ℝ) := by
      have hYsub : Ystar ∩ higherDegSet G D v ⊆ C ∩ higherDegSet G D v :=
        Finset.inter_subset_inter_right (Finset.mem_powersetCard.mp hYstar).1
      have hcard_le : ((Ystar ∩ higherDegSet G D v).card : ℝ) ≤
          ((C ∩ higherDegSet G D v).card : ℝ) := by exact_mod_cast Finset.card_le_card hYsub
      have hbd := hvOf_bound Ystar hYstar
      have hmax : ((higherDegSet G D v ∩ J).card : ℝ) ≤
          max ((higherDegSet G D v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) := le_max_left _ _
      have hlhs : γ * (ρ * n) =
          (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) *
            ((higherDegSet G D v ∩ J).card : ℝ) := by
        simp only [γ]; ring
      rw [hlhs]
      exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans (hbd.trans hcard_le)
    have hCrem : ((C \ higherDegSet G D v).card : ℝ) ≤ (1 - γ) * (ρ * n) := by
      have hadd := Finset.card_sdiff_add_card_inter C (higherDegSet G D v)
      have hcast : ((C \ higherDegSet G D v).card : ℝ) + ((C ∩ higherDegSet G D v).card : ℝ) =
          (C.card : ℝ) := by exact_mod_cast hadd
      linarith
    have hJbound : ((higherDegSet G D v ∩ J).card : ℝ) ≤
        (16 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) := by
      have heq : (16 * γ * L / Real.sqrt ℓ) * (J.card : ℝ) =
          ((higherDegSet G D v ∩ J).card : ℝ) := by
        simp only [γ]
        field_simp [hLpos.ne', hsqrt_pos.ne', hJpos.ne']
      rw [← heq]
      have hγ_nn : 0 ≤ γ := le_trans hη_pos.le hγ_ge
      have hLL : L ≤ L ^ 2 := by nlinarith only [hL4]
      have h1 : 16 * γ * L ≤ 16 * γ * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by positivity)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hsqrt_pos.le) hJpos.le
    exact ⟨γ, hγ_ge, hCrem, hJbound⟩
  · -- Branch 2: `|D_{↑v} ∩ J| < (L / r) |J|`; take `γ = η`
    push Not at hbig
    refine ⟨η, le_rfl, ?_, ?_⟩
    · have hCrem_lt : (C \ higherDegSet G D v).card < y := by
        by_contra hge
        push Not at hge
        obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hge
        have hYC : Y ⊆ C := hYsub.trans Finset.sdiff_subset
        have hYmem : Y ∈ C.powersetCard y := Finset.mem_powersetCard.mpr ⟨hYC, hYcard⟩
        have hsubH : higherDegSet G D (vOf Y hYmem) ⊆ higherDegSet G D v :=
          higherDegSet_subset_of_inducedDeg_le (hv_le_all Y hYmem)
        have hpos_card : 0 < ((Y ∩ higherDegSet G D (vOf Y hYmem)).card : ℝ) := by
          have hbd := hvOf_bound Y hYmem
          have hpos : 0 < (Real.sqrt ℓ * (ρ * n)) / (16 * L * (J.card : ℝ)) *
              stepThreshold ρ ε ℓ J := by positivity
          have hmax : stepThreshold ρ ε ℓ J ≤
              max ((higherDegSet G D (vOf Y hYmem) ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) :=
            le_max_right _ _
          exact lt_of_lt_of_le hpos ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans hbd)
        have hne : (Y ∩ higherDegSet G D (vOf Y hYmem)).Nonempty :=
          Finset.card_pos.mp (by exact_mod_cast hpos_card)
        rcases hne with ⟨u, hu⟩
        rcases Finset.mem_inter.mp hu with ⟨huY, huH⟩
        exact (Finset.mem_sdiff.mp (hYsub huY)).2 (hsubH huH)
      have hle : ((C \ higherDegSet G D v).card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hCrem_lt.le
      exact hle.trans hy_le_real
    · have heq : (16 * η * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) = (L / r) * (J.card : ℝ) := by
        simp only [η]
        field_simp [hr_pos.ne', hLpos.ne', hsqrt_pos.ne']
      rw [heq]
      exact hbig.le

end Revision

end Papers.arxiv_2503_21441
