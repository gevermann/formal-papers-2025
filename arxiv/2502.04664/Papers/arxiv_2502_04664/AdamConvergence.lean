module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.AdamMoments
public import Papers.arxiv_2502_04664.NMD

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adam Unnormalized Margin and Weight Max-Norm Growth (`arXiv:2502.04664v1`, Appendix G)

Formalizes the margin and weight-growth lemmas of Appendix G (`main.tex:2044-2088`):
1. `adam_unnormMargin` (`lem:adam_unnormalized_margin`).
2. `adamWeightConst` and `adam_weight_entryMaxNorm_le` (`lem:adam_weight`, Zhang Lemma 6.4,
   repaired with `4 * B^2 + 4 * α_V^2 * η_0` under `V_t ≤ 1`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Adam Unnormalized Margin (`lem:adam_unnormalized_margin`) -/

section AdamUnnorm

variable {n k d : ℕ}

private lemma exp_neg_mul_log_two_le_adam {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) * Real.log 2 ≤ Real.log (1 + Real.exp (-z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))) (Real.exp_nonneg _) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log zero_lt_two] at hconv
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp (-z) * Real.log 2))
    (hconv.trans_eq (by ring) : Real.exp (Real.exp (-z) * Real.log 2) ≤ 1 + Real.exp (-z))

private lemma sum_Ico_pow_le_adam {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N M : ℕ) :
    ∑ s ∈ Finset.Ico N M, q ^ s ≤ q ^ N / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases hNM : N ≤ M
  · have htele : (1 - q) * ∑ s ∈ Finset.Ico N M, q ^ s = q ^ N - q ^ M := by
      rw [Finset.mul_sum]
      have hsub : ∀ s, (1 - q) * q ^ s = q ^ s - q ^ (s + 1) := fun s ↦ by rw [pow_succ]; ring
      simp_rw [hsub]
      exact Nat.le_induction (by simp) (fun m hm ih ↦ by
        rw [Finset.sum_Ico_succ_top hm, ih]; ring) M hNM
    exact (le_div_iff₀' h1q).mpr (htele ▸ sub_le_self _ (pow_nonneg hq0 M))
  · rw [Finset.Ico_eq_empty_of_le (not_le.mp hNM).le, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 N) h1q.le

/-- Adam unnormalized margin lower bound (`lem:adam_unnormalized_margin`, `main.tex:2044-2064`). -/
theorem adam_unnormMargin {data : Dataset n k d} {B β₁ β₂ α_V α_M : ℝ} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    {t_A t_tilde : ℕ} (ht_A : t_A ≤ t_tilde) (hαM : 0 ≤ α_M) (hαV : 0 ≤ α_V)
    (hdec : ∀ t, t_A ≤ t →
      let γ := maxMargin data MatrixNormKind.signGDNorm
      let α_a4 := 4 / Real.sqrt (1 - β₂)
      let α_a5 := 12 * α_V / (1 - β₂)
      let α_a6 := 6 * α_M / Real.sqrt (1 - β₂) +
        2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - η t * γ * ceProxy data (W t) +
        α_a4 * β₂ ^ ((t : ℝ) / 2) * γ * η t * ceProxy data (W t) +
        α_a5 * (d : ℝ) * (η t) ^ ((3 : ℝ) / 2) * ceProxy data (W t) +
        α_a6 * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t))
    (hL : ∀ t, t_tilde ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    {t : ℕ} (ht : t_tilde ≤ t) :
    let γ := maxMargin data MatrixNormKind.signGDNorm
    let α_a4 := 4 / Real.sqrt (1 - β₂)
    let α_a5 := 12 * α_V / (1 - β₂)
    let α_a6 := 6 * α_M / Real.sqrt (1 - β₂) +
      2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)
    let α_a7 := α_a4 * γ * η 0 / (1 - Real.sqrt β₂)
    γ * ∑ s ∈ Finset.Ico t_tilde t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
        α_a5 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde t, (η s) ^ ((3 : ℝ) / 2) -
        α_a6 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde t, (η s) ^ 2 - α_a7 ≤
      unnormMargin data (W t) := by
  intro γ α_a4 α_a5 α_a6 α_a7
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hα4 : 0 ≤ α_a4 := by dsimp [α_a4]; positivity
  have hα5 : 0 ≤ α_a5 := by dsimp [α_a5]; positivity
  have hα6 : 0 ≤ α_a6 := by dsimp [α_a6]; positivity
  have hL_bound : ∀ m, t_tilde ≤ m → ceLoss data (W m) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t_tilde m, η s * (ceProxy data (W s) / ceLoss data (W s)) +
        α_a4 * γ * ∑ s ∈ Finset.Ico t_tilde m, β₂ ^ ((s : ℝ) / 2) * η s +
        α_a5 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde m, (η s) ^ ((3 : ℝ) / 2) +
        α_a6 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde m, (η s) ^ 2) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [hL t_tilde le_rfl]
    | succ m hm ih =>
      have hL_pos := lt_of_lt_of_le (ceProxy_pos data (W m) hn hk) (ceProxy_le_ceLoss data (W m))
      let r := ceProxy data (W m) / ceLoss data (W m)
      have hr1 : r ≤ 1 := (div_le_one hL_pos).mpr (ceProxy_le_ceLoss data (W m))
      have hfac : ceLoss data (W (m + 1)) ≤ ceLoss data (W m) * (1 - γ * η m * r +
          α_a4 * β₂ ^ ((m : ℝ) / 2) * γ * η m * r + α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) * r +
          α_a6 * (d : ℝ) * (η m) ^ 2 * r) :=
        (hdec m (ht_A.trans hm)).trans_eq (by
          dsimp only [γ, α_a4, α_a5, α_a6, r]; field_simp [hL_pos.ne'])
      have hq₁ : α_a4 * β₂ ^ ((m : ℝ) / 2) * γ * η m * r ≤
          α_a4 * γ * (β₂ ^ ((m : ℝ) / 2) * η m) :=
        (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg hα4
          (Real.rpow_nonneg hβ₂0.le _)) hγ.le) (hη0 m)) hr1).trans_eq (by ring)
      have hq₂ : α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) * r ≤
          α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg hα5 (Nat.cast_nonneg d))
          (Real.rpow_nonneg (hη0 m) _)) hr1
      have hq₃ : α_a6 * (d : ℝ) * (η m) ^ 2 * r ≤ α_a6 * (d : ℝ) * (η m) ^ 2 :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg hα6 (Nat.cast_nonneg d))
          (sq_nonneg (η m))) hr1
      have harg : 1 - γ * η m * r + α_a4 * β₂ ^ ((m : ℝ) / 2) * γ * η m * r +
          α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) * r + α_a6 * (d : ℝ) * (η m) ^ 2 * r ≤
          Real.exp (-γ * (η m * r) + α_a4 * γ * (β₂ ^ ((m : ℝ) / 2) * η m) +
            α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) + α_a6 * (d : ℝ) * (η m) ^ 2) := by
        linarith [Real.add_one_le_exp (-γ * (η m * r) + α_a4 * γ * (β₂ ^ ((m : ℝ) / 2) * η m) +
          α_a5 * (d : ℝ) * (η m) ^ ((3 : ℝ) / 2) + α_a6 * (d : ℝ) * (η m) ^ 2)]
      refine ((hfac.trans (mul_le_mul_of_nonneg_left harg hL_pos.le)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm,
        Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
      dsimp only [r]; ring_nf
  have hsq1 : Real.sqrt β₂ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₂1)
  have hQ_bd : α_a4 * γ * ∑ s ∈ Finset.Ico t_tilde t, β₂ ^ ((s : ℝ) / 2) * η s ≤ α_a7 := by
    have hpow_eq : ∀ s : ℕ, β₂ ^ ((s : ℝ) / 2) = (Real.sqrt β₂) ^ s := fun s ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β₂ ^ (1 / 2 : ℝ)) s, ← Real.rpow_mul hβ₂0.le]
      congr 1; ring
    have hsum1 : ∑ s ∈ Finset.Ico t_tilde t, β₂ ^ ((s : ℝ) / 2) * η s ≤
        η 0 * ∑ s ∈ Finset.Ico t_tilde t, (Real.sqrt β₂) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hpow_eq s, mul_comm]; exact mul_le_mul_of_nonneg_right (hη_anti (Nat.zero_le s))
        (pow_nonneg (Real.sqrt_nonneg _) s)
    have hsum2 : ∑ s ∈ Finset.Ico t_tilde t, (Real.sqrt β₂) ^ s ≤ 1 / (1 - Real.sqrt β₂) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_Ico.mpr
        ⟨Nat.zero_le s, (Finset.mem_Ico.mp hs).2⟩) fun _ _ _ ↦
        pow_nonneg (Real.sqrt_nonneg _) _).trans
        (sum_Ico_pow_le_adam (Real.sqrt_nonneg _) hsq1 0 t)).trans_eq (by rw [pow_zero])
    exact (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (hη0 0)))
      (mul_nonneg hα4 hγ.le)).trans_eq (by dsimp [α_a7]; ring)
  have hL_bd2 : ceLoss data (W t) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t_tilde t, η s * (ceProxy data (W s) / ceLoss data (W s)) +
        α_a5 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde t, (η s) ^ ((3 : ℝ) / 2) +
        α_a6 * (d : ℝ) * ∑ s ∈ Finset.Ico t_tilde t, (η s) ^ 2 + α_a7) :=
    (hL_bound t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  obtain ⟨i, c, hc, hmargin⟩ := exists_eq_unnormMargin data (W t) hn hk
  have h1 := exp_neg_mul_log_two_le_adam
    (hmargin ▸ logitDiff_nonneg_of_ceLoss_le hn (hL t ht) i c hc)
  have h2 : Real.log (1 + Real.exp (-unnormMargin data (W t))) ≤ (n : ℝ) * ceLoss data (W t) := by
    rw [ceLoss_eq_log_one_add_sum_exp, one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    refine (Real.log_le_log (by positivity) (add_le_add le_rfl (hmargin ▸ Finset.single_le_sum
      (fun c' _ ↦ Real.exp_nonneg (-logitDiff data (W t) i c'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))).trans (Finset.single_le_sum (fun _ _ ↦
      Real.log_nonneg (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦
      Real.exp_nonneg _))) (Finset.mem_univ i))
  have hlin := Real.exp_le_exp.mp (le_of_mul_le_mul_right ((h1.trans (h2.trans
    ((mul_le_mul_of_nonneg_left hL_bd2 hn_pos.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne'])))).trans_eq (mul_comm _ _))
    (Real.log_pos one_lt_two))
  linarith

end AdamUnnorm

/-! ### 2. Adam Weight Max-Norm Growth Bound (`lem:adam_weight`, Zhang Lemma 6.4) -/

section AdamWeight

variable {n k d : ℕ}

private lemma sum_range_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j ≤ 1 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have htele : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j =
      (∑ j ∈ Finset.range N, q ^ j) - (N : ℝ) * q ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
      push_cast; ring
  have hgeom : ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) :=
    ((sum_Ico_pow_le_adam hq0 hq1 0 N).trans_eq (by rw [pow_zero])).trans_eq'
      (by rw [Nat.Ico_zero_eq_range])
  have h1 : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j ≤ 1 / (1 - q) :=
    htele.trans_le ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hq0 N))).trans
      hgeom)
  exact ((le_div_iff₀' h1q).mpr h1).trans_eq (by rw [div_div, sq])

private lemma sum_range_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j ≤ 2 / (1 - q) ^ 3 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have htele : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j + (N : ℝ) ^ 2 * q ^ N =
      ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * q ^ j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have hstep : ((N : ℝ) + 1) ^ 2 * q ^ (N + 1) + (1 - q) * (((N : ℝ) + 1) ^ 2 * q ^ N) -
          (N : ℝ) ^ 2 * q ^ N = (2 * (N : ℝ) + 1) * q ^ N := by
        rw [pow_succ]; ring
      push_cast; linarith
  have h1 : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j ≤
      2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j := by
    have hle : ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * q ^ j ≤
        2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : 2 * (j : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by linarith
      exact (mul_le_mul_of_nonneg_right hj (pow_nonneg hq0 j)).trans_eq (by ring)
    linarith [mul_nonneg (sq_nonneg (N : ℝ)) (pow_nonneg hq0 N)]
  have h2 : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j ≤ 2 / (1 - q) ^ 2 :=
    h1.trans ((mul_le_mul_of_nonneg_left (sum_range_mul_pow_le hq0 hq1 N) zero_le_two).trans_eq
      (by ring))
  exact ((le_div_iff₀' h1q).mpr h2).trans_eq (by rw [div_div, ← pow_succ])

/-- Explicit constant `α_{a_8}` depending only on `(β₁, β₂)` in `lem:adam_weight`
(Zhang Lemma 6.4). -/
def adamWeightConst (β₁ β₂ : ℝ) : ℝ :=
  adamAlpha β₁ β₂ +
    ((β₂ - β₁) / (2 * (1 - β₂))) *
      ((2 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁) +
        2 * (-Real.log β₂) / (1 - β₁) ^ 2)

/-- Definitional expansion of `adamWeightConst`. -/
theorem adamWeightConst_def (β₁ β₂ : ℝ) :
    adamWeightConst β₁ β₂ = adamAlpha β₁ β₂ +
      ((β₂ - β₁) / (2 * (1 - β₂))) *
        ((2 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁) +
          2 * (-Real.log β₂) / (1 - β₁) ^ 2) := (rfl)

/-- Nonnegativity of `adamWeightConst` for `0 ≤ β₁ ≤ β₂ < 1` and `0 < β₂`. -/
theorem adamWeightConst_nonneg {β₁ β₂ : ℝ} (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) :
    0 ≤ adamWeightConst β₁ β₂ := by
  have hα := adamAlpha_nonneg β₁ β₂
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β1 : 0 < 1 - β₁ := sub_pos.mpr (hβ₁₂.trans_lt hβ₂1)
  have hlog1 : 0 ≤ -Real.log β₂ := neg_nonneg.mpr (Real.log_nonpos hβ₂0.le hβ₂1.le)
  have hlog2 : 0 ≤ -Real.log (1 - β₂) := neg_nonneg.mpr (Real.log_nonpos h1β2.le (by linarith))
  dsimp [adamWeightConst]; positivity

private lemma adam_U_identity {β₁ β₂ : ℝ} (g : ℕ → ℝ) (V : ℕ → ℝ)
    (hV0 : V 0 = (1 - β₂) * g 0 ^ 2)
    (hVs : ∀ s, V (s + 1) = β₂ * V s + (1 - β₂) * g (s + 1) ^ 2) (s : ℕ) :
    (1 - β₂) * (∑ τ ∈ Finset.range (s + 1), (1 - β₁) * β₁ ^ τ * g (s - τ) ^ 2) =
      (1 - β₁) * (V s - (β₂ - β₁) * ∑ τ ∈ Finset.Icc 1 s, β₁ ^ (τ - 1) * V (s - τ)) := by
  induction s with
  | zero => simp [hV0]; ring
  | succ s ih =>
    have hU : ∑ τ ∈ Finset.range (s + 2), (1 - β₁) * β₁ ^ τ * g (s + 1 - τ) ^ 2 =
        (1 - β₁) * g (s + 1) ^ 2 +
          β₁ * ∑ τ ∈ Finset.range (s + 1), (1 - β₁) * β₁ ^ τ * g (s - τ) ^ 2 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_zero, mul_one, Nat.sub_zero]
      rw [add_comm]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun τ _ ↦ by
        rw [pow_succ', Nat.succ_sub_succ_eq_sub]; ring)
    have hVsum : ∑ τ ∈ Finset.Icc 1 (s + 1), β₁ ^ (τ - 1) * V (s + 1 - τ) =
        V s + β₁ * ∑ τ ∈ Finset.Icc 1 s, β₁ ^ (τ - 1) * V (s - τ) := by
      have hicc : Finset.Icc 1 (s + 1) = insert 1 (Finset.Icc 2 (s + 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hicc, Finset.sum_insert (by simp), Finset.mul_sum]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_bij (fun τ _ ↦ τ - 1)
        (fun τ hτ ↦ by simp only [Finset.mem_Icc] at hτ ⊢; omega)
        (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ by simp only [Finset.mem_Icc] at hτ₁ hτ₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp⟩)
        (fun τ hτ ↦ by
          have hτ2 := (Finset.mem_Icc.mp hτ).1
          rw [show τ - 1 - 1 = τ - 2 by omega, show s + 1 - τ = s - (τ - 1) by omega,
            ← mul_assoc, ← pow_succ', show τ - 2 + 1 = τ - 1 by omega]))
    rw [hU, mul_add, mul_left_comm (1 - β₂) β₁, ih, hVs s, hVsum]
    ring

private lemma adam_step_ratio_log_bound {g : ℕ → ℝ} {M V : ℕ → ℝ} {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂1 : β₂ < 1)
    (hM : ∀ s, M s = ∑ τ ∈ Finset.range (s + 1), (1 - β₁) * β₁ ^ τ * g (s - τ))
    (hV0 : V 0 = (1 - β₂) * g 0 ^ 2)
    (hVs : ∀ s, V (s + 1) = β₂ * V s + (1 - β₂) * g (s + 1) ^ 2)
    (hVpos : ∀ s, 0 < V s) (s : ℕ) :
    |M s| / Real.sqrt (V s) ≤ 1 + ((β₂ - β₁) / (2 * (1 - β₂))) *
      (∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (Real.log (V s) - Real.log (V (s - τ))) +
        β₁ ^ s) := by
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hβ₁1 : β₁ < 1 := hβ₁₂.trans_lt hβ₂1
  have h1β1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hVs_pos := hVpos s
  let U := ∑ τ ∈ Finset.range (s + 1), (1 - β₁) * β₁ ^ τ * g (s - τ) ^ 2
  have hU_nn : 0 ≤ U :=
    Finset.sum_nonneg fun τ _ ↦ mul_nonneg (mul_nonneg h1β1.le (pow_nonneg hβ₁0 τ)) (sq_nonneg _)
  have hCS : M s ^ 2 ≤ U := by
    let a : ℕ → ℝ := fun τ ↦ Real.sqrt ((1 - β₁) * β₁ ^ τ)
    let b : ℕ → ℝ := fun τ ↦ Real.sqrt ((1 - β₁) * β₁ ^ τ) * g (s - τ)
    have ha_sum : ∑ τ ∈ Finset.range (s + 1), a τ ^ 2 = 1 - β₁ ^ (s + 1) := by
      simp_rw [a, Real.sq_sqrt (mul_nonneg h1β1.le (pow_nonneg hβ₁0 _)), ← Finset.mul_sum,
        geom_sum_eq hβ₁1.ne]
      field_simp [h1β1.ne', sub_ne_zero.mpr hβ₁1.ne]; ring
    have hb_sum : ∑ τ ∈ Finset.range (s + 1), b τ ^ 2 = U :=
      Finset.sum_congr rfl fun τ _ ↦ by
        dsimp [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg h1β1.le (pow_nonneg hβ₁0 _))]
    have hab_sum : ∑ τ ∈ Finset.range (s + 1), a τ * b τ = M s :=
      (Finset.sum_congr rfl fun τ _ ↦ by
        dsimp [a, b]
        rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg h1β1.le (pow_nonneg hβ₁0 _))]).trans
        (hM s).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (s + 1)) a b
    rw [hab_sum, ha_sum, hb_sum] at hcs
    exact hcs.trans (mul_le_of_le_one_left hU_nn (sub_le_self 1 (pow_nonneg hβ₁0 (s + 1))))
  have hsqrt_le : |M s| / Real.sqrt (V s) ≤ Real.sqrt (U / V s) := by
    rw [Real.sqrt_div hU_nn, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hVs_pos)]
    exact Real.abs_le_sqrt hCS
  have hsqrt_lin : Real.sqrt (U / V s) ≤ 1 + (U / V s - 1) / 2 := by
    have hnn : 0 ≤ U / V s := div_nonneg hU_nn hVs_pos.le
    have hsq : U / V s ≤ (1 + (U / V s - 1) / 2) ^ 2 := by
      nlinarith [sq_nonneg (U / V s - 1)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  have hgeom1 : ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) = 1 - β₁ ^ s := by
    have hbij : ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) =
        ∑ j ∈ Finset.range s, (1 - β₁) * β₁ ^ j :=
      Finset.sum_bij (fun τ _ ↦ τ - 1)
        (fun τ hτ ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hτ; omega))
        (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ by simp only [Finset.mem_Icc] at hτ₁ hτ₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
          by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.mul_sum, geom_sum_eq hβ₁1.ne]
    field_simp [h1β1.ne', sub_ne_zero.mpr hβ₁1.ne]; ring
  have hid := adam_U_identity (β₁ := β₁) g V hV0 hVs s
  have hUV : U / V s - 1 = ((β₂ - β₁) / (1 - β₂)) *
      (∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (1 - V (s - τ) / V s) + β₁ ^ s) := by
    have h1 : (1 - β₂) * U = (1 - β₂) * V s + (β₂ - β₁) *
        (∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (V s - V (s - τ)) + β₁ ^ s * V s) := by
      have hsplit : ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (V s - V (s - τ)) +
          β₁ ^ s * V s =
          V s - (1 - β₁) * ∑ τ ∈ Finset.Icc 1 s, β₁ ^ (τ - 1) * V (s - τ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hgeom1]
        have hmul2 : ∑ x ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (x - 1) * V (s - x) =
            (1 - β₁) * ∑ x ∈ Finset.Icc 1 s, β₁ ^ (x - 1) * V (s - x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hmul2]; ring
      rw [hsplit]; change (1 - β₂) * U = _; rw [hid]; ring
    have h2 : U / V s - 1 = ((1 - β₂) * U - (1 - β₂) * V s) / ((1 - β₂) * V s) := by
      field_simp [h1β2.ne', hVs_pos.ne']
    rw [h2, h1]
    simp_rw [show ∀ τ, (1 - β₁) * β₁ ^ (τ - 1) * (V s - V (s - τ)) =
      ((1 - β₁) * β₁ ^ (τ - 1) * (1 - V (s - τ) / V s)) * V s from fun τ ↦ by
      field_simp [hVs_pos.ne'], ← Finset.sum_mul, ← add_mul]
    field_simp [h1β2.ne', hVs_pos.ne']; ring
  have hlog_le : ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (1 - V (s - τ) / V s) ≤
      ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (Real.log (V s) - Real.log (V (s - τ))) := by
    refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg h1β1.le (pow_nonneg hβ₁0 _))
    have hpos_rat : 0 < V (s - τ) / V s := div_pos (hVpos (s - τ)) hVs_pos
    have hlg := Real.log_le_sub_one_of_pos hpos_rat
    rw [Real.log_div (hVpos (s - τ)).ne' hVs_pos.ne'] at hlg
    linarith
  have hcoef : 0 ≤ (β₂ - β₁) / (2 * (1 - β₂)) := div_nonneg (sub_nonneg.mpr hβ₁₂) (by linarith)
  have hbd : (U / V s - 1) / 2 ≤ ((β₂ - β₁) / (2 * (1 - β₂))) *
      (∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * (Real.log (V s) - Real.log (V (s - τ))) +
        β₁ ^ s) := by
    rw [hUV, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← mul_assoc,
      show (2 : ℝ)⁻¹ * ((β₂ - β₁) / (1 - β₂)) = (β₂ - β₁) / (2 * (1 - β₂)) by
        field_simp [h1β2.ne']]
    exact mul_le_mul_of_nonneg_left (add_le_add hlog_le le_rfl) hcoef
  exact hsqrt_le.trans (hsqrt_lin.trans (add_le_add le_rfl hbd))

private lemma adam_coord_step_sum_le {η : ℕ → ℝ} {g M V : ℕ → ℝ} {β₁ β₂ ω : ℝ} {t_B : ℕ}
    (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω_pos : 0 < ω) (htB1 : 1 ≤ t_B)
    (htB_log : Real.log (1 / ω) < (t_B : ℝ))
    (hM : ∀ s, M s = ∑ τ ∈ Finset.range (s + 1), (1 - β₁) * β₁ ^ τ * g (s - τ))
    (hV0 : V 0 = (1 - β₂) * g 0 ^ 2)
    (hVs : ∀ s, V (s + 1) = β₂ * V s + (1 - β₂) * g (s + 1) ^ 2)
    (hV_init : ∀ s, β₂ ^ s * (1 - β₂) * ω ≤ V s)
    (hV_le1 : ∀ s, t_B ≤ s → V s ≤ 1) (t : ℕ) :
    ∑ s ∈ Finset.Ico t_B t, η s * (|M s| / Real.sqrt (V s)) ≤
      ∑ s ∈ Finset.Ico t_B t, η s +
        ((β₂ - β₁) / (2 * (1 - β₂))) *
          ((2 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁) +
            2 * (-Real.log β₂) / (1 - β₁) ^ 2) * ∑ s ∈ Finset.range t_B, η s := by
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hβ₁1 : β₁ < 1 := hβ₁₂.trans_lt hβ₂1
  have h1β1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hVpos : ∀ s, 0 < V s := fun s ↦
    lt_of_lt_of_le (mul_pos (mul_pos (pow_pos hβ₂0 s) h1β2) hω_pos) (hV_init s)
  have hLβ : 0 < -Real.log β₂ := neg_pos.mpr (Real.log_neg hβ₂0 hβ₂1)
  have hL1β : 0 < -Real.log (1 - β₂) := neg_pos.mpr (Real.log_neg h1β2 (by linarith))
  have hcoef : 0 ≤ (β₂ - β₁) / (2 * (1 - β₂)) := div_nonneg (sub_nonneg.mpr hβ₁₂) (by linarith)
  have hS_nn : 0 ≤ ∑ s ∈ Finset.range t_B, η s := Finset.sum_nonneg fun s _ ↦ hη_nn s
  rcases le_or_gt t t_B with ht | ht
  · rw [Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, Finset.sum_empty, zero_add]
    exact mul_nonneg (mul_nonneg hcoef (by positivity)) hS_nn
  have hpt : ∀ s ∈ Finset.Ico t_B t, η s * (|M s| / Real.sqrt (V s)) ≤
      η s + ((β₂ - β₁) / (2 * (1 - β₂))) * (η s * β₁ ^ s +
        ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * η s *
          (Real.log (V s) - Real.log (V (s - τ)))) := fun s _ ↦ by
    have hstep := adam_step_ratio_log_bound hβ₁0 hβ₁₂ hβ₂1 hM hV0 hVs hVpos s
    calc η s * (|M s| / Real.sqrt (V s))
        ≤ η s * (1 + ((β₂ - β₁) / (2 * (1 - β₂))) *
            (∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) *
              (Real.log (V s) - Real.log (V (s - τ))) + β₁ ^ s)) :=
          mul_le_mul_of_nonneg_left hstep (hη_nn s)
      _ = η s + ((β₂ - β₁) / (2 * (1 - β₂))) * (η s * β₁ ^ s +
            ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * η s *
              (Real.log (V s) - Real.log (V (s - τ)))) := by
          rw [mul_add, mul_one, mul_left_comm (η s), mul_add,
            add_comm (η s * ∑ τ ∈ Finset.Icc 1 s, _), Finset.mul_sum]
          congr 2; congr 1
          exact Finset.sum_congr rfl fun τ _ ↦ by ring
  have h_ηtB_mul : (t_B : ℝ) * η t_B ≤ ∑ s ∈ Finset.range t_B, η s := by
    calc (t_B : ℝ) * η t_B = ∑ _s ∈ Finset.range t_B, η t_B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range t_B, η s :=
          Finset.sum_le_sum fun s hs ↦ hη_anti (Finset.mem_range.mp hs).le
  have h_ηtB : η t_B ≤ ∑ s ∈ Finset.range t_B, η s :=
    (le_mul_of_one_le_left (hη_nn t_B) (by exact_mod_cast htB1)).trans h_ηtB_mul
  have h_tail : ∑ s ∈ Finset.Ico t_B t, η s * β₁ ^ s ≤
      (1 / (1 - β₁)) * ∑ s ∈ Finset.range t_B, η s := by
    have h1 : ∑ s ∈ Finset.Ico t_B t, η s * β₁ ^ s ≤
        η t_B * ∑ s ∈ Finset.Ico t_B t, β₁ ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs ↦
        mul_le_mul_of_nonneg_right (hη_anti (Finset.mem_Ico.mp hs).1) (pow_nonneg hβ₁0 s)
    have h2 : ∑ s ∈ Finset.Ico t_B t, β₁ ^ s ≤ 1 / (1 - β₁) :=
      (sum_Ico_pow_le_adam hβ₁0 hβ₁1 t_B t).trans
        (div_le_div_of_nonneg_right (pow_le_one₀ hβ₁0 hβ₁1.le) h1β1.le)
    exact h1.trans ((mul_le_mul h_ηtB h2 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hβ₁0 _)
      hS_nn).trans_eq (mul_comm _ _))
  have h_neg_log_V : ∀ u : ℕ, -Real.log (V u) ≤
      (u : ℝ) * (-Real.log β₂) + (-Real.log (1 - β₂)) + Real.log (1 / ω) := fun u ↦ by
    have hpos_l := mul_pos (mul_pos (pow_pos hβ₂0 u) h1β2) hω_pos
    have hlg := Real.log_le_log hpos_l (hV_init u)
    rw [Real.log_mul (mul_pos (pow_pos hβ₂0 u) h1β2).ne' hω_pos.ne',
      Real.log_mul (pow_pos hβ₂0 u).ne' h1β2.ne', Real.log_pow] at hlg
    rw [one_div, Real.log_inv]; linarith
  have h_inner : ∀ τ ∈ Finset.Ico 1 t,
      ∑ s ∈ Finset.Ico (max t_B τ) t, η s * (Real.log (V s) - Real.log (V (s - τ))) ≤
        (τ : ℝ) * ((((t_B : ℝ) + (τ : ℝ)) * (-Real.log β₂) + (-Real.log (1 - β₂)) +
          (t_B : ℝ)) * η t_B) := fun τ hτ ↦ by
    let m := max t_B τ
    have hη_tB_nn := hη_nn t_B
    rcases le_or_gt t m with htm | htm
    · rw [Finset.Ico_eq_empty_of_le htm, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg τ) (mul_nonneg (by positivity) hη_tB_nn)
    let A := Finset.Ico m t
    let B := Finset.Ico (m - τ) (t - τ)
    let f : ℕ → ℝ := fun u ↦ η u * Real.log (V u)
    let gp : ℕ → ℝ := fun u ↦ η (u + τ) * Real.log (V u)
    have hshift : ∑ s ∈ A, η s * Real.log (V (s - τ)) = ∑ u ∈ B, gp u :=
      Finset.sum_bij (fun s _ ↦ s - τ)
        (fun s hs ↦ by simp only [A, B, Finset.mem_Ico] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by simp only [A, Finset.mem_Ico] at hs₁ hs₂; omega)
        (fun u hu ↦ ⟨u + τ, by simp only [A, B, Finset.mem_Ico] at hu ⊢; omega, by simp⟩)
        (fun s hs ↦ by
          simp only [A, Finset.mem_Ico] at hs; dsimp [gp]; rw [Nat.sub_add_cancel (by omega)])
    have hA_split : ∑ u ∈ A, f u = ∑ u ∈ A ∩ B, f u + ∑ u ∈ A \ B, f u := by
      rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ B) f,
        show A.filter (· ∈ B) = A ∩ B by ext x; simp,
        show A.filter (· ∉ B) = A \ B by ext x; simp]
    have hB_split : ∑ u ∈ B, gp u = ∑ u ∈ A ∩ B, gp u + ∑ u ∈ B \ A, gp u := by
      rw [← Finset.sum_filter_add_sum_filter_not B (· ∈ A) gp,
        show B.filter (· ∈ A) = A ∩ B by
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto,
        show B.filter (· ∉ A) = B \ A by ext x; simp]
    have hsplit : ∑ s ∈ A, η s * (Real.log (V s) - Real.log (V (s - τ))) =
        (∑ u ∈ A \ B, f u) + (∑ u ∈ A ∩ B, (f u - gp u)) + ∑ u ∈ B \ A, (-gp u) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hshift, hA_split, hB_split]
      simp only [Finset.sum_neg_distrib]; ring
    have h1 : ∑ u ∈ A \ B, f u ≤ 0 := Finset.sum_nonpos fun u hu ↦ by
      have huA := (Finset.mem_sdiff.mp hu).1
      have hutB : t_B ≤ u := le_trans (le_max_left t_B τ) (Finset.mem_Ico.mp huA).1
      exact mul_nonpos_of_nonneg_of_nonpos (hη_nn u) (Real.log_nonpos (hVpos u).le (hV_le1 u hutB))
    have h2 : ∑ u ∈ A ∩ B, (f u - gp u) ≤ 0 := Finset.sum_nonpos fun u hu ↦ by
      have huA := (Finset.mem_inter.mp hu).1
      have hutB : t_B ≤ u := le_trans (le_max_left t_B τ) (Finset.mem_Ico.mp huA).1
      have hlog_np : Real.log (V u) ≤ 0 := Real.log_nonpos (hVpos u).le (hV_le1 u hutB)
      have hη_sub : 0 ≤ η u - η (u + τ) := sub_nonneg.mpr (hη_anti (Nat.le_add_right u τ))
      dsimp [f, gp]; rw [← sub_mul]; exact mul_nonpos_of_nonneg_of_nonpos hη_sub hlog_np
    have hBA_sub : B \ A ⊆ Finset.Ico (m - τ) m := fun u hu ↦ by
      obtain ⟨huB, huA⟩ := Finset.mem_sdiff.mp hu
      simp only [B, A, Finset.mem_Ico] at huB huA ⊢
      exact ⟨huB.1, by omega⟩
    have hBA_card : ((B \ A).card : ℝ) ≤ (τ : ℝ) := by
      have hle : (B \ A).card ≤ (Finset.Ico (m - τ) m).card := Finset.card_le_card hBA_sub
      rw [Nat.card_Ico] at hle; exact_mod_cast hle.trans (by omega : m - (m - τ) ≤ τ)
    let M_bd :=
      (((t_B : ℝ) + (τ : ℝ)) * (-Real.log β₂) + (-Real.log (1 - β₂)) + (t_B : ℝ)) * η t_B
    have hM_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
    have h3 : ∑ u ∈ B \ A, (-gp u) ≤ (τ : ℝ) * M_bd := by
      refine (Finset.sum_le_sum (g := fun _ ↦ M_bd) fun u hu ↦ ?_).trans ?_
      · obtain ⟨huB, huA⟩ := Finset.mem_sdiff.mp hu
        simp only [B, A, Finset.mem_Ico] at huB huA
        have hutB_add : (u : ℝ) < (t_B : ℝ) + (τ : ℝ) := by
          exact_mod_cast (by omega : u < t_B + τ)
        have hηu : η (u + τ) ≤ η t_B := hη_anti (by omega : t_B ≤ u + τ)
        have hlvu : -Real.log (V u) ≤
            ((t_B : ℝ) + (τ : ℝ)) * (-Real.log β₂) + (-Real.log (1 - β₂)) + (t_B : ℝ) :=
          (h_neg_log_V u).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hutB_add.le
            hLβ.le) le_rfl) htB_log.le)
        calc -gp u = η (u + τ) * (-Real.log (V u)) := by dsimp [gp]; ring
          _ ≤ η (u + τ) * (((t_B : ℝ) + (τ : ℝ)) * (-Real.log β₂) + (-Real.log (1 - β₂)) +
              (t_B : ℝ)) := mul_le_mul_of_nonneg_left hlvu (hη_nn _)
          _ ≤ M_bd := (mul_le_mul_of_nonneg_right hηu (show 0 ≤ ((t_B : ℝ) + (τ : ℝ)) *
              (-Real.log β₂) + (-Real.log (1 - β₂)) + (t_B : ℝ) by positivity)).trans_eq
              (mul_comm _ _)
      · rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hBA_card hM_nn
    linarith
  have h_double : ∑ s ∈ Finset.Ico t_B t, ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * η s *
        (Real.log (V s) - Real.log (V (s - τ))) ≤
      ((1 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁) +
        2 * (-Real.log β₂) / (1 - β₁) ^ 2) * ∑ s ∈ Finset.range t_B, η s := by
    have hpad : ∀ s ∈ Finset.Ico t_B t,
        ∑ τ ∈ Finset.Icc 1 s, (1 - β₁) * β₁ ^ (τ - 1) * η s *
          (Real.log (V s) - Real.log (V (s - τ))) =
        ∑ τ ∈ Finset.Ico 1 t, if τ ≤ s then (1 - β₁) * β₁ ^ (τ - 1) * η s *
          (Real.log (V s) - Real.log (V (s - τ))) else 0 := fun s hs ↦ by
      have hs_lt := (Finset.mem_Ico.mp hs).2
      rw [← Finset.sum_filter, show (Finset.Ico 1 t).filter (· ≤ s) = Finset.Icc 1 s by
        ext τ; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hreord : ∀ τ ∈ Finset.Ico 1 t,
        ∑ s ∈ Finset.Ico t_B t, (if τ ≤ s then (1 - β₁) * β₁ ^ (τ - 1) * η s *
          (Real.log (V s) - Real.log (V (s - τ))) else 0) =
        (1 - β₁) * β₁ ^ (τ - 1) *
          ∑ s ∈ Finset.Ico (max t_B τ) t, η s * (Real.log (V s) - Real.log (V (s - τ))) :=
      fun τ _ ↦ by
        rw [← Finset.sum_filter, show (Finset.Ico t_B t).filter (τ ≤ ·) = Finset.Ico (max t_B τ) t
          by ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [Finset.sum_congr rfl hreord]
    have hsum1 : ∑ τ ∈ Finset.Ico 1 t, (1 - β₁) * β₁ ^ (τ - 1) *
          ∑ s ∈ Finset.Ico (max t_B τ) t, η s * (Real.log (V s) - Real.log (V (s - τ))) ≤
        ∑ j ∈ Finset.range (t - 1), (1 - β₁) * β₁ ^ j * (((j : ℝ) + 1) *
          ((((t_B : ℝ) + ((j : ℝ) + 1)) * (-Real.log β₂) + (-Real.log (1 - β₂)) +
            (t_B : ℝ)) * η t_B)) := by
      have hle_τ := Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (h_inner τ hτ)
        (mul_nonneg h1β1.le (pow_nonneg hβ₁0 (τ - 1)))
      refine hle_τ.trans_eq (Finset.sum_bij (fun τ _ ↦ τ - 1)
        (fun τ hτ ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hτ; omega))
        (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ by simp only [Finset.mem_Ico] at hτ₁ hτ₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega,
          by simp⟩)
        (fun τ hτ ↦ by
          have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
          rw [show ((τ - 1 : ℕ) : ℝ) + 1 = (τ : ℝ) by exact_mod_cast Nat.sub_add_cancel hτ1]))
    have hsplit_j : ∑ j ∈ Finset.range (t - 1), (1 - β₁) * β₁ ^ j * (((j : ℝ) + 1) *
          ((((t_B : ℝ) + ((j : ℝ) + 1)) * (-Real.log β₂) + (-Real.log (1 - β₂)) +
            (t_B : ℝ)) * η t_B)) =
        (1 - β₁) * ((1 + (-Real.log β₂)) * ((t_B : ℝ) * η t_B) + (-Real.log (1 - β₂)) * η t_B) *
            ∑ j ∈ Finset.range (t - 1), ((j : ℝ) + 1) * β₁ ^ j +
          (1 - β₁) * ((-Real.log β₂) * η t_B) *
            ∑ j ∈ Finset.range (t - 1), ((j : ℝ) + 1) ^ 2 * β₁ ^ j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_j] at hsum1
    have hpow1 := sum_range_mul_pow_le hβ₁0 hβ₁1 (t - 1)
    have hpow2 := sum_range_sq_mul_pow_le hβ₁0 hβ₁1 (t - 1)
    have hη_tB_nn := hη_nn t_B
    have hS1 : (1 - β₁) * ((1 + (-Real.log β₂)) * ((t_B : ℝ) * η t_B) +
          (-Real.log (1 - β₂)) * η t_B) *
          ∑ j ∈ Finset.range (t - 1), ((j : ℝ) + 1) * β₁ ^ j ≤
        ((1 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁)) * ∑ s ∈ Finset.range t_B, η s := by
      have hterm1 : (1 + (-Real.log β₂)) * ((t_B : ℝ) * η t_B) + (-Real.log (1 - β₂)) * η t_B ≤
          (1 + (-Real.log β₂) + (-Real.log (1 - β₂))) * ∑ s ∈ Finset.range t_B, η s := by
        nlinarith [h_ηtB_mul, h_ηtB, hLβ.le, hL1β.le]
      calc _ ≤ ((1 - β₁) * (1 + (-Real.log β₂) + (-Real.log (1 - β₂))) *
              ∑ s ∈ Finset.range t_B, η s) * (1 / (1 - β₁) ^ 2) :=
            mul_le_mul ((mul_le_mul_of_nonneg_left hterm1 h1β1.le).trans_eq (by ring)) hpow1
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = ((1 + (-Real.log β₂) + (-Real.log (1 - β₂))) / (1 - β₁)) *
              ∑ s ∈ Finset.range t_B, η s := by field_simp [h1β1.ne']
    have hS2 : (1 - β₁) * ((-Real.log β₂) * η t_B) *
          ∑ j ∈ Finset.range (t - 1), ((j : ℝ) + 1) ^ 2 * β₁ ^ j ≤
        (2 * (-Real.log β₂) / (1 - β₁) ^ 2) * ∑ s ∈ Finset.range t_B, η s := by
      have hterm2 : (1 - β₁) * ((-Real.log β₂) * η t_B) ≤
          (1 - β₁) * (-Real.log β₂) * ∑ s ∈ Finset.range t_B, η s :=
        (mul_le_mul_of_nonneg_left h_ηtB (mul_nonneg h1β1.le hLβ.le)).trans_eq' (by ring)
      calc _ ≤ ((1 - β₁) * (-Real.log β₂) * ∑ s ∈ Finset.range t_B, η s) * (2 / (1 - β₁) ^ 3) :=
            mul_le_mul hterm2 hpow2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * (-Real.log β₂) / (1 - β₁) ^ 2) * ∑ s ∈ Finset.range t_B, η s := by
            field_simp [h1β1.ne']
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add h_tail h_double)
    hcoef).trans_eq ?_)
  ring

/-- Zhang Lemma 6.4 coordinate growth bound when `V t c j ≤ 1` for all `t ≥ t_B`. -/
theorem adam_weight_entryMaxNorm_le_of_V_le_one {data : Dataset n k d} {β₁ β₂ ω : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V)
    {t_B : ℕ} (htB1 : 1 ≤ t_B) (htB_log : Real.log (1 / ω) < (t_B : ℝ))
    (hV_le1 : ∀ t, t_B ≤ t → ∀ c j, V t c j ≤ 1) (t : ℕ) :
    Matrix.entryMaxNorm (W t) ≤ adamWeightConst β₁ β₂ * ∑ s ∈ Finset.range t_B, η s +
      ∑ s ∈ Finset.Ico t_B t, η s + Matrix.entryMaxNorm (W 0) := by
  have hWc : adamWeightConst β₁ β₂ ≥ 0 := adamWeightConst_nonneg hβ₁₂ hβ₂0 hβ₂1
  have hS0 : 0 ≤ ∑ s ∈ Finset.range t_B, η s := Finset.sum_nonneg fun _ _ ↦ hη_nn _
  have hS2 : 0 ≤ ∑ s ∈ Finset.Ico t_B t, η s := Finset.sum_nonneg fun _ _ ↦ hη_nn _
  have hα : adamAlpha β₁ β₂ ≤ adamWeightConst β₁ β₂ := by
    dsimp [adamWeightConst]; have h1β2 := sub_pos.mpr hβ₂1
    have h1β1 := sub_pos.mpr (hβ₁₂.trans_lt hβ₂1)
    have hLβ : 0 ≤ -Real.log β₂ := neg_nonneg.mpr (Real.log_nonpos hβ₂0.le hβ₂1.le)
    have hL1β : 0 ≤ -Real.log (1 - β₂) := neg_nonneg.mpr (Real.log_nonpos h1β2.le (by linarith))
    have : 0 ≤ (β₂ - β₁) / (2 * (1 - β₂)) * ((2 + -Real.log β₂ + -Real.log (1 - β₂)) / (1 - β₁) +
        2 * -Real.log β₂ / (1 - β₁) ^ 2) := by
      have := sub_nonneg.mpr hβ₁₂; positivity
    linarith
  refine (Matrix.entryMaxNorm_le_iff _).mpr
    ⟨add_nonneg (add_nonneg (mul_nonneg hWc hS0) hS2) (Matrix.entryMaxNorm_nonneg _), fun c j ↦ ?_⟩
  have hstep : ∀ s, |W (s + 1) c j - W s c j| =
      η s * (|M s c j| / Real.sqrt (V s c j)) := fun s ↦ by
    have hVpos := adamTraj_V_pos hAdam hβ₂0 hβ₂1 hω s c j
    rw [adamTraj_update hAdam s c j, show W s c j - η s * (M s c j / Real.sqrt (V s c j)) -
      W s c j = -(η s * (M s c j / Real.sqrt (V s c j))) by ring, abs_neg, abs_mul,
      abs_of_nonneg (hη_nn s), abs_div, abs_of_pos (Real.sqrt_pos.mpr hVpos)]
  have htel : ∀ u : ℕ, |W u c j| ≤
      |W 0 c j| + ∑ s ∈ Finset.range u, η s * (|M s c j| / Real.sqrt (V s c j)) := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ]
      calc |W (u + 1) c j| = |W u c j + (W (u + 1) c j - W u c j)| := by ring_nf
        _ ≤ |W u c j| + |W (u + 1) c j - W u c j| := abs_add_le _ _
        _ = |W u c j| + η u * (|M u c j| / Real.sqrt (V u c j)) := by rw [hstep u]
        _ ≤ _ := by linarith
  have htel_t := htel t
  have hW0 : |W 0 c j| ≤ Matrix.entryMaxNorm (W 0) := Matrix.abs_entry_le_entryMaxNorm (W 0) c j
  have hinit_bd : ∀ N, N ≤ t_B →
      ∑ s ∈ Finset.range N, η s * (|M s c j| / Real.sqrt (V s c j)) ≤
        adamAlpha β₁ β₂ * ∑ s ∈ Finset.range t_B, η s := fun N hN ↦ by
    calc ∑ s ∈ Finset.range N, η s * (|M s c j| / Real.sqrt (V s c j))
        ≤ ∑ s ∈ Finset.range N, adamAlpha β₁ β₂ * η s := Finset.sum_le_sum fun s _ ↦ by
          have hiter := abs_adamDir_apply_le_of_pos hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1
            (adamTraj_V_pos hAdam hβ₂0 hβ₂1 hω s c j)
          rw [adamDir_apply, abs_div, abs_of_pos (Real.sqrt_pos.mpr
            (adamTraj_V_pos hAdam hβ₂0 hβ₂1 hω s c j))] at hiter
          exact (mul_le_mul_of_nonneg_left hiter (hη_nn s)).trans_eq (mul_comm _ _)
      _ = adamAlpha β₁ β₂ * ∑ s ∈ Finset.range N, η s := (Finset.mul_sum _ _ _).symm
      _ ≤ adamAlpha β₁ β₂ * ∑ s ∈ Finset.range t_B, η s := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ ↦ hη_nn _)
          (adamAlpha_nonneg β₁ β₂)
  rcases le_or_gt t t_B with ht | ht
  · linarith [hinit_bd t ht, mul_le_mul_of_nonneg_right hα hS0]
  · rw [← Finset.sum_range_add_sum_Ico _ ht.le] at htel_t
    have hpre := hinit_bd t_B le_rfl
    have hpost := adam_coord_step_sum_le (g := fun s ↦ ceGrad data (W s) c j)
      (M := fun s ↦ M s c j) (V := fun s ↦ V s c j) hη_anti hη_nn hβ₁0 hβ₁₂ hβ₂0 hβ₂1
      (assAdamInit_pos hω) htB1 htB_log (fun s ↦ adamTraj_M_apply hAdam s c j)
      (adamTraj_v0 hAdam c j) (fun s ↦ adamTraj_v_succ hAdam s c j)
      (fun s ↦ adamTraj_V_ge_init hAdam hβ₂0 hβ₂1 hω s c j) (fun s hs ↦ hV_le1 s hs c j) t
    dsimp only [adamWeightConst]; linarith

private lemma one_le_dim_of_assSep_adam {data : Dataset n k d} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) : (1 : ℝ) ≤ d := by
  by_contra hlt; have hd0 : d = 0 := Nat.lt_one_iff.mp (by exact_mod_cast not_le.mp hlt)
  subst hd0; obtain ⟨W, hW⟩ := (assSep_iff data).mp hsep
  let y0 := data.y ⟨0, hn⟩
  let c₀ : Fin k := if y0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc₀ : c₀ ≠ y0 := by
    dsimp [c₀]; split_ifs with h
    · intro he; have := congrArg Fin.val (he.trans h); simp at this
    · exact Ne.symm h
  linarith [hW ⟨0, hn⟩ c₀ hc₀,
    show logitDiff data W ⟨0, hn⟩ c₀ = 0 by simp [logitDiff_def, Matrix.mulVec, dotProduct]]

/-- Lemma `lem:adam_weight` (`main.tex:2067-2088`, Zhang Lemma 6.4): after `t_B > log(1 / ω)`
(`t₀V ≤ t_B`) where `L(W_t) ≤ 1 / √(4 B^2 + 4 α_V^2 η_0)` for all `t ≥ t_B`,
`‖W_t‖_∞ ≤ adamWeightConst β₁ β₂ * ∑_{s < t_B} η_s + ∑_{s = t_B}^{t - 1} η_s + ‖W_0‖_∞`. -/
theorem adam_weight_entryMaxNorm_le {data : Dataset n k d} {B β₁ β₂ ω c₂V : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_pos : ∀ s, 0 < η s) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) {t₀V t_B : ℕ} (hc₂V : 0 < c₂V)
    (hV_sq : ∀ t ≥ t₀V, ∀ (c : Fin k) (j : Fin d),
      |V t c j - (1 - β₂ ^ (t + 1)) * (ceGrad data (W t) c j) ^ 2| ≤
        B ^ 2 * (1 - β₂) * c₂V * η t * (cePairClass data (W t) c) ^ 2)
    (htB_ge : t₀V ≤ t_B) (htB_log : Real.log (1 / ω) < (t_B : ℝ))
    (hL : ∀ t, t_B ≤ t →
      let α_V := B * Real.sqrt ((1 - β₂) * c₂V)
      ceLoss data (W t) ≤ 1 / Real.sqrt (4 * B ^ 2 + 4 * α_V ^ 2 * η 0)) (t : ℕ) :
    Matrix.entryMaxNorm (W t) ≤ adamWeightConst β₁ β₂ * ∑ s ∈ Finset.range t_B, η s +
      ∑ s ∈ Finset.Ico t_B t, η s + Matrix.entryMaxNorm (W 0) := by
  have hB_pos := assDataBound_pos hB
  have hη0_pos := hη_pos 0
  let α_V := B * Real.sqrt ((1 - β₂) * c₂V)
  have hαV : 0 < α_V := mul_pos hB_pos (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hβ₂1) hc₂V))
  have hd1 := one_le_dim_of_assSep_adam hn hk hsep
  have hd_pos : 0 < d := by exact_mod_cast (by linarith : (1 : ℝ) ≤ d)
  let hc₀ : Fin k := ⟨0, by omega⟩
  let hj₀ : Fin d := ⟨0, hd_pos⟩
  have hgrad_le : ∀ W' c j, |ceGrad data W' c j| ≤ 2 * B * ceLoss data W' := fun W' c j ↦ by
    have h1 := (Matrix.abs_entry_le_entryMaxNorm (ceGrad data W') c j).trans
      (MatrixNormKind.coordDescentNorm.entryMaxNorm_le_eval (ceGrad data W'))
    rw [MatrixNormKind.coordDescentNorm_eval] at h1
    have h2 : Matrix.entryL1Norm (ceGrad data W') ≤ 2 * B * ceProxy data W' := by
      simpa only [MatrixNormKind.signGDNorm_dual_eval] using
        dual_ceGrad_le_two_mul_ceProxy hB MatrixNormKind.signGDNorm W'
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (ceProxy_le_ceLoss data W')
      (mul_nonneg zero_le_two hB_pos.le)))
  have hpair_le : ∀ W' c, cePairClass data W' c ≤ 2 * ceLoss data W' := fun W' c ↦ by
    have h1 : ceProxyClass data W' c ≤ ceProxy data W' := by
      rw [← sum_ceProxyClass data W']
      exact Finset.single_le_sum (fun x _ ↦ ceProxyClass_nonneg data W' x) (Finset.mem_univ c)
    have h2 : ceWrongClass data W' c ≤ ceProxy data W' := by
      rw [← sum_ceWrongClass data W']
      exact Finset.single_le_sum (fun x _ ↦ ceWrongClass_nonneg data W' x) (Finset.mem_univ c)
    linarith [cePairClass_def data W' c, ceProxy_le_ceLoss data W']
  have hV_le1 : ∀ s, t_B ≤ s → ∀ c j, V s c j ≤ 1 := fun s hs c j ↦ by
    have hsq := hV_sq s (htB_ge.trans hs) c j
    have hce := ceLoss_nonneg data (W s)
    have h1 : V s c j ≤ (ceGrad data (W s) c j) ^ 2 +
        α_V ^ 2 * η s * (cePairClass data (W s) c) ^ 2 := by
      have hpow_le : (1 - β₂ ^ (s + 1)) * (ceGrad data (W s) c j) ^ 2 ≤
          (ceGrad data (W s) c j) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [pow_nonneg hβ₂0.le (s + 1)])
      have hαsq : B ^ 2 * (1 - β₂) * c₂V = α_V ^ 2 := by
        dsimp [α_V]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hβ₂1.le) hc₂V.le)]; ring
      rw [hαsq] at hsq
      linarith [(le_abs_self _).trans hsq]
    have h2 : (ceGrad data (W s) c j) ^ 2 ≤ 4 * B ^ 2 * (ceLoss data (W s)) ^ 2 := by
      calc (ceGrad data (W s) c j) ^ 2 = |ceGrad data (W s) c j| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * B * ceLoss data (W s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgrad_le _ c j) 2
        _ = 4 * B ^ 2 * (ceLoss data (W s)) ^ 2 := by ring
    have h3 : α_V ^ 2 * η s * (cePairClass data (W s) c) ^ 2 ≤
        4 * α_V ^ 2 * η 0 * (ceLoss data (W s)) ^ 2 := by
      have hp_sq : (cePairClass data (W s) c) ^ 2 ≤ (2 * ceLoss data (W s)) ^ 2 :=
        pow_le_pow_left₀ (cePairClass_nonneg data _ c) (hpair_le _ c) 2
      have hηs : η s ≤ η 0 := hη_anti (Nat.zero_le s)
      calc α_V ^ 2 * η s * (cePairClass data (W s) c) ^ 2
          ≤ α_V ^ 2 * η 0 * (2 * ceLoss data (W s)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hηs (sq_nonneg α_V)) hp_sq (sq_nonneg _)
              (mul_nonneg (sq_nonneg α_V) (hη_pos 0).le)
        _ = 4 * α_V ^ 2 * η 0 * (ceLoss data (W s)) ^ 2 := by ring
    have hD_pos : 0 < 4 * B ^ 2 + 4 * α_V ^ 2 * η 0 := by positivity
    have hL_sq : (ceLoss data (W s)) ^ 2 ≤ 1 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) := by
      calc (ceLoss data (W s)) ^ 2 ≤ (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V ^ 2 * η 0)) ^ 2 :=
            pow_le_pow_left₀ hce (hL s hs) 2
        _ = 1 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) := by
            rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le]
    calc V s c j ≤ (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) * (ceLoss data (W s)) ^ 2 := by linarith
      _ ≤ (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) * (1 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0)) :=
          mul_le_mul_of_nonneg_left hL_sq hD_pos.le
      _ = 1 := mul_one_div_cancel hD_pos.ne'
  have htB1 : 1 ≤ t_B := by
    by_contra! h0
    have ht0 : t_B = 0 := Nat.lt_one_iff.mp h0
    have hce0 := hL t_B le_rfl
    have hD_pos : 0 < 4 * B ^ 2 + 4 * α_V ^ 2 * η 0 := by positivity
    have hD_lt : 4 * B ^ 2 < 4 * B ^ 2 + 4 * α_V ^ 2 * η 0 :=
      lt_add_of_pos_right _ (by positivity)
    have hω_lt1 : ω < 1 := by
      have hg0 : (ceGrad data (W 0) hc₀ hj₀) ^ 2 ≤ 4 * B ^ 2 * (ceLoss data (W 0)) ^ 2 := by
        calc (ceGrad data (W 0) hc₀ hj₀) ^ 2 = |ceGrad data (W 0) hc₀ hj₀| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * B * ceLoss data (W 0)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
              (hgrad_le _ hc₀ hj₀) 2
          _ = 4 * B ^ 2 * (ceLoss data (W 0)) ^ 2 := by ring
      have hL0_sq : (ceLoss data (W 0)) ^ 2 ≤ 1 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) := by
        calc (ceLoss data (W 0)) ^ 2 ≤ (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V ^ 2 * η 0)) ^ 2 :=
              pow_le_pow_left₀ (ceLoss_nonneg data _) (ht0 ▸ hce0) 2
          _ = 1 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) := by
              rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le]
      have hbd : 4 * B ^ 2 * (ceLoss data (W 0)) ^ 2 < 1 := by
        calc 4 * B ^ 2 * (ceLoss data (W 0)) ^ 2 ≤ 4 * B ^ 2 / (4 * B ^ 2 + 4 * α_V ^ 2 * η 0) :=
              (mul_le_mul_of_nonneg_left hL0_sq (by positivity)).trans_eq (mul_one_div _ _)
          _ < 1 := (div_lt_one hD_pos).mpr hD_lt
      exact (assAdamInit_le hω hc₀ hj₀).trans_lt (hg0.trans_lt hbd)
    have hlog_pos : 0 < Real.log (1 / ω) :=
      Real.log_pos ((one_lt_div (assAdamInit_pos hω)).mpr hω_lt1)
    rw [ht0, Nat.cast_zero] at htB_log; linarith
  exact adam_weight_entryMaxNorm_le_of_V_le_one hη_anti (fun s ↦ (hη_pos s).le) hβ₁0 hβ₁₂ hβ₂0 hβ₂1
    hω hAdam htB1 htB_log hV_le1 t

end AdamWeight

end Papers.arxiv_2502_04664
