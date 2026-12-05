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

public import Papers.arxiv_2502_04664.AdamConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adam Margin Convergence and Four-Regime Rates (`arXiv:2502.04664v1`, Appendix G)

Formalizes the main convergence theorems for Adam (`main.tex:2090-2149`):
1. `adam_marginGap_general` (`thm:adam`): general margin-gap convergence under `AssSep`, `AssLR1`,
   `AssLR2`, `AssDataBound`, and `AssAdamInit`.
2. `adam_marginGap_rates` and `adam_marginGap_rates_of_small_init` (`cor:adam`): four polynomial
   learning-rate regimes `η_t = c / (t + 2)^a` for `0 < a < 2/3`, `a = 2/3`, `2/3 < a < 1`,
   and `a = 1`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Abstract Adam Margin-Gap Engine and Stopping-Time Helpers -/

section AdamRatesInfra

variable {n k d : ℕ}

private lemma sum_Ico_sub_adam (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ s ∈ Finset.Ico M N, (f s - f (s + 1)) = f M - f N :=
  Nat.le_induction (by simp) (fun _ hN ih ↦ by rw [Finset.sum_Ico_succ_top hN, ih]; ring) N h

private lemma one_le_dim_adam {data : Dataset n k d} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) : (1 : ℝ) ≤ d := by
  by_contra hlt
  have hd0 : d = 0 := Nat.lt_one_iff.mp (by exact_mod_cast not_le.mp hlt)
  subst hd0; obtain ⟨W, hW⟩ := (assSep_iff data).mp hsep
  let y0 := data.y ⟨0, hn⟩
  let c₀ : Fin k := if y0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc₀ : c₀ ≠ y0 := by
    dsimp [c₀]; split_ifs with h
    · intro he; have := congrArg Fin.val (he.trans h); simp at this
    · exact Ne.symm h
  linarith [hW ⟨0, hn⟩ c₀ hc₀,
    show logitDiff data W ⟨0, hn⟩ c₀ = 0 by simp [logitDiff_def, Matrix.mulVec, dotProduct]]

private lemma exists_t_beta_small_adam {β : ℝ} (M : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ t_β : ℕ, ∀ t, t_β ≤ t → M * β ^ ((t : ℝ) / 2) ≤ 1 / 6 := by
  have htend : Filter.Tendsto (fun t : ℕ ↦ M * β ^ ((t : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ β ^ ((t : ℝ) / 2)) Filter.atTop (nhds 0) := by
      simpa only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le,
        show ∀ t : ℕ, (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) / 2 from fun _ ↦ by ring] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg β)
          ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ1))
    simpa only [mul_zero] using h1.const_mul M
  obtain ⟨t_β, ht_β⟩ := (htend.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 6))).exists_forall_of_atTop
  exact ⟨t_β, fun t ht ↦ (ht_β t ht).le⟩

private lemma mul_sqrt_eq_rpow_three_halves_adam {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [Real.zero_rpow]
  · have h := Real.rpow_add hp 1 ((1 : ℝ) / 2)
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h; rw [← h]; norm_num

private lemma rpow_three_halves_mul_sqrt_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) * Real.sqrt x = x ^ 2 := by
  rw [← mul_sqrt_eq_rpow_three_halves_adam hx, mul_assoc, Real.mul_self_sqrt hx, sq]

private lemma exists_time_ceLoss_le_target {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hη : AssLR1 η) (t₁ : ℕ)
    {L_target c_desc : ℝ} (hLt_pos : 0 < L_target) (hLt_le : L_target ≤ Real.log 2 / (n : ℝ))
    (hc_desc : 0 < c_desc) (hdec : ∀ t, t₁ ≤ t →
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - c_desc * η t * ceProxy data (W t)) :
    ∃ t₂ : ℕ, t₁ < t₂ ∧ ∑ s ∈ Finset.range t₂, η s ≤ ∑ s ∈ Finset.range t₁, η s + η 0 +
        (2 * ceLoss data (W t₁)) / (c_desc * L_target) ∧
      ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ L_target := by
  classical
  let R := (2 * ceLoss data (W t₁)) / (c_desc * L_target)
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη s).le
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg zero_le_two (ceLoss_nonneg data _)) (by positivity)
  have hex : ∃ t : ℕ, t₁ + 1 ≤ t ∧ R < ∑ s ∈ Finset.Ico t₁ t, η s := by
    by_contra! hno
    refine assLR1_not_summable hη (summable_of_sum_range_le
      (c := ∑ s ∈ Finset.range t₁, η s + R) hη_nn fun t ↦ ?_)
    rcases le_or_gt t t₁ with ht | ht
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
        fun _ _ _ ↦ hη_nn _).trans (by linarith)
    · rw [← Finset.sum_range_add_sum_Ico η ht.le]; linarith [hno t ht]
  let t₂ := Nat.find hex; have ht₂ := Nat.find_spec hex
  have hsum_range_le : ∑ s ∈ Finset.range t₂, η s ≤ ∑ s ∈ Finset.range t₁, η s + η 0 + R := by
    have hprev : ∑ s ∈ Finset.Ico t₁ (t₂ - 1), η s ≤ R := by
      rcases ht₂.1.eq_or_lt with h | _
      · simpa [show t₂ = t₁ + 1 from h.symm] using hR_nn
      · by_contra! h; exact Nat.find_min hex (by omega) ⟨by omega, h⟩
    rw [← Finset.sum_range_add_sum_Ico η (by omega : t₁ ≤ t₂),
      ← Nat.sub_add_cancel (by omega : 1 ≤ t₂), Finset.sum_Ico_succ_top (by omega : t₁ ≤ t₂ - 1)]
    linarith [assLR1_antitone hη (Nat.zero_le (t₂ - 1))]
  have hL_anti : ∀ a b, t₁ ≤ a → a ≤ b → ceLoss data (W b) ≤ ceLoss data (W a) := fun a b ha hb ↦
    Nat.le_induction le_rfl (fun b hb ih ↦ by
      have := mul_nonneg (mul_nonneg hc_desc.le (hη_nn b)) (ceProxy_nonneg data (W b))
      linarith [hdec b (ha.trans hb)]) b hb
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ := Finset.exists_min_image (Finset.Ico t₁ t₂)
    (fun s ↦ ceProxy data (W s)) ⟨t₁, Finset.mem_Ico.mpr ⟨le_rfl, ht₂.1⟩⟩
  have hts := Finset.mem_Ico.mp ht_star_mem
  have hG_star : ceProxy data (W t_star) ≤ L_target / 2 := by
    have hmin_mul : c_desc * ceProxy data (W t_star) * ∑ s ∈ Finset.Ico t₁ t₂, η s ≤
        ceLoss data (W t₁) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun s hs ↦ (mul_le_mul_of_nonneg_left
        (ht_star_min s hs) (mul_nonneg hc_desc.le (hη_nn s))).trans_eq' (by ring)).trans ?_
      exact (Finset.sum_le_sum fun s hs ↦ by linarith [hdec s (Finset.mem_Ico.mp hs).1]).trans
        ((sum_Ico_sub_adam (fun s ↦ ceLoss data (W s)) (by omega)).trans_le
          (by linarith [ceLoss_nonneg data (W t₂)]))
    have hlt := mul_lt_mul_of_pos_left ht₂.2 (mul_pos hc_desc (div_pos hLt_pos zero_lt_two))
    rw [show c_desc * (L_target / 2) * R = ceLoss data (W t₁) by
      dsimp only [R]; field_simp [hc_desc.ne', hLt_pos.ne']] at hlt
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hc_desc (lt_of_le_of_lt hR_nn ht₂.2))
  have hL2_le : L_target / 2 ≤ 1 / (2 * (n : ℝ)) := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h1 : Real.log 2 / (n : ℝ) / 2 ≤ 1 / (2 * (n : ℝ)) := by
      rw [div_div, mul_comm (n : ℝ) 2]
      exact div_le_div_of_nonneg_right hlog2 (by positivity)
    exact (div_le_div_of_nonneg_right hLt_le zero_le_two).trans h1
  exact ⟨t₂, ht₂.1, hsum_range_le, fun t ht ↦ (hL_anti t_star t hts.1 (hts.2.le.trans ht)).trans
    ((ceLoss_le_two_mul_ceProxy_of_ceProxy_le hn (hG_star.trans hL2_le)).trans (by linarith))⟩

private lemma adamTraj_entryMaxNorm_sub_init_le {data : Dataset n k d} {β₁ β₂ ω : ℝ}
    {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη_nn : ∀ s, 0 ≤ η s)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (t : ℕ) :
    Matrix.entryMaxNorm (W t - W 0) ≤ adamAlpha β₁ β₂ * ∑ s ∈ Finset.range t, η s := by
  induction t with
  | zero => simp [Matrix.entryMaxNorm_zero]
  | succ t ih =>
    rw [show W (t + 1) - W 0 = (W t - W 0) + (-(η t) • adamDir M V t) by
      rw [adamTraj_update_eq_sub_smul hAdam t, neg_smul, sub_eq_add_neg, sub_eq_add_neg]; abel,
      Finset.sum_range_succ, mul_add]
    refine (Matrix.entryMaxNorm_add_le _ _).trans (add_le_add ih ?_)
    rw [Matrix.entryMaxNorm_smul, abs_neg, abs_of_nonneg (hη_nn t), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (adamDir_entryMaxNorm_le hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω t) (hη_nn t)

private lemma abstract_adam_marginGap {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) {t_B : ℕ} (htB : 0 < t_B) {c_decay C_err Q_add C_w : ℝ}
    (hc_decay : 0 < c_decay) (hC_err : 0 ≤ C_err) (hQ_add : 0 ≤ Q_add)
    (hnorm : ∀ t, Matrix.entryMaxNorm (W t) ≤
      C_w * ∑ s ∈ Finset.range t_B, η s + ∑ s ∈ Finset.Ico t_B t, η s +
        Matrix.entryMaxNorm (W 0))
    (hloss_le : ∀ t, t_B ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    (hloss_exp : ∀ t, t_B ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-c_decay * ∑ s ∈ Finset.Ico t_B t, η s))
    (hmargin_lb : ∀ t, t_B ≤ t →
      maxMargin data MatrixNormKind.signGDNorm *
          ∑ s ∈ Finset.Ico t_B t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
          C_err * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) - Q_add ≤
        unnormMargin data (W t))
    (hsmall : ∀ s, t_B ≤ s → C_err * Real.sqrt (η s) ≤
      maxMargin data MatrixNormKind.signGDNorm / 4) :
    ∀ t, t_B < t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        16 * max 1 (max (2 * maxMargin data MatrixNormKind.signGDNorm)
            (maxMargin data MatrixNormKind.signGDNorm *
              (C_w + Matrix.entryMaxNorm (W 0) / η 0))) *
            ((∑ s ∈ Finset.Ico t_B t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t_B s, η τ)) +
              ∑ s ∈ Finset.range t_B, η s + Q_add) / ∑ s ∈ Finset.range t, η s +
          16 * (C_err * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) /
            ∑ s ∈ Finset.range t, η s := by
  intro t ht
  let nk := MatrixNormKind.signGDNorm
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  let γ := maxMargin data nk; let B₁ := ∑ s ∈ Finset.range t_B, η s
  let A := ∑ s ∈ Finset.Ico t_B t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t_B s, η τ)
  let Q₃ := ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2); let S₂ := ∑ s ∈ Finset.Ico t_B t, η s
  let S := ∑ s ∈ Finset.range t, η s; have hη_pos := assLR1_pos hη
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (hη_pos 0)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr htB))
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (hη_pos t_B)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_Ico.mpr ⟨le_rfl, ht⟩))
  have hS_split : S = B₁ + S₂ := (Finset.sum_range_add_sum_Ico η ht.le).symm
  have hS_pos : 0 < S := hS_split ▸ add_pos hB₁_pos hS₂_pos
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hη_nn s) (Real.exp_nonneg _)
  have hQ₃_nn : 0 ≤ Q₃ := Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (hη_nn s) _
  have hnorm_pos : 0 < Matrix.entryMaxNorm (W t) :=
    lt_of_le_of_ne (Matrix.entryMaxNorm_nonneg _) fun h0 ↦ by
      have hL_lt : ceLoss data (W t) < Real.log 2 / (n : ℝ) := (hloss_exp t ht.le).trans_lt
        (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by nlinarith)))
      have hWt0 : W t = 0 := (nk.eval_eq_zero_iff (W t)).mp
        (by simpa [nk, MatrixNormKind.signGDNorm_eval] using h0.symm)
      linarith [ceLoss_zero_ge_log_two data hn hk, hWt0 ▸ hL_lt]
  let M₀ := max (1 : ℝ) (max (2 * γ) (γ * (C_w + Matrix.entryMaxNorm (W 0) / η 0)))
  have hM₀_1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_2γ : 2 * γ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_W0 : γ * (C_w + Matrix.entryMaxNorm (W 0) / η 0) ≤ M₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hnorm_pos, ?_⟩
  have hmar_ub : unnormMargin data (W t) ≤ γ * Matrix.entryMaxNorm (W t) := by
    simpa only [nk, MatrixNormKind.signGDNorm_eval] using
      unnormMargin_le_maxMargin_mul data nk (W t) hn hk
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnorm_pos).mpr hmar_ub)), neg_sub]
  rcases le_or_gt S₂ (B₁ + 8 * Q_add / γ) with hcase | hcase
  · obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data (W t) hn hk
    have h1 : γ - unnormMargin data (W t) / Matrix.entryMaxNorm (W t) ≤ γ := by
      linarith [div_nonneg (heq ▸ logitDiff_nonneg_of_ceLoss_le hn (hloss_le t ht.le) i c hc)
        hnorm_pos.le]
    have hS_le : γ * S ≤ 2 * γ * B₁ + 8 * Q_add := by
      nlinarith [mul_div_cancel₀ (8 * Q_add) hγ.ne']
    have hnum_le : γ * S ≤ 16 * M₀ * (A + B₁ + Q_add) + 16 * (C_err * Q₃) := by
      nlinarith [mul_nonneg hC_err hQ₃_nn,
        mul_nonneg (zero_le_one.trans hM₀_1) (add_nonneg hA_nn hB₁_pos.le),
        mul_nonneg (zero_le_one.trans hM₀_1) hQ_add]
    rw [← add_div]; exact h1.trans ((le_div_iff₀ hS_pos).mpr hnum_le)
  · have hL_pos : ∀ s, 0 < ceLoss data (W s) := fun s ↦
      lt_of_lt_of_le (ceProxy_pos data (W s) hn hk) (ceProxy_le_ceLoss data (W s))
    have hrat1 : ∀ s, t_B ≤ s → 1 / 2 ≤ ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦
      (le_div_iff₀ (hL_pos s)).mpr
        (by linarith [ceLoss_le_two_mul_ceProxy_of_ceLoss_le hn (hloss_le s hs)])
    have hrat2 : ∀ s, t_B ≤ s → 1 - Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t_B s, η τ) ≤
        ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦ by
      have h1 := (mul_le_mul_of_nonneg_left (hloss_exp s hs) (Nat.cast_nonneg n)).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
      have h2 := mul_le_of_le_one_left (Real.exp_nonneg (-c_decay * ∑ τ ∈ Finset.Ico t_B s, η τ))
        (by linarith [Real.log_le_sub_one_of_pos zero_lt_two] : Real.log 2 / 2 ≤ 1)
      linarith [(ceProxy_div_ceLoss_bounds (hL_pos s)).1]
    have hnorm_ge : S / 16 ≤ Matrix.entryMaxNorm (W t) := by
      have hsum : (γ / 4) * S₂ ≤ γ * ∑ s ∈ Finset.Ico t_B t, η s *
          (ceProxy data (W s) / ceLoss data (W s)) - C_err * Q₃ := by
        dsimp only [S₂, Q₃]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hg := (Finset.mem_Ico.mp hs).1
        have hrpow : (η s) ^ ((3 : ℝ) / 2) = η s * Real.sqrt (η s) :=
          (mul_sqrt_eq_rpow_three_halves_adam (hη_nn s)).symm
        linarith [mul_le_mul_of_nonneg_left (hrat1 s hg) (mul_nonneg hγ.le (hη_nn s)),
          mul_le_mul_of_nonneg_right (hsmall s hg) (hη_nn s),
          show C_err * (η s) ^ ((3 : ℝ) / 2) = (C_err * Real.sqrt (η s)) * η s by
            rw [hrpow]; ring]
      have hQ8 : Q_add < (γ / 8) * (S₂ - B₁) := by
        have h1 : 8 * Q_add / γ < S₂ - B₁ := by linarith
        nlinarith [mul_div_cancel₀ (8 * Q_add) hγ.ne']
      have hB1_lt : B₁ < S₂ := by
        have h8Q : 0 ≤ 8 * Q_add / γ := div_nonneg (mul_nonneg (by norm_num) hQ_add) hγ.le
        nlinarith
      have hS2_ge : S < 2 * S₂ := by linarith
      have hQ_le : Q_add ≤ (γ / 8) * S₂ := by nlinarith
      have hq : (γ / 8) * S₂ ≤ unnormMargin data (W t) := by
        dsimp only [γ, nk, S₂, Q₃] at hsum hQ_le ⊢
        linarith [hmargin_lb t ht.le]
      have hlt_S : γ * (S / 16) < (γ / 8) * S₂ := by
        calc γ * (S / 16) = (γ / 16) * S := by ring
          _ < (γ / 16) * (2 * S₂) := mul_lt_mul_of_pos_left hS2_ge (by positivity)
          _ = (γ / 8) * S₂ := by ring
      exact le_of_mul_le_mul_left (hlt_S.le.trans (hq.trans hmar_ub)) hγ
    have hmargin_sharp : γ * S₂ - γ * A - C_err * Q₃ - Q_add ≤ unnormMargin data (W t) := by
      have hsum : S₂ - A ≤
          ∑ s ∈ Finset.Ico t_B t, η s * (ceProxy data (W s) / ceLoss data (W s)) := by
        dsimp only [S₂, A]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun s hs ↦ ?_
        linarith [mul_le_mul_of_nonneg_left (hrat2 s (Finset.mem_Ico.mp hs).1) (hη_nn s)]
      dsimp only [S₂, A, Q₃] at hsum ⊢; nlinarith [hmargin_lb t ht.le]
    have hW0_le : Matrix.entryMaxNorm (W 0) ≤ (Matrix.entryMaxNorm (W 0) / η 0) * B₁ :=
      (le_of_eq (by field_simp [(hη_pos 0).ne'])).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr htB))
        (div_nonneg (Matrix.entryMaxNorm_nonneg (W 0)) (hη_pos 0).le))
    have hnum_le : γ * Matrix.entryMaxNorm (W t) - unnormMargin data (W t) ≤
        M₀ * (A + B₁ + Q_add) + C_err * Q₃ := by
      have hnt := hnorm t
      dsimp only [B₁, S₂] at hnt ⊢
      have hB₁_bd : γ * C_w * B₁ + γ * Matrix.entryMaxNorm (W 0) ≤ M₀ * B₁ := calc
        γ * C_w * B₁ + γ * Matrix.entryMaxNorm (W 0)
            ≤ γ * C_w * B₁ + γ * ((Matrix.entryMaxNorm (W 0) / η 0) * B₁) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hW0_le hγ.le)
        _ = (γ * (C_w + Matrix.entryMaxNorm (W 0) / η 0)) * B₁ := by ring
        _ ≤ M₀ * B₁ := mul_le_mul_of_nonneg_right hM₀_W0 hB₁_pos.le
      nlinarith [hM₀_1, hM₀_2γ, hA_nn, hB₁_pos.le, hQ_add]
    rw [show γ - unnormMargin data (W t) / Matrix.entryMaxNorm (W t) =
        (γ * Matrix.entryMaxNorm (W t) - unnormMargin data (W t)) /
          Matrix.entryMaxNorm (W t) by field_simp [hnorm_pos.ne']]
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hnorm_ge).trans_eq ?_
    dsimp only [γ, nk, M₀, A, B₁, Q₃, S]; field_simp [hS_pos.ne']

end AdamRatesInfra

/-! ### 2. General Adam Margin-Gap Convergence Theorem (`thm:adam`) -/

section AdamConvergenceThm

variable {n k d : ℕ}

private lemma adam_marginGap_from_t1 {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη1 : AssLR1 η) (hη2 : AssLR2 η) (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀_base : ℕ) (C C_L C_err₀ : ℝ), 0 < C ∧ 0 < C_L ∧ 0 < C_err₀ ∧
      ∀ t₁ : ℕ, t₀_base ≤ t₁ →
        (∀ t, t₁ ≤ t → C_err₀ * (d : ℝ) * Real.sqrt (η t) ≤
          maxMargin data MatrixNormKind.signGDNorm / 6) →
        ∃ t₂ t_B : ℕ, t₁ < t₂ ∧ t_B = max t₂ (Nat.ceil (Real.log (1 / ω)) + 1) ∧
          ∑ s ∈ Finset.range t₂, η s ≤
            C_L * (n : ℝ) * (ceLoss data (W 0) + ∑ s ∈ Finset.range t₁, η s + 1) ∧
          ∀ t, t_B < t → 0 < Matrix.entryMaxNorm (W t) ∧
            |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
                maxMargin data MatrixNormKind.signGDNorm| ≤
              C * ((∑ s ∈ Finset.Ico t_B t,
                  η s * Real.exp (-(maxMargin data MatrixNormKind.signGDNorm / 4) *
                    ∑ τ ∈ Finset.Ico t_B s, η τ)) +
                ∑ s ∈ Finset.range t_B, η s +
                (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) /
                ∑ s ∈ Finset.range t, η s := by
  have hγ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  have hB_pos := assDataBound_pos hB
  have hη_anti := assLR1_antitone hη1
  have hη_pos := assLR1_pos hη1
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  let γ := maxMargin data MatrixNormKind.signGDNorm
  obtain ⟨t₀M, t₀V, c₂M, c₂V, _, _, hc₂M, hc₂V, hrec⟩ :=
    adam_descent_recursion hn hk hsep hB hη_anti hη_nn hη2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  obtain ⟨t₀V', c₂V', _, hc₂V', hV_sq⟩ :=
    adam_second_moment_sq_bound hk hB hη_nn hη2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  let α_M := B * (1 - β₁) * c₂M
  let α_V := B * Real.sqrt ((1 - β₂) * c₂V)
  let α_V' := B * Real.sqrt ((1 - β₂) * c₂V')
  let α_a4 := 4 / Real.sqrt (1 - β₂)
  let α_a5 := 12 * α_V / (1 - β₂)
  let α_a6 := 6 * α_M / Real.sqrt (1 - β₂) +
    2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)
  have h1β2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hαM : 0 ≤ α_M := mul_nonneg (mul_nonneg hB_pos.le (sub_nonneg.mpr (hβ₁₂.trans_lt hβ₂1).le))
    hc₂M.le
  have hαV : 0 ≤ α_V := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
  have hα4 : 0 < α_a4 := by dsimp [α_a4]; positivity
  have hα5 : 0 ≤ α_a5 := by dsimp [α_a5]; positivity
  have hα6 : 0 < α_a6 := by
    dsimp [α_a6]
    have hα_pos := adamAlpha_pos hβ₁0 hβ₁₂ hβ₂0 hβ₂1
    exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (by norm_num) hαM) (Real.sqrt_nonneg _))
      (mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hα_pos)) (sq_pos_of_pos hB_pos))
        (Real.exp_pos _))
  let C_err₀ := α_a5 + α_a6 * Real.sqrt (η 0)
  have hC_err₀ : 0 < C_err₀ := add_pos_of_nonneg_of_pos hα5 (mul_pos hα6 (Real.sqrt_pos.mpr
    (hη_pos 0)))
  obtain ⟨t_β, ht_β⟩ := exists_t_beta_small_adam α_a4 hβ₂0 hβ₂1
  let L_target := min (Real.log 2 / (n : ℝ)) (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0))
  have hL_target_pos : 0 < L_target := lt_min
    (div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hn))
    (div_pos one_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
      (mul_pos zero_lt_four (sq_pos_of_pos hB_pos))
      (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) (hη_nn 0)))))
  have hL_target_le : L_target ≤ Real.log 2 / (n : ℝ) := min_le_left _ _
  have hL_target_V : L_target ≤ 1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0) := min_le_right _ _
  let C_w := max (1 : ℝ) (adamWeightConst β₁ β₂)
  let M_b := 16 * max 1 (max (2 * γ)
    (γ * (C_w + Matrix.entryMaxNorm (W 0) / η 0)))
  have hsq1 : Real.sqrt β₂ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ₂1)
  let C_fin := max (M_b * (1 + α_a4 * γ / (1 - Real.sqrt β₂))) (16 * C_err₀)
  let invL_const := 1 / Real.log 2 + Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0)
  let C_L := max 1 (η 0) + (4 / γ) * invL_const * max 1 (2 * B * adamAlpha β₁ β₂)
  refine ⟨max (max t₀M t₀V) (max (adamTA β₂) (max t_β t₀V')), C_fin, C_L, C_err₀,
    lt_of_lt_of_le (by positivity) (le_max_right _ _),
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity),
    hC_err₀, fun t₁ ht₁ hdt ↦ ?_⟩
  have hdec_t₁ : ∀ t, t₁ ≤ t → ceLoss data (W (t + 1)) ≤
      ceLoss data (W t) - (γ / 2) * η t * ceProxy data (W t) := fun t ht ↦ by
    have ht_rec : max (max t₀M t₀V) (adamTA β₂) ≤ t := by
      have h1 := ht₁.trans ht
      exact max_le (le_trans (le_max_left _ _) h1)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1)
    have hrec_t := hrec t ht_rec
    have htβ : t_β ≤ t := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)).trans (ht₁.trans ht)
    have h1 : α_a4 * β₂ ^ ((t : ℝ) / 2) * γ ≤ γ / 6 :=
      (mul_le_mul_of_nonneg_right (ht_β t htβ) hγ.le).trans_eq (by ring)
    have hdt_t := hdt t ht
    have h2 : α_a5 * (d : ℝ) * (η t) ^ ((3 : ℝ) / 2) ≤ (γ / 6) * η t := by
      have hr : (η t) ^ ((3 : ℝ) / 2) = η t * Real.sqrt (η t) :=
        (mul_sqrt_eq_rpow_three_halves_adam (hη_nn t)).symm
      have hle : α_a5 * (d : ℝ) * Real.sqrt (η t) ≤ C_err₀ * (d : ℝ) * Real.sqrt (η t) := by
        have hce : α_a5 ≤ C_err₀ := le_add_of_nonneg_right (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hce (Nat.cast_nonneg d))
          (Real.sqrt_nonneg _)
      rw [hr]
      calc α_a5 * (d : ℝ) * (η t * Real.sqrt (η t))
          = (α_a5 * (d : ℝ) * Real.sqrt (η t)) * η t := by ring
        _ ≤ (C_err₀ * (d : ℝ) * Real.sqrt (η t)) * η t :=
            mul_le_mul_of_nonneg_right hle (hη_nn t)
        _ ≤ (γ / 6) * η t := mul_le_mul_of_nonneg_right hdt_t (hη_nn t)
    have h3 : α_a6 * (d : ℝ) * (η t) ^ 2 ≤ (γ / 6) * η t := by
      have hle : α_a6 * Real.sqrt (η 0) * (d : ℝ) * Real.sqrt (η t) ≤
          C_err₀ * (d : ℝ) * Real.sqrt (η t) := by
        have hce : α_a6 * Real.sqrt (η 0) ≤ C_err₀ := le_add_of_nonneg_left hα5
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hce (Nat.cast_nonneg d))
          (Real.sqrt_nonneg _)
      have hsq : (η t) ^ 2 = η t * Real.sqrt (η t) * Real.sqrt (η t) := by
        rw [mul_assoc, Real.mul_self_sqrt (hη_nn t), sq]
      have hrt : Real.sqrt (η t) ≤ Real.sqrt (η 0) :=
        Real.sqrt_le_sqrt (hη_anti (Nat.zero_le t))
      calc α_a6 * (d : ℝ) * (η t) ^ 2
          = α_a6 * Real.sqrt (η t) * (d : ℝ) * Real.sqrt (η t) * η t := by rw [hsq]; ring
        _ ≤ α_a6 * Real.sqrt (η 0) * (d : ℝ) * Real.sqrt (η t) * η t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrt hα6.le) (Nat.cast_nonneg d))
              (Real.sqrt_nonneg _)) (hη_nn t)
        _ ≤ (C_err₀ * (d : ℝ) * Real.sqrt (η t)) * η t := mul_le_mul_of_nonneg_right hle (hη_nn t)
        _ ≤ (γ / 6) * η t := mul_le_mul_of_nonneg_right hdt_t (hη_nn t)
    have hηG := mul_nonneg (hη_nn t) (ceProxy_nonneg data (W t))
    dsimp only [γ, α_M, α_V, α_a4, α_a5, α_a6] at hrec_t h1 h2 h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 hηG, mul_le_mul_of_nonneg_right h2
      (ceProxy_nonneg data (W t)), mul_le_mul_of_nonneg_right h3 (ceProxy_nonneg data (W t))]
  obtain ⟨t₂, ht₁₂, hsum_t₂, hloss_t₂⟩ := exists_time_ceLoss_le_target hn hη1 t₁
    hL_target_pos hL_target_le (by positivity : 0 < γ / 2) hdec_t₁
  let t_B := max t₂ (Nat.ceil (Real.log (1 / ω)) + 1)
  have htB_pos : 0 < t_B := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have ht₂B : t₂ ≤ t_B := le_max_left _ _
  have ht₁B : t₁ ≤ t_B := ht₁₂.le.trans ht₂B
  have hloss_B : ∀ t, t_B ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ) := fun t ht ↦
    (hloss_t₂ t (ht₂B.trans ht)).trans hL_target_le
  have hloss_V : ∀ t, t_B ≤ t →
      ceLoss data (W t) ≤ 1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0) := fun t ht ↦
    (hloss_t₂ t (ht₂B.trans ht)).trans hL_target_V
  have hloss_exp : ∀ t, t_B ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(γ / 4) * ∑ s ∈ Finset.Ico t_B t, η s) := fun t ht ↦
    (ceLoss_le_exp_of_descent hn (by positivity : 0 ≤ γ / 2) hη_nn hloss_B
      (fun s hs ↦ hdec_t₁ s (ht₁B.trans hs)) ht).trans_eq (by ring_nf)
  have ht_recB : max (max t₀M t₀V) (adamTA β₂) ≤ t_B :=
    (max_le (le_trans (le_max_left _ _) ht₁)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht₁)).trans ht₁B
  have ht₀V'_B : t₀V' ≤ t_B :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans
      (ht₁.trans ht₁B)
  have htB_log : Real.log (1 / ω) < (t_B : ℝ) := by
    have h1 : Real.log (1 / ω) < (Nat.ceil (Real.log (1 / ω)) + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (Real.log (1 / ω))]
    exact h1.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hnorm_B : ∀ t, Matrix.entryMaxNorm (W t) ≤
      C_w * ∑ s ∈ Finset.range t_B, η s + ∑ s ∈ Finset.Ico t_B t, η s +
        Matrix.entryMaxNorm (W 0) := fun t ↦ by
    have hwc := adam_weight_entryMaxNorm_le hn hk hsep hB hη_anti hη_pos hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω
      hAdam hc₂V' hV_sq ht₀V'_B htB_log hloss_V t
    have hS0 : 0 ≤ ∑ s ∈ Finset.range t_B, η s := Finset.sum_nonneg fun _ _ ↦ hη_nn _
    exact hwc.trans (by nlinarith [le_max_right (1 : ℝ) (adamWeightConst β₁ β₂)])
  have hmargin_B : ∀ t, t_B ≤ t →
      γ * ∑ s ∈ Finset.Ico t_B t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
          (C_err₀ * (d : ℝ)) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) -
          α_a4 * γ * η 0 / (1 - Real.sqrt β₂) ≤
        unnormMargin data (W t) := fun t ht ↦ by
    have hum := adam_unnormMargin hn hk hsep hη_anti hη_nn hβ₂0 hβ₂1 ht_recB hαM hαV
      (fun s hs ↦ hrec s hs) hloss_B ht
    have hsum_sq : ∑ s ∈ Finset.Ico t_B t, (η s) ^ 2 ≤
        Real.sqrt (η 0) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← rpow_three_halves_mul_sqrt_eq_sq (hη_nn s), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hη_anti (Nat.zero_le s)))
        (Real.rpow_nonneg (hη_nn s) _)
    have hsplit_err : α_a5 * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) +
          α_a6 * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ 2 ≤
        C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg hα6.le (Nat.cast_nonneg d))
      dsimp only [C_err₀]; linarith
    dsimp only [γ, α_M, α_V, α_a4, α_a5, α_a6] at hum hsplit_err ⊢; linarith
  have hQ_nn : 0 ≤ α_a4 * γ * η 0 / (1 - Real.sqrt β₂) :=
    div_nonneg (mul_nonneg (mul_nonneg hα4.le hγ.le) (hη_nn 0)) (sub_pos.mpr hsq1).le
  have hsmall_B : ∀ s, t_B ≤ s → C_err₀ * (d : ℝ) * Real.sqrt (η s) ≤ γ / 4 := fun s hs ↦
    (hdt s (ht₁B.trans hs)).trans (by linarith [hγ])
  have hgap := abstract_adam_marginGap hn hk hsep hη1 htB_pos (by positivity : 0 < γ / 4)
    (mul_nonneg hC_err₀.le (Nat.cast_nonneg d)) hQ_nn hnorm_B hloss_B
    hloss_exp hmargin_B hsmall_B
  have hrange_t₂ : ∑ s ∈ Finset.range t₂, η s ≤
      C_L * (n : ℝ) * (ceLoss data (W 0) + ∑ s ∈ Finset.range t₁, η s + 1) := by
    let S₁ := ∑ s ∈ Finset.range t₁, η s
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ hη_nn _
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hWt₁ : ceLoss data (W t₁) ≤ ceLoss data (W 0) + 2 * B * adamAlpha β₁ β₂ * S₁ := by
      have hsub := abs_ceLoss_sub_le hB MatrixNormKind.signGDNorm (W t₁) (W 0)
      rw [MatrixNormKind.signGDNorm_eval] at hsub
      have hwn := adamTraj_entryMaxNorm_sub_init_le hη_nn hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam t₁
      nlinarith [le_abs_self (ceLoss data (W t₁) - ceLoss data (W 0)), hB_pos.le]
    have hinvL : 1 / L_target ≤ invL_const * (n : ℝ) := by
      have h1 : 1 / (Real.log 2 / (n : ℝ)) = (1 / Real.log 2) * (n : ℝ) := by
        rw [one_div_div, div_eq_mul_inv, one_div, mul_comm]
      have h2 : 1 / (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0)) ≤
          Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0) * (n : ℝ) := by
        rw [one_div_one_div]
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hn1
      have hD'_pos : 0 < 4 * B ^ 2 + 4 * α_V' ^ 2 * η 0 :=
        add_pos_of_pos_of_nonneg (mul_pos zero_lt_four (sq_pos_of_pos hB_pos))
          (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) (hη_nn 0))
      have hmax : 1 / L_target = max (1 / (Real.log 2 / (n : ℝ)))
          (1 / (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0))) := by
        dsimp only [L_target]
        rcases le_total (Real.log 2 / (n : ℝ)) (1 / Real.sqrt (4 * B ^ 2 + 4 * α_V' ^ 2 * η 0))
          with h | h
        · rw [min_eq_left h, max_eq_left]
          exact one_div_le_one_div_of_le (div_pos (Real.log_pos one_lt_two)
            (Nat.cast_pos.mpr hn)) h
        · rw [min_eq_right h, max_eq_right]
          exact one_div_le_one_div_of_le (div_pos one_pos (Real.sqrt_pos.mpr hD'_pos)) h
      rw [hmax, max_le_iff]
      refine ⟨h1 ▸ mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        (Nat.cast_nonneg n),
        h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (Nat.cast_nonneg n))⟩
    have hfrac : (2 * ceLoss data (W t₁)) / ((γ / 2) * L_target) ≤
        ((4 / γ) * invL_const * max 1 (2 * B * adamAlpha β₁ β₂)) * (n : ℝ) *
          (ceLoss data (W 0) + S₁ + 1) := by
      have hnum : ceLoss data (W t₁) ≤
          max 1 (2 * B * adamAlpha β₁ β₂) * (ceLoss data (W 0) + S₁ + 1) := by
        have h1 : 1 ≤ max 1 (2 * B * adamAlpha β₁ β₂) := le_max_left _ _
        have h2 : 2 * B * adamAlpha β₁ β₂ ≤ max 1 (2 * B * adamAlpha β₁ β₂) := le_max_right _ _
        calc ceLoss data (W t₁)
            ≤ ceLoss data (W 0) + (2 * B * adamAlpha β₁ β₂) * S₁ := hWt₁
          _ ≤ 1 * ceLoss data (W 0) + (2 * B * adamAlpha β₁ β₂) * S₁ + 1 * 1 := by linarith
          _ ≤ max 1 (2 * B * adamAlpha β₁ β₂) * ceLoss data (W 0) +
                max 1 (2 * B * adamAlpha β₁ β₂) * S₁ +
                max 1 (2 * B * adamAlpha β₁ β₂) * 1 :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (ceLoss_nonneg data (W 0)))
                (mul_le_mul_of_nonneg_right h2 hS₁_nn)) (mul_le_mul_of_nonneg_right h1 zero_le_one)
          _ = max 1 (2 * B * adamAlpha β₁ β₂) * (ceLoss data (W 0) + S₁ + 1) := by ring
      have heq : (2 * ceLoss data (W t₁)) / ((γ / 2) * L_target) =
          (4 / γ) * (1 / L_target) * ceLoss data (W t₁) := by
        have hγ0 : γ ≠ 0 := hγ.ne'
        have hL0 : L_target ≠ 0 := hL_target_pos.ne'
        field_simp [hγ0, hL0]; ring
      rw [heq]
      calc (4 / γ) * (1 / L_target) * ceLoss data (W t₁)
          ≤ (4 / γ) * (invL_const * (n : ℝ)) *
              (max 1 (2 * B * adamAlpha β₁ β₂) * (ceLoss data (W 0) + S₁ + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinvL (by positivity)) hnum
              (ceLoss_nonneg data (W t₁)) (by positivity)
        _ = _ := by ring
    have hpre : S₁ + η 0 ≤ max 1 (η 0) * (n : ℝ) * (ceLoss data (W 0) + S₁ + 1) := by
      have h1 : S₁ + η 0 ≤ max 1 (η 0) * (ceLoss data (W 0) + S₁ + 1) := by
        have hm1 : 1 ≤ max 1 (η 0) := le_max_left _ _
        have hm2 : η 0 ≤ max 1 (η 0) := le_max_right _ _
        have hce := mul_nonneg (zero_le_one.trans hm1) (ceLoss_nonneg data (W 0))
        calc S₁ + η 0 ≤ 0 + 1 * S₁ + max 1 (η 0) * 1 := by linarith
          _ ≤ max 1 (η 0) * ceLoss data (W 0) + max 1 (η 0) * S₁ + max 1 (η 0) * 1 :=
              add_le_add (add_le_add hce (mul_le_mul_of_nonneg_right hm1 hS₁_nn)) le_rfl
          _ = max 1 (η 0) * (ceLoss data (W 0) + S₁ + 1) := by ring
      exact h1.trans ((le_mul_of_one_le_right (mul_nonneg (by positivity)
        (by linarith [ceLoss_nonneg data (W 0)])) hn1).trans_eq (by ring))
    exact hsum_t₂.trans ((add_le_add hpre hfrac).trans_eq (by dsimp only [C_L]; ring))
  refine ⟨t₂, t_B, ht₁₂, rfl, hrange_t₂, fun t ht ↦ ?_⟩
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht
  refine ⟨hnorm_pos, hbd.trans ?_⟩
  have hη0_le : η 0 ≤ ∑ s ∈ Finset.range t_B, η s :=
    Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr htB_pos)
  have hQ_le : α_a4 * γ * η 0 / (1 - Real.sqrt β₂) ≤
      (α_a4 * γ / (1 - Real.sqrt β₂)) * ∑ s ∈ Finset.range t_B, η s :=
    (mul_le_mul_of_nonneg_left hη0_le (div_nonneg (mul_nonneg hα4.le hγ.le)
      (sub_pos.mpr hsq1).le)).trans_eq' (by ring)
  have hS_pos : 0 < ∑ s ∈ Finset.range t, η s := lt_of_lt_of_le (hη_pos 0)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr (htB_pos.trans ht)))
  have hA_nn : 0 ≤ ∑ s ∈ Finset.Ico t_B t,
      η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hη_nn _) (Real.exp_nonneg _)
  have hB₁_nn : 0 ≤ ∑ s ∈ Finset.range t_B, η s := Finset.sum_nonneg fun _ _ ↦ hη_nn _
  have hQ₃_nn : 0 ≤ (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hη_nn _) _)
  have hnum_le : M_b * ((∑ s ∈ Finset.Ico t_B t,
          η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ)) +
          ∑ s ∈ Finset.range t_B, η s + α_a4 * γ * η 0 / (1 - Real.sqrt β₂)) +
        16 * (C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) ≤
      C_fin * ((∑ s ∈ Finset.Ico t_B t,
          η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ)) +
          ∑ s ∈ Finset.range t_B, η s +
          (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) := by
    have hM1 : M_b * (1 + α_a4 * γ / (1 - Real.sqrt β₂)) ≤ C_fin := le_max_left _ _
    have hM2 : M_b ≤ M_b * (1 + α_a4 * γ / (1 - Real.sqrt β₂)) :=
      le_mul_of_one_le_right (by dsimp [M_b]; positivity) (by
        have := div_nonneg (mul_nonneg hα4.le hγ.le) (sub_pos.mpr hsq1).le; linarith)
    have hM_le : M_b ≤ C_fin := hM2.trans hM1
    have hCerr : 16 * C_err₀ ≤ C_fin := le_max_right _ _
    have hMb_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
    have hA' := mul_le_mul_of_nonneg_right hM_le hA_nn
    have hB' : M_b * (∑ s ∈ Finset.range t_B, η s + α_a4 * γ * η 0 / (1 - Real.sqrt β₂)) ≤
        C_fin * ∑ s ∈ Finset.range t_B, η s := by
      calc M_b * (∑ s ∈ Finset.range t_B, η s + α_a4 * γ * η 0 / (1 - Real.sqrt β₂))
          ≤ M_b * (∑ s ∈ Finset.range t_B, η s +
              (α_a4 * γ / (1 - Real.sqrt β₂)) * ∑ s ∈ Finset.range t_B, η s) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hQ_le) hMb_nn
        _ = M_b * (1 + α_a4 * γ / (1 - Real.sqrt β₂)) * ∑ s ∈ Finset.range t_B, η s := by ring
        _ ≤ C_fin * ∑ s ∈ Finset.range t_B, η s := mul_le_mul_of_nonneg_right hM1 hB₁_nn
    have hQ' : 16 * (C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) ≤
        C_fin * ((d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) := by
      calc 16 * (C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2))
          = (16 * C_err₀) * ((d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ C_fin * ((d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hCerr hQ₃_nn
    calc M_b * ((∑ s ∈ Finset.Ico t_B t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ)) +
            ∑ s ∈ Finset.range t_B, η s + α_a4 * γ * η 0 / (1 - Real.sqrt β₂)) +
          16 * (C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2))
        = M_b * ∑ s ∈ Finset.Ico t_B t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ) +
          M_b * (∑ s ∈ Finset.range t_B, η s + α_a4 * γ * η 0 / (1 - Real.sqrt β₂)) +
          16 * (C_err₀ * (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ C_fin * ∑ s ∈ Finset.Ico t_B t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ) +
          C_fin * ∑ s ∈ Finset.range t_B, η s +
          C_fin * ((d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) :=
          add_le_add (add_le_add hA' hB') hQ'
      _ = C_fin * ((∑ s ∈ Finset.Ico t_B t,
            η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ)) +
            ∑ s ∈ Finset.range t_B, η s +
            (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) :=
          by ring
  rw [← add_div]; simpa only [M_b] using div_le_div_of_nonneg_right hnum_le hS_pos.le

/-- General Adam margin-gap convergence theorem (`thm:adam`, `main.tex:2090-2098`). -/
theorem adam_marginGap_general {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη1 : AssLR1 η) (hη2 : AssLR2 η) (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t_B : ℕ) (C : ℝ), 0 < C ∧ ∀ t, t_B < t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        C * ((∑ s ∈ Finset.Ico t_B t,
              η s * Real.exp (-(maxMargin data MatrixNormKind.signGDNorm / 4) *
                ∑ τ ∈ Finset.Ico t_B s, η τ)) +
            ∑ s ∈ Finset.range t_B, η s +
            (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2)) /
          ∑ s ∈ Finset.range t, η s := by
  obtain ⟨t₀_base, C, _, C_err₀, hC, _, hC_err₀, hrun⟩ :=
    adam_marginGap_from_t1 hn hk hsep hη1 hη2 hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  have hγ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  have htend : Filter.Tendsto (fun t ↦ C_err₀ * (d : ℝ) * Real.sqrt (η t))
      Filter.atTop (nhds 0) := by
    have hrt : Filter.Tendsto (fun t ↦ Real.sqrt (η t)) Filter.atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (assLR1_tendsto hη1)
    simpa only [mul_zero] using hrt.const_mul (C_err₀ * (d : ℝ))
  obtain ⟨t_s, ht_s⟩ := (htend.eventually (gt_mem_nhds
    (by positivity : 0 < maxMargin data MatrixNormKind.signGDNorm / 6))).exists_forall_of_atTop
  obtain ⟨_, t_B, _, _, _, hgap⟩ := hrun (max t₀_base t_s) (le_max_left _ _)
    fun t ht ↦ (ht_s t ((le_max_right _ _).trans ht)).le
  exact ⟨t_B, C, hC, hgap⟩

end AdamConvergenceThm

/-! ### 3. Polynomial Learning-Rate Regimes (`cor:adam`, `main.tex:2133-2149`) -/

section AdamRates

variable {n k d : ℕ}

private lemma powerLR_rpow_three_halves_eq {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (s : ℕ) :
    (powerLR c a s) ^ ((3 : ℝ) / 2) = (powerLR (c ^ ((3 : ℝ) / 4)) ((3 / 4) * a) s) ^ 2 := by
  have hs : 0 < (s : ℝ) + 2 := by positivity
  rw [powerLR_def, powerLR_def, div_pow, Real.div_rpow hc (Real.rpow_nonneg hs.le a)]
  have hc' : (c ^ ((3 : ℝ) / 4)) ^ 2 = c ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (c ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hc]; norm_num
  have hd' : (((s : ℝ) + 2) ^ ((3 / 4) * a)) ^ 2 = ((s : ℝ) + 2) ^ (a * ((3 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast (((s : ℝ) + 2) ^ ((3 / 4) * a)) 2, ← Real.rpow_mul hs.le]
    congr 1; push_cast; ring
  rw [hc', hd', ← Real.rpow_mul hs.le]

private lemma sum_powerLR_rpow_three_halves_le_lt {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 2 / 3)
    {c : ℝ} (hc : 0 ≤ c) (M : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ ((3 : ℝ) / 2) ≤
      (c ^ ((3 : ℝ) / 2) * 2 ^ (1 - 3 * a / 2) / (1 - 3 * a / 2)) *
        (t : ℝ) ^ (1 - 3 * a / 2) := by
  simp_rw [powerLR_rpow_three_halves_eq hc a]
  have h1 : (c ^ ((3 : ℝ) / 4)) ^ 2 = c ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (c ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hc]; norm_num
  have h2 : 2 * ((3 / 4) * a) = 3 * a / 2 := by ring
  simpa only [h1, h2] using sum_powerLR_sq_le_lt_half (by linarith : 0 ≤ (3 / 4) * a)
    (by linarith : (3 / 4) * a < 1 / 2) (c ^ ((3 : ℝ) / 4)) M ht

private lemma sum_powerLR_rpow_three_halves_le_eq {c : ℝ} (hc : 0 ≤ c) (M : ℕ) {t : ℕ}
    (ht : 2 ≤ t) :
    ∑ s ∈ Finset.Ico M t, (powerLR c (2 / 3) s) ^ ((3 : ℝ) / 2) ≤
      2 * c ^ ((3 : ℝ) / 2) * Real.log (t : ℝ) := by
  have h1 : (c ^ ((3 : ℝ) / 4)) ^ 2 = c ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (c ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hc]; norm_num
  have ha : (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 := by norm_num
  simp_rw [powerLR_rpow_three_halves_eq hc (2 / 3), ha]
  simpa only [h1] using sum_powerLR_sq_le_eq_half (c ^ ((3 : ℝ) / 4)) M ht

private lemma sum_powerLR_rpow_three_halves_le_gt {a : ℝ} (ha : 2 / 3 < a) {c : ℝ} (hc : 0 ≤ c)
    (M t : ℕ) :
    ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ ((3 : ℝ) / 2) ≤
      c ^ ((3 : ℝ) / 2) / (3 * a / 2 - 1) := by
  simp_rw [powerLR_rpow_three_halves_eq hc a]
  have h1 : (c ^ ((3 : ℝ) / 4)) ^ 2 = c ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (c ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hc]; norm_num
  have h2 : 2 * ((3 / 4) * a) - 1 = 3 * a / 2 - 1 := by ring
  simpa only [h1, h2] using
    sum_powerLR_sq_le_gt_half (by linarith : 1 / 2 < (3 / 4) * a) (c ^ ((3 : ℝ) / 4)) M t

private lemma sum_range_max_le {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) (p q : ℕ) :
    ∑ s ∈ Finset.range (max p q), f s ≤ ∑ s ∈ Finset.range p, f s + ∑ s ∈ Finset.range q, f s := by
  have hp := Finset.sum_nonneg (s := Finset.range p) fun s _ ↦ hf s
  have hq := Finset.sum_nonneg (s := Finset.range q) fun s _ ↦ hf s
  rcases le_total p q with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma sqrt_powerLR_le_of_ceil_le {c a K : ℝ} (hc : 0 < c) (ha : 0 < a) (hKp : 0 < K)
    {t : ℕ} (ht : Nat.ceil (K ^ (2 / a)) ≤ t) :
    Real.sqrt (powerLR c a t) ≤ Real.sqrt c / K := by
  have ht_ge : K ^ (2 / a) ≤ (t : ℝ) + 2 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (K ^ (2 / a)) ≤ t + 2))
  have hrpow : K ≤ ((t : ℝ) + 2) ^ (a / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hKp.le _) ht_ge (by positivity : 0 ≤ a / 2)
    rwa [← Real.rpow_mul hKp.le, show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'],
      Real.rpow_one] at h
  have hsqrt_pow : Real.sqrt (((t : ℝ) + 2) ^ a) = ((t : ℝ) + 2) ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (t : ℝ) + 2)]
    congr 1; ring
  rw [powerLR_def, Real.sqrt_div hc.le, hsqrt_pow]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg c) hKp hrpow

private lemma adam_marginGap_rate_core_lt_one {data : Dataset n k d} {B β₁ β₂ ω c a : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a < 1)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c a) W M V)
    {T₁ : ℕ} {q den g : ℕ → ℝ} {M_Q c_den : ℝ} (hMQ : 0 < M_Q) (hcden : 0 < c_den)
    (hq1 : ∀ t, T₁ ≤ t → 1 ≤ q t)
    (hq_bd : ∀ M t, T₁ ≤ t → ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ ((3 : ℝ) / 2) ≤ M_Q * q t)
    (hden_bd : ∀ t, T₁ ≤ t → c_den * den t ≤ ∑ s ∈ Finset.range t, powerLR c a s)
    (hden_pos : ∀ t, T₁ ≤ t → 0 < den t)
    (hdom : ∀ t, T₁ ≤ t →
      (d : ℝ) * q t + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
        (max 1 (Real.log (1 / ω))) ^ (1 - a) ≤ g t) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤ C * g t / den t := by
  let η := powerLR c a
  have hη1 := powerLR_satisfies_assLR1 hc ha0 ha1.le
  have hη2 := powerLR_satisfies_assLR2 hc ha0 ha1.le
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη1 s).le
  have hγ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  have hd1 := one_le_dim_adam hn hk hsep
  let γ := maxMargin data MatrixNormKind.signGDNorm
  obtain ⟨t₀_base, C_fin, C_L, C_err₀, hC_fin, hC_L, hC_err₀, hrun⟩ :=
    adam_marginGap_from_t1 hn hk hsep hη1 hη2 hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  let K₁ := 6 * C_err₀ * Real.sqrt c / γ
  have hK₁ : 0 < K₁ := by positivity
  let t₁ := max t₀_base (Nat.ceil ((K₁ * (d : ℝ)) ^ (2 / a)))
  have ht₁_small : ∀ t, t₁ ≤ t → C_err₀ * (d : ℝ) * Real.sqrt (η t) ≤ γ / 6 := fun t ht ↦ by
    have hrt := sqrt_powerLR_le_of_ceil_le hc ha0 (mul_pos hK₁ (by linarith : (0 : ℝ) < d))
      ((le_max_right _ _).trans ht)
    calc C_err₀ * (d : ℝ) * Real.sqrt (η t)
        ≤ C_err₀ * (d : ℝ) * (Real.sqrt c / (K₁ * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hrt (mul_nonneg hC_err₀.le (Nat.cast_nonneg d))
      _ = γ / 6 := by
          dsimp only [K₁]; field_simp [hC_err₀.ne', hγ.ne', (by linarith : (d : ℝ) ≠ 0)]
  obtain ⟨t₂, t_B, _, htB_eq, hsum_t₂, hgap⟩ := hrun t₁ (le_max_left _ _) ht₁_small
  let C_A := Real.exp ((γ / 4) * η 0) / (γ / 4)
  have hCA_pos : 0 < C_A := by positivity
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let K_d_const := (t₀_base : ℝ) + K₁ ^ (2 / a) + 2
  have hKd_pos : 0 < K_d_const := by positivity
  let C_d := C_L * (c / (1 - a) * K_d_const ^ (1 - a) + 1)
  have hCd_pos : 0 < C_d := by positivity
  let C_ω := c * 4 ^ (1 - a) / (1 - a)
  have hCω_pos : 0 < C_ω := by positivity
  have hsum_t₁ : ∑ s ∈ Finset.range t₁, η s + 1 ≤
      (c / (1 - a) * K_d_const ^ (1 - a) + 1) * (d : ℝ) ^ (2 * (1 - a) / a) := by
    have hd_rpow1 : 1 ≤ (d : ℝ) ^ (2 / a) :=
      Real.one_le_rpow hd1 (by positivity : 0 ≤ 2 / a)
    have hd_rpow2 : 1 ≤ (d : ℝ) ^ (2 * (1 - a) / a) :=
      Real.one_le_rpow hd1 (by positivity : 0 ≤ 2 * (1 - a) / a)
    have ht1_le : (t₁ : ℝ) + 1 ≤ K_d_const * (d : ℝ) ^ (2 / a) := by
      have hnat : t₁ ≤ t₀_base + Nat.ceil ((K₁ * (d : ℝ)) ^ (2 / a)) := by
        dsimp only [t₁]; omega
      have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (mul_nonneg hK₁.le (Nat.cast_nonneg d))
        (2 / a))
      have hmul : (K₁ * (d : ℝ)) ^ (2 / a) = K₁ ^ (2 / a) * (d : ℝ) ^ (2 / a) :=
        Real.mul_rpow hK₁.le (Nat.cast_nonneg d)
      have hcast : (t₁ : ℝ) ≤ (t₀_base : ℝ) + (Nat.ceil ((K₁ * (d : ℝ)) ^ (2 / a)) : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have hpow1 := Real.rpow_le_rpow (by positivity) ht1_le h1a.le
    rw [Real.mul_rpow hKd_pos.le (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show (2 / a) * (1 - a) = 2 * (1 - a) / a by ring] at hpow1
    have hs1 := sum_powerLR_le_of_lt_one hc.le ha0.le ha1 t₁
    have hs2 : c * (((t₁ : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ≤
        c / (1 - a) * ((t₁ : ℝ) + 1) ^ (1 - a) := by
      calc c * (((t₁ : ℝ) + 1) ^ (1 - a) - 1) / (1 - a)
          ≤ c * ((t₁ : ℝ) + 1) ^ (1 - a) / (1 - a) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le) h1a.le
        _ = c / (1 - a) * ((t₁ : ℝ) + 1) ^ (1 - a) := by ring
    have hs3 : ∑ s ∈ Finset.range t₁, η s ≤
        (c / (1 - a) * K_d_const ^ (1 - a)) * (d : ℝ) ^ (2 * (1 - a) / a) :=
      (hs1.trans hs2).trans ((mul_le_mul_of_nonneg_left hpow1 (by positivity)).trans_eq (by ring))
    nlinarith
  let L_ω := max 1 (Real.log (1 / ω))
  let t_ω := Nat.ceil (Real.log (1 / ω)) + 1
  have hLω1 : 1 ≤ L_ω := le_max_left _ _
  have hsum_tω : ∑ s ∈ Finset.range t_ω, η s ≤ C_ω * L_ω ^ (1 - a) := by
    have htω_le : (t_ω : ℝ) + 1 ≤ 4 * L_ω := by
      rcases le_total (Real.log (1 / ω)) 0 with hlog | hlog
      · have hc0 : Nat.ceil (Real.log (1 / ω)) = 0 := Nat.ceil_eq_zero.mpr hlog
        have : (t_ω : ℝ) + 1 = 2 := by dsimp only [t_ω]; rw [hc0]; norm_num
        linarith
      · have hceil := Nat.ceil_lt_add_one hlog
        have hle : Real.log (1 / ω) ≤ L_ω := le_max_right _ _
        have hcast : (t_ω : ℝ) = (Nat.ceil (Real.log (1 / ω)) : ℝ) + 1 := by
          dsimp only [t_ω]; push_cast; ring
        linarith
    have hpow := Real.rpow_le_rpow (by positivity) htω_le h1a.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow
    have hs1 := sum_powerLR_le_of_lt_one hc.le ha0.le ha1 t_ω
    have hs2 : c * (((t_ω : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ≤
        c / (1 - a) * ((t_ω : ℝ) + 1) ^ (1 - a) := by
      calc c * (((t_ω : ℝ) + 1) ^ (1 - a) - 1) / (1 - a)
          ≤ c * ((t_ω : ℝ) + 1) ^ (1 - a) / (1 - a) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le) h1a.le
        _ = c / (1 - a) * ((t_ω : ℝ) + 1) ^ (1 - a) := by ring
    calc ∑ s ∈ Finset.range t_ω, η s
        ≤ c / (1 - a) * (4 ^ (1 - a) * L_ω ^ (1 - a)) :=
          (hs1.trans hs2).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C_ω * L_ω ^ (1 - a) := by dsimp only [C_ω]; ring
  let C_B := max C_L (max C_d C_ω)
  have hCB_pos : 0 < C_B := lt_of_lt_of_le hC_L (le_max_left _ _)
  have hsum_tB : ∑ s ∈ Finset.range t_B, η s ≤ C_B * ((n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) +
      (n : ℝ) * ceLoss data (W 0) + L_ω ^ (1 - a)) := by
    have hmax := htB_eq ▸ sum_range_max_le hη_nn t₂ t_ω
    have hLω_nn : 0 ≤ L_ω ^ (1 - a) := Real.rpow_nonneg (by linarith) _
    have hCL_le : C_L ≤ C_B := le_max_left _ _
    have hCd_le : C_d ≤ C_B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hCω_le : C_ω ≤ C_B := le_trans (le_max_right _ _) (le_max_right _ _)
    have ht2' : ∑ s ∈ Finset.range t₂, η s ≤ C_L * (n : ℝ) * ceLoss data (W 0) +
        C_d * ((n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_t₁ (mul_nonneg hC_L.le (Nat.cast_nonneg n))
      have h1 : C_L * (n : ℝ) * (ceLoss data (W 0) + ∑ s ∈ Finset.range t₁, η s + 1) ≤
          C_L * (n : ℝ) * ceLoss data (W 0) + C_d * ((n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a)) := by
        dsimp only [C_d] at hmul ⊢; nlinarith
      exact hsum_t₂.trans h1
    nlinarith [ceLoss_nonneg data (W 0),
      mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg d) (2 * (1 - a) / a)),
      mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data (W 0))]
  refine ⟨C_fin * (C_A + C_B + M_Q) / c_den, max (t_B + 1) T₁, by positivity, fun t ht ↦ ?_⟩
  have ht_gt : t_B < t := Nat.lt_of_succ_le ((le_max_left _ _).trans ht)
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht_gt; refine ⟨hnorm_pos, ?_⟩
  have hA := sum_mul_exp_neg_sum_le (by positivity : 0 < γ / 4)
    (assLR1_antitone hη1) hη_nn ht_gt.le
  have h1g : 1 ≤ g t := by
    have hdq : 1 ≤ (d : ℝ) * q t := one_le_mul_of_one_le_of_one_le hd1 (hq1 t ht₁)
    have := hdom t ht₁
    have hnn2 : 0 ≤ (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) := by positivity
    have hnn3 : 0 ≤ (n : ℝ) * ceLoss data (W 0) :=
      mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data _)
    have hnn4 : 0 ≤ (max 1 (Real.log (1 / ω))) ^ (1 - a) :=
      Real.rpow_nonneg (by positivity) _
    linarith
  have hA_g : ∑ s ∈ Finset.Ico t_B t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ) ≤
      C_A * g t := hA.trans (le_mul_of_one_le_right hCA_pos.le h1g)
  have hB_g : ∑ s ∈ Finset.range t_B, η s ≤ C_B * g t := by
    have hsum_le : (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
        L_ω ^ (1 - a) ≤ g t := by
      have hdq_nn : 0 ≤ (d : ℝ) * q t := by
        linarith [one_le_mul_of_one_le_of_one_le hd1 (hq1 t ht₁)]
      linarith [hdom t ht₁]
    exact hsum_tB.trans (mul_le_mul_of_nonneg_left hsum_le hCB_pos.le)
  have hQ_g : (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) ≤ M_Q * g t := by
    have h1 := mul_le_mul_of_nonneg_left (hq_bd t_B t ht₁) (Nat.cast_nonneg d)
    have hdq_le : (d : ℝ) * q t ≤ g t := by
      have hnn2 : 0 ≤ (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) := by positivity
      have hnn3 : 0 ≤ (n : ℝ) * ceLoss data (W 0) :=
        mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data _)
      have hnn4 : 0 ≤ (max 1 (Real.log (1 / ω))) ^ (1 - a) :=
        Real.rpow_nonneg (by positivity) _
      linarith [hdom t ht₁]
    exact h1.trans ((by ring : (d : ℝ) * (M_Q * q t) = M_Q * ((d : ℝ) * q t)).le.trans
      (mul_le_mul_of_nonneg_left hdq_le hMQ.le))
  have hden := hden_bd t ht₁; have hdpos := hden_pos t ht₁
  have hsum_pos := lt_of_lt_of_le (mul_pos hcden hdpos) hden
  calc |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) - γ|
      ≤ C_fin * (C_A * g t + C_B * g t + M_Q * g t) / ∑ s ∈ Finset.range t, η s :=
        hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hA_g hB_g) hQ_g) hC_fin.le) hsum_pos.le)
    _ ≤ C_fin * (C_A + C_B + M_Q) * g t / (c_den * den t) :=
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC_fin.le (by positivity))
          (zero_le_one.trans h1g)) (mul_pos hcden hdpos) hden).trans_eq' (by ring)
    _ = C_fin * (C_A + C_B + M_Q) / c_den * g t / den t := by ring

private lemma adam_marginGap_rate_lt_two_thirds {data : Dataset n k d} {B β₁ β₂ ω c a : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c) (ha0 : 0 < a) (ha : a < 2 / 3)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c a) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        C * ((d : ℝ) * (t : ℝ) ^ (1 - 3 * a / 2) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) +
          (n : ℝ) * ceLoss data (W 0) + (max 1 (Real.log (1 / ω))) ^ (1 - a)) /
          (t : ℝ) ^ (1 - a) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc ha0.le (by linarith : a < 1)
  have ⟨h13a, h1a⟩ : 0 < 1 - 3 * a / 2 ∧ 0 < 1 - a := ⟨by linarith, by linarith⟩
  exact adam_marginGap_rate_core_lt_one hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc ha0
    (by linarith) hAdam (T₁ := max T_sum 1)
    (q := fun t ↦ (t : ℝ) ^ (1 - 3 * a / 2)) (den := fun t ↦ (t : ℝ) ^ (1 - a))
    (g := fun t ↦ (d : ℝ) * (t : ℝ) ^ (1 - 3 * a / 2) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) +
      (n : ℝ) * ceLoss data (W 0) + (max 1 (Real.log (1 / ω))) ^ (1 - a))
    (by positivity : 0 < c ^ ((3 : ℝ) / 2) * 2 ^ (1 - 3 * a / 2) / (1 - 3 * a / 2))
    (by positivity : 0 < c / (2 * (1 - a)))
    (fun t ht ↦ Real.one_le_rpow (by exact_mod_cast (le_max_right T_sum 1).trans ht) h13a.le)
    (fun M t ht ↦ sum_powerLR_rpow_three_halves_le_lt ha0.le ha hc.le M
      ((le_max_right T_sum 1).trans ht))
    (fun t ht ↦ hsum_lb t ((le_max_left T_sum 1).trans ht))
    (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast (le_max_right T_sum 1).trans ht) _)
    (fun _ _ ↦ le_rfl)

private lemma adam_marginGap_rate_eq_two_thirds {data : Dataset n k d} {B β₁ β₂ ω c : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c (2 / 3)) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        C * ((d : ℝ) * Real.log (t : ℝ) + (n : ℝ) * (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
          (max 1 (Real.log (1 / ω))) ^ (1 / 3 : ℝ)) / (t : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ :=
    sum_powerLR_ge_rpow hc (a := 2 / 3) (by norm_num) (by norm_num)
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := Real.add_one_le_exp (-1 / 4 : ℝ)
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg] at h
      have he : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by linarith
      calc (Real.exp (1 / 4 : ℝ)) = ((Real.exp (1 / 4 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
        _ = 4 / 3 := by norm_num
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp14 4
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.rpow_natCast, ← Real.exp_mul]; norm_num
      linarith [show (4 / 3 : ℝ) ^ 4 ≤ 4 by norm_num]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  refine adam_marginGap_rate_core_lt_one hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc (by norm_num)
    (by norm_num) hAdam (T₁ := max T_sum 4)
    (q := fun t ↦ Real.log (t : ℝ)) (den := fun t ↦ (t : ℝ) ^ (1 / 3 : ℝ))
    (g := fun t ↦ (d : ℝ) * Real.log (t : ℝ) + (n : ℝ) * (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
      (max 1 (Real.log (1 / ω))) ^ (1 / 3 : ℝ))
    (by positivity : 0 < 2 * c ^ ((3 : ℝ) / 2)) (by positivity : 0 < c / (2 * (1 - 2 / 3 : ℝ)))
    (fun t ht ↦ hlog4.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (le_max_right T_sum 4).trans ht)))
    (fun M t ht ↦ sum_powerLR_rpow_three_halves_le_eq hc.le M (by
      have := (le_max_right T_sum 4).trans ht; omega))
    (fun t ht ↦ (hsum_lb t ((le_max_left T_sum 4).trans ht)).trans_eq' (by norm_num))
    (fun t ht ↦ Real.rpow_pos_of_pos (by
      have := (le_max_right T_sum 4).trans ht; exact_mod_cast (by omega : 0 < t)) _)
    (fun t _ ↦ by
      rw [show (2 : ℝ) * (1 - 2 / 3) / (2 / 3) = 1 by norm_num, Real.rpow_one,
        show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num])

private lemma adam_marginGap_rate_gt_two_thirds {data : Dataset n k d} {B β₁ β₂ ω c a : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c) (ha0 : 2 / 3 < a) (ha1 : a < 1)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c a) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        C * ((d : ℝ) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
          (max 1 (Real.log (1 / ω))) ^ (1 - a)) / (t : ℝ) ^ (1 - a) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc (by linarith : 0 ≤ a) ha1
  exact adam_marginGap_rate_core_lt_one hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc
    (by linarith) ha1 hAdam (T₁ := max T_sum 1)
    (q := fun _ ↦ 1) (den := fun t ↦ (t : ℝ) ^ (1 - a))
    (g := fun _ ↦ (d : ℝ) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
      (max 1 (Real.log (1 / ω))) ^ (1 - a))
    (div_pos (Real.rpow_pos_of_pos hc ((3 : ℝ) / 2)) (by linarith : 0 < 3 * a / 2 - 1))
    (div_pos hc (by linarith : 0 < 2 * (1 - a)))
    (fun _ _ ↦ le_rfl)
    (fun M t _ ↦ (sum_powerLR_rpow_three_halves_le_gt ha0 hc.le M t).trans_eq (by ring))
    (fun t ht ↦ hsum_lb t ((le_max_left T_sum 1).trans ht))
    (fun t ht ↦ Real.rpow_pos_of_pos (by
      have := (le_max_right T_sum 1).trans ht; exact_mod_cast (by omega : 0 < t)) _)
    (fun _ _ ↦ by simp only [mul_one, le_rfl])

private lemma adam_marginGap_rate_eq_one {data : Dataset n k d} {B β₁ β₂ ω c : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c 1) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        C * ((d : ℝ) + (n : ℝ) * Real.log (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
          max 0 (Real.log (max 1 (Real.log (1 / ω))))) / Real.log (t : ℝ) := by
  let η := powerLR c 1
  have hη1 := powerLR_satisfies_assLR1 hc zero_lt_one le_rfl
  have hη2 := powerLR_satisfies_assLR2 hc zero_lt_one le_rfl
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη1 s).le
  have hγ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  have hd1 := one_le_dim_adam hn hk hsep
  let γ := maxMargin data MatrixNormKind.signGDNorm
  obtain ⟨t₀_base, C_fin, C_L, C_err₀, hC_fin, hC_L, hC_err₀, hrun⟩ :=
    adam_marginGap_from_t1 hn hk hsep hη1 hη2 hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  let K₁ := 6 * C_err₀ * Real.sqrt c / γ
  have hK₁ : 0 < K₁ := by positivity
  let t₁ := max t₀_base (Nat.ceil ((K₁ * (d : ℝ)) ^ 2))
  have ht₁_small : ∀ t, t₁ ≤ t → C_err₀ * (d : ℝ) * Real.sqrt (η t) ≤ γ / 6 := fun t ht ↦ by
    have hrt := sqrt_powerLR_le_of_ceil_le hc zero_lt_one
      (mul_pos hK₁ (by linarith : (0 : ℝ) < d))
      (by simpa only [show (2 / (1 : ℝ)) = 2 by norm_num, Real.rpow_two] using
        (le_max_right _ _).trans ht)
    calc C_err₀ * (d : ℝ) * Real.sqrt (η t)
        ≤ C_err₀ * (d : ℝ) * (Real.sqrt c / (K₁ * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hrt (mul_nonneg hC_err₀.le (Nat.cast_nonneg d))
      _ = γ / 6 := by
          dsimp only [K₁]; field_simp [hC_err₀.ne', hγ.ne', (by linarith : (d : ℝ) ≠ 0)]
  obtain ⟨t₂, t_B, _, htB_eq, hsum_t₂, hgap⟩ := hrun t₁ (le_max_left _ _) ht₁_small
  let C_A := Real.exp ((γ / 4) * η 0) / (γ / 4)
  have hCA_pos : 0 < C_A := by positivity
  let M_Q := c ^ ((3 : ℝ) / 2) / (3 * (1 : ℝ) / 2 - 1)
  have hMQ : 0 < M_Q := div_pos (Real.rpow_pos_of_pos hc _) (by norm_num)
  let K_d_const := (t₀_base : ℝ) + K₁ ^ 2 + 2
  have hKd_ge2 : 2 ≤ K_d_const := by
    dsimp only [K_d_const]; linarith [sq_nonneg K₁, (Nat.cast_nonneg t₀_base : (0 : ℝ) ≤ t₀_base)]
  have hlog_t₁ : ∑ s ∈ Finset.range t₁, η s + 1 ≤
      c * Real.log K_d_const + 1 + 2 * c * Real.log (d : ℝ) := by
    have ht1_le : (t₁ : ℝ) + 1 ≤ K_d_const * (d : ℝ) ^ 2 := by
      have hnat : t₁ ≤ t₀_base + Nat.ceil ((K₁ * (d : ℝ)) ^ 2) := by dsimp only [t₁]; omega
      have hceil := Nat.ceil_lt_add_one (sq_nonneg (K₁ * (d : ℝ)))
      have hd_sq : 1 ≤ (d : ℝ) ^ 2 := by nlinarith
      have hcast : (t₁ : ℝ) ≤ (t₀_base : ℝ) + (Nat.ceil ((K₁ * (d : ℝ)) ^ 2) : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have hlog1 := Real.log_le_log (by positivity) ht1_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog1
    have hs1 := sum_powerLR_le_of_eq_one hc.le t₁
    push_cast at hlog1; nlinarith [hc.le]
  let L_ω := max 1 (Real.log (1 / ω))
  let t_ω := Nat.ceil (Real.log (1 / ω)) + 1
  have hLω1 : 1 ≤ L_ω := le_max_left _ _
  have hsum_tω : ∑ s ∈ Finset.range t_ω, η s ≤
      (c * Real.log 4) * (d : ℝ) + c * max 0 (Real.log L_ω) := by
    have htω_le : (t_ω : ℝ) + 1 ≤ 4 * L_ω := by
      rcases le_total (Real.log (1 / ω)) 0 with hlog | hlog
      · have hc0 : Nat.ceil (Real.log (1 / ω)) = 0 := Nat.ceil_eq_zero.mpr hlog
        have : (t_ω : ℝ) + 1 = 2 := by dsimp only [t_ω]; rw [hc0]; norm_num
        linarith
      · have hceil := Nat.ceil_lt_add_one hlog
        have hle : Real.log (1 / ω) ≤ L_ω := le_max_right _ _
        have hcast : (t_ω : ℝ) = (Nat.ceil (Real.log (1 / ω)) : ℝ) + 1 := by
          dsimp only [t_ω]; push_cast; ring
        linarith
    have hlog := Real.log_le_log (by positivity) htω_le
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog
    have h4 : c * Real.log 4 ≤ (c * Real.log 4) * (d : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg hc.le (Real.log_nonneg (by norm_num))) hd1
    have hLw : c * Real.log L_ω ≤ c * max 0 (Real.log L_ω) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
    linarith [sum_powerLR_le_of_eq_one hc.le t_ω, mul_le_mul_of_nonneg_left hlog hc.le]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨C_d, C_logd, hCd_pos, hClogd_pos, ht2_bd⟩ :
      ∃ C_d C_logd : ℝ, 0 < C_d ∧ 0 < C_logd ∧
        C_L * (n : ℝ) * (∑ s ∈ Finset.range t₁, η s + 1) ≤
          C_d * (d : ℝ) + C_logd * ((n : ℝ) * Real.log (d : ℝ)) := by
    by_cases hd2 : 2 ≤ d
    · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogd : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hd2)
      have hlogKd : 0 ≤ Real.log K_d_const := Real.log_nonneg (by linarith)
      have hnum_nn : 0 ≤ c * Real.log K_d_const + 1 := add_nonneg (mul_nonneg hc.le hlogKd)
        zero_le_one
      let M_d := (c * Real.log K_d_const + 1) / Real.log 2 + 2 * c
      have hMd : 0 < M_d := add_pos_of_nonneg_of_pos (div_nonneg hnum_nn hlog2.le)
        (by positivity)
      have h1 : c * Real.log K_d_const + 1 ≤
          ((c * Real.log K_d_const + 1) / Real.log 2) * Real.log (d : ℝ) := by
        calc c * Real.log K_d_const + 1
            = ((c * Real.log K_d_const + 1) / Real.log 2) * Real.log 2 := by
              field_simp [hlog2.ne']
          _ ≤ ((c * Real.log K_d_const + 1) / Real.log 2) * Real.log (d : ℝ) :=
              mul_le_mul_of_nonneg_left hlogd (div_nonneg hnum_nn hlog2.le)
      refine ⟨1, C_L * M_d, one_pos, mul_pos hC_L hMd, ?_⟩
      have h2 : ∑ s ∈ Finset.range t₁, η s + 1 ≤ M_d * Real.log (d : ℝ) :=
        (hlog_t₁.trans (add_le_add h1 le_rfl)).trans_eq
          (by dsimp only [M_d]; ring)
      have hmul : C_L * (n : ℝ) * (∑ s ∈ Finset.range t₁, η s + 1) ≤
          (C_L * M_d) * ((n : ℝ) * Real.log (d : ℝ)) :=
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_L.le (Nat.cast_nonneg n))).trans_eq (by ring)
      exact hmul.trans (le_add_of_nonneg_left (mul_nonneg one_pos.le (Nat.cast_nonneg d)))
    · have hd_eq : (d : ℝ) = 1 := by exact_mod_cast (show d = 1 by
        have : 1 ≤ d := by exact_mod_cast hd1
        omega)
      have hlogKd : 0 ≤ Real.log K_d_const := Real.log_nonneg (by linarith)
      let C_d₀ := C_L * (n : ℝ) * (c * Real.log K_d_const + 1)
      have hCd₀ : 0 < C_d₀ := mul_pos (mul_pos hC_L (Nat.cast_pos.mpr hn))
        (by nlinarith [hc.le])
      refine ⟨C_d₀, 1, hCd₀, one_pos, ?_⟩
      have hlogd0 : Real.log (d : ℝ) = 0 := by rw [hd_eq, Real.log_one]
      have hmul := mul_le_mul_of_nonneg_left hlog_t₁ (mul_nonneg hC_L.le (Nat.cast_nonneg n))
      rw [hlogd0, mul_zero, add_zero] at hmul
      rw [hlogd0, mul_zero, mul_zero, add_zero, hd_eq, mul_one]
      exact hmul
  let C_B := max C_L (max (C_d + c * Real.log 4) (max C_logd c))
  have hCB_pos : 0 < C_B := lt_of_lt_of_le hC_L (le_max_left _ _)
  let g_num := (d : ℝ) + (n : ℝ) * Real.log (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
    max 0 (Real.log L_ω)
  have h1g : 1 ≤ g_num := by
    have h1 : 0 ≤ (n : ℝ) * Real.log (d : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hd1)
    have h2 : 0 ≤ (n : ℝ) * ceLoss data (W 0) :=
      mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data _)
    have h3 : 0 ≤ max 0 (Real.log L_ω) := le_max_left _ _
    dsimp only [g_num]; linarith
  have hsum_tB : ∑ s ∈ Finset.range t_B, η s ≤ C_B * g_num := by
    have hmax := htB_eq ▸ sum_range_max_le hη_nn t₂ t_ω
    have hCL_le : C_L ≤ C_B := le_max_left _ _
    have hCd_le : C_d + c * Real.log 4 ≤ C_B :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hClogd_le : C_logd ≤ C_B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hc_le : c ≤ C_B :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hlogd_nn : 0 ≤ (n : ℝ) * Real.log (d : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hd1)
    have hce_nn : 0 ≤ (n : ℝ) * ceLoss data (W 0) :=
      mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data _)
    have hlw_nn : 0 ≤ max 0 (Real.log L_ω) := le_max_left _ _
    have ht2' : ∑ s ∈ Finset.range t₂, η s ≤ C_L * (n : ℝ) * ceLoss data (W 0) +
        C_d * (d : ℝ) + C_logd * ((n : ℝ) * Real.log (d : ℝ)) := by linarith [hsum_t₂, ht2_bd]
    dsimp only [g_num]
    nlinarith
  refine ⟨C_fin * (C_A + C_B + M_Q) / (c / 2), max (t_B + 1) 2, by positivity, fun t ht ↦ ?_⟩
  have ht_gt : t_B < t := Nat.lt_of_succ_le ((le_max_left _ _).trans ht)
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht_gt; refine ⟨hnorm_pos, ?_⟩
  have hA := sum_mul_exp_neg_sum_le (by positivity : 0 < γ / 4)
    (assLR1_antitone hη1) hη_nn ht_gt.le
  have hA_g : ∑ s ∈ Finset.Ico t_B t, η s * Real.exp (-(γ / 4) * ∑ τ ∈ Finset.Ico t_B s, η τ) ≤
      C_A * g_num := hA.trans (le_mul_of_one_le_right hCA_pos.le h1g)
  have hQ_bd := sum_powerLR_rpow_three_halves_le_gt (by norm_num : (2 / 3 : ℝ) < 1) hc.le t_B t
  have hdg : (d : ℝ) ≤ g_num := by
    have h1 : 0 ≤ (n : ℝ) * Real.log (d : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hd1)
    have h2 : 0 ≤ (n : ℝ) * ceLoss data (W 0) :=
      mul_nonneg (Nat.cast_nonneg n) (ceLoss_nonneg data _)
    have h3 : 0 ≤ max 0 (Real.log L_ω) := le_max_left _ _
    dsimp only [g_num]; linarith
  have hQ_g : (d : ℝ) * ∑ s ∈ Finset.Ico t_B t, (η s) ^ ((3 : ℝ) / 2) ≤ M_Q * g_num :=
    (mul_le_mul_of_nonneg_left hQ_bd (Nat.cast_nonneg d)).trans
      ((by ring : (d : ℝ) * M_Q = M_Q * (d : ℝ)).le.trans
        (mul_le_mul_of_nonneg_left hdg hMQ.le))
  have hden := sum_powerLR_ge_log hc.le (by omega : 1 ≤ t)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hsum_pos := lt_of_lt_of_le (mul_pos (half_pos hc) hlogt) hden
  calc |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) - γ|
      ≤ C_fin * (C_A * g_num + C_B * g_num + M_Q * g_num) / ∑ s ∈ Finset.range t, η s :=
        hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hA_g hsum_tB) hQ_g) hC_fin.le) hsum_pos.le)
    _ ≤ C_fin * (C_A + C_B + M_Q) * g_num / ((c / 2) * Real.log (t : ℝ)) :=
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC_fin.le (by positivity))
          (zero_le_one.trans h1g)) (mul_pos (half_pos hc) hlogt) hden).trans_eq' (by ring)
    _ = C_fin * (C_A + C_B + M_Q) / (c / 2) * g_num / Real.log (t : ℝ) := by ring

/-- Unified four-regime Adam margin convergence rates (`cor:adam`, `main.tex:2133-2149`) for any
`ω > 0` (with `log (1 / ω)` clamped at `1` and `log log (1 / ω)` clamped at `0` when
`ω > exp (-1)`). -/
theorem adam_marginGap_rates {data : Dataset n k d} {B β₁ β₂ ω c a : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c a) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        if a < 2 / 3 then
          C * ((d : ℝ) * (t : ℝ) ^ (1 - 3 * a / 2) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) +
            (n : ℝ) * ceLoss data (W 0) + (max 1 (Real.log (1 / ω))) ^ (1 - a)) /
            (t : ℝ) ^ (1 - a)
        else if a = 2 / 3 then
          C * ((d : ℝ) * Real.log (t : ℝ) + (n : ℝ) * (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
            (max 1 (Real.log (1 / ω))) ^ (1 / 3 : ℝ)) / (t : ℝ) ^ (1 / 3 : ℝ)
        else if a < 1 then
          C * ((d : ℝ) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
            (max 1 (Real.log (1 / ω))) ^ (1 - a)) / (t : ℝ) ^ (1 - a)
        else
          C * ((d : ℝ) + (n : ℝ) * Real.log (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
            max 0 (Real.log (max 1 (Real.log (1 / ω))))) / Real.log (t : ℝ) := by
  by_cases hlt : a < 2 / 3
  · simpa only [hlt, ↓reduceIte] using
      adam_marginGap_rate_lt_two_thirds hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc ha0 hlt hAdam
  · by_cases heq : a = 2 / 3
    · subst heq; simpa only [lt_irrefl, ↓reduceIte] using
        adam_marginGap_rate_eq_two_thirds hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc hAdam
    · by_cases hlt1 : a < 1
      · simpa only [hlt, heq, hlt1, ↓reduceIte] using
          adam_marginGap_rate_gt_two_thirds hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) hlt1 hAdam
      · simpa only [hlt, heq, hlt1, ↓reduceIte] using
          adam_marginGap_rate_eq_one hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc
            ((le_antisymm ha1 (not_lt.mp hlt1)).symm ▸ hAdam)

/-- Four-regime Adam margin convergence rates (`cor:adam`, `main.tex:2138-2141`) with un-clamped
`log (1 / ω)` and `log log (1 / ω)` under small initialization bound `ω ≤ exp (-1)`. -/
theorem adam_marginGap_rates_of_small_init {data : Dataset n k d} {B β₁ β₂ ω c a : ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hω_small : ω ≤ Real.exp (-1)) (hc : 0 < c) (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hAdam : AdamTraj (ceGrad data) β₁ β₂ (powerLR c a) W M V) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < Matrix.entryMaxNorm (W t) ∧
      |unnormMargin data (W t) / Matrix.entryMaxNorm (W t) -
          maxMargin data MatrixNormKind.signGDNorm| ≤
        if a < 2 / 3 then
          C * ((d : ℝ) * (t : ℝ) ^ (1 - 3 * a / 2) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) +
            (n : ℝ) * ceLoss data (W 0) + (Real.log (1 / ω)) ^ (1 - a)) / (t : ℝ) ^ (1 - a)
        else if a = 2 / 3 then
          C * ((d : ℝ) * Real.log (t : ℝ) + (n : ℝ) * (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
            (Real.log (1 / ω)) ^ (1 / 3 : ℝ)) / (t : ℝ) ^ (1 / 3 : ℝ)
        else if a < 1 then
          C * ((d : ℝ) + (n : ℝ) * (d : ℝ) ^ (2 * (1 - a) / a) + (n : ℝ) * ceLoss data (W 0) +
            (Real.log (1 / ω)) ^ (1 - a)) / (t : ℝ) ^ (1 - a)
        else
          C * ((d : ℝ) + (n : ℝ) * Real.log (d : ℝ) + (n : ℝ) * ceLoss data (W 0) +
            Real.log (Real.log (1 / ω))) / Real.log (t : ℝ) := by
  have hlog1 : 1 ≤ Real.log (1 / ω) := by
    have h1 : Real.exp 1 ≤ 1 / ω := by
      have : 1 / Real.exp (-1) ≤ 1 / ω :=
        one_div_le_one_div_of_le (assAdamInit_pos hω) hω_small
      simpa only [Real.exp_neg, one_div, inv_inv] using this
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hmax1 : max 1 (Real.log (1 / ω)) = Real.log (1 / ω) := max_eq_right hlog1
  have hmax0 : max 0 (Real.log (Real.log (1 / ω))) = Real.log (Real.log (1 / ω)) :=
    max_eq_right (Real.log_nonneg hlog1)
  simpa only [hmax1, hmax0] using
    adam_marginGap_rates hn hk hsep hB hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hc ha0 ha1 hAdam

end AdamRates

end Papers.arxiv_2502_04664
