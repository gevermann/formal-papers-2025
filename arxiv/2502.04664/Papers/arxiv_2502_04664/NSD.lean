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

public import Papers.arxiv_2502_04664.SoftmaxAndLoss

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Implicit Bias of Normalized Steepest Descent (`arXiv:2502.04664v1`)
Formalizes Section 4 (`main.tex:365-434`) and Appendix D (`main.tex:1300-1473`): `nsd_descent`,
`nsd_unnormMargin`, `nsd_eval_le`, `sum_mul_exp_neg_sum_le`, `powerLR`, `abstract_nsd_marginGap`,
`nsd_marginGap_general` (`thm:nsd`), `nsd_main`, and `nsd_marginGap_rates` (`cor:nsd`). -/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. NSD Descent, Unnormalized Margin, and Iterate Norm Bounds -/

section NSDCore

variable {n k d : ℕ}

/-- Unfactored one-step NSD CE descent bound (`eq: sign_descent_eq1`, `main.tex:1348`). -/
theorem nsd_descent_add {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hB : AssDataBound data B)
    (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (ceGrad data) η W Δ) (t : ℕ) :
    ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - maxMargin data nk * η t * ceProxy data (W t) +
      2 * (η t) ^ 2 * B ^ 2 * Real.exp (2 * B * η 0) * ceProxy data (W t) := by
  have _ : NeZero k := ⟨by omega⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos := assDataBound_pos hB; have hηt_nn := hη_nn t; let step := -(η t • Δ t)
  obtain ⟨ζ, hζ, hrem⟩ := ceLoss_taylor_lagrange data (W t) step
  rw [← show W (t + 1) = W t + step by rw [isNSDTraj_update hW t, sub_eq_add_neg]] at hrem
  have hfo : Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t)) step ≤
      -(maxMargin data nk * η t * ceProxy data (W t)) := by
    simp only [step, map_neg, map_smul, smul_eq_mul, isSteepestStep_inner_eq (isNSDTraj_step hW t)]
    nlinarith [mul_le_mul_of_nonneg_left
      (maxMargin_mul_ceProxy_le_dual_ceGrad data nk (W t) hn hk) hηt_nn]
  have hsn : nk.eval step ≤ η t := by
    rw [show step = (-η t) • Δ t by simp [step], nk.eval_smul, abs_neg, abs_of_nonneg hηt_nn]
    exact mul_le_of_le_one_right hηt_nn (isSteepestStep_norm_le (isNSDTraj_step hW t))
  have hso_sum : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (step *ᵥ data.h i) ⬝ᵥ
        (softmaxCov (ceProb data (W t + ζ • step) i) *ᵥ (step *ᵥ data.h i)) ≤
      2 * (η t) ^ 2 * B ^ 2 * ceProxy data (W t + ζ • step) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (quadratic_mulVec_softmaxCov_le nk hB (fun _ ↦ ceProb_nonneg data _ i _)
        (sum_ceProb data _ i) (data.y i) step i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nk.eval_nonneg step) hsn 2)
          (by positivity)) (sub_nonneg.mpr (ceProb_le_one data _ i _)))) (by positivity)).trans_eq
      (by rw [ceProxy_def, ← Finset.mul_sum]; field_simp [hn_pos.ne']; ring)
  have hratio : ceProxy data (W t + ζ • step) ≤ Real.exp (2 * B * η 0) * ceProxy data (W t) := by
    rw [show W t + ζ • step = W t - (ζ * η t) • Δ t by simp [step, smul_smul, sub_eq_add_neg]]
    refine (ceProxy_sub_smul_le hB nk hk (W t) (Δ t) hζ.1.le hηt_nn).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ceProxy_nonneg data (W t)))
    nlinarith [mul_le_of_le_one_right (mul_nonneg hζ.1.le hηt_nn)
      (isSteepestStep_norm_le (isNSDTraj_step hW t)),
      (mul_le_of_le_one_left hηt_nn hζ.2.le).trans (hη_anti (Nat.zero_le t)), hB_pos.le]
  linarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * (η t) ^ 2 * B ^ 2)]

/-- NSD one-step CE descent lemma (`lem:nsd_descent`, `main.tex:383, 1319-1325`). -/
theorem nsd_descent {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (ceGrad data) η W Δ) (t : ℕ) :
    ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - maxMargin data nk * η t *
      (1 - (2 * B ^ 2 * Real.exp (2 * B * η 0) / maxMargin data nk) * η t) *
      ceProxy data (W t) := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  refine (nsd_descent_add hn hk hB hη_anti hη_nn hW t).trans_eq ?_; field_simp [hγ.ne']; ring

private lemma exp_neg_mul_log_two_le {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) * Real.log 2 ≤ Real.log (1 + Real.exp (-z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))) (Real.exp_nonneg _) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log zero_lt_two] at hconv
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp (-z) * Real.log 2))
    (hconv.trans_eq (by ring) : Real.exp (Real.exp (-z) * Real.log 2) ≤ 1 + Real.exp (-z))

/-- NSD unnormalized margin lower bound (`lem:sign_unnormalized_margin_main`, `main.tex:395`). -/
theorem nsd_unnormMargin {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hB : AssDataBound data B)
    (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s) (hW : IsNSDTraj nk (ceGrad data) η W Δ)
    {t₀ : ℕ} (hL : ∀ t, t₀ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    {t : ℕ} (ht : t₀ ≤ t) :
    maxMargin data nk * ∑ s ∈ Finset.Ico t₀ t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
        2 * B ^ 2 * Real.exp (2 * B * η 0) * ∑ s ∈ Finset.Ico t₀ t, (η s) ^ 2 ≤
      unnormMargin data (W t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hL_bound : ∀ m, t₀ ≤ m → ceLoss data (W m) ≤ (Real.log 2 / (n : ℝ)) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t₀ m, η s * (ceProxy data (W s) / ceLoss data (W s)) +
        α₂ * ∑ s ∈ Finset.Ico t₀ m, (η s) ^ 2) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with | base => simp [hL t₀ le_rfl] | succ m hm ih =>
      have hL_pos := lt_of_lt_of_le (ceProxy_pos data (W m) hn hk) (ceProxy_le_ceLoss data (W m))
      let r := ceProxy data (W m) / ceLoss data (W m)
      have hfac : ceLoss data (W (m + 1)) ≤
          ceLoss data (W m) * (1 - γ * η m * r + α₂ * (η m) ^ 2 * r) :=
        (nsd_descent_add hn hk hB hη_anti hη_nn hW m).trans_eq
          (by dsimp only [γ, α₂, r]; field_simp [hL_pos.ne'])
      have harg : 1 - γ * η m * r + α₂ * (η m) ^ 2 * r ≤
          Real.exp (-γ * (η m * r) + α₂ * (η m) ^ 2) := by
        have hq := mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ α₂) (sq_nonneg (η m)))
          ((div_le_one hL_pos).mpr (ceProxy_le_ceLoss data (W m)))
        linarith [Real.add_one_le_exp (-γ * (η m * r) + α₂ * (η m) ^ 2)]
      refine ((hfac.trans (mul_le_mul_of_nonneg_left harg hL_pos.le)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
      dsimp only [r]; ring_nf
  obtain ⟨i, c, hc, hmargin⟩ := exists_eq_unnormMargin data (W t) hn hk
  have h1 := exp_neg_mul_log_two_le (hmargin ▸ logitDiff_nonneg_of_ceLoss_le hn (hL t ht) i c hc)
  have h2 : Real.log (1 + Real.exp (-unnormMargin data (W t))) ≤ (n : ℝ) * ceLoss data (W t) := by
    rw [ceLoss_eq_log_one_add_sum_exp, one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    refine (Real.log_le_log (by positivity) (add_le_add le_rfl (hmargin ▸ Finset.single_le_sum
      (fun c' _ ↦ Real.exp_nonneg (-logitDiff data (W t) i c'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))).trans (Finset.single_le_sum (fun _ _ ↦
      Real.log_nonneg (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦
      Real.exp_nonneg _))) (Finset.mem_univ i))
  have hlin := Real.exp_le_exp.mp (le_of_mul_le_mul_right ((h1.trans (h2.trans
    ((mul_le_mul_of_nonneg_left (hL_bound t ht) hn_pos.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne'])))).trans_eq (mul_comm _ _))
    (Real.log_pos one_lt_two))
  dsimp only [γ, α₂] at hlin; linarith

/-- Norm bound `nk.eval (W t - W 0) ≤ ∑ s ∈ Finset.range t, η s` for unit-norm updates. -/
theorem eval_sub_init_le_sum {k d : ℕ} (nk : MatrixNormKind) {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη_nn : ∀ s, 0 ≤ η s) (hΔ : ∀ s, nk.eval (Δ s) ≤ 1)
    (hstep : ∀ s, W (s + 1) = W s - η s • Δ s) (t : ℕ) :
    nk.eval (W t - W 0) ≤ ∑ s ∈ Finset.range t, η s := by
  induction t with | zero => simp | succ t ih =>
    rw [show W (t + 1) - W 0 = (W t - W 0) + (-(η t) • Δ t) by
      rw [hstep t, neg_smul, sub_eq_add_neg, sub_eq_add_neg]; abel, Finset.sum_range_succ]
    exact (nk.eval_add_le _ _).trans (add_le_add ih ((nk.eval_smul _ _).trans_le (by
      rw [abs_neg, abs_of_nonneg (hη_nn t)]; exact mul_le_of_le_one_right (hη_nn t) (hΔ t))))

/-- General iterate norm bound `nk.eval (W t) ≤ nk.eval (W 0) + ∑ s ∈ Finset.range t, η s`. -/
theorem eval_le_of_step_le {k d : ℕ} (nk : MatrixNormKind) {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη_nn : ∀ s, 0 ≤ η s) (hΔ : ∀ s, nk.eval (Δ s) ≤ 1)
    (hstep : ∀ s, W (s + 1) = W s - η s • Δ s) (t : ℕ) :
    nk.eval (W t) ≤ nk.eval (W 0) + ∑ s ∈ Finset.range t, η s :=
  (by rw [add_sub_cancel] : nk.eval (W t) = nk.eval (W 0 + (W t - W 0))).trans_le
    ((nk.eval_add_le _ _).trans (add_le_add le_rfl (eval_sub_init_le_sum nk hη_nn hΔ hstep t)))

/-- NSD iterate norm growth bound (`lem:nsd_Wt`, `main.tex:1389-1393`). -/
theorem nsd_eval_le {k d : ℕ} (nk : MatrixNormKind)
    {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk gradFn η W Δ) (t : ℕ) :
    nk.eval (W t) ≤ nk.eval (W 0) + ∑ s ∈ Finset.range t, η s :=
  eval_le_of_step_le nk hη_nn (fun s ↦ isSteepestStep_norm_le (isNSDTraj_step hW s))
    (fun s ↦ isNSDTraj_update hW s) t

end NSDCore

/-! ### 2. Reusable Exponential Sum & Power Learning-Rate Infrastructure -/

section RateInfra

private lemma sum_Ico_sub (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ s ∈ Finset.Ico M N, (f s - f (s + 1)) = f M - f N :=
  Nat.le_induction (by simp) (fun _ hN ih ↦ by rw [Finset.sum_Ico_succ_top hN, ih]; ring) N h

private lemma sum_range_sub_shift (f : ℝ → ℝ) (k : ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, (f ((s : ℝ) + k + 1) - f ((s : ℝ) + k)) = f ((t : ℝ) + k) - f k := by
  induction t with | zero => simp | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_right_comm (t : ℝ) 1 k]; ring

/-- Reusable exponential-decay sum bound (`cor:nsd`, `main.tex:1469`). -/
theorem sum_mul_exp_neg_sum_le {η : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s) {M t : ℕ} (hM : M ≤ t) :
    ∑ s ∈ Finset.Ico M t, η s * Real.exp (-c * ∑ τ ∈ Finset.Ico M s, η τ) ≤
      Real.exp (c * η 0) / c := by
  let φ : ℕ → ℝ := fun s ↦ Real.exp (-c * ∑ τ ∈ Finset.Ico M s, η τ)
  have hstep : ∀ s, M ≤ s → c * Real.exp (-c * η 0) * (η s * φ s) ≤ φ s - φ (s + 1) := fun s hs ↦ by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c * η s))
      (Real.exp_nonneg (-c * η s))
    rw [add_mul, one_mul, ← Real.exp_add, show c * η s + -c * η s = 0 by ring, Real.exp_zero] at hm
    have hη0 := Real.exp_le_exp.mpr (by nlinarith [hη_anti (Nat.zero_le s)] : -c * η 0 ≤ -c * η s)
    have hcoef : c * η s * Real.exp (-c * η 0) ≤ 1 - Real.exp (-c * η s) :=
      (mul_le_mul_of_nonneg_left hη0 (mul_nonneg hc.le (hη_nn s))).trans (by linarith)
    exact ((mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _ : 0 ≤ φ s)).trans_eq (by
      simp only [φ, Finset.sum_Ico_succ_top hs, mul_add, Real.exp_add]; ring)).trans_eq' (by ring)
  have htot : c * Real.exp (-c * η 0) * ∑ s ∈ Finset.Ico M t, η s * φ s ≤ 1 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun s hs ↦ hstep s (Finset.mem_Ico.mp hs).1).trans ?_
    rw [sum_Ico_sub φ hM, show φ M = 1 by simp [φ]]; exact sub_le_self 1 (Real.exp_nonneg _)
  exact ((le_div_iff₀' (mul_pos hc (Real.exp_pos _))).mpr htot).trans_eq
    (by rw [show -c * η 0 = -(c * η 0) by ring, Real.exp_neg]; field_simp)

/-- Canonical polynomial learning-rate schedule `η_t = c / (t + 2) ^ a`. -/
def powerLR (c a : ℝ) (t : ℕ) : ℝ := c / ((t : ℝ) + 2) ^ a
theorem powerLR_def (c a : ℝ) (t : ℕ) : powerLR c a t = c / ((t : ℝ) + 2) ^ a := (rfl)
theorem powerLR_pos {c : ℝ} (hc : 0 < c) (a : ℝ) (t : ℕ) : 0 < powerLR c a t :=
  div_pos hc (Real.rpow_pos_of_pos (by positivity) a)
theorem powerLR_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (t : ℕ) : 0 ≤ powerLR c a t :=
  div_nonneg hc (Real.rpow_nonneg (by positivity) a)
theorem powerLR_antitone {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) : Antitone (powerLR c a) :=
  fun _ _ hst ↦ div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos (by positivity) a)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hst 2) ha)
theorem powerLR_tendsto (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (powerLR c a) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha).comp
    (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop))

private lemma rpow_unit_step_mvt {m p : ℝ} (hm : 0 < m) :
    ∃ ξ ∈ Set.Ioo m (m + 1), (m + 1) ^ p - m ^ p = p * ξ ^ (p - 1) := by
  have hd : ∀ x ∈ Set.Icc m (m + 1), HasDerivAt (fun x : ℝ ↦ x ^ p) (p * x ^ (p - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm hx.1).ne')
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p) (fun x : ℝ ↦ p * x ^ (p - 1))
    (by linarith) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩
  rw [add_sub_cancel_left, div_one] at hs; exact ⟨ξ, hξ, hs.symm⟩

private lemma sum_add_two_rpow_ge {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    (((t : ℝ) + 2) ^ p - 2 ^ p) / p ≤ ∑ s ∈ Finset.range t, ((s : ℝ) + 2) ^ (p - 1) := by
  rw [← sum_range_sub_shift (fun x : ℝ ↦ x ^ p) 2 t, Finset.sum_div]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  obtain ⟨ξ, hξ, heq⟩ := rpow_unit_step_mvt (p := p) (by positivity : 0 < (s : ℝ) + 2)
  rw [div_le_iff₀ hp, heq]
  nlinarith [Real.rpow_le_rpow_of_nonpos (by positivity) hξ.1.le (by linarith : p - 1 ≤ 0), hp.le]

private lemma sum_add_two_rpow_le {p : ℝ} (hp1 : p ≤ 1) (hp0 : p ≠ 0) (t : ℕ) :
    ∑ s ∈ Finset.range t, ((s : ℝ) + 2) ^ (p - 1) ≤ (((t : ℝ) + 1) ^ p - 1) / p := by
  have htele := sum_range_sub_shift (fun x : ℝ ↦ x ^ p) 1 t; rw [Real.one_rpow] at htele
  rw [← htele, Finset.sum_div]; refine Finset.sum_le_sum fun s _ ↦ ?_
  obtain ⟨ξ, hξ, heq⟩ := rpow_unit_step_mvt (p := p) (by positivity : 0 < (s : ℝ) + 1)
  have hpow := Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) hξ.1)
    (hξ.2.le.trans_eq (by ring : (s : ℝ) + 1 + 1 = (s : ℝ) + 2)) (by linarith : p - 1 ≤ 0)
  rcases hp0.lt_or_gt with h | h <;> [rw [le_div_iff_of_neg h, heq]; rw [le_div_iff₀ h, heq]] <;>
    nlinarith

private lemma sum_powerLR_eq_mul_rpow (c a : ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, powerLR c a s = c * ∑ s ∈ Finset.range t, ((s : ℝ) + 2) ^ (-a) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
    rw [powerLR_def, Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- Lower bound for `∑ s ∈ range t, powerLR c a s` (`0 ≤ c`, `0 ≤ a < 1`). -/
theorem sum_powerLR_ge_of_lt_one {c a : ℝ} (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha : a < 1) (t : ℕ) :
    c * (((t : ℝ) + 2) ^ (1 - a) - 2 ^ (1 - a)) / (1 - a) ≤
      ∑ s ∈ Finset.range t, powerLR c a s := by
  have h := sum_add_two_rpow_ge (sub_pos.mpr ha) (by linarith) t
  rw [show 1 - a - 1 = -a by ring] at h; rw [sum_powerLR_eq_mul_rpow]
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq' (by ring)

/-- Lower bound for `∑ s ∈ range t, powerLR c 1 s` (`0 ≤ c`). -/
theorem sum_powerLR_ge_of_eq_one {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    c * (Real.log ((t : ℝ) + 2) - Real.log 2) ≤ ∑ s ∈ Finset.range t, powerLR c 1 s := by
  rw [sum_powerLR_eq_mul_rpow, ← sum_range_sub_shift Real.log 2 t]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hc
  have hs : 0 < (s : ℝ) + 2 := by positivity
  rw [← Real.log_div (by positivity) hs.ne', Real.rpow_neg hs.le, Real.rpow_one,
    show ((s : ℝ) + 2 + 1) / ((s : ℝ) + 2) = 1 + ((s : ℝ) + 2)⁻¹ by field_simp [hs.ne']]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((s : ℝ) + 2)⁻¹)]

/-- Asymptotic lower bound `(c / (2 (1 - a))) * t ^ (1 - a) ≤ ∑ powerLR c a` (`a < 1`). -/
theorem sum_powerLR_ge_rpow {c a : ℝ} (hc : 0 < c) (ha0 : 0 ≤ a) (ha : a < 1) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ t, T₀ ≤ t →
      (c / (2 * (1 - a))) * (t : ℝ) ^ (1 - a) ≤ ∑ s ∈ Finset.range t, powerLR c a s := by
  have hp : 0 < 1 - a := sub_pos.mpr ha
  obtain ⟨T₁, hT₁⟩ := (((tendsto_rpow_atTop hp).comp (Filter.tendsto_atTop_add_const_right
    Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).eventually
    (Filter.eventually_ge_atTop (2 * (2 : ℝ) ^ (1 - a)))).exists_forall_of_atTop
  refine ⟨max T₁ 1, le_max_right _ _, fun t ht ↦ ?_⟩
  have h2 : 2 * (2 : ℝ) ^ (1 - a) ≤ ((t : ℝ) + 2) ^ (1 - a) := hT₁ t ((le_max_left _ _).trans ht)
  have htpow := Real.rpow_le_rpow (Nat.cast_nonneg t) (by linarith : (t : ℝ) ≤ (t : ℝ) + 2) hp.le
  refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
    (1 / 2 : ℝ) * (t : ℝ) ^ (1 - a) ≤ ((t : ℝ) + 2) ^ (1 - a) - 2 ^ (1 - a)) hc.le)
    hp.le).trans_eq' (by field_simp [hp.ne'])).trans (sum_powerLR_ge_of_lt_one hc.le ha0 ha t)

/-- Explicit logarithmic lower bound `(c / 2) * log t ≤ ∑ powerLR c 1` (`1 ≤ t`). -/
theorem sum_powerLR_ge_log {c : ℝ} (hc : 0 ≤ c) {t : ℕ} (ht : 1 ≤ t) :
    (c / 2) * Real.log (t : ℝ) ≤ ∑ s ∈ Finset.range t, powerLR c 1 s := by
  have hlog := Real.log_le_log (by positivity) (by nlinarith : 4 * (t : ℝ) ≤ ((t : ℝ) + 2) ^ 2)
  rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr ht).ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  linarith [mul_le_mul_of_nonneg_left (by linarith :
    (1 / 2 : ℝ) * Real.log (t : ℝ) ≤ Real.log ((t : ℝ) + 2) - Real.log 2) hc,
    sum_powerLR_ge_of_eq_one hc t]

/-- Upper bound for `∑ s ∈ range t, powerLR c a s` (`0 ≤ c`, `0 ≤ a < 1`). -/
theorem sum_powerLR_le_of_lt_one {c a : ℝ} (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha : a < 1) (t : ℕ) :
    ∑ s ∈ Finset.range t, powerLR c a s ≤ c * (((t : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) := by
  have h := sum_add_two_rpow_le (by linarith : 1 - a ≤ 1) (sub_ne_zero.mpr ha.ne') t
  rw [show 1 - a - 1 = -a by ring] at h; rw [sum_powerLR_eq_mul_rpow]
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

/-- Upper bound for `∑ s ∈ range t, powerLR c 1 s` (`0 ≤ c`). -/
theorem sum_powerLR_le_of_eq_one {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    ∑ s ∈ Finset.range t, powerLR c 1 s ≤ c * Real.log ((t : ℝ) + 1) := by
  rw [sum_powerLR_eq_mul_rpow]; refine mul_le_mul_of_nonneg_left ?_ hc
  have htele := sum_range_sub_shift Real.log 1 t; rw [Real.log_one, sub_zero] at htele
  rw [← htele]; refine Finset.sum_le_sum fun s _ ↦ ?_
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((s : ℝ) + 1) / ((s : ℝ) + 1 + 1))
  rw [Real.log_div (by positivity) (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_one] at *
  linarith [show ((s : ℝ) + 1) / ((s : ℝ) + 1 + 1) - 1 = -((s : ℝ) + 2)⁻¹ by field_simp; ring]

private lemma sum_Ico_sq_le_range (c a : ℝ) (M t : ℕ) :
    ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤
      ∑ s ∈ Finset.range t, powerLR (c ^ 2) (2 * a) s := by
  have hsq : ∀ s, (powerLR c a s) ^ 2 = powerLR (c ^ 2) (2 * a) s := fun s ↦ by
    rw [powerLR_def, powerLR_def, div_pow, ← Real.rpow_natCast (((s : ℝ) + 2) ^ a) 2,
      ← Real.rpow_mul (by positivity), mul_comm a]; simp only [Nat.cast_ofNat]
  simp_rw [hsq]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ powerLR_nonneg (sq_nonneg c) _ _

/-- Squared learning-rate upper bound for `0 ≤ a < 1 / 2` and `1 ≤ t`. -/
theorem sum_powerLR_sq_le_lt_half {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (c : ℝ) (M : ℕ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤
      (c ^ 2 * 2 ^ (1 - 2 * a) / (1 - 2 * a)) * (t : ℝ) ^ (1 - 2 * a) := by
  have hp : 0 < 1 - 2 * a := by linarith
  have hpow := Real.rpow_le_rpow (by positivity)
    (by linarith [(Nat.one_le_cast (α := ℝ)).mpr ht] : (t : ℝ) + 1 ≤ 2 * (t : ℝ)) hp.le
  rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg t)] at hpow
  exact ((sum_Ico_sq_le_range c a M t).trans (sum_powerLR_le_of_lt_one (sq_nonneg c)
    (by linarith) (by linarith : 2 * a < 1) t)).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : ((t : ℝ) + 1) ^ (1 - 2 * a) - 1 ≤
        2 ^ (1 - 2 * a) * (t : ℝ) ^ (1 - 2 * a)) (sq_nonneg c)) hp.le).trans_eq (by ring))

/-- Squared learning-rate upper bound for `a = 1 / 2` and `2 ≤ t`. -/
theorem sum_powerLR_sq_le_eq_half (c : ℝ) (M : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    ∑ s ∈ Finset.Ico M t, (powerLR c (1 / 2) s) ^ 2 ≤ 2 * c ^ 2 * Real.log (t : ℝ) := by
  have ht2 : (t : ℝ) + 1 ≤ (t : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ t by exact_mod_cast ht]
  have hlog := (Real.log_le_log (by positivity) ht2).trans_eq (Real.log_pow (t : ℝ) 2)
  push_cast at hlog
  exact ((sum_Ico_sq_le_range c (1 / 2) M t).trans (by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using sum_powerLR_le_of_eq_one
      (sq_nonneg c) t)).trans ((mul_le_mul_of_nonneg_left hlog (sq_nonneg c)).trans_eq (by ring))

/-- Squared learning-rate uniform upper bound for `1 / 2 < a`. -/
theorem sum_powerLR_sq_le_gt_half {a : ℝ} (ha : 1 / 2 < a) (c : ℝ) (M t : ℕ) :
    ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤ c ^ 2 / (2 * a - 1) := by
  have hq : 0 < 2 * a - 1 := by linarith
  have hbd := sum_add_two_rpow_le (p := -(2 * a - 1)) (by linarith) (by linarith) t
  rw [show -(2 * a - 1) - 1 = -(2 * a) by ring] at hbd
  have hdiv : (((t : ℝ) + 1) ^ (-(2 * a - 1)) - 1) / (-(2 * a - 1)) ≤ 1 / (2 * a - 1) := by
    rw [← neg_div_neg_eq, neg_sub, neg_neg]; exact div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ (t : ℝ) + 1) (-(2 * a - 1))]) hq.le
  exact (sum_Ico_sq_le_range c a M t).trans ((sum_powerLR_eq_mul_rpow (c ^ 2) (2 * a) t).symm ▸
    ((mul_le_mul_of_nonneg_left (hbd.trans hdiv) (sq_nonneg c)).trans_eq (by ring)))

/-- Divergence `¬ Summable (powerLR c a)` for `0 < c` and `a ≤ 1`. -/
theorem powerLR_not_summable {c a : ℝ} (hc : 0 < c) (ha : a ≤ 1) : ¬ Summable (powerLR c a) := by
  intro hsum; obtain ⟨t, ht1, ht⟩ := ((Filter.eventually_ge_atTop 1).and
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hc)).eventually (Filter.eventually_gt_atTop (∑' s, powerLR c a s)))).exists
  exact absurd ((sum_powerLR_ge_log hc.le ht1).trans ((Finset.sum_le_sum fun s _ ↦ by
    rw [powerLR_def, powerLR_def, Real.rpow_one]
    exact div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (by positivity) a)
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (s : ℝ) + 2) ha).trans_eq
        (Real.rpow_one _))).trans (hsum.sum_le_tsum _ fun s _ ↦ powerLR_nonneg hc.le a s)))
    (not_le_of_gt ht)

/-- `powerLR c a` satisfies `AssLR1` whenever `0 < c` and `0 < a ≤ 1`. -/
theorem powerLR_satisfies_assLR1 {c a : ℝ} (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    AssLR1 (powerLR c a) :=
  (assLR1_iff (powerLR c a)).mpr
    ⟨powerLR_antitone hc.le ha0.le, powerLR_tendsto c ha0, powerLR_not_summable hc ha1⟩

end RateInfra

/-! ### 3. General Descent-to-Margin Theorem and NSD Convergence -/

section NSDConvergence

variable {n k d : ℕ}

/-- Exact cross-entropy loss at zero matrix (`ceLoss data 0 = log k ≥ log 2 / n`). -/
theorem ceLoss_zero_ge_log_two (data : Dataset n k d) (hn : 0 < n) (hk : 2 ≤ k) :
    Real.log 2 / (n : ℝ) ≤ ceLoss data 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n, Real.log (1 + ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data 0 i c)) = Real.log (k : ℝ) := fun i ↦ by
    simp_rw [show ∀ c : Fin k, Real.exp (-logitDiff data 0 i c) = 1 from fun c ↦ by
      simp [logitDiff_def], Finset.filter_ne', Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [show (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Nat.add_sub_cancel' (by omega)]
  rw [ceLoss_eq_log_one_add_sum_exp]; simp_rw [hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hn_pos.ne', one_mul]
  exact (div_le_self (Real.log_nonneg one_le_two) (Nat.one_le_cast.mpr hn)).trans
    (Real.log_le_log zero_lt_two (by exact_mod_cast hk))

/-- Given proxy descent from `t₁` onward and `AssLR1 η`, produces `t₂ > t₁` after which
`L(W_t) ≤ log 2 / n` and bounds `∑_{s < t₂} η_s`. -/
theorem exists_time_ceLoss_le_of_descent {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hη : AssLR1 η) (t₁ : ℕ)
    {c_desc : ℝ} (hc_desc : 0 < c_desc) (hdec : ∀ t, t₁ ≤ t →
      ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - c_desc * η t * ceProxy data (W t)) :
    ∃ t₂ : ℕ, t₁ < t₂ ∧ ∑ s ∈ Finset.range t₂, η s ≤ ∑ s ∈ Finset.range t₁, η s + η 0 +
        (2 * ceLoss data (W t₁)) / (c_desc * (Real.log 2 / (n : ℝ))) ∧
      ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ) := by classical
  let Ltilde := Real.log 2 / (n : ℝ); let R := (2 * ceLoss data (W t₁)) / (c_desc * Ltilde)
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη s).le
  have hLt_pos : 0 < Ltilde := div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hn)
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg zero_le_two (ceLoss_nonneg data _)) (by positivity)
  have hex : ∃ t : ℕ, t₁ + 1 ≤ t ∧ R < ∑ s ∈ Finset.Ico t₁ t, η s := by
    by_contra! hno; refine assLR1_not_summable hη (summable_of_sum_range_le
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
  have hG_star : ceProxy data (W t_star) ≤ Ltilde / 2 := by
    have hmin_mul : c_desc * ceProxy data (W t_star) * ∑ s ∈ Finset.Ico t₁ t₂, η s ≤
        ceLoss data (W t₁) := by
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun s hs ↦ (mul_le_mul_of_nonneg_left
        (ht_star_min s hs) (mul_nonneg hc_desc.le (hη_nn s))).trans_eq' (by ring)).trans ?_
      exact (Finset.sum_le_sum fun s hs ↦ by linarith [hdec s (Finset.mem_Ico.mp hs).1]).trans
        ((sum_Ico_sub (fun s ↦ ceLoss data (W s)) (by omega)).trans_le
          (by linarith [ceLoss_nonneg data (W t₂)]))
    have hlt := mul_lt_mul_of_pos_left ht₂.2 (mul_pos hc_desc (div_pos hLt_pos zero_lt_two))
    rw [show c_desc * (Ltilde / 2) * R = ceLoss data (W t₁) by
      dsimp only [R]; field_simp [hc_desc.ne', hLt_pos.ne']] at hlt
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hc_desc (lt_of_le_of_lt hR_nn ht₂.2))
  have hL2_le : Ltilde / 2 ≤ 1 / (2 * (n : ℝ)) := by
    dsimp only [Ltilde]; rw [div_div, mul_comm (n : ℝ) 2]; exact div_le_div_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos zero_lt_two]) (by positivity)
  exact ⟨t₂, ht₂.1, hsum_range_le, fun t ht ↦ (hL_anti t_star t hts.1 (hts.2.le.trans ht)).trans
    ((ceLoss_le_two_mul_ceProxy_of_ceProxy_le hn (hG_star.trans hL2_le)).trans (by linarith))⟩

/-- Exponential loss decay `L(W_t) ≤ (log 2 / n) * exp (-(c_desc / 2) * ∑_{s=t₂}^{t-1} η_s)`. -/
theorem ceLoss_le_exp_of_descent {data : Dataset n k d} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) {t₂ : ℕ} {c_desc : ℝ} (hc_desc : 0 ≤ c_desc)
    (hη_nn : ∀ s, 0 ≤ η s) (hL : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    (hdec : ∀ t, t₂ ≤ t → ceLoss data (W (t + 1)) ≤
      ceLoss data (W t) - c_desc * η t * ceProxy data (W t)) {t : ℕ} (ht : t₂ ≤ t) :
    ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(c_desc / 2) * ∑ s ∈ Finset.Ico t₂ t, η s) := by
  induction t, ht using Nat.le_induction with | base => simp [hL t₂ le_rfl] | succ m hm ih =>
    have hstep1 : ceLoss data (W (m + 1)) ≤ (1 - (c_desc / 2) * η m) * ceLoss data (W m) := by
      nlinarith [mul_le_mul_of_nonneg_left (ceLoss_le_two_mul_ceProxy_of_ceLoss_le hn (hL m hm))
        (mul_nonneg hc_desc (hη_nn m)), hdec m hm]
    refine ((hstep1.trans (mul_le_mul_of_nonneg_right ((Real.add_one_le_exp
      (-(c_desc / 2) * η m)).trans_eq' (by ring)) (ceLoss_nonneg data _))).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))).trans_eq ?_
    rw [Finset.sum_Ico_succ_top hm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf

/-- Abstract descent-to-margin-convergence theorem (`thm:nsd`, `main.tex:1404-1440`). -/
theorem abstract_nsd_marginGap {data : Dataset n k d} {nk : MatrixNormKind} {η : ℕ → ℝ}
    {W : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) {t₂ : ℕ} (ht₂ : 0 < t₂) {c_decay C_err : ℝ} (hc_decay : 0 < c_decay)
    (hnorm : ∀ t, nk.eval (W t) ≤ nk.eval (W 0) + ∑ s ∈ Finset.range t, η s)
    (hloss_le : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤ Real.log 2 / (n : ℝ))
    (hloss_exp : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-c_decay * ∑ s ∈ Finset.Ico t₂ t, η s))
    (hmargin_lb : ∀ t, t₂ ≤ t →
      maxMargin data nk * ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) -
          C_err * ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2 ≤ unnormMargin data (W t))
    (hsmall : ∀ s, t₂ ≤ s → C_err * η s ≤ maxMargin data nk / 4) :
    ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        max (2 * maxMargin data nk) (8 * max (maxMargin data nk *
            (nk.eval (W 0) / η 0 + 1)) (max (maxMargin data nk) C_err)) *
          ((∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
          ∑ s ∈ Finset.range t, η s := by
  intro t ht
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  let γ := maxMargin data nk; let B₁ := ∑ s ∈ Finset.range t₂, η s
  let A := ∑ s ∈ Finset.Ico t₂ t, η s * Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ)
  let Q := ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2; let S₂ := ∑ s ∈ Finset.Ico t₂ t, η s
  let S := ∑ s ∈ Finset.range t, η s; have hη_pos := assLR1_pos hη
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (hη_pos 0)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂))
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (hη_pos t₂)
    (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_Ico.mpr ⟨le_rfl, ht⟩))
  have hS_split : S = B₁ + S₂ := (Finset.sum_range_add_sum_Ico η ht.le).symm
  have hS_pos : 0 < S := hS_split ▸ add_pos hB₁_pos hS₂_pos
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hη_nn s) (Real.exp_nonneg _)
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun s _ ↦ sq_nonneg (η s)
  have hnorm_pos : 0 < nk.eval (W t) := lt_of_le_of_ne (nk.eval_nonneg _) fun h0 ↦ by
    have hL_lt : ceLoss data (W t) < Real.log 2 / (n : ℝ) := (hloss_exp t ht.le).trans_lt
      (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by nlinarith)))
    linarith [ceLoss_zero_ge_log_two data hn hk, (nk.eval_eq_zero_iff _).mp h0.symm ▸ hL_lt]
  let C := max (2 * γ) (8 * max (γ * (nk.eval (W 0) / η 0 + 1)) (max γ C_err))
  refine ⟨hnorm_pos, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnorm_pos).mpr
    (unnormMargin_le_maxMargin_mul data nk (W t) hn hk))), neg_sub]
  rcases le_or_gt S₂ B₁ with hcase | hcase
  · obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data (W t) hn hk
    have h1 : γ - unnormMargin data (W t) / nk.eval (W t) ≤ γ := by
      linarith [div_nonneg (heq ▸ logitDiff_nonneg_of_ceLoss_le hn (hloss_le t ht.le) i c hc)
        hnorm_pos.le]
    have : 2 * γ ≤ C := le_max_left _ _; exact h1.trans ((le_div_iff₀ hS_pos).mpr (by nlinarith))
  · have hL_pos : ∀ s, 0 < ceLoss data (W s) := fun s ↦
      lt_of_lt_of_le (ceProxy_pos data (W s) hn hk) (ceProxy_le_ceLoss data (W s))
    have hrat1 : ∀ s, t₂ ≤ s → 1 / 2 ≤ ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦
      (le_div_iff₀ (hL_pos s)).mpr
        (by linarith [ceLoss_le_two_mul_ceProxy_of_ceLoss_le hn (hloss_le s hs)])
    have hrat2 : ∀ s, t₂ ≤ s → 1 - Real.exp (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ) ≤
        ceProxy data (W s) / ceLoss data (W s) := fun s hs ↦ by
      have h1 := (mul_le_mul_of_nonneg_left (hloss_exp s hs) (Nat.cast_nonneg n)).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
      have h2 := mul_le_of_le_one_left (Real.exp_nonneg (-c_decay * ∑ τ ∈ Finset.Ico t₂ s, η τ))
        (by linarith [Real.log_le_sub_one_of_pos zero_lt_two] : Real.log 2 / 2 ≤ 1)
      linarith [(ceProxy_div_ceLoss_bounds (hL_pos s)).1]
    have hnorm_ge : S / 8 ≤ nk.eval (W t) := by
      have hsum : (γ / 4) * S₂ ≤ γ * ∑ s ∈ Finset.Ico t₂ t, η s *
          (ceProxy data (W s) / ceLoss data (W s)) - C_err * Q := by
        dsimp only [S₂, Q]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hg := (Finset.mem_Ico.mp hs).1
        linarith [mul_le_mul_of_nonneg_left (hrat1 s hg) (mul_nonneg hγ.le (hη_nn s)),
          mul_le_mul_of_nonneg_right (hsmall s hg) (hη_nn s),
          show C_err * (η s) ^ 2 = C_err * η s * η s by ring]
      have hq : (γ / 4) * S₂ ≤ unnormMargin data (W t) := by
        dsimp only [S₂, Q] at hsum ⊢; linarith [hmargin_lb t ht.le]
      nlinarith [unnormMargin_le_maxMargin_mul data nk (W t) hn hk]
    have hmargin_sharp : γ * S₂ - γ * A - C_err * Q ≤ unnormMargin data (W t) := by
      have hsum : S₂ - A ≤
          ∑ s ∈ Finset.Ico t₂ t, η s * (ceProxy data (W s) / ceLoss data (W s)) := by
        dsimp only [S₂, A]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun s hs ↦ ?_
        linarith [mul_le_mul_of_nonneg_left (hrat2 s (Finset.mem_Ico.mp hs).1) (hη_nn s)]
      dsimp only [S₂, A, Q] at hsum ⊢; nlinarith [hmargin_lb t ht.le]
    have hW0_le : nk.eval (W 0) ≤ (nk.eval (W 0) / η 0) * B₁ :=
      (le_of_eq (by field_simp [(hη_pos 0).ne'])).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := η) (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ht₂))
        (div_nonneg (nk.eval_nonneg (W 0)) (hη_pos 0).le))
    let M₁ := max (γ * (nk.eval (W 0) / η 0 + 1)) (max γ C_err)
    have hM₁_nn : 0 ≤ M₁ := le_trans hγ.le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hnum_le : γ * nk.eval (W t) - unnormMargin data (W t) ≤ M₁ * (A + B₁ + Q) := by
      nlinarith [hnorm t, (le_max_left _ _ : γ * (nk.eval (W 0) / η 0 + 1) ≤ M₁),
        (le_trans (le_max_left _ _) (le_max_right _ _) : γ ≤ M₁),
        (le_trans (le_max_right _ _) (le_max_right _ _) : C_err ≤ M₁)]
    have hABQ_nn : 0 ≤ A + B₁ + Q := add_nonneg (add_nonneg hA_nn hB₁_pos.le) hQ_nn
    rw [show γ - unnormMargin data (W t) / nk.eval (W t) =
        (γ * nk.eval (W t) - unnormMargin data (W t)) / nk.eval (W t) by field_simp [hnorm_pos.ne']]
    exact (div_le_div₀ (mul_nonneg hM₁_nn hABQ_nn) hnum_le (by positivity) hnorm_ge).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _ : 8 * M₁ ≤ C)
        hABQ_nn) hS_pos.le).trans_eq' (by ring))

/-- Explicit NSD margin-gap convergence (`thm:nsd`, `main.tex:1404-1408`) retaining
`∑_{s < t₂} η_s ≤ C₀ * n * (1 + L(W₀))` for rate specialization (`cor:nsd`). -/
theorem nsd_marginGap_explicit {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) (hB : AssDataBound data B) (hW : IsNSDTraj nk (ceGrad data) η W Δ) :
    ∃ (t₂ : ℕ) (C C₀ : ℝ), 0 < C ∧ 0 < C₀ ∧
      ∑ s ∈ Finset.range t₂, η s ≤ C₀ * (n : ℝ) * (1 + ceLoss data (W 0)) ∧
      ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
        |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
          C * ((∑ s ∈ Finset.Ico t₂ t,
              η s * Real.exp (-(maxMargin data nk / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
            ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
            ∑ s ∈ Finset.range t, η s := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  have hB_pos := assDataBound_pos hB; have hη_anti := assLR1_antitone hη
  have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (assLR1_pos hη s).le
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0); let α₁ := α₂ / γ
  have hα₂_pos : 0 < α₂ := by positivity
  obtain ⟨t₁, ht₁⟩ := ((assLR1_tendsto hη).eventually
    (gt_mem_nhds (by positivity : 0 < 1 / (4 * α₁)))).exists_forall_of_atTop
  have hdec_t₁ : ∀ t, t₁ ≤ t → ceLoss data (W (t + 1)) ≤
      ceLoss data (W t) - (γ / 2) * η t * ceProxy data (W t) := fun t ht ↦ by
    have hα_le : α₁ * η t ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (ht₁ t ht).le
      (div_pos hα₂_pos hγ).le).trans_eq (by dsimp only [α₁, γ]; field_simp [hα₂_pos.ne', hγ.ne'])
    nlinarith [nsd_descent hn hk hsep hB hη_anti hη_nn hW t,
      mul_nonneg (mul_nonneg hγ.le (hη_nn t)) (ceProxy_nonneg data (W t))]
  obtain ⟨t₂, ht₁₂, hsum_t₂, hloss_le⟩ :=
    exists_time_ceLoss_le_of_descent hn hη t₁ (by positivity : 0 < γ / 2) hdec_t₁
  have hloss_exp : ∀ t, t₂ ≤ t → ceLoss data (W t) ≤
      (Real.log 2 / (n : ℝ)) * Real.exp (-(γ / 4) * ∑ s ∈ Finset.Ico t₂ t, η s) := fun t ht ↦
    (ceLoss_le_exp_of_descent hn (by positivity : 0 ≤ γ / 2) hη_nn hloss_le
      (fun s hs ↦ hdec_t₁ s (ht₁₂.le.trans hs)) ht).trans_eq (by ring_nf)
  have hsmall : ∀ s, t₂ ≤ s → α₂ * η s ≤ γ / 4 := fun s hs ↦
    (mul_le_mul_of_nonneg_left (ht₁ s (ht₁₂.le.trans hs)).le hα₂_pos.le).trans_eq
      (by dsimp only [α₁]; field_simp [hγ.ne', hα₂_pos.ne'])
  have hgap := abstract_nsd_marginGap hn hk hsep hη (Nat.lt_of_le_of_lt (Nat.zero_le t₁) ht₁₂)
    (by positivity : 0 < γ / 4) (fun t ↦ nsd_eval_le nk hη_nn hW t) hloss_le hloss_exp
    (fun t ht ↦ nsd_unnormMargin hn hk hB hη_anti hη_nn hW hloss_le ht) hsmall
  let S₀ := ∑ s ∈ Finset.range t₁, η s; have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun s _ ↦ hη_nn s
  have hWt₁_le : ceLoss data (W t₁) ≤ ceLoss data (W 0) + 2 * B * S₀ := by
    nlinarith [eval_sub_init_le_sum nk hη_nn (fun s ↦ isSteepestStep_norm_le (isNSDTraj_step hW s))
      (fun s ↦ isNSDTraj_update hW s) t₁, abs_ceLoss_sub_le hB nk (W t₁) (W 0),
      le_abs_self (ceLoss data (W t₁) - ceLoss data (W 0)), hB_pos.le]
  let C := max (2 * γ) (8 * max (γ * (nk.eval (W 0) / η 0 + 1)) (max γ α₂))
  let C₀ := S₀ + η 0 + 4 * max 1 (2 * B * S₀) / (γ * Real.log 2)
  have hsum_C₀ : ∑ s ∈ Finset.range t₂, η s ≤ C₀ * (n : ℝ) * (1 + ceLoss data (W 0)) := by
    have hnum : ceLoss data (W t₁) ≤ max 1 (2 * B * S₀) * (1 + ceLoss data (W 0)) := by
      nlinarith [le_max_left (1 : ℝ) (2 * B * S₀), le_max_right (1 : ℝ) (2 * B * S₀),
        ceLoss_nonneg data (W 0)]
    have hfrac : (2 * ceLoss data (W t₁)) / ((γ / 2) * (Real.log 2 / (n : ℝ))) ≤
        (4 * max 1 (2 * B * S₀) / (γ * Real.log 2)) * (n : ℝ) * (1 + ceLoss data (W 0)) :=
      ((mul_le_mul_of_nonneg_left hnum (by positivity :
          0 ≤ 4 * (n : ℝ) / (γ * Real.log 2))).trans_eq (by ring)).trans_eq'
        (by field_simp [(Nat.cast_pos.mpr hn).ne', hγ.ne', (Real.log_pos one_lt_two).ne']; ring)
    have hpre : S₀ + η 0 ≤ (S₀ + η 0) * ((n : ℝ) * (1 + ceLoss data (W 0))) :=
      le_mul_of_one_le_right (add_nonneg hS₀_nn (hη_nn 0))
        (by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn, ceLoss_nonneg data (W 0)])
    dsimp only [C₀]; linarith
  exact ⟨t₂, C, C₀, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    add_pos_of_nonneg_of_pos (add_nonneg hS₀_nn (hη_nn 0)) (by positivity), hsum_C₀, hgap⟩

/-- General NSD margin-gap convergence theorem (`thm:nsd`, `main.tex:1404-1408`). -/
theorem nsd_marginGap_general {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) (hB : AssDataBound data B) (hW : IsNSDTraj nk (ceGrad data) η W Δ) :
    ∃ (t₂ : ℕ) (C : ℝ), 0 < C ∧ ∀ t, t₂ < t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * ((∑ s ∈ Finset.Ico t₂ t,
            η s * Real.exp (-(maxMargin data nk / 4) * ∑ τ ∈ Finset.Ico t₂ s, η τ)) +
          ∑ s ∈ Finset.range t₂, η s + ∑ s ∈ Finset.Ico t₂ t, (η s) ^ 2) /
          ∑ s ∈ Finset.range t, η s :=
  let ⟨t₂, C, _, hC, _, _, hgap⟩ := nsd_marginGap_explicit hn hk hsep hη hB hW; ⟨t₂, C, hC, hgap⟩

end NSDConvergence

/-! ### 4. Polynomial Learning-Rate Convergence Rates (`thm:nsd_main`, `cor:nsd`) -/

section NSDRates

variable {n k d : ℕ}

private lemma nsd_marginGap_rate_core {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c a) W Δ) {T₁ : ℕ} {g den : ℕ → ℝ} {M_Q c_den : ℝ}
    (hMQ : 0 < M_Q) (hcden : 0 < c_den) (hn_le : ∀ t, T₁ ≤ t → (n : ℝ) ≤ g t)
    (hQ_bd : ∀ M t, T₁ ≤ t → ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤ M_Q * g t)
    (hden_bd : ∀ t, T₁ ≤ t → c_den * den t ≤ ∑ s ∈ Finset.range t, powerLR c a s)
    (hden_pos : ∀ t, T₁ ≤ t → 0 < den t) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤ C * g t / den t := by
  have hη := powerLR_satisfies_assLR1 hc ha0 ha1
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  obtain ⟨t₂, C, C₀, hC, hC₀, hsum_t₂, hgap⟩ := nsd_marginGap_explicit hn hk hsep hη hB hW
  let C_A := Real.exp ((maxMargin data nk / 4) * powerLR c a 0) / (maxMargin data nk / 4)
  let C_B := C₀ * (1 + ceLoss data (W 0))
  have hCA_pos : 0 < C_A := by positivity
  have hCB_pos : 0 < C_B := mul_pos hC₀ (by linarith [ceLoss_nonneg data (W 0)])
  refine ⟨C * (C_A + C_B + M_Q) / c_den, max (t₂ + 1) T₁, by positivity, fun t ht ↦ ?_⟩
  have ht_gt : t₂ < t := Nat.lt_of_succ_le ((le_max_left _ _).trans ht)
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ht_gt; refine ⟨hnorm_pos, ?_⟩
  have hA := sum_mul_exp_neg_sum_le (by positivity : 0 < maxMargin data nk / 4)
    (assLR1_antitone hη) (fun s ↦ (assLR1_pos hη s).le) ht_gt.le
  have hng := hn_le t ht₁; have hden := hden_bd t ht₁; have hdpos := hden_pos t ht₁
  have hsum_pos := lt_of_lt_of_le (mul_pos hcden hdpos) hden
  calc |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk|
      ≤ C * (C_A * g t + C_B * g t + M_Q * g t) / ∑ s ∈ Finset.range t, powerLR c a s :=
        hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (hA.trans (le_mul_of_one_le_right hCA_pos.le (((Nat.one_le_cast (α := ℝ)).mpr hn).trans
            hng))) (hsum_t₂.trans ((mul_le_mul_of_nonneg_left hng hCB_pos.le).trans_eq'
            (by dsimp only [C_B]; ring)))) (hQ_bd t₂ t ht₁)) hC.le) hsum_pos.le)
    _ ≤ C * (C_A + C_B + M_Q) * g t / (c_den * den t) :=
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC.le (by positivity))
          ((Nat.cast_nonneg n).trans hng)) (mul_pos hcden hdpos) hden).trans_eq' (by ring)
    _ = C * (C_A + C_B + M_Q) / c_den * g t / den t := by ring

/-- Regime 1 (`0 < a < 1 / 2`) of `cor:nsd` (`main.tex:1450`). -/
theorem nsd_marginGap_rate_lt_half {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha : a < 1 / 2)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c a) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * ((t : ℝ) ^ (1 - 2 * a) + (n : ℝ)) / (t : ℝ) ^ (1 - a) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc ha0.le (by linarith : a < 1)
  have ⟨h12a, h1a⟩ : 0 < 1 - 2 * a ∧ 0 < 1 - a := ⟨by linarith, by linarith⟩
  exact nsd_marginGap_rate_core hn hk hsep hB hc ha0 (by linarith) hW
    (by positivity : 0 < c ^ 2 * 2 ^ (1 - 2 * a) / (1 - 2 * a))
    (by positivity : 0 < c / (2 * (1 - a)))
    (fun t _ ↦ le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg t) _))
    (fun M t ht ↦ (sum_powerLR_sq_le_lt_half ha0.le ha c M (hT_sum.trans ht)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by positivity)))
    hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)

/-- Regime 2 (`a = 1 / 2`) of `cor:nsd` and `thm:nsd_main` (`main.tex:422-429, 1451`). -/
theorem nsd_marginGap_rate_eq_half {data : Dataset n k d} {nk : MatrixNormKind} {B c : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c (1 / 2)) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * (Real.log (t : ℝ) + (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc (a := 1/2) (by norm_num) (by norm_num)
  refine nsd_marginGap_rate_core (T₁ := max T_sum 2) hn hk hsep hB hc (by norm_num) (by norm_num)
    hW (by positivity : 0 < 2 * c ^ 2) hc
    (fun t ht ↦ le_add_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))))
    (fun M t ht ↦ (sum_powerLR_sq_le_eq_half c M ((le_max_right T_sum 2).trans ht)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by positivity)))
    (fun t ht ↦ (hsum_lb t ((le_max_left T_sum 2).trans ht)).trans_eq' (by norm_num))
    (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ t)) _)

/-- Headline theorem `thm:nsd_main` (`main.tex:422-429`) for `η_t = c / (t + 2) ^ (1 / 2)`. -/
theorem nsd_main {data : Dataset n k d} {nk : MatrixNormKind} {B c : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c (1 / 2)) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      maxMargin data nk - unnormMargin data (W t) / nk.eval (W t) ≤
        C * (Real.log (t : ℝ) + (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, T₀, hC, hbd⟩ := nsd_marginGap_rate_eq_half hn hk hsep hB hc hW
  exact ⟨C, T₀, hC, fun t ht ↦
    ⟨(hbd t ht).1, (neg_sub _ _).symm.trans_le ((neg_le_abs _).trans (hbd t ht).2)⟩⟩

/-- Regime 3 (`1 / 2 < a < 1`) of `cor:nsd` (`main.tex:1452`). -/
theorem nsd_marginGap_rate_gt_half {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 1 / 2 < a) (ha1 : a < 1)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c a) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * (n : ℝ) / (t : ℝ) ^ (1 - a) := by
  obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc (by linarith : 0 ≤ a) ha1
  exact nsd_marginGap_rate_core hn hk hsep hB hc (by linarith) ha1.le hW
    (div_pos (sq_pos_of_pos hc) (by linarith)) (div_pos hc (by linarith))
    (fun _ _ ↦ le_rfl) (fun M t _ ↦ (sum_powerLR_sq_le_gt_half ha0 c M t).trans
      (le_mul_of_one_le_right (div_nonneg (sq_nonneg c) (by linarith)) (by exact_mod_cast hn)))
    hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)

/-- Regime 4 (`a = 1`) of `cor:nsd` (`main.tex:1453`). -/
theorem nsd_marginGap_rate_eq_one {data : Dataset n k d} {nk : MatrixNormKind} {B c : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (hW : IsNSDTraj nk (ceGrad data) (powerLR c 1) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * (n : ℝ) / Real.log (t : ℝ) :=
  nsd_marginGap_rate_core (T₁ := 2) hn hk hsep hB hc zero_lt_one le_rfl hW
    (by norm_num; exact sq_pos_of_pos hc : 0 < c ^ 2 / (2 * (1 : ℝ) - 1))
    (by positivity : 0 < c / 2) (fun _ _ ↦ le_rfl)
    (fun M t _ ↦ (sum_powerLR_sq_le_gt_half (by norm_num : (1 / 2 : ℝ) < 1) c M t).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn : (1 : ℝ) ≤ n)))
    (fun _ ht ↦ sum_powerLR_ge_log hc.le (by omega))
    (fun t ht ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < t)))

/-- Unified four-regime margin convergence rates (`cor:nsd`, `main.tex:1445-1457`). -/
theorem nsd_marginGap_rates {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (ceGrad data) (powerLR c a) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        if a < 1 / 2 then C * ((t : ℝ) ^ (1 - 2 * a) + (n : ℝ)) / (t : ℝ) ^ (1 - a)
        else if a = 1 / 2 then C * (Real.log (t : ℝ) + (n : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ)
        else if a < 1 then C * (n : ℝ) / (t : ℝ) ^ (1 - a)
        else C * (n : ℝ) / Real.log (t : ℝ) := by
  by_cases hlt : a < 1 / 2
  · simpa only [hlt, ↓reduceIte] using nsd_marginGap_rate_lt_half hn hk hsep hB hc ha0 hlt hW
  · by_cases heq : a = 1 / 2
    · subst heq; simpa only [lt_irrefl, ↓reduceIte] using
        nsd_marginGap_rate_eq_half hn hk hsep hB hc hW
    · by_cases hlt1 : a < 1
      · simpa only [hlt, heq, hlt1, ↓reduceIte] using nsd_marginGap_rate_gt_half hn hk hsep hB hc
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) hlt1 hW
      · simpa only [hlt, heq, hlt1, ↓reduceIte] using nsd_marginGap_rate_eq_one hn hk hsep hB hc
          ((le_antisymm ha1 (not_lt.mp hlt1)).symm ▸ hW)

end NSDRates

end Papers.arxiv_2502_04664
