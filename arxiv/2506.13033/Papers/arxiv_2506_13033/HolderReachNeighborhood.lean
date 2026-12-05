module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.QuadraticAccelerationV3

import Papers.arxiv_2506_13033.HolderPerturbation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Neighborhood Entry under Locally Hölder-Smooth Hessian

Formalization of the locally Hölder-smooth Hessian (`\alpha_H > 0`) neighborhood-entry bound
(`\label{la:lem:ct-perturbed}`, `appendices/app_local_acceleration.tex`, lines 2741–2878) in
`arXiv:2506.13033v3` under standard Lean axioms:

- `perturbed_reach_neighborhood_holder`: entry of `m_t` into `[m / \gamma, (1 + \delta_m) m]`
  for `1 < \gamma` and `HasLocallyHolderHessianAt`.
-/

namespace Papers.arxiv_2506_13033

open Set

public section

private lemma isSmoothStronglyConvex_m_le_L {d : ℕ} [NeZero d] {L m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f) : m ≤ L := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have hne : v ≠ 0 := by
    intro h
    have h0 : v 0 = (0 : ℝ) := by rw [h]; rfl
    have h1 : v 0 = (1 : ℝ) := by simp [v]
    linarith
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1 := hf.half_mul_norm_sub_minimizer_sq_le (minimizer f + v)
  have h2 := hf.sub_minimizer_le_half_mul_norm_sub_sq (minimizer f + v)
  rw [add_sub_cancel_left] at h1 h2
  nlinarith

private lemma isSmoothStronglyConvex_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) : 0 < L ∧ 0 < m := by
  rw [isSmoothStronglyConvex_def] at hf
  exact ⟨hf.1, hf.2.1⟩

private lemma one_le_omega_of_hasInitialModeBound {d : ℕ} [NeZero d] {ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar x₀ : EuclideanSpace ℝ (Fin d)}
    (hinit : HasInitialModeBound ω f xStar x₀) (hx₀ : x₀ ≠ xStar) : 1 ≤ ω := by
  rw [hasInitialModeBound_def] at hinit
  have hnorm_pos : 0 < ‖x₀ - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀))
  have hle : eigenCoord f xStar (x₀ - xStar) 0 ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
    rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x₀ - xStar)]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  nlinarith [hinit.1, hinit.2]

private lemma plateau_card_lt_of_reach {d : ℕ}
    {L m LBar δu δm γ δLam ω M₁ αPhi' r' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLLBar : L < LBar)
    (hδu : 0 < δu) (hδm : δu < δm) (hω : 0 < ω)
    (hM₁_sec : quadSecantConst LBar L m γ δLam ≤ M₁)
    (hr₀_pos : 0 < accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) (LBar / m) * (LBar / m)))
    (hM₁_r2 : δu / (accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) (LBar / m) * (LBar / m))) ^ 2 ≤
      M₁)
    (hM₁_r4 : quadSecantConst LBar L m γ δLam /
      (accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) (LBar / m) * (LBar / m))) ^ 4 ≤ M₁)
    (hαPhi'_pos : 0 < αPhi') (hαPhi'_le : αPhi' ≤ 1 / LBar)
    (hr'_lo : accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) (LBar / m) * (LBar / m)) ≤ r')
    (hr'_lt : r' < 1)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hω_ge : 1 ≤ ω)
    (hphi_bound : ∀ ℓ ∈ Icc ((1 + ((1 + δm) / (1 + δu) - 1)) * m) (LBar / (1 + δu)),
      phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 ≤
        accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) (LBar / m) * (LBar / m)) ^
          (1 + αPhi' * (ℓ - (1 + ((1 + δm) / (1 + δu) - 1)) * m)))
    (hsec : ∀ {ℓ₀ : ℝ} {a s : ℕ}, m ≤ ℓ₀ → (1 + δu) * ℓ₀ ≤ LBar → a ≤ s →
      (∀ k ≤ s, (1 + δm) * m < mEst k) → (∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ₀) →
      x (s + 1) ≠ x s ∧
        effectiveCurvature f (x (s + 1)) (x s) - ℓ₀ ≤
          δu / 2 * ℓ₀ + 2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s - a)) * ℓ₀)
    {t : ℕ} (hgt_t : (1 + δm) * m < mEst t)
    {v : ℝ} (hv : v ∈ Finset.image mEst (Finset.range t)) :
    let δl := (1 + δm) / (1 + δu) - 1
    let C_log := -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r'
    ↑{k ∈ Finset.range t | mEst k = v}.card <
      C_log * (1 / (1 + αPhi' * (v / (1 + δu) - (1 + δl) * m))) := by
  intro δl C_log
  rw [isNagFreeTrajectory_def] at htraj
  set S := {k ∈ Finset.range t | mEst k = v}
  have hS_ne : S.Nonempty := by
    rw [Finset.mem_image] at hv
    rcases hv with ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  set a := S.min' hS_ne
  set s := S.max' hS_ne
  have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
  have hs_mem : s ∈ S := Finset.max'_mem S hS_ne
  have ha_lt : a < t := (Finset.mem_filter.mp ha_mem).1 |> Finset.mem_range.mp
  have hs_lt : s < t := (Finset.mem_filter.mp hs_mem).1 |> Finset.mem_range.mp
  have hva : mEst a = v := (Finset.mem_filter.mp ha_mem).2
  have hvs : mEst s = v := (Finset.mem_filter.mp hs_mem).2
  have has : a ≤ s := Finset.min'_le S s hs_mem
  have hant : Antitone mEst := htraj.2.2.2.1
  have hm0_le : mEst 0 ≤ L := htraj.2.2.2.2.1
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr₀_pos hr'_lo
  have hlog_r'_neg : Real.log r' < 0 := Real.log_neg hr'_pos hr'_lt
  have hL_div_m : 1 ≤ L / m := (one_le_div hm).mpr hmL
  have hsec_pos : 0 < quadSecantConst LBar L m γ δLam :=
    quadSecantConst_pos hm (lt_trans (lt_of_lt_of_le hm hmL) hLLBar)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hsec_pos hM₁_sec
  have hδl_pos : 0 < δl := by
    dsimp [δl]
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  have hv_gt : (1 + δm) * m < v := by
    rw [← hvs]
    exact lt_of_lt_of_le hgt_t (hant (le_of_lt hs_lt))
  have hv_le : v ≤ L := by
    rw [← hva]
    exact le_trans (hant (Nat.zero_le a)) hm0_le
  set ℓ₀ := v / (1 + δu)
  have h1δu_pos : 0 < 1 + δu := by linarith
  have hℓ₀_lo : (1 + δl) * m ≤ ℓ₀ := by
    have h1 : (1 + δl) * m = ((1 + δm) * m) / (1 + δu) := by dsimp [δl]; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (le_of_lt hv_gt) (le_of_lt h1δu_pos)
  have hℓ₀_ge_m : m ≤ ℓ₀ := by
    have : m ≤ (1 + δl) * m := by nlinarith
    exact le_trans this hℓ₀_lo
  have hℓ₀_pos : 0 < ℓ₀ := lt_of_lt_of_le hm hℓ₀_ge_m
  have hℓ₀_hi : (1 + δu) * ℓ₀ ≤ LBar := by
    have : (1 + δu) * ℓ₀ = v := mul_div_cancel₀ v (ne_of_gt h1δu_pos)
    rw [this]
    exact le_of_lt (lt_of_le_of_lt hv_le hLLBar)
  have hℓ₀_div : ℓ₀ ≤ LBar / (1 + δu) := (le_div_iff₀' h1δu_pos).mpr hℓ₀_hi
  set E := 1 + αPhi' * (ℓ₀ - (1 + δl) * m)
  have hE_ge : 1 ≤ E := by
    dsimp [E]
    nlinarith [sub_nonneg.mpr hℓ₀_lo]
  have hE_pos : 0 < E := by linarith
  have hE_le_two : E ≤ 2 := by
    have hℓ₀_le_LBar : ℓ₀ ≤ LBar := by
      have h1 : ℓ₀ ≤ LBar / (1 + δu) := hℓ₀_div
      have h2 : LBar / (1 + δu) ≤ LBar := div_le_self (by linarith) (by linarith)
      exact le_trans h1 h2
    have hdiff_le : ℓ₀ - (1 + δl) * m ≤ LBar := by
      have : 0 ≤ (1 + δl) * m := by nlinarith
      linarith
    have hLBar_pos : 0 < LBar := by linarith
    have hprod : αPhi' * (ℓ₀ - (1 + δl) * m) ≤ 1 := by
      calc αPhi' * (ℓ₀ - (1 + δl) * m) ≤ (1 / LBar) * LBar := by
            gcongr
        _ = 1 := by field_simp [ne_of_gt hLBar_pos]
    dsimp [E]
    linarith
  set K := 8 * (L / m) ^ 2 * M₁ * ω / δu
  have hK_ge : 8 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 ≤ K := by
    have h8 : 8 * (L / m) ^ 2 * M₁ * ω / δu ≥ 8 * 1 ^ 2 * M₁ * 1 / δu := by
      have h1 : 1 ≤ (L / m) ^ 2 := by nlinarith
      have hM : 0 ≤ M₁ := le_of_lt hM₁_pos
      have hL2 : 0 ≤ (L / m) ^ 2 := by positivity
      gcongr
    have h8' : 8 * (1 : ℝ) ^ 2 * M₁ * 1 / δu = 8 * (M₁ / δu) := by ring
    have hr₂ : 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 ≤ M₁ / δu := by
      have hdiv : (δu / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2) / δu ≤ M₁ / δu :=
        div_le_div_of_nonneg_right hM₁_r2 (le_of_lt hδu)
      have heq : (δu / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2) / δu =
          1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 := by
        field_simp [ne_of_gt hδu, ne_of_gt hr₀_pos]
      rwa [← heq]
    calc 8 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2
        = 8 * (1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2) := by ring
      _ ≤ 8 * (M₁ / δu) := by gcongr
      _ = 8 * (1 : ℝ) ^ 2 * M₁ * 1 / δu := by ring
      _ ≤ K := h8
  have hK_gt_inv_r2 : 1 / r' ^ 2 < K := by
    have h1 : 1 / r' ^ 2 ≤ 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 := by
      gcongr
    have h2 : 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 <
        8 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 := by
      have hpos : 0 < 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 := by positivity
      linarith [show 8 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2 =
        8 * (1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 2) from by ring]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hK_ge)
  have hC_gt_two : 2 < C_log := by
    have hlog_lt : -2 * Real.log r' < Real.log K := by
      have hpos : 0 < 1 / r' ^ 2 := by positivity
      have h := Real.log_lt_log hpos hK_gt_inv_r2
      rw [one_div, Real.log_inv, Real.log_pow] at h
      simpa [neg_mul] using h
    have hneg : 0 < -Real.log r' := neg_pos.mpr hlog_r'_neg
    have hC_eq : C_log = Real.log K / (-Real.log r') := by
      dsimp [C_log]
      rw [neg_div, div_neg]
    rw [hC_eq, lt_div_iff₀ hneg]
    linarith
  rw [← div_eq_mul_one_div, lt_div_iff₀ hE_pos]
  by_cases hcard1 : S.card = 1
  · rw [hcard1, Nat.cast_one, one_mul]
    exact lt_of_le_of_lt hE_le_two hC_gt_two
  · have hS_sub : S ⊆ Finset.Icc a s := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hS_le : S.card ≤ s - a + 1 := by
      have hcard := Nat.card_Icc a s
      have h1 : S.card ≤ (Finset.Icc a s).card := Finset.card_le_card hS_sub
      omega
    have ha_lt_s : a < s := by
      rcases eq_or_lt_of_le has with h_eq | h_lt
      · exfalso
        rw [h_eq] at hS_sub
        have hle1 : S.card ≤ 1 := by
          calc S.card ≤ (Finset.Icc s s).card := Finset.card_le_card hS_sub
            _ = 1 := by simp
        have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
        omega
      · exact h_lt
    set s' := s - 1
    have has' : a ≤ s' := Nat.le_sub_one_of_lt ha_lt_s
    have hs'_succ : s' + 1 = s := Nat.sub_add_cancel (Nat.one_le_of_lt ha_lt_s)
    have hconst' : ∀ k ∈ Finset.Icc a s', mEst k = (1 + δu) * ℓ₀ := by
      intro k hk
      have hka : a ≤ k := (Finset.mem_Icc.mp hk).1
      have hks : k ≤ s := le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le s 1)
      have h1 : v ≤ mEst k := by rw [← hvs]; exact hant hks
      have h2 : mEst k ≤ v := by rw [← hva]; exact hant hka
      have hkv : mEst k = v := le_antisymm h2 h1
      rw [hkv, mul_div_cancel₀ v (ne_of_gt h1δu_pos)]
    have hgt' : ∀ k ≤ s', (1 + δm) * m < mEst k := by
      intro k hk
      have hks : k ≤ t := le_trans hk (le_trans (Nat.sub_le s 1) (le_of_lt hs_lt))
      exact lt_of_lt_of_le hgt_t (hant hks)
    obtain ⟨hne_s', hcurv_s'⟩ := hsec hℓ₀_ge_m hℓ₀_hi has' hgt' hconst'
    have hmEst_s'_le : mEst s' ≤ effectiveCurvature f (x (s' + 1)) (x s') := by
      by_contra hlt_curv
      push Not at hlt_curv
      have hdrop := htraj.2.2.2.2.2.2.2 s' hne_s' hlt_curv
      have hm_s'_eq : mEst (s' + 1) = mEst s' := by
        have h1 : mEst (s' + 1) = v := by rw [hs'_succ, hvs]
        have h2 : mEst s' = (1 + δu) * ℓ₀ := hconst' s' (Finset.mem_Icc.mpr ⟨has', le_rfl⟩)
        rw [h1, h2, mul_div_cancel₀ v (ne_of_gt h1δu_pos)]
      linarith
    have hmEst_s'_eq : mEst s' = (1 + δu) * ℓ₀ :=
      hconst' s' (Finset.mem_Icc.mpr ⟨has', le_rfl⟩)
    rw [hmEst_s'_eq] at hmEst_s'_le
    have hdelta_bound : δu / 2 ≤
        2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
          phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a)) * ℓ₀ / ℓ₀ := by
      have h1 : δu / 2 * ℓ₀ ≤
          2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a)) * ℓ₀ := by
        linarith
      exact (le_div_iff₀ hℓ₀_pos).mpr h1
    have hdelta_bound' : δu / 2 ≤
        2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
          phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a)) := by
      rwa [mul_div_cancel_right₀ _ (ne_of_gt hℓ₀_pos)] at hdelta_bound
    set K₄ := 4 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω / δu
    have hK₄_pos : 0 < K₄ := by positivity
    have hphi_pow : 1 ≤ K₄ * (phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2) ^ (s' - a) := by
      have hpow : phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a)) =
          (phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2) ^ (s' - a) := by
        rw [pow_mul]
      rw [← hpow]
      have hmul : 1 ≤ (2 / δu) * (2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
          phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a))) := by
        calc (1 : ℝ) = (2 / δu) * (δu / 2) := by field_simp [ne_of_gt hδu]
          _ ≤ (2 / δu) * (2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
              phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a))) := by
            gcongr
      calc (1 : ℝ) ≤ (2 / δu) * (2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a))) := hmul
        _ = K₄ * phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s' - a)) := by
          dsimp [K₄]; ring
    have hphi_le_rpow : phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2 ≤ r' ^ E := by
      have h1 := hphi_bound ℓ₀ ⟨hℓ₀_lo, hℓ₀_div⟩
      have h2 : accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ^ E ≤ r' ^ E :=
        Real.rpow_le_rpow (le_of_lt hr₀_pos) hr'_lo (le_of_lt hE_pos)
      exact le_trans h1 h2
    have hphi_nn : 0 ≤ phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2 := sq_nonneg _
    have hr_bound : 1 ≤ K₄ * r' ^ ((↑(s' - a) : ℝ) * E) := by
      have hpow_le : (phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2) ^ (s' - a) ≤ (r' ^ E) ^ (s' - a) :=
        pow_le_pow_left₀ hphi_nn hphi_le_rpow (s' - a)
      have hrpow_eq : (r' ^ E) ^ (s' - a) = r' ^ ((↑(s' - a) : ℝ) * E) := by
        rw [← Real.rpow_natCast (r' ^ E), ← Real.rpow_mul (le_of_lt hr'_pos), mul_comm]
      calc (1 : ℝ) ≤ K₄ * (phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2) ^ (s' - a) := hphi_pow
        _ ≤ K₄ * (r' ^ E) ^ (s' - a) := by gcongr
        _ = K₄ * r' ^ ((↑(s' - a) : ℝ) * E) := by rw [hrpow_eq]
    have hs'a_bound : (↑(s' - a) : ℝ) * E ≤ -Real.log K₄ / Real.log r' := by
      have hrpow_ge : K₄⁻¹ ≤ r' ^ ((↑(s' - a) : ℝ) * E) := by
        rw [inv_eq_one_div, div_le_iff₀' hK₄_pos]
        exact hr_bound
      have hlog_le := Real.log_le_log (inv_pos.mpr hK₄_pos) hrpow_ge
      rw [Real.log_inv, Real.log_rpow hr'_pos] at hlog_le
      have hneg : 0 < -Real.log r' := neg_pos.mpr hlog_r'_neg
      have hdiv_eq : -Real.log K₄ / Real.log r' = Real.log K₄ / (-Real.log r') := by
        rw [neg_div, div_neg]
      rw [hdiv_eq, le_div_iff₀ hneg]
      linarith
    have hcard_bound : (S.card : ℝ) ≤ (↑(s' - a) : ℝ) + 2 := by
      have hnat : S.card ≤ s' - a + 2 := by omega
      exact_mod_cast hnat
    have hKK4 : K / K₄ = 2 * M₁ / quadSecantConst LBar L m γ δLam := by
      have hL_pos' : 0 < L := lt_of_lt_of_le hm hmL
      dsimp [K, K₄]
      field_simp [ne_of_gt hL_pos', ne_of_gt hm, ne_of_gt hδu, ne_of_gt hω, ne_of_gt hsec_pos,
        ne_of_gt (lt_trans hL_pos' hLLBar)]
      ring
    have hKK4_gt : (1 / r' ^ 4) < K / K₄ := by
      have hr4 : 1 / r' ^ 4 ≤
          1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 := by gcongr
      have hr4' : 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 <
          2 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 := by
        have hpos : 0 < 1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 := by positivity
        linarith [show 2 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 =
          2 * (1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4) from by ring]
      have hM : 2 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 ≤
          2 * M₁ / quadSecantConst LBar L m γ δLam := by
        have hdiv : (quadSecantConst LBar L m γ δLam /
            (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4) /
            quadSecantConst LBar L m γ δLam ≤ M₁ / quadSecantConst LBar L m γ δLam :=
          div_le_div_of_nonneg_right hM₁_r4 (le_of_lt hsec_pos)
        have h1 : (quadSecantConst LBar L m γ δLam /
            (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4) /
            quadSecantConst LBar L m γ δLam =
            1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4 := by
          field_simp [ne_of_gt hsec_pos]
        rw [h1] at hdiv
        calc 2 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4
            = 2 * (1 / (accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))) ^ 4) := by ring
          _ ≤ 2 * (M₁ / quadSecantConst LBar L m γ δLam) := by gcongr
          _ = 2 * M₁ / quadSecantConst LBar L m γ δLam := by ring
      rw [hKK4]
      exact lt_of_le_of_lt hr4 (lt_of_lt_of_le hr4' hM)
    have hlog_gap : 4 < C_log - (-Real.log K₄ / Real.log r') := by
      have hlog_lt := Real.log_lt_log (by positivity : 0 < 1 / r' ^ 4) hKK4_gt
      rw [one_div, Real.log_inv, Real.log_pow, Real.log_div (by positivity) (ne_of_gt hK₄_pos)]
        at hlog_lt
      have hneg : 0 < -Real.log r' := neg_pos.mpr hlog_r'_neg
      have hdiv : 4 < (Real.log K - Real.log K₄) / (-Real.log r') := by
        rw [lt_div_iff₀ hneg]
        push_cast at hlog_lt
        linarith
      calc (4 : ℝ) < (Real.log K - Real.log K₄) / (-Real.log r') := hdiv
        _ = C_log - (-Real.log K₄ / Real.log r') := by dsimp [C_log]; ring
    calc (S.card : ℝ) * E ≤ ((↑(s' - a) : ℝ) + 2) * E := by gcongr
      _ = (↑(s' - a) : ℝ) * E + 2 * E := by ring
      _ ≤ -Real.log K₄ / Real.log r' + 4 := by linarith
      _ < C_log := by linarith

/-- Perturbed neighborhood entry under `1 < γ` and locally
Hölder-continuous Hessian: for any trajectory in a sufficiently small ball around the minimizer
satisfying weak geometric updates and eigenvalue separation, the curvature lower-bound estimate
reaches `[m / γ, (1 + δm) * m]` within logarithmic time. -/
theorem perturbed_reach_neighborhood_holder {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : δu < δm) (hγ : 1 < γ)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    have δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ αPhi > 0, ∃ ε > 0,
      ∀ {r' : ℝ}, accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ≤ r' → r' < 1 →
        ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
          IsNagFreeTrajectory L f LBar x y mEst →
          SatisfiesGeometricUpdateWeak m γ mEst →
          HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
          HasInitialModeBound ω f (minimizer f) (x 0) →
          x 0 ≠ minimizer f →
          ‖x 0 - minimizer f‖ ≤ ε →
          ∀ (t : ℕ),
            -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' *
                ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
                  1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) ≤ ↑t →
            mEst t ∈ Icc (m / γ) ((1 + δm) * m) := by
  intro δl
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := isSmoothStronglyConvex_m_le_L hf
  have hδm_pos : 0 < δm := lt_trans hδu hδm
  have hδl_pos : 0 < δl := by
    dsimp [δl]
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  obtain ⟨αPhi, hαPhi_pos, hphi_bound⟩ :=
    exists_alphaPhi_phiRatio_sq_le_rpow_of_pos (LBar := LBar) hδu hδl_pos hm
  obtain ⟨ε, hε_pos, hsec⟩ :=
    perturbed_secant_sub_le_of_plateau_holder hf hH hLLBar hδu hδm_pos hδLam hω
  set LBar_pos : 0 < LBar := lt_trans hL_pos hLLBar
  set αPhi' := min αPhi (1 / LBar)
  have hαPhi'_pos : 0 < αPhi' := lt_min hαPhi_pos (one_div_pos.mpr LBar_pos)
  set r₀ := accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))
  set M₀ := quadSecantConst LBar L m γ δLam
  have hM₀_pos : 0 < M₀ := quadSecantConst_pos hm LBar_pos
  by_cases hLm : (1 + δm) * m < L
  · have hκ_gt : 1 + δl < LBar / m := by
      have h1 : 1 + δl < 1 + δm := by
        dsimp [δl]
        have : (1 + δm) / (1 + δu) < 1 + δm := div_lt_self (by linarith) (by linarith)
        linarith
      have h2 : 1 + δm < L / m := (lt_div_iff₀ hm).mpr hLm
      have h3 : L / m < LBar / m := div_lt_div_of_pos_right hLLBar hm
      exact lt_trans h1 (lt_trans h2 h3)
    have hr₀_mem : rPhi δu δl (LBar / m) ∈ Ioo 0 1 := rPhi_mem_Ioo hδu hδl_pos hκ_gt
    have hr₀_eq : rPhi δu δl (LBar / m) ^ 2 = r₀ :=
      rPhi_sq_eq_accRate hδu hδl_pos (le_of_lt hκ_gt)
    have hr₀_pos : 0 < r₀ := by rw [← hr₀_eq]; exact sq_pos_of_pos hr₀_mem.1
    have hr₀_lt : r₀ < 1 := by
      rw [← hr₀_eq]
      nlinarith [hr₀_mem.1, hr₀_mem.2]
    set M₁ := max M₀ (max (δu / r₀ ^ 2) (M₀ / r₀ ^ 4))
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
    refine ⟨M₁, hM₁_pos, αPhi', hαPhi'_pos, ε, hε_pos, ?_⟩
    intro r' hr'_lo hr'_lt x y mEst htraj hgeom hsep hinit hx₀_ne hx₀_eps t ht_bound
    have htraj' := htraj
    rw [isNagFreeTrajectory_def] at htraj'
    have hgeom' := hgeom
    rw [satisfiesGeometricUpdateWeak_def] at hgeom'
    refine ⟨hgeom'.2.1 t, ?_⟩
    by_contra hgt
    push Not at hgt
    have hω_ge : 1 ≤ ω := one_le_omega_of_hasInitialModeBound hinit hx₀_ne
    have hr'_pos : 0 < r' := lt_of_lt_of_le hr₀_pos hr'_lo
    have hlog_r'_neg : Real.log r' < 0 := Real.log_neg hr'_pos hr'_lt
    have hM₁_sec : M₀ ≤ M₁ := le_max_left _ _
    have hM₁_r2 : δu / r₀ ^ 2 ≤ M₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM₁_r4 : M₀ / r₀ ^ 4 ≤ M₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hC_log_gt : 2 < -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' := by
      have hL_div_m : 1 ≤ L / m := (one_le_div hm).mpr hmL
      have h8 : 8 * (L / m) ^ 2 * M₁ * ω / δu ≥ 8 / r₀ ^ 2 := by
        have h1 : 1 ≤ (L / m) ^ 2 := by nlinarith
        have hM : δu / r₀ ^ 2 ≤ M₁ := hM₁_r2
        calc 8 / r₀ ^ 2 = 8 * 1 * (δu / r₀ ^ 2) * 1 / δu := by
              field_simp [ne_of_gt hδu, ne_of_gt hr₀_pos]
          _ ≤ 8 * (L / m) ^ 2 * M₁ * ω / δu := by gcongr
      have hgt1 : 1 / r' ^ 2 < 8 * (L / m) ^ 2 * M₁ * ω / δu := by
        have h1 : 1 / r' ^ 2 ≤ 1 / r₀ ^ 2 := by gcongr
        have h2 : 1 / r₀ ^ 2 < 8 / r₀ ^ 2 := by
          have : 0 < 1 / r₀ ^ 2 := by positivity
          linarith [show 8 / r₀ ^ 2 = 8 * (1 / r₀ ^ 2) from by ring]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h8)
      have hlog_lt := Real.log_lt_log (by positivity : 0 < 1 / r' ^ 2) hgt1
      rw [one_div, Real.log_inv, Real.log_pow] at hlog_lt
      have hneg : 0 < -Real.log r' := neg_pos.mpr hlog_r'_neg
      have hdiv_eq : -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
          Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') := by
        rw [neg_div, div_neg]
      rw [hdiv_eq, lt_div_iff₀ hneg]
      push_cast at hlog_lt
      linarith
    have hC_log_pos : 0 < -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' := by linarith
    have hsum_pos : 0 < ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
        1 / (1 + αPhi' * m * (1 + δl) * (γ ^ j - 1)) := by
      have h0_mem : 0 ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      have hterm0 : (1 : ℝ) / (1 + αPhi' * m * (1 + δl) * (γ ^ (0 : ℕ) - 1)) = 1 := by simp
      have hnn : ∀ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
          0 ≤ 1 / (1 + αPhi' * m * (1 + δl) * (γ ^ j - 1)) := by
        intro j _
        have hγj : 1 ≤ γ ^ j := one_le_pow₀ (le_of_lt hγ)
        have : 0 ≤ αPhi' * m * (1 + δl) * (γ ^ j - 1) := by
          have : 0 ≤ γ ^ j - 1 := sub_nonneg.mpr hγj
          positivity
        positivity
      have hge1 : 1 ≤ ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
          1 / (1 + αPhi' * m * (1 + δl) * (γ ^ j - 1)) := by
        calc (1 : ℝ) = 1 / (1 + αPhi' * m * (1 + δl) * (γ ^ (0 : ℕ) - 1)) := hterm0.symm
          _ ≤ ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
              1 / (1 + αPhi' * m * (1 + δl) * (γ ^ j - 1)) :=
            Finset.single_le_sum hnn h0_mem
      linarith
    have ht_pos : 1 ≤ t := by
      have hpos_t : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (mul_pos hC_log_pos hsum_pos) ht_bound
      exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos_t)
    have hphi_bound' : ∀ ℓ ∈ Icc ((1 + δl) * m) (LBar / (1 + δu)),
        phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 ≤ r₀ ^ (1 + αPhi' * (ℓ - (1 + δl) * m)) := by
      intro ℓ hℓ
      have h1 := hphi_bound ℓ hℓ
      have hexp_le : 1 + αPhi' * (ℓ - (1 + δl) * m) ≤ 1 + αPhi * (ℓ - (1 + δl) * m) := by
        have hdiff : 0 ≤ ℓ - (1 + δl) * m := sub_nonneg.mpr hℓ.1
        gcongr
        exact min_le_left _ _
      have h2 : r₀ ^ (1 + αPhi * (ℓ - (1 + δl) * m)) ≤ r₀ ^ (1 + αPhi' * (ℓ - (1 + δl) * m)) :=
        Real.rpow_le_rpow_of_exponent_ge hr₀_pos (le_of_lt hr₀_lt) hexp_le
      exact le_trans h1 h2
    have hplateau : ∀ v ∈ Finset.image mEst (Finset.range t),
        ↑{k ∈ Finset.range t | mEst k = v}.card <
          (-Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r') *
            (1 / (1 + αPhi' * (v / (1 + δu) - (1 + δl) * m))) := by
      intro v hv
      exact plateau_card_lt_of_reach hm hmL hLLBar hδu hδm hω hM₁_sec hr₀_pos hM₁_r2 hM₁_r4
        hαPhi'_pos (min_le_right _ _) hr'_lo hr'_lt htraj hω_ge hphi_bound'
        (fun h1 h2 h3 h4 h5 ↦ hsec htraj hgeom hsep hinit hx₀_ne hx₀_eps h1 h2 h3 h4 h5) hgt hv
    have ht_lt := geometric_antitone_plateau_sum_lt_of_one_lt hm hγ hδu hδm hC_log_pos hαPhi'_pos
      htraj'.2.2.2.1 htraj'.2.2.2.2.1 hgeom ht_pos hgt hplateau
    linarith
  · push Not at hLm
    refine ⟨1, one_pos, αPhi', hαPhi'_pos, ε, hε_pos, ?_⟩
    intro r' _ _ x y mEst htraj hgeom _ _ _ _ t _
    rw [isNagFreeTrajectory_def] at htraj
    rw [satisfiesGeometricUpdateWeak_def] at hgeom
    exact ⟨hgeom.2.1 t, le_trans (htraj.2.2.2.1 (Nat.zero_le t)) (le_trans htraj.2.2.2.2.1 hLm)⟩

end

end Papers.arxiv_2506_13033
