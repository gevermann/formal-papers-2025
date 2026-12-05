module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Asymptotic Decay of the Unfloored Continuous-Delay Recurrence

This module formalizes the late-time power-law and subleading logarithmic asymptotics (Endnote
`\bibitem{Noteosc}`) for positive, antitone solutions of the unfloored continuous-delay survival
recurrence with critical logarithmic trap profile `hodTrapProfile (hodCritCoeff q) b` in
`arXiv:2503.08171v1`, under standard Lean axioms.

## Main declarations

* `tendsto_unflooredDelaySol_noteosc`: any non-rapidly-decaying solution `S` of
  `IsUnflooredDelaySol q (hodCritCoeff q) b S` satisfies
  `t ^ hodBeta q b * S t / α = 1 + hodEps q b * log t / t + O(t⁻¹)` for some `α > 0`.
* `exists_unflooredDelaySol_noteosc`: explicit construction of a solution `S` and amplitude `α > 0`
  satisfying the Endnote `\bibitem{Noteosc}` asymptotic expansion.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` and Endnote `\bibitem{Noteosc}`:
  `tendsto_unflooredDelaySol_noteosc`, `exists_unflooredDelaySol_noteosc`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_08171

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ s ∈ Finset.Ico k n, (f s - f (s + 1)) = f k - f n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m), ih (Nat.le_add_right k m)]
    ring

private lemma sum_Ico_inv_sq_le {t N : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    ∑ s ∈ Finset.Ico t N, ((s : ℝ) ^ 2)⁻¹ ≤ 2 / (t : ℝ) := by
  calc ∑ s ∈ Finset.Ico t N, ((s : ℝ) ^ 2)⁻¹
      ≤ ∑ s ∈ Finset.Ico t N, (2 / (s : ℝ) - 2 / ((s : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast ht.trans (Finset.mem_Ico.mp hs).1
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have hid : (2 / (s : ℝ) - 2 / ((s : ℝ) + 1)) * (s : ℝ) ^ 2 =
            2 * (s : ℝ) / ((s : ℝ) + 1) := by
          field_simp [show (s : ℝ) ≠ 0 by linarith]; ring
        rw [hid, le_div_iff₀ (by linarith)]
        linarith
    _ = 2 / (t : ℝ) - 2 / (N : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          sum_Ico_sub_eq (fun s : ℕ ↦ 2 / (s : ℝ)) htN
    _ ≤ 2 / (t : ℝ) := by linarith [show 0 ≤ 2 / (N : ℝ) by positivity]

private lemma sum_Ico_log_div_sq_abs_le {t N : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    |∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
      ((Real.log (t : ℝ) + 1) / (t : ℝ) - (Real.log (N : ℝ) + 1) / (N : ℝ))| ≤ 2 / (t : ℝ) := by
  let F : ℕ → ℝ := fun s ↦ (Real.log (s : ℝ) + 1) / (s : ℝ)
  rw [show (Real.log (t : ℝ) + 1) / (t : ℝ) - (Real.log (N : ℝ) + 1) / (N : ℝ) = F t - F N from rfl,
    ← sum_Ico_sub_eq F htN, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans
    (sum_Ico_inv_sq_le ht htN))
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast ht.trans (Finset.mem_Ico.mp hs).1
  set x : ℝ := (s : ℝ)
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hs1
  have hlog_x : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hd_hi : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    rw [← Real.log_div (by positivity) hx0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [hx0.ne']; ring)
  have hd_lo : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
    rw [Real.log_div hx0.ne' (by positivity)] at h
    linarith [show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring]
  have hid : Real.log x / x ^ 2 - (F s - F (s + 1)) =
      (Real.log x - x * (1 - x * (Real.log (x + 1) - Real.log x))) / (x ^ 2 * (x + 1)) := by
    have hx1 : ((s + 1 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
    dsimp only [F]; rw [hx1]; change Real.log x / x ^ 2 - ((Real.log x + 1) / x -
      (Real.log (x + 1) + 1) / (x + 1)) = _
    field_simp [hx0.ne']; ring
  have hxd_pos : 0 ≤ 1 - x * (Real.log (x + 1) - Real.log x) := by
    linarith [(le_div_iff₀' hx0).mp hd_hi]
  have hxd_hi : (x + 1) * (1 - x * (Real.log (x + 1) - Real.log x)) ≤ 1 := by
    have h1 : 1 ≤ (x + 1) * (Real.log (x + 1) - Real.log x) := (div_le_iff₀' (by linarith)).mp hd_lo
    nlinarith
  have hnum_hi : x * (1 - x * (Real.log (x + 1) - Real.log x)) ≤ 1 := by nlinarith
  have hnum_abs : |Real.log x - x * (1 - x * (Real.log (x + 1) - Real.log x))| ≤ x + 1 :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hx0.le hxd_pos]⟩
  have hden_pos : 0 < x ^ 2 * (x + 1) := mul_pos (sq_pos_of_pos hx0) (by linarith)
  rw [hid, abs_div, abs_of_pos hden_pos]
  exact (div_le_div_of_nonneg_right hnum_abs hden_pos.le).trans_eq
    (by field_simp [hx0.ne'])

private lemma unflooredDelaySol_tendsto_pos {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {S : ℕ → ℝ}
    (hS : IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S)
    (h_nontriv : ¬ Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 0)) :
    ∃ α : ℝ, 0 < α ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 α) := by
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  obtain ⟨T_ch, _, hch⟩ := choose_delay_threshold q hq0 hq1 b
  obtain ⟨T_rec, hrec⟩ := eventually_atTop.mp hS.2.2.2
  let T₀ := max T_ch (max T_rec 1)
  let z : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) ^ β * S t
  have hz_anti : Antitone (fun k : ℕ ↦ z (k + T₀)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    let t := k + T₀
    have ht_ch : T_ch ≤ t := (le_max_left _ _).trans (Nat.le_add_left T₀ k)
    have ht_rec : T_rec ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans
      (Nat.le_add_left T₀ k)
    have hlin : S t ≤ linInterp S ((t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1) :=
      linInterp_ge_of_antitone_le hS.2.2.1 (by linarith [(hch t ht_ch).1])
    have hrpow : (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) =
        β / ((t : ℝ) + 1) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 (by positivity)
    have hS_step : S (t + 1) ≤ (1 - β / ((t : ℝ) + 1)) * S t := by
      rw [hrec t ht_rec, hrpow]; nlinarith [show 0 < β / ((t : ℝ) + 1) by positivity]
    have hexp_le : 1 - β / ((t : ℝ) + 1) ≤ ((t : ℝ) + 1) ^ β / ((t : ℝ) + 2) ^ β := by
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hlog : Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1)) ≤ 1 / ((t : ℝ) + 1) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
      have harg : -β / ((t : ℝ) + 1) ≤ -β * Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1)) := by
        rw [show -β / ((t : ℝ) + 1) = -β * (1 / ((t : ℝ) + 1)) by ring]
        exact mul_le_mul_of_nonpos_left hlog (by linarith)
      calc 1 - β / ((t : ℝ) + 1)
          = -β / ((t : ℝ) + 1) + 1 := by ring
        _ ≤ Real.exp (-β / ((t : ℝ) + 1)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-β * Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1))) := Real.exp_le_exp.mpr harg
        _ = (((t : ℝ) + 2) / ((t : ℝ) + 1)) ^ (-β) := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by positivity)]
        _ = ((t : ℝ) + 1) ^ β / ((t : ℝ) + 2) ^ β := by
            rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
              inv_div]
    have h2pos : 0 < ((t : ℝ) + 2) ^ β := by positivity
    dsimp only [z]
    rw [show k + 1 + T₀ = t + 1 by dsimp only [t]; omega,
      show ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 by push_cast; ring]
    calc ((t : ℝ) + 2) ^ β * S (t + 1)
        ≤ ((t : ℝ) + 2) ^ β * ((1 - β / ((t : ℝ) + 1)) * S t) :=
          mul_le_mul_of_nonneg_left hS_step h2pos.le
      _ ≤ ((t : ℝ) + 2) ^ β * ((((t : ℝ) + 1) ^ β / ((t : ℝ) + 2) ^ β) * S t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (hS.2.1 t).le) h2pos.le
      _ = ((t : ℝ) + 1) ^ β * S t := by field_simp [h2pos.ne']
  have hbdd : BddBelow (Set.range fun k ↦ z (k + T₀)) :=
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ mul_nonneg (by positivity) (hS.2.1 _).le⟩
  let α := ⨅ k : ℕ, z (k + T₀)
  have hz_lim : Tendsto z atTop (𝓝 α) :=
    (tendsto_add_atTop_iff_nat T₀).mp (tendsto_atTop_ciInf hz_anti hbdd)
  have hratio : Tendsto (fun t : ℕ ↦ ((t : ℝ) / ((t : ℝ) + 1)) ^ β) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - 1 / ((t : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)).congr fun x ↦ (one_div ((x : ℝ) + 1)).symm
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h2 : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) :=
      h1.congr' (by filter_upwards [eventually_ge_atTop 1] with t _; field_simp; ring)
    simpa only [Real.one_rpow] using h2.rpow_const (Or.inl one_ne_zero)
  have hy_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * S t) atTop (𝓝 α) := by
    have heq : (fun t : ℕ ↦ ((t : ℝ) / ((t : ℝ) + 1)) ^ β * z t) =ᶠ[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ β * S t := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      dsimp only [z]
      rw [Real.div_rpow (by positivity) (by positivity)]
      field_simp [show ((t : ℝ) + 1) ^ β ≠ 0 by positivity]
    simpa only [one_mul] using (hratio.mul hz_lim).congr' heq
  have hα0 : 0 ≤ α := le_ciInf fun k ↦ mul_nonneg (by positivity) (hS.2.1 _).le
  refine ⟨α, lt_of_le_of_ne hα0 (fun h ↦ h_nontriv (h ▸ hy_lim)), hy_lim⟩

private lemma unflooredDelaySol_rough_rate {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {S : ℕ → ℝ}
    (hS : IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S)
    {α : ℝ} (hα : 0 < α)
    (hy_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 α)) :
    ∃ (T₁ : ℕ) (C₃ C₄ C_lin C_diff : ℝ),
      4 ≤ T₁ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C_lin ∧ 0 ≤ C_diff ∧
      ∀ t : ℕ, T₁ ≤ t →
        let u := (t : ℝ) + 1 - (hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b) - 1
        S (t + 1) = S t - (hodBeta (q : ℝ) b / ((t : ℝ) + 1)) * linInterp S u ∧
        (t : ℝ) / 2 + 1 ≤ u ∧ u ≤ (t : ℝ) - 1 ∧
        0 ≤ linInterp S u - S t ∧
        linInterp S u - S t ≤ C_lin * Real.log (t : ℝ) * (t : ℝ) ^ (-hodBeta (q : ℝ) b - 1) ∧
        S t - S (t + 1) ≤ C_diff * (t : ℝ) ^ (-hodBeta (q : ℝ) b - 1) ∧
        |(t : ℝ) ^ hodBeta (q : ℝ) b * S t - ((t : ℝ) + 1) ^ hodBeta (q : ℝ) b * S (t + 1)| ≤
          C₃ * (Real.log (t : ℝ) / (t : ℝ) ^ 2) ∧
        |(t : ℝ) ^ hodBeta (q : ℝ) b * S t - α| ≤ C₄ * (Real.log (t : ℝ) / (t : ℝ)) := by
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have ha : 0 < a := hodCritCoeff_pos hq0 hq1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_one_sub_rpow_sub_linear β
  obtain ⟨T_ch, _, hch⟩ := choose_delay_threshold q hq0 hq1 b
  obtain ⟨T_rec, hrec⟩ := eventually_atTop.mp hS.2.2.2
  obtain ⟨T_bd, hbd⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds α hα))
  obtain ⟨T_log, hlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  let T₀ := max T_ch (max T_rec (max T_bd T_log))
  let T₁ := max (4 * T₀) 4
  let C_u := a + a + |b| + 1
  let C_lin := C_u * (2 * β) * (2 * α * (4 : ℝ) ^ β)
  let C_diff := β * (2 * α * (2 : ℝ) ^ β)
  let C₃ := C₁ * ((2 : ℝ) ^ β * (2 * α)) + (2 : ℝ) ^ β * β * C_lin
  let C₄ := 4 * C₃
  refine ⟨T₁, C₃, C₄, C_lin, C_diff, le_max_right _ _, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  have hy_diff : ∀ t : ℕ, T₁ ≤ t →
      let u := (t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1
      S (t + 1) = S t - (β / ((t : ℝ) + 1)) * linInterp S u ∧
      (t : ℝ) / 2 + 1 ≤ u ∧ u ≤ (t : ℝ) - 1 ∧
      0 ≤ linInterp S u - S t ∧
      linInterp S u - S t ≤ C_lin * Real.log (t : ℝ) * (t : ℝ) ^ (-β - 1) ∧
      S t - S (t + 1) ≤ C_diff * (t : ℝ) ^ (-β - 1) ∧
      |(t : ℝ) ^ β * S t - ((t : ℝ) + 1) ^ β * S (t + 1)| ≤
        C₃ * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
    intro t ht u
    have ht_T₀ : T₀ ≤ t := le_trans (by omega) (le_trans (le_max_left _ _) ht)
    have ht_ch : T_ch ≤ t := le_trans (le_max_left _ _) ht_T₀
    have ht_rec : T_rec ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_T₀)
    have ht_bd : T_bd ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_T₀))
    have ht_log : T_log ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_T₀))
    have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) ht)
    have ht0 : 0 < (t : ℝ) := by linarith
    have hlogt : 1 ≤ Real.log (t : ℝ) := hlog t ht_log
    have hrpow : (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) =
        β / ((t : ℝ) + 1) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 (by positivity)
    have hS_eq : S (t + 1) = S t - (β / ((t : ℝ) + 1)) * linInterp S u := by
      rw [hrec t ht_rec, hrpow]
    have hu_lo : (t : ℝ) / 2 + 1 ≤ u := by dsimp only [u]; linarith [(hch t ht_ch).2.1]
    have hu_hi : u ≤ (t : ℝ) - 1 := by linarith [(hch t ht_ch).1]
    have hlin_ge : S t ≤ linInterp S u := linInterp_ge_of_antitone_le hS.2.2.1 (by linarith)
    let k := ⌊u⌋.toNat
    have hk_le_t : k ≤ t := by
      have := Int.floor_le_iff.mpr (by push_cast; linarith : u < ((t : ℤ) : ℝ) + 1)
      omega
    have hfl_eq : (⌊u⌋ : ℝ) = (k : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))).symm
    have hk_ge_half : (t : ℝ) / 2 ≤ (k : ℝ) := by linarith [Int.sub_one_lt_floor u]
    have hlin_le_Sk : linInterp S u ≤ S k :=
      (linInterp_bounds_of_antitone hS.2.2.1 (by linarith : 0 ≤ u)).2
    have hS_floor_bd : ∀ r : ℕ, T_ch ≤ r → T_bd ≤ ⌊(r : ℝ) + 1 -
        (a * Real.log ((r : ℝ) + 1) + b) - 1⌋.toNat → (t : ℝ) / 4 ≤
        (⌊(r : ℝ) + 1 - (a * Real.log ((r : ℝ) + 1) + b) - 1⌋.toNat : ℝ) →
        S ⌊(r : ℝ) + 1 - (a * Real.log ((r : ℝ) + 1) + b) - 1⌋.toNat ≤
          2 * α * (4 : ℝ) ^ β * (t : ℝ) ^ (-β) := by
      intro r hr_ch hkr_bd hkr_half
      let ur := (r : ℝ) + 1 - (a * Real.log ((r : ℝ) + 1) + b) - 1
      have hur0 : 0 ≤ ur := by linarith [(hch r hr_ch).2.1, Nat.cast_nonneg (α := ℝ) r]
      have hy_kr : (⌊ur⌋.toNat : ℝ) ^ β * S ⌊ur⌋.toNat ≤ 2 * α := by
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hbd _ hkr_bd)).2]
      have hkpos : (0 : ℝ) < (⌊ur⌋.toNat : ℝ) := by linarith
      have hpow_le : (⌊ur⌋.toNat : ℝ) ^ (-β) ≤ ((t : ℝ) / 4) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hkr_half (by linarith)
      have hpow_eq : ((t : ℝ) / 4) ^ (-β) = (4 : ℝ) ^ β * (t : ℝ) ^ (-β) := by
        rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, Real.rpow_neg ht0.le,
          Real.rpow_neg (by norm_num), inv_inv]; ring
      have hS_le : S ⌊ur⌋.toNat ≤ 2 * α * (⌊ur⌋.toNat : ℝ) ^ (-β) := by
        rw [Real.rpow_neg hkpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hkpos _)]
        linarith
      exact hS_le.trans ((mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq)
        (by positivity)).trans_eq (by ring))
    have hdiff_t : S t - S (t + 1) ≤ C_diff * (t : ℝ) ^ (-β - 1) := by
      have hk_bd : T_bd ≤ k := by
        have h2T : (2 * T₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 * T₀ ≤ t)
        have hT0_half : (T₀ : ℝ) ≤ (t : ℝ) / 2 := by linarith
        have hTb0 : (T_bd : ℝ) ≤ (T₀ : ℝ) := by
          exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact_mod_cast (show (T_bd : ℝ) ≤ (k : ℝ) by linarith)
      have hy_k : (k : ℝ) ^ β * S k ≤ 2 * α := by
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hbd _ hk_bd)).2]
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hpow_le : (k : ℝ) ^ (-β) ≤ ((t : ℝ) / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hk_ge_half (by linarith)
      have hpow_eq : ((t : ℝ) / 2) ^ (-β) = (2 : ℝ) ^ β * (t : ℝ) ^ (-β) := by
        rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, Real.rpow_neg ht0.le,
          Real.rpow_neg (by norm_num), inv_inv]; ring
      have hS_k : S k ≤ 2 * α * (2 : ℝ) ^ β * (t : ℝ) ^ (-β) := by
        have h1 : S k ≤ 2 * α * (k : ℝ) ^ (-β) := by
          rw [Real.rpow_neg hkpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hkpos _)]
          linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq)
          (by positivity)).trans_eq (by ring))
      have hlin_t_pos : 0 ≤ linInterp S u :=
        (linInterp_pos_of_pos_le (n := t) (by linarith) (by linarith) fun m _ ↦ hS.2.1 m).le
      have hpow_neg1 : (t : ℝ) ^ (-β - 1) = (t : ℝ) ^ (-β) * (t : ℝ)⁻¹ := by
        rw [show (-β - 1 : ℝ) = -β + (-1 : ℝ) by ring, Real.rpow_add ht0, Real.rpow_neg_one]
      calc S t - S (t + 1) = (β / ((t : ℝ) + 1)) * linInterp S u := by linarith [hS_eq]
        _ ≤ (β / (t : ℝ)) * S k :=
            mul_le_mul (div_le_div_of_nonneg_left hβ.le ht0 (by linarith)) hlin_le_Sk hlin_t_pos
              (by positivity)
        _ ≤ (β / (t : ℝ)) * (2 * α * (2 : ℝ) ^ β * (t : ℝ) ^ (-β)) :=
            mul_le_mul_of_nonneg_left hS_k (by positivity)
        _ = C_diff * (t : ℝ) ^ (-β - 1) := by
            rw [hpow_neg1, div_eq_mul_inv]; dsimp only [C_diff]; ring
    have hlin_bd : linInterp S u - S t ≤ C_lin * Real.log (t : ℝ) * (t : ℝ) ^ (-β - 1) := by
      have hSk_sub : S k - S t = ∑ r ∈ Finset.Ico k t, (S r - S (r + 1)) :=
        (sum_Ico_sub_eq S hk_le_t).symm
      have hterm : ∀ r ∈ Finset.Ico k t,
          S r - S (r + 1) ≤ (2 * β / (t : ℝ)) * (2 * α * (4 : ℝ) ^ β * (t : ℝ) ^ (-β)) := by
        intro r hr
        obtain ⟨hkr, _⟩ := Finset.mem_Ico.mp hr
        have hr_ge : T₀ ≤ r := by
          have h2T : (2 * T₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 * T₀ ≤ t)
          have hT0_half : (T₀ : ℝ) ≤ (t : ℝ) / 2 := by linarith
          have : (r : ℝ) ≥ (t : ℝ) / 2 := le_trans hk_ge_half (by exact_mod_cast hkr)
          exact_mod_cast (show (T₀ : ℝ) ≤ (r : ℝ) by linarith)
        have hr_ch : T_ch ≤ r := le_trans (le_max_left _ _) hr_ge
        have hr_rec : T_rec ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_ge)
        let ur := (r : ℝ) + 1 - (a * Real.log ((r : ℝ) + 1) + b) - 1
        have hur0 : 0 ≤ ur := by linarith [(hch r hr_ch).2.1, Nat.cast_nonneg (α := ℝ) r]
        have hur_le : ur ≤ (r : ℝ) := by linarith [(hch r hr_ch).1]
        have hrpow_r : (q : ℝ) ^ (a * Real.log ((r : ℝ) + 1) + b) * (1 - (q : ℝ)) =
            β / ((r : ℝ) + 1) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 (by positivity)
        have hr_eq : S (r + 1) = S r - (β / ((r : ℝ) + 1)) * linInterp S ur := by
          rw [hrec r hr_rec, hrpow_r]
        have hfl_r : (⌊ur⌋ : ℝ) = ((⌊ur⌋.toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hur0)).symm
        have hkr_half : (t : ℝ) / 4 ≤ (⌊ur⌋.toNat : ℝ) := by
          have := Int.sub_one_lt_floor ur
          have : (r : ℝ) ≥ (t : ℝ) / 2 := le_trans hk_ge_half (by exact_mod_cast hkr)
          linarith [(hch r hr_ch).2.1]
        have hkr_bd : T_bd ≤ ⌊ur⌋.toNat := by
          have h4T : (4 * T₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 4 * T₀ ≤ t)
          have hT0_q : (T₀ : ℝ) ≤ (t : ℝ) / 4 := by linarith
          have hTb0 : (T_bd : ℝ) ≤ (T₀ : ℝ) := by
            exact_mod_cast le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))
          exact_mod_cast (show (T_bd : ℝ) ≤ (⌊ur⌋.toNat : ℝ) by linarith)
        have hS_kr := hS_floor_bd r hr_ch hkr_bd hkr_half
        have hcoeff_r : β / ((r : ℝ) + 1) ≤ 2 * β / (t : ℝ) := by
          have : (t : ℝ) / 2 ≤ (r : ℝ) + 1 := by
            linarith [hk_ge_half, show (k : ℝ) ≤ (r : ℝ) by exact_mod_cast hkr]
          calc β / ((r : ℝ) + 1) ≤ β / ((t : ℝ) / 2) :=
                div_le_div_of_nonneg_left hβ.le (by positivity) this
            _ = 2 * β / (t : ℝ) := by ring
        calc S r - S (r + 1)
            = (β / ((r : ℝ) + 1)) * linInterp S ur := by linarith [hr_eq]
          _ ≤ (2 * β / (t : ℝ)) * S ⌊ur⌋.toNat :=
              mul_le_mul hcoeff_r (linInterp_bounds_of_antitone hS.2.2.1 hur0).2
                (linInterp_pos_of_pos_le (n := r) hur0 hur_le fun m _ ↦ hS.2.1 m).le
                (by positivity)
          _ ≤ (2 * β / (t : ℝ)) * (2 * α * (4 : ℝ) ^ β * (t : ℝ) ^ (-β)) :=
              mul_le_mul_of_nonneg_left hS_kr (by positivity)
      have hcard_le : (t : ℝ) - (k : ℝ) ≤ C_u * Real.log (t : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (show (t : ℝ) + 1 ≤ 2 * (t : ℝ) by linarith)
        rw [Real.log_mul two_ne_zero ht0.ne'] at h1
        have hlog2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (t : ℝ) by linarith)
        have ha1 : a * Real.log ((t : ℝ) + 1) ≤ a * (2 * Real.log (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) ha.le
        have hb_le : b + 1 ≤ (|b| + 1) * Real.log (t : ℝ) := by
          nlinarith [le_abs_self b, abs_nonneg b]
        dsimp only [C_u]; linarith [Int.sub_one_lt_floor u]
      have hsum_le : S k - S t ≤
          ((t : ℝ) - (k : ℝ)) * ((2 * β / (t : ℝ)) * (2 * α * (4 : ℝ) ^ β * (t : ℝ) ^ (-β))) := by
        rw [hSk_sub]
        exact (Finset.sum_le_sum hterm).trans (by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk_le_t])
      have hpow_neg1 : (t : ℝ) ^ (-β - 1) = (t : ℝ) ^ (-β) * (t : ℝ)⁻¹ := by
        rw [show (-β - 1 : ℝ) = -β + (-1 : ℝ) by ring, Real.rpow_add ht0, Real.rpow_neg_one]
      calc linInterp S u - S t
          ≤ S k - S t := by linarith
        _ ≤ (C_u * Real.log (t : ℝ)) *
              ((2 * β / (t : ℝ)) * (2 * α * (4 : ℝ) ^ β * (t : ℝ) ^ (-β))) :=
            hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
        _ = C_lin * Real.log (t : ℝ) * (t : ℝ) ^ (-β - 1) := by
            rw [hpow_neg1, div_eq_mul_inv]; dsimp only [C_lin]; ring
    have hy_step : |(t : ℝ) ^ β * S t - ((t : ℝ) + 1) ^ β * S (t + 1)| ≤
        C₃ * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
      have hid : (t : ℝ) ^ β * S t - ((t : ℝ) + 1) ^ β * S (t + 1) =
          ((t : ℝ) + 1) ^ β * ((1 - 1 / ((t : ℝ) + 1)) ^ β - (1 - β * (1 / ((t : ℝ) + 1)))) * S t +
            ((t : ℝ) + 1) ^ β * (β / ((t : ℝ) + 1)) * (linInterp S u - S t) := by
        have h1_sub : 0 ≤ 1 - 1 / ((t : ℝ) + 1) :=
          sub_nonneg.mpr ((div_le_one (by positivity : 0 < (t : ℝ) + 1)).mpr (by linarith))
        have hpow_t : ((t : ℝ) + 1) ^ β * (1 - 1 / ((t : ℝ) + 1)) ^ β = (t : ℝ) ^ β := by
          rw [← Real.mul_rpow (by positivity) h1_sub]
          congr 1; field_simp; ring
        rw [hS_eq]; linear_combination -S t * hpow_t
      have hinv0 : 0 ≤ 1 / ((t : ℝ) + 1) := by positivity
      have hb1 := hC₁ (1 / ((t : ℝ) + 1))
        ⟨by linarith, (div_le_iff₀ (by linarith : (0 : ℝ) < (t : ℝ) + 1)).mpr (by linarith)⟩
      have hy_t : (t : ℝ) ^ β * S t ≤ 2 * α := by
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hbd t ht_bd)).2]
      have hpow_2 : ((t : ℝ) + 1) ^ β ≤ (2 : ℝ) ^ β * (t : ℝ) ^ β := by
        rw [← Real.mul_rpow (by norm_num) ht0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      have hpow_ratio : ((t : ℝ) + 1) ^ β * S t ≤ (2 : ℝ) ^ β * (2 * α) := by
        have := mul_le_mul_of_nonneg_right hpow_2 (hS.2.1 t).le
        linarith [show (2 : ℝ) ^ β * (t : ℝ) ^ β * S t = (2 : ℝ) ^ β * ((t : ℝ) ^ β * S t) by ring,
          mul_le_mul_of_nonneg_left hy_t (by positivity : 0 ≤ (2 : ℝ) ^ β)]
      have hsq_inv : (1 / ((t : ℝ) + 1)) ^ 2 ≤ ((t : ℝ) ^ 2)⁻¹ := by
        rw [one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
      have hSt0 : 0 ≤ S t := (hS.2.1 t).le
      have hterm1 : |((t : ℝ) + 1) ^ β * ((1 - 1 / ((t : ℝ) + 1)) ^ β -
          (1 - β * (1 / ((t : ℝ) + 1)))) * S t| ≤
          C₁ * ((2 : ℝ) ^ β * (2 * α)) * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((t : ℝ) + 1) ^ β),
          abs_of_pos (hS.2.1 t)]
        calc ((t : ℝ) + 1) ^ β * (|(1 - 1 / ((t : ℝ) + 1)) ^ β -
              (1 - β * (1 / ((t : ℝ) + 1)))| * S t)
            ≤ ((t : ℝ) + 1) ^ β * (C₁ * (1 / ((t : ℝ) + 1)) ^ 2 * S t) := by gcongr
          _ = C₁ * (((t : ℝ) + 1) ^ β * S t) * (1 / ((t : ℝ) + 1)) ^ 2 := by ring
          _ ≤ C₁ * ((2 : ℝ) ^ β * (2 * α)) * ((t : ℝ) ^ 2)⁻¹ := by gcongr
          _ ≤ C₁ * ((2 : ℝ) ^ β * (2 * α)) * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlogt)
                (by positivity)
      have hterm2 : |((t : ℝ) + 1) ^ β * (β / ((t : ℝ) + 1)) * (linInterp S u - S t)| ≤
          ((2 : ℝ) ^ β * β * C_lin) * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (sub_nonneg.mpr hlin_ge))]
        have hmul_pow : (t : ℝ) ^ β * (t : ℝ) ^ (-β - 1) = (t : ℝ)⁻¹ := by
          rw [← Real.rpow_add ht0, show β + (-β - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        have hleft : ((t : ℝ) + 1) ^ β * (β / ((t : ℝ) + 1)) ≤
            (2 : ℝ) ^ β * (t : ℝ) ^ β * (β / (t : ℝ)) :=
          mul_le_mul hpow_2 (div_le_div_of_nonneg_left hβ.le ht0 (by linarith))
            (by positivity) (by positivity)
        calc ((t : ℝ) + 1) ^ β * (β / ((t : ℝ) + 1)) * (linInterp S u - S t)
            ≤ ((2 : ℝ) ^ β * (t : ℝ) ^ β) * (β / (t : ℝ)) *
                (C_lin * Real.log (t : ℝ) * (t : ℝ) ^ (-β - 1)) :=
              mul_le_mul hleft hlin_bd (sub_nonneg.mpr hlin_ge) (by positivity)
          _ = ((2 : ℝ) ^ β * β * C_lin) * (Real.log (t : ℝ) / (t : ℝ)) *
                ((t : ℝ) ^ β * (t : ℝ) ^ (-β - 1)) := by ring
          _ = ((2 : ℝ) ^ β * β * C_lin) * (Real.log (t : ℝ) / (t : ℝ) ^ 2) := by
              rw [hmul_pow, div_eq_mul_inv]; ring
      rw [hid]
      exact (abs_add_le _ _).trans (by linarith)
    exact ⟨hS_eq, hu_lo, hu_hi, sub_nonneg.mpr hlin_ge, hlin_bd, hdiff_t, hy_step⟩
  intro t ht
  refine ⟨(hy_diff t ht).1, (hy_diff t ht).2.1, (hy_diff t ht).2.2.1, (hy_diff t ht).2.2.2.1,
    (hy_diff t ht).2.2.2.2.1, (hy_diff t ht).2.2.2.2.2.1, (hy_diff t ht).2.2.2.2.2.2, ?_⟩
  have ht_T₀ : T₀ ≤ t := le_trans (by omega) (le_trans (le_max_left _ _) ht)
  have ht_log : T_log ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_T₀))
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt : 1 ≤ Real.log (t : ℝ) := hlog t ht_log
  have hfin : ∀ N : ℕ, t ≤ N →
      |(t : ℝ) ^ β * S t - (N : ℝ) ^ β * S N| ≤ C₄ * (Real.log (t : ℝ) / (t : ℝ)) := by
    intro N htN
    let y : ℕ → ℝ := fun s ↦ (s : ℝ) ^ β * S s
    have hsum : y t - y N = ∑ s ∈ Finset.Ico t N, (y s - y (s + 1)) :=
      (sum_Ico_sub_eq y htN).symm
    have hsum_bd : |y t - y N| ≤
        ∑ s ∈ Finset.Ico t N, C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
      rw [hsum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ by
        dsimp only [y]; push_cast
        exact (hy_diff s (ht.trans (Finset.mem_Ico.mp hs).1)).2.2.2.2.2.2)
    have hlog_sum := (abs_le.mp (sum_Ico_log_div_sq_abs_le (by omega) htN)).2
    have hFN : 0 ≤ (Real.log (N : ℝ) + 1) / (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      exact div_nonneg (by linarith [Real.log_nonneg hN1]) (by linarith)
    have hsum_ub : ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 ≤
        (Real.log (t : ℝ) + 3) / (t : ℝ) := by
      have h3 : (Real.log (t : ℝ) + 1) / (t : ℝ) + 2 / (t : ℝ) =
          (Real.log (t : ℝ) + 3) / (t : ℝ) := by
        rw [← add_div]; congr 1; ring
      linarith
    have h4log : (Real.log (t : ℝ) + 3) / (t : ℝ) ≤ 4 * Real.log (t : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) ht0.le
    calc |y t - y N|
        ≤ C₃ * ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 := by
          rwa [← Finset.mul_sum] at hsum_bd
      _ ≤ C₃ * ((Real.log (t : ℝ) + 3) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ub (by positivity)
      _ ≤ C₃ * (4 * Real.log (t : ℝ) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left h4log (by positivity)
      _ = C₄ * (Real.log (t : ℝ) / (t : ℝ)) := by dsimp only [C₄]; ring
  change |(t : ℝ) ^ β * S t - α| ≤ C₄ * (Real.log (t : ℝ) / (t : ℝ))
  exact le_of_tendsto ((tendsto_const_nhds.sub hy_lim).abs)
    (eventually_atTop.mpr ⟨t, hfin⟩)

private lemma unflooredDelaySol_linInterp_sub_eq {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {S : ℕ → ℝ}
    (hS : IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S)
    {α : ℝ} (hα : 0 < α)
    (hy_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 α)) :
    ∃ (T₂ : ℕ) (K_lin C₃ C₄ : ℝ),
      1 ≤ T₂ ∧ 0 ≤ K_lin ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ s : ℕ, T₂ ≤ s →
        let u := (s : ℝ) + 1 - (hodCritCoeff (q : ℝ) * Real.log ((s : ℝ) + 1) + b) - 1
        S (s + 1) = S s - (hodBeta (q : ℝ) b / ((s : ℝ) + 1)) * linInterp S u ∧
        |linInterp S u - S s - α * hodCritCoeff (q : ℝ) * hodBeta (q : ℝ) b *
          Real.log (s : ℝ) * (s : ℝ) ^ (-hodBeta (q : ℝ) b - 1)| ≤
          K_lin * (s : ℝ) ^ (-hodBeta (q : ℝ) b - 1) ∧
        1 ≤ Real.log (s : ℝ) ∧
        Real.log (s : ℝ) ≤ (s : ℝ) ∧
        (s : ℝ) ^ hodBeta (q : ℝ) b * S s ≤ 2 * α := by
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have ha : 0 < a := hodCritCoeff_pos hq0 hq1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  obtain ⟨T₁, C₃, C₄, _, C_diff, hT₁4, hC₃0, hC₄0, _, hCdiff0, hrate⟩ :=
    unflooredDelaySol_rough_rate hq0 hq1 b hS hα hy_lim
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_one_sub_rpow_sub_linear (-β)
  obtain ⟨T_bd, hbd⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds α hα))
  obtain ⟨T_log2, hlog2⟩ := eventually_atTop.mp
    ((tendsto_log_sq_div_id.comp tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨T_log1, hlog1⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  let T₂ := max (2 * max T₁ T_bd) (max T_log2 T_log1)
  let C_u := a + a + |b| + 1
  let K_lin : ℝ := (2 : ℝ) ^ (β + 1) * C_diff + (2 : ℝ) ^ β * 4 * C₃ * C_u +
    2 * α * C₂ * C_u ^ 2 + β * C_u * C₄ + β * (1 + a + |b|) * α
  have hKlin0 : 0 ≤ K_lin := by positivity
  refine ⟨T₂, K_lin, C₃, C₄, by omega, hKlin0, hC₃0, hC₄0, fun s hs ↦ ?_⟩
  let y : ℕ → ℝ := fun r ↦ (r : ℝ) ^ β * S r
  have hs_T₁ : T₁ ≤ s := by omega
  have hs_bd : T_bd ≤ s := by omega
  have hs_log2 : T_log2 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
  have hs_log1 : T_log1 ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 4 ≤ s)
  have hs0 : 0 < (s : ℝ) := by linarith
  have hlog_sq : (Real.log (s : ℝ)) ^ 2 / (s : ℝ) ≤ 1 := hlog2 s hs_log2
  have hlog_ge1 : 1 ≤ Real.log (s : ℝ) := hlog1 s hs_log1
  have hlog_le_s : Real.log (s : ℝ) ≤ (s : ℝ) := by linarith [Real.log_le_sub_one_of_pos hs0]
  obtain ⟨hS_eq, hu_lo, hu_hi, _, _, _, _⟩ := hrate s hs_T₁
  let u := (s : ℝ) + 1 - (a * Real.log ((s : ℝ) + 1) + b) - 1
  let k := ⌊u⌋.toNat
  have hk_le : k ≤ s := by
    have := Int.floor_le_iff.mpr (by push_cast; linarith : u < ((s : ℤ) : ℝ) + 1)
    omega
  have hfl_eq : (⌊u⌋ : ℝ) = (k : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))).symm
  have hk_half : (s : ℝ) / 2 ≤ (k : ℝ) := by linarith [Int.sub_one_lt_floor u]
  have hk_T₁ : T₁ ≤ k := by
    have h2T : (2 * T₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 * T₁ ≤ s)
    have hT1_half : (T₁ : ℝ) ≤ (s : ℝ) / 2 := by linarith
    exact_mod_cast (show (T₁ : ℝ) ≤ (k : ℝ) by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsk_le : (s : ℝ) - (k : ℝ) ≤ C_u * Real.log (s : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (show (s : ℝ) + 1 ≤ 2 * (s : ℝ) by linarith)
    rw [Real.log_mul two_ne_zero hs0.ne'] at h1
    have hlog2_le := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (s : ℝ) by linarith)
    have ha1 : a * Real.log ((s : ℝ) + 1) ≤ a * (2 * Real.log (s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    have hb_le : b + 1 ≤ (|b| + 1) * Real.log (s : ℝ) := by
      nlinarith [le_abs_self b, abs_nonneg b]
    dsimp only [C_u]; linarith [Int.sub_one_lt_floor u]
  have hdiff_k_log : |(s : ℝ) - (k : ℝ) - a * Real.log (s : ℝ)| ≤ 1 + a + |b| := by
    have hfl_bd : |(s : ℝ) - (k : ℝ) - (a * Real.log ((s : ℝ) + 1) + b)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.sub_one_lt_floor u, Int.floor_le u]
    have hlog_step : |Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hs0 (by linarith))),
        ← Real.log_div (by positivity) hs0.ne']
      have hpos_div : 0 < ((s : ℝ) + 1) / (s : ℝ) := by positivity
      have h1 : Real.log (((s : ℝ) + 1) / (s : ℝ)) ≤ 1 / (s : ℝ) :=
        (Real.log_le_sub_one_of_pos hpos_div).trans_eq (by field_simp [hs0.ne']; ring)
      exact h1.trans ((div_le_iff₀ hs0).mpr (by linarith))
    have heq : (s : ℝ) - (k : ℝ) - a * Real.log (s : ℝ) =
        ((s : ℝ) - (k : ℝ) - (a * Real.log ((s : ℝ) + 1) + b)) +
          a * (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)) + b := by ring
    rw [heq]
    calc |(s : ℝ) - (k : ℝ) - (a * Real.log ((s : ℝ) + 1) + b) +
          a * (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)) + b|
        ≤ |(s : ℝ) - (k : ℝ) - (a * Real.log ((s : ℝ) + 1) + b) +
            a * (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ))| + |b| := abs_add_le _ b
      _ ≤ |(s : ℝ) - (k : ℝ) - (a * Real.log ((s : ℝ) + 1) + b)| +
            a * |Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)| + |b| := by
          gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos ha])
      _ ≤ 1 + a * 1 + |b| := by gcongr
      _ = 1 + a + |b| := by ring
  have hs_pow_neg1 : (s : ℝ) ^ (-β) * (s : ℝ)⁻¹ = (s : ℝ) ^ (-β - 1) := by
    rw [show (-β - 1 : ℝ) = -β + (-1 : ℝ) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
  have hp1 : |linInterp S u - S k| ≤ (2 : ℝ) ^ (β + 1) * C_diff * (s : ℝ) ^ (-β - 1) := by
    have hk_bd := linInterp_bounds_of_antitone hS.2.2.1 (by linarith : 0 ≤ u)
    have hsub_le : |linInterp S u - S k| ≤ S k - S (k + 1) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_bd.2)]; linarith [hk_bd.1]
    have hpow_le : (k : ℝ) ^ (-β - 1) ≤ (2 : ℝ) ^ (β + 1) * (s : ℝ) ^ (-β - 1) := by
      have h1 : (k : ℝ) ^ (-β - 1) ≤ ((s : ℝ) / 2) ^ (-β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hk_half (by linarith)
      have h2 : ((s : ℝ) / 2) ^ (-β - 1) = (2 : ℝ) ^ (β + 1) * (s : ℝ) ^ (-β - 1) := by
        rw [Real.div_rpow hs0.le (by norm_num), div_eq_mul_inv,
          show (-β - 1 : ℝ) = -(β + 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        ring
      exact h1.trans_eq h2
    calc |linInterp S u - S k| ≤ S k - S (k + 1) := hsub_le
      _ ≤ C_diff * (k : ℝ) ^ (-β - 1) := (hrate k hk_T₁).2.2.2.2.2.1
      _ ≤ C_diff * ((2 : ℝ) ^ (β + 1) * (s : ℝ) ^ (-β - 1)) :=
          mul_le_mul_of_nonneg_left hpow_le hCdiff0
      _ = (2 : ℝ) ^ (β + 1) * C_diff * (s : ℝ) ^ (-β - 1) := by ring
  have hp2 : |(k : ℝ) ^ (-β) * (y k - y s)| ≤
      (2 : ℝ) ^ β * 4 * C₃ * C_u * (s : ℝ) ^ (-β - 1) := by
    have hk_rpow_le : (k : ℝ) ^ (-β) ≤ (2 : ℝ) ^ β * (s : ℝ) ^ (-β) := by
      have h1 : (k : ℝ) ^ (-β) ≤ ((s : ℝ) / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hk_half (by linarith)
      have h2 : ((s : ℝ) / 2) ^ (-β) = (2 : ℝ) ^ β * (s : ℝ) ^ (-β) := by
        rw [Real.div_rpow hs0.le (by norm_num), div_eq_mul_inv, Real.rpow_neg hs0.le,
          Real.rpow_neg (by norm_num), inv_inv]; ring
      exact h1.trans_eq h2
    have hsum : y k - y s = ∑ r ∈ Finset.Ico k s, (y r - y (r + 1)) :=
      (sum_Ico_sub_eq y hk_le).symm
    have hterm : ∀ r ∈ Finset.Ico k s,
        |y r - y (r + 1)| ≤ 4 * C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := fun r hr ↦ by
      obtain ⟨hkr, hrs⟩ := Finset.mem_Ico.mp hr
      have hr_T₁ : T₁ ≤ r := hk_T₁.trans hkr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        linarith [show (k : ℝ) ≤ (r : ℝ) by exact_mod_cast hkr]
      have h1 : |y r - y (r + 1)| ≤ C₃ * (Real.log (r : ℝ) / (r : ℝ) ^ 2) := by
        dsimp only [y]; push_cast; exact (hrate r hr_T₁).2.2.2.2.2.2.1
      have hlog_rs : Real.log (r : ℝ) ≤ Real.log (s : ℝ) :=
        Real.log_le_log hr_pos (by exact_mod_cast hrs.le)
      have hsr : (s : ℝ) / 2 ≤ (r : ℝ) := le_trans hk_half (by exact_mod_cast hkr)
      have hsq_rs : ((r : ℝ) ^ 2)⁻¹ ≤ 4 * ((s : ℝ) ^ 2)⁻¹ := by
        have h4r : ((s : ℝ) / 2) ^ 2 ≤ (r : ℝ) ^ 2 := sq_le_sq' (by linarith) hsr
        calc ((r : ℝ) ^ 2)⁻¹ ≤ (((s : ℝ) / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h4r
          _ = 4 * ((s : ℝ) ^ 2)⁻¹ := by ring
      calc |y r - y (r + 1)| ≤ C₃ * (Real.log (r : ℝ) / (r : ℝ) ^ 2) := h1
        _ ≤ C₃ * (Real.log (s : ℝ) * (4 * ((s : ℝ) ^ 2)⁻¹)) := by
            rw [div_eq_mul_inv]; gcongr
        _ = 4 * C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by rw [div_eq_mul_inv]; ring
    have hy_diff_ks : |y k - y s| ≤ 4 * C₃ * C_u * (s : ℝ)⁻¹ := by
      rw [hsum]
      calc |∑ r ∈ Finset.Ico k s, (y r - y (r + 1))|
          ≤ ∑ r ∈ Finset.Ico k s, |y r - y (r + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Ico k s, 4 * C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = ((s : ℝ) - (k : ℝ)) * (4 * C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk_le]
        _ ≤ (C_u * Real.log (s : ℝ)) * (4 * C₃ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsk_le (by positivity)
        _ = 4 * C₃ * C_u * ((Real.log (s : ℝ)) ^ 2 / (s : ℝ)) * (s : ℝ)⁻¹ := by ring
        _ ≤ 4 * C₃ * C_u * 1 * (s : ℝ)⁻¹ := by gcongr
        _ = 4 * C₃ * C_u * (s : ℝ)⁻¹ := by ring
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos (-β))]
    calc (k : ℝ) ^ (-β) * |y k - y s|
        ≤ ((2 : ℝ) ^ β * (s : ℝ) ^ (-β)) * (4 * C₃ * C_u * (s : ℝ)⁻¹) := by gcongr
      _ = (2 : ℝ) ^ β * 4 * C₃ * C_u * ((s : ℝ) ^ (-β) * (s : ℝ)⁻¹) := by ring
      _ = (2 : ℝ) ^ β * 4 * C₃ * C_u * (s : ℝ) ^ (-β - 1) := by rw [hs_pow_neg1]
  have hy_s : y s ≤ 2 * α := by
    dsimp only [y]; linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hbd s hs_bd)).2]
  have hy_s0 : 0 ≤ y s := mul_nonneg (by positivity) (hS.2.1 s).le
  have hp3 : |((k : ℝ) ^ (-β) - (s : ℝ) ^ (-β)) * y s -
      β * a * α * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1)| ≤
      (2 * α * C₂ * C_u ^ 2 + β * C_u * C₄ + β * (1 + a + |b|) * α) *
        (s : ℝ) ^ (-β - 1) := by
    let δ := ((s : ℝ) - (k : ℝ)) / (s : ℝ)
    have hks_le : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hk_le
    have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hks_le) hs0.le
    have hδ_hi : δ ≤ 1 / 2 := (div_le_iff₀ hs0).mpr (by linarith only [hk_half])
    have hδ_mem : δ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith only [hδ0], hδ_hi⟩
    have h1δ : 0 ≤ 1 - δ := by linarith only [hδ_mem.2]
    have hk_rpow_eq : (k : ℝ) ^ (-β) = (s : ℝ) ^ (-β) * (1 - δ) ^ (-β) := by
      have hk_prod : (k : ℝ) = (s : ℝ) * (1 - δ) := by
        dsimp only [δ]; field_simp [hs0.ne']; ring
      rw [hk_prod, Real.mul_rpow hs0.le h1δ]
    have hδ_mul : δ * (s : ℝ) ^ (-β) = ((s : ℝ) - (k : ℝ)) * (s : ℝ) ^ (-β - 1) := by
      dsimp only [δ]; rw [div_eq_mul_inv, mul_assoc, mul_comm (s : ℝ)⁻¹ _, hs_pow_neg1]
    have hid3 : ((k : ℝ) ^ (-β) - (s : ℝ) ^ (-β)) * y s -
        β * a * α * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1) =
        (s : ℝ) ^ (-β) * ((1 - δ) ^ (-β) - (1 - (-β) * δ)) * y s +
          β * ((s : ℝ) - (k : ℝ)) * (s : ℝ) ^ (-β - 1) * (y s - α) +
          β * ((s : ℝ) - (k : ℝ) - a * Real.log (s : ℝ)) * α * (s : ℝ) ^ (-β - 1) := by
      have h1 : (k : ℝ) ^ (-β) - (s : ℝ) ^ (-β) =
          (s : ℝ) ^ (-β) * ((1 - δ) ^ (-β) - (1 - (-β) * δ)) +
            β * (((s : ℝ) - (k : ℝ)) * (s : ℝ) ^ (-β - 1)) := by
        rw [hk_rpow_eq, ← hδ_mul]; ring
      rw [h1]; ring
    have hTa : |(s : ℝ) ^ (-β) * ((1 - δ) ^ (-β) - (1 - (-β) * δ)) * y s| ≤
        2 * α * C₂ * C_u ^ 2 * (s : ℝ) ^ (-β - 1) := by
      have hδ_sq : δ ^ 2 ≤ C_u ^ 2 * (s : ℝ)⁻¹ := by
        have h1 : δ ≤ C_u * Real.log (s : ℝ) / (s : ℝ) :=
          div_le_div_of_nonneg_right hsk_le hs0.le
        calc δ ^ 2 ≤ (C_u * Real.log (s : ℝ) / (s : ℝ)) ^ 2 := pow_le_pow_left₀ hδ0 h1 2
          _ = C_u ^ 2 * ((Real.log (s : ℝ)) ^ 2 / (s : ℝ)) * (s : ℝ)⁻¹ := by ring
          _ ≤ C_u ^ 2 * 1 * (s : ℝ)⁻¹ := by gcongr
          _ = C_u ^ 2 * (s : ℝ)⁻¹ := by ring
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 (-β)), abs_of_nonneg hy_s0]
      calc (s : ℝ) ^ (-β) * |(1 - δ) ^ (-β) - (1 - (-β) * δ)| * y s
          ≤ (s : ℝ) ^ (-β) * (C₂ * δ ^ 2) * (2 * α) := by gcongr; exact hC₂ δ hδ_mem
        _ ≤ (s : ℝ) ^ (-β) * (C₂ * (C_u ^ 2 * (s : ℝ)⁻¹)) * (2 * α) := by gcongr
        _ = 2 * α * C₂ * C_u ^ 2 * ((s : ℝ) ^ (-β) * (s : ℝ)⁻¹) := by ring
        _ = 2 * α * C₂ * C_u ^ 2 * (s : ℝ) ^ (-β - 1) := by rw [hs_pow_neg1]
    have hTb : |β * ((s : ℝ) - (k : ℝ)) * (s : ℝ) ^ (-β - 1) * (y s - α)| ≤
        β * C_u * C₄ * (s : ℝ) ^ (-β - 1) := by
      have hy_rate : |y s - α| ≤ C₄ * (Real.log (s : ℝ) / (s : ℝ)) := by
        dsimp only [y]; exact (hrate s hs_T₁).2.2.2.2.2.2.2
      have hsk0 : 0 ≤ (s : ℝ) - (k : ℝ) := sub_nonneg.mpr hks_le
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hβ.le hsk0)
        (Real.rpow_nonneg hs0.le _))]
      calc β * ((s : ℝ) - (k : ℝ)) * (s : ℝ) ^ (-β - 1) * |y s - α|
          ≤ β * (C_u * Real.log (s : ℝ)) * (s : ℝ) ^ (-β - 1) *
              (C₄ * (Real.log (s : ℝ) / (s : ℝ))) := by gcongr
        _ = β * C_u * C₄ * ((Real.log (s : ℝ)) ^ 2 / (s : ℝ)) * (s : ℝ) ^ (-β - 1) := by ring
        _ ≤ β * C_u * C₄ * 1 * (s : ℝ) ^ (-β - 1) := by gcongr
        _ = β * C_u * C₄ * (s : ℝ) ^ (-β - 1) := by ring
    have hTc : |β * ((s : ℝ) - (k : ℝ) - a * Real.log (s : ℝ)) * α * (s : ℝ) ^ (-β - 1)| ≤
        β * (1 + a + |b|) * α * (s : ℝ) ^ (-β - 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hα,
        abs_of_pos (Real.rpow_pos_of_pos hs0 (-β - 1))]
      gcongr
    rw [hid3]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith only [hTa, hTb, hTc])
  have hΔ : |linInterp S u - S s - α * a * β * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1)| ≤
      K_lin * (s : ℝ) ^ (-β - 1) := by
    have hid_lin : linInterp S u - S s - α * a * β * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1) =
        (linInterp S u - S k) + (k : ℝ) ^ (-β) * (y k - y s) +
          (((k : ℝ) ^ (-β) - (s : ℝ) ^ (-β)) * y s -
            β * a * α * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1)) := by
      have hSk : S k = (k : ℝ) ^ (-β) * y k := by
        dsimp only [y]; rw [← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero,
          one_mul]
      have hSs : S s = (s : ℝ) ^ (-β) * y s := by
        dsimp only [y]; rw [← mul_assoc, ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero,
          one_mul]
      rw [hSk, hSs]; ring
    rw [hid_lin]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp only [K_lin]; linarith only [hp1, hp2, hp3])
  exact ⟨hS_eq, hΔ, hlog_ge1, hlog_le_s, hy_s⟩

private lemma unflooredDelaySol_sharp_step {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {S : ℕ → ℝ}
    (hS : IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S)
    {α : ℝ} (hα : 0 < α)
    (hy_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 α)) :
    ∃ (T₂ : ℕ) (K_rem : ℝ), 1 ≤ T₂ ∧ 0 ≤ K_rem ∧
      ∀ s : ℕ, T₂ ≤ s →
        |((s : ℝ) ^ hodBeta (q : ℝ) b * S s -
          ((s : ℝ) + 1) ^ hodBeta (q : ℝ) b * S (s + 1)) -
          α * hodEps (q : ℝ) b * (Real.log (s : ℝ) / (s : ℝ) ^ 2)| ≤
          K_rem * ((s : ℝ) ^ 2)⁻¹ := by
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  let ε := hodEps (q : ℝ) b
  have ha : 0 < a := hodCritCoeff_pos hq0 hq1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hε : ε = a * β ^ 2 := by dsimp only [ε, a]; rw [hodEps_def, hodCritCoeff_def]; ring
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨T₂, K_lin, _, _, hT₂1, hKlin0, _, _, hlin⟩ :=
    unflooredDelaySol_linInterp_sub_eq hq0 hq1 b hS hα hy_lim
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_one_sub_rpow_sub_linear β
  obtain ⟨C₅, hC₅0, hC₅⟩ := exists_bound_one_sub_rpow_sub_linear (-(β - 1))
  let K_rem : ℝ := C₁ * ((2 : ℝ) ^ β * (2 * α)) + (2 : ℝ) ^ β * β * K_lin +
    (|β - 1| + C₅) * (α * ε)
  have hKrem0 : 0 ≤ K_rem := by positivity
  refine ⟨T₂, K_rem, hT₂1, hKrem0, fun s hs ↦ ?_⟩
  obtain ⟨hS_eq, hΔ, hlog_ge1, hlog_le_s, hy_s⟩ := hlin s hs
  let u := (s : ℝ) + 1 - (a * Real.log ((s : ℝ) + 1) + b) - 1
  have hs1_nat : 1 ≤ s := hT₂1.trans hs
  have hs0 : 0 < (s : ℝ) := by positivity
  have hpow_t : ((s : ℝ) + 1) ^ β * (1 - 1 / ((s : ℝ) + 1)) ^ β = (s : ℝ) ^ β := by
    have h1_sub : 0 ≤ 1 - 1 / ((s : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity : 0 < (s : ℝ) + 1)).mpr (by linarith))
    rw [← Real.mul_rpow (by positivity) h1_sub]
    congr 1; field_simp; ring
  have hid_main : ((s : ℝ) ^ β * S s - ((s : ℝ) + 1) ^ β * S (s + 1)) -
      α * ε * (Real.log (s : ℝ) / (s : ℝ) ^ 2) =
      ((s : ℝ) + 1) ^ β * ((1 - 1 / ((s : ℝ) + 1)) ^ β -
        (1 - β * (1 / ((s : ℝ) + 1)))) * S s +
        ((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) *
          (linInterp S u - S s - α * a * β * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1)) +
        (((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) * (s : ℝ) ^ (-β - 1) -
          β * ((s : ℝ) ^ 2)⁻¹) * (α * a * β * Real.log (s : ℝ)) := by
    have hε_eq : α * ε * (Real.log (s : ℝ) / (s : ℝ) ^ 2) =
        β * ((s : ℝ) ^ 2)⁻¹ * (α * a * β * Real.log (s : ℝ)) := by
      rw [hε, div_eq_mul_inv]; ring
    rw [hS_eq, hε_eq]; linear_combination -S s * hpow_t
  have hpow_2 : ((s : ℝ) + 1) ^ β ≤ (2 : ℝ) ^ β * (s : ℝ) ^ β := by
    rw [← Real.mul_rpow (by norm_num) hs0.le]
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1_nat
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
  have hsq_inv : (1 / ((s : ℝ) + 1)) ^ 2 ≤ ((s : ℝ) ^ 2)⁻¹ := by
    rw [one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
  have hM1 : |((s : ℝ) + 1) ^ β * ((1 - 1 / ((s : ℝ) + 1)) ^ β -
      (1 - β * (1 / ((s : ℝ) + 1)))) * S s| ≤ C₁ * ((2 : ℝ) ^ β * (2 * α)) * ((s : ℝ) ^ 2)⁻¹ := by
    have hpow_ratio : ((s : ℝ) + 1) ^ β * S s ≤ (2 : ℝ) ^ β * (2 * α) := by
      have := mul_le_mul_of_nonneg_right hpow_2 (hS.2.1 s).le
      linarith [show (2 : ℝ) ^ β * (s : ℝ) ^ β * S s = (2 : ℝ) ^ β * ((s : ℝ) ^ β * S s) by ring,
        mul_le_mul_of_nonneg_left hy_s (by positivity : 0 ≤ (2 : ℝ) ^ β)]
    have hinv0 : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1_nat
    have hb1 := hC₁ (1 / ((s : ℝ) + 1))
      ⟨by linarith, (div_le_iff₀ (by linarith : (0 : ℝ) < (s : ℝ) + 1)).mpr (by linarith)⟩
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((s : ℝ) + 1) ^ β),
      abs_of_pos (hS.2.1 s)]
    have hSs0 : 0 ≤ S s := (hS.2.1 s).le
    calc ((s : ℝ) + 1) ^ β * (|(1 - 1 / ((s : ℝ) + 1)) ^ β -
          (1 - β * (1 / ((s : ℝ) + 1)))| * S s)
        ≤ ((s : ℝ) + 1) ^ β * (C₁ * (1 / ((s : ℝ) + 1)) ^ 2 * S s) := by gcongr
      _ = C₁ * (((s : ℝ) + 1) ^ β * S s) * (1 / ((s : ℝ) + 1)) ^ 2 := by ring
      _ ≤ C₁ * ((2 : ℝ) ^ β * (2 * α)) * ((s : ℝ) ^ 2)⁻¹ := by gcongr
  have hM2 : |((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) *
      (linInterp S u - S s - α * a * β * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1))| ≤
      (2 : ℝ) ^ β * β * K_lin * ((s : ℝ) ^ 2)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)))]
    have hmul_pow : (s : ℝ) ^ β * (s : ℝ) ^ (-β - 1) = (s : ℝ)⁻¹ := by
      rw [← Real.rpow_add hs0, show β + (-β - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    have hleft : ((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) ≤
        (2 : ℝ) ^ β * (s : ℝ) ^ β * (β / (s : ℝ)) :=
      mul_le_mul hpow_2 (div_le_div_of_nonneg_left hβ.le hs0 (by linarith))
        (by positivity) (by positivity)
    calc ((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) *
          |linInterp S u - S s - α * a * β * Real.log (s : ℝ) * (s : ℝ) ^ (-β - 1)|
        ≤ ((2 : ℝ) ^ β * (s : ℝ) ^ β) * (β / (s : ℝ)) * (K_lin * (s : ℝ) ^ (-β - 1)) :=
          mul_le_mul hleft hΔ (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ β * β * K_lin * ((s : ℝ) ^ β * (s : ℝ) ^ (-β - 1)) * (s : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ = (2 : ℝ) ^ β * β * K_lin * ((s : ℝ) ^ 2)⁻¹ := by
          rw [hmul_pow]; ring
  have hM3 : |(((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) * (s : ℝ) ^ (-β - 1) -
      β * ((s : ℝ) ^ 2)⁻¹) * (α * a * β * Real.log (s : ℝ))| ≤
      (|β - 1| + C₅) * (α * ε) * ((s : ℝ) ^ 2)⁻¹ := by
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1_nat
    have hpow_ratio_id : ((s : ℝ) + 1) ^ β * (β / ((s : ℝ) + 1)) * (s : ℝ) ^ (-β - 1) =
        β * (1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) * ((s : ℝ) ^ 2)⁻¹ := by
      have h1 : ((s : ℝ) + 1) ^ β / ((s : ℝ) + 1) = ((s : ℝ) + 1) ^ (β - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one ((s : ℝ) + 1)]
        exact (Real.rpow_sub hs1 β 1).symm
      have h2 : (s : ℝ) ^ (-β - 1) = (s : ℝ) ^ (-(β - 1)) * ((s : ℝ) ^ 2)⁻¹ := by
        rw [show (-β - 1 : ℝ) = -(β - 1) + (-2 : ℝ) by ring, Real.rpow_add hs0,
          Real.rpow_neg hs0.le (2 : ℝ), Real.rpow_two]
      have h3 : (1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) =
          ((s : ℝ) + 1) ^ (β - 1) * (s : ℝ) ^ (-(β - 1)) := by
        rw [show 1 - 1 / ((s : ℝ) + 1) = (s : ℝ) / ((s : ℝ) + 1) by field_simp; ring,
          Real.div_rpow hs0.le hs1.le, div_eq_mul_inv, ← Real.rpow_neg hs1.le, neg_neg]
        ring
      rw [mul_div_assoc', mul_comm (((s : ℝ) + 1) ^ β) β, mul_div_assoc, h1, h2, h3]; ring
    have hinv0 : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    have hb5 := hC₅ (1 / ((s : ℝ) + 1)) ⟨by linarith, (div_le_iff₀ hs1).mpr (by linarith)⟩
    have h1_sub_bd : |(1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) - 1| ≤
        (|β - 1| + C₅) * (s : ℝ)⁻¹ := by
      have htri := abs_sub_le ((1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)))
        (1 - (-(β - 1)) * (1 / ((s : ℝ) + 1))) 1
      have hlin_abs : |1 - (-(β - 1)) * (1 / ((s : ℝ) + 1)) - 1| =
          |β - 1| * (1 / ((s : ℝ) + 1)) := by
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_neg,
          abs_of_pos (by positivity : 0 < 1 / ((s : ℝ) + 1))]
      have h1s : 1 / ((s : ℝ) + 1) ≤ (s : ℝ)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hs0 (by linarith)
      have hsq_s : (1 / ((s : ℝ) + 1)) ^ 2 ≤ (s : ℝ)⁻¹ := by
        have : (1 / ((s : ℝ) + 1)) ^ 2 ≤ 1 / ((s : ℝ) + 1) :=
          sq_le (by positivity) ((div_le_one hs1).mpr (by linarith))
        exact this.trans h1s
      calc |(1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) - 1|
          ≤ |(1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) - (1 - (-(β - 1)) * (1 / ((s : ℝ) + 1)))| +
              |1 - (-(β - 1)) * (1 / ((s : ℝ) + 1)) - 1| := htri
        _ ≤ C₅ * (1 / ((s : ℝ) + 1)) ^ 2 + |β - 1| * (1 / ((s : ℝ) + 1)) := by
            rw [← hlin_abs]; gcongr
        _ ≤ C₅ * (s : ℝ)⁻¹ + |β - 1| * (s : ℝ)⁻¹ := by gcongr
        _ = (|β - 1| + C₅) * (s : ℝ)⁻¹ := by ring
    rw [hpow_ratio_id, abs_mul,
      show β * (1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) * ((s : ℝ) ^ 2)⁻¹ - β * ((s : ℝ) ^ 2)⁻¹ =
        β * ((s : ℝ) ^ 2)⁻¹ * ((1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) - 1) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < β * ((s : ℝ) ^ 2)⁻¹),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hs_ge1))]
    calc β * ((s : ℝ) ^ 2)⁻¹ * |(1 - 1 / ((s : ℝ) + 1)) ^ (-(β - 1)) - 1| *
          (α * a * β * Real.log (s : ℝ))
        ≤ β * ((s : ℝ) ^ 2)⁻¹ * ((|β - 1| + C₅) * (s : ℝ)⁻¹) *
            (α * a * β * Real.log (s : ℝ)) := by gcongr
      _ = (|β - 1| + C₅) * (α * ε) * (Real.log (s : ℝ) / (s : ℝ)) * ((s : ℝ) ^ 2)⁻¹ := by
          rw [hε, div_eq_mul_inv]; ring
      _ ≤ (|β - 1| + C₅) * (α * ε) * 1 * ((s : ℝ) ^ 2)⁻¹ := by
          gcongr; exact (div_le_one hs0).mpr hlog_le_s
      _ = (|β - 1| + C₅) * (α * ε) * ((s : ℝ) ^ 2)⁻¹ := by ring
  rw [hid_main]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by dsimp only [K_rem]; linarith only [hM1, hM2, hM3])

/-- Asymptotic expansion for any non-rapidly-decaying solution of the unfloored continuous-delay
survival recurrence with critical logarithmic trap profile `hodTrapProfile (hodCritCoeff q) b`:
`(t : ℝ) ^ hodBeta q b * S t` converges to a positive amplitude `α > 0` with subleading
logarithmic correction `hodEps q b * log t / t + O(t⁻¹)`. -/
theorem tendsto_unflooredDelaySol_noteosc {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {S : ℕ → ℝ}
    (hS : IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S)
    (h_nontriv : ¬ Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t) atTop (𝓝 0)) :
    ∃ α : ℝ, 0 < α ∧
      ((fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t / α -
        (1 + hodEps (q : ℝ) b * Real.log (t : ℝ) / (t : ℝ))) =O[atTop]
          fun t : ℕ ↦ ((t : ℝ))⁻¹) := by
  let β := hodBeta (q : ℝ) b
  let ε := hodEps (q : ℝ) b
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hε0 : 0 ≤ ε := (hodEps_pos hq0 hq1).le
  obtain ⟨α, hα, hy_lim⟩ := unflooredDelaySol_tendsto_pos hq0 hq1 b hS h_nontriv
  obtain ⟨T₂, K_rem, hT₂1, hKrem0, hstep_sharp⟩ :=
    unflooredDelaySol_sharp_step hq0 hq1 b hS hα hy_lim
  let y : ℕ → ℝ := fun r ↦ (r : ℝ) ^ β * S r
  have hbound_fin : ∀ t : ℕ, T₂ ≤ t →
      |y t - α - α * ε * (Real.log (t : ℝ) / (t : ℝ))| ≤
        (2 * K_rem + 3 * (α * ε)) * ((t : ℝ))⁻¹ := by
    intro t ht
    have ht1 : 1 ≤ t := hT₂1.trans ht
    have ht0 : 0 < (t : ℝ) := by positivity
    have hlog_t0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
    have hfinN : ∀ N : ℕ, t ≤ N →
        |(y t - y N) - α * ε * (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))| ≤
          (2 * K_rem + 3 * (α * ε)) * ((t : ℝ))⁻¹ + (α * ε) * ((N : ℝ))⁻¹ := by
      intro N htN
      have hN1 : 1 ≤ N := ht1.trans htN
      have hN0 : 0 < (N : ℝ) := by positivity
      have hsum_diff : (y t - y N) - α * ε * ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 =
          ∑ s ∈ Finset.Ico t N, ((y s - y (s + 1)) - α * ε * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_sub_eq y htN]
      have hpartA : |(y t - y N) - α * ε * ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2| ≤
          K_rem * (2 / (t : ℝ)) := by
        rw [hsum_diff]
        calc |∑ s ∈ Finset.Ico t N,
              ((y s - y (s + 1)) - α * ε * (Real.log (s : ℝ) / (s : ℝ) ^ 2))|
            ≤ ∑ s ∈ Finset.Ico t N,
                |(y s - y (s + 1)) - α * ε * (Real.log (s : ℝ) / (s : ℝ) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.Ico t N, K_rem * ((s : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum fun s hs ↦ by
                dsimp only [y]; push_cast
                exact hstep_sharp s (ht.trans (Finset.mem_Ico.mp hs).1)
          _ = K_rem * ∑ s ∈ Finset.Ico t N, ((s : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
          _ ≤ K_rem * (2 / (t : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le ht1 htN) hKrem0
      have hpartB : |∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
          (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))| ≤
          3 * ((t : ℝ))⁻¹ + ((N : ℝ))⁻¹ := by
        have h1 := sum_Ico_log_div_sq_abs_le ht1 htN
        have htri := abs_sub_le (∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2)
          ((Real.log (t : ℝ) + 1) / (t : ℝ) - (Real.log (N : ℝ) + 1) / (N : ℝ))
          (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))
        have heq2 : ((Real.log (t : ℝ) + 1) / (t : ℝ) - (Real.log (N : ℝ) + 1) / (N : ℝ)) -
            (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ)) =
            ((t : ℝ))⁻¹ - ((N : ℝ))⁻¹ := by field_simp; ring
        have h2 : |((t : ℝ))⁻¹ - ((N : ℝ))⁻¹| ≤ ((t : ℝ))⁻¹ + ((N : ℝ))⁻¹ := by
          simpa only [abs_of_pos (inv_pos.mpr ht0), abs_of_pos (inv_pos.mpr hN0)] using
            abs_sub ((t : ℝ))⁻¹ ((N : ℝ))⁻¹
        rw [heq2] at htri
        linarith [show (2 : ℝ) / (t : ℝ) = 2 * ((t : ℝ))⁻¹ by ring]
      have hid_tri : (y t - y N) -
            α * ε * (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ)) =
          ((y t - y N) - α * ε * ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2) +
            (α * ε) * (∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
              (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))) := by ring
      rw [hid_tri]
      have hαε0 : 0 ≤ α * ε := by positivity
      calc |_ + _|
          ≤ |(y t - y N) - α * ε * ∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2| +
              (α * ε) * |∑ s ∈ Finset.Ico t N, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
                (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hαε0])
        _ ≤ K_rem * (2 / (t : ℝ)) + (α * ε) * (3 * ((t : ℝ))⁻¹ + ((N : ℝ))⁻¹) :=
            add_le_add hpartA (mul_le_mul_of_nonneg_left hpartB hαε0)
        _ = (2 * K_rem + 3 * (α * ε)) * ((t : ℝ))⁻¹ + (α * ε) * ((N : ℝ))⁻¹ := by
            rw [div_eq_mul_inv]; ring
    have hlim_lhs : Tendsto (fun N : ℕ ↦ |(y t - y N) -
        α * ε * (Real.log (t : ℝ) / (t : ℝ) - Real.log (N : ℝ) / (N : ℝ))|) atTop
        (𝓝 |y t - α - α * ε * (Real.log (t : ℝ) / (t : ℝ))|) := by
      have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_log_div_id.comp tendsto_natCast_atTop_atTop
      have h_in := ((tendsto_const_nhds (x := y t)).sub hy_lim).sub
        ((tendsto_const_nhds (x := α * ε)).mul
          ((tendsto_const_nhds (x := Real.log (t : ℝ) / (t : ℝ))).sub hlogN))
      simpa only [sub_zero, show y t - α - α * ε * (Real.log (t : ℝ) / (t : ℝ)) =
        (y t - α) - α * ε * (Real.log (t : ℝ) / (t : ℝ) - 0) by ring] using h_in.abs
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (2 * K_rem + 3 * (α * ε)) * ((t : ℝ))⁻¹ +
        (α * ε) * ((N : ℝ))⁻¹) atTop (𝓝 ((2 * K_rem + 3 * (α * ε)) * ((t : ℝ))⁻¹)) := by
      have hinvN : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinvN)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_atTop.mpr ⟨t, hfinN⟩)
  refine ⟨α, hα, Asymptotics.isBigO_iff.mpr ⟨(2 * K_rem + 3 * (α * ε)) / α, ?_⟩⟩
  filter_upwards [eventually_ge_atTop T₂] with t ht
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0),
    show y t / α - (1 + ε * Real.log (t : ℝ) / (t : ℝ)) =
      (y t - α - α * ε * (Real.log (t : ℝ) / (t : ℝ))) / α by field_simp [hα.ne']; ring,
    abs_div, abs_of_pos hα, div_le_iff₀ hα]
  have hbt := hbound_fin t ht
  rwa [mul_right_comm _ _ α, div_mul_cancel₀ _ hα.ne']

/-- Existence of a positive, antitone solution to the unfloored continuous-delay survival
recurrence exhibiting the sharp algebraic decay `α * t ^ (-hodBeta q b)` with `α > 0` and
logarithmic subleading correction `hodEps q b * log t / t + O(t⁻¹)`. -/
theorem exists_unflooredDelaySol_noteosc (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    ∃ (S : ℕ → ℝ) (α : ℝ), IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S ∧ 0 < α ∧
      ((fun t : ℕ ↦ (t : ℝ) ^ (hodBeta (q : ℝ) b) * S t / α -
        (1 + hodEps (q : ℝ) b * Real.log (t : ℝ) / (t : ℝ))) =O[atTop]
          fun t : ℕ ↦ ((t : ℝ))⁻¹) := by
  obtain ⟨T₀, _, _, hS_pos, _, hS_step, hsol⟩ := delayWitnessRec_props q hq0 hq1 b
  let S := delayWitnessRec q b T₀
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have ha : 0 < a := hodCritCoeff_pos hq0 hq1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_one_sub_rpow_sub_linear β
  obtain ⟨T_ch, _, hch⟩ := choose_delay_threshold q hq0 hq1 b
  obtain ⟨T_rec, hrec⟩ := eventually_atTop.mp hsol.2.2.2
  let C_u := a + a + |b| + 1
  let C_η := C_u * (4 * β)
  let C_err := (2 : ℝ) ^ β * (C₁ + 2 * β * C_η)
  have hsmall : Tendsto (fun n : ℕ ↦ max C_η C_err * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := max C_η C_err)).mul
        (tendsto_log_div_id.comp tendsto_natCast_atTop_atTop)
  obtain ⟨T_sm, hsm⟩ := eventually_atTop.mp
    (hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨T_log, hlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  let T₁ := max (2 * max T₀ T_ch) (max T_rec (max T_sm (max T_log 4)))
  let c : ℕ → ℝ := fun n ↦ if n < T₁ then 0 else C_err * (Real.log (n : ℝ) / (n : ℝ) ^ 2)
  let y : ℕ → ℝ := fun n ↦ (n : ℝ) ^ β * S n
  have hc_step : ∀ n : ℕ, T₁ ≤ n →
      0 ≤ c n ∧ c n ≤ 1 / 2 ∧ (1 - c n) * y n ≤ y (n + 1) := by
    intro n hn
    have hn_ch : T_ch ≤ n := by omega
    have hn_rec : T_rec ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_sm : T_sm ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hn_log : T_log ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hlogn : 1 ≤ Real.log (n : ℝ) := hlog n hn_log
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn0]
    have hc_eq : c n = C_err * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
      dsimp only [c]; split_ifs with h
      · omega
      · rfl
    have hc_nonneg : 0 ≤ c n := by rw [hc_eq]; positivity
    have hsm_n := hsm n hn_sm
    have hc_half : c n ≤ 1 / 2 := by
      rw [hc_eq]
      calc C_err * (Real.log (n : ℝ) / (n : ℝ) ^ 2)
          ≤ max C_η C_err * (Real.log (n : ℝ) / (n : ℝ)) := by
            refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (by linarith) hn0 (by nlinarith)
        _ ≤ 1 / 2 := hsm_n
    let u := (n : ℝ) + 1 - (a * Real.log ((n : ℝ) + 1) + b) - 1
    let k := ⌊u⌋.toNat
    have hu_lo : (n : ℝ) / 2 + 1 ≤ u := by dsimp only [u]; linarith [(hch n hn_ch).2.1]
    have hu_hi : u ≤ (n : ℝ) - 1 := by linarith [(hch n hn_ch).1]
    have hk_le : k ≤ n := by
      have := Int.floor_le_iff.mpr (by push_cast; linarith : u < ((n : ℤ) : ℝ) + 1)
      omega
    have hfl_eq : (⌊u⌋ : ℝ) = (k : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))).symm
    have hk_half : (n : ℝ) / 2 ≤ (k : ℝ) := by linarith [Int.sub_one_lt_floor u]
    have hk_T₀ : T₀ ≤ k := by
      have h2T : (2 * T₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * T₀ ≤ n)
      have hT0_half : (T₀ : ℝ) ≤ (n : ℝ) / 2 := by linarith
      exact_mod_cast (show (T₀ : ℝ) ≤ (k : ℝ) by linarith)
    have hk_Tch : T_ch ≤ k := by
      have h2T : (2 * T_ch : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * T_ch ≤ n)
      have hTch_half : (T_ch : ℝ) ≤ (n : ℝ) / 2 := by linarith
      exact_mod_cast (show (T_ch : ℝ) ≤ (k : ℝ) by linarith)
    let η := ∑ i ∈ Finset.Ico k n, (2 * β / ((i : ℝ) + 1))
    have hnk_le : (n : ℝ) - (k : ℝ) ≤ C_u * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith)
      rw [Real.log_mul two_ne_zero hn0.ne'] at h1
      have hlog2_le := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (n : ℝ) by linarith)
      have ha1 : a * Real.log ((n : ℝ) + 1) ≤ a * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have hb_le : b + 1 ≤ (|b| + 1) * Real.log (n : ℝ) := by
        nlinarith [le_abs_self b, abs_nonneg b]
      dsimp only [C_u]; linarith [Int.sub_one_lt_floor u]
    have hη_ub : η ≤ C_η * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hterm : ∀ i ∈ Finset.Ico k n, 2 * β / ((i : ℝ) + 1) ≤ 4 * β / (n : ℝ) := fun i hi ↦ by
        have hki : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).1
        calc 2 * β / ((i : ℝ) + 1) ≤ 2 * β / ((n : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = 4 * β / (n : ℝ) := by ring
      calc η ≤ ∑ _i ∈ Finset.Ico k n, (4 * β / (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((n : ℝ) - (k : ℝ)) * (4 * β / (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk_le]
        _ ≤ (C_u * Real.log (n : ℝ)) * (4 * β / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hnk_le (by positivity)
        _ = C_η * (Real.log (n : ℝ) / (n : ℝ)) := by dsimp only [C_η]; ring
    have hη_half : η ≤ 1 / 2 := hη_ub.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)).trans hsm_n)
    have hη0 : 0 ≤ η := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hSn_prod : (1 - η) * S k ≤ S n := by
      have hcoeff : ∀ i ∈ Finset.Ico k n, 0 ≤ 2 * β / ((i : ℝ) + 1) ∧
          2 * β / ((i : ℝ) + 1) ≤ 1 := fun i hi ↦ ⟨by positivity,
        (hch i (hk_Tch.trans (Finset.mem_Ico.mp hi).1)).2.2.1.trans (by norm_num)⟩
      have hprod_step : (∏ i ∈ Finset.Ico k n, (1 - 2 * β / ((i : ℝ) + 1))) * S k ≤ S n :=
        prod_step_le_of_step_le hk_le (fun i hi ↦ by linarith [(hcoeff i hi).2])
          fun i hi ↦ hS_step i (hk_T₀.trans (Finset.mem_Ico.mp hi).1)
      have hprod_ge := (prod_one_sub_ge_one_sub_sum hk_le hcoeff).1
      nlinarith [mul_le_mul_of_nonneg_right hprod_ge (hS_pos k).le]
    have hSk_le : S k ≤ (1 + 2 * η) * S n := by
      have h1 : 1 ≤ (1 - η) * (1 + 2 * η) := by nlinarith
      calc S k ≤ S k * ((1 - η) * (1 + 2 * η)) := le_mul_of_one_le_right (hS_pos k).le h1
        _ = (1 + 2 * η) * ((1 - η) * S k) := by ring
        _ ≤ (1 + 2 * η) * S n := mul_le_mul_of_nonneg_left hSn_prod (by linarith)
    have hlin_le : linInterp S u ≤ (1 + 2 * η) * S n :=
      (linInterp_bounds_of_antitone hsol.2.2.1 (by linarith : 0 ≤ u)).2.trans hSk_le
    have hrpow_n : (q : ℝ) ^ (a * Real.log ((n : ℝ) + 1) + b) * (1 - (q : ℝ)) =
        β / ((n : ℝ) + 1) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 (by positivity)
    have hrec_n : S (n + 1) = S n - (β / ((n : ℝ) + 1)) * linInterp S u := by
      dsimp only [S]; rw [hrec n hn_rec, hrpow_n]
    have hS_lb : (1 - β / ((n : ℝ) + 1) - 2 * β * C_η * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n ≤
        S (n + 1) := by
      have h1 : (β / ((n : ℝ) + 1)) * (2 * η) ≤
          2 * β * C_η * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
        have hdiv : β / ((n : ℝ) + 1) ≤ β / (n : ℝ) :=
          div_le_div_of_nonneg_left hβ.le hn0 (by linarith)
        calc (β / ((n : ℝ) + 1)) * (2 * η)
            ≤ (β / (n : ℝ)) * (2 * (C_η * (Real.log (n : ℝ) / (n : ℝ)))) :=
              mul_le_mul hdiv (mul_le_mul_of_nonneg_left hη_ub (by norm_num))
                (by positivity) (by positivity)
          _ = 2 * β * C_η * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by ring
      have hSn0 : 0 ≤ S n := (hS_pos n).le
      calc (1 - β / ((n : ℝ) + 1) - 2 * β * C_η * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n
          ≤ (1 - β / ((n : ℝ) + 1) - (β / ((n : ℝ) + 1)) * (2 * η)) * S n := by gcongr
        _ = S n - (β / ((n : ℝ) + 1)) * ((1 + 2 * η) * S n) := by ring
        _ ≤ S n - (β / ((n : ℝ) + 1)) * linInterp S u := by gcongr
        _ = S (n + 1) := hrec_n.symm
    have hinv0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hb1 := hC₁ (1 / ((n : ℝ) + 1))
      ⟨by linarith, (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)⟩
    have hrpow_ub : (1 - 1 / ((n : ℝ) + 1)) ^ β ≤
        1 - β / ((n : ℝ) + 1) + C₁ * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
      have h1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
        rw [one_div, inv_pow, div_eq_mul_inv]
        calc (((n : ℝ) + 1) ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (sq_le_sq' (by linarith) (by linarith))
          _ ≤ Real.log (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
              le_mul_of_one_le_left (by positivity) hlogn
      have hC1_bound : (1 - 1 / ((n : ℝ) + 1)) ^ β - (1 - β * (1 / ((n : ℝ) + 1))) ≤
          C₁ * (1 / ((n : ℝ) + 1)) ^ 2 := (abs_le.mp hb1).2
      have hC1_mul : C₁ * (1 / ((n : ℝ) + 1)) ^ 2 ≤ C₁ * (Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hC₁0
      have hmul_b : β * (1 / ((n : ℝ) + 1)) = β / ((n : ℝ) + 1) := by ring
      linarith
    have hpow_2 : ((n : ℝ) + 1) ^ β ≤ (2 : ℝ) ^ β * (n : ℝ) ^ β := by
      rw [← Real.mul_rpow (by norm_num) hn0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
    have hpow_t : ((n : ℝ) + 1) ^ β * (1 - 1 / ((n : ℝ) + 1)) ^ β = (n : ℝ) ^ β := by
      have h1_sub : 0 ≤ 1 - 1 / ((n : ℝ) + 1) :=
        sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith))
      rw [← Real.mul_rpow (by positivity) h1_sub]
      congr 1; field_simp; ring
    have hy_step : (1 - c n) * y n ≤ y (n + 1) := by
      have hSn0 : 0 ≤ S n := (hS_pos n).le
      have hS_lb2 : ((1 - 1 / ((n : ℝ) + 1)) ^ β -
          (C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n ≤ S (n + 1) := by
        have h1 : (1 - 1 / ((n : ℝ) + 1)) ^ β -
            (C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
            1 - β / ((n : ℝ) + 1) - 2 * β * C_η * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
          linarith
        exact (mul_le_mul_of_nonneg_right h1 hSn0).trans hS_lb
      have hmul := mul_le_mul_of_nonneg_left hS_lb2 (by positivity : 0 ≤ ((n : ℝ) + 1) ^ β)
      have hnorm : ((n : ℝ) + 1) ^ β * ((C₁ + 2 * β * C_η) *
          (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n ≤ c n * y n := by
        rw [hc_eq]
        have h1 : ((n : ℝ) + 1) ^ β * S n ≤ (2 : ℝ) ^ β * y n := by
          dsimp only [y]
          have h2 := mul_le_mul_of_nonneg_right hpow_2 hSn0
          have h3 : (2 : ℝ) ^ β * (n : ℝ) ^ β * S n = (2 : ℝ) ^ β * ((n : ℝ) ^ β * S n) := by
            ring
          linarith
        calc ((n : ℝ) + 1) ^ β * ((C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n
            = (C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) * (((n : ℝ) + 1) ^ β * S n) :=
              by ring
          _ ≤ (C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) * ((2 : ℝ) ^ β * y n) := by
              gcongr
          _ = C_err * (Real.log (n : ℝ) / (n : ℝ) ^ 2) * y n := by dsimp only [C_err]; ring
      have hmul_eq : ((n : ℝ) + 1) ^ β * (((1 - 1 / ((n : ℝ) + 1)) ^ β -
          (C₁ + 2 * β * C_η) * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n) =
          y n - ((n : ℝ) + 1) ^ β * ((C₁ + 2 * β * C_η) *
            (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * S n := by
        dsimp only [y]
        linear_combination (S n) * hpow_t
      dsimp only [y]; push_cast
      have : (1 - c n) * ((n : ℝ) ^ β * S n) = y n - c n * y n := by dsimp only [y]; ring
      linarith
    exact ⟨hc_nonneg, hc_half, hy_step⟩
  have hexp_ge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-2 * x) ≤ 1 - x := fun x hx0 hx2 ↦ by
    have hx1 : 0 < 1 - x := by linarith
    have h1 : Real.log ((1 - x)⁻¹) ≤ x / (1 - x) := by
      rw [show (1 - x)⁻¹ = 1 + x / (1 - x) by field_simp [hx1.ne']; ring]
      simpa only [add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / (1 - x))
    rw [Real.log_inv] at h1
    have h2 : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ hx1]; nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hx1)
  have hy_lb : ∀ t : ℕ, T₁ ≤ t →
      Real.exp (-2 * C_err * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ))) * y T₁ ≤ y t := by
    intro t ht
    have hprod_step : (∏ s ∈ Finset.Ico T₁ t, (1 - c s)) * y T₁ ≤ y t :=
      prod_step_le_of_step_le ht (fun s hs ↦ by
        linarith [(hc_step s (Finset.mem_Ico.mp hs).1).2.1])
        fun s hs ↦ (hc_step s (Finset.mem_Ico.mp hs).1).2.2
    have hexp_prod : Real.exp (-2 * C_err * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ))) ≤
        ∏ s ∈ Finset.Ico T₁ t, (1 - c s) := by
      have hle1 : Real.exp (-2 * C_err * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ))) ≤
          Real.exp (∑ s ∈ Finset.Ico T₁ t, (-2 * c s)) := by
        rw [Real.exp_le_exp, ← Finset.mul_sum]
        have hsum_c : ∑ s ∈ Finset.Ico T₁ t, c s =
            C_err * ∑ s ∈ Finset.Ico T₁ t, Real.log (s : ℝ) / (s : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hT1s : T₁ ≤ s := (Finset.mem_Ico.mp hs).1
          dsimp only [c]; split_ifs with h
          · omega
          · rfl
        have hsum_ub : ∑ s ∈ Finset.Ico T₁ t, Real.log (s : ℝ) / (s : ℝ) ^ 2 ≤
            (Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ) := by
          have hlog_sum := (abs_le.mp (sum_Ico_log_div_sq_abs_le (by omega : 1 ≤ T₁) ht)).2
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
          have hFN : 0 ≤ (Real.log (t : ℝ) + 1) / (t : ℝ) :=
            div_nonneg (by linarith [Real.log_nonneg ht1]) (by linarith)
          have h3 : (Real.log (T₁ : ℝ) + 1) / (T₁ : ℝ) + 2 / (T₁ : ℝ) =
              (Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ) := by
            rw [← add_div]; congr 1; ring
          linarith
        rw [hsum_c]
        have hC_err0 : 0 ≤ C_err := by positivity
        calc -2 * C_err * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ))
            = (-2 * C_err) * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ)) := by ring
          _ ≤ (-2 * C_err) * ∑ s ∈ Finset.Ico T₁ t, Real.log (s : ℝ) / (s : ℝ) ^ 2 :=
              mul_le_mul_of_nonpos_left hsum_ub (by linarith)
          _ = -2 * (C_err * ∑ s ∈ Finset.Ico T₁ t, Real.log (s : ℝ) / (s : ℝ) ^ 2) := by ring
      have hle2 : Real.exp (∑ s ∈ Finset.Ico T₁ t, (-2 * c s)) ≤
          ∏ s ∈ Finset.Ico T₁ t, (1 - c s) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun s hs ↦
          hexp_ge (c s) (hc_step s (Finset.mem_Ico.mp hs).1).1
            (hc_step s (Finset.mem_Ico.mp hs).1).2.1
      exact hle1.trans hle2
    have hyT1 : 0 ≤ y T₁ := by
      dsimp only [y]
      exact mul_nonneg (by positivity : (0 : ℝ) ≤ (T₁ : ℝ) ^ β) (hS_pos T₁).le
    exact (mul_le_mul_of_nonneg_right hexp_prod hyT1).trans hprod_step
  have h_nontriv : ¬ Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * S t) atTop (𝓝 0) := by
    intro h0
    have hT₁0 : 0 < (T₁ : ℝ) := by exact_mod_cast (by omega : 0 < T₁)
    let L := Real.exp (-2 * C_err * ((Real.log (T₁ : ℝ) + 3) / (T₁ : ℝ))) * y T₁
    have hL : 0 < L := mul_pos (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos hT₁0 β) (hS_pos T₁))
    have h_ev := h0.eventually (gt_mem_nhds hL)
    obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop T₁).and h_ev).exists
    exact absurd ht2 (not_lt.mpr (hy_lb t ht1))
  obtain ⟨α, hα, hasymp⟩ := tendsto_unflooredDelaySol_noteosc hq0 hq1 b hsol h_nontriv
  exact ⟨S, α, hsol, hα, hasymp⟩

end Papers.arxiv_2503_08171
