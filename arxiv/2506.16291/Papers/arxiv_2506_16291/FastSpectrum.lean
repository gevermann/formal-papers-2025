module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Fast Lyapunov Spectrum for Finite Exponents and Corollaries (Sections 3.2–3.3)

Formalization of Sections 3.2 and 3.3 (corollaries) of Fang–Moreira–Wang–Zhang
(`arXiv:2506.16291v1`):

* Section 3.2 (`0 < α < ∞`): scaling-equivalence invariance, coding box nonemptiness,
  Lemma 3.2, `Γ_∞(β)` and Lemma 3.3, and Theorem A(ii).
* Section 3.3 (Corollaries): Corollary 3.4 and Corollary 3.5.

## Main declarations

* `isScalingEquiv_refl`, `isScalingEquiv_symm`, `isScalingEquiv_trans`,
  `isScalingFunction_of_isScalingEquiv`, `betaPsi_eq_of_isScalingEquiv`,
  `one_le_betaPsi_of_mono`, `MarkovRenyiMap.fastCodingLevelSet_eq_of_isScalingEquiv`.
* `MarkovRenyiMap.codingBox_nonempty`, `MarkovRenyiMap.nonempty_fastCodingLevelSet_iff`,
  `MarkovRenyiMap.nonempty_fastLyapunovLevelSet_iff`: Lemma 3.2.
* `MarkovRenyiMap.gammaInfty`, `MarkovRenyiMap.fastCodingLevelSet_subset_gammaInfty`,
  `MarkovRenyiMap.dimH_gammaInfty_le`: Lemma 3.3.
* `MarkovRenyiMap.dimH_fastCodingLevelSet_finite`, `MarkovRenyiMap.fastLyapunovSpectrum_finite`:
  Theorem A(ii).
* `MarkovRenyiMap.dimH_coding_tendsto_top`, `xiPhi`,
  `MarkovRenyiMap.dimH_log_coding_div_eq_one`: Corollaries 3.4 and 3.5.

## Source correspondence

* Section 3.2 (`MR_FMWZ.tex`, L915–1195), Lemma 3.2,
  Lemma 3.3, Theorem A(ii):
  `MarkovRenyiMap.nonempty_fastCodingLevelSet_iff`,
  `MarkovRenyiMap.nonempty_fastLyapunovLevelSet_iff`, `MarkovRenyiMap.gammaInfty`,
  `MarkovRenyiMap.dimH_gammaInfty_le`, `MarkovRenyiMap.dimH_fastCodingLevelSet_finite`,
  `MarkovRenyiMap.fastLyapunovSpectrum_finite`.
* Section 3.3 (`MR_FMWZ.tex`, L1220–1300), Corollaries 3.4 and 3.5:
  `MarkovRenyiMap.dimH_coding_tendsto_top`, `xiPhi`, `MarkovRenyiMap.dimH_log_coding_div_eq_one`.

## Formalization notes

None for Sections 3.2 and 3.3.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Auxiliary `ℝ≥0∞`, `EReal`, and Cesàro limit helpers -/

private lemma ereal_coe_ennreal_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

private lemma tendsto_ereal_top_iff {f : ℕ → ℝ} :
    Tendsto (fun n : ℕ ↦ (f n : EReal)) atTop (𝓝 ⊤) ↔ Tendsto f atTop atTop := by
  refine ⟨fun h ↦ tendsto_atTop_atTop.mpr fun B ↦ ?_, fun h ↦ EReal.tendsto_coe_atTop.comp h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Ioi_mem_nhds (EReal.coe_lt_top B)))
  exact ⟨N, fun n hn ↦ (EReal.coe_lt_coe_iff.mp (hN n hn)).le⟩

private lemma tendsto_one_div_of_div_nat {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ψ n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_self (hpos n hn).le (by exact_mod_cast hn)) hdiv)

private lemma liminf_inv_eq_inv_limsup (f : ℕ → ℝ≥0∞) :
    liminf (fun n : ℕ ↦ (f n)⁻¹) atTop = (limsup f atTop)⁻¹ :=
  le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun _ hx ↦ liminf_le_of_frequently_le
      ((frequently_lt_of_lt_limsup (by isBoundedDefault) (ENNReal.inv_lt_iff_inv_lt.mp hx)).mono
        fun _ hn ↦ (ENNReal.inv_lt_iff_inv_lt.mp hn).le) (by isBoundedDefault))
    (le_of_forall_lt_imp_le_of_dense fun _ hx ↦ le_liminf_of_le (by isBoundedDefault)
      ((eventually_lt_of_limsup_lt (ENNReal.lt_inv_iff_lt_inv.mp hx)).mono
        fun _ hn ↦ (ENNReal.lt_inv_iff_lt_inv.mp hn).le))

private lemma limsup_mul_eq_of_tendsto_one {a b : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 1)) :
    limsup (fun n : ℕ ↦ a n * b n) atTop = limsup b atTop := by
  have hle : ∀ {u v : ℕ → ℝ≥0∞}, Tendsto u atTop (𝓝 1) →
      limsup (fun n : ℕ ↦ u n * v n) atTop ≤ limsup v atTop := fun {u v} hu ↦
    le_of_forall_gt_imp_ge_of_dense fun x hx ↦ by
      rcases eq_or_ne x ⊤ with rfl | hx_top
      · exact le_top
      · obtain ⟨y, hvy, hyx⟩ := exists_between hx
        have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hvy).ne'
        have hy_top : y ≠ ⊤ := (hyx.trans (lt_top_iff_ne_top.mpr hx_top)).ne
        have h1 : (1 : ℝ≥0∞) < x / y := by
          rw [ENNReal.lt_div_iff_mul_lt (Or.inl hy0) (Or.inl hy_top), one_mul]; exact hyx
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hu.eventually (gt_mem_nhds h1), eventually_lt_of_limsup_lt hvy] with n h1 h2
        exact (mul_le_mul' h1.le h2.le).trans_eq (ENNReal.div_mul_cancel hy0 hy_top)
  refine le_antisymm (hle ha) ?_
  have hainv : Tendsto (fun n : ℕ ↦ (a n)⁻¹) atTop (𝓝 1) := by simpa only [inv_one] using ha.inv
  have hev : ∀ᶠ n : ℕ in atTop, (a n)⁻¹ * (a n * b n) = b n := by
    filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one),
      ha.eventually (gt_mem_nhds ENNReal.one_lt_top)] with n h0 htop
    rw [← mul_assoc, ENNReal.inv_mul_cancel h0.ne' htop.ne, one_mul]
  rw [← limsup_congr hev]; exact hle hainv

private lemma limsup_add_eq_of_tendsto_zero {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) :
    limsup (fun n : ℕ ↦ a n + b n) atTop = limsup a atTop := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_)
    (limsup_le_limsup (Eventually.of_forall fun _ ↦ le_self_add)
      (by isBoundedDefault) (by isBoundedDefault))
  rcases eq_or_ne x ⊤ with rfl | _
  · exact le_top
  · obtain ⟨y, hay, hyx⟩ := exists_between hx
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_limsup_lt hay,
      hb.eventually (gt_mem_nhds (tsub_pos_of_lt hyx))] with n h1 h2
    exact (add_le_add h1.le h2.le).trans_eq (add_tsub_cancel_of_le hyx.le)

private lemma limsup_const_add_ennreal (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ c + f n) atTop = c + limsup f atTop := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
  · rcases eq_or_ne x ⊤ with rfl | _
    · exact le_top
    · have hcx : c ≤ x := le_self_add.trans hx.le
      have hlt : limsup f atTop < x - c := by_contra fun h ↦
        ((add_tsub_cancel_of_le hcx).symm.trans_le (add_le_add le_rfl (not_lt.mp h))).not_gt hx
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
      exact (add_le_add le_rfl hn.le).trans_eq (add_tsub_cancel_of_le hcx)
  · by_cases hxc : x ≤ c
    · exact hxc.trans (le_limsup_of_frequently_le
        (Eventually.of_forall fun _ ↦ le_self_add).frequently (by isBoundedDefault))
    · have hcx : c ≤ x := (not_le.mp hxc).le
      have hlt : x - c < limsup f atTop := by_contra fun h ↦
        ((add_le_add le_rfl (not_lt.mp h)).trans_eq (add_tsub_cancel_of_le hcx)).not_gt hx
      exact le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono
        fun _ hn ↦ (add_tsub_cancel_of_le hcx).symm.trans_le (add_le_add le_rfl hn.le))
        (by isBoundedDefault)

private lemma limsup_const_mul_ennreal {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ c * f n) atTop = c * limsup f atTop := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
  · rcases eq_or_ne x ⊤ with rfl | _
    · exact le_top
    · have hlt : limsup f atTop < x / c := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc_top), mul_comm]; exact hx
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
      exact (mul_le_mul_right hn.le c).trans_eq (ENNReal.mul_div_cancel hc0 hc_top)
  · have hlt : x / c < limsup f atTop := by
      rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc_top), mul_comm]; exact hx
    exact le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono
      fun _ hn ↦ (ENNReal.mul_div_cancel hc0 hc_top).symm.trans_le (mul_le_mul_right hn.le c))
      (by isBoundedDefault)

private lemma liminf_ofReal_div_eq_inv {A B f d e : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hf_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hd_tend : Tendsto d atTop (𝓝 1)) (he_tend : Tendsto e atTop (𝓝 0))
    (he_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ e n)
    (hA_pos : ∀ᶠ n : ℕ in atTop, 0 < A n) (hB_pos : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hBA : ∀ᶠ n : ℕ in atTop, B n / A n = (c₁ + c₂ * f n + e n) / d n) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal (A n / B n)) atTop =
      (ENNReal.ofReal c₁ + ENNReal.ofReal c₂ *
        limsup (fun n : ℕ ↦ ENNReal.ofReal (f n)) atTop)⁻¹ := by
  have hinv : liminf (fun n : ℕ ↦ ENNReal.ofReal (A n / B n)) atTop =
      liminf (fun n : ℕ ↦ (ENNReal.ofReal (B n / A n))⁻¹) atTop := liminf_congr (by
    filter_upwards [hA_pos, hB_pos] with n hA hB
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hB hA), inv_div])
  have hd_e : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (d n))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, inv_one] using
      ((ENNReal.continuous_ofReal.tendsto 1).comp hd_tend).inv
  have he_e : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (e n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp he_tend
  have hsup : limsup (fun n : ℕ ↦ ENNReal.ofReal (B n / A n)) atTop =
      limsup (fun n : ℕ ↦ (ENNReal.ofReal (d n))⁻¹ *
        ((ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * ENNReal.ofReal (f n)) +
          ENNReal.ofReal (e n))) atTop := limsup_congr (by
    filter_upwards [hf_nn, he_nn, hd_tend.eventually (Ioi_mem_nhds zero_lt_one), hBA] with
      n hf he hd hEq
    rw [← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul hc₂.le,
      ← ENNReal.ofReal_add hc₁.le (mul_nonneg hc₂.le hf), ← ENNReal.ofReal_add (by positivity) he,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), hEq, div_eq_inv_mul])
  rw [hinv, liminf_inv_eq_inv_limsup, hsup, limsup_mul_eq_of_tendsto_one hd_e,
    limsup_add_eq_of_tendsto_zero he_e, limsup_const_add_ennreal,
    limsup_const_mul_ennreal (ENNReal.ofReal_pos.mpr hc₂).ne' ENNReal.ofReal_ne_top]

private lemma ereal_limsup_coe_ennreal (u : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ (u n : EReal)) atTop = ((limsup u atTop : ℝ≥0∞) : EReal) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
  · induction x using EReal.rec with
    | bot => exact ((EReal.bot_lt_coe 0).trans_le (EReal.coe_ennreal_nonneg _)).not_gt hx |>.elim
    | top => exact le_top
    | coe r =>
      have hr0 : 0 ≤ r := EReal.coe_nonneg.mp (lt_of_le_of_lt (EReal.coe_ennreal_nonneg _) hx).le
      have hlt : limsup u atTop < ENNReal.ofReal r := by
        rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, ereal_coe_ennreal_ofReal_of_nonneg hr0]
      exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hlt).mono fun _ hn ↦
        (ereal_coe_ennreal_ofReal_of_nonneg hr0).symm ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          hn.le)
  · induction x using EReal.rec with
    | bot => exact bot_le
    | top => exact (not_lt_of_ge le_top hx).elim
    | coe r =>
      by_cases hr0 : r ≤ 0
      · exact (EReal.coe_le_coe_iff.mpr hr0).trans (le_limsup_of_frequently_le
          (Eventually.of_forall fun n ↦ EReal.coe_ennreal_nonneg (u n)).frequently
          (by isBoundedDefault))
      · have hr_pos : 0 < r := not_le.mp hr0
        have hlt : ENNReal.ofReal r < limsup u atTop := by
          rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, ereal_coe_ennreal_ofReal_of_nonneg hr_pos.le]
        exact le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup (by isBoundedDefault)
          hlt).mono fun _ hn ↦ (ereal_coe_ennreal_ofReal_of_nonneg hr_pos.le).symm ▸
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn.le) (by isBoundedDefault)

private lemma tendsto_cesaro_atTop {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f k) / (n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf ⊢
  intro B
  obtain ⟨N, hN⟩ := hf (max (2 * B) 0)
  refine ⟨max (2 * N) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn2N : 2 * N ≤ n := (le_max_left _ _).trans hn
  have htail : ((n - N : ℕ) : ℝ) * max (2 * B) 0 ≤ ∑ k ∈ Finset.Ico N n, f k := by
    rw [← Nat.card_Ico N n, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ hN k (Finset.mem_Ico.mp hk).1
  have hhalf : (n : ℝ) / 2 ≤ ((n - N : ℕ) : ℝ) := by
    have h2 : (n : ℝ) ≤ 2 * ((n - N : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - N) by omega)
    linarith
  have hsum : B * (n : ℝ) ≤ ∑ k ∈ Finset.range n, f k := by
    rw [← Finset.sum_range_add_sum_Ico f (show N ≤ n by omega)]
    have h0 : 0 ≤ ∑ k ∈ Finset.range N, f k := Finset.sum_nonneg fun k _ ↦ hf_nn k
    have hmul : B * (n : ℝ) ≤ ((n - N : ℕ) : ℝ) * max (2 * B) 0 :=
      (by nlinarith [le_max_left (2 * B) 0] : B * (n : ℝ) ≤ ((n : ℝ) / 2) * max (2 * B) 0).trans
        (mul_le_mul_of_nonneg_right hhalf (le_max_right _ _))
    linarith
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr hsum

private lemma tendsto_weighted_sum_div_one {u φ : ℕ → ℝ} (hφ_pos : ∀ k, 0 < φ k)
    (hφ_top : Tendsto φ atTop atTop) (hu : Tendsto (fun k : ℕ ↦ u k / φ k) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, u k) / (∑ k ∈ Finset.range n, φ k))
      atTop (𝓝 1) := by
  set ψ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, φ k
  have hψ_top : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_self (Finset.sum_nonneg fun k _ ↦ (hφ_pos k).le) (by exact_mod_cast hn))
      (tendsto_cesaro_atTop (fun k ↦ (hφ_pos k).le) hφ_top)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  set C₀ : ℝ := ∑ k ∈ Finset.range N, |u k - φ k|
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hψ_top) (2 * C₀ / ε + 1)
  refine ⟨max (max N N₁) 1, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left N N₁).trans ((le_max_left _ 1).trans hn)
  have hN₁n : N₁ ≤ n := (le_max_right N N₁).trans ((le_max_left _ 1).trans hn)
  have hψ_pos : 0 < ψ n := lt_of_lt_of_le (hφ_pos 0)
    (Finset.single_le_sum (fun k _ ↦ (hφ_pos k).le)
      (Finset.mem_range.mpr ((le_max_right _ 1).trans hn)))
  have hdiff : |∑ k ∈ Finset.range n, u k - ψ n| ≤ C₀ + (ε / 2) * ψ n := by
    rw [show ∑ k ∈ Finset.range n, u k - ψ n = ∑ k ∈ Finset.range n, (u k - φ k) by
      dsimp only [ψ]; rw [Finset.sum_sub_distrib]]
    calc |∑ k ∈ Finset.range n, (u k - φ k)|
      _ ≤ C₀ + ∑ k ∈ Finset.Ico N n, |u k - φ k| := by
          rw [← Finset.sum_range_add_sum_Ico _ hNn]
          exact (abs_add_le _ _).trans
            (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ C₀ + ∑ k ∈ Finset.Ico N n, (ε / 2) * φ k := by
          gcongr with k hk
          have h1 := (hN k (Finset.mem_Ico.mp hk).1).le
          rw [Real.dist_eq, show u k / φ k - 1 = (u k - φ k) / φ k by
            field_simp [(hφ_pos k).ne'], abs_div, abs_of_pos (hφ_pos k)] at h1
          exact (div_le_iff₀ (hφ_pos k)).mp h1
      _ ≤ C₀ + (ε / 2) * ψ n := by
          rw [← Finset.mul_sum]
          have hle : ∑ k ∈ Finset.Ico N n, φ k ≤ ψ n := by
            dsimp only [ψ]; rw [← Finset.sum_range_add_sum_Ico _ hNn]
            linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦ (hφ_pos k).le]
          nlinarith
  rw [Real.dist_eq, show (∑ k ∈ Finset.range n, u k) / ψ n - 1 =
      (∑ k ∈ Finset.range n, u k - ψ n) / ψ n by field_simp [hψ_pos.ne'],
    abs_div, abs_of_pos hψ_pos, div_lt_iff₀ hψ_pos]
  linarith [(div_lt_iff₀ hε).mp (by linarith [hN₁ n hN₁n] : 2 * C₀ / ε < ψ n)]

/-! ### Section 3.2: Scaling Equivalence, Coding Box Nonemptiness, and Case `0 < α < ∞` -/

/-- Reflexivity of scaling equivalence for functions positive on `n ≥ 1`. -/
lemma isScalingEquiv_refl {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 < f n) :
    IsScalingEquiv f f := by
  rw [isScalingEquiv_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; exact (div_self (hf n hn).ne').symm

/-- Symmetry of scaling equivalence (`f / g → 1` implies `g / f → 1`). -/
lemma isScalingEquiv_symm {f g : ℕ → ℝ} (h : IsScalingEquiv f g) : IsScalingEquiv g f := by
  rw [isScalingEquiv_def] at h ⊢; simpa only [inv_div, inv_one] using h.inv₀ one_ne_zero

/-- Transitivity of scaling equivalence. -/
lemma isScalingEquiv_trans {f g h : ℕ → ℝ} (hfg : IsScalingEquiv f g) (hgh : IsScalingEquiv g h) :
    IsScalingEquiv f h := by
  rw [isScalingEquiv_def] at hfg hgh ⊢
  have hmul : Tendsto (fun n : ℕ ↦ (f n / g n) * (g n / h n)) atTop (𝓝 1) := by
    simpa only [mul_one] using hfg.mul hgh
  refine hmul.congr' ?_
  filter_upwards [hfg.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
  have hg_ne : g n ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hn; exact hn.false
  field_simp [hg_ne]

/-- Scaling equivalence preserves `IsScalingFunction` (assuming positivity on `n ≥ 1`). -/
lemma isScalingFunction_of_isScalingEquiv {ψ φ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (hφ_pos : ∀ n : ℕ, 1 ≤ n → 0 < φ n) (heq : IsScalingEquiv ψ φ) :
    IsScalingFunction φ := by
  refine ⟨hφ_pos, ((isScalingEquiv_symm heq).pos_mul_atTop zero_lt_one hψ.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hψ_ne : ψ n ≠ 0 := (hψ.1 n hn).ne'
  field_simp [hψ_ne]

/-- Scaling-equivalent positive functions share the same growth ratio constant `β_ψ`. -/
lemma betaPsi_eq_of_isScalingEquiv {ψ φ : ℕ → ℝ}
    (hψ : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n)
    (heq : IsScalingEquiv ψ φ) :
    betaPsi ψ = betaPsi φ := by
  have hc_r : Tendsto (fun n : ℕ ↦ (ψ (n + 1) / φ (n + 1)) * (φ n / ψ n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_one] using
      (heq.comp (tendsto_add_atTop_nat 1)).mul (isScalingEquiv_symm heq)
  have hc_e : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ψ (n + 1) / φ (n + 1)) * (φ n / ψ n)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hc_r
  rw [betaPsi_def, betaPsi_def]; symm; rw [← limsup_mul_eq_of_tendsto_one hc_e]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := hψ n hn; have h2 := hφ n hn
  have h3 := hψ (n + 1) (by omega); have h4 := hφ (n + 1) (by omega)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [h1.ne', h2.ne', h4.ne']

/-- Any positive non-decreasing function on `n ≥ 1` satisfies `1 ≤ β_ψ`. -/
lemma one_le_betaPsi_of_mono {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ψ m ≤ ψ n) :
    1 ≤ betaPsi ψ := by
  rw [betaPsi_def]
  refine le_limsup_of_frequently_le ((eventually_ge_atTop 1).frequently.mono fun n hn ↦ ?_)
    (by isBoundedDefault)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div (hpos n hn)).mpr (hmono n (n + 1) hn (Nat.le_succ n)))

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- Scaling-equivalent positive functions define identical symbolic fast coding level sets. -/
theorem fastCodingLevelSet_eq_of_isScalingEquiv {ψ φ : ℕ → ℝ}
    (hψ : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n)
    (heq : IsScalingEquiv ψ φ) (α : ℝ≥0∞) :
    M.fastCodingLevelSet ψ α = M.fastCodingLevelSet φ α := by
  have hsub : ∀ {f g : ℕ → ℝ}, (∀ n, 1 ≤ n → 0 < f n) → (∀ n, 1 ≤ n → 0 < g n) →
      IsScalingEquiv f g → M.fastCodingLevelSet f α ⊆ M.fastCodingLevelSet g α := by
    intro f g hf _ hfg x ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    rcases eq_or_ne α ⊤ with rfl | hα_top
    · rw [EReal.coe_ennreal_top, tendsto_ereal_top_iff] at ht ⊢
      refine (ht.atTop_mul_pos zero_lt_one hfg).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hf_ne : f n ≠ 0 := (hf n hn).ne'
      field_simp [hf_ne]
    · rw [← ENNReal.ofReal_toReal hα_top,
        ereal_coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg] at ht ⊢
      have hmul : Tendsto (fun n : ℕ ↦ (M.logCodingSum x n / f n) * (f n / g n)) atTop
          (𝓝 α.toReal) := by simpa only [mul_one] using (EReal.tendsto_coe.mp ht).mul hfg
      refine EReal.tendsto_coe.mpr (hmul.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hf_ne : f n ≠ 0 := (hf n hn).ne'
      field_simp [hf_ne]
  exact Subset.antisymm (hsub hψ hφ heq) (hsub hφ hψ (isScalingEquiv_symm heq))

private lemma not_mem_three_disjoint_Icc {u₁ v₁ u₂ v₂ u₃ v₃ y : ℝ}
    (h1 : u₁ < v₁) (h2 : u₂ < v₂) (h3 : u₃ < v₃)
    (d12 : Disjoint (Ioo u₁ v₁) (Ioo u₂ v₂))
    (d13 : Disjoint (Ioo u₁ v₁) (Ioo u₃ v₃))
    (d23 : Disjoint (Ioo u₂ v₂) (Ioo u₃ v₃))
    (hy1 : y ∈ Icc u₁ v₁) (hy2 : y ∈ Icc u₂ v₂) (hy3 : y ∈ Icc u₃ v₃) : False := by
  have hL : ∀ {a b c d : ℝ}, Disjoint (Ioo a b) (Ioo c d) →
      a < y → y ≤ b → c < y → y ≤ d → False := fun {a b c d} h ha hb hc hd ↦ by
    have hlt : max a c < y := max_lt ha hc
    exact Set.disjoint_left.mp h
      (⟨lt_of_le_of_lt (le_max_left a c) (by linarith), by linarith⟩ : (max a c + y) / 2 ∈ Ioo a b)
      (⟨lt_of_le_of_lt (le_max_right a c) (by linarith), by linarith⟩ : (max a c + y) / 2 ∈ Ioo c d)
  have hR : ∀ {a b c d : ℝ}, Disjoint (Ioo a b) (Ioo c d) →
      a ≤ y → y < b → c ≤ y → y < d → False := fun {a b c d} h ha hb hc hd ↦ by
    have hlt : y < min b d := lt_min hb hd
    exact Set.disjoint_left.mp h
      (⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_left b d)⟩ : (y + min b d) / 2 ∈ Ioo a b)
      (⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_right b d)⟩ : (y + min b d) / 2 ∈ Ioo c d)
  rcases lt_or_eq_of_le hy1.1 with h1L | rfl
  · rcases lt_or_eq_of_le hy2.1 with h2L | rfl
    · exact hL d12 h1L hy1.2 h2L hy2.2
    · rcases lt_or_eq_of_le hy3.1 with h3L | rfl
      · exact hL d13 h1L hy1.2 h3L hy3.2
      · exact hR d23 le_rfl h2 le_rfl h3
  · rcases lt_or_eq_of_le hy2.1 with h2L | rfl
    · rcases lt_or_eq_of_le hy3.1 with h3L | rfl
      · exact hL d23 h2L hy2.2 h3L hy3.2
      · exact hR d13 le_rfl h1 le_rfl h3
    · exact hR d12 le_rfl h1 le_rfl h2

/-- Every coding box `E({s_k}, {t_k})` with `0 ≤ s_k` and `2 ≤ t_k` is nonempty. -/
theorem codingBox_nonempty {s t : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (ht : ∀ k : ℕ, 2 ≤ t k) :
    (M.codingBox s t).Nonempty := by
  classical
  let d : Bool → ℕ → ℕ+ := fun b k ↦
    if b then ⟨⌊s k⌋₊ + 2, Nat.succ_pos _⟩ else ⟨⌊s k⌋₊ + 1, Nat.succ_pos _⟩
  have hd_inj : ∀ k b₁ b₂, d b₁ k = d b₂ k → b₁ = b₂ := fun k b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact absurd (congrArg PNat.val h) (by simp)
  have hd_mem : ∀ b k, s k < ((d b k : ℕ) : ℝ) ∧ ((d b k : ℕ) : ℝ) ≤ s k + t k := fun b k ↦ by
    cases b <;> simp only [d, Bool.false_eq_true, ↓reduceIte, PNat.mk_coe, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] <;>
      exact ⟨by linarith [Nat.lt_floor_add_one (s k)], by linarith [Nat.floor_le (hs k), ht k]⟩
  let pref : (ℕ → Bool) → (n : ℕ) → Fin n → ℕ+ := fun ω n j ↦ d (ω j.1) j.1
  have hpref_sub : ∀ ω {m n : ℕ}, m ≤ n →
      closure (M.cylinder (pref ω n)) ⊆ closure (M.cylinder (pref ω m)) := fun ω {m n} hmn ↦
    closure_mono fun y hy ↦ (mem_cylinder_iff M).mpr fun j ↦
      (mem_cylinder_iff M).mp hy ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
  have hex : ∀ ω : ℕ → Bool, (⋂ n : ℕ, closure (M.cylinder (pref ω (n + 1)))).Nonempty := fun ω ↦
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (M.cylinder (pref ω (n + 1))))
      (fun n ↦ hpref_sub ω (Nat.le_succ (n + 1)))
      (fun n ↦ (M.cylinder_nonempty _).mono subset_closure)
      (by rw [M.closure_cylinder_eq_Icc (Nat.succ_pos 0)]; exact isCompact_Icc)
      (fun _ ↦ isClosed_closure)
  let x : (ℕ → Bool) → ℝ := fun ω ↦ (hex ω).choose
  have hx_mem : ∀ ω n, x ω ∈ closure (M.cylinder (pref ω (n + 1))) := fun ω n ↦
    mem_iInter.mp (hex ω).choose_spec n
  have hx_icc : ∀ ω n, x ω ∈ Icc (M.cylLeft (pref ω (n + 1))) (M.cylRight (pref ω (n + 1))) :=
    fun ω n ↦ by rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos n)]; exact hx_mem ω n
  have htriple : ∀ {y : ℝ} {α β γ : ℕ → Bool},
      x α = y → x β = y → x γ = y → α ≠ β → α ≠ γ → β ≠ γ → False := by
    intro y α β γ hα hβ hγ hαβ hαγ hβγ
    have hdiff : ∀ {u v : ℕ → Bool}, u ≠ v → ∃ k : ℕ, u k ≠ v k := fun huv ↦
      by_contra fun h ↦ huv (funext fun k ↦ not_ne_iff.mp fun hk ↦ h ⟨k, hk⟩)
    obtain ⟨k₁, hk₁⟩ := hdiff hαβ; obtain ⟨k₂, hk₂⟩ := hdiff hαγ; obtain ⟨k₃, hk₃⟩ := hdiff hβγ
    let N := max k₁ (max k₂ k₃)
    have hdisj : ∀ {u v : ℕ → Bool} {k : ℕ}, k ≤ N → u k ≠ v k →
        Disjoint (Ioo (M.cylLeft (pref u (N + 1))) (M.cylRight (pref u (N + 1))))
          (Ioo (M.cylLeft (pref v (N + 1))) (M.cylRight (pref v (N + 1)))) :=
      fun {u v k} hk huv ↦ by
        rw [← M.cylinder_eq_Ioo (Nat.succ_pos N), ← M.cylinder_eq_Ioo (Nat.succ_pos N)]
        exact M.pairwise_disjoint_cylinder (N + 1) fun h ↦
          huv (hd_inj k _ _ (congrFun h ⟨k, by omega⟩))
    exact not_mem_three_disjoint_Icc (M.cylLeft_lt_cylRight (Nat.succ_pos N) _)
      (M.cylLeft_lt_cylRight (Nat.succ_pos N) _) (M.cylLeft_lt_cylRight (Nat.succ_pos N) _)
      (hdisj (le_max_left _ _) hk₁) (hdisj ((le_max_left _ _).trans (le_max_right _ _)) hk₂)
      (hdisj ((le_max_right _ _).trans (le_max_right _ _)) hk₃)
      (hα ▸ hx_icc α N) (hβ ▸ hx_icc β N) (hγ ▸ hx_icc γ N)
  have hfiber_cnt : ∀ y : ℝ, (x ⁻¹' {y}).Countable := fun y ↦ by
    by_cases h0 : (x ⁻¹' {y}).Nonempty
    · obtain ⟨α, hα⟩ := h0
      by_cases h1 : (x ⁻¹' {y} \ {α}).Nonempty
      · obtain ⟨β, hβ, hβα⟩ := h1
        exact (Set.to_countable ({α, β} : Set (ℕ → Bool))).mono fun γ hγ ↦ by
          by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          exact htriple hα hβ hγ (Ne.symm hβα) (Ne.symm hnot.1) (Ne.symm hnot.2)
      · exact (Set.countable_singleton α).mono
          (Set.sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h1))
    · rw [not_nonempty_iff_eq_empty.mp h0]; exact countable_empty
  have hex_good : ∃ ω : ℕ → Bool, x ω ∉ M.boundarySet := by
    by_contra hall; push Not at hall
    have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp
      ((M.countable_boundarySet.biUnion fun y _ ↦ hfiber_cnt y).mono fun ω _ ↦
        mem_iUnion₂.mpr ⟨x ω, hall ω, rfl⟩)
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
    have hc := congrFun hn n; cases h : f n n <;> simp [h] at hc
  obtain ⟨ω, hω⟩ := hex_good
  have hstep : ∀ k : ℕ, (M.toFun^[k]) (x ω) ∈ M.interval (d (ω k) k) := fun k ↦
    (mem_cylinder_iff M).mp (by_contra fun hnot ↦
      hω (M.closure_cylinder_sdiff_cylinder_subset_boundarySet _ ⟨hx_mem ω k, hnot⟩))
      ⟨k, Nat.lt_succ_self k⟩
  exact ⟨x ω, (mem_repeller_iff M).mpr fun k ↦ (mem_openUnion_iff M).mpr ⟨_, hstep k⟩, fun k ↦ by
    rw [M.coding_eq_of_mem_interval (hstep k)]; exact hd_mem (ω k) k⟩

private noncomputable def monoBoxSeq (φ : ℕ → ℝ) (a : ℝ) : ℕ → ℝ :=
  fun k ↦ if k = 0 then Real.exp (1 + a * φ 1) else Real.exp (1 + a * (φ (k + 1) - φ k))

private lemma monoBoxSeq_ge_two {φ : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n) (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) (k : ℕ) :
    2 ≤ monoBoxSeq φ a k := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  dsimp only [monoBoxSeq]; split_ifs with hk
  · exact he2.trans (Real.exp_le_exp.mpr (by nlinarith [hpos 1 le_rfl]))
  · exact he2.trans (Real.exp_le_exp.mpr
      (by nlinarith [hmono k (k + 1) (Nat.one_le_iff_ne_zero.mpr hk) (Nat.le_succ k)]))

private lemma sum_log_monoBoxSeq {φ : ℕ → ℝ} {a : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, Real.log (monoBoxSeq φ a k) = (n : ℝ) + a * φ n := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp [monoBoxSeq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.succ_pos m)]
      simp only [monoBoxSeq, Nat.succ_ne_zero, ↓reduceIte, Real.log_exp]; push_cast; ring

private lemma codingBox_monoBoxSeq_subset {φ : ℕ → ℝ} (hφ : IsScalingFunction φ)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) :
    M.codingBox (monoBoxSeq φ α.toReal) (monoBoxSeq φ α.toReal) ⊆ M.fastCodingLevelSet φ α := by
  set a := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα0.ne' hα_top.ne
  intro x hx; refine ⟨hx.1, ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / φ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ.2).congr fun n ↦ by simp [Function.comp_apply, inv_div]
  have hreal : Tendsto (fun n : ℕ ↦ M.logCodingSum x n / φ n) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [add_zero] using hinv.const_add a)
      (by simpa only [mul_zero, add_zero] using (hinv.const_mul (1 + Real.log 2)).const_add a) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hφ_pos := hφ.1 n hn
      have hsum : (n : ℝ) + a * φ n ≤ M.logCodingSum x n :=
        (sum_log_monoBoxSeq (φ := φ) (a := a) hn).symm.trans_le (Finset.sum_le_sum fun k _ ↦
          (Real.log_lt_log (by linarith [monoBoxSeq_ge_two ha_pos hφ.1 hmono k]) (hx.2 k).1).le)
      rw [le_div_iff₀ hφ_pos, add_mul, div_mul_cancel₀ _ hφ_pos.ne']; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hφ_pos := hφ.1 n hn
      have hsum : M.logCodingSum x n ≤ (n : ℝ) + a * φ n + (n : ℝ) * Real.log 2 :=
        (Finset.sum_le_sum (g := fun k ↦ Real.log (monoBoxSeq φ a k) + Real.log 2) fun k _ ↦ by
          have hs_pos : 0 < monoBoxSeq φ a k := by linarith [monoBoxSeq_ge_two ha_pos hφ.1 hmono k]
          have h1 := Real.log_le_log (Nat.cast_pos.mpr (M.coding x k).pos)
            (by linarith [(hx.2 k).2] : ((M.coding x k : ℕ) : ℝ) ≤ 2 * monoBoxSeq φ a k)
          rw [Real.log_mul two_ne_zero hs_pos.ne', add_comm] at h1; exact h1).trans_eq (by
          rw [Finset.sum_add_distrib, sum_log_monoBoxSeq hn, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul])
      rw [div_le_iff₀ hφ_pos, add_mul, mul_assoc, div_mul_cancel₀ _ hφ_pos.ne']; linarith
  rw [← ENNReal.ofReal_toReal hα_top.ne, ereal_coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg]
  exact EReal.tendsto_coe.mpr hreal

/-- Lemma 3.2 (`MR_FMWZ.tex`): for `0 < α < ∞`, `E_ψ(α)` is nonempty if and
only if `ψ` is equivalent to a positive non-decreasing function on `n ≥ 1`. -/
theorem nonempty_fastCodingLevelSet_iff {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) :
    (M.fastCodingLevelSet ψ α).Nonempty ↔
      ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
        (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ := by
  set a := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα0.ne' hα_top.ne
  constructor
  · rintro ⟨x, hx, ht⟩
    rw [← ENNReal.ofReal_toReal hα_top.ne,
      ereal_coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg] at ht
    let φ : ℕ → ℝ := fun n ↦ M.logCodingSum x n / a + 1
    refine ⟨φ, fun n _ ↦ by linarith [div_nonneg (M.logCodingSum_nonneg x n) ha_pos.le],
      fun m n _ hmn ↦ by dsimp only [φ]; gcongr; exact M.logCodingSum_mono x hmn, ?_⟩
    apply isScalingEquiv_symm; rw [isScalingEquiv_def]
    have h1 := ((EReal.tendsto_coe.mp ht).div_const a).add (tendsto_one_div_of_div_nat hψ.1 hψ.2)
    rw [div_self ha_pos.ne', add_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [φ]; ring
  · rintro ⟨φ, hφ_pos, hφ_mono, heq⟩
    have hφ := isScalingFunction_of_isScalingEquiv hψ hφ_pos heq
    rw [M.fastCodingLevelSet_eq_of_isScalingEquiv hψ.1 hφ_pos heq α]
    exact (M.codingBox_nonempty (fun k ↦ by linarith [monoBoxSeq_ge_two ha_pos hφ_pos hφ_mono k])
      (monoBoxSeq_ge_two ha_pos hφ_pos hφ_mono)).mono
      (M.codingBox_monoBoxSeq_subset hφ hφ_mono hα0 hα_top)

/-- Lemma 3.2 for the fast Lyapunov level set `J_ψ(α)`. -/
theorem nonempty_fastLyapunovLevelSet_iff {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) :
    (M.fastLyapunovLevelSet ψ α).Nonempty ↔
      ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
        (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ := by
  rw [M.fastLyapunovLevelSet_eq_fastCodingLevelSet hψ α]
  exact M.nonempty_fastCodingLevelSet_iff hψ (ENNReal.div_pos hα0.ne' ENNReal.ofReal_ne_top)
    (ENNReal.div_lt_top hα_top.ne (ENNReal.ofReal_pos.mpr (zero_lt_one.trans M.hγ)).ne')

/-- Upper-bound reference set
`Γ_∞(β) = {x ∈ Λ : (1/n) ∑_{k<n} log a_{k+1}(x) → ∞ ∧ limsup (S_{n+1}/S_n) ≥ β}`
(`MR_FMWZ.tex`, Equation (35)). -/
def gammaInfty (β : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    Tendsto (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊤) ∧
    (β : EReal) ≤
      limsup (fun n : ℕ ↦ ((M.logCodingSum x (n + 1) / M.logCodingSum x n : ℝ) : EReal)) atTop}

/-- Definitional unfolding of `MarkovRenyiMap.gammaInfty`. -/
lemma gammaInfty_def (β : ℝ≥0∞) :
    M.gammaInfty β =
      {x ∈ M.repeller |
        Tendsto (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊤) ∧
        (β : EReal) ≤
          limsup (fun n : ℕ ↦ ((M.logCodingSum x (n + 1) / M.logCodingSum x n : ℝ) : EReal))
            atTop} := rfl

/-- Inclusion `E_ψ(α) ⊆ Γ_∞(β_ψ)` (`MR_FMWZ.tex`, Equation (36)). -/
theorem fastCodingLevelSet_subset_gammaInfty {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) :
    M.fastCodingLevelSet ψ α ⊆ M.gammaInfty (betaPsi ψ) := by
  set a := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα0.ne' hα_top.ne
  intro x ⟨hx, ht⟩
  rw [← ENNReal.ofReal_toReal hα_top.ne,
    ereal_coe_ennreal_ofReal_of_nonneg ENNReal.toReal_nonneg] at ht
  have ht_r := EReal.tendsto_coe.mp ht
  refine ⟨hx, tendsto_ereal_top_iff.mpr ((ht_r.pos_mul_atTop ha_pos hψ.2).congr' ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hψ_ne : ψ n ≠ 0 := (hψ.1 n hn).ne'
    field_simp [hψ_ne]
  · have hc_r : Tendsto (fun n : ℕ ↦
        (M.logCodingSum x (n + 1) / ψ (n + 1)) / (M.logCodingSum x n / ψ n)) atTop (𝓝 1) := by
      have hdiv := (ht_r.comp (tendsto_add_atTop_nat 1)).div ht_r ha_pos.ne'
      rw [div_self ha_pos.ne'] at hdiv; exact hdiv
    have hc_e : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        ((M.logCodingSum x (n + 1) / ψ (n + 1)) / (M.logCodingSum x n / ψ n))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hc_r
    have hratio : limsup (fun n : ℕ ↦
        ENNReal.ofReal (M.logCodingSum x (n + 1) / M.logCodingSum x n)) atTop = betaPsi ψ := by
      rw [betaPsi_def]; symm; rw [← limsup_mul_eq_of_tendsto_one hc_e]
      refine limsup_congr ?_
      filter_upwards [ht_r.eventually (Ioi_mem_nhds (half_lt_self ha_pos)),
        eventually_ge_atTop 1] with n hpos h1
      have hψn := hψ.1 n h1; have hψn1 := hψ.1 (n + 1) (by omega)
      have hSn : 0 < M.logCodingSum x n :=
        (div_pos_iff_of_pos_right hψn).mp ((half_pos ha_pos).trans hpos)
      rw [← ENNReal.ofReal_mul (div_nonneg (div_nonneg (M.logCodingSum_nonneg x _) hψn1.le)
        (div_pos hSn hψn).le)]
      congr 1; field_simp [hψn.ne', hψn1.ne', hSn.ne']
    have hcongr : limsup (fun n : ℕ ↦
        ((M.logCodingSum x (n + 1) / M.logCodingSum x n : ℝ) : EReal)) atTop =
        limsup (fun n : ℕ ↦
          ((ENNReal.ofReal (M.logCodingSum x (n + 1) / M.logCodingSum x n) : ℝ≥0∞) : EReal))
          atTop := limsup_congr (Eventually.of_forall fun _ ↦
      (ereal_coe_ennreal_ofReal_of_nonneg (div_nonneg (M.logCodingSum_nonneg x _)
        (M.logCodingSum_nonneg x _))).symm)
    rw [hcongr, ereal_limsup_coe_ennreal, hratio]

private lemma tsum_pnat_tail_rpow_le {γ T : ℝ} (hγ : 1 < γ) (hT : 1 ≤ T) :
    let k₀ : ℕ+ := ⟨⌊T⌋₊ + 1, Nat.succ_pos _⟩
    (∑' k : ℕ+, if k₀ ≤ k then ((k : ℕ) : ℝ) ^ (-γ) else 0) ≤
      (2 : ℝ) ^ (γ - 1) / ((γ - 1) * T ^ (γ - 1)) := by
  intro k₀
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  let F : ℝ → ℝ := fun t ↦ t ^ (1 - γ) / (γ - 1)
  have hF_step : ∀ k : ℕ, 2 ≤ k → ((k : ℕ) : ℝ) ^ (-γ) ≤ F ((k : ℝ) - 1) - F (k : ℝ) :=
    fun k hk ↦ by
    have ha_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hderiv : ∀ t ∈ Icc ((k : ℝ) - 1) (k : ℝ), HasDerivAt F (-t ^ (-γ)) t := fun t ht ↦ by
      have h1 := ((Real.hasStrictDerivAt_rpow_const_of_ne (lt_of_lt_of_le ha_pos ht.1).ne'
        (1 - γ)).hasDerivAt).div_const (γ - 1)
      convert h1 using 1; rw [show 1 - γ - 1 = -γ by ring]; field_simp [hγ1.ne']; ring
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F (by linarith : (k : ℝ) - 1 < (k : ℝ))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    rw [(hderiv c (Ioo_subset_Icc_self hc)).deriv, show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring,
      div_one] at hslope
    linarith [Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith : -γ ≤ 0)]
  have hfl_ge1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hsum_range : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (((k₀ : ℕ) + j : ℕ) : ℝ) ^ (-γ) ≤ F (⌊T⌋₊ : ℝ) := fun N ↦ by
    have htel : ∑ j ∈ Finset.range N, (((k₀ : ℕ) + j : ℕ) : ℝ) ^ (-γ) ≤
        F (⌊T⌋₊ : ℝ) - F (((⌊T⌋₊ + N : ℕ) : ℝ)) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc,
          show (k₀ : ℕ) + m = ⌊T⌋₊ + m + 1 by change ⌊T⌋₊ + 1 + m = _; omega]
        have hst := hF_step (⌊T⌋₊ + m + 1) (by omega)
        rw [show (((⌊T⌋₊ + m + 1 : ℕ) : ℝ) - 1) = ((⌊T⌋₊ + m : ℕ) : ℝ) by push_cast; ring] at hst
        linarith
    linarith [div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (⌊T⌋₊ + N)) (1 - γ)) hγ1.le]
  have hsumm : Summable fun k : ℕ+ ↦ if k₀ ≤ k then ((k : ℕ) : ℝ) ^ (-γ) else 0 :=
    (summable_pnat_rpow_inv hγ).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htsum_le : (∑' k : ℕ+, if k₀ ≤ k then ((k : ℕ) : ℝ) ^ (-γ) else 0) ≤ F (⌊T⌋₊ : ℝ) :=
    hsumm.tsum_le_of_sum_le fun s ↦ by
      let N := s.sup (fun k : ℕ+ ↦ (k : ℕ)) + 1
      let g : ℕ+ → ℕ := fun k ↦ (k : ℕ) - (k₀ : ℕ)
      have hsub : (s.filter (fun k ↦ k₀ ≤ k)).image g ⊆ Finset.range N := fun m hm ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hle := Finset.le_sup (f := fun k : ℕ+ ↦ (k : ℕ)) (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by dsimp only [g, N]; omega)
      have hginj : Set.InjOn g (s.filter (fun k ↦ k₀ ≤ k) : Set ℕ+) := fun a ha b hb hab ↦ by
        have ha' : (k₀ : ℕ) ≤ (a : ℕ) := (Finset.mem_filter.mp ha).2
        have hb' : (k₀ : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2
        dsimp only [g] at hab; exact PNat.eq (by omega)
      calc ∑ k ∈ s, (if k₀ ≤ k then ((k : ℕ) : ℝ) ^ (-γ) else 0)
        _ = ∑ j ∈ (s.filter (fun k ↦ k₀ ≤ k)).image g, (((k₀ : ℕ) + j : ℕ) : ℝ) ^ (-γ) := by
            rw [← Finset.sum_filter, Finset.sum_image hginj]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hle : (k₀ : ℕ) ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
            congr 2; dsimp only [g]; omega
        _ ≤ ∑ j ∈ Finset.range N, (((k₀ : ℕ) + j : ℕ) : ℝ) ^ (-γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ F (⌊T⌋₊ : ℝ) := hsum_range N
  have hfl_ge : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
    linarith [Nat.lt_floor_add_one T]
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  exact (htsum_le.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (half_pos hT_pos) hfl_ge (by linarith)) hγ1.le)).trans_eq (by
      rw [show 1 - γ = -(γ - 1) by ring, Real.rpow_neg (half_pos hT_pos).le,
        Real.div_rpow hT_pos.le zero_le_two, inv_div]
      field_simp [hγ1.ne', (Real.rpow_pos_of_pos hT_pos (γ - 1)).ne'])

/-- Lemma 3.3 (`MR_FMWZ.tex`): for every `1 ≤ β ≤ ∞`,
`dim_H Γ_∞(β) ≤ 1 / ((γ - 1) β + 1)`. -/
theorem dimH_gammaInfty_le {β : ℝ≥0∞} (hβ : 1 ≤ β) :
    dimH (M.gammaInfty β) ≤ spectrumVal M.γ β := by
  have hcase_fin : ∀ b : ℝ, 1 < b →
      dimH (M.gammaInfty (ENNReal.ofReal b)) ≤ spectrumVal M.γ (ENNReal.ofReal b) := by
    intro b hb
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    have hγ1 : 0 < M.γ - 1 := sub_pos.mpr M.hγ
    have hupper : ∀ ε : ℝ, 0 < ε → ε < b - 1 →
        dimH (M.gammaInfty (ENNReal.ofReal b)) ≤
          ENNReal.ofReal ((1 + 2 * ε) / ((M.γ - 1) * (b - ε) + 1)) := by
      intro ε hε hεb
      set E : ℝ := (M.γ - 1) * (b - ε) + 1
      have hE_pos : 0 < E := by dsimp only [E]; nlinarith
      set s : ℝ := (1 + 2 * ε) / E
      have hs_pos : 0 < s := div_pos (by linarith) hE_pos
      have hp : 1 < 1 + ε := by linarith
      set Jε : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(1 + ε))
      have hJε_pos : 0 < Jε := tsum_pnat_rpow_inv_pos hp
      set Aγ : ℝ := (2 : ℝ) ^ (M.γ - 1) * M.C / (M.γ - 1)
      have hAγ_pos : 0 < Aγ := by positivity
      set K₀ : ℝ := max ((2 * Jε * M.C ^ s) ^ ε⁻¹) ((2 * M.C) ^ E⁻¹)
      set K : ℝ := max 2 K₀ + 1
      have hK_ge2 : 2 ≤ K := by linarith [le_max_left 2 K₀]
      have hK_pos : 0 < K := by linarith
      have hKε : 2 * Jε * M.C ^ s ≤ K ^ ε := by
        simpa only [Real.rpow_inv_rpow (by positivity : 0 ≤ 2 * Jε * M.C ^ s) hε.ne'] using
          Real.rpow_le_rpow (by positivity) (show (2 * Jε * M.C ^ s) ^ ε⁻¹ ≤ K by
            linarith [(le_max_left _ ((2 * M.C) ^ E⁻¹)).trans (le_max_right 2 K₀)]) hε.le
      have hKE : 2 * M.C ≤ K ^ E := by
        simpa only [Real.rpow_inv_rpow (by positivity : 0 ≤ 2 * M.C) hE_pos.ne'] using
          Real.rpow_le_rpow (by positivity) (show (2 * M.C) ^ E⁻¹ ≤ K by
            linarith [(le_max_right ((2 * Jε * M.C ^ s) ^ ε⁻¹) _).trans (le_max_right 2 K₀)])
            hE_pos.le
      let ι : ℕ → Type := fun N ↦ Σ m : ℕ, Fin (N + m + 1) → ℕ+
      let P : ∀ {n : ℕ}, (Fin n → ℕ+) → ℝ := fun w ↦ ∏ j, ((w j : ℕ) : ℝ)
      let k₀ : ∀ {n : ℕ}, (Fin n → ℕ+) → ℕ+ := fun w ↦ ⟨⌊(P w) ^ (b - 1 - ε)⌋₊ + 1, Nat.succ_pos _⟩
      let t : ∀ N : ℕ, ι N → Set ℝ := fun N p ↦
        if K ^ (N + p.1 + 1) ≤ P p.2 then ⋃ (k : ℕ+) (_ : k₀ p.2 ≤ k), M.cylinder (Fin.snoc p.2 k)
        else ∅
      let r : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (Aγ * (1 / 2 : ℝ) ^ (N + 1))
      have hr_tend : Tendsto r atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ Aγ * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
              (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul Aγ
        simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      have hediam_w : ∀ {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+), K ^ n ≤ P w →
          Metric.ediam (⋃ (k : ℕ+) (_ : k₀ w ≤ k), M.cylinder (Fin.snoc w k)) ≤
            ENNReal.ofReal (Aγ * M.C ^ n / (P w) ^ E) := fun {n} hn w hPw ↦ by
        have hP_ge2 : 2 ≤ P w := hK_ge2.trans ((le_self_pow₀ (by linarith) (by omega)).trans hPw)
        have hP_pos : 0 < P w := by linarith
        have hsumm_tail : Summable fun k : ℕ+ ↦ if k₀ w ≤ k then ((k : ℕ) : ℝ) ^ (-M.γ) else 0 :=
          (summable_pnat_rpow_inv M.hγ).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by
              split_ifs
              · exact le_rfl
              · exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hterm : ∀ k : ℕ+,
            (if k₀ w ≤ k then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k))) else 0) ≤
              ENNReal.ofReal (M.C ^ (n + 1) / (P w) ^ M.γ) *
                ENNReal.ofReal (if k₀ w ≤ k then ((k : ℕ) : ℝ) ^ (-M.γ) else 0) := fun k ↦ by
          split_ifs with hk
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod_snoc :
                ∏ j : Fin (n + 1), (((Fin.snoc (α := fun _ ↦ ℕ+) w k j : ℕ+) : ℕ) : ℝ) =
                P w * ((k : ℕ) : ℝ) := by
              rw [Fin.prod_univ_castSucc]; simp [P, Fin.snoc_castSucc, Fin.snoc_last]
            exact (hprod_snoc ▸
              (M.cylinder_diam_bounds (Nat.succ_pos n) (Fin.snoc w k)).2).trans_eq
              (by
                rw [Real.mul_rpow hP_pos.le (Nat.cast_nonneg _),
                  Real.rpow_neg (Nat.cast_nonneg _), div_mul_eq_div_div, div_eq_mul_inv])
          · simp
        calc Metric.ediam (⋃ (k : ℕ+) (_ : k₀ w ≤ k), M.cylinder (Fin.snoc w k))
          _ ≤ ENNReal.ofReal (M.C ^ (n + 1) / (P w) ^ M.γ *
                (∑' k : ℕ+, if k₀ w ≤ k then ((k : ℕ) : ℝ) ^ (-M.γ) else 0)) := by
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsumm_tail,
                ← ENNReal.tsum_mul_left]
              exact (M.ediam_iUnion_cylinder_snoc_le w (k₀ w)).trans (tsum_le_tsum hterm)
          _ ≤ ENNReal.ofReal (Aγ * M.C ^ n / (P w) ^ E) := ENNReal.ofReal_le_ofReal (
              (mul_le_mul_of_nonneg_left (tsum_pnat_tail_rpow_le M.hγ
                (Real.one_le_rpow (by linarith) (by linarith))) (by positivity)).trans_eq (by
                  rw [← Real.rpow_mul hP_pos.le, pow_succ, show (P w) ^ E =
                    (P w) ^ M.γ * (P w) ^ ((b - 1 - ε) * (M.γ - 1)) by
                      rw [← Real.rpow_add hP_pos]; congr 1; dsimp only [E]; ring]
                  dsimp only [Aγ]
                  field_simp [hγ1.ne', (Real.rpow_pos_of_pos hP_pos M.γ).ne',
                    (Real.rpow_pos_of_pos hP_pos ((b - 1 - ε) * (M.γ - 1))).ne']))
      have hdiam_le : ∀ N : ℕ, ∀ p : ι N, Metric.ediam (t N p) ≤ r N := fun N ⟨m, w⟩ ↦ by
        dsimp only [t, r]; split_ifs with hcond
        · refine (hediam_w (Nat.succ_pos _) w hcond).trans (ENNReal.ofReal_le_ofReal ?_)
          have hCE : M.C / K ^ E ≤ 1 / 2 :=
            (div_le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _) zero_lt_two).mpr (by linarith)
          calc Aγ * M.C ^ (N + m + 1) / (P w) ^ E
            _ ≤ Aγ * (M.C / K ^ E) ^ (N + m + 1) :=
                (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (Real.rpow_le_rpow (by positivity) hcond hE_pos.le)).trans_eq (by
                    rw [mul_div_assoc, div_pow, ← Real.rpow_natCast K, ← Real.rpow_mul hK_pos.le,
                      mul_comm ((N + m + 1 : ℕ) : ℝ), Real.rpow_mul hK_pos.le, Real.rpow_natCast])
            _ ≤ Aγ * (1 / 2 : ℝ) ^ (N + 1) := mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (by positivity) hCE _).trans
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hAγ_pos.le
        · simp
      have hcov : ∀ N : ℕ, M.gammaInfty (ENNReal.ofReal b) ⊆ ⋃ p : ι N, t N p := fun N x hx ↦ by
        have hlogK_ev := (tendsto_ereal_top_iff.mp hx.2.1).eventually (Ioi_mem_atTop (Real.log K))
        have hlt_sup : ((b - ε : ℝ) : EReal) <
            limsup (fun n : ℕ ↦ ((M.logCodingSum x (n + 1) / M.logCodingSum x n : ℝ) : EReal))
              atTop := lt_of_lt_of_le (by
          rw [ereal_coe_ennreal_ofReal_of_nonneg (by linarith)]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)) hx.2.2
        obtain ⟨n, hrat, hlogK, hn_ge⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
          hlt_sup).and_eventually (hlogK_ev.and (eventually_ge_atTop (N + 1)))).exists
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_gt : (n : ℝ) * Real.log K < M.logCodingSum x n := by
          linarith [(lt_div_iff₀ hn_pos).mp hlogK]
        have hlog_pos : 0 < M.logCodingSum x n :=
          lt_trans (mul_pos hn_pos (Real.log_pos (by linarith))) hlog_gt
        have hKn_le : K ^ n ≤ (M.codingProd x n : ℝ) := by
          rw [← Real.exp_log (pow_pos hK_pos n),
            ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
          exact (Real.exp_lt_exp.mpr (by
            rw [Real.log_pow, ← M.logCodingSum_eq_log_codingProd]; exact hlog_gt)).le
        have ha_gt : ((M.codingProd x n : ℝ)) ^ (b - 1 - ε) < ((M.coding x n : ℕ) : ℝ) := by
          have h2 := (lt_div_iff₀ hlog_pos).mp (EReal.coe_lt_coe_iff.mp hrat)
          have hsucc : M.logCodingSum x (n + 1) =
              M.logCodingSum x n + Real.log ((M.coding x n : ℕ) : ℝ) :=
            Finset.sum_range_succ (fun k ↦ Real.log ((M.coding x k : ℕ) : ℝ)) n
          rw [← Real.exp_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (M.codingProd_pos x n)) _),
            ← Real.exp_log (Nat.cast_pos.mpr (M.coding x n).pos), Real.exp_lt_exp,
            Real.log_rpow (Nat.cast_pos.mpr (M.codingProd_pos x n)),
            ← M.logCodingSum_eq_log_codingProd]
          linarith
        set m := n - (N + 1)
        have hnm : N + m + 1 = n := by omega
        let w : Fin (N + m + 1) → ℕ+ := fun j ↦ M.coding x j.1
        have hw_prod : P w = (M.codingProd x n : ℝ) := by
          dsimp only [P, w]
          rw [Fin.prod_univ_eq_prod_range (fun j ↦ ((M.coding x j : ℕ) : ℝ)), hnm]
          exact (Nat.cast_prod (fun j ↦ (M.coding x j : ℕ)) (Finset.range n)).symm
        have hcond' : K ^ (N + m + 1) ≤ P w := by rw [hw_prod, hnm]; exact hKn_le
        refine mem_iUnion.mpr ⟨⟨m, w⟩, ?_⟩
        dsimp only [t]; simp only [hcond', ↓reduceIte]
        refine mem_iUnion₂.mpr ⟨M.coding x n, by
          change ⌊(P w) ^ (b - 1 - ε)⌋₊ + 1 ≤ (M.coding x n : ℕ)
          rw [hw_prod]; exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr ha_gt), ?_⟩
        rw [show Fin.snoc w (M.coding x n) = fun j : Fin (N + m + 2) ↦ M.coding x j.1 from
          funext fun j ↦ Fin.lastCases (by simp [hnm]) (fun i ↦ by simp [w]) j]
        exact M.mem_cylinder_coding hx.1 (N + m + 2)
      have hsum_le : ∀ N : ℕ, ∑' p : ι N, Metric.ediam (t N p) ^ s ≤
          ENNReal.ofReal (Aγ ^ s) * 2 := fun N ↦ by
        rw [tsum_sigma']
        have hterm_m : ∀ m : ℕ, ∑' w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s ≤
            ENNReal.ofReal (Aγ ^ s) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m ↦ by
          have hterm_w : ∀ w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s ≤
              ENNReal.ofReal (Aγ ^ s * (M.C ^ s / K ^ ε) ^ (N + m + 1)) *
                ENNReal.ofReal ((P w) ^ (-(1 + ε))) := fun w ↦ by
            dsimp only [t]; split_ifs with hcond
            · have hP_pos : 0 < P w := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos
              have hKε_le : (K ^ ε) ^ (N + m + 1) ≤ (P w) ^ ε := by
                rw [← Real.rpow_natCast (K ^ ε), ← Real.rpow_mul hK_pos.le, mul_comm ε,
                  Real.rpow_mul hK_pos.le, Real.rpow_natCast]
                exact Real.rpow_le_rpow (pow_pos hK_pos _).le hcond hε.le
              refine ((ENNReal.rpow_le_rpow (hediam_w (Nat.succ_pos _) w hcond) hs_pos.le).trans_eq
                (ENNReal.ofReal_rpow_of_pos (by positivity))).trans ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc (Aγ * M.C ^ (N + m + 1) / (P w) ^ E) ^ s
                _ = Aγ ^ s * (M.C ^ s) ^ (N + m + 1) / ((P w) ^ ε * (P w) ^ (1 + ε)) := by
                    rw [Real.div_rpow (by positivity) (by positivity),
                      Real.mul_rpow hAγ_pos.le (by positivity), ← Real.rpow_natCast M.C,
                      ← Real.rpow_mul hC_pos.le, mul_comm ((N + m + 1 : ℕ) : ℝ),
                      Real.rpow_mul hC_pos.le, Real.rpow_natCast, ← Real.rpow_mul hP_pos.le,
                      show E * s = ε + (1 + ε) by dsimp only [s]; field_simp [hE_pos.ne']; ring,
                      Real.rpow_add hP_pos]
                _ ≤ Aγ ^ s * (M.C ^ s / K ^ ε) ^ (N + m + 1) * (P w) ^ (-(1 + ε)) :=
                    (div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (mul_le_mul_of_nonneg_right hKε_le (by positivity))).trans_eq (by
                        rw [Real.rpow_neg hP_pos.le, div_pow, div_mul_eq_div_div,
                          div_eq_mul_inv]; ring)
            · simp [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs_pos]
          calc ∑' w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s
            _ ≤ ENNReal.ofReal (Aγ ^ s * (M.C ^ s / K ^ ε) ^ (N + m + 1)) *
                  (ENNReal.ofReal Jε) ^ (N + m + 1) := by
                simpa only [P, ENNReal.tsum_mul_left, tsum_fin_pnat_prod_rpow_ennreal_eq,
                  tsum_pnat_rpow_inv_ennreal hp] using tsum_le_tsum hterm_w
            _ = ENNReal.ofReal (Aγ ^ s) *
                  ENNReal.ofReal ((Jε * M.C ^ s / K ^ ε) ^ (N + m + 1)) := by
                rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ← ENNReal.ofReal_pow hJε_pos.le,
                  ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
                  show M.C ^ s / K ^ ε * Jε = Jε * M.C ^ s / K ^ ε by ring]
            _ ≤ ENNReal.ofReal (Aγ ^ s) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
                gcongr
                have hle : Jε * M.C ^ s / K ^ ε ≤ 1 / 2 :=
                  (div_le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _) zero_lt_two).mpr (by linarith)
                exact (pow_le_pow_left₀ (by positivity) hle _).trans
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        exact (tsum_le_tsum hterm_m).trans_eq (by
          rw [ENNReal.tsum_mul_left,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two,
            tsum_geometric_two]; norm_num)
      exact Dynamics.dimH_le_of_forall_ediam_le_tsum hs_pos.le hr_tend t
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) hdiam_le hcov hsum_le
    rw [spectrumVal_ofReal M.hγ (by linarith)]
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · exact le_top
    · have hy_pos := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hy)) hy_top
      have hy_gt : 1 / ((M.γ - 1) * b + 1) < y.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp (by rwa [ENNReal.ofReal_toReal hy_top])
      have hcont : ContinuousAt (fun ε : ℝ ↦ (1 + 2 * ε) / ((M.γ - 1) * (b - ε) + 1)) 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).div
          (((continuous_const.mul (continuous_const.sub continuous_id)).add
            continuous_const).continuousAt) (by nlinarith)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto
        (y.toReal - 1 / ((M.γ - 1) * b + 1)) (sub_pos.mpr hy_gt)
      set ε := min (δ / 2) ((b - 1) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hb))
      have h1 := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      rw [Real.dist_eq, show (1 + 2 * (0 : ℝ)) / ((M.γ - 1) * (b - 0) + 1) =
        1 / ((M.γ - 1) * b + 1) by ring] at h1
      exact (hupper ε hε_pos ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hb)))).trans
        ((ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp h1).2])).trans_eq
          (ENNReal.ofReal_toReal hy_top))
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt1
  · rw [spectrumVal_one M.hγ]
    exact (dimH_mono (s := M.gammaInfty 1) (t := M.lambdaInfty)
      fun _ hx ↦ ⟨hx.1, hx.2.1.limsup_eq⟩).trans_eq M.dimH_lambdaInfty
  · rcases eq_or_ne β ⊤ with rfl | hβ_top
    · rw [spectrumVal_top M.hγ]
      refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
      rcases eq_or_ne y ⊤ with rfl | hy_top
      · exact le_top
      · have hy_pos := ENNReal.toReal_pos hy.ne' hy_top
        have hγ1 : 0 < M.γ - 1 := sub_pos.mpr M.hγ
        set K : ℝ := max 2 (1 / ((M.γ - 1) * y.toReal) + 1)
        have hK_gt1 : 1 < K := by linarith [le_max_left 2 (1 / ((M.γ - 1) * y.toReal) + 1)]
        have h1 := (div_lt_iff₀ (mul_pos hγ1 hy_pos)).mp (by
          linarith [le_max_right 2 (1 / ((M.γ - 1) * y.toReal) + 1)] :
            1 / ((M.γ - 1) * y.toReal) < K)
        exact ((dimH_mono (s := M.gammaInfty ⊤) (t := M.gammaInfty (ENNReal.ofReal K))
            fun _ hx ↦ ⟨hx.1, hx.2.1, le_top.trans hx.2.2⟩).trans
          ((hcase_fin K hK_gt1).trans_eq (spectrumVal_ofReal M.hγ (by linarith)))).trans
          ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by nlinarith)).mpr (by nlinarith))).trans_eq
            (ENNReal.ofReal_toReal hy_top))
    · have hb : 1 < β.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hβ_top).mpr hβ_gt1
      simpa only [ENNReal.ofReal_toReal hβ_top] using hcase_fin β.toReal hb

/-- Theorem A(ii) (symbolic coding level set form): for `0 < α < ∞`, whenever `ψ` is equivalent to
a positive non-decreasing function on `n ≥ 1`, `dim_H E_ψ(α) = 1 / ((γ - 1) β_ψ + 1)`. -/
theorem dimH_fastCodingLevelSet_finite {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤)
    (hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ) :
    dimH (M.fastCodingLevelSet ψ α) = spectrumVal M.γ (betaPsi ψ) := by
  obtain ⟨φ, hφ_pos, hφ_mono, heq⟩ := hmono_ex
  have hφ := isScalingFunction_of_isScalingEquiv hψ hφ_pos heq
  have hβ_eq := betaPsi_eq_of_isScalingEquiv hψ.1 hφ_pos heq
  refine le_antisymm
    ((dimH_mono (M.fastCodingLevelSet_subset_gammaInfty hψ hα0 hα_top)).trans
      (M.dimH_gammaInfty_le (hβ_eq.symm ▸ one_le_betaPsi_of_mono hφ_pos hφ_mono))) ?_
  set a := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα0.ne' hα_top.ne
  set s := monoBoxSeq φ a
  have hs_ge2 : ∀ k : ℕ, 2 ≤ s k := monoBoxSeq_ge_two ha_pos hφ_pos hφ_mono
  have hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ))
      atTop atTop :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (hφ.2.const_mul_atTop ha_pos)).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sum_log_monoBoxSeq hn]; field_simp [hn_ne])
  have hratio : 0 < liminf (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) atTop := by
    rw [show (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) = fun _ ↦ (1 : EReal) from
      funext fun n ↦ by rw [div_self (by linarith [hs_ge2 n])]; rfl, liminf_const]
    exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  have hbox_sub : M.codingBox s s ⊆ M.fastCodingLevelSet ψ α := by
    rw [M.fastCodingLevelSet_eq_of_isScalingEquiv hψ.1 hφ_pos heq α]
    exact M.codingBox_monoBoxSeq_subset hφ hφ_mono hα0 hα_top
  refine le_trans ?_ (dimH_mono hbox_sub)
  rw [M.dimH_codingBox hs_ge2 hs_ge2 hgrow hratio, hβ_eq, spectrumVal_def, add_comm]
  have hinv_φ : Tendsto (fun n : ℕ ↦ (n : ℝ) / φ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ.2).congr fun n ↦ by simp [Function.comp_apply, inv_div]
  have h1_φ := tendsto_one_div_of_div_nat hφ_pos hφ.2
  have hlim := liminf_ofReal_div_eq_inv zero_lt_one (sub_pos.mpr M.hγ)
    (A := fun n ↦ ∑ k ∈ Finset.range n, Real.log (s k))
    (B := fun n ↦ M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (s n))
    (f := fun n ↦ φ (n + 1) / φ n) (d := fun n ↦ 1 + (n : ℝ) / (a * φ n))
    (e := fun n ↦ (M.γ * ((n : ℝ) + 1) - 1) / (a * φ n))
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (hφ_pos (n + 1) (by omega)).le (hφ_pos n hn).le)
    (by simpa only [zero_div, add_zero] using
          ((hinv_φ.div_const a).congr fun n ↦ by ring).const_add (1 : ℝ))
    (by simpa only [mul_zero, add_zero] using
          ((hinv_φ.const_mul (M.γ / a)).add (h1_φ.const_mul ((M.γ - 1) / a))).congr fun n ↦ by ring)
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (by nlinarith [M.hγ, Nat.cast_nonneg (α := ℝ) n])
          (mul_pos ha_pos (hφ_pos n hn)).le)
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        rw [sum_log_monoBoxSeq hn]; nlinarith [hφ_pos n hn])
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        rw [sum_log_monoBoxSeq (by omega : 1 ≤ n + 1)]
        have hne : n ≠ 0 := by omega
        simp only [s, monoBoxSeq, hne, ↓reduceIte, Real.log_exp]; push_cast
        have h1 : 0 < (M.γ - 1) * (a * φ (n + 1)) :=
          mul_pos (sub_pos.mpr M.hγ) (mul_pos ha_pos (hφ_pos (n + 1) (by omega)))
        have h2 : 0 < a * φ n := mul_pos ha_pos (hφ_pos n hn)
        nlinarith [M.hγ, Nat.cast_nonneg (α := ℝ) n])
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        rw [sum_log_monoBoxSeq hn, sum_log_monoBoxSeq (by omega : 1 ≤ n + 1)]
        have hne : n ≠ 0 := by omega
        simp only [s, monoBoxSeq, hne, ↓reduceIte, Real.log_exp]; push_cast
        field_simp [ha_pos.ne', (hφ_pos n hn).ne']; ring)
  rw [ENNReal.ofReal_one, ← betaPsi_def] at hlim; exact hlim.ge

/-- Theorem A(ii) (finite `α`): for `0 < α < ∞`, whenever `ψ` is equivalent to
a positive non-decreasing function on `n ≥ 1`, `F_ψ(α) = 1 / ((γ - 1) β_ψ + 1)`. -/
theorem fastLyapunovSpectrum_finite {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤)
    (hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ) :
    M.fastLyapunovSpectrum ψ α = spectrumVal M.γ (betaPsi ψ) := by
  change dimH (M.fastLyapunovLevelSet ψ α) = spectrumVal M.γ (betaPsi ψ)
  rw [M.fastLyapunovLevelSet_eq_fastCodingLevelSet hψ α]
  exact M.dimH_fastCodingLevelSet_finite hψ (ENNReal.div_pos hα0.ne' ENNReal.ofReal_ne_top)
    (ENNReal.div_lt_top hα_top.ne (ENNReal.ofReal_pos.mpr (zero_lt_one.trans M.hγ)).ne') hmono_ex

/-! ### Section 3.3: Corollaries 3.4 and 3.5 -/

/-- Corollary 3.4 (`MR_FMWZ.tex`): the set of points in `Λ` whose symbolic coding
digits diverge to infinity has Hausdorff dimension `1 / γ`. -/
theorem dimH_coding_tendsto_top :
    dimH {x ∈ M.repeller | Tendsto (fun n : ℕ ↦ (M.coding x n : ℕ)) atTop atTop} =
      ENNReal.ofReal (1 / M.γ) := by
  refine le_antisymm ?_ ?_
  · have hsub : {x ∈ M.repeller | Tendsto (fun n : ℕ ↦ (M.coding x n : ℕ)) atTop atTop} ⊆
        M.gammaInfty 1 := fun x ⟨hx, ht⟩ ↦ by
      have hces := tendsto_cesaro_atTop
        (fun k ↦ Real.log_nonneg (show (1 : ℝ) ≤ ((M.coding x k : ℕ) : ℝ) by
          exact_mod_cast (M.coding x k).pos))
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht))
      refine ⟨hx, tendsto_ereal_top_iff.mpr hces, le_limsup_of_frequently_le
        (((hces.eventually (Ioi_mem_atTop (0 : ℝ))).and (eventually_ge_atTop 1)).frequently.mono
          fun n ⟨hpos, hn1⟩ ↦ EReal.coe_le_coe_iff.mpr
            ((one_le_div ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn1)).mp hpos)).mpr
              (M.logCodingSum_mono x (Nat.le_succ n)))) (by isBoundedDefault)⟩
    exact (dimH_mono hsub).trans ((M.dimH_gammaInfty_le le_rfl).trans_eq (spectrumVal_one M.hγ))
  · exact M.dimH_codingBox_exp.symm.trans_le (dimH_mono fun x hx ↦ ⟨hx.1, by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      exact tendsto_atTop_mono (fun n ↦ (hx.2 n).1.le)
        (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))⟩)

end MarkovRenyiMap

/-- Partial-sum growth ratio
`ξ_φ = limsup_{n → ∞} φ(n) / (φ(0) + ⋯ + φ(n - 1))` (0-indexed version of Corollary 3.5). -/
noncomputable def xiPhi (φ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal (φ n / (∑ k ∈ Finset.range n, φ k))) atTop

/-- Definitional unfolding of `xiPhi`. -/
lemma xiPhi_def (φ : ℕ → ℝ) :
    xiPhi φ = limsup (fun n : ℕ ↦ ENNReal.ofReal (φ n / (∑ k ∈ Finset.range n, φ k))) atTop := rfl

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- Corollary 3.5 (`MR_FMWZ.tex`): for every positive function `φ : ℕ → ℝ` with
`φ(n) → ∞`, the set `{x ∈ Λ : log a_{n+1}(x) / φ(n) → 1}` has Hausdorff dimension
`(γ + (γ - 1) ξ_φ)⁻¹`. -/
theorem dimH_log_coding_div_eq_one {φ : ℕ → ℝ} (hφ_pos : ∀ n : ℕ, 0 < φ n)
    (hφ_top : Tendsto φ atTop atTop) :
    dimH {x ∈ M.repeller |
        Tendsto (fun n : ℕ ↦ Real.log ((M.coding x n : ℕ) : ℝ) / φ n) atTop (𝓝 1)} =
      (ENNReal.ofReal M.γ + ENNReal.ofReal (M.γ - 1) * xiPhi φ)⁻¹ := by
  set ψ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, φ k
  have hψ_pos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n := fun n hn ↦
    lt_of_lt_of_le (hφ_pos 0)
      (Finset.single_le_sum (fun k _ ↦ (hφ_pos k).le) (Finset.mem_range.mpr hn))
  have hψ_ces : Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ)) atTop atTop :=
    tendsto_cesaro_atTop (fun k ↦ (hφ_pos k).le) hφ_top
  have hβ_eq : betaPsi ψ = 1 + xiPhi φ := by
    rw [betaPsi_def, xiPhi_def, ← limsup_const_add_ennreal 1]
    refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (div_nonneg (hφ_pos n).le (hψ_pos n hn).le)]
    congr 1; dsimp only [ψ]; rw [Finset.sum_range_succ, add_div, div_self (hψ_pos n hn).ne']
  have hspec_eq : spectrumVal M.γ (betaPsi ψ) =
      (ENNReal.ofReal M.γ + ENNReal.ofReal (M.γ - 1) * xiPhi φ)⁻¹ := by
    rw [spectrumVal_def, hβ_eq, mul_add, mul_one, add_right_comm, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (sub_pos.mpr M.hγ).le zero_le_one, sub_add_cancel]
  refine le_antisymm ?_ ?_
  · have hsub : {x ∈ M.repeller |
        Tendsto (fun n : ℕ ↦ Real.log ((M.coding x n : ℕ) : ℝ) / φ n) atTop (𝓝 1)} ⊆
        M.fastCodingLevelSet ψ 1 := fun x ⟨hx, ht⟩ ↦ ⟨hx, by
      change Tendsto _ _ (𝓝 ((1 : ℝ) : EReal))
      exact EReal.tendsto_coe.mpr (tendsto_weighted_sum_div_one hφ_pos hφ_top ht)⟩
    have hdim := M.dimH_fastCodingLevelSet_finite ⟨hψ_pos, hψ_ces⟩ zero_lt_one ENNReal.one_lt_top
      ⟨ψ, hψ_pos, fun m n _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun k _ _ ↦ (hφ_pos k).le, isScalingEquiv_refl hψ_pos⟩
    exact (dimH_mono hsub).trans_eq (hdim.trans hspec_eq)
  · set s : ℕ → ℝ := fun n ↦ 2 * Real.exp (φ n)
    have hs_ge2 : ∀ k : ℕ, 2 ≤ s k := fun k ↦ by
      dsimp only [s]; nlinarith [Real.one_le_exp (hφ_pos k).le]
    have hlog_s : ∀ k : ℕ, Real.log (s k) = Real.log 2 + φ k := fun k ↦ by
      dsimp only [s]; rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    have hsum_log : ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.log (s k) = (n : ℝ) * Real.log 2 + ψ n :=
      fun n ↦ by
        simp_rw [hlog_s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl
    have hbox_sub : M.codingBox s s ⊆ {x ∈ M.repeller |
        Tendsto (fun n : ℕ ↦ Real.log ((M.coding x n : ℕ) : ℝ) / φ n) atTop (𝓝 1)} := fun x hx ↦ by
      refine ⟨hx.1, ?_⟩
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / φ n) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hφ_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [mul_zero, add_zero] using (hinv.const_mul (Real.log 2)).const_add 1)
        (by simpa only [mul_zero, add_zero] using (hinv.const_mul (Real.log 4)).const_add 1)
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      · have h1 := Real.log_lt_log (by positivity : 0 < 2 * Real.exp (φ n)) (hx.2 n).1
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
        rw [le_div_iff₀ (hφ_pos n), add_mul, one_mul, mul_assoc,
          one_div_mul_cancel (hφ_pos n).ne', mul_one]; linarith
      · have h1 := Real.log_le_log (Nat.cast_pos.mpr (M.coding x n).pos)
          (by dsimp only [s] at hx; linarith [(hx.2 n).2] :
            ((M.coding x n : ℕ) : ℝ) ≤ 4 * Real.exp (φ n))
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
        rw [div_le_iff₀ (hφ_pos n), add_mul, one_mul, mul_assoc,
          one_div_mul_cancel (hφ_pos n).ne', mul_one]; linarith
    have hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ))
        atTop atTop := (tendsto_const_nhds.add_atTop hψ_ces).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsum_log n]; field_simp [hn_ne])
    have hratio : 0 < liminf (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) atTop := by
      rw [show (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) = fun _ ↦ (1 : EReal) from
        funext fun n ↦ by rw [div_self (by linarith [hs_ge2 n])]; rfl, liminf_const]
      exact EReal.coe_lt_coe_iff.mpr zero_lt_one
    refine le_trans ?_ (dimH_mono hbox_sub)
    rw [M.dimH_codingBox hs_ge2 hs_ge2 hgrow hratio]
    have hinv_ψ : Tendsto (fun n : ℕ ↦ (n : ℝ) / ψ n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hψ_ces).congr fun n ↦ by simp [Function.comp_apply, inv_div]
    have h1_ψ := tendsto_one_div_of_div_nat hψ_pos hψ_ces
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlim := liminf_ofReal_div_eq_inv (zero_lt_one.trans M.hγ) (sub_pos.mpr M.hγ)
      (A := fun n ↦ ∑ k ∈ Finset.range n, Real.log (s k))
      (B := fun n ↦ M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (s n))
      (f := fun n ↦ φ n / ψ n) (d := fun n ↦ 1 + Real.log 2 * ((n : ℝ) / ψ n))
      (e := fun n ↦ (M.γ * ((n : ℝ) + 1) - 1) * Real.log 2 / ψ n)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact div_nonneg (hφ_pos n).le (hψ_pos n hn).le)
      (by simpa only [mul_zero, add_zero] using (hinv_ψ.const_mul (Real.log 2)).const_add 1)
      (by simpa only [mul_zero, add_zero] using
            ((hinv_ψ.const_mul (M.γ * Real.log 2)).add
              (h1_ψ.const_mul ((M.γ - 1) * Real.log 2))).congr fun n ↦ by ring)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact div_nonneg (mul_nonneg (by nlinarith [M.hγ, Nat.cast_nonneg (α := ℝ) n]) hlog2)
            (hψ_pos n hn).le)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hsum_log n]; nlinarith [hψ_pos n hn, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlog2])
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hsum_log (n + 1), hlog_s n, show ψ (n + 1) = ψ n + φ n from Finset.sum_range_succ φ n]
          push_cast
          nlinarith [M.hγ, hψ_pos n hn, hφ_pos n, hlog2,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlog2])
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hsum_log n, hsum_log (n + 1), hlog_s n,
            show ψ (n + 1) = ψ n + φ n from Finset.sum_range_succ φ n]
          push_cast; field_simp [(hψ_pos n hn).ne']; ring)
    rw [← xiPhi_def] at hlim; exact hlim.ge

end MarkovRenyiMap

end Papers.arxiv_2506_16291
