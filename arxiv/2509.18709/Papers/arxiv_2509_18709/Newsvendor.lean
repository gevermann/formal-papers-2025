module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2509.18709/README.md. -/
public import Papers.arxiv_2509_18709.GeneralPL
public import Papers.arxiv_2509_18709.AppVerify
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
/-!
# Uncensored Nonstationary Newsvendor: Adaptive Empirical Quantiles and Regret Bounds
Main declarations: `saaNewsvendorOracle`, `nsaaNewsvendorDecision`, `thm_uncensored_nvp_ub_general`,
`thm_uncensored_nvp_ub_pl`, and `not_thm_uncensored_nvp_ub_pl_tv_sqrt_log`. Source correspondence:
`\label{alg:saa-uncensored-nvp}`, `\label{thm:uncensored-nvp-ub-general}`,
`\label{thm:uncensored-nvp-ub-pl}`, and `\label{lem:verify1}` of `arXiv:2509.18709v1`.
Source discrepancies: `main.tex:611` writes `\ln^{1/2}(2 T^2 / \delta)` in
`\label{thm:uncensored-nvp-ub-pl}` (2); refuted in `not_thm_uncensored_nvp_ub_pl_tv_sqrt_log` and
repaired in `thm_uncensored_nvp_ub_pl_tv`. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2509_18709
/-! ### 1. Measurable Exact Empirical Quantile Minimizer & Adaptive Policy -/
section EmpiricalQuantileOracle
/-- Index bound `⌊b * n / (h + b)⌋₊ + 1 ≤ #[s, t]` for `0 < h`, `0 < b`, `s ≤ t`. -/
theorem quantile_succ_le_card_Icc {h b : ℝ} (hh : 0 < h) (hb : 0 < b) {s t : ℕ} (hst : s ≤ t) :
    ⌊b * ((t - s + 1 : ℕ) : ℝ) / (h + b)⌋₊ + 1 ≤ (Finset.Icc s t).card := by
  have hn : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  rw [Nat.card_Icc, show t + 1 - s = t - s + 1 by omega]; exact Nat.succ_le_of_lt
    ((Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ (by linarith)).mpr (by nlinarith)))
/-- Borel-measurable empirical quantile minimizer (`\label{alg:saa-uncensored-nvp}`). -/
def saaNewsvendorOracle (h b xBar : ℝ) (D : ℕ → ℝ) (s t : ℕ) : ℝ :=
  if hst : s ≤ t then if hb : b ≤ 0 then 0 else if hh : h ≤ 0 then xBar else
    ((Finset.Icc s t).powersetCard (⌊b * ((t - s + 1 : ℕ) : ℝ) / (h + b)⌋₊ + 1)).inf'
      (Finset.powersetCard_nonempty.mpr (quantile_succ_le_card_Icc (not_le.mp hh) (not_le.mp hb)
        hst)) fun A ↦ if hA : A.Nonempty then A.sup' hA D else 0 else 0
private lemma saaOrdStat {h b : ℝ} (xBar : ℝ) (hh : 0 < h) (hb : 0 < b) (D : ℕ → ℝ) {s t : ℕ}
    (hst : s ≤ t) : let xHat := saaNewsvendorOracle h b xBar D s t
    let j := ⌊b * ((t - s + 1 : ℕ) : ℝ) / (h + b)⌋₊
    (∃ k ∈ Finset.Icc s t, xHat = D k) ∧ ((Finset.Icc s t).filter (D · < xHat)).card < j + 1 ∧
      j + 1 ≤ ((Finset.Icc s t).filter (D · ≤ xHat)).card := by
  intro xHat j; let I := Finset.Icc s t; let m := j + 1
  have hne := Finset.powersetCard_nonempty.mpr (quantile_succ_le_card_Icc hh hb hst)
  let f : Finset ℕ → ℝ := fun B ↦ if hB : B.Nonempty then B.sup' hB D else 0
  have hx_def : xHat = (I.powersetCard m).inf' hne f := by
    simp [xHat, saaNewsvendorOracle, hst, not_le.mpr hb, not_le.mpr hh, I, m, j, f]
  obtain ⟨A, hAm, hxA⟩ := (I.powersetCard m).exists_mem_eq_inf' hne f
  obtain ⟨hAI, hAc⟩ := Finset.mem_powersetCard.mp hAm
  have hAne : A.Nonempty := Finset.card_pos.mp (hAc ▸ Nat.succ_pos j)
  have hxA' : xHat = A.sup' hAne D := hx_def.trans (by simpa [f, hAne] using hxA)
  obtain ⟨k₀, hk₀A, hseq⟩ := A.exists_mem_eq_sup' hAne D
  refine ⟨⟨k₀, hAI hk₀A, hxA'.trans hseq⟩, ?_, ?_⟩
  · by_contra! hge; obtain ⟨B, hBm⟩ := Finset.powersetCard_nonempty.mpr hge
    obtain ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hBm
    have hBne : B.Nonempty := Finset.card_pos.mp (hBc ▸ Nat.succ_pos j)
    have hle : xHat ≤ B.sup' hBne D := hx_def ▸ by
      simpa only [f, hBne, ↓reduceDIte] using Finset.inf'_le f
        (Finset.mem_powersetCard.mpr ⟨hBs.trans (Finset.filter_subset _ I), hBc⟩)
    exact not_lt_of_ge hle ((Finset.sup'_lt_iff hBne).mpr fun k hk ↦
      (Finset.mem_filter.mp (hBs hk)).2)
  · dsimp only [I, m] at hAI hAc; rw [← hAc]
    exact Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨hAI hk,
      hxA'.symm ▸ Finset.le_sup' D hk⟩
/-- `ω ↦ saaNewsvendorOracle h b xBar (fun k ↦ D k ω) s t` is `Measurable`. -/
theorem measurable_saaNewsvendorOracle {Ω : Type*} [MeasurableSpace Ω] (h b xBar : ℝ)
    {D : ℕ → Ω → ℝ} {s t : ℕ} (hD : ∀ k ∈ Finset.Icc s t, Measurable (D k)) :
    Measurable (fun ω ↦ saaNewsvendorOracle h b xBar (fun k ↦ D k ω) s t) := by
  unfold saaNewsvendorOracle; by_cases hst : s ≤ t; swap; · simp [hst, measurable_const]
  by_cases hb : b ≤ 0; · simp [hst, hb, measurable_const]
  by_cases hh : h ≤ 0; · simp [hst, hb, hh, measurable_const]
  simp only [hst, hb, hh, ↓reduceDIte]
  let P := (Finset.Icc s t).powersetCard (⌊b * ((t - s + 1 : ℕ) : ℝ) / (h + b)⌋₊ + 1)
  have hne :=
    Finset.powersetCard_nonempty.mpr (quantile_succ_le_card_Icc (not_le.mp hh) (not_le.mp hb) hst)
  let g : Finset ℕ → Ω → ℝ := fun A ω ↦ if hA : A.Nonempty then A.sup' hA (fun k ↦ D k ω) else 0
  rw [show (fun ω ↦ P.inf' hne fun A ↦ if hA : A.Nonempty then A.sup' hA (fun k ↦ D k ω) else 0) =
    P.inf' hne g by ext ω; simp [g]]
  refine Finset.inf'_induction hne g (fun _ hf₁ _ hf₂ ↦ hf₁.inf hf₂) fun A hAm ↦ ?_
  obtain ⟨hAI, hAc⟩ := Finset.mem_powersetCard.mp hAm
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  exact (show g A = A.sup' hAne D by ext ω; simp [g,
    hAne]) ▸ Finset.measurable_sup' hAne fun k hk ↦ hD k (hAI hk)
/-- Feasibility of `saaNewsvendorOracle` in `[0, xBar]` when sample demands lie in `[0, xBar]`. -/
theorem saaNewsvendorOracle_mem_Icc {h b xBar : ℝ} (hxBar : 0 ≤ xBar) {D : ℕ → ℝ} {s t : ℕ}
    (hst : s ≤ t) (hD : ∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 xBar) :
    saaNewsvendorOracle h b xBar D s t ∈ Icc 0 xBar := by
  by_cases hb : b ≤ 0; · simp [saaNewsvendorOracle, hst, hb, hxBar]
  by_cases hh : h ≤ 0; · simp [saaNewsvendorOracle, hst, hb, hh, hxBar]
  exact (saaOrdStat xBar (not_le.mp hh) (not_le.mp hb) D hst).1.elim fun k ⟨hk, he⟩ ↦ he ▸ hD k hk
private lemma empCdf_card (D : ℕ → ℝ) (s t : ℕ) (y : ℝ) : empCdfInterval D s t y =
    ((t - s + 1 : ℕ) : ℝ)⁻¹ * (((Finset.Icc s t).filter (D · ≤ y)).card : ℝ) := by
  rw [empCdfInterval_def, ← Finset.sum_filter]; simp
private lemma floor_bds {h b : ℝ} (hhb : 0 < h + b) (hb : 0 < b) (n : ℕ) :
    b * (n : ℝ) < ((⌊b * (n : ℝ) / (h + b)⌋₊ : ℝ) + 1) * (h + b) ∧
      (⌊b * (n : ℝ) / (h + b)⌋₊ : ℝ) * (h + b) ≤ b * (n : ℝ) :=
  ⟨(div_lt_iff₀ hhb).mp (Nat.lt_floor_add_one _), (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ b * (n : ℝ) / (h +
      b))) hhb.le).trans_eq (div_mul_cancel₀ _ hhb.ne')⟩
/-- Exact empirical optimality of `saaNewsvendorOracle` (`0 ≤ h`, `0 ≤ b`). -/
theorem empObjInterval_saaNewsvendorOracle_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    {D : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t) (hD : ∀ k ∈ Finset.Icc s t, D k ∈ Icc 0 xBar) (x : ℝ) :
    empObjInterval (newsvendorLoss h b) D s t (saaNewsvendorOracle h b xBar D s t) ≤
      empObjInterval (newsvendorLoss h b) D s t x := by
  by_cases hb0 : b ≤ 0
  · rw [show saaNewsvendorOracle h b xBar D s t = 0 by simp [saaNewsvendorOracle, hst, hb0],
      le_antisymm hb0 hb, empObjInterval_def, empObjInterval_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
    rw [newsvendorLoss_def, max_eq_right (sub_nonpos.mpr (hD k hk).1), mul_zero, zero_mul, add_zero]
    exact newsvendorLoss_nonneg hh le_rfl x (D k)
  by_cases hh0 : h ≤ 0
  · rw [show saaNewsvendorOracle h b xBar D s t = xBar by simp [saaNewsvendorOracle, hst, hb0, hh0],
      le_antisymm hh0 hh, empObjInterval_def, empObjInterval_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
    rw [newsvendorLoss_def, zero_mul, max_eq_right (sub_nonpos.mpr (hD k hk).2), mul_zero, add_zero]
    exact newsvendorLoss_nonneg le_rfl hb x (D k)
  have hhb_pos : 0 < h + b := by linarith
  let I := Finset.Icc s t; let n : ℕ := t - s + 1; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let j : ℕ := ⌊b * (n : ℝ) / (h + b)⌋₊; set xHat := saaNewsvendorOracle h b xBar D s t
  obtain ⟨_, hlt_j, hge_j⟩ := saaOrdStat xBar (not_le.mp hh0) (not_le.mp hb0) D hst
  let μ := empMeasureInterval D s t; have _ := isProbabilityMeasure_empMeasureInterval D hst
  have hsupp : μ (Icc 0 xBar)ᶜ = 0 := by
    simp only [μ, empMeasureInterval_def, smul_apply, smul_eq_mul, sum_apply]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hD k hk], mul_zero]
  have hdiff := newsvendorCost_sub_eq_integral_grad (h := h) (b := b) hsupp x xHat
  simp only [newsvendorCost_def, ← empObjInterval_eq_integral_empMeasureInterval, μ] at hdiff
  obtain ⟨_, _⟩ := floor_bds hhb_pos (not_le.mp hb0) n; let cnt : ℝ → ℝ := fun u ↦
    ((I.filter (D · ≤ u)).card : ℝ)
  have hg_eq : ∀ u, newsvendorGrad h b μ u = (cnt u * (h + b) - b * (n : ℝ)) / (n : ℝ) := fun u ↦ by
    rw [newsvendorGrad_def, cdf_empMeasureInterval D hst, empCdf_card]; dsimp only [cnt, I, n];
    field_simp [hn_pos.ne']
  suffices 0 ≤ ∫ u in xHat..x, newsvendorGrad h b μ u by linarith
  rcases le_total xHat x with hle | hge
  · refine intervalIntegral.integral_nonneg hle fun u hu ↦ (hg_eq u).symm ▸ div_nonneg ?_ hn_pos.le
    have hc : (j : ℝ) + 1 ≤ cnt u := by dsimp only [cnt, I, j]; exact_mod_cast (hge_j.trans
      (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
        (Finset.mem_filter.mp hk).2.trans hu.1⟩))
    nlinarith [mul_le_mul_of_nonneg_right hc hhb_pos.le]
  · rw [intervalIntegral.integral_symm, neg_nonneg, intervalIntegral.integral_of_le hge,
    integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun u hu ↦
      (hg_eq u).symm ▸ div_nonpos_of_nonpos_of_nonneg ?_ hn_pos.le
    have hc : cnt u ≤ (j : ℝ) := Nat.cast_le.mpr ((Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hk).1,
        (Finset.mem_filter.mp hk).2.trans_lt hu.2⟩).trans (Nat.lt_succ_iff.mp hlt_j))
    nlinarith [mul_le_mul_of_nonneg_right hc hhb_pos.le]
/-- `saaNewsvendorOracle` satisfies `IsOptOracle` on `[0, xBar]` (`\label{lem:verify1}` (2)). -/
theorem isOptOracle_saaNewsvendorOracle {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
  :
    IsOptOracle (Icc 0 xBar) (Icc 0 xBar) (newsvendorLoss h b) (fun D s t _ ↦
      saaNewsvendorOracle h b xBar D s t) :=
  fun _ _ _ _ hst hD hε ↦ ⟨saaNewsvendorOracle_mem_Icc hxBar hst hD, fun x _ ↦
    (sub_nonpos.mpr (empObjInterval_saaNewsvendorOracle_le hh hb hst hD x)).trans hε.le⟩
/-- Empirical subgradient bound `≤ (h + b) / n` on `(0, xBar)` (`\label{lem:verify1}` (5)). -/
theorem empGradInterval_saaNewsvendorOracle_abs_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    {D : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t) (hD_mem : ∀ k ∈ Finset.Icc s t, D k ∈ Ioo 0 xBar)
    (hD_inj : Set.InjOn D (Set.Icc s t)) :
    |empGradInterval (newsvendorSubgrad h b) D s t (saaNewsvendorOracle h b xBar D s t)| ≤
      (h + b) / ((t - s + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((t - s + 1 : ℕ) : ℝ) := by positivity
  by_cases hb0 : b ≤ 0
  · rw [show saaNewsvendorOracle h b xBar D s t = 0 by simp [saaNewsvendorOracle, hst, hb0],
      empGradInterval_newsvendorSubgrad h b D hst 0, empCdf_card,
      Finset.filter_false_of_mem fun k hk ↦ not_le.mpr (hD_mem k hk).1, le_antisymm hb0 hb]
    simp only [add_zero, Finset.card_empty, CharP.cast_eq_zero, mul_zero, sub_self, abs_zero];
    positivity
  by_cases hh0 : h ≤ 0
  · have hcdf1 : empCdfInterval D s t xBar = 1 := by
      rw [empCdf_card, Finset.filter_true_of_mem fun k hk ↦ (hD_mem k hk).2.le, Nat.card_Icc,
        show t + 1 - s = t - s + 1 by omega, inv_mul_cancel₀ hn_pos.ne']
    rw [show saaNewsvendorOracle h b xBar D s t = xBar by simp [saaNewsvendorOracle, hst, hb0, hh0],
      empGradInterval_newsvendorSubgrad h b D hst xBar, hcdf1, le_antisymm hh0 hh]
    simp only [zero_add, mul_one, sub_self, abs_zero]; positivity
  have hhb_pos : 0 < h + b := by linarith
  let I := Finset.Icc s t; let n : ℕ := t - s + 1; let j : ℕ := ⌊b * (n : ℝ) / (h + b)⌋₊
  set xHat := saaNewsvendorOracle h b xBar D s t
  obtain ⟨⟨k₀, hk₀I, hxk₀⟩, hlt_j, hge_j⟩ := saaOrdStat xBar (not_le.mp hh0) (not_le.mp hb0) D hst
  have hcard : (I.filter (D · ≤ xHat)).card = j + 1 := by
    have hle := (Finset.card_le_card (s := I.filter (D · ≤ xHat))
      (t := insert k₀ (I.filter (D · < xHat))) fun k hk ↦
        (eq_or_lt_of_le (Finset.mem_filter.mp hk).2).elim
        (fun heq ↦
          Finset.mem_insert.mpr (Or.inl (hD_inj (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1)
          (Finset.mem_Icc.mp hk₀I) (heq.trans hxk₀))))
        fun hlt ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
          hlt⟩)).trans
      (Finset.card_insert_le _ _)
    dsimp only [I, n, j, xHat] at hlt_j hge_j hle ⊢; omega
  rw [empGradInterval_newsvendorSubgrad h b D hst xHat, empCdf_card,
    show (Finset.Icc s t).filter (D · ≤ xHat) = I.filter (D · ≤ xHat) from rfl, hcard]
  obtain ⟨_, _⟩ := floor_bds hhb_pos (not_le.mp hb0) n
  rw [show (h + b) * ((n : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)) - b = (((j + 1 : ℕ) : ℝ) * (h + b) - b *
    (n : ℝ)) / (n : ℝ) by
      dsimp only [n]; field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos,
        div_le_div_iff_of_pos_right hn_pos,
    Nat.cast_add, Nat.cast_one]
  exact abs_le.mpr ⟨by dsimp only [j, n] at *; linarith, by dsimp only [j, n] at *; linarith⟩
/-- Adaptive-restart empirical quantile order quantity `x_t` (`\label{alg:saa-uncensored-nvp}`). -/
def nsaaNewsvendorDecision (T : ℕ) (δ h b xBar x₀ : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℝ :=
  nsaaDecision T δ (fun D' s u _ ↦ saaNewsvendorOracle h b xBar D' s u) x₀ (fun _ ↦ 1) D t
/-- Unfolding equation for `nsaaNewsvendorDecision`. -/
theorem nsaaNewsvendorDecision_def (T : ℕ) (δ h b xBar x₀ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    nsaaNewsvendorDecision T δ h b xBar x₀ D t =
      nsaaDecision T δ (fun D' s u _ ↦ saaNewsvendorOracle h b xBar D' s u) x₀ (fun _ ↦ 1) D t :=
        rfl
/-- `nsaaNewsvendorDecision` equals `nsaaDecision` with `saaNewsvendorOracle` for any `eps`. -/
theorem nsaaNewsvendorDecision_eq_nsaaDecision (T : ℕ) (δ h b xBar x₀ : ℝ) (eps D : ℕ → ℝ) (t : ℕ) :
    nsaaNewsvendorDecision T δ h b xBar x₀ D t =
      nsaaDecision T δ (fun D' s u _ ↦ saaNewsvendorOracle h b xBar D' s u) x₀ eps D t := rfl
/-- Feasibility of `nsaaNewsvendorDecision` in `[0, xBar]`. -/
theorem nsaaNewsvendorDecision_mem_Icc {T : ℕ} {δ h b xBar x₀ : ℝ} (hxBar : 0 ≤ xBar)
    (hx₀ : x₀ ∈ Icc 0 xBar) {D : ℕ → ℝ} (hD : ∀ k < T, D k ∈ Icc 0 xBar) {t : ℕ} (ht : t < T) :
    nsaaNewsvendorDecision T δ h b xBar x₀ D t ∈ Icc 0 xBar := by
  rw [nsaaNewsvendorDecision_def]; rcases eq_or_lt_of_le (nsaaEpochStart_le T δ D t) with heq | hlt
  · rwa [nsaaDecision_eq_of_eq T δ _ x₀ _ D heq.symm]
  · rw [nsaaDecision_eq_of_lt T δ _ x₀ _ D hlt]; exact saaNewsvendorOracle_mem_Icc hxBar (by omega)
      fun k hk ↦ hD k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))
/-- Measurability of `ω ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t` for `t < T`. -/
theorem measurable_nsaaNewsvendorDecision {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (δ h b xBar x₀ : ℝ) {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) {t : ℕ} (ht : t < T) :
    Measurable (fun ω ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) :=
  measurable_nsaaDecision δ x₀ hD (fun _ _ ↦ zero_lt_one) (fun _ _ _ hu _ _ ↦
    measurable_saaNewsvendorOracle h b xBar fun k hk ↦
      hD k ((Finset.mem_Icc.mp hk).2.trans_lt hu)) ht
end EmpiricalQuantileOracle
/-! ### 2. Almost-Sure Interior Support & Pairwise Distinctness under Continuous CDFs -/
section ContinuousCdfSupport
private lemma prob_of_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} {G : ℕ → Measure ℝ} {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hmap : ∀ t < T, μ.map (D t) = G t) : ∀ t < T, IsProbabilityMeasure (G t) := fun t ht ↦
  (hmap t ht) ▸ (Measure.isProbabilityMeasure_map_iff (hD t ht).aemeasurable).mpr inferInstance
/-- Any probability measure `ν` on `ℝ` with continuous CDF assigns measure `0` to `{y}`. -/
theorem measure_singleton_eq_zero_of_continuous_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (y : ℝ) : ν {y} = 0 := by
  obtain ⟨u, _, hu_lt, hu_lim⟩ := exists_seq_strictMono_tendsto y
  have hle : ∀ n, ν.real {y} ≤ cdf ν y - cdf ν (u n) := fun n ↦ by
    have hun : cdf ν y = cdf ν (u n) + ν.real (Ioc (u n) y) := by
      rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic (hu_lt n).le,
        measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    linarith [measureReal_mono (μ := ν) (s₁ := {y}) (s₂ := Ioc (u n) y)
      (fun z hz ↦ (mem_singleton_iff.mp hz).symm ▸ ⟨hu_lt n, le_rfl⟩) (measure_ne_top ν _)]
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (ge_of_tendsto (by simpa [sub_self] using
    (tendsto_const_nhds.sub ((hcont.tendsto y).comp hu_lim) :
      Tendsto (fun n ↦ cdf ν y - (cdf ν ∘ u) n) atTop (𝓝 (cdf ν y - cdf ν y))))
    (Eventually.of_forall hle)) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top ν {y})
/-- Independent continuous-CDF demands on `[0, xBar]` a.s. lie in `(0, xBar)` and are distinct. -/
theorem measure_compl_mem_Ioo_and_pairwise_ne_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ} {xBar : ℝ} {G : ℕ → Measure ℝ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    μ {ω | (∀ t < T, D t ω ∈ Ioo 0 xBar) ∧ Set.Pairwise (Iio T) (fun i j ↦ D i ω ≠ D j ω)}ᶜ = 0 :=
      by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos; · simp
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (hD 0 hTpos).aemeasurable).mp ((hmap 0 hTpos).symm ▸ (hG 0 hTpos).1)
  have hioo : ∀ t : Fin T, μ {ω | D t.1 ω ∉ Ioo 0 xBar} = 0 := fun t ↦ by
    obtain ⟨_, hsupp, hcont⟩ := hG t.1 t.2; change μ (D t.1 ⁻¹' (Ioo 0 xBar)ᶜ) = 0
    rw [← Measure.map_apply (hD t.1 t.2) measurableSet_Ioo.compl, hmap t.1 t.2]
    exact measure_mono_null (fun y hy ↦ if hyc : y ∈ Icc (0 : ℝ) xBar then Or.inr
      ((not_and_or.mp hy).elim (fun h ↦ Or.inl (le_antisymm (not_lt.mp h) hyc.1))
        fun h ↦ Or.inr (le_antisymm hyc.2 (not_lt.mp h))) else Or.inl hyc)
      (measure_union_null hsupp (measure_union_null (measure_singleton_eq_zero_of_continuous_cdf
        hcont 0)
        (measure_singleton_eq_zero_of_continuous_cdf hcont xBar)))
  have hdiag : ∀ p : Fin T × Fin T, p.1 ≠ p.2 → μ {ω | D p.1.1 ω = D p.2.1 ω} = 0 := fun p hp ↦ by
    obtain ⟨_, _, _⟩ := hG p.1.1 p.1.2; obtain ⟨_, _, hcont₂⟩ := hG p.2.1 p.2.2
    have hpm := (indepFun_iff_map_prod_eq_prod_map_map (hD p.1.1 p.1.2).aemeasurable
      (hD p.2.1 p.2.2).aemeasurable).mp (hindep.indepFun hp)
    rw [hmap p.1.1 p.1.2, hmap p.2.1 p.2.2] at hpm; let diag : Set (ℝ × ℝ) := {q | q.1 = q.2}
    have hdm : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
    change μ ((fun ω ↦ (D p.1.1 ω, D p.2.1 ω)) ⁻¹' diag) = 0; rw [← Measure.map_apply
      ((hD p.1.1 p.1.2).prodMk (hD p.2.1 p.2.2)) hdm, hpm, Measure.prod_apply hdm]
    simp [fun x : ℝ ↦ (show Prod.mk x ⁻¹' diag = {x} by ext y; simp [diag, eq_comm]) ▸
      measure_singleton_eq_zero_of_continuous_cdf hcont₂ x]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null (measure_iUnion_null hioo)
    (measure_iUnion_null fun p ↦ measure_iUnion_null fun hp ↦ hdiag p hp))
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Set.Pairwise, mem_Iio] at hω
  rcases hω with h1 | h2
  · push Not at h1; obtain ⟨t, ht, htm⟩ := h1; exact Or.inl (mem_iUnion.mpr ⟨⟨t, ht⟩, htm⟩)
  · push Not at h2; obtain ⟨i, hi, j, hj, hij, heq⟩ := h2; exact Or.inr
      (mem_iUnion.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩), mem_iUnion.mpr ⟨fun h ↦ hij (congrArg Fin.val h), heq⟩⟩)
end ContinuousCdfSupport
private lemma nvReg_step_le {T : ℕ} (δ : ℝ) {h b xBar x₀ : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) {G : ℕ → Measure ℝ} {xStar d : ℕ → ℝ} (hx₀ : x₀ ∈ Icc 0 xBar)
    (hd : ∀ k < T, d k ∈ Icc 0 xBar) {t : ℕ} (ht : t < T) [IsProbabilityMeasure (G t)]
    (hsupp : G t (Icc 0 xBar)ᶜ = 0) : newsvendorCost h b (G t)
      (nsaaNewsvendorDecision T δ h b xBar x₀ d t) - newsvendorCost h b (G t) (xStar t) ≤ (h +
        b) * xBar :=
  (sub_le_self _ (integral_nonneg (μ := G t) fun y ↦ newsvendorLoss_nonneg hh hb (xStar t) y)).trans
    ((integral_mono_ae (integrable_newsvendorLoss hsupp _) (integrable_const ((h + b) * xBar))
      ((ae_iff.mpr hsupp).mono fun _ hy ↦ newsvendorLoss_le_of_mem_Icc hh hb
        (nsaaNewsvendorDecision_mem_Icc hxBar hx₀ hd ht) hy)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
/-! ### 3. General Uncensored Newsvendor Regret Upper Bounds (`thm:uncensored-nvp-ub-general`) -/
section RegretGeneral
variable {T : ℕ} {δ h b xBar x₀ : ℝ} {G : ℕ → Measure ℝ} {xStar : ℕ → ℝ}
private lemma cont_nvCost (hh : 0 ≤ h) (hb : 0 ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 xBar)ᶜ = 0) : Continuous (newsvendorCost h b μ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨h + b, add_nonneg hh hb⟩) fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, newsvendorCost_def, newsvendorCost_def,
      ← integral_sub (integrable_newsvendorLoss hsupp x₁) (integrable_newsvendorLoss hsupp x₂)]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((integrable_newsvendorLoss hsupp x₁).sub (integrable_newsvendorLoss hsupp x₂)).norm
      (integrable_const ((h + b) * |x₁ - x₂|)) (Eventually.of_forall fun d ↦
        (Real.norm_eq_abs _).trans_le (abs_newsvendorLoss_sub_le hh hb x₁ x₂ d))).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]; rfl))).continuous
private lemma expReg_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : 2 ≤ T) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar) (hsupp : ∀ t < T,
      G t (Icc 0 xBar)ᶜ = 0)
    (hx₀ : x₀ ∈ Icc 0 xBar) (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ}
    (hD : ∀ t < T, Measurable (D t)) (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) {R : ℝ} (hR : 0 ≤ R) (hbd : ∀ᵐ ω ∂μ, ∀ {δ₀ : ℝ}, 0 < δ₀ →
      δ₀ < 1 → 2 * (T : ℝ) ^ 2 / δ₀ = 2 * (T : ℝ) ^ 3 → (∀ t < T, IsProbabilityMeasure (G t)) →
      (∀ t < T, D t ω ∈ Icc 0 xBar) → ω ∈ goodEvent T δ₀ G D → dynamicRegret
        (fun t x ↦
          newsvendorCost h b (G t) x) (nsaaNewsvendorDecision T δ₀ h b xBar x₀ (D · ω)) xStar T ≤
            R) :
    ∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (nsaaNewsvendorDecision T (1 / (T : ℝ)) h b xBar x₀ (D · ω)) xStar T ∂μ ≤ R + (h + b) *
          xBar := by
  let δ₀ : ℝ := 1 / (T : ℝ); let B := (h + b) * xBar; have hT1 : 1 ≤ T := Nat.le_of_succ_le hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1; have hδ0 : 0 < δ₀ := one_div_pos.mpr hTpos
  have hδ1 : δ₀ < 1 := (div_lt_one hTpos).mpr (by exact_mod_cast hT)
  have h2T3 : 2 * (T : ℝ) ^ 2 / δ₀ = 2 * (T : ℝ) ^ 3 := by dsimp [δ₀]; field_simp [hTpos.ne']
  have hG := prob_of_map hD hmap; let reg : Ω → ℝ := fun ω ↦ dynamicRegret
    (fun t x ↦ newsvendorCost h b (G t) x) (nsaaNewsvendorDecision T δ₀ h b xBar x₀ (D · ω)) xStar T
  have hint : Integrable reg μ := integrable_dynamicRegret_nsaaDecision (δ := δ₀)
    (isBoundedProblem_linLoss hh hb hxBar hG hsupp) (isOptOracle_saaNewsvendorOracle hh hb hxBar)
    measurableSet_Icc hsupp hx₀ hxStar (fun _ _ ↦ zero_lt_one) hD hmap
    (fun t ht ↦ by have := hG t ht; exact (cont_nvCost hh hb (hsupp t ht)).measurable)
    (fun _ _ _ hu _ _ ↦ measurable_saaNewsvendorOracle h b xBar fun k hk ↦
      hD k ((Finset.mem_Icc.mp hk).2.trans_lt hu))
  have hs_ae : ∀ᵐ ω ∂μ, ∀ t < T, D t ω ∈ Icc 0 xBar := ae_iff.mpr (by
    change μ {ω | ∀ t < T, D t ω ∈ Icc 0 xBar}ᶜ = 0
    rw [show {ω | ∀ t < T, D t ω ∈ Icc 0 xBar}ᶜ = ⋃ t : Fin T, D t.1 ⁻¹' (Icc 0 xBar)ᶜ
      by ext ω; simp [Fin.exists_iff], measure_iUnion_null_iff]; exact fun t ↦ by
        rw [← Measure.map_apply (hD t.1 t.2) measurableSet_Icc.compl, hmap _ t.2, hsupp _ t.2])
  let E := goodEvent T δ₀ G D; have hEm : MeasurableSet E := measurableSet_goodEvent hG hD
  have hm_good : ∫ ω in E, reg ω ∂μ ≤ R := ((integral_mono_ae hint.integrableOn
    (integrable_const R).integrableOn ((ae_restrict_iff' hEm).mpr ((hbd.and hs_ae).mono
      fun _ ⟨f, hd⟩ hg ↦ f hδ0 hδ1 h2T3 hG hd hg))).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])).trans (mul_le_of_le_one_left hR measureReal_le_one)
  have hm_bad : ∫ ω in Eᶜ, reg ω ∂μ ≤ B := ((integral_mono_ae (μ := μ.restrict Eᶜ)
    hint.integrableOn (integrable_const (B * (T : ℝ))).integrableOn (ae_restrict_of_ae (s := Eᶜ)
      (hs_ae.mono fun ω hω ↦ (Finset.sum_le_sum (g := fun _ ↦ B) fun t ht ↦ by
        have htT := Finset.mem_range.mp ht; have _ := hG t htT
        exact nvReg_step_le δ₀ hh hb hxBar hx₀ hω htT (hsupp t htT)).trans_eq (by
          simp [mul_comm])))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans ((mul_le_mul_of_nonneg_right
        ((probReal_compl_eq_one_sub hEm).trans_le (sub_le_comm.mp (goodEvent_measureReal_ge hT1 hδ0
          hδ1 hD hindep hmap)))
        (by dsimp [B]; positivity)).trans_eq (by dsimp [δ₀]; field_simp [hTpos.ne']))
  linarith [integral_add_compl hEm hint]
private lemma gen_ub_of_goodEvent (hT : 1 ≤ T) (hxBar : 0 ≤ xBar) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {d : ℕ → ℝ} (hd : ∀ t < T, d t ∈ Icc 0 xBar)
    {R : ℝ} (hR : xBar = 0 → 0 ≤ R) (hpos : 0 < xBar → ∀ eps : ℕ → ℝ, (∀ t < T, 0 < eps t) →
      dynamicRegret (fun t x ↦ ∫ y, linLoss h b x y ∂(G t))
        (nsaaDecision T δ (fun D' s u _ ↦ saaNewsvendorOracle h b xBar D' s u) x₀ eps d) xStar T ≤
        R + ∑ t ∈ Finset.range T, eps t) :
    dynamicRegret (fun t x ↦
      newsvendorCost h b (G t) x) (nsaaNewsvendorDecision T δ h b xBar x₀ d) xStar T ≤ R := by
  rcases eq_or_lt_of_le hxBar with rfl | hxBar_pos
  · exact (Finset.sum_eq_zero fun t ht ↦ by
      have htT := Finset.mem_range.mp ht
      have hm := nsaaNewsvendorDecision_mem_Icc (T := T) (δ := δ) (h := h) (b :=
        b) le_rfl hx₀ hd htT
      rw [le_antisymm hm.2 hm.1, le_antisymm (hxStar t htT).2 (hxStar t htT).1,
        sub_self]).trans_le (hR rfl)
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_; have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hbd := hpos hxBar_pos (fun _ ↦ η / (T : ℝ)) fun _ _ ↦ div_pos hη hTpos
    rw [show ∑ _t ∈ Finset.range T, (η / (T : ℝ)) = η by simp [mul_div_cancel₀ _ hTpos.ne']] at hbd
    exact hbd
/-- Pathwise switch-number dynamic regret bound (`\label{thm:uncensored-nvp-ub-general}` (1)). -/
theorem thm_uncensored_nvp_ub_general_switch_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (hsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0)
    (hx₀ : x₀ ∈ Icc 0 xBar) (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) (hDsupp : ∀ t < T, D t ω ∈ Icc 0 xBar) :
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
      40 * (h + b) * xBar * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 2 / δ)) +
        2 * (h + b) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) :=
  gen_ub_of_goodEvent hT hxBar hx₀ hxStar hDsupp (fun h0 ↦ by simp [h0]) fun hxBar_pos _ heps ↦
    (thm_general_ub_switch_of_goodEvent hT hδ0 hδ1 (isBoundedProblem_linLoss hh hb hxBar hG hsupp)
      (isOptOracle_saaNewsvendorOracle hh hb hxBar) (hasCdfLipObj_linLoss hh hb hxBar_pos)
      measurableSet_Icc hsupp hx₀ hxStar heps hgood hDsupp).trans_eq (by ring)
/-- Pathwise total-variation dynamic regret bound (`\label{thm:uncensored-nvp-ub-general}` (2)). -/
theorem thm_uncensored_nvp_ub_general_tv_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (hsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0)
    (hx₀ : x₀ ∈ Icc 0 xBar) (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) (hDsupp : ∀ t < T, D t ω ∈ Icc 0 xBar) :
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
      4 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        96 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) :=
  gen_ub_of_goodEvent hT hxBar hx₀ hxStar hDsupp (fun h0 ↦ by simp [h0]) fun hxBar_pos _ heps ↦
    (thm_general_ub_tv_of_goodEvent hT hδ0 hδ1 (isBoundedProblem_linLoss hh hb hxBar hG hsupp)
      (isOptOracle_saaNewsvendorOracle hh hb hxBar) (hasCdfLipObj_linLoss hh hb hxBar_pos)
      measurableSet_Icc hsupp hx₀ hxStar heps hgood hDsupp).trans_eq (by ring)
/-- High-probability general dynamic regret bounds (`\label{thm:uncensored-nvp-ub-general}`). -/
theorem thm_uncensored_nvp_ub_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) (hsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        40 * (h + b) * xBar * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * (T : ℝ) ^ 2 / δ)) +
          2 * (h + b) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        4 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) +
          96 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
            (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))} :=
  have hG := prob_of_map hD hmap
  (goodEvent_inter_support_measureReal_ge hT hδ0 hδ1 measurableSet_Icc hD hindep hmap hsupp).trans
    (measureReal_mono fun _ ⟨hg, hd⟩ ↦
      ⟨thm_uncensored_nvp_ub_general_switch_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG hsupp hx₀ hxStar
        hg hd,
       thm_uncensored_nvp_ub_general_tv_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG hsupp hx₀ hxStar hg
         hd⟩)
/-- Expected dynamic regret corollary at `δ = 1 / T` (`\label{thm:uncensored-nvp-ub-general}`). -/
theorem expected_regret_uncensored_nvp_ub_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 2 ≤ T) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (hsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T (1 / (T : ℝ)) h b xBar x₀ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      40 * (h + b) * xBar * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 3)) +
        2 * (h + b) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) + (h + b) * xBar) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T (1 / (T : ℝ)) h b xBar x₀ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      4 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        96 * (h + b) * xBar * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 3)) + (h + b) * xBar) := by
  have hT1 := Nat.le_of_succ_le hT; have hV_nn := tvVariation_nonneg G 0 (T - 1)
  exact ⟨expReg_ae hT hh hb hxBar hsupp hx₀ hxStar hD hindep hmap (by positivity)
      (Eventually.of_forall fun _ _ hδ0 hδ1 h2T3 hG hd hg ↦ h2T3 ▸
        thm_uncensored_nvp_ub_general_switch_of_goodEvent hT1 hδ0 hδ1 hh hb hxBar hG hsupp hx₀
          hxStar hg hd),
    expReg_ae hT hh hb hxBar hsupp hx₀ hxStar hD hindep hmap (by positivity)
      (Eventually.of_forall fun _ _ hδ0 hδ1 h2T3 hG hd hg ↦ h2T3 ▸
        thm_uncensored_nvp_ub_general_tv_of_goodEvent hT1 hδ0 hδ1 hh hb hxBar hG hsupp hx₀
          hxStar hg hd)⟩
end RegretGeneral
/-! ### 4. Improved Regret Bounds under Global Minimal Separation (`thm:uncensored-nvp-ub-pl`) -/
section RegretPL
variable {T : ℕ} {δ α h b xBar x₀ : ℝ} {G : ℕ → Measure ℝ} {xStar : ℕ → ℝ}
private lemma one_le_sqrt_log (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  have hT2 : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT; rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (Real.log_exp 1 ▸ (Real.log_lt_log (Real.exp_pos 1) (lt_trans (b := 3)
    (Real.exp_one_lt_d9.trans (by norm_num)) ((lt_div_iff₀ hδ0).mpr (by nlinarith)))).le)
private lemma nvp_pl_step (hh : 0 ≤ h) (hb : 0 ≤ b) (hhb : 0 < h + b)
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    (hx₀ : x₀ ∈ Icc 0 xBar) (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {d : ℕ → ℝ}
    (hioo : ∀ t < T, d t ∈ Ioo 0 xBar) (hpw : Set.Pairwise (Iio T) (fun i j ↦ d i ≠ d j))
    {s t : ℕ} (ht : t < T) (hl : nsaaEpochStart T δ d t < t) {ksBd avgBd v_ub : ℝ}
    (hks : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) s t ≤ ksBd)
    (havg : ∀ y : ℝ, |avgCdfInterval G s t y - cdf (G t) y| ≤ avgBd)
    (hv_ub : ksBd + ksSupInterval d G s t + avgBd ≤ v_ub) :
    newsvendorCost h b (G t) (nsaaNewsvendorDecision T δ h b xBar x₀ d t) -
        newsvendorCost h b (G t) (xStar t) ≤
      (h + b) * α⁻¹ * (((t - nsaaEpochStart T δ d t : ℕ) : ℝ))⁻¹ ^ 2 + (h + b) * α⁻¹ * v_ub ^ 2 :=
        by
  let l := nsaaEpochStart T δ d t; let x := nsaaNewsvendorDecision T δ h b xBar x₀ d t
  let u := (((t - l : ℕ) : ℝ))⁻¹; have hα := (hsep t ht).1; have _ := hG t ht
  have horacle : |empGradInterval (newsvendorSubgrad h b) d l (t - 1) x| ≤ (h + b) * u := by
    have ho := (show x = saaNewsvendorOracle h b xBar d l (t - 1) by
        dsimp only [x]; rw [nsaaNewsvendorDecision_def, nsaaDecision_eq_of_lt T δ _ x₀ _ d hl]) ▸
      empGradInterval_saaNewsvendorOracle_abs_le hh hb (by omega : l ≤ t - 1)
        (fun k hk ↦ hioo k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))) fun i hi j hj hij ↦
          by_contra fun hne ↦ hpw (mem_Iio.mpr (lt_of_le_of_lt hi.2 (by omega)))
            (mem_Iio.mpr (lt_of_le_of_lt hj.2 (by omega))) hne hij
    rwa [show t - 1 - l + 1 = t - l by omega, div_eq_mul_inv] at ho
  have hg_abs : |newsvendorGrad h b (G t) x| ≤ (h + b) * (u + v_ub) := by
    let eg := empGradInterval (newsvendorSubgrad h b) d l (t - 1) x
    have htri := abs_add_le eg (newsvendorGrad h b (G t) x - eg)
    rw [add_sub_cancel, show newsvendorGrad h b (G t) x - eg =
        (h + b) * (cdf (G t) x - empCdfInterval d l (t - 1) x) by dsimp [eg]; rw
          [newsvendorGrad_def, empGradInterval_newsvendorSubgrad h b d (by omega) x]; ring,
      abs_mul, abs_of_pos hhb] at htri
    have hcdf : |cdf (G t) x - empCdfInterval d l (t - 1) x| ≤ v_ub := by
      rw [abs_sub_comm];
      linarith [abs_sub_le (empCdfInterval d l (t - 1) x) (empCdfInterval d s t x) (cdf (G t) x),
        abs_sub_le (empCdfInterval d s t x) (avgCdfInterval G s t x) (cdf (G t) x),
        (abs_empCdf_sub_le_empKsDiff d l (t - 1) s t x).trans hks,
          abs_empCdf_sub_avgCdf_le_ksSupInterval d G s t x, havg x]
    linarith [mul_le_mul_of_nonneg_left hcdf hhb.le]
  have hmul := (mul_le_mul_of_nonneg_left (sq_abs (newsvendorGrad h b (G t) x) ▸
    ((pow_le_pow_left₀ (abs_nonneg _) hg_abs 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - v_ub)]) (sq_nonneg _)) :
      (newsvendorGrad h b (G t) x) ^ 2 ≤ (h + b) ^ 2 * (2 * u ^ 2 + 2 * v_ub ^ 2))
    (by positivity : 0 ≤ (2 * α * (h + b))⁻¹)).trans_eq (by field_simp [hα.ne', hhb.ne'] :
      (2 * α * (h + b))⁻¹ * ((h + b) ^ 2 * (2 * u ^ 2 + 2 * v_ub ^ 2)) = (h + b) * α⁻¹ * u ^ 2 +
        (h + b) * α⁻¹ * v_ub ^ 2)
  have hx_mem := nsaaNewsvendorDecision_mem_Icc (T := T) (δ := δ) (h := h) (b := b)
    (hsep t ht).2.1.le hx₀ (fun k hk ↦ Ioo_subset_Icc_self (hioo k hk)) ht
  dsimp only [x] at hmul; linarith [(hsep t ht).pl_inequality hh hb hx_mem (hxStar t ht)]
private lemma pl_reg_avg (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    (hx₀ : x₀ ∈ Icc 0 xBar) (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {d : ℕ → ℝ}
    (hgood : ∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 *
      (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (hioo : ∀ t < T, d t ∈ Ioo 0 xBar) (hpw : Set.Pairwise (Iio T) (fun i j ↦ d i ≠ d j))
    (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : 2 ≤ T → ∀ (k : Fin Q.numParts) {a b' : ℕ},
      Q.partStart k ≤ a → a ≤ b' → b' < Q.partEnd k →
      ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G b') y| ≤
        cAvg * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b' - a + 1 : ℕ) : ℝ))) :
    let P := nsaaEpochPartition T δ d; let R := refinePartitions P Q
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let c := (h + b) * α⁻¹
    dynamicRegret (fun t x ↦
      newsvendorCost h b (G t) x) (nsaaNewsvendorDecision T δ h b xBar x₀ d) xStar T ≤
      (h + b) * xBar * (P.numParts : ℝ) + 8 * c * L * (P.numParts : ℝ) +
        8 * c * L * ∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ)) +
        2 * (3 + cAvg) ^ 2 * c * L * ∑ m : Fin R.numParts, (1 + Real.log (R.partLen m : ℝ)) := by
  intro P R L c; rcases eq_or_lt_of_le (add_nonneg hh hb) with hhb0 | hhb
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp [dynamicRegret_def, newsvendorCost_def, newsvendorLoss_def, c]
  have hα := (hsep 0 hT).1; have hxBar := (hsep 0 hT).2.1; have hc_pos : 0 < c := by positivity
  have hL_gt : (1 : ℝ) / 2 < L := by
    have h1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    linarith [Real.log_two_gt_d9, Real.log_lt_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by nlinarith)
      : (2 : ℝ) < 2 * (T : ℝ) ^ 2 / δ)]
  have hL_nn : 0 ≤ L := by linarith
  let reg : ℕ → ℝ := fun t ↦ newsvendorCost h b (G t) (nsaaNewsvendorDecision T δ h b xBar x₀ d t) -
    newsvendorCost h b (G t) (xStar t)
  let tail : ℕ → ℝ := fun t ↦ if ht : t < T then (((t - R.partStart (R.partIndex ht) +
    1 : ℕ) : ℝ))⁻¹ else 0
  have ht_nn : ∀ t, 0 ≤ tail t := fun t ↦ by dsimp only [tail]; split_ifs <;> positivity
  have hepoch : ∀ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), reg t ≤
      (h + b) * xBar + 8 * c * L + 8 * c * L * (1 + Real.log (P.partLen τ : ℝ)) +
        2 * (3 + cAvg) ^ 2 * c * L * ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), tail t := by
    intro τ; let a := P.partStart τ; let e := P.partEnd τ; have ht0 := P.partStart_lt τ; have _ :=
      hG _ ht0
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ) reg
    have hreg_l := nvReg_step_le (T := T) δ hh hb hxBar.le hx₀
      (fun k hk ↦ Ioo_subset_Icc_self (hioo k hk)) ht0 (hsep _ ht0).2.2.1 (d := d) (xStar := xStar)
    have hstep : ∀ t ∈ Finset.Ico (a + 1) e, reg t ≤ c * (((t - (a + 1) + 1 : ℕ) : ℝ))⁻¹ ^ 2 +
        (if t = e - 1 then 4 * c * L else 0) + 8 * c * L * (((t - (a + 1) + 1 : ℕ) : ℝ))⁻¹ +
        2 * (3 + cAvg) ^ 2 * c * L * tail t := fun t ht ↦ by
      have hm := Finset.mem_Ico.mp ht; have hps : P.partStart τ < t := by
        dsimp only [a] at hm; omega
      have ht_T : t < T := hm.2.trans_le (P.partEnd_le τ)
      have hl_eq := nsaaEpochStart_eq_partStart (T := T) (δ := δ) (D := d) τ hps.le hm.2
      have hT2 : 2 ≤ T := by have := P.partEnd_le τ; omega
      have hsub_t : t - (a + 1) + 1 = t - a := by dsimp only [a] at hm ⊢; omega
      by_cases hlast : t = e - 1
      · simp only [hlast, ↓reduceIte]; rw [← hlast]
        have hgs : ksSupInterval d G t t ≤ Real.sqrt L := by simpa using hgood t t le_rfl ht_T
        have hks1 : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) t t ≤ Real.sqrt L :=
          ((by rw [hl_eq, empKsDiff_eq_kolmogorovSmirnovDist d (Nat.le_sub_one_of_lt hps) le_rfl]
               exact kolmogorovSmirnovDist_le_one _ _ : empKsDiff d _ _ _ _ ≤ 1).trans
                 (one_le_sqrt_log hT2 hδ0 hδ1))
        have hpl := nvp_pl_step hh hb hhb hG hsep hx₀ hxStar hioo hpw ht_T (hl_eq ▸ hps)
          (s := t) (avgBd := 0) (v_ub := 2 * Real.sqrt L) hks1 (fun y ↦ by
            simp [avgCdfInterval_self]) (by linarith)
        rw [hl_eq, ← show t - (a + 1) + 1 = t - P.partStart τ from hsub_t, mul_pow,
          Real.sq_sqrt hL_nn] at hpl
        have hpos_t : 0 ≤ 8 * c * L * (((t - (a + 1) + 1 : ℕ) : ℝ))⁻¹ + 2 * (3 + cAvg) ^ 2 * c *
          L * tail t := by
          have := ht_nn t; positivity
        dsimp only [reg, c, a] at hpos_t ⊢; linarith
      · simp only [hlast, ↓reduceIte, add_zero]
        let m := R.partIndex ht_T; have hidx := R.partIndex_spec ht_T
        obtain ⟨τ', hτ1, hτ2⟩ := refinePartitions_sub_left P Q m
        obtain ⟨k, hk1, hk2⟩ := refinePartitions_sub_right P Q m
        have hτ_eq := P.part_unique_of_mem ⟨hτ1.trans hidx.1, lt_of_lt_of_le hidx.2 hτ2⟩ ⟨hps.le,
          hm.2⟩
        subst τ'; have hks_le : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) (R.partStart m) t ≤
            detectThreshold T δ (t - P.partStart τ) (t - R.partStart m + 1) := by
          rw [hl_eq]; by_contra! hgt; dsimp only [P, e] at hτ1 hps hm hlast ⊢
          exact not_nsaaDetectAt_of_interior τ hps.le (by omega) ((nsaaDetectAt_iff _ _ _ _).mpr
            ⟨hl_eq ▸ hps, _, Finset.mem_Icc.mpr ⟨hl_eq ▸ hτ1, hidx.1⟩, hl_eq ▸ hgt⟩)
        let A := Real.sqrt (L / ((t - P.partStart τ : ℕ) : ℝ))
        let B := Real.sqrt (L / ((t - R.partStart m + 1 : ℕ) : ℝ))
        have hgs := hgood (R.partStart m) t hidx.1 ht_T
        have hpl := nvp_pl_step hh hb hhb hG hsep hx₀ hxStar hioo hpw ht_T (hl_eq ▸ hps) hks_le
          (fun y ↦ hAvg hT2 k hk1 hidx.1 (lt_of_lt_of_le hidx.2 hk2) y) (v_ub := 2 * A + (3 +
            cAvg) * B)
          (by rw [detectThreshold_def]; dsimp only [A, B, R, L]; linarith)
        rw [hl_eq] at hpl
        have hv_sq : (2 * A + (3 + cAvg) * B) ^ 2 ≤ 8 * L * (((t - P.partStart τ : ℕ) : ℝ))⁻¹ +
            2 * (3 + cAvg) ^ 2 * L * (((t - R.partStart m + 1 : ℕ) : ℝ))⁻¹ :=
          (by nlinarith [sq_nonneg (2 * A - (3 + cAvg) * B)] :
            _ ≤ 8 * A ^ 2 + 2 * (3 + cAvg) ^ 2 * B ^ 2).trans_eq (by
              dsimp only [A, B]; rw [Real.sq_sqrt (div_nonneg hL_nn (Nat.cast_nonneg _)),
                Real.sq_sqrt (div_nonneg hL_nn (Nat.cast_nonneg _))]; ring)
        have hmul := mul_le_mul_of_nonneg_left hv_sq hc_pos.le
        simp only [reg, c, m, tail, ht_T, ↓reduceDIte, a, hsub_t] at hpl hmul ⊢
        linear_combination hpl + hmul
    have hsum := Finset.sum_le_sum hstep
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq'] at hsum
    have hite : (if e - 1 ∈ Finset.Ico (a + 1) e then 4 * c * L else 0) ≤ 4 * c * L := by
      split_ifs <;> linarith [mul_nonneg hc_pos.le hL_nn]
    have hharm : ∑ t ∈ Finset.Ico (a + 1) e, (((t - (a + 1) + 1 : ℕ) : ℝ))⁻¹ ≤
        1 + Real.log (P.partLen τ : ℝ) := by
      rcases le_or_gt e (a + 1) with hem | hne
      · simp only [Finset.Ico_eq_empty_of_le hem, Finset.sum_empty]
        linarith [Real.log_nonneg (Nat.one_le_cast.mpr (P.partLen_pos τ))]
      · exact (sum_Ico_inv_le_one_add_log hne).trans (add_le_add_right (Real.log_le_log
          (by exact_mod_cast (by omega : 0 < e - (a + 1)))
          (by exact_mod_cast (by rw [P.partLen_def]; omega : e - (a + 1) ≤ P.partLen τ))) 1)
    have htail_sub : ∑ t ∈ Finset.Ico (a + 1) e, tail t ≤ ∑ t ∈ Finset.Ico a e, tail t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_succ a)) fun t _ _
        ↦ ht_nn t
    have hsq_sum : ∑ t ∈ Finset.Ico (a + 1) e, (((t - (a + 1) + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel_left, inv_pow];
      exact sum_inv_sq_le_two _
    have hm_sq := mul_le_mul_of_nonneg_left hsq_sum hc_pos.le
    have hm_h := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 8 * c * L)
    have hm_t := mul_le_mul_of_nonneg_left htail_sub (by positivity : 0 ≤ 2 * (3 + cAvg) ^ 2 * c *
      L)
    have h8cL : 2 * c + 4 * c * L ≤ 8 * c * L := by nlinarith
    dsimp only [a, e, reg] at hbot hreg_l hsum hite hm_sq hm_h hm_t ⊢; linarith
  have hsum_ep := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hepoch τ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_ep
  have hR_bd : ∑ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), tail t ≤
      ∑ m : Fin R.numParts, (1 + Real.log (R.partLen m : ℝ)) := by
    rw [← P.sum_range_eq_sum_Ico, R.sum_range_eq_sum_Ico]
    refine (le_of_eq (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_)).trans
      (Finset.sum_le_sum fun m _ ↦ sum_Ico_inv_le_one_add_log (R.partStart_lt_partEnd m))
    have hm := Finset.mem_Ico.mp ht; have htT := hm.2.trans_le (R.partEnd_le m)
    simp [tail, htT, (R.partIndex_eq_iff htT m).mpr hm]
  have hm_R := mul_le_mul_of_nonneg_left hR_bd (by positivity : 0 ≤ 2 * (3 + cAvg) ^ 2 * c * L)
  rw [dynamicRegret_def, P.sum_range_eq_sum_Ico reg]
  have hL_sum : (P.numParts : ℝ) * 1 + ∑ x : Fin P.numParts, Real.log (P.partLen x : ℝ) =
      ∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ)) := by simp [Finset.sum_add_distrib]
  have h01 : (P.numParts : ℝ) * ((h + b) * xBar) = (h + b) * xBar * (P.numParts : ℝ) := by ring
  have h02 : (P.numParts : ℝ) * (8 * c * L) = 8 * c * L * (P.numParts : ℝ) := by ring
  rw [h01, h02, hL_sum] at hsum_ep; linarith
private lemma sum_len_log_le {S_sw K : ℕ} (hT : 1 ≤ T) (hS_le : S_sw ≤ T - 1) (hSK : S_sw < K)
    (M : IntervalPartition T) (hM_le : M.numParts ≤ K) :
    ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤
      (K : ℝ) * (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)) := by
  have _ : Nonempty (Fin M.numParts) := Fin.pos_iff_nonempty.mp (M.numParts_pos hT)
  have hjensen : ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤
      (M.numParts : ℝ) * (1 + Real.log ((T : ℝ) / (M.numParts : ℝ))) := by
    simpa [Finset.card_univ, Fintype.card_fin, (by exact_mod_cast M.sum_partLen :
      ∑ i : Fin M.numParts, (M.partLen i : ℝ) = T)] using sum_one_add_log_le_mul_one_add_log_div
        Finset.univ Finset.univ_nonempty (fun i ↦ (M.partLen i : ℝ)) fun i _ ↦
          Nat.cast_pos.mpr (M.partLen_pos i)
  have hmax_pos : (0 : ℝ) < max (S_sw : ℝ) 1 := by positivity
  have hlog_max : 1 ≤ 1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1) := by
    linarith [Real.log_nonneg ((one_le_div hmax_pos).mpr
      (max_le (Nat.cast_le.mpr (by omega : S_sw ≤ T)) (Nat.one_le_cast.mpr hT)))]
  rcases le_or_gt K T with hKT | hKT
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega : 0 < K)
    exact hjensen.trans ((mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT))
      (Nat.cast_le.mpr hM_le) (Nat.cast_le.mpr hKT)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.log_le_log (div_pos (Nat.cast_pos.mpr hT) hK_pos)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg T) hmax_pos
          (max_le (Nat.cast_le.mpr hSK.le) (Nat.one_le_cast.mpr (by
            omega : 1 ≤ K))))) 1) hK_pos.le))
  · have h2 :=
    mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT)) (Nat.cast_le.mpr M.numParts_le)
      le_rfl
    rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.log_one, add_zero, mul_one] at h2
    exact hjensen.trans (h2.trans (by
      linarith [mul_le_mul (Nat.cast_le.mpr hKT.le) hlog_max zero_le_one (Nat.cast_nonneg K)]))
/-- Pathwise switch-number bound under `IsGlobalMinSep` (`\label{thm:uncensored-nvp-ub-pl}` (1)). -/
theorem thm_uncensored_nvp_ub_pl_switch_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) (hioo : ∀ t < T, D t ω ∈ Ioo 0 xBar)
    (hpw : Set.Pairwise (Iio T) (fun i j ↦ D i ω ≠ D j ω)) :
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
      52 * (h + b) * α⁻¹ * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) *
          Real.log (2 * (T : ℝ) ^ 2 / δ) *
          (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
        2 * (h + b) * (1 + α⁻¹) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) := by
  classical
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let S_sw := switchCount G 0 (T - 1)
  let S1 : ℝ := ((S_sw + 1 : ℕ) : ℝ); let c := (h + b) * α⁻¹
  have hα := (hsep 0 hT).1; have hxBar := (hsep 0 hT).2.1
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr (by
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; nlinarith))
  have hsw_ge : (∑ t ∈ Finset.Ioc 0 (T - 1), if G t = G (t - 1) then 0 else 1) ≤ S_sw := by
    dsimp only [S_sw]; rw [switchCount_def]
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G hsw_ge
  have hdec := pl_reg_avg hT hδ0 hδ1 hh hb hG hsep hx₀ hxStar (mem_goodEvent_iff.mp hgood) hioo
    hpw Q le_rfl fun _ k {a b'} ha hab hb' y ↦ by
      rw [avgCdfInterval_def, Finset.sum_congr rfl fun u hu ↦ by
          rw [hQ_const k u b' (ha.trans (Finset.mem_Icc.mp hu).1)
            ((Finset.mem_Icc.mp hu).2.trans_lt hb') (ha.trans hab) hb'],
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show b' + 1 - a = b' - a + 1 by omega,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, sub_self, abs_zero]; positivity
  rw [show (2 : ℝ) * (3 + 0) ^ 2 = 18 by norm_num] at hdec
  have hS_le : S_sw ≤ T - 1 := by
    dsimp only [S_sw]; rw [switchCount_def]
    exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by
      simp [Nat.card_Ioc])
  have hP_le : P.numParts ≤ S_sw + 1 := nsaaEpochPartition_numParts_le_switch hT hG hgood
  have hP_real : (P.numParts : ℝ) ≤ S1 := Nat.cast_le.mpr hP_le
  let Λ := 1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)
  have hΛ_ge1 : 1 ≤ Λ := by
    dsimp only [Λ]; linarith [Real.log_nonneg ((one_le_div (by
      positivity : (0 : ℝ) < max (S_sw : ℝ) 1)).mpr
      (max_le (Nat.cast_le.mpr (by omega : S_sw ≤ T)) (Nat.one_le_cast.mpr hT)))]
  have hxb : (h + b) * xBar * (P.numParts : ℝ) ≤ 2 * (h + b) * (1 + α⁻¹) * xBar * S1 := by
    have h1 : (h + b) * xBar * (P.numParts : ℝ) ≤ (h + b) * xBar * S1 :=
      mul_le_mul_of_nonneg_left hP_real (by positivity)
    have h2 : 0 ≤ (h + b) * xBar * S1 := by positivity
    have h3 : 0 ≤ (h + b) * α⁻¹ * xBar * S1 := by positivity
    linarith
  have hm1 := mul_le_mul_of_nonneg_left (by nlinarith : (P.numParts : ℝ) ≤ S1 * Λ) (by
    positivity : 0 ≤ 8 * c * L)
  have hm2 : 8 * c * L * ∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ)) ≤ 8 * c * S1 * L *
    Λ :=
    (mul_le_mul_of_nonneg_left (sum_len_log_le hT hS_le (K := S_sw + 1) (by omega) P hP_le)
      (by positivity : 0 ≤ 8 * c * L)).trans_eq (by dsimp only [S1, Λ]; push_cast; ring)
  have hm3 : 18 * c * L * ∑ m : Fin (refinePartitions P Q).numParts,
      (1 + Real.log ((refinePartitions P Q).partLen m : ℝ)) ≤ 36 * c * S1 * L * Λ :=
    (mul_le_mul_of_nonneg_left (sum_len_log_le hT hS_le (K := 2 * (S_sw + 1)) (by
      omega) (refinePartitions P Q)
      ((numParts_refinePartitions_le P Q).trans (by omega))) (by positivity : 0 ≤ 18 * c *
        L)).trans_eq
      (by dsimp only [S1, Λ]; push_cast; ring)
  dsimp only [d, P, L, S_sw, S1, c, Λ] at hdec hxb hm1 hm2 hm3; linarith
/-- Pathwise repaired total-variation regret bound (`\label{thm:uncensored-nvp-ub-pl}` (2)). -/
theorem thm_uncensored_nvp_ub_pl_tv_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) (hioo : ∀ t < T, D t ω ∈ Ioo 0 xBar)
    (hpw : Set.Pairwise (Iio T) (fun i j ↦ D i ω ≠ D j ω)) :
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
      4 * (h + b) * (1 + α⁻¹) * xBar *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        192 * (h + b) * α⁻¹ *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let V := tvVariation G 0 (T - 1)
  let W := V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1; let c := (h + b) * α⁻¹
  have hα := (hsep 0 hT).1; have hxBar := (hsep 0 hT).2.1; have hV_nn :=
    tvVariation_nonneg G 0 (T - 1)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr (by
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; nlinarith))
  obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition hT (v := fun t ↦
    probTvDist (G t) (G (t - 1)))
    (fun _ ↦ probTvDist_nonneg _ _) hV_nn (by simp [tvVariation_def])
  have hdec := pl_reg_avg hT hδ0 hδ1 hh hb hG hsep hx₀ hxStar (mem_goodEvent_iff.mp hgood) hioo
    hpw Q zero_le_one fun hT2 k {a b'} ha hab hb' y ↦ by
      have htv := abs_avgCdfInterval_sub_le_tvVariation (a := a) (b := b') (s₁ := a) (t₁ :=
        b') (s₂ := b') (t₂ := b')
        (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt (hb'.trans_le (Q.partEnd_le k))))
        le_rfl hab le_rfl hab le_rfl le_rfl y
      rw [avgCdfInterval_self] at htv; rw [one_mul]
      refine htv.trans (((tvVariation_mono ha (by omega : b' ≤ Q.partEnd k - 1)).trans
        (by simpa only [tvVariation_def] using hQ_var k)).trans ((one_div_le_one_div_of_le
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr
            (by rw [Q.partLen_def]; omega : b' - a + 1 ≤ Q.partLen k)))).trans ?_))
      rw [Real.sqrt_div hL_nn, one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (one_le_sqrt_log hT2 hδ0 hδ1) (Real.sqrt_nonneg _)
  rw [show (2 : ℝ) * (3 + 1) ^ 2 = 32 by norm_num] at hdec; let R := refinePartitions P Q
  have hP_le_V := nsaaEpochPartition_numParts_le_tv hT hδ0 hδ1 hG hgood
  have hP_bd : (P.numParts : ℝ) ≤ 2 * W := by dsimp [W, V] at hP_le_V ⊢; linarith
  have hR_bd : (R.numParts : ℝ) ≤ 4 * W := by
    have hsub : (R.numParts : ℝ) ≤ (P.numParts : ℝ) + (Q.numParts : ℝ) := by
      exact_mod_cast (numParts_refinePartitions_le P Q).trans (Nat.sub_le _ _)
    dsimp [W, V] at hP_le_V hQ_num ⊢; linarith
  let Λ_T := 1 + Real.log (T : ℝ)
  have hΛ_ge1 : 1 ≤ Λ_T := by dsimp [Λ_T]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hT)]
  have hharm_le : ∀ M : IntervalPartition T,
      ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤ (M.numParts : ℝ) * Λ_T := fun M ↦
    (Finset.sum_le_sum fun i _ ↦
      add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr (M.partLen_pos i))
      (Nat.cast_le.mpr (M.sum_partLen ▸ Finset.single_le_sum (fun _ _ ↦
        Nat.zero_le _) (Finset.mem_univ i)))) 1).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hxb : (h + b) * xBar * (P.numParts : ℝ) ≤ 4 * (h + b) * (1 + α⁻¹) * xBar * W := by
    have h1 : (h + b) * xBar * (P.numParts : ℝ) ≤ (h + b) * xBar * (2 * W) :=
      mul_le_mul_of_nonneg_left hP_bd (by positivity)
    have h2 : 0 ≤ (h + b) * xBar * W := by positivity
    have h3 : 0 ≤ (h + b) * α⁻¹ * xBar * W := by positivity
    linarith
  have hm1 := mul_le_mul_of_nonneg_left (by nlinarith : (P.numParts : ℝ) ≤ 2 * W * Λ_T) (by
    positivity : 0 ≤ 8 * c * L)
  have hm2 := mul_le_mul_of_nonneg_left ((hharm_le P).trans
    (mul_le_mul_of_nonneg_right hP_bd (by linarith))) (by positivity : 0 ≤ 8 * c * L)
  have hm3 := mul_le_mul_of_nonneg_left ((hharm_le R).trans
    (mul_le_mul_of_nonneg_right hR_bd (by linarith))) (by positivity : 0 ≤ 32 * c * L)
  have hslack : 0 ≤ 32 * c * W * Λ_T * L := by positivity
  dsimp only [d, P, R, L, V, W, c, Λ_T] at hdec hxb hm1 hm2 hm3 hslack; linarith
/-- Joint high-probability bounds under `IsGlobalMinSep` (`\label{thm:uncensored-nvp-ub-pl}`). -/
theorem thm_uncensored_nvp_ub_pl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        52 * (h + b) * α⁻¹ * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) *
            Real.log (2 * (T : ℝ) ^ 2 / δ) *
            (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
          2 * (h + b) * (1 + α⁻¹) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        4 * (h + b) * (1 + α⁻¹) * xBar *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
          192 * (h + b) * α⁻¹ *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ)} := by
  classical
  have hG := prob_of_map hD hmap
  let E_aux := {ω | (∀ t < T, D t ω ∈ Ioo 0 xBar) ∧ Set.Pairwise (Iio T) (fun i j ↦ D i ω ≠ D j ω)}
  have hnull : μ E_auxᶜ = 0 := measure_compl_mem_Ioo_and_pairwise_ne_eq_zero
    (fun t ht ↦ ⟨hG t ht, (hsep t ht).2.2.1, (hsep t ht).2.2.2.1⟩) hD hindep hmap
  refine (goodEvent_measureReal_ge hT hδ0 hδ1 hD hindep hmap).trans (((measureReal_mono
    (s₂ := (goodEvent T δ G D ∩ E_aux) ∪ E_auxᶜ) (fun ω hω ↦ if h : ω ∈ E_aux then Or.inl ⟨hω, h⟩
      else Or.inr h)).trans ((measureReal_union_le _ _).trans_eq
        (by rw [show μ.real E_auxᶜ = 0 by simp [measureReal_def, hnull], add_zero]))).trans ?_)
  exact measureReal_mono fun _ ⟨hg, hioo, hpw⟩ ↦
    ⟨thm_uncensored_nvp_ub_pl_switch_of_goodEvent hT hδ0 hδ1 hh hb hG hsep hx₀ hxStar hg hioo hpw,
     thm_uncensored_nvp_ub_pl_tv_of_goodEvent hT hδ0 hδ1 hh hb hG hsep hx₀ hxStar hg hioo hpw⟩
/-- High-probability switch-number dynamic regret bound (`\label{thm:uncensored-nvp-ub-pl}` (1)). -/
theorem thm_uncensored_nvp_ub_pl_switch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        52 * (h + b) * α⁻¹ * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) *
            Real.log (2 * (T : ℝ) ^ 2 / δ) *
            (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
          2 * (h + b) * (1 + α⁻¹) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ)} :=
  (thm_uncensored_nvp_ub_pl hT hδ0 hδ1 hh hb hsep hx₀ hxStar hD hindep hmap).trans
    (measureReal_mono fun _ h ↦ h.1)
/-- High-probability repaired total-variation bound (`\label{thm:uncensored-nvp-ub-pl}` (2)). -/
theorem thm_uncensored_nvp_ub_pl_tv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
        4 * (h + b) * (1 + α⁻¹) * xBar *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
          192 * (h + b) * α⁻¹ *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ)} :=
  (thm_uncensored_nvp_ub_pl hT hδ0 hδ1 hh hb hsep hx₀ hxStar hD hindep hmap).trans
    (measureReal_mono fun _ h ↦ h.2)
/-- Expected regret corollary under `IsGlobalMinSep` (`\label{thm:uncensored-nvp-ub-pl}`). -/
theorem expected_regret_uncensored_nvp_ub_pl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : 2 ≤ T) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t)) (hx₀ : x₀ ∈ Icc 0 xBar)
    (hxStar : ∀ t < T, xStar t ∈ Icc 0 xBar) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T (1 / (T : ℝ)) h b xBar x₀ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      52 * (h + b) * α⁻¹ * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * Real.log (2 * (T : ℝ) ^ 3) *
          (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
        2 * (h + b) * (1 + α⁻¹) * xBar * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) + (h + b) * xBar) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ nsaaNewsvendorDecision T (1 / (T : ℝ)) h b xBar x₀ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      4 * (h + b) * (1 + α⁻¹) * xBar *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        192 * (h + b) * α⁻¹ * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) *
          (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 3) + (h + b) * xBar) := by
  have hT1 := Nat.le_of_succ_le hT; have hα := (hsep 0 hT1).1; have hxBar := (hsep 0 hT1).2.1
  have hsupp : ∀ t < T, G t (Icc 0 xBar)ᶜ = 0 := fun t ht ↦ (hsep t ht).2.2.1
  have hG := prob_of_map hD hmap; have hae_ioo :=
    ae_iff.mpr (measure_compl_mem_Ioo_and_pairwise_ne_eq_zero
    (fun t ht ↦ ⟨hG t ht, hsupp t ht, (hsep t ht).2.2.2.1⟩) hD hindep hmap)
  have hL3_nn : 0 ≤ Real.log (2 * (T : ℝ) ^ 3) := Real.log_nonneg
    (by have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hT1); linarith)
  have hlogT_nn : 0 ≤ 1 + Real.log (T : ℝ) := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr hT1)]
  have hlogS_nn : 0 ≤ 1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1) := by
    have hS : switchCount G 0 (T - 1) ≤ T := (switchCount_def G 0 (T - 1) ▸ (Finset.sum_le_sum
      (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by
        simp [Nat.card_Ioc])).trans (Nat.sub_le T 1)
    linarith [Real.log_nonneg ((one_le_div (by
      positivity)).mpr (max_le (Nat.cast_le.mpr hS) (Nat.one_le_cast.mpr hT1)))]
  exact ⟨expReg_ae hT hh hb hxBar.le hsupp hx₀ hxStar hD hindep hmap (by positivity)
      (hae_ioo.mono fun _ ⟨hioo, hpw⟩ _ hδ0 hδ1 h2T3 _ _ hg ↦ h2T3 ▸
        thm_uncensored_nvp_ub_pl_switch_of_goodEvent hT1 hδ0 hδ1 hh hb hG hsep hx₀ hxStar hg hioo
          hpw),
    expReg_ae hT hh hb hxBar.le hsupp hx₀ hxStar hD hindep hmap
      (by have := tvVariation_nonneg G 0 (T - 1); positivity)
      (hae_ioo.mono fun _ ⟨hioo, hpw⟩ _ hδ0 hδ1 h2T3 _ _ hg ↦ h2T3 ▸
        thm_uncensored_nvp_ub_pl_tv_of_goodEvent hT1 hδ0 hδ1 hh hb hG hsep hx₀ hxStar hg hioo hpw)⟩
end RegretPL
/-! ### 5. Counterexample to the Printed `ln T ln^{1/2}(2 T^2 / δ)` Bound (`main.tex:611`) -/
section Counterexample
/-- Refutes the literal `\ln T \ln^{1/2}(2 T^2 / \delta)` bound in `main.tex:611` on `U[0, 1]`. -/
theorem not_thm_uncensored_nvp_ub_pl_tv_sqrt_log :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : ℕ) (δ α h b xBar x₀ : ℝ) (G : ℕ → Measure ℝ) (xStar : ℕ → ℝ) (D : ℕ → Ω → ℝ),
      2 ≤ T → 0 < δ → δ < 1 → 0 < h → 0 < b → (∀ t < T, IsGlobalMinSep α xBar (G t)) →
      x₀ ∈ Icc 0 xBar →
      (∀ t < T, xStar t ∈ Icc 0 xBar ∧ IsMinOn (newsvendorCost h b (G t)) (Icc 0 xBar) (xStar t)) →
      (∀ t < T, Measurable (D t)) → iIndepFun (fun i : Fin T ↦ D i.val) μ →
      (∀ t < T, μ.map (D t) = G t) → 1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ nsaaNewsvendorDecision T δ h b xBar x₀ (fun k ↦ D k ω) t) xStar T ≤
          4 * (h + b) * (1 + α⁻¹) * xBar *
              (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
            192 * (h + b) * α⁻¹ *
              (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
              Real.log (T : ℝ) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))}) := by
  intro hall; suffices hfalse : ∀ T : ℕ, (T : ℝ) = (2 : ℝ) ^ 50 → False from hfalse (2 ^ 50) (by
    push_cast; norm_num)
  intro T hT_eq; have hT2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by rw [hT_eq]; norm_num)
  let δ : ℝ := (1 / 8 : ℝ) ^ T; let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
  obtain ⟨_, hsep₀⟩ : IsProbabilityMeasure μ₀ ∧ IsGlobalMinSep 1 1 μ₀ := by
    simpa [μ₀] using isGlobalMinSep_uniformOn_Icc (xBar := 1) zero_lt_one
  let G : ℕ → Measure ℝ := fun _ ↦ μ₀; let μ : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ μ₀
  let cDem : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
  have hcEq : ∀ {t : ℕ} (ht : t < T), cDem t = Function.eval ⟨t, ht⟩ :=
    fun {t} ht ↦ funext fun ω ↦ by simp [cDem, ht]
  have hcdf₀ : ∀ u ∈ Icc (0 : ℝ) 1, cdf μ₀ u = u := fun u hu ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
      show Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u by
        ext z; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu.1]
  have hcost_diff : ∀ x ∈ Icc (0 : ℝ) 1,
      newsvendorCost 1 1 μ₀ x - newsvendorCost 1 1 μ₀ (1 / 2) = (x - 1 / 2) ^ 2 := fun x hx ↦ by
    rw [newsvendorCost_sub_eq_integral_grad hsep₀.2.2.1 x (1 / 2),
      intervalIntegral.integral_congr fun u hu ↦ show newsvendorGrad 1 1 μ₀ u = 2 * u - 1 by
        rw [newsvendorGrad_def, hcdf₀ u (uIcc_subset_Icc (by norm_num) hx hu)]; ring,
      intervalIntegral.integral_sub ((continuous_id'.const_mul (2 : ℝ)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]; ring
  have hmin : IsMinOn (newsvendorCost 1 1 μ₀) (Icc 0 1) (1 / 2) := fun x hx ↦ by
    change newsvendorCost 1 1 μ₀ (1 / 2) ≤ newsvendorCost 1 1 μ₀ x; linarith [hcost_diff x hx,
      sq_nonneg (x - 1 / 2)]
  have hind := hall μ T δ 1 1 1 1 0 G (fun _ ↦ 1 / 2) cDem hT2 (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) zero_lt_one zero_lt_one (fun _ _ ↦
      hsep₀) (by norm_num)
    (fun _ _ ↦ ⟨by norm_num, hmin⟩) (fun t ht ↦ hcEq ht ▸ measurable_pi_apply (⟨t, ht⟩ : Fin T))
    ((show (fun i : Fin T ↦ cDem i.1) = fun i ω ↦ ω i by
      ext i ω; simp [cDem]) ▸ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun t ht ↦ hcEq ht ▸ (measurePreserving_eval _ (⟨t, ht⟩ : Fin T)).map_eq)
  let E_low : Set (Fin T → ℝ) := univ.pi fun _ : Fin T ↦ Icc (0 : ℝ) (1 / 4)
  have hE_prob : μ.real E_low = (1 / 4 : ℝ) ^ T := by
    rw [measureReal_def, Measure.pi_pi, show μ₀ (Icc (0 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
        Real.volume_Icc, sub_zero]]; simp
  have hlogT : Real.log (T : ℝ) < 35 := by
    rw [hT_eq, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hsqrtL : Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) ≤ 2 * (2 : ℝ) ^ 25 := by
    have hlogL : Real.log (2 * (T : ℝ) ^ 2 / δ) ≤ 4 * (T : ℝ) := by
      rw [show 2 * (T : ℝ) ^ 2 / δ = 2 * (T : ℝ) ^ 2 * ((2 : ℝ) ^ 3) ^ T by
          dsimp only [δ]; rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow,
            div_inv_eq_mul],
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have h100 : (100 : ℝ) ≤ T := by rw [hT_eq]; norm_num
      push_cast; nlinarith [Real.log_two_lt_d9]
    exact (Real.sqrt_le_sqrt hlogL).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (T : ℝ) = ((2 : ℝ) ^ 25) ^ 2 by rw [hT_eq]; norm_num, Real.sqrt_sq (by positivity)])
  have hp : 1 - δ ≤ 1 - μ.real E_low :=
    hind.trans ((measureReal_mono (μ := μ) (s₂ := E_lowᶜ) (fun ω hω hmem ↦ by
      have hge : (T : ℝ) / 16 ≤ dynamicRegret (fun t x ↦ newsvendorCost 1 1 (G t) x)
          (nsaaNewsvendorDecision T δ 1 1 1 0 (fun k ↦ cDem k ω)) (fun _ ↦ 1 / 2) T := by
        rw [dynamicRegret_def]; refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq'
          (by simp; ring : ∑ _t ∈ Finset.range T, (1 / 16 : ℝ) = (T : ℝ) / 16)
        have htT := Finset.mem_range.mp ht
        have hx_q : nsaaNewsvendorDecision T δ 1 1 1 0 (fun k ↦
          cDem k ω) t ∈ Icc (0 : ℝ) (1 / 4) := by
          rw [nsaaNewsvendorDecision_def]
          rcases eq_or_lt_of_le (nsaaEpochStart_le T δ (fun k ↦ cDem k ω) t) with heq | hlt
          · rw [nsaaDecision_eq_of_eq T δ _ 0 _ _ heq.symm]; norm_num
          · rw [nsaaDecision_eq_of_lt T δ _ 0 _ _ hlt]
            obtain ⟨k, hk, heq⟩ := (saaOrdStat (s := nsaaEpochStart T δ (fun k ↦ cDem k ω) t)
              (t := t - 1) 1 zero_lt_one zero_lt_one _ (by omega)).1
            have hkT : k < T := (Finset.mem_Icc.mp hk).2.trans_lt (by omega)
            rw [heq]; simpa [cDem, hkT] using hmem ⟨k, hkT⟩ (mem_univ _)
        dsimp only [G]; rw [hcost_diff _ ⟨hx_q.1, hx_q.2.trans (by norm_num)⟩]; nlinarith [hx_q.1,
          hx_q.2]
      have hle := hω; rw [Set.mem_ofPred_eq, show tvVariation G 0 (T - 1) = 0 by
        rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [G]],
        Real.zero_rpow (by norm_num), zero_mul, zero_add] at hle
      have hT_split : (T : ℝ) = (2 : ℝ) ^ 25 * (2 : ℝ) ^ 25 := by rw [hT_eq]; norm_num
      nlinarith [mul_le_mul hlogT.le hsqrtL (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 35),
        Real.log_nonneg (by linarith : (1 : ℝ) ≤ T),
        (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ 25), (by positivity : (0 : ℝ) < (2 : ℝ) ^ 25)])
      (measure_ne_top μ _)).trans (probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦
        measurableSet_Icc)).le)
  linarith [pow_lt_pow_left₀ (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num) (by omega : T ≠ 0)]
end Counterexample
end Papers.arxiv_2509_18709
end
