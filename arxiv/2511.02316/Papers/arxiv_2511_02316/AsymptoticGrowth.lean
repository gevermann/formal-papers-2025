module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangshuo Zhou, Zechun Hu, Renming Song,
   "Favorite sites of one-dimensional asymmetric simple random walk", arXiv:2511.02316v1,
   https://arxiv.org/abs/2511.02316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02316.LevelBounds
import all Papers.arxiv_2511_02316.Defs
import all Papers.arxiv_2511_02316.StoppingTimes
import Mathlib.Probability.Independence.InfinitePi

/-!
# Equation (4.13), Theorem 1.2, and Non-Vacuity Realizations

Completes the formalization of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of
one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`):
* Equation (4.13) (`limsup_maxFavAtLevel_div_log_eq_theta_ae`):
  $\limsup_{m \to \infty} \mathcal{G}_m / \log m = \theta$ almost surely.
* Theorem 1.2 (`thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`,
  `IsAsymmetricSimpleRandomWalk.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae`):
  $\limsup_{n \to \infty} \#\mathcal{K}(n) / \log \log n = -1 / \log(1 - 2q)$ almost surely.
* Intended-domain non-vacuity (`canonicalRealization_isAsymmetricSimpleRandomWalk`,
  `nonvacuity_main_theorems_witness`): explicit construction of a genuine asymmetric simple random
  walk realization for any $p \in (1/2, 1)$ (in particular $p = 3/4$) satisfying all standing
  hypotheses of Theorems 1.1 and 1.2 and Lemma 2.4 simultaneously.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Real `limsup` Characterization and Equation (4.13) -/

private theorem limsup_eq_of_eventually_le_of_frequently_ge {f : ℕ → ℝ} {L : ℝ}
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ L + ε)
    (hlow : ∀ ε > 0, ∃ᶠ n in atTop, L - ε ≤ f n) :
    limsup f atTop = L := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := ⟨L + 1, hup 1 zero_lt_one⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f := by
    refine ⟨L - 1, fun a ha ↦ ?_⟩
    obtain ⟨n, hn1, hn2⟩ := (ha.and_frequently (hlow 1 zero_lt_one)).exists
    exact hn2.trans hn1
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact limsup_le_of_le hcobdd (hup ε hε)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle : L - ε ≤ limsup f atTop := by
      refine le_limsup_of_le hbdd fun b hb ↦ ?_
      obtain ⟨n, hn1, hn2⟩ := (hb.and_frequently (hlow ε hε)).exists
      exact hn2.trans hn1
    linarith

/-- **Equation (4.13), limsup bounds** (`eq:4.13`, `Hu-Song-Zhou-11-4.tex:597-603`):
almost surely under `walkLaw0 p`, for every $\epsilon > 0$,
$\mathcal{G}_m / \log m \le \theta + \epsilon$ eventually and
$\mathcal{G}_m / \log m \ge \theta - \epsilon$ infinitely often. -/
theorem ae_maxFavAtLevel_div_log_bounds {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p,
      (∀ ε > 0, ∀ᶠ m : ℕ in atTop, (maxFavAtLevel m s : ℝ) / Real.log (m : ℝ) ≤ thetaParam p + ε) ∧
      (∀ ε > 0, ∃ᶠ m : ℕ in atTop,
        thetaParam p - ε ≤ (maxFavAtLevel m s : ℝ) / Real.log (m : ℝ)) := by
  have hθ_pos : 0 < thetaParam p := thetaParam_pos hp hp1
  have hup_all : ∀ᵐ s ∂walkLaw0 p, ∀ j : ℕ,
      ∀ᶠ m : ℕ in atTop, maxFavAtLevel m s ≤ upperThresholdI p (1 / ((j : ℝ) + 1)) m :=
    ae_all_iff.mpr fun j ↦
      ae_eventually_maxFavAtLevel_le_upperThresholdI hp hp1 (by positivity)
  have hlow_all : ∀ᵐ s ∂walkLaw0 p, ∀ j : ℕ,
      ∃ᶠ m : ℕ in atTop, lowerThresholdJ p (1 / ((j : ℝ) + 2)) m ≤ maxFavAtLevel m s :=
    ae_all_iff.mpr fun j ↦
      ae_frequently_lowerThresholdJ_le_maxFavAtLevel hp hp1 (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith))
  filter_upwards [hup_all, hlow_all] with s hup hlow
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_nat_gt (thetaParam p / ε)
    have hεj : (1 / ((j : ℝ) + 1)) * thetaParam p < ε := by
      have h1 : thetaParam p < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      nlinarith
    filter_upwards [hup j, eventually_ge_atTop (2 : ℕ)] with m hm hm2
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    have hI_le : (upperThresholdI p (1 / ((j : ℝ) + 1)) m : ℝ) ≤
        (1 + 1 / ((j : ℝ) + 1)) * thetaParam p * Real.log (m : ℝ) := by
      rw [upperThresholdI_def]
      exact Nat.floor_le (by positivity)
    rw [div_le_iff₀ hlog_pos]
    have hm_cast : (maxFavAtLevel m s : ℝ) ≤ (upperThresholdI p (1 / ((j : ℝ) + 1)) m : ℝ) :=
      by exact_mod_cast hm
    have hmul : ((1 + 1 / ((j : ℝ) + 1)) * thetaParam p) * Real.log (m : ℝ) ≤
        (thetaParam p + ε) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
    exact hm_cast.trans (hI_le.trans hmul)
  · obtain ⟨j, hj⟩ := exists_nat_gt (2 * thetaParam p / ε)
    have hεj : (1 / ((j : ℝ) + 2)) * thetaParam p < ε / 2 := by
      have h1 : 2 * thetaParam p < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)]
      nlinarith
    have hlog_large : ∀ᶠ m : ℕ in atTop, 2 / ε < Real.log (m : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 / ε)
    have hfreq := ((hlog_large.and (eventually_ge_atTop (2 : ℕ))).and_frequently (hlow j))
    refine hfreq.mono fun m ⟨⟨hlog_gt, hm2⟩, hm_ge⟩ ↦ ?_
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    have hinv_lt : 1 / Real.log (m : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hlog_pos]
      have h2 := (div_lt_iff₀ hε).mp hlog_gt
      linarith
    have hJ_gt : (1 - 1 / ((j : ℝ) + 2)) * thetaParam p * Real.log (m : ℝ) - 1 <
        (lowerThresholdJ p (1 / ((j : ℝ) + 2)) m : ℝ) := by
      rw [lowerThresholdJ_def]
      exact Nat.sub_one_lt_floor _
    have hm_cast : (lowerThresholdJ p (1 / ((j : ℝ) + 2)) m : ℝ) ≤ (maxFavAtLevel m s : ℝ) :=
      by exact_mod_cast hm_ge
    rw [le_div_iff₀ hlog_pos]
    have h1 : (thetaParam p - ε) * Real.log (m : ℝ) ≤
        (1 - 1 / ((j : ℝ) + 2)) * thetaParam p * Real.log (m : ℝ) - 1 := by
      have h2 : 1 < (ε / 2) * Real.log (m : ℝ) := by
        have := (div_lt_iff₀ hlog_pos).mp hinv_lt; linarith
      nlinarith
    exact h1.trans (hJ_gt.le.trans hm_cast)

/-- **Equation (4.13)** (`eq:4.13`, `Hu-Song-Zhou-11-4.tex:597-603`):
for $1 / 2 < p < 1$, almost surely under `walkLaw0 p`,
$\limsup_{m \to \infty} \frac{\mathcal{G}_m}{\log m} = \theta$. -/
theorem limsup_maxFavAtLevel_div_log_eq_theta_ae {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p,
      limsup (fun m : ℕ ↦ (maxFavAtLevel m s : ℝ) / Real.log (m : ℝ)) atTop = thetaParam p := by
  filter_upwards [ae_maxFavAtLevel_div_log_bounds hp hp1] with s ⟨hup, hlow⟩
  exact limsup_eq_of_eventually_le_of_frequently_ge hup hlow

/-! ### 2. Bridge from Equation (4.13) and Lemma 2.4 to Theorem 1.2 -/

private theorem favoriteSiteCount_pos_of_pos {s : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ favoriteSiteCount s n := by
  obtain ⟨z, hz⟩ := exists_localTime_eq_maxLocalTime s n
  rw [favoriteSiteCount_eq_card_finset hn]
  exact Finset.card_pos.mpr ⟨z, (mem_favoriteSiteFinset_iff hn).mpr hz⟩

/-- For every time $n \ge 1$ on a path whose level stopping times are finite,
$\#\mathcal{K}(n) \le \mathcal{G}_{\xi(n)}$. -/
theorem favoriteSiteCount_le_maxFavAtLevel_maxLocalTime {s : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hne : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, {t : ℕ | k ≤ visitedAtLeastCount s m t}.Nonempty) :
    favoriteSiteCount s n ≤ maxFavAtLevel (maxLocalTime s n) s := by
  set m := maxLocalTime s n
  set k := favoriteSiteCount s n
  have hm1 : 1 ≤ m := maxLocalTime_pos hn
  have hk1 : 1 ≤ k := favoriteSiteCount_pos_of_pos hn
  have hC : s ∈ eventC m k :=
    (mem_eventC_iff_mem_eventCExists hm1 hk1 (hne m hm1 k) (hne (m + 1) (by omega) 1)).mpr
      ⟨n, rfl, rfl⟩
  exact (le_maxFavAtLevel_iff_mem_eventC hm1 (hne m hm1 k) (hne (m + 1) (by omega) 1)).mpr hC

/-- For every level $m \ge 1$ on a path whose level stopping times are finite, there exists a time
$n \ge m$ with $\#\mathcal{K}(n) = \mathcal{G}_m$ and $\xi(n) = m$. -/
theorem exists_time_favoriteSiteCount_eq_maxFavAtLevel {s : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hne : ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, {t : ℕ | k ≤ visitedAtLeastCount s r t}.Nonempty) :
    ∃ n : ℕ, m ≤ n ∧ favoriteSiteCount s n = maxFavAtLevel m s ∧ maxLocalTime s n = m := by
  set k := maxFavAtLevel m s
  have hk1 : 1 ≤ k :=
    (le_maxFavAtLevel_iff_mem_eventC hm (hne m hm 1) (hne (m + 1) (by omega) 1)).mpr
      (eventC_one_of_nonempty hm (hne (m + 1) (by omega) 1))
  have hC : s ∈ eventC m k :=
    (le_maxFavAtLevel_iff_mem_eventC hm (hne m hm k) (hne (m + 1) (by omega) 1)).mp le_rfl
  obtain ⟨n, hfav, hmax⟩ :=
    (mem_eventC_iff_mem_eventCExists hm hk1 (hne m hm k) (hne (m + 1) (by omega) 1)).mp hC
  exact ⟨n, hmax ▸ maxLocalTime_le_self s n, hfav, hmax⟩

private theorem tendsto_log_maxLocalTime_div_log_log {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {s : ℕ → ℤ}
    (h24 : Tendsto (fun n : ℕ ↦ (maxLocalTime s n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (lambdaParam p))) :
    Tendsto (fun n : ℕ ↦ (maxLocalTime s n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ Real.log (maxLocalTime s n : ℝ) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hmax_atTop : Tendsto (fun n : ℕ ↦ (maxLocalTime s n : ℝ)) atTop atTop := by
    have hprod : Tendsto
        (fun n : ℕ ↦ ((maxLocalTime s n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ))
        atTop atTop :=
      h24.pos_mul_atTop hlam_pos hlog_atTop
    refine hprod.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  refine ⟨hmax_atTop, ?_⟩
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log ((maxLocalTime s n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (Real.log (lambdaParam p))) :=
    (Real.continuousAt_log hlam_pos.ne').tendsto.comp h24
  have hdiv_zero :
      Tendsto (fun n : ℕ ↦
        Real.log ((maxLocalTime s n : ℝ) / Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 0) :=
    hlog_ratio.div_atTop hloglog_atTop
  have hadd_one :
      Tendsto (fun n : ℕ ↦
        Real.log ((maxLocalTime s n : ℝ) / Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) + 1)
        atTop (𝓝 1) := by
    simpa using hdiv_zero.add_const (1 : ℝ)
  refine hadd_one.congr' ?_
  filter_upwards [hmax_atTop.eventually_gt_atTop 0, hlog_atTop.eventually_gt_atTop 0,
    hloglog_atTop.eventually_gt_atTop 0] with n hmax_pos hlog_pos hll_pos
  rw [Real.log_div hmax_pos.ne' hlog_pos.ne', sub_div, div_self hll_pos.ne']
  ring

/-- **Theorem 1.2** (`thm:1.2`, Equation `(1.2)` / `thm1.2-a`, `Hu-Song-Zhou-11-4.tex:108-113`):
for $1 / 2 < p < 1$, almost surely under `walkLaw0 p`,
$$\limsup_{n \to \infty} \frac{\#\mathcal{K}(n)}{\log \log n} = -\frac{1}{\log(1 - 2q)}.$$ -/
theorem thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p,
      limsup (fun n : ℕ ↦ (favoriteSiteCount s n : ℝ) / Real.log (Real.log (n : ℝ))) atTop =
        -1 / Real.log (1 - 2 * qParam p) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hθ_pos : 0 < thetaParam p := thetaParam_pos hp hp1
  have hθ_eq : thetaParam p = -1 / Real.log (1 - 2 * qParam p) := by
    rw [thetaParam_def, gammaParam_apply, qParam_apply]
  filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 (ne_of_gt hp) 0,
    lem_2_4_maxLocalTime_div_log_tendsto_ae hp hp1,
    ae_maxFavAtLevel_div_log_bounds hp hp1] with s hne h24 ⟨hG_up, hG_low⟩
  rw [← hθ_eq]
  obtain ⟨hmax_atTop, hlog_quot⟩ := tendsto_log_maxLocalTime_div_log_log hp hp1 h24
  have hmax_nat_atTop : Tendsto (fun n : ℕ ↦ maxLocalTime s n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hmax_atTop) (b : ℝ)
    exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine limsup_eq_of_eventually_le_of_frequently_ge (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · set δ : ℝ := min 1 (ε / (thetaParam p + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_prod : (thetaParam p + δ) * (1 + δ) ≤ thetaParam p + ε := by
      have h1 : δ * (thetaParam p + 2) ≤ ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < thetaParam p + 2)).mp (min_le_right _ _)
      nlinarith
    have hG_comp : ∀ᶠ n : ℕ in atTop,
        (maxFavAtLevel (maxLocalTime s n) s : ℝ) / Real.log (maxLocalTime s n : ℝ) ≤
          thetaParam p + δ :=
      hmax_nat_atTop.eventually (hG_up δ hδ_pos)
    have hquot_up : ∀ᶠ n : ℕ in atTop,
        Real.log (maxLocalTime s n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 1 + δ :=
      hlog_quot.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop (1 : ℕ), hmax_nat_atTop.eventually_ge_atTop 2,
      hloglog_atTop.eventually_gt_atTop 0, hG_comp, hquot_up] with n hn1 hmax2 hll_pos hGu hQu
    have hlogm_pos : 0 < Real.log (maxLocalTime s n : ℝ) :=
      Real.log_pos (by exact_mod_cast hmax2)
    have hfav_le : (favoriteSiteCount s n : ℝ) ≤ (maxFavAtLevel (maxLocalTime s n) s : ℝ) := by
      exact_mod_cast favoriteSiteCount_le_maxFavAtLevel_maxLocalTime hn1 hne
    calc (favoriteSiteCount s n : ℝ) / Real.log (Real.log (n : ℝ))
        ≤ (maxFavAtLevel (maxLocalTime s n) s : ℝ) / Real.log (Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hfav_le hll_pos.le
      _ = ((maxFavAtLevel (maxLocalTime s n) s : ℝ) / Real.log (maxLocalTime s n : ℝ)) *
            (Real.log (maxLocalTime s n : ℝ) / Real.log (Real.log (n : ℝ))) := by
          field_simp [hlogm_pos.ne', hll_pos.ne']
      _ ≤ (thetaParam p + δ) * (1 + δ) :=
          mul_le_mul hGu hQu (div_nonneg hlogm_pos.le hll_pos.le) (by linarith)
      _ ≤ thetaParam p + ε := hδ_prod
  · set δ : ℝ := min (min (1 / 2) (thetaParam p / 2)) (ε / (thetaParam p + 1))
    have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_θ : δ ≤ thetaParam p / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_prod : thetaParam p - ε ≤ (thetaParam p - δ) * (1 - δ) := by
      have h1 : δ * (thetaParam p + 1) ≤ ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < thetaParam p + 1)).mp (min_le_right _ _)
      nlinarith [sq_nonneg δ]
    have hquot_low : ∀ᶠ n : ℕ in atTop,
        1 - δ ≤ Real.log (maxLocalTime s n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      hlog_quot.eventually (Ici_mem_nhds (by linarith))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hquot_low.and (hloglog_atTop.eventually_gt_atTop 0))
    rw [frequently_atTop]
    intro N
    obtain ⟨m, hm_ge, hGm⟩ := (frequently_atTop.mp (hG_low δ hδ_pos)) (max (max N N₁) 2)
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
    obtain ⟨n, hmn, hfav_eq, hmax_eq⟩ :=
      exists_time_favoriteSiteCount_eq_maxFavAtLevel (by omega : 1 ≤ m) hne
    have hnN : N ≤ n := le_trans (le_trans (le_max_left N N₁) (le_max_left _ _)) (hm_ge.trans hmn)
    have hnN₁ : N₁ ≤ n :=
      le_trans (le_trans (le_max_right N N₁) (le_max_left _ _)) (hm_ge.trans hmn)
    obtain ⟨hQn, hll_pos⟩ := hN₁ n hnN₁
    rw [hmax_eq] at hQn
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    refine ⟨n, hnN, ?_⟩
    calc thetaParam p - ε
        ≤ (thetaParam p - δ) * (1 - δ) := hδ_prod
      _ ≤ ((maxFavAtLevel m s : ℝ) / Real.log (m : ℝ)) *
            (Real.log (m : ℝ) / Real.log (Real.log (n : ℝ))) :=
          mul_le_mul hGm hQn (by linarith) (div_nonneg (Nat.cast_nonneg _) hlogm_pos.le)
      _ = (favoriteSiteCount s n : ℝ) / Real.log (Real.log (n : ℝ)) := by
          rw [hfav_eq]; field_simp [hlogm_pos.ne', hll_pos.ne']

/-- **Theorem 1.2 on any i.i.d. partial-sum walk** (`thm:1.2`, `Hu-Song-Zhou-11-4.tex:108-113`):
for any realization `IsAsymmetricSimpleRandomWalk P p 0 X S` on a probability space
$(\Omega, \mathbf{P})$ with $1 / 2 < p < 1$, almost surely
$$\limsup_{n \to \infty} \frac{\#\mathcal{K}(n)}{\log \log n} = -\frac{1}{\log(1 - 2q)}.$$ -/
theorem IsAsymmetricSimpleRandomWalk.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {X S : ℕ → Ω → ℤ}
    (h : IsAsymmetricSimpleRandomWalk P p 0 X S) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦
        (favoriteSiteCount (fun k ↦ S k ω) n : ℝ) / Real.log (Real.log (n : ℝ))) atTop =
        -1 / Real.log (1 - 2 * qParam p) :=
  ae_of_ae_map h.hasLaw_walkLaw.aemeasurable <| by
    rw [h.hasLaw_walkLaw.map_eq]
    exact Papers.arxiv_2511_02316.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae hp hp1

/-! ### 3. Intended-Domain Non-Vacuity Realizations -/

/-- Canonical i.i.d. Bernoulli product measure on step sequences $\mathbb{N} \to \mathbb{Z}$. -/
def canonicalStepMeasure (p : unitInterval) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℤ) (-1 : ℤ) p)

theorem canonicalStepMeasure_def (p : unitInterval) :
    canonicalStepMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℤ) (-1 : ℤ) p) := by rfl

instance instIsProbabilityMeasureCanonicalStepMeasure (p : unitInterval) :
    IsProbabilityMeasure (canonicalStepMeasure p) := by
  rw [canonicalStepMeasure_def]; infer_instance

/-- The coordinate projections and partial sums on `canonicalStepMeasure p` form a genuine
realization of `IsAsymmetricSimpleRandomWalk` for every $p \in [0, 1]$ and starting site $x$. -/
theorem canonicalRealization_isAsymmetricSimpleRandomWalk (p : unitInterval) (x : ℤ) :
    IsAsymmetricSimpleRandomWalk (canonicalStepMeasure p) p x
      (fun n ω ↦ ω n) (fun n ω ↦ x + ∑ i ∈ Finset.range n, ω i) where
  measurable_step n := measurable_pi_apply n
  indep_step := by
    rw [canonicalStepMeasure_def]
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  hasLaw_step n := by
    rw [canonicalStepMeasure_def]
    exact
      { aemeasurable := (measurable_pi_apply n).aemeasurable
        map_eq := Measure.infinitePi_map_eval
          (μ := fun _ : ℕ ↦ bernoulliMeasure (1 : ℤ) (-1 : ℤ) p) n }
  walk_eq _ _ := rfl

/-- Non-vacuity witness on the intended domain: for $p = 3 / 4 \in (1 / 2, 1)$, the canonical i.i.d.
partial-sum walk satisfies all standing hypotheses of Lemma 2.4, Theorem 1.1, and Theorem 1.2
simultaneously, yielding all three almost-sure conclusions on a non-degenerate probability space. -/
theorem nonvacuity_main_theorems_witness :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let P := canonicalStepMeasure p
    let X : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ ω n
    let S : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ ∑ i ∈ Finset.range n, ω i
    IsProbabilityMeasure P ∧
      1 / 2 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      IsAsymmetricSimpleRandomWalk P p 0 X S ∧
      (∀ r : ℕ, 1 ≤ r →
        ∀ᵐ ω ∂P, ∃ᶠ n in atTop, favoriteSiteCount (fun k ↦ S k ω) n = r) ∧
      (∀ᵐ ω ∂P,
        limsup (fun n : ℕ ↦
          (favoriteSiteCount (fun k ↦ S k ω) n : ℝ) / Real.log (Real.log (n : ℝ))) atTop =
          -1 / Real.log (1 - 2 * qParam p)) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp : 1 / 2 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hwalk : IsAsymmetricSimpleRandomWalk (canonicalStepMeasure p) p 0
      (fun n ω ↦ ω n) (fun n ω ↦ ∑ i ∈ Finset.range n, ω i) := by
    simpa only [zero_add] using canonicalRealization_isAsymmetricSimpleRandomWalk p 0
  exact ⟨inferInstance, hp, hp1, hwalk,
    fun r hr ↦ hwalk.thm_1_1_favoriteSiteCount_eq_frequently_ae hp hp1 hr,
    hwalk.thm_1_2_limsup_favoriteSiteCount_div_log_log_eq_ae hp hp1⟩

end Papers.arxiv_2511_02316
