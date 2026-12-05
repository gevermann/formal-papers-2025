module

public import Papers.arxiv_2506_10354.EasyLower
public import Papers.arxiv_2506_10354.HardLower
public import Papers.arxiv_2506_10354.OptimalRegimes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Suboptimal Regimes and Asymptotic Corollaries for the $\ell_p$-Ball MLE

Establishes Theorem 2 (`thm:cases-where-mle-is-suboptimal`) and Corollaries 2 and 4
(`cor:general-radii-suboptimal`, `cor:n-samples-suboptimal`) characterizing all parameter regimes
in which the Euclidean projection MLE is minimax rate-suboptimal, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.10354».thm_cases_where_mle_is_suboptimal_i`,
  `Papers.«arxiv-2506.10354».thm_cases_where_mle_is_suboptimal_ii`,
  `Papers.«arxiv-2506.10354».thm_cases_where_mle_is_suboptimal_ii_excess`
- `Papers.«arxiv-2506.10354».cor_general_radii_suboptimal_i`,
  `Papers.«arxiv-2506.10354».cor_general_radii_suboptimal_ii`,
  `Papers.«arxiv-2506.10354».cor_general_radii_suboptimal_ii_excess`
- `Papers.«arxiv-2506.10354».cor_n_samples_suboptimal_i`,
  `Papers.«arxiv-2506.10354».cor_n_samples_suboptimal_ii`,
  `Papers.«arxiv-2506.10354».cor_n_samples_suboptimal_ii_excess`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 2.1 (`thm:cases-where-mle-is-suboptimal`),
- Section 3.1 (`cor:general-radii-suboptimal`),
- Section 3.2.2 (`cor:n-samples-suboptimal`),
- Section 4.2 (`sec:proof-main-suboptimal-result`).

## Formalization notes

None.
-/

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2506_10354

public section

/-! ### Private Asymptotic and Risk Helpers -/

private lemma tendsto_min_atTop {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop := by
  rw [Filter.tendsto_atTop] at hf hg ⊢
  intro b
  exact ((hf b).and (hg b)).mono fun x ⟨hx1, hx2⟩ ↦ le_min hx1 hx2

private lemma tendsto_rpow_div_one_add_log_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ u ^ α / (1 + Real.log u)) atTop atTop := by
  have hinv : Tendsto (fun u : ℝ ↦ u ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα
  have hlog : Tendsto (fun u : ℝ ↦ Real.log u / u ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hsum : Tendsto (fun u : ℝ ↦ (1 + Real.log u) / u ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ u ^ (-α) + Real.log u / u ^ α) atTop (𝓝 (0 + 0)) :=
      hinv.add hlog
    rw [add_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    rw [Real.rpow_neg hu.le, ← one_div, ← add_div]
  have hgt : Tendsto (fun u : ℝ ↦ (1 + Real.log u) / u ^ α) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsum
      ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
        div_pos (by linarith [Real.log_pos hu]) (Real.rpow_pos_of_pos (by linarith) α))
  exact hgt.inv_tendsto_nhdsGT_zero.congr fun u ↦ inv_div _ _

private lemma compRatio_lower_of_bounds {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} {σ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hmle_top : mleRisk Θ σ ≠ ⊤) (hmin_pos : 0 < minimaxMSE Θ σ)
    (hlo : ENNReal.ofReal a ≤ mleRisk Θ σ) (hhi : minimaxMSE Θ σ ≤ ENNReal.ofReal b) :
    a / b ≤ mleCompRatio Θ σ := by
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hmin_toReal_pos : 0 < (minimaxMSE Θ σ).toReal :=
    ENNReal.toReal_pos hmin_pos.ne' hmin_top
  have ha_le : a ≤ (mleRisk Θ σ).toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hmle_top).mpr hlo
    rwa [ENNReal.toReal_ofReal ha] at h
  have hmin_le : (minimaxMSE Θ σ).toReal ≤ b := by
    have h := (ENNReal.toReal_le_toReal hmin_top ENNReal.ofReal_ne_top).mpr hhi
    rwa [ENNReal.toReal_ofReal hb.le] at h
  rw [mleCompRatio_def]
  exact div_le_div₀ ENNReal.toReal_nonneg ha_le hmin_toReal_pos hmin_le

private lemma mleRisk_unitLpBall_le_four {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (σ : ℝ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤ ENNReal.ofReal 4 := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have hp_e2 : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  have hsym : symmetral (unitLpBall d (ENNReal.ofReal p)) = unitLpBall d (ENNReal.ofReal p) :=
    unitLpBall_def _ _ ▸ symmetral_lpBall d hp_e1 1
  refine (mleRisk_le_four_mul_setRad_symmetral_sq hcl σ).trans_eq ?_
  rw [hsym, setRad_unitLpBall_of_le_two hd hp0 hp_e2, one_pow, mul_one]

private lemma inv_holderConj_eq (p : ℝ) :
    (holderConjReal p)⁻¹ = (p - 1) / p := by
  rw [holderConjReal_def, inv_div]

private lemma one_sub_inv_eq_inv_holderConj {p : ℝ} (hp : p ≠ 0) :
    1 - p⁻¹ = (holderConjReal p)⁻¹ := by
  rw [holderConjReal_def, inv_div]
  field_simp [hp]

/-! ### Theorem 2: Suboptimal Regimes for the Unit-Ball MLE -/

/-- **Theorem 2, Part (i)** (`thm:cases-where-mle-is-suboptimal`): for fixed $p \in (1, 2)$, if
$\sigma(d) > 0$ eventually satisfies $\sigma(d)^p d \to \infty$ and $\sigma(d)^2 \log d \to 0$,
then $\lim_{d \to \infty} \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma(d)) = \infty$. -/
theorem thm_cases_where_mle_is_suboptimal_i {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {σ : ℕ → ℝ} (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦ (σ d) ^ p * (d : ℝ)) atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (unitLpBall d (ENNReal.ofReal p)) (σ d)) atTop atTop := by
  have hp_pos : 0 < p := by linarith
  have hβ_pos : 0 < 1 - p / 2 := by linarith
  let β : ℝ := 1 - p / 2
  let α : ℝ := (p - 1) / (p * β)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hσ2_zero : Tendsto (fun d : ℕ ↦ (σ d) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun d ↦ sq_nonneg (σ d)) ?_ hσ_hi
    refine (eventually_ge_atTop 3).mono fun d hd3 ↦ ?_
    have hlog1 : 1 ≤ Real.log (d : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        exact hlt.le.trans (by exact_mod_cast hd3))
    exact le_mul_of_one_le_right (sq_nonneg (σ d)) hlog1
  have hσ2_log : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * (1 + Real.log (d : ℝ))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 + (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 (0 + 0)) :=
      hσ2_zero.add hσ_hi
    rw [add_zero] at hsum
    exact hsum.congr (fun d ↦ by ring)
  have hσ2_log_gt : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * (1 + Real.log (d : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ2_log ?_
    filter_upwards [eventually_ge_atTop 2, hσ_pos] with d hd2 hσd
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    exact mul_pos (sq_pos_of_pos hσd) (by linarith)
  have hbranch1 : Tendsto (fun d : ℕ ↦ ((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (-β))
      atTop atTop := by
    have hinv : Tendsto (fun d : ℕ ↦ ((σ d) ^ 2 * (1 + Real.log (d : ℝ)))⁻¹) atTop atTop :=
      hσ2_log_gt.inv_tendsto_nhdsGT_zero
    have hpow := (tendsto_rpow_atTop hβ_pos).comp hinv
    refine hpow.congr' ((eventually_ge_atTop 2).and hσ_pos |>.mono fun d ⟨hd2, hσd⟩ ↦ ?_)
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hpos : 0 < (σ d) ^ 2 * (1 + Real.log (d : ℝ)) := mul_pos (sq_pos_of_pos hσd) (by linarith)
    dsimp [Function.comp_apply]
    rw [Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]
  have hbranch2 : Tendsto
      (fun d : ℕ ↦ (((σ d) ^ p * (d : ℝ)) ^ α / (1 + Real.log ((σ d) ^ p * (d : ℝ)))) ^ β)
      atTop atTop :=
    ((tendsto_rpow_atTop hβ_pos).comp ((tendsto_rpow_div_one_add_log_atTop hα_pos).comp hσ_lo))
  have hmin_atTop := tendsto_min_atTop hbranch1 hbranch2
  have hscaled : Tendsto (fun d : ℕ ↦ ((3 / 409600 : ℝ) / 6) * min
      (((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (-β))
      ((((σ d) ^ p * (d : ℝ)) ^ α / (1 + Real.log ((σ d) ^ p * (d : ℝ)))) ^ β)) atTop atTop :=
    hmin_atTop.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [eventually_ge_atTop 4, hσ_pos, hσ_lo.eventually_ge_atTop 1,
    hσ2_log.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    d hd4 hσd hu1 hhi_half
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hσ2_le1 : (σ d) ^ 2 ≤ 1 := by
    have h1 : 1 ≤ 1 + Real.log (d : ℝ) := by linarith
    have h2 : (σ d) ^ 2 ≤ (σ d) ^ 2 * (1 + Real.log (d : ℝ)) :=
      le_mul_of_one_le_right (sq_nonneg _) h1
    linarith
  have hσ_le1 : σ d ≤ 1 := by nlinarith
  have hσ_rpow_lo : (d : ℝ) ^ (-p⁻¹) ≤ σ d := by
    have h1 : (d : ℝ)⁻¹ ≤ (σ d) ^ p := by
      rw [← one_div, div_le_iff₀ hd_pos]
      exact hu1
    have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hd_pos.le) h1 (inv_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hd_pos.le, neg_one_mul,
      ← Real.rpow_mul hσd.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h2
    exact h2
  have hσ2_lo : (d : ℝ) ^ (-(2 / p)) ≤ (σ d) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _) hσ_rpow_lo 2
    refine hsq.trans_eq' ?_
    rw [← Real.rpow_natCast ((d : ℝ) ^ (-p⁻¹)) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    congr 1; ring
  have hσ2_hi : (σ d) ^ 2 ≤ (1 + Real.log (d : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + Real.log (d : ℝ))]
    linarith
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpe2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp2
  have hmle_lo := mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two hd4 hp1 hp2 hσ_rpow_lo
  have hmin_bounds := eqn_minimax_risk_p_lt_two_mid hd1 hpe0 hpe2 hσd
    (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hσ2_lo) hσ2_hi
  rw [ENNReal.toReal_ofReal hp_pos.le] at hmin_bounds
  let u : ℝ := (σ d) ^ p * (d : ℝ)
  let L : ℝ := Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ p)
  have hL_eq : L = 1 + Real.log u := by
    dsimp [L, u]
    rw [show Real.exp 1 * (d : ℝ) * (σ d) ^ p = Real.exp 1 * ((σ d) ^ p * (d : ℝ)) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hL_ge1 : 1 ≤ L := by rw [hL_eq]; linarith [Real.log_nonneg hu1]
  have hL_le : L ≤ 1 + Real.log (d : ℝ) := by
    dsimp [L]
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hσd p).ne']
    linarith [Real.log_nonpos (Real.rpow_nonneg hσd.le p)
      (Real.rpow_le_one hσd.le hσ_le1 hp_pos.le)]
  have hmle_top : mleRisk (unitLpBall d (ENNReal.ofReal p)) (σ d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mleRisk_unitLpBall_le_four hd1 hp1.le hp2.le (σ d))
  have hM_pos : 0 < ((σ d) ^ 2 * L) ^ β := Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hσd)
    (by linarith)) β
  have hmin_pos : 0 < minimaxMSE (unitLpBall d (ENNReal.ofReal p)) (σ d) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hM_pos)) hmin_bounds.1
  have hcr_ge := compRatio_lower_of_bounds
    (mul_nonneg (by norm_num) (le_min zero_le_one (by positivity)))
    (mul_pos (by norm_num) hM_pos) hmle_top hmin_pos hmle_lo hmin_bounds.2
  have hb1 : (((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (-β)) ≤ 1 / ((σ d) ^ 2 * L) ^ β := by
    have hprod_pos : 0 < (σ d) ^ 2 * L := mul_pos (sq_pos_of_pos hσd) (by linarith)
    have hprod_le : (σ d) ^ 2 * L ≤ (σ d) ^ 2 * (1 + Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hL_le (sq_nonneg _)
    rw [one_div, ← Real.rpow_neg hprod_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (neg_nonpos.mpr hβ_pos.le)
  have hb2 : ((u ^ α / (1 + Real.log u)) ^ β) ≤
      (σ d * (d : ℝ) ^ (holderConjReal p)⁻¹) / ((σ d) ^ 2 * L) ^ β := by
    have hαβ : α * β = (p - 1) / p := by dsimp [α, β]; field_simp [hp_pos.ne', hβ_pos.ne']
    have hnum_eq : u ^ (α * β) * ((σ d) ^ 2) ^ β = σ d * (d : ℝ) ^ (holderConjReal p)⁻¹ := by
      rw [hαβ, inv_holderConj_eq p]
      dsimp [u]
      rw [Real.mul_rpow (Real.rpow_nonneg hσd.le p) hd_pos.le,
        ← Real.rpow_mul hσd.le, show p * ((p - 1) / p) = p - 1 by field_simp [hp_pos.ne'],
        ← Real.rpow_natCast (σ d) 2, ← Real.rpow_mul hσd.le, Nat.cast_ofNat,
        show (2 : ℝ) * β = 2 - p by dsimp [β]; ring,
        mul_right_comm ((σ d) ^ (p - 1)), ← Real.rpow_add hσd,
        show (p - 1) + (2 - p) = 1 by ring, Real.rpow_one]
    have hpow_eq : (u ^ α / (1 + Real.log u)) ^ β = u ^ (α * β) / L ^ β := by
      rw [← hL_eq, Real.div_rpow (Real.rpow_nonneg (by positivity) α) (by linarith),
        ← Real.rpow_mul (by positivity)]
    have hσ2_β_pos : 0 < ((σ d) ^ 2) ^ β := Real.rpow_pos_of_pos (sq_pos_of_pos hσd) β
    have hL_β_pos : 0 < L ^ β := Real.rpow_pos_of_pos (by linarith) β
    refine le_of_eq ?_
    rw [hpow_eq, Real.mul_rpow (sq_nonneg _) (by linarith), ← hnum_eq]
    field_simp [hσ2_β_pos.ne', hL_β_pos.ne']
  have hmin_ratio : min (((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (-β))
      ((u ^ α / (1 + Real.log u)) ^ β) ≤
      min 1 (σ d * (d : ℝ) ^ (holderConjReal p)⁻¹) / ((σ d) ^ 2 * L) ^ β := by
    rw [le_div_iff₀ hM_pos, le_min_iff]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans
        ((le_div_iff₀ hM_pos).mp hb1),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans
        ((le_div_iff₀ hM_pos).mp hb2)⟩
  calc ((3 / 409600 : ℝ) / 6) * min (((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (-β))
        ((u ^ α / (1 + Real.log u)) ^ β)
      ≤ ((3 / 409600 : ℝ) / 6) *
          (min 1 (σ d * (d : ℝ) ^ (holderConjReal p)⁻¹) / ((σ d) ^ 2 * L) ^ β) :=
        mul_le_mul_of_nonneg_left hmin_ratio (by norm_num)
    _ = ((3 / 409600 : ℝ) * min 1 (σ d * (d : ℝ) ^ (holderConjReal p)⁻¹)) /
          (6 * ((σ d) ^ 2 * L) ^ β) := by ring
    _ ≤ mleCompRatio (unitLpBall d (ENNReal.ofReal p)) (σ d) := hcr_ge

/-- **Theorem 2, Part (ii)** (`thm:cases-where-mle-is-suboptimal`): for $d$-dependent exponents
$p(d) \in [\underline{p}(d), B]$ with $B < 2$, if $\sigma(d) > 0$ satisfies
$\sigma(d)^{p(d)} d / (d^{2 - p(d)} (1 - 1/p(d))^{p(d)/2}) \to \infty$ and
$\sigma(d)^2 \log d \to 0$, then
$\lim_{d \to \infty} \mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_{p(d)}^d, \sigma(d)) = \infty$. -/
theorem thm_cases_where_mle_is_suboptimal_ii {p σ : ℕ → ℝ}
    (hp_lo : ∀ᶠ d in atTop, lowerP d ≤ p d)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦
      ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)))
      atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (unitLpBall d (ENNReal.ofReal (p d))) (σ d)) atTop atTop := by
  rcases hp_hi with ⟨B, hB2, hp_leB⟩
  let ε : ℝ := 1 - B / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hσ2_zero : Tendsto (fun d : ℕ ↦ (σ d) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun d ↦ sq_nonneg (σ d)) ?_ hσ_hi
    refine (eventually_ge_atTop 3).mono fun d hd3 ↦ ?_
    have hlog1 : 1 ≤ Real.log (d : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        exact hlt.le.trans (by exact_mod_cast hd3))
    exact le_mul_of_one_le_right (sq_nonneg (σ d)) hlog1
  have hσ2_log : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * (1 + Real.log (d : ℝ))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 + (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 (0 + 0)) :=
      hσ2_zero.add hσ_hi
    rw [add_zero] at hsum
    exact hsum.congr (fun d ↦ by ring)
  have hterm1 : Tendsto (fun d : ℕ ↦ ((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ ε) atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 ε (Or.inr hε_pos.le)).tendsto.comp hσ2_log
    simpa only [Function.comp_def, Real.zero_rpow hε_pos.ne'] using h0
  have hterm2 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 - 2 / B)) atTop (𝓝 0) := by
    rcases le_or_gt B 0 with hB0 | hB_pos
    · have hfalse : False := by
        obtain ⟨d, hd⟩ := (hp_lo.and (hp_leB.and (eventually_ge_atTop 1))).exists
        linarith [one_lt_lowerP hd.2.2, hd.1, hd.2.1]
      exact hfalse.elim
    · have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr ((one_lt_div hB_pos).mpr hB2))).comp
        tendsto_natCast_atTop_atTop
      refine hpow.congr fun d ↦ ?_
      dsimp [Function.comp_apply]
      congr 1; ring
  have hmax : Tendsto (fun d : ℕ ↦
      max (((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ ε) ((d : ℝ) ^ (1 - 2 / B))) atTop (𝓝 0) := by
    simpa only [max_self] using hterm1.max hterm2
  have hctrl_zero : Tendsto (fun d : ℕ ↦ controlFn d (ENNReal.ofReal (p d)) (σ d)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmax
    · filter_upwards [eventually_ge_atTop 1, hp_lo, hσ_pos] with d hd1 hplo hσd
      have hp_pos : 0 < p d := lt_of_lt_of_le (zero_lt_one.trans (one_lt_lowerP hd1)) hplo
      exact (controlFn_pos hd1 (ENNReal.ofReal_pos.mpr hp_pos).ne' hσd).le
    · filter_upwards [eventually_ge_atTop 2, hp_lo, hp_leB, hσ_pos,
        hσ2_log.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        d hd2 hplo hpB hσd hlog_half
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
      have hp2 : p d < 2 := lt_of_le_of_lt hpB hB2
      have hp_pos : 0 < p d := by linarith
      have hpe2 : ENNReal.ofReal (p d) < 2 := by
        rw [← ENNReal.ofReal_ofNat]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp2
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hσ2_le1 : (σ d) ^ 2 ≤ 1 := by
        have h1 : (σ d) ^ 2 ≤ (σ d) ^ 2 * (1 + Real.log (d : ℝ)) :=
          le_mul_of_one_le_right (sq_nonneg _) (by linarith)
        linarith
      have hσ_le1 : σ d ≤ 1 := by nlinarith
      have hhi : (σ d) ^ 2 < (1 + Real.log (d : ℝ))⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by linarith : 0 < 1 + Real.log (d : ℝ))]
        linarith
      by_cases hlo : (σ d) ^ 2 < (d : ℝ) ^ (-(2 / p d))
      · rw [controlFn_low_noise hpe2 hhi (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hlo)]
        refine le_trans ?_ (le_max_right _ _)
        have h1 : (σ d) ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p d) := by
          have hmul := (mul_lt_mul_of_pos_right hlo hd_pos).le
          rwa [show (d : ℝ) ^ (-(2 / p d)) * (d : ℝ) = (d : ℝ) ^ (1 - 2 / p d) by
            rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring] at hmul
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) ?_)
        have hB_pos : 0 < B := lt_of_lt_of_le hp_pos hpB
        have : 2 / B ≤ 2 / p d := div_le_div_of_nonneg_left zero_le_two hp_pos hpB
        linarith
      · push Not at hlo
        rw [controlFn_mid_noise hpe2 (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hlo) hhi,
          ENNReal.toReal_ofReal hp_pos.le]
        refine le_trans ?_ (le_max_left _ _)
        have hL_le : Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ (p d)) ≤ 1 + Real.log (d : ℝ) := by
          rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
            Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hσd (p d)).ne']
          linarith [Real.log_nonpos (Real.rpow_nonneg hσd.le (p d))
            (Real.rpow_le_one hσd.le hσ_le1 hp_pos.le)]
        have hdp_ge1 : 1 ≤ (d : ℝ) * (σ d) ^ (p d) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo
            (by positivity : 0 ≤ p d / 2)
          rw [← Real.rpow_mul hd_pos.le,
            show -(2 / p d) * (p d / 2) = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one,
            ← Real.rpow_natCast (σ d) 2, ← Real.rpow_mul hσd.le, Nat.cast_ofNat,
            show (2 : ℝ) * (p d / 2) = p d by ring] at h1
          exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left h1 hd_pos.le)
        have hL_ge1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ (p d)) := by
          rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
          linarith [Real.log_nonneg hdp_ge1]
        have hu_pos : 0 < (σ d) ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ (p d)) :=
          mul_pos (sq_pos_of_pos hσd) (by linarith)
        have hu_le : (σ d) ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ (p d)) ≤
            (σ d) ^ 2 * (1 + Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (sq_nonneg _)
        have hexp_le : ε ≤ 1 - p d / 2 := by dsimp [ε]; linarith
        calc ((σ d) ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * (σ d) ^ (p d))) ^ (1 - p d / 2)
            ≤ ((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ (1 - p d / 2) :=
              Real.rpow_le_rpow hu_pos.le hu_le (by linarith)
          _ ≤ ((σ d) ^ 2 * (1 + Real.log (d : ℝ))) ^ ε :=
              Real.rpow_le_rpow_of_exponent_ge (mul_pos (sq_pos_of_pos hσd) (by linarith))
                (by linarith) hexp_le
  have hctrl_gt : Tendsto (fun d : ℕ ↦ 6 * controlFn d (ENNReal.ofReal (p d)) (σ d))
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul hctrl_zero) ?_
    filter_upwards [eventually_ge_atTop 1, hp_lo, hσ_pos] with d hd1 hplo hσd
    have hp_pos : 0 < p d := lt_of_lt_of_le (zero_lt_one.trans (one_lt_lowerP hd1)) hplo
    exact mul_pos (by norm_num) (controlFn_pos hd1 (ENNReal.ofReal_pos.mpr hp_pos).ne' hσd)
  have hscaled : Tendsto
      (fun d : ℕ ↦ (1 / 16 : ℝ) / (6 * controlFn d (ENNReal.ofReal (p d)) (σ d)))
      atTop atTop :=
    (hctrl_gt.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16)).congr
      fun d ↦ by rw [Pi.inv_apply, ← div_eq_mul_inv]
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [eventually_ge_atTop 45, hp_lo, hp_leB, hσ_pos,
    hσ_lo.eventually_ge_atTop 100] with d hd45 hplo hpB hσd hA
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
  have hp2 : p d < 2 := lt_of_le_of_lt hpB hB2
  have hp_pos : 0 < p d := by linarith
  have hq_pos : 0 < holderConjReal (p d) := holderConjReal_pos hp1
  have hpe0 : ENNReal.ofReal (p d) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hd_pow : (d : ℝ) / (d : ℝ) ^ (2 - p d) = (d : ℝ) ^ (p d - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_one_add' hd_pos.le (by linarith)]
    congr 1; ring
  have hA_eq :
      ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)) =
        (σ d * Real.sqrt (holderConjReal (p d)) * (d : ℝ) ^ (holderConjReal (p d))⁻¹) ^ (p d) := by
    rw [show ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)) =
        (σ d) ^ (p d) * ((d : ℝ) / (d : ℝ) ^ (2 - p d)) *
          ((1 - (p d)⁻¹) ^ (p d / 2))⁻¹ by ring,
      hd_pow, one_sub_inv_eq_inv_holderConj hp_pos.ne', Real.inv_rpow hq_pos.le, inv_inv,
      Real.mul_rpow (mul_nonneg hσd.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hd_pos.le _),
      Real.mul_rpow hσd.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hd_pos.le, inv_holderConj_eq (p d),
      show (1 / 2 : ℝ) * p d = p d / 2 by ring,
      show (p d - 1) / p d * p d = p d - 1 by field_simp [hp_pos.ne']]
    ring
  have hσ_easy :
      10 / (Real.sqrt (holderConjReal (p d)) * (d : ℝ) ^ (holderConjReal (p d))⁻¹) ≤ σ d := by
    have hbase_nn :
        0 ≤ σ d * Real.sqrt (holderConjReal (p d)) * (d : ℝ) ^ (holderConjReal (p d))⁻¹ := by
      positivity
    have hpow := Real.rpow_le_rpow (by norm_num) (hA_eq ▸ hA) (inv_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul hbase_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hpow
    have h10_le : (10 : ℝ) ≤ (100 : ℝ) ^ (p d)⁻¹ := by
      have h10_eq : (10 : ℝ) = (100 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h10_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [one_div]; exact ((inv_lt_inv₀ zero_lt_two hp_pos).mpr hp2).le)
    exact (div_le_iff₀ (by positivity)).mpr (h10_le.trans (hpow.trans_eq (mul_assoc _ _ _)))
  have hmle_lo := mleRisk_unitLpBall_ge_of_lowerP_le hd45 hplo hp2.le hσ_easy
  have hmle_top : mleRisk (unitLpBall d (ENNReal.ofReal (p d))) (σ d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (mleRisk_unitLpBall_le_four hd1 hp1.le hp2.le (σ d))
  have hctrl_pos : 0 < controlFn d (ENNReal.ofReal (p d)) (σ d) :=
    controlFn_pos hd1 hpe0 hσd
  have hmin_pos : 0 < minimaxMSE (unitLpBall d (ENNReal.ofReal (p d))) (σ d) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hctrl_pos))
      (minimaxMSE_unitLpBall_lower hd1 hpe0 hσd)
  have hmin_hi := minimaxMSE_unitLpBall_upper hd1 hpe0 hσd
  exact compRatio_lower_of_bounds (by norm_num) (mul_pos (by norm_num) hctrl_pos) hmle_top
    hmin_pos hmle_lo hmin_hi

/-- **Theorem 2, Part (ii)** (excess form of `thm:cases-where-mle-is-suboptimal` for
$(p(d) - 1) / (\underline{p}(d) - 1) \to \infty$): derives $\underline{p}(d) \le p(d)$
eventually and concludes
$\mathfrak{C}^{\mathsf{MLE}}(\mathsf{B}_{p(d)}^d, \sigma(d)) \to \infty$. -/
theorem thm_cases_where_mle_is_suboptimal_ii_excess {p σ : ℕ → ℝ}
    (hp_excess : Tendsto (fun d : ℕ ↦ (p d - 1) / (lowerP d - 1)) atTop atTop)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦
      ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)))
      atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (unitLpBall d (ENNReal.ofReal (p d))) (σ d)) atTop atTop := by
  refine thm_cases_where_mle_is_suboptimal_ii ?_ hp_hi hσ_pos hσ_lo hσ_hi
  filter_upwards [eventually_ge_atTop 1, hp_excess.eventually_ge_atTop 1] with d hd1 h1
  have hlow_pos : 0 < lowerP d - 1 := by linarith [one_lt_lowerP hd1]
  linarith [(one_le_div hlow_pos).mp h1]

/-! ### Corollaries 2 and 4: General Radii and $n$-Sample Suboptimality -/

/-- **Corollary 2, Part (i)** (`cor:general-radii-suboptimal`): for fixed $p \in (1, 2)$, if
$r(d), \sigma(d) > 0$ satisfy $\sigma(d) d^{1/p} / r(d) \to \infty$ and
$\sigma(d) \sqrt{\log d} / r(d) \to 0$, then
$\lim_{d \to \infty} \mathfrak{C}^{\mathsf{MLE}}(r(d) \mathsf{B}_p^d, \sigma(d)) = \infty$. -/
theorem cor_general_radii_suboptimal_i {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {r σ : ℕ → ℝ}
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦ σ d * (d : ℝ) ^ p⁻¹ / r d) atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ σ d * Real.sqrt (Real.log (d : ℝ)) / r d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (lpBall d (ENNReal.ofReal p) (r d)) (σ d)) atTop atTop := by
  have hp_pos : 0 < p := by linarith
  have hp_e0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1.le
  let σ' : ℕ → ℝ := fun d ↦ σ d / r d
  have hσ'_pos : ∀ᶠ d in atTop, 0 < σ' d :=
    (hr_pos.and hσ_pos).mono fun d ⟨hrd, hσd⟩ ↦ div_pos hσd hrd
  have hσ'_lo : Tendsto (fun d : ℕ ↦ (σ' d) ^ p * (d : ℝ)) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hp_pos).comp hσ_lo
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hr_pos, hσ_pos] with d hd1 hrd hσd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    dsimp [Function.comp_apply, σ']
    rw [div_eq_mul_inv,
      Real.mul_rpow (mul_nonneg hσd.le (Real.rpow_nonneg hd_pos.le _)) (inv_pos.mpr hrd).le,
      Real.mul_rpow hσd.le (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.div_rpow hσd.le hrd.le,
      Real.inv_rpow hrd.le]
    ring
  have hσ'_hi : Tendsto (fun d : ℕ ↦ (σ' d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun d : ℕ ↦ (σ d * Real.sqrt (Real.log (d : ℝ)) / r d) ^ 2)
        atTop (𝓝 (0 ^ 2)) := hσ_hi.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    dsimp [σ']
    rw [div_pow, mul_pow, Real.sq_sqrt hlog_nn, div_pow]
    ring
  have hunit := thm_cases_where_mle_is_suboptimal_i hp1 hp2 hσ'_pos hσ'_lo hσ'_hi
  refine hunit.congr' ?_
  filter_upwards [hr_pos] with d hrd
  have hne : (unitLpBall d (ENNReal.ofReal p)).Nonempty := ⟨0, zero_mem_unitLpBall _⟩
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  have hconv : Convex ℝ (unitLpBall d (ENNReal.ofReal p)) :=
    unitLpBall_def _ _ ▸ convex_lpBall d hp_e1 1
  rw [← smul_unitLpBall_eq hp_e0 hrd, mleCompRatio_smul_of_convex hne hcl hconv hrd (σ d)]

/-- **Corollary 2, Part (ii)** (`cor:general-radii-suboptimal`): for $d$-dependent $p(d)$ with
$p(d) \in [\underline{p}(d), B]$, $B < 2$, if
$\sigma(d) d^{1/p(d)} / (r(d) d^{2/p(d) - 1} \sqrt{1 - 1/p(d)}) \to \infty$ and
$\sigma(d) \sqrt{\log d} / r(d) \to 0$, then
$\lim_{d \to \infty} \mathfrak{C}^{\mathsf{MLE}}(r(d) \mathsf{B}_{p(d)}^d, \sigma(d)) = \infty$. -/
theorem cor_general_radii_suboptimal_ii {p r σ : ℕ → ℝ}
    (hp_lo : ∀ᶠ d in atTop, lowerP d ≤ p d)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦
      σ d * (d : ℝ) ^ (p d)⁻¹ /
        (r d * (d : ℝ) ^ (2 / p d - 1) * Real.sqrt (1 - (p d)⁻¹))) atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ σ d * Real.sqrt (Real.log (d : ℝ)) / r d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (lpBall d (ENNReal.ofReal (p d)) (r d)) (σ d))
      atTop atTop := by
  rcases hp_hi with ⟨B, hB2, hp_leB⟩
  let σ' : ℕ → ℝ := fun d ↦ σ d / r d
  have hσ'_pos : ∀ᶠ d in atTop, 0 < σ' d :=
    (hr_pos.and hσ_pos).mono fun d ⟨hrd, hσd⟩ ↦ div_pos hσd hrd
  have hσ'_lo : Tendsto (fun d : ℕ ↦
      ((σ' d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)))
      atTop atTop := by
    let X : ℕ → ℝ := fun d ↦
      σ d * (d : ℝ) ^ (p d)⁻¹ / (r d * (d : ℝ) ^ (2 / p d - 1) * Real.sqrt (1 - (p d)⁻¹))
    refine tendsto_atTop_mono' atTop ?_ hσ_lo
    filter_upwards [eventually_ge_atTop 1, hp_lo, hp_leB, hr_pos, hσ_pos,
      hσ_lo.eventually_ge_atTop 1] with d hd1 hplo hpB hrd hσd hX1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
    have hp_pos : 0 < p d := by linarith
    have h1p_pos : 0 < 1 - (p d)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
    have hX_le : X d ≤ (X d) ^ (p d) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hp1.le
    refine hX_le.trans_eq ?_
    dsimp [X, σ']
    rw [Real.div_rpow (mul_nonneg hσd.le (Real.rpow_nonneg hd_pos.le _)) (by positivity),
      Real.mul_rpow hσd.le (Real.rpow_nonneg hd_pos.le _),
      Real.mul_rpow (mul_nonneg hrd.le (Real.rpow_nonneg hd_pos.le _)) (Real.sqrt_nonneg _),
      Real.mul_rpow hrd.le (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
      show (2 / p d - 1) * p d = 2 - p d by field_simp [hp_pos.ne'],
      Real.sqrt_eq_rpow, ← Real.rpow_mul h1p_pos.le,
      show (1 / 2 : ℝ) * p d = p d / 2 by ring,
      Real.div_rpow hσd.le hrd.le]
    have hrd_ne : r d ^ p d ≠ 0 := (Real.rpow_pos_of_pos hrd _).ne'
    have hd2p_ne : (d : ℝ) ^ (2 - p d) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have h1p_ne : (1 - (p d)⁻¹) ^ (p d / 2) ≠ 0 := (Real.rpow_pos_of_pos h1p_pos _).ne'
    field_simp [hrd_ne, hd2p_ne, h1p_ne]
  have hσ'_hi : Tendsto (fun d : ℕ ↦ (σ' d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun d : ℕ ↦ (σ d * Real.sqrt (Real.log (d : ℝ)) / r d) ^ 2)
        atTop (𝓝 (0 ^ 2)) := hσ_hi.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    dsimp [σ']
    rw [div_pow, mul_pow, Real.sq_sqrt hlog_nn, div_pow]
    ring
  have hunit := thm_cases_where_mle_is_suboptimal_ii hp_lo ⟨B, hB2, hp_leB⟩ hσ'_pos hσ'_lo hσ'_hi
  refine hunit.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp_lo, hr_pos] with d hd1 hplo hrd
  have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
  have hp_e0 : ENNReal.ofReal (p d) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p d) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1.le
  have hne : (unitLpBall d (ENNReal.ofReal (p d))).Nonempty := ⟨0, zero_mem_unitLpBall _⟩
  have hcl : IsClosed (unitLpBall d (ENNReal.ofReal (p d))) :=
    unitLpBall_def _ _ ▸ isClosed_lpBall d (ENNReal.ofReal (p d)) 1
  have hconv : Convex ℝ (unitLpBall d (ENNReal.ofReal (p d))) :=
    unitLpBall_def _ _ ▸ convex_lpBall d hp_e1 1
  rw [← smul_unitLpBall_eq hp_e0 hrd, mleCompRatio_smul_of_convex hne hcl hconv hrd (σ d)]

/-- **Corollary 2, Part (ii)** (excess form): replaces `lowerP d ≤ p d` with
`(p d - 1) / (lowerP d - 1) → atTop`. -/
theorem cor_general_radii_suboptimal_ii_excess {p r σ : ℕ → ℝ}
    (hp_excess : Tendsto (fun d : ℕ ↦ (p d - 1) / (lowerP d - 1)) atTop atTop)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hσ_pos : ∀ᶠ d in atTop, 0 < σ d)
    (hσ_lo : Tendsto (fun d : ℕ ↦
      σ d * (d : ℝ) ^ (p d)⁻¹ /
        (r d * (d : ℝ) ^ (2 / p d - 1) * Real.sqrt (1 - (p d)⁻¹))) atTop atTop)
    (hσ_hi : Tendsto (fun d : ℕ ↦ σ d * Real.sqrt (Real.log (d : ℝ)) / r d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ mleCompRatio (lpBall d (ENNReal.ofReal (p d)) (r d)) (σ d))
      atTop atTop := by
  refine cor_general_radii_suboptimal_ii ?_ hp_hi hr_pos hσ_pos hσ_lo hσ_hi
  filter_upwards [eventually_ge_atTop 1, hp_excess.eventually_ge_atTop 1] with d hd1 h1
  have hlow_pos : 0 < lowerP d - 1 := by linarith [one_lt_lowerP hd1]
  linarith [(one_le_div hlow_pos).mp h1]

/-- **Corollary 4, Part (i)** (`cor:n-samples-suboptimal`): for fixed $p \in (1, 2)$, if
$n(d) \ge 1$, $r(d), \tau(d) > 0$ satisfy $n(d) \gg (\tau(d)^2 / r(d)^2) \log d$ and
$n(d) \ll (\tau(d)^2 / r(d)^2) d^{2/p}$, then
$\lim_{d \to \infty} \mathfrak{C}_{n(d)}^{\mathsf{MLE}}(r(d) \mathsf{B}_p^d, \tau(d)) = \infty$. -/
theorem cor_n_samples_suboptimal_i {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {n : ℕ → ℕ}
    {r τ : ℕ → ℝ} (hn_pos : ∀ᶠ d in atTop, 1 ≤ n d)
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hτ_pos : ∀ᶠ d in atTop, 0 < τ d)
    (hn_lo : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * Real.log (d : ℝ))) atTop atTop)
    (hn_hi : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * (d : ℝ) ^ (2 / p))) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ nSampleMleCompRatio (n d) (lpBall d (ENNReal.ofReal p) (r d)) (τ d))
      atTop atTop := by
  have hp_pos : 0 < p := by linarith
  let σ : ℕ → ℝ := fun d ↦ τ d / Real.sqrt (n d)
  have hσ_pos : ∀ᶠ d in atTop, 0 < σ d := by
    filter_upwards [hn_pos, hτ_pos] with d hnd hτd
    exact div_pos hτd (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnd))
  have hσ_lo : Tendsto (fun d : ℕ ↦ σ d * (d : ℝ) ^ p⁻¹ / r d) atTop atTop := by
    have hgt : Tendsto (fun d : ℕ ↦
        (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * (d : ℝ) ^ (2 / p))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hn_hi ?_
      filter_upwards [eventually_ge_atTop 1, hn_pos, hr_pos, hτ_pos] with d hd1 hnd hrd hτd
      have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      exact div_pos hn_r
        (mul_pos (div_pos (sq_pos_of_pos hτd) (sq_pos_of_pos hrd)) (Real.rpow_pos_of_pos hd_r _))
    have hsqrt := Real.tendsto_sqrt_atTop.comp hgt.inv_tendsto_nhdsGT_zero
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hn_pos, hr_pos, hτ_pos] with d hd1 hnd hrd hτd
    have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    dsimp [Function.comp_apply, σ]
    rw [inv_div, ← Real.sqrt_sq (by positivity : 0 ≤ τ d / Real.sqrt (n d) * (d : ℝ) ^ p⁻¹ / r d)]
    congr 1
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hn_r.le,
      ← Real.rpow_natCast ((d : ℝ) ^ p⁻¹) 2, ← Real.rpow_mul hd_r.le, Nat.cast_ofNat]
    have hpow : p⁻¹ * (2 : ℝ) = 2 / p := by ring
    rw [hpow]
    field_simp [hrd.ne', hn_r.ne']
  have hσ_hi : Tendsto (fun d : ℕ ↦ σ d * Real.sqrt (Real.log (d : ℝ)) / r d) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hn_lo.inv_tendsto_atTop
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hn_pos, hr_pos, hτ_pos] with d hd1 hnd hrd hτd
    have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    dsimp [Function.comp_apply, σ]
    rw [inv_div, ← Real.sqrt_sq (by positivity : 0 ≤ τ d / Real.sqrt (n d) *
      Real.sqrt (Real.log (d : ℝ)) / r d)]
    congr 1
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hn_r.le, Real.sq_sqrt hlog_nn]
    field_simp [hrd.ne', hn_r.ne']
  have hgen := cor_general_radii_suboptimal_i hp1 hp2 hr_pos hσ_pos hσ_lo hσ_hi
  refine hgen.congr' ?_
  filter_upwards [hn_pos] with d hnd
  rw [nSampleMleCompRatio_eq hnd]

/-- **Corollary 4, Part (ii)** (`cor:n-samples-suboptimal`): for $d$-dependent $p(d)$ with
$p(d) \in [\underline{p}(d), B]$, $B < 2$, if $n(d) \ge 1$, $r(d), \tau(d) > 0$ satisfy
$n(d) \gg (\tau(d)^2 / r(d)^2) \log d$ and
$n(d) \ll (\tau(d)^2 / r(d)^2) d^{2 - 2/p(d)} (1 - 1/p(d))^{-1}$, then
$\lim_{d \to \infty} \mathfrak{C}_{n(d)}^{\mathsf{MLE}}(r(d) \mathsf{B}_{p(d)}^d, \tau(d)) =
\infty$. -/
theorem cor_n_samples_suboptimal_ii {p : ℕ → ℝ} {n : ℕ → ℕ} {r τ : ℕ → ℝ}
    (hp_lo : ∀ᶠ d in atTop, lowerP d ≤ p d)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hn_pos : ∀ᶠ d in atTop, 1 ≤ n d)
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hτ_pos : ∀ᶠ d in atTop, 0 < τ d)
    (hn_lo : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * Real.log (d : ℝ))) atTop atTop)
    (hn_hi : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * (d : ℝ) ^ (2 - 2 / p d) * (1 - (p d)⁻¹)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ nSampleMleCompRatio (n d) (lpBall d (ENNReal.ofReal (p d)) (r d)) (τ d))
      atTop atTop := by
  rcases hp_hi with ⟨B, hB2, hp_leB⟩
  let σ : ℕ → ℝ := fun d ↦ τ d / Real.sqrt (n d)
  have hσ_pos : ∀ᶠ d in atTop, 0 < σ d := by
    filter_upwards [hn_pos, hτ_pos] with d hnd hτd
    exact div_pos hτd (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnd))
  have hσ_lo : Tendsto (fun d : ℕ ↦
      σ d * (d : ℝ) ^ (p d)⁻¹ /
        (r d * (d : ℝ) ^ (2 / p d - 1) * Real.sqrt (1 - (p d)⁻¹))) atTop atTop := by
    have hgt : Tendsto (fun d : ℕ ↦
        (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * (d : ℝ) ^ (2 - 2 / p d) * (1 - (p d)⁻¹)⁻¹))
        atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hn_hi ?_
      filter_upwards [eventually_ge_atTop 1, hp_lo, hn_pos, hr_pos, hτ_pos] with
        d hd1 hplo hnd hrd hτd
      have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
      have h1p : 0 < 1 - (p d)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
      have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      exact div_pos hn_r (mul_pos (mul_pos (div_pos (sq_pos_of_pos hτd) (sq_pos_of_pos hrd))
        (Real.rpow_pos_of_pos hd_r _)) (inv_pos.mpr h1p))
    have hsqrt := Real.tendsto_sqrt_atTop.comp hgt.inv_tendsto_nhdsGT_zero
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hp_lo, hn_pos, hr_pos, hτ_pos] with
      d hd1 hplo hnd hrd hτd
    have hp1 : 1 < p d := lt_of_lt_of_le (one_lt_lowerP hd1) hplo
    have hp_pos : 0 < p d := by linarith
    have h1p_pos : 0 < 1 - (p d)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
    have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    dsimp [Function.comp_apply, σ]
    rw [inv_div, ← Real.sqrt_sq (by positivity : 0 ≤ τ d / Real.sqrt (n d) *
      (d : ℝ) ^ (p d)⁻¹ / (r d * (d : ℝ) ^ (2 / p d - 1) * Real.sqrt (1 - (p d)⁻¹)))]
    congr 1
    rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_r.le,
      Real.sq_sqrt h1p_pos.le, ← Real.rpow_natCast ((d : ℝ) ^ (p d)⁻¹) 2,
      ← Real.rpow_mul hd_r.le, ← Real.rpow_natCast ((d : ℝ) ^ (2 / p d - 1)) 2,
      ← Real.rpow_mul hd_r.le, Nat.cast_ofNat]
    have hd_ratio : (d : ℝ) ^ ((p d)⁻¹ * 2) / (d : ℝ) ^ ((2 / p d - 1) * 2) =
        (d : ℝ) ^ (2 - 2 / p d) := by
      rw [← Real.rpow_sub hd_r]
      congr 1; field_simp [hp_pos.ne']; ring
    have hd1_ne : (d : ℝ) ^ ((2 / p d - 1) * 2) ≠ 0 := (Real.rpow_pos_of_pos hd_r _).ne'
    rw [← hd_ratio]
    field_simp [hrd.ne', hn_r.ne', hd1_ne, h1p_pos.ne']
  have hσ_hi : Tendsto (fun d : ℕ ↦ σ d * Real.sqrt (Real.log (d : ℝ)) / r d) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hn_lo.inv_tendsto_atTop
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hn_pos, hr_pos, hτ_pos] with d hd1 hnd hrd hτd
    have hn_r : (0 : ℝ) < n d := Nat.cast_pos.mpr hnd
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    dsimp [Function.comp_apply, σ]
    rw [inv_div, ← Real.sqrt_sq (by positivity : 0 ≤ τ d / Real.sqrt (n d) *
      Real.sqrt (Real.log (d : ℝ)) / r d)]
    congr 1
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hn_r.le, Real.sq_sqrt hlog_nn]
    field_simp [hrd.ne', hn_r.ne']
  have hgen := cor_general_radii_suboptimal_ii hp_lo ⟨B, hB2, hp_leB⟩ hr_pos hσ_pos hσ_lo hσ_hi
  refine hgen.congr' ?_
  filter_upwards [hn_pos] with d hnd
  rw [nSampleMleCompRatio_eq hnd]

/-- **Corollary 4, Part (ii)** (excess form): replaces `lowerP d ≤ p d` with
`(p d - 1) / (lowerP d - 1) → atTop`. -/
theorem cor_n_samples_suboptimal_ii_excess {p : ℕ → ℝ} {n : ℕ → ℕ} {r τ : ℕ → ℝ}
    (hp_excess : Tendsto (fun d : ℕ ↦ (p d - 1) / (lowerP d - 1)) atTop atTop)
    (hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B)
    (hn_pos : ∀ᶠ d in atTop, 1 ≤ n d)
    (hr_pos : ∀ᶠ d in atTop, 0 < r d) (hτ_pos : ∀ᶠ d in atTop, 0 < τ d)
    (hn_lo : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * Real.log (d : ℝ))) atTop atTop)
    (hn_hi : Tendsto (fun d : ℕ ↦
      (n d : ℝ) / (((τ d) ^ 2 / (r d) ^ 2) * (d : ℝ) ^ (2 - 2 / p d) * (1 - (p d)⁻¹)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ nSampleMleCompRatio (n d) (lpBall d (ENNReal.ofReal (p d)) (r d)) (τ d))
      atTop atTop := by
  refine cor_n_samples_suboptimal_ii ?_ hp_hi hn_pos hr_pos hτ_pos hn_lo hn_hi
  filter_upwards [eventually_ge_atTop 1, hp_excess.eventually_ge_atTop 1] with d hd1 h1
  have hlow_pos : 0 < lowerP d - 1 := by linarith [one_lt_lowerP hd1]
  linarith [(one_le_div hlow_pos).mp h1]

end

end Papers.arxiv_2506_10354
