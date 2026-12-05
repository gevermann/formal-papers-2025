module

public import Papers.arxiv_2506_10354.SuboptimalRegimes
public import Papers.arxiv_2506_10354.VarianceBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Examples and Joint Non-Vacuity Witnesses for `arXiv:2506.10354`

Establishes Examples 1 and 2 (`ex:log-subopt`, `ex:poly-subopt`) and joint non-vacuity
witnesses for Theorem 1, Theorem 2, Propositions 1–3, and Examples 1–2 under standard Lean
axioms, re-exporting all Theorem 2 and Corollaries 2 and 4 results from `SuboptimalRegimes`.

## Main declarations

- `Papers.«arxiv-2506.10354».example_log_suboptimality`,
  `Papers.«arxiv-2506.10354».example_poly_suboptimality`
- `Papers.«arxiv-2506.10354».nonvacuity_thm_cases_where_mle_is_optimal`,
  `Papers.«arxiv-2506.10354».nonvacuity_thm_cases_where_mle_is_suboptimal`,
  `Papers.«arxiv-2506.10354».nonvacuity_prop_easy_lower`,
  `Papers.«arxiv-2506.10354».nonvacuity_prop_hard_lower`,
  `Papers.«arxiv-2506.10354».nonvacuity_prop_variance_bound`,
  `Papers.«arxiv-2506.10354».nonvacuity_example_log_suboptimality`,
  `Papers.«arxiv-2506.10354».nonvacuity_example_poly_suboptimality`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 3.2.2 (`ex:log-subopt`, `ex:poly-subopt`),
- Joint non-vacuity checks for Theorem 1, Theorem 2, Propositions 1–3, and Examples 1–2.
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2506_10354

open Convex (lpNorm_neg)

public section

/-! ### Private Asymptotic and Risk Helpers -/

private lemma tendsto_rpow_div_log_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ u ^ α / Real.log u) atTop atTop := by
  have hlog : Tendsto (fun u : ℝ ↦ Real.log u / u ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hgt : Tendsto (fun u : ℝ ↦ Real.log u / u ^ α) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog
      ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
        div_pos (Real.log_pos hu) (Real.rpow_pos_of_pos (by linarith) α))
  exact hgt.inv_tendsto_nhdsGT_zero.congr fun u ↦ inv_div _ _

private lemma tendsto_exp_div_rpow_atTop (s : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp x / x ^ s) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ s / Real.exp x) atTop (𝓝 0) :=
    (isLittleO_rpow_exp_atTop s).tendsto_div_nhds_zero
  have hgt : Tendsto (fun x : ℝ ↦ x ^ s / Real.exp x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        div_pos (Real.rpow_pos_of_pos hx s) (Real.exp_pos x))
  exact hgt.inv_tendsto_nhdsGT_zero.congr fun x ↦ inv_div _ _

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

private lemma compRatio_upper_of_bounds {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} {σ a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hmle_top : mleRisk Θ σ ≠ ⊤)
    (hlo : ENNReal.ofReal a ≤ minimaxMSE Θ σ) (hhi : mleRisk Θ σ ≤ ENNReal.ofReal b) :
    mleCompRatio Θ σ ≤ b / a := by
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ :=
    ne_top_of_le_ne_top hmle_top (minimaxMSE_le_mleRisk Θ σ)
  have ha_le : a ≤ (minimaxMSE Θ σ).toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hmin_top).mpr hlo
    rwa [ENNReal.toReal_ofReal ha.le] at h
  have hb_ge : (mleRisk Θ σ).toReal ≤ b := by
    have h := (ENNReal.toReal_le_toReal hmle_top ENNReal.ofReal_ne_top).mpr hhi
    rwa [ENNReal.toReal_ofReal hb] at h
  rw [mleCompRatio_def]
  exact div_le_div₀ hb hb_ge ha ha_le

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

private lemma nSampleMinimaxMSE_unitLpBall_mid_bounds {n d : ℕ} (hn1 : 1 ≤ n) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1log_lt_n : 1 + Real.log (d : ℝ) < (n : ℝ))
    (hn_lt_d2p : (n : ℝ) < (d : ℝ) ^ (2 / p))
    {A : ℝ} (hA : 0 < A)
    (hL_lo : (1 / 2 : ℝ) * A ≤ Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)))
    (hL_hi : Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) ≤ 2 * A) :
    ENNReal.ofReal ((1 / 868 : ℝ) * (1 / 2 : ℝ) ^ (1 - p / 2) *
        (A / (n : ℝ)) ^ (1 - p / 2)) ≤
        nSampleMinimaxMSE n (unitLpBall d (ENNReal.ofReal p)) 1 ∧
      nSampleMinimaxMSE n (unitLpBall d (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 - p / 2) * (A / (n : ℝ)) ^ (1 - p / 2)) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpe2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp2
  have hmin := eqn_minimax_risk_n_obs_lt_two hn1 hd1 hpe0 hpe2 zero_lt_one zero_lt_one
  rw [ENNReal.toReal_ofReal hp0.le] at hmin
  simp only [one_pow, div_one, one_mul, mul_one, ← unitLpBall_def] at hmin
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1log_lt_n.not_ge,
    ite_eq_left_iff.mpr fun h ↦ absurd hn_lt_d2p h, one_div] at hmin
  have hL_nn : 0 ≤ Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) :=
    le_trans (by positivity) hL_lo
  have hL_lo' : (1 / 2 : ℝ) * (A / (n : ℝ)) ≤
      (n : ℝ)⁻¹ * Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) := by
    calc (1 / 2 : ℝ) * (A / (n : ℝ)) = (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * A) := by ring
      _ ≤ (n : ℝ)⁻¹ * Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hL_lo (inv_nonneg.mpr hn_r.le)
  have hL_hi' : (n : ℝ)⁻¹ * Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) ≤
      2 * (A / (n : ℝ)) := by
    calc (n : ℝ)⁻¹ * Real.log (Real.exp 1 * (d : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2))
        ≤ (n : ℝ)⁻¹ * (2 * A) := mul_le_mul_of_nonneg_left hL_hi (inv_nonneg.mpr hn_r.le)
      _ = 2 * (A / (n : ℝ)) := by ring
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hmin.1,
      hmin.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [show (1 / 868 : ℝ) = (868 : ℝ)⁻¹ by norm_num, mul_assoc ((868 : ℝ)⁻¹),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg hA.le hn_r.le)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (by norm_num) (div_nonneg hA.le hn_r.le)) hL_lo'
        (by linarith : 0 ≤ 1 - p / 2)) (by norm_num)
  · rw [mul_assoc (6 : ℝ),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hA.le hn_r.le)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn_r.le) hL_nn) hL_hi'
        (by linarith : 0 ≤ 1 - p / 2)) (by norm_num)

/-! ### Examples 1 and 2: Logarithmic and Polynomial Suboptimality Rates -/

/-- **Example 1 (`ex:log-subopt`)**: for $\delta \in (0, 1)$, $p = 1 + \delta$,
$d(n) = \lfloor n^{p/2} \log n \rfloor_+$, and $r = \tau = 1$,
1. $\mathcal{M}_n(\mathsf{B}_p^{d(n)}, 1) \asymp (\frac{\log\log n}{n})^{(1-\delta)/2}$,
2. $\mathcal{R}_n^{\mathsf{MLE}}(\mathsf{B}_p^{d(n)}, 1) \asymp
   (\log n)^{\delta / (1 + \delta)} / n^{(1-\delta)/2}$,
3. $\mathfrak{C}_n^{\mathsf{MLE}}(\mathsf{B}_p^{d(n)}, 1) \asymp
   (\log n)^{\delta / (1 + \delta)} / (\log\log n)^{(1-\delta)/2} \to \infty$. -/
theorem example_log_suboptimality {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let p : ℝ := 1 + δ
    let d : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (p / 2) * Real.log (n : ℝ)⌋₊
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c₁ * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 - δ) / 2)) ≤
        nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (c₂ * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 - δ) / 2))) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c₁ * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2))) ≤
        nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (c₂ * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2)))) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      c₁ * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
          (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2)) ≤
        nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        c₂ * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
          (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2))) ∧
    Tendsto (fun n : ℕ ↦ nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1)
      atTop atTop := by
  intro p d
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have h1p_eq : 1 - p / 2 = (1 - δ) / 2 := by dsimp [p]; ring
  have hq_inv : (holderConjReal p)⁻¹ = δ / (1 + δ) := by
    rw [inv_holderConj_eq p]; dsimp [p]; ring
  have hq_pos : 0 < holderConjReal p := holderConjReal_pos hp1
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hx_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p / 2) * Real.log (n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : 0 < p / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ hlog_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hlogn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_one] using h
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 2 * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hinv.add (hlogn.const_mul 2)
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    field_simp [hn_r.ne']
  have hdiv_zero : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦
        (Real.log (n : ℝ) / (n : ℝ) ^ ((1 - δ) / (2 * (δ / (1 + δ))))) ^ (δ / (1 + δ)))
        atTop (𝓝 (0 ^ (δ / (1 + δ)))) := by
      have hdiv_n : Tendsto (fun n : ℕ ↦
          Real.log (n : ℝ) / (n : ℝ) ^ ((1 - δ) / (2 * (δ / (1 + δ))))) atTop (𝓝 0) := by
        have hlt := ((isLittleO_log_rpow_atTop (r := (1 - δ) / (2 * (δ / (1 + δ))))
          (by positivity)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def] using hlt
      exact (Real.continuousAt_rpow_const 0 (δ / (1 + δ)) (Or.inr (by positivity))).tendsto.comp
        hdiv_n
    rw [Real.zero_rpow (by positivity)] at hpow
    refine hpow.congr' ((eventually_ge_atTop 2).mono fun n hn2 ↦ ?_)
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp [Function.comp_apply]
    rw [Real.div_rpow hlog_nn (Real.rpow_nonneg hn_r.le _), ← Real.rpow_mul hn_r.le]
    congr 2; field_simp [hδ0.ne', (by linarith : (1 + δ) ≠ 0)]
  let cm1 : ℝ := (1 / 868 : ℝ) * (1 / 2 : ℝ) ^ ((1 - δ) / 2)
  let cm2 : ℝ := 6 * (2 : ℝ) ^ ((1 - δ) / 2)
  let ce1 : ℝ := (3 / 409600 : ℝ) * (1 / 2 : ℝ) ^ (δ / (1 + δ))
  let ce2 : ℝ := 12 * Real.sqrt (holderConjReal p)
  have hcm1_pos : 0 < cm1 := by positivity
  have hcm2_pos : 0 < cm2 := by positivity
  have hce1_pos : 0 < ce1 := by positivity
  have hce2_pos : 0 < ce2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr hq_pos)
  have hev_all : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (cm1 * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 - δ) / 2)) ≤
        nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (cm2 * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 - δ) / 2)) ∧
      ENNReal.ofReal (ce1 * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2))) ≤
        nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (ce2 * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
          (n : ℝ) ^ ((1 - δ) / 2))) := by
    filter_upwards [eventually_ge_atTop 4, hx_atTop.eventually_ge_atTop 90,
      hlog_atTop.eventually_ge_atTop 4, hloglog_atTop.eventually_ge_atTop 2,
      hlog_div_n.eventually (eventually_lt_nhds zero_lt_one),
      hdiv_zero.eventually (eventually_le_nhds zero_lt_one)] with
      n hn4 hx90 hlog4 hloglog2 hlt1 hdiv1
    have hn1 : 1 ≤ n := by omega
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hd_lo : (n : ℝ) ^ (p / 2) * Real.log (n : ℝ) / 2 ≤ (d n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ))
      change _ ≤ (d n : ℝ)
      linarith
    have hd_hi : (d n : ℝ) ≤ (n : ℝ) ^ (p / 2) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hd45 : 45 ≤ d n := by
      have h45 : (45 : ℝ) ≤ (d n : ℝ) := by linarith
      exact_mod_cast h45
    have hd1 : 1 ≤ d n := by omega
    have hd_r : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
    have h1log_lt_n : 1 + Real.log (d n : ℝ) < (n : ℝ) := by
      have hlog_d_le : Real.log (d n : ℝ) ≤
          (p / 2) * Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) := by
        calc Real.log (d n : ℝ) ≤ Real.log ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ)) :=
              Real.log_le_log hd_r hd_hi
          _ = (p / 2) * Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) := by
              rw [Real.log_mul (Real.rpow_pos_of_pos hn_r _).ne' hlog_pos.ne', Real.log_rpow hn_r]
      have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hlog_pos (Real.log_le_sub_one_of_pos hn_r |>.trans (by linarith))
      have hbound : 1 + Real.log (d n : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) := by nlinarith
      have hlt_n : 1 + 2 * Real.log (n : ℝ) < (n : ℝ) := (div_lt_one hn_r).mp hlt1
      linarith
    have hn_lt_d2p : (n : ℝ) < (d n : ℝ) ^ (2 / p) := by
      have hnp2_lt : (n : ℝ) ^ (p / 2) < (d n : ℝ) := by
        nlinarith [Real.rpow_pos_of_pos hn_r (p / 2)]
      have hpow :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hn_r.le _) hnp2_lt (by positivity : 0 < 2 / p)
      rwa [← Real.rpow_mul hn_r.le, show (p / 2) * (2 / p) = 1 by field_simp [hp_pos.ne'],
        Real.rpow_one] at hpow
    have hlog_arg_lo : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) := by
      have hprod_lo : Real.exp 1 * ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ) / 2) *
          ((n : ℝ)⁻¹) ^ (p / 2) = (Real.exp 1 / 2) * Real.log (n : ℝ) := by
        rw [Real.inv_rpow hn_r.le]
        have hnp_ne : (n : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_r _).ne'
        field_simp [hnp_ne]
      have h_ge : Real.log (n : ℝ) ≤ Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        calc Real.log (n : ℝ) ≤ (Real.exp 1 / 2) * Real.log (n : ℝ) := by nlinarith
          _ = Real.exp 1 * ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ) / 2) *
                ((n : ℝ)⁻¹) ^ (p / 2) := hprod_lo.symm
          _ ≤ Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) := by gcongr
      have hll_le : Real.log (Real.log (n : ℝ)) ≤
          Real.log (Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) :=
        Real.log_le_log hlog_pos h_ge
      linarith
    have hlog_arg_hi : Real.log (Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) ≤
        2 * Real.log (Real.log (n : ℝ)) := by
      have hprod_hi : Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) ≤
          Real.exp 1 * Real.log (n : ℝ) := by
        have h1 : Real.exp 1 * ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ)) * ((n : ℝ)⁻¹) ^ (p / 2) =
            Real.exp 1 * Real.log (n : ℝ) := by
          rw [Real.inv_rpow hn_r.le]
          have hnp_ne : (n : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_r _).ne'
          field_simp [hnp_ne]
        calc Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)
            ≤ Real.exp 1 * ((n : ℝ) ^ (p / 2) * Real.log (n : ℝ)) *
                ((n : ℝ)⁻¹) ^ (p / 2) := by gcongr
          _ = Real.exp 1 * Real.log (n : ℝ) := h1
      have hle := Real.log_le_log (by positivity) hprod_hi
      rw [Real.log_mul (Real.exp_pos 1).ne' hlog_pos.ne', Real.log_exp] at hle
      linarith
    have hmin_pair := nSampleMinimaxMSE_unitLpBall_mid_bounds hn1 hd1 hp_pos hp2 h1log_lt_n
      hn_lt_d2p hll_pos hlog_arg_lo hlog_arg_hi
    rw [h1p_eq] at hmin_pair
    let σ : ℝ := 1 / Real.sqrt (n : ℝ)
    have hσ_pos : 0 < σ := div_pos one_pos (Real.sqrt_pos.mpr hn_r)
    have hσ_rpow_lo : (d n : ℝ) ^ (-p⁻¹) ≤ σ := by
      have hnp2 : (n : ℝ) ^ (p / 2) ≤ (d n : ℝ) := by nlinarith [Real.rpow_pos_of_pos hn_r (p / 2)]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn_r.le _) hnp2 (inv_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul hn_r.le, show (p / 2) * p⁻¹ = 1 / 2 by field_simp [hp_pos.ne'],
        ← Real.sqrt_eq_rpow] at hpow
      have hinv := (one_div_le_one_div (Real.rpow_pos_of_pos hd_r _)
        (Real.sqrt_pos.mpr hn_r)).mpr hpow
      rwa [one_div, ← Real.rpow_neg hd_r.le] at hinv
    have hσ_eq : σ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [σ]
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_r.le]
    have hn_comb : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (δ / 2) =
        ((n : ℝ) ^ ((1 - δ) / 2))⁻¹ := by
      rw [← Real.rpow_add hn_r, ← Real.rpow_neg hn_r.le]; congr 1; ring
    have hσ_dq_eq_lo : (1 / 2 : ℝ) ^ (δ / (1 + δ)) *
        ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2)) ≤
        σ * (d n : ℝ) ^ (holderConjReal p)⁻¹ := by
      rw [hq_inv]
      have hpow_d := Real.rpow_le_rpow (by positivity) hd_lo (by positivity : 0 ≤ δ / (1 + δ))
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
        Real.mul_rpow (Real.rpow_nonneg hn_r.le _) hlog_pos.le, ← Real.rpow_mul hn_r.le,
        show (p / 2) * (δ / (1 + δ)) = δ / 2 by dsimp [p]; field_simp [(by linarith : (1 + δ) ≠ 0)]]
        at hpow_d
      calc (1 / 2 : ℝ) ^ (δ / (1 + δ)) *
            ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2))
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (((n : ℝ) ^ (δ / 2) *
              (Real.log (n : ℝ)) ^ (δ / (1 + δ))) * (2⁻¹ : ℝ) ^ (δ / (1 + δ))) := by
            rw [div_eq_mul_inv (Real.log (n : ℝ) ^ _), ← hn_comb, one_div (2 : ℝ)]; ring
        _ ≤ σ * (d n : ℝ) ^ (δ / (1 + δ)) := by
            rw [hσ_eq]; exact mul_le_mul_of_nonneg_left hpow_d (Real.rpow_nonneg hn_r.le _)
    have hσ_dq_eq_hi : σ * (d n : ℝ) ^ (holderConjReal p)⁻¹ ≤
        (Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2) := by
      rw [hq_inv]
      have hpow_d := Real.rpow_le_rpow hd_r.le hd_hi (by positivity : 0 ≤ δ / (1 + δ))
      rw [Real.mul_rpow (Real.rpow_nonneg hn_r.le _) hlog_pos.le, ← Real.rpow_mul hn_r.le,
        show (p / 2) * (δ / (1 + δ)) = δ / 2 by dsimp [p]; field_simp [(by linarith : (1 + δ) ≠ 0)]]
        at hpow_d
      calc σ * (d n : ℝ) ^ (δ / (1 + δ))
          ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (δ / 2) *
              (Real.log (n : ℝ)) ^ (δ / (1 + δ))) := by
            rw [hσ_eq]; exact mul_le_mul_of_nonneg_left hpow_d (Real.rpow_nonneg hn_r.le _)
        _ = (Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2) := by
            rw [div_eq_mul_inv (Real.log (n : ℝ) ^ _), ← hn_comb]; ring
    have hmle_lo_raw := mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two (by omega) hp1 hp2 hσ_rpow_lo
    have hmle_hi_raw := mleRisk_unitLpBall_le_of_one_lt_lt_two hd1 hp1 hp2 hσ_pos
    have hmin1 : min 1 (σ * (d n : ℝ) ^ (holderConjReal p)⁻¹) =
        σ * (d n : ℝ) ^ (holderConjReal p)⁻¹ :=
      min_eq_right (hσ_dq_eq_hi.trans hdiv1)
    have hmle_lo :
        ENNReal.ofReal (ce1 * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2))) ≤
          nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 := by
      rw [nSampleMleRisk_eq hn1]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmle_lo_raw
      rw [hmin1]; dsimp [ce1]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hσ_dq_eq_lo (by norm_num)
    have hmle_hi :
        nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
          ENNReal.ofReal (ce2 * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
            (n : ℝ) ^ ((1 - δ) / 2))) := by
      rw [nSampleMleRisk_eq hn1]
      refine hmle_hi_raw.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmin_le : min 1 (σ * Real.sqrt (holderConjReal p) * (d n : ℝ) ^ (holderConjReal p)⁻¹) ≤
          Real.sqrt (holderConjReal p) * (σ * (d n : ℝ) ^ (holderConjReal p)⁻¹) :=
        (min_le_right _ _).trans_eq (by ring)
      dsimp [ce2]
      calc 12 * min 1 (σ * Real.sqrt (holderConjReal p) * (d n : ℝ) ^ (holderConjReal p)⁻¹)
          ≤ 12 * (Real.sqrt (holderConjReal p) * (σ * (d n : ℝ) ^ (holderConjReal p)⁻¹)) :=
            mul_le_mul_of_nonneg_left hmin_le (by norm_num)
        _ ≤ 12 * Real.sqrt (holderConjReal p) *
              ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) / (n : ℝ) ^ ((1 - δ) / 2)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hσ_dq_eq_hi (Real.sqrt_nonneg _)) (by norm_num)
    exact ⟨hmin_pair.1, hmin_pair.2, hmle_lo, hmle_hi⟩
  have hcr_bounds : ∀ᶠ n : ℕ in atTop,
      (ce1 / cm2) * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
          (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2)) ≤
        nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        (ce2 / cm1) * ((Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
          (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2)) := by
    filter_upwards [eventually_ge_atTop 4, hx_atTop.eventually_ge_atTop 90,
      hlog_atTop.eventually_ge_atTop 4, hloglog_atTop.eventually_ge_atTop 2, hev_all] with
      n hn4 hx90 hlog4 hloglog2 ⟨hmin_lo, hmin_hi, hmle_lo, hmle_hi⟩
    have hn1 : 1 ≤ n := by omega
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hd1 : 1 ≤ d n := by
      by_contra h0
      have hdn0 : d n = 0 := by omega
      have hlt1 : (n : ℝ) ^ (p / 2) * Real.log (n : ℝ) < 1 := Nat.floor_eq_zero.mp hdn0
      linarith
    have hmle_top : mleRisk (unitLpBall (d n) (ENNReal.ofReal p)) (1 / Real.sqrt n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (mleRisk_unitLpBall_le_four hd1 hp1.le hp2.le (1 / Real.sqrt n))
    have hmin_pos : 0 < minimaxMSE (unitLpBall (d n) (ENNReal.ofReal p)) (1 / Real.sqrt n) := by
      rw [← nSampleMinimaxMSE_eq hn1]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hmin_lo
    rw [nSampleMleCompRatio_eq hn1]
    rw [nSampleMinimaxMSE_eq hn1] at hmin_lo hmin_hi
    rw [nSampleMleRisk_eq hn1] at hmle_lo hmle_hi
    have hsplit : (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 - δ) / 2) =
        (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2) / (n : ℝ) ^ ((1 - δ) / 2) :=
      Real.div_rpow hll_pos.le hn_r.le ((1 - δ) / 2)
    have hlo_ratio := compRatio_lower_of_bounds (by positivity) (by positivity) hmle_top hmin_pos
      hmle_lo hmin_hi
    have hhi_ratio := compRatio_upper_of_bounds (by positivity) (by positivity) hmle_top
      hmin_lo hmle_hi
    have hpow_ne : (n : ℝ) ^ ((1 - δ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_r _).ne'
    have hll_ne : (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hll_pos _).ne'
    rw [hsplit] at hlo_ratio hhi_ratio
    exact ⟨(by field_simp [hcm2_pos.ne', hpow_ne, hll_ne] :
        (ce1 / cm2) * _ = _).le.trans hlo_ratio,
      hhi_ratio.trans (by field_simp [hcm1_pos.ne', hpow_ne, hll_ne] :
        _ = (ce2 / cm1) * _).le⟩
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (δ / (1 + δ)) /
      (Real.log (Real.log (n : ℝ))) ^ ((1 - δ) / 2)) atTop atTop := by
    let γ : ℝ := (δ / (1 + δ)) / ((1 - δ) / 2)
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hpow := (tendsto_rpow_atTop (by linarith : 0 < (1 - δ) / 2)).comp
      ((tendsto_rpow_div_log_atTop hγ_pos).comp hlog_atTop)
    refine hpow.congr' ((hlog_atTop.eventually_ge_atTop 4).and
      (hloglog_atTop.eventually_ge_atTop 2) |>.mono fun n ⟨hl4, hll2⟩ ↦ ?_)
    dsimp [Function.comp_apply]
    rw [Real.div_rpow (Real.rpow_nonneg (by linarith) _) (by linarith),
      ← Real.rpow_mul (by linarith)]
    congr 2; dsimp [γ]; field_simp [(by linarith : (1 - δ) ≠ 0)]
  refine ⟨⟨cm1, cm2, hcm1_pos, hcm2_pos, hev_all.mono fun n h ↦ ⟨h.1, h.2.1⟩⟩,
    ⟨ce1, ce2, hce1_pos, hce2_pos, hev_all.mono fun n h ↦ ⟨h.2.2.1, h.2.2.2⟩⟩,
    ⟨ce1 / cm2, ce2 / cm1, div_pos hce1_pos hcm2_pos, div_pos hce2_pos hcm1_pos, hcr_bounds⟩, ?_⟩
  exact tendsto_atTop_mono' atTop (hcr_bounds.mono fun n h ↦ h.1)
    (hdiv_atTop.const_mul_atTop (div_pos hce1_pos hcm2_pos))

/-- **Example 2 (`ex:poly-subopt`)**: for $\delta \in (0, 1)$, $p = 1 + \delta$,
$d(n) = \lfloor \exp(\sqrt{n}) \rfloor_+$, and $r = \tau = 1$,
1. $\mathcal{M}_n(\mathsf{B}_p^{d(n)}, 1) \asymp n^{-(1-\delta)/4}$,
2. $\frac{1}{16} \le \mathcal{R}_n^{\mathsf{MLE}}(\mathsf{B}_p^{d(n)}, 1) \le 4$,
3. $\mathfrak{C}_n^{\mathsf{MLE}}(\mathsf{B}_p^{d(n)}, 1) \gtrsim n^{(1-\delta)/4} \to \infty$. -/
theorem example_poly_suboptimality {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let p : ℝ := 1 + δ
    let d : ℕ → ℕ := fun n ↦ ⌊Real.exp (Real.sqrt (n : ℝ))⌋₊
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c₁ * (n : ℝ) ^ (-((1 - δ) / 4))) ≤
        nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-((1 - δ) / 4)))) ∧
    (∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 / 16 : ℝ) ≤ nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤ ENNReal.ofReal 4) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ ((1 - δ) / 4) ≤
        nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        c₂ * (n : ℝ) ^ ((1 - δ) / 4)) ∧
    Tendsto (fun n : ℕ ↦ nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1)
      atTop atTop := by
  intro p d
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have h1p_eq : 1 - p / 2 = (1 - δ) / 2 := by dsimp [p]; ring
  have hq_pos : 0 < holderConjReal p := holderConjReal_pos hp1
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_atTop : Tendsto (fun n : ℕ ↦ Real.exp (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hsqrt_atTop
  have hexp_div4 : Tendsto (fun n : ℕ ↦ Real.exp (Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ)) ^ 4)
      atTop atTop := (tendsto_exp_div_rpow_atTop 4).comp hsqrt_atTop |>.congr fun n ↦ by
    dsimp [Function.comp_apply]; norm_cast
  have hexp_q_div : Tendsto (fun n : ℕ ↦ Real.exp ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ)) /
      ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ))) atTop atTop := by
    have hcomp := (tendsto_exp_div_rpow_atTop 1).comp
      (hsqrt_atTop.const_mul_atTop (inv_pos.mpr hq_pos))
    exact hcomp.congr fun n ↦ by dsimp [Function.comp_apply]; rw [Real.rpow_one]
  have hlog_div_sqrt : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by dsimp [Function.comp_apply]; rw [Real.sqrt_eq_rpow]
  let cm1 : ℝ := (1 / 868 : ℝ) * (1 / 2 : ℝ) ^ ((1 - δ) / 2)
  let cm2 : ℝ := 6 * (2 : ℝ) ^ ((1 - δ) / 2)
  have hcm1_pos : 0 < cm1 := by positivity
  have hcm2_pos : 0 < cm2 := by positivity
  have hev_all : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (cm1 * (n : ℝ) ^ (-((1 - δ) / 4))) ≤
        nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMinimaxMSE n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        ENNReal.ofReal (cm2 * (n : ℝ) ^ (-((1 - δ) / 4))) ∧
      ENNReal.ofReal (1 / 16 : ℝ) ≤ nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤ ENNReal.ofReal 4 := by
    filter_upwards [eventually_ge_atTop 4, hexp_atTop.eventually_ge_atTop 90,
      hexp_div4.eventually_ge_atTop 3,
      hexp_q_div.eventually_ge_atTop (20 * holderConjReal p),
      hexp_atTop.eventually_ge_atTop (2 * Real.exp (1 / δ)),
      hlog_div_sqrt.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      n hn4 hexp90 hexp4 hexpq hexp_d hlog_q
    have hn1 : 1 ≤ n := by omega
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_r
    have hd_lo : Real.exp (Real.sqrt (n : ℝ)) / 2 ≤ (d n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (Real.exp (Real.sqrt (n : ℝ)))
      change _ ≤ (d n : ℝ)
      linarith
    have hd_hi : (d n : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have hd45 : 45 ≤ d n := by
      have h45 : (45 : ℝ) ≤ (d n : ℝ) := by linarith
      exact_mod_cast h45
    have hd1 : 1 ≤ d n := by omega
    have hd_r : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
    have h1log_lt_n : 1 + Real.log (d n : ℝ) < (n : ℝ) := by
      have hlog_d_le : Real.log (d n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log hd_r hd_hi
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
          rw [Real.sq_sqrt hn_r.le, div_pow]
          have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
      have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have hn_lt_d2p : (n : ℝ) < (d n : ℝ) ^ (2 / p) := by
      have hsqrt4_eq : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_r.le]
      have hn2_lt : (n : ℝ) ^ 2 < (d n : ℝ) := by
        have h1 : 3 * (n : ℝ) ^ 2 ≤ Real.exp (Real.sqrt (n : ℝ)) := by
          rw [← hsqrt4_eq]
          exact (le_div_iff₀ (pow_pos hsqrt_pos 4)).mp hexp4
        have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have hnp2_le : (n : ℝ) ^ (p / 2) ≤ (n : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ^ (p / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        simpa only [Real.rpow_two] using h1
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hn_r.le _) (hnp2_le.trans_lt hn2_lt)
        (by positivity : 0 < 2 / p)
      rwa [← Real.rpow_mul hn_r.le, show (p / 2) * (2 / p) = 1 by field_simp [hp_pos.ne'],
        Real.rpow_one] at hpow
    have hlog_arg_lo : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤
        Real.log (Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have harg_ge : Real.exp (Real.sqrt (n : ℝ)) * ((n : ℝ)⁻¹) ^ (p / 2) ≤
          Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have hlog_ge := Real.log_le_log (by positivity) harg_ge
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.inv_rpow hn_r.le,
        Real.log_inv, Real.log_rpow hn_r, ← Real.inv_rpow hn_r.le] at hlog_ge
      have hlogn_le : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) :=
        (div_le_iff₀ hsqrt_pos).mp hlog_q
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      nlinarith
    have hlog_arg_hi : Real.log (Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)) ≤
        2 * Real.sqrt (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hnp_le1 : ((n : ℝ)⁻¹) ^ (p / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hn1r) (by positivity)
      have harg_le : Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2) ≤
          Real.exp (1 + Real.sqrt (n : ℝ)) := by
        rw [Real.exp_add]
        calc Real.exp 1 * (d n : ℝ) * ((n : ℝ)⁻¹) ^ (p / 2)
            ≤ Real.exp 1 * Real.exp (Real.sqrt (n : ℝ)) * 1 := by gcongr
          _ = Real.exp 1 * Real.exp (Real.sqrt (n : ℝ)) := mul_one _
      have hle := Real.log_le_log (by positivity) harg_le
      rw [Real.log_exp] at hle
      linarith [Real.one_le_sqrt.mpr hn1r]
    have hpow_n_eq : (Real.sqrt (n : ℝ) / (n : ℝ)) ^ ((1 - δ) / 2) =
        (n : ℝ) ^ (-((1 - δ) / 4)) := by
      have heq : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_r]
        congr 1; norm_num
      rw [heq, ← Real.rpow_mul hn_r.le]; congr 1; ring
    have hmin_pair := nSampleMinimaxMSE_unitLpBall_mid_bounds hn1 hd1 hp_pos hp2 h1log_lt_n
      hn_lt_d2p hsqrt_pos hlog_arg_lo hlog_arg_hi
    rw [h1p_eq, hpow_n_eq] at hmin_pair
    let σ : ℝ := 1 / Real.sqrt (n : ℝ)
    have hlow_p : lowerP (d n) ≤ p := by
      have hlog_ge : 1 / δ ≤ Real.log (d n : ℝ) := by
        rw [← Real.log_exp (1 / δ)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
      rw [lowerP_def]
      have h1 : 1 / (Real.log (d n : ℝ) + 1) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hδ0, mul_comm] at hlog_ge
        linarith
      dsimp [p]; linarith
    have hσ_easy : 10 / (Real.sqrt (holderConjReal p) * (d n : ℝ) ^ (holderConjReal p)⁻¹) ≤ σ := by
      have h1 : 20 * Real.sqrt (n : ℝ) ≤ Real.exp ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ)) := by
        have h := (le_div_iff₀ (mul_pos (inv_pos.mpr hq_pos) hsqrt_pos)).mp hexpq
        rwa [show 20 * holderConjReal p * ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ)) =
          20 * Real.sqrt (n : ℝ) by field_simp [hq_pos.ne']] at h
      have hdn_pow : (2 : ℝ) ^ (-(holderConjReal p)⁻¹) *
          Real.exp ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ)) ≤
            (d n : ℝ) ^ (holderConjReal p)⁻¹ := by
        have hpow := Real.rpow_le_rpow (by positivity) hd_lo (inv_nonneg.mpr hq_pos.le)
        rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos _).le (by norm_num),
          ← Real.exp_mul, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          mul_comm (Real.sqrt (n : ℝ)), mul_comm _ ((2 : ℝ) ^ (-(holderConjReal p)⁻¹))] at hpow
        exact hpow
      have h2_ge : (2 : ℝ) ^ (-(holderConjReal p)⁻¹) ≥ 1 / 2 := by
        rw [one_div, ← Real.rpow_neg_one (2 : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hq1 : 1 ≤ holderConjReal p := (one_lt_holderConjReal hp1).le
        linarith [inv_le_one_of_one_le₀ hq1]
      have hsqrt_q : 1 ≤ Real.sqrt (holderConjReal p) :=
        Real.one_le_sqrt.mpr (one_lt_holderConjReal hp1).le
      have hprod : 10 * Real.sqrt (n : ℝ) ≤
          Real.sqrt (holderConjReal p) * (d n : ℝ) ^ (holderConjReal p)⁻¹ := by
        calc 10 * Real.sqrt (n : ℝ) = (1 / 2) * (20 * Real.sqrt (n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ (-(holderConjReal p)⁻¹) *
                Real.exp ((holderConjReal p)⁻¹ * Real.sqrt (n : ℝ)) :=
              mul_le_mul h2_ge h1 (by positivity) (by positivity)
          _ ≤ (d n : ℝ) ^ (holderConjReal p)⁻¹ := hdn_pow
          _ = 1 * (d n : ℝ) ^ (holderConjReal p)⁻¹ := (one_mul _).symm
          _ ≤ Real.sqrt (holderConjReal p) * (d n : ℝ) ^ (holderConjReal p)⁻¹ :=
              mul_le_mul_of_nonneg_right hsqrt_q (Real.rpow_nonneg hd_r.le _)
      dsimp [σ]
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      linarith
    have hmle_lo : ENNReal.ofReal (1 / 16 : ℝ) ≤
        nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 := by
      rw [nSampleMleRisk_eq hn1]
      exact mleRisk_unitLpBall_ge_of_lowerP_le hd45 hlow_p hp2.le hσ_easy
    have hmle_hi : nSampleMleRisk n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤ ENNReal.ofReal 4 := by
      rw [nSampleMleRisk_eq hn1]
      exact mleRisk_unitLpBall_le_four hd1 hp1.le hp2.le _
    exact ⟨hmin_pair.1, hmin_pair.2, hmle_lo, hmle_hi⟩
  have hcr_bounds : ∀ᶠ n : ℕ in atTop,
      ((1 / 16 : ℝ) / cm2) * (n : ℝ) ^ ((1 - δ) / 4) ≤
        nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ∧
      nSampleMleCompRatio n (unitLpBall (d n) (ENNReal.ofReal p)) 1 ≤
        (4 / cm1) * (n : ℝ) ^ ((1 - δ) / 4) := by
    filter_upwards [eventually_ge_atTop 4, hev_all] with
      n hn4 ⟨hmin_lo, hmin_hi, hmle_lo, hmle_hi⟩
    have hn1 : 1 ≤ n := by omega
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hmle_top : mleRisk (unitLpBall (d n) (ENNReal.ofReal p)) (1 / Real.sqrt n) ≠ ⊤ := by
      rw [nSampleMleRisk_eq hn1] at hmle_hi
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmle_hi
    have hmin_pos : 0 < minimaxMSE (unitLpBall (d n) (ENNReal.ofReal p)) (1 / Real.sqrt n) := by
      rw [← nSampleMinimaxMSE_eq hn1]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hmin_lo
    rw [nSampleMleCompRatio_eq hn1]
    rw [nSampleMinimaxMSE_eq hn1] at hmin_lo hmin_hi
    rw [nSampleMleRisk_eq hn1] at hmle_lo hmle_hi
    have hlo_ratio := compRatio_lower_of_bounds (by norm_num) (by positivity) hmle_top hmin_pos
      hmle_lo hmin_hi
    have hhi_ratio := compRatio_upper_of_bounds (by positivity) (by norm_num) hmle_top
      hmin_lo hmle_hi
    have hinv_pow : ((n : ℝ) ^ (-((1 - δ) / 4)))⁻¹ = (n : ℝ) ^ ((1 - δ) / 4) := by
      rw [Real.rpow_neg hn_r.le, inv_inv]
    constructor
    · refine le_trans (le_of_eq ?_) hlo_ratio
      rw [div_eq_mul_inv _ (cm2 * _), div_eq_mul_inv (1 / 16 : ℝ) cm2, mul_inv cm2, hinv_pow]
      ring
    · refine hhi_ratio.trans (le_of_eq ?_)
      rw [div_eq_mul_inv _ (cm1 * _), div_eq_mul_inv (4 : ℝ) cm1, mul_inv cm1, hinv_pow]
      ring
  refine ⟨⟨cm1, cm2, hcm1_pos, hcm2_pos, hev_all.mono fun n h ↦ ⟨h.1, h.2.1⟩⟩,
    hev_all.mono fun n h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    ⟨(1 / 16 : ℝ) / cm2, 4 / cm1, by positivity, by positivity, hcr_bounds⟩, ?_⟩
  exact tendsto_atTop_mono' atTop (hcr_bounds.mono fun n h ↦ h.1)
    (((tendsto_rpow_atTop (by linarith : 0 < (1 - δ) / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity check for Theorem 1 (`thm_cases_where_mle_is_optimal`): all four regimes
(i)–(iv) hold simultaneously on concrete non-degenerate dimension `d = 45` and positive noise. -/
theorem nonvacuity_thm_cases_where_mle_is_optimal :
    (1 ≤ mleCompRatio (unitLpBall 45 3) (1 / 2) ∧
      mleCompRatio (unitLpBall 45 3) (1 / 2) ≤ 1388800) ∧
    (1 ≤ mleCompRatio (unitLpBall 45 1) (1 / 2) ∧
      mleCompRatio (unitLpBall 45 1) (1 / 2) ≤ 1388800) ∧
    (1 ≤ mleCompRatio (unitLpBall 45 (ENNReal.ofReal (3 / 2))) 1 ∧
      mleCompRatio (unitLpBall 45 (ENNReal.ofReal (3 / 2))) 1 ≤ 1388800) ∧
    (1 ≤ mleCompRatio (hardSparseBall 45 5) (1 / 2) ∧
      mleCompRatio (hardSparseBall 45 5) (1 / 2) ≤ 41664) := by
  have hd : 1 ≤ 45 := by norm_num
  have hlog45 : 1 < Real.log (45 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hlow45 : lowerP 45 < 3 / 2 := by
    rw [lowerP_def]
    have hinv : 1 / (Real.log (45 : ℝ) + 1) < 1 / 2 :=
      one_div_lt_one_div_of_lt zero_lt_two (by linarith)
    linarith
  have hc1 := (thm_cases_where_mle_is_optimal hd (p := 3) (by norm_num : (0 : ℝ) < 1 / 2)).1
    (Or.inl (by norm_num))
  have hc2 := (thm_cases_where_mle_is_optimal hd (p := 1) (by norm_num : (0 : ℝ) < 1 / 2)).1
    (Or.inr (Or.inl ⟨one_ne_zero, ENNReal.ofReal_one ▸
      ENNReal.ofReal_le_ofReal (one_lt_lowerP hd).le⟩))
  have hc3 := (thm_cases_where_mle_is_optimal hd (p := ENNReal.ofReal (3 / 2)) zero_lt_one).1
    (Or.inr (Or.inr ⟨(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlow45,
      by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
         exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by norm_num),
      Or.inr (div_le_self zero_le_one (Real.one_le_sqrt.mpr (by
        simp only [Nat.cast_ofNat]; linarith)))⟩))
  have hc4 := (thm_cases_where_mle_is_optimal hd (p := 0) (by norm_num : (0 : ℝ) < 1 / 2)).2
    rfl (s := 5) (by norm_num) (by norm_num)
  exact ⟨⟨hc1.1, hc1.2.1⟩, ⟨hc2.1, hc2.2.1⟩, ⟨hc3.1, hc3.2.1⟩, ⟨hc4.1, hc4.2.1⟩⟩

/-- Joint non-vacuity check for Theorem 2 (`thm_cases_where_mle_is_suboptimal`): both fixed-$p$
(`p = 3/2`, `σ d = d^(-1/2)`) and varying-$p$ excess (`p d = 1 + (log d + 4)^(-1/2)`,
`σ d = (log d + 2)⁻¹`) regimes satisfy all hypotheses and yield `Tendsto atTop`. -/
theorem nonvacuity_thm_cases_where_mle_is_suboptimal :
    Tendsto (fun d : ℕ ↦ mleCompRatio (unitLpBall d (ENNReal.ofReal (3 / 2)))
        ((d : ℝ) ^ (-(1 / 2 : ℝ)))) atTop atTop ∧
    Tendsto (fun d : ℕ ↦ mleCompRatio
        (unitLpBall d (ENNReal.ofReal (1 + 1 / Real.sqrt (Real.log (d : ℝ) + 4))))
        ((Real.log (d : ℝ) + 2)⁻¹)) atTop atTop := by
  have hi : Tendsto (fun d : ℕ ↦ mleCompRatio (unitLpBall d (ENNReal.ofReal (3 / 2)))
      ((d : ℝ) ^ (-(1 / 2 : ℝ)))) atTop atTop := by
    refine thm_cases_where_mle_is_suboptimal_i (by norm_num) (by norm_num) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd1
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd1) _
    · have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop
      refine hpow.congr' ((eventually_ge_atTop 1).mono fun d hd1 ↦ ?_)
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      dsimp [Function.comp_apply]
      rw [← Real.rpow_mul hd_r.le, ← Real.rpow_add_one hd_r.ne']
      congr 1; norm_num
    · have h0 := (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      refine h0.congr' ((eventually_ge_atTop 1).mono fun d hd1 ↦ ?_)
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      dsimp [Function.comp_apply]
      rw [Real.rpow_one, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hd_r.le, Nat.cast_ofNat, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
        Real.rpow_neg_one, div_eq_inv_mul]
  let p : ℕ → ℝ := fun d ↦ 1 + 1 / Real.sqrt (Real.log (d : ℝ) + 4)
  let σ : ℕ → ℝ := fun d ↦ (Real.log (d : ℝ) + 2)⁻¹
  have hlog_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp_excess : Tendsto (fun d : ℕ ↦ (p d - 1) / (lowerP d - 1)) atTop atTop := by
    have hu_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) + 4) atTop atTop :=
      hlog_atTop.atTop_add tendsto_const_nhds
    have hsqrt_u := Real.tendsto_sqrt_atTop.comp hu_atTop
    have hinv_u : Tendsto (fun d : ℕ ↦ 3 / Real.sqrt (Real.log (d : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_u
    have hdiff : Tendsto (fun d : ℕ ↦
        Real.sqrt (Real.log (d : ℝ) + 4) - 3 / Real.sqrt (Real.log (d : ℝ) + 4)) atTop atTop :=
      Tendsto.atTop_add hsqrt_u hinv_u.neg
    refine hdiff.congr' ((eventually_ge_atTop 1).mono fun d hd1 ↦ ?_)
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have hsq_pos : 0 < Real.sqrt (Real.log (d : ℝ) + 4) := Real.sqrt_pos.mpr (by linarith)
    dsimp [p]
    rw [lowerP_def]
    have heq : (Real.log (d : ℝ) + 4) - 3 = Real.log (d : ℝ) + 1 := by ring
    calc Real.sqrt (Real.log (d : ℝ) + 4) - 3 / Real.sqrt (Real.log (d : ℝ) + 4)
        = (Real.sqrt (Real.log (d : ℝ) + 4) ^ 2 - 3) / Real.sqrt (Real.log (d : ℝ) + 4) := by
          field_simp [hsq_pos.ne']
      _ = (Real.log (d : ℝ) + 1) / Real.sqrt (Real.log (d : ℝ) + 4) := by
          rw [Real.sq_sqrt (by linarith), heq]
      _ = (1 + 1 / Real.sqrt (Real.log (d : ℝ) + 4) - 1) /
            (1 + 1 / (Real.log (d : ℝ) + 1) - 1) := by
          rw [add_sub_cancel_left, add_sub_cancel_left]
          field_simp [hsq_pos.ne', (by linarith : Real.log (d : ℝ) + 1 ≠ 0)]
  have hp_hi : ∃ B < 2, ∀ᶠ d in atTop, p d ≤ B := by
    refine ⟨3 / 2, by norm_num, (eventually_ge_atTop 1).mono fun d hd1 ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have h2_le : 2 ≤ Real.sqrt (Real.log (d : ℝ) + 4) := Real.le_sqrt_of_sq_le (by linarith)
    have hinv : 1 / Real.sqrt (Real.log (d : ℝ) + 4) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two h2_le
    dsimp [p]; linarith
  have hσ_pos : ∀ᶠ d in atTop, 0 < σ d := (eventually_ge_atTop 1).mono fun d hd1 ↦ by
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    dsimp [σ]; positivity
  have hσ_hi : Tendsto (fun d : ℕ ↦ (σ d) ^ 2 * Real.log (d : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun d hd1 ↦ by
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      positivity) ((eventually_ge_atTop 2).mono fun d hd2 ↦ ?_)
      (tendsto_inv_atTop_zero.comp hlog_atTop)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd2)
    dsimp [σ]
    rw [inv_pow, inv_mul_eq_div, ← one_div, div_le_div_iff₀ (by positivity) hlog_pos]
    nlinarith [sq_nonneg (Real.log (d : ℝ))]
  have hσ_lo : Tendsto (fun d : ℕ ↦
      ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)))
      atTop atTop := by
    have hy_atTop : Tendsto (fun d : ℕ ↦ Real.sqrt (Real.log (d : ℝ) / 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hlog_atTop.atTop_div_const zero_lt_two)
    have hmain_atTop : Tendsto (fun d : ℕ ↦
        (1 / 16 : ℝ) * (Real.exp (Real.sqrt (Real.log (d : ℝ) / 2)) /
          (Real.sqrt (Real.log (d : ℝ) / 2)) ^ 4)) atTop atTop := by
      simpa only [Function.comp_def, ← Real.rpow_natCast, Nat.cast_ofNat] using
        ((tendsto_exp_div_rpow_atTop 4).comp hy_atTop).const_mul_atTop (r := (1 / 16 : ℝ))
          (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hmain_atTop
    filter_upwards [eventually_ge_atTop 4, hlog_atTop.eventually_ge_atTop 4] with d hd4 hl4
    have hd1 : 1 ≤ d := by omega
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hp1 : 1 < p d := by
      dsimp [p]
      linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (d : ℝ) + 4))]
    have hp_le2 : p d ≤ 2 := by
      dsimp [p]
      have h2_le : 2 ≤ Real.sqrt (Real.log (d : ℝ) + 4) := Real.le_sqrt_of_sq_le (by linarith)
      linarith [one_div_le_one_div_of_le zero_lt_two h2_le]
    have hσ_le1 : σ d ≤ 1 := by dsimp [σ]; exact inv_le_one_of_one_le₀ (by linarith)
    have hσ_pos_d : 0 < σ d := by dsimp [σ]; positivity
    have h1p_pos : 0 < 1 - (p d)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
    have h1p_le1 : (1 - (p d)⁻¹) ^ (p d / 2) ≤ 1 :=
      Real.rpow_le_one h1p_pos.le
        (by linarith [inv_pos.mpr (by linarith : 0 < p d)]) (by positivity)
    have hσ_rpow_ge : (Real.log (d : ℝ) + 2) ^ (-2 : ℝ) ≤ (σ d) ^ (p d) := by
      calc (Real.log (d : ℝ) + 2) ^ (-2 : ℝ) = (σ d) ^ (2 : ℝ) := by
            dsimp [σ]; rw [Real.rpow_neg (by linarith), Real.inv_rpow (by linarith)]
        _ ≤ (σ d) ^ (p d) := Real.rpow_le_rpow_of_exponent_ge hσ_pos_d hσ_le1 hp_le2
    have hd_pow_ge :
        Real.exp (Real.sqrt (Real.log (d : ℝ) / 2)) ≤ (d : ℝ) / (d : ℝ) ^ (2 - p d) := by
      have hexp_eq : (d : ℝ) / (d : ℝ) ^ (2 - p d) = (d : ℝ) ^ (p d - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hd_r.le, ← Real.rpow_one_add' hd_r.le (by linarith)]
        congr 1; ring
      rw [hexp_eq, Real.rpow_def_of_pos hd_r]
      refine Real.exp_le_exp.mpr ?_
      dsimp [p]
      rw [add_sub_cancel_left, mul_one_div]
      refine le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) |>.mpr ?_
      calc Real.sqrt (Real.log (d : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ) + 4)
          = Real.sqrt ((Real.log (d : ℝ) / 2) * (Real.log (d : ℝ) + 4)) :=
            (Real.sqrt_mul (by linarith) _).symm
        _ ≤ Real.sqrt ((Real.log (d : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log (d : ℝ) := Real.sqrt_sq (by linarith)
    let y : ℝ := Real.sqrt (Real.log (d : ℝ) / 2)
    have hlog_sq_le : (Real.log (d : ℝ) + 2) ^ 2 ≤ 16 * y ^ 4 := by
      have hy2 : y ^ 2 = Real.log (d : ℝ) / 2 := Real.sq_sqrt (by linarith)
      have hlog_eq : Real.log (d : ℝ) + 2 = 2 * y ^ 2 + 2 := by linarith
      have hy4_ge1 : 1 ≤ y ^ 2 := by nlinarith
      have hsum : 2 * y ^ 2 + 2 ≤ 4 * y ^ 2 := by linarith
      rw [hlog_eq]
      calc (2 * y ^ 2 + 2) ^ 2 ≤ (4 * y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
        _ = 16 * y ^ 4 := by ring
    have hinv_le : (1 / 16 : ℝ) / y ^ 4 ≤ (Real.log (d : ℝ) + 2) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast, div_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    calc (1 / 16 : ℝ) * (Real.exp y / y ^ 4)
        = (1 / 16 / y ^ 4) * Real.exp y := by ring
      _ ≤ (Real.log (d : ℝ) + 2) ^ (-2 : ℝ) * ((d : ℝ) / (d : ℝ) ^ (2 - p d)) :=
          mul_le_mul hinv_le hd_pow_ge (Real.exp_pos _).le (by positivity)
      _ ≤ (σ d) ^ (p d) * ((d : ℝ) / (d : ℝ) ^ (2 - p d)) :=
          mul_le_mul_of_nonneg_right hσ_rpow_ge (by positivity)
      _ = ((σ d) ^ (p d) * (d : ℝ)) / (d : ℝ) ^ (2 - p d) := by ring
      _ ≤ ((σ d) ^ (p d) * (d : ℝ)) / ((d : ℝ) ^ (2 - p d) * (1 - (p d)⁻¹) ^ (p d / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_of_le_one_right (by positivity) h1p_le1)
  exact ⟨hi, thm_cases_where_mle_is_suboptimal_ii_excess hp_excess hp_hi hσ_pos hσ_lo hσ_hi⟩

/-- Joint non-vacuity check for Proposition 1 (`EasyLower.mleRisk_unitLpBall_ge_of_lowerP_le` and
`mleRisk_unitLpBall_toReal_ge_of_lowerP_le`) at `d = 45`, `p = 3/2`, `σ = 2`. -/
theorem nonvacuity_prop_easy_lower :
    ENNReal.ofReal (1 / 16 : ℝ) ≤ mleRisk (unitLpBall 45 (ENNReal.ofReal (3 / 2))) 2 ∧
      (1 / 16 : ℝ) ≤ (mleRisk (unitLpBall 45 (ENNReal.ofReal (3 / 2))) 2).toReal := by
  have hd : 45 ≤ 45 := le_rfl
  have hlog45 : 1 < Real.log (45 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hp_lo : lowerP 45 ≤ 3 / 2 := by
    rw [lowerP_def]
    have hinv : 1 / (Real.log (45 : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith)
    linarith
  have hq3 : holderConjReal (3 / 2 : ℝ) = 3 := by rw [holderConjReal_def]; norm_num
  have hσ : 10 / (Real.sqrt (holderConjReal (3 / 2 : ℝ)) *
      (45 : ℝ) ^ (holderConjReal (3 / 2 : ℝ))⁻¹) ≤ 2 := by
    rw [hq3]
    have hsqrt3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by refine Real.le_sqrt_of_sq_le ?_; norm_num
    have h45_cbrt : (3 : ℝ) ≤ (45 : ℝ) ^ (3 : ℝ)⁻¹ := by
      have h1 : (3 : ℝ) ^ (3 : ℝ) ≤ 45 := by norm_num
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
      rwa [← Real.rpow_mul zero_le_three, mul_inv_cancel₀ (by norm_num), Real.rpow_one] at h2
    have hprod : (5 : ℝ) ≤ Real.sqrt 3 * (45 : ℝ) ^ (3 : ℝ)⁻¹ := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨mleRisk_unitLpBall_ge_of_lowerP_le hd hp_lo (by norm_num) hσ,
    mleRisk_unitLpBall_toReal_ge_of_lowerP_le hd hp_lo (by norm_num) hσ⟩

/-- Joint non-vacuity check for Proposition 2 (`HardLower.mleRisk_unitLpBall_hard_lower`) at
`d = 45`, `p = 3/2`, `σ = 1/4`. -/
theorem nonvacuity_prop_hard_lower :
    ENNReal.ofReal ((3 / 409600 : ℝ) * min 1 ((1 / 4 : ℝ) *
        (45 : ℝ) ^ (holderConjReal (3 / 2 : ℝ))⁻¹)) ≤
      mleRisk (unitLpBall 45 (ENNReal.ofReal (3 / 2))) (1 / 4) := by
  have hlog45 : 1 < Real.log (45 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hp_lo : lowerP 45 ≤ 3 / 2 := by
    rw [lowerP_def]
    have hinv : 1 / (Real.log (45 : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith)
    linarith
  have hσ : (45 : ℝ) ^ (-(3 / 2 : ℝ)⁻¹) ≤ 1 / 4 := by
    have h1 : (8 : ℝ) ≤ (45 : ℝ) ^ (2 / 3 : ℝ) := by
      have h3 : (8 : ℝ) ^ (3 : ℝ) ≤ 45 ^ (2 : ℝ) := by norm_num
      have hpow := Real.rpow_le_rpow (by positivity) h3 (by positivity : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact hpow
    have hinv : (45 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hexp : -(3 / 2 : ℝ)⁻¹ = -(2 / 3 : ℝ) := by norm_num
    rw [hexp]
    linarith
  exact mleRisk_unitLpBall_hard_lower (by norm_num : 4 ≤ 45) hp_lo (by norm_num) hσ

/-- Joint non-vacuity check for Proposition 3 (`VarianceBound.variance_mleProj_le` and
`estimatorRisk_mleProj_zero_le`) on `unitLpBall 45 (ENNReal.ofReal (3 / 2))` at `σ = 1 / 4`. -/
theorem nonvacuity_prop_variance_bound :
    let Θ := unitLpBall 45 (ENNReal.ofReal (3 / 2))
    let θStar : EuclideanSpace ℝ (Fin 45) := EuclideanSpace.single ⟨0, by norm_num⟩ 1
    (∫ y, ‖mleProj Θ y - ∫ z, mleProj Θ z ∂(isoGaussian 45 θStar (1 / 4))‖ ^ 2
        ∂(isoGaussian 45 θStar (1 / 4)) ≤
      128991 * (minimaxMSE Θ (1 / 4)).toReal) ∧
    estimatorRisk (mleProj Θ) 0 (1 / 4) ≤ ENNReal.ofReal 128991 * minimaxMSE Θ (1 / 4) := by
  intro Θ θStar
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  have hne : Θ.Nonempty := ⟨0, zero_mem_unitLpBall _⟩
  have hcl : IsClosed Θ := by
    dsimp [Θ]; rw [unitLpBall_def]; exact isClosed_lpBall 45 (ENNReal.ofReal (3 / 2)) 1
  have hconv : Convex ℝ Θ := by
    dsimp [Θ]; rw [unitLpBall_def]; exact convex_lpBall 45 hp1 1
  have hsym : -Θ = Θ := by
    ext x
    simp only [Set.mem_neg, Θ, mem_unitLpBall_iff, lpNorm_neg]
  exact ⟨variance_mleProj_le hne hcl hconv θStar (by norm_num),
    estimatorRisk_mleProj_zero_le hne hcl hconv hsym (by norm_num)⟩

/-- Joint non-vacuity check for Example 1 (`example_log_suboptimality`) at `δ = 1 / 2`
(`p = 3/2`). -/
theorem nonvacuity_example_log_suboptimality :
    let d : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * Real.log (n : ℝ)⌋₊
    Tendsto (fun n : ℕ ↦ nSampleMleCompRatio n
      (unitLpBall (d n) (ENNReal.ofReal (1 + (1 / 2 : ℝ)))) 1) atTop atTop :=
  (example_log_suboptimality (δ := 1 / 2) (by norm_num) (by norm_num)).2.2.2

/-- Joint non-vacuity check for Example 2 (`example_poly_suboptimality`) at `δ = 1 / 2`
(`p = 3/2`). -/
theorem nonvacuity_example_poly_suboptimality :
    let d : ℕ → ℕ := fun n ↦ ⌊Real.exp (Real.sqrt (n : ℝ))⌋₊
    Tendsto (fun n : ℕ ↦ nSampleMleCompRatio n
      (unitLpBall (d n) (ENNReal.ofReal (1 + (1 / 2 : ℝ)))) 1) atTop atTop :=
  (example_poly_suboptimality (δ := 1 / 2) (by norm_num) (by norm_num)).2.2.2

end

end Papers.arxiv_2506_10354
