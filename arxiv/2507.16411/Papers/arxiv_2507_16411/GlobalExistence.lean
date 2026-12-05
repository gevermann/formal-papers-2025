module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.GlobalExistenceAmplitude

import PaperLib.Analysis.HeisenbergHeat.WeightConvolution

/-!
# Global Small-Data Existence and Uniqueness on the Heisenberg Group

Formalizes the supercritical comparison regimes ($p_2 > \tilde{p}_2$ and
$p_2^{**} < p_2 < \tilde{p}_2$), Remark 1.1(a)–(c), and Theorem 1.3 of
`arXiv:2507.16411` (Zineb Sabbagh, Ahmad Z. Fino, and Mokhtar Kirane) for the semilinear heat
equation with mixed local and nonlocal power nonlinearities on $\mathbf{H}_n$.

## Main declarations

* `Papers.arxiv_2507_16411.global_existence_super_balanced`: Section 3 super-balanced regime
  $p_2 > \tilde{p}_2(\gamma, p_1)$.
* `Papers.arxiv_2507_16411.global_existence_sub_balanced`: Section 3 sub-balanced regime
  $p_2^{**}(n, \gamma) < p_2 < \tilde{p}_2(\gamma, p_1)$.
* `Papers.arxiv_2507_16411.global_existence_general`: Remark 1.1(c) general global existence
  and $C([0, \infty), C_0 \cap L^{q_{\mathrm{sc}}})$ persistence for power-Lipschitz $f, g$.
* `Papers.arxiv_2507_16411.global_existence_theorem`: Theorem 1.3, global
  existence and uniqueness of mild solutions in
  $C([0, \infty); C_0(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$.
* `Papers.arxiv_2507_16411.global_existence_of_decay_general`,
  `Papers.arxiv_2507_16411.global_existence_of_decay_theorem`: Remark 1.1(b) global existence
  under polynomial Korányi decay $|u_0(\eta)| \le C (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$ with
  $\kappa > 2(2 - \gamma) / (p_1 - 1)$ when $p_2 \ge \tilde{p}_2$.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 1.3 (`\label{global1}`, lines 217–222) and Remark 1.1(a)–(c) (lines 223–230):
  `global_existence_theorem`, `global_existence_general`, `global_existence_of_decay_theorem`.
* Section 3 (`\label{sec3}`, lines 571–618): comparison reduction in the regimes
  $p_2 > \tilde{p}_2$ (`global_existence_super_balanced`) and
  $p_2^{**} < p_2 < \tilde{p}_2$ (`global_existence_sub_balanced`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 1. Korányi Decay Norm Bounds and Comparison Reduction Helpers -/

section GlobalExistenceHelpers

variable {n : ℕ}

private instance instSigmaFiniteGlobalExistence (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private def absZeroAtInfty (v : C₀H n) : C₀H n where
  toFun η := |v η|
  continuous_toFun := continuous_abs.comp (map_continuous v)
  zero_at_infty' := by
    have h0 := (continuous_abs.tendsto (0 : ℝ)).comp (zero_at_infty v)
    rwa [abs_zero] at h0

private lemma norm_absZeroAtInfty (v : C₀H n) : ‖absZeroAtInfty v‖ = ‖v‖ :=
  le_antisymm
    (norm_zeroAtInfty_le (norm_nonneg v) fun η ↦ abs_abs (v η) ▸ abs_zeroAtInfty_le_norm v η)
    (norm_zeroAtInfty_le (norm_nonneg _) fun η ↦ by
      simpa [absZeroAtInfty] using abs_zeroAtInfty_le_norm (absZeroAtInfty v) η)

private lemma memLp_absZeroAtInfty {r : ℝ} (v : C₀H n)
    (hv : MemLp (v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) :
    MemLp (absZeroAtInfty v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume := by
  simpa [absZeroAtInfty, Real.norm_eq_abs] using hv.norm

private lemma lp_norm_absZeroAtInfty {r : ℝ} (v : C₀H n)
    (hv : MemLp (v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume)
    (hva : MemLp (absZeroAtInfty v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) :
    ‖hva.toLp (absZeroAtInfty v : HeisenbergGroupN n → ℝ)‖ =
      ‖hv.toLp (v : HeisenbergGroupN n → ℝ)‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hva.coeFn_toLp,
    eLpNorm_congr_ae hv.coeFn_toLp]
  congr 1
  simpa [absZeroAtInfty, Real.norm_eq_abs] using eLpNorm_norm (v : HeisenbergGroupN n → ℝ)
    (p := ENNReal.ofReal r) (μ := volume) hv.aestronglyMeasurable

private lemma isPowerLipschitz_const_mul_signedPower {c p : ℝ} (hc : 0 ≤ c) (hp : 1 < p) :
    IsPowerLipschitz (c * p) p (fun x ↦ c * signedPower p x) := by
  refine ⟨mul_nonneg hc (zero_lt_one.trans hp).le, fun u v ↦ ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (abs_signedPower_sub_le hp u v) hc).trans_eq (by ring)

private lemma abs_pow_lipschitz_le_const_mul_signedPower {c p p' x y : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0)
    (hp' : 1 < p') (hp'_le : p' ≤ p) (hxy : |x| ≤ y) (hy1 : y ≤ 1) :
    |f x| ≤ c * signedPower p' y := by
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hxy
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp'₀ : 0 < p' := zero_lt_one.trans hp'
  have hpow1 : |x| ^ p ≤ y ^ p := Real.rpow_le_rpow (abs_nonneg x) hxy hp₀.le
  have hpow2 : y ^ p ≤ y ^ p' := by
    rcases hy0.eq_or_lt with rfl | hy_pos
    · rw [Real.zero_rpow hp₀.ne', Real.zero_rpow hp'₀.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hp'_le
  rw [signedPower_of_nonneg hp'₀ hy0]
  exact (hf.abs_apply_le hp hf₀ x).trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hf.1)

private lemma abs_heatSemigroupZeroAtInfty_le (hn : 1 ≤ n) (r : ℝ) {u v : C₀H n}
    (h : ∀ ξ : HeisenbergGroupN n, |u ξ| ≤ v ξ) (η : HeisenbergGroupN n) :
    |S₀ n hn r u η| ≤ S₀ n hn r v η := by
  refine abs_le.mpr ⟨?_, heisenbergHeatSemigroupZeroAtInfty_mono hn r
    (fun ξ ↦ (abs_le.mp (h ξ)).2) η⟩
  calc -(S₀ n hn r v η) = (-(S₀ n hn r v)) η := rfl
    _ = S₀ n hn r (-v) η := by rw [← map_neg]
    _ ≤ S₀ n hn r u η := heisenbergHeatSemigroupZeroAtInfty_mono hn r
        (fun ξ ↦ (abs_le.mp (h ξ)).1) η

private lemma koranyi_decay_qScaled_norm_bound {γ p₁ p₂ κ : ℝ}
    (hγ : γ < 2) (hp₁ : 1 < p₁) (hp₂ : p2Tilde γ p₁ ≤ p₂)
    (hκ : 2 * (2 - γ) / (p₁ - 1) < κ) :
    ∃ K > 0, ∀ {C : ℝ}, 0 ≤ C → ∀ u₀ : C₀H n,
      (∀ η : HeisenbergGroupN n, |u₀ η| ≤ C * (1 + koranyiNorm η) ^ (-κ)) →
      ‖u₀‖ ≤ C ∧
      ∃ hu₀ : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal (qScaled n γ p₁ p₂)) volume,
        ‖hu₀.toLp (u₀ : HeisenbergGroupN n → ℝ)‖ ≤ C * K := by
  let Q : ℝ := (2 * n + 2 : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ_eq : (HeisenbergGroupN.homDimNat n : ℝ) = Q := by
    change ((2 * n + 2 : ℕ) : ℝ) = 2 * n + 2; push_cast; ring
  let q : ℝ := qScaled n γ p₁ p₂
  have hq_eq : q = Q * (p₁ - 1) / (2 * (2 - γ)) := by dsimp [q]; rw [qScaled_of_ge hp₂, hQ_eq]
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hκ_pos : 0 < κ := (by positivity : (0 : ℝ) < 2 * (2 - γ) / (p₁ - 1)).trans hκ
  have hκq : Q < κ * q := by
    have h1 := mul_lt_mul_of_pos_right hκ hq_pos
    have h2 : 2 * (2 - γ) / (p₁ - 1) * q = Q := by rw [hq_eq]; field_simp [hp₁_sub.ne', h2γ.ne']
    linarith
  obtain ⟨B_w, hBw_pos, hBw_le⟩ :=
    lintegral_one_add_dist_sq_rpow_le (isUpperAhlforsRegularWith_volume n) hQ hκq
  let K : ℝ := B_w ^ (1 / q)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hBw_pos _
  refine ⟨K, hK_pos, fun {C} hC u₀ hdecay ↦ ⟨?_, ?_⟩⟩
  · refine norm_zeroAtInfty_le hC fun η ↦ ?_
    have h1k : 1 ≤ 1 + koranyiNorm η := by linarith [koranyiNorm_nonneg η]
    have hpow : (1 + koranyiNorm η) ^ (-κ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1k (neg_nonpos.mpr hκ_pos.le)
    exact (hdecay η).trans (mul_le_of_le_one_right hC hpow)
  · have hu₀_mem : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal q) volume :=
      memLp_qScaled_of_koranyi_decay hγ hp₁ hp₂ hC hκ (map_continuous u₀).aestronglyMeasurable
        hdecay
    refine ⟨hu₀_mem, ?_⟩
    rw [Lp.norm_def, eLpNorm_congr_ae hu₀_mem.coeFn_toLp]
    let w : HeisenbergGroupN n → ℝ :=
      fun η ↦ (1 + dist (1 : HeisenbergGroupN n) η ^ 2) ^ (-(κ * q) / 2)
    have hpt : ∀ η : HeisenbergGroupN n,
        ‖u₀ η‖ₑ ^ q ≤ ENNReal.ofReal (C ^ q) * ENNReal.ofReal (w η) := by
      intro η
      have h1k_pos : 0 < 1 + koranyiNorm η := by linarith [koranyiNorm_nonneg η]
      have hsq : 1 + dist (1 : HeisenbergGroupN n) η ^ 2 ≤ (1 + koranyiNorm η) ^ 2 := by
        rw [dist_one_left]; nlinarith [koranyiNorm_nonneg η]
      have hw_ge : ((1 + koranyiNorm η) ^ (-κ)) ^ q ≤ w η := by
        dsimp [w]
        rw [← Real.rpow_mul h1k_pos.le, show -κ * q = 2 * (-(κ * q) / 2) by ring,
          Real.rpow_mul h1k_pos.le, Real.rpow_two (1 + koranyiNorm η)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith [mul_pos hκ_pos hq_pos])
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u₀ η)) hq_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC q)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |u₀ η| ^ q ≤ (C * (1 + koranyiNorm η) ^ (-κ)) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (hdecay η) hq_pos.le
        _ = C ^ q * ((1 + koranyiNorm η) ^ (-κ)) ^ q :=
            Real.mul_rpow hC (Real.rpow_nonneg h1k_pos.le _)
        _ ≤ C ^ q * w η := mul_le_mul_of_nonneg_left hw_ge (Real.rpow_nonneg hC q)
    have hlint : ∫⁻ η, ‖u₀ η‖ₑ ^ q ∂volume ≤ ENNReal.ofReal (C ^ q * B_w) := by
      calc ∫⁻ η, ‖u₀ η‖ₑ ^ q ∂volume
          ≤ ∫⁻ η, ENNReal.ofReal (C ^ q) * ENNReal.ofReal (w η) ∂volume := lintegral_mono hpt
        _ = ENNReal.ofReal (C ^ q) * ∫⁻ η, ENNReal.ofReal (w η) ∂volume :=
            lintegral_const_mul _ (Measurable.ennreal_ofReal (by
              refine Continuous.measurable ?_
              exact (continuous_const.add ((continuous_const.dist continuous_id).pow 2)).rpow_const
                fun η ↦ Or.inl (by dsimp; linarith [sq_nonneg (dist (1 : HeisenbergGroupN n) η)])))
        _ ≤ ENNReal.ofReal (C ^ q) * ENNReal.ofReal B_w := by gcongr; exact hBw_le 1
        _ = ENNReal.ofReal (C ^ q * B_w) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hC q)).symm
    have heLp : eLpNorm (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * K) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top (map_continuous u₀).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
      have hpow_le := ENNReal.rpow_le_rpow hlint (div_nonneg zero_le_one hq_pos.le)
      refine hpow_le.trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hC q) hBw_pos.le)
        (div_nonneg zero_le_one hq_pos.le),
        Real.mul_rpow (Real.rpow_nonneg hC q) hBw_pos.le,
        ← Real.rpow_mul hC, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC hK_pos.le))

private lemma global_consequences_of_Tmax_eq_top (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ γ qsc : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0) (hγ₁ : γ < 1)
    (hqsc_one : 1 ≤ qsc) {u₀ : C₀H n}
    (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume)
    (hTmax : maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ = ⊤) :
    let u := maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
    IsGlobalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ u ∧
    (∀ v : ℝ → C₀H n, IsGlobalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v →
      ∀ t ≥ 0, v t = u t) ∧
    ∃ uQsc : ℝ → LpH n qsc,
      (let _ : Fact (1 ≤ ENNReal.ofReal qsc) :=
        ⟨by simpa using ENNReal.ofReal_le_ofReal hqsc_one⟩
       ContinuousOn uQsc (Ici 0)) ∧
      (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
      (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  have : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by simpa using ENNReal.ofReal_le_ofReal hqsc_one⟩
  have hlt_max : ∀ t : ℝ, ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ :=
    fun t ↦ by rw [hTmax]; exact ENNReal.ofReal_lt_top
  have h_is_glob : IsGlobalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
      (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) :=
    ⟨(continuousOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ u₀).mono
      fun t ht ↦ ⟨ht, hlt_max t⟩,
      fun T hT ↦ isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
        hγ₁ hT u₀ (hlt_max T)⟩
  have hu_uniq : ∀ v : ℝ → C₀H n,
      IsGlobalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v →
      ∀ t ≥ 0, v t = maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t :=
    fun v hv t ht ↦ eq_on_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁
      (by positivity : 0 < t + 1) u₀ (hv.2 (t + 1) (by positivity))
      (h_is_glob.2 (t + 1) (by positivity)) ⟨ht, by linarith⟩
  obtain ⟨hmem_lp, uQsc, huQsc_cont, huQsc_ae⟩ :=
    memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ hqsc_one
      hu₀_qsc
  exact ⟨h_is_glob, hu_uniq, uQsc, huQsc_cont.mono fun t ht ↦ ⟨ht, hlt_max t⟩,
    fun t ht ↦ huQsc_ae t ht (hlt_max t), fun t ht ↦ hmem_lp t ht (hlt_max t)⟩

private lemma global_existence_of_comparison_balanced (hn : 1 ≤ n)
    {c₁ p₁ c₂ p₂ p₁' p₂' γ qsc : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁' : p1Star n γ < p₁') (hp₂' : p₂' = p2Tilde γ p₁')
    (hp₁_ge : p₁' ≤ p₁) (hp₂_ge : p₂' ≤ p₂)
    (hqsc_eq : qsc = qScaled n γ p₁' p₂') :
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ = ⊤ := by
  subst hp₂' hqsc_eq
  have hp₁'_one : 1 < p₁' := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁'
  have hp₂'_one : 1 < p2Tilde γ p₁' := one_lt_p2Tilde (by linarith) hp₁'_one
  let f' : ℝ → ℝ := fun x ↦ c₁ * signedPower p₁' x
  let g' : ℝ → ℝ := fun x ↦ c₂ * signedPower (p2Tilde γ p₁') x
  have hf' : IsPowerLipschitz (c₁ * p₁') p₁' f' :=
    isPowerLipschitz_const_mul_signedPower hf.1 hp₁'_one
  have hg' : IsPowerLipschitz (c₂ * p2Tilde γ p₁') (p2Tilde γ p₁') g' :=
    isPowerLipschitz_const_mul_signedPower hg.1 hp₂'_one
  have hf₀' : f' 0 = 0 := by simp [f']
  have hg₀' : g' 0 = 0 := by simp [g']
  have hf'_nn : ∀ a, 0 ≤ a → 0 ≤ f' a := fun a ha ↦
    mul_nonneg hf.1 (signedPower_of_nonneg (zero_lt_one.trans hp₁'_one) ha ▸
      Real.rpow_nonneg ha _)
  have hg'_nn : ∀ a, 0 ≤ a → 0 ≤ g' a := fun a ha ↦
    mul_nonneg hg.1 (signedPower_of_nonneg (zero_lt_one.trans hp₂'_one) ha ▸
      Real.rpow_nonneg ha _)
  obtain ⟨ε₀, hε₀_pos, hbal⟩ :=
    global_existence_balanced_bounded_general hn hf' hf₀' hg' hg₀' hγ₀ hγ₁ hp₁'
  refine ⟨ε₀, hε₀_pos, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
  let v₀ : C₀H n := absZeroAtInfty u₀
  have hv₀_qsc : MemLp (v₀ : HeisenbergGroupN n → ℝ)
      (ENNReal.ofReal (qScaled n γ p₁' (p2Tilde γ p₁'))) volume :=
    memLp_absZeroAtInfty u₀ hu₀_qsc
  have hv₀_c0 : ‖v₀‖ ≤ ε₀ := (norm_absZeroAtInfty u₀).symm ▸ hu₀_c0
  have hv₀_lp : ‖hv₀_qsc.toLp v₀‖ ≤ ε₀ :=
    (lp_norm_absZeroAtInfty u₀ hu₀_qsc hv₀_qsc).symm ▸ hu₀_lp
  obtain ⟨-, hw_glob, -, hw_le1, -⟩ := hbal v₀ hv₀_qsc hv₀_c0 hv₀_lp
  let w := maximalGeneralMildSolution hn hf' hp₁'_one hf₀' hg' hp₂'_one hg₀' γ v₀
  have hw_nn : ∀ t ≥ 0, ∀ η : HeisenbergGroupN n, 0 ≤ w t η := fun t ht η ↦ by
    let T₁ : ℝ := max t 1
    exact nonneg_of_isGeneralMildSolutionOn hn hf' hp₁'_one hf₀' hg' hp₂'_one hg₀' hγ₁
      (by positivity : 0 < T₁) (fun ξ ↦ abs_nonneg (u₀ ξ)) hf'_nn hg'_nn
      (hw_glob.2 T₁ (by positivity)) t ⟨ht, le_max_left _ _⟩ η
  have hw_le_pt : ∀ t ≥ 0, ∀ η : HeisenbergGroupN n, w t η ≤ 1 := fun t ht η ↦
    (le_abs_self _).trans ((abs_zeroAtInfty_le_norm (w t) η).trans (hw_le1 t ht))
  let uSeq := picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  have hseq_le_w : ∀ {T : ℝ}, 0 < T → ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      |uSeq k t η| ≤ w t η := by
    intro T hT k
    have hw_sol := hw_glob.2 T hT
    induction k with
    | zero =>
      intro t ht η
      have h0 := abs_heatSemigroupZeroAtInfty_le hn t (v := v₀) (fun _ ↦ le_rfl) η
      have h1 := heatSemigroup_le_duhamelOperator hn hf' hp₁'_one hf₀' hg' hp₂'_one hg₀'
        hγ₁ ht.1 ht.2 v₀ hw_sol.1 (fun s hs ξ ↦ hw_nn s hs.1 ξ) hf'_nn hg'_nn η
      rw [← hw_sol.2 t ht] at h1
      dsimp only [uSeq]
      rw [picardSeq_zero]
      exact h0.trans h1
    | succ k ih =>
      intro t ht η
      have hcu := continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ u₀ k (T := T)
      have hdu_u := duhamelOperator_apply hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ ht.1 ht.2 u₀ hcu η
      have hdu_w := duhamelOperator_apply hn hf' hp₁'_one hf₀' hg' hp₂'_one hg₀'
        hγ₁ ht.1 ht.2 v₀ hw_sol.1 η
      rw [← hw_sol.2 t ht] at hdu_w
      dsimp only [uSeq]
      rw [picardSeq_succ, hdu_u, hdu_w]
      have h_sem : |S₀ n hn t u₀ η| ≤ S₀ n hn t v₀ η :=
        abs_heatSemigroupZeroAtInfty_le hn t (v := v₀) (fun _ ↦ le_rfl) η
      have hf_pt : ∀ s ∈ Icc 0 T, ∀ ξ : HeisenbergGroupN n,
          |f (uSeq k s ξ)| ≤ f' (w s ξ) := fun s hs ξ ↦
        abs_pow_lipschitz_le_const_mul_signedPower hf hp₁ hf₀ hp₁'_one hp₁_ge
          (ih s hs ξ) (hw_le_pt s hs.1 ξ)
      have hg_pt : ∀ s ∈ Icc 0 T, ∀ ξ : HeisenbergGroupN n,
          |g (uSeq k s ξ)| ≤ g' (w s ξ) := fun s hs ξ ↦
        abs_pow_lipschitz_le_const_mul_signedPower hg hp₂ hg₀ hp₂'_one hp₂_ge
          (ih s hs ξ) (hw_le_pt s hs.1 ξ)
      have hint_w1 : IntervalIntegrable (fun s : ℝ ↦ S₀ n hn (t - s)
          (memoryTerm hf' hp₁'_one hf₀' γ w s) η) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
        exact (zeroAtInftyEvalCLM n η).continuous.comp_continuousOn
          ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
            ((continuous_const.sub continuous_id).continuousOn.prodMk
              ((continuousOn_memoryTerm hf' hp₁'_one hf₀' hγ₁ hw_sol.1).mono
                (Icc_subset_Icc_right ht.2))))
      have hint_w2 : IntervalIntegrable (fun s : ℝ ↦ S₀ n hn (t - s)
          (hg'.compZeroAtInfty hp₂'_one hg₀' (w s)) η) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
        exact (zeroAtInftyEvalCLM n η).continuous.comp_continuousOn
          ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
            ((continuous_const.sub continuous_id).continuousOn.prodMk
              (((continuous_compZeroAtInfty' hg' hp₂'_one hg₀').comp_continuousOn hw_sol.1).mono
                (Icc_subset_Icc_right ht.2))))
      have h_nl : |∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ γ (uSeq k) s) η| ≤
          ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf' hp₁'_one hf₀' γ w s) η := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s hs ↦ ?_) hint_w1
        rw [Real.norm_eq_abs]
        refine abs_heatSemigroupZeroAtInfty_le hn (t - s) (fun ξ ↦ ?_) η
        have hsT : s ≤ T := hs.2.trans ht.2
        have hiu := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ₁ hs.1.le hsT hcu
        have hiv := intervalIntegrable_memory_integrand hf' hp₁'_one hf₀' hγ₁ hs.1.le hsT hw_sol.1
        rw [memoryTerm_apply hf hp₁ hf₀ γ hiu ξ, memoryTerm_apply hf' hp₁'_one hf₀' γ hiv ξ,
          ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1.le
          (Eventually.of_forall fun τ hτ ↦ ?_)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
            ((zeroAtInftyEvalCLM n ξ).integrable_comp
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mp hiv)))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
        exact mul_le_mul_of_nonneg_left (hf_pt τ ⟨hτ.1.le, hτ.2.trans hsT⟩ ξ)
          (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
      have h_loc : |∫ s in (0 : ℝ)..t, S₀ n hn (t - s)
          (hg.compZeroAtInfty hp₂ hg₀ (uSeq k s)) η| ≤
          ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (hg'.compZeroAtInfty hp₂'_one hg₀' (w s)) η := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s hs ↦ ?_) hint_w2
        rw [Real.norm_eq_abs]
        exact abs_heatSemigroupZeroAtInfty_le hn (t - s)
          (fun ξ ↦ hg_pt s ⟨hs.1.le, hs.2.trans ht.2⟩ ξ) η
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add h_sem h_nl)) h_loc))
  let Tmax := maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  let u := maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  have hu_le1_all : ∀ {T : ℝ}, 0 < T → ENNReal.ofReal T < Tmax →
      ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1 := by
    intro T hT hTlt t ht
    have u_sol := isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
      hγ₁ hT u₀ hTlt
    obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn u_sol.1
    let M : ℝ := max (max Mu₀ 0) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hseq_le1 : ∀ k : ℕ, ∀ s ∈ Icc 0 T, ‖uSeq k s‖ ≤ 1 := fun k s hs ↦
      norm_zeroAtInfty_le zero_le_one fun η ↦ (hseq_le_w hT k s hs η).trans (hw_le_pt s hs.1 η)
    have htend := tendsto_picardSeq_of_norm_bound hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ hT hM_pos u₀
      u_sol (fun s hs ↦ ((hMu₀ s hs).trans (le_max_left _ _)).trans (le_max_left _ _))
      (fun k s hs ↦ (hseq_le1 k s hs).trans (le_max_right _ _)) t ht
    exact le_of_tendsto (htend.norm) (Eventually.of_forall fun k ↦ hseq_le1 k t ht)
  have hTmax_pos : 0 < Tmax := maximalExistenceTime_pos hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ u₀
  rcases blowup_alternative_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁ u₀ with
    ⟨htop, -⟩ | ⟨hlt, hlim, -⟩
  · exact htop
  · have hTr_pos : 0 < Tmax.toReal := ENNReal.toReal_pos hTmax_pos.ne' hlt.ne
    obtain ⟨t, ht_at, ht_ioo⟩ :=
      ((tendsto_atTop.mp hlim 2).and (Ioo_mem_nhdsLT hTr_pos)).exists
    have ht_max : ENNReal.ofReal t < Tmax :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht_ioo.1.le hlt.ne).mpr ht_ioo.2
    have hsup_le1 : sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t) ≤ 1 := by
      refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨s, hs, rfl⟩
      exact hu_le1_all ht_ioo.1 ht_max s ⟨hs.1.le, hs.2.le⟩
    exact False.elim (by linarith only [ht_at, hsup_le1])

end GlobalExistenceHelpers

/-! ### 2. Global Existence in Supercritical Regimes, Theorem 1.3, and Remarks 1.1(a)–(c) -/

section GlobalExistenceTheorems

/-- **Super-balanced global existence (Section 3, $p_2 > \tilde{p}_2$)**: for $0 < \gamma < 1$,
$p_1 > p_1^*(n, \gamma)$, $p_2 > \tilde{p}_2(\gamma, p_1)$, and general power-Lipschitz
nonlinearities $f, g$ ($f(0) = g(0) = 0$), global existence and uniqueness hold when both
$\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ are sufficiently small
(`FK22072025.tex`, lines 571–613). -/
theorem global_existence_super_balanced {n : ℕ} (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ γ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) (hp₂ : p2Tilde γ p₁ < p₂) :
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal (qScaled n γ p₁ p₂)) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := (one_lt_p2Tilde (by linarith) hp₁_one).trans hp₂
      let Tmax := maximalExistenceTime hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ u ∧
      ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t := by
  have hp₁_one : 1 < p₁ := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₂_one : 1 < p₂ := (one_lt_p2Tilde (by linarith) hp₁_one).trans hp₂
  have hp₂_star : p2StarStar n γ < p₂ :=
    ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁).trans hp₂
  have hqsc_one : 1 < qScaled n γ p₁ p₂ := one_lt_qScaled hn hγ₀ hγ₁ hp₁ hp₂_star
  have : Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqsc_one.le⟩
  have hqsc_eq : qScaled n γ p₁ p₂ = qScaled n γ p₁ (p2Tilde γ p₁) := by
    rw [qScaled_of_ge hp₂.le, qScaled_of_ge le_rfl]
  obtain ⟨ε₀, hε₀, hcmp⟩ := global_existence_of_comparison_balanced hn hf hp₁_one hf₀ hg hp₂_one hg₀
    hγ₀ hγ₁ hp₁ rfl le_rfl hp₂.le hqsc_eq
  refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
  have hTmax := hcmp u₀ hu₀_qsc hu₀_c0 hu₀_lp
  obtain ⟨hglob, huniq, -⟩ := global_consequences_of_Tmax_eq_top hn hf hp₁_one hf₀ hg hp₂_one hg₀
    hγ₁ hqsc_one.le hu₀_qsc hTmax
  exact ⟨hTmax, hglob, huniq⟩

/-- **Sub-balanced global existence (Section 3, $p_2^{**} < p_2 < \tilde{p}_2$)**: for
$0 < \gamma < 1$, $p_2 > p_2^{**}(n, \gamma)$, $p_2 < \tilde{p}_2(\gamma, p_1)$, and general
power-Lipschitz nonlinearities $f, g$ ($f(0) = g(0) = 0$), global existence and uniqueness hold
when both $\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ are sufficiently small
(`FK22072025.tex`, lines 615–618). -/
theorem global_existence_sub_balanced {n : ℕ} (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ γ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₂ : p2StarStar n γ < p₂) (hp₂_lt : p₂ < p2Tilde γ p₁) :
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Tilde (by linarith)
        ((one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂)).trans
          ((lt_p2Tilde_iff_p1Tilde_lt (by linarith)).mp hp₂_lt)
      let hp₂_one := (one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
      let Tmax := maximalExistenceTime hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ u ∧
      ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t := by
  have hγ₂ : γ < 2 := by linarith
  have hp₁'_star : p1Star n γ < p1Tilde γ p₂ :=
    (p2StarStar_lt_iff_p1Star_lt_p1Tilde hn hγ₀ hγ₁).mp hp₂
  have hp₁_star : p1Star n γ < p₁ :=
    hp₁'_star.trans ((lt_p2Tilde_iff_p1Tilde_lt hγ₂).mp hp₂_lt)
  have hp₁'_le : p1Tilde γ p₂ ≤ p₁ := ((lt_p2Tilde_iff_p1Tilde_lt hγ₂).mp hp₂_lt).le
  have hp₁'_one : 1 < p1Tilde γ p₂ :=
    one_lt_p1Tilde hγ₂ ((one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂)
  have hp₁_one : 1 < p₁ := hp₁'_one.trans_le hp₁'_le
  have hp₂_one : 1 < p₂ := (one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
  have hqsc_one : 1 < qScaled n γ p₁ p₂ := one_lt_qScaled hn hγ₀ hγ₁ hp₁_star hp₂
  have : Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqsc_one.le⟩
  have hp₂'_bal : p₂ = p2Tilde γ (p1Tilde γ p₂) := (p2Tilde_p1Tilde hγ₂).symm
  have hqsc_eq : qScaled n γ p₁ p₂ = qScaled n γ (p1Tilde γ p₂) p₂ := by
    rw [qScaled_of_lt hp₂_lt, qScaled_of_le hγ₂ hp₂'_bal.le]
  obtain ⟨ε₀, hε₀, hcmp⟩ := global_existence_of_comparison_balanced hn hf hp₁_one hf₀ hg hp₂_one hg₀
    hγ₀ hγ₁ hp₁'_star hp₂'_bal hp₁'_le le_rfl hqsc_eq
  refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
  have hTmax := hcmp u₀ hu₀_qsc hu₀_c0 hu₀_lp
  obtain ⟨hglob, huniq, -⟩ := global_consequences_of_Tmax_eq_top hn hf hp₁_one hf₀ hg hp₂_one hg₀
    hγ₁ hqsc_one.le hu₀_qsc hTmax
  exact ⟨hTmax, hglob, huniq⟩

/-- **General global existence (Theorem 1.3 & Remark 1.1(c))**: for
$n \ge 1$, $\gamma \in (0, 1)$, $p_1 > p_1^*(n, \gamma)$, $p_2 > p_2^{**}(n, \gamma)$, and
general power-Lipschitz nonlinearities $f, g$ ($f(0) = g(0) = 0$), global existence, uniqueness,
and $C([0, \infty), C_0(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$ persistence hold
for small $\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ (`FK22072025.tex`, lines 217–222,
225, 228). -/
theorem global_existence_general {n : ℕ} (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ γ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) (hp₂ : p2StarStar n γ < p₂) :
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := (one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
      let Tmax := maximalExistenceTime hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) :=
          ⟨by simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁ hp₂).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  have hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₂_one := (one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
  have hqsc_one : 1 < qScaled n γ p₁ p₂ := one_lt_qScaled hn hγ₀ hγ₁ hp₁ hp₂
  rcases lt_trichotomy p₂ (p2Tilde γ p₁) with hlt | heq | hgt
  · obtain ⟨ε₀, hε₀, hsub⟩ := global_existence_sub_balanced hn hf hf₀ hg hg₀ hγ₀ hγ₁ hp₂ hlt
    refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
    have hTmax := (hsub u₀ hu₀_qsc hu₀_c0 hu₀_lp).1
    exact ⟨hTmax, global_consequences_of_Tmax_eq_top hn hf hp₁_one hf₀ hg hp₂_one hg₀ hγ₁
      hqsc_one.le hu₀_qsc hTmax⟩
  · subst heq
    obtain ⟨ε₀, hε₀, hbal⟩ :=
      global_existence_balanced_general hn hf hf₀ hg hg₀ hγ₀ hγ₁ hp₁
    exact ⟨ε₀, hε₀, fun u₀ hu₀_qsc _ hu₀_lp ↦ hbal u₀ hu₀_qsc hu₀_lp⟩
  · obtain ⟨ε₀, hε₀, hsup⟩ := global_existence_super_balanced hn hf hf₀ hg hg₀ hγ₀ hγ₁ hp₁ hgt
    refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
    have hTmax := (hsup u₀ hu₀_qsc hu₀_c0 hu₀_lp).1
    exact ⟨hTmax, global_consequences_of_Tmax_eq_top hn hf hp₁_one hf₀ hg hp₂_one hg₀ hγ₁
      hqsc_one.le hu₀_qsc hTmax⟩

private lemma purePower_isGlobal_and_eq {n : ℕ} (hn : 1 ≤ n) {γ p₁ p₂ : ℝ}
    (hp₁_one : 1 < p₁) (hp₂_one : 1 < p₂) (hγ₁ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hTmax : maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
      (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
      (signedPower_zero p₂) γ u₀ = ⊤)
    (huniq : ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGlobalGeneralMildSolution hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ v →
      ∀ t ≥ 0, v t = maximalGeneralMildSolution hn (isPowerLipschitz_signedPower hp₁_one)
        hp₁_one (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ t) :
    IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀
      (maximalMildSolution hn hp₁_one hp₂_one γ u₀) ∧
    ∀ t ≥ 0, maximalMildSolution hn hp₁_one hp₂_one γ u₀ t =
      maximalGeneralMildSolution hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ t := by
  have hloc := local_existence_theorem hn hp₁_one hp₂_one hγ₁ u₀
  have hpure_glob : IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀
      (maximalMildSolution hn hp₁_one hp₂_one γ u₀) := by
    rcases hloc.2.2.2.2.1 with ⟨-, h⟩ | ⟨hlt, -⟩
    · exact h
    · rw [hTmax] at hlt; exact False.elim (lt_irrefl (⊤ : ℝ≥0∞) hlt)
  exact ⟨hpure_glob, huniq _ hpure_glob⟩

/-- **Theorem 1.3 (Global existence and uniqueness)**: for $n \ge 1$,
$\gamma \in (0, 1)$, $p_1 > p_1^*(n, \gamma)$, and $p_2 > p_2^{**}(n, \gamma)$, if
$u_0 \in C_0(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ has sufficiently small
$\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$, then the maximal mild solution exists
globally, is unique in $C([0, \infty), C_0(\mathbf{H}_n))$, and belongs to
$C([0, \infty), L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$ (`FK22072025.tex`, lines 217–222). -/
theorem global_existence_theorem {n : ℕ} (hn : 1 ≤ n) {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) (hp₂ : p2StarStar n γ < p₂) :
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := (one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
      let u := maximalMildSolution hn hp₁_one hp₂_one γ u₀
      maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ = ⊤ ∧
      IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ v → ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) :=
          ⟨by simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁ hp₂).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  obtain ⟨ε₀, hε₀, hglob⟩ := global_existence_general hn
    (isPowerLipschitz_signedPower ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁)) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower ((one_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂))
    (signedPower_zero p₂) hγ₀ hγ₁ hp₁ hp₂
  refine ⟨ε₀, hε₀, fun u₀ hu₀_qsc hu₀_c0 hu₀_lp ↦ ?_⟩
  obtain ⟨hTmax, -, huniq, uQsc, hcont, hae, hmem⟩ := hglob u₀ hu₀_qsc hu₀_c0 hu₀_lp
  obtain ⟨hpure_glob, hpure_eq⟩ := purePower_isGlobal_and_eq hn _ _ hγ₁ u₀ hTmax huniq
  exact ⟨hTmax, hpure_glob, fun v hv t ht ↦ (huniq v hv t ht).trans (hpure_eq t ht).symm,
    uQsc, hcont, fun t ht ↦ by rw [hpure_eq t ht]; exact hae t ht,
    fun t ht ↦ by rw [hpure_eq t ht]; exact hmem t ht⟩

/-- **Remark 1.1(b) (Global existence under polynomial Korányi decay, general nonlinearities)**:
when $p_2 \ge \tilde{p}_2(\gamma, p_1)$, $p_1 > p_1^*(n, \gamma)$, and
$|u_0(\eta)| \le C (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$ with
$\kappa > 2(2 - \gamma) / (p_1 - 1)$, global existence, uniqueness, and
$C([0, \infty), C_0 \cap L^{q_{\mathrm{sc}}})$ persistence hold for sufficiently small $C \ge 0$
without assuming $u_0 \in L^{q_{\mathrm{sc}}}$ separately (`FK22072025.tex`, lines 226–228). -/
theorem global_existence_of_decay_general {n : ℕ} (hn : 1 ≤ n)
    {c₁ p₁ c₂ p₂ γ κ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) (hp₂ : p2Tilde γ p₁ ≤ p₂)
    (hκ : 2 * (2 - γ) / (p₁ - 1) < κ) :
    let qsc := qScaled n γ p₁ p₂
    ∃ C₀ > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ C₀ → ∀ u₀ : C₀(HeisenbergGroupN n, ℝ),
      (∀ η : HeisenbergGroupN n, |u₀ η| ≤ C * (1 + koranyiNorm η) ^ (-κ)) →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := (one_lt_p2Tilde (by linarith) hp₁_one).trans_le hp₂
      let Tmax := maximalExistenceTime hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by
          simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁
            (((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁).trans_le hp₂)).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  have hp₁_one : 1 < p₁ := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₂_star : p2StarStar n γ < p₂ :=
    ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁).trans_le hp₂
  obtain ⟨ε₀, hε₀_pos, hglob⟩ :=
    global_existence_general hn hf hf₀ hg hg₀ hγ₀ hγ₁ hp₁ hp₂_star
  obtain ⟨K, hK_pos, hdecay_bd⟩ :=
    koranyi_decay_qScaled_norm_bound (n := n) (by linarith : γ < 2) hp₁_one hp₂ hκ
  refine ⟨min ε₀ (ε₀ / K), lt_min hε₀_pos (div_pos hε₀_pos hK_pos),
    fun {C} hC hC_le u₀ hdecay ↦ ?_⟩
  obtain ⟨hu₀_c0, hu₀_qsc, hu₀_lp⟩ := hdecay_bd hC u₀ hdecay
  have hu₀_c0_le : ‖u₀‖ ≤ ε₀ := hu₀_c0.trans (hC_le.trans (min_le_left _ _))
  have hu₀_lp_le : ‖hu₀_qsc.toLp (u₀ : HeisenbergGroupN n → ℝ)‖ ≤ ε₀ :=
    hu₀_lp.trans ((mul_le_mul_of_nonneg_right (hC_le.trans (min_le_right _ _)) hK_pos.le).trans_eq
      (div_mul_cancel₀ ε₀ hK_pos.ne'))
  exact hglob u₀ hu₀_qsc hu₀_c0_le hu₀_lp_le

/-- **Remark 1.1(b) (Global existence under polynomial Korányi decay)**: pure-power specialization
of `global_existence_of_decay_general` for $p_2 \ge \tilde{p}_2(\gamma, p_1)$
(`FK22072025.tex`, lines 226–227). -/
theorem global_existence_of_decay_theorem {n : ℕ} (hn : 1 ≤ n) {γ p₁ p₂ κ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) (hp₂ : p2Tilde γ p₁ ≤ p₂)
    (hκ : 2 * (2 - γ) / (p₁ - 1) < κ) :
    let qsc := qScaled n γ p₁ p₂
    ∃ C₀ > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ C₀ → ∀ u₀ : C₀(HeisenbergGroupN n, ℝ),
      (∀ η : HeisenbergGroupN n, |u₀ η| ≤ C * (1 + koranyiNorm η) ^ (-κ)) →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := (one_lt_p2Tilde (by linarith) hp₁_one).trans_le hp₂
      let u := maximalMildSolution hn hp₁_one hp₂_one γ u₀
      maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁_one) hp₁_one
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂_one) hp₂_one
        (signedPower_zero p₂) γ u₀ = ⊤ ∧
      IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalMildSolution hn hp₁_one hp₂_one γ u₀ v → ∀ t ≥ 0, v t = u t) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by
          simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁
            (((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁).trans_le hp₂)).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  obtain ⟨C₀, hC₀, hglob⟩ := global_existence_of_decay_general hn
    (isPowerLipschitz_signedPower ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁)) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower
      ((one_lt_p2Tilde (by linarith) ((one_lt_p1Star hn hγ₀ hγ₁).trans hp₁)).trans_le hp₂))
    (signedPower_zero p₂) hγ₀ hγ₁ hp₁ hp₂ hκ
  refine ⟨C₀, hC₀, fun hC hC_le u₀ hdecay ↦ ?_⟩
  obtain ⟨hTmax, -, huniq, uQsc, hcont, hae, hmem⟩ := hglob hC hC_le u₀ hdecay
  obtain ⟨hpure_glob, hpure_eq⟩ := purePower_isGlobal_and_eq hn _ _ hγ₁ u₀ hTmax huniq
  exact ⟨hTmax, hpure_glob, fun v hv t ht ↦ (huniq v hv t ht).trans (hpure_eq t ht).symm,
    uQsc, hcont, fun t ht ↦ by rw [hpure_eq t ht]; exact hae t ht,
    fun t ht ↦ by rw [hpure_eq t ht]; exact hmem t ht⟩

end GlobalExistenceTheorems

end Papers.arxiv_2507_16411
